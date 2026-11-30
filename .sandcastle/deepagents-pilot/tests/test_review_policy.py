import json
from dataclasses import replace
from types import SimpleNamespace
from typing import Any, Literal, cast

import pytest

from pilot1742 import review_policy as policy

BASE_SHA = "a" * 40
OTHER_BASE_SHA = "b" * 40
FIRST_HEAD = "1" * 40
SECOND_HEAD = "2" * 40
NEXT_HEAD = "3" * 40
REWRITTEN_HEAD = "4" * 40


def _finding(severity: str, scenario: str, location: str = "", category: str = "general") -> str:
    return json.dumps({"severity": severity, "location": location, "category": category, "scenario": scenario},
                      ensure_ascii=False)


def _judgment(finding_id: str, status: str, evidence: str) -> str:
    return json.dumps({"finding_id": finding_id, "status": status, "evidence": evidence}, ensure_ascii=False)


def test_finder_reads_structured_fields_without_parsing_scenario_text() -> None:
    scenario = "错误消息显示 [重要]；字面引用 [不成立] | 保留分隔符\n第二行"
    raw = _finding("重要", scenario, "a.py:9", "timeout")
    findings = policy.parse_finder_findings("Sol", "PASS", [
        raw, " \n ", _finding("细节", "命名不清", " b.py:2 ", ""), _finding("原本就有", "旧行为"),
    ])
    assert [(f.severity, f.location, f.category, f.scenario) for f in findings] == [
        ("重要", "a.py:9", "timeout", scenario), ("细节", "b.py:2", "general", "命名不清"), ("原本就有", "", "general", "旧行为"),
    ]
    assert findings[0].raw == raw


@pytest.mark.parametrize("scenario", ["cli.py:21：错误消息把 [重要] 显示成普通文本", "- [细节] 路径 | 证据\n第二行"])
def test_legacy_block_preserves_literal_text_and_is_always_important(scenario: str) -> None:
    raw = f"  {scenario}  "
    (finding,) = policy.parse_finder_findings("Sol", "BLOCK", [raw])
    assert (finding.severity, finding.location, finding.category, finding.scenario, finding.raw) == (
        "重要", "", "general", scenario, raw,
    )
    with pytest.raises(policy.PolicyProtocolError, match="PASS 发现必须使用结构化 JSON 对象声明级别"):
        policy.parse_finder_findings("Sol", "PASS", [raw])


@pytest.mark.parametrize(("model", "verdict", "lines"), [
    (" ", "PASS", []), ("Sol", "BLOCK", [" ", "\t", "\n"]), ("Sol", "FAILED", ["问题"]),
    ("Sol", "PASS", [_finding("未知", "问题")]), ("Sol", "BLOCK", [_finding("重要", " \n ")]),
])
def test_finder_rejects_invalid_output(model: str, verdict: str, lines: list[str]) -> None:
    with pytest.raises(policy.PolicyProtocolError):
        policy.parse_finder_findings(model, verdict, lines)


@pytest.mark.parametrize("scalar", ["", "F1", b"", b"F1"])
def test_parsers_reject_single_strings_or_bytes_as_sequences(scalar: str | bytes) -> None:
    lines = cast(list[str], scalar)
    with pytest.raises(policy.PolicyProtocolError, match="序列"):
        policy.parse_finder_findings("Sol", "PASS", lines)
    with pytest.raises(policy.PolicyProtocolError, match="序列"):
        policy.parse_verifier_judgments(lines, [])
    with pytest.raises(policy.PolicyProtocolError, match="序列"):
        policy.parse_verifier_judgments([], lines)


@pytest.mark.parametrize("raw", [
    '{"severity":"重要","severity":"细节","location":"","category":"","scenario":"问题"}',
    '{"severity":"重要","location":"","category":"","scenario":"问题","extra":"字段"}',
    '{"severity":"重要","location":"","scenario":"问题"}',
    '{"severity":"重要","location":"","category":"","scenario":null}',
    '{"severity":"重要","location":"","category":"","scenario":',
    _finding("重要", "问题") + _finding("细节", "第二条"),
])
@pytest.mark.parametrize("verdict", ["PASS", "BLOCK"])
def test_finder_rejects_invalid_objects_without_legacy_fallback(raw: str, verdict: str) -> None:
    with pytest.raises(policy.PolicyProtocolError):
        policy.parse_finder_findings("Sol", verdict, [raw])


@pytest.mark.parametrize(("model", "verdict", "lines"), [
    ("Sol", "PASS", [r'{"severity":"重要","location":"","category":"general","scenario":"\ud800"}']),
    ("Sol", "PASS", [_finding("重要", "问题\ud800")]),
    ("Sol", "BLOCK", ["旧格式问题\ud800"]),
    ("Sol\ud800", "PASS", []),
])
def test_finder_rejects_invalid_utf8(model: str, verdict: str, lines: list[str]) -> None:
    with pytest.raises(policy.PolicyProtocolError, match="无效 Unicode 代理码点"):
        policy.parse_finder_findings(model, verdict, lines)


def test_finder_accepts_json_surrogate_pair_that_decodes_to_one_codepoint() -> None:
    raw = r'{"severity":"重要","location":"","category":"general","scenario":"\ud83d\ude00"}'
    (finding,) = policy.parse_finder_findings("Sol", "PASS", [raw])
    assert finding.scenario == "😀"


def test_merge_keeps_strongest_grade_and_stable_ids() -> None:
    sol = policy.parse_finder_findings("Sol", "BLOCK", [_finding("重要", "Disk full", "a.py", "IO"), "另一个文件 | 缺少重试"])
    astra = policy.parse_finder_findings("Astra", "PASS", [_finding("细节", " Disk full ", " a.py ", " IO "), _finding("原本就有", "旧行为")])
    merged = policy.merge_and_dedupe_findings([sol, astra, sol])
    assert merged == policy.merge_and_dedupe_findings([astra, sol])
    assert [(f.id, f.severity, f.sources) for f in merged] == [
        ("F1", "重要", ("Sol",)), ("F2", "重要", ("Astra", "Sol")), ("F3", "原本就有", ("Astra",)),
    ]
    assert (merged[0].location, merged[0].category, merged[0].scenario) == ("", "general", "另一个文件 | 缺少重试")


def test_fingerprint_preserves_field_boundaries_and_contents() -> None:
    fp = policy.finding_fingerprint
    assert fp(" a.py ", " IO\t ", "\n故障  ") == fp("a.py", "IO", "故障")
    assert fp("a|b", "c", "d") != fp("a", "b|c", "d")
    assert fp("A.py", "io", "故障") != fp("a.py", "io", "故障")
    assert fp("src/my  file.py", "io", "故障") != fp("src/my file.py", "io", "故障")
    assert fp("a.py", "IO", "故障") != fp("a.py", "io", "故障")
    assert fp("a.py", "io  error", "故障") != fp("a.py", "io error", "故障")
    assert fp("a.py", "io", "FOO") != fp("a.py", "io", "foo")
    assert fp("a.py", "io", "a b") != fp("a.py", "io", "a  b")


@pytest.mark.parametrize("category", ["", "  "])
def test_empty_category_reuses_general_id_and_is_not_reposted(category: str) -> None:
    (parsed,) = policy.parse_finder_findings("Sol", "PASS", [_finding("细节", "x", "a.py", "general")])
    fingerprint = policy.finding_fingerprint("a.py", category, "x")
    assert fingerprint == parsed.fingerprint
    direct = replace(parsed, category=category, fingerprint=fingerprint)
    (first_finding,) = policy.merge_and_dedupe_findings([(direct,)])
    first = policy.evaluate_round(1, [first_finding], {})
    assert first.new_to_post == (first_finding,)

    (second_finding,) = policy.merge_and_dedupe_findings([(parsed,)], first.updated_posted_ids)
    second = policy.evaluate_round(2, [second_finding], {}, first.updated_posted_ids)
    assert second_finding.id == first_finding.id == "F1"
    assert second.new_to_post == ()
    assert second.updated_posted_ids == first.updated_posted_ids


@pytest.mark.parametrize(("location", "category", "scenario"), [
    ("a.py\ud800", "io", "问题"), ("a.py", "io\ud800", "问题"), ("a.py", "io", "问题\udfff"),
])
def test_fingerprint_rejects_invalid_utf8(location: str, category: str, scenario: str) -> None:
    with pytest.raises(policy.PolicyProtocolError, match="无效 Unicode 代理码点"):
        policy.finding_fingerprint(location, category, scenario)


def test_verifier_maps_exact_ids_to_evidence() -> None:
    evidence = '读到 [重要] | 输出 [成立]；实际值是 "[不成立]"\n导致退出'
    judgments = policy.parse_verifier_judgments(
        ["F1", "F2"], [_judgment("F2", "不成立", "保护分支兜住"), _judgment("F1", "成立", f"  {evidence}\n")],
    )
    assert judgments == {"F1": policy.VerifiedJudgment("F1", "成立", evidence),
                         "F2": policy.VerifiedJudgment("F2", "不成立", "保护分支兜住")}


@pytest.mark.parametrize("raw", [
    r'{"finding_id":"F1","status":"成立","evidence":"证据\ud800"}',
    _judgment("F1", "成立", "证据\ud800"),
])
def test_verifier_rejects_invalid_utf8_evidence(raw: str) -> None:
    with pytest.raises(policy.PolicyProtocolError, match="无效 Unicode 代理码点"):
        policy.parse_verifier_judgments(["F1"], [raw])


@pytest.mark.parametrize("raw", [
    '{"finding_id":"F1","status":"成立","status":"不成立","evidence":"证据"}',
    '{"finding_id":"F1","status":"成立","evidence":"证据","extra":"字段"}',
    '{"finding_id":"F1","status":"成立"}',
    '{"finding_id":"F1","status":"成立","evidence":{"finding_id":"F2","status":"成立","evidence":"另一条"}}',
    '{"finding_id":"F1","status":"成立","evidence":NaN}',
    "[]", '"字符串"', "[成立] F1 | 证据",
    _judgment("F1", "成立", "证据") + "\n" + _judgment("F2", "不成立", "另一条"),
])
def test_verifier_rejects_non_objects_and_invalid_record_shapes(raw: str) -> None:
    with pytest.raises(policy.PolicyProtocolError):
        policy.parse_verifier_judgments(["F1"], [raw])


@pytest.mark.parametrize(("ids", "lines", "error"), [
    (["F1"], [], "缺少核实结论"), (["F1"], [_judgment("F2", "成立", "证据")], "未知或重复"),
    (["F1"], [_judgment("F1", "成立", " \n ")], "编号、状态或证据无效"),
    (["F1"], [_judgment("F1", "成立", "证据"), _judgment("F1", "不成立", "证据")], "未知或重复"),
    ([""], [], "待核实编号"), (["F1", "F1"], [], "待核实编号"), (["f1"], [], "待核实编号"), (["F1\n"], [], "待核实编号"),
])
def test_verifier_rejects_invalid_ids_and_incomplete_records(ids: list[str], lines: list[str], error: str) -> None:
    with pytest.raises(policy.PolicyProtocolError, match=error):
        policy.parse_verifier_judgments(ids, lines)


@pytest.mark.parametrize("bad_id", [{"id": "F1"}, ["F1"], None, 123, "F1\ud800"],
                         ids=["mapping", "list", "none", "integer", "surrogate"])
def test_verifier_validates_id_elements_before_using_them_as_keys(bad_id: Any) -> None:
    with pytest.raises(policy.PolicyProtocolError, match="待核实编号"):
        policy.parse_verifier_judgments([bad_id], [])


@pytest.mark.parametrize("finding_id", ["F0", "F01", "F1١", pytest.param("F" + "9" * 5000, id="overlong")])
def test_finding_ids_reject_noncanonical_or_overlong_numbers(finding_id: str) -> None:
    with pytest.raises(policy.PolicyProtocolError, match="待核实编号"):
        policy.parse_verifier_judgments([finding_id], [])
    with pytest.raises(policy.PolicyProtocolError, match="发布记录"):
        policy.merge_and_dedupe_findings([], {"posted": finding_id})


@pytest.mark.parametrize(("finding_id", "status", "evidence"), [
    ("F1", "不成立", ""), ("F1", "成立", " \n "),
    ("F1", "未核实", "证据"), ("F1 ", "成立", "证据"), ("F1", "成立", "证据\ud800"),
])
def test_judgment_constructor_rejects_invalid_fields(finding_id: str, status: str, evidence: str) -> None:
    with pytest.raises(policy.PolicyProtocolError):
        policy.VerifiedJudgment(finding_id, cast(policy.VerifyStatus, status), evidence)


@pytest.mark.parametrize("invalid", [
    {"id": "bad"}, {"severity": "高"}, {"scenario": " "}, {"sources": ()}, {"sources": ("Sol", " ")}, {"fingerprint": "伪造"},
    {"raw": "原文\ud800"}, {"sources": ("Sol\ud800",)},
])
def test_finding_constructor_rejects_invalid_fields(invalid: dict[str, Any]) -> None:
    fields: dict[str, Any] = {
        "id": "", "severity": "重要", "location": "", "category": "general", "scenario": "问题", "raw": "问题",
        "sources": ("Sol",), "fingerprint": policy.finding_fingerprint("", "general", "问题"),
    }
    with pytest.raises(policy.PolicyProtocolError):
        policy.GradedFinding(**(fields | invalid))


@pytest.mark.parametrize("invalid", [
    {"round_number": 0}, {"round_number": True}, {"round_number": 1.0},
    {"head_sha": " "}, {"head_sha": "head\ud800"}, {"merge_base_sha": ""}, {"merge_base_sha": "main\ud800"},
    {"head_sha": "main"}, {"merge_base_sha": BASE_SHA[:7]},
    {"verdict": "FAILED"}, {"verdict": "BLOCK", "open_important": ()},
    {"verdict": "BLOCK_CONVERGENCE_CAP", "open_important": ()},
])
def test_prior_round_rejects_invalid_metadata(invalid: dict[str, Any]) -> None:
    fields: dict[str, Any] = {
        "round_number": 1, "head_sha": FIRST_HEAD, "merge_base_sha": BASE_SHA, "verdict": "PASS",
        "open_important": (), "posted_ids": {},
    }
    with pytest.raises(policy.PolicyProtocolError):
        policy.PriorRound(**(fields | invalid))


@pytest.mark.parametrize(("verdict", "finding_kind"), [
    ("PASS", "重要"), ("BLOCK", "细节"), ("BLOCK", "原本就有"), ("BLOCK", "非发现"),
])
def test_prior_round_rejects_findings_inconsistent_with_verdict(
    verdict: Literal["PASS", "BLOCK"], finding_kind: str,
) -> None:
    if finding_kind == "非发现":
        open_important = (cast(policy.GradedFinding, None),)
    else:
        open_important = policy.parse_finder_findings("Sol", "PASS", [_finding(finding_kind, "问题")])
    with pytest.raises(policy.PolicyProtocolError):
        policy.PriorRound(1, FIRST_HEAD, BASE_SHA, verdict, open_important, {})


def test_plan_uses_latest_strict_ancestor_and_preserves_history() -> None:
    def never_lookup(*_: str) -> bool:
        pytest.fail("不应查询祖先")
    assert policy.plan_round([], FIRST_HEAD, BASE_SHA, never_lookup) == policy.RoundPlan(1, None, (), {})
    open_important = policy.parse_finder_findings("Sol", "BLOCK", ["未修复项"])
    history = [
        policy.PriorRound(1, FIRST_HEAD, BASE_SHA, "PASS", (), {"old": "F1"}),
        policy.PriorRound(2, SECOND_HEAD, BASE_SHA, "BLOCK", open_important, {"new": "F2"}),
    ]
    for head, lookup, base in [(NEXT_HEAD, lambda old, new: (old, new) == (SECOND_HEAD, NEXT_HEAD), SECOND_HEAD),
                              (REWRITTEN_HEAD, lambda *_: False, None), (SECOND_HEAD, never_lookup, None)]:
        assert policy.plan_round(history, head, BASE_SHA, lookup) == policy.RoundPlan(
            2, base, open_important, {"old": "F1", "new": "F2"},
        )


def test_plan_forces_full_review_after_merge_base_changes_despite_strict_ancestry() -> None:
    open_important = policy.parse_finder_findings("Sol", "BLOCK", ["未修复项"])
    history = [policy.PriorRound(1, FIRST_HEAD, BASE_SHA, "BLOCK", open_important, {"old": "F1"})]

    def is_strict_ancestor(old: str, new: str) -> bool:
        # 把 main-v2 合入 PR：pr-v1 仍是合并提交的严格祖先。
        assert (old, new) == (FIRST_HEAD, NEXT_HEAD)
        return True

    assert policy.plan_round(history, NEXT_HEAD, BASE_SHA, is_strict_ancestor).incremental_from == FIRST_HEAD
    assert policy.plan_round(history, NEXT_HEAD, OTHER_BASE_SHA, is_strict_ancestor) == policy.RoundPlan(
        2, None, open_important, {"old": "F1"},
    )


@pytest.mark.parametrize(("head", "merge_base", "numbers"), [
    (" ", BASE_SHA, (1,)), (NEXT_HEAD, "", (1,)), ("head\ud800", BASE_SHA, (1,)), (NEXT_HEAD, "main\ud800", (1,)),
    ("main", BASE_SHA, (1,)), (NEXT_HEAD[:7], BASE_SHA, (1,)), (NEXT_HEAD, "main", (1,)), (NEXT_HEAD, BASE_SHA[:7], (1,)),
    (NEXT_HEAD, BASE_SHA, (2,)), (NEXT_HEAD, BASE_SHA, (1, 1)), (NEXT_HEAD, BASE_SHA, (2, 1)),
])
def test_plan_rejects_invalid_history_or_current_refs(head: str, merge_base: str, numbers: tuple[int, ...]) -> None:
    history = [policy.PriorRound(n, FIRST_HEAD, BASE_SHA, "PASS", (), {}) for n in numbers]
    with pytest.raises(policy.PolicyProtocolError):
        policy.plan_round(history, head, merge_base, lambda *_: pytest.fail("无效轮次不应查询祖先"))


@pytest.mark.parametrize("ids", [{" ": "F1"}, {"a": "f1"}, {"a": "F1\n"}, {"a": "F1", "b": "F1"}, {"a\ud800": "F1"}])
def test_posted_ids_reject_invalid_fingerprints_and_ids(ids: dict[str, str]) -> None:
    with pytest.raises(policy.PolicyProtocolError):
        policy.PriorRound(1, FIRST_HEAD, BASE_SHA, "PASS", (), ids)
    with pytest.raises(policy.PolicyProtocolError):
        policy.merge_and_dedupe_findings([], ids)


@pytest.mark.parametrize("second_ids", [{"old": "F2"}, {"new": "F1"}])
def test_plan_rejects_conflicting_history_ids(second_ids: dict[str, str]) -> None:
    history = [
        policy.PriorRound(1, FIRST_HEAD, BASE_SHA, "PASS", (), {"old": "F1"}),
        policy.PriorRound(2, SECOND_HEAD, BASE_SHA, "PASS", (), second_ids),
    ]
    with pytest.raises(policy.PolicyProtocolError):
        policy.plan_round(history, SECOND_HEAD, BASE_SHA, lambda *_: False)


@pytest.mark.parametrize(("prior_verdicts", "number", "verdict"), [
    (("PASS", "PASS", "PASS"), 1, "BLOCK"),
    (("BLOCK", "BLOCK", "BLOCK"), 4, "BLOCK_CONVERGENCE_CAP"),
    (("BLOCK", "BLOCK", "BLOCK", "BLOCK_CONVERGENCE_CAP", "PASS", "BLOCK"), 2, "BLOCK"),
])
def test_convergence_cap_counts_only_consecutive_blocks(
    prior_verdicts: tuple[Literal["PASS", "BLOCK", "BLOCK_CONVERGENCE_CAP"], ...], number: int, verdict: str,
) -> None:
    raw = policy.parse_finder_findings("Sol", "BLOCK", ["问题"])
    findings = policy.merge_and_dedupe_findings([raw])
    history = [
        policy.PriorRound(i, f"{i:040x}", BASE_SHA, prior_verdict, () if prior_verdict == "PASS" else findings, {})
        for i, prior_verdict in enumerate(prior_verdicts, 1)
    ]
    plan = policy.plan_round(history, NEXT_HEAD, BASE_SHA, lambda *_: True)
    assert plan.round_number == number
    decision = policy.evaluate_round(plan.round_number, findings, {"F1": policy.VerifiedJudgment("F1", "成立", "已复现")})
    assert decision.verdict == verdict


def test_posted_ids_stay_stable_across_rounds_and_are_never_reused() -> None:
    z, a, b = policy.parse_finder_findings("Sol", "BLOCK", [
        _finding("重要", "旧故障", "z.py"), _finding("重要", "新故障", "a.py"), _finding("细节", "命名", "b.py"),
    ])

    (first_z,) = first_findings = policy.merge_and_dedupe_findings([(z,)])
    first = policy.evaluate_round(1, first_findings, {"F1": policy.VerifiedJudgment("F1", "成立", "已复现")})
    assert first_z.id == "F1"
    assert first.new_to_post == (first_z,)
    assert first.updated_posted_ids == {z.fingerprint: "F1"}

    plan = policy.plan_round(
        [policy.PriorRound(1, FIRST_HEAD, BASE_SHA, "BLOCK", first.confirmed_important, first.updated_posted_ids)],
        NEXT_HEAD, BASE_SHA, lambda *_: True,
    )
    second_a, _ = second_findings = policy.merge_and_dedupe_findings([plan.open_important, (a,)], plan.reserved_ids)
    second = policy.evaluate_round(plan.round_number, second_findings, {
        "F1": policy.VerifiedJudgment("F1", "成立", "仍可复现"),
        "F2": policy.VerifiedJudgment("F2", "成立", "新增复现"),
    }, plan.posted_ids, plan.reserved_ids)
    assert [(f.location, f.id) for f in second_findings] == [("a.py", "F2"), ("z.py", "F1")]
    assert second.new_to_post == (second_a,)
    assert second.updated_posted_ids == {z.fingerprint: "F1", a.fingerprint: "F2"}

    (third_b,) = third_findings = policy.merge_and_dedupe_findings([(b,)], second.updated_posted_ids)
    third = policy.evaluate_round(3, third_findings, {}, second.updated_posted_ids)
    assert third_b.id == "F3"
    assert third.updated_posted_ids == {z.fingerprint: "F1", a.fingerprint: "F2", b.fingerprint: "F3"}


def test_unpublished_important_ids_stay_reserved_across_three_rounds() -> None:
    z, a = raw2 = policy.parse_finder_findings("Sol", "PASS", [
        _finding("重要", "旧故障", "z.py"), _finding("重要", "新故障", "a.py"),
    ])
    merged1 = policy.merge_and_dedupe_findings([(z,)])
    assert merged1[0].id == "F1"
    verified1 = policy.parse_verifier_judgments(["F1"], [_judgment("F1", "成立", "旧故障已复现")])
    dec1 = policy.evaluate_round(1, merged1, verified1)
    assert dec1.new_to_post == merged1
    r1 = policy.PriorRound(1, FIRST_HEAD, BASE_SHA, "BLOCK", dec1.confirmed_important, {})

    plan2 = policy.plan_round([r1], SECOND_HEAD, BASE_SHA, lambda *_: True)
    assert plan2.posted_ids == {}
    assert plan2.reserved_ids == {z.fingerprint: "F1"}
    with pytest.raises(TypeError):
        cast(dict[str, str], plan2.reserved_ids)[z.fingerprint] = "F9"

    merged2 = policy.merge_and_dedupe_findings([raw2], plan2.reserved_ids)
    assert [(f.location, f.id) for f in merged2] == [("a.py", "F2"), ("z.py", "F1")]
    verified2 = policy.parse_verifier_judgments(
        ["F1", "F2"], [_judgment("F1", "成立", "旧故障仍可复现"), _judgment("F2", "成立", "新故障已复现")],
    )
    dec2 = policy.evaluate_round(plan2.round_number, merged2, verified2, plan2.posted_ids, plan2.reserved_ids)
    expected_ids = {z.fingerprint: "F1", a.fingerprint: "F2"}
    assert dec2.new_to_post == merged2
    assert dec2.updated_posted_ids == expected_ids

    for posted_ids in ({}, dec2.updated_posted_ids):
        r2 = policy.PriorRound(2, SECOND_HEAD, BASE_SHA, "BLOCK", dec2.confirmed_important, posted_ids)
        plan3 = policy.plan_round([r1, r2], NEXT_HEAD, BASE_SHA, lambda *_: True)
        assert plan3.round_number == 3
        assert plan3.posted_ids == posted_ids
        assert plan3.reserved_ids == expected_ids

    wrongly_numbered = policy.merge_and_dedupe_findings([raw2], plan2.posted_ids)
    assert [(f.location, f.id) for f in wrongly_numbered] == [("a.py", "F1"), ("z.py", "F2")]
    with pytest.raises(policy.PolicyProtocolError, match="指纹与编号冲突"):
        policy.evaluate_round(2, wrongly_numbered, verified2, plan2.posted_ids, plan2.reserved_ids)


def test_plan_reserves_past_unpublished_ids_even_after_the_finding_clears() -> None:
    (raw,) = policy.parse_finder_findings("Sol", "BLOCK", ["旧故障"])
    (old,) = policy.merge_and_dedupe_findings([(raw,)])
    history = [
        policy.PriorRound(1, FIRST_HEAD, BASE_SHA, "BLOCK", (old,), {}),
        policy.PriorRound(2, SECOND_HEAD, BASE_SHA, "PASS", (), {"已发布细节": "F2"}),
    ]
    plan = policy.plan_round(history, NEXT_HEAD, BASE_SHA, lambda *_: True)
    assert plan.round_number == 1
    assert plan.open_important == ()
    assert plan.posted_ids == {"已发布细节": "F2"}
    assert plan.reserved_ids == {old.fingerprint: "F1", "已发布细节": "F2"}


def test_merge_reserves_ids_on_input_findings_before_deduplication() -> None:
    (old,) = policy.parse_finder_findings("Astra", "PASS", [_finding("细节", "旧故障", "z.py")])
    new, confirmed_old = policy.parse_finder_findings("Sol", "PASS", [
        _finding("重要", "新故障", "a.py"), _finding("重要", "旧故障", "z.py"),
    ])
    merged = policy.merge_and_dedupe_findings([(replace(old, id="F5"),), (new, confirmed_old)])
    assert [(f.location, f.id) for f in merged] == [("a.py", "F6"), ("z.py", "F5")]
    assert merged[1].severity == "重要"
    assert merged[1].sources == ("Astra", "Sol")


@pytest.mark.parametrize("same_fingerprint", [True, False])
def test_merge_rejects_conflicting_preassigned_ids(same_fingerprint: bool) -> None:
    first, second = policy.parse_finder_findings("Sol", "PASS", [_finding("重要", "甲"), _finding("重要", "乙")])
    assigned = replace(first, id="F1")
    conflict = replace(first, id="F2") if same_fingerprint else replace(second, id="F1")
    with pytest.raises(policy.PolicyProtocolError, match="指纹与编号冲突"):
        policy.merge_and_dedupe_findings([(assigned,), (conflict,)])
    with pytest.raises(policy.PolicyProtocolError, match="指纹与编号冲突"):
        policy.merge_and_dedupe_findings([(conflict,)], {assigned.fingerprint: assigned.id})


def test_round_plan_snapshots_ids_when_constructed_directly() -> None:
    (raw,) = policy.parse_finder_findings("Sol", "BLOCK", ["未修复项"])
    (finding,) = policy.merge_and_dedupe_findings([(raw,)])
    posted_ids = {"已发布": "F2"}
    plan = policy.RoundPlan(2, FIRST_HEAD, (finding,), posted_ids)
    posted_ids.clear()
    assert plan.posted_ids == {"已发布": "F2"}
    assert plan.reserved_ids == {finding.fingerprint: "F1", "已发布": "F2"}


def test_round_rejects_renumbering_and_collision_with_absent_history() -> None:
    (finding,) = policy.parse_finder_findings("Sol", "PASS", [_finding("细节", "命名")])
    with pytest.raises(policy.PolicyProtocolError):
        policy.evaluate_round(2, [replace(finding, id="F2")], {}, {finding.fingerprint: "F1"})
    with pytest.raises(policy.PolicyProtocolError):
        policy.evaluate_round(2, [replace(finding, id="F1")], {}, {"已发布但本轮未出现": "F1"})


def test_round_blocks_only_confirmed_important_and_posts_each_finding_once() -> None:
    raw = policy.parse_finder_findings("Sol", "PASS", [_finding("重要", "失败场景"), _finding("细节", "命名"), _finding("原本就有", "旧行为")])
    important, detail, existing = findings = policy.merge_and_dedupe_findings([raw])
    rejected = {"F1": policy.VerifiedJudgment("F1", "不成立", "未复现")}
    first = policy.evaluate_round(1, findings, rejected, {detail.fingerprint: detail.id})
    assert (first.verdict, first.state, first.confirmed_important, first.new_to_post) == ("PASS", "success", (), (existing,))
    assert first.non_blocking == (detail, existing)
    confirmed = {"F1": policy.VerifiedJudgment("F1", "成立", "已复现")}
    last = policy.evaluate_round(3, findings, confirmed, first.updated_posted_ids)
    assert (last.verdict, last.state, last.confirmed_important, last.new_to_post) == ("BLOCK", "failure", (important,), (important,))
    capped = policy.evaluate_round(4, findings, confirmed, last.updated_posted_ids)
    assert (capped.verdict, capped.description, capped.new_to_post) == ("BLOCK_CONVERGENCE_CAP", "已 3 轮未收敛，请重新考虑方案", ())


@pytest.mark.parametrize(("number", "ids", "pairs"), [
    (0, (), ()), (True, (), ()), (1, ("F1",), ()), (1, ("",), ()), (1, ("F1", "F1"), (("F1", "F1"),)),
    (1, ("F1",), (("F1", "F2"),)), (1, (), (("F1", "F1"),)), (1, ("F1",), (("F1", None),)),
])
def test_round_requires_valid_judgments(number: int, ids: tuple[str, ...], pairs: tuple[tuple[str, str | None], ...]) -> None:
    raw = policy.parse_finder_findings("Sol", "PASS", [_finding("重要", f"失败场景 {i}") for i in range(len(ids))])
    findings = tuple(replace(f, id=fid) for f, fid in zip(raw, ids, strict=True))
    fake = cast(policy.VerifiedJudgment, SimpleNamespace(finding_id="F1", status="不成立", evidence=""))
    verified = {key: policy.VerifiedJudgment(fid, "不成立", "证据") if fid else fake for key, fid in pairs}
    with pytest.raises(policy.PolicyProtocolError):
        policy.evaluate_round(number, findings, verified)


def test_frozen_history_keeps_findings_and_sources_after_input_mutation() -> None:
    (parsed,) = policy.parse_finder_findings("Sol", "BLOCK", ["未修复项"])
    sources = ["Sol"]
    finding = replace(parsed, sources=cast(tuple[str, ...], sources), id="F1")
    open_important = [finding]
    history = policy.PriorRound(1, FIRST_HEAD, BASE_SHA, "BLOCK", cast(tuple[policy.GradedFinding, ...], open_important), {})
    sources.append("Astra")
    open_important.clear()

    plan = policy.plan_round([history], NEXT_HEAD, BASE_SHA, lambda *_: True)
    assert history.open_important == plan.open_important == (finding,)
    assert finding.sources == ("Sol",)
    assert plan.posted_ids == {}  # 保留未解除项不等于已经发布。


@pytest.mark.parametrize("same_fingerprint", [True, False])
def test_open_important_ids_agree_with_published_and_cross_round_history(same_fingerprint: bool) -> None:
    (parsed,) = policy.parse_finder_findings("Sol", "BLOCK", ["未修复项"])
    open_important = (replace(parsed, id="F2" if same_fingerprint else "F1"),)
    posted_ids = {parsed.fingerprint if same_fingerprint else "另一条发现": "F1"}
    with pytest.raises(policy.PolicyProtocolError, match="指纹与编号冲突"):
        policy.PriorRound(1, FIRST_HEAD, BASE_SHA, "BLOCK", open_important, posted_ids)

    later = policy.PriorRound(2, SECOND_HEAD, BASE_SHA, "BLOCK", open_important, {})
    published = policy.PriorRound(1, FIRST_HEAD, BASE_SHA, "PASS", (), posted_ids)
    (earlier_finding,) = policy.parse_finder_findings("Sol", "BLOCK", ["未修复项" if same_fingerprint else "另一条发现"])
    unpublished = policy.PriorRound(1, FIRST_HEAD, BASE_SHA, "BLOCK", (replace(earlier_finding, id="F1"),), {})
    for earlier in (published, unpublished):
        with pytest.raises(policy.PolicyProtocolError, match="指纹与编号冲突"):
            policy.plan_round([earlier, later], NEXT_HEAD, BASE_SHA, lambda *_: pytest.fail("冲突历史不应查询祖先"))

    with pytest.raises(policy.PolicyProtocolError, match="指纹重复"):
        policy.PriorRound(1, FIRST_HEAD, BASE_SHA, "BLOCK", open_important * 2, {})


@pytest.mark.parametrize("bad", [
    {}, set(), bytearray(), json.loads(_finding("重要", "单个对象")), _finding("重要", "单个对象"),
], ids=["empty-dict", "empty-set", "bytearray", "json-object", "json-string"])
@pytest.mark.parametrize("entry", [
    "finder", "expected-ids", "judgments", "merge", "merge-child", "plan", "evaluate",
    "important", "sources", "open-important",
])
def test_sequence_boundaries_reject_non_sequences(entry: str, bad: Any) -> None:
    (finding,) = policy.parse_finder_findings("Sol", "BLOCK", ["未修复项"])
    calls = {
        "finder": lambda: policy.parse_finder_findings("Sol", "PASS", bad),
        "expected-ids": lambda: policy.parse_verifier_judgments(bad, []),
        "judgments": lambda: policy.parse_verifier_judgments([], bad),
        "merge": lambda: policy.merge_and_dedupe_findings(bad),
        "merge-child": lambda: policy.merge_and_dedupe_findings([bad]),
        "plan": lambda: policy.plan_round(bad, NEXT_HEAD, BASE_SHA, lambda *_: False),
        "evaluate": lambda: policy.evaluate_round(1, bad, {}),
        "important": lambda: policy.important_candidates(bad),
        "sources": lambda: replace(finding, sources=bad),
        "open-important": lambda: policy.PriorRound(1, FIRST_HEAD, BASE_SHA, "PASS", bad, {}),
    }
    with pytest.raises(policy.PolicyProtocolError, match="序列"):
        calls[entry]()


def test_mapping_boundaries_reject_non_mappings() -> None:
    bad: Any = []
    with pytest.raises(policy.PolicyProtocolError, match="映射"):
        policy.PriorRound(1, FIRST_HEAD, BASE_SHA, "PASS", (), bad)
    with pytest.raises(policy.PolicyProtocolError, match="映射"):
        policy.merge_and_dedupe_findings([], bad)
    with pytest.raises(policy.PolicyProtocolError, match="映射"):
        policy.evaluate_round(1, [], {}, bad)
    with pytest.raises(policy.PolicyProtocolError, match="映射"):
        policy.evaluate_round(1, [], bad)
    with pytest.raises(policy.PolicyProtocolError, match="已保留编号"):
        policy.evaluate_round(1, [], {}, reserved_ids=bad)


@pytest.mark.parametrize("bad", [None, {}, 123, object(), "\ud800"],
                         ids=["none", "mapping", "integer", "object", "surrogate"])
def test_policy_rejects_invalid_sequence_elements(bad: Any) -> None:
    with pytest.raises(policy.PolicyProtocolError, match="分级发现"):
        policy.merge_and_dedupe_findings([[bad]])
    with pytest.raises(policy.PolicyProtocolError, match="分级发现"):
        policy.evaluate_round(1, [bad], {})
    with pytest.raises(policy.PolicyProtocolError, match="分级发现"):
        policy.important_candidates([bad])
    with pytest.raises(policy.PolicyProtocolError, match="历史轮次"):
        policy.plan_round([bad], NEXT_HEAD, BASE_SHA, lambda *_: pytest.fail("无效轮次不应查询祖先"))


def test_plan_rejects_noncallable_ancestor_lookup() -> None:
    history = [policy.PriorRound(1, FIRST_HEAD, BASE_SHA, "PASS", (), {})]
    with pytest.raises(policy.PolicyProtocolError, match="祖先查询"):
        policy.plan_round(history, NEXT_HEAD, BASE_SHA, cast(Any, None))
