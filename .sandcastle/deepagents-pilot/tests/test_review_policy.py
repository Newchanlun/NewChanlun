import json
from collections.abc import Callable
from dataclasses import replace
from types import SimpleNamespace
from typing import Any, cast

import pytest

from pilot1742 import review_policy as policy


def _finding(severity: str, scenario: str, location: str = "", category: str = "general") -> str:
    return json.dumps(dict(severity=severity, location=location, category=category, scenario=scenario), ensure_ascii=False)


def _judgment(finding_id: str, status: str, evidence: str) -> str:
    return json.dumps(dict(finding_id=finding_id, status=status, evidence=evidence), ensure_ascii=False)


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


def test_verifier_maps_exact_ids_to_evidence() -> None:
    evidence = '读到 [重要] | 输出 [成立]；实际值是 "[不成立]"\n导致退出'
    judgments = policy.parse_verifier_judgments(
        ["F1", "F2"], [_judgment("F2", "不成立", "保护分支兜住"), _judgment("F1", "成立", f"  {evidence}\n")],
    )
    assert judgments == {"F1": policy.VerifiedJudgment("F1", "成立", evidence),
                         "F2": policy.VerifiedJudgment("F2", "不成立", "保护分支兜住")}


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


@pytest.mark.parametrize(("constructor", "args"), [
    (policy.VerifiedJudgment, ("F1", "不成立", "")), (policy.VerifiedJudgment, ("F1", "成立", " \n ")),
    (policy.VerifiedJudgment, ("F1", "未核实", "证据")), (policy.VerifiedJudgment, ("F1 ", "成立", "证据")),
    (policy.AuthorReply, ("F1", " ", "F1 不修：")),
    (policy.PriorRound, (0, "base", (), {})), (policy.PriorRound, (1, " ", (), {})),
])
def test_domain_constructors_reject_invalid_fields(constructor: Callable[..., object], args: tuple[object, ...]) -> None:
    with pytest.raises(policy.PolicyProtocolError):
        constructor(*args)


@pytest.mark.parametrize("invalid", [
    {"id": "bad"}, {"severity": "高"}, {"scenario": " "}, {"sources": ()}, {"sources": ("Sol", " ")}, {"fingerprint": "伪造"},
])
def test_finding_constructor_rejects_invalid_fields(invalid: dict[str, Any]) -> None:
    fields = dict(id="", severity="重要", location="", category="general", scenario="问题", raw="问题",
                  sources=("Sol",), fingerprint=policy.finding_fingerprint("", "general", "问题"))
    with pytest.raises(policy.PolicyProtocolError):
        policy.GradedFinding(**(fields | invalid))


def test_author_replies_keep_target_reason_and_original_line() -> None:
    assert policy.parse_wontfix_replies(["前言\n不修：保持兼容\n* [F2] 不修: 另票跟踪", "F3 不修： \n- F4 不修: 已有约束"]) == (
        policy.AuthorReply("", "保持兼容", "不修：保持兼容"), policy.AuthorReply("F2", "另票跟踪", "* [F2] 不修: 另票跟踪"),
        policy.AuthorReply("F4", "已有约束", "- F4 不修: 已有约束"),
    )


def test_author_replies_skip_markdown_fences() -> None:
    comments = [
        "   ````text\nF1 不修：反引号示例\n```\nF1 不修：围栏太短\n~~~~\nF1 不修：字符不同\n"
        "```` trailing\nF1 不修：关闭行有文字\n    ````\nF1 不修：关闭行缩进过多\n  `````\t \nF2 不修：真实回复",
        " ~~~markdown\nF1 不修：波浪号示例\n   ~~~\nF3 不修：另一条真实回复",
        "```\nF1 不修：未关闭围栏",
        "F4 不修：新评论不继承围栏",
    ]
    assert policy.parse_wontfix_replies(comments) == (
        policy.AuthorReply("F2", "真实回复", "F2 不修：真实回复"),
        policy.AuthorReply("F3", "另一条真实回复", "F3 不修：另一条真实回复"),
        policy.AuthorReply("F4", "新评论不继承围栏", "F4 不修：新评论不继承围栏"),
    )


def test_plan_uses_latest_strict_ancestor_and_preserves_history() -> None:
    def never_lookup(*_: str) -> bool:
        pytest.fail("不应查询祖先")
    assert policy.plan_round([], "head", never_lookup) == policy.RoundPlan(1, None, (), {}, ())
    open_important = policy.parse_finder_findings("Sol", "BLOCK", ["未修复项"])
    history = [policy.PriorRound(1, "base", (), {"old": "F1"}), policy.PriorRound(2, "later", open_important, {"old": "F1", "new": "F2"})]
    replies = policy.parse_wontfix_replies(["F1 不修：保持兼容"])
    for head, lookup, base in [("next", lambda old, new: (old, new) == ("later", "next"), "later"),
                              ("rewrite", lambda *_: False, None), ("later", never_lookup, None)]:
        assert policy.plan_round(history, head, lookup, replies) == policy.RoundPlan(
            3, base, open_important, {"old": "F1", "new": "F2"}, replies,
        )


@pytest.mark.parametrize(("head", "numbers"), [(" ", ()), ("head", (2,)), ("head", (1, 1)), ("head", (2, 1))])
def test_plan_rejects_invalid_history(head: str, numbers: tuple[int, ...]) -> None:
    with pytest.raises(policy.PolicyProtocolError):
        policy.plan_round([policy.PriorRound(n, "base", (), {}) for n in numbers], head, lambda *_: pytest.fail("无效历史"))


@pytest.mark.parametrize("ids", [{" ": "F1"}, {"a": "f1"}, {"a": "F1\n"}, {"a": "F1", "b": "F1"}])
def test_posted_ids_reject_invalid_fingerprints_and_ids(ids: dict[str, str]) -> None:
    with pytest.raises(policy.PolicyProtocolError):
        policy.PriorRound(1, "head", (), ids)
    with pytest.raises(policy.PolicyProtocolError):
        policy.merge_and_dedupe_findings([], ids)


@pytest.mark.parametrize("second_ids", [{"old": "F2"}, {"new": "F1"}])
def test_plan_rejects_conflicting_history_ids(second_ids: dict[str, str]) -> None:
    history = [policy.PriorRound(1, "base", (), {"old": "F1"}), policy.PriorRound(2, "later", (), second_ids)]
    with pytest.raises(policy.PolicyProtocolError):
        policy.plan_round(history, "later", lambda *_: False)


def test_posted_ids_stay_stable_across_rounds_and_are_never_reused() -> None:
    z, a, b = policy.parse_finder_findings("Sol", "BLOCK", [
        _finding("重要", "旧故障", "z.py"), _finding("重要", "新故障", "a.py"), _finding("细节", "命名", "b.py"),
    ])

    (first_z,) = first_findings = policy.merge_and_dedupe_findings([(z,)])
    first = policy.evaluate_round(1, first_findings, {"F1": policy.VerifiedJudgment("F1", "成立", "已复现")})
    assert first_z.id == "F1"
    assert first.new_to_post == (first_z,)
    assert first.updated_posted_ids == {z.fingerprint: "F1"}

    replies = policy.parse_wontfix_replies(["F1 不修：保持兼容"])
    plan = policy.plan_round([policy.PriorRound(1, "base", first.confirmed_important, first.updated_posted_ids)],
                             "next", lambda *_: True, replies)
    second_a, second_z = second_findings = policy.merge_and_dedupe_findings([plan.open_important, (a,)], plan.posted_ids)
    second = policy.evaluate_round(2, second_findings, {
        "F1": policy.VerifiedJudgment("F1", "成立", "仍可复现"),
        "F2": policy.VerifiedJudgment("F2", "成立", "新增复现"),
    }, plan.posted_ids)
    assert [(f.location, f.id) for f in second_findings] == [("a.py", "F2"), ("z.py", "F1")]
    assert plan.author_replies[0].target == second_z.id
    assert second.new_to_post == (second_a,)
    assert second.updated_posted_ids == {z.fingerprint: "F1", a.fingerprint: "F2"}

    (third_b,) = third_findings = policy.merge_and_dedupe_findings([(b,)], second.updated_posted_ids)
    third = policy.evaluate_round(3, third_findings, {}, second.updated_posted_ids)
    assert third_b.id == "F3"
    assert third.updated_posted_ids == {z.fingerprint: "F1", a.fingerprint: "F2", b.fingerprint: "F3"}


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
    (0, (), ()), (1, ("F1",), ()), (1, ("",), ()), (1, ("F1", "F1"), (("F1", "F1"),)),
    (1, ("F1",), (("F1", "F2"),)), (1, (), (("F1", "F1"),)), (1, ("F1",), (("F1", None),)),
])
def test_round_requires_valid_judgments(number: int, ids: tuple[str, ...], pairs: tuple[tuple[str, str | None], ...]) -> None:
    raw = policy.parse_finder_findings("Sol", "PASS", [_finding("重要", f"失败场景 {i}") for i in range(len(ids))])
    findings = tuple(replace(f, id=fid) for f, fid in zip(raw, ids, strict=True))
    fake = cast(policy.VerifiedJudgment, SimpleNamespace(finding_id="F1", status="不成立", evidence=""))
    verified = {key: policy.VerifiedJudgment(fid, "不成立", "证据") if fid else fake for key, fid in pairs}
    with pytest.raises(policy.PolicyProtocolError):
        policy.evaluate_round(number, findings, verified)
