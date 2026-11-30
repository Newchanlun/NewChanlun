import json
from dataclasses import FrozenInstanceError, replace
from hashlib import sha256

import pytest

from pilot1742.review_policy import (
    CONVERGENCE_CAP_MESSAGE,
    MAX_CONVERGENCE_ROUNDS,
    GradedFinding,
    PolicyProtocolError,
    PriorRound,
    RoundDecision,
    RoundPlan,
    VerifiedJudgment,
    evaluate_round,
    finding_fingerprint,
    important_candidates,
    merge_and_dedupe_findings,
    parse_finder_findings,
    parse_verifier_judgments,
    plan_round,
)

BASE = "0" * 40
HEADS = ("a" * 40, "b" * 40, "c" * 40, "d" * 40, "e" * 40)
FINDER_FIELDS = {
    "severity": "重要", "location": "a.py:10", "category": "边界", "scenario": "空输入时抛异常",
}
JUDGMENT_FIELDS = {"finding_id": "F1", "status": "成立", "evidence": "空输入走到索引访问"}


def _finding(location="a.py:10", severity="重要", model="astra-a"):
    payload = {**FINDER_FIELDS, "location": location, "severity": severity}
    return parse_finder_findings(model, "BLOCK", [json.dumps(payload)])[0]


def _judgments(findings, status="成立"):
    important = important_candidates(findings)
    ids = [f.id for f in important]
    return parse_verifier_judgments(ids, [
        json.dumps({**JUDGMENT_FIELDS, "finding_id": fid, "status": status}) for fid in ids
    ])


def _unexpected_ancestor(*_):
    pytest.fail("本次不应查询祖先关系")


def _plan(history=(), is_strict_ancestor=lambda *_: True):
    return plan_round(history, HEADS[len(history)], BASE, is_strict_ancestor)


def _record(history, decision):
    return PriorRound(len(history) + 1, HEADS[len(history)], BASE, decision.verdict,
                      decision.confirmed_important, decision.known_ids)


@pytest.mark.parametrize("verdict", ["PASS", "BLOCK"])
@pytest.mark.parametrize("raw", [
    "[]", '[{"severity":"重要"}]', "null", "true", "false", "123", '"text"',
    "NaN", "Infinity", "-Infinity", "[NaN]",
])
def test_non_object_json_is_never_legacy_text(verdict, raw):
    with pytest.raises(PolicyProtocolError, match="结构化发现必须是 JSON 对象"):
        parse_finder_findings("astra-a", verdict, [raw])


@pytest.mark.parametrize("raw", [
    "  [P1] a.py:10 空指针  ", "NaN 输入导致计算结果错误", "Infinity 溢出", "-Infinity 边界未拦截",
])
def test_only_block_accepts_legacy_text_as_important(raw):
    finding, = parse_finder_findings("astra-a", "BLOCK", [raw])
    assert (finding.id, finding.severity, finding.location, finding.category) == ("", "重要", "", "general")
    assert (finding.scenario, finding.raw, finding.sources) == (raw.strip(), raw, ("astra-a",))
    with pytest.raises(PolicyProtocolError, match="PASS 发现必须使用结构化 JSON 对象"):
        parse_finder_findings("astra-a", "PASS", [raw])


def test_structured_pass_normalizes_whitespace_and_empty_category():
    raw = json.dumps({**FINDER_FIELDS, "location": " a.py:10 ", "category": " ", "scenario": " 空输入时抛异常 "})
    finding, = parse_finder_findings("astra-b", "PASS", [" " + raw])
    assert (finding.location, finding.category, finding.scenario) == ("a.py:10", "general", "空输入时抛异常")
    assert finding.raw == " " + raw
    assert finding.sources == ("astra-b",)
    assert parse_finder_findings("astra-b", "PASS", []) == ()


@pytest.mark.parametrize("raw", [
    "{", "{}",
    '{"severity":"重要",' + json.dumps(FINDER_FIELDS)[1:],
    json.dumps({**FINDER_FIELDS, "other": ""}),
    json.dumps({k: v for k, v in FINDER_FIELDS.items() if k != "category"}),
    json.dumps({**FINDER_FIELDS, "severity": "未知"}),
    json.dumps({**FINDER_FIELDS, "scenario": "  "}),
    json.dumps({**FINDER_FIELDS, "scenario": "\ud800"}),
    json.dumps({**FINDER_FIELDS, "location": 1}),
    json.dumps({**FINDER_FIELDS, "location": float("nan")}),
    "\ud800", "", " ",
])
def test_finder_rejects_bad_entries_instead_of_falling_back(raw):
    with pytest.raises(PolicyProtocolError):
        parse_finder_findings("astra-a", "BLOCK", [raw])


def test_block_requires_findings():
    with pytest.raises(PolicyProtocolError, match="BLOCK 结论缺少具体发现"):
        parse_finder_findings("astra-a", "BLOCK", [])


def test_fingerprint_uses_full_compact_unicode_json_of_three_fields():
    fingerprint = finding_fingerprint(" 文件.py:1 ", " ", ' 场景|引号" ')
    expected_payload = '["文件.py:1","general","场景|引号\\""]'
    assert fingerprint == sha256(expected_payload.encode("utf-8")).hexdigest()
    assert fingerprint == finding_fingerprint("文件.py:1", "general", '场景|引号"')
    assert finding_fingerprint("a|b", "", "c") != finding_fingerprint("a", "", "b|c")


def test_merge_picks_strongest_finding_and_has_order_independent_sources_and_ids():
    detail = replace(_finding(severity="细节", model="astra-b"), id="F3")
    important = _finding()
    preexisting = _finding("b.py:20", severity="原本就有")
    merged = merge_and_dedupe_findings([[detail, preexisting], [important, important]], {"historical": "F7"})
    assert merged == merge_and_dedupe_findings([[important, important], [preexisting, detail]], {"historical": "F7"})
    assert merged == (
        replace(important, id="F3", sources=("astra-a", "astra-b")),
        replace(preexisting, id="F8"),
    )
    assert important_candidates(merged) == (merged[0],)


@pytest.mark.parametrize(("old_severity", "status"), [
    ("细节", "成立"),
    ("原本就有", "成立"),
    ("重要", "不成立"),
])
def test_pass_preserves_ids_even_if_finding_did_not_block(old_severity, status):
    history = []
    plan = _plan(history)
    old = _finding("z.py:10", old_severity)
    merged = merge_and_dedupe_findings([[old]], plan.known_ids)
    first = evaluate_round(plan, merged, _judgments(merged, status))
    assert (first.verdict, first.state, first.description) == ("PASS", "success", "无核实成立的重要发现")
    assert not first.confirmed_important
    assert first.non_blocking == (() if old_severity == "重要" else merged)
    assert first.known_ids == {old.fingerprint: "F1"}
    history.append(_record(history, first))

    plan = _plan(history)
    new = _finding()
    merged = merge_and_dedupe_findings([[new]], plan.known_ids)
    assert merged == (replace(new, id="F2"),)
    assert plan.round_number == 1
    second = evaluate_round(plan, merged, _judgments(merged))
    assert second.known_ids == {old.fingerprint: "F1", new.fingerprint: "F2"}


def test_three_blocks_then_fourth_round_hits_cap_with_stable_ids():
    assert MAX_CONVERGENCE_ROUNDS == 4
    history = []
    old = _finding("z.py:10")
    new = _finding("a.py:20")
    for number in range(1, 5):
        plan = _plan(history)
        assert plan.round_number == number
        fresh = (old,) if number == 1 else (new,) if number == 2 else ()
        merged = merge_and_dedupe_findings([plan.open_important, fresh], plan.known_ids)
        expected_ids = ("F1",) if number == 1 else ("F2", "F1")
        assert tuple(f.id for f in merged) == expected_ids
        decision = evaluate_round(plan, merged, _judgments(merged))
        assert decision.confirmed_important == merged
        assert decision.known_ids[old.fingerprint] == "F1"
        assert decision.state == "failure"
        if number < 4:
            assert decision.verdict == "BLOCK"
            assert decision.description == f"{len(merged)} 条重要发现经核实成立（第 {number} 轮）"
        else:
            assert decision.verdict == "BLOCK_CONVERGENCE_CAP"
            assert decision.description == CONVERGENCE_CAP_MESSAGE == "已 3 轮未收敛，请重新考虑方案"
        history.append(_record(history, decision))


def test_round_streak_resets_after_pass_without_resetting_ids():
    history = []
    for status in ("成立", "成立", "不成立", "成立"):
        plan = _plan(history)
        merged = merge_and_dedupe_findings([plan.open_important, (_finding(),)], plan.known_ids)
        decision = evaluate_round(plan, merged, _judgments(merged, status))
        history.append(_record(history, decision))
    assert [prior.verdict for prior in history] == ["BLOCK", "BLOCK", "PASS", "BLOCK"]
    assert _plan(history).round_number == 2


def test_incremental_round_must_reverify_open_important_even_with_no_new_findings():
    old = replace(_finding(), id="F1")
    plan = _plan([PriorRound(1, HEADS[0], BASE, "BLOCK", (old,), {old.fingerprint: old.id})])
    assert plan.incremental_from == HEADS[0]
    with pytest.raises(PolicyProtocolError, match="必须保留原编号并进入本轮核实"):
        evaluate_round(plan, (), {})
    with pytest.raises(PolicyProtocolError, match="必须保留原编号并进入本轮核实"):
        evaluate_round(plan, (replace(old, severity="细节"),), {})
    with pytest.raises(PolicyProtocolError):
        evaluate_round(plan, (replace(old, id="F2"),), _judgments((replace(old, id="F2"),)))

    merged = merge_and_dedupe_findings([plan.open_important, ()], plan.known_ids)
    with pytest.raises(PolicyProtocolError, match="必须逐条对应"):
        evaluate_round(plan, merged, {})
    decision = evaluate_round(plan, merged, _judgments(merged, "不成立"))
    assert decision.verdict == "PASS"
    assert decision.confirmed_important == decision.non_blocking == ()
    assert decision.verified["F1"].status == "不成立"
    assert decision.known_ids == plan.known_ids


@pytest.mark.parametrize("expected", [[{"id": "F1"}], [["F1"]], [None], [123], ["F1\ud800"], ["F1", "F1"],
                                      ["F01"], ["F1２"], ["F12345678901"]])
def test_verifier_validates_ids_before_hashing(expected):
    with pytest.raises(PolicyProtocolError):
        parse_verifier_judgments(expected, [])


@pytest.mark.parametrize("raws", [
    [], ["[]"], [json.dumps({**JUDGMENT_FIELDS, "finding_id": "F2"})],
    [json.dumps(JUDGMENT_FIELDS)] * 2,
    ['{"status":"不成立",' + json.dumps(JUDGMENT_FIELDS)[1:]],
    [json.dumps({**JUDGMENT_FIELDS, "extra": "x"})],
    [json.dumps({k: v for k, v in JUDGMENT_FIELDS.items() if k != "evidence"})],
    [json.dumps({**JUDGMENT_FIELDS, "evidence": "  "})],
    [json.dumps({**JUDGMENT_FIELDS, "evidence": "\ud800"})],
    [json.dumps({**JUDGMENT_FIELDS, "status": "未知"})],
])
def test_verifier_requires_one_valid_judgment_per_expected_id(raws):
    with pytest.raises(PolicyProtocolError):
        parse_verifier_judgments(["F1"], raws)


def test_frozen_records_snapshot_mutable_inputs():
    source = ["astra-a"]
    finding = replace(_finding(), id="F1", sources=source)
    source.append("astra-b")
    assert finding.sources == ("astra-a",)
    with pytest.raises(TypeError):
        finding.sources[0] = "astra-b"
    with pytest.raises(FrozenInstanceError):
        finding.id = "F2"

    open_findings = [finding]
    known = {finding.fingerprint: "F1"}
    prior = PriorRound(1, HEADS[0], BASE, "BLOCK", open_findings, known)
    plan = RoundPlan(2, HEADS[0], open_findings, known)
    verified = _judgments((finding,))
    decision = evaluate_round(plan, (finding,), verified)
    open_findings.clear()
    known.clear()
    verified.clear()
    for record in (prior, plan):
        assert record.open_important == (finding,)
        with pytest.raises(TypeError):
            record.open_important[0] = finding
    for record in (prior, plan, decision):
        assert record.known_ids == {finding.fingerprint: "F1"}
        with pytest.raises(TypeError):
            record.known_ids[finding.fingerprint] = "F2"
    assert decision.verified["F1"].status == "成立"
    with pytest.raises(TypeError):
        decision.verified["F2"] = decision.verified["F1"]
    with pytest.raises(FrozenInstanceError):
        decision.verified["F1"].evidence = "被改写"
    with pytest.raises(FrozenInstanceError):
        decision.verdict = "PASS"


@pytest.mark.parametrize("bad", ["text", b"text", bytearray(b"text"), {"a": "b"}, {"a"}, None])
def test_sequence_boundaries_reject_non_sequences(bad):
    empty = _plan()
    for call in (
        lambda: parse_finder_findings("astra-a", "BLOCK", bad),
        lambda: replace(_finding(), sources=bad),
        lambda: merge_and_dedupe_findings(bad),
        lambda: merge_and_dedupe_findings([bad]),
        lambda: parse_verifier_judgments(bad, []),
        lambda: parse_verifier_judgments([], bad),
        lambda: important_candidates(bad),
        lambda: plan_round(bad, HEADS[0], BASE, _unexpected_ancestor),
        lambda: replace(empty, open_important=bad),
        lambda: PriorRound(1, HEADS[0], BASE, "PASS", bad, {}),
        lambda: evaluate_round(empty, bad, {}),
    ):
        with pytest.raises(PolicyProtocolError):
            call()


@pytest.mark.parametrize("bad", ["F1", b"F1", [("known", "F1")], None])
def test_mapping_boundaries_reject_non_mappings(bad):
    plan = _plan()
    for call in (
        lambda: merge_and_dedupe_findings([], bad),
        lambda: replace(plan, known_ids=bad),
        lambda: PriorRound(1, HEADS[0], BASE, "PASS", (), bad),
        lambda: evaluate_round(plan, (), bad),
        lambda: RoundDecision("PASS", "success", "无发现", (), (), bad, {}),
        lambda: RoundDecision("PASS", "success", "无发现", (), (), {}, bad),
    ):
        with pytest.raises(PolicyProtocolError):
            call()


def test_invalid_element_types_fail_as_protocol_errors():
    plan = _plan()
    for call in (
        lambda: parse_finder_findings("astra-a", "BLOCK", [None]),
        lambda: parse_finder_findings(None, "BLOCK", []),
        lambda: parse_finder_findings(" ", "PASS", []),
        lambda: parse_finder_findings("astra-a", [], []),
        lambda: parse_verifier_judgments([], [None]),
        lambda: replace(_finding(), sources=(None,)),
        lambda: merge_and_dedupe_findings([[{}]]),
        lambda: important_candidates([{}]),
        lambda: _plan([{}]),
        lambda: replace(plan, open_important=({},)),
        lambda: evaluate_round(plan, ({},), {}),
        lambda: evaluate_round(1, (), {}),
    ):
        with pytest.raises(PolicyProtocolError):
            call()


@pytest.mark.parametrize("bad_fields", [
    {"id": "F0"}, {"id": "F１"}, {"severity": "未知"}, {"location": None},
    {"category": "\ud800"}, {"scenario": " "}, {"raw": "\ud800"}, {"sources": ()},
    {"sources": (" ",)}, {"fingerprint": "wrong"},
])
def test_finding_constructor_preserves_identity_and_shape(bad_fields):
    assert isinstance(_finding(), GradedFinding)
    with pytest.raises(PolicyProtocolError):
        replace(_finding(), **bad_fields)


@pytest.mark.parametrize("known_ids", [
    {" ": "F1"}, {"fp": "F1\ud800"}, {"\ud800": "F1"}, {"fp": "F01"},
    {"fp": []}, {None: "F1"}, {"a": "F1", "b": "F1"},
])
def test_known_ids_are_valid_strings_and_bijective(known_ids):
    with pytest.raises(PolicyProtocolError):
        merge_and_dedupe_findings([], known_ids)
    with pytest.raises(PolicyProtocolError):
        PriorRound(1, HEADS[0], BASE, "PASS", (), known_ids)


@pytest.mark.parametrize("next_ids", [{"first": "F2"}, {"second": "F1"}])
def test_historical_ids_cannot_be_reassigned(next_ids):
    history = [
        PriorRound(1, HEADS[0], BASE, "PASS", (), {"first": "F1"}),
        PriorRound(2, HEADS[1], BASE, "PASS", (), next_ids),
    ]
    with pytest.raises(PolicyProtocolError, match="冲突"):
        _plan(history, _unexpected_ancestor)


def test_historical_ids_are_unioned_even_when_latest_record_omits_old_ids():
    history = [
        PriorRound(1, HEADS[0], BASE, "PASS", (), {"first": "F1"}),
        PriorRound(2, HEADS[1], BASE, "PASS", (), {"second": "F2"}),
    ]
    assert _plan(history).known_ids == {"first": "F1", "second": "F2"}


def test_numbering_rejects_collisions_and_exhaustion():
    first, second = replace(_finding(), id="F1"), _finding("b.py:20")
    with pytest.raises(PolicyProtocolError, match="冲突"):
        merge_and_dedupe_findings([[first]], {first.fingerprint: "F2"})
    with pytest.raises(PolicyProtocolError, match="冲突"):
        merge_and_dedupe_findings([[first, replace(second, id="F1")]])
    with pytest.raises(PolicyProtocolError):
        merge_and_dedupe_findings([[second]], {first.fingerprint: "F9999999999"})


def test_evaluation_requires_numbered_deduplicated_findings_and_exact_judgments():
    finding = replace(_finding(), id="F1")
    plan = RoundPlan(1, None, (), {finding.fingerprint: finding.id})
    unnumbered = _finding("b.py:20", "细节")
    for merged in ((unnumbered,), (finding, finding), (replace(unnumbered, id="F1"),)):
        with pytest.raises(PolicyProtocolError):
            evaluate_round(plan, merged, {})
    good = _judgments((finding,))
    for verified in ({1: good["F1"]}, {"F1": {}}, {"F1": VerifiedJudgment("F2", "成立", "证据")},
                     {**good, "F2": VerifiedJudgment("F2", "成立", "证据")}):
        with pytest.raises(PolicyProtocolError, match="必须逐条对应"):
            evaluate_round(plan, (finding,), verified)


def test_open_important_must_be_unique_numbered_and_agree_with_known_ids():
    numbered = replace(_finding(), id="F1")
    known = {numbered.fingerprint: "F1"}
    for findings, mapping in (
        ((replace(numbered, id=""),), known), ((replace(numbered, severity="细节"),), known),
        ((numbered, numbered), known), ((numbered,), {}), ((numbered,), {numbered.fingerprint: "F2"}),
    ):
        with pytest.raises(PolicyProtocolError):
            PriorRound(1, HEADS[0], BASE, "BLOCK", findings, mapping)
        with pytest.raises(PolicyProtocolError):
            RoundPlan(2, HEADS[0], findings, mapping)
    with pytest.raises(PolicyProtocolError):
        PriorRound(1, HEADS[0], BASE, "PASS", (numbered,), known)
    for verdict in ("BLOCK", "BLOCK_CONVERGENCE_CAP"):
        with pytest.raises(PolicyProtocolError):
            PriorRound(1, HEADS[0], BASE, verdict, (), known)


def test_incremental_requires_same_base_distinct_heads_and_strict_ancestry():
    history = [PriorRound(1, HEADS[0], BASE, "PASS", (), {})]

    def is_strict_ancestor(old, new):
        assert (old, new) == (HEADS[0], HEADS[1])
        return True

    assert _plan(history, is_strict_ancestor).incremental_from == HEADS[0]
    assert _plan(history, lambda *_: False).incremental_from is None
    assert plan_round(history, HEADS[1], "1" * 40, _unexpected_ancestor).incremental_from is None
    assert plan_round(history, HEADS[0], BASE, _unexpected_ancestor).incremental_from is None
    assert _plan((), _unexpected_ancestor) == RoundPlan(1, None, (), {})


@pytest.mark.parametrize("result", [1, 0, "true", None])
def test_incremental_rejects_non_boolean_ancestor_result(result):
    history = [PriorRound(1, HEADS[0], BASE, "PASS", (), {})]
    with pytest.raises(PolicyProtocolError, match="祖先查询必须返回布尔值"):
        _plan(history, lambda *_: result)


@pytest.mark.parametrize("bad_sha", ["a" * 39, "x" * 40, "A" * 40, "a" * 39 + "\ud800", None])
def test_invalid_sha_is_rejected_before_ancestry_query(bad_sha):
    history = [PriorRound(1, HEADS[0], BASE, "PASS", (), {})]
    for head, base in ((bad_sha, BASE), (HEADS[1], bad_sha)):
        with pytest.raises(PolicyProtocolError):
            plan_round(history, head, base, _unexpected_ancestor)
        with pytest.raises(PolicyProtocolError):
            PriorRound(1, head, base, "PASS", (), {})
    if bad_sha is not None:
        with pytest.raises(PolicyProtocolError):
            RoundPlan(1, bad_sha, (), {})


@pytest.mark.parametrize("number", [True, 0, -1, 1.0])
def test_round_numbers_are_positive_integers(number):
    with pytest.raises(PolicyProtocolError):
        RoundPlan(number, None, (), {})
    with pytest.raises(PolicyProtocolError):
        PriorRound(number, HEADS[0], BASE, "PASS", (), {})


def test_history_must_start_at_one_with_no_gaps():
    first = PriorRound(1, HEADS[0], BASE, "PASS", (), {})
    third = PriorRound(3, HEADS[1], BASE, "PASS", (), {})
    for history in ([third], [first, third], [first, first]):
        with pytest.raises(PolicyProtocolError, match="从 1 连续编号"):
            _plan(history, _unexpected_ancestor)
