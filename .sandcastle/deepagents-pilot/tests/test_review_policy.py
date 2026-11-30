from dataclasses import replace

import pytest

from pilot1742 import review_policy as policy


def test_finder_preserves_levels_and_reads_all_field_shapes() -> None:
    findings = policy.parse_finder_findings("Sol", "PASS", [
        " - [重要] a.py:9 ｜ timeout | 断线 | 重试后失败 ",
        "* [细节] b.py:2 | 命名不清", "[原本就有] 旧行为", "补充说明", "[细节] c.py:2 |  | 失败",
    ])
    assert [(f.severity, f.location, f.category, f.scenario) for f in findings] == [
        ("重要", "a.py:9", "timeout", "断线 | 重试后失败"),
        ("细节", "b.py:2", "general", "命名不清"),
        ("原本就有", "", "general", "旧行为"),
        ("细节", "", "general", "补充说明"),
        ("细节", "c.py:2", "general", "失败"),
    ]
    assert policy.important_candidates(findings) == findings[:1]
    (finding,) = policy.parse_finder_findings("Sol", "BLOCK", ["- a.py | 缺少重试"])
    assert (finding.severity, finding.location, finding.category, finding.scenario) == (
        "重要", "", "general", "a.py | 缺少重试",
    )


@pytest.mark.parametrize(("verdict", "lines"), [
    ("BLOCK", []), ("BLOCK", ["  ", " - ", " * "]), ("FAILED", ["问题"]),
    ("PASS", ["[重要]  "]), ("BLOCK", ["[细节] | ｜ "]),
    ("BLOCK", ["[重要] a.py:10 | "]), ("BLOCK", ["[重要] a.py:10 | cat | "]),
])
def test_invalid_finder_output_cannot_clear_review(verdict: str, lines: list[str]) -> None:
    with pytest.raises(policy.PolicyProtocolError):
        policy.parse_finder_findings("Sol", verdict, lines)


@pytest.mark.parametrize("body", [
    "[细节] [重要] a.py:9 | 失败场景",
    "[细节] a.py:9 | [重要] 失败场景",
    "[细节] a.py:9 ｜ io | 说明 | * [原本就有] 旧行为",
    "[细节]\n[重要] a.py:9 | 失败场景",
    "[细节] 命名\n[重要] a.py:9 | 失败场景",
    "[细节] 命名\n  - [重要] a.py:9 | 失败场景",
    "[细节] 命名\n  * [原本就有] 旧行为",
])
def test_finder_rejects_nested_graded_records(body: str) -> None:
    with pytest.raises(policy.PolicyProtocolError, match="单条发现元素不得包含多条分级记录"):
        policy.parse_finder_findings("Sol", "PASS", [body])


def test_finder_keeps_multiline_scenario() -> None:
    (finding,) = policy.parse_finder_findings("Sol", "PASS", ["[重要] a.py:9 | 失败场景\n- 复现步骤"])
    assert finding.scenario == "失败场景\n- 复现步骤"


def test_merge_promotes_severity_and_assigns_stable_ids() -> None:
    sol = policy.parse_finder_findings("Sol", "PASS", ["[重要] a.py | IO | Disk full", "[重要] 另一条"])
    astra = policy.parse_finder_findings("Astra", "PASS", ["[细节] a.py | io | Disk\tfull", "[原本就有] 旧行为"])
    merged = policy.merge_and_dedupe_findings([sol, astra, sol])
    assert merged == policy.merge_and_dedupe_findings([astra, sol])
    assert [(f.id, f.severity, f.sources) for f in merged] == [
        ("F1", "重要", ("Sol",)), ("F2", "重要", ("Astra", "Sol")), ("F3", "原本就有", ("Astra",)),
    ]
    case_distinct = policy.parse_finder_findings("Sol", "PASS", [
        "[重要] a.py:9 | io | disk full", "[重要] A.py:9 | io | disk full",
    ])
    assert [f.location for f in policy.merge_and_dedupe_findings([case_distinct])] == ["A.py:9", "a.py:9"]


def test_fingerprint_preserves_meaningful_case_and_location_whitespace() -> None:
    fingerprint = policy.finding_fingerprint
    assert fingerprint("a|b", "c", "d") != fingerprint("a", "b|c", "d")
    assert fingerprint("src/my  file.py:9", "io", "Disk full") != fingerprint("src/my file.py:9", "io", "Disk full")
    assert fingerprint("a.py", "io", "env FOO missing") != fingerprint("a.py", "io", "env foo missing")
    assert fingerprint(" a.py ", "  Disk\tIO ", "Disk  full") == fingerprint("a.py", "disk io", "Disk\tfull")


def test_verifier_returns_exact_id_to_evidence_mapping() -> None:
    judgments = policy.parse_verifier_judgments(["F1", "F2"], ["[不成立] F2｜保护分支兜住", "[成立] F1：读取为空\n导致退出"])
    assert judgments == {"F1": policy.VerifiedJudgment("F1", "成立", "读取为空\n导致退出"),
                         "F2": policy.VerifiedJudgment("F2", "不成立", "保护分支兜住")}


@pytest.mark.parametrize("body", [
    "[不成立] F1 | [成立] F1 | 已复现",
    "[不成立] F1 | 理由；[成立] F1 | 已复现",
    "[不成立] F1 | - [成立] F2: 证据",
    "[不成立] F1 | * [成立] 缺少编号",
    "[不成立] F1 | 未复现\n[成立] F1 | 已复现",
    "[不成立] F1 | 未复现\n  - [成立] F2 | 已复现",
    "[成立] F1 | 已复现\n  * [不成立] F1 | 保护分支兜住",
    "[不成立] F1 |\n[成立] F1 | 已复现",
])
def test_verifier_rejects_nested_judgments(body: str) -> None:
    with pytest.raises(policy.PolicyProtocolError, match="核实证据不得嵌套另一条核实结论"):
        policy.parse_verifier_judgments(["F1"], [body])


def test_verifier_accepts_inline_status_mention_without_record() -> None:
    evidence = "保护分支在条件标为 [成立] 时仍会退出"
    judgments = policy.parse_verifier_judgments(["F1"], [f"[不成立] F1 | {evidence}"])
    assert judgments["F1"].evidence == evidence


@pytest.mark.parametrize("lines", [
    [], ["[成立] F2 | 新发现"], ["[成立] F1 | 证据", "[不成立] F1: 证据"],
    ["[成立] F1 |  "], ["[成立] F1 | 证据", "额外说明"],
])
def test_incomplete_or_invalid_verifier_output_fails_closed(lines: list[str]) -> None:
    with pytest.raises(policy.PolicyProtocolError):
        policy.parse_verifier_judgments(["F1"], lines)


@pytest.mark.parametrize("ids", [["F1", ""], ["F1", "F1"]])
def test_verifier_rejects_invalid_expected_ids(ids: list[str]) -> None:
    with pytest.raises(policy.PolicyProtocolError, match="待核实编号"):
        policy.parse_verifier_judgments(ids, ["[成立] F1 | 证据"])


def test_author_replies_keep_target_reason_and_original_line() -> None:
    comments = ["前言\n不修：保持兼容\n* [F2] 不修: 另票跟踪", "F3 不修： \n- F4 不修: 已有约束"]
    assert policy.parse_wontfix_replies(comments) == (
        policy.AuthorReply("", "保持兼容", "不修：保持兼容"),
        policy.AuthorReply("F2", "另票跟踪", "* [F2] 不修: 另票跟踪"),
        policy.AuthorReply("F4", "已有约束", "- F4 不修: 已有约束"),
    )


def test_first_round_starts_full_review() -> None:
    first = policy.plan_round([], "head", lambda *_: pytest.fail("首轮没有祖先可查"))
    assert first == policy.RoundPlan(1, None, (), frozenset(), ())


@pytest.mark.parametrize(("head", "history"), [
    (" ", ()), ("head", ((2, "base"),)), ("head", ((1, " "), (2, "base"))),
    ("head", ((1, "base"), (1, "next"))), ("head", ((2, "base"), (1, "next"))),
])
def test_plan_rejects_invalid_history(head: str, history: tuple[tuple[int, str], ...]) -> None:
    prior = [policy.PriorRound(number, sha, (), frozenset()) for number, sha in history]
    with pytest.raises(policy.PolicyProtocolError):
        policy.plan_round(prior, head, lambda *_: pytest.fail("无效历史不得查询祖先"))


@pytest.mark.parametrize(("head", "incremental"), [("next", "base"), ("rewrite", None), ("base", None)])
def test_followup_reviews_incrementally_only_on_strict_ancestry(head: str, incremental: str | None) -> None:
    important = policy.parse_finder_findings("Sol", "BLOCK", ["未修复项"])
    prior = policy.PriorRound(1, "base", important, frozenset({"already-posted"}))
    replies = (policy.AuthorReply("F1", "保持兼容", "F1 不修：保持兼容"),)
    plan = policy.plan_round([prior], head, lambda old, new: old == "base" and new != "rewrite", replies)
    assert plan == policy.RoundPlan(2, incremental, important, prior.posted_fingerprints, replies)
    later = policy.PriorRound(2, "later", (), frozenset({"another"}))
    plan = policy.plan_round([prior, later], "redo", lambda *_: False)
    assert plan == policy.RoundPlan(3, None, (), frozenset({"already-posted", "another"}), ())


@pytest.mark.parametrize(("round_number", "judgment", "verdict", "state"), [
    (1, None, "PASS", "success"), (4, "不成立", "PASS", "success"),
    (3, "成立", "BLOCK", "failure"), (4, "成立", "BLOCK_CONVERGENCE_CAP", "failure"),
])
def test_only_verified_important_blocks_and_posting_is_deduped(
    round_number: int, judgment: str | None, verdict: str, state: str,
) -> None:
    notes = ["[细节] 命名", "[原本就有] 旧行为"]
    lines = ["[重要] 失败场景", *notes] if judgment else notes
    findings = policy.merge_and_dedupe_findings([policy.parse_finder_findings("Sol", "PASS", lines)])
    verified = policy.parse_verifier_judgments(["F1"], [f"[{judgment}] F1 | 证据"]) if judgment else {}
    decision = policy.evaluate_round(round_number, findings, verified, {findings[0].fingerprint})
    assert (decision.verdict, decision.state) == (verdict, state)
    assert decision.confirmed_important == (findings[:1] if judgment == "成立" else ())
    assert [f.scenario for f in decision.non_blocking] == ["命名", "旧行为"]
    assert decision.new_to_post == findings[1:]
    if verdict == "BLOCK_CONVERGENCE_CAP":
        assert decision.description == policy.CONVERGENCE_CAP_MESSAGE == "已 3 轮未收敛，请重新考虑方案"
    if verdict == "BLOCK":
        assert decision.description == "1 条重要发现经核实成立（第 3 轮）"


def test_rejected_important_is_not_posted_and_can_be_confirmed_later() -> None:
    reported = policy.parse_finder_findings("Sol", "PASS", ["[重要] 失败场景", "[细节] 命名", "[原本就有] 旧行为"])
    findings = policy.merge_and_dedupe_findings([reported])
    important, *notes = findings
    rejected = policy.parse_verifier_judgments([important.id], [f"[不成立] {important.id} | 未复现"])
    first = policy.evaluate_round(1, findings, rejected)
    assert first.verdict == "PASS"
    assert first.new_to_post == tuple(notes)

    posted = {f.fingerprint for f in first.new_to_post}
    confirmed = policy.parse_verifier_judgments([important.id], [f"[成立] {important.id} | 已复现"])
    second = policy.evaluate_round(2, findings, confirmed, posted)
    assert second.verdict == "BLOCK"
    assert second.new_to_post == (important,)


@pytest.mark.parametrize(("number", "ids", "pairs"), [
    (0, (), ()), (1, ("F1",), ()), (1, ("",), (("", ""),)), (1, ("F1", "F1"), (("F1", "F1"),)),
    (1, ("F1",), (("F1", "F2"),)), (1, ("F1",), (("F1", "F1"), ("F2", "F2"))), (1, (), (("F1", "F1"),)),
])
def test_round_rejects_invalid_inputs(number: int, ids: tuple[str, ...], pairs: tuple[tuple[str, str], ...]) -> None:
    findings = policy.parse_finder_findings("Sol", "PASS", [f"[重要] 失败场景 {i}" for i in range(len(ids))])
    verified = {key: policy.VerifiedJudgment(fid, "不成立", "证据") for key, fid in pairs}
    with pytest.raises(policy.PolicyProtocolError):
        policy.evaluate_round(number, tuple(replace(f, id=fid) for f, fid in zip(findings, ids, strict=True)), verified)
