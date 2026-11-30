from collections.abc import Callable
from dataclasses import replace
from types import SimpleNamespace
from typing import Any, cast

import pytest

from pilot1742 import review_policy as policy


def test_finder_reads_graded_and_legacy_shapes() -> None:
    findings = policy.parse_finder_findings("Sol", "PASS", [
        " - [重要] a.py:9 ｜ timeout | 断线 | 重试后失败\n- 复现步骤 ",
        "* [细节] b.py:2 | 命名不清", "[原本就有] 旧行为", "补充说明", "[细节] c.py:2 |  | 失败",
    ])
    assert [(f.severity, f.location, f.category, f.scenario) for f in findings] == [
        ("重要", "a.py:9", "timeout", "断线 | 重试后失败\n- 复现步骤"), ("细节", "b.py:2", "general", "命名不清"),
        ("原本就有", "", "general", "旧行为"), ("细节", "", "general", "补充说明"), ("细节", "c.py:2", "general", "失败"),
    ]


@pytest.mark.parametrize(("model", "verdict", "lines"), [
    (" ", "PASS", []), ("Sol", "BLOCK", [" ", " - ", " * "]), ("Sol", "FAILED", ["问题"]),
    ("Sol", "PASS", ["[重要]  "]), ("Sol", "BLOCK", ["[细节] | ｜ "]), ("Sol", "BLOCK", ["[重要] a.py:10 | "]),
])
def test_finder_rejects_invalid_output(model: str, verdict: str, lines: list[str]) -> None:
    with pytest.raises(policy.PolicyProtocolError):
        policy.parse_finder_findings(model, verdict, lines)


@pytest.mark.parametrize("prefix", ["[细节] a.py:9 | io | 前缀", "- 旧格式前缀", "[细节]"])
@pytest.mark.parametrize("separator", ["", "；", ",", "|", " ", "\n  - "])
def test_finder_rejects_reserved_grade_after_record_start(prefix: str, separator: str) -> None:
    with pytest.raises(policy.PolicyProtocolError, match="单条发现元素不得包含多条分级记录"):
        policy.parse_finder_findings("Sol", "PASS", [f"{prefix}{separator}[重要] a.py:9 | 失败场景"])


def test_merge_keeps_strongest_grade_and_stable_ids() -> None:
    sol = policy.parse_finder_findings("Sol", "BLOCK", ["[重要] a.py | IO | Disk full", "另一个文件 | 缺少重试"])
    astra = policy.parse_finder_findings("Astra", "PASS", ["[细节]  a.py  |  IO  |  Disk full ", "[原本就有] 旧行为"])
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
    judgments = policy.parse_verifier_judgments(["F1", "F2"], ["[不成立] F2｜保护分支兜住", "[成立] F1：读取为空\n导致退出"])
    assert judgments == {"F1": policy.VerifiedJudgment("F1", "成立", "读取为空\n导致退出"),
                         "F2": policy.VerifiedJudgment("F2", "不成立", "保护分支兜住")}


@pytest.mark.parametrize("evidence", ["[成立] F1 | 已复现", "前缀[成立]后缀", "理由；[成立] F1 | 已复现",
                                      "理由,[不成立]尾", "理由 | [成立]尾", "理由 [成立] 尾", "理由\n  - [成立]尾"])
def test_verifier_rejects_reserved_status_anywhere_in_evidence(evidence: str) -> None:
    with pytest.raises(policy.PolicyProtocolError, match="核实证据不得嵌套另一条核实结论"):
        policy.parse_verifier_judgments(["F1"], [f"[不成立] F1 | {evidence}"])


@pytest.mark.parametrize(("ids", "lines", "error"), [
    (["F1"], [], "缺少核实结论"), (["F1"], ["[成立] F2 | 证据"], "未知或重复"), (["F1"], ["[成立] F1 |  "], "缺少证据"),
    (["F1"], ["[成立] F1 | 证据", "[不成立] F1: 证据"], "未知或重复"), (["F1"], ["额外说明"], "格式无效"),
    ([""], [], "待核实编号"), (["F1", "F1"], [], "待核实编号"), (["f1"], [], "待核实编号"), (["F1\n"], [], "待核实编号"),
])
def test_verifier_rejects_invalid_ids_and_incomplete_records(ids: list[str], lines: list[str], error: str) -> None:
    with pytest.raises(policy.PolicyProtocolError, match=error):
        policy.parse_verifier_judgments(ids, lines)


@pytest.mark.parametrize(("constructor", "args"), [
    (policy.VerifiedJudgment, ("F1", "不成立", "")), (policy.VerifiedJudgment, ("F1", "成立", " \n ")),
    (policy.VerifiedJudgment, ("F1", "未核实", "证据")), (policy.VerifiedJudgment, ("F1 ", "成立", "证据")),
    (policy.VerifiedJudgment, ("F1", "成立", "证据 [不成立] 后缀")), (policy.AuthorReply, ("F1", " ", "F1 不修：")),
    (policy.PriorRound, (0, "base", (), frozenset())), (policy.PriorRound, (1, " ", (), frozenset())),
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


def test_plan_uses_latest_strict_ancestor_and_preserves_history() -> None:
    def never_lookup(*_: str) -> bool:
        pytest.fail("不应查询祖先")
    assert policy.plan_round([], "head", never_lookup) == policy.RoundPlan(1, None, (), frozenset(), ())
    open_important = policy.parse_finder_findings("Sol", "BLOCK", ["未修复项"])
    history = [policy.PriorRound(1, "base", (), frozenset({"old"})), policy.PriorRound(2, "later", open_important, frozenset({"new"}))]
    replies = policy.parse_wontfix_replies(["F1 不修：保持兼容"])
    for head, lookup, base in [("next", lambda old, new: (old, new) == ("later", "next"), "later"),
                              ("rewrite", lambda *_: False, None), ("later", never_lookup, None)]:
        assert policy.plan_round(history, head, lookup, replies) == policy.RoundPlan(3, base, open_important, frozenset({"old", "new"}), replies)


@pytest.mark.parametrize(("head", "numbers"), [(" ", ()), ("head", (2,)), ("head", (1, 1)), ("head", (2, 1))])
def test_plan_rejects_invalid_history(head: str, numbers: tuple[int, ...]) -> None:
    with pytest.raises(policy.PolicyProtocolError):
        policy.plan_round([policy.PriorRound(n, "base", (), frozenset()) for n in numbers], head, lambda *_: pytest.fail("无效历史"))


def test_round_blocks_only_confirmed_important_and_posts_each_finding_once() -> None:
    raw = policy.parse_finder_findings("Sol", "PASS", ["[重要] 失败场景", "[细节] 命名", "[原本就有] 旧行为"])
    important, detail, existing = findings = policy.merge_and_dedupe_findings([raw])
    rejected = {"F1": policy.VerifiedJudgment("F1", "不成立", "未复现")}
    first = policy.evaluate_round(1, findings, rejected, {detail.fingerprint})
    assert (first.verdict, first.state, first.confirmed_important, first.new_to_post) == ("PASS", "success", (), (existing,))
    assert first.non_blocking == (detail, existing)
    confirmed = {"F1": policy.VerifiedJudgment("F1", "成立", "已复现")}
    last = policy.evaluate_round(3, findings, confirmed, {detail.fingerprint, existing.fingerprint})
    assert (last.verdict, last.state, last.confirmed_important, last.new_to_post) == ("BLOCK", "failure", (important,), (important,))
    capped = policy.evaluate_round(4, findings, confirmed, {f.fingerprint for f in findings})
    assert (capped.verdict, capped.description, capped.new_to_post) == ("BLOCK_CONVERGENCE_CAP", "已 3 轮未收敛，请重新考虑方案", ())


@pytest.mark.parametrize(("number", "ids", "pairs"), [
    (0, (), ()), (1, ("F1",), ()), (1, ("",), ()), (1, ("F1", "F1"), (("F1", "F1"),)),
    (1, ("F1",), (("F1", "F2"),)), (1, (), (("F1", "F1"),)), (1, ("F1",), (("F1", None),)),
])
def test_round_requires_valid_judgments(number: int, ids: tuple[str, ...], pairs: tuple[tuple[str, str | None], ...]) -> None:
    raw = policy.parse_finder_findings("Sol", "PASS", [f"[重要] 失败场景 {i}" for i in range(len(ids))])
    findings = tuple(replace(f, id=fid) for f, fid in zip(raw, ids, strict=True))
    fake = cast(policy.VerifiedJudgment, SimpleNamespace(finding_id="F1", status="不成立", evidence=""))
    verified = {key: policy.VerifiedJudgment(fid, "不成立", "证据") if fid else fake for key, fid in pairs}
    with pytest.raises(policy.PolicyProtocolError):
        policy.evaluate_round(number, findings, verified)
