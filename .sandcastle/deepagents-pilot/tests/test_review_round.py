"""#1928：通过真实宿主入口、隔离监督替身和本地 Git 快照验证单轮裁决。"""
import ast
import json
import os
import shlex
import subprocess
import sys
import time
from dataclasses import replace
from pathlib import Path

import pytest
from conftest import git
from test_external_review import _advance_main, _modes
from test_external_review import lane as lane  # pytest fixtures
from test_external_review import vm_trims as vm_trims

from pilot1742 import external_review as review
from pilot1742.delivery import EffectPending, Stale
from pilot1742.domain import MODEL_FAMILY
from pilot1742.patch_read import (
    FrozenPatch,
    reads_candidate_patch,
    requests_whole_candidate_patch,
)
from pilot1742.review_policy import PolicyProtocolError
from pilot1742.review_round import normalize_graded_round

_VERIFIER = "verifier-grok-4.7"
_DIFF = "git diff --no-ext-diff --no-textconv {merge_base_sha} {head_sha}"


def _put(lane, name, value):
    lane.target(1810, 1)
    (lane.state_root / "runs" / name).write_text(value)


def _finding(severity, line=1, *, location=None, scenario=None):
    return json.dumps({"severity": severity, "location": location or f"changed-0:{line}", "category": "正确性",
                       "scenario": scenario or f"失效场景 {line}"}, ensure_ascii=False)


def _run_folder(lane, result):
    return lane.state_root / "runs" / review.ReviewTarget(**result["target"]).key


def _launches(lane):
    return (lane.state_root / "runs" / "launches").read_text().splitlines()


def _important(lane):
    _modes(lane, **{model: "BLOCK" for model in review.MODELS})


def _last_commit_only(lane):
    _put(lane, "fake-verifier-cmd", "git show HEAD")
    _put(lane, "fake-verifier-stdout", review._git(lane.source, "show", "HEAD").decode())


def test_nonblocking_findings_take_fast_path(lane, env):
    _put(lane, "fake-findings", json.dumps([_finding("细节"), _finding("原本就有", 2)]))
    result = lane.review_pr(1810)
    assert (result["verdict"], result["state"], result["verifier"]) == ("PASS", "success", None)
    assert {f["severity"] for f in result["graded_round"]["non_blocking"]} == {"细节", "原本就有"}
    assert all(f["sources"] == sorted(review.MODELS) for f in result["graded_round"]["non_blocking"])
    assert not (_run_folder(lane, result) / _VERIFIER).exists()
    _advance_main(lane, env)
    reused = lane.review_pr(1810)
    assert reused["reused_from"]["run_id"] == result["run_id"]
    assert reused["verifier"] is None and reused["graded_round"] == result["graded_round"]
    assert sorted(_launches(lane)) == sorted(review.MODELS)


@pytest.mark.parametrize(("judgment", "verdict", "state"), [("不成立", "PASS", "success"), ("成立", "BLOCK", "failure")])
def test_important_is_deduplicated_and_verified_in_independent_worker(lane, judgment, verdict, state):
    _important(lane)
    _put(lane, "fake-verify", json.dumps(judgment))
    result = lane.review_pr(1810)
    assert (result["verdict"], result["state"]) == (verdict, state)
    assert lane.gateway.sent == ["pending", state]
    assert [r["verdict"] for r in result["reviews"]] == ["BLOCK", "BLOCK"]
    assert result["verifier"]["verdict"] == "VERIFIED"
    assert len({r["session_id"] for r in [*result["reviews"], result["verifier"]]}) == 3
    assert sorted(_launches(lane)[:2]) == sorted(review.MODELS) and _launches(lane)[2:] == [review.VERIFIER_MODEL]
    folder = _run_folder(lane, result)
    receipts = [review._read(folder / slot / "receipt.json") for slot in (*review.MODELS, _VERIFIER)]
    assert len({r["launch_id"] for r in receipts}) == len({r["container_id"] for r in receipts}) == 3
    assert [r["container_id"] for r in [*result["reviews"], result["verifier"]]] == [r["container_id"] for r in receipts]
    assert {Path(r["checkout"]).name for r in receipts} == {*review.MODELS, _VERIFIER}
    assert not any(Path(r["checkout"]).exists() for r in receipts)
    graded = result["graded_round"]
    assert list(graded["verified"]) == ["F1"] and graded["verified"]["F1"]["status"] == judgment
    assert len(graded["confirmed_important"]) == (verdict == "BLOCK")
    assert normalize_graded_round(json.loads(json.dumps(graded)), verdict) == graded
    with pytest.raises(PolicyProtocolError):
        normalize_graded_round({**graded, "description": "伪造裁决"}, verdict)
    assert lane.recent_input_tokens() == 333


def test_verified_pass_is_not_a_reuse_source(lane, env):
    _important(lane)
    _put(lane, "fake-verify", json.dumps("不成立"))
    assert lane.review_pr(1810)["verdict"] == "PASS"
    _modes(lane, **{model: "PASS" for model in review.MODELS})
    _advance_main(lane, env)
    assert "reused_from" not in lane.review_pr(1810)
    assert len(_launches(lane)) == 5


@pytest.mark.parametrize(("name", "value", "reason"), [
    ("fake-verifier-cmd", "git show HEAD", "完整冻结范围"),
    ("fake-verifier-cmd", _DIFF + " -- changed-0", "完整冻结范围"),
    ("fake-verifier-cmd", _DIFF + " | head -n 5", "完整冻结范围"),
    ("fake-verifier-cmds", json.dumps([_DIFF]), "未直接读取候选发现源码"),
    ("fake-mode-grok-4.7", "VERIFIED:notool", "完整冻结范围"),
    ("fake-mode-grok-4.7", "PASS", "VERDICT 不符"),
    ("fake-verify", '["不是 JSON"]', "JSON"),
    ("fake-verify", "[]", "缺少核实结论"),
    ("fake-verify", json.dumps([json.dumps({"status": "不成立", "evidence": "a.py:1"})]), "规定字段"),
    ("fake-verifier-session", review.MODELS[0], "session"),
])
def test_verifier_requires_full_range_command_and_valid_protocol(lane, name, value, reason):
    _important(lane)
    _put(lane, "fake-verify", json.dumps("不成立"))
    if value == "git show HEAD":
        _last_commit_only(lane)
    else:
        _put(lane, name, value)
    result = lane.review_pr(1810)
    assert (result["verdict"], result["state"], result["graded_round"]) == ("FAILED", "error", None)
    assert reason in result["verifier"]["reason"] + result["failure_reason"]
    assert lane.gateway.sent == ["pending", "error"]


@pytest.mark.parametrize(("mode", "finding"), [
    ("BLOCK", "任意文本"), ("BLOCK", "[]"), ("PASS", _finding("重要")), ("BLOCK", _finding("细节")),
    ("BLOCK", "\ud800"),
])
def test_invalid_finder_protocol_never_dispatches_verifier(lane, mode, finding):
    _modes(lane, **{review.MODELS[0]: mode})
    _put(lane, f"fake-findings-{review.MODELS[0]}", json.dumps([finding]))
    result = lane.review_pr(1810)
    assert (result["verdict"], result["state"], result["verifier"]) == ("FAILED", "error", None)
    assert review.VERIFIER_MODEL not in _launches(lane)


def test_shared_finder_session_never_dispatches_verifier(lane, monkeypatch):
    def duplicate(*_):
        return [review.ReviewOutcome(m, "BLOCK", "same-session", "VERDICT: BLOCK", (_finding("重要"),), f"{i:012x}")
                for i, m in enumerate(review.MODELS)]

    monkeypatch.setattr(lane, "run_reviewers", duplicate)
    result = lane.review_pr(1810)
    assert result["state"] == "error" and result["verifier"] is None and "复用" in result["failure_reason"]
    assert not (lane.state_root / "runs" / "launches").exists()


@pytest.mark.parametrize("finder", review.MODELS)
def test_verifier_cannot_reuse_a_finder_container_even_with_distinct_sessions(lane, finder):
    _important(lane)
    _put(lane, "fake-verifier-container", finder)
    result = lane.review_pr(1810)
    reviews = {r["model"]: r for r in result["reviews"]}
    verifier = result["verifier"]
    assert verifier["verdict"] == "VERIFIED" and verifier["container_id"] == reviews[finder]["container_id"]
    assert verifier["session_id"] not in {r["session_id"] for r in reviews.values()}
    assert (result["verdict"], result["state"]) == ("FAILED", "error") and "容器" in result["failure_reason"]
    assert lane.gateway.sent == ["pending", "error"]


def test_shared_finder_container_is_rejected_before_verifier_dispatch(lane):
    _important(lane)
    _put(lane, "fake-finder-container", "d" * 64)
    result = lane.review_pr(1810)
    assert len({r["session_id"] for r in result["reviews"]}) == 2
    assert (result["verdict"], result["state"], result["verifier"]) == ("FAILED", "error", None)
    assert "两独审复用了容器" in result["failure_reason"]
    assert sorted(_launches(lane)) == sorted(review.MODELS) and lane.gateway.sent == ["pending", "error"]


def test_legacy_stale_recovery_also_rejects_shared_finder_container(lane, monkeypatch):
    stale = _publish_stale(lane, monkeypatch)
    folder = _run_folder(lane, stale)
    first, second = (folder / m / "receipt.json" for m in review.MODELS)
    review._save(second, {**review._read(second), "container_id": review._read(first)["container_id"]})
    target = replace(review.ReviewTarget(**stale["target"]), policy_version="external-pr-v1", review_contract="")
    publisher = review.StatusPublisher(lane.gateway, target, folder, lane.state_root / "status-locks")
    assert lane.recover_stale(target, folder, publisher, stale)["recovery_refused"] == "两独审复用了容器"
    assert lane.gateway.sent == ["pending"]


def test_interrupted_attempt_adopts_verifier_without_new_dispatch_or_quota(lane, monkeypatch):
    _important(lane)
    real = lane.run_verifier

    def interrupted(*args):
        real(*args)
        raise KeyboardInterrupt

    monkeypatch.setattr(lane, "run_verifier", interrupted)
    with pytest.raises(KeyboardInterrupt):
        lane.review_pr(1810)
    launched = _launches(lane)
    assert launched[-1] == review.VERIFIER_MODEL and len(launched) == 3
    assert lane.gateway.sent == ["pending"]
    monkeypatch.setattr(lane, "run_verifier", real)
    monkeypatch.setenv(review.DAILY_INPUT_CAP_ENV, "1")
    assert lane.review_pr(1810)["verdict"] == "BLOCK"
    assert _launches(lane) == launched and lane.gateway.sent == ["pending", "failure"]


@pytest.mark.parametrize("receipt_ready", [False, True])
def test_poll_error_adopts_live_verifier_or_revalidates_written_receipt(lane, monkeypatch, receipt_ready):
    _important(lane)
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    worker = folder / _VERIFIER
    hold = folder.parent / "fake-verifier-hold-receipt"
    hold.touch()
    real_ps = review._ps_rows
    failed = False

    def fail_once():
        nonlocal failed
        if not failed and (worker / "process.json").exists():
            assert not (worker / "receipt.json").exists()
            if receipt_ready:
                hold.unlink()
                deadline = time.monotonic() + 5
                while not (worker / "receipt.json").exists() and time.monotonic() < deadline:
                    time.sleep(0.01)
                assert (worker / "receipt.json").exists()
            failed = True
            raise OSError("temporary ps failure")
        return real_ps()

    monkeypatch.setattr(review, "_ps_rows", fail_once)
    try:
        if not receipt_ready:
            with pytest.raises(EffectPending, match="核实器仍在途"):
                lane.review_pr(1810)
            assert failed and (worker / "launch.json").exists() and not (worker / "receipt.json").exists()
            assert not (folder / "outcome.json").exists() and lane.gateway.sent == ["pending"]
            hold.unlink()
        result = lane.review_pr(1810)
        assert failed and (result["verdict"], result["verifier"]["verdict"]) == ("BLOCK", "VERIFIED")
        assert result["verifier"]["session_id"] == review._read(worker / "receipt.json")["session_id"]
        assert _launches(lane).count(review.VERIFIER_MODEL) == 1
        assert lane.gateway.sent == ["pending", "failure"]
    finally:
        hold.unlink(missing_ok=True)


@pytest.mark.parametrize(("judgment", "verdict", "state"), [("不成立", "PASS", "success"), ("成立", "BLOCK", "failure")])
def test_checkout_cleanup_failure_keeps_validated_verdict(lane, monkeypatch, judgment, verdict, state):
    _important(lane)
    _put(lane, "fake-verify", json.dumps(judgment))
    cleaned = set()

    def broken_cleanup(_target, slot, _folder, **_):
        cleaned.add(slot)
        raise OSError("checkout cleanup failed")

    monkeypatch.setattr(lane, "cleanup_checkout", broken_cleanup)
    result = lane.review_pr(1810)
    assert cleaned == {*review.MODELS, _VERIFIER}
    assert (result["verdict"], result["verifier"]["verdict"]) == (verdict, "VERIFIED")
    assert review._read(_run_folder(lane, result) / "outcome.json") == result
    assert lane.gateway.sent == ["pending", state]


def test_admitted_run_finishes_verifier_after_finders_exhaust_quota(lane, monkeypatch):
    _important(lane)
    _put(lane, "fake-finder-input-tokens", "251")
    monkeypatch.setenv(review.DAILY_INPUT_CAP_ENV, "500")

    result = lane.review_pr(1810)
    assert (result["verdict"], result["state"]) == ("BLOCK", "failure")
    assert review._read(_run_folder(lane, result) / "outcome.json") == result
    assert lane.gateway.sent == ["pending", "failure"]
    assert lane.recent_input_tokens() == 2 * 251 + 333

    launched = _launches(lane)
    with pytest.raises(EffectPending, match="quota-paused"):
        lane.review_pr(1810, attempt=2)
    assert _launches(lane) == launched and lane.gateway.sent == ["pending", "failure"]


@pytest.mark.parametrize("linked", [False, True])
def test_frozen_patch_uses_only_regular_head_attributes(lane, tmp_path, linked):
    source = lane.source
    (source / ".gitattributes").write_text("data.txt diff\n")
    nested, linkdir = source / "nested", source / "link"
    nested.mkdir()
    linkdir.mkdir()
    for path in (source / "data.txt", nested / "data.txt", linkdir / "data.txt"):
        path.write_text("ordinary original data\n")
    (linkdir / "attrs.txt").write_text("data.txt -diff\n")
    git(source, "add", ".")
    git(source, "commit", "-qm", "attributes fixture base")
    base = git(source, "rev-parse", "HEAD")
    (source / ".gitattributes").write_text("/data.txt -diff\n")
    (nested / ".gitattributes").write_text("data.txt -diff\n")
    (nested / ".gitattributes").chmod(0o755)
    (linkdir / ".gitattributes").symlink_to("attrs.txt")
    for path in (source / "data.txt", nested / "data.txt", linkdir / "data.txt"):
        path.write_text("ordinary modified data\n")
    git(source, "add", ".")
    git(source, "commit", "-qm", "candidate head attributes")
    head = git(source, "rev-parse", "HEAD")
    git(source, "checkout", "-q", "--detach", base)
    info = source / ".git" / "info"
    info.mkdir(exist_ok=True)
    (info / "attributes").write_text("*.txt diff\n")
    git(source, "config", "diff.noprefix", "true")
    if linked:
        linked_root = tmp_path / "linked-source"
        git(source, "worktree", "add", "-q", "--detach", str(linked_root), base)
        source = linked_root

    lane.gateway.pr["base"]["sha"], lane.gateway.pr["head"]["sha"] = base, head
    target = lane.target(1810, 1)
    checkout = tmp_path / "review-snapshot"
    review.prepare_review(target, source, checkout)
    diff_args = ("diff", "--no-ext-diff", "--no-textconv", "-U0", base, head)
    observed = review._git(checkout, *diff_args).decode()
    assert "Binary files a/data.txt and b/data.txt differ" in observed
    assert "Binary files a/nested/data.txt and b/nested/data.txt differ" in observed
    assert "Binary files a/link/data.txt" not in observed and "+ordinary modified data" in observed
    assert "Binary files" not in review._git(source, *diff_args).decode()
    assert review.frozen_patch(source, target) == FrozenPatch.from_diff(head, base, base, observed)


@pytest.mark.parametrize("bad_receipt", [
    '{"image_id": null}', '{"container_id": 123}', '{"before": 123}', '"malformed JSON"',
])
def test_bad_verifier_receipt_publishes_terminal_error(lane, bad_receipt):
    _important(lane)
    _put(lane, "fake-verifier-receipt", bad_receipt)
    result = lane.review_pr(1810)
    assert (result["verdict"], result["state"], result["verifier"]["verdict"]) == ("FAILED", "error", "FAILED")
    assert review._read(_run_folder(lane, result) / "outcome.json") == result
    assert lane.gateway.sent == ["pending", "error"]


@pytest.mark.parametrize("verifier_failed", [False, True])
def test_digest_failure_publishes_terminal_error(lane, monkeypatch, verifier_failed):
    _important(lane)
    _put(lane, "fake-verify", json.dumps("不成立"))
    if verifier_failed:
        _put(lane, "fake-verifier-skip-source", "1")
    run_verifier = lane.run_verifier

    def tamper(target, folder, important):
        outcome = run_verifier(target, folder, important)
        assert outcome.verdict == ("FAILED" if verifier_failed else "VERIFIED")
        events = folder / _VERIFIER / "events.jsonl"
        events.symlink_to(events.rename(events.with_suffix(".original")).name)
        return outcome

    monkeypatch.setattr(lane, "run_verifier", tamper)
    result = lane.review_pr(1810)
    assert (result["verdict"], result["state"], result["graded_round"]) == ("FAILED", "error", None)
    assert "worker_digests" not in result
    if verifier_failed:
        assert result["failure_reason"] == "重要发现缺少有效的独立核实结论"
    else:
        assert result["failure_reason"].startswith("工蜂证据不可摘要或不是常规文件：")
    assert review._read(_run_folder(lane, result) / "outcome.json") == result
    assert result["publication"]["state"] == "error" and lane.gateway.sent == ["pending", "error"]


def test_unexpected_verifier_exception_publishes_terminal_error(lane, monkeypatch):
    _important(lane)
    real = review.prepare_review

    def broken_prepare(target, source, checkout, **kwargs):
        if checkout.name == _VERIFIER:
            raise TypeError("verifier prepare failed")
        return real(target, source, checkout, **kwargs)

    monkeypatch.setattr(review, "prepare_review", broken_prepare)
    result = lane.review_pr(1810)
    assert (result["verdict"], result["state"], result["verifier"]["reason"]) == (
        "FAILED", "error", "verifier prepare failed")
    assert not (_run_folder(lane, result) / _VERIFIER / "launch.json").exists()
    assert review._read(_run_folder(lane, result) / "outcome.json") == result
    assert lane.gateway.sent == ["pending", "error"]


def test_supervisor_log_open_failure_never_leaves_a_launch_or_checkout(lane):
    _important(lane)
    target = lane.target(1810, 1)
    worker = lane.state_root / "runs" / target.key / _VERIFIER
    (worker / "supervisor.log").mkdir(parents=True)
    result = lane.review_pr(1810)
    assert (result["verdict"], result["state"], result["verifier"]["verdict"]) == ("FAILED", "error", "FAILED")
    assert (worker / "prepare.json").exists() and not (worker / "launch.json").exists()
    assert not (lane.checkout_root / target.run_id / _VERIFIER).exists()
    assert review._read(worker.parent / "outcome.json") == result
    assert lane.gateway.sent == ["pending", "error"] and sorted(_launches(lane)) == sorted(review.MODELS)


def _commit(source, message):
    git(source, "add", ".")
    git(source, "commit", "-qm", message)
    return git(source, "rev-parse", "HEAD")


@pytest.mark.parametrize("read_second", [False, True])
def test_rejected_finding_requires_direct_read_of_file_hidden_by_truncation(lane, read_second):
    _important(lane)
    _put(lane, "fake-findings", json.dumps([_finding("重要", location="changed-1:1")]))
    _put(lane, "fake-verify", json.dumps("不成立"))
    target = lane.target(1810, 1)
    prefix = review._git(lane.source, "diff", target.merge_base_sha, target.head_sha, "--", "changed-0").decode()
    _put(lane, "fake-verifier-diff-stdout", prefix + "\nWarning: truncated output\n")
    if not read_second:
        _put(lane, "fake-verifier-skip-source", "1")
    result = lane.review_pr(1810)
    if read_second:
        assert (result["verdict"], result["state"]) == ("PASS", "success")
    else:
        assert (result["verdict"], result["state"]) == ("FAILED", "error")
        assert result["verifier"]["reason"] == "核实器未直接读取候选发现源码：changed-1"
    assert lane.gateway.sent == ["pending", result["state"]]


@pytest.mark.parametrize("supplement", [None, "git show {head_sha}:changed-1", _DIFF + " -- changed-1"])
def test_large_first_line_can_be_supplemented_with_frozen_patch_evidence(lane, supplement):
    (lane.source / "changed-0").write_text("x" * 20_000 + "\n")
    (lane.source / "changed-1").write_text("def changed_candidate():\n    return 42\n")
    lane.gateway.pr["head"]["sha"] = _commit(lane.source, "超长首行及后续改动")
    _important(lane)
    _put(lane, "fake-findings", json.dumps([_finding("重要", location="changed-1:1")]))
    target = lane.target(1810, 1)
    command = _DIFF.format(**vars(target))
    truncated = review._git(lane.source, *command.split()[1:]).decode()[:8192] + "\nWarning: truncated output\n"
    assert "changed-1" not in truncated
    assert not reads_candidate_patch(command, truncated, review.frozen_patch(lane.source, target))
    _put(lane, "fake-verifier-diff-stdout", truncated)
    _put(lane, "fake-verifier-cmds", json.dumps([_DIFF] + ([supplement] if supplement else [])))
    result = lane.review_pr(1810)
    if supplement:
        assert (result["verdict"], result["state"]) == ("BLOCK", "failure")
    else:
        assert (result["verdict"], result["state"]) == ("FAILED", "error")
        assert result["verifier"]["reason"] == "核实器日志缺少冻结候选补丁证据"
    assert lane.gateway.sent == ["pending", result["state"]]


@pytest.mark.parametrize(("location", "path", "command"), [
    ("(./pkg/caller.py(L1))", "pkg/caller.py", "git show {head_sha}:pkg/caller.py | nl -ba | sed -n '1p'"),
    ("`a/old.py`#L1-L2", "old.py", "git show {merge_base_sha}:old.py"),
    ("invented.py:13", None, None),
])
@pytest.mark.parametrize("read_source", [False, True])
def test_required_sources_include_unchanged_and_deleted_but_not_invented_paths(lane, location, path, command, read_source):
    source = lane.source
    (source / "pkg").mkdir()
    (source / "pkg/caller.py").write_text("def original_caller():\n    pass\n")
    (source / "old.py").write_text("def deleted_caller():\n    pass\n")
    lane.gateway.pr["base"]["sha"] = _commit(source, "调用方基线")
    (source / "old.py").unlink()
    (source / "changed-1").write_text("def changed_candidate():\n    return 42\n")
    lane.gateway.pr["head"]["sha"] = _commit(source, "删除旧调用方并修改候选")
    _important(lane)
    _put(lane, "fake-findings", json.dumps([_finding("重要", location=location)]))
    _put(lane, "fake-verify", json.dumps("不成立"))
    _put(lane, "fake-verifier-cmds", json.dumps([_DIFF] + ([command] if read_source and command else [])))
    result = lane.review_pr(1810)
    if path is None or read_source:
        assert (result["verdict"], result["state"]) == ("PASS", "success")
    else:
        assert (result["verdict"], result["state"]) == ("FAILED", "error")
        assert result["verifier"]["reason"] == f"核实器未直接读取候选发现源码：{path}"
    assert lane.gateway.sent == ["pending", result["state"]]


def test_multiple_location_paths_and_rename_sides_each_require_separate_reads(lane):
    source = lane.source
    (source / "pkg").mkdir()
    old, new = "pkg/旧 文件.py", "pkg/新 文件.py"
    (source / old).write_text("def renamed_function():\n    pass\n")
    (source / "pkg/other.py").write_text("def original_function():\n    pass\n")
    lane.gateway.pr["base"]["sha"] = _commit(source, "多文件位置基线")
    (source / old).rename(source / new)
    (source / "pkg/other.py").write_text("def changed_function():\n    pass\n")
    (source / "changed-0").write_text("另外一处修改\n")
    lane.gateway.pr["head"]["sha"] = _commit(source, "改名和后续修改")
    _important(lane)
    location = f"参见 `/review/{new}`:1 与 `a/{old}` 第1行、(other.py:1-2:4)；对照 changed-0:1"
    _put(lane, "fake-findings", json.dumps([_finding("重要", location=location)]))
    _put(lane, "fake-verifier-cmds", json.dumps([_DIFF, "git show " + shlex.quote("{head_sha}:" + new)]))
    result = lane.review_pr(1810)
    assert result["verifier"]["reason"] == f"核实器未直接读取候选发现源码：{old}, changed-0, pkg/other.py"
    (lane.state_root / "runs" / "fake-verifier-cmds").unlink()
    result = lane.review_pr(1810, attempt=2)
    assert (result["verdict"], result["state"]) == ("BLOCK", "failure")
    assert lane.gateway.sent == ["pending", "error", "pending", "failure"]


@pytest.mark.parametrize(("location", "first"), [
    ("src/changed.py:10 与 src/caller.py:20", "src/changed.py"),
    ("见src/changed.py:10与src/caller.py:20", "src/changed.py"),
    ("docs/my note.md:1 与 src/caller.py:20", "docs/my note.md"),
    ("src/changed.py:10 -> /review/src/./caller.py:20", "src/changed.py"),
])
def test_compound_location_requires_unchanged_caller(lane, location, first):
    source = lane.source
    (source / "src").mkdir()
    (source / "docs").mkdir()
    (source / "src/caller.py").write_text("def unchanged_caller():\n    pass\n")
    lane.gateway.pr["base"]["sha"] = _commit(source, "加入未变动的调用方")
    (source / "src/changed.py").write_text("def changed_function():\n    pass\n")
    (source / "docs/my note.md").write_text("candidate wording\n")
    lane.gateway.pr["head"]["sha"] = _commit(source, "加入本轮改动")
    _important(lane)
    _put(lane, "fake-findings", json.dumps([_finding("重要", location=location)]))
    _put(lane, "fake-verify", json.dumps("不成立"))
    commands = [_DIFF, "git show " + shlex.quote("{head_sha}:" + first)]
    _put(lane, "fake-verifier-cmds", json.dumps(commands))
    result = lane.review_pr(1810)
    assert (result["verdict"], result["state"]) == ("FAILED", "error")
    assert result["verifier"]["reason"] == "核实器未直接读取候选发现源码：src/caller.py"
    _put(lane, "fake-verifier-cmds", json.dumps(commands + ["git show {head_sha}:src/caller.py"]))
    result = lane.review_pr(1810, attempt=2)
    assert (result["verdict"], result["state"]) == ("PASS", "success")
    assert lane.gateway.sent == ["pending", "error", "pending", "success"]


@pytest.mark.parametrize("caller", ["src/caller.py:1", "./src/./caller.py:1"])
def test_scenario_requires_unchanged_caller(lane, caller):
    source = lane.source
    (source / "src").mkdir()
    (source / "src/caller.py").write_text("from src.api import run\nrun()\n")
    (source / "src/api.py").write_text("def run():\n    return 1\n")
    lane.gateway.pr["base"]["sha"] = _commit(source, "调用方基线")
    (source / "src/api.py").write_text("def run(value):\n    return value\n")
    lane.gateway.pr["head"]["sha"] = _commit(source, "改变调用参数")
    _important(lane)
    _put(lane, "fake-findings", json.dumps([
        _finding("重要", location="src/api.py:1", scenario=f"调用 {caller} 时缺少参数"),
    ]))
    _put(lane, "fake-verify", json.dumps("不成立"))
    _put(lane, "fake-verifier-cmds", json.dumps([_DIFF, "git show {head_sha}:src/api.py"]))
    result = lane.review_pr(1810)
    assert (result["verdict"], result["state"]) == ("FAILED", "error")
    assert result["verifier"]["reason"] == "核实器未直接读取候选发现源码：src/caller.py"
    (lane.state_root / "runs" / "fake-verifier-cmds").unlink()
    result = lane.review_pr(1810, attempt=2)
    assert (result["verdict"], result["state"]) == ("PASS", "success")
    assert lane.gateway.sent == ["pending", "error", "pending", "success"]


def test_only_path_shaped_scenario_suffixes_resolve(lane):
    source = lane.source
    (source / "src").mkdir()
    for path in ("caller.py", "test", "error"):
        (source / "src" / path).write_text(f"{path}\n")
    (source / "README").write_text("精确的根路径\n")
    head = _commit(source, "加入候选文件")
    assert review._resolve_finding_paths(source, lane.gateway.pr["base"]["sha"], head, ["test:1"], scenarios=[
        "see caller.py:1 and README:1 when error occurs",
    ]) == [("src/test", False), ("README", False), ("src/caller.py", False)]


def test_frozen_path_boundaries_reject_substrings_and_prefer_longest_path(lane):
    source = lane.source
    (source / "src").mkdir()
    for path in ("说明.md", "无扩展名", "src/caller.py", "src/short.py", "short.py"):
        (source / path).write_text(f"{path}\n")
    base = _commit(source, "冻结路径")
    (source / "src/caller.py").write_text("candidate change\n")
    head = _commit(source, "修改调用方")
    assert review._resolve_finding_paths(source, base, head, [
        "总说明.md:1 和 说明.md.bak:1、无扩展名总第2行、other_src/caller.py:10",
        "foo/src/caller.py:10、src/caller.py-bak:1、src/caller.py/sub:1、src/caller.pyc:1",
    ]) == []
    assert set(review._resolve_finding_paths(source, base, head, [
        "a/src/short.py第3行 和 b/src/caller.py:2 与 说明.md:1及无扩展名第2行",
    ])) == {("src/short.py", False), ("src/caller.py", False), ("说明.md", False), ("无扩展名", False)}


def test_binary_finding_requires_blob_show(lane):
    (lane.source / "asset.bin").write_bytes(b"\x00candidate binary bytes")
    lane.gateway.pr["head"]["sha"] = _commit(lane.source, "增加二进制")
    _important(lane)
    _put(lane, "fake-findings", json.dumps([_finding("重要", location="asset.bin:1")]))
    _put(lane, "fake-verify", json.dumps("不成立"))
    _put(lane, "fake-verifier-cmds", json.dumps([_DIFF, _DIFF + " -- asset.bin"]))
    result = lane.review_pr(1810)
    assert (result["verdict"], result["state"]) == ("FAILED", "error")
    assert result["verifier"]["reason"] == "核实器未直接读取候选发现源码：asset.bin"
    _put(lane, "fake-verifier-cmds", json.dumps([_DIFF, "git show {head_sha}:asset.bin"]))
    result = lane.review_pr(1810, attempt=2)
    assert (result["verdict"], result["state"]) == ("PASS", "success")


def test_emptied_file_requires_blob_show(lane):
    emptied = lane.source / "emptied.txt"
    emptied.write_text("previous nonempty content\n")
    lane.gateway.pr["base"]["sha"] = _commit(lane.source, "冻结非空文件")
    emptied.write_bytes(b"")
    lane.gateway.pr["head"]["sha"] = _commit(lane.source, "清空已有文件")
    _important(lane)
    _put(lane, "fake-findings", json.dumps([_finding("重要", location="emptied.txt:1")]))
    _put(lane, "fake-verify", json.dumps("不成立"))
    _put(lane, "fake-verifier-cmds", json.dumps([_DIFF, _DIFF + " -- emptied.txt"]))
    result = lane.review_pr(1810)
    assert (result["verdict"], result["state"]) == ("FAILED", "error")
    assert result["verifier"]["reason"] == "核实器未直接读取候选发现源码：emptied.txt"
    _put(lane, "fake-verifier-cmds", json.dumps([_DIFF, "git show {head_sha}:emptied.txt"]))
    result = lane.review_pr(1810, attempt=2)
    assert (result["verdict"], result["state"]) == ("PASS", "success")
    assert lane.gateway.sent == ["pending", "error", "pending", "success"]


@pytest.mark.parametrize(("judgment", "verdict", "state"), [
    ("不成立", "PASS", "success"), ("成立", "BLOCK", "failure"),
])
@pytest.mark.parametrize(("old_line", "filtered"), [
    ("def deleted_candidate():", False), ("true", False), ("true", True),
])
def test_deleted_blob_can_supply_truncated_patch_evidence(lane, judgment, verdict, state, old_line, filtered):
    source = lane.source
    (source / "flag.txt").write_text(old_line + "\n")
    lane.gateway.pr["base"]["sha"] = _commit(source, "旧文件基线")
    (source / "flag.txt").unlink()
    (source / "00-large.txt").write_text("x" * 20_000 + "\n")
    lane.gateway.pr["head"]["sha"] = _commit(source, "加入超长首行并删除旧文件")
    _important(lane)
    _put(lane, "fake-findings", json.dumps([_finding("重要", location="flag.txt:1")]))
    _put(lane, "fake-verify", json.dumps(judgment))
    target = lane.target(1810, 1)
    diff = _DIFF.format(**vars(target))
    cut = review._git(source, *diff.split()[1:]).decode()[:8192] + "\nWarning: truncated output\n"
    patch = review.frozen_patch(source, target)
    show = "git show {merge_base_sha}:flag.txt"
    assert "flag.txt" not in cut and not reads_candidate_patch(diff, cut, patch)
    assert not reads_candidate_patch(show.format(**vars(target)), old_line + "\n", patch)
    if filtered:
        show += " | nl"
        verdict, state = "FAILED", "error"
    _put(lane, "fake-verifier-diff-stdout", cut)
    _put(lane, "fake-verifier-cmds", json.dumps([_DIFF, show]))
    result = lane.review_pr(1810)
    assert (result["verdict"], result["state"]) == (verdict, state)
    if filtered:
        assert result["verifier"]["reason"] == "核实器日志缺少冻结候选补丁证据"
    assert lane.gateway.sent == ["pending", state]


def _publish_stale(lane, monkeypatch):
    with monkeypatch.context() as scoped:
        def drift(*_):
            raise Stale("发布前漂移")
        scoped.setattr(lane, "_publish_final", drift)
        stale = lane.review_pr(1810)
    assert stale["verdict"] == "STALE" and lane.gateway.sent == ["pending"]
    return stale


@pytest.mark.parametrize(("judgment", "expected", "state"), [
    ("不成立", "PASS", "success"), ("成立", "BLOCK", "failure"), (None, "FAILED", "error"),
])
def test_stale_revalidates_all_receipts_and_republishes_same_decision(lane, monkeypatch, judgment, expected, state):
    _important(lane)
    if judgment is None:
        _last_commit_only(lane)  # 原裁决就因未请求整个范围而失败，可以恢复 error。
    else:
        _put(lane, "fake-verify", json.dumps(judgment))
    stale = _publish_stale(lane, monkeypatch)
    launched = _launches(lane)
    assert stale["stale_from_verdict"] == expected
    recovered = lane.review_pr(1810)
    assert recovered["verdict"] == expected and recovered["graded_round"] == stale["graded_round"]
    assert recovered["publication"]["state"] == state and "recovered_from_stale" in recovered
    assert _launches(lane) == launched and lane.gateway.sent == ["pending", state]


@pytest.mark.parametrize("tamper", ["command", "prompt", "missing", "graded", "reused_container", "extra_failure_reason"])
def test_stale_refuses_changed_verifier_evidence(lane, monkeypatch, tamper):
    _important(lane)
    stale = _publish_stale(lane, monkeypatch)
    folder = _run_folder(lane, stale)
    if tamper == "command":
        log = folder / _VERIFIER / "events.jsonl"
        events = [json.loads(line) for line in log.read_text().splitlines()]
        item = events[1]["item"]
        item["command"] = _DIFF.format(**stale["target"]) + " -- changed-0"
        log.write_text("\n".join(json.dumps(event) for event in events) + "\n")
    elif tamper == "prompt":
        launch = folder / _VERIFIER / "launch.json"
        review._save(launch, {**review._read(launch), "prompt": "并非本轮候选"})
    elif tamper == "missing":
        (folder / _VERIFIER / "receipt.json").unlink()
    elif tamper == "graded":
        stale["graded_round"]["description"] = "与实际裁决不一致"
        review._save(folder / "outcome.json", stale)
    elif tamper == "reused_container":
        receipt = folder / _VERIFIER / "receipt.json"
        review._save(receipt, {**review._read(receipt), "container_id": stale["reviews"][0]["container_id"]})
    else:
        review._save(folder / "outcome.json", {**stale, "failure_reason": None})
    recovered = lane.review_pr(1810)
    assert recovered["verdict"] == "STALE" and "recovery_refused" in recovered
    assert lane.gateway.sent == ["pending"]


@pytest.mark.parametrize("tamper", ["verifier_receipt", "verifier_prompt", "finder_summary", "failure_reason", "missing_reason"])
def test_stale_failed_refuses_different_failed_evidence(lane, monkeypatch, tamper):
    _important(lane)
    _put(lane, "fake-verifier-skip-source", "1")
    stale = _publish_stale(lane, monkeypatch)
    folder = _run_folder(lane, stale)
    assert stale["stale_from_verdict"] == "FAILED" and "未直接读取" in stale["verifier"]["reason"]
    if tamper == "verifier_receipt":
        receipt = folder / _VERIFIER / "receipt.json"
        review._save(receipt, {**review._read(receipt), "exit_code": 1})
    elif tamper == "verifier_prompt":
        launch = folder / _VERIFIER / "launch.json"
        review._save(launch, {**review._read(launch), "prompt": "已改变的核实提示词"})
    elif tamper == "finder_summary":
        worker = folder / review.MODELS[0]
        receipt = review._read(worker / "receipt.json")
        receipt["result"]["summary"] += "\n发现者的说明被换过"
        review._save(worker / "receipt.json", receipt)
        log = worker / "events.jsonl"
        events = [json.loads(line) for line in log.read_text().splitlines()]
        events[-2]["item"]["text"] = json.dumps(receipt["result"])
        log.write_text("\n".join(json.dumps(event) for event in events) + "\n")
    elif tamper == "failure_reason":
        stale["failure_reason"] = "记录中的失败原因已改变"
        review._save(folder / "outcome.json", stale)
    else:
        del stale["failure_reason"]
        review._save(folder / "outcome.json", stale)
    assert lane.review_pr(1810) == {**stale, "recovery_refused": "重验结果与原记录不一致"}
    assert review._read(folder / "outcome.json") == {**stale, "recovery_refused": "重验结果与原记录不一致"}
    assert lane.gateway.sent == ["pending"] and not list(folder.glob("outcome.stale-*.json"))


@pytest.mark.parametrize("tamper", [
    "validation", "usage", "events.jsonl", "session.jsonl", "launch.json", "missing", "symlink", "slot_symlink", "manifest",
])
def test_stale_refuses_raw_worker_evidence_changes(lane, monkeypatch, tamper):
    _important(lane)
    _put(lane, "fake-verify", json.dumps("不成立" if tamper == "validation" else "成立"))
    stale = _publish_stale(lane, monkeypatch)
    assert stale["stale_from_verdict"] == ("PASS" if tamper == "validation" else "BLOCK")
    folder = _run_folder(lane, stale)
    worker = folder / _VERIFIER
    file = worker / "receipt.json"
    if tamper == "validation":
        receipt = review._read(file)
        receipt["result"]["validation"] = ["已改写的核实过程"]
        review._save(file, receipt)
        log = worker / "events.jsonl"
        events = [json.loads(line) for line in log.read_text().splitlines()]
        events[-2]["item"]["text"] = json.dumps(receipt["result"])
        log.write_text("\n".join(json.dumps(event) for event in events) + "\n")
    elif tamper == "usage":
        receipt = review._read(file)
        receipt["usage"]["input_tokens"] += 1
        review._save(file, receipt)
    elif tamper == "missing":
        (worker / "session.jsonl").unlink()
    elif tamper == "symlink":
        original = file.rename(worker / "receipt.original.json")
        file.symlink_to(original)
    elif tamper == "slot_symlink":
        original = worker.rename(folder / "original-slot")
        worker.symlink_to(original, target_is_directory=True)
    elif tamper == "manifest":
        stale.pop("worker_digests", None)
        review._save(folder / "outcome.json", stale)
    else:
        path = worker / tamper
        with path.open("ab") as stream:
            stream.write(b"\n")
    assert lane.review_pr(1810) == {**stale, "recovery_refused": "重验结果与原记录不一致"}
    assert review._read(folder / "outcome.json") == {**stale, "recovery_refused": "重验结果与原记录不一致"}
    assert lane.gateway.sent == ["pending"] and not list(folder.glob("outcome.stale-*.json"))


@pytest.mark.parametrize("tamper", [None, "reason", "added_log"])
def test_stale_spawn_failure_uses_original_supervisor_reason(lane, monkeypatch, tamper):
    lane.launcher = ["/nonexistent-fixture-launcher"]
    stale = _publish_stale(lane, monkeypatch)
    assert stale["stale_from_verdict"] == "FAILED"
    assert "failure_reason=SupervisorNotStarted" in stale["reviews"][0]["reason"]
    folder = _run_folder(lane, stale)
    worker = folder / review.MODELS[0]
    path = worker / "receipt.json"
    receipt = review._read(path)
    assert "failure_code" not in receipt and receipt["failure_reason"] == "SupervisorNotStarted"
    if tamper == "reason":
        review._save(path, {**receipt, "failure_reason": "SupervisorExitedWithoutReceipt"})
    elif tamper == "added_log":
        (worker / "events.jsonl").write_text("{}\n")
    result = lane.review_pr(1810)
    if tamper:
        assert result == {**stale, "recovery_refused": "重验结果与原记录不一致"}
        assert lane.gateway.sent == ["pending"]
    else:
        assert (result["verdict"], result["publication"]["state"]) == ("FAILED", "error")
        assert lane.gateway.sent == ["pending", "error"]


def test_verifier_child_runs_with_only_standard_library(lane, monkeypatch):
    child = Path(__file__).with_name("external_review_child.py")
    imports = {name.split(".")[0] for node in ast.walk(ast.parse(child.read_text()))
               for name in ([alias.name for alias in node.names] if isinstance(node, ast.Import)
                            else [node.module or ""] if isinstance(node, ast.ImportFrom) else [])}
    assert imports <= sys.stdlib_module_names
    monkeypatch.delenv("PYTHONPATH", raising=False)
    subprocess.run([sys.executable, "-I", "-S", "-c",
                    "from importlib.util import find_spec; assert find_spec('approval_signing') is None"],
                   env=dict(os.environ), check=True)
    lane.launcher = [sys.executable, "-I", "-S", str(child)]
    _important(lane)
    result = lane.review_pr(1810)
    assert (result["verdict"], result["state"]) == ("BLOCK", "failure")
    receipt = review._read(_run_folder(lane, result) / _VERIFIER / "receipt.json")
    assert receipt["status"] == "completed" and receipt["usage"]["commands"] == 2


def test_verifier_uses_different_family_and_a_readable_standalone_diff(lane, monkeypatch):
    _important(lane)
    assert MODEL_FAMILY[review.VERIFIER_MODEL] == "xai"
    assert MODEL_FAMILY[review.VERIFIER_MODEL] not in {MODEL_FAMILY[m] for m in review.MODELS}
    monkeypatch.setitem(MODEL_FAMILY, review.VERIFIER_MODEL, MODEL_FAMILY[review.MODELS[0]])
    result = lane.review_pr(1810)
    assert result["state"] == "error" and "异家族" in result["verifier"]["reason"]
    assert review.VERIFIER_MODEL not in _launches(lane)
    target = review.ReviewTarget(**result["target"])
    patch = review.frozen_patch(lane.source, target)
    command = _DIFF.format(**result["target"])
    for template in (review.PROMPT, review.VERIFIER_PROMPT):
        prompt = template.format(pr=1810, base=target.base_sha, merge_base=target.merge_base_sha,
                                 head=target.head_sha, names="[]", candidates_json="[]")
        assert "先单独执行一条命令 " + command in prompt and "不要接 &&、;、|" in prompt
        assert requests_whole_candidate_patch(command, patch)


def test_verifier_validation_without_important_findings_fails_closed(lane):
    target = lane.target(1810, 1)
    outcome = review.validate_review(target, {}, {}, lane.state_root, lane.source, role="verifier")
    assert (outcome.verdict, outcome.reason) == ("FAILED", "核实器缺少待核实的重要发现")
