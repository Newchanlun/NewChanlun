"""#1928：通过真实宿主入口、隔离监督替身和本地 Git 快照验证单轮裁决。"""
import json
import time
from pathlib import Path

import pytest
from conftest import git
from test_external_review import _advance_main, _modes
from test_external_review import lane as lane  # pytest fixtures
from test_external_review import vm_trims as vm_trims

from pilot1742 import external_review as review
from pilot1742.delivery import EffectPending, Stale
from pilot1742.domain import MODEL_FAMILY
from pilot1742.patch_read import FrozenPatch, reads_whole_candidate_patch
from pilot1742.review_policy import PolicyProtocolError
from pilot1742.review_round import normalize_graded_round

_VERIFIER = "verifier-grok-4.7"
_DIFF = "git diff --no-ext-diff --no-textconv {merge_base_sha} {head_sha}"


def _put(lane, name, value):
    lane.target(1810, 1)
    (lane.state_root / "runs" / name).write_text(value)


def _finding(severity, line=1):
    return json.dumps({"severity": severity, "location": f"changed-0:{line}", "category": "正确性",
                       "scenario": f"失效场景 {line}"}, ensure_ascii=False)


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
        return [review.ReviewOutcome(m, "BLOCK", "same-session", "VERDICT: BLOCK", (_finding("重要"),))
                for m in review.MODELS]

    monkeypatch.setattr(lane, "run_reviewers", duplicate)
    result = lane.review_pr(1810)
    assert result["state"] == "error" and result["verifier"] is None and "复用" in result["failure_reason"]
    assert not (lane.state_root / "runs" / "launches").exists()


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


@pytest.mark.parametrize("tamper", ["command", "prompt", "missing", "graded"])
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
    else:
        stale["graded_round"]["description"] = "与实际裁决不一致"
        review._save(folder / "outcome.json", stale)
    recovered = lane.review_pr(1810)
    assert recovered["verdict"] == "STALE" and "recovery_refused" in recovered
    assert lane.gateway.sent == ["pending"]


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
        stdout = review._git(lane.source, *command.split()[1:]).decode()
        assert reads_whole_candidate_patch(command, stdout, patch)
