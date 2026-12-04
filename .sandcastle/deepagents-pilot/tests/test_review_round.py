"""#1928：通过真实宿主入口、隔离监督替身和本地 Git 快照验证单轮裁决。"""
import ast
import json
import os
import shutil
import signal
import subprocess
import sys
import threading
import time
from contextlib import contextmanager
from dataclasses import asdict, replace
from pathlib import Path

import pytest
from conftest import git
from test_external_review import (
    _BAD_RUN_REGISTRATIONS,
    _CURRENT_REGISTRATION_DAMAGE,
    Gateway,
    _advance_main,
    _bind_test_receipt,
    _damage_current_registration,
    _deep_json,
    _empty_pass_round,
    _interrupt_before_reuse_success,
    _loose_patch_blob,
    _modes,
    _save_bad_sibling_registration,
)
from test_external_review import lane as lane  # pytest fixtures
from test_external_review import vm_trims as vm_trims

from pilot1742 import external_review as review
from pilot1742.claims import ClaimStore
from pilot1742.delivery import EffectPending, Journal, RepoGateway, Stale
from pilot1742.domain import MODEL_FAMILY, parse_run_id, parse_sha
from pilot1742.executor import TicketExecutor
from pilot1742.github_app import (
    IdentityError,
    OutcomeUnknown,
    RequestNotSent,
    WriteRejected,
)
from pilot1742.patch_read import reads_candidate_patch
from pilot1742.review_policy import PolicyProtocolError
from pilot1742.review_round import normalize_graded_round
from pilot1742.workunit import DedicatedPilot, EligibilityProof, WorkUnit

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


def test_verifier_requires_all_three_conditions_against_frozen_revisions():
    prompt = review.VERIFIER_PROMPT
    assert "对照冻结的 merge_base 与 head" in prompt
    assert "失效场景在代码事实下真实存在" in prompt
    assert "由本次 PR 引入，而非变更前原本就有" in prompt
    assert "属于重要级别（正确性、安全、资金、数据丢失、不变量破坏或硬规格问题）" in prompt
    assert "三项全部成立才判成立，任一项不成立即判不成立" in prompt
    assert '"evidence":"具体文件、行号、merge_base 与 head 的前后差异及代码事实"' in prompt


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
    _advance_main(lane, env)
    assert lane.review_pr(1810)["reused_from"]["run_id"] == result["run_id"]
    assert sorted(_launches(lane)) == sorted(review.MODELS)


def test_reuse_accepts_jsonl_message_with_unicode_separators(lane, env):
    model = review.MODELS[0]
    scenario = "行分隔\u2028段分隔\u2029仍是同一条发现"
    _modes(lane, **{model: "PASS:raw-json"})
    _put(lane, f"fake-findings-{model}", json.dumps([_finding("细节", scenario=scenario)]))
    first = lane.review_pr(1810)
    assert first["publication"]["state"] == "success"
    assert [r["verdict"] for r in first["reviews"]] == ["PASS", "PASS"]

    target = review.ReviewTarget(**first["target"])
    worker = _run_folder(lane, first) / model
    launch, receipt = (review._read(worker / name) for name in ("launch.json", "receipt.json"))
    messages = [event["item"]["text"] for line in (worker / "events.jsonl").read_bytes().split(b"\n") if line
                if (event := json.loads(line)).get("item", {}).get("type") == "agent_message"]
    assert len(messages) == 1 and scenario in messages[0]
    assert review.validate_review(target, launch, receipt, worker, lane.source).verdict == "PASS"

    _advance_main(lane, env)
    [source] = lane.status(1810)
    assert lane._reviewer_blocked(source) is False
    result = lane.review_pr(1810)
    assert result["target"]["head_sha"] != first["target"]["head_sha"]
    assert result["publication"]["state"] == "success"
    assert result["reused_from"]["run_id"] == first["run_id"]
    assert sorted(_launches(lane)) == sorted(review.MODELS)


@pytest.mark.parametrize(("reused", "fault"), [
    (False, "双终态"), (False, "缺 success"), (False, "pending"),
    (False, "reconciled_not_applied"), (False, "损坏 JSON"), (False, "effects 链接"),
    (True, "双终态"), (True, "损坏 JSON"),
    *((reused, fault) for reused in (False, True)
      for fault in ("缺 result", "ID 不符", "ID 为布尔值", "SHA 不符", "状态不符", "描述不符", "共同描述不符")),
])
def test_reuse_requires_unique_done_success_journal(lane, env, tmp_path, reused, fault):
    old = lane.review_pr(1810)
    assert old["publication"]["state"] == "success"
    if reused:
        _advance_main(lane, env)
        original_run = old["run_id"]
        old = lane.review_pr(1810)
        assert old["reused_from"]["run_id"] == original_run
    effects = _run_folder(lane, old) / "effects"
    path = effects / "status-success.json"
    assert review.Journal(effects).done("status-success")
    if fault == "双终态":
        target = review.ReviewTarget(**old["target"])
        review._save(effects / "status-failure.json", {"state": "done", "result": {
            **old["publication"], "id": old["publication"]["id"] + 1, "state": "failure",
            "description": review._status_description(target, "failure"),
        }})
    elif fault == "缺 success":
        path.unlink()
    elif fault == "损坏 JSON":
        path.write_text("{")
    elif fault == "effects 链接":
        destination = tmp_path / "old-effects"
        effects.rename(destination)
        effects.symlink_to(destination, target_is_directory=True)
    elif fault == "缺 result":
        review._save(path, {"state": "done"})
    elif fault in ("ID 不符", "ID 为布尔值", "SHA 不符", "状态不符", "描述不符", "共同描述不符"):
        field, value = {"ID 不符": ("id", old["publication"]["id"] + 1),
                        "ID 为布尔值": ("id", True),
                        "SHA 不符": ("sha", "0" * 40), "状态不符": ("state", "pending"),
                        "描述不符": ("description", "另一轮的描述"),
                        "共同描述不符": ("description", "两份记录一致，但不绑定本轮")}[fault]
        publication = {**old["publication"], field: value}
        if fault == "共同描述不符":
            review._save(_run_folder(lane, old) / "outcome.json", {**old, "publication": publication})
        review._save(path, {"state": "done", "result": publication})
    else:
        review._save(path, {"state": fault})
    _advance_main(lane, env)

    result = lane.review_pr(1810)

    assert result["publication"]["state"] == "success" and "reused_from" not in result
    assert [r["verdict"] for r in result["reviews"]] == ["PASS", "PASS"]
    assert sorted(_launches(lane)) == sorted(review.MODELS * 2)


@pytest.mark.parametrize(("judgment", "verdict", "state"), [("不成立", "PASS", "success"), ("成立", "BLOCK", "failure")])
def test_important_is_deduplicated_and_verified_in_independent_worker(lane, judgment, verdict, state):
    _important(lane)
    _put(lane, "fake-verify", json.dumps(judgment))
    result = lane.review_pr(1810)
    assert (result["verdict"], result["state"]) == (verdict, state)
    assert lane.gateway.sent == ["pending", state]
    assert [r["verdict"] for r in result["reviews"]] == ["BLOCK", "BLOCK"]
    assert result["verifier"]["verdict"] == "VERIFIED"
    for outcome in [*result["reviews"], result["verifier"]]:
        assert set(outcome) == {"model", "verdict", "session_id", "reason", "findings", "container_id"}
    assert len({r["session_id"] for r in [*result["reviews"], result["verifier"]]}) == 3
    assert sorted(_launches(lane)[:2]) == sorted(review.MODELS) and _launches(lane)[2:] == [review.VERIFIER_MODEL]
    folder = _run_folder(lane, result)
    receipts = [review._read(folder / slot / "receipt.json") for slot in (*review.MODELS, _VERIFIER)]
    assert {slot: set(files) for slot, files in result["worker_digests"].items()} == {
        slot: {"launch.json", "receipt.json", "events.jsonl", "session.jsonl"} for slot in (*review.MODELS, _VERIFIER)
    }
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


@pytest.mark.parametrize("intermediate", [False, True])
def test_reuse_rejects_saved_pass_with_verifier_judgments(lane, env, intermediate):
    first = lane.review_pr(1810)
    corrupted = first
    if intermediate:
        _advance_main(lane, env)
        corrupted = lane.review_pr(1810)
        assert corrupted["reused_from"]["run_id"] == first["run_id"]
    assert corrupted["verifier"] is None
    graded = {**corrupted["graded_round"], "verified": {
        "F1": {"finding_id": "F1", "status": "不成立", "evidence": "源码核对"},
    }}
    assert normalize_graded_round(graded, "PASS") == graded
    review._save(_run_folder(lane, corrupted) / "outcome.json", {**corrupted, "graded_round": graded})
    _advance_main(lane, env)
    target = lane.target(1810, 1)
    assert target.patch_id == first["target"]["patch_id"]

    assert lane.reuse_source(target) is None
    result = lane.review_pr(1810)
    assert result["publication"]["state"] == "success" and "reused_from" not in result
    assert sorted(_launches(lane)) == sorted(review.MODELS * 2)


@pytest.mark.parametrize("field", ["verifier", "graded_round"])
def test_reuse_outcome_cannot_copy_verifier_evidence(lane, field):
    source = lane.review_pr(1810)
    judgment = {"finding_id": "F1", "status": "不成立", "evidence": "源码核对"}
    if field == "verifier":
        source[field] = {"verdict": "VERIFIED", "findings": [json.dumps(judgment)]}
    else:
        source[field]["verified"] = {"F1": judgment}
    target = review.ReviewTarget(**source["target"])

    with pytest.raises(PolicyProtocolError, match="沿用"):
        review._reuse_outcome(target, source, {})


@pytest.mark.parametrize("damage", ["missing-session", "truncated-session", "linked-session", "fifo-events"])
def test_reuse_source_requires_intact_finder_evidence(lane, env, damage):
    first = lane.review_pr(1810)
    assert (first["verdict"], first["publication"]["state"]) == ("PASS", "success")
    worker = _run_folder(lane, first) / review.MODELS[0]
    session = worker / "session.jsonl"
    if damage == "missing-session":
        session.unlink()
    elif damage == "truncated-session":
        session.write_bytes(b"")
    elif damage == "linked-session":
        session.symlink_to(session.rename(worker / "session.original.jsonl"))
    else:
        events = worker / "events.jsonl"
        events.unlink()
        os.mkfifo(events, 0o600)
    _advance_main(lane, env)

    def blocked(*_):
        pytest.fail("沿用检查读取无写端的 FIFO 时挂起")

    previous = signal.signal(signal.SIGALRM, blocked)
    signal.setitimer(signal.ITIMER_REAL, 5)
    try:
        result = lane.review_pr(1810)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, previous)
    assert result["target"]["patch_id"] == first["target"]["patch_id"]
    assert result["target"]["head_sha"] != first["target"]["head_sha"]
    assert result["publication"]["state"] == "success" and "reused_from" not in result
    assert [r["model"] for r in result["reviews"]] == list(review.MODELS)
    assert sorted(_launches(lane)) == sorted(review.MODELS * 2)


@pytest.mark.parametrize("replace_run_id", [False, True])
def test_reuse_cannot_mix_original_review_with_another_runs_admission(lane, env, monkeypatch, replace_run_id):
    monkeypatch.delenv("SANDCASTLE_APPARMOR_ABSENT", raising=False)
    first = lane.review_pr(1810)
    _advance_main(lane, env, rewrite="另一份补丁")
    monkeypatch.setenv("SANDCASTLE_APPARMOR_ABSENT", "accept")
    image = "sha256:" + "2" * 64
    (lane.source / ".git" / "fake-admission").write_text(image)
    (lane.state_root / "runs" / "fake-worker-image").write_text(image)
    other = lane.review_pr(1810)
    assert all([r["verdict"] for r in result["reviews"]] == ["PASS", "PASS"] for result in (first, other))
    assert first["target"]["patch_id"] != other["target"]["patch_id"]
    for model in review.MODELS:
        previous, current = (review._read(_run_folder(lane, result) / model / "receipt.json")
                             for result in (first, other))
        assert previous["image_id"] != current["image_id"]
        assert previous["isolation_contract"] != current["isolation_contract"]
    mismatched = {**first, "target": other["target"]}
    if replace_run_id:
        mismatched["run_id"] = other["run_id"]
    review._save(_run_folder(lane, first) / "outcome.json", mismatched)
    _advance_main(lane, env)
    target = lane.target(1810, 1)
    assert target.patch_id == first["target"]["patch_id"]
    assert lane.reuse_admission(target, other) is not None
    source = lane.reuse_source(target)
    admission = lane.reuse_admission(target, mismatched)

    result = lane.review_pr(1810)

    assert source is None and admission is None
    assert result["publication"]["state"] == "success" and "reused_from" not in result
    assert [r["verdict"] for r in result["reviews"]] == ["PASS", "PASS"]
    assert sorted(_launches(lane)) == sorted(review.MODELS * 3)


@pytest.mark.parametrize("field", ["run_id", "target"])
def test_mismatched_reused_outcome_prevents_fallback_to_older_pass(lane, env, field):
    first = lane.review_pr(1810)
    _advance_main(lane, env)
    reused = lane.review_pr(1810)
    assert reused["reused_from"]["run_id"] == first["run_id"]
    review._save(_run_folder(lane, reused) / "outcome.json", {**reused, field: first[field]})
    _advance_main(lane, env)
    target = lane.target(1810, 1)
    assert target.patch_id == first["target"]["patch_id"]

    assert lane.reuse_source(target) is None
    result = lane.review_pr(1810)

    assert result["publication"]["state"] == "success" and "reused_from" not in result
    assert sorted(_launches(lane)) == sorted(review.MODELS * 2)


@pytest.mark.parametrize("damage", [
    "工蜂目录丢失", "派发表损坏", "非法槽位路径", "空回执", "缺绑定字段", "派发ID不匹配", "非终态回执",
    "无派发记录", "进程记录损坏", "监督仍活着", "仅PID在途", "空槽位监督仍活着", "进程表不可读", "悬空链接",
    None, "已观察到监督退出但PID复用", "已完成但PID复用",
])
def test_reuse_checks_expected_receipts_even_for_older_stale_run(lane, env, monkeypatch, damage):
    earlier = lane.target(1810, 1)
    folder = lane.state_root / "runs" / earlier.key
    worker = folder / _VERIFIER
    binding = _bind_test_receipt(worker, earlier)
    stale = {
        "run_id": earlier.run_id, "target": asdict(earlier), "verdict": "STALE",
        "dispatched_slots": {"派发表损坏": _VERIFIER, "非法槽位路径": ["../outside"]}.get(damage, [_VERIFIER]),
    }
    live_pid = 4_000_000
    live_rows = []
    if damage in ("工蜂目录丢失", "派发表损坏", "非法槽位路径"):
        shutil.rmtree(worker)
    elif damage == "空回执":
        review._save(worker / "receipt.json", {})
    elif damage == "缺绑定字段":
        review._save(worker / "receipt.json", {"status": "failed"})
    elif damage == "派发ID不匹配":
        review._save(worker / "receipt.json", {**binding, "status": "failed", "launch_id": "另一轮派发"})
    elif damage == "非终态回执":
        review._save(worker / "receipt.json", {**binding, "status": "running"})
    elif damage == "无派发记录":
        (worker / "launch.json").unlink()
    elif damage == "进程记录损坏":
        (worker / "process.json").write_text("{")
    elif damage in ("监督仍活着", "空槽位监督仍活着"):
        active = worker if damage == "监督仍活着" else folder / "retired-worker"
        live_rows.append((live_pid, 1, "S", f"node worker --output-dir {active}"))
    elif damage in ("仅PID在途", "已观察到监督退出但PID复用", "已完成但PID复用"):
        live_rows.append((live_pid, 1, "S", "unrelated-process"))
        review._save(worker / "process.json", {**binding, "pid": live_pid})
        if damage == "已观察到监督退出但PID复用":
            review._save(worker / "receipt.json", {**binding, "status": "failed",
                                                   "failure_reason": "SupervisorExitedWithoutReceipt"})
        elif damage == "已完成但PID复用":
            stale.update(stale_from_verdict="FAILED", state="error")
    elif damage == "悬空链接":
        (folder / "retired-worker").symlink_to(folder / "not-found", target_is_directory=True)
    review._save(folder / "outcome.json", stale)
    passed = lane.review_pr(1810, 2)
    assert [r["verdict"] for r in passed["reviews"]] == ["PASS", "PASS"]
    _advance_main(lane, env)
    target = lane.target(1810, 1)
    assert target.head_sha != earlier.head_sha
    assert target.patch_id == earlier.patch_id == passed["target"]["patch_id"]

    real_ps = review._ps_rows

    def rows():
        if damage == "进程表不可读":
            raise subprocess.TimeoutExpired(["ps"], 1)
        return [*real_ps(), *live_rows]

    reusable = damage in (None, "已观察到监督退出但PID复用", "已完成但PID复用")
    # 进程表无法读取时不允许启动新工蜂。该用例验证历史判断，其余用例走完整替代路径。
    with monkeypatch.context() as scoped:
        scoped.setattr(review, "_ps_rows", rows)
        assert lane._settled({"target": asdict(earlier), "outcome": stale}) is reusable
        assert lane._reuse_source(target) == (passed if reusable else None)
        if damage == "进程表不可读":
            return
        result = lane.review_pr(1810)
    assert result["publication"]["state"] == "success"
    if reusable:
        assert result["reused_from"]["run_id"] == passed["run_id"]
    else:
        assert "reused_from" not in result
        assert [r["verdict"] for r in result["reviews"]] == ["PASS", "PASS"]
    assert sorted(_launches(lane)) == sorted(review.MODELS * (1 if reusable else 2))


def test_reuse_rejects_historical_row_not_matching_registered_directory(lane, env):
    first = lane.review_pr(1810)
    stray = lane.state_root / "runs" / "r0-p1810-重复目录"
    review._save(stray / "target.json", first["target"])
    review._save(stray / "outcome.json", first)
    _advance_main(lane, env)

    assert lane.reuse_source(lane.target(1810, 1)) is None


@pytest.mark.parametrize(("field", "value"), [
    ("review_contract", None), ("review_contract", ""), ("review_contract", "非摘要"),
    ("policy_version", None), ("policy_version", ""), ("attempt", True), ("run_id", ""),
    ("review_contract", "sha256:" + "0" * 64),
])
def test_reuse_checks_all_registrations_before_filtering_by_patch(lane, env, field, value):
    first = lane.review_pr(1810)
    original = review.ReviewTarget(**first["target"])
    (lane.source / "changed-0").write_text("另一份补丁\n")
    git(lane.source, "commit", "-qam", "登记另一份可重算的补丁")
    unrelated_head = git(lane.source, "rev-parse", "HEAD")
    git(lane.source, "checkout", "-q", original.head_sha)
    patch = review.patch_identity(lane.source, original.merge_base_sha, unrelated_head)
    unrelated = replace(original, head_sha=unrelated_head, patch_id=patch,
                        attempt=2, registered_at_ns=original.registered_at_ns + 1)
    damaged = replace(unrelated, **{field: value})
    review._save(lane.state_root / "runs" / damaged.key / "target.json", asdict(damaged))
    _advance_main(lane, env)
    target = lane.target(1810, 1)
    assert target.patch_id == original.patch_id != unrelated.patch_id
    expected = first if value == "sha256:" + "0" * 64 else None
    assert lane.reuse_source(target) == expected


def test_misfiled_cross_pr_pass_prevents_reuse_even_with_original_directory(lane, env, monkeypatch, tmp_path):
    first = lane.review_pr(1810)
    with monkeypatch.context() as scoped:
        scoped.setitem(lane.gateway.pr, "number", 1811)
        foreign = lane.review_pr(1811)
    old_target = review.ReviewTarget(**first["target"])
    foreign_target = review.ReviewTarget(**foreign["target"])
    assert foreign["publication"]["state"] == "success"
    assert [r["verdict"] for r in foreign["reviews"]] == ["PASS", "PASS"]
    assert lane.reuse_admission(foreign_target, foreign) is not None
    misplaced = lane.state_root / "runs" / replace(old_target, attempt=2).key
    misplaced.mkdir()
    for name in ("target.json", "outcome.json"):
        shutil.copyfile(_run_folder(lane, foreign) / name, misplaced / name)
    _advance_main(lane, env)
    target = lane.target(1810, 1)
    assert target.patch_id == foreign_target.patch_id == old_target.patch_id

    assert lane.reuse_source(target) is None
    assert lane.reuse_admission(target, foreign) is None
    sent, launches = list(lane.gateway.sent), _launches(lane)
    with pytest.raises(EffectPending, match="同 PR 存在无效或错放的 run 登记"):
        lane.review_pr(1810)
    assert lane.gateway.sent == sent and _launches(lane) == launches

    misplaced.rename(tmp_path / "misplaced")
    result = lane.review_pr(1810)

    assert result["publication"]["state"] == "success" and "reused_from" not in result
    assert [r["verdict"] for r in result["reviews"]] == ["PASS", "PASS"]
    assert sorted(_launches(lane)) == sorted(review.MODELS * 3)


@pytest.mark.parametrize("field", ["run_id", "model"])
def test_reuse_admission_requires_receipts_bound_to_registered_target_and_slot(lane, field):
    first = lane.review_pr(1810)
    target = review.ReviewTarget(**first["target"])
    path = _run_folder(lane, first) / review.MODELS[0] / "receipt.json"
    receipt = review._read(path)
    assert lane.reuse_admission(target, first) is not None
    review._save(path, {**receipt, field: "不匹配"})

    assert lane.reuse_admission(target, first) is None


@pytest.mark.parametrize("reuse_marker", ["缺字段", "空值", "空 run_id", "仍有派发痕迹"])
def test_reuse_does_not_fall_back_to_older_pass_when_latest_review_loses_session(lane, env, reuse_marker):
    first = lane.review_pr(1810, 1)
    latest = lane.review_pr(1810, 2)
    assert all(r["publication"]["state"] == "success" and "reused_from" not in r for r in (first, latest))
    assert first["target"]["head_sha"] == latest["target"]["head_sha"]
    assert first["target"]["patch_id"] == latest["target"]["patch_id"]
    folder = _run_folder(lane, latest)
    (folder / review.MODELS[0] / "session.jsonl").unlink()
    if reuse_marker != "缺字段":
        if reuse_marker == "空值":
            latest["reused_from"] = None
        else:
            latest["reused_from"] = {"run_id": first["run_id"] if reuse_marker == "仍有派发痕迹" else ""}
            latest["reviews"] = []
        review._save(folder / "outcome.json", latest)
    _advance_main(lane, env)

    result = lane.review_pr(1810, 1)

    assert result["target"]["head_sha"] != latest["target"]["head_sha"]
    assert result["target"]["patch_id"] == latest["target"]["patch_id"]
    assert result["publication"]["state"] == "success" and "reused_from" not in result
    assert sorted(_launches(lane)) == sorted(review.MODELS * 3)


def test_reuse_source_revalidates_independence_even_with_matching_digests(lane, env):
    first = lane.review_pr(1810)
    assert (first["verdict"], first["publication"]["state"]) == ("PASS", "success")
    folder = _run_folder(lane, first)
    receipt = folder / review.MODELS[1] / "receipt.json"
    shared = first["reviews"][0]["container_id"]
    review._save(receipt, {**review._read(receipt), "container_id": shared})
    first["reviews"][1]["container_id"] = shared
    first["worker_digests"] = lane._worker_digests(folder)
    review._save(folder / "outcome.json", first)
    _advance_main(lane, env)

    result = lane.review_pr(1810)

    assert result["target"]["patch_id"] == first["target"]["patch_id"]
    assert result["target"]["head_sha"] != first["target"]["head_sha"]
    assert result["verdict"] == "PASS" and "reused_from" not in result
    assert sorted(_launches(lane)) == sorted(review.MODELS * 2)


@pytest.mark.parametrize("command", [
    None,
    "echo 补丁",
    "git -c diff.external=echo diff --ext-diff {merge_base_sha} {head_sha}",
    "git -c diff.test.textconv=echo diff --textconv {merge_base_sha} {head_sha}",
], ids=["no-tool", "echo", "external-diff", "textconv"])
def test_verifier_rejects_missing_or_forged_patch_read(lane, command):
    _important(lane)
    _put(lane, "fake-verify", json.dumps("不成立"))
    if command is None:
        _put(lane, "fake-mode-grok-4.7", "VERIFIED:notool")
    else:
        target = lane.target(1810, 1)
        valid_command = _DIFF.format(**vars(target))
        patch_output = review._git(lane.source, *valid_command.split()[1:]).decode()
        assert reads_candidate_patch(valid_command, patch_output, review.frozen_patch(lane.source, target))
        _put(lane, "fake-verifier-cmd", command)
        _put(lane, "fake-verifier-stdout", patch_output)
    result = lane.review_pr(1810)
    assert (result["verdict"], result["state"], result["graded_round"]) == ("FAILED", "error", None)
    assert result["verifier"]["reason"] == (
        "核实器未读取冻结候选补丁（无成功的 git diff/show 指名 head 并在输出里出现冻结补丁内容），核实结论不采信"
    )
    assert lane.gateway.sent == ["pending", "error"]


@pytest.mark.parametrize(("name", "value", "reason"), [
    ("fake-mode-grok-4.7", "PASS", "VERDICT 不符"),
    ("fake-verify", '["不是 JSON"]', "JSON"),
    ("fake-verify", "[]", "缺少核实结论"),
    ("fake-verify", json.dumps([json.dumps({"status": "不成立", "evidence": "a.py:1"})]), "规定字段"),
    ("fake-verifier-session", review.MODELS[0], "session"),
])
def test_verifier_requires_valid_protocol(lane, name, value, reason):
    _important(lane)
    _put(lane, "fake-verify", json.dumps("不成立"))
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


def test_shared_finder_session_never_dispatches_verifier(lane):
    _important(lane)
    _put(lane, "fake-finder-session", "same-session")
    result = lane.review_pr(1810)
    assert {finder["session_id"] for finder in result["reviews"]} == {"same-session"}
    assert result["state"] == "error" and result["verifier"] is None and "复用" in result["failure_reason"]
    assert sorted(_launches(lane)) == sorted(review.MODELS)


@pytest.mark.parametrize("finder", review.MODELS)
@pytest.mark.parametrize("short", [False, True])
def test_verifier_cannot_reuse_a_finder_container_even_with_distinct_sessions(lane, finder, short):
    _important(lane)
    if short:
        _put(lane, f"fake-finder-container-{finder}", "d" * 64)
    _put(lane, "fake-verifier-container", f"{finder} 12" if short else finder)
    result = lane.review_pr(1810)
    reviews = {r["model"]: r for r in result["reviews"]}
    verifier = result["verifier"]
    assert verifier["verdict"] == "VERIFIED"
    if short:
        assert (len(verifier["container_id"]), len(reviews[finder]["container_id"])) == (12, 64)
        assert reviews[finder]["container_id"].startswith(verifier["container_id"])
    else:
        assert verifier["container_id"] == reviews[finder]["container_id"]
    assert verifier["session_id"] not in {r["session_id"] for r in reviews.values()}
    assert (result["verdict"], result["state"]) == ("FAILED", "error") and "容器" in result["failure_reason"]
    assert lane.gateway.sent == ["pending", "error"]


@pytest.mark.parametrize("short", [False, True])
def test_shared_finder_container_is_rejected_before_verifier_dispatch(lane, short):
    _important(lane)
    _put(lane, "fake-finder-container", "d" * 64)
    if short:
        _put(lane, f"fake-finder-container-{review.MODELS[0]}", "d" * 12)
    result = lane.review_pr(1810)
    assert len({r["session_id"] for r in result["reviews"]}) == 2
    assert [len(r["container_id"]) for r in result["reviews"]] == ([12, 64] if short else [64, 64])
    assert (result["verdict"], result["state"], result["verifier"]) == ("FAILED", "error", None)
    assert "两独审复用了容器" in result["failure_reason"]
    assert sorted(_launches(lane)) == sorted(review.MODELS) and lane.gateway.sent == ["pending", "error"]


def test_container_prefix_check_ignores_case_and_preserves_distinct_short_ids():
    assert not review._containers_distinct(["a" * 64, "b" * 12, "A" * 12])
    assert review._containers_distinct(["a" * 12, "b" * 12, "c" * 64])


@pytest.mark.parametrize("short", [False, True])
def test_legacy_stale_recovery_also_rejects_shared_finder_container(lane, monkeypatch, short):
    stale = _publish_stale(lane, monkeypatch)
    folder = _run_folder(lane, stale)
    first, second = (folder / m / "receipt.json" for m in review.MODELS)
    review._save(first, {**review._read(first), "container_id": "e" * 64})
    review._save(second, {**review._read(second), "container_id": "e" * (12 if short else 64)})
    target = replace(review.ReviewTarget(**stale["target"]), policy_version="external-pr-v1", review_contract="")
    stale = {**stale, "target": asdict(target)}
    publisher = review.StatusPublisher(lane.gateway, target, folder, lane.state_root / "status-locks")
    assert lane.recover_stale(target, folder, publisher, stale)["recovery_refused"] == "两独审复用了容器"
    assert lane.gateway.sent == ["pending"]


def test_interrupted_attempt_adopts_verifier_without_new_dispatch_or_quota(lane, monkeypatch):
    _important(lane)
    real = lane.run_verifier

    def interrupted(*args, **kwargs):
        real(*args, **kwargs)
        raise KeyboardInterrupt

    monkeypatch.setattr(lane, "run_verifier", interrupted)
    with pytest.raises(KeyboardInterrupt):
        lane.review_pr(1810)
    launched = _launches(lane)
    assert launched[-1] == review.VERIFIER_MODEL and len(launched) == 3
    assert lane.gateway.sent == ["pending"]
    run_reviewers, get_pr = lane.run_reviewers, lane.gateway.get_pr
    awaiting_adoption = False

    def completed_finders(*args):
        nonlocal awaiting_adoption
        outcomes = run_reviewers(*args)
        awaiting_adoption = True
        return outcomes

    def adopt(*args, **kwargs):
        nonlocal awaiting_adoption
        assert awaiting_adoption and (args[1] / _VERIFIER / "launch.json").is_file()
        awaiting_adoption = False
        return real(*args, **kwargs)

    def read_pr(number):
        assert not awaiting_adoption, "收养已有核实器时不走首次派发检查"
        return get_pr(number)

    monkeypatch.setattr(lane, "run_reviewers", completed_finders)
    monkeypatch.setattr(lane, "run_verifier", adopt)
    monkeypatch.setattr(lane.gateway, "get_pr", read_pr)
    monkeypatch.setenv(review.DAILY_INPUT_CAP_ENV, "1")
    assert lane.review_pr(1810)["verdict"] == "BLOCK"
    assert _launches(lane) == launched and lane.gateway.sent == ["pending", "failure"]


@pytest.mark.parametrize("lost", ["finder-directory", "finder-launch-json", "verifier-launch-json"])
def test_dispatched_verifier_with_lost_evidence_finishes_without_redispatch(lane, monkeypatch, lost):
    _important(lane)
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    worker = folder / _VERIFIER
    run_verifier = lane.run_verifier

    def interrupt_after_receipt(*args, **kwargs):
        run_verifier(*args, **kwargs)
        raise KeyboardInterrupt

    with monkeypatch.context() as scoped:
        scoped.setattr(lane, "run_verifier", interrupt_after_receipt)
        with pytest.raises(KeyboardInterrupt):
            lane.review_pr(1810)
    launched = _launches(lane)
    assert len(launched) == 3 and launched[-1] == review.VERIFIER_MODEL
    assert (worker / "launch.json").is_file() and not (folder / "outcome.json").exists()
    receipt = (worker / "receipt.json").read_bytes()
    quota_checks = []
    monkeypatch.setattr(lane, "admit_quota", lambda: quota_checks.append(True))
    finder = folder / review.MODELS[0]
    if lost == "finder-directory":
        shutil.rmtree(finder)
        with pytest.raises(EffectPending, match="已派发 reviewer 未到终态"):
            lane.review_pr(1810)
        assert lane.gateway.sent == ["pending"]
        assert not (folder / "outcome.json").exists() and not finder.exists()
        assert _launches(lane) == launched and not quota_checks
        assert (worker / "receipt.json").read_bytes() == receipt
        return
    if lost == "finder-launch-json":
        (finder / "launch.json").unlink()
        assert (finder / "process.json").is_file()
        assert review._read_terminal_receipt(finder, target, require_dispatch_binding=True) is not None
    else:
        (finder / "events.jsonl").unlink()
        (worker / "launch.json").unlink()

    result = lane.review_pr(1810)

    assert _launches(lane) == launched and lane.gateway.sent == ["pending", "error"]
    assert not quota_checks
    assert (result["verdict"], result["publication"]["state"]) == ("FAILED", "error")
    assert result["reviews"][0]["verdict"] == result["verifier"]["verdict"] == "FAILED"
    assert result["reviews"][1]["verdict"] == "BLOCK"
    if lost == "finder-launch-json":
        assert result["reviews"][0]["reason"] == "核实器已派发但发现者派发记录缺失"
    assert (worker / "receipt.json").read_bytes() == receipt
    assert review._read(folder / "outcome.json") == result


@pytest.mark.parametrize("slot", [review.MODELS[0], _VERIFIER], ids=["发现者", "核实器"])
@pytest.mark.parametrize("resume", ["同步", "重启", "仅进程登记"])
def test_read_launch_failure_is_bound_after_exit(lane, monkeypatch, slot, resume):
    if slot == _VERIFIER:
        _important(lane)
    _modes(lane, **{review._slot_model(slot): "read-launch-failure"})
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    worker = folder / slot
    settle = lane._settle_dispatched
    captured = {}

    def capture(target, current, folder, process=None):
        if current == slot and process is not None:
            assert process.wait(timeout=10) == 1
            captured.update(review._read(worker / "receipt.json"))
            assert review._read_terminal_receipt(worker, target, require_dispatch_binding=True) is None
            if resume != "同步":
                raise KeyboardInterrupt
        return settle(target, current, folder, process)

    monkeypatch.setattr(lane, "_settle_dispatched", capture)
    if resume != "同步":
        with pytest.raises(KeyboardInterrupt):
            lane.review_pr(1810)
        assert lane.gateway.sent == ["pending"] and not (folder / "outcome.json").exists()
        launches = sorted(_launches(lane))
        if resume == "仅进程登记":
            (worker / "launch.json").unlink()
    result = lane.review_pr(1810)

    assert (result["verdict"], result["publication"]["state"]) == ("FAILED", "error")
    assert lane.gateway.sent == ["pending", "error"]
    if resume != "同步":
        assert sorted(_launches(lane)) == launches
    failed = result["verifier"] if slot == _VERIFIER else result["reviews"][0]
    assert failed["verdict"] == "FAILED"
    process = review._read(worker / "process.json")
    receipt = review._read_terminal_receipt(worker, target, require_dispatch_binding=True)
    assert receipt == {
        **captured, **{field: getattr(target, field) for field in review._TARGET_RECEIPT_FIELDS},
        "launch_id": process["launch_id"], "model": review._slot_model(slot), "host_observed_exit": True,
    }
    monkeypatch.setattr(review, "_ps_rows", lambda: [(process["pid"], 1, "S", "无关进程")])
    lane.adopted_exit_timeout = 0
    lane._wait_adopted_exit(worker, target)
    assert lane._dispatched_unfinished(folder, target=target) == []


@pytest.mark.parametrize("damage", [
    "其他阶段", "成功状态", "已有监督锁", "已有监督登记", "错误派发ID", "错误模型",
    "带目标字段", "带卷名", "带容器ID", "非安全权限", "孤立回执",
])
def test_read_launch_failure_keeps_unverified_receipt(lane, monkeypatch, damage):
    slot = review.MODELS[0]
    _modes(lane, **{slot: "read-launch-failure"})
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    worker = folder / slot
    path = worker / "receipt.json"
    settle = lane._settle_dispatched
    captured = []

    def damage_receipt(target, current, folder, process=None):
        if current == slot:
            assert process is not None and process.wait(timeout=10) == 1
            receipt = review._read(path)
            receipt.update({
                "其他阶段": {"phase": "controller"}, "成功状态": {"status": "completed"},
                "错误派发ID": {"launch_id": "其他派发"}, "错误模型": {"model": "其他模型"},
                "带目标字段": {"run_id": target.run_id}, "带卷名": {"volume": None},
                "带容器ID": {"container_id": None},
            }.get(damage, {}))
            review._save(path, receipt)
            if damage == "已有监督锁":
                (worker / "supervisor.lock").touch()
            elif damage == "已有监督登记":
                review._save(worker / "supervisor.json", {
                    **review._read(worker / "launch.json"), "process_pid": process.pid,
                })
            elif damage == "非安全权限":
                path.chmod(0o666)
            elif damage == "孤立回执":
                (worker / "process.json").unlink()
                (worker / "launch.json").unlink()
            captured.append(path.read_bytes())
        return settle(target, current, folder, process)

    monkeypatch.setattr(lane, "_settle_dispatched", damage_receipt)
    with pytest.raises(EffectPending):
        lane.review_pr(1810)
    assert captured == [path.read_bytes()]
    assert review._read_terminal_receipt(worker, target, require_dispatch_binding=True) is None
    assert lane.gateway.sent == ["pending"] and not (folder / "outcome.json").exists()
    assert (lane.checkout_root / target.run_id / slot).is_dir()


@pytest.mark.parametrize("slot", [review.MODELS[0], review.MODELS[1], _VERIFIER],
                         ids=["并行发现者", "同时有其他待对账的发现者", "核实器"])
def test_settle_checkout_ps_timeout_stops_publication_and_final_cleanup(lane, monkeypatch, slot):
    if slot == _VERIFIER:
        _important(lane)
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    cleanup = lane.cleanup_checkout
    rows = review._ps_rows
    context = threading.local()
    reads = []

    if slot == review.MODELS[1]:
        run_review = lane.run_review

        def review_with_other_pending(target, model, folder):
            if model == review.MODELS[0]:
                raise EffectPending("第一位发现者另有待对账事项")
            return run_review(target, model, folder)

        monkeypatch.setattr(lane, "run_review", review_with_other_pending)

    def checkout_cleanup(target, current, folder, **kwargs):
        context.affected = current == slot
        try:
            return cleanup(target, current, folder, **kwargs)
        finally:
            context.affected = False

    def read_rows():
        if getattr(context, "affected", False):
            reads.append(None)
            if len(reads) == 1:
                raise subprocess.TimeoutExpired("ps", 15.0)
        return rows()

    monkeypatch.setattr(lane, "cleanup_checkout", checkout_cleanup)
    monkeypatch.setattr(review, "_ps_rows", read_rows)
    with pytest.raises(EffectPending, match="无法核查监督进程表") as caught:
        lane.review_pr(1810)
    assert isinstance(caught.value.__cause__, subprocess.TimeoutExpired)
    assert len(reads) == 1 and lane.gateway.sent == ["pending"]
    assert not (folder / "outcome.json").exists()
    assert (folder / slot / "receipt.json").is_file()
    assert (lane.checkout_root / target.run_id / slot / "changed-0").read_text() == "0"


@pytest.mark.parametrize("lost", ["finder", "finder-launch", "verifier-receipt", None])
def test_verifier_dispatch_without_launch_is_settled_without_redispatch(lane, monkeypatch, lost):
    finder = review.MODELS[0]
    _modes(lane, **{finder: "BLOCK"})
    _put(lane, "fake-verify", json.dumps("成立"))
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    worker = folder / _VERIFIER
    cleanup = lane.cleanup_checkout

    def interrupt_after_exit(target, slot, folder, **kwargs):
        if slot == _VERIFIER:
            raise KeyboardInterrupt
        return cleanup(target, slot, folder, **kwargs)

    with monkeypatch.context() as scoped:
        scoped.setattr(lane, "cleanup_checkout", interrupt_after_exit)
        with pytest.raises(KeyboardInterrupt):
            lane.review_pr(1810)
    launches = _launches(lane)
    pid = review._read(worker / "process.json")["pid"]
    assert not any(row[0] == pid for row in review._ps_rows())
    assert not (folder / "outcome.json").exists()
    findings = review._read(worker / "receipt.json")["result"]["findings"]
    assert [json.loads(f)["status"] for f in findings] == ["成立"]
    (worker / "launch.json").unlink()
    if lost == "finder":
        shutil.rmtree(folder / finder)
    elif lost == "finder-launch":
        (folder / finder / "launch.json").unlink()
    elif lost == "verifier-receipt":
        (worker / "receipt.json").unlink()
        for name in ("events.jsonl", "session.jsonl", "supervisor.json", "supervisor.lock", "supervisor.log"):
            (worker / name).unlink(missing_ok=True)
    if lost == "finder-launch":
        # 保留进程绑定以确认已退出；容器未确认关闭时仍不得回收 checkout。
        path = worker / "receipt.json"
        review._save(path, {**review._read(path), "container_closed": False})

    def no_quota():
        pytest.fail("已有核实器派发痕迹，不得检查发现者派发额度")

    monkeypatch.setattr(lane, "admit_quota", no_quota)
    if lost == "finder":
        with pytest.raises(EffectPending, match="已派发 reviewer 未到终态"):
            lane.review_pr(1810)
        assert _launches(lane) == launches and lane.gateway.sent == ["pending"]
        assert not (folder / "outcome.json").exists()
        return
    result = lane.review_pr(1810)

    assert _launches(lane) == launches and lane.gateway.sent == ["pending", "error"]
    assert (result["verdict"], result["publication"]["state"]) == ("FAILED", "error")
    assert review._read(folder / "outcome.json") == result
    if lost == "finder-launch":
        reason = "核实器派发与本轮发现不符"
        assert result["reviews"][0]["reason"] == "核实器已派发但发现者派发记录缺失"
    else:
        reason = "核实器已派发但缺少 launch.json"
        assert result["reviews"][0]["verdict"] == "BLOCK"
    assert (result["verifier"]["verdict"], result["verifier"]["reason"]) == ("FAILED", reason)
    if lost == "verifier-receipt":
        assert review._read(worker / "receipt.json")["failure_reason"] == "SupervisorExitedWithoutReceipt"
    if lost is not None:
        assert review._read(worker / "checkout-cleanup.json")["state"] == "retained"
        assert (lane.checkout_root / target.run_id / _VERIFIER).is_dir()
    else:
        assert not (lane.checkout_root / target.run_id / _VERIFIER).exists()


@pytest.mark.parametrize("marker", ["绑定回执", "孤立回执", "supervisor.log", "悬空链接"])
def test_dispatched_finders_without_launch_are_adopted_without_redispatch(lane, monkeypatch, marker):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    receipts = {}
    for model in review.MODELS:
        assert lane.run_review(target, model, folder).verdict == "PASS"
        worker = folder / model
        receipts[model] = (worker / "receipt.json").read_bytes()
        (worker / "launch.json").unlink()
        if marker != "绑定回执":
            (worker / "process.json").unlink()
    first, second = (folder / model for model in review.MODELS)
    if marker in ("supervisor.log", "悬空链接"):
        for name in (*review._DISPATCH_MARKERS, "checkout-cleanup.json"):
            if name != "supervisor.log":
                (second / name).unlink(missing_ok=True)
        if marker == "悬空链接":
            (second / "supervisor.log").unlink()
            (second / "supervisor.log").symlink_to(second / "不存在")
        checkout = lane.checkout_root / target.run_id / second.name
        checkout.mkdir(parents=True)
        with pytest.raises(EffectPending, match="已有派发痕迹"):
            lane.cleanup_checkout(target, second.name, folder, preparing=True)
        assert checkout.is_dir()

    def no_new_work(*args, **kwargs):
        pytest.fail("发现者都已派发，不得重新准入或准备 checkout")

    monkeypatch.setattr(lane, "admit_quota", no_new_work)
    monkeypatch.setattr(review, "prepare_review", no_new_work)
    monkeypatch.setattr(review, "_ps_rows", lambda: [])
    if marker == "绑定回执":
        result = lane.review_pr(1810)
        assert result["publication"]["state"] == "error"
        assert [(r["model"], r["verdict"], r["reason"]) for r in result["reviews"]] == [
            (model, "FAILED", "工蜂已有派发痕迹但缺少 launch.json，不再重复派发") for model in review.MODELS
        ]
        assert (second / "receipt.json").read_bytes() == receipts[second.name]
    else:
        assert lane._dispatched_unfinished(folder, target=target) == list(review.MODELS)
        with pytest.raises(EffectPending, match="监督进程未见终态"):
            lane.review_pr(1810)
        assert not (folder / "outcome.json").exists()
        assert lane.gateway.sent == ["pending"]
        if marker == "孤立回执":
            assert (second / "receipt.json").read_bytes() == receipts[second.name]
    assert (first / "receipt.json").read_bytes() == receipts[first.name]
    assert not any((worker / "launch.json").exists() for worker in (first, second))
    assert _launches(lane) == list(review.MODELS)


def test_empty_launch_id_cannot_pass_final_validation_or_round(lane, monkeypatch):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    assert [o.verdict for o in lane.run_reviewers(target, folder)] == ["PASS", "PASS"]
    worker = folder / review.MODELS[0]
    launch, receipt = (review._read(worker / name) for name in ("launch.json", "receipt.json"))
    launch["launch_id"] = receipt["launch_id"] = ""
    review._save(worker / "launch.json", launch)
    review._save(worker / "receipt.json", receipt)
    launches = _launches(lane)
    monkeypatch.setattr(review, "_ps_rows", lambda: [])

    assert review._read_terminal_receipt(worker, target, require_dispatch_binding=True) is None
    direct = review.validate_review(target, launch, receipt, worker, lane.source)
    assert (direct.verdict, direct.reason) == ("FAILED", "监督回执与本次 launch intent 不符")
    with pytest.raises(EffectPending, match="派发身份冲突或不明"):
        lane.review_pr(1810)
    assert not (folder / "outcome.json").exists()
    assert lane.gateway.sent == ["pending"] and _launches(lane) == launches


@pytest.mark.parametrize("has_receipt", [True, False])
def test_empty_launch_record_never_falls_back_to_exited_process(lane, monkeypatch, has_receipt):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    slot = review.MODELS[0]
    assert lane.run_review(target, slot, folder).verdict == "PASS"
    worker = folder / slot
    path = worker / "receipt.json"
    original = path.read_bytes()
    launches = _launches(lane)
    (worker / "launch.json").write_text("{}")
    if not has_receipt:
        path.unlink()
    monkeypatch.setattr(review, "_ps_rows", lambda: [])

    assert review._read_terminal_receipt(worker, target, require_dispatch_binding=True) is None
    with pytest.raises(EffectPending, match="派发身份冲突或不明"):
        lane.review_pr(1810)

    assert (path.read_bytes() if path.exists() else None) == (original if has_receipt else None)
    assert not (folder / "outcome.json").exists()
    assert lane.gateway.sent == ["pending"] and _launches(lane) == launches


@pytest.mark.parametrize("dispatch_record", ["process.json", "supervisor.json"])
def test_synthesized_receipt_stays_bound_after_interrupt_and_pid_reuse(lane, monkeypatch, dispatch_record):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    slot = review.MODELS[0]
    assert lane.run_review(target, slot, folder).verdict == "PASS"
    worker = folder / slot
    launch = review._read(worker / "launch.json")
    process = review._read(worker / "process.json")
    pid = process["pid"]
    (worker / "launch.json").unlink()
    if dispatch_record == "supervisor.json":
        supervisor = {key: launch[key] for key in (*review._TARGET_RECEIPT_FIELDS, "launch_id", "model")}
        review._save(worker / dispatch_record, {**supervisor, "process_pid": pid})
        (worker / "process.json").unlink()
    else:
        (worker / "supervisor.json").unlink(missing_ok=True)
    path = worker / "receipt.json"
    path.unlink()
    launches = _launches(lane)
    monkeypatch.setattr(review, "_ps_rows", lambda: [])
    save = review._save

    def interrupt_after_receipt(path_to_save, value):
        save(path_to_save, value)
        if path_to_save == path:
            raise KeyboardInterrupt

    with monkeypatch.context() as scoped:
        scoped.setattr(review, "_save", interrupt_after_receipt)
        with pytest.raises(KeyboardInterrupt):
            lane.review_pr(1810)
    assert not (folder / "outcome.json").exists() and lane.gateway.sent == ["pending"]
    receipt = review._read(path)
    assert (receipt["failure_reason"], receipt["launch_id"], receipt["model"]) == (
        "SupervisorExitedWithoutReceipt", process["launch_id"], slot,
    )
    assert all(receipt[k] == getattr(target, k) for k in review._TARGET_RECEIPT_FIELDS)

    monkeypatch.setattr(review, "_ps_rows", lambda: [(pid, pid, "S", "复用了 PID 的无关进程")])
    assert review._read_terminal_receipt(worker, target, require_dispatch_binding=True) == receipt
    result = lane.review_pr(1810)

    assert (result["verdict"], result["publication"]["state"]) == ("FAILED", "error")
    assert lane.gateway.sent == ["pending", "error"] and _launches(lane) == launches
    assert review._read(path) == receipt


@pytest.mark.parametrize("missing", ["base_sha", "merge_base_sha", "controller_code_head"])
def test_incomplete_supervisor_cannot_settle_or_bind_receipt(lane, monkeypatch, missing):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    slot = review.MODELS[0]
    assert lane.run_review(target, slot, folder).verdict == "PASS"
    worker = folder / slot
    path = worker / "receipt.json"
    original = review._read(path)
    launch = review._read(worker / "launch.json")
    supervisor = {key: launch[key] for key in (*review._TARGET_RECEIPT_FIELDS, "launch_id", "model")}
    del supervisor[missing]
    pid = review._read(worker / "process.json")["pid"]
    review._save(worker / "supervisor.json", {**supervisor, "process_pid": pid})
    (worker / "launch.json").unlink()
    (worker / "process.json").unlink()
    path.unlink()
    launches = _launches(lane)
    monkeypatch.setattr(review, "_ps_rows", lambda: [])

    with pytest.raises(EffectPending, match="监督进程未见终态"):
        lane.review_pr(1810)
    assert not path.exists()

    review._save(path, original)
    assert review._read_terminal_receipt(worker, target) is None
    with pytest.raises(EffectPending, match="监督进程未见终态"):
        lane.review_pr(1810)
    assert review._read(path) == original and not (folder / "outcome.json").exists()
    assert lane.gateway.sent == ["pending"] and _launches(lane) == launches


@pytest.mark.parametrize("kind", [
    "缺 base_sha", "无效 PID", "损坏 JSON", "非对象 JSON", "深层 JSON", "悬空符号链接", "FIFO",
])
def test_invalid_supervisor_never_falls_back_to_exited_launcher(lane, monkeypatch, kind):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    slot = review.MODELS[0]
    assert lane.run_review(target, slot, folder).verdict == "PASS"
    worker = folder / slot
    checkout = lane.checkout_root / target.run_id / slot
    checkout.mkdir()
    launch = review._read(worker / "launch.json")
    receipt = worker / "receipt.json"
    terminal = review._read(receipt)
    receipt.unlink()
    supervisor = {key: launch[key] for key in (*review._TARGET_RECEIPT_FIELDS, "launch_id", "model")}
    supervisor["process_pid"] = 4200
    path = worker / "supervisor.json"
    if kind == "缺 base_sha":
        del supervisor["base_sha"]
        review._save(path, supervisor)
    elif kind == "无效 PID":
        review._save(path, {**supervisor, "process_pid": True})
    elif kind == "悬空符号链接":
        path.symlink_to(worker / "不存在")
    elif kind == "FIFO":
        os.mkfifo(path, 0o600)
    else:
        path.write_text({"损坏 JSON": "{", "非对象 JSON": "[]", "深层 JSON": _deep_json()}[kind])
    launches = _launches(lane)
    monkeypatch.setattr(review, "_ps_rows", lambda: [])

    def blocked(*_):
        pytest.fail("读取 supervisor.json 时阻塞")

    previous = signal.signal(signal.SIGALRM, blocked)
    signal.setitimer(signal.ITIMER_REAL, 10)
    try:
        assert review._recorded_supervisor_pids(worker, target, launch) == (None, None)
        with pytest.raises(EffectPending, match="监督进程未见终态"):
            lane.review_pr(1810)
        assert not receipt.exists() and not (folder / "outcome.json").exists()
        assert lane.gateway.sent == ["pending"] and _launches(lane) == launches

        # 即使收到可绑定且容器已关闭的回执，监督状态尚未确认也不能回收 checkout。
        assert terminal["container_closed"] is True
        review._save(receipt, terminal)
        assert not lane.cleanup_checkout(target, slot, folder) and checkout.is_dir()
        if kind != "无效 PID":
            # 缺 launch 时不能用 process.json 遮蔽坏的监督记录。
            (worker / "launch.json").unlink()
            assert review._read_terminal_receipt(worker, target, require_dispatch_binding=True) is None
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, previous)


@pytest.mark.parametrize("field", ["launch_id", "model", "run_id", "pr_number", "head_sha",
                                   "base_sha", "merge_base_sha", "controller_code_head"])
def test_exited_worker_retains_evidence_when_dispatch_identity_conflicts(lane, monkeypatch, field):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    slot = review.MODELS[0]
    assert lane.run_review(target, slot, folder).verdict == "PASS"
    worker = folder / slot
    launch, process, receipt = (worker / f"{name}.json" for name in ("launch", "process", "receipt"))
    supervisor = {**review._read(launch), "process_pid": review._read(process)["pid"]}
    supervisor[field] = supervisor[field] + 1 if type(supervisor[field]) is int else "conflicting-identity"
    review._save(worker / "supervisor.json", supervisor)
    launch.unlink()
    receipt.unlink()
    launches = _launches(lane)
    monkeypatch.setattr(review, "_ps_rows", lambda: [])

    with pytest.raises(EffectPending, match="监督进程未见终态"):
        lane.review_pr(1810)

    assert not receipt.exists() and not (folder / "outcome.json").exists()
    assert lane.gateway.sent == ["pending"] and _launches(lane) == launches
    assert review._read(worker / "supervisor.json") == supervisor


def test_exited_worker_with_deep_json_receipt_requires_reconciliation(lane, monkeypatch):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    slot = review.MODELS[0]
    assert lane.run_review(target, slot, folder).verdict == "PASS"
    receipt = folder / slot / "receipt.json"
    original = _deep_json().encode()
    receipt.write_bytes(original)
    with pytest.raises(ValueError, match="宿主回执 JSON 嵌套过深"):
        review._read(receipt)
    launches = _launches(lane)
    monkeypatch.setattr(review, "_ps_rows", lambda: [])

    with pytest.raises(EffectPending, match="须人工对账"):
        lane.review_pr(1810)

    assert receipt.read_bytes() == original
    assert not (folder / "outcome.json").exists()
    assert lane.gateway.sent == ["pending"] and _launches(lane) == launches


@pytest.mark.parametrize("variant", [
    "已退出", "僵尸进程", "缺 launch", "空 launch", "损坏 process", "process 缺 PID",
    "process 空 launch_id", "process 身份冲突", "PID 在途", "PID 是布尔值", "run 不符", "PR 不符", "head 不符", "launch 不符", "model 不符", "缺 launch 身份",
])
def test_verifier_adopts_only_bound_supervisor_pid(lane, monkeypatch, variant):
    _important(lane)
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    worker = folder / _VERIFIER
    run_verifier = lane.run_verifier

    def interrupt_after_receipt(*args, **kwargs):
        run_verifier(*args, **kwargs)
        raise KeyboardInterrupt

    with monkeypatch.context() as scoped:
        scoped.setattr(lane, "run_verifier", interrupt_after_receipt)
        with pytest.raises(KeyboardInterrupt):
            lane.review_pr(1810)

    launch = review._read(worker / "launch.json")
    pid = review._read(worker / "process.json")["pid"]
    supervisor = {k: launch[k] for k in (*review._TARGET_RECEIPT_FIELDS, "launch_id", "model")}
    supervisor["process_pid"] = pid
    (worker / "process.json").unlink()
    (worker / "receipt.json").unlink()
    if variant == "损坏 process":
        (worker / "process.json").write_text("{")
    elif variant == "process 缺 PID":
        review._save(worker / "process.json", {"launch_id": launch["launch_id"]})
    elif variant == "process 空 launch_id":
        review._save(worker / "process.json", {"pid": pid, "launch_id": ""})
    elif variant == "process 身份冲突":
        review._save(worker / "process.json", {"pid": pid, "launch_id": "other-launch"})
    if variant in ("缺 launch", "缺 launch 身份"):
        (worker / "launch.json").unlink()
    elif variant == "空 launch":
        (worker / "launch.json").write_text("{}")
    changes = {
        "PID 是布尔值": ("process_pid", True), "run 不符": ("run_id", "other-run"), "PR 不符": ("pr_number", 42),
        "head 不符": ("head_sha", "f" * 40), "launch 不符": ("launch_id", "other-launch"),
        "model 不符": ("model", review.MODELS[0]), "缺 launch 身份": ("launch_id", ""),
    }
    if variant in changes:
        key, value = changes[variant]
        supervisor[key] = value
    review._save(worker / "supervisor.json", supervisor)
    rows = [(pid, pid, "S" if variant == "PID 在途" else "Z", "替身监督")] if variant in (
        "PID 在途", "僵尸进程") else []
    monkeypatch.setattr(review, "_ps_rows", lambda: rows)
    launched = _launches(lane)

    if variant not in ("已退出", "僵尸进程", "缺 launch"):
        with pytest.raises(EffectPending, match="监督进程未见终态"):
            lane.review_pr(1810)
        assert not (worker / "receipt.json").exists() and not (folder / "outcome.json").exists()
        assert lane.gateway.sent == ["pending"]
    else:
        result = lane.review_pr(1810)
        assert (result["verifier"]["verdict"], result["publication"]["state"]) == ("FAILED", "error")
        receipt = review._read(worker / "receipt.json")
        assert receipt["failure_reason"] == "SupervisorExitedWithoutReceipt"
        assert receipt["status"] == "failed" and receipt["container_closed"] is False
        assert all(receipt[k] == launch[k] for k in (*review._TARGET_RECEIPT_FIELDS, "launch_id", "model"))
        assert lane.gateway.sent == ["pending", "error"]
    assert _launches(lane) == launched

@pytest.mark.parametrize("corrupt_launch", [False, True])
def test_missing_finder_evidence_settles_exited_verifier_before_aggregation(lane, monkeypatch, corrupt_launch):
    _important(lane)
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    worker = folder / _VERIFIER
    cleanup = lane.cleanup_checkout

    def interrupt_after_exit(target, slot, folder, **kwargs):
        if slot == _VERIFIER:
            assert (worker / "process.json").is_file()
            (worker / "receipt.json").unlink()
            raise KeyboardInterrupt
        return cleanup(target, slot, folder, **kwargs)

    with monkeypatch.context() as scoped:
        scoped.setattr(lane, "cleanup_checkout", interrupt_after_exit)
        with pytest.raises(KeyboardInterrupt):
            lane.review_pr(1810)
    pid = review._read(worker / "process.json")["pid"]
    assert not any(row[0] == pid for row in review._ps_rows())
    assert (worker / "launch.json").is_file() and not (worker / "receipt.json").exists()
    assert not (folder / "outcome.json").exists()
    (folder / review.MODELS[0] / "events.jsonl").unlink()
    if corrupt_launch:
        (worker / "launch.json").write_text("{")
        with pytest.raises(EffectPending, match="派发身份冲突或不明"):
            lane.review_pr(1810)
        assert not (worker / "receipt.json").exists() and not (folder / "outcome.json").exists()
        assert (lane.checkout_root / target.run_id / _VERIFIER).is_dir()
        assert _launches(lane).count(review.VERIFIER_MODEL) == 1 and lane.gateway.sent == ["pending"]
        return

    result = lane.review_pr(1810)
    assert (result["verdict"], result["publication"]["state"]) == ("FAILED", "error")
    assert result["reviews"][0]["verdict"] == result["verifier"]["verdict"] == "FAILED"
    receipt = review._read(worker / "receipt.json")
    assert receipt["failure_reason"] == "SupervisorExitedWithoutReceipt"
    assert receipt["status"] == "failed" and receipt["container_closed"] is False
    for field in ("run_id", "pr_number", "head_sha", "base_sha", "merge_base_sha", "controller_code_head"):
        assert receipt[field] == getattr(target, field)
    assert review._read(worker / "checkout-cleanup.json")["state"] == "retained"
    assert (lane.checkout_root / target.run_id / _VERIFIER).is_dir()
    assert _launches(lane).count(review.VERIFIER_MODEL) == 1 and lane.gateway.sent == ["pending", "error"]


@pytest.mark.parametrize("bad", _BAD_RUN_REGISTRATIONS)
def test_bad_same_head_registration_blocks_verifier_under_lock(lane, monkeypatch, bad):
    _important(lane)
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    worker = folder / _VERIFIER
    pr_lock = lane._pr_lock

    @contextmanager
    def lock_then_damage(number, *, blocking=True):
        with pr_lock(number, blocking=blocking):
            assert (worker / "prepare.json").is_file()
            _save_bad_sibling_registration(lane, target, bad)
            yield

    monkeypatch.setattr(lane, "_pr_lock", lock_then_damage)
    with pytest.raises(EffectPending, match="无法确认登记先后"):
        lane.review_pr(1810)

    assert sorted(_launches(lane)) == sorted(review.MODELS)
    assert not (worker / "launch.json").exists()
    assert not (folder / "outcome.json").exists()
    assert lane.gateway.sent == ["pending"]


@pytest.mark.parametrize("bad", _BAD_RUN_REGISTRATIONS)
def test_bad_same_head_registration_preserves_unpublished_pass(lane, monkeypatch, bad):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    run_reviewers = lane.run_reviewers

    def review_then_damage(*args):
        outcomes = run_reviewers(*args)
        assert [o.verdict for o in outcomes] == ["PASS", "PASS"]
        _save_bad_sibling_registration(lane, target, bad)
        return outcomes

    monkeypatch.setattr(lane, "run_reviewers", review_then_damage)
    with pytest.raises(EffectPending, match="无法确认登记先后"):
        lane.review_pr(1810)

    saved = review._read(folder / "outcome.json")
    assert saved["verdict"] == "PASS" and "publication" not in saved
    assert not (folder / "effects" / "status-success.json").exists()
    assert sorted(_launches(lane)) == sorted(review.MODELS)
    assert lane.gateway.sent == ["pending"]


@pytest.mark.parametrize("damage", _CURRENT_REGISTRATION_DAMAGE)
@pytest.mark.parametrize("before_verifier", [True, False], ids=["派核实器前", "发布终态前"])
def test_current_registration_damage_under_pr_lock_preserves_evidence(lane, monkeypatch, damage, before_verifier):
    if before_verifier:
        _important(lane)
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    worker = folder / _VERIFIER
    outcome = folder / "outcome.json"
    pr_lock = lane._pr_lock
    evidence = {}

    @contextmanager
    def lock_then_damage(number, *, blocking=True):
        with pr_lock(number, blocking=blocking):
            assert sorted(_launches(lane)) == sorted(review.MODELS)
            paths = [folder / model / name for model in review.MODELS
                     for name in ("launch.json", "receipt.json", "events.jsonl", "session.jsonl")]
            paths.append(folder / "effects" / "status-pending.json")
            if before_verifier:
                paths.append(worker / "prepare.json")
            else:
                assert review._read(outcome)["verdict"] == "PASS"
                paths.append(outcome)
            evidence.update({path: path.read_bytes() for path in paths})
            _damage_current_registration(folder, damage)
            yield

    monkeypatch.setattr(lane, "_pr_lock", lock_then_damage)
    with pytest.raises(EffectPending, match="当前 run"):
        lane.review_pr(1810)

    assert evidence and all(path.read_bytes() == contents for path, contents in evidence.items())
    assert sorted(_launches(lane)) == sorted(review.MODELS)
    assert not (worker / "launch.json").exists()
    assert outcome.exists() == (not before_verifier)
    assert not any((folder / "effects" / f"status-{state}.json").exists()
                   for state in ("success", "failure", "error"))
    assert lane.gateway.sent == ["pending"]


def test_migrate_stale_preserves_dangling_outcome(lane, monkeypatch):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    path = folder / "outcome.json"
    path.symlink_to("missing.json")
    git(lane.source, "commit", "--allow-empty", "-qm", "部署新控制器")
    monkeypatch.setattr(lane, "_deployment_admission", lambda _: {})

    with pytest.raises(OSError) as refused:
        lane.migrate_stale(1810, 1)

    assert refused.value.filename == str(path)
    assert path.readlink() == Path("missing.json") and not path.exists()
    assert not (folder / "effects").exists()
    assert not (folder.parent / "launches").exists() and not lane.gateway.sent


@pytest.mark.parametrize("change", ["head", "attempt", "prepare-attempt", "prepare-head", "lock-head", "pr-read",
                                    "prepare-pr-read"])
def test_first_verifier_dispatch_rechecks_current_target_and_attempt(lane, monkeypatch, change):
    _important(lane)
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    run_reviewers = lane.run_reviewers
    prepare = review.prepare_review
    pr_lock = lane._pr_lock

    def prepare_then_change(target, source, checkout, **kwargs):
        frozen = prepare(target, source, checkout, **kwargs)
        if checkout.name == _VERIFIER:
            if change == "prepare-attempt":
                assert lane.target(1810, 2).registered_at_ns > target.registered_at_ns
            elif change == "prepare-head":
                lane.gateway.pr["head"]["sha"] = "f" * 40
            else:
                monkeypatch.setattr(lane.gateway, "get_pr", unavailable)
        return frozen

    def unavailable(_number):
        raise IdentityError("GitHub 暂时不可读")

    @contextmanager
    def lock_after_push(number):
        if (folder / _VERIFIER / "prepare.json").is_file() and not (folder / _VERIFIER / "launch.json").exists():
            assert (lane.checkout_root / target.run_id / _VERIFIER).is_dir()
            lane.gateway.pr["head"]["sha"] = git(lane.source, "commit-tree", "HEAD^{tree}", "-p", "HEAD", "-m", "push")
        with pr_lock(number):
            yield

    def change_after_finders(*args):
        outcomes = run_reviewers(*args)
        assert [o.verdict for o in outcomes] == ["BLOCK", "BLOCK"]
        if change == "head":
            lane.gateway.pr["head"]["sha"] = git(lane.source, "commit-tree", "HEAD^{tree}", "-p", "HEAD", "-m", "push")
        elif change == "attempt":
            assert lane.target(1810, 2).registered_at_ns > target.registered_at_ns
        elif change == "pr-read":
            monkeypatch.setattr(lane.gateway, "get_pr", unavailable)
        return outcomes

    monkeypatch.setattr(lane, "run_reviewers", change_after_finders)
    if change.startswith("prepare-"):
        monkeypatch.setattr(review, "prepare_review", prepare_then_change)
    if change == "lock-head":
        monkeypatch.setattr(lane, "_pr_lock", lock_after_push)
    if change in ("pr-read", "prepare-pr-read"):
        with pytest.raises(EffectPending, match="读取 PR 失败"):
            lane.review_pr(1810)
        assert not (folder / "outcome.json").exists()
    else:
        result = lane.review_pr(1810)
        assert result["verdict"] == "STALE" and review._read(folder / "outcome.json") == result
        assert ("已漂移" if change.endswith("head") else "不再派发核实器") in result["reason"]
        assert [r["model"] for r in result["reviews"]] == list(review.MODELS)
        assert all(r["verdict"] == "BLOCK" and json.loads(r["findings"][0])["severity"] == "重要"
                   for r in result["reviews"])
        assert result["verifier"] is None and result["graded_round"] is None
        assert not {"stale_from_verdict", "state", "worker_digests"} & result.keys()
        lane.gateway.pr["head"]["sha"] = target.head_sha
        refused = lane.review_pr(1810)
        assert refused == review._read(folder / "outcome.json")
        assert refused["verdict"] == "STALE" and refused["recovery_refused"]
    if change.startswith("prepare-") or change == "lock-head":
        assert (folder / _VERIFIER / "prepare.json").is_file()
        assert review._read(folder / _VERIFIER / "checkout-cleanup.json")["state"] == "removed"
        assert not (lane.checkout_root / target.run_id / _VERIFIER).exists()
    assert sorted(_launches(lane)) == sorted(review.MODELS)
    assert not (folder / _VERIFIER / "launch.json").exists() and lane.gateway.sent == ["pending"]


@pytest.mark.parametrize("contract", [None, "无效合同", "sha256:" + "f" * 64],
                         ids=["缺失", "格式无效", "另一合同"])
@pytest.mark.parametrize("has_outcome", [False, True])
def test_current_policy_rejects_incompatible_contract_before_launch_or_resume(lane, monkeypatch, contract, has_outcome):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    send = lane.gateway.set_status

    def skip_success(sha, context, state, description):
        if state == "success":
            raise RequestNotSent("终态尚未发出")
        return send(sha, context, state, description)

    if has_outcome:
        _important(lane)
        _put(lane, "fake-verify", json.dumps("不成立"))
        with monkeypatch.context() as scoped:
            scoped.setattr(lane.gateway, "set_status", skip_success)
            with pytest.raises(RequestNotSent, match="终态尚未发出"):
                lane.review_pr(1810)
        assert review._read(folder / "outcome.json")["verdict"] == "PASS"
        (folder / _VERIFIER / "events.jsonl").unlink()

    registration = review._read(folder / "target.json")
    if contract is None:
        del registration["review_contract"]
    else:
        registration["review_contract"] = contract
    review._save(folder / "target.json", registration)
    if has_outcome:
        path = folder / "outcome.json"
        review._save(path, {**review._read(path), "target": registration})

    path = folder / "outcome.json"
    if contract is None or contract == "无效合同":
        before = path.read_bytes() if has_outcome else None
        with pytest.raises(review.IdentityError, match="冻结目标登记字段无效"):
            lane.review_pr(1810)
        assert (path.read_bytes() if path.exists() else None) == before
    else:
        result = lane.review_pr(1810)
        assert result["verdict"] == "STALE" and "分级审查合同不符" in result["reason"]
        assert review._read(path) == result and "publication" not in result
    assert lane.gateway.sent == (["pending"] if has_outcome else [])
    assert (folder / _VERIFIER / "launch.json").exists() == has_outcome


@pytest.mark.parametrize("receipt_ready", [False, True])
def test_poll_error_preserves_verifier_until_same_attempt_resume(lane, monkeypatch, receipt_ready):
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
        with pytest.raises(EffectPending, match="无法核查监督进程表"):
            lane.review_pr(1810)
        assert failed and (worker / "launch.json").exists()
        if receipt_ready:
            assert (worker / "receipt.json").exists()
        assert (lane.checkout_root / target.run_id / _VERIFIER).is_dir()
        assert not (folder / "outcome.json").exists() and lane.gateway.sent == ["pending"]
        hold.unlink(missing_ok=True)
        result = lane.review_pr(1810)
        assert failed and (result["verdict"], result["verifier"]["verdict"]) == ("BLOCK", "VERIFIED")
        assert result["verifier"]["session_id"] == review._read(worker / "receipt.json")["session_id"]
        assert _launches(lane).count(review.VERIFIER_MODEL) == 1
        assert lane.gateway.sent == ["pending", "failure"]
    finally:
        hold.unlink(missing_ok=True)


def test_process_save_failure_with_unbound_receipt_stays_pending(lane, monkeypatch):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    worker = folder / review.MODELS[0]
    _modes(lane, **{worker.name: "unbound-failure"})
    monkeypatch.setattr(review, "_ps_rows", lambda: [(4200, 1, "S", "node 监督替身")])
    popen, save = subprocess.Popen, review._save
    failed_saves = []

    def launch(*args, **kwargs):
        process = popen(*args, **kwargs)
        if args[0][-2:] == ["--output-dir", str(worker)]:
            assert process.wait(timeout=10) == 1
        return process

    def save_with_process_failure(path, value):
        if path == worker / "process.json":
            assert review._read(worker / "receipt.json")["status"] == "failed"
            failed_saves.append(path)
            raise OSError("无法保存监督 PID")
        save(path, value)

    monkeypatch.setattr(subprocess, "Popen", launch)
    monkeypatch.setattr(review, "_save", save_with_process_failure)
    with pytest.raises(EffectPending, match="仍有已派发 reviewer 未到终态"):
        lane.review_pr(1810)

    assert failed_saves == [worker / "process.json"]
    assert (worker / "launch.json").is_file()
    assert not (worker / "process.json").exists() and not (worker / "supervisor.json").exists()
    assert lane._dispatched_unfinished(folder, target=target) == [worker.name]
    assert not (folder / "outcome.json").exists() and not (folder / _VERIFIER).exists()
    assert lane.gateway.sent == ["pending"]


@pytest.mark.parametrize("slot", [review.MODELS[0], _VERIFIER])
@pytest.mark.parametrize("kind", ["FIFO", "符号链接", "损坏 JSON", "空对象", "旧 launch_id", "错误模型", "非字符串状态"])
def test_invalid_receipt_does_not_settle_worker_even_after_exit(lane, monkeypatch, slot, kind):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    publisher = review.StatusPublisher(lane.gateway, target, folder, lane.state_root / "status-locks")
    publisher.publish("pending")
    if slot == _VERIFIER:
        _important(lane)
        assert review._important_for_verifier(lane.run_reviewers(target, folder))
    worker = folder / slot
    worker.mkdir()
    launch = {"model": review.VERIFIER_MODEL if slot == _VERIFIER else slot, "launch_id": "current-launch"}
    review._save(worker / "launch.json", launch)
    review._save(worker / "process.json", {"pid": 4321, "launch_id": launch["launch_id"]})
    review._save(worker / "prepare.json", {"run_id": target.run_id,
                                         "checkout": str(lane.checkout_root / target.run_id / slot)})
    receipt = worker / "receipt.json"
    saved = None
    if kind == "FIFO":
        os.mkfifo(receipt)
    elif kind == "符号链接":
        other = worker / "other.json"
        review._save(other, {})
        receipt.symlink_to(other)
    elif kind == "损坏 JSON":
        receipt.write_text("{")
    else:
        saved = {} if kind == "空对象" else {
            **{key: getattr(target, key) for key in (
                "run_id", "pr_number", "head_sha", "base_sha", "merge_base_sha", "controller_code_head")},
            **launch, "status": "completed",
        }
        if kind == "旧 launch_id":
            saved["launch_id"] = "previous-launch"
        elif kind == "错误模型":
            saved["model"] = "different-model"
        elif kind == "非字符串状态":
            saved["status"] = []
        review._save(receipt, saved)
    inode = receipt.lstat().st_ino
    launches = _launches(lane) if slot == _VERIFIER else []
    rows = [(4321, 4321, "S", f"监督替身 --output-dir {worker}")]
    monkeypatch.setattr(review, "_ps_rows", lambda: rows)

    cleanups = []
    with monkeypatch.context() as scoped:
        scoped.setattr(lane, "cleanup_checkout", lambda _target, slot, *_args, **_kwargs: cleanups.append(slot))
        scoped.setattr(review.time, "sleep", lambda _delay: lane._stop.set())
        with pytest.raises(EffectPending, match="控制器中断"):
            lane.review_pr(1810)
        if slot == _VERIFIER:
            run_verifier = lane.run_verifier

            def fail_poll():
                raise OSError("监督查询失败")

            def lose_process_table_during_verification(*args, **kwargs):
                with monkeypatch.context() as verification:
                    verification.setattr(review, "_ps_rows", fail_poll)
                    return run_verifier(*args, **kwargs)

            scoped.setattr(lane, "run_verifier", lose_process_table_during_verification)
            with pytest.raises(EffectPending, match="无法核查监督进程表"):
                lane.review_pr(1810)
    assert lane._dispatched_unfinished(folder, target=target) == [slot]
    assert slot not in cleanups
    assert not (folder / "outcome.json").exists() and lane.gateway.sent == ["pending"]

    rows.clear()
    assert lane._dispatched_unfinished(folder, target=target) == [slot]
    with pytest.raises(EffectPending, match="须人工对账"):
        lane.review_pr(1810)

    assert not (folder / "outcome.json").exists() and lane.gateway.sent == ["pending"]
    assert receipt.lstat().st_ino == inode and review._read_worker_record(receipt) == saved
    assert (_launches(lane) if (folder.parent / "launches").exists() else []) == launches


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


@pytest.mark.parametrize("slot", [review.MODELS[0], _VERIFIER])
def test_wrong_pr_receipt_requires_reconciliation_after_supervisor_exit(lane, slot):
    if slot == _VERIFIER:
        _important(lane)
        _put(lane, "fake-verify", json.dumps("不成立"))
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    outcomes = lane.run_reviewers(target, folder)
    if slot == _VERIFIER:
        assert lane.run_verifier(target, folder, review._important_for_verifier(outcomes)).verdict == "VERIFIED"
    else:
        assert [outcome.verdict for outcome in outcomes] == ["PASS", "PASS"]
    worker = folder / slot
    pid = review._read(worker / "process.json")["pid"]
    assert not any(row[0] == pid for row in review._ps_rows())
    path = worker / "receipt.json"
    review._save(path, {**review._read(path), "pr_number": target.pr_number + 1})
    before = path.read_bytes()

    with pytest.raises(EffectPending, match="须人工对账"):
        lane.review_pr(1810)

    assert path.read_bytes() == before
    assert not (folder / "outcome.json").exists() and lane.gateway.sent == ["pending"]


@pytest.mark.parametrize(("corrupt_launch", "fault"), [
    (False, "finder"), (True, "finder"), (False, "process"), (True, "supervisor"),
    (False, "supervisor-pr"), (False, "unbound"), (True, "unbound"),
])
def test_verifier_with_unreadable_launch_ignores_unbound_receipt_while_live(lane, monkeypatch, corrupt_launch, fault):
    _important(lane)
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    outcomes = lane.run_reviewers(target, folder)
    assert lane.run_verifier(target, folder, review._important_for_verifier(outcomes)).verdict == "VERIFIED"
    worker = folder / _VERIFIER
    launch = worker / "launch.json"
    process = worker / "process.json"
    pid = review._read(process)["pid"]
    path = worker / "receipt.json"
    receipt = review._read(path)
    if corrupt_launch:
        launch.write_text("{")
    else:
        launch.unlink()
    if fault == "finder":
        receipt = review._read(folder / review.MODELS[0] / "receipt.json")
        process.unlink()
    elif fault == "process":
        receipt["launch_id"] = "previous-launch"
    elif fault in ("supervisor", "supervisor-pr"):
        supervisor = {**receipt, "process_pid": pid}
        field = "launch_id" if fault == "supervisor" else "pr_number"
        supervisor[field] = "previous-launch" if fault == "supervisor" else target.pr_number + 1
        review._save(worker / "supervisor.json", supervisor)
        if fault == "supervisor":
            process.unlink()
    else:
        process.unlink()
    review._save(path, receipt)
    saved = path.read_bytes()
    launched = _launches(lane)
    monkeypatch.setattr(review, "_ps_rows", lambda: [(pid, pid, "S", f"监督替身 --output-dir {worker}")])
    monkeypatch.setattr(review.time, "sleep", lambda _: lane._stop.set())

    assert lane._dispatched_unfinished(folder, target=target) == [_VERIFIER]
    reason = "派发身份冲突或不明" if corrupt_launch or fault == "supervisor-pr" else "控制器中断"
    with pytest.raises(EffectPending, match=reason):
        lane.review_pr(1810)

    assert lane._dispatched_unfinished(folder, target=target) == [_VERIFIER]
    assert not (folder / "outcome.json").exists() and lane.gateway.sent == ["pending"]
    assert path.read_bytes() == saved and _launches(lane) == launched


def test_resume_waits_for_distinct_node_supervisor_after_launcher_exits(lane, monkeypatch):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    for model in review.MODELS:
        assert lane.run_review(target, model, folder).verdict == "PASS"
    slot = review.MODELS[0]
    worker = folder / slot
    checkout = lane.checkout_root / target.run_id / slot
    checkout.mkdir()
    launch = review._read(worker / "launch.json")
    supervisor = {key: launch[key] for key in (*review._TARGET_RECEIPT_FIELDS, "launch_id", "model")}
    review._save(worker / "process.json", {"pid": 4100, "launch_id": launch["launch_id"]})
    review._save(worker / "supervisor.json", {**supervisor, "process_pid": 4200})
    # 命令行不含 --output-dir，只能凭绑定的 PID 判断监督进程仍在运行。
    rows = [(4200, 4100, "S", "node")]
    monkeypatch.setattr(review, "_ps_rows", lambda: rows)
    assert not lane.cleanup_checkout(target, slot, folder)
    assert checkout.is_dir()

    receipt_path = worker / "receipt.json"
    receipt_path.unlink()
    with pytest.raises(EffectPending, match="监督进程未见终态"):
        lane.review_pr(1810)
    assert not receipt_path.exists() and not (folder / "outcome.json").exists()
    assert lane.gateway.sent == ["pending"]

    rows.clear()
    result = lane.review_pr(1810)
    receipt = review._read(receipt_path)
    assert (receipt["status"], receipt["failure_reason"], receipt["container_closed"]) == (
        "failed", "SupervisorExitedWithoutReceipt", False,
    )
    assert all(receipt[key] == value for key, value in supervisor.items())
    assert (result["verdict"], result["publication"]["state"]) == ("FAILED", "error")
    assert lane.gateway.sent == ["pending", "error"] and checkout.is_dir()
    assert sorted(_launches(lane)) == sorted(review.MODELS)


@pytest.mark.parametrize("by_pid", [False, True], ids=["命令行", "绑定PID"])
def test_adopted_worker_waits_for_exit_after_writing_receipt(lane, monkeypatch, by_pid):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    for model in review.MODELS:
        assert lane.run_review(target, model, folder).verdict == "PASS"
    slot = review.MODELS[0]
    worker = folder / slot
    checkout = lane.checkout_root / target.run_id / slot
    checkout.mkdir()
    launch = review._read(worker / "launch.json")
    review._save(worker / "process.json", {"pid": 4200, "launch_id": launch["launch_id"]})
    rows = [(4200, 4100, "S", "node")] if by_pid else [(4300, 4100, "S", f"监督替身 --output-dir {worker}")]
    monkeypatch.setattr(review, "_ps_rows", lambda: rows)
    polls = []

    def finish_trim(seconds):
        assert (worker / "receipt.json").is_file() and checkout.is_dir()
        polls.append(seconds)
        rows.clear()

    monkeypatch.setattr(review.time, "sleep", finish_trim)
    result = lane.review_pr(1810)
    assert polls == [lane.poll_seconds] and not checkout.exists()
    assert (result["verdict"], result["publication"]["state"]) == ("PASS", "success")
    assert lane.gateway.sent == ["pending", "success"]
    assert sorted(_launches(lane)) == sorted(review.MODELS)


@pytest.mark.parametrize("record", ["process.json", "supervisor.json"])
def test_matching_launch_does_not_hide_conflicting_live_dispatch(lane, monkeypatch, record):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    slot = review.MODELS[0]
    worker = folder / slot
    assert lane.run_review(target, slot, folder).verdict == "PASS"
    receipt = review._read(worker / "receipt.json")
    launch = review._read(worker / "launch.json")
    assert launch["launch_id"] == receipt["launch_id"]
    review._save(worker / record, {**{key: launch[key] for key in review._TARGET_RECEIPT_FIELDS},
                                    "launch_id": "另一在途派发", "model": slot,
                                    "pid": 4200, "process_pid": 4200})
    monkeypatch.setattr(review, "_ps_rows", lambda: [(4200, 1, "S", f"监督替身 --output-dir {worker}")])
    monkeypatch.setattr(review.time, "sleep", lambda _: pytest.fail("派发身份冲突后不应继续轮询"))

    assert review._read_terminal_receipt(worker, target) is None
    assert lane._dispatched_unfinished(folder, target=target) == [slot]
    with pytest.raises(EffectPending, match="派发身份冲突或不明，须人工对账"):
        lane.review_pr(1810)
    assert lane.gateway.sent == ["pending"] and not (folder / "outcome.json").exists()
    assert review._read(worker / "receipt.json") == receipt and _launches(lane) == [slot]


@pytest.mark.parametrize("slot", [review.MODELS[0], _VERIFIER])
@pytest.mark.parametrize("supervisor_valid", [True, False])
@pytest.mark.parametrize("receipt_body", ['{"status":"running"}', "{", None])
def test_unfinished_requires_terminal_receipt_and_supervisor_exit(
        lane, monkeypatch, slot, supervisor_valid, receipt_body):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    worker = folder / slot
    launch = {"launch_id": "本次派发", "model": review._slot_model(slot)}
    review._save(worker / "launch.json", launch)
    review._save(worker / "process.json", {"pid": 4100, "launch_id": launch["launch_id"]})
    supervisor = {**launch, **{key: getattr(target, key) for key in review._TARGET_RECEIPT_FIELDS}}
    if not supervisor_valid:
        del supervisor["base_sha"]
    review._save(worker / "supervisor.json", {**supervisor, "process_pid": 4200})
    if receipt_body is None:
        review._save(worker / "receipt.json", {**supervisor, "status": "completed"})
    else:
        (worker / "receipt.json").write_text(receipt_body)
    rows = [(4200, 4100, "S", "node")] if supervisor_valid else []
    monkeypatch.setattr(review, "_ps_rows", lambda: rows)

    assert lane._dispatched_unfinished(folder, target=target) == [slot]
    if supervisor_valid:
        rows[0] = (4200, 4100, "Z", "node")
        assert lane._dispatched_unfinished(folder, target=target) == ([] if receipt_body is None else [slot])


@pytest.mark.parametrize("fault", [
    "launch_id", "pr_number", "unbound", "container_closed", "live-supervisor-pid", "launch 仅有冲突 ID", "launch 仅有冲突模型",
    "process 与 supervisor 派发身份冲突",
])
def test_checkout_requires_bound_receipt_closed_container_and_inactive_supervisor(lane, monkeypatch, fault):
    slot = review.MODELS[0]
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    assert lane.run_review(target, slot, folder).verdict == "PASS"
    worker = folder / slot
    checkout = lane.checkout_root / target.run_id / slot
    checkout.mkdir()
    path = worker / "receipt.json"
    receipt = review._read(path)
    rows = []
    if fault == "unbound":
        (worker / "launch.json").unlink()
        (worker / "process.json").unlink()
    elif fault == "live-supervisor-pid":
        (worker / "process.json").write_text("{")
        review._save(worker / "supervisor.json", {**receipt, "process_pid": 4321})
        rows.append((4321, 4321, "S", "监督替身"))
    elif fault == "process 与 supervisor 派发身份冲突":
        review._save(worker / "process.json", {"pid": 4320, "launch_id": receipt["launch_id"]})
        review._save(worker / "supervisor.json", {**receipt, "process_pid": 4321, "launch_id": "previous-launch"})
        rows.append((4321, 4320, "S", "node"))
        assert receipt["container_closed"] is True
        assert review._read_terminal_receipt(worker, target, require_dispatch_binding=True) is None
    elif fault in ("launch 仅有冲突 ID", "launch 仅有冲突模型"):
        conflict = {"launch_id": "previous-launch"} if fault == "launch 仅有冲突 ID" else {"model": review.MODELS[1]}
        review._save(worker / "launch.json", conflict)
        assert review._read_terminal_receipt(worker, target, require_dispatch_binding=True) is None
        assert review._recorded_supervisor_pids(worker, target, conflict) == (None, None)
    else:
        receipt[fault] = {"launch_id": "previous-launch", "pr_number": target.pr_number + 1,
                          "container_closed": 1}[fault]
    review._save(path, receipt)
    monkeypatch.setattr(review, "_ps_rows", lambda: rows)

    assert not lane.cleanup_checkout(target, slot, folder)
    assert checkout.is_dir()
    assert review._read(worker / "checkout-cleanup.json") == {
        "state": "retained", "reason": "activity_or_container_unknown",
    }


@pytest.mark.parametrize(("record", "unstarted"), [
    ('{"pid":4321}', False), ("{", False), (None, False), ('{"pid":4321}', True), (None, True),
])
def test_checkout_without_bound_pid_requires_confirmed_nonstart(lane, monkeypatch, record, unstarted):
    slot = review.MODELS[0]
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    worker = folder / slot
    checkout = lane.checkout_root / target.run_id / slot
    checkout.mkdir(parents=True)
    launch = {key: getattr(target, key) for key in review._TARGET_RECEIPT_FIELDS}
    launch.update(model=slot, launch_id=target.run_id)
    review._save(worker / "prepare.json", {"run_id": target.run_id, "checkout": str(checkout)})
    review._save(worker / "launch.json", launch)
    receipt = {**launch, "status": "completed", "container_closed": True, "volume_removed": False,
               "volume": review.REVIEW_VOLUME_PREFIX + target.run_id}
    if unstarted:
        receipt.update(status="failed", failure_reason="SupervisorNotStarted")
        del receipt["volume"]
    review._save(worker / "receipt.json", receipt)
    if record is not None:
        (worker / "process.json").write_text(record)
    monkeypatch.setattr(review, "_ps_rows", lambda: [(4321, 1, "S", "无关进程")] if record else [])
    removed = []
    monkeypatch.setattr(lane, "remove_review_volume", lambda name: removed.append(name) or True)

    reclaimed = unstarted and record is None
    assert lane.cleanup_checkout(target, slot, folder) is reclaimed
    assert checkout.exists() is not reclaimed
    assert removed == []
    assert review._read(worker / "checkout-cleanup.json") == (
        {"state": "removed", "checkout": str(checkout)} if reclaimed
        else {"state": "retained", "reason": "activity_or_container_unknown"}
    )


@pytest.mark.parametrize("dispatch_record", ["process.json", "supervisor.json"])
@pytest.mark.parametrize("corrupt", [False, True])
def test_checkout_distinguishes_missing_launch_from_corrupt_launch(lane, monkeypatch, dispatch_record, corrupt):
    slot = review.MODELS[0]
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    assert lane.run_review(target, slot, folder).verdict == "PASS"
    worker = folder / slot
    checkout = lane.checkout_root / target.run_id / slot
    checkout.mkdir()
    path = worker / "receipt.json"
    receipt = review._read(path)
    volume = review.REVIEW_VOLUME_PREFIX + receipt["launch_id"]
    review._save(path, {**receipt, "volume": volume, "volume_removed": False})
    launch = worker / "launch.json"
    if corrupt:
        launch.write_text("{")
    else:
        launch.unlink()
    if dispatch_record == "supervisor.json":
        (worker / "process.json").unlink()
        review._save(worker / dispatch_record, {**receipt, "process_pid": 4321})
    else:
        (worker / "supervisor.json").unlink(missing_ok=True)
    removed = []
    monkeypatch.setattr(lane, "remove_review_volume", lambda name: removed.append(name) or True)
    monkeypatch.setattr(review, "_ps_rows", lambda: [])

    assert lane.cleanup_checkout(target, slot, folder) is not corrupt
    assert checkout.exists() is corrupt and not removed
    cleanup = review._read(worker / "checkout-cleanup.json")
    if corrupt:
        assert cleanup["state"] == "retained"
    else:
        assert cleanup["state"] == "removed" and cleanup["volume_state"] == "retained"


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


@pytest.mark.parametrize("repo_name", ["repo:with:colon", 'repo:quote"\\tab\tnewline\nreturn\rcontrol\x07\x7f'])
def test_frozen_patch_and_review_support_special_source_paths(lane, monkeypatch, tmp_path, repo_name):
    source = lane.source.rename(tmp_path / repo_name)
    monkeypatch.setattr(lane, "source", source)
    monkeypatch.setattr(review, "SOURCE_REPO", source)
    target = lane.target(1810, 1)

    patch = review.frozen_patch(source, target)
    assert {file.path: file.added for file in patch.files} == {
        "changed-0": frozenset({"0"}), "changed-1": frozenset({"1"}),
    }
    result = lane.review_pr(1810)
    assert (result["verdict"], result["publication"]["state"]) == ("PASS", "success")
    assert sorted(_launches(lane)) == sorted(review.MODELS)


@pytest.mark.parametrize(("field", "value"), [("container_id", "ABCDEF012345"), ("session_id", "非法")])
@pytest.mark.parametrize("role", ["finder", "verifier"])
def test_round_rejects_invalid_worker_identity_after_receipt_validation(role, field, value):
    finders = [
        review.ReviewOutcome(model, "BLOCK" if i == 0 else "PASS", f"finder-{i}", "",
                             (_finding("重要"),) if i == 0 else (), f"{i + 1:x}" * 12)
        for i, model in enumerate(review.MODELS)
    ]
    verifier = review.ReviewOutcome(
        review.VERIFIER_MODEL, "VERIFIED", "verifier-1", "",
        (json.dumps({"finding_id": "F1", "status": "不成立", "evidence": "源码核对"}),), "a" * 12,
    )
    assert review._adjudicate_round(finders, verifier)[0] == "PASS"
    if role == "finder":
        finders[0] = replace(finders[0], **{field: value})
        assert not review._important_for_verifier(finders)
    else:
        verifier = replace(verifier, **{field: value})

    verdict, state, decision, failure = review._adjudicate_round(finders, verifier)
    assert (verdict, state, decision) == ("FAILED", "error", None)
    assert failure is not None and "格式不符" in failure


@pytest.mark.parametrize("bad_receipt", [
    '{"image_id": null}', '{"container_id": 123}', '{"before": 123}',
])
def test_terminal_verifier_receipt_with_invalid_evidence_publishes_error(lane, bad_receipt):
    _important(lane)
    _put(lane, "fake-verifier-receipt", bad_receipt)
    result = lane.review_pr(1810)
    assert (result["verdict"], result["state"], result["verifier"]["verdict"]) == ("FAILED", "error", "FAILED")
    assert review._read(_run_folder(lane, result) / "outcome.json") == result
    assert lane.gateway.sent == ["pending", "error"]


def test_non_object_verifier_receipt_requires_reconciliation(lane):
    _important(lane)
    _put(lane, "fake-verifier-receipt", '"malformed JSON"')
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    with pytest.raises(EffectPending, match="不汇总，须人工对账"):
        lane.review_pr(1810)
    assert (folder / _VERIFIER / "receipt.json").exists()
    assert not (folder / "outcome.json").exists() and lane.gateway.sent == ["pending"]


@pytest.mark.parametrize("verifier_failed", [False, True])
def test_digest_failure_publishes_terminal_error(lane, monkeypatch, verifier_failed):
    _important(lane)
    _put(lane, "fake-verify", json.dumps("不成立"))
    if verifier_failed:
        _put(lane, "fake-mode-grok-4.7", "VERIFIED:notool")
    run_verifier = lane.run_verifier

    def tamper(target, folder, important, **kwargs):
        outcome = run_verifier(target, folder, important, **kwargs)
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
        assert result["failure_reason"].startswith("工蜂证据缺失、不可摘要或不是常规文件：")
    assert review._read(_run_folder(lane, result) / "outcome.json") == result
    assert result["publication"]["state"] == "error" and lane.gateway.sent == ["pending", "error"]


@pytest.mark.parametrize("name", ["launch.json", "receipt.json", "events.jsonl", "session.jsonl"])
def test_missing_validated_finder_evidence_publishes_terminal_error(lane, monkeypatch, name):
    _important(lane)
    _put(lane, "fake-verify", json.dumps("不成立"))
    run_verifier = lane.run_verifier

    def lose_finder_evidence(target, folder, important, **kwargs):
        finder = folder / review.MODELS[0]
        assert (finder / "process.json").is_file() or (finder / "supervisor.json").is_file()
        (finder / name).unlink()
        return run_verifier(target, folder, important, **kwargs)

    monkeypatch.setattr(lane, "run_verifier", lose_finder_evidence)
    result = lane.review_pr(1810)
    assert [r["verdict"] for r in result["reviews"]] == ["BLOCK", "BLOCK"]
    assert result["verifier"]["verdict"] == "VERIFIED"
    assert (result["verdict"], result["state"], result["graded_round"]) == ("FAILED", "error", None)
    assert "worker_digests" not in result
    assert f"{review.MODELS[0]} 缺少必需证据文件：{name}" in result["failure_reason"]
    assert review._read(_run_folder(lane, result) / "outcome.json") == result
    assert result["publication"]["state"] == "error" and lane.gateway.sent == ["pending", "error"]


@pytest.mark.parametrize(("phase", "slot"), [
    ("派核实器前", review.MODELS[0]),
    ("汇总前", review.MODELS[0]),
    ("汇总前", _VERIFIER),
])
def test_missing_validated_slot_directory_requires_exit_evidence(lane, monkeypatch, phase, slot):
    _important(lane)
    _put(lane, "fake-verify", json.dumps("不成立"))
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    run_reviewers, run_verifier = lane.run_reviewers, lane.run_verifier

    def after_finders(target, folder):
        outcomes = run_reviewers(target, folder)
        assert [o.verdict for o in outcomes] == ["BLOCK", "BLOCK"]
        (folder / slot).rename(folder.parent / "lost-worker")
        return outcomes

    def after_verifier(target, folder, important, **kwargs):
        outcome = run_verifier(target, folder, important, **kwargs)
        assert outcome.verdict == "VERIFIED"
        (folder / slot).rename(folder.parent / "lost-worker")
        return outcome

    if phase == "派核实器前":
        monkeypatch.setattr(lane, "run_reviewers", after_finders)
        monkeypatch.setattr(lane, "run_verifier", lambda *args, **kwargs: pytest.fail("发现者退出未举证"))
        reason = "不派核实器"
    else:
        monkeypatch.setattr(lane, "run_verifier", after_verifier)
        reason = "不汇总"
    with pytest.raises(EffectPending, match=reason):
        lane.review_pr(1810)
    assert not (folder / slot).exists() and not (folder / "outcome.json").exists()
    assert lane.gateway.sent == ["pending"]


@pytest.mark.parametrize("slot", [review.MODELS[0], _VERIFIER], ids=["发现者", "核实器"])
@pytest.mark.parametrize("activity", ["监督", "checkout", "两者", "进程表不可读"])
def test_resume_with_untracked_slot_activity_keeps_checkout_and_never_publishes(lane, monkeypatch, slot, activity):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    worker = folder / slot
    checkout = lane.checkout_root / target.run_id / slot
    publisher = review.StatusPublisher(lane.gateway, target, folder, lane.state_root / "status-locks")
    publisher.publish("pending")
    assert not worker.exists()
    if activity in ("checkout", "两者"):
        checkout.mkdir(parents=True)
        (checkout / "原快照").write_text("保留现场")

    def rows():
        if activity == "进程表不可读":
            raise OSError("进程表不可读")
        return [(4200, 4200, "S", f"node 监督替身 --output-dir {worker}")] if activity in ("监督", "两者") else []

    monkeypatch.setattr(review, "_ps_rows", rows)
    monkeypatch.setattr(review, "prepare_review", lambda *args, **kwargs: pytest.fail("不能重新准备快照"))
    reason = "无法核查监督进程表" if activity == "进程表不可读" else "checkout" if activity == "checkout" else "活动监督"
    with pytest.raises(EffectPending, match=f"{reason}.*须人工对账"):
        lane.review_pr(1810, attempt=1)
    assert not worker.exists() and not (folder / "outcome.json").exists()
    assert lane.gateway.sent == ["pending"]
    if activity in ("checkout", "两者"):
        assert (checkout / "原快照").read_text() == "保留现场"
    if activity in ("监督", "两者"):
        assert lane._dispatched_unfinished(folder, review.MODELS, target=target) == [slot]


@pytest.mark.parametrize("slot", [review.MODELS[0], _VERIFIER], ids=["发现者", "核实器"])
def test_prepare_intent_allows_resume_with_checkout(lane, slot):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    checkout = lane.checkout_root / target.run_id / slot
    checkout.mkdir(parents=True)
    (checkout / "旧快照").touch()
    review._save(folder / slot / "prepare.json", {"run_id": target.run_id, "checkout": str(checkout)})
    if slot == _VERIFIER:
        _important(lane)
        _put(lane, "fake-verify", json.dumps("不成立"))
    assert lane.review_pr(1810)["verdict"] == "PASS"
    assert _launches(lane).count(review._slot_model(slot)) == 1 and not checkout.exists()


def test_verifier_activity_appearing_after_finders_is_pending(lane, monkeypatch):
    _important(lane)
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    checkout = lane.checkout_root / target.run_id / _VERIFIER

    def interrupted_verifier(*args, **kwargs):
        checkout.mkdir(parents=True)
        raise IdentityError("准备快照失败")

    monkeypatch.setattr(lane, "run_verifier", interrupted_verifier)
    with pytest.raises(EffectPending, match="checkout.*须人工对账"):
        lane.review_pr(1810)
    assert checkout.is_dir() and not (folder / "outcome.json").exists()
    assert lane.gateway.sent == ["pending"]


@pytest.mark.parametrize("phase", ["派核实器前", "汇总前"])
@pytest.mark.parametrize("fault", [
    "process.json", "supervisor.json", "活动监督", "活动监督 PID", "监督记录损坏", "进程表不可读",
])
@pytest.mark.parametrize("receipt_missing", [False, True])
def test_validated_finder_still_requires_settled_dispatch(lane, monkeypatch, phase, fault, receipt_missing):
    _important(lane)
    _put(lane, "fake-verify", json.dumps("不成立"))
    model = review.MODELS[0]
    run_reviewers, run_verifier = lane.run_reviewers, lane.run_verifier
    rows = []
    read_rows = review._ps_rows
    monkeypatch.setattr(review, "_ps_rows", lambda: rows or read_rows())

    def lose_process_table():
        raise OSError("监督查询失败")

    def change_dispatch(folder):
        worker = folder / model
        launch = review._read(worker / "launch.json")
        if fault == "process.json":
            review._save(worker / fault, {"launch_id": "另一派发", "pid": 4200})
        elif fault == "supervisor.json":
            review._save(worker / fault, {**launch, "launch_id": "另一派发", "process_pid": 4200})
        elif fault == "监督记录损坏":
            (worker / "supervisor.json").write_text("{")
        elif fault == "活动监督 PID":
            review._save(worker / "supervisor.json", {**launch, "process_pid": 4200})
            rows.append((4200, 4199, "S", "node"))
        elif fault == "进程表不可读":
            monkeypatch.setattr(review, "_ps_rows", lose_process_table)
        else:
            rows.append((4200, 4199, "S", f"监督替身 --output-dir {worker}"))
        if receipt_missing:
            (worker / "receipt.json").unlink()

    def after_finders(target, folder):
        outcomes = run_reviewers(target, folder)
        assert [outcome.verdict for outcome in outcomes] == ["BLOCK", "BLOCK"]
        change_dispatch(folder)
        return outcomes

    def after_verifier(target, folder, important, **kwargs):
        outcome = run_verifier(target, folder, important, **kwargs)
        assert outcome.verdict == "VERIFIED"
        change_dispatch(folder)
        return outcome

    if phase == "派核实器前":
        monkeypatch.setattr(lane, "run_reviewers", after_finders)
        monkeypatch.setattr(lane, "run_verifier", lambda *args, **kwargs: pytest.fail("仍有未完结发现者，不应派核实器"))
        reason, expected_models = "不派核实器", review.MODELS
    else:
        monkeypatch.setattr(lane, "run_verifier", after_verifier)
        reason, expected_models = "不汇总", (*review.MODELS, review.VERIFIER_MODEL)
    if fault == "进程表不可读":
        reason = "无法核查监督进程表"
    with pytest.raises(EffectPending, match=f"{reason}.*须人工对账"):
        lane.review_pr(1810)
    assert sorted(_launches(lane)) == sorted(expected_models)
    assert lane.gateway.sent == ["pending"]
    assert not list((lane.state_root / "runs").glob("*/outcome.json"))


@pytest.mark.parametrize("name", ["launch.json", "receipt.json", "events.jsonl", "session.jsonl"])
def test_edited_validated_finder_evidence_publishes_terminal_error(lane, monkeypatch, name):
    _important(lane)
    _put(lane, "fake-verify", json.dumps("不成立"))
    run_verifier = lane.run_verifier

    def edit_while_verifying(target, folder, important, **kwargs):
        path = folder / review.MODELS[0] / name
        if name == "events.jsonl":
            path.write_bytes(b"")
        else:
            with path.open("ab") as stream:
                stream.write(b"\n")
        return run_verifier(target, folder, important, **kwargs)

    monkeypatch.setattr(lane, "run_verifier", edit_while_verifying)
    result = lane.review_pr(1810)
    assert result["verifier"]["verdict"] == "VERIFIED" and result["reviews"][0]["verdict"] == "BLOCK"
    assert (result["verdict"], result["state"], result["graded_round"]) == ("FAILED", "error", None)
    assert "worker_digests" not in result and "工蜂证据在校验后发生变化" in result["failure_reason"]
    assert result["publication"]["state"] == "error" and lane.gateway.sent == ["pending", "error"]


@pytest.mark.parametrize("name", ["session.jsonl", "events.jsonl", "receipt.json"])
def test_resume_with_worker_fifo_fails_without_waiting_for_writer(lane, monkeypatch, name):
    run_reviewers = lane.run_reviewers

    def interrupted(*args):
        assert [o.verdict for o in run_reviewers(*args)] == ["PASS", "PASS"]
        raise KeyboardInterrupt

    with monkeypatch.context() as scoped:
        scoped.setattr(lane, "run_reviewers", interrupted)
        with pytest.raises(KeyboardInterrupt):
            lane.review_pr(1810)
    target = lane.target(1810, 1)
    worker = lane.state_root / "runs" / target.key / review.MODELS[0]
    launch, receipt = (review._read(worker / n) for n in ("launch.json", "receipt.json"))
    path = worker / name
    path.unlink()
    os.mkfifo(path, 0o600)

    def blocked(*_):
        pytest.fail(f"读取无写端的 {name} FIFO 挂起")

    previous = signal.signal(signal.SIGALRM, blocked)
    signal.setitimer(signal.ITIMER_REAL, 5)
    try:
        if name == "receipt.json":
            with pytest.raises(EffectPending, match="须人工对账"):
                lane.review_pr(1810)
            assert not (worker.parent / "outcome.json").exists() and lane.gateway.sent == ["pending"]
        else:
            assert review.validate_review(target, launch, receipt, worker, lane.source).verdict == "FAILED"
            result = lane.review_pr(1810)
            assert result["reviews"][0]["verdict"] == "FAILED"
            assert (result["verdict"], result["publication"]["state"]) == ("FAILED", "error")
            assert "worker_digests" not in result and lane.gateway.sent == ["pending", "error"]
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, previous)


@pytest.mark.parametrize("record", ["process.json", "supervisor.json"])
@pytest.mark.parametrize("entry", ["续发", "恢复漂移", "沿用"])
def test_revalidation_rejects_conflicting_dispatch_identity(lane, env, monkeypatch, record, entry):
    _put(lane, "fake-supervisor-record", "记录监督身份")
    send = lane.gateway.set_status

    def stop_before_success(sha, context, state, description):
        if state == "pending":
            return send(sha, context, state, description)
        assert state == "success"
        raise RequestNotSent("暂未发布")

    if entry == "续发":
        with monkeypatch.context() as scoped:
            scoped.setattr(lane.gateway, "set_status", stop_before_success)
            with pytest.raises(RequestNotSent, match="暂未发布"):
                lane.review_pr(1810)
        target = lane.target(1810, 1)
        folder = lane.state_root / "runs" / target.key
        saved = review._read(folder / "outcome.json")
        assert saved["verdict"] == "PASS" and "publication" not in saved
    else:
        saved = _publish_stale(lane, monkeypatch) if entry == "恢复漂移" else lane.review_pr(1810)
        folder = _run_folder(lane, saved)
        target = review.ReviewTarget(**saved["target"])
    assert [r["verdict"] for r in saved["reviews"]] == ["PASS", "PASS"]
    worker = folder / review.MODELS[0]
    path = worker / record
    review._save(path, {**review._read(path), "launch_id": "另一派发"})
    assert saved["worker_digests"] == lane._worker_digests(folder)
    assert lane._dispatched_unfinished(folder, target=target) == [worker.name]

    if entry == "续发":
        with pytest.raises(EffectPending, match="仍有已派发工蜂未确认终态或派发身份冲突，须人工对账"):
            lane.review_pr(1810)
        assert review._read(folder / "outcome.json") == saved
        assert not list(folder.glob("outcome.evidence-invalidated-*.json"))
        assert lane.gateway.sent == ["pending"]
    elif entry == "恢复漂移":
        with pytest.raises(EffectPending, match="派发身份冲突"):
            lane.review_pr(1810)
        assert review._read(folder / "outcome.json") == saved
        assert lane.gateway.sent == ["pending"]
    else:
        _advance_main(lane, env)
        next_target = lane.target(1810, 1)
        assert next_target.patch_id == target.patch_id and next_target.head_sha != target.head_sha
        assert not next_target.reuse_planned and lane.reuse_source(next_target) is None
        assert lane.gateway.sent == ["pending", "success"]


@pytest.mark.parametrize("verification", ["不成立", None])
def test_stale_recovery_keeps_dispatch_conflict_in_verifier_for_reconciliation(lane, monkeypatch, verification):
    _put(lane, "fake-supervisor-record", "记录监督身份")
    _important(lane)
    if verification is None:
        _put(lane, "fake-mode-grok-4.7", "VERIFIED:notool")
    else:
        _put(lane, "fake-verify", json.dumps(verification))
    saved = _publish_stale(lane, monkeypatch)
    assert saved["stale_from_verdict"] == ("FAILED" if verification is None else "PASS")
    folder = _run_folder(lane, saved)
    supervisor = folder / _VERIFIER / "supervisor.json"
    review._save(supervisor, {**review._read(supervisor), "launch_id": "另一派发"})
    assert saved["worker_digests"] == lane._worker_digests(folder)

    with pytest.raises(EffectPending, match="派发身份冲突"):
        lane.review_pr(1810)
    assert review._read(folder / "outcome.json") == saved
    assert lane.gateway.sent == ["pending"]


@pytest.mark.parametrize(("journal_state", "change"), [
    (None, "missing"), (None, "changed"), (None, "no-manifest"), (None, "fifo"),
    ("reconciled_not_applied", "changed"),
])
def test_unpublished_pass_is_invalidated_before_resume(lane, monkeypatch, journal_state, change):
    _important(lane)
    _put(lane, "fake-verify", json.dumps("不成立"))
    send = lane.gateway.set_status
    fault = OutcomeUnknown if journal_state else RequestNotSent

    def fail_before_applying(sha, context, state, description):
        if state == "success":
            raise fault("暂未发布")
        return send(sha, context, state, description)

    with monkeypatch.context() as scoped:
        scoped.setattr(lane.gateway, "set_status", fail_before_applying)
        with pytest.raises(EffectPending if journal_state else RequestNotSent):
            lane.review_pr(1810)
    folder = lane.state_root / "runs" / lane.target(1810, 1).key
    saved = review._read(folder / "outcome.json")
    assert saved["verdict"] == "PASS" and "publication" not in saved
    journal = review.Journal(folder / "effects")
    if journal_state:
        assert journal.reconcile_not_applied("status-success", "远端未应用")["state"] == journal_state
    else:
        assert journal.load("status-success") is None
    events = folder / _VERIFIER / "events.jsonl"
    if change == "no-manifest":
        del saved["worker_digests"]
        review._save(folder / "outcome.json", saved)
    elif change == "changed":
        events.write_bytes(b"")
    else:
        events.unlink()
        if change == "fifo":
            os.mkfifo(events, 0o600)
    launched = _launches(lane)

    if change == "missing":
        def error_not_sent(_sha, _context, state, _description):
            assert state == "error"
            raise RequestNotSent("error 暂未发出")

        with monkeypatch.context() as scoped:
            scoped.setattr(lane.gateway, "set_status", error_not_sent)
            with pytest.raises(RequestNotSent, match="error 暂未发出"):
                lane.review_pr(1810)
        invalidated = review._read(folder / "outcome.json")
        assert invalidated["verdict"] == "FAILED" and "worker_digests" not in invalidated

    result = lane.review_pr(1810)
    assert (result["verdict"], result["state"], result["graded_round"]) == ("FAILED", "error", None)
    assert "worker_digests" not in result and result["publication"]["state"] == "error"
    assert result["failure_reason"] == "未发布终态在续跑前证据或裁决不一致"
    history = result["invalidated_outcome"]["history"]
    assert history.startswith("outcome.evidence-invalidated-") and review._read(folder / history) == saved
    assert list(folder.glob("outcome.evidence-invalidated-*.json")) == [folder / history]
    assert lane.review_pr(1810) == result
    assert _launches(lane) == launched and lane.gateway.sent == ["pending", "error"]


@pytest.mark.parametrize("supervision", ["已退出", "无绑定PID", "存活", "身份冲突"])
def test_resume_unpublished_pass_with_lost_receipt(lane, monkeypatch, supervision):
    send = lane.gateway.set_status

    def reject_success(sha, context, state, description):
        if state == "success":
            raise WriteRejected("首次终态发布被拒绝")
        return send(sha, context, state, description)

    with monkeypatch.context() as scoped:
        scoped.setattr(lane.gateway, "set_status", reject_success)
        with pytest.raises(WriteRejected, match="首次终态发布被拒绝"):
            lane.review_pr(1810)
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    path = folder / "outcome.json"
    saved = review._read(path)
    assert [r["verdict"] for r in saved["reviews"]] == ["PASS", "PASS"]
    assert saved["verdict"] == "PASS" and "publication" not in saved
    worker = folder / review.MODELS[0]
    (worker / "receipt.json").unlink()
    process = worker / "process.json"
    rows = []
    if supervision == "无绑定PID":
        process.unlink()
    elif supervision == "存活":
        rows.append((review._read(process)["pid"], 1, "S", "node"))
    elif supervision == "身份冲突":
        review._save(process, {**review._read(process), "launch_id": "另一派发"})
    monkeypatch.setattr(review, "_ps_rows", lambda: rows)

    if supervision == "已退出":
        result = lane.review_pr(1810)
        assert (result["verdict"], result["publication"]["state"]) == ("FAILED", "error")
        assert review._read(folder / result["invalidated_outcome"]["history"]) == saved
        assert lane.gateway.sent == ["pending", "error"]
    else:
        with pytest.raises(EffectPending, match="未确认终态或派发身份冲突"):
            lane.review_pr(1810)
        assert review._read(path) == saved and lane.gateway.sent == ["pending"]
    assert sorted(_launches(lane)) == sorted(review.MODELS)


@pytest.mark.parametrize("phase", ["续发", "恢复", "迁移"])
@pytest.mark.parametrize("evidence", ["发现者仅裁决", "发现者回退", "核实器仅摘要", "核实器仅裁决"])
def test_missing_dispatched_directory_leaves_unpublished_outcome_intact(lane, monkeypatch, phase, evidence):
    verifier = evidence.startswith("核实器")
    if verifier:
        _important(lane)
        _put(lane, "fake-verify", json.dumps("不成立"))
    if phase == "续发":
        send = lane.gateway.set_status

        def reject_success(sha, context, state, description):
            if state == "success":
                raise WriteRejected("首次终态发布被拒绝")
            return send(sha, context, state, description)

        with monkeypatch.context() as scoped:
            scoped.setattr(lane.gateway, "set_status", reject_success)
            with pytest.raises(WriteRejected, match="首次终态发布被拒绝"):
                lane.review_pr(1810)
        saved = lane.status(1810)[0]["outcome"]
        assert saved["verdict"] == "PASS"
    else:
        saved = _publish_stale(lane, monkeypatch)
        assert saved["stale_from_verdict"] == "PASS"

    folder = _run_folder(lane, saved)
    slot = _VERIFIER if verifier else review.MODELS[0]
    assert slot in saved["worker_digests"] and "publication" not in saved
    del saved["dispatched_slots"]  # 验证旧裁决仍能依靠摘要和裁决记录识别派发。
    if evidence.endswith("仅摘要"):
        saved["verifier"] = None
    else:
        del saved["worker_digests"]
        if evidence.endswith("回退"):
            saved["reviews"] = []
    path = folder / "outcome.json"
    review._save(path, saved)
    before, launches = path.read_bytes(), _launches(lane)
    shutil.rmtree(folder / slot)
    monkeypatch.setattr(review, "_ps_rows", lambda: [])

    if phase == "迁移":
        git(lane.source, "commit", "--allow-empty", "-qm", "部署新控制器")
    with pytest.raises(EffectPending, match="未确认终态或派发身份冲突"):
        if phase == "迁移":
            lane.migrate_stale(1810, 1)
        else:
            lane.review_pr(1810)
    assert path.read_bytes() == before
    assert lane.gateway.sent == ["pending"] and _launches(lane) == launches


def test_resume_failed_with_lost_dispatched_finder_requires_reconciliation(lane, monkeypatch):
    slot = review.MODELS[0]
    _modes(lane, **{slot: "PASS:log-directory"})
    send = lane.gateway.set_status

    def fail_before_sending(sha, context, state, description):
        if state == "error":
            raise RequestNotSent("终态未发出")
        return send(sha, context, state, description)

    with monkeypatch.context() as scoped:
        scoped.setattr(lane.gateway, "set_status", fail_before_sending)
        with pytest.raises(RequestNotSent, match="终态未发出"):
            lane.review_pr(1810)
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    worker = folder / slot
    path = folder / "outcome.json"
    before, launched = path.read_bytes(), _launches(lane)
    saved = review._read(path)
    failed = next(r for r in saved["reviews"] if r["model"] == slot)
    assert (failed["verdict"], failed["session_id"], failed["container_id"]) == ("FAILED", None, None)
    assert worker.joinpath("launch.json").is_file() and worker.joinpath("events.jsonl").is_dir()
    assert (saved["verdict"], saved["state"]) == ("FAILED", "error")
    assert "worker_digests" not in saved and "publication" not in saved
    assert saved["dispatched_slots"] == sorted(launched) and slot in saved["dispatched_slots"]
    shutil.rmtree(worker)

    with pytest.raises(EffectPending, match="未确认终态或派发身份冲突"):
        lane.review_pr(1810)
    assert path.read_bytes() == before and _launches(lane) == launched
    assert lane.gateway.sent == ["pending"]


@pytest.mark.parametrize("slots", [None, [], "not-a-list", ["../other"], [".."], [1]])
def test_resume_unpublished_failed_before_dispatch_still_publishes_error(lane, slots):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    saved = {"run_id": target.run_id, "target": asdict(target), "verdict": "FAILED", "state": "error",
             "reviews": [{"model": model, "verdict": "FAILED", "session_id": None,
                          "container_id": None, "reason": "派发前准入失败"} for model in review.MODELS],
             "verifier": None, "graded_round": None}
    if slots is not None:
        saved["dispatched_slots"] = slots
    path = folder / "outcome.json"
    review._save(path, saved)

    if slots is None or slots == []:
        result = lane.review_pr(1810)
        assert result == {**saved, "publication": result["publication"]}
        assert result["publication"]["state"] == "error" and lane.gateway.sent == ["error"]
    else:
        before = path.read_bytes()
        with pytest.raises(EffectPending, match="outcome.dispatched_slots 格式无效"):
            lane.review_pr(1810)
        assert path.read_bytes() == before and not lane.gateway.sent
    assert not any((folder / model).exists() for model in review.MODELS)


@pytest.mark.parametrize("change", [None, "state", "pending", "missing-state", "verdict", "graded-round", "failed-without-digests"])
def test_unpublished_block_recomputes_decision_before_resume(lane, monkeypatch, change):
    _important(lane)
    _put(lane, "fake-verify", json.dumps("成立"))
    send = lane.gateway.set_status

    def fail_before_sending(sha, context, state, description):
        if state == "failure":
            raise RequestNotSent("终态未发出")
        return send(sha, context, state, description)

    with monkeypatch.context() as scoped:
        scoped.setattr(lane.gateway, "set_status", fail_before_sending)
        with pytest.raises(RequestNotSent, match="终态未发出"):
            lane.review_pr(1810)
    folder = lane.state_root / "runs" / lane.target(1810, 1).key
    path = folder / "outcome.json"
    saved = review._read(path)
    assert (saved["verdict"], saved["state"]) == ("BLOCK", "failure")
    assert not (folder / "effects" / "status-failure.json").exists()
    if change in ("state", "failed-without-digests"):
        saved["state"] = "success"
    elif change == "pending":
        saved["state"] = "pending"
    elif change == "missing-state":
        del saved["state"]
    elif change == "verdict":
        saved["verdict"] = "PASS"
    elif change == "graded-round":
        saved["graded_round"] = None
    if change == "failed-without-digests":
        saved["verdict"] = "FAILED"
        del saved["worker_digests"]
    review._save(path, saved)
    launches = _launches(lane)

    result = lane.review_pr(1810)
    assert _launches(lane) == launches
    if change is None:
        assert result == {**saved, "publication": result["publication"]}
        assert result["publication"]["state"] == "failure" and lane.gateway.sent == ["pending", "failure"]
    else:
        assert (result["verdict"], result["state"], result["graded_round"]) == ("FAILED", "error", None)
        assert "worker_digests" not in result and result["publication"]["state"] == "error"
        assert result["failure_reason"] == "未发布终态在续跑前证据或裁决不一致"
        assert review._read(folder / result["invalidated_outcome"]["history"]) == saved
        assert lane.gateway.sent == ["pending", "error"]


@pytest.mark.parametrize("journal_state", ["pending", "done"])
@pytest.mark.parametrize("missing_state", [False, True])
def test_sent_pass_is_only_reconciled_even_if_evidence_changed(lane, monkeypatch, journal_state, missing_state):
    _important(lane)
    _put(lane, "fake-verify", json.dumps("不成立"))

    def interrupted():
        if lane.gateway.rows[0]["state"] == "success":
            raise KeyboardInterrupt

    if journal_state == "pending":
        with monkeypatch.context() as scoped:
            scoped.setattr(lane.gateway, "after_write", interrupted)
            with pytest.raises(KeyboardInterrupt):
                lane.review_pr(1810)
    else:
        assert lane.review_pr(1810)["verdict"] == "PASS"
    folder = lane.state_root / "runs" / lane.target(1810, 1).key
    journal = review.Journal(folder / "effects")
    assert journal.load("status-success")["state"] == journal_state
    (folder / _VERIFIER / "events.jsonl").unlink()
    registration = review._read(folder / "target.json")
    registration["review_contract"] = "sha256:" + "f" * 64
    review._save(folder / "target.json", registration)
    saved = review._read(folder / "outcome.json")
    saved["target"]["review_contract"] = registration["review_contract"]
    del saved["target"]["reuse_planned"]  # 历史 outcome 省略默认值，仍属于当前 run。
    if missing_state:
        saved.pop("publication", None)
        del saved["state"]
    review._save(folder / "outcome.json", saved)

    result = lane.review_pr(1810)
    assert (result["verdict"], result["state"], result["publication"]["state"]) == ("PASS", "success", "success")
    assert review._read(folder / "outcome.json") == result
    assert journal.done("status-success") and not list(folder.glob("outcome.evidence-invalidated-*.json"))
    assert lane.gateway.sent == ["pending", "success"]


@pytest.mark.parametrize("journal_state", ["pending", "done"])
@pytest.mark.parametrize("stale", [False, True])
@pytest.mark.parametrize("damage", [
    {"state": "failure"}, {"verdict": "BLOCK"}, {"graded_round": {"verdict": "BLOCK"}}, {"graded_round": "PASS"},
])
def test_sent_terminal_refuses_conflicting_decision(lane, monkeypatch, journal_state, stale, damage):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key

    def interrupt_after_send():
        if lane.gateway.sent[-1] == "success":
            raise KeyboardInterrupt

    if journal_state == "pending":
        with monkeypatch.context() as scoped:
            scoped.setattr(lane.gateway, "after_write", interrupt_after_send)
            with pytest.raises(KeyboardInterrupt):
                lane.review_pr(1810)
    else:
        assert lane.review_pr(1810)["verdict"] == "PASS"
    effect = folder / "effects" / "status-success.json"
    assert review.Journal(effect.parent).load("status-success")["state"] == journal_state
    path = folder / "outcome.json"
    saved = review._read(path)
    assert saved["graded_round"]["verdict"] == "PASS"
    if stale:
        saved.update(verdict="STALE", stale_from_verdict="PASS")
        if "verdict" in damage:
            damage = {"stale_from_verdict": damage["verdict"]}
    review._save(path, {**saved, **damage})
    recorded_outcome, recorded_effect = path.read_bytes(), effect.read_bytes()
    remote = lane.gateway.statuses(target.head_sha)
    launched = _launches(lane)

    message = "graded_round 明细不符" if "graded_round" in damage else "本 run 终态与 outcome 不符"
    with pytest.raises(EffectPending, match=message):
        lane.review_pr(1810)

    assert path.read_bytes() == recorded_outcome and effect.read_bytes() == recorded_effect
    assert not list(folder.glob("outcome.stale-*.json"))
    assert lane.gateway.statuses(target.head_sha) == remote and lane.gateway.sent == ["pending", "success"]
    assert _launches(lane) == launched


@pytest.mark.parametrize("stale", [False, True], ids=["续跑", "裁决后转STALE"])
@pytest.mark.parametrize("damage", ["重要发现成立", "空明细", "缺明细", "字段损坏", "沿用带核实"])
def test_pending_terminal_does_not_claim_inconsistent_graded_pass(lane, stale, damage):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    publisher = review.StatusPublisher(lane.gateway, target, folder, lane.state_root / "status-locks")
    graded = _empty_pass_round()
    saved = {"run_id": target.run_id, "target": asdict(target), "verdict": "PASS", "state": "success",
             "graded_round": graded}
    source = None
    if damage == "重要发现成立":
        findings = review.merge_and_dedupe_findings([
            review.parse_finder_findings(review.MODELS[0], "BLOCK", [_finding("重要")]),
        ])
        finding = findings[0]
        judgments = review.parse_verifier_judgments(
            [finding.id], [json.dumps({"finding_id": finding.id, "status": "成立", "evidence": "源码核对"})],
        )
        blocked = review.serialize_graded_round(review.evaluate_round(review.SINGLE_ROUND, findings, judgments))
        assert blocked["verdict"] == "BLOCK"
        graded.update(confirmed_important=blocked["confirmed_important"], verified=blocked["verified"])
    elif damage == "空明细":
        saved["graded_round"] = None
    elif damage == "缺明细":
        del saved["graded_round"]
    elif damage == "字段损坏":
        graded["non_blocking"] = {}
    else:
        source = "valid-source"
        saved.update(reviews=[], verifier=None, reused_from={"run_id": source})
        graded["verified"] = {"F1": {"finding_id": "F1", "status": "不成立", "evidence": "源码核对"}}
        assert normalize_graded_round(graded, "PASS") == graded
    if stale:
        saved.update(verdict="STALE", stale_from_verdict="PASS")
    path, journal = folder / "outcome.json", folder / "effects" / "status-success.json"
    review._save(path, saved)
    review._save(journal, {"state": "pending"})
    lane.gateway.set_status(target.head_sha, review.CONTEXT, "success", publisher._description("success", source))
    before = (path.read_bytes(), journal.read_bytes(), lane.gateway.statuses(target.head_sha))

    with pytest.raises(EffectPending, match="graded_round 明细不符"):
        publisher.claim_terminal(saved)
    with pytest.raises(EffectPending, match="graded_round 明细不符"):
        lane.review_pr(1810)

    assert (path.read_bytes(), journal.read_bytes(), lane.gateway.statuses(target.head_sha)) == before
    assert not list(folder.glob("outcome.*.json")) and lane.gateway.sent == ["success"]


@pytest.mark.parametrize("stale", [False, True])
@pytest.mark.parametrize("source", ["远端终态", "本地 journal", "本地 publication", "未发终态", "当前目标已漂移"])
def test_foreign_outcome_cannot_be_claimed_or_relabeled(lane, monkeypatch, stale, source):
    published = lane.review_pr(1810)
    target = review.ReviewTarget(**published["target"])
    folder = _run_folder(lane, published)
    other = lane.target(1810, target.attempt + 1)
    saved = dict(published)
    if source != "本地 publication":
        del saved["publication"]
    if source != "本地 journal":
        (folder / "effects" / "status-success.json").unlink()
    if source == "未发终态":
        lane.gateway.rows.pop(0)
    if source == "当前目标已漂移":
        monkeypatch.setattr(lane, "target", lambda *_, **__: target)
        lane.gateway.pr["head"]["sha"] = "f" * 40
    if source != "远端终态":
        saved["target"] = asdict(other)
    if source != "本地 journal":
        saved["run_id"] = other.run_id
    if stale:
        saved.update(verdict="STALE", stale_from_verdict="PASS")
    path = folder / "outcome.json"
    review._save(path, saved)
    before, inode = path.read_bytes(), path.stat().st_ino
    launches, sent = _launches(lane), list(lane.gateway.sent)
    publisher = review.StatusPublisher(lane.gateway, target, folder, lane.state_root / "status-locks")

    message = "outcome 与当前 run 不符"
    with pytest.raises(EffectPending, match=message):
        publisher.claim_terminal(saved)
    if stale:
        with pytest.raises(EffectPending, match=message):
            lane.recover_stale(target, folder, publisher, saved)
    with pytest.raises(EffectPending, match=message):
        lane.review_pr(1810)

    assert path.read_bytes() == before and path.stat().st_ino == inode
    assert not list(folder.glob("outcome.*.json"))
    assert lane.gateway.sent == sent and _launches(lane) == launches


@pytest.mark.parametrize("outcome", ["missing", "conflict", "stale-conflict"])
def test_sent_terminal_journals_require_manual_reconciliation_without_unambiguous_outcome(lane, outcome):
    published = lane.review_pr(1810)
    folder = _run_folder(lane, published)
    path = folder / "outcome.json"
    journal = review.Journal(folder / "effects")
    assert journal.done("status-success")
    if outcome == "missing":
        path.unlink()
        reason = "缺少 outcome.json"
    else:
        target = review.ReviewTarget(**published["target"])
        journal._save("status-failure", {"state": "done", "result": {
            **published["publication"], "id": published["publication"]["id"] + 1, "state": "failure",
            "description": review._status_description(target, "failure"),
        }})
        assert journal.done("status-failure")
        if outcome == "stale-conflict":
            published.pop("publication")
            review._save(path, {**published, "verdict": "STALE", "stale_from_verdict": "PASS"})
        reason = "多个已发送终态 journal"
    saved = path.read_bytes() if path.exists() else None
    launches = _launches(lane)

    with pytest.raises(EffectPending, match=reason):
        lane.review_pr(1810)

    assert (path.read_bytes() if path.exists() else None) == saved
    assert _launches(lane) == launches and lane.gateway.sent == ["pending", "success"]


@pytest.mark.parametrize("stale", [False, True])
@pytest.mark.parametrize("remote", ["match", "missing", "conflict", "malformed"])
def test_recorded_publication_is_never_replaced_when_journal_is_lost_or_conflicts(lane, stale, remote):
    published = lane.review_pr(1810)
    assert (published["verdict"], published["publication"]["state"]) == ("PASS", "success")
    folder = _run_folder(lane, published)
    path = folder / "outcome.json"
    launches = _launches(lane)
    if stale:
        published.update(verdict="STALE", stale_from_verdict="PASS", reason="发布后漂移")
    if remote == "conflict":
        published["publication"]["state"] = "failure"
        reason = "outcome.publication 与远端终态不一致"
    else:
        (folder / "effects" / "status-success.json").unlink()
        reason = "终态 journal 缺失"
    if remote == "missing":
        lane.gateway.hide = True
    if remote == "malformed":
        published["publication"]["state"] = []
    review._save(path, published)
    (folder / review.MODELS[0] / "events.jsonl").unlink()

    if remote == "match":
        result = lane.review_pr(1810)
        assert (result["verdict"], result["state"], result["publication"]) == (
            "PASS", "success", published["publication"])
        assert review._read(path) == result
    else:
        with pytest.raises(EffectPending, match=reason):
            lane.review_pr(1810)
        assert review._read(path) == published
    assert _launches(lane) == launches and lane.gateway.sent == ["pending", "success"]


@pytest.mark.parametrize("journal", ["done", "pending", "缺失"])
@pytest.mark.parametrize("field", ["远端 ID", "本地 ID", "本地 SHA", "本地描述"])
def test_claim_does_not_replace_recorded_publication(lane, journal, field):
    published = lane.review_pr(1810)
    publication = published["publication"]
    folder = _run_folder(lane, published)
    effect = folder / "effects" / "status-success.json"
    if journal == "缺失":
        effect.unlink()
    elif journal == "pending":
        recorded = review._read(effect)
        review._save(effect, {**recorded, "state": "pending"})
    if field == "远端 ID":
        lane.gateway.set_status(publication["sha"], review.CONTEXT, "success", publication["description"])
        assert lane.gateway.rows[0]["id"] != publication["id"]
    else:
        key, value = {"本地 ID": ("id", True), "本地 SHA": ("sha", "f" * 40),
                      "本地描述": ("description", "另一轮的绑定描述")}[field]
        publication[key] = value
    path = folder / "outcome.json"
    review._save(path, published)
    before = path.read_bytes()
    journal_before = effect.read_bytes() if effect.exists() else None
    sent, launched = list(lane.gateway.sent), _launches(lane)

    with pytest.raises(EffectPending, match="outcome.publication 与远端终态不一致，须人工对账，不发送新终态"):
        lane.review_pr(1810)

    assert path.read_bytes() == before
    assert (effect.read_bytes() if effect.exists() else None) == journal_before
    if journal == "pending":
        assert review._read(effect)["state"] == "pending"
    assert lane.gateway.sent == sent and _launches(lane) == launched


@pytest.mark.parametrize("remote", ["匹配", "另一终态", "描述不符"])
def test_resume_claims_current_run_terminal_without_local_publication(lane, remote):
    published = lane.review_pr(1810)
    assert published["publication"]["state"] == "success"
    folder = _run_folder(lane, published)
    path = folder / "outcome.json"
    saved = {key: value for key, value in published.items() if key != "publication"}
    review._save(path, saved)
    (folder / "effects" / "status-success.json").unlink()
    (folder / review.MODELS[0] / "session.jsonl").unlink()
    launches = _launches(lane)
    if remote == "另一终态":
        lane.gateway.rows[0].update(state="failure", description=published["publication"]["description"].removesuffix(
            "success") + "failure")
    elif remote == "描述不符":
        lane.gateway.rows[0]["description"] += " reuse=other-source"

    if remote == "匹配":
        assert lane.review_pr(1810) == published
        assert review._read(path) == published
    else:
        with pytest.raises(EffectPending, match="本 run 终态与 outcome 不符"):
            lane.review_pr(1810)
        assert review._read(path) == saved
    assert list((folder / "effects").glob("*.json")) == [folder / "effects" / "status-pending.json"]
    assert _launches(lane) == launches and lane.gateway.sent == ["pending", "success"]


@pytest.mark.parametrize("recorded", [False, True])
@pytest.mark.parametrize("decision", [
    {"verdict": "BLOCK"},
    {"verdict": "STALE", "stale_from_verdict": "BLOCK"},
    {"verdict": "PASS", "graded_round": {"verdict": "BLOCK"}},
    {"verdict": "PASS", "graded_round": "PASS"},
])
def test_claim_rejects_local_decision_conflict_without_terminal_journal(lane, recorded, decision):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    publisher = review.StatusPublisher(lane.gateway, target, folder, lane.state_root / "status-locks")
    lane.gateway.set_status(target.head_sha, review.CONTEXT, "success", publisher._description("success", None))
    saved = {"run_id": target.run_id, "target": asdict(target), **decision}
    if recorded:
        saved["publication"] = publisher.probe_run_terminal()
        assert saved["publication"]["state"] == "success"
    path = folder / "outcome.json"
    review._save(path, saved)
    before = path.read_bytes()

    message = "graded_round 明细不符" if "graded_round" in decision else "本 run 终态与 outcome 不符"
    with pytest.raises(EffectPending, match=message):
        lane.review_pr(1810)

    assert path.read_bytes() == before and not list(folder.glob("outcome.*.json"))
    assert not list((folder / "effects").glob("status-*.json"))
    assert lane.gateway.sent == ["success"] and not (folder.parent / "launches").exists()


@pytest.mark.parametrize("reuse", [False, True])
@pytest.mark.parametrize("state", ["success", "failure"])
def test_registered_attempt_never_replaces_current_run_terminal_with_pending(lane, env, monkeypatch, reuse, state):
    source = None
    if reuse:
        source = lane.review_pr(1810)["run_id"]
        _advance_main(lane, env)
    target = lane.target(1810, 1)
    assert target.reuse_planned is reuse
    folder = lane.state_root / "runs" / target.key
    locks = lane.state_root / "status-locks"
    publisher = review.StatusPublisher(lane.gateway, target, folder, locks)
    lane.gateway.set_status(target.head_sha, review.CONTEXT, state, publisher._description(state, source))
    remote = lane.gateway.rows[0].copy()
    sent = list(lane.gateway.sent)
    launches = _launches(lane) if reuse else []
    reads = []
    statuses = lane.gateway.statuses
    monkeypatch.setattr(lane.gateway, "statuses", lambda sha: reads.append(sha) or statuses(sha))
    if reuse:
        assert lane.reuse_source(target)["run_id"] == source

    with pytest.raises(EffectPending, match="不能写回 pending"):
        lane.review_pr(1810)

    assert reads == [target.head_sha]
    assert lane.gateway.rows[0] == remote and lane.gateway.sent == sent
    assert not (folder / "outcome.json").exists() and not (folder / "effects").exists()
    assert not any(p.is_dir() for p in folder.iterdir())
    assert not list(locks.glob(f"*-{target.head_sha}/publisher.json"))
    assert (_launches(lane) if reuse else []) == launches
    if not reuse:
        assert not (folder.parent / "launches").exists()


@pytest.mark.parametrize("has_outcome", [False, True])
@pytest.mark.parametrize("creator_kind", ["另一 App", "普通用户"])
def test_newer_foreign_status_cannot_shadow_frozen_head_terminal(lane, monkeypatch, has_outcome, creator_kind):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    publisher = review.StatusPublisher(lane.gateway, target, folder, lane.state_root / "status-locks")
    if has_outcome:
        prior = lane.review_pr(1810)
        launches = _launches(lane)
    else:
        lane.gateway.set_status(target.head_sha, review.CONTEXT, "success", publisher._description("success", None))
    remote = lane.gateway.rows[0]
    sends = list(lane.gateway.sent)
    creator = ({"login": "other-app[bot]", "type": "Bot"} if creator_kind == "另一 App"
               else {"login": lane.gateway.bot, "type": "User"})
    monkeypatch.setattr(lane.gateway, "statuses", lambda _: [
        {**remote, "id": 101, "state": "pending", "creator": creator},
        {**remote, "id": 102, "state": "pending", "sha": "f" * 40},
        {**remote, "id": 103, "state": "pending", "context": "other/context"},
        remote,
    ])

    if has_outcome:
        assert lane.review_pr(1810) == prior
        assert _launches(lane) == launches
    else:
        with pytest.raises(EffectPending, match="不能写回 pending"):
            lane.review_pr(1810)
        assert {p.name for p in folder.iterdir()} == {"target.json", "owner.lock"}
        assert not (folder.parent / "launches").exists()
    assert lane.gateway.sent == sends


def test_executor_resume_sees_review_app_failure_and_publisher_claims_only_its_app(lane, env):
    class ExecutorGateway(Gateway):
        create_status = RepoGateway.create_status

    executor_gateway = ExecutorGateway(env)
    review_gateway = lane.gateway
    review_gateway.bot = "newchanlun-review-gate[bot]"
    review_gateway.rows = executor_gateway.rows  # 两个 App 读取同一 head 的全来源状态。
    head = parse_sha(executor_gateway.pr["head"]["sha"])
    ticket = 4242
    unit = WorkUnit(ticket, None, env.base, ("changed-",), "feature", False,
                    DedicatedPilot(EligibilityProof(ticket, (), False, False, ()), "pytest-scope"),
                    parse_run_id(f"t{ticket}-1"))
    locks = lane.state_root / "status-locks"
    executor = TicketExecutor(unit, executor_gateway, claims=ClaimStore(env.home / "claims"), status_locks=locks)
    journal = Journal(env.home / "delivery")
    description = "执行器审查通过"
    executor._publish_status(journal, head, description)
    assert journal.done(f"status-{head}")
    assert executor_gateway.sent == ["success"]

    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    publisher = review.StatusPublisher(review_gateway, target, folder, locks)
    review_gateway.set_status(head, review.CONTEXT, "failure", publisher._description("failure", None))
    failure = review_gateway.rows[0]

    with pytest.raises(Stale, match="^status_latest:failure$"):
        executor._publish_status(journal, head, description)
    assert review.latest_status(executor_gateway, head) == failure

    # 模拟随后出现的同名状态；即使描述相同，也不能当作审查 App 的写入。
    for creator in ({"login": executor_gateway.bot, "type": "Bot"}, {"login": review_gateway.bot, "type": "User"}):
        review_gateway.rows.insert(0, {
            **failure, "id": len(review_gateway.rows) + 1, "state": "pending", "creator": creator,
        })
    assert publisher.probe_published("failure") == {
        "id": failure["id"], "sha": head, "state": "failure", "description": failure["description"],
    }
    assert executor_gateway.sent == ["success"] and review_gateway.sent == ["failure"]


def test_publisher_can_read_its_own_journal_with_group_write_umask(lane):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    publisher = review.StatusPublisher(lane.gateway, target, folder, lane.state_root / "status-locks")
    previous = os.umask(0o002)
    try:
        pending = publisher.publish("pending")
        assert publisher.publish("pending") == pending
        assert publisher.publish("error")["state"] == "error"
    finally:
        os.umask(previous)
    assert lane.gateway.sent == ["pending", "error"]


@pytest.mark.parametrize(("entry", "effect"), [
    ("扫描终态", "status-error"),
    ("发布 pending", "status-pending"),
    ("核对远端终态", "status-success"),
])
@pytest.mark.parametrize("kind", ["FIFO", "符号链接", "悬空符号链接", "损坏 JSON", "超深 JSON", "无效状态"])
def test_status_journal_fails_closed_without_blocking(lane, entry, effect, kind):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    path = folder / "effects" / f"{effect}.json"
    path.parent.mkdir()
    if kind == "FIFO":
        os.mkfifo(path, 0o600)
    elif kind in ("符号链接", "悬空符号链接"):
        other = folder / "other.json"
        if kind == "符号链接":
            review._save(other, {"state": "reconciled_not_applied"})
        path.symlink_to(other)
    else:
        path.write_text({"损坏 JSON": "{", "超深 JSON": _deep_json()}.get(kind, '{"state":null}'))
    before = path.lstat()

    publisher = review.StatusPublisher(lane.gateway, target, folder, lane.state_root / "status-locks")
    if entry == "核对远端终态":
        lane.gateway.set_status(target.head_sha, review.CONTEXT, "success", publisher._description("success", None))
    sends = list(lane.gateway.sent)

    def blocked(*_):
        pytest.fail(f"读取无写端的 {effect} FIFO 挂起")

    previous = signal.signal(signal.SIGALRM, blocked)
    signal.setitimer(signal.ITIMER_REAL, 5)
    try:
        with pytest.raises(EffectPending, match=f"状态 journal 不可读或不是常规文件（{effect}），须人工对账"):
            if entry == "核对远端终态":
                publisher.publish("error")
            else:
                lane.review_pr(1810)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, previous)

    assert path.lstat().st_ino == before.st_ino
    assert list(path.parent.iterdir()) == [path]
    assert lane.gateway.sent == sends
    assert not (folder / "outcome.json").exists() and not (folder.parent / "launches").exists()


@pytest.mark.parametrize("kind", ["空目录链接", "有记录的目录链接", "悬空链接", "非目录", "组可写"])
def test_status_journal_rejects_invalid_effects_directory(lane, tmp_path, kind):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    effects = folder / "effects"
    destination = tmp_path / "outside-effects"
    if kind == "非目录":
        effects.write_text("原件")
    elif kind == "组可写":
        effects.mkdir()
        effects.chmod(0o770)
    else:
        if kind != "悬空链接":
            destination.mkdir(mode=0o700)
        if kind == "有记录的目录链接":
            review._save(destination / "status-pending.json", {"state": "pending"})
        effects.symlink_to(destination, target_is_directory=True)
    before = {p.name: p.read_bytes() for p in destination.iterdir()} if destination.exists() else None
    publisher = review.StatusPublisher(lane.gateway, target, folder, lane.state_root / "status-locks")
    journal = review._StatusJournal(folder)
    message = "effects 目录不能是符号链接、权限不符或非目录"

    with pytest.raises(EffectPending, match=message):
        journal.load("status-pending")
    with pytest.raises(EffectPending, match=message):
        publisher.publish("pending")
    with pytest.raises(EffectPending, match=message):
        journal._save("status-pending", {"state": "done"})
    with pytest.raises(EffectPending, match=message):
        journal._restore("status-pending", None)
    with pytest.raises(EffectPending, match=message):
        lane.reconcile(target.run_id, "远端未应用")

    after = {p.name: p.read_bytes() for p in destination.iterdir()} if destination.exists() else None
    assert before == after and not lane.gateway.sent


def test_status_journal_replace_stays_in_the_open_effects_directory(lane, tmp_path, monkeypatch):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    effects = folder / "effects"
    parked = folder / "parked-effects"
    destination = tmp_path / "outside-effects"
    baseline = {"state": "reconciled_not_applied"}
    review._save(destination / "status-pending.json", baseline)
    replace_file = os.replace

    def swap_before_replace(src, dst, **kwargs):
        replace_file(effects, parked)
        effects.symlink_to(destination, target_is_directory=True)
        replace_file(src, dst, **kwargs)

    monkeypatch.setattr(os, "replace", swap_before_replace)
    written = {"state": "pending"}
    review._StatusJournal(folder)._save("status-pending", written)

    assert review._read(parked / "status-pending.json") == written
    assert list(parked.iterdir()) == [parked / "status-pending.json"]
    assert review._read(destination / "status-pending.json") == baseline


@pytest.mark.parametrize("status", ["success", "error", "pending"])
@pytest.mark.parametrize("invalid_state", ["", "unknown", [], {}, None, 1])
def test_invalid_status_journal_never_resends_on_resume_or_publish(lane, monkeypatch, status, invalid_state):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    publisher = review.StatusPublisher(lane.gateway, target, folder, lane.state_root / "status-locks")
    if status == "error":
        _put(lane, "fake-mode", "failed")
    send = lane.gateway.set_status

    def lose_write_result(sha, context, state, description):
        if state == status:
            lane.gateway.sent.append(state)
            raise OutcomeUnknown("请求已发出，结果不明")
        return send(sha, context, state, description)

    effect = f"status-{status}"
    with monkeypatch.context() as scoped:
        scoped.setattr(lane.gateway, "set_status", lose_write_result)
        with pytest.raises(EffectPending, match=f"{effect} 已发出"):
            lane.review_pr(1810)
    sent = ["pending"] if status == "pending" else ["pending", status]
    assert lane.gateway.sent == sent
    assert all(row["state"] != status for row in lane.gateway.rows)

    path = folder / "effects" / f"{effect}.json"
    record = review._read(path)
    assert record["state"] == "pending"
    review._save(path, {**record, "state": invalid_state})
    before, inode = path.read_bytes(), path.stat().st_ino
    reason = f"状态 journal 不可读或不是常规文件（{effect}），须人工对账"

    with pytest.raises(EffectPending, match=reason):
        lane.review_pr(1810)
    assert path.read_bytes() == before and path.stat().st_ino == inode
    assert lane.gateway.sent == sent

    with pytest.raises(EffectPending, match=reason):
        publisher.publish(status)
    assert path.read_bytes() == before and path.stat().st_ino == inode
    assert lane.gateway.sent == sent


@pytest.mark.parametrize("recorded", [False, True])
@pytest.mark.parametrize("entry", ["续发", "STALE 恢复", "跨部署迁移"])
def test_claim_rejects_visible_terminal_that_conflicts_with_reconciliation(lane, recorded, entry):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    publisher = review.StatusPublisher(lane.gateway, target, folder, lane.state_root / "status-locks")
    description = publisher._description("success", None)
    lane.gateway.set_status(target.head_sha, review.CONTEXT, "success", description)
    journal = review.Journal(folder / "effects")
    journal._save("status-success", {"state": "pending"})
    original = journal.reconcile_not_applied("status-success", "当时未见该终态")
    saved = {"run_id": target.run_id, "target": asdict(target), "verdict": "PASS", "state": "success"}
    if entry != "续发":
        saved.update(verdict="STALE", stale_from_verdict="PASS")
    if recorded:
        saved["publication"] = {"id": 1, "sha": target.head_sha, "state": "success", "description": description}
    path = folder / "outcome.json"
    review._save(path, saved)
    if entry == "跨部署迁移":
        git(lane.source, "commit", "--allow-empty", "-qm", "部署新 controller")

    with pytest.raises(EffectPending, match="对账记录冲突"):
        if entry == "跨部署迁移":
            lane.migrate_stale(1810, 1)
        else:
            lane.review_pr(1810)

    assert journal.load("status-success") == original
    assert review._read(path) == saved and not list(folder.glob("outcome.*.json"))
    assert lane.gateway.sent == ["success"] and not (folder.parent / "launches").exists()


@pytest.mark.parametrize(("record", "state", "reuse", "expected"), [
    (None, "success", None, "认领"),
    ("pending", "success", None, "收敛"),
    ("reconciled_not_applied", "success", None, "对账冲突"),
    (None, "error", None, "拒绝覆盖"),
    ("pending", "success", "其他来源", "拒绝覆盖"),
])
def test_publish_does_not_overwrite_current_run_terminal(lane, monkeypatch, record, state, reuse, expected):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    publisher = review.StatusPublisher(lane.gateway, target, folder, lane.state_root / "status-locks")
    description = publisher._description("success", None)
    lane.gateway.set_status(target.head_sha, review.CONTEXT, "success", description)
    journal = review.Journal(folder / "effects")
    effect = f"status-{state}"
    if record is not None:
        journal._save(effect, {"state": record})
    reads = []
    statuses = lane.gateway.statuses
    monkeypatch.setattr(lane.gateway, "statuses", lambda sha: reads.append(sha) or statuses(sha))

    if expected in ("认领", "收敛"):
        assert publisher.publish(state, reuse) == {
            "id": 1, "sha": target.head_sha, "state": "success", "description": description,
        }
    else:
        with pytest.raises(EffectPending, match="对账记录冲突" if expected == "对账冲突" else "不覆盖"):
            publisher.publish(state, reuse)
    stored = journal.load(effect)
    assert (stored["state"] if stored is not None else None) == (
        "done" if expected in ("认领", "收敛") else record)
    if expected == "对账冲突":
        for different in ("pending", "error"):
            with pytest.raises(EffectPending, match="对账记录冲突"):
                publisher.publish(different)
            assert journal.load(effect) == stored
    assert reads == [target.head_sha] * (3 if expected == "对账冲突" else 1)
    assert lane.gateway.sent == ["success"]


@pytest.mark.parametrize(("field", "damaged"), [
    ("run_id", "另一 run"),
    ("verdict", "BLOCK"),
    ("state", "failure"),
    ("reviews", [{}]),
    ("verifier", {}),
    ("failure_reason", "与 PASS 矛盾"),
    ("target.head_sha", "0" * 40),
    ("graded_round", {}),
    ("reused_from", "非对象"),
    ("reused_from.run_id", "另一原件"),
    ("reused_from.reviews", []),
    ("reused_from.publication", {}),
    ("reused_from.head_sha", "0" * 40),
    ("reused_from.base_sha", "0" * 40),
    ("reused_from.merge_base_sha", "0" * 40),
    ("reused_from.patch_id", "另一补丁"),
])
def test_unpublished_reuse_rejects_changed_decision(lane, env, monkeypatch, field, damaged):
    folder = _interrupt_before_reuse_success(lane, env, monkeypatch)
    path = folder / "outcome.json"
    saved = review._read(path)
    key, _, nested = field.partition(".")
    if nested:
        saved[key][nested] = damaged
    else:
        saved[key] = damaged
    review._save(path, saved)
    sent, launches = list(lane.gateway.sent), _launches(lane)

    pending_reason = {"run_id": "outcome 与当前 run 不符", "target.head_sha": "outcome 与当前 run 不符",
                      "reused_from": "outcome.reused_from 来源无效",
                      "reviews": "存在工蜂派发或摘要证据", "verifier": "存在工蜂派发或摘要证据"}.get(field)
    if pending_reason is not None:
        with pytest.raises(EffectPending, match=pending_reason):
            lane.review_pr(1810)
        assert review._read(path) == saved and not list(folder.glob("outcome.reuse-invalidated-*.json"))
    else:
        result = lane.review_pr(1810)
        assert result["verdict"] == "STALE" and "publication" not in result
        history = result["invalidated_reuse"]["history"]
        assert history.startswith("outcome.reuse-invalidated-")
        assert review._read(folder / history) == saved and review._read(path) == result
    assert lane.gateway.sent == sent and _launches(lane) == launches


@pytest.mark.parametrize(("field", "value", "reason"), [
    ("dispatched_slots", [review.MODELS[0]], "存在工蜂派发或摘要证据"),
    ("dispatched_slots", "损坏", "存在工蜂派发或摘要证据"),
    ("worker_digests", {}, "存在工蜂派发或摘要证据"),
])
def test_unpublished_reuse_preserves_conflicting_dispatch_evidence(lane, env, monkeypatch, field, value, reason):
    folder = _interrupt_before_reuse_success(lane, env, monkeypatch)
    path = folder / "outcome.json"
    review._save(path, {**review._read(path), field: value})
    assert not (folder / review.MODELS[0]).exists()
    before, sent = path.read_bytes(), list(lane.gateway.sent)

    with pytest.raises(EffectPending, match=reason):
        lane.review_pr(1810)

    assert path.read_bytes() == before and lane.gateway.sent == sent
    assert not list(folder.glob("outcome.reuse-invalidated-*.json"))


@pytest.mark.parametrize("late", [False, True], ids=["重验前", "持锁复核"])
@pytest.mark.parametrize(("conflict", "slot", "reason"), [
    ("派发记录", review.MODELS[0], "存在已派发工蜂"),
    ("活动监督", review.MODELS[1], "活动监督进程"),
    ("残留 checkout", review._verifier_slot(), "已有审阅 checkout"),
])
def test_unpublished_reuse_preserves_current_slot_conflicts(lane, env, monkeypatch, late, conflict, slot, reason):
    folder = _interrupt_before_reuse_success(lane, env, monkeypatch)
    path = folder / "outcome.json"
    target = review.ReviewTarget(**review._read(path)["target"])
    before, sent = path.read_bytes(), list(lane.gateway.sent)
    worker = folder / slot

    def add_conflict():
        if conflict == "派发记录":
            review._save(worker / "launch.json", {})
        elif conflict == "活动监督":
            monkeypatch.setattr(review, "_ps_rows", lambda: [(4200, 1, "S", f"监督替身 --output-dir {worker}")])
        else:
            (lane.checkout_root / target.run_id / slot).mkdir(parents=True)

    if late:
        admit = lane.reuse_admission

        def admission_with_conflict(target, source):
            admission = admit(target, source)
            assert admission is not None
            add_conflict()
            return admission

        monkeypatch.setattr(lane, "reuse_admission", admission_with_conflict)
    else:
        add_conflict()

    with pytest.raises(EffectPending, match=reason):
        lane.review_pr(1810)

    assert path.read_bytes() == before and lane.gateway.sent == sent
    assert not list(folder.glob("outcome.reuse-invalidated-*.json"))


@pytest.mark.parametrize("record_empty_slots", [False, True], ids=["无槽位字段", "空槽位列表"])
def test_unpublished_reuse_publishes_normalized_outcome_with_current_admission(lane, env, monkeypatch, record_empty_slots):
    folder = _interrupt_before_reuse_success(lane, env, monkeypatch)
    path = folder / "outcome.json"
    saved = review._read(path)
    original_admission = saved["reused_from"]["admission"]
    saved["reused_from"]["admission"] = {"旧记录": True}
    if record_empty_slots:
        saved["dispatched_slots"] = []
    review._save(path, saved)
    sent, launches = list(lane.gateway.sent), _launches(lane)
    publish = review.StatusPublisher.publish

    def check_canonical_before_send(publisher, state, reused_from=None):
        normalized = review._read(path)
        assert normalized["reused_from"]["admission"] == original_admission
        assert "publication" not in normalized
        return publish(publisher, state, reused_from)

    monkeypatch.setattr(review.StatusPublisher, "publish", check_canonical_before_send)

    result = lane.review_pr(1810)

    assert (result["verdict"], result["publication"]["state"]) == ("PASS", "success")
    assert result["reused_from"]["admission"] == original_admission
    assert review._read(path) == result
    assert lane.gateway.sent == [*sent, "success"] and _launches(lane) == launches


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


@pytest.mark.parametrize(("failure", "expected"), [(KeyboardInterrupt, KeyboardInterrupt), (OSError, EffectPending)])
def test_interrupted_launch_registration_can_retry_same_attempt(lane, monkeypatch, failure, expected):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    worker = folder / review.MODELS[0]
    save = review._save

    def interrupt_registration(path, value):
        if path == worker / "launch.json":
            raise failure("写入派发记录前中断")
        save(path, value)

    with monkeypatch.context() as paused:
        paused.setattr(review, "_save", interrupt_registration)
        with pytest.raises(expected):
            lane.review_pr(1810)

    assert (worker / "prepare.json").is_file()
    assert not review._worker_dispatched(worker)
    assert not (folder / "outcome.json").exists()

    result = lane.review_pr(1810)

    assert result["run_id"] == target.run_id and result["publication"]["state"] == "success"
    assert [r["verdict"] for r in result["reviews"]] == ["PASS", "PASS"]
    assert lane.gateway.sent == ["pending", "success"]
    assert sorted(_launches(lane)) == sorted(review.MODELS)


@pytest.mark.parametrize("kind", ["目录", "FIFO"])
def test_log_open_failure_after_launch_registration_is_terminal(lane, monkeypatch, kind):
    slot = review.MODELS[0]
    open_log = review._open_supervisor_log

    def invalid_log(worker):
        if worker.name == slot:
            path = worker / "supervisor.log"
            if kind == "FIFO":
                os.mkfifo(path, 0o600)
            else:
                path.mkdir()
        return open_log(worker)

    monkeypatch.setattr(review, "_open_supervisor_log", invalid_log)
    result = lane.review_pr(1810)

    target = review.ReviewTarget(**result["target"])
    worker = _run_folder(lane, result) / slot
    receipt = review._read_terminal_receipt(worker, target, require_dispatch_binding=True)
    assert receipt is not None
    assert (receipt["status"], receipt["failure_reason"], receipt["container_closed"]) == (
        "failed", "SupervisorNotStarted", True,
    )
    assert review._read(worker / "checkout-cleanup.json")["state"] == "removed"
    assert not (lane.checkout_root / target.run_id / slot).exists()
    assert (result["verdict"], result["publication"]["state"]) == ("FAILED", "error")
    assert lane.gateway.sent == ["pending", "error"] and _launches(lane) == [review.MODELS[1]]


@pytest.mark.parametrize("kind", ["directory", "fifo"])
def test_malformed_supervisor_log_does_not_block_open_or_trigger_redispatch(lane, kind):
    _important(lane)
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    assert len(lane.run_reviewers(target, folder)) == len(review.MODELS)
    launches = _launches(lane)
    worker = folder / _VERIFIER
    worker.mkdir()
    path = worker / "supervisor.log"
    if kind == "fifo":
        os.mkfifo(path, 0o600)
    else:
        path.mkdir()

    def blocked(*_):
        pytest.fail("打开监督日志或重新登记 attempt 时挂起")

    previous = signal.signal(signal.SIGALRM, blocked)
    signal.setitimer(signal.ITIMER_REAL, 10)
    try:
        with pytest.raises((OSError, IdentityError)):
            with review._open_supervisor_log(worker):
                pytest.fail("监督日志不是常规文件")
        with pytest.raises(EffectPending, match="监督进程未见终态"):
            lane.review_pr(1810)
        assert lane.target(1810, 2).registered_at_ns > target.registered_at_ns
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, previous)
    assert not (worker / "prepare.json").exists() and not (worker / "launch.json").exists()
    assert not (lane.checkout_root / target.run_id / _VERIFIER).exists()
    assert not (worker.parent / "outcome.json").exists()
    assert lane.gateway.sent == ["pending"] and _launches(lane) == launches


def _commit(source, message):
    git(source, "add", ".")
    git(source, "commit", "-qm", message)
    return git(source, "rev-parse", "HEAD")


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
        assert "核实器未读取冻结候选补丁" in result["verifier"]["reason"]
    assert lane.gateway.sent == ["pending", result["state"]]


def _publish_stale(lane, monkeypatch):
    with monkeypatch.context() as scoped:
        def drift(*_):
            raise Stale("发布前漂移")
        scoped.setattr(lane, "_publish_final", drift)
        stale = lane.review_pr(1810)
    assert stale["verdict"] == "STALE" and lane.gateway.sent == ["pending"]
    return stale


@pytest.mark.parametrize("stage", ["冻结", "发布重验", "STALE 重验"])
def test_missing_patch_blob_keeps_unpublished_verdict(lane, monkeypatch, stage):
    send = lane.gateway.set_status

    def withhold_success(sha, context, state, description):
        if state == "success":
            raise RequestNotSent("暂未发布")
        return send(sha, context, state, description)

    if stage == "STALE 重验":
        saved = _publish_stale(lane, monkeypatch)
        folder = _run_folder(lane, saved)
    else:
        with monkeypatch.context() as scoped:
            scoped.setattr(lane.gateway, "set_status", withhold_success)
            with pytest.raises(RequestNotSent):
                lane.review_pr(1810)
        folder = lane.state_root / "runs" / lane.target(1810, 1).key
        saved = review._read(folder / "outcome.json")
    assert saved["state"] == "success" and "publication" not in saved
    assert saved["verdict"] == ("STALE" if stage == "STALE 重验" else "PASS")
    path = folder / "outcome.json"
    original, launches = path.read_bytes(), _launches(lane)
    target = review.ReviewTarget(**saved["target"])
    blob = _loose_patch_blob(lane.source, target.head_sha)
    backup = blob.read_bytes()
    reverify = lane._reverify_graded
    frozen_patch = review.frozen_patch
    parsed = []

    def track_full_patch(source, registered):
        parsed.append(registered)
        return frozen_patch(source, registered)

    def lose_after_freeze(*args):
        blob.unlink()
        return reverify(*args)

    with monkeypatch.context() as scoped:
        scoped.setattr(review, "frozen_patch", track_full_patch)
        if stage == "冻结":
            blob.unlink()
            assert git(lane.source, "merge-base", target.base_sha, target.head_sha) == target.merge_base_sha
            assert review.patch_identity(lane.source, target.merge_base_sha, target.head_sha) == target.patch_id
        else:
            scoped.setattr(lane, "_reverify_graded", lose_after_freeze)
        with pytest.raises(IdentityError, match="^needs_source_sync$"):
            lane.review_pr(1810)
    assert parsed == ([] if stage == "冻结" else [target])
    assert not blob.exists() and path.read_bytes() == original
    assert not list(folder.glob("outcome.*.json")) and lane.gateway.sent == ["pending"]
    blob.write_bytes(backup)
    result = lane.review_pr(1810)
    assert result["verdict"] == "PASS" and result["publication"]["state"] == "success"
    assert lane.gateway.sent == ["pending", "success"] and _launches(lane) == launches


@pytest.mark.parametrize(("judgment", "expected", "state"), [
    ("不成立", "PASS", "success"), ("成立", "BLOCK", "failure"), (None, "FAILED", "error"),
])
def test_stale_revalidates_all_receipts_and_republishes_same_decision(lane, monkeypatch, judgment, expected, state):
    _important(lane)
    if judgment is None:
        _put(lane, "fake-mode-grok-4.7", "VERIFIED:notool")
    else:
        _put(lane, "fake-verify", json.dumps(judgment))
    stale = _publish_stale(lane, monkeypatch)
    launched = _launches(lane)
    assert stale["stale_from_verdict"] == expected
    recovered = lane.review_pr(1810)
    assert recovered["verdict"] == expected and recovered["graded_round"] == stale["graded_round"]
    assert recovered["dispatched_slots"] == stale["dispatched_slots"] == sorted((*review.MODELS, _VERIFIER))
    assert recovered["publication"]["state"] == state and "recovered_from_stale" in recovered
    assert _launches(lane) == launched and lane.gateway.sent == ["pending", state]


@pytest.mark.parametrize("journal_state", [None, "reconciled_not_applied", "pending", "done"])
def test_stale_claims_sent_pass_before_revalidating_evidence(lane, monkeypatch, journal_state):
    _important(lane)
    _put(lane, "fake-verify", json.dumps("不成立"))
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    journal = review.Journal(folder / "effects")
    sent = journal_state in ("pending", "done")
    send = lane.gateway.set_status

    def drift_at_publish(sha, context, state, description):
        if state != "success":
            return send(sha, context, state, description)
        lane.gateway.pr["head"]["sha"] = "f" * 40
        if sent:
            send(sha, context, state, description)
            if journal_state == "pending":
                raise KeyboardInterrupt
        elif journal_state == "reconciled_not_applied":
            raise OutcomeUnknown("终态读回未见生效")
        else:
            raise RequestNotSent("终态尚未发出")

    with monkeypatch.context() as scoped:
        scoped.setattr(lane.gateway, "set_status", drift_at_publish)
        if journal_state == "done":
            stale = lane.review_pr(1810)
        else:
            interruption = {"pending": KeyboardInterrupt, "reconciled_not_applied": EffectPending}.get(
                journal_state, RequestNotSent)
            with pytest.raises(interruption):
                lane.review_pr(1810)
            if journal_state == "reconciled_not_applied":
                journal.reconcile_not_applied("status-success", "远端未应用")
            # 直接使用原登记目标，避免因新 head 而登记另一轮。
            scoped.setattr(lane, "target", lambda *_, **__: target)
            stale = lane.review_pr(1810)
    assert stale["verdict"] == "STALE" and stale["stale_from_verdict"] == "PASS"
    assert "publication" not in stale and review._read(folder / "outcome.json") == stale
    record = journal.load("status-success")
    assert (record["state"] if record else None) == journal_state
    (folder / _VERIFIER / "events.jsonl").unlink()
    launched = _launches(lane)
    lane.gateway.pr["head"]["sha"] = target.head_sha

    if sent:
        with monkeypatch.context() as scoped:
            scoped.setattr(lane.gateway, "hide", True)
            with pytest.raises(EffectPending):
                lane.review_pr(1810)
        assert review._read(folder / "outcome.json") == stale
    result = lane.review_pr(1810)
    assert _launches(lane) == launched
    assert review._read(folder / "outcome.json") == result
    if sent:
        assert (result["verdict"], result["state"], result["publication"]["state"]) == ("PASS", "success", "success")
        assert result["graded_round"] == stale["graded_round"] and "stale_from_verdict" not in result
        assert review._read(folder / result["recovered_from_stale"]["history"]) == stale
        assert journal.done("status-success") and lane.gateway.sent == ["pending", "success"]
    else:
        assert result["verdict"] == "STALE" and result["recovery_refused"] == "重验结果与原记录不一致"
        assert "publication" not in result and lane.gateway.sent == ["pending"]


@pytest.mark.parametrize("sent", [True, False])
def test_migration_with_missing_finder_launch_only_claims_sent_terminal(lane, monkeypatch, sent):
    _important(lane)
    _put(lane, "fake-verify", json.dumps("不成立"))
    if sent:
        def drift_after_success():
            if lane.gateway.rows[0]["state"] == "success":
                lane.gateway.pr["head"]["sha"] = "f" * 40

        with monkeypatch.context() as scoped:
            scoped.setattr(lane.gateway, "after_write", drift_after_success)
            stale = lane.review_pr(1810)
    else:
        stale = _publish_stale(lane, monkeypatch)
    assert stale["verdict"] == "STALE" and "publication" not in stale
    folder = _run_folder(lane, stale)
    assert review.Journal(folder / "effects").done("status-success") is sent
    (folder / review.MODELS[0] / "launch.json").unlink()
    assert git(lane.source, "rev-parse", "HEAD") == stale["target"]["controller_code_head"]
    git(lane.source, "commit", "--allow-empty", "-qm", "部署新 controller")
    publisher_head = git(lane.source, "rev-parse", "HEAD")
    lane.gateway.pr["head"]["sha"] = stale["target"]["head_sha"]
    launches, writes = _launches(lane), list(lane.gateway.sent)

    if sent:
        result = lane.migrate_stale(1810, 1)
        assert (result["verdict"], result["state"], result["publication"]["state"]) == ("PASS", "success", "success")
        assert result["migrated"]["review_controller"] == stale["target"]["controller_code_head"] != publisher_head
        assert result["migrated"]["publisher_controller"] == publisher_head
        assert review._read(folder / result["recovered_from_stale"]["history"]) == stale
    else:
        with pytest.raises(IdentityError, match="当前审查合同"):
            lane.migrate_stale(1810, 1)
        result = stale
    assert review._read(folder / "outcome.json") == result
    assert _launches(lane) == launches and lane.gateway.sent == writes


@pytest.mark.parametrize("recorded", [True, False])
@pytest.mark.parametrize("matching", [True, False])
def test_migrate_stale_checks_remote_terminal_before_finder_prompts(lane, recorded, matching):
    published = lane.review_pr(1810)
    assert published["publication"]["state"] == "success"
    folder = _run_folder(lane, published)
    stale = {**published, "verdict": "STALE", "stale_from_verdict": "PASS", "reason": "发布后漂移"}
    if not recorded:
        del stale["publication"]
    review._save(folder / "outcome.json", stale)
    (folder / "effects" / "status-success.json").unlink()
    (folder / review.MODELS[0] / "launch.json").unlink()
    git(lane.source, "commit", "--allow-empty", "-qm", "部署新 controller")
    launches = _launches(lane)
    if not matching:
        lane.gateway.rows[0]["description"] += " reuse=other-source"

    if matching:
        result = lane.migrate_stale(1810, 1)
        assert (result["verdict"], result["publication"]) == ("PASS", published["publication"])
        assert result["migrated"]["publisher_controller"] == git(lane.source, "rev-parse", "HEAD")
        assert review._read(folder / result["recovered_from_stale"]["history"]) == stale
        assert review._read(folder / "outcome.json") == result
    else:
        with pytest.raises(EffectPending, match="人工对账"):
            lane.migrate_stale(1810, 1)
        assert review._read(folder / "outcome.json") == stale
    assert not (folder / "effects" / "status-success.json").exists()
    assert _launches(lane) == launches and lane.gateway.sent == ["pending", "success"]

@pytest.mark.parametrize("tamper", ["command", "prompt", "missing", "graded", "extra_failure_reason"])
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
        worker = folder / _VERIFIER
        target = review.ReviewTarget(**stale["target"])
        pids, _ = review._recorded_supervisor_pids(worker, target, review._read(worker / "launch.json"))
        assert pids  # 回执缺失时，以绑定的 PID 确认监督已退出，再拒绝重验结果。
        monkeypatch.setattr(review, "_ps_rows", lambda: [])
        (worker / "receipt.json").unlink()
    elif tamper == "graded":
        stale["graded_round"]["description"] = "与实际裁决不一致"
        review._save(folder / "outcome.json", stale)
    else:
        review._save(folder / "outcome.json", {**stale, "failure_reason": None})
    recovered = lane.review_pr(1810)
    assert recovered["verdict"] == "STALE" and "recovery_refused" in recovered
    assert lane.gateway.sent == ["pending"]


@pytest.mark.parametrize("identity", ["session_id", "container_id"])
def test_stale_rejects_reused_finder_identity_even_with_matching_digests(lane, monkeypatch, identity):
    _important(lane)
    stale = _publish_stale(lane, monkeypatch)
    folder = _run_folder(lane, stale)
    worker = folder / _VERIFIER
    value = stale["reviews"][0][identity]
    receipt = worker / "receipt.json"
    review._save(receipt, {**review._read(receipt), identity: value})
    if identity == "session_id":
        (worker / "session.jsonl").write_text(json.dumps({"type": "session_meta", "payload": {"id": value}}) + "\n")
        log = worker / "events.jsonl"
        events = [json.loads(line) for line in log.read_text().splitlines()]
        events[0]["thread_id"] = value
        log.write_text("\n".join(json.dumps(event) for event in events) + "\n")
    stale["verifier"][identity] = value
    stale["worker_digests"] = lane._worker_digests(folder)
    review._save(folder / "outcome.json", stale)

    assert lane.review_pr(1810) == {**stale, "recovery_refused": "重验结果与原记录不一致"}
    assert lane.gateway.sent == ["pending"]


def test_stale_refuses_evidence_lost_after_revalidation(lane, monkeypatch):
    _important(lane)
    stale = _publish_stale(lane, monkeypatch)
    folder = _run_folder(lane, stale)
    validate = lane._validate_worker

    def lose_evidence(target, model, worker, **kwargs):
        outcome = validate(target, model, worker, **kwargs)
        if model == review.VERIFIER_MODEL:
            assert outcome.verdict == "VERIFIED"
            (worker / "events.jsonl").unlink()
        return outcome

    monkeypatch.setattr(lane, "_validate_worker", lose_evidence)
    refused = {**stale, "recovery_refused": "重验结果与原记录不一致"}
    assert lane.review_pr(1810) == review._read(folder / "outcome.json") == refused
    assert lane.gateway.sent == ["pending"] and not list(folder.glob("outcome.stale-*.json"))


def test_stale_requires_revalidated_bytes_to_match_original_digest(lane, monkeypatch):
    _important(lane)
    stale = _publish_stale(lane, monkeypatch)
    folder = _run_folder(lane, stale)
    validate = lane._validate_worker

    def temporarily_edit(target, model, worker, **kwargs):
        if model != review.VERIFIER_MODEL:
            return validate(target, model, worker, **kwargs)
        path = worker / "session.jsonl"
        original = path.read_bytes()
        path.write_bytes(original + b"\n")
        try:
            outcome = validate(target, model, worker, **kwargs)
            assert outcome.verdict == "VERIFIED"
            return outcome
        finally:
            path.write_bytes(original)

    monkeypatch.setattr(lane, "_validate_worker", temporarily_edit)
    refused = {**stale, "recovery_refused": "重验结果与原记录不一致"}
    assert lane.review_pr(1810) == review._read(folder / "outcome.json") == refused
    assert lane.gateway.sent == ["pending"] and not list(folder.glob("outcome.stale-*.json"))


@pytest.mark.parametrize("tamper", ["verifier_receipt", "verifier_prompt", "finder_summary", "failure_reason", "missing_reason"])
def test_stale_failed_refuses_different_failed_evidence(lane, monkeypatch, tamper):
    _important(lane)
    _put(lane, "fake-mode-grok-4.7", "VERIFIED:notool")
    stale = _publish_stale(lane, monkeypatch)
    folder = _run_folder(lane, stale)
    assert stale["stale_from_verdict"] == "FAILED" and "核实器未读取冻结候选补丁" in stale["verifier"]["reason"]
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
    if tamper in ("symlink", "slot_symlink"):
        with pytest.raises(EffectPending, match="派发身份冲突"):
            lane.review_pr(1810)
        assert review._read(folder / "outcome.json") == stale
    else:
        refused = {**stale, "recovery_refused": "重验结果与原记录不一致"}
        assert lane.review_pr(1810) == refused
        assert review._read(folder / "outcome.json") == refused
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
    assert receipt["status"] == "completed" and receipt["usage"]["commands"] == 1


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
        assert reads_candidate_patch(command, review._git(lane.source, *command.split()[1:]).decode(), patch)
