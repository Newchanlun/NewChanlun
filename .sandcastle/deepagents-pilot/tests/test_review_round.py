"""#1928：用临时 Git 仓、独立替身进程与假状态 API 验证新裁决链。"""
import json
from dataclasses import replace
from pathlib import Path
from types import SimpleNamespace

import pytest
from conftest import git
from test_external_review import lane as lane
from test_external_review import vm_trims as vm_trims

from pilot1742 import external_review as review
from pilot1742.delivery import EffectPending, Stale
from pilot1742.patch_read import reads_candidate_patch
from pilot1742.review_policy import CONVERGENCE_CAP_MESSAGE, PolicyProtocolError
from pilot1742.review_round import load_prior_rounds, status_description

PR = 1810


def _fixture(lane, name, value):
    runs = lane.state_root / "runs"
    runs.mkdir(parents=True, exist_ok=True)
    (runs / name).write_text(value if isinstance(value, str) else json.dumps(value))


def _launches(lane):
    path = lane.state_root / "runs" / "launches"
    return path.read_text().splitlines() if path.exists() else []


def _folder(lane, target):
    return lane.state_root / "runs" / review.ReviewTarget(**target).key


def _finding(severity):
    return json.dumps({"severity": severity, "location": "app.py:1", "category": "bug",
                       "scenario": "存量配置问题" if severity == "原本就有" else "配置没有刷新"}, ensure_ascii=False)


def _advance(lane, *, empty=False, edit=None):
    controller = git(lane.source, "rev-parse", "HEAD")
    git(lane.source, "checkout", "-q", "--detach", lane.gateway.pr["head"]["sha"])
    if edit is not None:
        edit(lane.source)
        git(lane.source, "add", "--all")
    elif not empty:
        path = lane.source / "changed-1"
        path.write_text(path.read_text() + "\n增量改动：刷新默认配置\n")
    git(lane.source, "commit", "--allow-empty", "-qam", "next round")
    head = git(lane.source, "rev-parse", "HEAD")
    git(lane.source, "checkout", "-q", "--detach", controller)
    lane.gateway.pr["head"]["sha"] = head
    return head


def _patch_read(worker):
    return next(e["item"] for line in (worker / "events.jsonl").read_text().splitlines()
                if (e := json.loads(line)).get("item", {}).get("type") == "command_execution")


def test_only_non_blocking_findings_pass_without_verifier_and_keep_ids_on_reuse(lane):
    for model, severity in zip(review.MODELS, ("细节", "原本就有"), strict=True):
        _fixture(lane, f"fake-findings-{model}", [_finding(severity)])
    outcome = lane.review_pr(PR)
    assert (outcome["verdict"], outcome["state"], outcome["verifier"]) == ("PASS", "success", None)
    assert sorted(_launches(lane)) == sorted(review.MODELS)
    policy = outcome["policy_round"]
    assert [f["severity"] for f in policy["non_blocking"]] == ["细节", "原本就有"]
    assert set(policy["known_ids"].values()) == {"F1", "F2"}
    _advance(lane, empty=True)
    reused = lane.review_pr(PR)
    assert reused["reused_from"]["run_id"] == outcome["run_id"]
    assert reused["policy_round"]["known_ids"] == policy["known_ids"]
    assert reused["policy_round"]["streak_round"] == 1
    assert sorted(_launches(lane)) == sorted(review.MODELS)


@pytest.mark.parametrize(("judgment", "verdict", "state"), [
    ("不成立", "PASS", "success"), ("成立", "BLOCK", "failure"),
])
def test_independent_verifier_decides_the_block(lane, judgment, verdict, state):
    _fixture(lane, "fake-mode", "BLOCK")
    _fixture(lane, "fake-verify", {"F1": judgment})
    result = lane.review_pr(PR)
    assert (result["verdict"], result["state"]) == (verdict, state)
    assert lane.gateway.sent == ["pending", state]
    assert _launches(lane)[-1] == review.VERIFIER_MODEL
    assert result["policy_round"]["verified"]["F1"]["status"] == judgment
    folder = _folder(lane, result["target"])
    slots = (*review.MODELS, review._verifier_slot())
    receipts = [review._read(folder / slot / "receipt.json") for slot in slots]
    for field in ("checkout", "launch_id", "container_id", "session_id"):
        assert len({receipt[field] for receipt in receipts}) == 3
    assert all(Path(r["checkout"]).name == slot and not Path(r["checkout"]).exists()
               for r, slot in zip(receipts, slots, strict=True))


@pytest.mark.parametrize(("mode", "judgments"), [
    ("VERIFIED:notool", None), ("VERIFIED", ["旧纯文本"]), ("VERIFIED", []),
    ("VERIFIED:duplicate-session", None), ("PASS", None), ("FAILED", None),
    ("VERIFIED", {"F1": "不确定"}), ("VERIFIED", ["\ud800"]),
])
def test_bad_verifier_evidence_never_publishes_success(lane, mode, judgments):
    _fixture(lane, "fake-mode", "BLOCK")
    _fixture(lane, f"fake-mode-{review.VERIFIER_MODEL}", mode)
    if judgments is not None:
        _fixture(lane, "fake-verify", judgments)
    result = lane.review_pr(PR)
    assert (result["verdict"], result["state"]) == ("FAILED", "error")
    assert result["verifier"]["model"] == review.VERIFIER_MODEL
    assert "policy_round" not in result and lane.gateway.sent == ["pending", "error"]


def test_verifier_cannot_dismiss_early_commit_finding_after_reading_only_last_commit(lane, monkeypatch):
    _fixture(lane, "fake-mode", "BLOCK")
    finding = {**json.loads(_finding("重要")), "location": "changed-0:1"}
    _fixture(lane, "fake-findings", [json.dumps(finding)])
    _fixture(lane, "fake-verify", {"F1": "不成立"})
    real = lane._validate_worker

    def only_last_commit(target, model, worker, **kwargs):
        if kwargs.get("role") == "verifier":
            events = worker / "events.jsonl"
            rows = [json.loads(line) for line in events.read_text().splitlines()]
            command = f"git show {target.head_sha}"
            output = git(lane.source, "show", target.head_sha)
            assert "changed-1" in output and "changed-0" not in output
            assert reads_candidate_patch(command, output, review.frozen_patch(lane.source, target))
            for row in rows:
                if row.get("item", {}).get("type") == "command_execution":
                    row["item"].update(command=command, aggregated_output=output)
            events.write_text("\n".join(json.dumps(row) for row in rows) + "\n")
        return real(target, model, worker, **kwargs)

    monkeypatch.setattr(lane, "_validate_worker", only_last_commit)
    result = lane.review_pr(PR)
    assert (result["verdict"], result["state"], result["verifier"]["verdict"]) == ("FAILED", "error", "FAILED")
    assert "完整 merge-base..head 范围" in result["verifier"]["reason"]
    assert lane.gateway.sent == ["pending", "error"]


@pytest.mark.parametrize(("mode", "findings"), [
    ("BLOCK", ["旧纯文本"]), ("PASS", [_finding("重要")]), ("BLOCK", [_finding("细节")]),
])
def test_finder_protocol_violation_never_dispatches_verifier(lane, mode, findings):
    _fixture(lane, "fake-mode", mode)
    _fixture(lane, "fake-findings", findings)
    result = lane.review_pr(PR)
    assert (result["verdict"], result["state"], result["verifier"]) == ("FAILED", "error", None)
    assert "policy_round" not in result and sorted(_launches(lane)) == sorted(review.MODELS)
    assert lane.gateway.sent == ["pending", "error"]


def test_verifier_must_be_from_a_third_model_family(lane, monkeypatch):
    _fixture(lane, "fake-mode", "BLOCK")
    monkeypatch.setattr(review, "VERIFIER_MODEL", review.MODELS[1])
    result = lane.review_pr(PR)
    assert (result["verdict"], result["state"]) == ("FAILED", "error")
    assert "独立模型家族" in result["reason"]
    assert sorted(_launches(lane)) == sorted(review.MODELS)


@pytest.mark.parametrize("empty", [False, True])
def test_next_round_rechecks_prior_block_with_incremental_or_nonempty_full_diff(lane, empty):
    _fixture(lane, "fake-mode", "BLOCK")
    first = lane.review_pr(PR)
    assert first["verdict"] == "BLOCK"
    head1 = first["target"]["head_sha"]
    head2 = _advance(lane, empty=empty)
    _fixture(lane, "fake-mode", "PASS")  # 两位发现者本轮没有新发现
    _fixture(lane, "fake-verify", {"F1": "不成立"})

    second = lane.review_pr(PR)
    assert second["verdict"] == "PASS"
    target = review.ReviewTarget(**second["target"])
    folder = _folder(lane, second["target"])
    plan = review.deserialize_plan(review._read(folder / "plan.json"))
    assert plan.round_number == 2 and plan.incremental_from == (None if empty else head1)
    assert [f.id for f in plan.open_important] == ["F1"]
    assert second["policy_round"]["verified"]["F1"]["status"] == "不成立"
    assert second["policy_round"]["known_ids"] == first["policy_round"]["known_ids"]
    assert all(not r["findings"] for r in second["reviews"])
    verifier_worker = folder / review._verifier_slot()
    finder_worker = folder / review.MODELS[0]
    for worker, start in ((finder_worker, plan.incremental_from or target.merge_base_sha),
                          (verifier_worker, target.merge_base_sha)):
        read = _patch_read(worker)
        assert f"git diff --no-ext-diff --no-textconv {start} {head2}" in read["command"]
        patch = review.frozen_patch_range(lane.source, start, head2, target.base_sha)
        assert reads_candidate_patch(read["command"], read["aggregated_output"], patch)
    if not empty:
        # 核实器不能以发现者的增量读取代替全量读取。
        finder_read = _patch_read(finder_worker)
        events = verifier_worker / "events.jsonl"
        rows = [json.loads(line) for line in events.read_text().splitlines()]
        for row in rows:
            if row.get("item", {}).get("type") == "command_execution":
                row["item"] = finder_read
        events.write_text("\n".join(json.dumps(row) for row in rows) + "\n")
        launch = review._read(verifier_worker / "launch.json")
        receipt = review._read(verifier_worker / "receipt.json")
        invalid = review.validate_review(target, launch, receipt, verifier_worker, lane.source,
                                         role="verifier", incremental_from=head1)
        assert invalid.verdict == "FAILED" and "未读取冻结候选补丁" in invalid.reason

    _advance(lane)
    following = lane.review_pr(PR)
    assert following["policy_round"]["streak_round"] == 1 and following["verifier"] is None


def test_fourth_unresolved_round_publishes_cap_and_reconciles_same_description(lane):
    _fixture(lane, "fake-mode", "BLOCK")
    for n in range(1, 5):
        if n > 1:
            _advance(lane)
        result = lane.review_pr(PR)
        assert result["policy_round"]["streak_round"] == n
        assert result["verdict"] == ("BLOCK_CONVERGENCE_CAP" if n == 4 else "BLOCK")
        assert result["state"] == "failure"
    description = result["publication"]["description"]
    assert description.endswith(CONVERGENCE_CAP_MESSAGE) and len(description) <= 140
    assert lane.review_pr(PR)["publication"]["description"] == description
    assert len(_launches(lane)) == 12 and lane.gateway.sent == ["pending", "failure"] * 4
    assert len(status_description("r" * 130, "b" * 40, "c" * 40, "failure", result["verdict"])) == 140


@pytest.mark.parametrize("damage", ["missing", "invalid-id", "mismatch", "unreadable"])
def test_same_contract_published_history_damage_refuses_new_plan(lane, damage):
    _fixture(lane, "fake-mode", "BLOCK")
    first = lane.review_pr(PR)
    folder = _folder(lane, first["target"])
    saved = review._read(folder / "outcome.json")
    if damage == "missing":
        del saved["policy_round"]
    elif damage == "invalid-id":
        saved["policy_round"]["confirmed_important"][0]["id"] = "garbage"
    elif damage == "mismatch":
        saved["policy_round"]["verdict"] = "PASS"
    if damage == "unreadable":
        (folder / "outcome.json").write_text("{")
    else:
        review._save(folder / "outcome.json", saved)
        with pytest.raises(PolicyProtocolError):
            load_prior_rounds(lane.status(PR), repository_id=review.REPOSITORY_ID, policy_version=review.POLICY,
                              review_contract=review.REVIEW_CONTRACT, current_run_id="new")
    _advance(lane)
    with pytest.raises(PolicyProtocolError, match="同合同历史"):
        lane.review_pr(PR)
    assert lane.gateway.sent == ["pending", "failure"] and len(_launches(lane)) == 3


@pytest.mark.parametrize("history", ["journal-only", "published-stale"])
def test_published_block_is_not_skipped_when_planning_next_round(lane, history):
    earlier = lane.review_pr(PR)
    _advance(lane)
    _fixture(lane, "fake-mode", "BLOCK")
    blocked = lane.review_pr(PR)
    assert blocked["verdict"] == "BLOCK"
    folder = _folder(lane, blocked["target"])
    assert review.Journal(folder / "effects").load("status-failure")["state"] == "done"
    if history == "journal-only":
        del blocked["publication"]  # 状态已确认，但 outcome 尚未回写。
    else:
        blocked.update(verdict="STALE", stale_from_verdict="BLOCK")
    review._save(folder / "outcome.json", blocked)

    _advance(lane)
    _fixture(lane, "fake-mode", "PASS")
    next_round = lane.review_pr(PR)
    assert next_round["verdict"] == "BLOCK"  # 发现者没报新发现，旧 F1 仍须核实。
    policy = next_round["policy_round"]
    assert policy["incremental_from"] == blocked["target"]["head_sha"] != earlier["target"]["head_sha"]
    assert policy["streak_round"] == 2 and set(policy["verified"]) == {"F1"}


@pytest.mark.parametrize(("damage", "reason"), [
    ("pending", "历史轮次存在待对账终态发布，停止建新轮"),
    ("both-done", "同时发布了 success 与 failure"),
    ("missing-outcome", "已发布终态但缺少 outcome"),
    ("bad-journal", "无法读取历史轮次终态发布日志"),
    ("wrong-publication", "发布状态与裁决不一致"),
    ("missing-stale-verdict", "已发布终态但缺少有效裁决"),
])
def test_unresolved_or_inconsistent_terminal_history_refuses_before_registration(lane, damage, reason):
    _fixture(lane, "fake-mode", "BLOCK")
    old = lane.review_pr(PR)
    folder = _folder(lane, old["target"])
    failure = folder / "effects" / "status-failure.json"
    outcome = folder / "outcome.json"
    if damage == "pending":
        review._save(failure, {**review._read(failure), "state": "pending"})
        del old["publication"]
        review._save(outcome, old)
    elif damage == "both-done":
        review._save(failure.with_name("status-success.json"), {"state": "done"})
    elif damage == "missing-outcome":
        outcome.unlink()
    elif damage == "bad-journal":
        failure.write_text("{")
    elif damage == "wrong-publication":
        review._save(outcome, {**old, "publication": {"state": "success"}})
    else:
        review._save(outcome, {**old, "verdict": "STALE"})

    _advance(lane)
    with pytest.raises(PolicyProtocolError, match=reason):
        lane.review_pr(PR)
    assert lane.gateway.sent == ["pending", "failure"]
    assert list((lane.state_root / "runs").glob("*/target.json")) == [folder / "target.json"]


def test_reverting_to_previously_passed_patch_does_not_drop_latest_block(lane):
    first = lane.review_pr(PR)
    _advance(lane)
    _fixture(lane, "fake-mode", "BLOCK")
    second = lane.review_pr(PR)
    assert second["verdict"] == "BLOCK"

    lane.gateway.pr["head"]["sha"] = first["target"]["head_sha"]
    _advance(lane, empty=True)  # 新 head 的补丁内容回到了 A。
    _fixture(lane, "fake-mode", "PASS")
    target = lane.target(PR, 1)
    assert target.patch_id == first["target"]["patch_id"] and not target.reuse_planned
    assert lane.reuse_source(target) is None
    result = lane.review_pr(PR)
    assert result["verdict"] == "BLOCK" and "reused_from" not in result
    assert result["policy_round"]["verified"]["F1"]["status"] == "成立"
    assert result["policy_round"]["incremental_from"] is None


def test_reuse_keeps_discovery_ids_assigned_after_source_pass(lane):
    _fixture(lane, "fake-findings", [_finding("细节")])
    first = lane.review_pr(PR)
    _advance(lane)
    _fixture(lane, "fake-findings", [_finding("原本就有")])
    second = lane.review_pr(PR)
    assert set(first["policy_round"]["known_ids"].values()) == {"F1"}
    assert set(second["policy_round"]["known_ids"].values()) == {"F1", "F2"}
    launched = _launches(lane)

    lane.gateway.pr["head"]["sha"] = first["target"]["head_sha"]
    _advance(lane, empty=True)
    reused = lane.review_pr(PR)
    assert reused["reused_from"]["run_id"] == first["run_id"] and _launches(lane) == launched
    assert reused["policy_round"]["known_ids"] == second["policy_round"]["known_ids"]


def test_incremental_admission_counts_deleted_blob_before_registration(lane, monkeypatch):
    head1 = _advance(lane, edit=lambda root: (root / "large.txt").write_bytes(b"x" * (1024 * 1024)))
    first = lane.review_pr(PR)
    _advance(lane, edit=lambda root: (root / "large.txt").unlink())
    target = lane._frozen(review.load_target(lane.gateway, PR), 1)
    _, full = review.snapshot_plan(lane.source, target)
    _, incremental = review.snapshot_plan(lane.source, target, extra_commits=(head1,))
    available = (full + incremental) * len(review.MODELS) // 2
    assert full * len(review.MODELS) < available < incremental * len(review.MODELS)
    monkeypatch.setattr(review.shutil, "disk_usage", lambda _: SimpleNamespace(free=available))

    with pytest.raises(review.IdentityError, match=f"空间不足.*共需 {incremental * len(review.MODELS)} bytes"):
        lane.review_pr(PR)
    assert not (_folder(lane, review.asdict(target)) / "target.json").exists()
    assert lane.gateway.sent == ["pending", "success"] and first["verdict"] == "PASS"
    assert sorted(_launches(lane)) == sorted(review.MODELS)


def test_interrupted_verifier_is_adopted_even_before_its_receipt_arrives(lane, monkeypatch):
    _fixture(lane, "fake-mode", "BLOCK")
    real = lane.run_verifier
    target = lane.target(PR, 1)
    worker = lane.state_root / "runs" / target.key / review._verifier_slot()
    receipt, parked = worker / "receipt.json", worker / "receipt-delayed.json"

    def interrupted(*args):
        real(*args)
        receipt.rename(parked)
        raise KeyboardInterrupt

    monkeypatch.setattr(lane, "run_verifier", interrupted)
    with pytest.raises(KeyboardInterrupt):
        lane.review_pr(PR)
    assert (worker / "launch.json").exists() and not receipt.exists()
    assert not (worker.parent / "outcome.json").exists()
    plan = review._read(worker.parent / "plan.json")
    launches = _launches(lane)
    monkeypatch.setattr(lane, "run_verifier", real)
    monkeypatch.setenv(review.DAILY_INPUT_CAP_ENV, "1")  # 不能挡已派发核实器收养
    supervisor_alive = review.supervisor_alive

    def deliver(folder, rows):
        if folder == worker and parked.exists():
            parked.replace(receipt)
        return supervisor_alive(folder, rows)

    monkeypatch.setattr(review, "supervisor_alive", deliver)
    result = lane.review_pr(PR)
    assert result["verdict"] == "BLOCK" and _launches(lane) == launches
    assert review._read(worker.parent / "plan.json") == plan


@pytest.mark.parametrize("damage", [None, "receipt", "plan", "decision", "state"])
def test_stale_recovery_recomputes_verified_incremental_round(lane, monkeypatch, damage):
    _fixture(lane, "fake-mode", "BLOCK")
    assert lane.review_pr(PR)["verdict"] == "BLOCK"
    _advance(lane)
    _fixture(lane, "fake-mode", "PASS")
    _fixture(lane, "fake-verify", {"F1": "不成立"})
    publish = lane._publish_final

    def stale(*args):
        raise Stale("测试：发布前冻结身份失效")

    monkeypatch.setattr(lane, "_publish_final", stale)
    first = lane.review_pr(PR)
    assert first["verdict"] == "STALE" and first["stale_from_verdict"] == "PASS"
    folder = _folder(lane, first["target"])
    assert review._read(folder / "plan.json")["incremental_from"]
    if damage == "receipt":
        worker = folder / review._verifier_slot()
        receipt = review._read(worker / "receipt.json")
        review._save(worker / "receipt.json", {**receipt, "exit_code": 1})
    elif damage == "plan":
        plan = review._read(folder / "plan.json")
        review._save(folder / "plan.json", {**plan, "round_number": plan["round_number"] + 1})
    elif damage == "decision":
        saved = review._read(folder / "outcome.json")
        saved["policy_round"]["verified"]["F1"]["evidence"] = "篡改后的证据"
        review._save(folder / "outcome.json", saved)
    elif damage == "state":
        review._save(folder / "outcome.json", {**first, "state": "failure"})
    launches = _launches(lane)
    monkeypatch.setattr(lane, "_publish_final", publish)
    recovered = lane.review_pr(PR)
    if damage:
        assert recovered["verdict"] == "STALE" and "recovery_refused" in recovered
        assert lane.gateway.sent[-1] == "pending"
    else:
        assert (recovered["verdict"], recovered["state"]) == ("PASS", "success")
        assert recovered["policy_round"] == first["policy_round"] and lane.gateway.sent[-1] == "success"
    assert _launches(lane) == launches


@pytest.mark.parametrize(("cause", "change"), [
    ("finder-failed", None), ("finder-protocol", None), ("verifier-failed", None),
    ("verifier-duplicate-session", None), ("verifier-protocol", None),
    ("verifier-failed", "launch.json"), ("verifier-failed", "receipt.json"),
    ("verifier-protocol", "now-pass"),
])
def test_verified_failed_round_can_recover_error_without_redispatch(lane, monkeypatch, cause, change):
    if cause == "finder-failed":
        _fixture(lane, "fake-mode", "FAILED")
    elif cause == "finder-protocol":
        _fixture(lane, "fake-findings", ["旧纯文本"])
    else:
        _fixture(lane, "fake-mode", "BLOCK")
        if cause == "verifier-protocol":
            _fixture(lane, "fake-verify", [])
        else:
            _fixture(lane, f"fake-mode-{review.VERIFIER_MODEL}",
                     "FAILED" if cause == "verifier-failed" else "VERIFIED:duplicate-session")

    head = lane.gateway.pr["head"]
    original_sha = head["sha"]
    publish = review.StatusPublisher.publish

    def drift_before_error(self, state, *args, **kwargs):
        if state == "error":
            head["sha"] = "a" * 40
        return publish(self, state, *args, **kwargs)

    monkeypatch.setattr(review.StatusPublisher, "publish", drift_before_error)
    stale = lane.review_pr(PR)
    assert (stale["verdict"], stale["stale_from_verdict"], stale["state"]) == ("STALE", "FAILED", "error")
    assert "policy_round" not in stale and lane.gateway.sent == ["pending"]
    assert "PR base、head 或目标已漂移" in stale["reason"]

    folder = _folder(lane, stale["target"])
    worker = folder / review._verifier_slot()
    if change == "now-pass":
        receipt = review._read(worker / "receipt.json")
        receipt["result"]["findings"] = [json.dumps({"finding_id": "F1", "status": "不成立", "evidence": "app.py:1"})]
        review._save(worker / "receipt.json", receipt)
        events = worker / "events.jsonl"
        rows = [json.loads(line) for line in events.read_text().splitlines()]
        for row in rows:
            if row.get("item", {}).get("type") == "agent_message":
                row["item"]["text"] = json.dumps(receipt["result"])
        events.write_text("\n".join(json.dumps(row) for row in rows) + "\n")
    elif change:
        (worker / change).unlink()
    launches = _launches(lane)
    monkeypatch.setattr(review.StatusPublisher, "publish", publish)
    head["sha"] = original_sha
    result = lane.review_pr(PR)
    assert _launches(lane) == launches
    if change:
        assert result["verdict"] == "STALE" and "recovery_refused" in result
        assert lane.gateway.sent == ["pending"]
    else:
        assert (result["verdict"], result["state"]) == ("FAILED", "error")
        assert "policy_round" not in result
        assert review._read(folder / "outcome.json")["verifier"] == stale["verifier"]
        assert result["publication"]["state"] == "error" and lane.gateway.sent == ["pending", "error"]


def test_verifier_has_its_own_quota_gate_and_usage_is_counted(lane, monkeypatch):
    _fixture(lane, "fake-mode", "BLOCK")
    monkeypatch.setenv(review.DAILY_INPUT_CAP_ENV, "200")
    with pytest.raises(EffectPending, match="quota-paused"):
        lane.review_pr(PR)
    assert sorted(_launches(lane)) == sorted(review.MODELS) and lane.gateway.sent == ["pending"]
    assert lane.recent_input_tokens() == 200
    monkeypatch.delenv(review.DAILY_INPUT_CAP_ENV)
    assert lane.review_pr(PR)["verdict"] == "BLOCK"
    assert _launches(lane)[-1] == review.VERIFIER_MODEL and lane.recent_input_tokens() == 300


def test_legacy_stale_without_policy_round_preserves_two_reviewer_reverification(lane):
    first = lane.review_pr(PR)
    target = review.ReviewTarget(**first["target"])
    legacy = replace(target, policy_version="external-pr-v1-kimi", review_contract="")
    folder = _folder(lane, first["target"])
    (folder / "plan.json").unlink()
    (folder / "effects" / "status-success.json").unlink()
    lane.gateway.rows = [r for r in lane.gateway.rows if r["state"] != "success"]
    saved = {"verdict": "STALE", "state": "success", "reason": "旧记录", "reviews": first["reviews"]}
    publisher = review.StatusPublisher(lane.gateway, legacy, folder, lane.state_root / "status-locks")
    result = lane.recover_stale(legacy, folder, publisher, saved)
    assert result["verdict"] == "PASS" and "policy_round" not in result
    assert sorted(_launches(lane)) == sorted(review.MODELS)
