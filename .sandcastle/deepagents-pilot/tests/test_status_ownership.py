import time
import uuid

import pytest
from test_executor import posts
from v2env import TICKET, SimulatedCrash, V2Env, crash_at

from pilot1742 import external_review
from pilot1742.claims import ClaimStore
from pilot1742.delivery import EffectPending, Stale
from pilot1742.executor import reconcile_effect
from pilot1742.external_review import (
    POLICY,
    ReviewTarget,
    StatusPublisher,
    check_controller,
    load_target,
)


@pytest.fixture
def v2(tmp_path, monkeypatch):
    env = V2Env(tmp_path)
    monkeypatch.setattr(external_review, "SOURCE_REPO", env.source)
    return env


class ExternalGateway:
    def __init__(self, v2):
        self.inner = v2.gateway()
        self.client, self.bot, self.base = self.inner.client, self.inner.bot, v2.base

    def get_pr(self, number):
        pr = self.inner.get_pr(number)
        repo = self.client.identity.repository_id
        pr["base"].update(sha=self.base, repo={"id": repo})
        pr["head"]["repo"]["id"] = repo
        return pr

    def allow_auto_merge(self):
        return self.inner.allow_auto_merge()

    def commit_pulls(self, sha):
        return self.inner.commit_pulls(sha)

    def statuses(self, sha):
        return self.inner.statuses(sha)

    def set_status(self, sha, context, state, description):
        self.inner.set_status(sha, context, state, description)


def external(v2, attempt):
    gateway = ExternalGateway(v2)
    (number,) = [n for n, pr in v2.github.pulls.items() if pr["state"] == "open"]
    target = ReviewTarget(**load_target(gateway, number), merge_base_sha=v2.base, run_id=str(uuid.uuid4()),
                          attempt=attempt, policy_version=POLICY, controller_code_head=check_controller(),
                          registered_at_ns=time.time_ns())
    return StatusPublisher(gateway, target, v2.tmp / "external" / target.key, v2.tmp / "status-locks")


def states(v2, head):
    return [s["state"] for s in v2.github.statuses.get(head, [])]


def delivered(v2):
    return sum("deepagents:deliver" in c["body"] for c in v2.github.issues[TICKET]["comments"])


def interrupted(v2, point):
    unit = v2.register()
    run = v2.run(unit, crash=crash_at(point))
    head = v2.to_pass(run)
    with pytest.raises(SimulatedCrash):
        run.publish_candidate()
    run.release()
    return unit, head


def test_external_failure_before_first_executor_status_is_not_overwritten(v2):
    unit, head = interrupted(v2, "after_pr_before_receipt")
    review = external(v2, 1)
    assert review.target.head_sha == head
    review.publish("pending")
    review.publish("failure")
    result = v2.run(unit).publish_candidate()
    assert states(v2, head) == ["failure", "pending"]
    assert result.get("decision") == "stale" and delivered(v2) == 0


def test_executor_resuming_during_external_pending_does_not_publish(v2):
    unit, head = interrupted(v2, "after_pr_before_receipt")
    review = external(v2, 1)
    review.publish("pending")
    result = v2.run(unit).publish_candidate()
    assert states(v2, head) == ["pending"]
    assert result.get("decision") == "stale" and delivered(v2) == 0
    assert review.publish("failure")["state"] == "failure"
    assert states(v2, head) == ["failure", "pending"]


def test_older_executor_success_cannot_recover_over_external_failure(v2):
    unit, head = interrupted(v2, "after_status_before_receipt")
    assert states(v2, head) == ["success"]
    review = external(v2, 1)
    review.publish("pending")
    review.publish("failure")
    result = v2.run(unit).publish_candidate()
    assert (result.get("decision"), delivered(v2)) == ("stale", 0)
    assert states(v2, head) == ["failure", "pending", "success"]


def test_delivered_executor_replay_reports_external_failure_instead_of_ok(v2):
    unit = v2.register()
    run = v2.run(unit)
    head = v2.to_pass(run)
    assert run.publish_candidate()["ok"]
    review = external(v2, 1)
    review.publish("pending")
    review.publish("failure")
    sent = posts(v2, rf".*/statuses/{head}")
    result = run.publish_candidate()
    assert (result.get("decision"), result.get("phase")) == ("stale", None)
    assert run.status()["phase"] == "stale"
    assert posts(v2, rf".*/statuses/{head}") == sent and states(v2, head)[0] == "failure"


def test_reverse_order_old_external_run_cannot_overwrite_executor_and_new_run_takes_over(v2):
    unit, head = interrupted(v2, "after_pr_before_receipt")
    older = external(v2, 1)
    run = v2.run(unit)
    assert run.publish_candidate()["ok"]
    assert states(v2, head) == ["success"]
    with pytest.raises(Stale):
        older.publish("pending")
    with pytest.raises(Stale):
        older.publish("failure")
    assert states(v2, head) == ["success"]
    newer = external(v2, 2)
    newer.publish("pending")
    newer.publish("failure")
    assert states(v2, head) == ["failure", "pending", "success"]
    assert run.publish_candidate()["decision"] == "stale"
    assert states(v2, head) == ["failure", "pending", "success"]


def test_lost_executor_response_cannot_resend_after_new_external_run_takes_over(v2):
    unit = v2.register()
    run = v2.run(unit)
    head = v2.to_pass(run)
    v2.github.fault("POST", rf".*/statuses/{head}", "status_500")
    with pytest.raises(EffectPending):
        run.publish_candidate()
    run.release()
    review = external(v2, 1)
    review.publish("pending")
    reconcile_effect(v2.home, ClaimStore(v2.claims_root), unit.run_id, f"status-{head}", "已核远端无此状态")
    result = v2.run(unit).publish_candidate()
    assert states(v2, head) == ["pending"] and posts(v2, rf".*/statuses/{head}") == 2
    assert result.get("decision") == "stale"


def test_newer_external_success_keeps_delivered_executor_replay_quiet(v2):
    unit = v2.register()
    run = v2.run(unit)
    head = v2.to_pass(run)
    assert run.publish_candidate()["ok"]
    review = external(v2, 1)
    review.publish("pending")
    review.publish("success")
    sent = posts(v2, rf".*/statuses/{head}")
    assert run.publish_candidate()["ok"]
    assert posts(v2, rf".*/statuses/{head}") == sent and states(v2, head) == ["success", "pending", "success"]


def test_delivered_executor_replay_succeeds_when_v3_success_supersedes_legacy_review_error(v2):
    """切换前审查专用 App 在旧上下文 deepagents/review 留下 error，随后新 v3 正式审查在
    deepagents/review/v3 发布 success；执行器重放已完成交付时必须返回 ok，不得误判为 stale。"""
    unit = v2.register()
    run = v2.run(unit)
    head = v2.to_pass(run)
    assert run.publish_candidate()["ok"]
    # 模拟切换前审查专用 App（newchanlun-review-gate[bot]）在旧上下文 deepagents/review 写入 error。
    v2.github.statuses.setdefault(head, []).insert(0, {
        "id": 999001,
        "context": "deepagents/review",
        "state": "error",
        "description": "run=legacy-v2 b=old h=old error",
        "creator": {"login": "newchanlun-review-gate[bot]"},
    })
    # 新 v3 正式审查接管 head 并发布 deepagents/review/v3 = success。
    review = external(v2, 1)
    review.publish("pending")
    review.publish("success")
    sent_after = posts(v2, rf".*/statuses/{head}")
    replay = run.publish_candidate()
    assert replay["ok"] is True
    assert posts(v2, rf".*/statuses/{head}") == sent_after


def test_delivered_executor_replay_still_stale_when_legacy_review_error_has_no_v3_success(v2):
    """若尚无 v3 正式 success 取代旧上下文 deepagents/review 的 error，执行器重放仍须报告 stale。"""
    unit = v2.register()
    run = v2.run(unit)
    head = v2.to_pass(run)
    assert run.publish_candidate()["ok"]
    v2.github.statuses.setdefault(head, []).insert(0, {
        "id": 999002,
        "context": "deepagents/review",
        "state": "error",
        "description": "run=legacy-v2 b=old h=old error",
        "creator": {"login": "newchanlun-review-gate[bot]"},
    })
    sent = posts(v2, rf".*/statuses/{head}")
    assert run.publish_candidate().get("decision") == "stale"
    assert posts(v2, rf".*/statuses/{head}") == sent


def test_formal_v3_spoofed_success_cannot_hide_review_app_failure(v2):
    """接管本 head 锁的正式审查发布者发布 deepagents/review/v3=failure 后，
    任意其他身份写入同名 success 必须被忽略，重放仍报 stale。"""
    unit = v2.register()
    run = v2.run(unit)
    head = v2.to_pass(run)
    assert run.publish_candidate()["ok"]
    review = external(v2, 1)
    review.publish("pending")
    review.publish("failure")
    v2.github.statuses[head].insert(0, {
        "id": 999102,
        "context": "deepagents/review/v3",
        "state": "success",
        "description": "spoofed success",
        "creator": {"login": "other-actor", "type": "User"},
    })
    assert run.publish_candidate().get("decision") == "stale"


def test_formal_v3_spoofed_failure_ignored_and_broken_identity_config_does_not_affect_executor(v2, tmp_path, monkeypatch):
    """1. 损坏的 IDENTITY_CONFIG 不影响执行器交付（EXTERNAL-REVIEW.md：执行器不读该文件）。
    2. 正式审查发布者已在 deepagents/review/v3 发布 success 时，其他身份伪造的同名 failure 被忽略，
       且旧上下文 deepagents/review 的历史 error 不把已完成交付误判为 stale。"""
    broken = tmp_path / "broken-app-identity.json"
    broken.write_text("{not-json", encoding="utf-8")
    monkeypatch.setattr(external_review, "IDENTITY_CONFIG", broken)

    unit = v2.register()
    run = v2.run(unit)
    head = v2.to_pass(run)
    assert run.publish_candidate()["ok"]
    v2.github.statuses.setdefault(head, []).insert(0, {
        "id": 999201,
        "context": "deepagents/review",
        "state": "error",
        "description": "run=legacy-v2 b=old h=old error",
        "creator": {"login": "newchanlun-review-gate[bot]", "type": "Bot"},
    })
    review = external(v2, 1)
    review.publish("pending")
    review.publish("success")
    v2.github.statuses[head].insert(0, {
        "id": 999203,
        "context": "deepagents/review/v3",
        "state": "failure",
        "description": "spoofed failure",
        "creator": {"login": "other-bot[bot]", "type": "Bot"},
    })
    sent = posts(v2, rf".*/statuses/{head}")
    assert run.publish_candidate()["ok"] is True
    assert posts(v2, rf".*/statuses/{head}") == sent


def test_formal_v3_spoofed_success_without_review_owner_cannot_override_legacy_error(v2):
    """没有正式审查接管 head 锁时，其他身份伪造的 deepagents/review/v3=success 无法覆盖旧上下文 error，
    重放仍须报告 stale。"""
    unit = v2.register()
    run = v2.run(unit)
    head = v2.to_pass(run)
    assert run.publish_candidate()["ok"]
    v2.github.statuses.setdefault(head, []).insert(0, {
        "id": 999301,
        "context": "deepagents/review",
        "state": "error",
        "description": "run=legacy-v2 b=old h=old error",
        "creator": {"login": "newchanlun-review-gate[bot]", "type": "Bot"},
    })
    v2.github.statuses[head].insert(0, {
        "id": 999302,
        "context": "deepagents/review/v3",
        "state": "success",
        "description": "spoofed success",
        "creator": {"login": "other-bot[bot]", "type": "Bot"},
    })
    assert run.publish_candidate().get("decision") == "stale"


def test_new_v3_owner_without_own_status_does_not_reuse_previous_v3_run_success(v2):
    """A1 发布 v3 success 后，新 attempt A2 接管 head 锁但在写入 pending 前失败：
    远端最新 v3 状态仍是同一 bot 的 A1 success。执行器重放必须核对 owner run_id，
    不得把 A1 的 success 误认为 A2 的结果而返回 ok。"""
    unit = v2.register()
    run = v2.run(unit)
    head = v2.to_pass(run)
    assert run.publish_candidate()["ok"]
    a1 = external(v2, 1)
    a1.publish("pending")
    a1.publish("success")
    # 模拟 A2 接管了 head 锁并持久化 owner（含 bot），但其 pending 尚未写到远端。
    a2 = external(v2, 2)
    with external_review.head_status(v2.tmp / "status-locks", a2.target.repository_id, head) as ownership:
        ownership.take(a2.target.run_id, {"head_sha": head, "registered_at_ns": a2.target.registered_at_ns},
                       bot=a2.gateway.bot)
    sent = posts(v2, rf".*/statuses/{head}")
    assert run.publish_candidate().get("decision") == "stale"
    assert posts(v2, rf".*/statuses/{head}") == sent
