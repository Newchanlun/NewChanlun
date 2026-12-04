import copy
import json
import os
from datetime import datetime, timezone

import pytest
import test_external_review as _external_review
from conftest import git

from pilot1742 import review_sweep as module
from pilot1742.external_review import MODELS, ReviewTarget
from pilot1742.review_sweep import (
    REVIEW_CONTEXT,
    ServeRound,
    SourceUnreadable,
    Sweep,
    human_gated,
    reviewing,
)

lane = _external_review.lane  # 复用真实审查 lane 与 PR 替身


class FakeGitHub:
    """GitHub 端口替身：PR、检查、文件与写操作记录。"""
    def __init__(self, lane, *, required=(REVIEW_CONTEXT, "ci-ok", "DevSkim"),
                 review_app=5664795, ci_app=15368, devskim_app=15368):
        self.lane = lane
        self.required = {
            name: {
                REVIEW_CONTEXT: review_app,
                "ci-ok": ci_app,
                "DevSkim": devskim_app,
                "deepagents/review": review_app,
            }[name]
            for name in required
        }
        self.extra_pulls = []
        self.states, self.checks_by_head, self.files, self.calls, self.fail = {}, {}, {}, [], {}
        self.review_descriptions = {}
        self.committed = {}  # head → committer 时间；没登记的 head 都按建替身时刚推送（同一时刻，按号码排）
        self.pushed = datetime.now(timezone.utc).isoformat()

    def open_pulls(self):
        return copy.deepcopy([self.lane.gateway.pr, *self.extra_pulls])

    def committed_at(self, head):
        return self.committed.get(head, self.pushed)

    def _pr(self, number):
        return next(p for p in [self.lane.gateway.pr, *self.extra_pulls] if p["number"] == number)

    def pr(self, number):
        if "pr" in self.fail.get(number, ()):
            raise RuntimeError("HTTP 502")
        p = self._pr(number)
        state = {"head": p["head"]["sha"], "base": p["base"]["sha"],
                 "base_ref": p["base"]["ref"], "base_repo": module.REPO,
                 "state": p.get("state", "open"), "draft": bool(p.get("draft", False)),
                 "changed_files": 1, "mergeable_state": "clean", "auto_merge": False}
        state.update(self.states.get(number, {}))
        return state

    def checks(self, head, bindings):
        assert bindings.get("DevSkim") == 15368 and all(bindings.get(k) == v for k, v in self.required.items())
        return dict(self.checks_by_head.get(head, {}))

    def review_description(self, head):
        if head in self.review_descriptions:
            return self.review_descriptions[head]
        row = next((r for r in self.lane.gateway.statuses(head) if r.get("context") == REVIEW_CONTEXT), None)
        return row.get("description") if row else None

    def required_checks(self):
        return dict(self.required)

    def allow_auto_merge(self):
        return False

    def pr_files(self, number):
        return copy.deepcopy(self.files.get(number, [{"filename": ".sandcastle/x.py", "status": "modified", "changes": 1}]))

    def merge(self, number, head):
        self.calls.append(("merge", number, head))

    def update_branch(self, number, head):
        self.calls.append(("update", number, head))

    def disable_auto_merge(self, number):
        self.calls.append(("disable", number))


class Host:
    """进程表与子进程替身。run=True 时 spawn 在进程内同步跑完 review_pr，模拟审查子进程结束。"""
    def __init__(self, lane, *, run=True):
        self.lane, self.run, self.rows, self.spawned, self.next_pid = lane, run, [], [], 4000

    def spawn(self, number, attempt, head, log):
        self.next_pid += 1
        self.spawned.append((number, attempt, head))
        if self.run:
            self.lane.review_pr(number, attempt)
        else:
            self.rows.append((self.next_pid, self.next_pid, "S",
                              " ".join(module.run_review_command(number, attempt, head, "/k")[1:])))
        return self.next_pid


def make(lane, *, run=True, github=None, **kwargs):
    host = Host(lane, run=run)
    github = github or FakeGitHub(lane)
    kwargs.setdefault("review_app", lambda: 5664795)  # HOST 现状：审查专用 App，main 的必需检查也绑它
    sweep = Sweep(github, lane, host.spawn, state_root=lane.state_root, rows=lambda: list(host.rows), **kwargs)
    return sweep, host, github


def acts(actions, pr=1810):
    return [a["action"] for a in actions if a.get("pr") == pr]


def green(github, head, **override):
    github.checks_by_head[head] = {REVIEW_CONTEXT: "success", "ci-ok": "success", "DevSkim": "success", **override}


def seed_published_pass(lane, number, head, *, base=None, ended=None, github=None):
    """为指定 (PR, head) 写入一份当前审查合同下已发布 PASS 的本地 run 记录（供 run=False 纯合入测试前置）。"""
    from pilot1742 import external_review as ext

    if base is None:
        base = lane.gateway.pr["base"]["sha"]

    folder = lane.state_root / "runs" / f"r1150335160-p{number}-{base}-{head}-seed-a1"
    target = {
        "repository_id": 1150335160,
        "pr_number": number,
        "base_sha": base,
        "head_sha": head,
        "merge_base_sha": base,
        "run_id": f"seed-{number}-{head[:8]}",
        "attempt": 1,
        "policy_version": ext.POLICY,
        "controller_code_head": "seed",
        "registered_at_ns": 1,
        "patch_id": f"patch-{number}",
        "review_contract": ext.REVIEW_CONTRACT,
    }
    outcome = {
        "run_id": target["run_id"],
        "verdict": "PASS",
        "state": "success",
        "target": target,
        "reviews": [{"model": m, "verdict": "PASS"} for m in MODELS],
        "publication": {"state": "success", "description": f"run={target['run_id']} b={base[:12]} h={head[:12]} success"},
    }
    ext._save(folder / "target.json", target)
    ext._save(folder / "outcome.json", outcome)
    ext._save(lane.state_root / "status-locks" / f"r1150335160-{head}" / "publisher.json",
              {"run_id": target["run_id"], "target": target})
    if ended is not None:
        os.utime(folder / "outcome.json", (ended, ended))
    if github is not None:
        github.review_descriptions[head] = outcome["publication"]["description"]
    return folder


# ---- 审查派发 ----

def test_new_head_is_reviewed_without_operator(lane):
    sweep, host, _ = make(lane)
    assert acts(sweep.tick()) == ["launch"]
    assert lane.gateway.sent == ["pending", "success"]
    assert acts(sweep.tick()) == ["done"]
    assert len(host.spawned) == 1


def test_one_live_reviewer_per_pr_regardless_of_head(lane):
    """F5：同一 PR 已有审查进程在跑（不论它审哪个 head）就不再派发，免得重复派发撞 run 锁、误报 needs-operator。"""
    sweep, host, _ = make(lane, run=False)
    assert acts(sweep.tick()) == ["launch"]
    lane.gateway.pr["head"]["sha"] = "f" * 40  # 决策后 head 变了
    assert acts(sweep.tick()) == ["running"]
    assert len(host.spawned) == 1


def test_new_head_after_push_gets_its_own_review(lane):
    sweep, host, _ = make(lane)
    sweep.tick()
    (lane.source / "changed-1").write_text("pushed again\n")
    git(lane.source, "commit", "-qam", "push")
    lane.gateway.pr["head"]["sha"] = git(lane.source, "rev-parse", "HEAD")
    assert acts(sweep.tick()) == ["launch"]
    assert len(host.spawned) == 2


def test_main_advance_does_not_rereview_the_same_head(lane):
    """F4：「已审完」按 head 判定；main 前进不把同一 head 拉回 pending、不重开双审。"""
    sweep, host, _ = make(lane)
    sweep.tick()
    git(lane.source, "checkout", "-q", "-b", "main-next", lane.gateway.pr["base"]["sha"])
    (lane.source / "unrelated").write_text("main moved\n")
    git(lane.source, "add", ".")
    git(lane.source, "commit", "-qm", "main moved")
    lane.gateway.pr["base"]["sha"] = git(lane.source, "rev-parse", "HEAD")
    git(lane.source, "checkout", "-q", lane.gateway.pr["head"]["sha"])
    assert acts(sweep.tick()) == ["done"]
    assert len(host.spawned) == 1 and lane.gateway.sent == ["pending", "success"]


def test_only_stale_on_head_is_reviewed_again_with_next_attempt(lane):
    sweep, host, _ = make(lane)
    sweep.tick()
    row = lane.status(1810)[0]
    path = lane.state_root / "runs" / ReviewTarget(**row["target"]).key / "outcome.json"
    stale = json.loads(path.read_text())
    stale["verdict"] = "STALE"
    stale.pop("publication")
    path.write_text(json.dumps(stale))
    actions = sweep.tick()
    assert acts(actions) == ["launch"] and actions[0]["attempt"] == 2


def test_interrupted_review_resumes_same_attempt_once_then_needs_operator(lane):
    sweep, host, _ = make(lane, run=False)
    sweep.tick()
    lane.target(1810, 1)              # 子进程已登记 attempt 1……
    host.rows.clear()                 # ……然后中断，没有结论
    assert acts(sweep.tick()) == ["resume-review"]
    host.rows.clear()
    assert acts(sweep.tick()) == ["needs-operator"]
    assert [s[1] for s in host.spawned] == [1, 1]


def test_unpublished_outcome_is_resumed_once_then_needs_reconcile(lane):
    """F6：outcome 已存但终态没发布，不算完成；同一 attempt 续跑一次走受管对账与发布，再不成报 needs-reconcile。"""
    sweep, host, _ = make(lane, run=False)
    lane.review_pr(1810)
    row = lane.status(1810)[0]
    path = lane.state_root / "runs" / ReviewTarget(**row["target"]).key / "outcome.json"
    saved = json.loads(path.read_text())
    saved.pop("publication")
    path.write_text(json.dumps(saved))
    assert acts(sweep.tick()) == ["resume-publish"]
    host.rows.clear()
    assert acts(sweep.tick()) == ["needs-reconcile"]


@pytest.mark.parametrize(("published", "verdict", "expected"), [
    (False, None, "needs-operator"),
    (False, "FAILED", "needs-reconcile"),
    (True, "FAILED", "done"),
])
def test_old_contract_is_never_dispatched_as_current_resume(lane, monkeypatch, published, verdict, expected):
    import test_external_review as _external_review

    from pilot1742 import external_review

    sweep, host, _ = make(lane, run=False)
    with monkeypatch.context() as legacy:
        _external_review._use_contract(legacy, _external_review.LEGACY_MODELS, _external_review.LEGACY_POLICY, context=_external_review.LEGACY_CONTEXT)
        target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    if verdict:
        outcome = {"verdict": verdict}
        if published:
            outcome["publication"] = {"status": "error"}
        (folder / "outcome.json").write_text(json.dumps(outcome))
    before = list(lane.status(1810))
    for _ in range(2):
        assert acts(sweep.tick()) == [expected]
    assert not host.spawned
    assert lane.status(1810) == before
    assert external_review.POLICY == "external-pr-v3-gpt62-neon"


def test_old_contract_unpublished_a1_does_not_shadow_resumable_new_contract_a2(lane, monkeypatch):
    import test_external_review as _external_review

    sweep, host, _ = make(lane, run=False)
    with monkeypatch.context() as legacy:
        _external_review._use_contract(legacy, _external_review.LEGACY_MODELS, _external_review.LEGACY_POLICY, context=_external_review.LEGACY_CONTEXT)
        a1 = lane.target(1810, 1)
    a1_folder = lane.state_root / "runs" / a1.key
    a1_outcome = {"verdict": "FAILED", "reviews": [{"model": _external_review.LEGACY_MODELS[0], "verdict": "FAILED"}]}
    (a1_folder / "outcome.json").write_text(json.dumps(a1_outcome))
    a1_target_before = (a1_folder / "target.json").read_text()
    a1_outcome_before = (a1_folder / "outcome.json").read_text()

    a2 = lane.target(1810, 2)
    assert a2.attempt == 2 and a2.base_sha == a1.base_sha and a2.head_sha == a1.head_sha

    actions = sweep.tick()
    assert acts(actions) == ["resume-review"]
    assert [(n, a) for n, a, _ in host.spawned] == [(1810, 2)]
    assert (a1_folder / "target.json").read_text() == a1_target_before
    assert (a1_folder / "outcome.json").read_text() == a1_outcome_before


def test_old_contract_published_pass_without_a2_launches_new_contract_and_blocks_merge(lane, monkeypatch):
    """升级到三审后，旧双审已发布的 PASS 既不能返回 done，也不能被自动合入采信；须保留旧证据并派新 attempt。"""
    import test_external_review as _external_review

    head = lane.gateway.pr["head"]["sha"]
    github = FakeGitHub(lane)
    green(github, head)
    with monkeypatch.context() as legacy:
        _external_review._use_contract(legacy, _external_review.LEGACY_MODELS, _external_review.LEGACY_POLICY, context=_external_review.LEGACY_CONTEXT)
        a1 = lane.review_pr(1810, 1)
    assert a1["verdict"] == "PASS" and a1["publication"]["state"] == "success"
    a1_folder = lane.state_root / "runs" / ReviewTarget(**a1["target"]).key
    a1_outcome_before = (a1_folder / "outcome.json").read_text()
    github.review_description = lambda h: a1["publication"]["description"] if h == head else None

    sweep, host, _ = make(lane, run=False, github=github, auto_merge=True)
    actions = sweep.tick()
    assert acts(actions) == ["launch", "waiting"]
    assert [(n, a) for n, a, _ in host.spawned] == [(1810, 2)]
    assert github.calls == []
    assert next(a for a in actions if a["action"] == "waiting")["review_ready"] is False
    assert (a1_folder / "outcome.json").read_text() == a1_outcome_before


def test_merge_rechecks_latest_attempt_under_pr_lock_against_toctou_registration(lane):
    """规划合入后、真正发出 merge 请求前，若有新 attempt 登记在同一 head 上，合入必须在 PR 锁内复核并中止。"""
    import fcntl

    head = lane.gateway.pr["head"]["sha"]
    github = FakeGitHub(lane)
    a1 = lane.review_pr(1810, 1)
    assert a1["verdict"] == "PASS"
    green(github, head)
    a1_desc = a1["publication"]["description"]
    github.review_description = lambda h: a1_desc if h == head else None

    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    original_plan_one = sweep._plan_one
    original_checks = github.checks
    calls = {"checks": 0, "planned_merge": False}

    def counting_checks(h, bindings):
        calls["checks"] += 1
        return original_checks(h, bindings)

    def plan_one_then_register_a2(*args, **kwargs):
        result, claimed, write = original_plan_one(*args, **kwargs)
        assert write == "merge"
        calls["planned_merge"] = True
        # 模拟 _plan_one 规划出 write="merge" 之后、写阶段拿锁合入之前，新 attempt 2 已登记但尚未发 pending。
        lane.target(1810, 2)
        return result, claimed, write

    github.checks = counting_checks
    sweep._plan_one = plan_one_then_register_a2
    actions = sweep.tick()
    assert calls["planned_merge"] is True
    assert acts(actions) == ["done", "waiting"]
    assert github.calls == []
    assert calls["checks"] == 1
    assert next(a for a in actions if a["action"] == "waiting")["review_ready"] is False

    # 确认真正合入时持有与登记相同的 p{number}.lock（非阻塞排他锁探针必须报 BlockingIOError）。
    a2 = lane.review_pr(1810, 2)
    a2_desc = a2["publication"]["description"]
    github.review_description = lambda h: a2_desc if h == head else None
    github.checks = original_checks
    sweep._plan_one = original_plan_one
    lock_held = {"ok": False}

    def merge_checking_lock(number, sha):
        lock_file = lane.state_root / "pr-locks" / f"p{number}.lock"
        fd = os.open(lock_file, os.O_RDONLY)
        try:
            try:
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                lock_held["ok"] = True
        finally:
            os.close(fd)
        github.calls.append(("merge", number, sha))

    github.merge = merge_checking_lock
    actions = sweep.tick()
    assert acts(actions) == ["done", "merged"]
    assert lock_held["ok"] is True
    assert github.calls == [("merge", 1810, head)]


def test_old_contract_published_a1_does_not_shadow_or_auto_merge_before_new_a2(lane, monkeypatch):
    """旧双审 A1 已发 success，新三审 A2 登记后在发 pending 前中断：
    sweep 必须恢复 A2，且自动合入在 A2 发布 success 前不得按 A1 的旧 success 合入。"""
    import test_external_review as _external_review

    head = lane.gateway.pr["head"]["sha"]
    github = FakeGitHub(lane)
    green(github, head)
    with monkeypatch.context() as legacy:
        _external_review._use_contract(legacy, _external_review.LEGACY_MODELS, _external_review.LEGACY_POLICY, context=_external_review.LEGACY_CONTEXT)
        a1 = lane.review_pr(1810, 1)
    assert a1["verdict"] == "PASS" and a1["publication"]["state"] == "success"
    a1_desc = a1["publication"]["description"]
    github.review_description = lambda h: a1_desc if h == head else None

    a2 = lane.target(1810, 2)
    assert a2.registered_at_ns > a1["target"]["registered_at_ns"]

    sweep, host, _ = make(lane, run=False, github=github, auto_merge=True)
    actions = sweep.tick()
    assert acts(actions) == ["resume-review", "waiting"]
    assert [(n, a) for n, a, _ in host.spawned] == [(1810, 2)]
    assert github.calls == []
    waiting = next(a for a in actions if a["action"] == "waiting")
    assert waiting["review_ready"] is False

    # 即使 A2 最终落盘 PASS 但远端状态仍是 A1 的旧 description，也不合入；标为 needs-reconcile 并释放队首，匹配 A2 的 description 后才合入。
    a2_done = lane.review_pr(1810, 2)
    assert a2_done["verdict"] == "PASS"
    host.rows.clear()
    actions = sweep.tick()
    assert acts(actions) == ["done", "needs-reconcile"] and github.calls == []
    reconcile = next(a for a in actions if a["action"] == "needs-reconcile")
    assert reconcile["queue_head"] is False and reconcile["review_ready"] is False

    a2_desc = a2_done["publication"]["description"]
    github.review_description = lambda h: a2_desc if h == head else None
    actions = sweep.tick()
    assert acts(actions) == ["done", "merged"]
    assert github.calls == [("merge", 1810, head)]


@pytest.mark.parametrize("remote_desc", [None, "", "run=other-pr-on-same-sha success"])
def test_remote_description_missing_or_mismatched_fails_closed_and_releases_queue_head(lane, remote_desc):
    """本地最新当前合同 PASS 已发布（decide 返回 done），但远端描述缺失、为空或属于别的 run 时：
    合入闸必须 fail-closed 不合入、标为 needs-reconcile 并释放队首，使后续落后 PR 照常追平。"""
    head = lane.gateway.pr["head"]["sha"]
    github = FakeGitHub(lane)
    _more_pulls(lane, github, [1811])
    github.states[1811] = {"mergeable_state": "behind"}
    a1 = lane.review_pr(1810, 1)
    assert a1["verdict"] == "PASS" and a1["publication"]["state"] == "success"
    green(github, head)
    github.review_descriptions[head] = remote_desc

    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    actions = sweep.tick()
    assert acts(actions, 1810) == ["done", "needs-reconcile"]
    rec = next(a for a in actions if a.get("pr") == 1810 and a["action"] == "needs-reconcile")
    assert rec["queue_head"] is False and rec["review_ready"] is False
    assert ("merge", 1810, head) not in github.calls
    assert updates(github) == [("update", 1811, f"{1811:040d}")]


def test_merge_defers_without_blocking_when_pr_lock_is_held(lane):
    """合入前复核非阻塞获取 PR 锁：锁被其他进程持有时立即跳过本轮合入而不卡住 sweep 循环，放锁后下一轮合入。"""
    import fcntl

    head = lane.gateway.pr["head"]["sha"]
    github = FakeGitHub(lane)
    a1 = lane.review_pr(1810, 1)
    assert a1["verdict"] == "PASS"
    green(github, head)

    lock_dir = lane.state_root / "pr-locks"
    lock_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
    fd = os.open(lock_dir / "p1810.lock", os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
        actions = sweep.tick()
        assert acts(actions) == ["done", "waiting"]
        assert github.calls == []
        waiting = next(a for a in actions if a["action"] == "waiting")
        assert waiting["review_ready"] is False and "审查锁" in waiting["reason"]
    finally:
        os.close(fd)

    actions_after = sweep.tick()
    assert acts(actions_after) == ["done", "merged"]
    assert github.calls == [("merge", 1810, head)]


def test_native_auto_merge_withdrawn_when_old_success_or_diverged_and_ci_pending(lane, monkeypatch):
    """仓库开了 allow_auto_merge 或 PR 挂着原生 auto-merge 时，不得先派审或续发状态；必须先撤销原生 auto-merge，
    防止子进程在撤销前补齐必需检查触发 GitHub 自行合入。解除后对账不一致则报 needs-reconcile 并释放队首。"""
    head = lane.gateway.pr["head"]["sha"]
    github = FakeGitHub(lane)
    github.allow_auto_merge = lambda: True
    github.states[1810] = {"auto_merge": True}
    # 场景 A：旧双审已发 success，ci-ok 仍在 pending，仓库开 allow_auto_merge 且 PR 已挂原生 auto-merge。
    with monkeypatch.context() as legacy:
        _external_review._use_contract(legacy, _external_review.LEGACY_MODELS, _external_review.LEGACY_POLICY, context=_external_review.LEGACY_CONTEXT)
        a1 = lane.review_pr(1810, 1)
    assert a1["verdict"] == "PASS" and a1["publication"]["state"] == "success"
    green(github, head, **{"ci-ok": "pending"})
    github.review_descriptions[head] = a1["publication"]["description"]

    sweep, host, _ = make(lane, run=False, github=github, auto_merge=True)
    actions = sweep.tick()
    assert acts(actions, 1810) == ["native-auto-merge-hold", "waiting"]
    assert host.spawned == []
    assert ("disable", 1810) in github.calls and ("merge", 1810, head) not in github.calls
    waiting = next(a for a in actions if a.get("pr") == 1810 and a["action"] == "waiting")
    assert waiting["review_ready"] is False and waiting["auto_merge_withdrawn"] is True

    # 场景 B：关掉仓库 allow_auto_merge 且 PR 已撤原生 auto-merge；当前合同 A2 已发布 PASS，但远端仍留 A1 旧 description。
    a2 = lane.review_pr(1810, 2)
    assert a2["verdict"] == "PASS"
    github.calls.clear()
    host.rows.clear()
    github.allow_auto_merge = lambda: False
    github.states[1810] = {"auto_merge": False}
    github.review_descriptions[head] = a1["publication"]["description"]
    actions_b = sweep.tick()
    assert acts(actions_b, 1810) == ["done", "needs-reconcile"]
    rec = next(a for a in actions_b if a.get("pr") == 1810 and a["action"] == "needs-reconcile")
    assert rec["queue_head"] is False and rec["review_ready"] is False
    assert github.calls == []


def test_armed_native_auto_merge_disarmed_before_launch_or_resume_publish(lane):
    """即使仓库设置 allow_auto_merge=false，只要某 PR 仍挂着历史原生 auto-merge，巡检必须先撤销它，
    不得先派发能发布 v3 success 的 launch 或 resume-publish（否则在 ci-ok 已绿、DevSkim 失败时会被 GitHub 自行合入）。"""
    head = lane.gateway.pr["head"]["sha"]
    github = FakeGitHub(lane)
    github.states[1810] = {"auto_merge": True}
    # 构造已完结但未发布状态的 PASS outcome，使 decide 本会走 resume-publish。
    a1 = lane.review_pr(1810, 1)
    assert a1["verdict"] == "PASS"
    run_dir = next((lane.state_root / "runs").glob(f"*-p1810-*-{head}-*-a1"))
    outcome_path = run_dir / "outcome.json"
    outcome = json.loads(outcome_path.read_text())
    outcome.pop("publication", None)
    outcome_path.write_text(json.dumps(outcome))
    green(github, head, **{REVIEW_CONTEXT: "pending", "DevSkim": "failure"})

    sweep, host, _ = make(lane, run=False, github=github, auto_merge=True)
    actions = sweep.tick()
    assert host.spawned == []
    assert acts(actions, 1810) == ["auto-merge-disarm-pending", "waiting"]
    assert github.calls == [("disable", 1810)]


@pytest.mark.parametrize("cmdline", [
    "python -m pilot1742.external_review review-pr --pr 1810 --attempt 2",
    "python -m pilot1742.external_review review-pr --attempt 2 --pr 1810 --private-key /k",
    "python -m pilot1742.external_review review-pr --private-key /tmp/--pr --pr=1810 --attempt=2",
    "python -mpilot1742.external_review review-pr --pr=+1810",
    "python -m pilot1742.external_review review-pr --pr 999 --pr 1810 --attempt 2",
    "python -m pilot1742.review_sweep run-review --attempt 2 --expect-head abc --pr=999 --pr +1810 --private-key /k",
])
def test_in_flight_unregistered_re_review_blocks_merge_on_earlier_pass(lane, cmdline):
    """同一 head 上 A1 已发布 PASS 且三项全绿，但操作员手动启动的 A2 重审进程尚在空间准入阶段（尚未写 target.json、
    也未持有 PR 锁），且命令行可能使用任意选项顺序或 --pr=<号>；巡检在首轮扫描与 Phase 2 锁内复核都必须识别它，
    阻止本轮按 A1 合入并撤销挂着的原生 auto-merge。"""
    head = lane.gateway.pr["head"]["sha"]
    github = FakeGitHub(lane)
    a1 = lane.review_pr(1810, 1)
    assert a1["verdict"] == "PASS"
    green(github, head)
    github.review_descriptions[head] = a1["publication"]["description"]

    sweep, host, _ = make(lane, run=False, github=github, auto_merge=True)
    # 模拟 A2 活进程正在空间准入中（磁盘上尚无 a2/target.json）。
    host.rows.append((9912, 9912, "S", cmdline))
    actions = sweep.tick()
    assert acts(actions, 1810) == ["running", "waiting"]
    assert ("merge", 1810, head) not in github.calls

    # 若同时挂着原生 auto-merge，本轮同样不得合入且须撤销原生 auto-merge。
    github.states[1810] = {"auto_merge": True}
    actions_armed = sweep.tick()
    assert ("merge", 1810, head) not in github.calls
    assert ("disable", 1810) in github.calls
    assert any(a.get("pr") == 1810 and a["action"] == "waiting" and a["auto_merge_withdrawn"] is True for a in actions_armed)


@pytest.mark.parametrize("mode", ["repo_enabled", "repo_unreadable", "pr_armed"])
def test_review_only_mode_also_holds_dispatch_when_native_auto_merge_enabled_or_armed(lane, mode):
    """未开启 --review-sweep-auto-merge 的只派审模式下，若仓库允许（或读不到）allow_auto_merge，
    或单个 PR 已挂原生 auto-merge，巡检也必须暂停派审与续发，防止发布 v3 success 触发 GitHub 自行合入。"""
    head = lane.gateway.pr["head"]["sha"]
    github = FakeGitHub(lane)
    if mode == "repo_enabled":
        github.allow_auto_merge = lambda: True
    elif mode == "repo_unreadable":
        github.allow_auto_merge = _raise
    else:
        github.states[1810] = {"auto_merge": True}
    # 同时验证未发布 outcome 的 resume-publish 也被拦住。
    a1 = lane.review_pr(1810, 1)
    assert a1["verdict"] == "PASS"
    run_dir = next((lane.state_root / "runs").glob(f"*-p1810-*-{head}-*-a1"))
    outcome_path = run_dir / "outcome.json"
    outcome = json.loads(outcome_path.read_text())
    outcome.pop("publication", None)
    outcome_path.write_text(json.dumps(outcome))

    sweep, host, _ = make(lane, run=False, github=github, auto_merge=False)
    actions = sweep.tick()
    assert host.spawned == []
    if mode == "pr_armed":
        assert acts(actions, 1810) == ["auto-merge-disarm-pending"]
    else:
        assert any(a["action"] == "native-auto-merge-enabled" for a in actions)
        assert acts(actions, 1810) == ["native-auto-merge-hold"]


def test_ci_ok_wrong_app_id_blocks_merge_and_update(lane):
    """ci-ok 若误绑到非 GitHub Actions App（!=15368），必须报 auto-merge-unsafe 且不合入、不追平。"""
    head = lane.gateway.pr["head"]["sha"]
    github = FakeGitHub(lane, ci_app=99999)
    a1 = lane.review_pr(1810, 1)
    assert a1["verdict"] == "PASS"
    green(github, head)
    github.review_descriptions[head] = a1["publication"]["description"]
    github.states[1810] = {"mergeable_state": "behind"}
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    actions = sweep.tick()
    assert any(a["action"] == "auto-merge-unsafe" and "ci-ok" in a["reason"] for a in actions)
    assert github.calls == []


def test_decide_resumes_interrupted_v3_a2_instead_of_being_shadowed_by_published_v3_a1(lane):
    """同一 head 上 A1 已发布 v3 PASS，更新登记的 A2 中断（无 outcome）后进程消失：
    decide 必须按最新登记的 A2 续跑，不得被旧 A1 遮蔽而误报 done。"""
    head = lane.gateway.pr["head"]["sha"]
    a1 = lane.review_pr(1810, 1)
    assert a1["verdict"] == "PASS"
    # 登记 A2 但不写 outcome（模拟 A2 发布 pending 后中断）。
    lane.target(1810, 2)
    github = FakeGitHub(lane)
    sweep, host, _ = make(lane, run=False, github=github)
    actions = sweep.tick()
    assert acts(actions, 1810) == ["resume-review"]
    assert host.spawned == [(1810, 2, head)]


@pytest.mark.parametrize("allow_mode", ["enabled", "unreadable", "disabled"])
def test_armed_native_auto_merge_withdrawn_even_when_v3_review_ready_and_devskim_not_green(lane, allow_mode):
    """即使当前 v3 三审已 PASS（review_ready=True），只要 PR 挂着原生 auto-merge 且本轮不会由 sweep 立即合入
    （例如 DevSkim 失败/等待、ci-ok 未完成或仓库允许原生 auto-merge），必须立即撤销原生 auto-merge，
    防止 ci-ok 转绿后 GitHub 绕过不在分支保护必需检查内的 DevSkim 自行合入。"""
    head = lane.gateway.pr["head"]["sha"]
    github = FakeGitHub(lane)
    if allow_mode == "enabled":
        github.allow_auto_merge = lambda: True
    elif allow_mode == "unreadable":
        github.allow_auto_merge = _raise
    github.states[1810] = {"auto_merge": True}
    a1 = lane.review_pr(1810, 1)
    assert a1["verdict"] == "PASS" and a1["publication"]["state"] == "success"
    green(github, head, **{"ci-ok": "pending", "DevSkim": "failure"})
    github.review_descriptions[head] = a1["publication"]["description"]

    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    actions = sweep.tick()
    waiting = next(a for a in actions if a.get("pr") == 1810 and a["action"] == "waiting")
    assert waiting.get("review_ready", True) is True
    assert waiting["auto_merge_withdrawn"] is True
    assert github.calls == [("disable", 1810)]


def test_armed_native_auto_merge_withdrawn_on_behind_pr_even_when_v3_review_ready(lane):
    """落后 main 的 PR 即使当前 v3 三审已 PASS，挂着原生 auto-merge 时先撤销而非保留着去追平或等待。"""
    head = lane.gateway.pr["head"]["sha"]
    github = FakeGitHub(lane)
    github.states[1810] = {"mergeable_state": "behind", "auto_merge": True}
    a1 = lane.review_pr(1810, 1)
    assert a1["verdict"] == "PASS"
    green(github, head)
    github.review_descriptions[head] = a1["publication"]["description"]

    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    actions = sweep.tick()
    waiting = next(a for a in actions if a.get("pr") == 1810 and a["action"] == "behind-waiting")
    assert waiting["auto_merge_withdrawn"] is True
    assert github.calls == [("disable", 1810)]


def test_armed_waiting_pr_with_v3_review_ready_still_withdrawn_by_fail_closed_on_later_timeout(lane, capsys):
    """PR 1805 已通过当前 v3 三审但 DevSkim 失败且挂着原生 auto-merge；同轮后续 PR 1810 在读阶段超时，
    fail_closed 绝不可因 review_ready=True 把 1805 记入 clean 而跳过撤销。"""
    github = FakeGitHub(lane)
    _more_pulls(lane, github, [1805])
    head_1805 = f"{1805:040d}"
    seed_published_pass(lane, 1805, head_1805, github=github)
    green(github, head_1805, **{"ci-ok": "pending", "DevSkim": "failure"})
    github.states[1805] = {"auto_merge": True}

    original_checks = github.checks

    def checks_hang_on_1810(h, bindings):
        if h == lane.gateway.pr["head"]["sha"]:
            _hang()
        return original_checks(h, bindings)

    github.checks = checks_hang_on_1810
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    assert ServeRound(sweep, clock=Clock())() is None
    assert github.calls == [("disable", 1805)]
    lines = [json.loads(line.removeprefix("review-sweep ")) for line in capsys.readouterr().out.splitlines()]
    assert any(a.get("pr") == 1805 and a["action"] == "fail-closed-withdraw" and a["auto_merge_withdrawn"] is True for a in lines)
    assert lines[-1]["action"] == "round-skipped"


@pytest.mark.parametrize("ineligible", ["stale-pr", "draft", "foreign-head"])
def test_ineligible_open_pr_with_armed_native_auto_merge_is_withdrawn_in_normal_and_timeout_paths(lane, capsys, ineligible):
    """活动窗外、draft 或跨仓 PR 不派审、不追平、不合入，但开放 PR 列表显示其挂着 GitHub 原生 auto-merge 时，
    正常巡检路径与超时 fail_closed 路径都必须撤销原生 auto-merge；明确为 auto_merge=None 的则不额外调用接口。"""
    github = FakeGitHub(lane)
    github.allow_auto_merge = lambda: True
    stale_disarmed = copy.deepcopy(lane.gateway.pr)
    stale_disarmed["number"] = 1811
    stale_disarmed["head"]["sha"] = f"{1811:040d}"
    stale_disarmed["updated_at"] = "2026-01-01T00:00:00Z"
    stale_disarmed["auto_merge"] = None
    github.extra_pulls = [stale_disarmed]

    lane.gateway.pr["auto_merge"] = {"merge_method": "merge"}
    if ineligible == "stale-pr":
        lane.gateway.pr["updated_at"] = "2026-01-01T00:00:00Z"
    elif ineligible == "draft":
        lane.gateway.pr["draft"] = True
    else:
        lane.gateway.pr["head"]["repo"]["id"] = 1

    sweep, host, _ = make(lane, run=False, github=github, auto_merge=True,
                          now=lambda: datetime(2026, 11, 7, tzinfo=timezone.utc))
    actions = sweep.tick()
    assert host.spawned == []
    assert any(a.get("pr") == 1810 and a["action"] == "ineligible-withdraw"
               and a["reason"] == ineligible and a["auto_merge_withdrawn"] is True for a in actions)
    assert github.calls == [("disable", 1810)]

    # 超时路径（required_checks 超时）下，fail_closed 同样必须撤销 1810 且不触碰 auto_merge=None 的 1811。
    github.calls.clear()
    github.required_checks = _hang
    assert ServeRound(sweep, clock=Clock())() is None
    assert github.calls == [("disable", 1810)]
    lines = [json.loads(line.removeprefix("review-sweep ")) for line in capsys.readouterr().out.splitlines()]
    assert any(a.get("pr") == 1810 and a["action"] == "fail-closed-withdraw" and a["auto_merge_withdrawn"] is True for a in lines)
    assert not any(a.get("pr") == 1811 and a["action"] == "fail-closed-withdraw" for a in lines)


def test_second_pr_read_auto_merge_persists_to_fail_closed_on_later_timeout(lane, capsys, monkeypatch):
    """第一次读 PR 时 auto_merge=False、第二次复核读 PR 时发现已挂上原生 auto-merge 且当前合同尚未放行；
    后续另一个 PR 读阶段超时进入 fail_closed 时，兜底必须看到最新挂载状态并撤销原生 auto-merge。"""
    head = lane.gateway.pr["head"]["sha"]
    github = FakeGitHub(lane)
    _more_pulls(lane, github, [1811])
    with monkeypatch.context() as legacy:
        _external_review._use_contract(legacy, _external_review.LEGACY_MODELS, _external_review.LEGACY_POLICY, context=_external_review.LEGACY_CONTEXT)
        a1 = lane.review_pr(1810, 1)
    green(github, head, **{"ci-ok": "pending"})
    github.review_descriptions[head] = a1["publication"]["description"]

    reads_1810 = {"n": 0}
    original_pr = github.pr

    def pr_with_late_arm_and_peer_timeout(number):
        if number == 1810:
            reads_1810["n"] += 1
            state = original_pr(number)
            # tick 阶段第一次读为 False；_plan_one 第二次复核读时已挂上原生 auto-merge。
            state["auto_merge"] = reads_1810["n"] >= 2
            return state
        return original_pr(number)

    original_checks = github.checks

    def checks_hang_on_1811(h, bindings):
        if h == f"{1811:040d}":
            _hang()
        return original_checks(h, bindings)

    github.pr = pr_with_late_arm_and_peer_timeout
    github.checks = checks_hang_on_1811
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    assert ServeRound(sweep, clock=Clock())() is None
    assert github.calls == [("disable", 1810)]
    lines = [json.loads(line.removeprefix("review-sweep ")) for line in capsys.readouterr().out.splitlines()]
    assert any(a.get("pr") == 1810 and a["action"] == "fail-closed-withdraw" and a["auto_merge_withdrawn"] is True for a in lines)
    assert lines[-1]["action"] == "round-skipped"


def test_head_ownership_taken_by_peer_pr_blocks_merge_even_when_github_still_shows_old_success(lane):
    """两个 PR 共享同一 SHA：对端 PR 接管 head 持久化归属（如发送未明状态请求后放锁），即使 GitHub 仍返回
    本 PR 的旧 success 与描述，锁内归属校验也必须拦下合入并转为 needs-reconcile。"""
    from pilot1742 import external_review as ext

    head = lane.gateway.pr["head"]["sha"]
    github = FakeGitHub(lane)
    a1 = lane.review_pr(1810, 1)
    assert a1["verdict"] == "PASS"
    green(github, head)
    repo_id = a1["target"]["repository_id"]
    owner_file = lane.state_root / "status-locks" / f"r{repo_id}-{head}" / "publisher.json"

    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    original_plan_one = sweep._plan_one

    def plan_one_then_peer_takes_head(*args, **kwargs):
        result, claimed, write = original_plan_one(*args, **kwargs)
        assert write == "merge"
        ext._save(owner_file, {"run_id": "peer-run-on-same-head", "target": {**a1["target"], "pr_number": 1811}})
        return result, claimed, write

    sweep._plan_one = plan_one_then_peer_takes_head
    actions = sweep.tick()
    assert acts(actions, 1810) == ["done", "needs-reconcile"]
    assert github.calls == []
    rec = next(a for a in actions if a["action"] == "needs-reconcile")
    assert rec["queue_head"] is False and rec["review_ready"] is False

    # 下一轮在规划阶段即识别归属不符，直接标 needs-reconcile 并释放队首。
    sweep._plan_one = original_plan_one
    actions_next = sweep.tick()
    assert acts(actions_next, 1810) == ["done", "needs-reconcile"] and github.calls == []


def test_single_pr_lock_identity_error_is_isolated_and_does_not_abort_round(lane):
    """单个 PR 的状态锁目录权限异常（IdentityError）必须隔离在该 PR 内：释放已拿到的 PR 锁、
    记录 evidence-insufficient，不影响同轮其余 PR 正常合入与撤销原生 auto-merge。"""
    import fcntl

    github = FakeGitHub(lane)
    _more_pulls(lane, github, [1805, 1811])
    head_1805 = f"{1805:040d}"
    head_1810 = lane.gateway.pr["head"]["sha"]
    green(github, head_1805)
    green(github, head_1810)
    seed_published_pass(lane, 1805, head_1805, github=github)
    a1 = lane.review_pr(1810, 1)
    assert a1["verdict"] == "PASS"
    github.files[1811] = [{"filename": ".env", "status": "modified", "changes": 1}]
    github.states[1811] = {"auto_merge": True}

    bad_dir = lane.state_root / "status-locks" / f"r1150335160-{head_1805}"
    os.chmod(bad_dir, 0o755)
    try:
        sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
        actions = sweep.tick()
    finally:
        os.chmod(bad_dir, 0o700)

    assert "evidence-insufficient" in acts(actions, 1805)
    assert ("merge", 1805, head_1805) not in github.calls
    assert ("merge", 1810, head_1810) in github.calls
    assert ("disable", 1811) in github.calls
    # PR 1805 的 pr_lock 必须已释放。
    fd = os.open(lane.state_root / "pr-locks" / "p1805.lock", os.O_RDONLY)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
    finally:
        os.close(fd)


def test_in_lock_review_read_error_discards_clean_so_fail_closed_still_withdraws_auto_merge(lane, capsys):
    """写阶段持锁复核时读取归属/记录抛异常进入通用异常分支，必须清除规划阶段写上的 clean 标记；
    即使当场撤销原生 auto-merge 超时，外层 fail_closed 仍须对该 PR 兜底撤销。"""
    from contextlib import contextmanager

    head = lane.gateway.pr["head"]["sha"]
    github = FakeGitHub(lane)
    a1 = lane.review_pr(1810, 1)
    assert a1["verdict"] == "PASS"
    green(github, head)
    github.states[1810] = {"auto_merge": True}

    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    original_lock = lane.head_status_lock
    entered_phase2 = {"ok": False}

    class FailingOwnership:
        def owner(self):
            entered_phase2["ok"] = True
            raise OSError("transient ownership read failure inside merge lock")

    @contextmanager
    def lock_with_failing_owner(repo_id, sha):
        with original_lock(repo_id, sha):
            yield FailingOwnership()

    disable_calls = {"n": 0}

    def disable_timeout_then_succeed(number):
        disable_calls["n"] += 1
        if disable_calls["n"] == 1:
            _hang()
        github.calls.append(("disable", number))

    lane.head_status_lock = lock_with_failing_owner
    github.disable_auto_merge = disable_timeout_then_succeed
    assert ServeRound(sweep, clock=Clock())() is None
    assert entered_phase2["ok"] is True
    assert disable_calls["n"] == 2
    assert github.calls == [("disable", 1810)]
    lines = [json.loads(line.removeprefix("review-sweep ")) for line in capsys.readouterr().out.splitlines()]
    assert any(a.get("pr") == 1810 and a["action"] == "fail-closed-withdraw" and a["auto_merge_withdrawn"] is True for a in lines)


def test_merge_serializes_with_same_head_peer_pr_status_publication(lane):
    """两个 PR 共享同一 head SHA 时，合入前复核与 github.merge 必须共同持有 (repo, head) 状态锁：
    对端 PR 持状态锁发布时本 PR 不合入也不阻塞；本 PR 合入期间，对端 PR 无法拿到同一 head 的状态锁覆写描述。"""
    from pilot1742.external_review import EffectPending

    head = lane.gateway.pr["head"]["sha"]
    github = FakeGitHub(lane)
    _same_head_pulls(lane, github, [1811])
    a1 = lane.review_pr(1810, 1)
    assert a1["verdict"] == "PASS"
    green(github, head)
    repo_id = a1["target"]["repository_id"]

    # 对端 PR 1811 正在发布同一 head 的状态（持有 head_status_lock）时，PR 1810 非阻塞推迟合入。
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    with lane.head_status_lock(repo_id, head):
        actions = sweep.tick()
    assert acts(actions, 1810) == ["done", "waiting"]
    assert ("merge", 1810, head) not in github.calls

    # 放锁后，PR 1810 合入期间必须同时持有 PR 锁和 (repo, head) 状态锁，阻断同 head 对端发布。
    peer_blocked = {"ok": False}

    def merge_checking_head_status_lock(number, sha):
        with pytest.raises(EffectPending):
            with lane.head_status_lock(repo_id, sha):
                pass
        peer_blocked["ok"] = True
        github.calls.append(("merge", number, sha))

    github.merge = merge_checking_head_status_lock
    actions_after = sweep.tick()
    assert acts(actions_after, 1810) == ["done", "merged"]
    assert peer_blocked["ok"] is True
    assert ("merge", 1810, head) in github.calls


def test_auto_merge_fails_closed_when_no_local_review_run_exists(lane):
    """远端 commit status 已有 deepagents/review=success（例如来自同 SHA 的旧 PR 或旧状态目录），
    但本状态目录下缺少本 PR、本 head 的当前合同已发布 PASS 时，自动合入必须 fail-closed 不合入。"""
    head = lane.gateway.pr["head"]["sha"]
    github = FakeGitHub(lane)
    green(github, head)
    github.review_description = lambda h: "deepagents/review: PASS" if h == head else None

    sweep, host, _ = make(lane, run=False, github=github, auto_merge=True)
    assert lane.status(1810) == []
    actions = sweep.tick()
    assert acts(actions) == ["launch", "waiting"]
    assert [(n, a) for n, a, _ in host.spawned] == [(1810, 1)]
    assert github.calls == []
    assert next(a for a in actions if a["action"] == "waiting")["review_ready"] is False

    # 即使处于限流退避（不派新审）或已有运行中审查，缺少本地当前合同记录时同样不合入。
    host.rows.clear()
    finished_run(lane, "01", T0 - 600)
    finished_run(lane, "02", T0 - 300)
    sweep_backoff, host_backoff, _ = make(lane, run=False, github=github, auto_merge=True,
                                          now=lambda: datetime.fromtimestamp(T0, timezone.utc))
    actions_backoff = sweep_backoff.tick()
    assert acts(actions_backoff) == ["review-backoff", "waiting"]
    assert host_backoff.spawned == []
    assert github.calls == []
    assert next(a for a in actions_backoff if a["action"] == "waiting")["review_ready"] is False


def test_admit_space_reordered_a2_still_blocks_auto_merge_on_a1(lane):
    """A2 先于 A1 冻结但在 admit_space 暂停，期间 A1 先拿 PR 锁登记并发布 PASS，之后 A2 落盘登记：
    A2 的 registered_at_ns 必须严格晚于 A1，sweep 必须恢复 A2 而不能按 A1 合入。"""
    head = lane.gateway.pr["head"]["sha"]
    github = FakeGitHub(lane)
    green(github, head)
    real_admit_space = lane.admit_space
    raced = {"a1": None}

    def admit_space_with_race(target):
        real_admit_space(target)
        if target.attempt == 2 and raced["a1"] is None:
            raced["a1"] = lane.review_pr(1810, 1)

    lane.admit_space = admit_space_with_race
    a2 = lane.target(1810, 2)
    a1 = raced["a1"]
    assert a1 is not None and a1["verdict"] == "PASS" and a1["publication"]["state"] == "success"
    assert a2.registered_at_ns > a1["target"]["registered_at_ns"]

    github.review_description = lambda h: a1["publication"]["description"] if h == head else None
    sweep, host, _ = make(lane, run=False, github=github, auto_merge=True)
    actions = sweep.tick()
    assert acts(actions) == ["resume-review", "waiting"]
    assert [(n, a) for n, a, _ in host.spawned] == [(1810, 2)]
    assert github.calls == []
    assert next(a for a in actions if a["action"] == "waiting")["review_ready"] is False


def test_migrated_contractless_run_satisfies_sweep_and_auto_merge_without_relaunching(lane, monkeypatch):
    """无 review_contract 字段的旧 run 经 migrate_stale 按当前合同逐项重验并发布后，
    target.json 仍保持不可变，但 sweep 识别已验迁移结论：不重复派审且允许自动合入；后续合同升级后自动失效。"""
    from pilot1742 import external_review as ext

    folder = _external_review._legacy_auth_stale(lane)
    target_path = folder / "target.json"
    raw_target = json.loads(target_path.read_text())
    raw_target.pop("review_contract", None)
    target_path.write_text(json.dumps(raw_target, ensure_ascii=False, indent=2) + "\n")

    git(lane.source, "commit", "--allow-empty", "-qm", "controller redeployed for migration")
    migrated = lane.migrate_stale(1810, 1)
    assert migrated["verdict"] == "PASS" and migrated["publication"]["state"] == "success"
    assert migrated["migrated"]["verified_policy_version"] == ext.POLICY
    assert migrated["migrated"]["verified_review_contract"] == ext.REVIEW_CONTRACT
    assert json.loads(target_path.read_text()).get("review_contract", "") == ""

    head = lane.gateway.pr["head"]["sha"]
    github = FakeGitHub(lane)
    green(github, head)
    github.review_description = lambda h: migrated["publication"]["description"] if h == head else None

    sweep, host, _ = make(lane, run=False, github=github, auto_merge=True)
    actions = sweep.tick()
    assert acts(actions) == ["done", "merged"]
    assert host.spawned == []
    assert github.calls == [("merge", 1810, head)]

    # 若后续审查合同再次升级，旧迁移记录不再匹配当前合同，sweep 必须重派且不得自动合入。
    github.calls.clear()
    monkeypatch.setattr(module, "REVIEW_CONTRACT", "future-review-contract")
    actions_after = sweep.tick()
    assert acts(actions_after) == ["launch", "waiting"]
    assert [(n, a) for n, a, _ in host.spawned] == [(1810, 2)]
    assert github.calls == []
    assert next(a for a in actions_after if a["action"] == "waiting")["review_ready"] is False


def test_superseding_follows_registered_at_ns_even_when_attempt_number_is_smaller(lane):
    """先登记 A3（未完成）、后登记 A2（已有未发布结论）：sweep 与发布端统一按 registered_at_ns 选 A2 补发。"""
    a3 = lane.target(1810, 3)
    a2 = lane.target(1810, 2)
    assert a2.registered_at_ns > a3.registered_at_ns
    a2_folder = lane.state_root / "runs" / a2.key
    (a2_folder / "outcome.json").write_text(json.dumps({"run_id": a2.run_id, "verdict": "PASS", "state": "success"}))

    sweep, host, _ = make(lane, run=False)
    actions = sweep.tick()
    assert acts(actions) == ["resume-publish"]
    assert [(n, a) for n, a, _ in host.spawned] == [(1810, 2)]


def test_explicit_reattempt_by_operator_is_left_alone(lane):
    sweep, host, _ = make(lane)
    sweep.tick()
    lane.review_pr(1810, 2)
    assert acts(sweep.tick()) == ["done"]
    assert len(host.spawned) == 1


def test_concurrency_cap_counts_every_live_reviewer(lane):
    github = FakeGitHub(lane)
    second = copy.deepcopy(lane.gateway.pr)
    second["number"] = 1811
    github.extra_pulls = [second]
    sweep, host, _ = make(lane, run=False, github=github, max_running=1)
    actions = sweep.tick()
    assert acts(actions, 1810) == ["launch"] and acts(actions, 1811) == ["queued"]


# ---- 限流退避 ----

T0 = datetime(2026, 11, 9, 4, 30, tzinfo=timezone.utc).timestamp()


def finished_run(lane, name, ended, *, rate_limited=True, verdict=None, reviews=True):
    """另一个 PR 的已完结审查 run（不与 1810 的 status 混淆）：opus 回执按需记 failure_code=rate_limited。"""
    folder = lane.state_root / "runs" / f"r1150335160-p9{name}-x-a1"
    for model in MODELS:
        (folder / model).mkdir(parents=True)
        limited = rate_limited and model == MODELS[-1]
        (folder / model / "receipt.json").write_text(json.dumps(
            {"status": "failed" if limited else "completed", **({"failure_code": "rate_limited"} if limited else {})}))
    verdict = verdict or ("FAILED" if rate_limited else "PASS")
    outcome = folder / "outcome.json"
    outcome.write_text(json.dumps({"run_id": f"run-{name}", "verdict": verdict,
                                   "reviews": [{"model": m} for m in MODELS] if reviews else []}))
    os.utime(outcome, (ended, ended))


def test_two_rate_limited_runs_hold_new_reviews_for_30_minutes_with_one_log_line(lane, capsys):
    github = FakeGitHub(lane)
    second = copy.deepcopy(lane.gateway.pr)
    second["number"] = 1811
    github.extra_pulls = [second]
    clock = {"t": T0}
    sweep, host, _ = make(lane, run=False, github=github, now=lambda: datetime.fromtimestamp(clock["t"], timezone.utc))
    finished_run(lane, "01", T0 - 600)
    finished_run(lane, "02", T0 - 300)
    actions = sweep.tick()
    assert acts(actions, 1810) == acts(actions, 1811) == ["review-backoff"] and host.spawned == []
    module.report(actions, "review-sweep ")
    lines = capsys.readouterr().out.splitlines()
    assert len(lines) == 1 and lines[0].startswith('review-sweep {"action": "rate-limit-backoff"')
    logged = json.loads(lines[0].removeprefix("review-sweep "))
    assert logged["runs"] == ["run-02", "run-01"] and logged["held"] == [1810, 1811]
    assert logged["until"] == datetime.fromtimestamp(T0 - 300 + 1800, timezone.utc).isoformat()
    clock["t"] = T0 - 300 + 1799
    assert acts(sweep.tick(), 1810) == ["review-backoff"] and host.spawned == []
    clock["t"] = T0 - 300 + 1800  # 自最后一个限流 run 完结满 30 分钟：解除
    actions = sweep.tick()
    assert acts(actions, 1810) == ["launch"] and not any(a["action"] == "rate-limit-backoff" for a in actions)
    assert [s[0] for s in host.spawned] == [1810, 1811]


@pytest.mark.parametrize("history", ["one-limited", "latest-ok", "only-one-run"])
def test_backoff_needs_the_last_two_completed_runs_both_rate_limited(lane, history):
    sweep, host, _ = make(lane, run=False, now=lambda: datetime.fromtimestamp(T0, timezone.utc))
    if history == "one-limited":
        finished_run(lane, "01", T0 - 600, rate_limited=False)
        finished_run(lane, "02", T0 - 300)
    elif history == "latest-ok":
        finished_run(lane, "01", T0 - 900)
        finished_run(lane, "02", T0 - 600)
        finished_run(lane, "03", T0 - 300, rate_limited=False)
    else:
        finished_run(lane, "01", T0 - 300)
    assert acts(sweep.tick()) == ["launch"]


def test_stale_and_reused_runs_are_not_completed_reviews_for_backoff(lane):
    sweep, host, _ = make(lane, run=False, now=lambda: datetime.fromtimestamp(T0, timezone.utc))
    finished_run(lane, "01", T0 - 900)
    finished_run(lane, "02", T0 - 600)
    finished_run(lane, "03", T0 - 300, rate_limited=False, verdict="STALE")
    finished_run(lane, "04", T0 - 200, rate_limited=False, reviews=False)  # 沿用 PASS：没派模型
    assert acts(sweep.tick()) == ["review-backoff"] and host.spawned == []


def test_merges_and_withdrawals_continue_during_rate_limit_backoff(lane):
    github = FakeGitHub(lane)
    head = lane.gateway.pr["head"]["sha"]
    gated = copy.deepcopy(lane.gateway.pr)
    gated["number"] = 1811
    github.extra_pulls = [gated]
    github.files[1811] = [{"filename": ".env", "status": "modified", "changes": 1}]
    github.states[1811] = {"auto_merge": True}
    sweep, host, _ = make(lane, run=False, github=github, auto_merge=True,
                          now=lambda: datetime.fromtimestamp(T0, timezone.utc))
    green(github, head)
    seed_published_pass(lane, 1810, head, ended=T0 - 900, github=github)
    finished_run(lane, "01", T0 - 600)
    finished_run(lane, "02", T0 - 300)
    actions = sweep.tick()
    assert any(a["action"] == "rate-limit-backoff" for a in actions) and host.spawned == []
    assert "merged" in acts(actions, 1810) and "needs-human-confirm" in acts(actions, 1811)
    assert github.calls == [("merge", 1810, head), ("disable", 1811)]


@pytest.mark.parametrize("change", ["draft", "foreign", "stale"])
def test_drafts_foreign_and_stale_pulls_are_not_reviewed(lane, change):
    if change == "draft":
        lane.gateway.pr["draft"] = True
    elif change == "foreign":
        lane.gateway.pr["head"]["repo"]["id"] = 1
    else:
        lane.gateway.pr["updated_at"] = "2026-01-01T00:00:00Z"
    sweep, host, _ = make(lane, now=lambda: datetime(2026, 11, 7, tzinfo=timezone.utc))
    assert acts(sweep.tick()) == [{"draft": "draft", "foreign": "foreign-head", "stale": "stale-pr"}[change]]
    assert host.spawned == []


def test_missing_objects_wait_for_owner_sync(lane):
    lane.gateway.pr["head"]["sha"] = "f" * 40
    synced = []
    sweep, host, _ = make(lane)
    assert acts(sweep.tick()) == ["needs-source-sync"]
    sweep.sync = lambda number, base, head: synced.append((number, base, head))
    assert acts(sweep.tick()) == ["needs-source-sync"] and synced and host.spawned == []


def test_reviewer_identity_rejects_other_prs_zombies_and_unrelated_commands():
    command = " ".join(module.run_review_command(5, 1, "a" * 40, "/k")[1:])
    assert reviewing([(42, 42, "S", command)]) == {5}
    assert reviewing([(42, 42, "Z", command)]) == set()
    assert reviewing([(42, 42, "S", command.replace("--pr 5 ", "--pr 50 "))]) == {50}
    assert reviewing([(42, 42, "S", "-m pilot1742.external_review review-pr --pr 7 --attempt 1")]) == {7}
    assert reviewing([(42, 42, "S", "vim notes.txt")]) == set()


def test_run_review_refuses_when_head_moved(monkeypatch):
    """F5：子进程绑定决策时的 head；head 已变就不审（不登记、不派模型）。"""
    called = []
    monkeypatch.setattr("pilot1742.external_review.main", lambda argv: called.append(argv) or 0)
    class GitHub:
        def pr(self, number):
            return {"head": "b" * 40}
    assert module.run_review(["--pr", "5", "--attempt", "1", "--expect-head", "a" * 40, "--private-key", "/k"],
                             GitHub()) == 3
    assert called == []
    assert module.run_review(["--pr", "5", "--attempt", "1", "--expect-head", "b" * 40, "--private-key", "/k"],
                             GitHub()) == 0
    assert called == [["review-pr", "--pr", "5", "--attempt", "1", "--expect-head", "b" * 40, "--private-key", "/k"]]


def test_behind_head_is_caught_up_before_review(lane):
    """F4：启用合入时，落后的 PR 先追平、再审新 head，不审一个合入前必然被替换的 head。"""
    github = FakeGitHub(lane)
    github.states[1810] = {"mergeable_state": "behind"}
    sweep, host, _ = make(lane, github=github, auto_merge=True)
    actions = sweep.tick()
    assert acts(actions) == ["behind-awaiting-update", "update-branch"] and host.spawned == []
    assert github.calls == [("update", 1810, lane.gateway.pr["head"]["sha"])]


# ---- 合入 ----

def test_no_merge_unless_ci_ok_is_required(lane):
    github = FakeGitHub(lane, required=(REVIEW_CONTEXT,))
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    green(github, lane.gateway.pr["head"]["sha"])
    actions = sweep.tick()
    assert any(a["action"] == "auto-merge-unsafe" for a in actions)
    assert not [c for c in github.calls if c[0] == "merge"]


def test_merges_only_exact_head_with_review_ci_ok_and_devskim_green(lane):
    """F1：不预挂 auto-merge；精确 head 三项全绿、清单可判定且非人工确认类时，带 sha 直接合入。"""
    github = FakeGitHub(lane)
    head = lane.gateway.pr["head"]["sha"]
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    green(github, head, DevSkim="pending")
    assert "waiting" in acts(sweep.tick())
    assert github.calls == []
    green(github, head)
    assert "merged" in acts(sweep.tick())
    assert github.calls == [("merge", 1810, head)]


def test_moved_head_is_not_merged(lane):
    github = FakeGitHub(lane)
    github.states[1810] = {"head": "0" * 40}
    green(github, "0" * 40)
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    assert "head-moved" in acts(sweep.tick()) and github.calls == []


@pytest.mark.parametrize(("path", "category"), [
    ("rust/src/bin/x_execution_session.rs", "live-trading-or-funds"),   # 用户原例：下单逻辑
    ("rust/src/economic_session/book.rs", "live-trading-or-funds"),     # 账本
    ("trading_system/config/broker_config.py", "live-trading-or-funds"),  # F3：IBKR/Hyperliquid 实盘配置
    ("analysis/buy_28316_warrant.py", "live-trading-or-funds"),         # F3：TWS 7496 下单脚本
    ("trading_system/live/runner.py", "live-trading-or-funds"),
    ("deploy/.env.production", "secrets-or-credentials"),
    ("keys/newchanlun-app.pem", "secrets-or-credentials"),
    ("config/credentials.json", "secrets-or-credentials"),
])
def test_human_gated_pr_is_never_merged_and_armed_auto_merge_is_withdrawn(lane, path, category):
    github = FakeGitHub(lane)
    head = lane.gateway.pr["head"]["sha"]
    github.states[1810] = {"auto_merge": True, "changed_files": 2}
    github.files[1810] = [{"filename": ".sandcastle/a.py", "status": "modified", "changes": 1},
                          {"filename": path, "status": "modified", "changes": 1}]
    green(github, head)
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    result = next(a for a in sweep.tick() if a["action"] == "needs-human-confirm")
    assert result["gated"] == {category: [path]}
    assert github.calls == [("disable", 1810)]


@pytest.mark.parametrize("path", [
    ".sandcastle/deepagents-pilot/pilot1742/external_review.py", ".sandcastle/codex-child.ts",
    "docs/adr/0061-x.md", ".github/copilot-instructions.md", ".github/PULL_REQUEST_TEMPLATE.md",
    "topological-computation/frontend/src/tokens.ts", "rust/src/diagnostic_fill.rs", "docs/ci_secrets.md",
    "src/newchan/data_ibkr.py", "rust/src/bin/s_structure_session.rs", "analysis/some_research.py"])
def test_ordinary_code_and_docs_are_not_human_gated(path):
    assert human_gated([path]) == {}


def test_truncated_file_list_falls_back_to_exact_local_diff(lane):
    """F2：接口清单达到 3000 上限或与 changed_files 不符时不放行；用本地精确 diff 看到排在后面的人工确认类文件。"""
    (lane.source / "trading_system" / "live").mkdir(parents=True)
    (lane.source / "trading_system" / "live" / "runner.py").write_text("ORDER = 1\n")
    git(lane.source, "add", ".")
    git(lane.source, "commit", "-qm", "touch live runner")
    head = git(lane.source, "rev-parse", "HEAD")
    lane.gateway.pr["head"]["sha"] = head
    github = FakeGitHub(lane)
    github.states[1810] = {"changed_files": 3001}
    github.files[1810] = [{"filename": f".chanlun/review-results/a/f{i:05d}.json", "status": "removed", "changes": 1}
                          for i in range(3000)]
    green(github, head)
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    result = next(a for a in sweep.tick() if a.get("pr") == 1810 and a["action"] == "needs-human-confirm")
    assert "trading_system/live/runner.py" in result["gated"]["live-trading-or-funds"]
    assert not [c for c in github.calls if c[0] == "merge"]


def test_incomplete_file_list_without_local_objects_is_evidence_insufficient(lane):
    github = FakeGitHub(lane)
    github.states[1810] = {"changed_files": 3001, "base": "e" * 40, "auto_merge": True}
    github.files[1810] = [{"filename": f"x/{i}", "status": "added", "changes": 1} for i in range(3000)]
    green(github, lane.gateway.pr["head"]["sha"])
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    result = next(a for a in sweep.tick() if a["action"] == "evidence-insufficient")
    assert "文件清单不全" in result["reason"]
    assert github.calls == [("disable", 1810)]  # 不合入；挂着的 auto-merge 撤掉；不升级成人工确认


def test_one_prs_failure_does_not_stop_others(lane):
    """F1：单个 PR 的异常隔离，不中止其他 PR 的处理。"""
    github = FakeGitHub(lane)
    other = copy.deepcopy(lane.gateway.pr)
    other["number"] = 1805
    github.extra_pulls = [other]
    github.fail[1805] = {"pr"}
    head = lane.gateway.pr["head"]["sha"]
    green(github, head)
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    actions = sweep.tick()
    assert acts(actions, 1805) == ["error", "evidence-insufficient"]   # 状态读不到：失败关闭
    assert ("disable", 1805) in github.calls
    assert "merged" in acts(actions, 1810)


def test_main_loop_survives_tick_errors(monkeypatch, capsys):
    """F1b：整轮失败只记下，循环不退出。"""
    ticks = []
    class Boom(Sweep):
        def __init__(self, *args, **kwargs):
            pass
        def tick(self):
            ticks.append(1)
            if len(ticks) == 1:
                raise KeyError("files")
            raise SystemExit(0)  # 第二轮到达即说明循环活下来了
    monkeypatch.setattr(module, "Sweep", Boom)
    monkeypatch.setattr(module.time, "sleep", lambda s: None)
    with pytest.raises(SystemExit):
        module.main(["--private-key", "/k", "--loop", "180"])
    assert len(ticks) == 2 and "tick-error" in capsys.readouterr().out


def test_behind_pr_with_failed_or_inflight_review_is_not_caught_up(lane):
    github = FakeGitHub(lane)
    github.states[1810] = {"mergeable_state": "behind"}
    github.checks_by_head[lane.gateway.pr["head"]["sha"]] = {REVIEW_CONTEXT: "failure"}
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    assert "behind-waiting" in acts(sweep.tick()) and github.calls == []


def test_sweep_carries_no_app_identity_and_uses_shared_repo():
    """F8：sweep 不构造 App 身份（审查身份归 external_review）；仓库名取共享的 workunit.REPO。"""
    from pathlib import Path

    from pilot1742 import workunit
    source = Path(module.__file__).read_text()
    assert "AppIdentity" not in source and "175617978" not in source and "179444545" not in source
    assert module.GhCli().repository == workunit.REPO


@pytest.mark.skipif(not hasattr(_external_review, "_advance_main"), reason="需要 #1913 的补丁沿用与 _advance_main")
def test_main_advance_then_catch_up_costs_no_extra_model_calls(lane, env):
    """组合（独审 test_zz_1939_x_1913）：审过 → main 前进（不重审同 head）→ 先追平 → 新 head 按补丁沿用，模型只调用一轮。"""
    github = FakeGitHub(lane)
    sweep, host, _ = make(lane, github=github, auto_merge=True)
    assert "launch" in acts(sweep.tick())
    first = lane.gateway.pr["head"]["sha"]
    green(github, first, **{"ci-ok": "pending"})
    launches = (lane.state_root / "runs" / "launches").read_text()
    _external_review._advance_main(lane, env)            # main 前进且 PR 追平出新 head（模拟 update-branch 落地）
    caught_up = lane.gateway.pr["head"]["sha"]
    lane.gateway.pr["head"]["sha"] = first               # update 落地前：PR 仍是旧 head，落后
    github.states[1810] = {"mergeable_state": "behind"}
    actions = sweep.tick()
    assert acts(actions) == ["done", "update-branch"]    # 不重审旧 head；先追平
    lane.gateway.pr["head"]["sha"] = caught_up
    github.states[1810] = {"mergeable_state": "clean"}
    actions = sweep.tick()
    assert "launch" in acts(actions)
    assert (lane.state_root / "runs" / "launches").read_text() == launches   # 新 head 沿用，不再调用模型
    # 目录名以 base 开头，按名字排序取 [-1] 是随机的；按 head 找追平后的那个 run
    assert next(r for r in lane.status(1810) if r["target"]["head_sha"] == caught_up)["outcome"].get("reused_from")


# ---- 第二轮独审（d0fa06f9）I1/I2 与 Nit ----

def _advance_main_mid_flight(lane):
    git(lane.source, "checkout", "-q", "-b", "main-moved", lane.gateway.pr["base"]["sha"])
    (lane.source / "unrelated-moved").write_text("main moved\n")
    git(lane.source, "add", ".")
    git(lane.source, "commit", "-qm", "main moved")
    lane.gateway.pr["base"]["sha"] = git(lane.source, "rev-parse", "HEAD")
    git(lane.source, "checkout", "-q", lane.gateway.pr["head"]["sha"])


def _stale_mid_flight(lane, github, **kwargs):
    """审查进行中 main 前进：终态判 Stale，GitHub 上该 head 停在 pending，strict 下 PR 落后。"""
    sweep, host, _ = make(lane, github=github, **kwargs)
    head = lane.gateway.pr["head"]["sha"]
    lane.gateway.after_write = lambda: lane.gateway.sent == ["pending"] and _advance_main_mid_flight(lane)
    assert "launch" in acts(sweep.tick())
    lane.gateway.after_write = None
    assert lane.gateway.sent == ["pending"] and lane.status(1810)[-1]["outcome"]["verdict"] == "STALE"
    github.checks_by_head[head] = {REVIEW_CONTEXT: "pending", "ci-ok": "success", "DevSkim": "success"}
    github.states[1810] = {"mergeable_state": "behind"}
    return sweep, host, head


def test_stale_mid_flight_behind_pr_is_caught_up_not_deadlocked(lane):
    """I1：GitHub 上停住的 pending 不再挡追平；本地没有在途审查就追平，追平后的新 head 由下一轮重审。"""
    github = FakeGitHub(lane)
    sweep, host, head = _stale_mid_flight(lane, github, auto_merge=True)
    assert acts(sweep.tick()) == ["behind-awaiting-update", "update-branch"]
    assert github.calls == [("update", 1810, head)] and len(host.spawned) == 1


def test_live_local_reviewer_still_blocks_catch_up(lane):
    """I1 反向：本地确有该 PR 的审查进程在跑时，落后也不追平。"""
    github = FakeGitHub(lane)
    github.states[1810] = {"mergeable_state": "behind"}
    sweep, host, _ = make(lane, run=False, github=github, auto_merge=True)
    host.rows.append((4999, 4999, "S", " ".join(module.run_review_command(1810, 1, "a" * 40, "/k")[1:])))
    result = next(a for a in sweep.tick() if a["action"] == "behind-waiting")
    assert result["reviewing"] is True and github.calls == []


BOUND = [{"context": REVIEW_CONTEXT, "app_id": 5486877}, {"context": "ci-ok", "app_id": 15368}]


@pytest.mark.parametrize(("rules", "trusted"), [
    ({"strict": True, "checks": BOUND}, {REVIEW_CONTEXT: 5486877, "ci-ok": 15368}),
    ({"strict": False, "checks": BOUND}, {}),
    ({"strict": True, "checks": [BOUND[0], {"context": "ci-ok", "app_id": None}, {"context": "x", "app_id": -1}]},
     {REVIEW_CONTEXT: 5486877}),
])
@pytest.mark.parametrize("enforce_admins", [True, False])
def test_required_checks_count_only_strict_enforced_and_app_bound(monkeypatch, rules, trusted, enforce_admins):
    """I2：strict 关着一个都不算（会拿旧 base 上的结论合入）；enforce_admins 关着也不算（管理员身份可绕过保护）；
    没绑定来源 app 的检查谁都能伪造，不算。"""
    cli = module.GhCli("Newchanlun/NewChanlun")
    protection = {"required_status_checks": rules, "enforce_admins": {"enabled": enforce_admins}}
    calls = []
    monkeypatch.setattr(cli, "_gh", lambda *args: calls.append(args) or json.dumps(protection))
    assert cli.required_checks() == (trusted if enforce_admins else {})
    assert calls == [("api", "repos/Newchanlun/NewChanlun/branches/main/protection")]


def test_child_dying_before_registration_backs_off(lane):
    """Nit 2：子进程登记前就退出，同一 attempt 退避一段时间再派，不每轮派一个必死的子进程。"""
    sweep, host, _ = make(lane, run=False)
    assert acts(sweep.tick()) == ["launch"]
    host.rows.clear()  # 子进程没登记就退出
    assert acts(sweep.tick()) == ["launch-backoff"] and len(host.spawned) == 1
    for marker in (lane.state_root / "sweep").glob("*.launched"):
        old = marker.stat().st_mtime - module.LAUNCH_BACKOFF_SECONDS - 1
        os.utime(marker, (old, old))
    assert acts(sweep.tick()) == ["launch"] and len(host.spawned) == 2


@pytest.mark.parametrize("loop", ["60", "-5", "nan", "inf"])
def test_loop_interval_must_respect_api_rate_limit(loop):
    """r3 Nit 2：每轮每个 PR 约 4 次读接口；循环间隔低于 3 分钟会超过 GitHub 每小时 5000 次的核心限额。
    负数不得被当成单轮，nan 不得混过校验到 sleep 才崩；inf 会让循环永不再跑，同样拒绝。"""
    with pytest.raises(SystemExit):
        module.main(["--private-key", "/k", "--loop", loop])


@pytest.mark.parametrize("path", ["deploy/.envrc", ".netrc", "web/.npmrc", "home/.ssh/id_ed25519", "id_rsa",
                                  "keys/AuthKey_ABC.p8"])
def test_more_credential_files_are_human_gated(path):
    assert human_gated([path]) == {"secrets-or-credentials": [path]}


# ---- 人工确认只剩两类（用户 2026-11-07、11-08 裁定：CI 与分支保护配置不再要人工确认） ----

CI_ONLY = [".github/workflows/ci.yml", ".github/workflows/devskim.yml", ".github/actions/setup/action.yml",
           ".github/scripts/ci_plan.py", ".github/devskim-baseline.json", ".github/devskim-reviewed-1488.json",
           ".github/ci-manifest.txt", "scripts/devskim_sarif_gate.sh", "scripts/devskim_reviewed_false_positives.py"]


@pytest.mark.parametrize("path", CI_ONLY)
def test_ci_only_pr_auto_merges(lane, path):
    """负控（在 #1939 的 main 上失败：那里这些路径报 needs-human-confirm）：只改 CI 或 DevSkim 配置的 PR，
    精确 head 双门全绿时和普通代码一样带 sha 合入，不撤 auto-merge，不交人工确认。"""
    github = FakeGitHub(lane)
    head = lane.gateway.pr["head"]["sha"]
    github.files[1810] = [{"filename": path, "status": "modified", "changes": 3}]
    green(github, head)
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    actions = acts(sweep.tick())
    assert "needs-human-confirm" not in actions and "merged" in actions
    assert github.calls == [("merge", 1810, head)]
    assert human_gated([path]) == {}


def test_ci_change_next_to_live_funds_or_credentials_still_blocks(lane):
    """CI 不再拦，但同一 PR 里夹带的另两类照样拦，且只列这两类。"""
    github = FakeGitHub(lane)
    github.states[1810] = {"changed_files": 3, "auto_merge": True}
    github.files[1810] = [{"filename": p, "status": "modified", "changes": 1}
                          for p in (".github/workflows/ci.yml", "rust/src/trading/order.rs", "deploy/.env")]
    green(github, lane.gateway.pr["head"]["sha"])
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    result = next(a for a in sweep.tick() if a["action"] == "needs-human-confirm")
    assert result["gated"] == {"live-trading-or-funds": ["rust/src/trading/order.rs"],
                               "secrets-or-credentials": ["deploy/.env"]}
    assert github.calls == [("disable", 1810)]


def test_only_two_categories_remain():
    assert set(module.HUMAN_GATED) == {"live-trading-or-funds", "secrets-or-credentials"}


# ---- 只给队首追平（CI 节流） ----

def _more_pulls(lane, github, numbers):
    """同仓的其他 PR，各有自己的 head（f"{号码:040d}"），检查结论互不串。"""
    for number in numbers:
        other = copy.deepcopy(lane.gateway.pr)
        other["number"] = number
        other["head"]["sha"] = f"{number:040d}"
        github.extra_pulls.append(other)


def updates(github):
    return [c for c in github.calls if c[0] == "update"]


def test_only_queue_head_is_caught_up(lane):
    """三个落后的 PR：只追平号码最小的那个；队首追平后在等 CI（不落后）时，后面的仍不追平。"""
    github = FakeGitHub(lane)
    _more_pulls(lane, github, [1811, 1812])
    head = lane.gateway.pr["head"]["sha"]
    for number in (1810, 1811, 1812):
        github.states[number] = {"mergeable_state": "behind"}
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    actions = sweep.tick()
    assert updates(github) == [("update", 1810, head)]
    assert acts(actions, 1811)[-1] == "behind-waiting" and acts(actions, 1812)[-1] == "behind-waiting"
    github.calls.clear()
    github.states[1810] = {"mergeable_state": "blocked"}  # 队首已追平，CI 在跑
    actions = sweep.tick()
    assert updates(github) == []
    assert next(a for a in actions if a.get("pr") == 1810 and a["action"] == "waiting")["queue_head"] is True


@pytest.mark.parametrize("stuck", ["review-failure", "dirty", "ci-failure", "needs-operator"])
def test_stuck_pr_does_not_hold_the_queue_head(lane, stuck):
    """队首卡住（独审已判失败、冲突、不落后却 CI 失败、审查要操作员处理）时，下一个落后的 PR 接替队首被追平。"""
    github = FakeGitHub(lane)
    _more_pulls(lane, github, [1811])
    head = lane.gateway.pr["head"]["sha"]
    github.states[1811] = {"mergeable_state": "behind"}
    github.states[1810] = {"mergeable_state": {"review-failure": "behind", "dirty": "dirty"}.get(stuck, "blocked")}
    if stuck == "review-failure":
        github.checks_by_head[head] = {REVIEW_CONTEXT: "failure"}
    elif stuck == "ci-failure":
        github.checks_by_head[head] = {"ci-ok": "failure"}
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    if stuck == "needs-operator":
        sweep.decide = lambda pr, *rest: (("needs-operator", None) if pr["number"] == 1810
                                          else ("behind-awaiting-update", None))
    sweep.tick()
    assert updates(github) == [("update", 1811, f"{1811:040d}")]


def test_never_merges_without_both_required_checks_green_on_exact_head(lane):
    github = FakeGitHub(lane)
    head = lane.gateway.pr["head"]["sha"]
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    for missing in ({"ci-ok": "pending"}, {"ci-ok": None}, {REVIEW_CONTEXT: "pending"},
                    {REVIEW_CONTEXT: None}):
        green(github, head, **missing)
        github.checks_by_head[head] = {k: v for k, v in github.checks_by_head[head].items() if v is not None}
        assert "merged" not in acts(sweep.tick())
    del github.checks_by_head[head]
    green(github, "9" * 40)  # 别的 head 全绿不算
    assert "merged" not in acts(sweep.tick()) and github.calls == []


# ---- executor serve 每轮钩子 ----

class Clock:
    def __init__(self):
        self.now = 1_000_000.0

    def __call__(self):
        return self.now


def _counting(sweep):
    ticks = []
    original = sweep.tick
    def tick():
        ticks.append(1)
        return original()
    sweep.tick = tick
    return ticks


def test_serve_round_runs_one_sweep_per_round_and_logs_one_line_per_action(lane, capsys):
    clock = Clock()
    github = FakeGitHub(lane)
    green(github, lane.gateway.pr["head"]["sha"])
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    ticks = _counting(sweep)
    hook = ServeRound(sweep, clock=clock)
    logged = []
    for _ in range(3):
        actions = hook()
        assert actions is not None
        logged += [a for a in actions if a["action"] not in module.QUIET]
        clock.now += module.MIN_LOOP_SECONDS
    assert len(ticks) == 3
    lines = capsys.readouterr().out.splitlines()
    assert [json.loads(line.removeprefix("review-sweep ")) for line in lines] == logged
    assert all(line.startswith("review-sweep {") for line in lines) and "merged" in [a["action"] for a in logged]


def test_serve_round_respects_interval_across_restarts(lane):
    """serve 每 60 秒一轮、launchd 还会重启进程：两次 sweep 至少相隔 MIN_LOOP_SECONDS，时间记在磁盘上。"""
    clock = Clock()
    sweep, _, _ = make(lane, run=False)
    ticks = _counting(sweep)
    assert ServeRound(sweep, clock=clock)() is not None
    clock.now += 60
    assert ServeRound(sweep, clock=clock)() is None   # 新进程、同一状态目录：未到间隔，不跑
    clock.now += module.MIN_LOOP_SECONDS
    assert ServeRound(sweep, clock=clock)() is not None
    assert len(ticks) == 2


@pytest.mark.parametrize(("broken", "source"), [("open_pulls", "github open pulls"),
                                                 ("rows", "host process table")])
def test_serve_round_survives_unreadable_source_and_names_it(lane, capsys, broken, source):
    import subprocess
    clock = Clock()
    github = FakeGitHub(lane)
    sweep, host, _ = make(lane, github=github, auto_merge=True)
    healthy = getattr(github if broken == "open_pulls" else sweep, broken)
    def boom():
        raise subprocess.CalledProcessError(1, ["gh", "api"], stderr="HTTP 502")
    setattr(github if broken == "open_pulls" else sweep, broken, boom)
    hook = ServeRound(sweep, clock=clock)
    assert hook() is None                              # 不抛出：serve 循环照常
    line = json.loads(capsys.readouterr().out.strip().removeprefix("review-sweep "))
    assert line["action"] == "round-skipped" and line["unreadable"] == source
    assert host.spawned == [] and github.calls == []   # 读不到就什么都不做
    setattr(github if broken == "open_pulls" else sweep, broken, healthy)
    clock.now += module.MIN_LOOP_SECONDS
    assert hook() is not None and host.spawned        # 源恢复后下一轮照常派审


def test_serve_round_hook_is_single_flight_with_sync(tmp_path):
    """serve 的钩子：代码默认 HOST 同时只跑一个审查（reviewing 也认操作员手动起的 review-pr），并注入补对象的 sync；
    上限由 --review-sweep-max-running 传入。"""
    hook = module.serve_round(tmp_path / "k.pem", auto_merge=True)
    assert hook.sweep.max_running == 1 and hook.sweep.auto_merge is True and hook.sweep.sync is not None
    assert module.serve_round(tmp_path / "k.pem", max_running=3).sweep.max_running == 3
    assert module.serve_round(tmp_path / "k.pem", auto_merge=False).sweep.auto_merge is False


def test_manual_review_pr_on_host_holds_the_single_flight(lane):
    github = FakeGitHub(lane)
    _more_pulls(lane, github, [1811])
    sweep, host, _ = make(lane, run=False, github=github, max_running=1)
    host.rows.append((7, 7, "S", "python -m pilot1742.external_review review-pr --pr 1999 --attempt 1 --private-key x"))
    actions = sweep.tick()
    assert acts(actions, 1810) == ["queued"] and acts(actions, 1811) == ["queued"] and host.spawned == []


def _same_head_pulls(lane, github, numbers):
    """同仓、同 head 的其他 PR（对象都在本机库里，可直接派审）。"""
    for number in numbers:
        other = copy.deepcopy(lane.gateway.pr)
        other["number"] = number
        github.extra_pulls.append(other)


def test_concurrent_cap_launches_at_most_n_and_never_twice_for_one_pr(lane):
    """max_running=3：一轮最多派 3 个；下一轮在跑的报 running、不重派，其余仍排队，同一 PR 始终至多一个进程。"""
    github = FakeGitHub(lane)
    _same_head_pulls(lane, github, [1811, 1812, 1813, 1814])
    sweep, host, _ = make(lane, run=False, github=github, max_running=3)
    first = sweep.tick()
    assert [a["pr"] for a in first if a["action"] == "launch"] == [1810, 1811, 1812]
    assert [a["pr"] for a in first if a["action"] == "queued"] == [1813, 1814]
    second = sweep.tick()
    assert [a["pr"] for a in second if a["action"] == "running"] == [1810, 1811, 1812]
    assert [a["pr"] for a in second if a["action"] == "queued"] == [1813, 1814]
    assert [number for number, _, _ in host.spawned] == [1810, 1811, 1812]
    host.rows = [row for row in host.rows if " --pr 1811 " not in row[3] + " "]  # 1811 审完退出：让出一个名额
    third = sweep.tick()
    assert acts(third, 1813) == ["launch"] and acts(third, 1814) == ["queued"]
    assert len({number for number, _, _ in host.spawned}) == len(host.spawned) == 4


def test_concurrent_cap_counts_manual_review_pr(lane):
    github = FakeGitHub(lane)
    _same_head_pulls(lane, github, [1811, 1812])
    sweep, host, _ = make(lane, run=False, github=github, max_running=3)
    host.rows.append((7, 7, "S", "python -m pilot1742.external_review review-pr --pr 1999 --attempt 1 --private-key x"))
    actions = sweep.tick()
    assert [a["pr"] for a in actions if a["action"] == "launch"] == [1810, 1811]
    assert acts(actions, 1812) == ["queued"]


def test_concurrent_cap_counts_processes_not_prs(lane):
    """并发上限按审查进程数算（kimi 审 aa117154）：同一 PR 的两个手动 review-pr（不同 attempt）占两个名额。"""
    github = FakeGitHub(lane)
    _same_head_pulls(lane, github, [1811, 1812])
    sweep, host, _ = make(lane, run=False, github=github, max_running=3)
    host.rows.append((7, 7, "S", "python -m pilot1742.external_review review-pr --pr 1999 --attempt 1 --private-key x"))
    host.rows.append((8, 8, "S", "python -m pilot1742.external_review review-pr --pr 1999 --attempt 2 --private-key x"))
    actions = sweep.tick()
    assert [a["pr"] for a in actions if a["action"] == "launch"] == [1810]
    assert acts(actions, 1811) == ["queued"] and acts(actions, 1812) == ["queued"]


# ---- 派发先后：沿用优先、新推送优先、闲置超 48 小时的垫底 ----

def _ago(hours):
    return (datetime.now(timezone.utc) - module.timedelta(hours=hours)).isoformat()


def _pull_pushed(lane, github, number, hours_ago):
    """同仓 PR，head 是本机库里一个独立的新提交（可直接派审），committer 时间记为 hours_ago 小时前。"""
    restore = git(lane.source, "rev-parse", "HEAD")
    git(lane.source, "checkout", "-q", "--detach", lane.gateway.pr["head"]["sha"])
    (lane.source / f"pr-{number}").write_text(f"{number}\n")
    git(lane.source, "add", ".")
    git(lane.source, "commit", "-qm", f"pr {number}")
    head = git(lane.source, "rev-parse", "HEAD")
    git(lane.source, "checkout", "-q", restore)  # controller 身份（SOURCE_REPO 的 HEAD）不变
    other = copy.deepcopy(lane.gateway.pr)
    other["number"], other["head"]["sha"] = number, head
    github.extra_pulls.append(other)
    github.committed[head] = _ago(hours_ago)
    return head


def launched(actions):
    return [a["pr"] for a in actions if a["action"] == "launch"]


@pytest.mark.skipif(not hasattr(_external_review, "_advance_main"), reason="需要 #1913 的补丁沿用与 _advance_main")
def test_reuse_eligible_pr_launches_before_fresh_full_review(lane, env):
    """1810 追平后补丁不变、可沿用已发布的 PASS（约 1 分钟）：排在号码更小、推送更新、要完整双审的 1809 前面。"""
    sweep, _, _ = make(lane)
    assert acts(sweep.tick()) == ["launch"]           # 1810 在旧 head 上完整双审、发布 PASS
    reviewed = lane.gateway.pr["head"]["sha"]
    _external_review._advance_main(lane, env)          # main 前进、PR 追平：新 head，补丁不变
    github = FakeGitHub(lane)
    full = copy.deepcopy(lane.gateway.pr)
    full["number"], full["head"]["sha"] = 1809, reviewed  # 1809 从没审过：完整双审
    github.extra_pulls.append(full)
    github.committed = {reviewed: _ago(1), lane.gateway.pr["head"]["sha"]: _ago(10)}
    sweep, host, _ = make(lane, run=False, github=github, max_running=1)
    actions = sweep.tick()
    assert launched(actions) == [1810] and acts(actions, 1809) == ["queued"]
    assert [a["pr"] for a in actions if a.get("pr")] == [1810, 1809]


def test_fresh_pr_launches_before_old_one(lane):
    """号码大但刚推送的 1811 先于号码小、30 小时前推送的 1810。"""
    github = FakeGitHub(lane)
    github.committed[lane.gateway.pr["head"]["sha"]] = _ago(30)
    _pull_pushed(lane, github, 1811, 1)
    sweep, host, _ = make(lane, run=False, github=github, max_running=1)
    actions = sweep.tick()
    assert launched(actions) == [1811] and acts(actions, 1810) == ["queued"]


def test_pr_idle_over_48h_launches_only_when_nothing_else_is_queued(lane):
    """1810 有新评论（updated_at 新、仍在活动窗）但 72 小时没推送：比它旧的 47 小时 PR 也排在它前面；
    前面的审完、不再排队后它照样被派（不饿死）。"""
    github = FakeGitHub(lane)
    lane.gateway.pr["updated_at"] = datetime.now(timezone.utc).isoformat()
    github.committed[lane.gateway.pr["head"]["sha"]] = _ago(72)
    _pull_pushed(lane, github, 1811, 47)
    sweep, host, _ = make(lane, run=False, github=github, max_running=1)
    actions = sweep.tick()
    assert launched(actions) == [1811] and acts(actions, 1810) == ["queued"]
    assert acts(sweep.tick(), 1810) == ["queued"]    # 1811 还在审：1810 继续等
    github.extra_pulls.clear()                       # 1811 审完合入、不再开放
    host.rows.clear()
    assert launched(sweep.tick()) == [1810]


def test_free_slot_goes_to_stale_pr_in_the_same_round(lane):
    """名额够时 48 小时前的 PR 同一轮就派，只是排在后面。"""
    github = FakeGitHub(lane)
    github.committed[lane.gateway.pr["head"]["sha"]] = _ago(72)
    _pull_pushed(lane, github, 1811, 1)
    sweep, _, _ = make(lane, run=False, github=github, max_running=2)
    assert launched(sweep.tick()) == [1811, 1810]


def test_ordering_keeps_concurrency_cap_and_per_pr_dedup(lane):
    """新顺序下并发上限与单 PR 去重照旧：一轮最多派 max_running 个，在审的报 running、不重派，名额让出才轮到下一个。"""
    github = FakeGitHub(lane)
    github.committed[lane.gateway.pr["head"]["sha"]] = _ago(72)
    _pull_pushed(lane, github, 1811, 5)
    _pull_pushed(lane, github, 1812, 1)
    sweep, host, _ = make(lane, run=False, github=github, max_running=2)
    first = sweep.tick()
    assert launched(first) == [1812, 1811] and acts(first, 1810) == ["queued"]
    second = sweep.tick()
    assert launched(second) == [] and acts(second, 1812) == ["running"] and acts(second, 1811) == ["running"]
    assert acts(second, 1810) == ["queued"]
    host.rows = [row for row in host.rows if " --pr 1812 " not in row[3] + " "]
    third = sweep.tick()
    assert launched(third) == [1810] and acts(third, 1811) == ["running"]
    assert sorted(number for number, _, _ in host.spawned) == [1810, 1811, 1812]


def test_unreadable_commit_time_only_moves_pr_to_the_back(lane):
    """head 提交时间读不到（非超时）：不影响派不派，只排到最后一组。"""
    github = FakeGitHub(lane)
    _pull_pushed(lane, github, 1811, 72)
    first = lane.gateway.pr["head"]["sha"]
    real = github.committed_at
    github.committed_at = lambda head: (_ for _ in ()).throw(RuntimeError("HTTP 404")) if head == first else real(head)
    sweep, _, _ = make(lane, run=False, github=github, max_running=2)
    assert launched(sweep.tick()) == [1811, 1810]


def test_commit_time_timeout_voids_the_round(lane):
    github = FakeGitHub(lane)
    github.committed_at = lambda head: (_ for _ in ()).throw(SourceUnreadable("github (git/commits)", TimeoutError()))
    sweep, host, _ = make(lane, run=False, github=github)
    with pytest.raises(SourceUnreadable):
        sweep.tick()
    assert host.spawned == []


def test_space_admission_refusal_holds_with_concurrency(lane, monkeypatch):
    """并发不绕过准入：子进程在登记前被空间准入拒绝时，不登记 attempt、不写状态；下一轮同一 attempt 退避、不重派。"""
    from pilot1742.external_review import IdentityError
    refused = []

    def no_space(target):
        refused.append(target.pr_number)
        raise IdentityError("空间不足：测试")
    monkeypatch.setattr(lane, "admit_space", no_space)
    host = Host(lane)

    def child(number, attempt, head, log):  # 子进程：review-pr 失败即退出，sweep 只拿到 pid
        host.spawned.append((number, attempt, head))
        with pytest.raises(IdentityError):
            lane.review_pr(number, attempt)
        return 4000 + len(host.spawned)
    sweep = Sweep(FakeGitHub(lane), lane, child, state_root=lane.state_root, rows=lambda: [], max_running=3)
    assert acts(sweep.tick()) == ["launch"]
    assert refused == [1810] and lane.status(1810) == [] and lane.gateway.sent == []
    assert acts(sweep.tick()) == ["launch-backoff"] and len(host.spawned) == 1


def test_fetcher_fills_objects_without_touching_refs(lane, tmp_path):
    """sync 把 main 与 PR head 取进对象库，只写 FETCH_HEAD，不建分支、不动 HEAD。"""
    base, head = lane.gateway.pr["base"]["sha"], lane.gateway.pr["head"]["sha"]
    upstream, fresh = tmp_path / "upstream.git", tmp_path / "host"
    git(tmp_path, "init", "-q", "--bare", str(upstream))
    git(lane.source, "push", "-q", str(upstream), f"{base}:refs/heads/main", f"{head}:refs/pull/1810/head")
    git(tmp_path, "init", "-q", str(fresh))
    module.fetcher(fresh, str(upstream))(1810, base, head)
    for sha in (base, head):
        git(fresh, "cat-file", "-e", f"{sha}^{{commit}}")
    assert git(fresh, "for-each-ref") == ""


class _StopServe(Exception):
    pass


def _fake_serve(monkeypatch, tmp_path, *, rounds):
    from types import SimpleNamespace

    from pilot1742 import executor as cli
    from pilot1742 import queue as queue_module

    class Cutover:
        def __init__(self, *args, **kwargs):
            self.drain_root = tmp_path
        def load(self):
            return None

    class Intake:
        def __init__(self, *args, **kwargs):
            pass
        def once(self, child):
            rounds.append("intake")
            return {}

    client = SimpleNamespace(identity=SimpleNamespace(repository="Newchanlun/NewChanlun"), bot_login="bot[bot]",
                             close=lambda: None)
    monkeypatch.setattr(cli, "CutoverStore", Cutover)
    monkeypatch.setattr(cli, "_client", lambda args: client)
    monkeypatch.setattr(queue_module, "QueueIntake", Intake)
    def sleep(seconds):
        if rounds.count("intake") >= 3:
            raise _StopServe
    monkeypatch.setattr(cli.time, "sleep", sleep)
    return cli, ["--state-root", str(tmp_path / "state"), "serve", "--loop", "--private-key", str(tmp_path / "k.pem")]


def test_executor_serve_runs_one_sweep_round_per_serve_round(monkeypatch, tmp_path):
    rounds, built = [], []
    cli, argv = _fake_serve(monkeypatch, tmp_path, rounds=rounds)
    monkeypatch.setattr(module, "serve_round",
                        lambda key, auto_merge, max_running: built.append((key, auto_merge, max_running))
                        or (lambda: rounds.append("sweep")))
    with pytest.raises(_StopServe):
        cli.main(argv + ["--review-sweep", "--review-sweep-auto-merge", "--review-sweep-max-running", "3"])
    assert rounds == ["sweep", "intake"] * 3                      # 每轮一次，排在派票前
    assert built == [(tmp_path / "k.pem", True, 3)]


def test_executor_serve_without_flag_has_no_sweep(monkeypatch, tmp_path, capsys):
    rounds = []
    cli, argv = _fake_serve(monkeypatch, tmp_path, rounds=rounds)
    monkeypatch.setattr(module, "serve_round", lambda *a, **k: pytest.fail("sweep wired without --review-sweep"))
    with pytest.raises(_StopServe):
        cli.main(argv)
    assert rounds == ["intake"] * 3
    assert "ignored-without-review-sweep" not in capsys.readouterr().out
    assert cli.main(argv + ["--review-sweep", "--review-sweep-max-running", "0"]) == 2


@pytest.mark.parametrize("extra", [["--review-sweep-auto-merge"], ["--review-sweep-max-running", "3"],
                                   ["--review-sweep-max-running", "1"],
                                   ["--review-sweep-auto-merge", "--review-sweep-max-running", "3"]])
def test_sweep_flags_without_review_sweep_are_ignored_with_one_warning(monkeypatch, tmp_path, capsys, extra):
    """关审查只删 --review-sweep、其余 sweep 参数留在 plist 里时：serve 照常派票（不以退出码 2 退出，免得 launchd
    反复重启、派票停摆），不接 sweep，记一行警告点名被忽略的参数。"""
    rounds = []
    cli, argv = _fake_serve(monkeypatch, tmp_path, rounds=rounds)
    monkeypatch.setattr(module, "serve_round", lambda *a, **k: pytest.fail("sweep wired without --review-sweep"))
    with pytest.raises(_StopServe):
        cli.main(argv + extra)
    assert rounds == ["intake"] * 3
    warnings = [json.loads(line.split(" ", 1)[1]) for line in capsys.readouterr().out.splitlines()
                if line.startswith("review-sweep ")]
    assert warnings == [{"action": "ignored-without-review-sweep", "flags": [f for f in extra if f.startswith("--")],
                         "reason": "没有 --review-sweep，这些参数不生效"}]


def test_deployed_executor_plist_turns_sweep_and_auto_merge_on():
    """#1915 合入后 main 的合入不设人工批准，部署模板同时开审查与自动合入；
    代码默认仍关，见 test_auto_merge_is_off_unless_explicitly_enabled。"""
    import plistlib
    from pathlib import Path
    plist = Path(module.__file__).resolve().parents[2] / "launchd" / "com.newchanlun.deepagents-executor.plist"
    args = plistlib.loads(plist.read_bytes())["ProgramArguments"]
    assert args[args.index("serve"):args.index("serve") + 2] == ["serve", "--loop"]
    assert "--review-sweep" in args and "--review-sweep-auto-merge" in args
    assert args[args.index("--review-sweep-max-running") + 1] == "3"


def test_auto_merge_is_off_unless_explicitly_enabled(monkeypatch, tmp_path):
    """代码里默认关：只给 --review-sweep 时 sweep 只派审不合入；合入要显式加 --review-sweep-auto-merge（部署模板已加）。"""
    rounds, built = [], []
    real_serve_round = module.serve_round
    cli, argv = _fake_serve(monkeypatch, tmp_path, rounds=rounds)
    monkeypatch.setattr(module, "serve_round",
                        lambda key, **kw: built.append(kw) or (lambda: rounds.append("sweep")))
    with pytest.raises(_StopServe):
        cli.main(argv + ["--review-sweep"])
    assert built == [{"auto_merge": False, "max_running": 1}]
    assert real_serve_round(tmp_path / "k.pem").sweep.auto_merge is False
    assert module.Sweep(FakeGitHub(None), None, lambda *a: 0).auto_merge is False


# ---- 第二轮独审（9f0876cf，run dbd3c612）：证据读失败一律失败关闭；gh 调用有超时 ----

def _sensitive_armed(lane, github):
    lane.gateway.pr["auto_merge"] = {"merge_method": "merge"}
    github.states[1810] = {"auto_merge": True}
    github.files[1810] = [{"filename": "rust/src/trading/order.rs", "status": "modified", "changes": 1}]
    green(github, lane.gateway.pr["head"]["sha"])


def _raise(*args, **kwargs):
    raise RuntimeError("HTTP 502")


@pytest.mark.parametrize("broken", ["pr_files", "checks", "pr"])
def test_evidence_read_failure_withdraws_native_auto_merge(lane, broken):
    """kimi 高 1：读文件清单、检查或 PR 状态失败时，挂着原生 auto-merge 的 PR 不能靠它绕过 HUMAN_GATED：
    不合入、不追平，并撤掉 auto-merge（PR 状态读不到、不知道挂没挂时照撤）。"""
    github = FakeGitHub(lane)
    _sensitive_armed(lane, github)
    if broken == "pr":
        github.fail[1810] = {"pr"}
    else:
        setattr(github, broken, _raise)
    if broken == "checks":  # 检查在人工确认类判定之后读；读不到时普通 PR 同样失败关闭
        github.files[1810] = [{"filename": "src/x.py", "status": "modified", "changes": 1}]
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    result = next(a for a in sweep.tick() if a.get("pr") == 1810 and a["action"] == "evidence-insufficient")
    assert result["auto_merge_withdrawn"] is True
    assert github.calls == [("disable", 1810)]


def test_required_checks_read_failure_still_withdraws_and_never_merges_or_updates(lane):
    """kimi 高 1 后半：main 必需检查读不到时不再直接返回；照常逐个 PR 判人工确认类并撤原生 auto-merge，
    但谁都不合入、不追平。"""
    github = FakeGitHub(lane)
    _sensitive_armed(lane, github)
    _more_pulls(lane, github, [1811, 1812])
    github.states[1811] = {"mergeable_state": "behind"}
    green(github, f"{1812:040d}")
    github.required_checks = _raise
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    actions = sweep.tick()
    assert any(a["action"] == "evidence-insufficient" and "必需检查" in a["reason"] for a in actions)
    assert github.calls == [("disable", 1810)]


def test_gh_calls_have_a_timeout_and_a_timeout_is_an_unreadable_source(monkeypatch):
    """kimi 高 2：每个 gh 调用带超时；超时转成 SourceUnreadable，写明是哪个接口。"""
    import subprocess
    seen = []
    def run(command, **kwargs):
        seen.append(kwargs.get("timeout"))
        raise subprocess.TimeoutExpired(command, kwargs["timeout"])
    monkeypatch.setattr(module.subprocess, "run", run)
    cli = module.GhCli("Newchanlun/NewChanlun", timeout=7)
    for call in (cli.open_pulls, lambda: cli.pr(5), lambda: cli.checks("a" * 40, BINDINGS), cli.required_checks,
                 lambda: cli.pr_files(5), lambda: cli.merge(5, "a" * 40), lambda: cli.update_branch(5, "a" * 40),
                 lambda: cli.disable_auto_merge(5)):
        with pytest.raises(SourceUnreadable) as caught:
            call()
        assert "timed out after 7s" in str(caught.value) and caught.value.source.startswith("github")
    assert seen and all(t == 7 for t in seen)
    assert module.GhCli().timeout == module.GH_TIMEOUT_SECONDS > 0


@pytest.mark.parametrize("where", ["pr", "checks", "required_checks"])
def test_timeout_mid_round_skips_the_round_without_merging(lane, capsys, where):
    """超时发生在本轮中途：整轮作废、记一行写明哪个源，不合入；serve 钩子不抛出，下一轮照常。"""
    clock = Clock()
    github = FakeGitHub(lane)
    green(github, lane.gateway.pr["head"]["sha"])
    def hang(*args, **kwargs):
        raise SourceUnreadable(f"github ({where}) timed out after 60s", TimeoutError())
    healthy = getattr(github, where)
    setattr(github, where, hang)
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    hook = ServeRound(sweep, clock=clock)
    assert hook() is None
    line = json.loads(capsys.readouterr().out.strip().splitlines()[-1].removeprefix("review-sweep "))
    assert line["action"] == "round-skipped" and where in line["unreadable"]
    assert not [c for c in github.calls if c[0] == "merge"]
    setattr(github, where, healthy)
    clock.now += module.MIN_LOOP_SECONDS
    assert "merged" in [a["action"] for a in hook()]


def test_green_but_unmergeable_pr_does_not_hold_the_queue_head(lane, monkeypatch):
    """opus 低：不落后、远端三项全绿却停在 blocked（main 另有未满足的规则）的 PR 不占队首，
    即使本地只有旧合同 PASS（当前合同未就绪）也不得卡住后续落后 PR 追平。"""
    github = FakeGitHub(lane)
    _more_pulls(lane, github, [1811])
    github.states[1810] = {"mergeable_state": "blocked"}
    github.states[1811] = {"mergeable_state": "behind"}
    head = lane.gateway.pr["head"]["sha"]
    with monkeypatch.context() as legacy:
        _external_review._use_contract(legacy, _external_review.LEGACY_MODELS, _external_review.LEGACY_POLICY, context=_external_review.LEGACY_CONTEXT)
        a1 = lane.review_pr(1810, 1)
    green(github, head)
    github.review_descriptions[head] = a1["publication"]["description"]
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    actions = sweep.tick()
    assert updates(github) == [("update", 1811, f"{1811:040d}")]
    waiting = next(a for a in actions if a.get("pr") == 1810 and a["action"] == "waiting")
    assert waiting["queue_head"] is False and waiting["review_ready"] is False


def test_failed_fetch_is_tried_once_per_round(lane):
    """opus 低：fetch 每次最多 FETCH_TIMEOUT_SECONDS；一轮里失败一次后其余 PR 不再 fetch，超时不逐个累加。"""
    github = FakeGitHub(lane)
    _more_pulls(lane, github, [1811])
    lane.gateway.pr["head"]["sha"] = "e" * 40
    github.extra_pulls[0]["head"]["sha"] = "d" * 40
    fetches = []
    def sync(number, base, head):
        fetches.append(number)
        raise RuntimeError("fetch timed out")
    sweep, _, _ = make(lane, run=False, github=github, sync=sync)
    actions = sweep.tick()
    assert fetches == [1810]
    assert acts(actions, 1810) == ["source-unreadable"] and acts(actions, 1811) == ["source-unreadable"]
    assert next(a for a in actions if a.get("pr") == 1810)["unreadable"].endswith("main pull/1810/head")
    sweep.tick()
    assert fetches == [1810, 1810]                      # 下一轮重新试


# ---- 第三轮独审（0225a3e6，run 15477252）：超时也要撤原生 auto-merge；中止前的动作照常写日志 ----

def _hang(*args, **kwargs):
    raise SourceUnreadable("github (repos/x) timed out after 60s", TimeoutError())


def _armed_sensitive_and_green_neighbour(lane, github):
    """1810 触及实盘交易且挂着原生 auto-merge（开放 PR 列表里就带着 auto_merge 字段）；1805 是可合入的普通 PR。"""
    lane.gateway.pr["auto_merge"] = {"merge_method": "merge"}
    _sensitive_armed(lane, github)
    _more_pulls(lane, github, [1805])
    github.extra_pulls[0]["auto_merge"] = None
    green(github, f"{1805:040d}")


@pytest.mark.parametrize("where", ["pr", "pr_files", "checks", "required_checks"])
def test_timeout_withdraws_native_auto_merge_and_merges_nothing(lane, capsys, where):
    """kimi 阻断：gh 超时也不能留下原生 auto-merge 的旁路。超时后凡没能确认不触及两类、又挂着（或不知道挂没挂）
    auto-merge 的 PR 都尽力撤掉并记一行；本轮一个 PR 也不合入（读阶段超时发生在任何写之前）。"""
    github = FakeGitHub(lane)
    _armed_sensitive_and_green_neighbour(lane, github)
    if where == "required_checks" or where == "checks":
        setattr(github, where, _hang)
    else:
        original = getattr(github, where)
        setattr(github, where, lambda number, *a: _hang() if number == 1810 else original(number, *a))
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    assert ServeRound(sweep, clock=Clock())() is None
    lines = [json.loads(line.removeprefix("review-sweep ")) for line in capsys.readouterr().out.splitlines()]
    assert lines[-1]["action"] == "round-skipped"
    assert {"pr": 1810, "action": "fail-closed-withdraw", "auto_merge_withdrawn": True}.items() <= next(
        a for a in lines if a.get("pr") == 1810 and a["action"] == "fail-closed-withdraw").items()
    assert github.calls == [("disable", 1810)]          # 只撤 auto-merge；1805 也没合入


def test_auto_merge_state_missing_from_pull_list_counts_as_armed(lane):
    lane.gateway.pr.pop("auto_merge", None)
    github = FakeGitHub(lane)
    github.states[1810] = {}
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    github.pr = _hang
    with pytest.raises(SourceUnreadable) as caught:
        sweep.tick()
    assert github.calls == [("disable", 1810)]
    assert caught.value.actions[-1]["action"] == "fail-closed-withdraw"


def test_withdraw_timeout_stops_the_fail_closed_sweep(lane):
    github = FakeGitHub(lane)
    _armed_sensitive_and_green_neighbour(lane, github)
    github.required_checks = _hang
    github.disable_auto_merge = _hang
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    with pytest.raises(SourceUnreadable) as caught:
        sweep.tick()
    assert [a["action"] for a in caught.value.actions][-2:] == ["fail-closed-withdraw", "fail-closed-aborted"]


def test_actions_done_before_a_timeout_are_still_logged(lane, capsys):
    """opus 中：本轮先合入了一个 PR、后一个写超时，已合入那条照样写日志，写超时那条记 write-unknown。"""
    github = FakeGitHub(lane)
    _more_pulls(lane, github, [1805])
    head = lane.gateway.pr["head"]["sha"]
    green(github, f"{1805:040d}")
    green(github, head)
    seed_published_pass(lane, 1805, f"{1805:040d}", github=github)
    seed_published_pass(lane, 1810, head, github=github)
    merges = []
    def merge(number, head):
        if number == 1810:
            _hang()
        merges.append(number)
    github.merge = merge
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    assert ServeRound(sweep, clock=Clock())() is None
    lines = [json.loads(line.removeprefix("review-sweep ")) for line in capsys.readouterr().out.splitlines()]
    assert merges == [1805]
    assert any(a.get("pr") == 1805 and a["action"] == "merged" for a in lines)
    assert any(a.get("pr") == 1810 and a["action"] == "write-unknown" for a in lines)
    assert lines[-1]["action"] == "round-skipped"


# ---- 第四轮独审（7b477efd，run 52055f21）：分类绑定到读到的 head；fetch 失败明说读不到 ----

def _ordinary_armed(lane, github):
    github.states[1810] = {"auto_merge": True}
    github.files[1810] = [{"filename": "src/x.py", "status": "modified", "changes": 1}]
    green(github, lane.gateway.pr["head"]["sha"])


def test_head_change_mid_round_withdraws_auto_merge_and_never_merges(lane):
    """kimi 阻断：读完文件清单后 head 被推走（清单接口不按 SHA 取，读到的可能已是新 head 的内容，也可能是旧的）。
    分类不再算数：报 head-moved，不合入，撤掉原生 auto-merge，免得没分类过的新 head 靠它合入。"""
    github = FakeGitHub(lane)
    _ordinary_armed(lane, github)
    head, pushed = lane.gateway.pr["head"]["sha"], "c" * 40
    original, reads = github.pr, []
    def pr(number):
        reads.append(number)
        state = original(number)
        if len(reads) > 1:                       # 第二次读（复核）时 head 已变
            state.update(head=pushed)
        return state
    github.pr = pr
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    result = next(a for a in sweep.tick() if a.get("pr") == 1810 and a["action"] == "head-moved")
    assert result["classified"] == head and result["now"] == pushed
    assert result["auto_merge_withdrawn"] is True
    assert github.calls == [("disable", 1810)]


def test_listed_head_differs_from_live_state_withdraws_armed_auto_merge(lane):
    github = FakeGitHub(lane)
    _ordinary_armed(lane, github)
    github.states[1810].update(head="c" * 40)
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    result = next(a for a in sweep.tick() if a.get("pr") == 1810 and a["action"] == "head-moved")
    assert result["now"] == "c" * 40 and github.calls == [("disable", 1810)]


def test_head_recheck_read_failure_fails_closed(lane):
    github = FakeGitHub(lane)
    _ordinary_armed(lane, github)
    original, reads = github.pr, []
    def pr(number):
        reads.append(number)
        if len(reads) > 1:
            raise RuntimeError("HTTP 502")
        return original(number)
    github.pr = pr
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    result = next(a for a in sweep.tick() if a.get("pr") == 1810 and a["action"] == "evidence-insufficient")
    assert "复核 head" in result["reason"] and github.calls == [("disable", 1810)]


def test_writes_carry_the_classified_head():
    """合入带 sha、追平带 expected_head_sha：head 已变时由 GitHub 服务端拒绝。"""
    sent = []
    cli = module.GhCli("Newchanlun/NewChanlun")
    cli._gh = lambda *args: sent.append(args) or ""
    cli.merge(5, "a" * 40)
    cli.update_branch(5, "b" * 40)
    assert f"sha={'a' * 40}" in sent[0] and f"expected_head_sha={'b' * 40}" in sent[1]


def test_fetch_failure_is_an_unreadable_source_and_never_reviewed(lane, tmp_path):
    """kimi 阻断 2：fetch 失败（私有仓无认证、网络、超时）写明读不到哪个源，不派审、不算通过。"""
    lane.gateway.pr["head"]["sha"] = "e" * 40
    sweep, host, _ = make(lane, run=False, sync=module.fetcher(lane.source, str(tmp_path / "no-such-repo.git")))
    result = next(a for a in sweep.tick() if a.get("pr") == 1810)
    assert result["action"] == "source-unreadable" and result["unreadable"].endswith("pull/1810/head")
    assert "CalledProcessError" in result["reason"] and host.spawned == []
    assert "source-unreadable" in module.STUCK_REVIEW


def test_fetch_authenticates_with_the_hosts_gh_credential_helper(monkeypatch, tmp_path):
    """kimi 第四轮：私有仓也要取得到。fetch 只挂 gh 自己的凭据助手（先清空其他助手），与 sweep 其余 GitHub 读写
    同一份宿主 gh 登录；保留 120 秒超时；环境只多 HOME/GH_CONFIG_DIR 让 gh 找到登录状态，不带任何 token 变量。"""
    seen = {}
    def run(command, **kwargs):
        seen.update(command=command, **kwargs)
    monkeypatch.setattr(module.subprocess, "run", run)
    monkeypatch.setenv("HOME", str(tmp_path))
    monkeypatch.setenv("GH_TOKEN", "must-not-leak")
    monkeypatch.setenv("GITHUB_TOKEN", "must-not-leak")
    module.fetcher(tmp_path, "https://github.com/Newchanlun/NewChanlun.git")(7, "a" * 40, "b" * 40)
    command = seen["command"]
    helpers = [command[i + 1] for i, part in enumerate(command) if part == "-c" and
               command[i + 1].startswith("credential.helper=")]
    assert helpers == ["credential.helper=", "credential.helper=!gh auth git-credential"]
    assert command[command.index("fetch"):] == ["fetch", "--no-tags", "--quiet",
                                                "https://github.com/Newchanlun/NewChanlun.git", "main", "pull/7/head"]
    assert seen["timeout"] == module.FETCH_TIMEOUT_SECONDS == 120
    assert seen["env"]["HOME"] == str(tmp_path) and seen["env"]["GIT_TERMINAL_PROMPT"] == "0"
    assert not {"GH_TOKEN", "GITHUB_TOKEN"} & set(seen["env"])


# ---- 第五轮（9ab8a495，run ba9fcac2）：原生 auto-merge 在仓库层关掉，sweep 每轮核对 ----

@pytest.mark.parametrize("setting", ["enabled", "unreadable"])
def test_repo_allowing_native_auto_merge_blocks_all_merges_and_updates(lane, setting):
    """有写权限的人能在两轮之间给触及两类的 PR 挂原生 auto-merge，sweep 看不见。所以仓库设置 allow_auto_merge
    必须是 false：为 true 或读不到时本轮谁都不合入、不追平，记 native-auto-merge-enabled；撤 auto-merge 照常做。"""
    github = FakeGitHub(lane)
    _more_pulls(lane, github, [1805, 1811])
    green(github, f"{1805:040d}")                                   # 本可合入
    github.states[1811] = {"mergeable_state": "behind"}             # 本可追平
    _sensitive_armed(lane, github)                                  # 1810：须撤 auto-merge
    if setting == "enabled":
        github.allow_auto_merge = lambda: True
    else:
        github.allow_auto_merge = _raise
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    actions = sweep.tick()
    flagged = next(a for a in actions if a["action"] == "native-auto-merge-enabled")
    assert ("allow_auto_merge=true" in flagged["reason"]) == (setting == "enabled")
    assert github.calls == [("disable", 1810)]                     # 只撤，不合入、不追平


def test_repo_with_native_auto_merge_disabled_merges_normally(lane):
    github = FakeGitHub(lane)
    green(github, lane.gateway.pr["head"]["sha"])
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    actions = sweep.tick()
    assert "native-auto-merge-enabled" not in [a["action"] for a in actions] and "merged" in acts(actions)


@pytest.mark.parametrize(
    ("rest_payload", "gql_payload", "allowed"),
    [
        ({"allow_auto_merge": False}, None, False),
        ({"allow_auto_merge": True}, None, True),
        ({"allow_auto_merge": None}, None, True),
        ({}, {"data": {"repository": {"nameWithOwner": "Newchanlun/NewChanlun", "autoMergeAllowed": False}}}, False),
        ({}, {"data": {"repository": {"nameWithOwner": "Newchanlun/NewChanlun", "autoMergeAllowed": True}}}, True),
        ({}, {"data": {"repository": {"nameWithOwner": "other/NewChanlun", "autoMergeAllowed": False}}}, True),
        ({}, {"errors": [{"message": "forbidden"}]}, True),
        ({}, {}, True),
    ],
)
def test_gh_reads_allow_auto_merge_and_only_trusts_explicit_false(monkeypatch, rest_payload, gql_payload, allowed):
    cli = module.GhCli("Newchanlun/NewChanlun")
    calls = []

    def fake_gh(*args):
        calls.append(args)
        return json.dumps(rest_payload if args[:2] == ("api", "repos/Newchanlun/NewChanlun") else gql_payload)

    monkeypatch.setattr(cli, "_gh", fake_gh)
    assert cli.allow_auto_merge() is allowed
    assert calls[0] == ("api", "repos/Newchanlun/NewChanlun")
    assert (len(calls) == 2 and calls[1][:2] == ("api", "graphql")) == ("allow_auto_merge" not in rest_payload)


def test_allow_auto_merge_timeout_skips_the_round(lane):
    github = FakeGitHub(lane)
    _sensitive_armed(lane, github)
    github.allow_auto_merge = _hang
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    with pytest.raises(SourceUnreadable) as caught:
        sweep.tick()
    assert github.calls == [("disable", 1810)]                     # 超时：整轮作废，失败关闭照撤
    assert caught.value.actions[-1]["action"] == "fail-closed-withdraw"


# ---- 第六轮（1354bc7c，run cfbc868b）：检查结论绑定来源 App；serve 的审查私钥单独给 ----

def _gh_fake(statuses, runs, apps=None):
    apps = apps or {"newchanlun-deepagents-1742": 5486877, "github-actions": 15368}
    def gh(*args):
        path = next(a for a in args if a.startswith(("repos/", "apps/")))
        if path.startswith("apps/"):
            return json.dumps({"id": apps.get(path.removeprefix("apps/"), -1)})
        if "/statuses" in path:
            return "\n".join(json.dumps(x) for x in statuses)
        return "\n".join(json.dumps(x) for x in runs)
    return gh


def _status(context, state, login):
    return {"context": context, "state": state, "creator": {"login": login, "type": "Bot"}}


def _run(name, conclusion, app_id, run_id=1):
    return {"name": name, "status": "completed", "conclusion": conclusion, "app": {"id": app_id},
            "id": run_id, "started_at": f"2026-11-09T00:00:0{run_id}Z"}


BINDINGS = {REVIEW_CONTEXT: 5486877, "ci-ok": 15368, "DevSkim": 15368}


def test_spoofed_same_name_checks_from_other_apps_do_not_count(monkeypatch):
    """opus 中：同仓 PR 可加一个叫 REVIEW_CONTEXT 或 DevSkim 的 job、或用别的身份发同名 status。
    只认分支保护（DevSkim 为 GATED_APP_IDS）绑定的来源 App，同名伪造的 success 不算。"""
    cli = module.GhCli("Newchanlun/NewChanlun")
    statuses = [_status(REVIEW_CONTEXT, "success", "someone-else[bot]"),   # 最新一条是伪造
                _status(REVIEW_CONTEXT, "failure", "newchanlun-deepagents-1742[bot]")]
    runs = [_run(REVIEW_CONTEXT, "success", 15368, 1),   # Actions 里的同名 job
            _run("DevSkim", "success", 99999, 2),             # 别的 App 跑的 DevSkim
            _run("ci-ok", "success", 15368, 3)]
    monkeypatch.setattr(cli, "_gh", _gh_fake(statuses, runs))
    assert cli.checks("a" * 40, BINDINGS) == {REVIEW_CONTEXT: "failure", "ci-ok": "success"}


def test_genuine_checks_from_bound_apps_count(monkeypatch):
    cli = module.GhCli("Newchanlun/NewChanlun")
    statuses = [_status(REVIEW_CONTEXT, "success", "newchanlun-deepagents-1742[bot]")]
    runs = [_run("DevSkim", "success", 15368, 1), _run("ci-ok", "success", 15368, 2)]
    monkeypatch.setattr(cli, "_gh", _gh_fake(statuses, runs))
    assert cli.checks("a" * 40, BINDINGS) == {name: "success" for name in BINDINGS}


@pytest.mark.parametrize("apps", [{"newchanlun-deepagents-1742": 1, "github-actions": 15368}, None])
def test_status_from_unknown_or_mismatched_app_slug_fails_closed(monkeypatch, apps):
    """status 只露 bot 账号：bot 由 APP_SLUGS 推出并经 GET /apps/{slug} 核对 id；对不上或不在表里都不算。"""
    cli = module.GhCli("Newchanlun/NewChanlun")
    statuses = [_status(REVIEW_CONTEXT, "success", "newchanlun-deepagents-1742[bot]")]
    monkeypatch.setattr(cli, "_gh", _gh_fake(statuses, [], apps))
    bindings = BINDINGS if apps else {**BINDINGS, REVIEW_CONTEXT: 424242}
    assert REVIEW_CONTEXT not in cli.checks("a" * 40, bindings)


@pytest.mark.parametrize("mergeable_state", ["clean", "behind"])
@pytest.mark.parametrize("missing", ["enforce_admins", "strict", "binding", "legacy-context"])
def test_protection_mismatch_never_merges(lane, missing, mergeable_state):
    """分支保护任一不符（enforce_admins 关、strict 关、必需检查没绑定 app、或仍只要求旧检查名）：失败关闭，不合入、不追平。"""
    required = (() if missing in ("enforce_admins", "strict")
                else (REVIEW_CONTEXT,) if missing == "binding"
                else ("deepagents/review", "ci-ok"))
    github = FakeGitHub(lane, required=required)
    github.states[1810] = {"mergeable_state": mergeable_state}
    green(github, lane.gateway.pr["head"]["sha"])
    if missing != "binding":
        github.checks = lambda head, bindings: dict(github.checks_by_head.get(head, {}))
    sweep, _, _ = make(lane, run=(mergeable_state == "clean"), github=github, auto_merge=True)
    actions = sweep.tick()
    assert any(a["action"] == "auto-merge-unsafe" for a in actions) and github.calls == []


# ---- #2015 opus 阻断（247f128b，run 6ac0b428）：必需检查绑定执行器 App 时不合入 ----

@pytest.mark.parametrize("bound, configured", [(5486877, 5486877), (5486877, None), (5664795, None), (5664795, 4242)])
def test_review_binding_not_the_configured_reviewer_app_never_merges(lane, bound, configured):
    """执行器交付时用执行器 App 自写 deepagents/review=success。必需检查绑定执行器 App（缺省身份）时，
    draft 一标 ready，同一轮里 sweep 刚派出正式审查、FakeGitHub 已报三项全绿，也不得合入；
    绑定与审查身份文件配的 App 不符、或身份文件缺失时同样不合入。"""
    github = FakeGitHub(lane, review_app=bound)
    green(github, lane.gateway.pr["head"]["sha"])
    sweep, host, _ = make(lane, run=False, github=github, auto_merge=True, review_app=lambda: configured)
    actions = sweep.tick()
    assert acts(actions) == ["launch", "waiting"] and len(host.spawned) == 1   # 本轮刚派出正式审查
    assert [a for a in actions if a["action"] == "auto-merge-unsafe"]
    assert github.calls == []


def test_reviewer_app_binding_merges_when_green(lane):
    """对照：绑定审查专用 App 且与身份文件一致时，精确 head 双门全绿照常合入。"""
    github = FakeGitHub(lane)
    head = lane.gateway.pr["head"]["sha"]
    green(github, head)
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    sweep.tick()
    assert ("merge", 1810, head) in github.calls


def test_executor_app_status_alone_does_not_satisfy_reviewer_binding(monkeypatch):
    """绑定审查 App 5664795 时，执行器 App 发的或旧上下文 deepagents/review=success 都不算。"""
    cli = module.GhCli("Newchanlun/NewChanlun")
    statuses = [
        _status(REVIEW_CONTEXT, "success", "newchanlun-deepagents-1742[bot]"),
        _status("deepagents/review", "success", "newchanlun-review-gate[bot]"),
    ]
    runs = [_run("DevSkim", "success", 15368, 1), _run("ci-ok", "success", 15368, 2)]
    apps = {"newchanlun-deepagents-1742": 5486877, "newchanlun-review-gate": 5664795, "github-actions": 15368}
    monkeypatch.setattr(cli, "_gh", _gh_fake(statuses, runs, apps))
    assert cli.checks("a" * 40, {**BINDINGS, REVIEW_CONTEXT: 5664795}) == {"ci-ok": "success", "DevSkim": "success"}
    assert cli.review_description("a" * 40) is None


def test_configured_review_app_reads_identity_file(tmp_path):
    config = tmp_path / "app-identity.json"
    assert module.configured_review_app(config) is None                      # 没有身份文件：审查沿用执行器 App
    config.write_text(json.dumps({"app_id": 5664795, "installation_id": 1, "app_slug": "x",
                                  "installation_permissions": {}}))
    assert module.configured_review_app(config) == 5664795
    config.write_text("not json")
    assert module.configured_review_app(config) is None


def test_serve_passes_the_review_key_not_the_executor_key(monkeypatch, tmp_path):
    """kimi 阻断：serve 的 sweep 用 --review-private-key，不把执行器 App 私钥转给 review-pr。"""
    rounds, built = [], []
    cli, argv = _fake_serve(monkeypatch, tmp_path, rounds=rounds)
    monkeypatch.setattr(module, "serve_round", lambda key, **kw: built.append(key) or (lambda: rounds.append("sweep")))
    with pytest.raises(_StopServe):
        cli.main(argv + ["--review-sweep", "--review-private-key", str(tmp_path / "review.pem")])
    assert built == [tmp_path / "review.pem"]


def test_serve_refuses_without_review_key_once_review_app_identity_exists(monkeypatch, tmp_path, capsys):
    """身份文件已指向审查专用 App 而没给 --review-private-key：失败关闭，退出码 2，记一行，sweep 不起。"""
    from pilot1742 import external_review
    identity = tmp_path / "app-identity.json"
    identity.write_text("{}")
    monkeypatch.setattr(external_review, "IDENTITY_CONFIG", identity)
    rounds = []
    cli, argv = _fake_serve(monkeypatch, tmp_path, rounds=rounds)
    monkeypatch.setattr(module, "serve_round", lambda *a, **k: pytest.fail("sweep started without review key"))
    monkeypatch.setattr(cli, "_client", lambda args: pytest.fail("App opened"))
    assert cli.main(argv + ["--review-sweep"]) == 2
    lines = [line for line in capsys.readouterr().out.splitlines() if line.startswith("review-sweep ")]
    assert len(lines) == 1 and json.loads(lines[0].removeprefix("review-sweep "))["action"] == "refused-no-review-key"
    assert rounds == []


def test_serve_without_review_key_falls_back_only_without_review_identity(monkeypatch, tmp_path, capsys):
    from pilot1742 import external_review
    monkeypatch.setattr(external_review, "IDENTITY_CONFIG", tmp_path / "absent.json")
    rounds, built = [], []
    cli, argv = _fake_serve(monkeypatch, tmp_path, rounds=rounds)
    monkeypatch.setattr(module, "serve_round", lambda key, **kw: built.append(key) or (lambda: rounds.append("sweep")))
    with pytest.raises(_StopServe):
        cli.main(argv + ["--review-sweep"])
    assert built == [tmp_path / "k.pem"] and "review-key-fallback" in capsys.readouterr().out


def test_plist_gives_the_review_key_its_own_placeholder():
    import plistlib
    from pathlib import Path
    plist = Path(module.__file__).resolve().parents[2] / "launchd" / "com.newchanlun.deepagents-executor.plist"
    args = plistlib.loads(plist.read_bytes())["ProgramArguments"]
    assert args[args.index("--review-private-key") + 1] == "__REVIEW_PRIVATE_KEY_PATH__"
    assert args[args.index("--private-key") + 1] == "__PRIVATE_KEY_PATH__"


def test_manual_loop_logs_actions_taken_before_a_timeout(lane, monkeypatch, capsys):
    """opus 低：手动单跑的 main 循环遇超时也先写本轮已做的动作，再写 round-skipped。"""
    error = SourceUnreadable("github (repos/x) timed out after 60s", TimeoutError())
    error.actions = [{"pr": 1805, "action": "merged"}]
    class Boom(Sweep):
        def __init__(self, *args, **kwargs):
            pass
        def tick(self):
            raise error
    monkeypatch.setattr(module, "Sweep", Boom)
    assert module.main(["--private-key", "/k"]) == 0
    lines = [json.loads(line) for line in capsys.readouterr().out.splitlines()]
    assert [a["action"] for a in lines] == ["merged", "round-skipped"]


@pytest.mark.parametrize("when", ["first", "recheck"])
@pytest.mark.parametrize("override", [{"base_ref": "release"}, {"base_repo": "other/NewChanlun"}])
def test_target_moved_blocks_merge_and_withdraws_auto_merge(lane, when, override):
    """PR 实时目标分支不再是 main 或目标仓库变更时，报 target-moved、不派审、不合入，并撤掉原生 auto-merge。"""
    github = FakeGitHub(lane)
    head = lane.gateway.pr["head"]["sha"]
    seed_published_pass(lane, 1810, head, base=lane.gateway.pr["base"]["sha"], github=github)
    green(github, head)
    if when == "first":
        github.states[1810] = {"auto_merge": True, **override}
    else:
        github.states[1810] = {"auto_merge": True}
        original, reads = github.pr, []

        def pr(number):
            reads.append(number)
            state = original(number)
            if len(reads) > 1:
                state.update(override)
            return state

        github.pr = pr
    sweep, host, _ = make(lane, run=False, github=github, auto_merge=True)
    actions = sweep.tick()
    moved = [a for a in actions if a.get("pr") == 1810 and a["action"] == "target-moved"]
    assert moved and moved[-1]["auto_merge_withdrawn"] is True
    assert host.spawned == []
    assert github.calls == [("disable", 1810)]


def test_review_pr_number_handles_unquoted_ps_single_quotes_and_migrate_stale():
    """ps 扁平输出不含 shell 引号转义；含字面单引号的路径不能吞掉后续 --pr，且 migrate-stale 也算在途审查。"""
    rows = [
        (101, 1, "S", "/tmp/o'reilly/python3 -m pilot1742.external_review review-pr --private-key /tmp/a'b/k.pem --pr +1810"),
        (102, 1, "S", "/usr/bin/python3 -m pilot1742.external_review migrate-stale --pr 1811 --private-key /tmp/k.pem"),
    ]
    assert reviewing(rows) == {1810, 1811}
    assert module.reviewer_processes(rows) == 2


def test_in_flight_kernel_lock_blocks_decide_and_merge_without_ps_match(lane):
    """即使进程表未匹配到命令行（例如刚进 review_pr 正在 admit_space，或路径特殊），受管在途 flock 锁仍须
    同时挡住 decide 重复派发与合入（含撤销原生 auto-merge）；退出后下一轮正常合入。"""
    github = FakeGitHub(lane)
    head = lane.gateway.pr["head"]["sha"]
    seed_published_pass(lane, 1810, head, base=lane.gateway.pr["base"]["sha"], github=github)
    green(github, head)
    github.states[1810] = {"auto_merge": True}
    sweep, host, _ = make(lane, run=False, github=github, auto_merge=True)
    assert host.rows == []

    with lane._in_flight_intent(1810):
        actions = sweep.tick()
        assert host.spawned == []
        assert ("merge", 1810, head) not in github.calls
        assert github.calls == [("disable", 1810)]
        assert any(a.get("pr") == 1810 and a["action"] == "waiting" and a["auto_merge_withdrawn"] is True for a in actions)

        # 未挂 auto_merge 时 decide 应返回 running，且 Phase 1/2 仍挡住合入。
        github.calls.clear()
        github.states[1810] = {"auto_merge": False}
        actions2 = sweep.tick()
        assert acts(actions2) == ["running", "waiting"]
        assert github.calls == []

    # 退出在途锁后正常合入。
    actions3 = sweep.tick()
    assert acts(actions3) == ["done", "merged"]
    assert github.calls == [("merge", 1810, head)]


@pytest.mark.parametrize(
    ("override", "expected_action"),
    [
        ({"base_ref": "release"}, "target-moved"),
        ({"base_repo": "other/NewChanlun"}, "target-moved"),
        ({"base": "b" * 40}, "target-moved"),
        ({"state": "closed"}, "target-moved"),
        ({"draft": True}, "target-moved"),
        ({"head": "d" * 40}, "head-moved"),
        ({"mergeable_state": "behind"}, "waiting"),
    ],
)
def test_phase2_merge_rechecks_live_target_under_locks_before_merge(lane, override, expected_action):
    """规划阶段的两次 PR 读取均正常，但进入 Phase 2 写阶段在发 merge 前实时重读发现目标分支/仓库、状态、
    草稿、head 或可合入态漂移时，必须取消合入，并在晚挂原生 auto-merge 时撤销。"""
    github = FakeGitHub(lane)
    head = lane.gateway.pr["head"]["sha"]
    seed_published_pass(lane, 1810, head, base=lane.gateway.pr["base"]["sha"], github=github)
    green(github, head)
    original, reads = github.pr, []

    def pr(number):
        reads.append(number)
        state = original(number)
        if len(reads) >= 3:  # 第 3 次读位于 Phase 2 锁内、merge 之前
            state.update(override, auto_merge=True)
        return state

    github.pr = pr
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    actions = sweep.tick()
    assert len(reads) == 3
    assert any(a.get("pr") == 1810 and a["action"] == expected_action and a.get("auto_merge_withdrawn") is True
               for a in actions)
    assert github.calls == [("disable", 1810)]


def test_phase2_merge_holds_exclusive_in_flight_lock_until_merge_returns(lane):
    """合入写阶段必须持续持有单 PR 在途排他锁直至 merge() 返回，阻断并发重审在复核后插入。"""
    import fcntl

    github = FakeGitHub(lane)
    head = lane.gateway.pr["head"]["sha"]
    seed_published_pass(lane, 1810, head, base=lane.gateway.pr["base"]["sha"], github=github)
    green(github, head)
    observed = {}
    real_merge = github.merge

    def merge_checking_lock(number, sha):
        path = lane.state_root / "in-flight" / f"p{number}.lock"
        fd = os.open(path, os.O_RDWR | os.O_NOFOLLOW)
        try:
            try:
                fcntl.flock(fd, fcntl.LOCK_SH | fcntl.LOCK_NB)
            except BlockingIOError:
                observed["shared_blocked_during_merge"] = True
            else:
                observed["shared_blocked_during_merge"] = False
        finally:
            os.close(fd)
        real_merge(number, sha)

    github.merge = merge_checking_lock
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    actions = sweep.tick()
    assert acts(actions) == ["done", "merged"]
    assert observed == {"shared_blocked_during_merge": True}
    assert lane.has_in_flight_review(1810) is False


def test_flock_only_in_flight_review_counts_toward_global_max_running_without_double_counting(lane):
    """仅由受管 flock 识别（ps 命令行未匹配）的在途审查也计入全局 max_running 并发上限，且与 ps 进程不重复计数。"""
    github = FakeGitHub(lane)
    _more_pulls(lane, github, [1811])
    github.extra_pulls[0]["head"]["sha"] = lane.gateway.pr["head"]["sha"]
    sweep, host, _ = make(lane, run=False, github=github, max_running=1)
    assert host.rows == []

    # 场景 1：PR 1810 仅持 flock（无 ps 行），max_running=1 时 PR 1811 必须排队而非启动。
    with lane._in_flight_intent(1810):
        actions = sweep.tick()
        assert acts(actions, 1810) == ["running"]
        assert acts(actions, 1811) == ["queued"]
        assert host.spawned == []

        # 场景 2：PR 1810 同时在 ps 中出现（同 PID）且持 flock，max_running=2 时只占 1 个名额，PR 1811 应正常启动。
        host.rows.append((os.getpid(), os.getpid(), "S", "python3 -m pilot1742.external_review review-pr --pr 1810 --private-key /k"))
        sweep2, host2, _ = make(lane, run=False, github=github, max_running=2)
        host2.rows.extend(host.rows)
        actions2 = sweep2.tick()
        assert acts(actions2, 1810) == ["running"]
        assert acts(actions2, 1811) == ["launch"]
        assert [n for n, _, _ in host2.spawned] == [1811]


def test_devskim_must_be_required_and_bound_to_github_actions(lane):
    """DevSkim 不在 main 必需检查中或绑定了非 GitHub Actions App 时，必须记 auto-merge-unsafe 且不合入、不追平。"""
    head = lane.gateway.pr["head"]["sha"]
    for kwargs in ({"required": (REVIEW_CONTEXT, "ci-ok")}, {"devskim_app": 99999}):
        github = FakeGitHub(lane, **kwargs)
        seed_published_pass(lane, 1810, head, base=lane.gateway.pr["base"]["sha"], github=github)
        green(github, head)
        sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
        actions = sweep.tick()
        assert any(a["action"] == "auto-merge-unsafe" for a in actions)
        assert github.calls == []


def test_phase2_late_armed_auto_merge_withdrawn_by_fail_closed_on_merge_timeout(lane, capsys):
    """规划时 auto_merge=False（进入 clean），Phase 2 锁内首次读到 auto_merge=True 后紧接着 merge() 超时，
    必须先清除 clean，确保 fail_closed 撤掉原生 auto-merge。"""
    github = FakeGitHub(lane)
    head = lane.gateway.pr["head"]["sha"]
    seed_published_pass(lane, 1810, head, base=lane.gateway.pr["base"]["sha"], github=github)
    green(github, head)
    original, reads = github.pr, []

    def pr(number):
        reads.append(number)
        state = original(number)
        if len(reads) >= 3:
            state["auto_merge"] = True
        return state

    github.pr = pr
    github.merge = lambda number, sha: _hang()
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    assert ServeRound(sweep, clock=Clock())() is None
    lines = [json.loads(line.removeprefix("review-sweep ")) for line in capsys.readouterr().out.splitlines()]
    assert any(a.get("pr") == 1810 and a["action"] == "write-unknown" for a in lines)
    assert any(a.get("pr") == 1810 and a["action"] == "fail-closed-withdraw" and a.get("auto_merge_withdrawn") is True
               for a in lines)
    assert github.calls == [("disable", 1810)]


@pytest.mark.parametrize("override", [{"base_ref": "release"}, {"base_repo": "other/NewChanlun"}, {"base": "b" * 40}, {"draft": True}])
def test_phase2_update_branch_rechecks_target_before_write(lane, override):
    """追平分支在 Phase 2 写前也须重读目标；若规划后改投 release/跨仓或转草稿，必须取消 update_branch 并撤原生 auto-merge。"""
    github = FakeGitHub(lane)
    head = lane.gateway.pr["head"]["sha"]
    seed_published_pass(lane, 1810, head, base=lane.gateway.pr["base"]["sha"], github=github)
    github.states[1810] = {"mergeable_state": "behind"}
    green(github, head)
    original, reads = github.pr, []

    def pr(number):
        reads.append(number)
        state = original(number)
        if len(reads) >= 3:
            state.update(override, auto_merge=True)
        return state

    github.pr = pr
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    actions = sweep.tick()
    assert any(a.get("pr") == 1810 and a["action"] == "target-moved" and a.get("auto_merge_withdrawn") is True
               for a in actions)
    assert github.calls == [("disable", 1810)]


def test_single_broken_in_flight_lock_isolates_to_that_pr_and_does_not_abort_tick(lane):
    """单个 PR（含已关闭 PR #999）的在途锁权限/符号链接异常不得中断整轮 tick，其余 PR 照常派审与合入；
    受影响开放 PR 本身则失败关闭、拒绝放行。"""
    github = FakeGitHub(lane)
    head = lane.gateway.pr["head"]["sha"]
    seed_published_pass(lane, 1810, head, base=lane.gateway.pr["base"]["sha"], github=github)
    green(github, head)
    folder = lane.state_root / "in-flight"
    folder.mkdir(parents=True, exist_ok=True, mode=0o700)
    bad = folder / "p999.lock"
    bad.write_text("")
    bad.chmod(0o644)  # 权限过宽的无关旧锁

    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    actions = sweep.tick()
    assert acts(actions, 1810) == ["done", "merged"]
    assert github.calls == [("merge", 1810, head)]


def test_two_unrecognized_attempts_on_same_pr_count_as_two_toward_max_running(lane):
    """同一 PR 的两个不同 PID 在途进程令牌（均未被 ps 识别）须在全局 max_running 计数中各占 1 个名额。"""
    import fcntl

    github = FakeGitHub(lane)
    _more_pulls(lane, github, [1811])
    github.extra_pulls[0]["head"]["sha"] = lane.gateway.pr["head"]["sha"]
    folder = lane.state_root / "in-flight"
    folder.mkdir(parents=True, exist_ok=True, mode=0o700)
    fds = []
    paths = []
    try:
        for pid, nonce in ((70001, "aaaa1111"), (70002, "bbbb2222")):
            p = folder / f"p1810.{pid}.{nonce}.lock"
            fd = os.open(p, os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600)
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            fds.append(fd)
            paths.append(p)
        # 场景 1：两个 PID 均未在 ps 中出现，max_running=2 时应占满 2 个名额，PR 1811 排队。
        sweep, host, _ = make(lane, run=False, github=github, max_running=2)
        actions = sweep.tick()
        assert acts(actions, 1810) == ["running"]
        assert acts(actions, 1811) == ["queued"]
        assert host.spawned == []

        # 场景 2：其中一个 PID (70001) 在 ps 中出现，另一个 (70002) 未被 ps 识别，仍合计占 2 个名额，PR 1811 仍排队。
        sweep2, host2, _ = make(lane, run=False, github=github, max_running=2)
        host2.rows.append((70001, 70001, "S", "python3 -m pilot1742.external_review review-pr --pr 1810 --private-key /k"))
        actions2 = sweep2.tick()
        assert acts(actions2, 1810) == ["running"]
        assert acts(actions2, 1811) == ["queued"]
        assert host2.spawned == []
    finally:
        for p in paths:
            p.unlink(missing_ok=True)
        for fd in fds:
            os.close(fd)


def test_phase2_update_branch_holds_exclusive_in_flight_lock_and_defers_on_late_review(lane):
    """追平写阶段必须持有单 PR 在途排他锁直至 update_branch() 返回；若规划后、写入前出现新在途审查则推迟追平。"""
    import fcntl

    github = FakeGitHub(lane)
    head = lane.gateway.pr["head"]["sha"]
    seed_published_pass(lane, 1810, head, base=lane.gateway.pr["base"]["sha"], github=github)
    github.states[1810] = {"mergeable_state": "behind"}
    green(github, head)
    observed = {}
    real_update = github.update_branch

    def update_checking_lock(number, sha):
        path = lane.state_root / "in-flight" / f"p{number}.lock"
        fd = os.open(path, os.O_RDWR | os.O_NOFOLLOW)
        try:
            try:
                fcntl.flock(fd, fcntl.LOCK_SH | fcntl.LOCK_NB)
            except BlockingIOError:
                observed["shared_blocked_during_update"] = True
            else:
                observed["shared_blocked_during_update"] = False
        finally:
            os.close(fd)
        real_update(number, sha)

    github.update_branch = update_checking_lock
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    actions = sweep.tick()
    assert any(a.get("pr") == 1810 and a["action"] == "update-branch" for a in actions)
    assert observed == {"shared_blocked_during_update": True}
    assert github.calls == [("update", 1810, head)]

    # 场景 2：规划阶段尚无在途审查，在 Phase 1 结束后、Phase 2 获取锁前手动审查进入共享锁，追平必须退回 behind-waiting。
    lane.clear_pending_update(1810)
    github.calls.clear()
    github.update_branch = real_update
    real_checks = github.checks
    held = []

    def checks_then_start_review(sha, bindings):
        res = real_checks(sha, bindings)
        if not held:
            ctx = lane._in_flight_intent(1810)
            ctx.__enter__()
            held.append(ctx)
        return res

    github.checks = checks_then_start_review
    try:
        actions2 = sweep.tick()
    finally:
        for ctx in held:
            ctx.__exit__(None, None, None)
    assert any(a.get("pr") == 1810 and a["action"] == "behind-waiting" and a.get("reviewing") is True for a in actions2)
    assert github.calls == []


def test_broken_in_flight_directory_still_withdraws_native_auto_merge_without_dispatch_or_merge(lane):
    """整个 in-flight 目录权限不合规时，本轮必须禁止派审、追平和合入，但仍须读取开放 PR 并撤销已挂原生 auto-merge。"""
    github = FakeGitHub(lane)
    head = lane.gateway.pr["head"]["sha"]
    lane.gateway.pr["auto_merge"] = {"merge_method": "merge"}
    seed_published_pass(lane, 1810, head, base=lane.gateway.pr["base"]["sha"], github=github)
    green(github, head)
    folder = lane.state_root / "in-flight"
    folder.mkdir(parents=True, exist_ok=True, mode=0o700)
    folder.chmod(0o755)  # 整个在途锁目录权限不合规
    try:
        sweep, host, _ = make(lane, run=False, github=github, auto_merge=True)
        actions = sweep.tick()
        assert any(a["action"] == "evidence-insufficient" for a in actions)
        assert any(a.get("pr") == 1810 and a["action"] == "fail-closed-withdraw" and a.get("auto_merge_withdrawn") is True
                   for a in actions)
        assert host.spawned == []
        assert github.calls == [("disable", 1810)]
    finally:
        folder.chmod(0o700)


@pytest.mark.parametrize("conclusion", ["skipped", "neutral"])
def test_devskim_skipped_or_neutral_maps_to_failure_not_success(monkeypatch, conclusion):
    """DevSkim 未实际执行扫描（skipped/neutral）不得被当作 success 放行。"""
    cli = module.GhCli("Newchanlun/NewChanlun")
    runs = [_run("DevSkim", conclusion, 15368, 1), _run("ci-ok", "success", 15368, 2)]
    apps = {"newchanlun-review-gate": 5664795, "github-actions": 15368}
    monkeypatch.setattr(cli, "_gh", _gh_fake([], runs, apps))
    assert cli.checks("a" * 40, {**BINDINGS, REVIEW_CONTEXT: 5664795}) == {"DevSkim": "failure", "ci-ok": "success"}


def test_rows_read_failure_still_withdraws_armed_native_auto_merge(lane, capsys):
    """本机进程表读取失败时，不得派审/追平/合入，但启用 auto_merge 时仍须读取开放 PR 并撤销原生 auto-merge。"""
    github = FakeGitHub(lane)
    lane.gateway.pr["auto_merge"] = {"merge_method": "merge"}
    sweep, host, _ = make(lane, run=False, github=github, auto_merge=True)
    sweep.rows = lambda: (_ for _ in ()).throw(OSError("ps failed"))
    assert ServeRound(sweep, clock=Clock())() is None
    lines = [json.loads(line.removeprefix("review-sweep ")) for line in capsys.readouterr().out.splitlines()]
    assert any(a.get("pr") == 1810 and a["action"] == "fail-closed-withdraw" and a.get("auto_merge_withdrawn") is True
               for a in lines)
    assert lines[-1]["action"] == "round-skipped" and lines[-1]["unreadable"] == "host process table"
    assert host.spawned == [] and github.calls == [("disable", 1810)]


def test_update_branch_records_pending_update_blocking_old_head_review_until_head_changes(lane):
    """update_branch（GitHub 异步 202）返回后须记待完成追平标记，在远端 head 变化前同时挡住 decide 与手动 review_pr。"""
    github = FakeGitHub(lane)
    head = lane.gateway.pr["head"]["sha"]
    github.states[1810] = {"mergeable_state": "behind"}
    sweep, host, _ = make(lane, run=False, github=github, auto_merge=True)
    actions = sweep.tick()
    assert acts(actions, 1810) == ["behind-awaiting-update", "update-branch"]
    assert github.calls == [("update", 1810, head)]
    assert lane.pending_update_blocks(1810, head) is True

    # 连续第二轮仍为 behind 且同一 head：待完成标记未失效，不得重复发 update-branch。
    github.calls.clear()
    actions_still_behind = sweep.tick()
    assert any(a.get("pr") == 1810 and a["action"] == "behind-waiting" and a.get("update_pending") is True
               for a in actions_still_behind)
    assert github.calls == []

    # 下一轮即使 mergeable_state 不再是 behind，只要 head 仍是旧 SHA，decide 与手动 review_pr 均不得对旧 head 派审。
    github.calls.clear()
    github.states[1810] = {"mergeable_state": "clean"}
    actions2 = sweep.tick()
    assert acts(actions2, 1810)[0] == "behind-awaiting-update"
    assert host.spawned == []
    with pytest.raises(module.EffectPending, match="update-branch"):
        lane.review_pr(1810, 1)


def test_phase2_merge_rechecks_live_devskim_and_blocks_if_stale_or_failed(lane):
    """规划阶段 DevSkim 为 success，但进入 Phase 2 写阶段前 DevSkim 重跑变为 failure（如 skipped/neutral），
    即使 mergeable_state 仍为 clean/unstable，写阶段复核检查结论也必须取消合入并撤原生 auto-merge。"""
    github = FakeGitHub(lane)
    head = lane.gateway.pr["head"]["sha"]
    seed_published_pass(lane, 1810, head, base=lane.gateway.pr["base"]["sha"], github=github)
    green(github, head)
    reads = []
    real_checks = github.checks

    def checks_turning_red(sha, bindings):
        reads.append(sha)
        res = real_checks(sha, bindings)
        if len(reads) >= 2:  # Phase 2 锁内二次核对时 DevSkim 已不再是 success
            res["DevSkim"] = "failure"
        return res

    github.checks = checks_turning_red
    original_pr, pr_reads = github.pr, []

    def pr_late_arm(number):
        pr_reads.append(number)
        st = original_pr(number)
        if len(pr_reads) >= 3:
            st["auto_merge"] = True
        return st

    github.pr = pr_late_arm
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    actions = sweep.tick()
    assert len(reads) == 2
    assert any(a.get("pr") == 1810 and a["action"] == "waiting" and a.get("auto_merge_withdrawn") is True
               for a in actions)
    assert github.calls == [("disable", 1810)]


def test_update_branch_keeps_pending_marker_on_unknown_error_and_clears_only_on_4xx(lane):
    """update-branch 遇 5xx/断连等结果未知异常时必须保留待完成追平标记，仅明确收到 4xx 客户端拒绝才清除。"""
    import subprocess

    github = FakeGitHub(lane)
    head = lane.gateway.pr["head"]["sha"]
    github.states[1810] = {"mergeable_state": "behind"}

    # 场景 1：HTTP 502（结果未知）-> 保留待完成追平标记。
    github.update_branch = lambda n, h: (_ for _ in ()).throw(
        subprocess.CalledProcessError(1, ["gh", "api"], stderr="gh: Bad Gateway (HTTP 502)")
    )
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    sweep.tick()
    assert lane.pending_update_blocks(1810, head) is True

    # 场景 2：HTTP 422（明确客户端拒绝）-> 清除待完成追平标记。
    lane.clear_pending_update(1810)
    github.update_branch = lambda n, h: (_ for _ in ()).throw(
        subprocess.CalledProcessError(1, ["gh", "api"], stderr="gh: expected_head_sha does not match (HTTP 422)")
    )
    sweep.tick()
    assert lane.pending_update_blocks(1810, head) is False


def test_phase2_merge_rechecks_pr_target_after_checks_before_merge(lane):
    """Phase 2 读取完 checks 之后、发出 merge 之前若 PR 被改投其他分支（head 不变），必须中止合入。"""
    github = FakeGitHub(lane)
    head = lane.gateway.pr["head"]["sha"]
    seed_published_pass(lane, 1810, head, base=lane.gateway.pr["base"]["sha"], github=github)
    green(github, head)
    checks_calls = []
    real_checks = github.checks

    def checks_then_retarget(sha, bindings):
        checks_calls.append(sha)
        res = real_checks(sha, bindings)
        if len(checks_calls) >= 2:  # Phase 2 checks 期间 PR 被改投到非 main 分支
            github.states.setdefault(1810, {})["base_ref"] = "release"
        return res

    github.checks = checks_then_retarget
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    actions = sweep.tick()
    assert len(checks_calls) == 2
    assert any(a.get("pr") == 1810 and a["action"] == "target-moved" and a.get("base_ref") == "release"
               for a in actions)
    assert ("merge", 1810, head) not in github.calls


@pytest.mark.parametrize("newer_status,newer_conclusion,expected", [
    ("queued", None, "pending"),
    ("completed", "skipped", "failure"),
])
def test_check_run_ordering_uses_monotonic_id_when_newer_run_lacks_started_at(
    monkeypatch, newer_status, newer_conclusion, expected
):
    """较新的 check run 若 started_at 为 null（queued 或 skipped），按单调 id 排序后不得被较早的 success 覆盖。"""
    cli = module.GhCli("Newchanlun/NewChanlun")
    apps = {"newchanlun-review-gate": 5664795, "github-actions": 15368}
    bindings = {module.REVIEW_CONTEXT: 5664795, "ci-ok": 15368, "DevSkim": 15368}
    statuses = [_status(module.REVIEW_CONTEXT, "success", "newchanlun-review-gate[bot]")]
    runs = [
        _run("ci-ok", "success", 15368, 1),
        _run("DevSkim", "success", 15368, 2),
        {"name": "DevSkim", "status": newer_status, "conclusion": newer_conclusion,
         "app": {"id": 15368}, "id": 3, "started_at": None},
    ]
    monkeypatch.setattr(cli, "_gh", _gh_fake(statuses, runs, apps))
    assert cli.checks("a" * 40, bindings)["DevSkim"] == expected


@pytest.mark.parametrize("conclusion", ["skipped", "neutral"])
def test_ci_ok_skipped_or_neutral_maps_to_failure_not_success(monkeypatch, conclusion):
    """ci-ok 自身被跳过或 neutral 不得被转换为 success；仅其余两项绿灯时不得放行。"""
    cli = module.GhCli("Newchanlun/NewChanlun")
    apps = {"newchanlun-review-gate": 5664795, "github-actions": 15368}
    bindings = {module.REVIEW_CONTEXT: 5664795, "ci-ok": 15368, "DevSkim": 15368}
    statuses = [_status(module.REVIEW_CONTEXT, "success", "newchanlun-review-gate[bot]")]
    runs = [_run("DevSkim", "success", 15368, 1), _run("ci-ok", conclusion, 15368, 2)]
    monkeypatch.setattr(cli, "_gh", _gh_fake(statuses, runs, apps))
    checks = cli.checks("a" * 40, bindings)
    assert checks[module.REVIEW_CONTEXT] == "success"
    assert checks["DevSkim"] == "success"
    assert checks["ci-ok"] == "failure"


def test_main_advancing_to_head_ancestor_invalidates_old_base_pass_in_decide_and_merge(lane):
    """main 推进到同 head 的新祖先（strict 下仍 clean，但 merge-base 变化）时，
    旧基线 PASS 不得判 done 也不得放行合入，sweep 必须按新基线发起重审。"""
    head_c1 = lane.gateway.pr["head"]["sha"]
    git(lane.source, "checkout", "-q", head_c1)
    (lane.source / "changed-2").write_text("second commit\n")
    git(lane.source, "add", "changed-2")
    git(lane.source, "commit", "-qm", "second commit on feature")
    head_c2 = git(lane.source, "rev-parse", "HEAD")
    lane.gateway.pr["head"]["sha"] = head_c2

    github = FakeGitHub(lane)
    seed_published_pass(lane, 1810, head_c2, base=lane.gateway.pr["base"]["sha"], github=github)
    green(github, head_c2)

    # main 推进至 c1（c2 的祖先）：head 不变、PR 仍 clean，但 base_sha 与 merge_base_sha 变为 c1。
    lane.gateway.pr["base"]["sha"] = head_c1
    sweep, host, _ = make(lane, run=False, github=github, auto_merge=True)
    actions = sweep.tick()
    assert acts(actions) == ["launch", "waiting"]
    assert host.spawned == [(1810, 1, head_c2)]
    assert ("merge", 1810, head_c2) not in github.calls


@pytest.mark.parametrize("mode", ["merge", "update"])
def test_in_lock_rows_failure_raises_source_unreadable_and_stops_remaining_writes(lane, mode):
    """Phase 2 锁内重读宿主进程表失败（OSError）必须转为 SourceUnreadable，中止余下写操作。"""
    github = FakeGitHub(lane)
    head = lane.gateway.pr["head"]["sha"]
    if mode == "merge":
        seed_published_pass(lane, 1810, head, base=lane.gateway.pr["base"]["sha"], github=github)
        green(github, head)
    else:
        github.states[1810] = {"mergeable_state": "behind"}

    calls = [0]

    def flaky_rows():
        calls[0] += 1
        if calls[0] == 1:
            return []
        raise OSError("ps failed inside lock")

    sweep = Sweep(github, lane, lambda *a: 4001, state_root=lane.state_root,
                  rows=flaky_rows, auto_merge=True, review_app=lambda: 5664795)
    with pytest.raises(SourceUnreadable) as caught:
        sweep.tick()
    assert caught.value.source == "host process table"
    assert github.calls == []


def test_pending_update_readonly_query_does_not_delete_live_marker_and_survives_min_loop(lane, monkeypatch):
    """只读查询 pending_update_blocks 绝不删除有效标记，且 TTL 大于 MIN_LOOP_SECONDS（180s）防止跨轮重复追平。"""
    from pilot1742 import external_review
    assert external_review.PENDING_UPDATE_TTL_SECONDS > module.MIN_LOOP_SECONDS

    clock = {"t": 1_700_000_000.0}
    monkeypatch.setattr(external_review.time, "time", lambda: clock["t"])

    github = FakeGitHub(lane)
    head = lane.gateway.pr["head"]["sha"]
    github.states[1810] = {"mergeable_state": "behind"}
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)

    # 第 1 轮发出 update-branch 并写入 pending-update 标记
    sweep.tick()
    assert github.calls == [("update", 1810, head)]
    assert lane.pending_update_blocks(1810, head) is True

    # 只读查询传入过期的旧快照 head，不得删除当前 head 的有效标记
    assert lane.pending_update_blocks(1810, "0" * 40) is False
    assert lane.pending_update_blocks(1810, head) is True

    # 经过一个完整常规轮询间隔（MIN_LOOP_SECONDS = 180s）后仍去重，不重复发 update-branch
    clock["t"] += module.MIN_LOOP_SECONDS
    sweep.tick()
    assert github.calls == [("update", 1810, head)]

    # 超过 PENDING_UPDATE_TTL_SECONDS 后，在锁内基于实时 PR 对账并清理过期标记才允许重试
    clock["t"] += external_review.PENDING_UPDATE_TTL_SECONDS
    sweep.tick()
    assert github.calls == [("update", 1810, head), ("update", 1810, head)]
