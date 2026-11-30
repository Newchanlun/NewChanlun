import copy
import dataclasses
import json
import os
import subprocess
from contextlib import nullcontext
from datetime import datetime, timezone
from types import SimpleNamespace

import pytest
import test_external_review as _external_review
from conftest import git

from pilot1742 import review_sweep as module
from pilot1742.external_review import MODELS, ReviewTarget
from pilot1742.review_sweep import (
    ServeRound,
    SourceUnreadable,
    Sweep,
    human_gated,
    reviewing,
)

_review_lane = _external_review.lane


@pytest.fixture
def lane(_review_lane):
    """复用真实审查 lane；sweep 默认按专用审查 App 对账。"""
    lane = _review_lane
    app_id, slug = module.REVIEW_PUBLISHER
    lane.gateway.client.identity.app_id, lane.gateway.bot = app_id, f"{slug}[bot]"
    return lane


class FakeGitHub:
    """GitHub 端口替身：PR、检查、文件与写操作记录。"""
    def __init__(self, lane, *, required=module.MERGE_CHECKS, review_app=5664795):
        self.lane = lane
        if lane is not None:
            lane.gateway.pr.setdefault("auto_merge", None)  # REST 列表用 null 表示未挂载
        self.required = {name: {"deepagents/review": review_app, "ci-ok": 15368, "DevSkim": 15368}[name] for name in required}
        self.extra_pulls = []
        self.states, self.checks_by_head, self.files, self.calls, self.fail = {}, {}, {}, [], {}
        self.committed = {}  # head → committer 时间；没登记的 head 都按建替身时刚推送（同一时刻，按号码排）
        self.pushed = datetime.now(timezone.utc).isoformat()

    def open_pulls(self):
        pulls = copy.deepcopy([self.lane.gateway.pr, *self.extra_pulls])
        return module.OpenPullInventory(pulls, {p["number"]: p["head"]["sha"] for p in pulls
                                               if p.get("auto_merge", True) is not None})

    def committed_at(self, head):
        return self.committed.get(head, self.pushed)

    def reuse_readback(self, head):
        return None

    def status_history(self, head):
        return self.lane.gateway.statuses(head)

    def _pr(self, number):
        return next(p for p in [self.lane.gateway.pr, *self.extra_pulls] if p["number"] == number)

    def pr(self, number):
        if "pr" in self.fail.get(number, ()):
            raise RuntimeError("HTTP 502")
        p = self._pr(number)
        state = {"head": p["head"]["sha"], "base": p["base"]["sha"], "changed_files": 1,
                 "mergeable_state": "clean", "auto_merge": False}
        state.update(self.states.get(number, {}))
        return state

    def checks(self, number, state, bindings, review_runs):
        return {k: v for k, v in self.checks_by_head.get(state["head"], {}).items() if bindings.get(k)}

    def review_status(self, number, state, runs, publisher):
        configured = self.checks_by_head.get(state["head"], {})
        if "deepagents/review" in configured:
            return configured["deepagents/review"]
        cli = module.GhCli()
        cli._bots[publisher] = self.lane.gateway.bot
        return cli._review_check(number, {"repository_id": module.REPOSITORY_ID, **state},
                                 self.lane.gateway.statuses(state["head"]), runs, publisher)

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

    def spawn(self, number, attempt, head, log, resume, base):
        self.next_pid += 1
        self.spawned.append((number, attempt, head))
        if self.run:
            if resume is None:
                self.lane.review_pr(number, attempt, expected_head_sha=head, expected_base_sha=base)
            else:
                self.lane.review_pr(number, attempt, expected_head_sha=head, expected_base_sha=resume.base_sha,
                                    expected_run_id=resume.run_id, publish_only=resume.publish_only)
        else:
            self.rows.append((self.next_pid, self.next_pid, "S",
                              " ".join(module.run_review_command(number, attempt, head, "/k", resume=resume, base=base)[1:])))
        return self.next_pid


def make(lane, *, run=True, github=None, **kwargs):
    host = Host(lane, run=run)
    github = github or FakeGitHub(lane)
    kwargs.setdefault("publisher", lambda: module.REVIEW_PUBLISHER)
    sweep = Sweep(github, lane, host.spawn, state_root=lane.state_root, rows=lambda: list(host.rows), **kwargs)
    return sweep, host, github


def acts(actions, pr=1810):
    return [a["action"] for a in actions if a.get("pr") == pr]


def green(github, head, **override):
    github.checks_by_head[head] = {"deepagents/review": "success", "ci-ok": "success", "DevSkim": "success", **override}


# ---- 审查派发 ----

def test_new_head_is_reviewed_without_operator(lane):
    sweep, host, _ = make(lane)
    assert acts(sweep.tick()) == ["launch"]
    assert lane.gateway.sent == ["pending", "success"]
    assert acts(sweep.tick()) == ["done"]
    assert len(host.spawned) == 1


def _next_base_same_head(lane):
    head, base = (lane.gateway.pr[side]["sha"] for side in ("head", "base"))
    git(lane.source, "checkout", "-q", "--detach", base)
    git(lane.source, "commit", "--allow-empty", "-qm", "advance main")
    new_base = git(lane.source, "rev-parse", "HEAD")
    git(lane.source, "checkout", "-q", "--detach", head)
    return new_base


def test_sweep_freeze_drift_only_on_main_leaves_no_stale_registration_and_launches_new_base(lane, monkeypatch):
    sweep, _, github = make(lane, max_running=1)
    new_base = _next_base_same_head(lane)
    head, old_base = (lane.gateway.pr[side]["sha"] for side in ("head", "base"))
    stub_review_app(lane, monkeypatch)
    freeze = lane._frozen
    exits = []

    def spawn(number, attempt, expected, log, resume, base):
        assert expected == head and resume is None
        cmd = module.run_review_command(number, attempt, expected, "/k", resume, base=base)
        exits.append(module.run_review(cmd[4:], github))
        return 4000

    def advance_during_freeze(data, attempt):
        target = freeze(data, attempt)
        if attempt > 0:
            assert target.base_sha == old_base and target.head_sha == head
            lane.gateway.pr["base"]["sha"] = new_base
        return target

    sweep.spawn = spawn
    with monkeypatch.context() as patch:
        patch.setattr(lane, "_frozen", advance_during_freeze)
        assert acts(sweep.tick()) == ["launch"]
    assert exits == [2] and lane.status(1810) == [] and lane.gateway.sent == []
    assert not list((lane.state_root / "runs").glob("*/target.json"))
    assert acts(sweep.tick()) == ["launch"]
    [row] = lane.status(1810)
    assert exits == [2, 0] and (row["target"]["base_sha"], row["target"]["head_sha"]) == (new_base, head)
    assert row["target"]["merge_base_sha"] == old_base
    assert row["outcome"]["publication"]["state"] == "success" and lane.gateway.sent == ["pending", "success"]
    assert acts(sweep.tick()) == ["done"]


@pytest.mark.parametrize("evidence", ["none", "done-pending", "ambiguous", "published", "binding-reconcile",
                                      "remote-only-pending", "history-unreadable", "unstable-history"])
def test_sweep_old_base_stale_bypasses_only_runs_without_remote_effects_or_reconcile(lane, monkeypatch, evidence):
    sweep, host, github = make(lane)
    old = lane.target(1810, 1)
    folder = lane.state_root / "runs" / old.key
    publisher = module.external_review.StatusPublisher(lane.gateway, old, folder, lane.state_root / "status-locks")
    outcome = {"run_id": old.run_id, "verdict": "STALE", "target": dataclasses.asdict(old)}
    if evidence in ("done-pending", "published", "remote-only-pending"):
        publisher.publish("pending")
        if evidence == "published":
            outcome["publication"] = publisher.publish("success")
        if evidence == "remote-only-pending":
            (folder / "effects" / "status-pending.json").unlink()
            remote = lane.gateway.rows[0]
            # 该轮只在旧记录中出现；读最新状态不够。
            lane.gateway.rows.insert(0, {**remote, "id": remote["id"] + 1, "description": "另一轮"})
    elif evidence == "ambiguous":
        lane.gateway.fault = True
        with pytest.raises(module.external_review.EffectPending):
            publisher.publish("pending")
        lane.gateway.fault = False
    elif evidence == "binding-reconcile":
        marker = module._run_state_path(sweep.folder, old.run_id, "reconcile.json")
        module._save(marker, {"run_id": old.run_id})
    module._save(folder / "outcome.json", outcome)
    if evidence == "none":
        _external_review._seal_stale_history(lane, folder)
    before = lane.status(1810)[0]
    new_base = _next_base_same_head(lane)
    lane.gateway.pr["base"]["sha"] = new_base
    reads = []

    def status_history(head):
        reads.append(head)
        if evidence == "history-unreadable":
            raise module.EvidenceInsufficient("GitHub 状态暂不可读")
        if evidence == "unstable-history":
            raise module.external_review.StatusPaginationDrift("GitHub 状态分页不稳定")
        return lane.gateway.statuses(head)

    monkeypatch.setattr(github, "status_history", status_history)

    if evidence == "none":
        assert acts(sweep.tick()) == ["launch"]
        assert host.spawned == [(1810, 1, old.head_sha)]
        new = next(row for row in lane.status(1810) if row["target"]["base_sha"] == new_base)
        assert new["outcome"]["publication"]["state"] == "success"
    elif evidence in ("history-unreadable", "unstable-history"):
        [action] = sweep.tick()
        assert action["action"] == "needs-reconcile" and action["run_id"] == old.run_id
        assert not host.spawned and not lane.gateway.sent
    else:
        # 更晚的无副作用 STALE 也不能掩盖前轮已有状态或未决对账。
        later = lane.target(1810, 2)
        later_folder = lane.state_root / "runs" / later.key
        module._save(later_folder / "outcome.json", {"run_id": later.run_id, "verdict": "STALE", "target": dataclasses.asdict(later)})
        _external_review._seal_stale_history(lane, later_folder)
        lane.gateway.pr["base"]["sha"] = _next_base_same_head(lane)
        sent = lane.gateway.sent[:]
        [action] = sweep.tick()
        assert action["action"] == "needs-reconcile" and action["run_id"] == old.run_id
        assert host.spawned == [] and lane.gateway.sent == sent
    assert reads and set(reads) == {old.head_sha}
    assert next(row for row in lane.status(1810) if row["target"]["run_id"] == old.run_id) == before


def test_sweep_bypassing_late_stale_does_not_revive_superseded_current_base_run(lane):
    sweep, host, _ = make(lane)
    old_base = lane.gateway.pr["base"]["sha"]
    new_base = _next_base_same_head(lane)
    lane.gateway.pr["base"]["sha"] = new_base
    earlier = lane.target(1810, 1)
    # 历史故障：B1 已冻结，B2 先登记，B1 随后落盘并记 STALE。不得续跑已被取代的 B2。
    lane.gateway.pr["base"]["sha"] = old_base
    stale = lane.target(1810, 1)
    folder = lane.state_root / "runs" / stale.key
    module._save(folder / "outcome.json", {"run_id": stale.run_id, "verdict": "STALE", "target": dataclasses.asdict(stale)})
    _external_review._seal_stale_history(lane, folder)
    lane.gateway.pr["base"]["sha"] = new_base
    assert (earlier.registration_seq, stale.registration_seq) == (1, 2)
    assert acts(sweep.tick()) == ["launch"]
    assert host.spawned == [(1810, 2, earlier.head_sha)]
    newest = max(lane.status(1810), key=lambda row: row["target"]["registration_seq"])
    assert newest["target"]["base_sha"] == new_base and newest["outcome"]["publication"]["state"] == "success"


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
    """main 前进不重开同 head 双审，但旧 base 的完成不能代表当前坐标已审完。"""
    sweep, host, _ = make(lane)
    sweep.tick()
    git(lane.source, "checkout", "-q", "-b", "main-next", lane.gateway.pr["base"]["sha"])
    (lane.source / "unrelated").write_text("main moved\n")
    git(lane.source, "add", ".")
    git(lane.source, "commit", "-qm", "main moved")
    lane.gateway.pr["base"]["sha"] = git(lane.source, "rev-parse", "HEAD")
    git(lane.source, "checkout", "-q", lane.gateway.pr["head"]["sha"])
    assert acts(sweep.tick()) == ["needs-reconcile"]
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
    target = lane.target(1810, 1)     # 子进程已登记 attempt 1……
    host.rows.clear()                 # ……然后中断，没有结论
    assert acts(sweep.tick()) == ["resume-review"]
    module._resume_marker(sweep.folder, target.run_id).touch()
    host.rows.clear()
    assert acts(sweep.tick()) == ["needs-operator"]
    assert [s[1] for s in host.spawned] == [1, 1]


def test_unpublished_outcome_is_resumed_once_then_needs_reconcile(lane):
    """F6：outcome 已存但终态没发布，不算完成；同一 attempt 续跑一次走受管对账与发布，再不成报 needs-reconcile。"""
    sweep, host, _ = make(lane, run=False)
    _leave_unpublished_outcome(lane)
    assert acts(sweep.tick()) == ["resume-publish"]
    module._resume_marker(sweep.folder, lane.status(1810)[0]["target"]["run_id"]).touch()
    host.rows.clear()
    assert acts(sweep.tick()) == ["needs-reconcile"]


def _leave_unpublished_outcome(lane):
    lane.review_pr(1810)
    row = lane.status(1810)[0]
    path = lane.state_root / "runs" / ReviewTarget(**row["target"]).key / "outcome.json"
    saved = json.loads(path.read_text())
    saved.pop("publication")
    path.write_text(json.dumps(saved))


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
    coords = _external_review.load_target(lane.gateway, 1810)
    target = lane._frozen({**coords, "pr_number": int(f"9{name}")}, 1)
    folder = lane.state_root / "runs" / target.key
    binding = dataclasses.asdict(target)
    module._save(folder / "target.json", binding)
    results = []
    for model in MODELS:
        dispatch = {"target": binding, "mode": "review", "model": model, "launch_id": model,
                    **{k: binding[k] for k in ("run_id", "pr_number", "head_sha", "base_sha",
                                                "merge_base_sha", "controller_code_head")}}
        limited = rate_limited and model == MODELS[-1]
        module._save(folder / model / "launch.json", dispatch)
        module._save(folder / model / "receipt.json", {**dispatch, "status": "failed",
                     **({"failure_code": "rate_limited"} if limited else {})})
        results.append(dataclasses.asdict(module.external_review.ReviewOutcome(model, "FAILED", None, "fixture")))
    outcome = folder / "outcome.json"
    module._save(outcome, {"run_id": target.run_id, "target": binding, "verdict": verdict or "FAILED",
                 "state": "success" if verdict == "PASS" else "error", "reviews": results if reviews else []})
    os.utime(outcome, (ended, ended))
    return target.run_id


def test_two_rate_limited_runs_hold_new_reviews_for_30_minutes_with_one_log_line(lane, capsys):
    github = FakeGitHub(lane)
    second = copy.deepcopy(lane.gateway.pr)
    second["number"] = 1811
    github.extra_pulls = [second]
    clock = {"t": T0}
    sweep, host, _ = make(lane, run=False, github=github, now=lambda: datetime.fromtimestamp(clock["t"], timezone.utc))
    older = finished_run(lane, "01", T0 - 600)
    newer = finished_run(lane, "02", T0 - 300)
    actions = sweep.tick()
    assert acts(actions, 1810) == acts(actions, 1811) == ["review-backoff"] and host.spawned == []
    module.report(actions, "review-sweep ")
    lines = capsys.readouterr().out.splitlines()
    assert len(lines) == 1 and lines[0].startswith('review-sweep {"action": "rate-limit-backoff"')
    logged = json.loads(lines[0].removeprefix("review-sweep "))
    assert logged["runs"] == [newer, older] and logged["held"] == [1810, 1811]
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


def test_withdrawal_continues_during_rate_limit_backoff(lane):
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
    finished_run(lane, "01", T0 - 600)
    finished_run(lane, "02", T0 - 300)
    actions = sweep.tick()
    assert any(a["action"] == "rate-limit-backoff" for a in actions) and host.spawned == []
    assert "check-report" in acts(actions, 1810) and "needs-human-confirm" in acts(actions, 1811)
    assert github.calls == [("disable", 1811)]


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
    command = " ".join(module.run_review_command(5, 1, "a" * 40, "/k", base="c" * 40)[1:])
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
            return {"head": "b" * 40, "auto_merge": False}
        def open_pulls(self):
            return module.OpenPullInventory([{"number": 5, "head": {"sha": "b" * 40}, "auto_merge": None}], {})
        def allow_auto_merge(self):
            return False
    assert module.run_review(["--pr", "5", "--attempt", "1", "--expect-head", "a" * 40, "--expect-base", "c" * 40,
                              "--private-key", "/k"],
                             GitHub()) == 3
    assert called == []
    assert module.run_review(["--pr", "5", "--attempt", "1", "--expect-head", "b" * 40, "--expect-base", "c" * 40,
                              "--private-key", "/k"],
                             GitHub()) == 0
    assert called == [["review-pr", "--pr", "5", "--attempt", "1", "--expect-head", "b" * 40, "--private-key", "/k",
                       "--require-non-draft", "--expect-base", "c" * 40, "--create-only"]]


def test_head_advance_between_child_admission_and_external_review_does_not_register(lane, monkeypatch):
    github = FakeGitHub(lane)
    expected = lane.gateway.pr["head"]["sha"]
    ext = module.external_review

    def advance_on_app_verify():
        lane.gateway.pr["head"]["sha"] = lane.gateway.pr["base"]["sha"]

    monkeypatch.setattr(ext, "load_identity", lambda *a: None)
    monkeypatch.setattr(ext, "ReviewAppClient", lambda *a, **k: nullcontext(SimpleNamespace(verify=advance_on_app_verify)))
    monkeypatch.setattr(ext, "ReviewGateway", lambda _: lane.gateway)
    monkeypatch.setattr(ext, "ExternalReview", lambda _: lane)
    assert module.run_review(["--pr", "1810", "--attempt", "1", "--expect-head", expected,
                              "--expect-base", lane.gateway.pr["base"]["sha"],
                              "--private-key", "/k"],
                             github) == 2
    assert lane.status(1810) == [] and lane.gateway.sent == []
    assert not (lane.state_root / "runs/launches").exists()


@pytest.mark.parametrize("work", ["launch", "review", "publish"])
def test_draft_at_app_handoff_refuses_sweep_without_spending_resume(lane, monkeypatch, work):
    github = FakeGitHub(lane)
    if work == "review":
        lane.target(1810, 1)
    elif work == "publish":
        _leave_unsent_pass(lane, monkeypatch)
    runs, sent = lane.status(1810), list(lane.gateway.sent)
    stub_review_app(lane, monkeypatch, lambda: lane.gateway.pr.update(draft=True))
    with monkeypatch.context() as reject:
        reject.setattr(lane, "run_reviewers", lambda *_: pytest.fail("草稿不得启动模型"))
        resume = None
        if runs:
            target = runs[0]["target"]
            resume = module.ResumeRun(target["base_sha"], target["run_id"], work == "publish",
                                      target["controller_code_head"])
        cmd = module.run_review_command(1810, 1, lane.gateway.pr["head"]["sha"], "/k", resume,
                                        base=lane.gateway.pr["base"]["sha"])
        assert module.run_review(cmd[4:], github) == 2
    assert lane.status(1810) == runs and lane.gateway.sent == sent
    assert not list((lane.state_root / "sweep").glob("*.resumes"))
    assert not list((lane.state_root / "sweep").glob("*.reconcile.json"))
    if work == "launch":
        # 手动仍可审 draft 并保留双 PASS；正式 success 须等 PR ready。
        command = ["review-pr", "--pr", "1810", "--private-key", "/k"]
        assert module.external_review.main(command) == 2
        [row] = lane.status(1810)
        assert row["outcome"]["verdict"] == "PASS" and "publication" not in row["outcome"]
        assert len(row["outcome"]["reviews"]) == 2 and lane.gateway.sent == ["pending"]
        stub_review_app(lane, monkeypatch)
        lane.gateway.pr["draft"] = False
        assert module.external_review.main(command) == 0
        assert lane.gateway.sent == ["pending", "success"]
        assert lane.status(1810)[0]["target"]["run_id"] == row["target"]["run_id"]


@pytest.mark.parametrize("obstacle", ["target-mounted", "other-head-mounted", "other-head-unknown",
                                      "repo-enabled", "list-unreadable", "repo-reenabled"])
def test_run_review_rechecks_native_auto_merge_before_review_or_resume(lane, monkeypatch, obstacle):
    github = FakeGitHub(lane)
    if obstacle == "target-mounted":
        github.states[1810] = {"auto_merge": True}
    elif obstacle.startswith("other-head"):
        _more_pulls(lane, github, [1811])
        other = github.extra_pulls[0]
        other["head"]["sha"] = lane.gateway.pr["base"]["sha"]
        if obstacle == "other-head-mounted":
            other["auto_merge"] = {}
        else:
            del other["auto_merge"]
    elif obstacle == "repo-enabled":
        github.allow_auto_merge = lambda: True
    elif obstacle == "repo-reenabled":
        github.allow_auto_merge = iter([False, True]).__next__
    else:
        github.open_pulls = _hang
    called = []
    monkeypatch.setattr(module.external_review, "main", lambda argv: called.append(argv) or 0)
    assert module.run_review(["--pr", "1810", "--attempt", "2", "--expect-head", lane.gateway.pr["head"]["sha"],
                              "--expect-base", lane.gateway.pr["base"]["sha"],
                              "--private-key", "/k"], github) == 3
    assert called == [] and github.calls == (
        [("disable", 1810), ("disable", 1811)] if obstacle.startswith("other-head") else [("disable", 1810)])


def test_child_withdraws_listed_mounts_on_target_detail_timeout(lane, monkeypatch):
    github = FakeGitHub(lane)
    _more_pulls(lane, github, [1811, 1812])
    other, unknown = github.extra_pulls
    other["head"]["sha"] = lane.gateway.pr["base"]["sha"]
    other["auto_merge"] = {}
    del unknown["auto_merge"]
    github.pr = _hang
    monkeypatch.setattr(module.external_review, "main", lambda *_: pytest.fail("不得进入正式入口"))
    cmd = module.run_review_command(1810, 1, lane.gateway.pr["head"]["sha"], "/k",
                                    base=lane.gateway.pr["base"]["sha"])
    assert module.run_review(cmd[4:], github) == 3
    assert github.calls == [("disable", 1810), ("disable", 1811), ("disable", 1812)]


@pytest.mark.parametrize("obstacle", ["mount", "pagination"])
@pytest.mark.parametrize(("work", "exhausted"), [("publish", "needs-reconcile"), ("review", "needs-operator")])
@pytest.mark.parametrize("execution_fails", [False, True])
def test_rejected_child_does_not_spend_resume_but_entered_child_does(
    lane, monkeypatch, obstacle, work, exhausted, execution_fails
):
    if work == "publish":
        lane.gateway.repository["allow_auto_merge"] = True
        with pytest.raises(module.external_review.EffectPending, match="保留 PASS 待补发"):
            lane.review_pr(1810)
        lane.gateway.repository["allow_auto_merge"] = False
        assert lane.gateway.sent == ["pending"]
    else:
        lane.target(1810, 1)
    original = lane.status(1810)[0]["target"]
    sweep, _, github = make(lane)
    child = FakeGitHub(lane)
    if obstacle == "mount":
        child.states[1810] = {"auto_merge": True}
    else:
        child.open_pulls = _hang
    monkeypatch.setattr(module, "STATE_ROOT", lane.state_root)
    exits = []
    stub_review_app(lane, monkeypatch)
    if execution_fails:
        owner, name = (lane.gateway, "set_status") if work == "publish" else (lane, "run_reviewers")

        def failed(*args):
            raise module.external_review.EffectPending("模拟执行中断")

        monkeypatch.setattr(owner, name, failed)

    def spawn(number, attempt, head, log, resume, base):
        cmd = module.run_review_command(number, attempt, head, "/k", resume=resume, base=base)
        exits.append(module.run_review(cmd[4:], child))
        return 4000 + len(exits)

    sweep.spawn = spawn
    # 父进程见安全；子进程在正式入口前发现不安全，本轮拒跑但不消费唯一一次恢复。
    assert acts(sweep.tick()) == [f"resume-{work}"]
    assert exits == [3] and not list(sweep.folder.glob("*.resumes"))
    assert not list(sweep.folder.glob("*.reconcile.json"))
    child.open_pulls = FakeGitHub(lane).open_pulls
    child.states.clear()
    assert acts(sweep.tick()) == ["resume-dispatch-backoff"]
    retry_at = sweep.now() + module.timedelta(seconds=module.LAUNCH_BACKOFF_SECONDS)
    sweep.now = lambda: retry_at
    assert acts(sweep.tick()) == [f"resume-{work}"]
    assert exits == [3, 2 if execution_fails else 0]
    assert list(sweep.folder.glob("*.resumes"))
    if execution_fails:
        assert acts(sweep.tick()) == [exhausted]
    else:
        [result] = lane.status(1810)
        assert result["target"] == original and result["outcome"]["publication"]["state"] == "success"
        assert lane.gateway.sent == ["pending", "success"]
        assert acts(sweep.tick()) == ["done"]
    assert len(exits) == 2
    # 即使两个父进程均在标记落盘前派出了子进程，第二个子进程也不能重复执行。
    binding = module.ResumeRun(original["base_sha"], original["run_id"], work == "publish")
    cmd = module.run_review_command(1810, 1, original["head_sha"], "/k", resume=binding)
    assert module.run_review(cmd[4:], child) == module.external_review.RECONCILE_EXIT


def test_behind_pr_is_reviewed_without_automatic_branch_update(lane):
    github = FakeGitHub(lane)
    github.states[1810] = {"mergeable_state": "behind"}
    sweep, host, _ = make(lane, github=github, auto_merge=True)
    assert acts(sweep.tick()) == ["launch", "check-report"] and len(host.spawned) == 1
    assert github.calls == []


# ---- 合入 ----

def test_no_merge_unless_ci_ok_is_required(lane):
    github = FakeGitHub(lane, required=("deepagents/review",))
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    green(github, lane.gateway.pr["head"]["sha"])
    actions = sweep.tick()
    assert any(a["action"] == "merge-protection-mismatch" for a in actions)
    assert not [c for c in github.calls if c[0] == "merge"]


def test_all_green_cannot_enable_sweep_writes(lane):
    sweep, _, github = make(lane, auto_merge=True)
    green(github, lane.gateway.pr["head"]["sha"])
    report = next(a for a in sweep.tick() if a["action"] == "check-report")
    assert set(report["checks"].values()) == {"success"}
    assert report["scope"] == "diagnostic-only" and github.calls == []


def test_moved_head_is_not_merged(lane):
    github = FakeGitHub(lane)
    github.states[1810] = {"head": "0" * 40}
    green(github, "0" * 40)
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    assert acts(sweep.tick()) == ["head-moved"] and github.calls == []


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
    lane.gateway.pr["base"]["sha"] = "e" * 40
    github.states[1810] = {"changed_files": 3001, "base": "e" * 40, "auto_merge": True}
    github.files[1810] = [{"filename": f"x/{i}", "status": "added", "changes": 1} for i in range(3000)]
    green(github, lane.gateway.pr["head"]["sha"])
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    result = next(a for a in sweep.tick() if a["action"] == "evidence-insufficient")
    assert "文件清单不全" in result["reason"]
    assert github.calls == [("disable", 1810)]  # 不合入；挂着的 auto-merge 撤掉；不升级成人工确认


def test_pr_detail_failure_preserves_other_diagnostics_without_dispatch(lane):
    """必要详情读取失败时仍报告其他诊断，但不派审。"""
    github = FakeGitHub(lane)
    other = copy.deepcopy(lane.gateway.pr)
    other["number"] = 1805
    github.extra_pulls = [other]
    github.fail[1805] = {"pr"}
    head = lane.gateway.pr["head"]["sha"]
    green(github, head)
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    actions = sweep.tick()
    assert acts(actions, 1805) == ["error"]   # 状态读不到：失败关闭
    assert ("disable", 1805) in github.calls
    assert acts(actions, 1810) == ["native-auto-merge-repo-blocked", "check-report"]
    assert not lane.gateway.sent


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


def test_sweep_carries_no_app_identity_and_uses_shared_repo():
    """F8：sweep 不构造 App 身份（审查身份归 external_review）；仓库名取共享的 workunit.REPO。"""
    from pathlib import Path

    from pilot1742 import workunit
    source = Path(module.__file__).read_text()
    assert "AppIdentity" not in source and "175617978" not in source and "179444545" not in source
    assert module.GhCli().repository == workunit.REPO


@pytest.mark.skipif(not hasattr(_external_review, "_advance_main"), reason="需要 #1913 的补丁沿用与 _advance_main")
def test_main_advance_then_catch_up_costs_no_extra_model_calls(lane, env):
    """组合（独审 test_zz_1939_x_1913）：审过 → main 前进（不重审同 head）→ 操作员追平 → 新 head 按补丁沿用，模型只调用一轮。"""
    github = FakeGitHub(lane)
    sweep, host, _ = make(lane, github=github, auto_merge=True)
    assert "launch" in acts(sweep.tick())
    first = lane.gateway.pr["head"]["sha"]
    green(github, first, **{"ci-ok": "pending"})
    launches = (lane.state_root / "runs" / "launches").read_text()
    _external_review._advance_main(lane, env)            # 模拟操作员追平后 GitHub 报出新 head
    caught_up = lane.gateway.pr["head"]["sha"]
    lane.gateway.pr["head"]["sha"] = first               # update 落地前：PR 仍是旧 head，落后
    github.states[1810] = {"mergeable_state": "behind"}
    actions = sweep.tick()
    assert acts(actions) == ["needs-reconcile", "check-report"] and github.calls == []
    lane.gateway.pr["head"]["sha"] = caught_up
    github.states[1810] = {"mergeable_state": "clean"}
    actions = sweep.tick()
    assert "launch" in acts(actions)
    assert (lane.state_root / "runs" / "launches").read_text() == launches   # 新 head 沿用，不再调用模型
    # 目录名以 base 开头，按名字排序取 [-1] 是随机的；按 head 找追平后的那个 run
    assert next(r for r in lane.status(1810) if r["target"]["head_sha"] == caught_up)["outcome"].get("reused_from")


# ---- 第二轮独审（d0fa06f9）I1/I2 与 Nit ----


BOUND = [{"context": "deepagents/review", "app_id": 5486877}, {"context": "ci-ok", "app_id": 15368}]


@pytest.mark.parametrize(("rules", "trusted"), [
    ({"strict": True, "checks": BOUND}, {"deepagents/review": 5486877, "ci-ok": 15368}),
    ({"strict": False, "checks": BOUND}, {}),
    ({"strict": True, "checks": [BOUND[0], {"context": "ci-ok", "app_id": None}, {"context": "x", "app_id": -1}]},
     {"deepagents/review": 5486877, "ci-ok": None, "x": None}),
])
@pytest.mark.parametrize("enforce_admins", [True, False])
def test_required_checks_preserve_unbound_contexts_under_strict_enforced_protection(monkeypatch, rules, trusted, enforce_admins):
    """I2：strict 关着一个都不算（会拿旧 base 上的结论合入）；enforce_admins 关着也不算（管理员身份可绕过保护）；
    未绑定来源 App 的配置须可见，不得与缺项混淆。"""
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
def test_ci_only_pr_is_not_human_gated(lane, path):
    """只改 CI 或 DevSkim 配置仍不触发人工确认。"""
    github = FakeGitHub(lane)
    head = lane.gateway.pr["head"]["sha"]
    github.files[1810] = [{"filename": path, "status": "modified", "changes": 3}]
    green(github, head)
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    actions = acts(sweep.tick())
    assert "needs-human-confirm" not in actions and "check-report" in actions
    assert github.calls == []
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


# ---- 多 PR 夹具 ----

def _more_pulls(lane, github, numbers):
    """同仓的其他 PR，各有自己的 head（f"{号码:040d}"），检查结论互不串。"""
    for number in numbers:
        other = copy.deepcopy(lane.gateway.pr)
        other["number"] = number
        other["head"]["sha"] = f"{number:040d}"
        github.extra_pulls.append(other)


def test_never_merges_without_both_required_checks_green_on_exact_head(lane):
    github = FakeGitHub(lane)
    head = lane.gateway.pr["head"]["sha"]
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    for missing in ({"ci-ok": "pending"}, {"ci-ok": None}, {"deepagents/review": "pending"},
                    {"deepagents/review": None}):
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
    assert all(line.startswith("review-sweep {") for line in lines) and "check-report" in [a["action"] for a in logged]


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
    line = json.loads(capsys.readouterr().out.strip().splitlines()[-1].removeprefix("review-sweep "))
    assert line["action"] == "round-skipped" and line["unreadable"] == source
    assert host.spawned == []
    assert github.calls == ([("disable", 1810)] if broken == "rows" else [])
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

    def child(number, attempt, head, log, resume, base):  # 子进程：review-pr 失败即退出，sweep 只拿到 pid
        assert resume is None
        host.spawned.append((number, attempt, head))
        with pytest.raises(IdentityError):
            lane.review_pr(number, attempt, expected_head_sha=head, expected_base_sha=base)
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
    """兼容旧部署参数，模板不得为 R29 改写。"""
    import plistlib
    from pathlib import Path
    plist = Path(module.__file__).resolve().parents[2] / "launchd" / "com.newchanlun.deepagents-executor.plist"
    args = plistlib.loads(plist.read_bytes())["ProgramArguments"]
    assert args[args.index("serve"):args.index("serve") + 2] == ["serve", "--loop"]
    assert "--review-sweep" in args and "--review-sweep-auto-merge" in args
    assert args[args.index("--review-sweep-max-running") + 1] == "3"


def test_plist_flags_withdraw_then_dispatch_on_next_clean_round_without_put(lane, monkeypatch, tmp_path, capsys):
    import plistlib
    from pathlib import Path

    from pilot1742 import external_review

    plist = Path(module.__file__).resolve().parents[2] / "launchd" / "com.newchanlun.deepagents-executor.plist"
    arguments = plistlib.loads(plist.read_bytes())["ProgramArguments"]
    flags = [arg for arg in arguments if arg in ("--review-sweep", "--review-sweep-auto-merge")]
    rounds = []
    cli, argv = _fake_serve(monkeypatch, tmp_path, rounds=rounds)
    host = Host(lane, run=False)
    github = FakeGitHub(lane)
    github.states[1810] = {"auto_merge": True}
    green(github, lane.gateway.pr["head"]["sha"])
    wire = []
    api = module.GhCli()
    monkeypatch.setattr(api, "_gh", lambda *args: wire.append(args) or "")
    monkeypatch.setattr(github, "disable_auto_merge", api.disable_auto_merge)
    monkeypatch.setattr(module, "GhCli", lambda: github)

    def local_lane(gateway, *, reuse_readback):
        assert gateway is None and reuse_readback == github.reuse_readback
        return lane

    monkeypatch.setattr(module, "ExternalReview", local_lane)
    monkeypatch.setattr(module, "spawner", lambda key: host.spawn)
    monkeypatch.setattr(module, "STATE_ROOT", lane.state_root)
    monkeypatch.setattr(external_review, "IDENTITY_CONFIG", tmp_path / "absent.json")
    # 保留真实 serve_round 和 Sweep，只隔离宿主进程表及状态目录。
    real_sweep = module.Sweep
    monkeypatch.setattr(module, "Sweep", lambda *args, **kwargs: real_sweep(
        *args, **kwargs, state_root=lane.state_root, rows=lambda: host.rows))
    with pytest.raises(_StopServe):
        cli.main(argv + flags)
    assert lane.gateway.sent == [] and host.spawned == []
    assert "auto-merge-disabled-pre-cutover" in capsys.readouterr().out
    assert wire == [("pr", "merge", "1810", "-R", f"github.com/{api.repository}", "--disable-auto")]
    github.states[1810] = {"auto_merge": False}
    (lane.state_root / "sweep" / "serve-round.last").unlink()
    with pytest.raises(_StopServe):
        cli.main(argv + flags)
    assert [n for n, _, _ in host.spawned] == [1810]
    assert len(wire) == 1
    assert github.calls == []


def test_legacy_auto_merge_flag_defaults_off(monkeypatch, tmp_path):
    """默认不加只读 CI 诊断；原生撤销不受旧开关控制。"""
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
    github.states[1810]["auto_merge"] = broken == "pr_files"
    if broken == "pr":
        github.fail[1810] = {"pr"}
    else:
        setattr(github, broken, _raise)
    if broken == "checks":  # 检查在人工确认类判定之后读；读不到时普通 PR 同样失败关闭
        github.files[1810] = [{"filename": "src/x.py", "status": "modified", "changes": 1}]
        github.states[1810]["auto_merge"] = True  # 可选诊断失败不改变对已确认挂载的撤销。
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    result = next(a for a in sweep.tick() if a.get("pr") == 1810 and a.get("auto_merge_withdrawn"))
    assert result["action"] in ("error", "evidence-insufficient")
    assert github.calls == [("disable", 1810)]


@pytest.mark.parametrize("failure", ["http", "timeout"])
def test_optional_branch_protection_failure_preserves_launch_and_resume(lane, failure):
    _leave_unpublished_outcome(lane)
    github = FakeGitHub(lane)
    _more_pulls(lane, github, [1811])
    fresh_head = github.extra_pulls[0]["head"]["sha"] = lane.gateway.pr["base"]["sha"]
    github.required_checks = _hang if failure == "timeout" else _raise
    sweep, host, _ = make(lane, run=False, github=github, auto_merge=True)
    actions = sweep.tick()
    assert any(a["action"] == "evidence-insufficient" and a.get("scope") == "diagnostic-only"
               and "必需检查" in a["reason"] for a in actions)
    assert acts(actions, 1810) == ["resume-publish"] and acts(actions, 1811) == ["launch"]
    assert host.spawned == [(1810, 1, lane.gateway.pr["head"]["sha"]), (1811, 1, fresh_head)]
    assert github.calls == []


def test_gh_calls_have_a_timeout_and_a_timeout_is_an_unreadable_source(monkeypatch):
    """kimi 高 2：每个 gh 调用带超时；超时转成 SourceUnreadable，写明是哪个接口。"""
    import subprocess
    seen = []
    def run(command, **kwargs):
        seen.append(kwargs.get("timeout"))
        raise subprocess.TimeoutExpired(command, kwargs["timeout"])
    monkeypatch.setattr(module.subprocess, "run", run)
    cli = module.GhCli("Newchanlun/NewChanlun", timeout=7)
    for call in (cli.open_pulls, lambda: cli.pr(5), lambda: cli.checks(5, {"head": HEAD}, BINDINGS, []),
                 cli.required_checks, cli.allow_auto_merge, lambda: cli.pr_files(5),
                 lambda: cli.disable_auto_merge(5)):
        with pytest.raises(SourceUnreadable) as caught:
            call()
        assert "timed out after 7s" in str(caught.value) and caught.value.source.startswith("github")
    assert seen and all(t == 7 for t in seen)
    assert module.GhCli().timeout == module.GH_TIMEOUT_SECONDS > 0


@pytest.mark.parametrize("where", ["pr", "pr_files"])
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
    assert "check-report" in [a["action"] for a in hook()]


@pytest.mark.parametrize("fail", ["timeout", "exception"])
def test_optional_ci_diagnostic_failure_does_not_delay_another_head(lane, monkeypatch, fail):
    lane.review_pr(1810)
    sweep, host, github = make(lane, run=False, auto_merge=True)
    _more_pulls(lane, github, [1811])
    fresh_head = github.extra_pulls[0]["head"]["sha"] = lane.gateway.pr["base"]["sha"]
    checks = github.checks
    monkeypatch.setattr(github, "review_status", lambda *args: "success")

    def diagnostic(number, *args):
        if number == 1810:
            (_hang if fail == "timeout" else _raise)()
        return checks(number, *args)

    monkeypatch.setattr(github, "checks", diagnostic)
    actions = sweep.tick()
    assert acts(actions, 1810) == ["done", "evidence-insufficient"]
    assert acts(actions, 1811) == ["launch", "check-report"]
    assert host.spawned == [(1811, 1, fresh_head)] and github.calls == []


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
    assert [a["pr"] for a in actions if a["action"] == "source-unreadable"] == [1810, 1811]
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


@pytest.mark.parametrize("where", ["pr", "pr_files"])
def test_timeout_withdraws_native_auto_merge_and_merges_nothing(lane, capsys, where):
    """kimi 阻断：gh 超时也不能留下原生 auto-merge 的旁路。超时后凡没能确认不触及两类、又挂着（或不知道挂没挂）
    auto-merge 的 PR 都尽力撤掉并记一行；本轮一个 PR 也不合入（读阶段超时发生在任何写之前）。"""
    github = FakeGitHub(lane)
    _armed_sensitive_and_green_neighbour(lane, github)
    original = getattr(github, where)
    setattr(github, where, lambda number, *a: _hang() if number == 1810 else original(number, *a))
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    assert ServeRound(sweep, clock=Clock())() is None
    lines = [json.loads(line.removeprefix("review-sweep ")) for line in capsys.readouterr().out.splitlines()]
    assert lines[-1]["action"] == "round-skipped"
    action = "fail-closed-withdraw"
    assert {"pr": 1810, "action": action, "auto_merge_withdrawn": True}.items() <= next(
        a for a in lines if a.get("pr") == 1810 and a["action"] == action).items()
    assert github.calls == [("disable", 1810)] * 2


def test_auto_merge_state_missing_from_pull_list_counts_as_armed(lane):
    github = FakeGitHub(lane)
    del lane.gateway.pr["auto_merge"]
    github.states[1810] = {}
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    github.pr = _hang
    with pytest.raises(SourceUnreadable) as caught:
        sweep.tick()
    assert github.calls == [("disable", 1810)] * 2
    assert caught.value.actions[-1]["action"] == "fail-closed-withdraw"
    assert caught.value.actions[-1]["auto_merge_withdrawn"] is True


def test_fail_closed_withdrawal_continues_after_timeout(lane):
    github = FakeGitHub(lane)
    _armed_sensitive_and_green_neighbour(lane, github)
    lane.gateway.pr["auto_merge"] = None  # 让读取先超时，进入失败关闭撤销分支
    read = github.pr
    github.pr = lambda number: _hang() if number == 1810 else read(number)
    github.committed[lane.gateway.pr["head"]["sha"]] = _ago(0)
    github.committed[f"{1805:040d}"] = _ago(1)
    def disable(number):
        github.calls.append(("disable", number))
        if number == 1810:
            _hang()

    github.disable_auto_merge = disable
    sweep, host, _ = make(lane, run=False, github=github, auto_merge=True)
    with pytest.raises(SourceUnreadable) as caught:
        sweep.tick()
    reports = [a for a in caught.value.actions if a["action"] == "fail-closed-withdraw"]
    assert [(a["pr"], a["auto_merge_withdrawn"]) for a in reports] == [(1810, False), (1805, True)]
    assert "timed out" in reports[0]["withdraw_error"]
    assert github.calls == [("disable", 1810), ("disable", 1805)] and host.spawned == []


@pytest.mark.parametrize("withdraw_timeout", [False, True])
def test_second_pr_read_timeout_withdraws_even_when_first_read_was_unarmed(lane, monkeypatch, withdraw_timeout):
    sweep, host, github = make(lane, run=False, auto_merge=True)
    lane.gateway.pr["auto_merge"] = None
    original_pr = github.pr
    reads, attempts = [], []

    def pr(number):
        if reads:
            _hang()
        state = original_pr(number)
        assert state["auto_merge"] is False
        reads.append(number)
        return state

    def disable(number):
        attempts.append(number)
        if withdraw_timeout:
            _hang()

    monkeypatch.setattr(github, "pr", pr)
    monkeypatch.setattr(github, "disable_auto_merge", disable)
    with pytest.raises(SourceUnreadable) as caught:
        sweep.tick()
    result = next(a for a in caught.value.actions if a["action"] == "fail-closed-withdraw")
    assert reads == attempts == [1810]
    assert result["auto_merge_withdrawn"] is not withdraw_timeout
    assert host.spawned == [] and github.calls == []


def test_native_auto_merge_is_withdrawn_for_sensitive_pr_even_without_legacy_flag(lane):
    sweep, _, github = make(lane)
    github.files[1810] = [{"filename": ".env"}]
    github.states[1810] = {"auto_merge": True}
    assert all(a["action"] != "needs-human-confirm" for a in sweep.tick())
    assert github.calls == [("disable", 1810)]


def test_stale_pr_with_native_auto_merge_is_not_reviewed_but_withdrawal_is_logged(lane, capsys):
    sweep, host, github = make(lane)
    lane.gateway.pr.update(updated_at="2026-01-01T00:00:00Z", auto_merge={"merge_method": "merge"})
    module.report(sweep.tick())
    logged = json.loads(capsys.readouterr().out)
    assert logged["action"] == "stale-pr" and logged["auto_merge_withdrawn"] is True
    assert host.spawned == [] and github.calls == [("disable", 1810)]


@pytest.mark.parametrize("blocked_work", ["launch", "resume"])
@pytest.mark.parametrize("source", ["detail-mounted", "list-unknown", "detail-unreadable", "non-main-mounted"])
def test_unconfirmed_native_withdrawal_blocks_the_entire_repo(lane, monkeypatch, blocked_work, source):
    if blocked_work == "resume":
        _leave_unpublished_outcome(lane)
    sweep, host, github = make(lane, run=False)
    _same_head_pulls(lane, github, [1811])
    _more_pulls(lane, github, [1812])
    github.extra_pulls[1]["head"]["sha"] = lane.gateway.pr["base"]["sha"]
    if source == "detail-mounted":
        github.states[1811] = {"auto_merge": True}
    elif source == "list-unknown":
        del github.extra_pulls[0]["auto_merge"]
    elif source == "detail-unreadable":
        github.fail[1811] = {"pr"}
    else:
        github.extra_pulls[0]["base"]["ref"] = "other"
        github.extra_pulls[0]["auto_merge"] = {}
    monkeypatch.setattr(github, "disable_auto_merge", _raise)
    actions = sweep.tick()
    assert next(a for a in actions if a.get("pr") == 1811)["auto_merge_withdrawn"] is False
    assert acts(actions, 1810) == acts(actions, 1812) == ["native-auto-merge-repo-blocked"]
    assert not list(sweep.folder.glob("*.resumes"))
    assert launched(actions) == [] and host.spawned == []


@pytest.mark.parametrize("second_mount", ["known", "unknown"])
def test_first_listed_mount_timeout_does_not_skip_second_or_dispatch(lane, monkeypatch, second_mount):
    _leave_unsent_pass(lane, monkeypatch)
    sweep, host, github = make(lane, run=False)
    healthy_head = _pull_pushed(lane, github, 1811, 1)
    _more_pulls(lane, github, [1808, 1809])
    first, second = github.extra_pulls[-2:]
    first["auto_merge"] = {}
    if second_mount == "known":
        second["auto_merge"] = {}
    else:
        del second["auto_merge"]

    def disable(number):
        github.calls.append(("disable", number))
        if number == first["number"]:
            _hang()

    monkeypatch.setattr(github, "disable_auto_merge", disable)
    actions = sweep.tick()
    assert github.calls == [("disable", n) for n in (1808, 1809)]
    reports = {a["pr"]: a for a in actions if "auto_merge_withdrawn" in a}
    assert reports[1808]["auto_merge_withdrawn"] is False and "timed out" in reports[1808]["withdraw_error"]
    assert reports[1809]["auto_merge_withdrawn"] is True
    assert acts(actions, 1810) == acts(actions, 1811) == ["native-auto-merge-repo-blocked"]
    assert github.extra_pulls[0]["head"]["sha"] == healthy_head
    assert host.spawned == [] and lane.gateway.sent == ["pending"]


def _http_page(data, *, next_page=None, link=None):
    if next_page is not None:
        link = (f'<https://api.github.com/repositories/{module.REPOSITORY_ID}/pulls?'
                f'state=open&sort=created&direction=asc&per_page=100&page={next_page}>; rel="next"')
    header = f"lInK: {link}\r\n" if link is not None else ""
    return f"HTTP/2.0 200 OK\r\nContent-Type: application/json\r\n{header}\r\n{json.dumps(data)}"


def _full_open_page(*observed, start=1):
    filler = {**observed[0], "auto_merge": None, "draft": True}
    return [*observed, *({**filler, "number": n} for n in range(start, start + 100 - len(observed)))]


@pytest.mark.parametrize("stable", [False, True])
def test_open_pull_pagination_drift_retries_and_never_dispatches_an_unverified_inventory(lane, monkeypatch, stable):
    sweep, host, github = make(lane, run=False)
    _more_pulls(lane, github, [1808, 1809])
    first, shifted = github.extra_pulls
    shifted["auto_merge"] = {}
    target = lane.gateway.pr
    fillers = [{**target, "number": i, "draft": True} for i in range(1, 100)]
    # 首项关闭后第 2 页起点左移，漏掉挂载 PR；稳定清单必须把它读回来。
    incomplete = [[*fillers, first], [target]]
    complete = [[*fillers, shifted], [target]]
    repeated = [[*fillers, shifted], [shifted, target]]
    scans = [incomplete, complete, complete] if stable else [incomplete, complete, repeated, incomplete]
    replies = iter((n, part) for scan in scans for n, part in enumerate(scan, 1))
    calls = []
    cli = module.GhCli(REPOSITORY)

    def gh(*args):
        calls.append(args)
        page, data = next(replies)
        assert args == ("api", "-i", "--hostname", "github.com",
                        f"repos/{REPOSITORY}/pulls?state=open&sort=created&direction=asc&per_page=100&page={page}")
        return _http_page(data, next_page=2 if page == 1 else None)

    monkeypatch.setattr(cli, "_gh", gh)
    monkeypatch.setattr(github, "open_pulls", cli.open_pulls)
    if stable:
        assert launched(sweep.tick()) == [] and host.spawned == []
        assert github.calls == [("disable", 1809)] and len(calls) == 6
    else:
        with pytest.raises(SourceUnreadable, match="分页不稳定") as caught:
            sweep.tick()
        assert host.spawned == [] and github.calls == [("disable", 1809)] and len(calls) == 8
        assert {"pr": 1809, "action": "native-auto-merge-withdrawal", "auto_merge_withdrawn": True}.items() <= next(
            a for a in caught.value.actions if a.get("pr") == 1809).items()


def test_unreadable_later_scan_withdraws_all_known_mounts_even_if_one_times_out(lane, monkeypatch):
    sweep, host, github = make(lane, run=False)
    _more_pulls(lane, github, [1808, 1809])
    first, second = github.extra_pulls
    first["auto_merge"] = {}
    del second["auto_merge"]
    scans = iter([[first], [second]])
    cli = module.GhCli(REPOSITORY)

    def gh(*args):
        page = next(scans, None)
        if page is None:
            _hang()
        return _http_page(page)

    def withdraw(number):
        github.calls.append(("disable", number))
        if number == 1808:
            _hang()

    monkeypatch.setattr(cli, "_gh", gh)
    monkeypatch.setattr(github, "open_pulls", cli.open_pulls)
    monkeypatch.setattr(github, "disable_auto_merge", withdraw)
    with pytest.raises(SourceUnreadable) as caught:
        sweep.tick()
    assert host.spawned == [] and github.calls == [("disable", 1808), ("disable", 1809)]
    assert [(a["pr"], a["auto_merge_withdrawn"]) for a in caught.value.actions] == [(1808, False), (1809, True)]


def test_actions_done_before_a_timeout_are_still_logged(lane, capsys):
    """撤销超时不丢掉先前完成的检查报告。"""
    github = FakeGitHub(lane)
    _more_pulls(lane, github, [1805])
    green(github, f"{1805:040d}")
    github.files[1810] = [{"filename": "credentials.json"}]
    github.states[1810] = {"auto_merge": True}
    github.disable_auto_merge = _hang
    sweep, host, _ = make(lane, run=False, github=github, auto_merge=True)
    assert ServeRound(sweep, clock=Clock())() is not None
    lines = [json.loads(line.removeprefix("review-sweep ")) for line in capsys.readouterr().out.splitlines()]
    assert github.calls == []
    assert any(a.get("pr") == 1805 and a["action"] == "check-report" for a in lines)
    assert any(a.get("pr") == 1810 and a.get("auto_merge_withdrawn") is False for a in lines)
    assert any(a.get("pr") == 1805 and a["action"] == "native-auto-merge-repo-blocked" for a in lines)
    assert host.spawned == []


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


def test_ghcli_has_only_auto_merge_withdrawal_write():
    sent = []
    cli = module.GhCli("Newchanlun/NewChanlun")
    cli._gh = lambda *args: sent.append(args) or ""
    assert not hasattr(cli, "merge") and not hasattr(cli, "update_branch")
    cli.disable_auto_merge(5)
    assert sent == [("pr", "merge", "5", "-R", f"github.com/{cli.repository}", "--disable-auto")]


def test_fetch_failure_is_an_unreadable_source_and_never_reviewed(lane, tmp_path):
    """kimi 阻断 2：fetch 失败（私有仓无认证、网络、超时）写明读不到哪个源，不派审、不算通过。"""
    lane.gateway.pr["head"]["sha"] = "e" * 40
    sweep, host, _ = make(lane, run=False, sync=module.fetcher(lane.source, str(tmp_path / "no-such-repo.git")))
    result = next(a for a in sweep.tick() if a.get("pr") == 1810)
    assert result["action"] == "source-unreadable" and result["unreadable"].endswith("pull/1810/head")
    assert "CalledProcessError" in result["reason"] and host.spawned == []
    assert sweep.github.calls == []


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

@pytest.mark.parametrize("setting", ["enabled", "unreadable", "unknown", "timeout"])
@pytest.mark.parametrize("legacy_flag", [False, True])
def test_native_auto_merge_setting_blocks_all_review_work_after_prioritized_withdrawal(
    lane, setting, legacy_flag
):
    _leave_unpublished_outcome(lane)
    github = FakeGitHub(lane)
    _same_head_pulls(lane, github, [1805, 1806, 1811])
    github._pr(1811)["auto_merge"] = {}
    del github._pr(1806)["auto_merge"]
    github._pr(1806)["base"]["ref"] = "another-base"
    github.allow_auto_merge = {"enabled": lambda: True, "unreadable": _raise,
                              "unknown": lambda: None, "timeout": _hang}[setting]
    def unexpected(*args):
        pytest.fail("设置未确认关闭时不得诊断、排序或派审")
    github.required_checks = github.pr = github.committed_at = unexpected
    sweep, host, _ = make(lane, run=False, github=github, auto_merge=legacy_flag)
    sweep.spawn = unexpected
    if setting == "timeout":
        with pytest.raises(SourceUnreadable) as caught:
            sweep.tick()
        actions = caught.value.actions
        assert github.calls == [("disable", n) for n in (1811, 1806, 1805, 1810)]
    else:
        actions = sweep.tick()
        assert github.calls == [("disable", 1811), ("disable", 1806)]
    assert any(a["action"] == "native-auto-merge-enabled" and a["reason"] for a in actions)
    assert not {"launch", "resume-review", "resume-publish"} & {a["action"] for a in actions}
    assert host.spawned == [] and not list(sweep.folder.glob("*.resumes"))


@pytest.mark.parametrize("source", ["list", "detail", "unknown-list", "unknown-detail"])
def test_native_auto_merge_residue_blocks_new_review_and_publication_until_next_clear_round(lane, source):
    _leave_unpublished_outcome(lane)
    sweep, host, github = make(lane, run=False)
    _pull_pushed(lane, github, 1804, 0)  # 不同 head、排在 1810 前，本可派审
    if source == "list":
        lane.gateway.pr["auto_merge"] = {}
    elif source == "unknown-list":
        del lane.gateway.pr["auto_merge"]
    else:
        github.states[1810] = {"auto_merge": True if source == "detail" else None}
    def spawn(number, *args):
        github.calls.append(("spawn", number))
        return host.spawn(number, *args)
    sweep.spawn = spawn
    assert launched(sweep.tick()) == [] and host.spawned == []
    assert github.calls == [("disable", 1810)]
    assert not list(sweep.folder.glob("*.resumes"))
    lane.gateway.pr["auto_merge"] = None
    github.states[1810] = {"auto_merge": False}
    actions = sweep.tick()
    assert "resume-publish" in acts(actions)
    assert launched(actions) == [1804]


@pytest.mark.parametrize(("payload", "allowed"), [({"allow_auto_merge": False}, False), ({"allow_auto_merge": True}, True),
                                                  ({}, True), ({"allow_auto_merge": None}, True)])
def test_gh_reads_allow_auto_merge_and_only_trusts_explicit_false(monkeypatch, payload, allowed):
    cli = module.GhCli("Newchanlun/NewChanlun")
    calls = []
    monkeypatch.setattr(cli, "_gh", lambda *args: calls.append(args) or json.dumps({"id": module.REPOSITORY_ID, **payload}))
    assert cli.allow_auto_merge() is allowed and calls == [("api", "repos/Newchanlun/NewChanlun")]


def test_allow_auto_merge_timeout_skips_the_round(lane):
    github = FakeGitHub(lane)
    _sensitive_armed(lane, github)
    github.allow_auto_merge = _hang
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    with pytest.raises(SourceUnreadable) as caught:
        sweep.tick()
    assert github.calls == [("disable", 1810)]                     # 超时：整轮作废，失败关闭照撤
    assert caught.value.actions[-1]["action"] == "fail-closed-withdraw"


@pytest.mark.parametrize(("settings", "expected"), [
    ([True, False], ["setting", "pulls"]),
    ([False, True], ["setting", "pulls", "setting"]),
    ([False, False], ["setting", "pulls", "setting", "spawn"]),
])
def test_sweep_requires_setting_closed_on_both_sides_of_inventory(lane, settings, expected):
    sweep, host, github = make(lane, run=False)
    seen, values = [], iter(settings)
    read, spawn = github.open_pulls, host.spawn
    github.allow_auto_merge = lambda: seen.append("setting") or next(values)
    github.open_pulls = lambda: seen.append("pulls") or read()
    sweep.spawn = lambda *args: seen.append("spawn") or spawn(*args)
    sweep.tick()
    assert seen == expected


# ---- 第六轮（1354bc7c，run cfbc868b）：检查结论绑定来源 App；serve 的审查私钥单独给 ----

HEAD, BASE = "a" * 40, "b" * 40
BINDINGS = {"deepagents/review": 5664795, "ci-ok": 15368, "DevSkim": 15368}
REPOSITORY = "Newchanlun/NewChanlun"
REVIEW_BOT = "newchanlun-review-gate[bot]"
RUN_UUID = "83f12ba9-f3c5-49ec-845e-da074743c13e"
STAMP = "2026-11-28T13:03:48Z"
CHECK_STATE = {"head": HEAD, "base": BASE, "head_ref": "decision/feature",
               "repository_id": 1150335160, "pr_id": 5426953656, "created_at": "2026-11-28T13:00:00Z"}


def _pull_original(state, number=1810):
    return {"number": number, "id": state["pr_id"], "state": state.get("state", "open"), "created_at": state["created_at"],
            "draft": state.get("draft", False), "mergeable_state": state.get("mergeable_state", "clean"),
            "changed_files": state.get("changed_files", 1), "auto_merge": {} if state.get("auto_merge") else None,
            "base": {"ref": state.get("base_ref", "main"), "sha": state["base"], "repo": {"id": state["repository_id"]}},
            "head": {"ref": state["head_ref"], "sha": state["head"], "repo": {"id": state["repository_id"]}}}


def _gh_fake(statuses, checks, *, apps=None, puts=None, state=CHECK_STATE, overrides=None):
    apps = apps if apps is not None else {"newchanlun-review-gate": 5664795}
    overrides = {} if overrides is None else overrides

    def gh(*args):
        path = next(a for a in args if a.startswith(("repos/", "apps/")))
        if path.startswith("apps/"):
            return json.dumps({"id": apps.get(path.removeprefix("apps/"), -1)})
        if "-X" in args and "PUT" in args:
            assert puts is not None
            puts.append(args)
            return "{}"
        if path.endswith("/pulls/1810"):
            return json.dumps(_pull_original(state))

        def page_response(pages):
            assert args[:4] == ("api", "-i", "--hostname", "github.com")
            request, page_arg = path.rsplit("&page=", 1)
            page = int(page_arg)
            url = f"https://api.github.com/{request}"
            link = (f'<{url}&page={page + 1}>; rel="next", <{url}&page={len(pages)}>; rel="last"'
                    if page < len(pages) else None)
            return _http_page(pages[page - 1], link=link)

        if "/statuses?" in path:
            return page_response([statuses])
        verb = path.partition("?")[0]
        if verb in overrides:
            return page_response(overrides[verb])
        if "/pulls?" in path:
            assert "state=all" in path and "%2F" in path
            return page_response([[_pull_original(state)]])
        if "/timeline?" in path:
            return page_response([[{"event": "committed", "sha": state["head"]}]])
        if "/actions/workflows/" in path:
            assert f"head_sha={state['head']}" in path
            workflow = path.split("/workflows/")[1].partition("/")[0]
            runs = [run for _, run, _ in checks if (run.get("path") or "").endswith(f"/{workflow}")]
            # 每页只放一个 run，防止读取器只看第一页。
            return page_response([{"workflow_runs": [run], "total_count": len(runs)} for run in runs]
                                 or [{"workflow_runs": [], "total_count": 0}])
        if "/actions/runs/" in path:
            suffix = path.split("/actions/runs/")[1].partition("?")[0]
            run_id, _, rest = suffix.partition("/")
            if rest:
                jobs = [job for _, run, job in checks if str(run["id"]) == run_id]
                return page_response([{"jobs": jobs, "total_count": len(jobs)}])
            return json.dumps(next(run for _, run, _ in checks if str(run["id"]) == run_id))
        if "/check-runs/" in path:
            return json.dumps(next(check for check, _, _ in checks if str(check["id"]) == path.rsplit("/", 1)[1]))
        pytest.fail(f"未预期的 gh 请求：{args}")

    return gh


def _review_record(state=CHECK_STATE, number=1810):
    description = f"run={RUN_UUID} b={state['base'][:12]} h={state['head'][:12]} success"
    target = {"run_id": RUN_UUID, "repository_id": state["repository_id"], "pr_number": number,
              "base_sha": state["base"], "head_sha": state["head"], "registered_at_ns": 1}
    status = {"id": 60106514448, "context": "deepagents/review", "state": "success",
              "description": description, "creator": {"login": REVIEW_BOT, "type": "Bot"},
              "created_at": "2026-11-28T13:03:35Z", "updated_at": "2026-11-28T13:03:38Z"}
    publication = {"id": status["id"], "sha": state["head"], "state": status["state"], "description": description}
    outcome = {"run_id": RUN_UUID, "target": dict(target), "verdict": "PASS", "publication": publication}
    return status, {"target": target, "outcome": outcome}


def _wire_status(monkeypatch, github, cli):
    monkeypatch.setattr(github, "review_status", lambda n, state, runs, publisher: cli.review_status(
        n, {**CHECK_STATE, **state}, runs, publisher))


def _run(name, state=CHECK_STATE, *, check_id=140984998172, conclusion="success", app_id=15368,
         path=None, event="pull_request", number=1810, pr_id=None, run_id=None, attempt=1,
         status="completed", created_at=STAMP):
    run_id = run_id if run_id is not None else check_id + 1000
    head = state["head"]
    check = {"name": name, "status": status, "conclusion": conclusion, "app": {"id": app_id},
             "id": check_id, "head_sha": head, "check_suite": {"id": run_id + 1000}, "completed_at": STAMP}
    pull = _pull_original(state, number)
    if pr_id is not None:
        pull["id"] = pr_id
    run = {"id": run_id, "run_attempt": attempt, "event": event, "path": path or module.WORKFLOWS.get(name),
           "repository": {"id": state["repository_id"]}, "head_repository": pull["head"]["repo"],
           "head_branch": state["head_ref"], "head_sha": head, "check_suite_id": run_id + 1000,
           "workflow_id": 236472671 if name == "ci-ok" else 242058253, "created_at": created_at,
           "status": status, "conclusion": conclusion, "pull_requests": [pull]}
    job = {"id": check_id, "name": name, "head_sha": head, "run_attempt": attempt, "run_id": run_id,
           "status": status, "conclusion": conclusion, "completed_at": STAMP,
           "check_run_url": f"https://api.github.com/repos/{REPOSITORY}/check-runs/{check_id}"}
    return check, run, job


def test_spoofed_same_name_checks_from_other_apps_do_not_count(monkeypatch):
    cli = module.GhCli(REPOSITORY)
    status, record = _review_record()
    spoof = {**status, "context": "DeepAgents/Review", "id": status["id"] + 1,
             "creator": {"login": "someone-else[bot]", "type": "Bot"}}
    checks = [_run("ci-ok", check_id=3)]
    monkeypatch.setattr(cli, "_gh", _gh_fake([status, spoof], checks))
    assert cli.checks(1810, CHECK_STATE, BINDINGS, [record]) == {"deepagents/review": "superseded"}


def test_genuine_checks_from_bound_apps_count_even_with_unrelated_same_name_runs(monkeypatch):
    cli = module.GhCli(REPOSITORY)
    status, record = _review_record()
    checks = [_run("DevSkim", check_id=1), _run("ci-ok", check_id=2),
              _run("ci-ok", check_id=3, event="workflow_dispatch"),
              _run("DevSkim", check_id=4, path=".github/workflows/other.yml"),
              _run("ci-ok", check_id=5, number=1811, pr_id=99)]
    monkeypatch.setattr(cli, "_gh", _gh_fake([status], checks))
    assert cli.checks(1810, CHECK_STATE, BINDINGS, [record]) == {name: "success" for name in BINDINGS}


@pytest.mark.parametrize("foreign_field", ["head_branch", "head_repository", None])
def test_empty_pr_association_only_blocks_runs_that_could_belong_to_this_pr(monkeypatch, foreign_field):
    cli = module.GhCli(REPOSITORY)
    status, record = _review_record()
    old = _run("ci-ok", check_id=90)
    old[1]["pull_requests"] = []  # 已关闭 PR 的关联可为空；当前仍有一条有效 run。
    if foreign_field:
        old[1][foreign_field] = "other-branch" if foreign_field == "head_branch" else {"id": 99}
    checks = [_run("ci-ok", check_id=1), _run("DevSkim", check_id=2), old]
    monkeypatch.setattr(cli, "_gh", _gh_fake([status], checks))
    if foreign_field:
        assert cli.checks(1810, CHECK_STATE, BINDINGS, [record]) == {name: "success" for name in BINDINGS}
    else:
        with pytest.raises(module.EvidenceInsufficient, match="缺服务端 PR 关联"):
            cli.checks(1810, CHECK_STATE, BINDINGS, [record])


def test_diagnostic_rejects_run_created_before_current_pr(transition):
    sweep, state, _, _, checks, puts = transition
    checks[0][1]["created_at"] = "2026-11-28T12:59:59Z"
    result = next(a for a in sweep.tick() if a["action"] == "evidence-insufficient")
    assert "早于当前 PR" in result["reason"] and puts == []


@pytest.mark.parametrize("apps,bound", [({"newchanlun-review-gate": 1}, 5664795), ({}, 424242)])
def test_status_from_unknown_or_mismatched_app_slug_fails_closed(monkeypatch, apps, bound):
    cli = module.GhCli(REPOSITORY)
    status, record = _review_record()
    monkeypatch.setattr(cli, "_gh", _gh_fake([status], [], apps=apps))
    actual = cli.checks(1810, CHECK_STATE, {**BINDINGS, "deepagents/review": bound}, [record])
    assert actual.get("deepagents/review") != "success"


@pytest.fixture
def transition(lane, monkeypatch):
    """真实 sweep 与 GhCli 检查；HTTP、PR 队列及宿主原件用离线夹具。"""
    sweep, _, github = make(lane, run=False, auto_merge=True)
    cli = module.GhCli(REPOSITORY)
    state = {**CHECK_STATE, **github.pr(1810), "head_ref": lane.gateway.pr["head"]["ref"]}
    status, record = _review_record(state)
    checks = [_run("ci-ok", state, check_id=1), _run("DevSkim", state, check_id=2)]
    puts = []
    records = [record]
    monkeypatch.setattr(github, "pr", cli.pr)
    monkeypatch.setattr(github, "checks", cli.checks)
    _wire_status(monkeypatch, github, cli)
    monkeypatch.setattr(lane, "registration_status", lambda number, **kwargs: (
        records, module.external_review.registration_order([r["target"] for r in records])))
    monkeypatch.setattr(cli, "_gh", _gh_fake([status], checks, puts=puts, state=state))
    return sweep, state, status, records, checks, puts


@pytest.mark.parametrize("name", ["ci-ok", "DevSkim"])
@pytest.mark.parametrize("conclusion", ["neutral", "skipped"])
def test_transition_never_merges_non_success_actions_conclusions(transition, name, conclusion):
    sweep, state, _, _, checks, puts = transition
    checks.append(_run(name, state, check_id=5, conclusion=conclusion))
    report = next(a for a in sweep.tick() if a["action"] == "check-report")
    assert report["checks"][name] == "failure" and puts == []


@pytest.mark.parametrize("defect", ["wrong-pr", "wrong-full-base-same-prefix", "wrong-base-prefix",
                                   "wrong-head", "wrong-publication-id", "missing-original"])
def test_transition_requires_the_exact_review_original(transition, defect):
    sweep, state, status, records, _, puts = transition
    record = records[0]
    if defect == "missing-original":
        records.clear()
    elif defect == "wrong-publication-id":
        record["outcome"]["publication"]["id"] += 1
    elif defect == "wrong-base-prefix":
        status["description"] = status["description"].replace(state["base"][:12], "f" * 12)
    else:
        key, value = {
            "wrong-pr": ("pr_number", 1811),
            "wrong-full-base-same-prefix": ("base_sha", state["base"][:12] + ("a" if state["base"][12] != "a" else "f")
                                           + state["base"][13:]),
            "wrong-head": ("head_sha", "f" * 40),
        }[defect]
        record["target"][key] = record["outcome"]["target"][key] = value
    actions = sweep.tick()
    report = actions[-1]
    if defect in ("wrong-base-prefix", "wrong-publication-id"):
        assert report["action"] == "needs-reconcile"
    else:
        assert report["action"] == "check-report" and report["checks"]["deepagents/review"] != "success"
    assert puts == []


@pytest.mark.parametrize("defect", ["workflow_dispatch", "workflow", "pr", "head", "attempt", "unproven-pr", "ambiguous-pr"])
def test_transition_requires_actions_provenance(transition, defect):
    sweep, _, _, _, checks, puts = transition
    check, run, job = checks[0]
    if defect == "workflow_dispatch":
        run["event"] = defect
    elif defect == "workflow":
        run["path"] = ".github/workflows/other.yml"
    elif defect == "pr":
        run["pull_requests"] = [{**run["pull_requests"][0], "id": 99, "number": 1811}]
    elif defect == "head":
        check["head_sha"] = "f" * 40
    elif defect == "attempt":
        run["run_attempt"] = job["run_attempt"] + 1
    elif defect == "unproven-pr":
        run["pull_requests"] = []
    elif defect == "ambiguous-pr":
        run["pull_requests"].append({**run["pull_requests"][0], "id": 99, "number": 1811})
    report = next(a for a in sweep.tick() if a["action"] in ("check-report", "evidence-insufficient"))
    if report["action"] == "check-report":
        assert report["checks"]["ci-ok"] != "success", defect
    else:
        assert report["reason"], defect
    assert puts == []


@pytest.mark.parametrize("newer_status,expected", [("completed", "failure"), ("in_progress", "pending")])
def test_latest_workflow_run_wins_over_larger_check_id_from_old_rerun(transition, newer_status, expected):
    sweep, state, _, _, checks, puts = transition
    checks[0] = _run("ci-ok", state, check_id=100, run_id=4, attempt=2, created_at="2026-11-28T13:03:40Z")
    checks.append(_run("ci-ok", state, check_id=50, run_id=5, status=newer_status, conclusion="failure"))
    result = next(a for a in sweep.tick() if a["action"] == "check-report")
    assert result["checks"]["ci-ok"] == expected and puts == []


def test_older_in_progress_applicable_run_also_blocks_latest_green(transition):
    sweep, state, _, _, checks, puts = transition
    checks.append(_run("ci-ok", state, check_id=50, run_id=5, status="queued", conclusion=None,
                       created_at="2026-11-28T13:03:40Z"))
    result = next(a for a in sweep.tick() if a["action"] == "check-report")
    assert result["checks"]["ci-ok"] == "pending" and puts == []


@pytest.mark.parametrize("event", sorted(module.BASE_CHANGE_EVENTS))
@pytest.mark.parametrize("retargeted_pr", [1810, 1811])
def test_target_change_on_any_pr_of_same_ref_refuses_actions_evidence(transition, monkeypatch, event, retargeted_pr):
    sweep, state, status, _, checks, puts = transition
    closed = _pull_original({**state, "pr_id": 999, "state": "closed"}, number=1811)
    prefix = f"repos/{REPOSITORY}"
    # 当前两张 PR 都指向 main；第二页才看得见曾经改投（包括改回 main）。
    overrides = {f"{prefix}/pulls": [[_pull_original(state)], [closed]],
                 f"{prefix}/issues/{retargeted_pr}/timeline": [[{"id": 2, "event": "closed"}], [{"id": 1, "event": event}]]}
    monkeypatch.setattr(sweep.github.checks.__self__, "_gh", _gh_fake(
        [status], checks, state=state, puts=puts, overrides=overrides))
    result = next(a for a in sweep.tick() if a["action"] == "evidence-insufficient")
    assert f"#{retargeted_pr} 有改投" in result["reason"] and puts == []


def test_target_history_does_not_read_legacy_events_endpoint(transition, monkeypatch):
    sweep, state, status, _, checks, puts = transition
    gh = _gh_fake([status], checks, state=state, puts=puts, overrides={
        f"repos/{REPOSITORY}/issues/1810/events": [[{"id": 1, "event": "base_ref_changed"}]],
    })
    calls = []

    def read(*args):
        calls.extend(a for a in args if a.startswith(f"repos/{REPOSITORY}/issues/"))
        return gh(*args)

    monkeypatch.setattr(sweep.github.checks.__self__, "_gh", read)
    report = next(a for a in sweep.tick() if a["action"] == "check-report")
    assert report["checks"]["ci-ok"] == report["checks"]["DevSkim"] == "success"
    assert calls == [f"repos/{REPOSITORY}/issues/1810/timeline?per_page=100&page=1"] and puts == []


def test_same_ref_closed_pr_targeting_other_base_refuses_actions_evidence(transition, monkeypatch):
    sweep, state, status, _, checks, puts = transition
    other = _pull_original({**state, "pr_id": 999, "state": "closed", "base_ref": "other"}, number=1811)
    monkeypatch.setattr(sweep.github.checks.__self__, "_gh", _gh_fake(
        [status], checks, state=state, puts=puts,
        overrides={f"repos/{REPOSITORY}/pulls": [[_pull_original(state)], [other]]}))
    result = next(a for a in sweep.tick() if a["action"] == "evidence-insufficient")
    assert "#1811 未始终指向本仓 main" in result["reason"] and puts == []


@pytest.mark.parametrize("kind", ["run-count", "event-page", "jobs-count"])
def test_incomplete_github_inventory_fails_closed(transition, monkeypatch, kind):
    sweep, state, status, _, checks, puts = transition
    check, run, job = checks[0]
    prefix = f"repos/{REPOSITORY}"
    overrides = {
        "run-count": {f"{prefix}/actions/workflows/ci.yml/runs": [{"total_count": 2, "workflow_runs": [run]}]},
        "event-page": {f"{prefix}/issues/1810/timeline": [[{"id": 7, "event": "closed"}], None]},
        "jobs-count": {f"{prefix}/actions/runs/{run['id']}/attempts/1/jobs": [{"total_count": 2, "jobs": [job]}]},
    }
    monkeypatch.setattr(sweep.github.checks.__self__, "_gh", _gh_fake(
        [status], checks, state=state, puts=puts, overrides=overrides[kind]))
    assert acts(sweep.tick())[-1] == "evidence-insufficient" and puts == []


@pytest.mark.parametrize("binding", [None, -1, 999, "missing"])
def test_devskim_must_be_configured_and_bound_in_real_protection_response(transition, monkeypatch, binding):
    sweep, _, _, _, _, puts = transition
    cli = sweep.github.checks.__self__
    checks = [{"context": name, "app_id": app} for name, app in BINDINGS.items() if name != "DevSkim"]
    if binding != "missing":
        checks.append({"context": "DevSkim", "app_id": binding})
    gh = cli._gh
    protection = {"required_status_checks": {"strict": True, "checks": checks}, "enforce_admins": {"enabled": True}}
    monkeypatch.setattr(cli, "_gh", lambda *args: json.dumps(protection) if args[-1].endswith("/main/protection")
                        else gh(*args))
    monkeypatch.setattr(sweep.github, "required_checks", cli.required_checks)
    assert ("DevSkim" in cli.required_checks()) == (binding != "missing")
    assert any(a["action"] == "merge-protection-mismatch" for a in sweep.tick()) and puts == []


def test_closed_pr_shared_head_supersedes_publication_and_frees_queue(lane, monkeypatch):
    lane.review_pr(1810)
    other = {**lane.gateway.pr, "number": 1811}
    lane.gateway.other_pulls.append(other)
    get_pr = lane.gateway.get_pr
    monkeypatch.setattr(lane.gateway, "get_pr", lambda n: copy.deepcopy(other) if n == 1811 else get_pr(n))
    lane.review_pr(1811)
    other["state"] = "closed"
    sweep, host, github = make(lane, run=False, auto_merge=True)
    _same_head_pulls(lane, github, [1812])
    github.states[1812] = {"mergeable_state": "behind"}
    cli = module.GhCli(REPOSITORY)
    statuses = [{**row, "creator": {"login": REVIEW_BOT, "type": "Bot"},
                 "created_at": STAMP, "updated_at": STAMP} for row in lane.gateway.rows]
    monkeypatch.setattr(cli, "_gh", _gh_fake(statuses, []))
    _wire_status(monkeypatch, github, cli)
    actions = sweep.tick()
    blocked = next(a for a in actions if a.get("pr") == 1810 and a["action"] == "needs-reconcile")
    assert blocked["review"] == "superseded" and blocked["queue_head"] is False
    assert launched(actions) == [1812] and [s[0] for s in host.spawned] == [1812]
    assert github.calls == []
    pending = {**statuses[0], "state": "pending", "id": statuses[0]["id"] + 1,
               "description": statuses[0]["description"].replace("success", "pending")}
    state = {**CHECK_STATE, **github.pr(1810)}
    assert cli._review_check(1810, state, statuses + [pending], lane.status(1810)) == "superseded"
    lane.review_pr(1810, 2)  # 操作员为本 PR/base/head 重新正式审查；不重用 PR B 的发布。
    current = {**lane.gateway.rows[0], "creator": {"login": REVIEW_BOT, "type": "Bot"},
               "created_at": STAMP, "updated_at": STAMP}
    assert cli._review_check(1810, state, statuses + [current], lane.status(1810)) == "success"


@pytest.mark.parametrize("creator", [
    {"login": "newchanlun-deepagents-1742[bot]", "type": "Bot"},
    {"login": "someone-else", "type": "User"},
])
@pytest.mark.parametrize("legacy_flag", [False, True])
def test_nonofficial_same_name_overwrite_needs_reconcile_and_does_not_block_next_review(
    lane, monkeypatch, creator, legacy_flag
):
    lane.review_pr(1810)
    sweep, host, github = make(lane, run=False, auto_merge=legacy_flag, max_running=1)
    _same_head_pulls(lane, github, [1811])
    real = [{**row, "creator": {"login": REVIEW_BOT, "type": "Bot"}, "created_at": STAMP, "updated_at": STAMP}
            for row in lane.gateway.rows]
    latest = {**real[0], "id": max(row["id"] for row in real) + 1, "creator": creator, "context": "DeepAgents/Review"}
    cli = module.GhCli(REPOSITORY)
    puts = []
    monkeypatch.setattr(cli, "_gh", _gh_fake(real + [latest], [], puts=puts))
    _wire_status(monkeypatch, github, cli)
    actions = sweep.tick()
    assert acts(actions, 1810) == ["needs-reconcile"]
    assert next(a for a in actions if a.get("pr") == 1810)["queue_head"] is False
    assert launched(actions) == [1811] and [s[0] for s in host.spawned] == [1811]
    assert not puts and all(call[0] == "disable" for call in github.calls)


@pytest.mark.parametrize("overwrite", [None, "other-pr", "other-app"])
def test_fallback_publication_is_reconciled_but_never_a_merge_gate(lane, monkeypatch, tmp_path, overwrite):
    monkeypatch.setattr(module.external_review, "IDENTITY_CONFIG", tmp_path / "absent.json")
    lane.gateway.client.identity.app_id = module.EXECUTOR_APP_ID
    lane.gateway.bot = _external_review.Gateway.bot
    lane.review_pr(1810)
    sweep, host, github = make(lane, run=False, auto_merge=True, publisher=module.configured_publisher)
    original = [{**row, "created_at": STAMP, "updated_at": STAMP} for row in lane.gateway.rows]
    if overwrite:
        latest = {**original[0], "id": original[0]["id"] + 1}
        if overwrite == "other-pr":  # 同一个执行器 App、相同 head，但另一 PR 的 run
            latest["description"] = f"run={RUN_UUID} " + latest["description"].split(" ", 1)[1]
        else:
            latest["creator"] = {"login": REVIEW_BOT, "type": "Bot"}
        original.append(latest)
    cli = module.GhCli(REPOSITORY)
    monkeypatch.setattr(cli, "_gh", _gh_fake(original, [], apps={"newchanlun-deepagents-1742": 5486877}))
    _wire_status(monkeypatch, github, cli)
    green(github, lane.gateway.pr["head"]["sha"])
    actions = sweep.tick()
    assert any(a["action"] == "merge-protection-mismatch" for a in actions)
    assert host.spawned == []
    if overwrite:
        assert acts(actions) == ["needs-reconcile"] and github.calls == []
    else:
        assert acts(actions) == ["done", "check-report"] and github.calls == []
        assert next(a for a in actions if a["action"] == "check-report")["checks"]["deepagents/review"] is None


@pytest.mark.parametrize("file_error", [_raise, _hang])
def test_overwritten_publication_still_needs_reconciliation_when_file_inventory_fails(lane, monkeypatch, file_error):
    lane.review_pr(1810)
    sweep, host, github = make(lane, run=False, auto_merge=True)
    originals = [{**row, "creator": {"login": REVIEW_BOT, "type": "Bot"},
                  "created_at": STAMP, "updated_at": STAMP} for row in lane.gateway.rows]
    overwritten = {**originals[0], "id": originals[0]["id"] + 1, "creator": {"login": "other[bot]", "type": "Bot"}}
    cli = module.GhCli(REPOSITORY)
    monkeypatch.setattr(cli, "_gh", _gh_fake([*originals, overwritten], []))
    _wire_status(monkeypatch, github, cli)
    github.pr_files = file_error
    if file_error is _hang:
        with pytest.raises(SourceUnreadable) as caught:
            sweep.tick()
        actions = caught.value.actions
    else:
        actions = sweep.tick()
    assert "done" not in acts(actions)
    report = next(a for a in actions if a["action"] == "needs-reconcile")
    assert report["review"] == "superseded" and report["file_evidence_error"]
    assert host.spawned == [] and github.calls == ([("disable", 1810)] if file_error is _hang else [])


@pytest.mark.parametrize("missing", ["enforce_admins", "strict", "binding"])
def test_protection_mismatch_never_merges(lane, missing):
    """分支保护任一不符（enforce_admins 关、strict 关、必需检查没绑定 app）：失败关闭，不合入、不追平。"""
    github = FakeGitHub(lane, required=() if missing != "binding" else ("deepagents/review",))
    green(github, lane.gateway.pr["head"]["sha"])
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    actions = sweep.tick()
    assert any(a["action"] == "merge-protection-mismatch" for a in actions) and github.calls == []


# ---- #2015 opus 阻断（247f128b，run 6ac0b428）：必需检查绑定执行器 App 时不合入 ----

@pytest.mark.parametrize("bound, configured", [(5486877, 5486877), (5486877, None), (5664795, None), (5664795, 4242)])
def test_review_binding_not_the_configured_reviewer_app_never_merges(lane, bound, configured):
    """执行器交付时用执行器 App 自写 deepagents/review=success。必需检查绑定执行器 App（缺省身份）时，
    draft 一标 ready，同一轮里 sweep 刚派出正式审查、FakeGitHub 已报三项全绿，也不得合入；
    绑定与审查身份文件配的 App 不符、或身份文件缺失时同样不合入。"""
    github = FakeGitHub(lane, review_app=bound)
    green(github, lane.gateway.pr["head"]["sha"])
    sweep, host, _ = make(lane, run=False, github=github, auto_merge=True,
                         publisher=lambda: (configured, REVIEW_BOT.removesuffix("[bot]")) if configured else None)
    actions = sweep.tick()
    assert acts(actions) == ["launch", "check-report"] and len(host.spawned) == 1   # 本轮刚派出正式审查
    assert [a for a in actions if a["action"] == "merge-protection-mismatch"]
    assert next(a for a in actions if a["action"] == "check-report")["checks"]["deepagents/review"] is None
    assert github.calls == []


def test_executor_app_status_alone_does_not_satisfy_reviewer_binding(monkeypatch):
    """绑定审查 App 5664795 时，执行器 App 发的 deepagents/review=success 不算（合入看的检查只认绑定来源）。"""
    cli = module.GhCli(REPOSITORY)
    status, record = _review_record()
    status["creator"]["login"] = "newchanlun-deepagents-1742[bot]"
    checks = [_run("DevSkim", check_id=1), _run("ci-ok", check_id=2)]
    monkeypatch.setattr(cli, "_gh", _gh_fake([status], checks))
    assert cli.checks(1810, CHECK_STATE, BINDINGS, [record]) == {"deepagents/review": "superseded"}


def test_configured_publisher_reads_identity_file(tmp_path):
    config = tmp_path / "app-identity.json"
    assert module.configured_publisher(config) == (5486877, "newchanlun-deepagents-1742")
    config.write_text(json.dumps({"app_id": 5664795, "installation_id": 1, "app_slug": "x",
                                  "installation_permissions": {"statuses": "write"}}))
    assert module.configured_publisher(config) == (5664795, "x")
    config.write_text("not json")
    assert module.configured_publisher(config) is None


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
    error.actions = [{"pr": 1805, "action": "check-report"}]
    class Boom(Sweep):
        def __init__(self, *args, **kwargs):
            pass
        def tick(self):
            raise error
    monkeypatch.setattr(module, "Sweep", Boom)
    assert module.main(["--private-key", "/k"]) == 0
    lines = [json.loads(line) for line in capsys.readouterr().out.splitlines()]
    assert [a["action"] for a in lines] == ["check-report", "round-skipped"]



def stub_review_app(lane, monkeypatch, verify=lambda: None):
    ext = module.external_review
    monkeypatch.setattr(ext, "load_identity", lambda *a: None)
    monkeypatch.setattr(ext, "ReviewAppClient", lambda *a, **k: nullcontext(SimpleNamespace(verify=verify)))
    monkeypatch.setattr(ext, "ReviewGateway", lambda _: lane.gateway)
    monkeypatch.setattr(ext, "ExternalReview", lambda _: lane)
    monkeypatch.setattr(module, "STATE_ROOT", lane.state_root)


@pytest.mark.parametrize("fault", ["timeout", "invalid-json", "http-error", "last-without-next"])
def test_first_scan_second_page_failure_withdraws_first_page_mount_without_dispatch(lane, monkeypatch, fault):
    _leave_unpublished_outcome(lane)
    sweep, host, github = make(lane, run=False)
    _more_pulls(lane, github, [1808, 1809])
    _, mounted = github.extra_pulls
    mounted["auto_merge"] = {}
    first_page = _full_open_page(mounted)  # 第一页完整；下一页失败不能丢掉已见挂载。
    cli = module.GhCli(REPOSITORY)
    pages = []

    def gh(*args):
        assert args[:4] == ("api", "-i", "--hostname", "github.com")
        pages.append(int(args[-1].rsplit("=", 1)[1]))
        if pages == [1]:
            if fault == "last-without-next":
                url = f"https://api.github.com/repositories/{module.REPOSITORY_ID}/pulls?page=2"
                return _http_page(first_page, link=f'<{url}>; rel="last"')
            return _http_page(first_page, next_page=2)
        assert pages == [1, 2]
        if fault == "timeout":
            _hang()
        if fault == "http-error":
            _raise()
        return "HTTP/2.0 200 OK\r\n\r\n[{corrupt"

    monkeypatch.setattr(cli, "_gh", gh)
    monkeypatch.setattr(github, "open_pulls", cli.open_pulls)
    with pytest.raises(SourceUnreadable) as caught:
        sweep.tick()
    assert pages == ([1] if fault == "last-without-next" else [1, 2])
    assert github.calls == [("disable", 1809)] and host.spawned == []
    if fault == "last-without-next":
        assert "分页矛盾" in str(caught.value)
    assert caught.value.actions == [{"pr": 1809, "head": mounted["head"]["sha"],
                                     "action": "native-auto-merge-withdrawal", "auto_merge_withdrawn": True}]


def test_detail_remount_invalidates_successful_first_withdraw_before_evidence_timeout(lane, monkeypatch):
    sweep, host, github = make(lane, run=False, auto_merge=True)
    lane.gateway.pr["auto_merge"] = {}
    github.states[1810] = {"auto_merge": True}

    def unreadable(number):
        assert github.calls == [("disable", number)]  # 初撤已成功，新详情随后仍报告挂载
        _hang()

    monkeypatch.setattr(github, "pr_files", unreadable)
    with pytest.raises(SourceUnreadable) as caught:
        sweep.tick()
    assert github.calls == [("disable", 1810), ("disable", 1810)] and host.spawned == []
    assert caught.value.actions[-1]["action"] == "fail-closed-withdraw"
    assert caught.value.actions[-1]["auto_merge_withdrawn"] is True


@pytest.mark.parametrize("fault", ["timeout", "http-error", "enabled", "unknown"])
def test_final_setting_failure_withdraws_all_main_candidates_even_if_checked_unmounted(lane, monkeypatch, fault):
    _leave_unpublished_outcome(lane)
    sweep, host, github = make(lane, run=False)
    _more_pulls(lane, github, [1807, 1808, 1809])
    github._pr(1807)["base"]["ref"] = "other"
    github._pr(1809)["auto_merge"] = {}
    read = github.pr
    observed = []

    def detail(number):
        observed.append(number)
        return read(number)

    def setting():
        if not observed:
            return False
        assert set(observed) == {1808, 1809, 1810} and observed.count(1810) == 2
        github.states[1810] = {"auto_merge": True}  # 检查窗口内重新挂载
        if fault == "timeout":
            _hang()
        if fault == "http-error":
            _raise()
        return True if fault == "enabled" else None

    def withdraw(number):
        github.calls.append(("disable", number))
        if number == 1808:  # 单笔撤销超时仍尝试其余 main PR
            _hang()

    monkeypatch.setattr(github, "pr", detail)
    monkeypatch.setattr(github, "allow_auto_merge", setting)
    monkeypatch.setattr(github, "disable_auto_merge", withdraw)
    if fault == "timeout":
        with pytest.raises(SourceUnreadable) as caught:
            sweep.tick()
        actions = caught.value.actions
    else:
        actions = sweep.tick()
    assert host.spawned == [] and github.calls == [("disable", n) for n in (1809, 1808, 1809, 1810)]
    outcomes = {a["pr"]: a["auto_merge_withdrawn"] for a in actions if a["action"] == "native-auto-merge-withdrawal"}
    assert outcomes == {1808: False, 1809: True, 1810: True}


@pytest.mark.parametrize("work", ["review", "publish"])
def test_resume_handoff_refuses_main_advance_without_new_run_or_spent_marker(lane, monkeypatch, capsys, work):
    if work == "publish":
        lane.gateway.repository["allow_auto_merge"] = True
        with pytest.raises(module.external_review.EffectPending):
            lane.review_pr(1810)
        lane.gateway.repository["allow_auto_merge"] = False
    else:
        lane.target(1810, 1)
    old = lane.status(1810)
    [row] = old
    target = row["target"]
    git(lane.source, "commit", "--allow-empty", "-qm", "advance main")
    new_base = git(lane.source, "rev-parse", "HEAD")
    assert new_base != target["base_sha"] and new_base != target["head_sha"]
    git(lane.source, "cat-file", "-e", f"{new_base}^{{commit}}")
    sweep, _, github = make(lane, run=False)
    run_dirs = sorted(p.name for p in (lane.state_root / "runs").iterdir())
    sent = list(lane.gateway.sent)
    exits = []

    def advance():
        lane.gateway.pr["base"]["sha"] = new_base

    stub_review_app(lane, monkeypatch, advance)
    monkeypatch.setattr(lane, "run_reviewers", lambda *_: pytest.fail("不得启动模型"))

    def spawn(number, attempt, head, log, resume, base):
        assert head == target["head_sha"]
        assert resume == module.ResumeRun(target["base_sha"], target["run_id"], work == "publish",
                                          target["controller_code_head"])
        cmd = module.run_review_command(number, attempt, head, "/k", resume=resume, base=base)
        exits.append(module.run_review(cmd[4:], github))
        return 4000

    sweep.spawn = spawn
    assert acts(sweep.tick()) == [f"resume-{work}"]
    assert exits == [module.external_review.RECONCILE_EXIT]
    assert json.loads(capsys.readouterr().out)["action"] == "needs-reconcile"
    assert sorted(p.name for p in (lane.state_root / "runs").iterdir()) == run_dirs
    assert lane.status(1810) == old and lane.gateway.sent == sent
    assert not list(sweep.folder.glob("*.resumes"))


@pytest.mark.parametrize(("work", "exhausted"), [("review", "needs-operator"), ("publish", "needs-reconcile")])
def test_resume_limit_belongs_to_run_not_attempt_across_base_changes(lane, monkeypatch, work, exhausted):
    sweep, _, github = make(lane, run=False)
    stub_review_app(lane, monkeypatch)
    seen = []

    def interrupted(*_):
        raise module.external_review.EffectPending("模拟认领后再次中断")

    def spawn(number, attempt, head, log, resume, base):
        cmd = module.run_review_command(number, attempt, head, "/k", resume, base=base)
        with monkeypatch.context() as fault:
            owner, name = (lane.gateway, "set_status") if work == "publish" else (lane, "run_reviewers")
            fault.setattr(owner, name, interrupted)
            assert module.run_review(cmd[4:], github) == 2
        seen.append((number, attempt, head, resume.base_sha, resume.run_id))
        return 4000

    def register():
        if work == "review":
            return lane.target(1810, 1).run_id
        with monkeypatch.context() as fault:
            fault.setitem(lane.gateway.repository, "allow_auto_merge", True)
            with pytest.raises(module.external_review.EffectPending, match="保留 PASS 待补发"):
                lane.review_pr(1810)
        return max(lane.status(1810), key=lambda r: r["target"]["registration_seq"])["target"]["run_id"]

    sweep.spawn = spawn
    head = lane.gateway.pr["head"]["sha"]
    old_base = lane.gateway.pr["base"]["sha"]
    first = register()
    assert acts(sweep.tick()) == [f"resume-{work}"]
    assert acts(sweep.tick()) == [exhausted]

    git(lane.source, "checkout", "-q", "--detach", old_base)
    git(lane.source, "commit", "--allow-empty", "-qm", "advance main")
    new_base = git(lane.source, "rev-parse", "HEAD")
    git(lane.source, "checkout", "-q", "--detach", head)
    lane.gateway.pr["base"]["sha"] = new_base
    second = register()
    assert first != second and old_base != new_base
    assert acts(sweep.tick()) == [f"resume-{work}"]
    assert acts(sweep.tick()) == [exhausted]
    assert seen == [(1810, 1, head, old_base, first), (1810, 1, head, new_base, second)]
    assert {p.name for p in sweep.folder.glob("*.resumes")} == {f"{first}.resumes", f"{second}.resumes"}


@pytest.mark.parametrize("work", ["review", "publish"])
def test_child_controller_drift_holds_only_that_run_and_frees_single_slot(lane, monkeypatch, work):
    if work == "review":
        lane.target(1810, 1)
    else:
        with monkeypatch.context() as fault:
            fault.setitem(lane.gateway.repository, "allow_auto_merge", True)
            with pytest.raises(module.external_review.EffectPending, match="保留 PASS 待补发"):
                lane.review_pr(1810)
    [row] = lane.status(1810)
    target = row["target"]
    sweep, _, github = make(lane, max_running=1)
    next_head = _pull_pushed(lane, github, 1811, 1)
    next_pr = github.extra_pulls[0]
    lane.gateway.other_pulls.append(next_pr)
    get_pr = lane.gateway.get_pr
    monkeypatch.setattr(lane.gateway, "get_pr", lambda n: copy.deepcopy(next_pr) if n == 1811 else get_pr(n))
    git(lane.source, "commit", "--allow-empty", "-qm", "deploy new controller")
    assert git(lane.source, "rev-parse", "HEAD") != target["controller_code_head"]
    stub_review_app(lane, monkeypatch)
    exits = []

    def spawn(number, attempt, head, log, resume, base):
        cmd = module.run_review_command(number, attempt, head, "/k", resume, base=base)
        exits.append((number, module.run_review(cmd[4:], github)))
        return 4000

    sweep.spawn = spawn
    first = sweep.tick()
    assert acts(first) == [f"resume-{work}"] and acts(first, 1811) == ["queued"]
    assert exits == [(1810, 4)] and not list(sweep.folder.glob("*.resumes"))
    record = sweep.folder / f"{target['run_id']}.reconcile.json"
    assert json.loads(record.read_text()) == {"run_id": target["run_id"], "pr": 1810,
        "base": target["base_sha"], "head": target["head_sha"], "attempt": 1,
        "controller_code_head": target["controller_code_head"], "reason": "needs-reconcile"}

    second = sweep.tick()
    assert acts(second) == ["needs-reconcile"] and launched(second) == [1811]
    assert exits == [(1810, 4), (1811, 0)]
    [healthy] = lane.status(1811)
    assert healthy["target"]["head_sha"] == next_head and healthy["outcome"]["publication"]["state"] == "success"
    assert lane.status(1810) == [row]

    # 原拒绝仅阻断那个 run；本 PR 同 base/head 下由操作员登记的新 run 仍可恢复。
    new = lane.target(1810, 2)
    assert new.run_id != target["run_id"]
    assert acts(sweep.tick()) == ["resume-review"]
    assert exits[-1] == (1810, 0)


@pytest.mark.parametrize("work", ["review", "publish"])
@pytest.mark.parametrize("resolution", ["remote", "reconcile-not-applied"])
def test_pending_publication_reconcile_releases_single_slot(lane, monkeypatch, work, resolution):
    sweep, _, github = make(lane, max_running=1)
    next_head = _pull_pushed(lane, github, 1811, 1)
    next_pr = github.extra_pulls[0]
    lane.gateway.other_pulls.append(next_pr)
    get_pr = lane.gateway.get_pr
    monkeypatch.setattr(lane.gateway, "get_pr", lambda n: copy.deepcopy(next_pr) if n == 1811 else get_pr(n))
    state = {"review": "pending", "publish": "success"}[work]
    set_status = lane.gateway.set_status
    delivered = []

    def lose_write(sha, context, status, description):
        if status != state:
            return set_status(sha, context, status, description)
        lane.gateway.sent.append(status)
        delivered.append({"id": len(lane.gateway.rows) + 1, "sha": sha, "context": context, "state": status,
                          "description": description, "creator": {"login": lane.gateway.bot, "type": "Bot"}})
        raise _external_review.OutcomeUnknown("模拟发布中断，读回始终为空")

    with monkeypatch.context() as fault:
        fault.setattr(lane.gateway, "set_status", lose_write)
        with pytest.raises(module.external_review.EffectPending):
            lane.review_pr(1810)
    [row] = lane.status(1810)
    target = row["target"]
    run_folder = lane.state_root / "runs" / ReviewTarget(**target).key
    effect_path = run_folder / "effects" / f"status-{state}.json"
    original_pending = effect_path.read_bytes()
    stub_review_app(lane, monkeypatch)
    exits = []

    def spawn(number, attempt, head, log, resume, base):
        cmd = module.run_review_command(number, attempt, head, "/k", resume, base=base)
        exits.append((number, module.run_review(cmd[4:], github)))
        return 4000

    sweep.spawn = spawn
    sent = list(lane.gateway.sent)
    first = sweep.tick()
    assert acts(first) == [f"resume-{work}"] and acts(first, 1811) == ["queued"]
    assert exits == [(1810, 4)] and lane.gateway.sent == sent
    assert effect_path.read_bytes() == original_pending and lane.status(1810) == [row]
    marker = run_folder / "pending-publication-reconcile.json"
    assert json.loads(marker.read_text())["run_id"] == target["run_id"]
    assert lane.publication_needs_reconcile(target)
    assert not list(sweep.folder.glob("*.resumes")) and not list(sweep.folder.glob("*.reconcile.json"))

    second = sweep.tick()
    assert acts(second) == ["needs-reconcile"] and launched(second) == [1811]
    assert exits == [(1810, 4), (1811, 0)]
    [healthy] = lane.status(1811)
    assert healthy["target"]["head_sha"] == next_head and healthy["outcome"]["publication"]["state"] == "success"

    resume = module.ResumeRun(target["base_sha"], target["run_id"], work == "publish",
                              target["controller_code_head"])
    cmd = module.run_review_command(1810, 1, target["head_sha"], "/k", resume)
    sent = list(lane.gateway.sent)
    if resolution == "remote":
        lane.gateway.rows.insert(0, delivered[0])  # 后续远端可见，显式重跑只读认回原写，不补发。
        assert module.run_review(cmd[4:], github) == 0
        assert json.loads(effect_path.read_text())["recovered"] is True
        assert lane.gateway.sent == sent + (["success"] if work == "review" else [])
        assert (sweep.folder / f"{target['run_id']}.resumes").exists() == (work == "review")
    else:
        lane.reconcile(target["run_id"], "已核实 GitHub 未收到原写")
        assert not lane.publication_needs_reconcile(target)
        assert acts(sweep.tick()) == [f"resume-{work}"] and exits[-1] == (1810, 0)
        assert lane.gateway.sent == sent + (["pending", "success"] if work == "review" else ["success"])
    assert not lane.publication_needs_reconcile(target)
    assert lane.status(1810)[0]["outcome"]["publication"]["state"] == "success"


def test_publish_only_recovers_already_visible_status_without_claiming_resume(lane, monkeypatch):
    # 远端写已送达；直到第一次 --publish-only 才能读见。
    publisher = module.external_review.StatusPublisher
    write = lane.gateway.set_status

    def delivered_but_unconfirmed(sha, context, state, description):
        write(sha, context, state, description)
        if state == "success":
            lane.gateway.hide = True
            raise _external_review.OutcomeUnknown("写已到达，暂不可读")

    with monkeypatch.context() as fault:
        fault.setattr(lane.gateway, "set_status", delivered_but_unconfirmed)
        with pytest.raises(module.external_review.EffectPending):
            lane.review_pr(1810)
    lane.gateway.hide = False
    stub_review_app(lane, monkeypatch)
    target = ReviewTarget(**lane.status(1810)[0]["target"])
    resume = module.ResumeRun(target.base_sha, target.run_id, True, target.controller_code_head)
    cmd = module.run_review_command(1810, 1, target.head_sha, "/k", resume)
    monkeypatch.setattr(publisher, "_prepare_success", lambda _: pytest.fail("只读认回不得准备重发"))
    assert module.run_review(cmd[4:], FakeGitHub(lane)) == 0
    assert lane.gateway.sent == ["pending", "success"]
    assert not list((lane.state_root / "sweep").glob("*.resumes"))
    assert not (lane.state_root / "runs" / target.key / "pending-publication-reconcile.json").exists()
    assert lane.status(1810)[0]["outcome"]["publication"]["state"] == "success"


def test_resume_state_path_refuses_path_traversal_and_symlink(tmp_path):
    with pytest.raises(ValueError, match="run UUID"):
        module._resume_marker(tmp_path, "../escaped")
    link = tmp_path / "link"
    link.symlink_to(tmp_path, target_is_directory=True)
    with pytest.raises(module.IdentityError, match="符号链接"):
        module._resume_marker(link, RUN_UUID)


def _leave_unsent_pass(lane, monkeypatch):
    """已完成 PASS，尚未落盘发送意图；区别于已有远端状态但未落盘 publication。"""
    with monkeypatch.context() as fault:
        fault.setitem(lane.gateway.repository, "allow_auto_merge", True)
        with pytest.raises(module.external_review.EffectPending, match="保留 PASS 待补发"):
            lane.review_pr(1810)
    assert lane.gateway.sent == ["pending"]


@pytest.mark.parametrize("first_mount", ["known", "unknown", "closed-between-scans"])
@pytest.mark.parametrize("consumer", ["sweep", "child"])
def test_earlier_open_pull_mount_blocks_even_after_two_clear_scans(lane, monkeypatch, first_mount, consumer):
    _leave_unsent_pass(lane, monkeypatch)
    target = lane.status(1810)[0]["target"]
    sweep, host, github = make(lane, run=False)
    _more_pulls(lane, github, [1811, 1812])
    github.extra_pulls[1]["head"]["sha"] = target["base_sha"]  # 还有另一张确实能派审的 PR
    clear = github.open_pulls().pulls
    first = copy.deepcopy(clear)
    if first_mount == "unknown":
        del first[1]["auto_merge"]
    else:
        first[1]["auto_merge"] = {}
    if first_mount == "closed-between-scans":
        clear.pop(1)
    replies = iter([first, clear, clear])
    cli = module.GhCli(REPOSITORY)
    monkeypatch.setattr(cli, "_gh", lambda *_: _http_page(next(replies)))
    monkeypatch.setattr(github, "open_pulls", cli.open_pulls)
    if consumer == "sweep":
        actions = sweep.tick()
        assert acts(actions, 1810) == acts(actions, 1812) == ["native-auto-merge-repo-blocked"]
        assert host.spawned == []
        assert github.calls == [("disable", 1811)]
    else:
        monkeypatch.setattr(module.external_review, "main", lambda *_a, **_k: pytest.fail("本轮不得进入正式审查"))
        resume = module.ResumeRun(target["base_sha"], target["run_id"], True)
        cmd = module.run_review_command(1810, 1, target["head_sha"], "/k", resume)
        assert module.run_review(cmd[4:], github) == 3
        assert github.calls == [("disable", 1810), ("disable", 1811)]
    assert next(replies, None) is None
    assert lane.gateway.sent == ["pending"]


def test_gh_short_page_uses_server_link_and_withdraws_second_page_mount(lane, monkeypatch):
    _leave_unsent_pass(lane, monkeypatch)
    sweep, host, github = make(lane, run=False)
    _more_pulls(lane, github, [1811])
    github.extra_pulls[0]["auto_merge"] = {}
    cli = module.GhCli(REPOSITORY)
    pages = []

    def run(command, **kwargs):
        assert command[:5] == ["gh", "api", "-i", "--hostname", "github.com"]
        assert kwargs["timeout"] == cli.timeout and kwargs["check"] is True
        page = int(command[5].rsplit("=", 1)[1])
        pages.append(page)
        if page == 1:
            raw = _http_page(_full_open_page(lane.gateway.pr), link=(
                f'<https://api.github.com/repositories/{module.REPOSITORY_ID}/pulls?page=2>; rel="next"; title="page, 2", '
                f'<https://api.github.com/repositories/{module.REPOSITORY_ID}/pulls?page=2>; rel="last"'))
        else:
            assert page == 2
            raw = _http_page(github.extra_pulls)
        return subprocess.CompletedProcess(command, 0, raw, "")

    monkeypatch.setattr(module, "subprocess", SimpleNamespace(run=run))
    monkeypatch.setattr(github, "open_pulls", cli.open_pulls)
    assert acts(sweep.tick()) == ["native-auto-merge-repo-blocked"]
    assert pages == [1, 2, 1, 2] and github.calls == [("disable", 1811)] and host.spawned == []


@pytest.mark.parametrize("url", [
    "https://example.invalid/repos/Newchanlun/NewChanlun/pulls?page=2",
    "https://api.github.com@elsewhere.invalid/repos/Newchanlun/NewChanlun/pulls?page=2",
    "https://api.github.com/repos/other/repo/pulls?page=2",
    "https://api.github.com/repositories/998/pulls?page=2",
    "https://api.github.com/repositories/1150335160/pulls?page=1",
    "https://api.github.com/repositories/1150335160/pulls?page=3",
    "https://api.github.com/repositories/1150335160/pulls?page=2&state=closed",
])
def test_gh_never_follows_invalid_open_pull_next_link(lane, monkeypatch, url):
    cli = module.GhCli(REPOSITORY)
    calls = []

    def gh(*args):
        calls.append(args[-1])
        return _http_page([{**lane.gateway.pr, "auto_merge": {}}], link=f'<{url}>; rel="next"')

    monkeypatch.setattr(cli, "_gh", gh)
    with pytest.raises(SourceUnreadable, match="不是本仓紧邻页") as caught:
        cli.open_pulls()
    assert len(calls) == 1 and calls[0].endswith("&page=1")
    assert caught.value.observed_mounts == {1810: lane.gateway.pr["head"]["sha"]}


@pytest.mark.parametrize("failed_read", [1, 2])
def test_pr_detail_http_502_blocks_entire_repo_even_if_withdrawal_succeeds(lane, monkeypatch, failed_read):
    _leave_unsent_pass(lane, monkeypatch)
    sweep, host, github = make(lane, run=False)
    _more_pulls(lane, github, [1811, 1812])
    github.extra_pulls[1]["head"]["sha"] = lane.gateway.pr["base"]["sha"]
    original, reads = github.pr, 0

    def read(number):
        nonlocal reads
        if number == 1811:
            reads += 1
            if reads == failed_read:
                raise subprocess.CalledProcessError(1, ["gh", "api"], stderr="HTTP 502")
        return original(number)

    monkeypatch.setattr(github, "pr", read)
    actions = sweep.tick()
    assert acts(actions, 1810) == acts(actions, 1812) == ["native-auto-merge-repo-blocked"]
    assert next(a for a in actions if a.get("pr") == 1811)["auto_merge_withdrawn"] is True
    assert github.calls == [("disable", 1811)] and host.spawned == []
    assert lane.gateway.sent == ["pending"]


@pytest.mark.parametrize("fault", ["app-502", "app-mount", "dirty-publish", "dirty-review", "app-incomplete-pr"])
def test_transient_app_admission_preserves_one_shot_resume_for_same_run(lane, monkeypatch, fault):
    work = "review" if fault == "dirty-review" else "publish"
    if work == "review":
        lane.target(1810, 1)
    else:
        _leave_unsent_pass(lane, monkeypatch)
        monkeypatch.setattr(lane, "run_reviewers", lambda *_: pytest.fail("补发不得启动模型"))
    [before] = lane.status(1810)
    target = before["target"]
    folder = next((lane.state_root / "runs").glob("*/target.json")).parent
    success = folder / "effects/status-success.json"
    sweep, _, github = make(lane)
    stub_review_app(lane, monkeypatch)
    exits = []

    def spawn(number, attempt, head, log, resume, base):
        cmd = module.run_review_command(number, attempt, head, "/k", resume, base=base)
        exits.append(module.run_review(cmd[4:], github))
        return 4000

    sweep.spawn = spawn
    with monkeypatch.context() as fail:
        if fault == "app-502":
            def fail_list(*_a, **_k):
                raise module.IdentityError("GitHub 返回 HTTP 502")
            fail.setattr(lane.gateway.client, "_send", fail_list)
        elif fault == "app-mount":
            fail.setattr(lane.gateway, "other_pulls", [{**lane.gateway.pr, "number": 1811, "auto_merge": {}}])
        elif fault == "app-incomplete-pr":
            fail.setattr(lane.gateway, "get_pr", lambda _: {})
        else:
            dirty_dir = lane.source / ".sandcastle"
            dirty_dir.mkdir(exist_ok=True)
            dirty = dirty_dir / "dirty-fixture"
            dirty.write_text("controller SHA 未变")
            assert git(lane.source, "rev-parse", "HEAD") == target["controller_code_head"]
        try:
            assert acts(sweep.tick()) == [f"resume-{work}"]
        finally:
            if fault.startswith("dirty-"):
                dirty.unlink()
    marker = sweep.folder / f"{target['run_id']}.resumes"
    assert exits == [2] and not success.exists() and not marker.exists()
    assert not list(sweep.folder.glob("*.reconcile.json"))
    assert lane.status(1810) == [before]
    assert acts(sweep.tick()) == ["resume-dispatch-backoff"]
    retry_at = sweep.now() + module.timedelta(seconds=module.LAUNCH_BACKOFF_SECONDS)
    sweep.now = lambda: retry_at
    assert acts(sweep.tick()) == [f"resume-{work}"]
    assert exits == [2, 0] and marker.exists()
    [after] = lane.status(1810)
    assert after["target"] == target and after["outcome"]["publication"]["state"] == "success"
    assert lane.gateway.sent == ["pending", "success"]


@pytest.mark.parametrize("new_state", ["not-yet-pending", "visible-pending", "finished-without-receipt"])
def test_old_pass_never_finishes_a_newer_registration(lane, monkeypatch, new_state):
    # attempt 编号不是登记水位；较晚登记的合法重审可以用较低的号码。
    lane.review_pr(1810, 12)
    with monkeypatch.context() as fault:
        if new_state == "not-yet-pending":
            def quota():
                raise _external_review.EffectPending("额度不足")
            fault.setattr(lane, "admit_quota", quota)
        elif new_state == "visible-pending":
            def interrupted(*_):
                raise _external_review.EffectPending("pending 已确认，尚无结论")
            fault.setattr(lane, "run_reviewers", interrupted)
        else:
            def after_write():
                if lane.gateway.sent[-1] == "success":
                    raise _external_review.OutcomeUnknown("终态已到达，尚未写收据")
            fault.setattr(lane.gateway, "after_write", after_write)
            def only_first_status():
                return lane.gateway.rows[0]["state"] == "success"
            statuses = lane.gateway.statuses
            fault.setattr(lane.gateway, "statuses", lambda sha: statuses(sha)[1:] if only_first_status() else statuses(sha))
        with pytest.raises(_external_review.EffectPending):
            lane.review_pr(1810, 2)
    sweep, host, github = make(lane, auto_merge=True)
    cli = module.GhCli(REPOSITORY)
    state = {**CHECK_STATE, **github.pr(1810)}
    checks = [_run("DevSkim", state, check_id=1), _run("ci-ok", state, check_id=2)]
    def read(*args):
        statuses = [{**row, "creator": {"login": REVIEW_BOT, "type": "Bot"}}
                    for row in lane.gateway.statuses(state["head"])]
        return _gh_fake(statuses, checks, state=state, apps={"newchanlun-review-gate": 5664795})(*args)
    monkeypatch.setattr(cli, "_gh", read)
    _wire_status(monkeypatch, github, cli)
    monkeypatch.setattr(github, "checks", lambda n, st, b, runs: cli.checks(n, {**state, **st}, b, runs))
    actions = sweep.tick()
    expected = "resume-publish" if new_state == "finished-without-receipt" else "resume-review"
    assert acts(actions) == [expected, "check-report"]
    assert next(a["checks"]["deepagents/review"] for a in actions if a["action"] == "check-report") == "pending"
    assert host.spawned == [(1810, 2, state["head"])]
    after = sweep.tick()
    assert acts(after) == ["done", "check-report"]
    assert next(a["checks"]["deepagents/review"] for a in after if a["action"] == "check-report") == "success"


@pytest.mark.parametrize("truncated", [False, True])
def test_sweep_retains_first_page_last_even_without_second_page_link(lane, monkeypatch, truncated):
    sweep, host, github = make(lane, run=False)
    _more_pulls(lane, github, [1811, 1812])
    known, mounted = github.extra_pulls
    mounted["auto_merge"] = {}
    if truncated:
        known["auto_merge"] = {}  # 已看到的挂载仍要撤销。
    cli = module.GhCli(REPOSITORY)
    pages = []
    url = f"https://api.github.com/repositories/{module.REPOSITORY_ID}/pulls"
    def read(*args):
        page = int(args[-1].rsplit("=", 1)[1])
        pages.append(page)
        if page == 1:
            return _http_page(_full_open_page(lane.gateway.pr),
                              link=f'<{url}?page=2>; rel="next", <{url}?page=3>; rel="last"')
        if page == 2:
            return _http_page(_full_open_page(known, start=101), next_page=None if truncated else 3)
        assert not truncated and page == 3
        return _http_page([mounted])
    monkeypatch.setattr(cli, "_gh", read)
    monkeypatch.setattr(github, "open_pulls", cli.open_pulls)
    if truncated:
        with pytest.raises(SourceUnreadable, match="分页矛盾"):
            sweep.tick()
        assert pages == [1, 2] and github.calls == [("disable", 1811)]
    else:
        assert acts(sweep.tick()) == ["native-auto-merge-repo-blocked"]
        assert pages == [1, 2, 3] * 2 and github.calls == [("disable", 1812)]
    assert host.spawned == []


@pytest.mark.parametrize("defect", [None, "retarget", "duplicate-sha", "duplicate-id", "invalid-sha", "invalid-id",
                                    "truncated"])
def test_timeline_accepts_commit_sha_and_event_ids_across_verified_pages(transition, monkeypatch, defect):
    sweep, state, status, _, checks, puts = transition
    timeline = f"repos/{REPOSITORY}/issues/1810/timeline"
    good = {"event": "committed", "sha": "a" * 40, "node_id": "C_example"}
    pages = [[good, {"id": 10, "event": "head_ref_force_pushed"}],
             [{"event": "committed", "sha": "b" * 40}, {"id": 11, "event": "head_ref_force_pushed"}]]
    if defect == "retarget":
        pages[1][-1]["event"] = "base_ref_changed"
    elif defect == "duplicate-sha":
        pages[1][0]["sha"] = good["sha"].upper()
    elif defect == "duplicate-id":
        pages[1][-1]["id"] = 10
    elif defect == "invalid-sha":
        pages[1][0].update(sha="bad", id=14)  # committed 不能拿数字 ID 代替 SHA。
    elif defect == "invalid-id":
        pages[1][-1]["id"] = True
    original = _gh_fake([status], checks, state=state, puts=puts, overrides={timeline: pages})
    calls = []
    def read(*args):
        path = args[-1]
        calls.append(path)
        if defect == "truncated" and path.startswith(timeline):
            url = f"https://api.github.com/{timeline}?per_page=100"
            if path.endswith("&page=1"):
                return _http_page(pages[0], link=f'<{url}&page=2>; rel="next", <{url}&page=3>; rel="last"')
            return _http_page(pages[1])
        return original(*args)
    monkeypatch.setattr(sweep.github.checks.__self__, "_gh", read)
    actions = sweep.tick()
    assert sum(p.startswith(timeline) for p in calls) == 2 and puts == []
    if defect is None:
        report = next(a for a in actions if a["action"] == "check-report")
        assert report["checks"]["ci-ok"] == report["checks"]["DevSkim"] == "success"
    else:
        assert any(a["action"] == "evidence-insufficient" for a in actions)
        assert not any("/actions/" in p for p in calls)


@pytest.mark.parametrize("work", ["review", "publish"])
@pytest.mark.parametrize("context", ["deepagents/review", "DeepAgents/Review"])
def test_overwritten_done_pending_is_held_by_run_and_frees_next_sweep(lane, monkeypatch, work, context):
    sweep, _, github = make(lane, max_running=1)
    next_head = _pull_pushed(lane, github, 1811, 1)
    next_pr = github.extra_pulls[0]
    lane.gateway.other_pulls.append(next_pr)
    get_pr = lane.gateway.get_pr
    monkeypatch.setattr(lane.gateway, "get_pr", lambda n: copy.deepcopy(next_pr) if n == 1811 else get_pr(n))
    if work == "review":
        target = lane.target(1810, 1)
        publisher = module.external_review.StatusPublisher(lane.gateway, target, lane.state_root / "runs" / target.key,
                                                           lane.state_root / "status-locks")
        publisher.publish("pending")
    else:
        _leave_unsent_pass(lane, monkeypatch)
        target = ReviewTarget(**lane.status(1810)[0]["target"])
    folder = lane.state_root / "runs" / target.key
    journal = folder / "effects" / "status-pending.json"
    before = journal.read_bytes()
    pending = lane.gateway.rows[0]
    # 同秒较大 ID 才是最新；故意后放另一轮的失败，单测覆盖 pending 被覆盖的路径。
    lane.gateway.rows.append({**pending, "id": pending["id"] + 1, "context": context, "state": "failure",
                              "description": "unrelated terminal status"})
    stub_review_app(lane, monkeypatch)
    exits = []
    def spawn(number, attempt, head, log, resume, base):
        cmd = module.run_review_command(number, attempt, head, "/k", resume, base=base)
        exits.append((number, module.run_review(cmd[4:], github)))
        return 4000
    sweep.spawn = spawn

    actions = sweep.tick()
    assert acts(actions) == [f"resume-{work}"] and acts(actions, 1811) == ["queued"]
    mark = json.loads((folder / "pending-publication-reconcile.json").read_text())
    assert mark == {"run_id": target.run_id, "effect": "status-pending", "status_id": pending["id"]}
    assert exits == [(1810, 4)] and journal.read_bytes() == before
    assert lane.gateway.sent == ["pending"] and not module._resume_marker(sweep.folder, target.run_id).exists()
    assert not module._run_state_path(sweep.folder, target.run_id, "dispatched.json").exists()
    actions = sweep.tick()
    assert acts(actions) == ["needs-reconcile"] and launched(actions) == [1811]
    assert exits == [(1810, 4), (1811, 0)]
    assert lane.status(1811)[0]["outcome"]["publication"]["sha"] == next_head


@pytest.mark.parametrize("work", ["review", "publish", "unstable-pagination"])
def test_preclaim_app_error_cools_only_failed_run_and_preserves_resume(lane, monkeypatch, work):
    sweep, _, github = make(lane, max_running=1)
    next_head = _pull_pushed(lane, github, 1811, 1)
    next_pr = github.extra_pulls[0]
    lane.gateway.other_pulls.append(next_pr)
    original = lane.gateway.get_pr
    if work == "review":
        lane.target(1810, 1)
    else:
        _leave_unsent_pass(lane, monkeypatch)
    target = lane.status(1810)[0]["target"]
    broken = True

    def read_pr(n):
        if n == 1810 and broken and work != "unstable-pagination":
            raise _external_review.IdentityError("App PR 详情暂不可读")
        return copy.deepcopy(next_pr) if n == 1811 else original(n)

    statuses = lane.gateway.statuses

    def read_statuses(sha):
        rows = statuses(sha)
        if broken and work == "unstable-pagination" and sha == target["head_sha"]:
            return rows + rows  # 跨页重复 ID；真实发布读端返回 4，不持久隔离。
        return rows

    monkeypatch.setattr(lane.gateway, "get_pr", read_pr)
    monkeypatch.setattr(lane.gateway, "statuses", read_statuses)
    stub_review_app(lane, monkeypatch)
    exits = []
    def spawn(number, attempt, head, log, resume, base):
        cmd = module.run_review_command(number, attempt, head, "/k", resume, base=base)
        exits.append((number, module.run_review(cmd[4:], github)))
        return 4000
    sweep.spawn = spawn
    now = datetime.now(timezone.utc)
    sweep.now = lambda: now
    action = "resume-review" if work == "review" else "resume-publish"
    exit_code = module.external_review.RECONCILE_EXIT if work == "unstable-pagination" else 2
    first = sweep.tick()
    assert acts(first) == [action] and acts(first, 1811) == ["queued"] and exits == [(1810, exit_code)]
    marker = module._resume_marker(sweep.folder, target["run_id"])
    assert not marker.exists()
    assert not lane.publication_needs_reconcile(target)
    assert not module._run_state_path(sweep.folder, target["run_id"], "reconcile.json").exists()
    assert module._run_state_path(sweep.folder, target["run_id"], "dispatched.json").exists()
    second = sweep.tick()
    assert acts(second) == ["resume-dispatch-backoff"] and launched(second) == [1811]
    assert exits == [(1810, exit_code), (1811, 0)] and not marker.exists()
    assert lane.status(1811)[0]["outcome"]["publication"]["sha"] == next_head
    broken = False
    now += module.timedelta(seconds=module.LAUNCH_BACKOFF_SECONDS)
    assert acts(sweep.tick()) == [action]
    assert exits[-1] == (1810, 0) and marker.exists()


def test_clock_rollback_selects_quota_blocked_new_registration_not_old_pass(lane, monkeypatch):
    with monkeypatch.context() as clock:
        clock.setattr(module.external_review.time, "time_ns", lambda: 200)
        first = lane.review_pr(1810)
        clock.setattr(module.external_review.time, "time_ns", lambda: 100)
        with monkeypatch.context() as quota:
            def stopped():
                raise module.external_review.EffectPending("额度已满")
            quota.setattr(lane, "admit_quota", stopped)
            with pytest.raises(module.external_review.EffectPending, match="额度已满"):
                lane.review_pr(1810, 2)
        second = next(r["target"] for r in lane.status(1810) if r["target"]["attempt"] == 2)
        assert lane.gateway.sent == ["pending", "success"]
        sweep, host, _ = make(lane, run=True)
        assert acts(sweep.tick()) == ["resume-review"]
        assert host.spawned == [(1810, 2, second["head_sha"])]
        assert lane.gateway.sent == ["pending", "success", "pending", "success"]
    assert [first["target"]["registration_seq"], second["registration_seq"]] == [1, 2]


@pytest.mark.parametrize("history", ["mixed", "legacy", "tie", "gap", "boolean"])
def test_ambiguous_registration_history_holds_pr_for_reconcile(lane, history):
    # Geometry includes an older success and a newer registration without pending.
    first = ReviewTarget(**lane.review_pr(1810)["target"])
    second = lane.target(1810, 2)
    paths = [lane.state_root / "runs" / t.key / "target.json" for t in (first, second)]
    rows = [json.loads(p.read_text()) for p in paths]
    if history in ("mixed", "legacy"):
        rows[0].pop("registration_seq", None)
    if history == "legacy":
        rows[1].pop("registration_seq", None)
    if history in ("tie", "gap", "boolean"):
        rows[1]["registration_seq"] = {"tie": 1, "gap": 3, "boolean": True}[history]
    for path, row in zip(paths, rows, strict=True):
        path.write_text(json.dumps(row))
    sweep, host, _ = make(lane, run=False)
    assert acts(sweep.tick()) == ["needs-reconcile"]
    assert host.spawned == []
    with pytest.raises(module.external_review.NeedsReconcile):
        lane.target(1810, 3)
    assert lane.gateway.sent == ["pending", "success"]


@pytest.mark.parametrize("damage", ["missing-ledger", "uncommitted-target"])
def test_r42_sweep_holds_pr_without_complete_registration(lane, damage):
    lane.review_pr(1810)
    lane.target(1810, 2)
    ledger = lane._registration_path(1810)
    if damage == "missing-ledger":
        ledger.unlink()
    else:
        record = module._read(ledger)
        record["commits"].pop()
        module._save(ledger, record)
    sweep, host, _ = make(lane, run=False)
    assert acts(sweep.tick()) == ["needs-reconcile"]
    assert host.spawned == [] and lane.gateway.sent == ["pending", "success"]


def _legacy_registrations(lane, rounds):
    targets = [ReviewTarget(**lane.review_pr(1810, attempt)["target"]) for attempt in range(1, rounds + 1)]
    lane._registration_path(1810).unlink()
    lane._waterline_path(1810).unlink()  # 旧格式，不模拟新锚点丢失
    paths = {}
    for target in targets:
        path = lane.state_root / "runs" / target.key / "target.json"
        record = json.loads(path.read_bytes())
        record.pop("registration_seq")
        record.pop("prior_status_owner")
        # 不按目录名、mtime 或 registered_at_ns 为旧轮补序。
        record["registered_at_ns"] = 1000 - target.attempt
        path.write_text(json.dumps(record, indent=3) + "\n")
        paths[path] = path.read_bytes()
    return paths


@pytest.mark.parametrize("rounds", [1, 2])
def test_old_registration_blocks_new_head_until_explicit_seal(lane, monkeypatch, capsys, rounds):
    originals = _legacy_registrations(lane, rounds)
    before = list(lane.gateway.sent)
    git(lane.source, "commit", "--allow-empty", "-qm", "new head after upgrade")
    head = lane.gateway.pr["head"]["sha"] = git(lane.source, "rev-parse", "HEAD")
    sweep, host, _ = make(lane)
    action, detail = sweep.decide(lane.gateway.pr, set(), 0)
    assert action == "needs-reconcile" and "seal-legacy" in detail["reason"]
    assert acts(sweep.tick()) == ["needs-reconcile"]
    assert host.spawned == [] and lane.gateway.sent == before
    with pytest.raises(module.external_review.NeedsReconcile, match="seal-legacy"):
        lane.target(1810, 1)

    # CLI 无凭据预览，再明确确认完整集合。
    ext = module.external_review
    monkeypatch.setattr(ext, "ExternalReview", lambda gateway: lane if gateway is None else pytest.fail("unexpected API"))
    command = ["seal-legacy", "--pr", "1810"]
    assert ext.main(command) == 0
    preview = json.loads(capsys.readouterr().out)
    assert preview["sealed"] is False and len(preview["originals"]) == rounds
    assert not lane._registration_path(1810).exists()
    assert ext.main([*command, "--expect-digest", preview["digest"]]) == 0
    seal = json.loads(capsys.readouterr().out)
    assert seal == {**preview, "sealed": True}
    assert lane.seal_legacy(1810, preview["digest"]) == seal
    assert ext._read(lane._registration_path(1810))["reservations"] == []
    monkeypatch.setattr(ext.time, "time_ns", lambda: 1)
    assert acts(sweep.tick()) == ["launch"]
    assert host.spawned == [(1810, 1, head)] and lane.gateway.sent == before + ["pending", "success"]
    rows, order = lane.registration_status(1810)
    [new] = [row for row in rows if row["target"]["run_id"] in order]
    assert new["target"]["registration_seq"] == 1 and new["outcome"]["publication"]["sha"] == head
    assert acts(sweep.tick()) == ["done"]
    assert {path: path.read_bytes() for path in originals} == originals


@pytest.mark.parametrize("change", ["bytes", "missing"])
def test_legacy_seal_binds_entire_original_inventory(lane, change):
    originals = _legacy_registrations(lane, 2)
    path = next(iter(originals))
    preview = lane.seal_legacy(1810)

    def change_original():
        if change == "missing":
            path.unlink()
        else:
            path.write_bytes(originals[path] + b"\n")

    change_original()
    with pytest.raises(module.external_review.NeedsReconcile, match="摘要|缺少登记原件"):
        lane.seal_legacy(1810, preview["digest"])
    assert not lane._registration_path(1810).exists()
    path.write_bytes(originals[path])
    assert lane.seal_legacy(1810, preview["digest"])["sealed"]
    change_original()
    sweep, host, _ = make(lane)
    assert sweep.decide(lane.gateway.pr, set(), 0)[0] == "needs-reconcile"
    assert acts(sweep.tick()) == ["needs-reconcile"] and host.spawned == []
    with pytest.raises(module.external_review.NeedsReconcile, match="封存基线|缺少登记原件"):
        lane.target(1810, 3)


@pytest.mark.parametrize("interrupted", [False, True])
def test_r55_seal_only_waterline_prevents_legacy_reactivation_after_ledger_loss(lane, monkeypatch, capsys,
                                                                               interrupted):
    ext = module.external_review
    target = lane.target(1810, 1)
    path = lane.state_root / "runs" / target.key / "target.json"
    legacy = module._read(path)
    del legacy["registration_seq"]
    module._save(path, legacy)
    ledger, anchor = lane._registration_path(1810), lane._waterline_path(1810)
    ledger.unlink()
    anchor.unlink()  # 模拟升级前只有一份无序号原件，尚无封存。
    assert lane._require_active(ReviewTarget(**legacy), lane._registration(1810)) == {target.run_id: 1}
    preview = lane.seal_legacy(1810)
    if interrupted:
        save = ext._save

        def interrupt_ledger_write(path, record):
            if path == ledger:
                raise OSError("登记账尚未写入")
            save(path, record)

        with monkeypatch.context() as crash:
            crash.setattr(ext, "_save", interrupt_ledger_write)
            with pytest.raises(OSError, match="登记账尚未写入"):
                lane.seal_legacy(1810, preview["digest"])
    else:
        assert lane.seal_legacy(1810, preview["digest"]) == {**preview, "sealed": True}
        assert module._read(ledger)["waterline"] == module._read(anchor)
        ledger.unlink()
    assert module._read(anchor)["legacy_seal"] == {k: v for k, v in preview.items() if k != "sealed"}
    assert module._read(anchor)["max_reserved_seq"] == 0

    with pytest.raises(ext.NeedsReconcile, match="登记账缺失|封存尚未完成"):
        lane._require_active(ReviewTarget(**legacy), lane._registration(1810))
    stub_review_app(lane, monkeypatch)
    assert ext.main(["status", "--pr", "1810"]) == ext.RECONCILE_EXIT
    assert json.loads(capsys.readouterr().out)["action"] == "needs-reconcile"
    assert ext.main(["review-pr", "--pr", "1810", "--private-key", "/k", "--expect-head", target.head_sha,
                     "--expect-base", target.base_sha, "--expect-run-id", target.run_id]) == ext.RECONCILE_EXIT
    assert json.loads(capsys.readouterr().out)["action"] == "needs-reconcile"
    assert module._read(path) == legacy and not lane.gateway.sent and not ledger.exists()
    command = ["seal-legacy", "--pr", "1810", "--expect-digest", preview["digest"]]
    if interrupted:
        wrong = "sha256:" + "f" * 64
        assert ext.main([*command[:-1], wrong]) == ext.RECONCILE_EXIT
        assert not ledger.exists()
        redo = anchor.read_bytes()
        module._save(anchor, {**module._read(anchor), "committed_count": 1})
        assert ext.main(command) == ext.RECONCILE_EXIT  # 有意图也不能越过水位矛盾。
        assert not ledger.exists()
        anchor.write_bytes(redo)
        capsys.readouterr()
        assert ext.main(command) == 0
        assert json.loads(capsys.readouterr().out)["sealed"] is True
        assert ext.main(command) == 0  # 同摘要可幂等复跑。
        assert module._read(ledger)["waterline"] == module._read(anchor)
        assert lane.registration_status(1810)[1] == {}
        with pytest.raises(ext.NeedsReconcile, match="仅供读取"):
            lane.reconcile(target.run_id, "封存轮不可恢复执行")
        ledger.unlink()  # 完成后的损坏已没有合法重放意图。
    assert ext.main(command) == ext.RECONCILE_EXIT
    assert not ledger.exists() and not lane.gateway.sent and module._read(path) == legacy



def test_sealed_old_round_is_read_only_and_fresh_attempt_can_take_same_head(lane):
    [path] = _legacy_registrations(lane, 1)
    raw = path.read_bytes()
    legacy = json.loads(raw)
    # 模拟旧部署留下的同 head owner（可能没有序号，也可能在 asdict 中为 null）。
    owner = lane.state_root / "status-locks" / f'r{legacy["repository_id"]}-{legacy["head_sha"]}' / "publisher.json"
    module.external_review._save(owner, {"target": legacy, "run_id": legacy["run_id"]})
    expected = lane.seal_legacy(1810)["digest"]
    with module.external_review._lock(path.parent, create=False):
        with pytest.raises(module.external_review.EffectPending, match="持锁"):
            lane.seal_legacy(1810, expected)
    lane.seal_legacy(1810, expected)
    with pytest.raises(module.external_review.NeedsReconcile, match="仅供读取"):
        lane.review_pr(1810, 1)
    with pytest.raises(module.external_review.NeedsReconcile, match="仅供读取"):
        lane.reconcile(legacy["run_id"], "核验原件")
    sweep, host, _ = make(lane)
    assert acts(sweep.tick()) == ["launch"]
    assert host.spawned == [(1810, 2, legacy["head_sha"])]
    assert lane.gateway.sent == ["pending", "success", "pending", "success"]
    assert path.read_bytes() == raw


@pytest.mark.parametrize("fault", ["http", "timeout"])
@pytest.mark.parametrize("failed_read", [1, 2])
def test_latest_detail_failure_invalidates_successful_first_withdraw(lane, monkeypatch, fault, failed_read):
    sweep, host, github = make(lane, run=False)
    lane.gateway.pr["auto_merge"] = {}
    real_pr = github.pr
    reads = []

    def read(number):
        reads.append(number)
        assert github.calls == [("disable", 1810)]
        if len(reads) == failed_read:
            lane.gateway.pr["auto_merge"] = {}  # A mount may reappear after the first withdrawal.
            (_hang if fault == "timeout" else _raise)()
        return real_pr(number)

    monkeypatch.setattr(github, "pr", read)
    if fault == "timeout":
        with pytest.raises(SourceUnreadable) as caught:
            sweep.tick()
        actions = caught.value.actions
    else:
        actions = sweep.tick()
    assert reads == [1810] * failed_read
    assert github.calls == [("disable", 1810), ("disable", 1810)] and host.spawned == []
    assert any(a.get("auto_merge_withdrawn") is True for a in actions)


@pytest.mark.parametrize("defect", [None, "retarget", "retarget-node-only", "cross-no-issue-id",
                                    "node-only-missing-id", "duplicate-cross", "duplicate-node",
                                    "node-alias", "automatic-retarget"])
def test_paginated_timeline_cross_reference_and_retarget_are_distinct(transition, monkeypatch, defect):
    sweep, state, status, _, checks, puts = transition
    timeline = f"repos/{REPOSITORY}/issues/1810/timeline"
    cross = {"event": "cross-referenced", "created_at": "2026-11-27T00:00:00Z",
             "source": {"type": "issue", "issue": {"id": 701, "node_id": "I_source"}},
             "actor": {"id": 17, "node_id": "U_actor"}}
    node_only = {"event": "line-commented", "node_id": "PRRC_thread"}
    pages = [[{"event": "committed", "sha": "a" * 40}, cross, node_only],
             [{"event": "commented", "id": 42, "node_id": "IC_comment"},
              {"event": "reviewed", "node_id": "PRR_review"},
              {"event": "subscribed", "id": 88},
              {"event": "commit-commented", "comments": [{"id": 550, "node_id": "CC_comment"}]}]]
    if defect in ("retarget", "retarget-node-only", "automatic-retarget"):
        kind = "automatic_base_change_failed" if defect == "automatic-retarget" else "base_ref_changed"
        pages[1].append({"event": kind, "node_id": "BRC_change",
                         **({} if defect == "retarget-node-only" else {"id": 99})})
    if defect == "cross-no-issue-id":
        cross["source"]["issue"] = {"number": 42}
    if defect == "node-only-missing-id":
        node_only.pop("node_id")
    if defect == "duplicate-cross":
        pages[1].append({**cross, "updated_at": "2026-11-28T00:00:00Z"})
    if defect == "duplicate-node":
        pages[1].append(dict(node_only))
    if defect == "node-alias":
        pages[1].append({**node_only, "id": 43})
    original = _gh_fake([status], checks, state=state, puts=puts, overrides={timeline: pages})
    calls = []

    def read(*args):
        calls.append(args[-1])
        return original(*args)

    monkeypatch.setattr(sweep.github.checks.__self__, "_gh", read)
    actions = sweep.tick()
    assert sum(p.startswith(timeline) for p in calls) == 2 and puts == []
    if defect is None:
        report = next(a for a in actions if a["action"] == "check-report")
        assert report["checks"]["ci-ok"] == report["checks"]["DevSkim"] == "success"
    else:
        report = next(a for a in actions if a["action"] == "evidence-insufficient")
        if defect in ("retarget", "automatic-retarget"):
            assert "改投" in report["reason"]
        assert not any("/actions/" in p for p in calls)


def test_lost_quota_blocked_registration_never_revives_previous_pass(lane, monkeypatch):
    first = ReviewTarget(**lane.review_pr(1810)["target"])
    with monkeypatch.context() as fault:
        def quota():
            raise module.external_review.EffectPending("额度已满")
        fault.setattr(lane, "admit_quota", quota)
        with pytest.raises(module.external_review.EffectPending, match="额度已满"):
            lane.review_pr(1810, 2)
    second = ReviewTarget(**next(row["target"] for row in lane.status(1810) if row["target"]["attempt"] == 2))
    assert second.patch_id == first.patch_id and second.registration_seq == 2
    (lane.state_root / "runs" / second.key / "target.json").unlink()
    sweep, host, _ = make(lane, run=False)
    assert acts(sweep.tick()) == ["needs-reconcile"] and host.spawned == []
    assert lane.gateway.sent == ["pending", "success"]


@pytest.mark.parametrize("second_published", [True, False])
def test_old_remote_status_compared_to_newest_local_publication(lane, monkeypatch, second_published):
    first = lane.review_pr(1810)
    remote = [{**lane.gateway.statuses(first["target"]["head_sha"])[0], "creator": {"login": REVIEW_BOT, "type": "Bot"}}]
    assert remote[0]["id"] == first["publication"]["id"]
    if second_published:
        second = ReviewTarget(**lane.review_pr(1810, 2)["target"])
    else:
        second = lane.target(1810, 2)
    sweep, host, github = make(lane, run=False)
    cli = module.GhCli()
    monkeypatch.setattr(cli, "_gh", _gh_fake(remote, []))
    _wire_status(monkeypatch, github, cli)
    if second_published:
        assert acts(sweep.tick()) == ["needs-reconcile"] and host.spawned == []
    else:
        assert acts(sweep.tick()) == ["resume-review"]
        assert host.spawned == [(1810, 2, second.head_sha)]


def test_gh_routes_settings_inventory_detail_and_withdrawal_to_same_host(monkeypatch):
    monkeypatch.setenv("GH_HOST", "ghe.example.test")
    seen = []
    repository = REPOSITORY.lower()

    def run(command, **kw):
        args = command[1:]
        host = args[args.index("--hostname") + 1] if "--hostname" in args else kw.get("env", os.environ)["GH_HOST"]
        if args[0] == "pr":
            target = args[args.index("-R") + 1].lower()
            if target.count("/") == 2:
                host, target = target.split("/", 1)
            seen.append(("withdraw", host, target))
            return SimpleNamespace(stdout="")
        path = next(a for a in args if a.startswith("repos/"))
        kind = "inventory" if "?" in path else "detail" if path.endswith("/pulls/1810") else "setting"
        seen.append((kind, host, "/".join(path.lower().split("/")[1:3])))
        payload = {"id": module.REPOSITORY_ID, "full_name": REPOSITORY, "allow_auto_merge": False}
        return SimpleNamespace(stdout={
            "setting": json.dumps(payload),
            "inventory": _http_page([_pull_original(CHECK_STATE)]),
            "detail": json.dumps(_pull_original(CHECK_STATE)),
        }[kind])

    monkeypatch.setattr(module.subprocess, "run", run)
    cli = module.GhCli()
    assert cli.allow_auto_merge() is False and cli.open_pulls().pulls[0]["number"] == 1810
    assert cli.pr(1810)["repository_id"] == module.REPOSITORY_ID
    cli.disable_auto_merge(1810)
    assert seen and {"setting", "inventory", "detail", "withdraw"} == {call[0] for call in seen}
    assert all((host, repo) == ("github.com", repository) for _, host, repo in seen)


@pytest.mark.parametrize("source", ["setting", "detail"])
def test_gh_rejects_a_different_repository_id(monkeypatch, source):
    cli = module.GhCli()
    state = {**CHECK_STATE, "repository_id": 998}
    payload = ({"id": 998, "full_name": REPOSITORY, "allow_auto_merge": False}
               if source == "setting" else _pull_original(state))
    monkeypatch.setattr(cli, "_gh", lambda *args: json.dumps(payload))
    with pytest.raises(module.EvidenceInsufficient, match="仓库"):
        (cli.allow_auto_merge if source == "setting" else lambda: cli.pr(1810))()


def test_disabled_file_diagnostics_never_reads_files_but_rechecks_mounts_and_dispatches(lane, monkeypatch):
    _leave_unpublished_outcome(lane)
    github = FakeGitHub(lane)
    _more_pulls(lane, github, [1811])
    github.extra_pulls[0]["head"]["sha"] = lane.gateway.pr["base"]["sha"]
    github.states[1811] = {"auto_merge": True}
    details, files = [], []
    pr = github.pr

    def detail(number):
        details.append(number)
        return pr(number)

    def timeout(number):
        files.append(number)
        _hang()

    monkeypatch.setattr(github, "pr", detail)
    monkeypatch.setattr(github, "pr_files", timeout)
    sweep, host, _ = make(lane, github=github, run=False, auto_merge=False)
    assert "native-auto-merge-repo-blocked" in acts(sweep.tick(), 1810)
    assert sorted(details) == [1810, 1810, 1811, 1811]
    assert not files and github.calls == [("disable", 1811)] and host.spawned == []
    github.states[1811]["auto_merge"] = False
    actions = sweep.tick()
    assert acts(actions, 1810) == ["resume-publish"] and acts(actions, 1811) == ["launch"]
    assert not files and github.calls == [("disable", 1811)]


def test_empty_reserved_slot_does_not_supersede_previous_pass(lane, monkeypatch):
    first = lane.review_pr(1810)
    mkdir = module.external_review._mkdir_durable

    def interrupted(path):
        if path.parent == lane.state_root / "runs":
            raise OSError("run mkdir interrupted")
        mkdir(path)

    with monkeypatch.context() as fault:
        fault.setattr(module.external_review, "_mkdir_durable", interrupted)
        with pytest.raises(OSError, match="run mkdir"):
            lane.target(1810, 2)
    sweep, host, _ = make(lane, run=False)
    assert acts(sweep.tick()) == ["done"] and host.spawned == []
    assert lane.registration_status(1810)[1] == {first["run_id"]: 1}


def test_dispatch_does_not_reuse_reconciliation_for_a_different_receipt(lane, monkeypatch):
    lane.review_pr(1810)
    sweep, host, github = make(lane, run=False)
    read = github.review_status

    def replaced(number, state, runs, publisher):
        assert read(number, state, runs, publisher) == "success"
        lane.review_pr(1810, 2)  # 检查与决定之间，新登记轮已发布；本轮读回的仍只是 A。
        return "success"

    monkeypatch.setattr(github, "review_status", replaced)
    actions = sweep.tick()
    assert acts(actions) == ["needs-reconcile"] and host.spawned == []
    assert "未经本轮远端对账" in actions[-1]["reason"]


def test_r43_publisher_change_persists_refusal_and_frees_the_single_slot(lane, monkeypatch):
    sweep, host, github = make(lane, run=False, max_running=1)
    _pull_pushed(lane, github, 1811, 1)
    confirm = _external_review.StatusPublisher._confirm_success
    lane.gateway.client.identity.app_id = module.EXECUTOR_APP_ID
    lane.gateway.bot = _external_review.Gateway.bot

    def interrupt(*args):
        raise KeyboardInterrupt("GitHub 已回 ID，outcome 尚未写 publication")

    with monkeypatch.context() as fault:
        fault.setattr(_external_review.StatusPublisher, "_confirm_success", interrupt)
        with pytest.raises(KeyboardInterrupt):
            lane.review_pr(1810)
    [row] = lane.status(1810)
    assert "publication" not in row["outcome"]
    target = ReviewTarget(**row["target"])
    folder = lane.state_root / "runs" / target.key
    response = module._read(folder / "status-success-response.json")
    assert response["status_id"] == 2
    lane.gateway.client.identity.app_id = 5664795
    lane.gateway.bot = REVIEW_BOT
    stub_review_app(lane, monkeypatch)
    calls = _external_review._track_fsync(monkeypatch)
    sent = lane.gateway.sent[:]
    exits = []

    def spawn(number, attempt, head, log, resume, base):
        if number == 1810:
            cmd = module.run_review_command(number, attempt, head, "/k", resume, base=base)
            exits.append(module.run_review(cmd[4:], github))
            return 4242
        return host.spawn(number, attempt, head, log, resume, base)

    sweep.spawn = spawn
    assert _external_review.StatusPublisher._confirm_success is confirm
    first = sweep.tick()
    assert acts(first) == ["resume-publish"] and acts(first, 1811) == ["queued"]
    assert exits == [4] and lane.gateway.sent == sent
    marker = folder / "pending-publication-reconcile.json"
    saved = module._read(marker)
    assert saved["run_id"] == target.run_id and saved["effect"] == "status-success"
    assert saved["status_id"] == response["status_id"] and saved["publisher"] == response["publisher"]
    assert "发布者" in saved["publication_refused"]
    inodes = [_external_review._inode(marker), _external_review._inode(folder)]
    assert any(calls[i:i + 2] == inodes for i in range(len(calls) - 1))
    second = sweep.tick()
    assert acts(second) == ["needs-reconcile"] and acts(second, 1811) == ["launch"]
    assert exits == [4] and [s[0] for s in host.spawned] == [1811]


@pytest.mark.parametrize("damage", ["missing", "empty"])
def test_r43_first_reservation_survives_loss_of_its_ledger(lane, monkeypatch, damage):
    mkdir = module.external_review._mkdir_durable
    ledger = lane._registration_path(1810)
    anchor = lane._waterline_path(1810)
    calls = _external_review._track_fsync(monkeypatch)

    def interrupt(path):
        if path.parent == lane.state_root / "runs":
            reserved, = module._read(ledger)["reservations"]
            assert module._read(anchor)["latest_run_id"] == reserved["run_id"]
            assert module._read(anchor)["max_reserved_seq"] == reserved["registration_seq"] == 1
            inodes = [_external_review._inode(anchor), _external_review._inode(anchor.parent)]
            assert any(calls[i:i + 2] == inodes for i in range(len(calls) - 1))
            raise KeyboardInterrupt("seq 1 已同步，尚未创建 run 目录")
        mkdir(path)

    with monkeypatch.context() as fault:
        fault.setattr(module.external_review, "_mkdir_durable", interrupt)
        with pytest.raises(KeyboardInterrupt):
            lane.target(1810, 1)
    if damage == "missing":
        ledger.unlink()
    else:
        module._save(ledger, {"legacy_seal": None, "reservations": [], "commits": []})
    saved_anchor = anchor.read_bytes()
    assert not list((lane.state_root / "runs").iterdir())
    with pytest.raises(module.external_review.NeedsReconcile, match="水位"):
        lane.review_pr(1810)
    coords = _external_review.load_target(lane.gateway, 1810)
    with pytest.raises(module.external_review.NeedsReconcile, match="水位"):
        lane.would_reuse(coords)
    sweep, host, github = make(lane, run=False, max_running=1)
    _pull_pushed(lane, github, 1811, 1)
    actions = sweep.tick()
    assert acts(actions) == ["needs-reconcile"] and acts(actions, 1811) == ["launch"]
    assert [s[0] for s in host.spawned] == [1811] and lane.gateway.sent == []
    assert anchor.read_bytes() == saved_anchor and not list((lane.state_root / "runs").iterdir())


@pytest.mark.parametrize("native", ["unmounted", "mounted", "unknown"])
def test_r43_human_gate_does_not_impersonate_native_mount(lane, monkeypatch, native):
    github = FakeGitHub(lane)
    github.files[1810] = [{"filename": "rust/src/trading/order.rs", "status": "modified", "changes": 1}]
    _pull_pushed(lane, github, 1811, 1)
    _pull_pushed(lane, github, 1812, 2)
    lane.gateway.other_pulls.extend(github.extra_pulls)
    get_pr = lane.gateway.get_pr
    monkeypatch.setattr(lane.gateway, "get_pr",
                        lambda n: copy.deepcopy(github._pr(n)) if n in (1811, 1812) else get_pr(n))
    with monkeypatch.context() as fault:
        fault.setitem(lane.gateway.repository, "allow_auto_merge", True)
        with pytest.raises(_external_review.EffectPending, match="待补发"):
            lane.review_pr(1812)
    if native == "mounted":
        github.states[1810] = {"auto_merge": True}
    elif native == "unknown":
        github.fail[1810] = {"pr"}

    def denied(number):
        github.calls.append(("disable", number))
        raise TimeoutError("撤销不可用")

    monkeypatch.setattr(github, "disable_auto_merge", denied)
    sweep, host, _ = make(lane, run=False, github=github, max_running=3, auto_merge=True)
    result = sweep.tick()
    if native == "unmounted":
        assert github.calls == []
        assert next(a for a in result if a["action"] == "needs-human-confirm")["human_gated"] is True
        assert "launch" in acts(result, 1811) and "resume-publish" in acts(result, 1812)
    else:
        assert github.calls == [("disable", 1810)] and host.spawned == []
        assert "native-auto-merge-repo-blocked" in acts(result, 1811)
        assert "native-auto-merge-repo-blocked" in acts(result, 1812)


def test_r43_sweep_quarantines_mixed_outcome_before_dispatch(lane):
    original = lane.review_pr(1810)
    target = lane.target(1810, 2)
    folder = lane.state_root / "runs" / target.key
    _external_review.StatusPublisher(lane.gateway, target, folder, lane.state_root / "status-locks").publish("pending")
    module._save(folder / "outcome.json", original)
    sweep, host, github = make(lane, run=False, max_running=1)
    _pull_pushed(lane, github, 1811, 1)
    sent = lane.gateway.sent[:]
    assert next(row for row in lane.status(1810) if row["target"]["run_id"] == target.run_id)["needs_reconcile"]
    assert not (folder / "outcome-reconcile.json").exists()  # 只读诊断不持久隔离。

    actions = sweep.tick()
    assert acts(actions) == ["needs-reconcile"] and acts(actions, 1811) == ["launch"]
    assert [p[0] for p in host.spawned] == [1811] and lane.gateway.sent == sent
    assert module._read(folder / "outcome-reconcile.json")["run_id"] == target.run_id


def test_r46_restored_valid_outcome_stays_quarantined_in_sweep_and_manual_publish(lane, monkeypatch, capsys):
    review = _external_review.module
    with monkeypatch.context() as fault:
        def interrupt(target, folder, publisher, result):
            raise KeyboardInterrupt("valid outcome saved before publication")

        fault.setattr(lane, "_publish_final", interrupt)
        with pytest.raises(KeyboardInterrupt, match="valid outcome saved"):
            lane.review_pr(1810)
    [row] = lane.status(1810)
    target = ReviewTarget(**row["target"])
    folder = lane.state_root / "runs" / target.key
    outcome = folder / "outcome.json"
    saved = row["outcome"]
    assert saved["verdict"] == "PASS" and "publication" not in saved
    sweep, host, github = make(lane, run=False)
    module._save(outcome, {**saved, "run_id": "not-this-run"})
    assert acts(sweep.tick()) == ["needs-reconcile"]
    marker = folder / "outcome-reconcile.json"
    original_marker = marker.read_bytes()
    module._save(outcome, saved)
    assert acts(sweep.tick()) == ["needs-reconcile"]

    monkeypatch.setattr(review, "load_identity", lambda *args: None)
    monkeypatch.setattr(review, "ReviewAppClient", lambda *args, **kwargs: nullcontext(
        SimpleNamespace(verify=lambda: None)))
    monkeypatch.setattr(review, "ReviewGateway", lambda client: lane.gateway)
    monkeypatch.setattr(review, "ExternalReview", lambda gateway: lane)
    assert review.main(["review-pr", "--pr", "1810", "--private-key", "/unused-fixture.pem", "--publish-only",
                        "--expect-head", target.head_sha, "--expect-base", target.base_sha,
                        "--expect-run-id", target.run_id]) == review.RECONCILE_EXIT
    assert json.loads(capsys.readouterr().out)["action"] == "needs-reconcile"
    with pytest.raises(review.OutcomeNeedsReconcile, match="已隔离"):
        lane._publish_final(target, folder, SimpleNamespace(publish=lambda _: pytest.fail("publish called")), saved)
    assert marker.read_bytes() == original_marker
    assert module._read(outcome) == saved and not (folder / "effects" / "status-success.json").exists()
    assert lane.gateway.sent == ["pending"] and not host.spawned and not github.calls


def test_r44_missing_state_does_not_erase_observed_mount(lane, monkeypatch):
    github = FakeGitHub(lane)
    _more_pulls(lane, github, [1811])
    mounted = github.extra_pulls[0]
    del mounted["state"]
    mounted["auto_merge"] = {"merge_method": "merge"}
    monkeypatch.setattr(github, "open_pulls", lambda: module.stable_open_pulls(
        lambda page: ([lane.gateway.pr, mounted], None), module.REPOSITORY, module.REPOSITORY_ID))
    sweep, host, _ = make(lane, github=github, run=False)
    with pytest.raises(SourceUnreadable) as failed:
        sweep.tick()
    assert failed.value.observed_mounts == {1811: mounted["head"]["sha"]}
    assert github.calls == [("disable", 1811)]
    assert not host.spawned and not lane.gateway.sent


def test_r44_status_missing_git_object_is_readonly_and_recovers(lane, tmp_path, monkeypatch, capsys):
    published = lane.review_pr(1810)
    target = ReviewTarget(**published["target"])
    folder = lane.state_root / "runs" / target.key
    obj = lane.source / ".git" / "objects" / target.head_sha[:2] / target.head_sha[2:]
    quarantine = tmp_path / "missing-object"
    obj.rename(quarantine)
    monkeypatch.setattr(module.external_review, "ExternalReview", lambda gateway: lane)

    def snapshot():
        return {path.relative_to(lane.state_root): (path.stat().st_mtime_ns, path.read_bytes() if path.is_file() else None)
                for path in lane.state_root.rglob("*")}

    before = snapshot()
    try:
        with monkeypatch.context() as readonly:
            fsync_calls = _external_review._track_fsync(readonly)
            assert module.external_review.main(["status", "--pr", "1810"]) == 0
            [row] = json.loads(capsys.readouterr().out)
            assert "暂缺冻结 Git 证据" in row["evidence_unavailable"]
            assert row["outcome"] is None and not row.get("needs_reconcile")
            assert not fsync_calls and snapshot() == before
        sweep, host, _ = make(lane, run=False)
        assert acts(sweep.tick()) == ["needs-source-sync"]
        assert not host.spawned and not (folder / "outcome-reconcile.json").exists()
    finally:
        quarantine.rename(obj)
    assert module.external_review.main(["status", "--pr", "1810"]) == 0
    [restored] = json.loads(capsys.readouterr().out)
    assert restored["outcome"] == published
    assert acts(sweep.tick()) == ["done"] and not host.spawned
    assert lane.gateway.sent == ["pending", "success"]


@pytest.mark.parametrize("damage", ["missing-outcome", "changed-outcome", "missing-receipt", "changed-receipt"])
def test_r44_sweep_rechecks_frozen_stale_competitor_after_reuse_success(lane, env, damage):
    stale = _external_review._legacy_auth_stale(lane)
    _external_review._seal_stale_history(lane, stale)
    _external_review._advance_main(lane, env)
    first = lane.review_pr(1810)
    _external_review._advance_main(lane, env)
    reused = lane.review_pr(1810)
    assert reused["reused_from"]["run_id"] == first["run_id"]
    sweep, host, _ = make(lane, run=False)
    assert acts(sweep.tick()) == ["done"]

    path = stale / "outcome.json" if damage.endswith("outcome") else stale / MODELS[0] / "receipt.json"
    if damage.startswith("missing"):
        path.unlink()
    else:
        module._save(path, {**module._read(path), "reason": "changed after proof was frozen"})
    assert acts(sweep.tick()) == ["needs-reconcile"]
    target = ReviewTarget(**reused["target"])
    marker = lane.state_root / "runs" / target.key / "outcome-reconcile.json"
    assert module._read(marker)["run_id"] == reused["run_id"]
    assert not host.spawned and lane.gateway.sent == ["pending", "success"] * 3


def test_r44_sweep_refuses_same_second_reused_publication_on_readback(lane, env):
    lane.review_pr(1810)
    _external_review._advance_main(lane, env)
    published = lane.review_pr(1810)
    sweep, host, _ = make(lane, run=False)
    assert acts(sweep.tick()) == ["done"]
    row = next(row for row in lane.gateway.rows if row["id"] == published["publication"]["id"])
    row.update(created_at=_external_review.STATUS_TIME, updated_at=_external_review.STATUS_TIME)
    assert acts(sweep.tick()) == ["needs-reconcile"]
    assert not host.spawned


@pytest.mark.parametrize("fault_at", [None, "file", "directory"])
def test_r44_resume_claim_is_durable_before_any_external_effect(lane, monkeypatch, fault_at):
    target = lane.target(1810, 1)
    _, _, github = make(lane, run=False)
    stub_review_app(lane, monkeypatch)
    marker = lane.state_root / "sweep" / f"{target.run_id}.resumes"
    fsync = os.fsync
    events = []

    def sync(fd):
        info = os.fstat(fd)
        for phase, path in (("file", marker), ("directory", marker.parent)):
            if path.exists() and (info.st_dev, info.st_ino) == _external_review._inode(path):
                assert marker.read_text() == f"{target.run_id}\n"
                events.append(phase)
                if fault_at == phase:
                    raise OSError("续跑认领同步失败")
        fsync(fd)

    sent = lane.gateway.set_status

    def send(*args):
        assert events[:2] == ["file", "directory"] and fault_at is None
        events.append("send")
        return sent(*args)

    run = lane.run_reviewers

    def review(*args):
        assert events[:2] == ["file", "directory"] and fault_at is None
        events.append("review")
        return run(*args)

    monkeypatch.setattr(os, "fsync", sync)
    monkeypatch.setattr(lane.gateway, "set_status", send)
    monkeypatch.setattr(lane, "run_reviewers", review)
    command = module.run_review_command(1810, 1, target.head_sha, "/k",
                                        module.ResumeRun(target.base_sha, target.run_id, False))
    assert module.run_review(command[4:], github) == (2 if fault_at else 0)
    if fault_at:
        assert events == (["file"] if fault_at == "file" else ["file", "directory"])
        assert not lane.gateway.sent and not _external_review._launches(lane)
        assert module.run_review(command[4:], github) == module.external_review.RECONCILE_EXIT
    else:
        assert events == ["file", "directory", "send", "review", "send"]
        assert lane.gateway.sent == ["pending", "success"]


def test_r45_committed_registration_cannot_rollback_to_reservation(lane, monkeypatch, tmp_path):
    ext = module.external_review
    original = lane.review_pr(1810)
    ledger = lane._registration_path(1810)
    anchor = lane._waterline_path(1810)
    save = ext._save
    reserved = []

    def snapshot(path, record):
        save(path, record)
        if path == ledger and len(record["reservations"]) == 2 and len(record["commits"]) == 1:
            reserved.append(path.read_bytes())

    def quota():
        raise _external_review.EffectPending("quota-paused")

    with monkeypatch.context() as cut:
        cut.setattr(ext, "_save", snapshot)
        cut.setattr(lane, "admit_quota", quota)
        with pytest.raises(_external_review.EffectPending, match="quota-paused"):
            lane.review_pr(1810, 2)
    [backed_up_ledger] = reserved
    new_target = ReviewTarget(**module._read(ledger)["reservations"][-1]["target"])
    assert module._read(ledger)["commits"][-1]["run_id"] == new_target.run_id
    assert lane.gateway.sent == ["pending", "success"]
    assert lane.gateway.statuses(new_target.head_sha)[0]["id"] == original["publication"]["id"]
    (lane.state_root / "runs" / new_target.key).rename(tmp_path / "second-run")
    ledger.write_bytes(backed_up_ledger)
    watermark = anchor.read_bytes()

    with monkeypatch.context() as readonly:
        fsync_calls = _external_review._track_fsync(readonly)
        with pytest.raises(ext.NeedsReconcile, match="独立水位"):
            lane.status(1810)
        assert not fsync_calls and ledger.read_bytes() == backed_up_ledger and anchor.read_bytes() == watermark
    sweep, host, _ = make(lane, run=False)
    assert acts(sweep.tick()) == ["needs-reconcile"]
    assert not host.spawned and lane.gateway.sent == ["pending", "success"]


def test_r45_old_head_timeout_affects_only_reuse_priority(lane, env, monkeypatch):
    previous = lane.review_pr(1810)
    old_head = previous["target"]["head_sha"]
    _external_review._advance_main(lane, env)
    github = FakeGitHub(lane)
    github.committed[lane.gateway.pr["head"]["sha"]] = _ago(10)
    _pull_pushed(lane, github, 1811, 1)
    offline = copy.copy(lane)  # sweep 用只读历史，GitHub 替身仍保留独立网关。
    offline.gateway = None
    sweep, host, _ = make(offline, github=github, run=False, max_running=1)
    reads = []

    def read(head):
        reads.append(head)
        assert head == old_head
        raise SourceUnreadable("github (old head statuses)", TimeoutError())

    monkeypatch.setattr(offline, "reuse_readback", read)
    actions = sweep.tick()
    [diagnostic] = [row for row in actions if row["action"] == "reuse-priority-unavailable"]
    assert diagnostic["pr"] == 1810 and "old head statuses" in diagnostic["reason"]
    assert acts(actions, 1810) == ["reuse-priority-unavailable", "queued"]
    assert launched(actions) == [1811] and [p[0] for p in host.spawned] == [1811]
    assert reads == [old_head] and not github.calls


def test_r48_sweep_cannot_quarantine_torn_reuse_snapshot(lane, env, monkeypatch):
    review = _external_review.module
    folder = _external_review._interrupt_before_reuse_success(lane, env, monkeypatch)
    path = folder / "outcome.json"
    saved = review._read(path)
    target = ReviewTarget(**saved["target"])
    journal = folder / "effects" / "status-success.json"
    read, save = review._read, review._save
    # 本轮有一次新预留，发生在汇总落盘之后；续发会用新的沿用枚举。
    with lane._pr_lock(1810):
        registration = lane._registration(1810)
        abandoned = dataclasses.replace(target, run_id="971c7f74-f96e-4b91-b686-ecfb4cd80153",
                                        attempt=2, registration_seq=3)
        registration.reservations.append(review._reservation(dataclasses.asdict(abandoned)))
        lane._save_registration(1810, registration)
    source = lane.reuse_source(target)
    assert source is not None and source.enumeration != saved["registration_evidence"]
    tried, changed = [], []

    def continue_reuse():
        with review._lock(folder, create=False), lane._pr_lock(1810):
            latest = dict(saved, registration_evidence=source.enumeration)
            save(path, latest)
            save(journal, {"state": "pending", "what": {"target": saved["target"], "state": "success",
                 "context": review.CONTEXT, "reuse_evidence_digest": review._evidence_digest(source.enumeration)}})
            changed.append(True)

    def interleaved_read(p):
        value = read(p)
        if p == path and not tried:
            tried.append(True)
            try:
                continue_reuse()
            except review.EffectPending:
                pass  # sweep 若在锁内读，续发只能等它读完。
        return value

    with monkeypatch.context() as fault:
        fault.setattr(review, "_read", interleaved_read)
        rows, _ = lane.registration_status(1810, persist_reconcile=True)
    assert tried and not (folder / "outcome-reconcile.json").exists()
    assert not next(row for row in rows if row["target"]["run_id"] == target.run_id).get("needs_reconcile")
    if not changed:
        continue_reuse()
    assert review._read(path)["registration_evidence"] == source.enumeration
    with review._lock(folder, create=False):
        sweep, host, _ = make(lane, run=False)
        action, _ = sweep.decide(lane.gateway.pr, set(), 0)
        assert action not in ("needs-reconcile", "resume-publish", "launch") and not host.spawned
    assert not (folder / "outcome-reconcile.json").exists()


@pytest.mark.parametrize("error_code", [5, 11, 24], ids=["EIO", "EAGAIN", "EMFILE"])
def test_r48_sweep_retries_transient_outcome_read_without_quarantine(lane, monkeypatch, error_code):
    review = _external_review.module
    published = lane.review_pr(1810)
    target = ReviewTarget(**published["target"])
    folder = lane.state_root / "runs" / target.key
    path = folder / "outcome.json"
    sweep, host, _ = make(lane, run=False)
    read = review._read
    failed = []

    def once(p):
        if p == path and not failed:
            failed.append(True)
            raise OSError(error_code, "temporary outcome read failure")
        return read(p)

    with monkeypatch.context() as fault:
        fault.setattr(review, "_read", once)
        action, _ = sweep.decide(lane.gateway.pr, set(), 0)
    assert failed and action == "needs-source-sync"
    assert not (folder / "outcome-reconcile.json").exists()
    assert acts(sweep.tick()) == ["done"] and not host.spawned


@pytest.mark.parametrize("record", ["ledger", "waterline", "target"])
@pytest.mark.parametrize("failure", [5, 24, "corrupt"], ids=["EIO", "EMFILE", "corrupt"])
def test_r49_resume_registration_read_does_not_persist_transient_refusal(lane, monkeypatch, record, failure):
    review = _external_review.module
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    path = {"ledger": lane._registration_path(1810), "waterline": lane._waterline_path(1810),
            "target": folder / "target.json"}[record]
    sweep, _, github = make(lane, run=False)
    stub_review_app(lane, monkeypatch)
    read_bytes = review._read_bytes
    exits = []
    injected = False

    def once(p, **kw):
        nonlocal injected
        if p == path and not injected:
            injected = True
            assert isinstance(failure, int)
            raise OSError(failure, "temporary registration read failure")
        return read_bytes(p, **kw)

    def spawn(number, attempt, head, log, resume, base):
        command = module.run_review_command(number, attempt, head, "/k", resume, base=base)
        if failure == "corrupt":
            path.write_bytes(b"{bad")
        with monkeypatch.context() as fault:
            if not exits and failure != "corrupt":
                fault.setattr(review, "_read_bytes", once)
                if record == "target":
                    # 第二次读取才是 PR 登记账按字节复验原件，非最早的本轮绑定读取。
                    original = lane._registration
                    def registration(*args, **kwargs):
                        fault.setattr(review, "_read_bytes", once)
                        return original(*args, **kwargs)
                    fault.setattr(review, "_read_bytes", read_bytes)
                    fault.setattr(lane, "_registration", registration)
            exits.append(module.run_review(command[4:], github))
        return 4000

    sweep.spawn = spawn
    before = path.read_bytes()
    assert acts(sweep.tick()) == ["resume-review"]
    assert not list(sweep.folder.glob("*.resumes")) and not lane.gateway.sent
    if failure == "corrupt":
        assert exits == [review.RECONCILE_EXIT]
        [refusal] = sweep.folder.glob("*.reconcile.json")
        assert module._read(refusal)["run_id"] == target.run_id
        path.write_bytes(before)
        assert acts(sweep.tick()) == ["needs-reconcile"]
    else:
        assert injected and exits == [2]
        assert not list(sweep.folder.glob("*.reconcile.json"))
        assert acts(sweep.tick()) == ["resume-dispatch-backoff"]
        next_tick = sweep.now() + module.timedelta(seconds=module.LAUNCH_BACKOFF_SECONDS)
        sweep.now = lambda: next_tick
        assert acts(sweep.tick()) == ["resume-review"]
        assert exits == [2, 0] and lane.gateway.sent == ["pending", "success"]


@pytest.mark.parametrize("other_unreadable", [False, True])
def test_r49_rate_limit_scan_skips_published_reuse_without_remote_recheck(lane, env, monkeypatch, other_unreadable):
    original = lane.review_pr(1810)
    _external_review._advance_main(lane, env)
    published = lane.review_pr(1810)
    assert published["reused_from"]["run_id"] == original["run_id"]
    # 已关闭 PR 的真实沿用只留在全仓限流统计里；同一轮的开放 PR 没有这段历史。
    github = FakeGitHub(lane)
    _pull_pushed(lane, github, 1811, 1)
    lane.gateway.pr["state"] = "closed"
    offline = copy.copy(lane)
    offline.gateway = None
    sweep, host, _ = make(offline, github=github, run=False)
    calls = []

    def timeout(sha):
        calls.append(sha)
        raise SourceUnreadable("old head statuses", TimeoutError("fixture"))

    if other_unreadable:
        original_status_row = offline._status_row
        def status_row(path, target, **kwargs):
            if target["run_id"] == original["run_id"]:
                raise SourceUnreadable("other historical source", TimeoutError("fixture"))
            return original_status_row(path, target, **kwargs)
        monkeypatch.setattr(offline, "_status_row", status_row)

    monkeypatch.setattr(offline, "reuse_readback", timeout)
    monkeypatch.setattr(github, "open_pulls", lambda: module.OpenPullInventory(github.extra_pulls, {}))
    assert launched(sweep.tick()) == [1811]
    assert [p[0] for p in host.spawned] == [1811]
    assert not calls


@pytest.mark.parametrize("interleaving", ["reservation", "lock-busy", "corrupt"])
def test_r50_resume_checks_registration_conflict_under_pr_lock(lane, monkeypatch, interleaving):
    from contextlib import ExitStack, contextmanager

    review = _external_review.module
    target = lane.target(1810, 1)
    ledger = lane._registration_path(1810)
    waterline = lane._waterline_path(1810)
    registration = lane._registration(1810)
    abandoned = dataclasses.replace(target, run_id="971c7f74-f96e-4b91-b686-ecfb4cd80153",
                                    attempt=2, registration_seq=2)
    registration.reservations.append(review._reservation(dataclasses.asdict(abandoned)))
    writer = review.ExternalReview(None, state_root=lane.state_root)
    sweep, _, github = make(lane, run=False)
    stub_review_app(lane, monkeypatch)
    read_optional = review._read_optional
    pr_lock = lane._pr_lock
    injected = False
    reader_locked = False
    corrupt_reads = []

    @contextmanager
    def track_lock(*args, **kwargs):
        nonlocal reader_locked
        with pr_lock(*args, **kwargs):
            reader_locked = True
            try:
                yield
            finally:
                reader_locked = False

    exits = []

    def spawn(number, attempt, head, log, resume, base):
        with monkeypatch.context() as fault, ExitStack() as writer_lock:
            def interleave(path):
                nonlocal injected
                if path == waterline and interleaving == "corrupt" and injected:
                    corrupt_reads.append(reader_locked)
                value = read_optional(path)
                if path == ledger and not injected:
                    injected = True
                    assert not reader_locked
                    with writer._pr_lock(number):
                        if interleaving == "corrupt":
                            bad = read_optional(waterline)
                            bad["max_reserved_seq"] += 1
                            review._save(waterline, bad)
                        else:
                            # 完成预留并清掉重放标记，模拟新 run 提交前进程中断。
                            writer._save_registration(number, registration, reserve=True)
                            assert "reservation_redo" not in read_optional(waterline)
                    if interleaving == "lock-busy":
                        writer_lock.enter_context(writer._pr_lock(number))
                return value

            fault.setattr(review, "_read_optional", interleave)
            fault.setattr(lane, "_pr_lock", track_lock)
            command = module.run_review_command(number, attempt, head, "/k", resume, base=base)
            exits.append(module.run_review(command[4:], github))
        return 4000

    sweep.spawn = spawn
    assert acts(sweep.tick()) == ["resume-review"] and injected
    refusal = list(sweep.folder.glob("*.reconcile.json"))
    if interleaving == "corrupt":
        assert exits == [review.RECONCILE_EXIT] and len(refusal) == 1
        assert corrupt_reads == [False, True]
        assert module._read(refusal[0])["run_id"] == target.run_id
        assert not lane.gateway.sent
    else:
        assert not refusal
        if interleaving == "lock-busy":
            assert exits == [2] and not lane.gateway.sent
            assert not module._resume_marker(sweep.folder, target.run_id).exists()
            retry_at = sweep.now() + module.timedelta(seconds=module.LAUNCH_BACKOFF_SECONDS)
            sweep.now = lambda: retry_at
            assert acts(sweep.tick()) == ["resume-review"] and exits == [2, 0]
        else:
            assert exits == [0]
        assert lane.gateway.sent == ["pending", "success"]
        assert lane.status(1810)[0]["target"]["run_id"] == target.run_id


@pytest.mark.parametrize("failure", [5, 24, "mismatch"], ids=["EIO", "EMFILE", "mismatch"])
def test_r50_success_postcheck_retries_after_claim_without_second_status(lane, monkeypatch, failure):
    review = _external_review.module
    with monkeypatch.context() as fault:
        fault.setitem(lane.gateway.repository, "allow_auto_merge", True)
        with pytest.raises(review.EffectPending, match="保留 PASS 待补发"):
            lane.review_pr(1810)
    [before] = lane.status(1810)
    target = ReviewTarget(**before["target"])
    folder = lane.state_root / "runs" / target.key
    journal = review.Journal(folder / "effects")
    read = review._read
    postchecks = []
    exits = []
    sweep, _, github = make(lane, run=False)
    stub_review_app(lane, monkeypatch)

    def pending_receipt(path):
        data = read(path)
        if path == journal.path("status-pending") and lane.gateway.sent == ["pending", "success"]:
            assert journal.load("status-success")["state"] == "done"
            postchecks.append(path)
            if len(postchecks) == 1:
                if failure == "mismatch":
                    review._save(path, {**data, "state": "pending"})
                    return read(path)
                raise OSError(failure, "one postwrite read failure")
        return data

    def spawn(number, attempt, head, log, resume, base):
        assert resume.publish_only
        command = module.run_review_command(number, attempt, head, "/k", resume, base=base)
        exits.append(module.run_review(command[4:], github))
        return 4000

    sweep.spawn = spawn
    monkeypatch.setattr(review, "_read", pending_receipt)
    assert acts(sweep.tick()) == ["resume-publish"]
    assert len(postchecks) == 1 and module._resume_marker(sweep.folder, target.run_id).exists()
    done = journal.load("status-success")
    success_id = lane.gateway.rows[0]["id"]
    assert done["state"] == "done" and done["result"]["id"] == success_id
    assert read(folder / "status-success-response.json")["status_id"] == success_id
    assert "publication" not in read(folder / "outcome.json")
    if failure == "mismatch":
        assert exits == [review.RECONCILE_EXIT]
        mark = read(folder / "pending-publication-reconcile.json")
        assert mark["postcheck_error"] and mark["status_id"] == success_id
        assert acts(sweep.tick()) == ["needs-reconcile"]
    else:
        assert exits == [2] and not lane.publication_needs_reconcile(before["target"])
        assert acts(sweep.tick()) == ["resume-dispatch-backoff"]
        retry_at = sweep.now() + module.timedelta(seconds=module.LAUNCH_BACKOFF_SECONDS)
        sweep.now = lambda: retry_at
        assert acts(sweep.tick()) == ["resume-publish"]
        assert exits == [2, 0] and len(postchecks) == 2
        assert journal.load("status-success") == done
        assert read(folder / "outcome.json")["publication"] == done["result"]
        assert acts(sweep.tick()) == ["done"]
    assert lane.gateway.sent == ["pending", "success"]


def test_r50_published_reuse_old_status_timeout_blocks_only_its_pr(lane, env, monkeypatch):
    original = lane.review_pr(1810)
    old_head = original["target"]["head_sha"]
    _external_review._advance_main(lane, env)
    published = lane.review_pr(1810)
    assert published["reused_from"]["run_id"] == original["run_id"]
    github = FakeGitHub(lane)
    new_head = published["target"]["head_sha"]
    other_head = _pull_pushed(lane, github, 1811, 2)
    github.committed[new_head] = _ago(1)  # A 先查，B 尚未检查挂载。
    offline = copy.copy(lane)
    offline.gateway = None
    sweep, host, _ = make(offline, github=github, run=False, max_running=1)
    reads = []
    checked = []
    pr = github.pr

    def timeout(sha):
        reads.append(sha)
        assert sha == old_head
        raise SourceUnreadable("old head statuses", TimeoutError("fixture"))

    def read_pr(number):
        checked.append(number)
        return pr(number)

    monkeypatch.setattr(offline, "reuse_readback", timeout)
    monkeypatch.setattr(github, "pr", read_pr)
    actions = sweep.tick()
    held = [a for a in actions if a["action"] == "needs-source-sync"]
    assert len(held) == 1 and held[0]["pr"] == 1810 and held[0]["run_id"] == published["run_id"]
    assert launched(actions) == [1811] and host.spawned == [(1811, 1, other_head)]
    assert 1810 in checked and 1811 in checked and reads and not github.calls
    assert not list((lane.state_root / "runs").glob("*/outcome-reconcile.json"))
    assert next(row["outcome"] for row in lane.status(1810)
                if row["target"]["run_id"] == published["run_id"]) == published


@pytest.mark.parametrize("mounted", [False, True], ids=["zero-visible-mounts", "withdraw-visible-mount"])
def test_r51_empty_middle_page_blocks_sweep_and_retains_observed_mounts(lane, monkeypatch, mounted):
    sweep, host, github = make(lane, run=False)
    _more_pulls(lane, github, [1811, 1812])
    other, last = github.extra_pulls
    other["auto_merge"] = {} if mounted else None
    replies = {
        1: _http_page(_full_open_page(lane.gateway.pr, other), next_page=2),
        2: _http_page([], next_page=3),
        3: _http_page([last]),
    }  # 两遍若均收到这个空洞，也不算稳定。
    cli = module.GhCli(REPOSITORY)
    pages = []

    def gh(*args):
        page = int(args[-1].rsplit("=", 1)[1])
        pages.append(page)
        return replies[page]

    monkeypatch.setattr(cli, "_gh", gh)
    monkeypatch.setattr(github, "open_pulls", cli.open_pulls)
    with pytest.raises(SourceUnreadable, match="空页"):
        sweep.tick()
    assert pages == [1, 2] and not host.spawned and not lane.gateway.sent
    assert github.calls == ([("disable", 1811)] if mounted else [])


@pytest.mark.parametrize("window", ["missing", "expired", "invalid", "sealed", "sealed-pending"])
def test_r51_old_base_stale_empty_history_requires_covering_seal(lane, monkeypatch, window):
    review = module.external_review
    sweep, host, github = make(lane, run=False)
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    review._save(folder / "outcome.json", {"run_id": target.run_id, "verdict": "STALE",
                                          "target": dataclasses.asdict(target)})
    if window != "sealed":
        publisher = review.StatusPublisher(lane.gateway, target, folder, lane.state_root / "status-locks")
        publisher.publish("pending")
        (folder / "effects" / "status-pending.json").unlink()
    if window == "sealed-pending":
        _external_review._seal_stale_history(lane, folder)
    lane.gateway.rows.clear()  # 现在稳定零读回；不能倒证从未发布。
    if window in ("sealed", "expired", "invalid"):
        _external_review._seal_stale_history(lane, folder, window=window)
    lane.gateway.pr["base"]["sha"] = _next_base_same_head(lane)
    reads = []

    def history(head):
        reads.append(head)
        return lane.gateway.statuses(head)

    monkeypatch.setattr(github, "status_history", history)
    writes = lane.gateway.sent[:]
    [action] = sweep.tick()
    assert target.head_sha in reads and lane.gateway.sent == writes
    if window == "sealed":
        assert action["action"] == "launch" and host.spawned == [(1810, 1, target.head_sha)]
    else:
        assert action["action"] == "needs-reconcile" and action["run_id"] == target.run_id
        assert not host.spawned


@pytest.mark.parametrize("damage", ["unknown", "missing", "null", "non-scalar"])
def test_r51_direct_resume_invalid_final_journal_never_sends(lane, monkeypatch, damage):
    review = module.external_review
    _leave_unsent_pass(lane, monkeypatch)
    registered = lane.status(1810)[0]["target"]
    target = ReviewTarget(**registered)
    folder = lane.state_root / "runs" / target.key
    path = folder / "effects" / "status-success.json"
    record = {"what": {"target": registered, "context": review.CONTEXT, "state": "success",
                       "publisher": review._publisher(lane.gateway)}, "pid": 123, "sent_at": 1}
    if damage != "missing":
        record["state"] = {"unknown": "unknown", "null": None, "non-scalar": ["pending"]}[damage]
    review._save(path, record)
    saved = (folder / "outcome.json").read_bytes()
    claimed = []
    with pytest.raises(review.NeedsReconcile):
        lane.review_pr(1810, expected_head_sha=target.head_sha, expected_base_sha=target.base_sha,
                       expected_run_id=target.run_id, publish_only=True, claim_resume=lambda: claimed.append(True))
    assert lane.gateway.sent == ["pending"] and not claimed
    assert review._read(path) == record and (folder / "outcome.json").read_bytes() == saved
    assert lane.publication_needs_reconcile(registered)


def test_r51_new_sweep_child_does_not_resume_registration_race(lane, monkeypatch, capsys):
    review = module.external_review
    sweep, _, github = make(lane, run=False)
    winner = []
    exits = []
    calls = []

    def interleave():
        if not winner:
            # sweep 已决定新派发；子进程进入登记前，另一写者先完成登记后退出。
            winner.append(lane.target(1810, 1))

    def spawn(number, attempt, head, log, resume, base):
        calls.append(resume)
        cmd = module.run_review_command(number, attempt, head, "/k", resume, base=base)
        exits.append(module.run_review(cmd[4:], github))
        return 4000

    stub_review_app(lane, monkeypatch, interleave)
    sweep.spawn = spawn
    assert acts(sweep.tick()) == ["launch"] and calls == [None]
    original, = winner
    marker = module._resume_marker(sweep.folder, original.run_id)
    assert not lane.gateway.sent and not marker.exists()
    assert not (lane.state_root / "runs/launches").exists()
    assert exits == [review.REGISTRATION_CONFLICT_EXIT]
    assert json.loads(capsys.readouterr().out)["action"] == "registration-conflict"
    assert acts(sweep.tick()) == ["resume-review"]
    assert calls[1].run_id == original.run_id and marker.read_text().strip() == original.run_id
    assert exits == [review.REGISTRATION_CONFLICT_EXIT, 0] and lane.gateway.sent == ["pending", "success"]
    assert lane.status(1810)[0]["outcome"]["run_id"] == original.run_id
    assert acts(sweep.tick()) == ["done"] and len(calls) == 2


@pytest.mark.parametrize("mounted", [False, True], ids=["zero-visible-mounts", "withdraw-visible-mount"])
def test_r52_linked_empty_last_page_blocks_sweep_and_retains_observed_mounts(lane, monkeypatch, mounted):
    sweep, host, github = make(lane, run=False)
    _more_pulls(lane, github, [1811])
    [other] = github.extra_pulls
    other["auto_merge"] = {} if mounted else None
    replies = {
        1: _http_page(_full_open_page(lane.gateway.pr, other), next_page=2),
        2: _http_page([]),
    }
    cli = module.GhCli(REPOSITORY)
    pages = []

    def gh(*args):
        page = int(args[-1].rsplit("=", 1)[1])
        pages.append(page)
        return replies[page]

    monkeypatch.setattr(cli, "_gh", gh)
    monkeypatch.setattr(github, "open_pulls", cli.open_pulls)
    with pytest.raises(SourceUnreadable, match="空页"):
        sweep.tick()
    assert pages == [1, 2] and not host.spawned and not lane.gateway.sent
    assert github.calls == ([("disable", 1811)] if mounted else [])


def test_r53_base_moves_before_app_freeze_cannot_bypass_old_stale_pending(lane, monkeypatch):
    sweep, _, github = make(lane, run=False)
    old = lane.target(1810, 1)
    folder = lane.state_root / "runs" / old.key
    review = module.external_review
    review.StatusPublisher(lane.gateway, old, folder, lane.state_root / "status-locks").publish("pending")
    review._save(folder / "outcome.json", {"run_id": old.run_id, "verdict": "STALE", "target": dataclasses.asdict(old)})
    new_base = _next_base_same_head(lane)
    # 子进程的 inventory / PR 复核均读旧 base；App 认证刚结束、首次读 PR 前才推进 main。
    stub_review_app(lane, monkeypatch, lambda: lane.gateway.pr["base"].update(sha=new_base))
    exits = []

    def spawn(number, attempt, head, log, resume, *base):
        assert (head, attempt, resume) == (old.head_sha, 2, None)
        command = module.run_review_command(number, attempt, head, "/k", resume, **({"base": base[0]} if base else {}))
        exits.append(module.run_review(command[4:], github))
        return 4000

    sweep.spawn = spawn
    before = lane.status(1810)
    registration = lane._registration_path(1810).read_bytes()
    pending = folder / "effects" / "status-pending.json"
    original = pending.read_bytes()
    assert acts(sweep.tick()) == ["launch"]
    assert exits == [2], f"App 应拒绝新 base，实际 {exits}；登记：{lane.status(1810)}；写入：{lane.gateway.sent}"
    assert lane.status(1810) == before and lane._registration_path(1810).read_bytes() == registration
    assert lane.gateway.sent == ["pending"] and pending.read_bytes() == original
    assert not (lane.state_root / "runs" / "launches").exists()
    assert acts(sweep.tick()) == ["needs-reconcile"]


@pytest.mark.parametrize("point", ["after-registration", "before-pending", "after-pending", "pending-log-lost"])
def test_r55_base_drift_requires_protocol_zero_send_proof(lane, monkeypatch, point):
    ext = module.external_review
    new_base = _next_base_same_head(lane)
    old_base, head = (lane.gateway.pr[side]["sha"] for side in ("base", "head"))
    register, publish, send = lane.target, ext.StatusPublisher.publish, lane.gateway.set_status

    def register_then_move(*args, **kwargs):
        target = register(*args, **kwargs)
        lane.gateway.pr["base"]["sha"] = new_base
        return target

    def move_then_publish(publisher, state, *args):
        if state == "pending":
            lane.gateway.pr["base"]["sha"] = new_base
        return publish(publisher, state, *args)

    def send_then_move(*args):
        result = send(*args)
        lane.gateway.pr["base"]["sha"] = new_base
        return result

    with monkeypatch.context() as moved:
        if point == "after-registration":
            moved.setattr(lane, "target", register_then_move)
        elif point == "before-pending":
            moved.setattr(ext.StatusPublisher, "publish", move_then_publish)
        else:
            moved.setattr(lane.gateway, "set_status", send_then_move)
        stale = lane.review_pr(1810, expected_head_sha=head, expected_base_sha=old_base, create_only=True)
    assert stale["verdict"] == "STALE" and stale["target"]["base_sha"] == old_base
    sweep, host, github = make(lane)
    if point in ("after-pending", "pending-log-lost"):
        # 即便实时历史为空、本地日志丢失，发过 pending 的轮也不能跳过对账。
        assert lane.gateway.sent == ["pending"]
        if point == "pending-log-lost":
            folder = lane.state_root / "runs" / ReviewTarget(**stale["target"]).key
            (folder / "effects/status-pending.json").unlink()
            (folder / "effects").rmdir()
        monkeypatch.setattr(github, "status_history", lambda sha: [])
        assert acts(sweep.tick()) == ["needs-reconcile"] and not host.spawned
    else:
        assert lane.gateway.sent == []
        assert acts(sweep.tick()) == ["launch"] and host.spawned == [(1810, 1, head)]
        by_base = {row["target"]["base_sha"]: row["outcome"] for row in lane.status(1810)}
        assert {base: out["verdict"] for base, out in by_base.items()} == {old_base: "STALE", new_base: "PASS"}
        assert not by_base[new_base].get("reused_from")
        assert lane.gateway.sent == ["pending", "success"]
        assert acts(sweep.tick()) == ["done"]


@pytest.mark.parametrize("identity", ["creator-only", "matching", "app_id", "app", "both-conflict"])
def test_r55_sweep_requires_consistent_remote_app(lane, identity):
    gateway = lane.gateway
    official, slug = module.REVIEW_PUBLISHER
    gateway.client.identity.app_id, gateway.bot = official, f"{slug}[bot]"
    result = lane.review_pr(1810)
    row = next(row for row in gateway.rows if row["id"] == result["publication"]["id"])
    if identity in ("matching", "app_id", "both-conflict"):
        row["app_id"] = official + (identity == "app_id")
    if identity in ("matching", "app", "both-conflict"):
        row["app"] = {"id": official + (identity != "matching")}
    sweep, host, _ = make(lane, run=False)
    assert acts(sweep.tick()) == ["done" if identity in ("creator-only", "matching") else "needs-reconcile"]
    assert gateway.sent == ["pending", "success"] and not host.spawned


@pytest.mark.parametrize("damage", ["intent", "response", "both", "none"])
def test_r55_published_direct_result_binds_intent_response_and_configured_app(lane, damage):
    ext = module.external_review
    gateway = lane.gateway
    official, slug = module.REVIEW_PUBLISHER
    gateway.client.identity.app_id, gateway.bot = official, f"{slug}[bot]"
    result = lane.review_pr(1810)
    target = ReviewTarget(**result["target"])
    folder = lane.state_root / "runs" / target.key
    intent, response = (folder / name for name in ("effects/status-success.json", "status-success-response.json"))
    if damage in ("intent", "both"):
        record = module._read(intent)
        record["what"]["publisher"]["app_id"] += 1
        module._save(intent, record)
    if damage in ("response", "both"):
        record = module._read(response)
        record["publisher"]["app_id"] += 1
        module._save(response, record)
    originals = {p: p.read_bytes() for p in (intent, response, folder / "outcome.json")}
    # 生产 sweep 的 lane 没有可写 App 客户端；正式 App 身份来自调度配置。
    sweep, host, _ = make(lane, run=False)
    sweep.lane = ext.ExternalReview(None, state_root=lane.state_root, source=lane.source)
    sweep.lane._dispatched_unfinished = lane._dispatched_unfinished
    assert acts(sweep.tick()) == ["done" if damage == "none" else "needs-reconcile"]
    assert originals == {p: p.read_bytes() for p in originals}
    assert gateway.sent == ["pending", "success"] and not host.spawned
    if damage != "none":
        assert lane.status(1810)[0]["needs_reconcile"]
        with pytest.raises(ext.NeedsReconcile):
            lane.review_pr(1810, expected_head_sha=target.head_sha, expected_base_sha=target.base_sha,
                           expected_run_id=target.run_id, publish_only=True)
        assert originals == {p: p.read_bytes() for p in originals}
        assert gateway.sent == ["pending", "success"]


@pytest.mark.parametrize("damage", ["none", "missing", "superseded", "no-state", "list", "numeric-state", "unknown-state", "bad-history"])
def test_r56_bound_pending_requires_intact_send_intent(lane, damage):
    ext = module.external_review

    def interrupt():
        raise KeyboardInterrupt("remote pending accepted")

    lane.gateway.after_write = interrupt
    with pytest.raises(KeyboardInterrupt, match="remote pending"):
        lane.review_pr(1810)
    lane.gateway.after_write = None
    [row] = lane.status(1810)
    target = ReviewTarget(**row["target"])
    folder = lane.state_root / "runs" / target.key
    path = folder / "effects/status-pending.json"
    record = ext._read(path)
    if damage in ("missing", "superseded"):
        path.unlink()
        if damage == "superseded":
            latest = lane.gateway.rows[0]
            lane.gateway.rows.insert(0, {**latest, "id": latest["id"] + 1, "description": "另一轮"})
    elif damage == "list":
        ext._save(path, [])
    elif damage == "no-state":
        del record["state"]
        ext._save(path, record)
    elif damage in ("numeric-state", "unknown-state", "bad-history"):
        record.update({"numeric-state": {"state": 123}, "unknown-state": {"state": "unknown"},
                       "bad-history": {"history": {}}}[damage])
        ext._save(path, record)
    original = path.read_bytes() if path.exists() else None
    claimed = []
    binding = dict(expected_head_sha=target.head_sha, expected_base_sha=target.base_sha,
                   expected_run_id=target.run_id, claim_resume=lambda: claimed.append(True))
    if damage == "none":
        assert lane.review_pr(1810, **binding)["publication"]["state"] == "success"
        assert claimed == [True] and lane.gateway.sent == ["pending", "success"]
        return
    with pytest.raises(ext.PublicationNeedsReconcile, match="status-pending"):
        lane.review_pr(1810, **binding)
    marker = ext._read(folder / "pending-publication-reconcile.json")
    assert (marker["run_id"], marker["effect"]) == (target.run_id, "status-pending")
    assert (path.read_bytes() if path.exists() else None) == original
    assert not claimed and lane.gateway.sent == ["pending"] and _external_review._launches(lane) == 0
    assert not (folder / "outcome.json").exists()
    sweep, host, _ = make(lane, run=False)
    assert acts(sweep.tick()) == ["needs-reconcile"] and not host.spawned


@pytest.mark.parametrize("damage", ["none", "context", "state-success", "state-failure", "missing-context", "numeric-state"])
def test_r56_stale_not_applied_binds_the_pending_effect(lane, damage):
    ext = module.external_review
    old = lane.target(1810, 1)
    folder = lane.state_root / "runs" / old.key
    publisher = ext.StatusPublisher(lane.gateway, old, folder, lane.state_root / "status-locks")
    lane.gateway.fault = True
    with pytest.raises(ext.EffectPending):
        publisher.publish("pending")
    lane.gateway.fault = False
    lane.reconcile(old.run_id, "fixture: no pending was applied")
    intent = folder / "effects/status-pending.json"
    record = ext._read(intent)
    if damage == "missing-context":
        del record["what"]["context"]
    elif damage != "none":
        key, value = {"context": ("context", "other/check"), "state-success": ("state", "success"),
                      "state-failure": ("state", "failure"), "numeric-state": ("state", 123)}[damage]
        record["what"][key] = value
    record["history"][-1]["what"] = dict(record["what"])
    ext._save(intent, record)
    ext._save(folder / "outcome.json", {"run_id": old.run_id, "verdict": "STALE", "target": dataclasses.asdict(old)})
    lane.gateway.pr["base"]["sha"] = _next_base_same_head(lane)
    sweep, host, _ = make(lane)
    if damage == "none":
        assert acts(sweep.tick()) == ["launch"] and len(host.spawned) == 1
        assert lane.gateway.sent == ["pending", "pending", "success"]
    else:
        assert acts(sweep.tick()) == ["needs-reconcile"] and not host.spawned
        assert lane.gateway.sent == ["pending"] and _external_review._launches(lane) == 0


@pytest.mark.parametrize("damage", ["none", "missing-marker", "bad-marker", "wrong-binding", "local-intent", "terminal-intent",
                                    "remote-pending", "remote-terminal", "locked"])
def test_r56_sweep_seals_interrupted_before_pending(lane, monkeypatch, damage):
    ext = module.external_review

    def interrupt(_publisher):
        raise KeyboardInterrupt("registered but no outcome")

    with monkeypatch.context() as crash:
        crash.setattr(ext.StatusPublisher, "check_current", interrupt)
        with pytest.raises(KeyboardInterrupt, match="registered but no outcome"):
            lane.review_pr(1810)
    [row] = lane.status(1810)
    old = ReviewTarget(**row["target"])
    folder = lane.state_root / "runs" / old.key
    marker = folder / "before-first-pending.json"
    assert marker.exists() and not (folder / "outcome.json").exists() and not lane.gateway.sent
    if damage == "missing-marker":
        marker.unlink()
    elif damage == "bad-marker":
        marker.write_text("[")
    elif damage == "wrong-binding":
        proof = ext._read(marker)
        proof["target"]["base_sha"] = "f" * 40
        ext._save(marker, proof)
    elif damage in ("local-intent", "terminal-intent"):
        state = "pending" if damage == "local-intent" else "success"
        ext._save(folder / f"effects/status-{state}.json", {"state": "pending"})
    elif damage in ("remote-pending", "remote-terminal"):
        state = "pending" if damage == "remote-pending" else "success"
        lane.gateway.set_status(old.head_sha, ext.CONTEXT, state, ext._status_description(old, state))
    new_base = _next_base_same_head(lane)
    lane.gateway.pr["base"]["sha"] = new_base
    sweep, host, _ = make(lane)
    sent = lane.gateway.sent[:]
    with ext._lock(folder, create=False) if damage == "locked" else nullcontext():
        result = acts(sweep.tick())
    if damage == "none":
        assert result == ["launch"] and host.spawned == [(1810, 1, old.head_sha)]
        rows = {r["target"]["base_sha"]: r["outcome"] for r in lane.status(1810)}
        assert rows[old.base_sha]["verdict"] == "STALE" and rows[old.base_sha]["base_moved_before_pending"] == new_base
        assert rows[new_base]["publication"]["state"] == "success" and "reused_from" not in rows[new_base]
        assert lane.gateway.sent == ["pending", "success"] and acts(sweep.tick()) == ["done"]
    else:
        assert result == ["needs-reconcile"] and not host.spawned
        assert lane.gateway.sent == sent and not (folder / "outcome.json").exists()


@pytest.mark.parametrize("cut", ["normal", "explicit", "explicit-local-effect", "explicit-proof-present"])
def test_r57_registration_commit_precedes_no_visible_zero_send_gap(lane, monkeypatch, cut):
    ext = module.external_review
    save = lane._save_registration

    def interrupt(number, registration, *, reserve=False, seal_redo=False):
        if reserve:
            return save(number, registration, reserve=reserve)
        if cut == "normal":
            save(number, registration, seal_redo=seal_redo)
        raise KeyboardInterrupt("registration commit boundary")

    with monkeypatch.context() as crash:
        crash.setattr(lane, "_save_registration", interrupt)
        with pytest.raises(KeyboardInterrupt, match="registration commit boundary"):
            lane.target(1810, 1)
    [path] = (lane.state_root / "runs").glob("*/target.json")
    registered = ext._read(path)
    marker = path.with_name("before-first-pending.json")
    if cut != "normal":
        with pytest.raises(ext.NeedsReconcile):
            lane.registration_status(1810)
        # 也覆盖升级前仅持久化 target、未有零发送标记的原件。
        if cut != "explicit-proof-present":
            marker.unlink(missing_ok=True)
        if cut == "explicit-local-effect":
            ext._save(path.parent / "effects/status-pending.json", {"state": "pending"})
            with pytest.raises(ext.NeedsReconcile):
                lane.reconcile(registered["run_id"], "本地已有发送意图")
            assert not marker.exists() and not lane.gateway.sent
            sweep, host, _ = make(lane, run=False)
            assert acts(sweep.tick()) == ["needs-reconcile"] and not host.spawned
            return
        assert lane.reconcile(registered["run_id"], "核实未派发、未发送")["action"] == "registration-committed"
    assert lane.registration_status(1810)[1] == {registered["run_id"]: 1}
    new_base = _next_base_same_head(lane)
    lane.gateway.pr["base"]["sha"] = new_base
    sweep, host, _ = make(lane)
    assert acts(sweep.tick()) == ["launch"]
    assert host.spawned == [(1810, 1, registered["head_sha"])]
    assert ext._read(path.with_name("outcome.json"))["verdict"] == "STALE"
    assert lane.gateway.sent == ["pending", "success"]
    assert acts(sweep.tick()) == ["done"]


@pytest.mark.parametrize("damage", ["none", "missing", "ticket", "timestamp", "wrong-head", "wrong-run", "mixed", "bool"])
def test_r57_zero_send_recovery_binds_exact_executor_owner(lane, monkeypatch, tmp_path, damage):
    from pilot1742.delivery import Journal
    from pilot1742.executor import TicketExecutor

    ext = module.external_review
    gateway = lane.gateway
    head = gateway.pr["head"]["sha"]
    executor = SimpleNamespace(status_locks=lane.state_root / "status-locks", gateway=gateway,
                               unit=SimpleNamespace(run_id="t4242-1", ticket=4242),
                               crash=lambda _point: None, _own_success=lambda *args:
                               TicketExecutor._own_success(executor, *args))
    monkeypatch.setattr(gateway, "create_status", lambda sha, context, description:
                        gateway.set_status(sha, context, "success", description), raising=False)
    TicketExecutor._publish_status(executor, Journal(tmp_path / "executor-effects"), head, "executor delivered")
    with ext.head_status(executor.status_locks, ext.REPOSITORY_ID, head) as ownership:
        path = ownership.path
        owner = ownership.owner()
    assert owner is not None
    assert set(owner["target"]) == {"ticket", "head_sha", "registered_at_ns"}
    old = lane.target(1810, 1, require_non_draft=True)
    if damage == "missing":
        del owner["target"]["registered_at_ns"]
    elif damage == "ticket":
        owner["target"]["ticket"] += 1
    elif damage == "timestamp":
        owner["target"]["registered_at_ns"] += 1
    elif damage == "wrong-head":
        owner["target"]["head_sha"] = "e" * 40
    elif damage == "wrong-run":
        owner["run_id"] = "t4242-2"
    elif damage == "mixed":
        owner["target"]["repository_id"] = ext.REPOSITORY_ID
    elif damage == "bool":
        owner["target"]["ticket"] = True
    ext._save(path, owner)
    lane.gateway.pr["base"]["sha"] = _next_base_same_head(lane)
    sweep, host, _ = make(lane)
    outcome = lane.state_root / "runs" / old.key / "outcome.json"
    if damage == "none":
        assert acts(sweep.tick()) == ["launch"]
        assert host.spawned == [(1810, 1, head)]
        assert ext._read(outcome)["verdict"] == "STALE"
        assert gateway.sent == ["success", "pending", "success"]
    else:
        assert acts(sweep.tick()) == ["needs-reconcile"]
        assert not host.spawned and gateway.sent == ["success"] and not outcome.exists()


@pytest.mark.parametrize("stale", [False, True])
def test_r57_sweep_quarantines_bad_pending_reconciliation_before_dispatch(lane, stale):
    ext = module.external_review
    old = lane.target(1810, 1)
    folder = lane.state_root / "runs" / old.key
    publisher = ext.StatusPublisher(lane.gateway, old, folder, lane.state_root / "status-locks")
    lane.gateway.fault = True
    with pytest.raises(ext.EffectPending):
        publisher.publish("pending")
    lane.gateway.fault = False
    lane.reconcile(old.run_id, "fixture: no pending was applied")
    path = folder / "effects/status-pending.json"
    record = ext._read(path)
    del record["history"][-1]["pid"]
    ext._save(path, record)
    raw = path.read_bytes()
    if stale:
        ext._save(folder / "outcome.json", {"run_id": old.run_id, "verdict": "STALE", "target": dataclasses.asdict(old)})
        lane.gateway.pr["base"]["sha"] = _next_base_same_head(lane)
    sweep, host, _ = make(lane, run=False)
    assert acts(sweep.tick()) == ["needs-reconcile"]
    assert not host.spawned and lane.gateway.sent == ["pending"]
    assert ext._read(folder / "outcome-reconcile.json")["run_id"] == old.run_id
    assert path.read_bytes() == raw and _external_review._launches(lane) == 0


@pytest.mark.parametrize("case", ["sync", "not-configured", "unreadable", "corrupt-object",
                                  "still-missing", "moved", "fetch-failed"])
def test_r58_sweep_revalidates_unpublished_outcome_after_exact_object_sync(lane, monkeypatch, case):
    ext = _external_review.module
    publish = ext.StatusPublisher.publish

    def interrupt(self, state, *args):
        if state == "success":
            raise KeyboardInterrupt
        return publish(self, state, *args)

    with monkeypatch.context() as cut:
        cut.setattr(ext.StatusPublisher, "publish", interrupt)
        with pytest.raises(KeyboardInterrupt):
            lane.review_pr(1810)
    number = lane.gateway.pr["number"]
    head, base = (lane.gateway.pr[key]["sha"] for key in ("head", "base"))
    target = ReviewTarget(**lane.status(number)[0]["target"])
    folder = lane.state_root / "runs" / target.key
    prefix = lane.source / ".git" / "objects" / head[:2]
    obj = prefix / head[2:]
    assert obj.is_file()
    backup = lane.state_root / "missing-head.fixture"
    obj.rename(backup)  # 移走单一提交对象；不模拟 Git 错误，也不覆盖其他对象。
    if case == "corrupt-object":
        obj.write_bytes(b"not a Git object")
    if case == "unreadable":
        outcome = folder / "outcome.json"
        real = ext._read_optional

        def read(path):
            if path == outcome:
                raise OSError(5, "receipt unavailable")
            return real(path)

        monkeypatch.setattr(ext, "_read_optional", read)
    calls = []

    def sync(pr, b, h):
        calls.append((pr, b, h))
        if case == "fetch-failed":
            raise RuntimeError("fixture fetch rejected")
        if case != "still-missing":
            backup.rename(obj)
        if case == "moved":
            github.states[number] = {"head": "f" * 40}

    sweep, host, github = make(lane, sync=None if case == "not-configured" else sync)
    pr = lane.gateway.pr
    try:
        action, _ = sweep.decide(pr, set(), 0)
        if case == "sync":
            assert action == "resume-publish"
            assert calls == [(number, base, head)] and len(host.spawned) == 1
            assert ext._read(folder / "outcome.json")["publication"]["state"] == "success"
        else:
            assert action == {"moved": "head-moved", "fetch-failed": "source-unreadable"}.get(case, "needs-source-sync")
            assert calls == ([(number, base, head)] if case in ("still-missing", "moved", "fetch-failed") else [])
            assert not host.spawned and lane.gateway.sent == ["pending"]
    finally:
        if backup.exists():
            backup.rename(obj)


@pytest.mark.parametrize("variant", ["complete", "in-flight", "new-missing-publisher", "remote-mismatch"])
def test_r59_legacy_publication_only_reads_exact_completed_baseline(lane, variant):
    ext = module.external_review
    if variant == "new-missing-publisher":
        result = lane.review_pr(1810)
        folder = lane.state_root / "runs" / ReviewTarget(**result["target"]).key
        path = folder / "effects/status-success.json"
        damaged = module._read(path)
        del damaged["what"]["publisher"]
        module._save(path, damaged)
    else:
        folder, result = _external_review._r59_baseline_run(lane, completed=variant != "in-flight")
    if variant == "remote-mismatch":
        lane.gateway.rows[0]["app_id"] = 1
    sent = lane.gateway.sent[:]
    before = _external_review._r59_bytes(folder)
    sweep, host, _ = make(lane, run=False)
    if variant == "complete":
        git(lane.source, "commit", "--allow-empty", "-qm", "new controller deployment")
        assert acts(sweep.tick()) == ["done"]
        target = result["target"]
        assert lane.review_pr(1810, expected_head_sha=target["head_sha"], expected_base_sha=target["base_sha"],
                              expected_run_id=target["run_id"], publish_only=True) == result
        assert _external_review._r59_bytes(folder) == before
    else:
        assert acts(sweep.tick()) == ["needs-reconcile"]
        if variant == "new-missing-publisher":
            assert (folder / "outcome-reconcile.json").is_file()
        elif variant == "in-flight":
            assert _external_review._r59_bytes(folder) == before
            target = result["target"]
            with pytest.raises(ext.NeedsReconcile, match="seal-legacy"):
                lane.review_pr(1810, expected_head_sha=target["head_sha"], expected_base_sha=target["base_sha"],
                               expected_run_id=target["run_id"], publish_only=True)
            assert _external_review._r59_bytes(folder) == before
        else:
            assert _external_review._r59_bytes(folder) == before
    assert not host.spawned and lane.gateway.sent == sent


@pytest.mark.parametrize("damage", [False, True])
def test_r59_sealed_baseline_directory_is_immutable_during_sweep(lane, damage):
    folder, _ = _external_review._r59_baseline_run(lane)
    if damage:
        path = folder / "effects/status-success.json"
        record = module._read(path)
        record["result"]["id"] += 1
        module._save(path, record)
    lane.seal_legacy(1810, lane.seal_legacy(1810)["digest"])
    before = _external_review._r59_bytes(folder)
    saved = lane.gateway.sent[:]
    sweep, host, _ = make(lane, run=False)
    assert acts(sweep.tick()) == ["launch"]  # 封存轮不占调度水位。
    assert host.spawned[0][1] == 2 and lane.gateway.sent == saved
    assert _external_review._r59_bytes(folder) == before


@pytest.mark.parametrize("state, relation, intermediates",
                         [("failure", "same", 1), ("error", "same", 1), ("failure", "same", 2),
                          ("failure", "other-run", 2), ("failure", "other-app", 1),
                          (None, "none", 2)])
def test_r59_resume_and_sweep_check_every_intermediate_reuse(lane, env, state, relation, intermediates):
    origin = lane.review_pr(1810)
    chain = []
    for _ in range(intermediates):
        _external_review._advance_main(lane, env)
        old = lane.review_pr(1810)
        assert old["reused_from"]["run_id"] == origin["run_id"]
        chain.append(old)
    _external_review._advance_main(lane, env)
    def crash():
        if lane.gateway.sent[-1] == "success":
            raise KeyboardInterrupt("状态已到达，接收回执前退出")
    lane.gateway.after_write = crash
    with pytest.raises(KeyboardInterrupt):
        lane.review_pr(1810)
    lane.gateway.after_write = None
    ext = module.external_review
    target = next(t for t in lane._registration(1810).targets.values()
                  if t["head_sha"] == lane.gateway.pr["head"]["sha"])
    folder = lane.state_root / "runs" / ReviewTarget(**target).key
    assert module._read(folder / "effects/status-success.json")["state"] == "pending"
    old = chain[0]  # 多跳时特意修改最早的中间轮，而不是最后一跳。
    if state is not None:
        row = next(r for r in lane.gateway.rows if r["id"] == old["publication"]["id"])
        run_id = origin["run_id"] if relation == "other-run" else old["run_id"]
        lane.gateway.rows.append({**row, "id": 1000, "state": state, "description": f"run={run_id} {state}",
                                  **({"app_id": 1} if relation == "other-app" else {})})
    sweep, host, _ = make(lane, run=False)
    sent = lane.gateway.sent[:]
    kwargs = dict(expected_head_sha=target["head_sha"], expected_base_sha=target["base_sha"],
                  expected_run_id=target["run_id"], publish_only=True)
    if relation == "same":
        before = (folder / "outcome.json").read_bytes()
        with pytest.raises(ext.OutcomeNeedsReconcile):
            lane.review_pr(1810, **kwargs)
        assert acts(sweep.tick()) == ["needs-reconcile"]
        assert (folder / "outcome.json").read_bytes() == before
    else:
        assert lane.review_pr(1810, **kwargs)["publication"]["state"] == "success"
        assert acts(sweep.tick()) == ["done"]
    assert not host.spawned and lane.gateway.sent == sent


def test_r59_sweep_rechecks_completed_reuse_when_intermediate_is_vetoed(lane, env):
    origin = lane.review_pr(1810)
    _external_review._advance_main(lane, env)
    intermediate = lane.review_pr(1810)
    _external_review._advance_main(lane, env)
    current = lane.review_pr(1810)
    assert current["reused_from"]["run_id"] == intermediate["reused_from"]["run_id"] == origin["run_id"]
    sweep, host, _ = make(lane, run=False)
    assert acts(sweep.tick()) == ["done"]

    old = next(row for row in lane.gateway.rows if row["id"] == intermediate["publication"]["id"])
    lane.gateway.rows.append({**old, "id": 1000, "state": "error", "description": f"run={intermediate['run_id']} error"})
    sent = lane.gateway.sent[:]
    assert acts(sweep.tick()) == ["needs-reconcile"]
    assert not host.spawned and lane.gateway.sent == sent


@pytest.mark.parametrize("size, observed", [(99, False), (99, True), (100, False)])
def test_r59_open_pull_short_linked_page_rejects_publication_and_keeps_observed_mounts(
    lane, monkeypatch, size, observed
):
    ext = module.external_review
    gateway = lane.gateway
    first = [{**gateway.pr, "number": 1810 + i, "auto_merge": {} if observed and i == 1 else None}
             for i in range(size)]
    last = [{**gateway.pr, "number": 2200}]
    link = f'<https://api.github.com/repos/{module.REPOSITORY}/pulls?state=open&per_page=100&page=2>; rel="next"'
    read = lambda page: (first, link) if page == 1 else (last, None)
    github = FakeGitHub(lane)
    github.extra_pulls = [*first[1:], *last]
    if size == 99:
        # 真实开放清单中第 100 条仍挂载；两遍假远端读取都漏掉了它。
        github.extra_pulls.append({**gateway.pr, "number": 2199, "auto_merge": {}})
    monkeypatch.setattr(github, "open_pulls", lambda: ext.stable_open_pulls(
        read, module.REPOSITORY, module.REPOSITORY_ID))
    sweep, host, _ = make(lane, github=github, run=False)
    if size == 100:
        assert acts(sweep.tick()) == ["launch"]
    else:
        with pytest.raises(SourceUnreadable, match="非末页") as failed:
            sweep.tick()
        expected = {1811: gateway.pr["head"]["sha"]} if observed else {}
        assert failed.value.observed_mounts == expected
        assert not host.spawned and github.calls == ([("disable", 1811)] if observed else [])
    monkeypatch.setattr(ext, "_app_page", lambda client, endpoint, params, page: read(page))
    if size == 100:
        assert lane.review_pr(1810)["publication"]["state"] == "success"
    else:
        with pytest.raises(ext.EffectPending, match="非末页"):
            lane.review_pr(1810)
        assert gateway.sent == ["pending"]


@pytest.mark.parametrize("route", ["new", "publish"])
def test_r60_sweep_withdraws_native_mount_observed_after_object_sync(lane, monkeypatch, tmp_path, route):
    ext = _external_review.module
    publish = ext.StatusPublisher.publish

    def interrupt(self, state, *args):
        if state == "success":
            raise KeyboardInterrupt
        return publish(self, state, *args)

    if route == "publish":
        with monkeypatch.context() as cut:
            cut.setattr(ext.StatusPublisher, "publish", interrupt)
            with pytest.raises(KeyboardInterrupt):
                lane.review_pr(1810)
    sent = lane.gateway.sent[:]
    pr = lane.gateway.pr
    head, base = pr["head"]["sha"], pr["base"]["sha"]
    obj = lane.source / ".git" / "objects" / head[:2] / head[2:]
    backup = tmp_path / "missing-head.fixture"
    obj.rename(backup)
    calls = []

    def sync(number, b, h):
        calls.append((number, b, h))
        assert (number, b, h) == (1810, base, head)
        backup.rename(obj)
        github.states[1810] = {"auto_merge": True}

    sweep, host, github = make(lane, run=False, sync=sync, max_running=3)
    github.extra_pulls.append({**copy.deepcopy(pr), "number": 1811})
    try:
        actions = sweep.tick()
        assert calls == [(1810, base, head)]
        assert github.calls == [("disable", 1810)]
        assert acts(actions, 1811) == ["native-auto-merge-repo-blocked"]
        assert host.spawned == [] and lane.gateway.sent == sent
    finally:
        if backup.exists():
            backup.rename(obj)


@pytest.mark.parametrize("fault", ["429", "limit-403", "timeout", "connect", "forbidden", "bad-intent", "bad-id"])
def test_r61_sweep_recovers_first_status_page_after_confirmed_write(lane, monkeypatch, fault):
    review = _external_review.module
    httpx = _external_review.httpx
    gateway = lane.gateway
    initial_statuses = gateway.statuses
    with monkeypatch.context() as patch:
        patch.setitem(gateway.repository, "allow_auto_merge", True)
        with pytest.raises(review.EffectPending, match="保留 PASS 待补发"):
            lane.review_pr(1810)
    [row] = lane.status(1810)
    target = ReviewTarget(**row["target"])
    folder = lane.state_root / "runs" / target.key
    journal = review.Journal(folder / "effects")
    identity = _external_review.AppIdentity(gateway.client.identity.app_id, 179444545, review.REPOSITORY_ID,
                                           review.REPOSITORY, module.REVIEW_PUBLISHER[1],
                                           _external_review.Path("/unused-fixture.pem"))
    active = True
    faults = []

    def transport(request):
        assert request.method == "GET" and request.url.path.endswith(f"/commits/{target.head_sha}/statuses")
        if active and gateway.sent[-1:] == ["success"]:
            faults.append(request.url.path)
            assert journal.load("status-success")["state"] == "pending"
            if fault == "timeout":
                raise httpx.ReadTimeout("fixture", request=request)
            if fault == "connect":
                raise httpx.ConnectError("fixture", request=request)
            if fault == "limit-403":
                return httpx.Response(403, headers={"X-RateLimit-Remaining": "0"})
            return httpx.Response(403 if fault == "forbidden" else 429)
        return httpx.Response(200, json=initial_statuses(target.head_sha))

    sweep, _, github = make(lane, run=False)
    app_client, review_gateway = review.ReviewAppClient, review.ReviewGateway
    stub_review_app(lane, monkeypatch)
    exits = []

    def spawn(number, attempt, head, log, resume, base):
        assert resume.publish_only and resume.run_id == target.run_id
        command = module.run_review_command(number, attempt, head, "/k", resume, base=base)
        exits.append(module.run_review(command[4:], github))
        return 4100

    sweep.spawn = spawn
    with app_client(identity, transport=httpx.MockTransport(transport)) as client:
        client._token, client._expires_at = "fixture", 99999999999
        monkeypatch.setattr(gateway, "statuses", review_gateway(client).statuses)
        assert acts(sweep.tick()) == ["resume-publish"]
        assert len(faults) == 1 and module._resume_marker(sweep.folder, target.run_id).exists()
        response_path = folder / "status-success-response.json"
        success_id = review._read(response_path)["status_id"]
        assert success_id == gateway.rows[0]["id"] and journal.load("status-success")["state"] == "pending"
        assert "publication" not in review._read(folder / "outcome.json")
        active = False
        if fault == "forbidden":
            assert acts(sweep.tick()) == ["needs-reconcile"]
        else:
            mark_path = folder / "pending-publication-reconcile.json"
            if not mark_path.exists():
                retry_at = sweep.now() + module.timedelta(seconds=module.LAUNCH_BACKOFF_SECONDS)
                sweep.now = lambda: retry_at
                pytest.fail(f"首次读回失败未留只读认回标记；服务恢复后 sweep：{acts(sweep.tick())}")
            mark = review._read(mark_path)
            assert mark == {"run_id": target.run_id, "effect": "status-success", "status_id": success_id,
                            "postcheck_retry": True}
            assert lane.retry_success_postcheck(target)
            if fault == "bad-intent":
                record = journal.load("status-success")
                record["what"]["target"]["run_id"] = "another-run"
                review._save(journal.path("status-success"), record)
            if fault == "bad-id":
                review._save(response_path, {**review._read(response_path), "status_id": success_id + 1})
            retry_at = sweep.now() + module.timedelta(seconds=module.LAUNCH_BACKOFF_SECONDS)
            sweep.now = lambda: retry_at
            if fault in ("bad-intent", "bad-id"):
                assert acts(sweep.tick()) == ["needs-reconcile"] and len(exits) == 1
            else:
                assert acts(sweep.tick()) == ["resume-publish"] and exits == [2, 0]
                assert journal.load("status-success")["result"]["id"] == success_id
                assert review._read(folder / "outcome.json")["publication"]["id"] == success_id
                assert acts(sweep.tick()) == ["done"]
    assert gateway.sent == ["pending", "success"]


@pytest.mark.parametrize("damage", ["missing", "foreign", "none"])
def test_r62_s3_sweep_cannot_report_done_without_bound_pending(lane, damage):
    review = _external_review.module
    published = lane.review_pr(1810)
    target = ReviewTarget(**published["target"])
    pending = lane.state_root / "runs" / target.key / "effects/status-pending.json"
    if damage == "missing":
        pending.unlink()
    elif damage == "foreign":
        record = review._read(pending)
        record["what"]["target"]["pr_number"] = 1910
        review._save(pending, record)
    sweep, host, _ = make(lane, run=False)
    assert acts(sweep.tick()) == ["done" if damage == "none" else "needs-reconcile"]
    assert not host.spawned and lane.gateway.sent == ["pending", "success"]
