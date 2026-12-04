import copy
import json
import os
import shutil
import signal
import subprocess
import sys
import time
import uuid
from contextlib import contextmanager, nullcontext
from dataclasses import asdict, replace
from datetime import datetime, timezone
from types import SimpleNamespace

import pytest
import test_external_review as _external_review
from conftest import git

from pilot1742 import external_review as review
from pilot1742 import review_sweep as module
from pilot1742.external_review import MODELS, ReviewTarget
from pilot1742.github_app import RequestNotSent
from pilot1742.review_sweep import (
    ServeRound,
    SourceUnreadable,
    Sweep,
    human_gated,
    reviewing,
)

lane = _external_review.lane  # 复用真实审查 lane 与 PR 替身
_OLD_CONTRACT = "sha256:" + "0" * 64
_REVIEW_IMAGE = "sha256:" + "1" * 64
_ISOLATION_CONTRACT = "1" * 64
_MIGRATE_COMMANDS = [
    "python -m pilot1742.external_review migrate-stale --pr {pr} --attempt 2",
    "python -umpilot1742.external_review migrate-stale --attempt 2 --pr={pr}",
    "/Users/O'Connor/venv/bin/python -m pilot1742.external_review migrate-stale"
    " --private-key /Users/A\"B/key.pem --attempt 2 --pr {pr}",
]


class FakeGitHub:
    """GitHub 端口替身：PR、检查、文件与写操作记录。"""
    def __init__(self, lane, *, required=("deepagents/review", "ci-ok"), review_app=5664795):
        self.lane = lane
        self.required = {name: {"deepagents/review": review_app, "ci-ok": 15368}[name] for name in required}
        self.extra_pulls = []
        self.states, self.checks_by_head, self.files, self.calls, self.fail = {}, {}, {}, [], {}
        self.review_statuses = {}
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
        state = {"head": p["head"]["sha"], "base": p["base"]["sha"], "base_ref": p["base"]["ref"],
                 "base_repo_id": (p["base"].get("repo") or {}).get("id"),
                 "head_repo_id": (p["head"].get("repo") or {}).get("id"),
                 "state": p.get("state", "open"), "draft": p.get("draft"), "changed_files": 1,
                 "mergeable_state": "clean", "auto_merge": False}
        state.update(self.states.get(number, {}))
        return state

    def checks(self, head, bindings):
        assert bindings == {**self.required, "DevSkim": 15368}
        return {name: state for name, state in self.checks_by_head.get(head, {}).items() if name in bindings}

    def review_status(self, head, app_id):
        assert app_id == self.required["deepagents/review"]
        if head in self.review_statuses:
            return copy.deepcopy(self.review_statuses[head])
        return next((copy.deepcopy(row) for row in self.lane.gateway.rows
                     if row["sha"] == head and row["context"] == "deepagents/review"), None)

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
        self.bindings = []

    def spawn(self, number, attempt, head, log, base, run_id=None):
        self.next_pid += 1
        self.spawned.append((number, attempt, head))
        self.bindings.append((base, run_id))
        if self.run:
            self.lane.review_pr(number, attempt, expect_head=head, expect_base=base, expect_run_id=run_id)
        else:
            command = module.run_review_command(number, attempt, head, "/k", base=base, run_id=run_id)
            self.rows.append((self.next_pid, self.next_pid, "S",
                              " ".join(command[1:])))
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
    github.checks_by_head[head] = {"deepagents/review": "success", "ci-ok": "success", "DevSkim": "success", **override}


def published_pass(lane, pr=None, github=None, *, reused=False, attempt=1):
    """只验证巡检的用例，建立与远端绿灯对应的本地当前契约终态。"""
    pr = pr or lane.gateway.pr
    base, head = pr["base"], pr["head"]
    target = ReviewTarget(
        repository_id=review.REPOSITORY_ID, pr_number=pr["number"],
        base_repository_id=base["repo"]["id"], base_ref=base["ref"], base_sha=base["sha"],
        head_repository_id=head["repo"]["id"], head_ref=head["ref"], head_sha=head["sha"],
        merge_base_sha=base["sha"], run_id=str(uuid.uuid4()), attempt=attempt,
        policy_version=review.POLICY, controller_code_head=base["sha"],
        registered_at_ns=time.time_ns(), patch_id="sha256:" + "a" * 64, review_contract=review.REVIEW_CONTRACT,
    )
    folder = lane.state_root / "runs" / target.key
    review._save(folder / "target.json", asdict(target))
    source_id = None
    if reused:
        old_pr = copy.deepcopy(pr)
        old_pr["head"]["sha"] = ("0" if target.head_sha[0] != "0" else "1") + target.head_sha[1:]
        source = published_pass(lane, old_pr)
        source_id = source.run_id
        source_folder = lane.state_root / "runs" / source.key
        source_outcome = review._read(source_folder / "outcome.json")
        review._save(source_folder / "effects" / "status-success.json",
                     {"state": "done", "result": source_outcome["publication"]})
        outcome = review._reuse_outcome(target, source_outcome, {
            "controller_code_head": target.controller_code_head,
            "image_id": _REVIEW_IMAGE, "isolation_contract": _ISOLATION_CONTRACT,
        })
    else:
        reviews = [_settled_worker(folder, target, slot) for slot in MODELS]
        outcome = {"run_id": target.run_id, "target": asdict(target), "verdict": "PASS", "state": "success",
                   "dispatched_slots": list(MODELS), "graded_round": _external_review._empty_pass_round(),
                   "reviews": reviews, "verifier": None, "worker_digests": lane._worker_digests(folder, set(MODELS))}
    publication = {"id": 10_001, "sha": target.head_sha, "state": "success",
                   "description": review._status_description(target, "success", source_id)}
    review._save(folder / "outcome.json", {**outcome, "publication": publication})
    if github is not None:
        github.review_statuses[target.head_sha] = dict(publication)
    return target


def _settled_worker(folder, target, slot):
    worker = folder / slot
    launch = {**{key: getattr(target, key) for key in review._TARGET_RECEIPT_FIELDS},
              "launch_id": str(uuid.uuid4()), "model": review._slot_model(slot), "mode": "review",
              "checkout": str(folder / "fixtures" / slot), "prompt": "仅用于巡检测试"}
    review._save(worker / "launch.json", launch)
    identity = {"session_id": str(uuid.uuid4()), "container_id": uuid.uuid4().hex}
    verdict = "PASS" if slot in MODELS else "VERIFIED"
    result = {"status": "completed", "summary": f"VERDICT: {verdict}", "findings": [], "validation": []}
    snapshot = {"head": target.head_sha, "branch": "HEAD", "status": ""}
    review._save(worker / "receipt.json", {
        **launch, **identity, "prompt": None, "status": "completed", "sandbox": "docker-read-only",
        "exit_code": 0, "container_closed": True, "turn_completed": True, "result": result,
        "image_id": _REVIEW_IMAGE, "isolation_contract": _ISOLATION_CONTRACT,
        "filesystem": {"source_write": "EROFS", "git_write": "EROFS", "host_read": "ENOENT", "state_write": "ENOENT"},
        "before": snapshot, "after": snapshot,
    })
    events = [{"type": "thread.started", "thread_id": identity["session_id"]},
              {"type": "item.completed", "item": {"type": "agent_message", "text": json.dumps(result)}},
              {"type": "turn.completed"}]
    (worker / "events.jsonl").write_text("".join(json.dumps(event) + "\n" for event in events))
    (worker / "session.jsonl").write_text(json.dumps({
        "type": "session_meta", "payload": {"id": identity["session_id"]},
    }) + "\n")
    assert review._read_terminal_receipt(worker, target, require_dispatch_binding=True) is not None
    return {**identity, "model": launch["model"], "verdict": verdict, "reason": result["summary"], "findings": []}


def test_migrated_current_contract_pass_allows_merge(lane):
    folder = _external_review._legacy_auth_stale(lane)
    git(lane.source, "commit", "--allow-empty", "-qm", "部署新控制器")
    migrated = lane.migrate_stale(1810, 1)
    assert migrated["verdict"] == "PASS" and "migrated" in migrated
    target = ReviewTarget(**migrated["target"])
    sweep, host, github = make(lane, run=False, auto_merge=True)
    green(github, target.head_sha)
    remote = github.review_status(target.head_sha, github.required[review.CONTEXT])

    assert sweep._registered_head_runs(1810, target.head_sha) == [(folder, target)]
    assert sweep._current_contract_passed(1810, target.head_sha, remote)
    assert acts(sweep.tick()) == ["done", "merged"]
    assert github.calls == [("merge", 1810, target.head_sha)] and not host.spawned


@pytest.mark.parametrize(("field", "value"), [("POLICY", "external-pr-v1-kimi"), ("REVIEW_CONTRACT", _OLD_CONTRACT)])
@pytest.mark.parametrize("mode", ["限流退避", "派发后在途", "派发当轮已完成"])
def test_old_contract_green_requires_new_published_pass(lane, monkeypatch, field, value, mode):
    with monkeypatch.context() as old:
        old.setattr(review, field, value)
        assert lane.review_pr(1810)["verdict"] == "PASS"
    head = lane.gateway.pr["head"]["sha"]
    sweep, host, github = make(lane, run=mode == "派发当轮已完成", auto_merge=True)
    green(github, head)
    if mode == "限流退避":
        now = datetime.now(timezone.utc).timestamp() + 900  # 两轮限流发生在旧 PASS 之后。
        sweep.now = lambda: datetime.fromtimestamp(now, timezone.utc)
        finished_run(lane, "01", now - 600)
        finished_run(lane, "02", now - 300)
        actions = sweep.tick()
        assert acts(actions) == ["review-backoff", "waiting"]
        assert next(a for a in actions if a["action"] == "waiting")["review_contract"] == "当前审查契约未通过"
        assert ("merge", 1810, head) not in github.calls and not host.spawned
        sweep.now = lambda: datetime.fromtimestamp(now + module.RATE_LIMIT_BACKOFF_SECONDS, timezone.utc)

    actions = sweep.tick()
    assert acts(actions) == ["launch", "waiting"] and host.spawned == [(1810, 2, head)]
    assert next(a for a in actions if a["action"] == "waiting")["review_contract"] == "审查仍在进行"
    assert not github.calls
    if not host.run:
        assert acts(sweep.tick()) == ["running", "waiting"] and not github.calls
        host.rows.clear()
        result = lane.review_pr(1810, 2)
        assert result["verdict"] == "PASS" and result["publication"]["state"] == "success"
    assert acts(sweep.tick()) == ["done", "merged"]
    assert github.calls == [("merge", 1810, head)]


@pytest.mark.parametrize("old_outcome", ["中断", "未发布"])
def test_old_contract_run_is_not_resumed(lane, monkeypatch, old_outcome):
    with monkeypatch.context() as old:
        old.setattr(review, "REVIEW_CONTRACT", _OLD_CONTRACT)
        target = lane.target(1810, 1)
        if old_outcome == "未发布":
            folder = lane.state_root / "runs" / target.key
            review._save(folder / "outcome.json", {"run_id": target.run_id, "target": asdict(target),
                                                   "verdict": "PASS", "state": "success"})
    sweep, host, _ = make(lane, run=False)
    assert acts(sweep.tick()) == ["launch"] and [attempt for _, attempt, _ in host.spawned] == [2]


@pytest.mark.parametrize("old_head", [False, True], ids=["同头旧契约", "旧头当前契约"])
def test_decide_ignores_corrupt_outcome_of_irrelevant_run(lane, monkeypatch, old_head):
    with monkeypatch.context() as old:
        old.setattr(review, "POLICY", "external-pr-v1-kimi")
        target = lane.target(1810, 1)
    if old_head:
        target = replace(target, head_sha="f" * 40, attempt=90, policy_version=review.POLICY)
        review._save(lane.state_root / "runs" / target.key / "target.json", asdict(target))
    (lane.state_root / "runs" / target.key / "outcome.json").write_text("{")
    sweep, host, _ = make(lane, run=False)
    action, detail = sweep.decide(lane.gateway.pr, set(), 0, False)
    assert action == "launch" and detail["attempt"] == 2
    assert host.spawned == [(1810, 2, lane.gateway.pr["head"]["sha"])]


def test_registration_order_outweighs_freeze_order_and_clock(lane, monkeypatch):
    number = 1810
    first_frozen = lane._frozen(review.load_target(lane.gateway, number), 1)
    later_frozen = ReviewTarget(**lane.review_pr(number, 2)["target"])
    assert first_frozen.registered_at_ns < later_frozen.registered_at_ns

    # 先冻结的尝试后登记，且登记时墙钟回拨；只登记，不发布任何结论。
    with monkeypatch.context() as delayed:
        delayed.setattr(lane, "_frozen", lambda *_: first_frozen)
        delayed.setattr(review.time, "time_ns", lambda: first_frozen.registered_at_ns)
        latest = lane.target(number, 1)
    assert latest.registered_at_ns == later_frozen.registered_at_ns + 1
    assert review._read(lane.state_root / "runs" / latest.key / "target.json") == asdict(latest)

    sweep, _, github = make(lane, run=False, auto_merge=True)
    head = latest.head_sha
    green(github, head)
    assert not sweep._current_contract_passed(number, head, github.review_status(head, 5664795))
    assert acts(sweep.tick()) == ["resume-review", "waiting"] and not github.calls


@pytest.mark.parametrize("later", ["BLOCK", "未完结", "终态损坏", "登记悬空", "目录链接", "终态归属错误"])
def test_old_current_pass_cannot_outvote_later_run(lane, later):
    head = lane.gateway.pr["head"]["sha"]
    sweep, _, github = make(lane, run=False, auto_merge=True)
    published_pass(lane, github=github)
    if later == "BLOCK":
        _external_review._modes(lane, **{MODELS[0]: "BLOCK", MODELS[1]: "BLOCK"})
        assert lane.review_pr(1810, 2)["verdict"] == "BLOCK"
    else:
        second = lane.target(1810, 2)
        folder = lane.state_root / "runs" / second.key
        if later == "终态损坏":
            (folder / "outcome.json").write_text("{")
        elif later == "登记悬空":
            (folder / "target.json").unlink()
            (folder / "target.json").symlink_to(folder / "missing.json")
        elif later == "目录链接":
            moved = folder.with_name("移走的运行目录")
            folder.rename(moved)
            folder.symlink_to(moved, target_is_directory=True)
        elif later == "终态归属错误":
            review._save(folder / "outcome.json", {"run_id": "另一轮", "target": asdict(second),
                                                   "verdict": "PASS", "state": "success",
                                                   "publication": {"state": "success"}})
    green(github, head)  # 远端仍显示上一轮的绿灯，不能放行。
    waiting = next(a for a in sweep.tick() if a["action"] == "waiting")
    assert waiting["review_contract"] == ("审查仍在进行" if later == "未完结" else "当前审查契约未通过")
    assert not github.calls


@pytest.mark.parametrize(("field", "value"), [
    ("review_contract", None), ("review_contract", ""), ("review_contract", "非摘要"),
    ("policy_version", None), ("policy_version", ""), ("attempt", True), ("attempt", 0), ("run_id", ""),
])
def test_invalid_new_registration_cannot_fall_back_to_earlier_pass(lane, field, value):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    old = published_pass(lane, github=github)
    current = replace(old, attempt=2, run_id=str(uuid.uuid4()), registered_at_ns=old.registered_at_ns + 1)
    damaged = replace(current, **{field: value})
    number, head = old.pr_number, old.head_sha
    folder = lane.state_root / "runs" / damaged.key
    review._save(folder / "target.json", asdict(damaged))
    green(github, head)
    remote = github.review_statuses[head]
    assert not sweep._current_contract_passed(number, head, remote)
    assert acts(sweep.merge_actions([lane.gateway.pr], {number: github.pr(number)})) == ["waiting"]
    assert not github.calls


@pytest.mark.parametrize("registered_at_ns", [0, -1])
def test_nonpositive_registration_blocks_pass_sorting_and_catchup(lane, registered_at_ns):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    current = published_pass(lane, github=github)
    number, head = current.pr_number, current.head_sha
    pr = lane.gateway.pr
    pending = replace(current, attempt=3, run_id=str(uuid.uuid4()), registered_at_ns=registered_at_ns)
    review._save(lane.state_root / "runs" / pending.key / "target.json", asdict(pending))
    green(github, head)
    remote = github.review_statuses[head]

    with pytest.raises(ValueError, match="登记时间必须是正整数"):
        sweep.decide(pr, set(), 0, False)
    assert not sweep._current_contract_passed(number, head, remote)
    assert not sweep._can_update_branch(number, head, remote)
    assert acts(sweep.merge_actions([pr], {number: github.pr(number)})) == ["waiting"]
    github.states[number] = {"mergeable_state": "behind"}
    assert acts(sweep.merge_actions([pr], {number: github.pr(number)})) == ["behind-waiting"]
    assert not github.calls


@pytest.mark.parametrize("behind", [False, True], ids=["合入", "追平"])
def test_tied_latest_registrations_fail_closed_in_plan_and_under_both_locks(lane, monkeypatch, behind):
    sweep, host, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane, github=github)
    number, head = target.pr_number, target.head_sha
    _more_pulls(lane, github, [1811])
    if behind:
        github.states[number] = {"mergeable_state": "behind"}
    github.states[1811] = {"mergeable_state": "behind"}
    green(github, head)
    pending = replace(target, attempt=2, run_id=str(uuid.uuid4()))
    path = lane.state_root / "runs" / pending.key / "target.json"
    read_status = github.review_status
    reads = []

    def register_on_recheck(sha, app_id):
        if sha == head:
            reads.append(sha)
            if len(reads) == 2:
                _assert_review_write_locks_held(lane, number, head)
                review._save(path, asdict(pending))
        return read_status(sha, app_id)

    pulls = github.open_pulls()
    states = {pr["number"]: github.pr(pr["number"]) for pr in pulls}
    waiting = "behind-waiting" if behind else "waiting"
    with monkeypatch.context() as scoped:
        scoped.setattr(github, "review_status", register_on_recheck)
        actions = sweep.merge_actions(pulls, states)
    assert reads == [head, head] and not github.calls
    assert acts(actions, number) == [waiting] and actions[0]["queue_head"] is False

    with pytest.raises(ValueError, match="并列最新登记时间"):
        sweep.decide(lane.gateway.pr, set(), 0, behind)
    remote = github.review_statuses[head]
    assert not sweep._current_contract_passed(number, head, remote)
    assert not sweep._can_update_branch(number, head, remote)
    actions = sweep.tick()
    assert acts(actions, number) == ["error", waiting]
    assert next(a for a in actions if a.get("pr") == number and a["action"] == waiting)["queue_head"] is False
    assert github.calls == [("update", 1811, github._pr(1811)["head"]["sha"])] and not host.spawned


def test_running_pr_with_tied_registration_and_pending_ci_yields_queue_head(lane):
    sweep, host, github = make(lane, run=False, auto_merge=True)
    target = lane.target(1810, 1)
    tied = replace(target, attempt=2, run_id=str(uuid.uuid4()))
    review._save(lane.state_root / "runs" / tied.key / "target.json", asdict(tied))
    command = module.run_review_command(1810, 1, target.head_sha, "/k")
    host.rows.append((4200, 1, "S", " ".join(command[1:])))
    green(github, target.head_sha, **{"ci-ok": "pending"})
    _more_pulls(lane, github, [1811])
    github.states[1811] = {"mergeable_state": "behind"}

    actions = sweep.tick()

    assert acts(actions, 1810) == ["running", "waiting"] and not host.spawned
    waiting = next(a for a in actions if a.get("pr") == 1810 and a["action"] == "waiting")
    assert waiting["checks"]["ci-ok"] == "pending" and waiting["queue_head"] is False
    assert acts(actions, 1811) == ["behind-awaiting-update", "update-branch"]
    assert github.calls == [("update", 1811, github._pr(1811)["head"]["sha"])]


@pytest.mark.parametrize(("status", "journal_state"), [
    *((status, journal) for status in ("failure", "error") for journal in ("pending", "done")),
    *(("success", journal) for journal in ("reconciled_not_applied", "pending", "ID 不符", "损坏", "符号链接", "done")),
])
def test_merge_requires_consistent_terminal_journal(lane, status, journal_state):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane, github=github)
    number, head = target.pr_number, target.head_sha
    green(github, head)
    publication = github.review_statuses[head]
    journal = lane.state_root / "runs" / target.key / "effects" / f"status-{status}.json"
    if journal_state == "损坏":
        journal.parent.mkdir()
        journal.write_text("{")
    elif journal_state == "符号链接":
        source = journal.with_name("original.json")
        review._save(source, {"state": "done", "result": publication})
        journal.symlink_to(source)
    else:
        result = (publication if status == "success" else
                  {**publication, "state": status, "description": review._status_description(target, status)})
        if journal_state == "ID 不符":
            result = {**result, "id": result["id"] + 1}
        review._save(journal, {"state": "done" if journal_state == "ID 不符" else journal_state, "result": result})

    may_merge = status == "success" and journal_state == "done"
    assert sweep._current_contract_passed(number, head, publication) is may_merge
    assert acts(sweep.merge_actions([lane.gateway.pr], {number: github.pr(number)})) == [
        "merged" if may_merge else "waiting"]
    assert github.calls == ([("merge", number, head)] if may_merge else [])


_FLATTENED_KEY_ARGUMENTS = (
    "--pr {pr} --private-key /tmp/dir --attempt old/k.pem",
    "--private-key /tmp/dir --attempt old/k.pem --pr {pr}",
    "--pr {pr} --private-key /tmp/dir --pr bad/k.pem",
    "--private-key /tmp/dir --attempt --pr {pr}",
    "--private-key /keys/review -- archive/key.pem --pr {pr}",
    "--private-key /tmp/dir --pr --pr {pr}",
)
_AMBIGUOUS_PR_ARGUMENTS = (
    (1810, "--pr 1810 --private-key /tmp/keys --pr 1811", {1810, 1811}),
    (2362, "--pr 2362 --private-key /keys/archive --pr 42 active/key.pem", {2362, 42}),
)


@pytest.mark.parametrize(("change", "number"), [
    *((change, 1810) for change in (
        "新登记", "新进程", "手动重审参数换序", "手动重审等号参数", "手动重审模块紧连",
        "手动重审路径含引号", *_FLATTENED_KEY_ARGUMENTS, "未变化",
    )),
    *((args, number) for number, args, _ in _AMBIGUOUS_PR_ARGUMENTS),
])
def test_merge_rechecks_under_registration_lock(lane, monkeypatch, change, number):
    lane.gateway.pr["number"] = number
    sweep, host, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane, github=github)
    green(github, target.head_sha)
    plan_one = sweep._plan_one
    lock = lane._pr_lock
    rows = sweep.rows
    held = False

    @contextmanager
    def tracked_lock(number, *, blocking=True):
        nonlocal held
        assert not held and number == target.pr_number
        with lock(number, blocking=blocking):
            held = True
            try:
                yield
            finally:
                held = False

    def plan(*args, **kwargs):
        result = plan_one(*args, **kwargs)
        assert result[2] == "merge" and not held
        if change == "新登记":
            registered = lane.target(target.pr_number, 2)
            assert registered.head_sha == target.head_sha and not lane.gateway.sent
        elif change == "新进程":
            host.spawn(target.pr_number, 2, target.head_sha, None, target.base_sha)
        elif change.startswith("手动重审"):
            pr_option = (f"--pr {target.pr_number}" if change == "手动重审参数换序" else f"--pr={target.pr_number}")
            interpreter, key = ("python", "/k")
            if change == "手动重审路径含引号":
                interpreter, key = "/Users/O'Connor/venv/bin/python", "/Users/O'Connor/key.pem"
            module_arg = "-mpilot1742.external_review" if change == "手动重审模块紧连" else "-m pilot1742.external_review"
            command = f"{interpreter} {module_arg} review-pr --private-key {key} --attempt 2 {pr_option}"
            host.rows.append((4999, 1, "S", command))
            assert len(lane.status(target.pr_number)) == 1  # 手动重审尚未登记。
        elif change.startswith("--"):
            command = "python -m pilot1742.external_review review-pr " + change.format(pr=target.pr_number)
            host.rows.append((4999, 1, "S", command))
            assert len(lane.status(target.pr_number)) == 1
        return result

    def read_rows():
        if held and change.startswith("--"):
            with (pytest.raises(review.EffectPending, match="持锁"),
                  review.head_status(lane.state_root / "status-locks", review.REPOSITORY_ID, target.head_sha)):
                pytest.fail("合入复核时未持 head 锁")
        return rows()

    merge = github.merge
    merge_locks = []

    def merge_under_lock(number, head):
        merge_locks.append(held)
        merge(number, head)

    monkeypatch.setattr(lane, "_pr_lock", tracked_lock)
    monkeypatch.setattr(sweep, "_plan_one", plan)
    monkeypatch.setattr(sweep, "rows", read_rows)
    monkeypatch.setattr(github, "merge", merge_under_lock)
    actions = sweep.tick()
    if change == "未变化":
        assert acts(actions, number) == ["done", "merged"] and github.calls == [("merge", number, target.head_sha)]
        assert merge_locks == [True]
    else:
        assert acts(actions, number) == ["done", "waiting"] and not github.calls
        assert actions[-1]["review_contract"] == "合入前复核发现新审查或状态变更"


@pytest.mark.parametrize("change", ["另一张 PR 发布", "读回超时", "读回失败", "未变化"])
def test_merge_rereads_latest_status_under_head_lock(lane, monkeypatch, change):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane, github=github)
    head, number = target.head_sha, target.pr_number
    green(github, head)
    status, merge = github.review_status, github.merge
    locks = lane.state_root / "status-locks"
    reads = []

    def read_status(sha, app_id):
        reads.append(sha)
        if len(reads) == 1:
            planned = status(sha, app_id)
            if change == "另一张 PR 发布":
                _more_pulls(lane, github, [1811])
                other = github.extra_pulls[-1]
                other["head"]["sha"] = sha
                with review.head_status(locks, review.REPOSITORY_ID, sha):
                    published_pass(lane, other, github)
                    github.review_statuses[sha]["id"] = planned["id"] + 1
            return planned
        with pytest.raises(review.EffectPending, match="持锁"):
            with review.head_status(locks, review.REPOSITORY_ID, sha):
                pytest.fail("合入复核时未持 head 锁")
        if change == "读回超时":
            _hang()
        if change == "读回失败":
            raise RuntimeError("HTTP 502")
        return status(sha, app_id)

    def merge_under_lock(number, sha):
        with pytest.raises(review.EffectPending, match="持锁"):
            with review.head_status(locks, review.REPOSITORY_ID, sha):
                pytest.fail("合入请求发出前释放了 head 锁")
        merge(number, sha)

    monkeypatch.setattr(github, "review_status", read_status)
    monkeypatch.setattr(github, "merge", merge_under_lock)
    if change == "读回超时":
        with pytest.raises(SourceUnreadable) as caught:
            sweep.tick()
        assert acts(caught.value.actions) == ["done", "evidence-insufficient"]
        assert caught.value.actions[-1]["reason"] == str(caught.value)
        assert caught.value.actions[-1]["auto_merge_withdrawn"] and github.calls == [("disable", number)]
    else:
        actions = sweep.tick()
        if change == "另一张 PR 发布":
            assert acts(actions) == ["done", "waiting"] and not github.calls
            assert actions[-1]["review_contract"] == "合入前复核发现新审查或状态变更"
        elif change == "读回失败":
            assert acts(actions) == ["done", "evidence-insufficient"]
            assert "HTTP 502" in actions[-1]["reason"] and not github.calls
        else:
            assert acts(actions) == ["done", "merged"] and github.calls == [("merge", number, head)]
    assert reads == [head, head]


def _assert_review_write_locks_held(lane, number, head):
    with pytest.raises(review.EffectPending), lane._pr_lock(number, blocking=False):
        pytest.fail("写前复核时未持 PR 登记锁")
    with (pytest.raises(review.EffectPending, match="持锁"),
          review.head_status(lane.state_root / "status-locks", review.REPOSITORY_ID, head)):
        pytest.fail("写前复核时未持 head 状态锁")


def test_default_sweep_reads_ps_with_timeout(lane, monkeypatch):
    calls = []

    def ps(command, **kwargs):
        calls.append((command, kwargs))
        return SimpleNamespace(stdout=" 42  1 S /path with spaces/python -m pilot1742.review_sweep\n")

    monkeypatch.setattr(module.subprocess, "run", ps)
    sweep = Sweep(FakeGitHub(lane), lane, Host(lane).spawn)
    assert sweep.rows() == [(42, 1, "S", "/path with spaces/python -m pilot1742.review_sweep")]
    assert calls == [(["ps", "-axww", "-o", "pid=,pgid=,stat=,command="], {
        "check": True, "capture_output": True, "text": True, "timeout": 15.0,
    })]
    assert module.PS_TIMEOUT_SECONDS == 15.0


@pytest.mark.parametrize("error", [
    subprocess.TimeoutExpired(["ps"], 15), OSError("ps 不可用"), subprocess.CalledProcessError(1, ["ps"]),
    SourceUnreadable("host process table", OSError("进程表不可读")),
])
@pytest.mark.parametrize("behind", [False, True], ids=["合入", "追平"])
@pytest.mark.parametrize("locked_read", [1, 2], ids=["远端读取前", "写请求前"])
def test_locked_ps_failure_aborts_remaining_writes_and_calls_fail_closed(lane, monkeypatch, error, behind, locked_read):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    _more_pulls(lane, github, [1811, 1812])
    first = published_pass(lane, github=github)
    other = published_pass(lane, github._pr(1811), github)
    for target in (first, other):
        green(github, target.head_sha)
    number, head = first.pr_number, first.head_sha
    if behind:
        github.states[number] = {"mergeable_state": "behind"}
    # 1812 的状态初读失败；未观测到挂载，不触发整轮门禁，但须由 fail_closed 撤销。
    github.fail[1812] = {"pr"}

    reads = []

    def read_rows():
        reads.append(None)
        if len(reads) > 1:
            _assert_review_write_locks_held(lane, number, head)
        if len(reads) == 1 + locked_read:
            raise error
        return []

    monkeypatch.setattr(sweep, "rows", read_rows)
    with pytest.raises(SourceUnreadable) as failed:
        sweep.tick()
    assert failed.value.source == "host process table"
    if isinstance(error, SourceUnreadable):
        assert failed.value is error
    else:
        assert failed.value.__cause__ is error
    actions = failed.value.actions
    assert len(reads) == 1 + locked_read  # tick 的初始快照也用于计划。
    assert acts(actions, number)[-1] == "evidence-insufficient"
    assert next(a for a in actions if a.get("pr") == number and a["action"] == "evidence-insufficient")[
        "auto_merge_withdrawn"] is True
    assert not any(a["action"] == "write-unknown" for a in actions)
    assert acts(actions, 1811) == ["done"]
    assert any(a["pr"] == 1812 and a["action"] == "fail-closed-withdraw" and a["auto_merge_withdrawn"]
               for a in actions)
    assert github.calls == [("disable", number), ("disable", 1812)]


@pytest.mark.parametrize(("endpoint", "fault"), [
    (endpoint, fault) for endpoint in ("required_checks", "allow_auto_merge")
    for fault in ("读超时", "读和撤销均超时", "读取失败", "读取失败且撤销超时")
] + [("allow_auto_merge", "设置开启")])
def test_locked_gate_failure_withdraws_auto_merge_armed_after_planning(lane, monkeypatch, endpoint, fault):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    _more_pulls(lane, github, [1811, 1812])
    first = published_pass(lane, github=github)
    next_target = published_pass(lane, github._pr(1811), github)
    for target in (first, next_target):
        green(github, target.head_sha)
    number, head = first.pr_number, first.head_sha
    github.states[number] = {"mergeable_state": "behind"}
    github.fail[1812] = {"pr"}

    gate = getattr(github, endpoint)
    read_timeout = SourceUnreadable(endpoint, subprocess.TimeoutExpired([endpoint], 1))
    withdraw_timeout = SourceUnreadable("disable_auto_merge", subprocess.TimeoutExpired(["disable_auto_merge"], 1))
    reads = 0

    def read_gate():
        nonlocal reads
        reads += 1
        if reads != 2:
            return gate()
        _assert_review_write_locks_held(lane, number, head)
        assert not github.pr(number)["auto_merge"]
        github.states[number]["auto_merge"] = True  # 计划阶段没挂，持锁复核时才挂上。
        if fault == "设置开启":
            return True
        if fault.startswith("读取失败"):
            raise OSError("门禁读取失败")
        raise read_timeout

    disable = github.disable_auto_merge

    def withdraw(n):
        disable(n)
        if n == number and "撤销" in fault:
            raise withdraw_timeout

    monkeypatch.setattr(github, endpoint, read_gate)
    monkeypatch.setattr(github, "disable_auto_merge", withdraw)
    if "撤销" in fault:
        monkeypatch.setattr(sweep, "fail_closed", lambda *_: pytest.fail("撤销超时后不得再进入失败关闭流程"))
    if "超时" in fault:
        with pytest.raises(SourceUnreadable) as caught:
            sweep.tick()
        assert caught.value is (withdraw_timeout if fault.startswith("读取失败") else read_timeout)
        actions = caught.value.actions
        if "撤销" in fault:
            assert acts(actions, 1811) == ["done"]
            assert github.calls == [("disable", number)]  # 不重试当前 PR，也不撤尚未分类的 PR。
            assert caught.value.withdrawal_timed_out
            assert not any(a["action"] == "fail-closed-withdraw" for a in actions)
        else:
            assert acts(actions, 1811) == ["done", "fail-closed-withdraw"]
            assert acts(actions, 1812)[-1] == "fail-closed-withdraw"
            assert github.calls == [("disable", number), ("disable", 1811), ("disable", 1812)]
    else:
        actions = sweep.tick()
        assert github.calls[0] == ("disable", number)
        assert ("update", number, head) not in github.calls
    record = next(a for a in actions if a.get("pr") == number and a["action"] == "evidence-insufficient")
    assert record["auto_merge_withdrawn"] is ("撤销" not in fault)
    if "撤销" in fault:
        assert record["withdraw_error"] == str(withdraw_timeout)


@pytest.mark.parametrize("endpoint", ["required_checks", "allow_auto_merge"])
@pytest.mark.parametrize("behind", [False, True], ids=["合入", "追平"])
@pytest.mark.parametrize("withdraw_times_out", [False, True], ids=["已撤销", "撤销超时"])
def test_locked_gate_timeout_invalidates_unarmed_peer_snapshots(lane, monkeypatch, endpoint, behind, withdraw_times_out):
    sweep, _, github = make(lane, run=False, auto_merge=True, max_running=0)
    _more_pulls(lane, github, [1811, 1812, 1813])
    target = published_pass(lane, github=github)
    number, head = target.pr_number, target.head_sha
    green(github, head)
    github.states[number] = {"mergeable_state": "behind" if behind else "clean"}
    github.files[1812] = [{"filename": "credentials.json"}]
    github._pr(1813)["draft"] = True
    gate, disable = getattr(github, endpoint), github.disable_auto_merge
    gate_timeout = SourceUnreadable(endpoint, subprocess.TimeoutExpired(["gh"], 1))
    withdraw_timeout = SourceUnreadable("disable_auto_merge", subprocess.TimeoutExpired(["gh"], 1))
    reads = 0

    def read_gate():
        nonlocal reads
        reads += 1
        if reads == 1:
            return gate()
        _assert_review_write_locks_held(lane, number, head)
        for n in (1811, 1812, 1813):
            assert github.pr(n)["auto_merge"] is False
            github.states[n] = {"auto_merge": True}
        raise gate_timeout

    def withdraw(n):
        disable(n)
        if n == number and withdraw_times_out:
            raise withdraw_timeout

    monkeypatch.setattr(github, endpoint, read_gate)
    monkeypatch.setattr(github, "disable_auto_merge", withdraw)
    with pytest.raises(SourceUnreadable) as caught:
        sweep.tick()

    assert reads == 2 and caught.value is gate_timeout
    assert caught.value.withdrawal_timed_out is withdraw_times_out
    assert github.calls == [("disable", number)] + ([] if withdraw_times_out else [("disable", 1811), ("disable", 1812)])
    actions = caught.value.actions
    record = next(a for a in actions if a.get("pr") == number and a["action"] == "evidence-insufficient")
    assert record["auto_merge_withdrawn"] is not withdraw_times_out
    assert [a["pr"] for a in actions if a["action"] == "fail-closed-withdraw"] == (
        [] if withdraw_times_out else [1811, 1812])


@pytest.mark.parametrize("behind", [False, True], ids=["合入", "追平"])
@pytest.mark.parametrize("setting", ["enabled", "unreadable"])
def test_locked_native_gate_withdraws_other_pulls_and_latches_for_round(lane, monkeypatch, behind, setting):
    sweep, _, github = make(lane, run=False, auto_merge=True, max_running=0)
    _more_pulls(lane, github, [1811, 1812, 1813, 1814, 1815])
    first = published_pass(lane, github=github)
    following = published_pass(lane, github._pr(1812), github)
    for target in (first, following):
        green(github, target.head_sha)
    if behind:
        github.states[1810] = {"mergeable_state": "behind"}
    github.states[1813] = {"mergeable_state": "behind"}
    github._pr(1815)["draft"] = True
    reads, rechecked = [], []
    read_pr = github.pr

    def read_gate():
        reads.append(None)
        if len(reads) != 2:
            return False
        _assert_review_write_locks_held(lane, first.pr_number, first.head_sha)
        github.states[1811] = {"auto_merge": True}  # 等待审查的 PR 在计划之后挂上。
        github.states[1814] = {"auto_merge": True}
        if setting == "unreadable":
            raise OSError("仓库设置不可读")
        return True

    def read(number):
        if len(reads) >= 2:
            rechecked.append(number)
            if number == 1813:
                raise OSError("PR 状态不可读")
        return read_pr(number)

    monkeypatch.setattr(github, "allow_auto_merge", read_gate)
    monkeypatch.setattr(github, "pr", read)
    actions = sweep.tick()

    assert len(reads) == 2 and rechecked == [1811, 1812, 1813, 1814]
    assert github.calls == [("disable", n) for n in (1810, 1811, 1813, 1814)]
    assert "native-auto-merge-enabled" in [a["action"] for a in actions]
    assert "evidence-insufficient" in acts(actions, 1810)
    assert "waiting" in acts(actions, 1812) and "merged" not in acts(actions, 1812)
    assert [a["pr"] for a in actions if a.get("auto_merge_withdrawn")] == [1810, 1811, 1813, 1814]


@pytest.mark.parametrize("fault", ["复读超时", "撤销超时"])
@pytest.mark.parametrize("setting", ["enabled", "unreadable"])
def test_locked_native_gate_peer_timeout_uses_fail_closed_or_stops_withdrawal(lane, monkeypatch, fault, setting):
    sweep, _, github = make(lane, run=False, auto_merge=True, max_running=0)
    _more_pulls(lane, github, [1811, 1812])
    github.states[1810] = {"mergeable_state": "behind"}
    github.files[1812] = [{"filename": "rust/src/trading/order.rs"}]
    read_pr, disable = github.pr, github.disable_auto_merge
    reads, rechecked = [], []
    timeout = SourceUnreadable(fault, subprocess.TimeoutExpired(["gh"], 1))

    def read_gate():
        reads.append(None)
        if len(reads) != 2:
            return False
        assert all(not read_pr(n)["auto_merge"] for n in (1811, 1812))
        for n in (1811, 1812):  # 计划读到的旧 False 不能再作为未挂载的凭据。
            github.states[n] = {"auto_merge": True}
        if setting == "unreadable":
            raise OSError("仓库设置不可读")
        return True

    def read(number):
        if len(reads) == 2:
            rechecked.append(number)
            if number == 1811 and fault == "复读超时":
                raise timeout
        return read_pr(number)

    def withdraw(number):
        disable(number)
        if number == 1811 and fault == "撤销超时":
            raise timeout

    monkeypatch.setattr(github, "allow_auto_merge", read_gate)
    monkeypatch.setattr(github, "pr", read)
    monkeypatch.setattr(github, "disable_auto_merge", withdraw)
    with pytest.raises(SourceUnreadable) as caught:
        sweep.tick()
    assert caught.value is timeout and rechecked == [1811]
    actions = caught.value.actions
    assert "native-auto-merge-enabled" in [a["action"] for a in actions]
    if fault == "复读超时":
        assert github.calls == [("disable", n) for n in (1810, 1811, 1812)]
        assert acts(actions, 1812)[-1] == "fail-closed-withdraw"
    else:
        assert github.calls == [("disable", n) for n in (1810, 1811)]
        record = next(a for a in actions if a["action"] == "native-auto-merge-withdraw")
        assert record["pr"] == 1811 and record["auto_merge_withdrawn"] is False
        assert record["withdraw_error"] == str(timeout)


def test_planned_withdraw_timeout_does_not_retry_or_withdraw_other_pulls(lane, monkeypatch):
    sweep, _, github = make(lane, run=False, auto_merge=True, max_running=0)
    _more_pulls(lane, github, [1811])
    for number in (1810, 1811):
        github.states[number] = {"auto_merge": True}
        github.files[number] = [{"filename": "rust/src/trading/order.rs"}]
    disable = github.disable_auto_merge
    timeout = SourceUnreadable("disable_auto_merge", TimeoutError())

    def withdraw(number):
        disable(number)
        raise timeout

    monkeypatch.setattr(github, "disable_auto_merge", withdraw)
    with pytest.raises(SourceUnreadable) as caught:
        sweep.tick()

    assert caught.value is timeout and timeout.withdrawal_timed_out
    assert github.calls == [("disable", 1810)]
    assert acts(timeout.actions, 1810)[-1] == "write-unknown"


@pytest.mark.parametrize("command", _MIGRATE_COMMANDS)
def test_migrate_stale_prevents_duplicate_dispatch(lane, command):
    sweep, host, _ = make(lane, run=False)
    pr = lane.gateway.pr
    host.rows.append((4999, 1, "S", command.format(pr=pr["number"])))
    assert acts(sweep.tick()) == ["running"] and not host.spawned


def _detached_supervisor(lane, target, slot, *, pid_only):
    worker = lane.state_root / "runs" / target.key / slot
    launch = {**{key: getattr(target, key) for key in review._TARGET_RECEIPT_FIELDS},
              "launch_id": "本次派发", "model": review._slot_model(slot)}
    review._save(worker / "launch.json", launch)
    if pid_only:
        review._save(worker / "supervisor.json", {**launch, "process_pid": 4200})
    command = "node" if pid_only else f"node supervisor --output-dir {worker}"
    return worker, launch, (4200, 4200, "S", command)


@pytest.mark.parametrize(("slot", "evidence"), [
    (review._verifier_slot(), "命令行"), (review._verifier_slot(), "绑定PID"),
    (MODELS[0], "命令行"), (MODELS[0], "绑定PID"), ("retired-reviewer", "绑定PID"),
    (review._verifier_slot(), "槽位丢失"), (MODELS[0], "槽位丢失"), ("retired-reviewer", "槽位丢失"),
    ("verifier-retired", "槽位丢失"), (MODELS[0], "仅派发登记"),
])
@pytest.mark.parametrize("stage", ["计划", "远端读取前", "写请求前"])
@pytest.mark.parametrize("behind", [False, True], ids=["合入", "追平"])
def test_detached_supervisor_blocks_plan_and_locked_write(lane, monkeypatch, slot, evidence, stage, behind):
    sweep, host, github = make(lane, run=False, auto_merge=True)
    pr = lane.gateway.pr
    number, head = pr["number"], pr["head"]["sha"]
    target = lane.target(number, 1) if behind else published_pass(lane, github=github)
    green(github, head)
    if behind:
        github.states[number] = {"mergeable_state": "behind"}
    plan_one, read_status = sweep._plan_one, github.review_status
    reads = []

    def activate():
        if evidence == "槽位丢失":
            worker = lane.state_root / "runs" / target.key / slot
            if worker.exists():
                shutil.rmtree(worker)
            host.rows.append((4200, 4200, "S", f"node supervisor --output-dir {worker}"))
        else:
            worker, _, row = _detached_supervisor(lane, target, slot, pid_only=evidence == "绑定PID")
            (worker / "receipt.json").unlink(missing_ok=True)
            if evidence != "仅派发登记":
                host.rows.append(row)

    def plan(*args, **kwargs):
        result = plan_one(*args, **kwargs)
        if stage == "远端读取前":
            activate()
        return result

    def status(sha, app_id):
        reads.append(sha)
        if stage == "写请求前" and len(reads) == 2:
            _assert_review_write_locks_held(lane, number, head)
            activate()
        return read_status(sha, app_id)

    if stage == "计划":
        activate()
    monkeypatch.setattr(sweep, "_plan_one", plan)
    monkeypatch.setattr(github, "review_status", status)
    actions = sweep.merge_actions([pr], {number: github.pr(number)})
    assert acts(actions, number) == ["behind-waiting" if behind else "waiting"] and not github.calls
    assert sweep._supervisor_activity(number, head, host.rows) == ("blocked" if evidence == "仅派发登记" else "live")
    # 存活监督阻止写入，但仍要核对绑定 App 的状态，才能确定正在等审查的 PR 是否占队首。
    plan_read = stage != "计划" or evidence != "仅派发登记"
    assert len(reads) == int(plan_read) + int(stage == "写请求前")
    if stage == "计划":
        if evidence == "仅派发登记":
            assert actions[0]["queue_head"] is False
        elif behind:
            assert actions[0]["reviewing"] is True
        else:
            assert actions[0]["review_contract"] == "审查仍在进行"


@pytest.mark.parametrize("behind", [False, True], ids=["合入", "追平"])
def test_published_pass_with_unbound_receipt_blocks_write(lane, behind):
    sweep, host, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane, github=github)
    number, head = target.pr_number, target.head_sha
    green(github, head)
    if behind:
        github.states[number] = {"mergeable_state": "behind"}
    worker = lane.state_root / "runs" / target.key / MODELS[0]
    pulls = github.open_pulls()
    state = github.pr(number)
    assert sweep._supervisor_activity(number, head, host.rows) == "none"
    sweep.merge_actions(pulls, {number: state})
    assert github.calls == [("update" if behind else "merge", number, head)]
    github.calls.clear()

    for name in ("launch.json", "process.json", "supervisor.json"):
        (worker / name).unlink(missing_ok=True)
    assert (worker / "receipt.json").is_file()
    assert sweep._supervisor_activity(number, head, host.rows) == "blocked"
    actions = sweep.merge_actions(pulls, {number: state})
    assert acts(actions, number) == ["behind-waiting" if behind else "waiting"] and not github.calls


def test_detached_supervisor_does_not_prevent_resume_review(lane):
    sweep, host, github = make(lane, run=False, auto_merge=True)
    pr = lane.gateway.pr
    number, head = pr["number"], pr["head"]["sha"]
    target = lane.target(number, 1)
    _, _, row = _detached_supervisor(lane, target, review._verifier_slot(), pid_only=True)
    host.rows.append(row)
    green(github, head, **{review.CONTEXT: "pending"})
    actions = sweep.tick()
    assert acts(actions) == ["resume-review", "waiting"] and actions[-1]["review_contract"] == "审查仍在进行"
    assert host.spawned == [(number, target.attempt, head)] and not github.calls


@pytest.mark.parametrize("exited", ["空进程表", "僵尸", "宿主补记缺失回执", "宿主绑定启动失败"])
def test_interrupted_run_with_dead_supervisor_can_catch_up(lane, exited):
    sweep, host, github = make(lane, run=False, auto_merge=True)
    pr = lane.gateway.pr
    number, head = pr["number"], pr["head"]["sha"]
    target = lane.target(number, 1)
    worker, launch, row = _detached_supervisor(lane, target, MODELS[0], pid_only=True)
    if exited == "僵尸":
        host.rows.append((*row[:2], "Z", f"node --output-dir {worker}"))
    elif exited == "宿主补记缺失回执":
        review._save(worker / "receipt.json", {
            **launch, "status": "failed", "failure_reason": "SupervisorExitedWithoutReceipt",
        })
        host.rows.append(row)
    elif exited == "宿主绑定启动失败":
        review._save(worker / "receipt.json", {
            **launch, "status": "failed", "phase": "launch", "failure_reason": "无法读取 checkout",
            "container_closed": True, "host_observed_exit": True,
        })
        host.rows.append(row)
    github.states[number] = {"mergeable_state": "behind"}
    assert acts(sweep.merge_actions([pr], {number: github.pr(number)})) == ["update-branch"]
    assert github.calls == [("update", number, head)]


def test_confirmed_supervisor_not_started_allows_catch_up(lane):
    sweep, host, github = make(lane, run=False, auto_merge=True)
    target = lane.target(1810, 1)
    worker, launch, _ = _detached_supervisor(lane, target, MODELS[0], pid_only=False)
    review._save(worker / "receipt.json", {**launch, "status": "failed", "failure_reason": "SupervisorNotStarted"})
    number, head = target.pr_number, target.head_sha
    github.states[number] = {"mergeable_state": "behind"}
    assert sweep._supervisor_activity(number, head, host.rows) == "none"
    assert acts(sweep.merge_actions([lane.gateway.pr], {number: github.pr(number)})) == ["update-branch"]
    assert github.calls == [("update", number, head)]


@pytest.mark.parametrize("behind", [False, True], ids=["合入", "追平"])
def test_retired_verifier_and_early_registration_survive_model_switch(lane, monkeypatch, behind):
    sweep, host, github = make(lane, run=False, auto_merge=True)
    number = lane.gateway.pr["number"]
    with monkeypatch.context() as old:
        old.setattr(review, "POLICY", "external-pr-v1")
        old_target = lane.target(number, 1)
    folder = lane.state_root / "runs" / old_target.key
    old_target = replace(old_target, review_contract="", patch_id="", reuse_planned=False)
    raw = asdict(old_target)
    for field in ("review_contract", "patch_id", "reuse_planned"):
        del raw[field]
    review._save(folder / "target.json", raw)
    head = old_target.head_sha
    publication = {"id": 1000, "sha": head, "state": "failure",
                   "description": review._status_description(old_target, "failure")}
    review._save(folder / "outcome.json", {"run_id": old_target.run_id, "target": raw,
                                          "verdict": "BLOCK", "state": "failure", "publication": publication})
    monkeypatch.setattr(review, "VERIFIER_MODEL", "grok-next")
    monkeypatch.setattr(review, "REVIEW_CONTRACT", _external_review._contract(review.POLICY, review.MODELS))
    worker = folder / "verifier-grok-4.7"
    launch = {**{key: getattr(old_target, key) for key in review._TARGET_RECEIPT_FIELDS},
              "launch_id": "旧核实器派发", "model": "grok-4.7"}
    review._save(worker / "launch.json", launch)
    review._save(worker / "supervisor.json", {**launch, "process_pid": 4200})
    review._save(worker / "receipt.json", {**launch, "status": "completed"})

    if behind:
        github.states[number] = {"mergeable_state": "behind"}
        github.checks_by_head[head] = {review.CONTEXT: "pending"}
        github.review_statuses[head] = {"state": "pending", "sha": head}
    else:
        current = lane.review_pr(number, 2)
        assert current["verdict"] == "PASS" and current["publication"]["state"] == "success"
        green(github, head)

    host.rows.append((4200, 4200, "S", f"node supervisor --output-dir {worker}"))
    assert sweep._supervisor_activity(number, head, host.rows) == "live"
    assert acts(sweep.merge_actions([lane.gateway.pr], {number: github.pr(number)})) == [
        "behind-waiting" if behind else "waiting"]
    assert not github.calls

    host.rows.clear()
    assert sweep._supervisor_activity(number, head, host.rows) == "none"
    assert acts(sweep.merge_actions([lane.gateway.pr], {number: github.pr(number)})) == [
        "update-branch" if behind else "merged"]
    assert github.calls == [("update" if behind else "merge", number, head)]


def test_finalized_pass_with_receipt_ignores_reused_pid(lane):
    sweep, host, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane, github=github)
    number, head = target.pr_number, target.head_sha
    worker, launch, row = _detached_supervisor(lane, target, review._verifier_slot(), pid_only=True)
    review._save(worker / "receipt.json", {**launch, "status": "completed"})
    host.rows.append(row)
    green(github, head)
    assert acts(sweep.merge_actions([lane.gateway.pr], {number: github.pr(number)})) == ["merged"]
    assert github.calls == [("merge", number, head)]


@pytest.mark.parametrize(("stale_from", "real_supervisor", "receipt", "may_update"), [
    ("PASS", False, True, True),
    ("BLOCK", False, True, True),
    ("FAILED", False, True, True),
    ("PASS", True, True, False),
    ("PASS", False, False, False),
    (None, False, True, False),
])
def test_unpublished_stale_allows_catchup_only_after_supervisor_exit(
        lane, stale_from, real_supervisor, receipt, may_update):
    sweep, host, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane)
    number, head = target.pr_number, target.head_sha
    path = lane.state_root / "runs" / target.key / "outcome.json"
    outcome = review._read(path)
    outcome.pop("publication")
    outcome["verdict"] = "STALE"
    if stale_from is not None:
        outcome["stale_from_verdict"] = stale_from
        outcome["state"] = {"PASS": "success", "BLOCK": "failure", "FAILED": "error"}[stale_from]
    else:
        outcome.pop("state")
    if stale_from == "BLOCK":
        _damage_saved_pass_round(outcome, "核实成立")
        _, _, decision, _ = review._adjudicate_round(
            [review.ReviewOutcome(**record) for record in outcome["reviews"]],
            review.ReviewOutcome(**outcome["verifier"]),
        )
        assert decision is not None and decision.verdict == "BLOCK"
        outcome["graded_round"] = review.serialize_graded_round(decision)
        _settled_worker(path.parent, target, review._verifier_slot())
    elif stale_from in (None, "FAILED"):
        outcome["graded_round"] = None
        if stale_from == "FAILED":
            outcome["reviews"][0].update(verdict="FAILED", reason="审阅失败")
    review._save(path, outcome)
    worker, launch, row = _detached_supervisor(lane, target, MODELS[0], pid_only=not real_supervisor)
    receipt_path = worker / "receipt.json"
    if receipt:
        review._save(receipt_path, {**launch, "status": "completed"})
    else:
        receipt_path.unlink()
    host.rows.append(row)
    github.states[number] = {"mergeable_state": "behind"}

    assert sweep._supervisor_activity(number, head, host.rows) == ("none" if may_update else "live")
    assert acts(sweep.merge_actions([lane.gateway.pr], {number: github.pr(number)})) == [
        "update-branch" if may_update else "behind-waiting"]
    assert github.calls == ([("update", number, head)] if may_update else [])


@pytest.mark.parametrize("damage", ["损坏", "身份冲突", "悬空槽位链接"])
@pytest.mark.parametrize("behind", [False, True], ids=["合入", "追平"])
def test_corrupt_supervisor_yields_queue_head(lane, damage, behind):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    _more_pulls(lane, github, [1811])
    target = published_pass(lane, github=github)
    number, head = target.pr_number, target.head_sha
    worker, launch, _ = _detached_supervisor(lane, target, "retired-reviewer", pid_only=True)
    if damage == "损坏":
        (worker / "supervisor.json").write_text("{")
    elif damage == "身份冲突":
        review._save(worker / "supervisor.json", {**launch, "launch_id": "另一轮派发", "process_pid": 4200})
    else:
        worker.with_name("retired-link").symlink_to(worker / "missing")
    green(github, head)
    if behind:
        github.states[number] = {"mergeable_state": "behind"}
    github.states[1811] = {"mergeable_state": "behind"}
    pulls = github.open_pulls()
    actions = sweep.merge_actions(pulls, {p["number"]: github.pr(p["number"]) for p in pulls})
    assert acts(actions, number) == ["behind-waiting" if behind else "waiting"]
    assert actions[0]["queue_head"] is False
    assert github.calls == [("update", 1811, github._pr(1811)["head"]["sha"])]


@pytest.mark.parametrize("slot", [MODELS[0], review._verifier_slot(), "retired-reviewer"], ids=["发现者", "核实器", "退役槽位"])
@pytest.mark.parametrize("behind", [False, True], ids=["合入", "追平"])
@pytest.mark.parametrize("late", [False, True], ids=["计划", "双锁复核"])
def test_missing_registered_slot_yields_queue_and_blocks_write(lane, monkeypatch, slot, behind, late):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    _more_pulls(lane, github, [1811])
    if slot == review._verifier_slot():
        _external_review._modes(lane, **{MODELS[0]: "BLOCK"})
        (lane.state_root / "runs" / "fake-verify").write_text(json.dumps("不成立"))
        result = lane.review_pr(1810)
        assert result["verdict"] == "PASS" and result["verifier"]["verdict"] == "VERIFIED"
        target = ReviewTarget(**result["target"])
    else:
        target = published_pass(lane, github=github)
    number, head = target.pr_number, target.head_sha
    folder = lane.state_root / "runs" / target.key
    if slot == "retired-reviewer":
        outcome = review._read(folder / "outcome.json")
        outcome["dispatched_slots"].append(slot)
        review._save(folder / "outcome.json", outcome)
        _settled_worker(folder, target, slot)
    green(github, head)
    if behind:
        github.states[number] = {"mergeable_state": "behind"}
    github.states[1811] = {"mergeable_state": "behind"}
    pulls = github.open_pulls()
    states = {p["number"]: github.pr(p["number"]) for p in pulls}
    status = github.review_status
    reads = []

    def remove_at_locked_read(sha, app):
        if sha == head:
            reads.append(sha)
            if len(reads) == 2:
                _assert_review_write_locks_held(lane, number, head)
                shutil.rmtree(folder / slot)
        return status(sha, app)

    assert sweep._supervisor_activity(number, head, []) == "none"
    assert slot in review._expected_dispatched_slots(review._read(folder / "outcome.json"))
    if late:
        monkeypatch.setattr(github, "review_status", remove_at_locked_read)
    else:
        shutil.rmtree(folder / slot)

    actions = sweep.merge_actions(pulls, states)
    waiting = "behind-waiting" if behind else "waiting"
    assert acts(actions, number) == [waiting] and actions[0]["queue_head"] is False
    assert not (folder / slot).exists() and not any(call[1] == number for call in github.calls)
    if late:
        assert actions[0]["review_contract"].startswith("追平前复核" if behind else "合入前复核")
        github.calls.clear()
        actions = sweep.merge_actions(pulls, states)
    assert acts(actions, 1811) == ["update-branch"]
    assert github.calls == [("update", 1811, github._pr(1811)["head"]["sha"])]


@pytest.mark.parametrize("behind", [False, True], ids=["合入", "追平"])
@pytest.mark.parametrize("damage", [
    "无损坏", "裁决损坏", "裁决丢失", "裁决身份不符", "裁决未发布", "派发绑定丢失", "回执丢失",
    "监督仍活跃", "来源未登记", "来源重复", "来源同 head", "来源 ID 非法", "终态 journal 丢失", "双锁内终态 journal 丢失",
])
def test_cross_head_reuse_requires_settled_source(lane, env, monkeypatch, behind, damage):
    # 原始 findings 是 JSON 字符串列表，分级裁决另存结构化发现；有效非阻断项也须允许沿用。
    lane.target(1810, 1)
    (lane.state_root / "runs" / "fake-findings").write_text(json.dumps([
        json.dumps({"severity": "细节", "location": "changed-0:1", "category": "正确性", "scenario": "非阻断建议"}),
    ]))
    first = lane.review_pr(1810)
    assert first["graded_round"]["non_blocking"]
    source = ReviewTarget(**first["target"])
    source_folder = lane.state_root / "runs" / source.key
    _external_review._advance_main(lane, env)
    reused = lane.review_pr(1810)
    assert reused["verdict"] == "PASS" and reused["reused_from"]["run_id"] == source.run_id
    target = ReviewTarget(**reused["target"])
    assert source.head_sha != target.head_sha and _external_review._launches(lane) == len(MODELS)
    sweep, host, github = make(lane, run=False, auto_merge=True)
    _more_pulls(lane, github, [1811])
    github.states[1811] = {"mergeable_state": "behind"}
    number, head = target.pr_number, target.head_sha
    folder = lane.state_root / "runs" / target.key
    assert review._expected_dispatched_slots(reused) == set()
    path = source_folder / "outcome.json"
    worker = source_folder / MODELS[0]
    if damage == "裁决损坏":
        path.write_text("{")
    elif damage == "裁决丢失":
        path.unlink()
    elif damage == "裁决身份不符":
        review._save(path, {**first, "target": reused["target"]})
    elif damage == "裁决未发布":
        first.pop("publication")
        (source_folder / "effects" / "status-success.json").unlink()
        review._save(path, first)
    elif damage == "终态 journal 丢失":
        (source_folder / "effects" / "status-success.json").unlink()
    elif damage == "派发绑定丢失":
        for name in ("launch.json", "process.json", "supervisor.json"):
            (worker / name).unlink(missing_ok=True)
    elif damage == "回执丢失":
        (worker / "receipt.json").unlink()
    elif damage == "监督仍活跃":
        host.rows.append((4201, 4201, "S", f"node supervisor --output-dir {worker}"))
    elif damage == "来源未登记":
        shutil.rmtree(source_folder)
    elif damage in ("来源重复", "来源同 head"):
        extra = replace(source, attempt=2, head_sha=head if damage == "来源同 head" else source.head_sha)
        if damage == "来源同 head":
            shutil.rmtree(source_folder)
        review._save(folder.parent / extra.key / "target.json", asdict(extra))
    elif damage == "来源 ID 非法":
        review._save(folder / "outcome.json", {**reused, "reused_from": {"run_id": "非法 ID"}})

    green(github, head)
    if behind:
        github.states[number] = {"mergeable_state": "behind"}
    healthy = damage == "无损坏"
    late = damage == "双锁内终态 journal 丢失"
    expected = "none" if healthy or late else "live" if damage == "监督仍活跃" else "blocked"
    assert sweep._supervisor_activity(number, head, host.rows) == expected
    pulls = github.open_pulls()
    states = {pr["number"]: github.pr(pr["number"]) for pr in pulls}
    if late:
        status = github.review_status
        reads = []

        def remove_at_locked_read(sha, app):
            if sha == head:
                reads.append(sha)
                if len(reads) == 2:
                    _assert_review_write_locks_held(lane, number, head)
                    (source_folder / "effects" / "status-success.json").unlink()
            return status(sha, app)

        monkeypatch.setattr(github, "review_status", remove_at_locked_read)

    actions = sweep.merge_actions(pulls, states)
    if late:
        assert len(reads) == 2
        assert not any(call[1] == number for call in github.calls)
        assert next(a for a in actions if a.get("pr") == number)["review_contract"].startswith(
            "追平前复核" if behind else "合入前复核")
        assert sweep._supervisor_activity(number, head, host.rows) == "blocked"
        github.calls.clear()
        actions = sweep.merge_actions(pulls, states)
    if healthy:
        assert acts(actions, number) == ["update-branch" if behind else "merged"]
        assert github.calls == [("update" if behind else "merge", number, head)]
    else:
        assert acts(actions, number) == ["behind-waiting" if behind else "waiting"]
        assert next(a for a in actions if a.get("pr") == number)["queue_head"] is False
        assert acts(actions, 1811) == ["update-branch"]
        assert github.calls == [("update", 1811, github.pr(1811)["head"])]


@pytest.mark.parametrize("behind", [False, True], ids=["合入", "追平"])
@pytest.mark.parametrize(("damage", "late"), [
    ("publication", False), ("publication", True), ("publication.id type", False), ("reviews", False), ("patch_id", False),
    ("head_sha", False), ("base_sha", False), ("merge_base_sha", False), ("graded_round", False),
    ("admission.controller_code_head", False), ("admission.image_id", False), ("admission.isolation_contract", False),
    ("launch.json", False), ("events.jsonl", True), ("session.jsonl", False), ("receipt.json", False),
    ("missing digests", False), ("extra slot", False),
    ("failed", True), ("cancelled", False), ("exit_code", False), ("turn_completed", False),
    ("session_id", False), ("container_id", False), ("result.status", False), ("result.summary", False),
    ("result.findings", False),
])
def test_reused_pass_rechecks_source_binding_and_evidence(lane, monkeypatch, damage, late, behind):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane, github=github, reused=True)
    number, head = target.pr_number, target.head_sha
    green(github, head)
    if behind:
        github.states[number] = {"mergeable_state": "behind"}
    runs = lane.state_root / "runs"
    path = runs / target.key / "outcome.json"
    outcome = review._read(path)
    binding = outcome["reused_from"]
    source_dir = next(p.parent for p in runs.glob("*/target.json") if review._read(p)["run_id"] == binding["run_id"])
    source_path = source_dir / "outcome.json"
    worker = source_dir / MODELS[0]

    def change_evidence():
        if damage in binding:
            if damage == "publication":
                binding["publication"]["id"] += 1
            else:
                del binding[damage]
            review._save(path, outcome)
        elif damage == "publication.id type":
            binding["publication"]["id"] = float(binding["publication"]["id"])
            review._save(path, outcome)
        elif damage == "graded_round":
            findings = review.parse_finder_findings(MODELS[0], "PASS", [
                '{"severity":"细节","location":"changed-0:1","category":"正确性","scenario":"仅用于对账"}',
            ])
            decision = review.evaluate_round(review.SINGLE_ROUND, review.merge_and_dedupe_findings([findings]), {})
            review._save(path, {**outcome, "graded_round": review.serialize_graded_round(decision)})
        elif damage.startswith("admission."):
            field = damage.split(".")[1]
            binding["admission"][field] = {"controller_code_head": "f" * 40, "image_id": "sha256:" + "2" * 64,
                                           "isolation_contract": "invalid"}[field]
            review._save(path, outcome)
        elif damage in review._EVIDENCE_FILES:
            file = worker / damage
            file.write_bytes(file.read_bytes() + b"\n")
        else:
            source = review._read(source_path)
            if damage == "missing digests":
                del source["worker_digests"]
            else:
                receipt_path = worker / "receipt.json"
                receipt = review._read(receipt_path)
                if damage == "extra slot":
                    source_target = ReviewTarget(**source["target"])
                    _settled_worker(source_dir, source_target, review._verifier_slot())
                elif damage.startswith("result."):
                    field = damage.split(".")[1]
                    receipt["result"][field] = {
                        "status": "blocked", "summary": "VERDICT: BLOCK",
                        "findings": ['{"severity":"细节","location":"changed-0:1","category":"正确性","scenario":"非原裁决"}'],
                    }[field]
                elif damage in ("failed", "cancelled"):
                    receipt["status"] = damage
                else:
                    receipt[damage] = {"exit_code": 1, "turn_completed": False, "session_id": "other-session",
                                       "container_id": "a" * 12}[damage]
                review._save(receipt_path, receipt)
                # 摘要一致也不能采信失败、取消或与 PASS 矛盾的逐位回执。
                source["worker_digests"] = lane._worker_digests(source_dir, set(MODELS))
            review._save(source_path, source)

    assert sweep._supervisor_activity(number, head, []) == "none"
    reads = []
    if late:
        status = github.review_status

        def locked_read(sha, app_id):
            reads.append(sha)
            if len(reads) == 2:
                _assert_review_write_locks_held(lane, number, head)
                change_evidence()
            return status(sha, app_id)

        monkeypatch.setattr(github, "review_status", locked_read)
    else:
        change_evidence()
    actions = sweep.merge_actions(github.open_pulls(), {number: github.pr(number)})
    assert acts(actions) == (["behind-waiting"] if behind else ["waiting"]) and not github.calls
    assert sweep._supervisor_activity(number, head, []) == "blocked"
    if late:
        assert reads == [head, head] and "前复核" in actions[0]["review_contract"]
    else:
        assert actions[0]["queue_head"] is False


@pytest.mark.parametrize("bad_outcome", ["空对象", "非对象", "其他 run"])
def test_latest_outcome_must_match_its_registration(lane, bad_outcome):
    sweep, _, _ = make(lane, run=False)
    target = lane.target(1810, 1)
    assert sweep._supervisor_activity(target.pr_number, target.head_sha, []) == "none"
    path = lane.state_root / "runs" / target.key / "outcome.json"
    if bad_outcome == "非对象":
        path.write_text("[]")
    else:
        review._save(path, {} if bad_outcome == "空对象" else {"run_id": str(uuid.uuid4()), "target": asdict(target)})
    assert sweep._supervisor_activity(target.pr_number, target.head_sha, []) == "blocked"
    assert not sweep._can_update_branch(target.pr_number, target.head_sha, None)


@pytest.mark.parametrize(("during", "behind"), [
    ("checks", False), ("review_status", False), ("review_status", True),
])
@pytest.mark.parametrize("command", ["python -m pilot1742.external_review review-pr --pr {pr}", *_MIGRATE_COMMANDS])
def test_manual_review_started_during_locked_remote_read_blocks_write(lane, monkeypatch, during, behind, command):
    sweep, host, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane, github=github)
    number, head = target.pr_number, target.head_sha
    green(github, head)
    if behind:
        github.states[number] = {"mergeable_state": "behind"}

    read = getattr(github, during)
    # 此处计划阶段先读一次，双锁内才模拟新审查启动。
    write_read = 2
    reads = []

    def start_review_on_read(*args):
        reads.append(args[0])
        if len(reads) == write_read:
            _assert_review_write_locks_held(lane, number, head)
            host.rows.append((4999, 1, "S", command.format(pr=number)))
            assert len(lane.status(number)) == 1
        return read(*args)

    monkeypatch.setattr(github, during, start_review_on_read)
    actions = sweep.merge_actions(github.open_pulls(), {number: github.pr(number)})
    assert reads == [head] * write_read
    assert acts(actions, number) == ["behind-waiting" if behind else "waiting"]
    assert not github.calls


@pytest.mark.parametrize(("check", "state"), [
    ("DevSkim", "failure"), ("DevSkim", "pending"), ("ci-ok", "failure"),
    (review.CONTEXT, "failure"), (None, None),
])
def test_merge_rereads_all_checks_under_both_locks(lane, monkeypatch, check, state):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    _more_pulls(lane, github, [1811])
    target = published_pass(lane, github=github)
    other = published_pass(lane, github._pr(1811), github)
    for run in (target, other):
        green(github, run.head_sha)
    number, head = target.pr_number, target.head_sha
    checks = github.checks
    reads = []

    def read_checks(sha, bindings):
        current = checks(sha, bindings)
        assert set(bindings) == set(module.MERGE_CHECKS)
        if sha == head:
            reads.append(sha)
            if len(reads) == 2:
                _assert_review_write_locks_held(lane, number, sha)
                if check is None:
                    raise SourceUnreadable("检查", TimeoutError("合入前重读检查超时"))
                return {**current, check: state}
        return current

    monkeypatch.setattr(github, "checks", read_checks)
    pulls = github.open_pulls()
    states = {pull["number"]: github.pr(pull["number"]) for pull in pulls}
    out = []
    if check is None:
        with pytest.raises(SourceUnreadable, match="合入前重读检查超时"):
            sweep.merge_actions(pulls, states, out=out)
        assert acts(out, number) == ["evidence-insufficient"]
        assert out[-1]["auto_merge_withdrawn"]
        assert acts(out, other.pr_number) == [] and github.calls == [("disable", number)]
    else:
        sweep.merge_actions(pulls, states, out=out)
        assert acts(out, number) == ["waiting"]
        assert acts(out, other.pr_number) == ["merged"]
        assert github.calls == [("merge", other.pr_number, other.head_sha)]
    assert reads == [head, head]


@pytest.mark.parametrize("kind", ["PR 登记", "head 状态"])
@pytest.mark.parametrize("behind", [False, True], ids=["合入", "追平"])
def test_merge_or_update_skips_locked_pr_and_continues_with_next(lane, kind, behind):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane, github=github)
    number, head = target.pr_number, target.head_sha
    green(github, head)
    if behind:
        github.states[number] = {"mergeable_state": "behind"}
    _more_pulls(lane, github, [1811])
    other = published_pass(lane, github._pr(1811), github)
    green(github, other.head_sha)
    program = """
import fcntl
import select
import sys
from contextlib import contextmanager
from pathlib import Path
from pilot1742.external_review import REPOSITORY_ID, head_status

@contextmanager
def pr_lock(root, number):
    path = root / "pr-locks" / f"p{number}.lock"
    path.parent.mkdir()
    with path.open("wb") as fd:
        fcntl.flock(fd, fcntl.LOCK_EX)
        yield

root = Path(sys.argv[1])
lock = (pr_lock(root, sys.argv[3]) if sys.argv[4] == "PR 登记"
        else head_status(root / "status-locks", REPOSITORY_ID, sys.argv[2]))
with lock:
    print("已持锁", flush=True)
    select.select([sys.stdin], [], [], 5)
"""
    pilot = str(review.__file__.rsplit("/pilot1742/", 1)[0])
    child = subprocess.Popen([sys.executable, "-c", program, str(lane.state_root), head, str(number), kind],
                             cwd=pilot, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    try:
        assert child.stdout.readline().strip() == "已持锁"
        actions = sweep.tick()
        assert child.poll() is None
        waiting_action = "behind-waiting" if behind else "waiting"
        assert acts(actions) == ["done", waiting_action]
        assert acts(actions, other.pr_number) == ["done", "merged"]
        waiting = next(a for a in actions if a["pr"] == number and a["action"] == waiting_action)
        assert waiting["review_contract"] == "PR 登记锁或 head 状态锁正被占用"
        assert github.calls == [("merge", other.pr_number, other.head_sha)]
    finally:
        child.stdin.close()
        assert child.wait(timeout=10) == 0
        child.stdout.close()
    github.extra_pulls.clear()
    assert acts(sweep.tick()) == ["done", "update-branch" if behind else "merged"]
    assert github.calls[-1] == ("update" if behind else "merge", number, head)


@pytest.mark.parametrize(("field", "value"), [
    ("graded_round", {"verdict": "BLOCK"}),
    ("graded_round", None),
    ("graded_round", []),
    ("reviews", [{"verdict": "FAILED"}]),
    ("verifier", {"verdict": "FAILED"}),
], ids=["分级否决", "分级空值", "分级非对象", "发现者失败", "核实器失败"])
def test_merge_rejects_inconsistent_pass(lane, field, value):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane, github=github)
    head = target.head_sha
    path = lane.state_root / "runs" / target.key / "outcome.json"
    review._save(path, {**review._read(path), field: value})
    green(github, head)
    assert not sweep._current_contract_passed(target.pr_number, head, github.review_status(head, 5664795))
    assert acts(sweep.tick()) == ["needs-reconcile", "waiting"] and not github.calls


def _damage_saved_pass_round(outcome, fault):
    if fault == "裁决缺失":
        del outcome["graded_round"]
    elif fault == "裁决为空":
        outcome["graded_round"] = None
    elif fault == "裁决字段损坏":
        outcome["graded_round"]["verified"] = []
    elif fault == "发现者清单缺失":
        del outcome["reviews"]
    elif fault == "发现者清单为空":
        outcome["reviews"] = []
    elif fault.startswith("沿用"):
        if fault == "沿用带发现者":
            outcome["reviews"] = [{}]
        elif fault == "沿用带核实器":
            outcome["verifier"] = {}
        elif fault == "沿用带分级核实结论":
            outcome["graded_round"]["verified"] = {
                "F1": {"finding_id": "F1", "status": "不成立", "evidence": "源码核对"},
            }
            assert module.normalize_graded_round(outcome["graded_round"], "PASS") == outcome["graded_round"]
    else:
        row = outcome["reviews"][0]
        row["findings"] = [json.dumps({"severity": "重要" if fault != "分级细节不符" else "细节",
                                      "location": "changed-0:1", "category": "正确性", "scenario": "状态不一致"})]
        if fault != "分级细节不符":
            row["verdict"] = "BLOCK"
        if fault in ("有确认成立的重要发现", "核实成立"):
            outcome["verifier"] = {"model": review.VERIFIER_MODEL, "verdict": "VERIFIED", "session_id": "verify",
                                   "reason": "VERDICT: VERIFIED", "container_id": "a" * 12,
                                   "findings": [json.dumps({"finding_id": "F1", "status": "成立", "evidence": "源码核对"})]}
        if fault == "有确认成立的重要发现":
            _, _, decision, _ = review._adjudicate_round(
                [review.ReviewOutcome(**record) for record in outcome["reviews"]],
                review.ReviewOutcome(**outcome["verifier"]),
            )
            assert decision is not None and decision.verdict == "BLOCK"
            forged_pass = review.serialize_graded_round(decision)
            forged_pass.update(verdict="PASS", description=outcome["graded_round"]["description"])
            outcome["graded_round"] = forged_pass
            # 保存的发现者结论可重算为 PASS，只有分级裁决声称重要发现成立。
            outcome["verifier"] = None
            row.update(verdict="PASS", findings=[])


@pytest.mark.parametrize("fault", ["裁决缺失", "发现者清单缺失", "发现者清单为空", "有确认成立的重要发现",
                                  "无核实器", "核实成立", "分级细节不符",
                                  "沿用带发现者", "沿用带核实器", "沿用带分级核实结论"])
def test_merge_rejects_pass_without_matching_round_evidence(lane, fault):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane, github=github, reused=fault.startswith("沿用"))
    head = target.head_sha
    path = lane.state_root / "runs" / target.key / "outcome.json"
    outcome = review._read(path)
    _damage_saved_pass_round(outcome, fault)
    review._save(path, outcome)
    green(github, head)
    assert not sweep._current_contract_passed(target.pr_number, head, github.review_status(head, 5664795))
    assert acts(sweep.tick()) == ["needs-reconcile", "waiting"] and not github.calls


@pytest.mark.parametrize("stale", [False, True], ids=["已发布PASS", "已发布PASS后转STALE"])
@pytest.mark.parametrize("fault", ["裁决缺失", "裁决为空", "裁决字段损坏", "有确认成立的重要发现", "分级细节不符",
                                  "沿用带分级核实结论", "正常双审", "正常沿用"])
def test_update_requires_same_graded_pass_evidence_in_plan_and_under_both_locks(lane, monkeypatch, stale, fault):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane, github=github, reused="沿用" in fault)
    number, head = target.pr_number, target.head_sha
    path = lane.state_root / "runs" / target.key / "outcome.json"
    valid = review._read(path)
    if stale:
        valid.update(verdict="STALE", stale_from_verdict="PASS")
        # 同 base 待认领终态不追平；在旧 base 上核验 STALE 的分级 PASS。
        _advance_main_mid_flight(lane)
    review._save(path, valid)
    green(github, head)
    github.states[number] = {"mergeable_state": "behind"}
    assert sweep._can_update_branch(number, head, github.review_statuses[head], base=github.pr(number)["base"])
    if fault.startswith("正常"):
        assert acts(sweep.merge_actions([lane.gateway.pr], {number: github.pr(number)})) == ["update-branch"]
        assert github.calls == [("update", number, head)]
        return

    invalid = copy.deepcopy(valid)
    _damage_saved_pass_round(invalid, fault)
    _more_pulls(lane, github, [1811])
    github.states[1811] = {"mergeable_state": "behind"}
    pulls = github.open_pulls()
    states = {pr["number"]: github.pr(pr["number"]) for pr in pulls}
    review._save(path, invalid)
    actions = sweep.merge_actions(pulls, states)
    assert acts(actions, number) == ["behind-waiting"] and actions[0]["queue_head"] is False
    assert acts(actions, 1811) == ["update-branch"]
    assert github.calls == [("update", 1811, github._pr(1811)["head"]["sha"])]

    review._save(path, valid)
    github.calls.clear()
    read_status = github.review_status
    checked = []

    def damage_on_recheck(sha, app_id):
        if sha == head:
            checked.append(sha)
            if len(checked) == 2:
                _assert_review_write_locks_held(lane, number, head)
                review._save(path, invalid)
        return read_status(sha, app_id)

    monkeypatch.setattr(github, "review_status", damage_on_recheck)
    actions = sweep.merge_actions(pulls, states)
    assert checked == [head, head] and not github.calls
    assert acts(actions, number) == ["behind-waiting"] and actions[0]["queue_head"] is False


@pytest.mark.parametrize("damage", [
    {"graded_round": {}}, {"graded_round": None}, {"reviews": []}, {"verdict": []}, {"state": {}},
    {"state": "failure"}, {"state": None}, {"stale_from_verdict": "error"}, {"stale_from_verdict": None},
    {"verdict": "PASS"}, {"verdict": "STALE", "state": None, "stale_from_verdict": None},
    "无分级裁决", "仅保留 success", "仅保留 failure",
])
def test_damaged_unpublished_stale_cannot_claim_queue_or_update_under_locks(lane, monkeypatch, damage):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane)
    number, head = target.pr_number, target.head_sha
    path = lane.state_root / "runs" / target.key / "outcome.json"
    valid = review._read(path)
    del valid["publication"]
    valid.update(verdict="STALE", stale_from_verdict="PASS")
    invalid = copy.deepcopy(valid)
    if isinstance(damage, str):
        del invalid["graded_round"]
        if damage.startswith("仅保留 "):
            del invalid["stale_from_verdict"]
            invalid["state"] = damage.removeprefix("仅保留 ")
    else:
        invalid.update(damage)
    green(github, head, **{review.CONTEXT: "pending"})
    github.review_statuses[head] = {"sha": head, "state": "pending"}
    _more_pulls(lane, github, [1811])
    github.states[number] = github.states[1811] = {"mergeable_state": "behind"}
    pulls = github.open_pulls()
    states = {pr["number"]: github.pr(pr["number"]) for pr in pulls}

    review._save(path, valid)
    assert sweep._can_update_branch(number, head, github.review_statuses[head])
    read_status = github.review_status
    reads = []

    def damage_after_planning(sha, app_id):
        if sha == head:
            reads.append(sha)
            if len(reads) == 2:
                _assert_review_write_locks_held(lane, number, head)
                review._save(path, invalid)
        return read_status(sha, app_id)

    with monkeypatch.context() as scoped:
        scoped.setattr(github, "review_status", damage_after_planning)
        actions = sweep.merge_actions(pulls, states)
    assert reads == [head, head]
    assert not github.calls and acts(actions, number) == ["behind-waiting"]
    assert actions[0]["queue_head"] is False

    actions = sweep.merge_actions(pulls, states)
    assert acts(actions, number) == ["behind-waiting"] and actions[0]["queue_head"] is False
    assert github.calls == [("update", 1811, github._pr(1811)["head"]["sha"])]


@pytest.mark.parametrize("source_verdict", [None, "PASS"])
def test_unpublished_stale_can_catch_up_without_state(lane, source_verdict):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane)
    number, head = target.pr_number, target.head_sha
    path = lane.state_root / "runs" / target.key / "outcome.json"
    saved = review._read(path)
    del saved["state"], saved["publication"]
    saved["verdict"] = "STALE"
    if source_verdict is None:
        del saved["graded_round"]
    else:
        saved["stale_from_verdict"] = source_verdict
    review._save(path, saved)
    github.states[number] = {"mergeable_state": "behind"}
    assert acts(sweep.tick())[-1] == "update-branch"
    assert github.calls == [("update", number, head)]


@pytest.mark.parametrize("midflight", [True, False], ids=["中途失效", "终态明细完整"])
def test_unpublished_stale_without_stale_from_allows_catchup(lane, midflight):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane)
    number, head = target.pr_number, target.head_sha
    path = lane.state_root / "runs" / target.key / "outcome.json"
    outcome = review._read(path)
    del outcome["publication"]
    outcome["verdict"] = "STALE"
    if midflight:
        del outcome["state"], outcome["graded_round"]
    review._save(path, outcome)
    github.states[number] = {"mergeable_state": "behind"}

    assert acts(sweep.merge_actions(github.open_pulls(), {number: github.pr(number)})) == ["update-branch"]
    assert github.calls == [("update", number, head)]


@pytest.mark.parametrize("field", ["model", "verdict", "session_id", "reason", "findings", "container_id"])
@pytest.mark.parametrize("bad", ["缺字段", "类型错误"])
def test_merge_rejects_malformed_saved_finder(lane, field, bad):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane, github=github)
    path = lane.state_root / "runs" / target.key / "outcome.json"
    outcome = review._read(path)
    row = outcome["reviews"][0]
    if bad == "缺字段":
        del row[field]
    else:
        row[field] = [1] if field == "findings" else 1
    review._save(path, outcome)
    assert not sweep._current_contract_passed(target.pr_number, target.head_sha,
                                              github.review_status(target.head_sha, 5664795))


@pytest.mark.parametrize(("row", "field", "value"), [
    (0, "container_id", "cid-0"),
    (1, "container_id", "cid-1"),
    (0, "container_id", "ABCDEF012345"),
    (0, "container_id", "a" * 11),
    (0, "session_id", "bad_session"),
    (0, "session_id", "s" * 101),
    (0, "session_id", "非 ASCII"),
])
def test_invalid_saved_finder_identity_blocks_merge_and_yields_queue_head(lane, row, field, value):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane, github=github)
    number, head = target.pr_number, target.head_sha
    _more_pulls(lane, github, [1811])
    github.states[1811] = {"mergeable_state": "behind"}
    path = lane.state_root / "runs" / target.key / "outcome.json"
    saved = review._read(path)
    green(github, head)
    remote = github.review_statuses[head]
    assert sweep._current_contract_passed(number, head, remote)

    saved["reviews"][row][field] = value
    review._save(path, saved)
    assert not sweep._current_contract_passed(number, head, remote)

    pulls = github.open_pulls()
    actions = sweep.merge_actions(pulls, {pr["number"]: github.pr(pr["number"]) for pr in pulls})
    assert acts(actions, number) == ["waiting"] and actions[0]["queue_head"] is False
    assert acts(actions, 1811) == ["update-branch"]
    assert github.calls == [("update", 1811, github._pr(1811)["head"]["sha"])]


def test_merge_accepts_pass_after_verifier_rejects_important_findings(lane):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    _external_review._modes(lane, **{MODELS[0]: "BLOCK"})
    (lane.state_root / "runs" / "fake-verify").write_text(json.dumps("不成立"))
    result = lane.review_pr(1810)
    assert result["verifier"]["verdict"] == "VERIFIED"
    assert result["graded_round"]["verified"]["F1"]["status"] == "不成立"
    assert "reused_from" not in result
    head = lane.gateway.pr["head"]["sha"]
    green(github, head)
    assert sweep._current_contract_passed(1810, head, github.review_status(head, 5664795))
    assert acts(sweep.tick()) == ["done", "merged"]
    assert github.calls == [("merge", 1810, head)]


@pytest.mark.parametrize("fault", ["旧裁决损坏", "旧登记损坏", "旧登记错放"])
def test_merge_reads_outcome_only_for_latest_relevant_run(lane, fault):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    old = ReviewTarget(**lane.review_pr(1810)["target"])
    folder = lane.state_root / "runs" / old.key
    (folder / "outcome.json").write_text("{")
    (lane.source / "changed-0").write_text("更新候选")
    git(lane.source, "add", "changed-0")
    git(lane.source, "commit", "-qm", "更新候选")
    head = git(lane.source, "rev-parse", "HEAD")
    lane.gateway.pr["head"]["sha"] = head
    result = lane.review_pr(1810)
    assert result["verdict"] == "PASS" and "reused_from" not in result
    green(github, head)
    if fault == "旧登记损坏":
        (folder / "target.json").write_text("{")
    elif fault == "旧登记错放":
        folder.rename(folder.with_name(f"{folder.name}-错放"))
    passed = fault == "旧裁决损坏"
    assert sweep._current_contract_passed(1810, head, github.review_status(head, 5664795)) is passed
    assert acts(sweep.tick())[-1] == ("merged" if passed else "waiting")
    assert github.calls == ([("merge", 1810, head)] if passed else [])


@pytest.mark.parametrize("fault", ["只有状态", "前一轮发布", "远端编号", "远端描述", "远端冻结头", "远端状态",
                                   "无远端记录", "无效沿用来源"])
def test_merge_requires_remote_status_bound_to_latest_publication(lane, fault):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    previous = lane.review_pr(1810)
    latest = lane.review_pr(1810, 2)
    target = ReviewTarget(**latest["target"])
    remote = github.review_status(target.head_sha, 5664795)
    green(github, target.head_sha)
    if fault == "只有状态":
        latest["publication"] = {"state": "success"}
    elif fault == "前一轮发布":
        # 即使本地与远端都读到同一条旧绿灯，也不属于刚登记的 run。
        latest["publication"] = previous["publication"]
        remote = previous["publication"]
    elif fault == "远端编号":
        remote["id"] += 1
    elif fault == "远端描述":
        remote["description"] = previous["publication"]["description"]
    elif fault == "远端冻结头":
        remote["sha"] = "f" * 40
    elif fault == "远端状态":
        remote["state"] = "pending"
    elif fault == "无效沿用来源":
        latest["reused_from"] = {"run_id": ""}
    else:
        remote = None
    github.review_statuses[target.head_sha] = remote
    review._save(lane.state_root / "runs" / target.key / "outcome.json", latest)
    actions = sweep.tick()
    expected = "needs-reconcile" if fault in ("只有状态", "前一轮发布", "无效沿用来源") else "done"
    assert acts(actions) == [expected, "waiting"] and not github.calls
    assert actions[-1]["review_contract"] == "当前审查契约未通过"


def test_merge_accepts_matching_reused_status(lane, env):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    original = lane.review_pr(1810)
    _external_review._advance_main(lane, env)
    reused = lane.review_pr(1810)
    target = ReviewTarget(**reused["target"])
    assert reused["reused_from"]["run_id"] == original["run_id"]
    assert reused["publication"]["description"] == (
        f"run={target.run_id} b={target.base_sha[:12]} h={target.head_sha[:12]} success"
        f" reuse={original['run_id']} p={target.patch_id[7:19]}"
    )
    green(github, target.head_sha)
    assert acts(sweep.tick()) == ["done", "merged"]
    assert github.calls == [("merge", 1810, target.head_sha)]


def test_misfiled_other_head_cannot_hide_latest_run(lane):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    first = published_pass(lane, github=github)
    second = lane.target(first.pr_number, 2)
    folder = lane.state_root / "runs" / second.key
    review._save(folder / "target.json", {**asdict(second), "head_sha": "f" * 40})
    green(github, first.head_sha)
    assert not sweep._current_contract_passed(first.pr_number, first.head_sha,
                                               github.review_status(first.head_sha, 5664795))
    assert acts(sweep.tick())[-1] == "waiting" and not github.calls


@pytest.mark.parametrize("action", ["review", "publish"])
def test_decide_resumes_latest_run_instead_of_older_published_pass(lane, action):
    published_pass(lane)
    if action == "review":
        target = lane.target(1810, 2)
    else:
        target = published_pass(lane, attempt=2)
        path = lane.state_root / "runs" / target.key / "outcome.json"
        saved = review._read(path)
        saved.pop("publication")
        review._save(path, saved)
    sweep, host, _ = make(lane, run=False)
    decision, record = sweep.decide(lane.gateway.pr, set(), 0, False)
    assert decision == f"resume-{action}" and record["attempt"] == 2
    assert host.spawned == [(1810, 2, target.head_sha)]
    assert host.bindings == [(target.base_sha, target.run_id)]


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


def test_review_only_sweep_uses_new_base_for_same_head(lane):
    """仅派审的巡检不读落后状态；同一 head 的旧 base 终态不能代替新 base 审查。"""
    sweep, host, _ = make(lane)
    assert acts(sweep.tick()) == ["launch"]
    _advance_main_mid_flight(lane)
    assert acts(sweep.tick()) == ["launch"]
    assert acts(sweep.tick()) == ["done"]
    assert host.spawned == [(1810, 1, lane.gateway.pr["head"]["sha"])] * 2
    assert lane.gateway.sent == ["pending", "success", "pending", "success"]


def test_only_stale_on_head_is_reviewed_again_with_next_attempt(lane):
    sweep, host, _ = make(lane)
    target = published_pass(lane)  # 只准备本地裁决，不写终态 journal。
    path = lane.state_root / "runs" / target.key / "outcome.json"
    stale = json.loads(path.read_text())
    stale["verdict"] = "STALE"
    stale.pop("publication")
    path.write_text(json.dumps(stale))
    actions = sweep.tick()
    assert acts(actions) == ["launch"] and actions[0]["attempt"] == 2
    assert host.bindings == [(target.base_sha, None)]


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


@pytest.mark.parametrize("terminal", ["未发布", "已发布的 STALE", "已完成但未回填的 journal"])
@pytest.mark.parametrize("missing", ["base", "head"])
@pytest.mark.parametrize("sync_result", ["未注入", "首次失败", "当轮补齐"])
def test_resume_publish_waits_for_git_objects(lane, tmp_path, terminal, missing, sync_result):
    source = lane.source
    _advance_main_mid_flight(lane)  # base 与 head 分叉，能分别让其中一个对象缺失。
    target = published_pass(lane)
    path = lane.state_root / "runs" / target.key / "outcome.json"
    saved = review._read(path)
    if terminal == "已发布的 STALE":
        saved.update(verdict="STALE", stale_from_verdict="PASS")
    else:
        publication = saved.pop("publication")
        if terminal == "已完成但未回填的 journal":
            review._save(path.parent / "effects" / "status-success.json", {"state": "done", "result": publication})
    review._save(path, saved)
    local = tmp_path / "巡检源"
    git(tmp_path, "init", "-q", str(local))
    base, head = target.base_sha, target.head_sha
    present, absent = (base, head) if missing == "head" else (head, base)
    git(local, "fetch", "-q", str(source), present)
    lane.source = local
    sweep, host, _ = make(lane, run=False)
    marker = sweep._resumes(target)
    sweep._backoff = {"action": "rate-limit-backoff"}  # 续发不受限流退避或 behind 阻断。
    sync_calls = []

    def sync(number, expected_base, expected_head):
        assert (number, expected_base, expected_head) == (target.pr_number, base, head)
        assert not marker.exists()
        sync_calls.append(number)
        if sync_result == "首次失败" and len(sync_calls) == 1:
            raise OSError("补对象失败")
        git(local, "fetch", "-q", str(source), absent)

    if sync_result != "未注入":
        sweep.sync = sync
    assert sweep._has_commits(present) and not sweep._has_commits(absent)
    if sync_result != "当轮补齐":
        action, record = sweep.decide(lane.gateway.pr, set(), 0, True)
        assert action == ("source-unreadable" if sync_result == "首次失败" else "needs-source-sync")
        if sync_result == "首次失败":
            assert record["reason"] == "OSError: 补对象失败"
            sweep._sync_failed = False  # 下一轮 tick 会重置 fetch 失败标记。
        else:
            assert record is None
            git(local, "fetch", "-q", str(source), absent)
        assert not marker.exists() and not host.spawned

    assert sweep.decide(lane.gateway.pr, set(), 0, True)[0] == "resume-publish"
    assert sweep._has_commits(base, head) and marker.is_file()
    assert host.spawned == [(target.pr_number, target.attempt, head)]
    assert host.bindings == [(base, target.run_id)]
    assert len(sync_calls) == {"未注入": 0, "首次失败": 2, "当轮补齐": 1}[sync_result]


def _interrupted_rebased_reuse(lane, env, monkeypatch, tmp_path):
    _external_review._separate_controller(monkeypatch, tmp_path)
    folder = _external_review._interrupt_before_reuse_success(
        lane, env, monkeypatch, advance=_external_review._rebase_without_old_head)
    target = ReviewTarget(**review._read(folder / "target.json"))
    return folder, target


def _unpublished_review_pass(lane, monkeypatch):
    send = lane.gateway.set_status

    def withhold_success(sha, context, state, description):
        if state == "success":
            raise RequestNotSent("暂未发布")
        return send(sha, context, state, description)

    target = lane.target(1810, 1)
    with monkeypatch.context() as scoped:
        scoped.setattr(lane.gateway, "set_status", withhold_success)
        with pytest.raises(RequestNotSent):
            lane.review_pr(1810)
    assert lane.gateway.sent == ["pending"]
    return lane.state_root / "runs" / target.key, target


def _review_upstream(lane, tmp_path):
    base, head = (lane.gateway.pr[key]["sha"] for key in ("base", "head"))
    upstream = tmp_path / "upstream.git"
    git(tmp_path, "init", "-q", "--bare", str(upstream))
    git(lane.source, "push", "-q", str(upstream), f"{base}:refs/heads/main", f"{head}:refs/pull/1810/head")
    git(lane.source, "update-ref", "refs/remotes/origin/main", base)
    git(lane.source, "update-ref", "refs/remotes/origin/pr", head)
    return upstream


@pytest.mark.parametrize(("stage", "revision"), [
    ("launch", "^{tree}"),
    ("resume-review", ":README"),
    ("resume-publish", ":changed-1"),
])
def test_fetcher_refetches_missing_objects_of_locally_referenced_tips(lane, tmp_path, monkeypatch, stage, revision):
    if stage == "resume-review":
        lane.target(1810, 1)
    elif stage == "resume-publish":
        _unpublished_review_pass(lane, monkeypatch)
    upstream = _review_upstream(lane, tmp_path)
    source = lane.source
    head = lane.gateway.pr["head"]["sha"]
    obj_id = git(source, "rev-parse", f"{head}{revision}")
    _external_review._loose_object(source, obj_id).unlink()
    refs = git(source, "for-each-ref")
    branch = git(source, "symbolic-ref", "HEAD")

    subprocess.run(module.fetch_command(source, str(upstream), 1810), env=module.fetch_environment(),
                   capture_output=True, check=False)
    with pytest.raises(subprocess.CalledProcessError):
        git(source, "cat-file", "-e", obj_id)

    sweep, host, _ = make(lane, sync=module.fetcher(source, str(upstream)))
    assert sweep.decide(lane.gateway.pr, set(), 0, False)[0] == stage
    git(source, "cat-file", "-e", obj_id)
    assert git(source, "for-each-ref") == refs and git(source, "symbolic-ref", "HEAD") == branch
    assert git(source, "status", "--porcelain") == ""
    assert host.spawned == [(1810, 1, head)] and lane.gateway.sent == ["pending", "success"]
    assert _external_review._launches(lane) == len(MODELS)


@pytest.mark.parametrize("phase", ["review-freeze", "review-snapshot", "publish-graded", "publish-reused"])
def test_resume_retries_only_after_child_reports_missing_objects(lane, env, tmp_path, monkeypatch, phase):
    reused = phase == "publish-reused"
    action = "publish" if phase.startswith("publish-") else "review"
    if reused:
        folder, target = _interrupted_rebased_reuse(lane, env, monkeypatch, tmp_path)
    elif action == "publish":
        folder, target = _unpublished_review_pass(lane, monkeypatch)
    else:
        target = lane.target(1810, 1)
        folder = lane.state_root / "runs" / target.key
    outcome = folder / "outcome.json"
    before = outcome.read_bytes() if outcome.exists() else None
    upstream = _review_upstream(lane, tmp_path) if not reused else None
    rev = (review._read(outcome)["reused_from"]["head_sha"] if reused else
           f"{target.head_sha}:README" if phase == "review-snapshot" else f"{target.head_sha}:changed-1")
    obj = _external_review._loose_object(lane.source, rev)
    backup = obj.read_bytes()
    sent = lane.gateway.sent.copy()
    sweep, host, _ = make(lane)
    marker = sweep._resumes(target)
    reverify = lane._reverify_graded

    def lose_before_reverify(*args):
        obj.unlink()  # 当前补丁已冻结；下一步才读已保存的双审补丁。
        return reverify(*args)

    def race(*args):
        with monkeypatch.context() as scoped:
            if phase == "publish-graded":
                scoped.setattr(lane, "_reverify_graded", lose_before_reverify)
            else:
                obj.unlink()  # sweep 预检通过后，子进程启动前。
            with pytest.raises(review._SourceObjectsMissing, match="needs_source_sync"):
                host.spawn(*args)
        return host.next_pid

    sweep.spawn = race
    assert sweep.decide(lane.gateway.pr, set(), 0, False)[0] == f"resume-{action}"
    assert (outcome.read_bytes() if outcome.exists() else None) == before
    assert lane.gateway.sent == (["pending"] if phase == "review-snapshot" else sent)
    if action == "publish":
        assert sweep._local_current_run_clear(target.pr_number, target.head_sha, base=target.base_sha)
        assert not sweep._local_current_run_clear(target.pr_number, target.head_sha, base=target.base_sha, for_update=True)
    record = lane._read_source_sync_needed(target)
    assert record is not None
    assert record["at_ns"] >= review._read(marker)["at_ns"] and not sweep._resume_consumed(target)
    assert sweep.decide(lane.gateway.pr, set(), 0, False) == ("needs-source-sync", None)
    assert len(host.spawned) == 1

    if upstream is None:
        obj.write_bytes(backup)  # 旧 head 不在当前两个远端 ref 的历史中。
    else:
        sweep.sync = module.fetcher(lane.source, str(upstream))
    sweep.spawn = host.spawn
    assert sweep.decide(lane.gateway.pr, set(), 0, False)[0] == f"resume-{action}"
    assert host.bindings == [(target.base_sha, target.run_id)] * 2
    result = review._read(outcome)
    assert result["verdict"] == "PASS" and result["publication"]["state"] == "success"
    assert lane._read_source_sync_needed(target) is None and sweep._resume_consumed(target)
    assert review._read(marker)["at_ns"] > record["at_ns"]
    assert _external_review._launches(lane) == len(MODELS)
    assert lane.gateway.sent == ([*sent, "success"] if action == "publish" else ["pending", "success"])


@pytest.mark.parametrize(("action", "fault", "previous_sync"), [
    ("review", review.IdentityError, False),
    ("review", KeyboardInterrupt, True),
    ("publish", review.EffectPending, False),
    ("publish", SystemExit, True),
])
def test_resume_other_child_failures_consume_opportunity(lane, monkeypatch, action, fault, previous_sync):
    target = (_unpublished_review_pass(lane, monkeypatch)[1] if action == "publish" else lane.target(1810, 1))
    sweep, host, _ = make(lane)
    marker = sweep._resumes(target)
    receipt = lane.state_root / "source-sync" / f"{target.run_id}.json"
    binding = review._resume_binding(target)
    previous = {**binding, "at_ns": 201, "reason": "needs_source_sync"}
    if previous_sync:
        review._save(marker, {**binding, "at_ns": 200})
        review._save(receipt, previous)
        assert not sweep._resume_consumed(target)

    def fail(*_):
        raise fault("子进程续跑中止")

    def spawn(*args):
        assert not os.path.lexists(receipt)  # 先清旧回执，再派子进程。
        with pytest.raises(fault, match="子进程续跑中止"):
            host.spawn(*args)
        return host.next_pid

    sweep.spawn = spawn
    monkeypatch.setattr(review.StatusPublisher, "check_current", fail)
    monkeypatch.setattr(module.time, "time_ns", lambda: 100)  # 即使时钟回拨也不能重放前次回执。
    assert sweep.decide(lane.gateway.pr, set(), 0, False)[0] == f"resume-{action}"
    assert not os.path.lexists(receipt)
    assert review._read(marker)["at_ns"] == (202 if previous_sync else 100)
    stop = "needs-reconcile" if action == "publish" else "needs-operator"
    assert sweep.decide(lane.gateway.pr, set(), 0, False) == (stop, None)
    if previous_sync:
        review._save(receipt, previous)
        assert sweep.decide(lane.gateway.pr, set(), 0, False) == (stop, None)
    assert len(host.spawned) == 1


@pytest.mark.parametrize(("side", "field", "value"), [
    ("receipt", "run_id", "another-run"), ("receipt", "head_sha", "a" * 40),
    ("receipt", "base_sha", "b" * 40), ("receipt", "pr_number", 1), ("receipt", "attempt", True),
    ("receipt", "reason", "other"), ("receipt", "at_ns", 9), ("receipt", "at_ns", "11"),
    ("receipt", "mode", 0o620), ("receipt", "symlink", None),
    ("marker", "at_ns", 0), ("marker", "attempt", 2), ("marker", "legacy", None),
    ("marker", "symlink", None),
])
def test_resume_consumption_rejects_invalid_records_without_writing(lane, side, field, value):
    target = lane.target(1810, 1)
    sweep, host, _ = make(lane)
    marker = sweep._resumes(target)
    receipt = lane.state_root / "source-sync" / f"{target.run_id}.json"
    binding = review._resume_binding(target)
    review._save(marker, {**binding, "at_ns": 10})
    review._save(receipt, {**binding, "at_ns": 10, "reason": "needs_source_sync"})
    assert not sweep._resume_consumed(target)  # 相等的时钟采样也有效。
    path = receipt if side == "receipt" else marker
    if field == "symlink":
        other = path.with_suffix(".elsewhere")
        path.rename(other)
        path.symlink_to(other)
    elif field == "mode":
        path.chmod(value)
    elif field == "legacy":
        path.write_text("1")
    else:
        review._save(path, {**review._read(path), field: value})

    def evidence(p):
        info = p.lstat()
        return p.read_bytes(), info.st_ino, info.st_mtime_ns, info.st_mode

    before = [evidence(p) for p in (marker, receipt)]
    assert sweep.decide(lane.gateway.pr, set(), 0, False) == ("needs-operator", None)
    assert not host.spawned and [evidence(p) for p in (marker, receipt)] == before


@pytest.mark.parametrize("missing", ["source-head", "source-tree", "source-blob", "other-head"])
def test_unpublished_reuse_preflights_historical_objects_before_resume(lane, env, monkeypatch, tmp_path, missing):
    other_head = None
    if missing == "other-head":
        pr = lane.gateway.pr
        source_head = pr["head"]["sha"]
        tree = git(lane.source, "rev-parse", f"{env.base}^{{tree}}")
        other_head = git(lane.source, "commit-tree", tree, "-p", env.base, "-m", "unrelated historical run")
        pr["head"]["sha"] = other_head
        lane.target(1810, 1)
        pr["head"]["sha"] = source_head

    folder, target = _interrupted_rebased_reuse(lane, env, monkeypatch, tmp_path)
    path = folder / "outcome.json"
    saved = review._read(path)
    original = path.read_bytes()
    source_head = saved["reused_from"]["head_sha"]
    rev = {"source-head": source_head, "source-tree": f"{source_head}^{{tree}}",
           "source-blob": f"{source_head}:changed-1", "other-head": other_head}[missing]
    obj = _external_review._loose_object(lane.source, rev)
    backup = obj.read_bytes()
    sweep, host, _ = make(lane, run=False)
    marker = sweep._resumes(target)
    current_objects = sweep._has_source_objects
    sent = lane.gateway.sent.copy()

    def lose_blob_after_current_probe(*args, **kwargs):
        # 同补丁共享改动 blob；在当前对象检查通过之后、历史检查之前模拟丢失。
        assert current_objects(*args, **kwargs)
        obj.unlink()
        return True

    with monkeypatch.context() as scoped:
        if missing == "source-blob":
            scoped.setattr(sweep, "_has_source_objects", lose_blob_after_current_probe)
        else:
            obj.unlink()
            assert current_objects(target.base_sha, target.head_sha)
        calls = _watch_host_git(scoped)
        assert sweep.decide(lane.gateway.pr, set(), 0, False) == ("needs-source-sync", None)
        if missing == "source-blob":
            assert calls.count(("cat-file", "--batch-check=%(objecttype)")) == 2

    assert not marker.exists() and not host.spawned
    assert path.read_bytes() == original and lane.gateway.sent == sent
    sync_calls = []

    def sync(*args):
        assert not marker.exists()
        sync_calls.append(args)
        obj.write_bytes(backup)

    if missing == "source-head":
        sweep.sync = sync  # 当前对象已齐，旧对象缺失也须触发同步并当轮复查。
    else:
        obj.write_bytes(backup)
    host.run = True
    assert sweep.decide(lane.gateway.pr, set(), 0, False)[0] == "resume-publish"
    assert marker.is_file() and host.spawned == [(1810, target.attempt, target.head_sha)]
    assert host.bindings == [(target.base_sha, target.run_id)]
    assert sync_calls == ([(1810, target.base_sha, target.head_sha)] if sweep.sync else [])
    result = review._read(path)
    assert result["run_id"] == target.run_id and result["reused_from"] == saved["reused_from"]
    assert result["verdict"] == "PASS" and result["publication"]["state"] == "success"
    assert lane.gateway.sent == [*sent, "success"] and _external_review._launches(lane) == len(MODELS)


def test_unpublished_reuse_history_timeout_preserves_resume(lane, env, monkeypatch, tmp_path):
    folder, target = _interrupted_rebased_reuse(lane, env, monkeypatch, tmp_path)
    source_head = review._read(folder / "outcome.json")["reused_from"]["head_sha"]
    sweep, host, _ = make(lane, run=False, sync=lambda *_: pytest.fail("超时不是缺对象，不同步"))
    real_git = review._git

    def timeout_history(root, *args, **kwargs):
        if args[0] == "diff-tree" and args[-1] == source_head:
            assert kwargs.get("timeout") == module.GIT_CHECK_TIMEOUT_SECONDS
            raise subprocess.TimeoutExpired(args, module.GIT_CHECK_TIMEOUT_SECONDS)
        return real_git(root, *args, **kwargs)

    with monkeypatch.context() as scoped:
        scoped.setattr(review, "_git", timeout_history)
        assert sweep.decide(lane.gateway.pr, set(), 0, False) == (
            "source-unreadable", {"unreadable": "本地 Git 对象", "reason": "Git 对象检查超时"})
    assert not sweep._resumes(target).exists() and not host.spawned
    host.run = True
    assert sweep.decide(lane.gateway.pr, set(), 0, False)[0] == "resume-publish"
    assert review._read(folder / "outcome.json")["publication"]["state"] == "success"


@pytest.mark.parametrize("reason", ["superseded", "patch-id", "claimable"])
def test_reuse_resume_does_not_treat_stale_or_claimable_as_missing_source(lane, env, monkeypatch, tmp_path, reason):
    folder, target = _interrupted_rebased_reuse(lane, env, monkeypatch, tmp_path)
    path = folder / "outcome.json"
    saved = review._read(path)
    reused = saved["reused_from"]
    if reason == "superseded":
        newer = lane.target(1810, 2)
        # 本轮仍是最新当前契约裁决，但任何同 head 的其他登记都会拒绝沿用。
        review._save(folder.parent / newer.key / "target.json", asdict(replace(newer, review_contract=_OLD_CONTRACT)))
    elif reason == "patch-id":
        source = next(p for p in folder.parent.glob("*/target.json") if review._read(p)["run_id"] == reused["run_id"])
        review._save(source, {**review._read(source), "patch_id": "sha256:" + "f" * 64})
    else:
        sent = lane.review_pr(1810, expect_run_id=target.run_id)
        sent.pop("publication")  # success journal 已完成，只缺 outcome 的发布回填。
        review._save(path, sent)
    if reason != "patch-id":
        _external_review._loose_object(lane.source, reused["head_sha"]).unlink()

    sweep, host, _ = make(lane)
    states = lane.gateway.sent.copy()
    assert sweep.decide(lane.gateway.pr, set(), 0, False)[0] == "resume-publish"
    assert host.bindings == [(target.base_sha, target.run_id)]
    result = review._read(path)
    assert result["verdict"] == ("PASS" if reason == "claimable" else "STALE")
    assert lane.gateway.sent == states and _external_review._launches(lane) == len(MODELS)


@pytest.mark.parametrize("stage", ["launch", "resume-publish"])
@pytest.mark.parametrize("missing", ["共同祖先", "补丁 blob"])
def test_decide_preserves_dispatch_opportunity_until_patch_is_readable(lane, tmp_path, monkeypatch, stage, missing):
    _advance_main_mid_flight(lane)
    number, base, head = 1810, lane.gateway.pr["base"]["sha"], lane.gateway.pr["head"]["sha"]
    if stage == "resume-publish":
        send = lane.gateway.set_status

        def withhold_success(sha, context, state, description):
            if state == "success":
                raise RequestNotSent("暂未发布")
            return send(sha, context, state, description)

        with monkeypatch.context() as scoped:
            scoped.setattr(lane.gateway, "set_status", withhold_success)
            with pytest.raises(RequestNotSent):
                lane.review_pr(number)
        assert lane.gateway.sent == ["pending"]

    source = lane.source
    if missing == "共同祖先":
        local = tmp_path / "浅历史"
        git(tmp_path, "init", "-q", str(local))
        git(local, "fetch", "-q", "--depth=1", str(source), base, head)
        lane.source = local

        def restore():
            git(local, "fetch", "-q", "--unshallow", str(source), base, head)

        with pytest.raises(subprocess.CalledProcessError):
            git(local, "merge-base", base, head)
    else:
        blob = _external_review._loose_patch_blob(source, head)
        backup = blob.read_bytes()
        blob.unlink()
        ancestor = git(source, "merge-base", base, head)
        review.patch_identity(source, ancestor, head)  # 两个提交、祖先及树完整，只缺内容对象。

        def restore():
            blob.write_bytes(backup)

    sweep, host, _ = make(lane)
    assert sweep._has_commits(base, head)
    with monkeypatch.context() as scoped:
        calls = _watch_host_git(scoped)
        assert sweep.decide(lane.gateway.pr, set(), 0, False) == ("needs-source-sync", None)
        assert calls
    assert not list(sweep.folder.glob("*.resumes")) and not list(sweep.folder.glob("*.launched"))
    assert not host.spawned
    sync_calls = []

    def sync(pr, expected_base, expected_head):
        assert (pr, expected_base, expected_head) == (number, base, head)
        assert not list(sweep.folder.glob("*.resumes"))
        sync_calls.append(pr)
        restore()

    sweep.sync = sync
    assert sweep.decide(lane.gateway.pr, set(), 0, False)[0] == stage
    assert sync_calls == [number] and host.spawned == [(number, 1, head)]
    assert len(list(sweep.folder.glob("*.resumes"))) == (stage == "resume-publish")
    assert lane.gateway.sent == ["pending", "success"] and _external_review._launches(lane) == len(MODELS)


@pytest.mark.parametrize("phase", ["同步前", "同步后"])
def test_source_object_probe_timeout_does_not_spend_resume(lane, monkeypatch, phase):
    def withhold_success(sha, context, state, description):
        if state == "success":
            raise RequestNotSent("暂未发布")
        return send(sha, context, state, description)

    send = lane.gateway.set_status
    with monkeypatch.context() as scoped:
        scoped.setattr(lane.gateway, "set_status", withhold_success)
        with pytest.raises(RequestNotSent):
            lane.review_pr(1810)

    number = lane.gateway.pr["number"]
    base, head = lane.gateway.pr["base"]["sha"], lane.gateway.pr["head"]["sha"]
    sync_calls = []
    sweep, host, _ = make(lane, run=False, sync=lambda *args: sync_calls.append(args))

    def source_git(root, *args, timeout=None):
        assert timeout == 15.0
        if phase == "同步后" and not sync_calls:
            raise subprocess.CalledProcessError(1, args)
        raise subprocess.TimeoutExpired(args, timeout)

    monkeypatch.setattr(module, "_git", source_git)
    action, detail = sweep.decide(lane.gateway.pr, set(), 0, False)
    assert action == "source-unreadable" and "超时" in detail["reason"]
    assert not list(sweep.folder.glob("*.resumes")) and not host.spawned
    assert sync_calls == ([(number, base, head)] if phase == "同步后" else [])


def test_source_object_probe_skips_gitlinks_and_checks_packed_blobs(lane, monkeypatch):
    source = lane.source
    base = git(source, "rev-parse", "HEAD")
    missing_gitlink = "f" * 40
    git(source, "update-index", "--add", "--cacheinfo", f"160000,{missing_gitlink},子模块")
    (source / "带\n换行.txt").write_text("需要核验的内容")
    git(source, "add", "带\n换行.txt")
    git(source, "commit", "-qm", "变更 gitlink 与普通文件")
    head = git(source, "rev-parse", "HEAD")
    git(source, "repack", "-ad")
    sweep, _, _ = make(lane, run=False)
    calls = _watch_host_git(monkeypatch)
    assert sweep._has_source_objects(base, head, full_snapshot=True)
    assert [args[0] for args in calls].count("diff-tree") == 1
    assert ("cat-file", "--batch-check=%(objecttype)") in calls


@pytest.mark.parametrize("stage", ["launch", "resume-review", "resume-publish"])
def test_snapshot_probe_only_gates_actions_that_prepare_a_checkout(lane, monkeypatch, stage):
    number, base, head = 1810, lane.gateway.pr["base"]["sha"], lane.gateway.pr["head"]["sha"]
    if stage == "resume-review":
        lane.target(number, 1)
    elif stage == "resume-publish":
        send = lane.gateway.set_status

        def withhold_success(sha, context, state, description):
            if state == "success":
                raise RequestNotSent("暂未发布")
            return send(sha, context, state, description)

        with monkeypatch.context() as scoped:
            scoped.setattr(lane.gateway, "set_status", withhold_success)
            with pytest.raises(RequestNotSent):
                lane.review_pr(number)

    blob = _external_review._loose_object(lane.source, f"{head}:README")
    backup = blob.read_bytes()
    blob.unlink()
    sweep, host, _ = make(lane, run=False)
    with monkeypatch.context() as scoped:
        calls = _watch_host_git(scoped)
        assert sweep._has_source_objects(base, head)
        action, _ = sweep.decide(lane.gateway.pr, set(), 0, False)
        scanned_snapshot = any(args[0] == "rev-list" for args in calls)
    if stage == "resume-publish":
        assert action == stage and not scanned_snapshot
        assert len(list(sweep.folder.glob("*.resumes"))) == 1
    else:
        assert action == "needs-source-sync" and scanned_snapshot
        assert not list(sweep.folder.glob("*.resumes")) and not list(sweep.folder.glob("*.launched"))
        assert not host.spawned
        blob.write_bytes(backup)
        assert sweep.decide(lane.gateway.pr, set(), 0, False)[0] == stage
    assert host.spawned == [(number, 1, head)]


def test_snapshot_probe_timeout_preserves_review_resume(lane, monkeypatch):
    target = lane.target(1810, 1)
    real_git = review._git

    def source_git(root, *args, timeout=None, **kwargs):
        assert timeout == 15.0
        if args[0] == "rev-list":
            raise subprocess.TimeoutExpired(args, timeout)
        return real_git(root, *args, timeout=timeout, **kwargs)

    monkeypatch.setattr(review, "_git", source_git)
    sweep, host, _ = make(lane, run=False)
    assert sweep.decide(lane.gateway.pr, set(), 0, False) == (
        "source-unreadable", {"unreadable": "本地 Git 对象", "reason": "Git 对象检查超时"},
    )
    assert not sweep._resumes(target).exists() and not host.spawned


def test_snapshot_probe_rejects_incomplete_metadata_batch(lane, monkeypatch):
    target = lane.target(1810, 1)
    real_git = review._git

    def short_batch(root, *args, **kwargs):
        result = real_git(root, *args, **kwargs)
        if args == ("cat-file", "--batch-check=%(objecttype)") and kwargs.get("stdin") is not None:
            output = kwargs["stdout"]
            output.seek(0)
            first_line = output.readline()
            assert output.readline()
            output.truncate(len(first_line))
        return result

    monkeypatch.setattr(review, "_git", short_batch)
    sweep, host, _ = make(lane, run=False)
    assert sweep.decide(lane.gateway.pr, set(), 0, False) == ("needs-source-sync", None)
    assert not sweep._resumes(target).exists() and not host.spawned


@pytest.mark.parametrize("new_base", [False, True], ids=["同一 base", "新 base"])
@pytest.mark.parametrize("damage", [
    "publication 为 null", "publication 畸形", "ID 类型错误", "SHA 不符", "沿用描述不符", "裁决归属不符",
    "attempt 类型错误", "裁决明细损坏", "裁决状态不符", "journal 挂起", "journal 未生效", "journal 回执冲突",
    "其他终态已发送", "STALE 发布冲突", "STALE 无发布但终态挂起", "无裁决但终态已发送", "裁决不是对象",
])
def test_decide_reconciles_invalid_terminal_evidence(lane, damage, new_base):
    sweep, host, _ = make(lane, run=False)
    target = published_pass(lane, reused=damage == "沿用描述不符")
    folder = lane.state_root / "runs" / target.key
    path = folder / "outcome.json"
    saved = review._read(path)
    publication = saved["publication"]
    journal = None
    if damage == "publication 为 null":
        saved["publication"] = None
    elif damage == "publication 畸形":
        saved["publication"] = [publication]
    elif damage == "ID 类型错误":
        publication["id"] = True
    elif damage == "SHA 不符":
        publication["sha"] = "0" * 40
    elif damage == "沿用描述不符":
        publication["description"] = review._status_description(target, "success")
    elif damage == "裁决归属不符":
        saved["run_id"] = str(uuid.uuid4())
    elif damage == "attempt 类型错误":
        saved["target"]["attempt"] = True
    elif damage == "裁决明细损坏":
        saved["graded_round"] = None
    elif damage == "裁决状态不符":
        saved["state"] = "failure"
    elif damage == "journal 挂起":
        journal = {"state": "pending"}
    elif damage == "journal 未生效":
        journal = {"state": "reconciled_not_applied"}
    elif damage == "journal 回执冲突":
        journal = {"state": "done", "result": {**publication, "id": publication["id"] + 1}}
    elif damage == "其他终态已发送":
        review._save(folder / "effects" / "status-error.json", {"state": "done"})
    elif damage == "STALE 发布冲突":
        saved.update(verdict="STALE", stale_from_verdict="PASS", publication=None)
    elif damage == "STALE 无发布但终态挂起":
        saved.update(verdict="STALE", stale_from_verdict="PASS")
        saved.pop("publication")
        journal = {"state": "pending"}
    elif damage == "无裁决但终态已发送":
        journal = {"state": "done", "result": publication}
    if journal is not None:
        review._save(folder / "effects" / "status-success.json", journal)
    if damage == "无裁决但终态已发送":
        path.unlink()
    elif damage == "裁决不是对象":
        path.write_text("[]")
    else:
        review._save(path, saved)
    if new_base:
        _advance_main_mid_flight(lane)

    assert sweep.decide(lane.gateway.pr, set(), 0, False) == ("needs-reconcile", None)
    assert sweep.decide(lane.gateway.pr, set(), sweep.max_running, False) == ("needs-reconcile", None)
    assert not host.spawned


def test_decide_accepts_valid_published_terminal(lane):
    sweep, host, _ = make(lane, run=False)
    target = published_pass(lane, reused=True)
    path = lane.state_root / "runs" / target.key / "outcome.json"
    saved = review._read(path)
    review._save(path.parent / "effects" / "status-success.json", {"state": "done", "result": saved["publication"]})

    assert sweep.decide(lane.gateway.pr, set(), sweep.max_running, False) == ("done", None)
    _advance_main_mid_flight(lane)
    assert sweep.decide(lane.gateway.pr, set(), 0, False)[0] == "launch"
    assert host.bindings == [(lane.gateway.pr["base"]["sha"], None)]


@pytest.mark.parametrize(("stale", "has_publication"), [(False, False), (True, False), (True, True)])
def test_same_base_claims_confirmed_terminal_before_merging(lane, stale, has_publication):
    saved = lane.review_pr(1810)
    target = ReviewTarget(**saved["target"])
    number, head = target.pr_number, target.head_sha
    folder = lane.state_root / "runs" / target.key
    path = folder / "outcome.json"
    publication = saved["publication"]
    if not has_publication:
        del saved["publication"]
    if stale:
        saved.update(verdict="STALE", stale_from_verdict="PASS", reason="PR 曾短暂关闭")
    review._save(path, saved)
    sweep, host, github = make(lane, auto_merge=True)
    green(github, head)

    assert sweep.decide(lane.gateway.pr, set(), sweep.max_running, False) == ("queued", None)
    marker = sweep._resumes(target)
    marker.parent.mkdir(parents=True)
    marker.touch()
    assert sweep.decide(lane.gateway.pr, set(), sweep.max_running, False) == ("needs-reconcile", None)
    assert not sweep._can_update_branch(number, head, publication, base=target.base_sha)
    assert not sweep._local_current_run_clear(number, head, base=target.base_sha)
    marker.unlink()
    assert not sweep._can_update_branch(number, head, publication, base=target.base_sha)
    assert sweep._local_current_run_clear(number, head, base=target.base_sha)
    assert not sweep._current_contract_passed(number, head, publication, live=github.pr(number))
    launches = (folder.parent / "launches").read_text()

    assert acts(sweep.tick(), number) == ["resume-publish", "waiting"]
    assert not github.calls and host.spawned == [(number, target.attempt, head)]
    assert host.bindings == [(target.base_sha, target.run_id)]
    restored = review._read(path)
    assert restored["verdict"] == "PASS" and restored["publication"] == publication
    assert (folder.parent / "launches").read_text() == launches and lane.gateway.sent == ["pending", "success"]
    assert acts(sweep.tick(), number) == ["done", "merged"]
    assert github.calls == [("merge", number, head)]


@pytest.mark.parametrize("evidence", ["完成写入未回填", "有发布回执的STALE"])
@pytest.mark.parametrize("phase", ["同base计划", "同base双锁", "旧base对照"])
def test_queued_claimable_pass_protects_same_base_head(lane, monkeypatch, evidence, phase):
    sweep, host, github = make(lane, run=False, auto_merge=True, max_running=1)
    target = published_pass(lane, github=github)
    number, head = target.pr_number, target.head_sha
    folder = lane.state_root / "runs" / target.key
    path = folder / "outcome.json"
    saved = review._read(path)
    publication = saved["publication"]
    if evidence == "完成写入未回填":
        del saved["publication"]
    else:
        saved.update(verdict="STALE", stale_from_verdict="PASS")
    host.rows.append((4201, 1, "S", "python -m pilot1742.external_review review-pr --pr 42"))
    github.states[number] = {"mergeable_state": "behind"}
    green(github, head)
    locked = []

    def write_claimable():
        if evidence == "完成写入未回填":
            review._save(folder / "effects" / "status-success.json", {"state": "done", "result": publication})
        review._save(path, saved)
        assert module._run_disposition(folder, target, saved, lane.checkout_root) == "claimable"

    if phase == "同base双锁":
        path.unlink()
        remote = github.review_status

        def read_status(sha, app):
            locked.append(sha)
            if len(locked) == 2:
                _assert_review_write_locks_held(lane, number, head)
                write_claimable()
            return remote(sha, app)

        monkeypatch.setattr(github, "review_status", read_status)
    else:
        write_claimable()
        if phase == "旧base对照":
            _advance_main_mid_flight(lane)

    assert sweep.decide(lane.gateway.pr, set(), sweep.max_running, True) == ("queued", None)
    actions = sweep.tick()
    allowed = phase == "旧base对照"
    assert acts(actions, number) == ["queued", "update-branch" if allowed else "behind-waiting"]
    assert github.calls == ([("update", number, head)] if allowed else [])
    assert not host.spawned and not sweep._resumes(target).exists()
    if not allowed:
        assert github.pr(number)["head"] == head
    if phase == "同base双锁":
        assert locked == [head, head]


def test_locked_merge_rejects_late_conflicting_verdict(lane, monkeypatch):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane, github=github)
    number, head = target.pr_number, target.head_sha
    green(github, head)
    path = lane.state_root / "runs" / target.key / "outcome.json"
    saved = review._read(path)
    remote = github.review_status
    reads = []

    def read_status(sha, app):
        reads.append(sha)
        if len(reads) == 2:
            _assert_review_write_locks_held(lane, number, head)
            review._save(path, {**saved, "stale_from_verdict": "BLOCK"})
        return remote(sha, app)

    monkeypatch.setattr(github, "review_status", read_status)
    actions = sweep.tick()
    assert reads == [head, head]
    assert acts(actions, number) == ["done", "waiting"] and not github.calls
    assert actions[-1]["review_contract"] == "合入前复核发现新审查或状态变更"


@pytest.mark.parametrize("behind", [False, True], ids=["合入", "追平"])
def test_non_directory_registration_protects_head_and_yields_queue(lane, behind):
    sweep, host, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane, github=github)
    number, head = target.pr_number, target.head_sha
    shadowed = published_pass(lane, attempt=2)
    path = lane.state_root / "runs" / shadowed.key
    path.rename(lane.state_root / "原第二轮登记")
    path.write_text("损坏的登记目录")
    _more_pulls(lane, github, [number + 1])
    if behind:
        github.states[number] = {"mergeable_state": "behind"}
    github.states[number + 1] = {"mergeable_state": "behind"}
    green(github, head)
    pulls = github.open_pulls()

    actions = sweep.merge_actions(pulls, {p["number"]: github.pr(p["number"]) for p in pulls})

    assert acts(actions, number) == ["behind-waiting" if behind else "waiting"]
    assert actions[0]["queue_head"] is False and not host.spawned
    assert github.calls == [("update", number + 1, github._pr(number + 1)["head"]["sha"])]


def _unpublished_terminal(path, verdict):
    saved = review._read(path)
    publication = saved.pop("publication")
    state = {"PASS": "success", "BLOCK": "failure", "FAILED": "error"}[verdict]
    saved.update(verdict=verdict, state=state)
    if verdict == "BLOCK":
        _damage_saved_pass_round(saved, "核实成立")
        _, _, decision, _ = review._adjudicate_round(
            [review.ReviewOutcome(**row) for row in saved["reviews"]],
            review.ReviewOutcome(**saved["verifier"]),
        )
        assert decision is not None and decision.verdict == "BLOCK"
        saved["graded_round"] = review.serialize_graded_round(decision)
    elif verdict == "FAILED":
        saved["graded_round"] = None
        saved["reviews"][0].update(verdict="FAILED", reason="审阅失败")
    return saved, publication


@pytest.mark.parametrize("stale", [False, True], ids=["原裁决", "已记STALE"])
@pytest.mark.parametrize("verdict", ["PASS", "BLOCK", "FAILED"])
def test_old_base_done_journal_only_allows_catchup_for_pass(lane, stale, verdict):
    sweep, host, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane, github=github)
    number, head = target.pr_number, target.head_sha
    folder = lane.state_root / "runs" / target.key
    path = folder / "outcome.json"
    saved, publication = _unpublished_terminal(path, verdict)
    state = saved["state"]
    if stale:
        saved.update(verdict="STALE", stale_from_verdict=verdict)
    review._save(path, saved)
    publication.update(state=state, description=review._status_description(target, state))
    review._save(folder / "effects" / f"status-{state}.json", {"state": "done", "result": publication})
    # 新 base 不受旧 base 续跑次数限制；远端先返回绿灯，单独验证本地失败 journal 的否决。
    marker = sweep._resumes(target)
    marker.parent.mkdir(parents=True)
    marker.touch()
    _advance_main_mid_flight(lane)
    green(github, head)
    github.states[number] = {"mergeable_state": "behind"}

    allowed = verdict == "PASS"
    assert acts(sweep.tick(), number) == ["behind-awaiting-update", "update-branch" if allowed else "behind-waiting"]
    assert github.calls == ([("update", number, head)] if allowed else [])
    assert not host.spawned


@pytest.mark.parametrize("verdict", ["PASS", "BLOCK", "FAILED"])
@pytest.mark.parametrize("phase", ["计划追平", "双锁复核", "计划队首", "缺对象", "同步失败"])
def test_same_base_unpublished_terminal_protects_head(lane, monkeypatch, verdict, phase):
    sweep, host, github = make(lane, run=False, auto_merge=True,
                               max_running=1 if phase in ("缺对象", "同步失败") else 0)
    target = published_pass(lane)
    number, head = target.pr_number, target.head_sha
    path = lane.state_root / "runs" / target.key / "outcome.json"
    saved, _ = _unpublished_terminal(path, verdict)
    if verdict == "BLOCK":
        _settled_worker(path.parent, target, review._verifier_slot())
    review._save(path, saved)
    assert sweep._supervisor_activity(number, head, []) == "none"
    assert sweep.decide(lane.gateway.pr, set(), sweep.max_running, True) == ("queued", None)
    github.review_statuses[head] = {"sha": head, "state": "pending", "source": "status"}
    github.states[number] = {"mergeable_state": "clean" if phase == "计划队首" else "behind"}
    gate_reads = []
    if phase == "双锁复核":
        path.unlink()  # 计划时只有登记；写前复核才读到同 base 未发布裁决。

        def read_gate():
            gate_reads.append(None)
            if len(gate_reads) == 2:
                _assert_review_write_locks_held(lane, number, head)
                review._save(path, saved)
            return False

        monkeypatch.setattr(github, "allow_auto_merge", read_gate)
    if phase == "计划队首":
        _more_pulls(lane, github, [number + 1])
        github.states[number + 1] = {"mergeable_state": "behind"}
    if phase in ("缺对象", "同步失败"):
        monkeypatch.setattr(sweep, "_has_commits", lambda *_: False)
        if phase == "同步失败":
            sweep.sync = lambda *_: _raise()

    actions = sweep.tick()

    expected = {"缺对象": "needs-source-sync", "同步失败": "source-unreadable"}.get(phase, "queued")
    waiting = "waiting" if phase == "计划队首" else "behind-waiting"
    assert acts(actions, number) == [expected, waiting]
    queue_head = phase == "计划队首" and verdict == "PASS"
    assert next(a for a in actions if a.get("pr") == number and a["action"] == waiting)["queue_head"] is queue_head
    calls = [("update", number + 1, github._pr(number + 1)["head"]["sha"])] if phase == "计划队首" and not queue_head else []
    assert github.calls == calls and not host.spawned and not sweep._resumes(target).exists()
    assert github.pr(number)["head"] == head
    if phase == "双锁复核":
        assert len(gate_reads) == 2


@pytest.mark.parametrize("blocker", ["旧 base", "列表 base 落后于详情", "续跑已用尽"])
def test_queued_capacity_cannot_hide_unpublished_terminal_conflict(lane, monkeypatch, blocker):
    sweep, host, github = make(lane, run=False, auto_merge=True, max_running=1)
    target = published_pass(lane)
    path = lane.state_root / "runs" / target.key / "outcome.json"
    saved = review._read(path)
    saved.pop("publication")
    review._save(path, saved)
    number, head = target.pr_number, target.head_sha
    if blocker != "续跑已用尽":
        listed = github.open_pulls()
        _advance_main_mid_flight(lane)
        if blocker == "列表 base 落后于详情":
            assert listed[0]["base"]["sha"] == target.base_sha != github.pr(number)["base"]
            monkeypatch.setattr(github, "open_pulls", lambda: listed)
    else:
        assert sweep.decide(lane.gateway.pr, set(), sweep.max_running, False) == ("queued", None)
        marker = sweep._resumes(target)
        marker.parent.mkdir(parents=True)
        marker.touch()
    github.states[number] = {"mergeable_state": "behind"}
    github.review_statuses[head] = {"sha": head, "state": "pending", "source": "status"}
    host.rows.append((4201, 1, "S", "python -m pilot1742.external_review review-pr --pr 42"))

    assert sweep.decide(lane.gateway.pr, set(), sweep.max_running, True) == ("needs-reconcile", None)
    actions = sweep.tick()
    assert acts(actions) == ["needs-reconcile", "behind-waiting"]
    assert actions[-1]["queue_head"] is False and not github.calls and not host.spawned


@pytest.mark.parametrize("phase", ["计划追平", "计划队首", "双锁后 base 变动", "双锁后读到旧终态", "同 base 续跑已用尽"])
def test_queued_unpublished_terminal_cannot_lose_its_head(lane, monkeypatch, phase):
    sweep, _, github = make(lane, run=False, auto_merge=True, max_running=0)
    target = published_pass(lane)
    number, head = target.pr_number, target.head_sha
    path = lane.state_root / "runs" / target.key / "outcome.json"
    saved = review._read(path)
    saved.pop("publication")
    review._save(path, saved)
    assert sweep.decide(lane.gateway.pr, set(), 0, False) == ("queued", None)
    if phase == "同 base 续跑已用尽":
        marker = sweep._resumes(target)
        marker.parent.mkdir(parents=True)
        marker.touch()
    elif phase != "双锁后 base 变动":
        _advance_main_mid_flight(lane)
    if phase.startswith("双锁"):
        path.unlink()  # 计划时只有登记，待发布裁决已落盘时不会进入双锁。
    gate_reads = []
    if phase.startswith("双锁"):
        def read_gate():
            gate_reads.append(None)
            if len(gate_reads) == 2:
                _assert_review_write_locks_held(lane, number, head)
                if phase == "双锁后 base 变动":
                    _advance_main_mid_flight(lane)
                review._save(path, saved)
            return False

        monkeypatch.setattr(github, "allow_auto_merge", read_gate)
    github.states[number] = {"mergeable_state": "clean" if phase == "计划队首" else "behind"}
    actions = sweep.merge_actions(github.open_pulls(), {number: github.pr(number)},
                                  review_actions={number: "queued"})

    assert not github.calls
    assert github.pr(number)["head"] == head == saved["target"]["head_sha"]
    if phase == "双锁后 base 变动":
        assert acts(actions) == ["evidence-insufficient"]
        assert len(gate_reads) == 2
    else:
        assert actions[-1]["queue_head"] is False
        assert acts(actions) == ["waiting" if phase == "计划队首" else "behind-waiting"]
        if phase == "双锁后读到旧终态":
            assert len(gate_reads) == 2


@pytest.mark.parametrize(("action", "exhausted"), [("review", "needs-operator"), ("publish", "needs-reconcile")])
def test_new_base_gets_its_own_resume_budget(lane, action, exhausted):
    sweep, host, _ = make(lane, run=False)
    old = lane.target(1810, 1)
    assert acts(sweep.tick()) == ["resume-review"]
    host.rows.clear()
    lane.review_pr(1810, 1)
    assert acts(sweep.tick()) == ["done"]

    _advance_main_mid_flight(lane)
    assert acts(sweep.tick()) == ["launch"]
    host.rows.clear()
    current = lane.target(1810, 1)
    assert current.head_sha == old.head_sha and current.base_sha != old.base_sha
    if action == "publish":
        folder = lane.state_root / "runs" / current.key
        review._save(folder / "outcome.json", {"run_id": current.run_id, "target": asdict(current),
                                               "verdict": "FAILED", "state": "error"})
    assert acts(sweep.tick()) == [f"resume-{action}"]
    assert host.spawned == [(1810, 1, current.head_sha)] * 3
    assert host.bindings == [(old.base_sha, old.run_id), (current.base_sha, None), (current.base_sha, current.run_id)]
    host.rows.clear()
    assert acts(sweep.tick()) == [exhausted]
    assert {p.name for p in sweep.folder.glob("*.resumes")} == {
        f"p{t.pr_number}-{t.head_sha}-{t.base_sha}-a{t.attempt}-{t.run_id}.resumes" for t in (old, current)
    }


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
    return folder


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


@pytest.mark.parametrize("fifo_slot, symlink_slot", [(MODELS[0], "verifier-grok-4.7"),
                                                   ("verifier-grok-4.7", MODELS[0])])
def test_backoff_skips_nonregular_worker_receipts_and_continues_sweep(lane, fifo_slot, symlink_slot):
    sweep, host, github = make(lane, run=False, now=lambda: datetime.fromtimestamp(T0, timezone.utc))
    other = copy.deepcopy(lane.gateway.pr)
    other["number"] = 1811
    github.extra_pulls = [other]
    limited = finished_run(lane, "01", T0 - 600)
    failed = finished_run(lane, "02", T0 - 300, rate_limited=False, verdict="FAILED")
    fifo = failed / fifo_slot / "receipt.json"
    link = failed / symlink_slot / "receipt.json"
    for path in (fifo, link):
        path.parent.mkdir(exist_ok=True)
        path.unlink(missing_ok=True)
    os.mkfifo(fifo, 0o600)
    link.symlink_to(limited / MODELS[-1] / "receipt.json")

    def blocked(*_):
        pytest.fail("巡检读取无写端的回执 FIFO 时挂起")

    previous = signal.signal(signal.SIGALRM, blocked)
    signal.setitimer(signal.ITIMER_REAL, 5)
    try:
        assert sweep.rate_limit_backoff() is None
        actions = sweep.tick()
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, previous)
    assert acts(actions, 1810) == acts(actions, 1811) == ["launch"]
    assert [number for number, _, _ in host.spawned] == [1810, 1811]


def test_backoff_skips_deep_json_receipt_and_continues_sweep(lane):
    sweep, host, github = make(lane, run=False, now=lambda: datetime.fromtimestamp(T0, timezone.utc))
    other = copy.deepcopy(lane.gateway.pr)
    other["number"] = 1811
    github.extra_pulls = [other]
    finished_run(lane, "01", T0 - 600)
    failed = finished_run(lane, "02", T0 - 300)
    receipt = failed / MODELS[-1] / "receipt.json"
    receipt.write_text(_external_review._deep_json())

    assert sweep.rate_limit_backoff() is None
    actions = sweep.tick()
    assert acts(actions, 1810) == acts(actions, 1811) == ["launch"]
    assert [number for number, _, _ in host.spawned] == [1810, 1811]
    assert receipt.read_text() == _external_review._deep_json()


@pytest.mark.parametrize("armed", [False, True], ids=["可合入", "门禁失守只撤销"])
def test_merge_gate_remains_in_force_during_rate_limit_backoff(lane, armed):
    github = FakeGitHub(lane)
    head = lane.gateway.pr["head"]["sha"]
    gated = copy.deepcopy(lane.gateway.pr)
    gated["number"] = 1811
    github.extra_pulls = [gated]
    github.files[1811] = [{"filename": ".env", "status": "modified", "changes": 1}]
    github.states[1811] = {"auto_merge": armed}
    sweep, host, _ = make(lane, run=False, github=github, auto_merge=True,
                          now=lambda: datetime.fromtimestamp(T0, timezone.utc))
    green(github, head)
    target = published_pass(lane, github=github)
    outcome = lane.state_root / "runs" / target.key / "outcome.json"
    os.utime(outcome, (T0 - 900, T0 - 900))  # 已通过的审查早于两轮限流。
    finished_run(lane, "01", T0 - 600)
    finished_run(lane, "02", T0 - 300)
    actions = sweep.tick()
    assert any(a["action"] == "rate-limit-backoff" for a in actions) and host.spawned == []
    assert ("merged" in acts(actions, 1810)) is not armed and "needs-human-confirm" in acts(actions, 1811)
    assert github.calls == ([("disable", 1811)] if armed else [("merge", 1810, head)])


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


@pytest.mark.parametrize(("command", "numbers"), [
    ("pilot1742.external_review review-pr --attempt 2 --pr 7", {7}),
    ("pilot1742.external_review review-pr --pr=7 --private-key /k", {7}),
    ("pilot1742.external_review review-pr --private-key /k --pr 7", {7}),
    ("pilot1742.external_review review-pr --private-key '/path to/key' --pr 7", {7}),
    ("pilot1742.external_review review-pr --pri --pr 99 --pr=7", {7, 99}),
    ("pilot1742.external_review review-pr --pr 9 --pr=7", {9, 7}),
    ("pilot1742.external_review review-pr --private-key /k's --pr 7", {7}),
    ("pilot1742.review_sweep run-review --expect-head abc --pr=7", {7}),
    ("pilot1742.review_sweep run-review --expect-head=abc --pr=7 --private-key=/k", {7}),
    # ps 没保留参数边界；即便命令可能被 CLI 拒绝，也保守地把候选记为在途。
    ("pilot1742.external_review review-pr --private-key --pr 7", {7}),
    ("pilot1742.external_review review-pr --private-key --pr=7", {7}),
    ("pilot1742.review_sweep run-review --expect-head --pr=7", {7}),
    ("pilot1742.external_review review-pr -- --pr 7", {7}),
    ("pilot1742.external_review review-pr --private-key /tmp/dir --attempt --pr 1810", {1810}),
    ("pilot1742.external_review review-pr --private-key /keys/review -- archive/key.pem --pr 2362", {2362}),
    ("pilot1742.external_review review-pr --private-key /tmp/dir --pr --pr 1810", {1810}),
    ("pilot1742.external_review review-pr --pr=０７", set()),
    ("pilot1742.external_review review-pr --pr=0", set()),
    *((f"pilot1742.external_review review-pr {args}", numbers) for _, args, numbers in _AMBIGUOUS_PR_ARGUMENTS),
])
def test_reviewer_processes_share_pr_option_parsing(command, numbers):
    rows = [(42, 1, "S", f"python -m {command}"), (43, 1, "Z", f"python -m {command}")]
    assert reviewing(rows) == numbers
    assert module.reviewer_processes(rows) == int(bool(numbers))


@pytest.mark.parametrize("command", [
    *(command.format(pr=7) for command in _MIGRATE_COMMANDS),
    "python -mpilot1742.external_review review-pr --pr 7",
    "python -umpilot1742.external_review review-pr --attempt 2 --pr=7",
    "python -mpilot1742.review_sweep run-review --expect-head abc --pr 7",
    "/Users/O'Connor/venv/bin/python -m pilot1742.external_review review-pr --pr 7 --private-key /Users/O'Connor/key.pem",
    "/Users/O'Connor/venv/bin/python -mpilot1742.external_review review-pr --pr 7 --private-key /Users/O'Connor/key.pem",
    '/Users/A"B/venv/bin/python -m pilot1742.external_review review-pr --pr 7 --private-key /Users/A"B/key.pem',
    *("python -m pilot1742.external_review review-pr " + args.format(pr=7) for args in _FLATTENED_KEY_ARGUMENTS),
])
def test_reviewer_processes_parse_flattened_ps_arguments(command):
    rows = [(42, 1, "S", command)]
    assert reviewing(rows) == {7} and module.reviewer_processes(rows) == 1


@pytest.mark.parametrize("value", ["０７", "+7", "0_7", "0", "-1", "07"])
@pytest.mark.parametrize("option", ["--pr", "--attempt"])
@pytest.mark.parametrize("equals", [False, True])
def test_review_cli_and_processes_share_positive_integer_syntax(monkeypatch, value, option, equals):
    values = {"--pr": "7", "--attempt": "2", option: value}
    head = "a" * 40
    if equals:
        common = ["--private-key=/k", f"--attempt={values['--attempt']}", f"--pr={values['--pr']}"]
    else:
        common = ["--pr", values["--pr"], "--private-key", "/k", "--attempt", values["--attempt"]]
    run_args = ["--expect-head", head, *common]
    reviewed, looked_up = [], []
    monkeypatch.setattr(review, "load_identity", lambda *args: None)
    monkeypatch.setattr(review, "GitHubAppClient", lambda *args, **kwargs: nullcontext(
        SimpleNamespace(verify=lambda: None, identity=SimpleNamespace(repository=review.REPOSITORY),
                        bot_login="reviewer[bot]")))
    monkeypatch.setattr(review, "ExternalReview", lambda gateway: SimpleNamespace(
        review_pr=lambda pr, attempt, **binding: reviewed.append((pr, attempt, binding)) or {"verdict": "PASS"}))
    github = SimpleNamespace(pr=lambda pr: looked_up.append(pr) or {"head": head})

    expected = 7 if value == "07" else None
    for command in (("pilot1742.external_review", "review-pr", *common),
                    ("pilot1742.review_sweep", "run-review", *run_args)):
        numbers = set() if option == "--pr" and expected is None else {7}
        assert module._reviewer_pr_numbers(" ".join(command)) == numbers
    if expected is None:
        with pytest.raises(SystemExit) as direct, pytest.MonkeyPatch.context() as guard:
            guard.setattr(review, "load_identity", lambda *args: pytest.fail("无效参数不能读取 App 身份"))
            review.main(["review-pr", *common])
        with pytest.raises(SystemExit) as swept:
            module.run_review(run_args, github)
        assert direct.value.code == swept.value.code == 2
        assert reviewed == looked_up == []
    else:
        assert review.main(["review-pr", *common]) == module.run_review(run_args, github) == 0
        assert reviewed == [(7, int(values["--attempt"]), {"expect_head": expected_head, "expect_base": None,
                                                          "expect_run_id": None}) for expected_head in (None, head)]
        assert looked_up == [7]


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
    assert called == [["review-pr", "--pr", "5", "--attempt", "1", "--private-key", "/k",
                       "--expect-head", "b" * 40]]


def test_run_review_checks_base_and_forwards_frozen_identity(lane, monkeypatch, capsys):
    target = lane.target(1810, 1)
    run_command = module.run_review_command(
        target.pr_number, target.attempt, target.head_sha, "/k", base=target.base_sha, run_id=target.run_id)
    called = []
    monkeypatch.setattr(review, "main", lambda argv: called.append(argv) or 0)
    github = FakeGitHub(lane)

    assert module.run_review(run_command[4:], github) == 0
    expected = ["--expect-head", target.head_sha, "--expect-base", target.base_sha, "--expect-run-id", target.run_id]
    assert called == [["review-pr", "--pr", "1810", "--attempt", "1", "--private-key", "/k", *expected]]
    rows = [(10, 1, "S", " ".join(run_command)), (11, 1, "S", " ".join(["python", "-m",
             "pilot1742.external_review", *called[0]]))]
    assert reviewing(rows) == {target.pr_number} and module.reviewer_processes(rows) == 2

    _advance_main_mid_flight(lane)
    assert module.run_review(run_command[4:], github) == 3
    assert json.loads(capsys.readouterr().out)["action"] == "base-moved-not-reviewed"
    assert len(called) == 1 and [row["target"]["run_id"] for row in lane.status(target.pr_number)] == [target.run_id]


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
    github = FakeGitHub(lane, required=("deepagents/review",))
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    green(github, lane.gateway.pr["head"]["sha"])
    published_pass(lane, github=github)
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
    published_pass(lane, github=github)
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    actions = sweep.tick()
    assert acts(actions, 1805) == ["error", "evidence-insufficient"]   # 状态读不到：失败关闭
    assert ("disable", 1805) in github.calls
    assert "merged" in acts(actions, 1810)


@pytest.mark.parametrize(("listed", "details"), [(True, "502"), (True, "未挂载"), (False, "502")])
@pytest.mark.parametrize("write", ["merge", "update"])
def test_listed_auto_merge_blocks_other_writes(lane, monkeypatch, listed, details, write):
    sweep, _, github = make(lane, run=False, auto_merge=True, max_running=0)
    first, trigger, peer = 1810, 1811, 1812
    _more_pulls(lane, github, [trigger, peer])
    github._pr(trigger)["auto_merge"] = {"merge_method": "merge"} if listed else None
    if details == "502":
        github.fail[trigger] = {"pr"}
    head = lane.gateway.pr["head"]["sha"]
    if write == "merge":
        green(github, published_pass(lane, github=github).head_sha)
    else:
        github.states[first] = {"mergeable_state": "behind"}
    read, disable = github.pr, github.disable_auto_merge
    reads_after_withdrawal = []

    def read_pr(number):
        if ("disable", trigger) in github.calls:
            reads_after_withdrawal.append(number)
        return read(number)

    def withdraw(number):
        if number == trigger and listed:
            github.states[peer] = {"auto_merge": True}  # 对照：只在撤销后的复读能看到。
        disable(number)

    monkeypatch.setattr(github, "pr", read_pr)
    monkeypatch.setattr(github, "disable_auto_merge", withdraw)
    actions = sweep.tick()

    observations = [a for a in actions if a["action"] == "native-auto-merge-enabled"]
    if listed:
        assert len(observations) == 1 and f"#{trigger}" in observations[0]["reason"]
        assert acts(actions, first)[-1] == ("waiting" if write == "merge" else "behind-waiting")
        assert github.calls == [("disable", trigger), ("disable", peer)]
        assert reads_after_withdrawal == [first, peer]
    else:
        assert not observations and ("disable", trigger) in github.calls
        assert (write, first, head) in github.calls
        assert acts(actions, trigger) == ["error", "evidence-insufficient"]


@pytest.mark.parametrize("stage", ["required_checks", "allow_auto_merge"])
def test_listed_auto_merge_is_kept_when_gate_times_out(lane, monkeypatch, stage):
    sweep, _, github = make(lane, run=False, auto_merge=True, max_running=0)
    first, trigger = 1810, 1811
    _more_pulls(lane, github, [trigger])
    github._pr(trigger)["auto_merge"] = {"merge_method": "merge"}
    github.fail[trigger] = {"pr"}
    monkeypatch.setattr(github, stage, _hang)

    with pytest.raises(SourceUnreadable) as caught:
        sweep.tick()

    observations = [a for a in caught.value.actions if a["action"] == "native-auto-merge-enabled"]
    assert len(observations) == 1 and f"#{trigger}" in observations[0]["reason"]
    assert github.calls == [("disable", first), ("disable", trigger)]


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
    github.checks_by_head[lane.gateway.pr["head"]["sha"]] = {"deepagents/review": "failure"}
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    assert "behind-waiting" in acts(sweep.tick()) and github.calls == []


@pytest.mark.parametrize("source", ["commit_status", "check_run"])
def test_behind_failed_check_yields_queue_head(lane, source):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    _more_pulls(lane, github, [1811])
    pr = lane.gateway.pr
    number, head = pr["number"], pr["head"]["sha"]
    github.states[number] = github.states[1811] = {"mergeable_state": "behind"}
    green(github, head, **{review.CONTEXT: "failure"})
    github.review_statuses[head] = {"id": 1001, "sha": head, "description": "", "state": "success"}
    if source == "check_run":
        github.review_statuses[head].update(state="failure", source="check_run")
    pulls = github.open_pulls()
    actions = sweep.merge_actions(pulls, {pull["number"]: github.pr(pull["number"]) for pull in pulls})
    assert acts(actions) == ["behind-waiting"] and actions[0]["queue_head"] is False
    assert github.calls == [("update", 1811, github._pr(1811)["head"]["sha"])]


@pytest.mark.parametrize("change", ["check run 失败", "读取超时", "读取失败", "未变化"])
def test_update_rereads_review_status_once_under_both_locks(lane, monkeypatch, change):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    pr = lane.gateway.pr
    number, head = pr["number"], pr["head"]["sha"]
    github.states[number] = {"mergeable_state": "behind"}
    github.review_statuses[head] = {"state": "success", "sha": head}
    green(github, head)
    checks, status = github.checks, github.review_status
    check_reads, status_reads = [], []

    def read_checks(sha, bindings):
        check_reads.append(sha)
        return checks(sha, bindings)

    def read_status(sha, app_id):
        status_reads.append(sha)
        if len(status_reads) == 2:
            _assert_review_write_locks_held(lane, number, sha)
            if change == "check run 失败":
                return {"id": 1002, "sha": sha, "state": "failure", "description": "", "source": "check_run"}
            if change == "读取超时":
                _hang()
            if change == "读取失败":
                raise RuntimeError("HTTP 502")
        return status(sha, app_id)

    monkeypatch.setattr(github, "checks", read_checks)
    monkeypatch.setattr(github, "review_status", read_status)
    out = []
    if change == "读取超时":
        with pytest.raises(SourceUnreadable):
            sweep.merge_actions([pr], {number: github.pr(number)}, out=out)
    else:
        sweep.merge_actions([pr], {number: github.pr(number)}, out=out)
    expected = {"check run 失败": "behind-waiting", "读取超时": "evidence-insufficient",
                "读取失败": "evidence-insufficient", "未变化": "update-branch"}
    assert acts(out) == [expected[change]]
    assert check_reads == status_reads == [head, head]
    expected_writes = {"未变化": [("update", number, head)], "读取超时": [("disable", number)]}
    assert github.calls == expected_writes.get(change, [])


@pytest.mark.parametrize("remote_state", ["pending", "success"])
@pytest.mark.parametrize("local", ["BLOCK", "FAILED", "登记损坏"])
def test_behind_pr_with_local_failure_or_invalid_registration_yields_queue_head(lane, monkeypatch, remote_state, local):
    sweep, host, github = make(lane, run=False, auto_merge=True)
    _more_pulls(lane, github, [1811])
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    if local == "登记损坏":
        review._save(folder / "target.json", {**asdict(target), "review_contract": ""})
    else:
        state = "failure" if local == "BLOCK" else "error"
        review._save(folder / "outcome.json", {
            "run_id": target.run_id, "target": asdict(target), "verdict": local, "state": state,
            "publication": {"id": 1, "sha": target.head_sha, "state": state,
                            "description": review._status_description(target, state)},
        })
    for number in (1810, 1811):
        github.states[number] = {"mergeable_state": "behind"}
    github.checks_by_head[target.head_sha] = {review.CONTEXT: remote_state}
    github.review_statuses[target.head_sha] = {"state": remote_state, "sha": target.head_sha}
    status_reads = []
    read_status = github.review_status
    monkeypatch.setattr(github, "review_status", lambda head, app: status_reads.append(head) or read_status(head, app))

    actions = sweep.tick()

    assert next(a for a in actions if a.get("pr") == 1810 and a["action"] == "behind-waiting")["queue_head"] is False
    assert acts(actions, 1811)[-1] == "update-branch"
    other_head = github._pr(1811)["head"]["sha"]
    assert github.calls == [("update", 1811, other_head)] and not host.spawned
    # BLOCK 缺派发证据、登记损坏：都先被本地门拦下。1811 不报告审查检查，仍在计划与双锁内读取。
    assert status_reads == ([target.head_sha] if local == "FAILED" else []) + [other_head, other_head]


@pytest.mark.parametrize("remote_state", ["pending", "success"])
@pytest.mark.parametrize(("state", "journal_state", "outcome_kind"), [
    *((state, journal_state, outcome_kind)
      for state in ("failure", "error") for journal_state in ("pending", "done")
      for outcome_kind in ("未回填发布", "无裁决")),
    ("failure", "done", "已发布后漂移"),
    ("failure", None, "已发布后漂移"),
    ("failure", "损坏", "无裁决"),
    ("failure", "符号链接", "无裁决"),
])
def test_terminal_evidence_yields_queue_head_and_blocks_update_recheck(
        lane, monkeypatch, remote_state, state, journal_state, outcome_kind):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    _more_pulls(lane, github, [1811])
    pr = lane.gateway.pr
    number, head = pr["number"], pr["head"]["sha"]
    target = lane.target(number, 1)
    folder = lane.state_root / "runs" / target.key
    github.states[number] = github.states[1811] = {"mergeable_state": "behind"}
    green(github, head, **{review.CONTEXT: remote_state})
    github.review_statuses[head] = {"sha": head, "state": remote_state}

    def record_terminal():
        publication = {"id": 1002, "sha": head, "state": state,
                       "description": review._status_description(target, state)}
        journal = folder / "effects" / f"status-{state}.json"
        if journal_state == "done":
            review._save(journal, {"state": "done", "result": publication})
        elif journal_state == "pending":
            review._save(journal, {"state": "pending"})
        elif journal_state == "损坏":
            journal.parent.mkdir()
            journal.write_text("{")
        elif journal_state == "符号链接":
            original = journal.with_name("original.json")
            review._save(original, {"state": "done", "result": publication})
            journal.symlink_to(original)
        identity = {"run_id": target.run_id, "target": asdict(target)}
        if outcome_kind == "已发布后漂移":
            _settled_worker(folder, target, review._verifier_slot())
            review._save(folder / "outcome.json", {
                **identity, "verdict": "STALE", "stale_from_verdict": "BLOCK", "state": state, "publication": publication,
            })
        elif outcome_kind == "未回填发布":
            if state == "failure":
                _settled_worker(folder, target, review._verifier_slot())
            review._save(folder / "outcome.json", {
                **identity, "verdict": "BLOCK" if state == "failure" else "FAILED", "state": state,
            })

    pulls = github.open_pulls()
    states = {p["number"]: github.pr(p["number"]) for p in pulls}
    plan_one = sweep._plan_one

    def plan(pull, *args, **kwargs):
        result = plan_one(pull, *args, **kwargs)
        if pull["number"] == number:
            assert result[2] == "update"
            # 模拟控制器在巡检计划已选定追平后落下终态。
            record_terminal()
        return result

    with monkeypatch.context() as scoped:
        scoped.setattr(sweep, "_plan_one", plan)
        actions = sweep.merge_actions(pulls, states)
    assert acts(actions) == ["behind-waiting"] and not github.calls
    assert actions[0]["review_contract"] == "追平前复核发现新审查或状态变更"

    actions = sweep.merge_actions(pulls, states)
    assert acts(actions) == ["behind-waiting"] and actions[0]["queue_head"] is False
    assert acts(actions, 1811) == ["update-branch"]
    assert github.calls == [("update", 1811, github._pr(1811)["head"]["sha"])]


@pytest.mark.parametrize("case", [
    "无裁决待对账", "无裁决无结果", "无裁决有结果", "无结果", "ID 冲突",
    "ID 非正整数", "SHA 不符", "状态不符", "描述不符", "未生效却已发布",
    "空裁决待对账", "空裁决已发送", "其他 run 的裁决", "PASS 待对账",
    "裁决缺 verdict", "裁决缺 state", "STALE 缺来源裁决", "发布记录畸形",
    "有效双 PASS", "有效沿用 PASS", "有效未发布 STALE",
])
def test_update_requires_consistent_success_journal_in_plan_and_under_locks(lane, monkeypatch, case):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    _more_pulls(lane, github, [1811])
    target = published_pass(lane, github=github, reused=case == "有效沿用 PASS")
    number, head = target.pr_number, target.head_sha
    folder = lane.state_root / "runs" / target.key
    green(github, head)
    if case == "有效未发布 STALE":
        green(github, head, **{review.CONTEXT: "pending"})
        github.review_statuses[head] = {"sha": head, "state": "pending"}
    github.states[number] = github.states[1811] = {"mergeable_state": "behind"}
    pulls = github.open_pulls()
    states = {p["number"]: github.pr(p["number"]) for p in pulls}
    original_status = github.review_status
    reads = []

    def read_status(sha, app_id):
        if sha == head:
            reads.append(sha)
        if sha == head and len(reads) == 2:
            _assert_review_write_locks_held(lane, number, head)
            outcome_path = folder / "outcome.json"
            outcome = review._read(outcome_path)
            result = dict(outcome["publication"])
            journal = {"state": "done", "result": result}
            if case in ("空裁决待对账", "空裁决已发送"):
                review._save(outcome_path, {})
            elif case == "其他 run 的裁决":
                review._save(outcome_path, {**outcome, "run_id": str(uuid.uuid4())})
            elif case.startswith("裁决缺 "):
                del outcome[case.split()[-1]]
                review._save(outcome_path, outcome)
            elif case == "STALE 缺来源裁决":
                review._save(outcome_path, {**outcome, "verdict": "STALE"})
            elif case == "发布记录畸形":
                review._save(outcome_path, {**outcome, "publication": {**result, "description": "未绑定本轮"}})
            elif case == "有效未发布 STALE":
                del outcome["publication"]
                review._save(outcome_path, {**outcome, "verdict": "STALE"})
                return original_status(sha, app_id)
            if case.startswith("无裁决"):
                outcome_path.unlink()
            if case in ("无裁决待对账", "空裁决待对账", "PASS 待对账"):
                journal = {"state": "pending"}
            elif case in ("无裁决无结果", "无结果"):
                del journal["result"]
            elif case == "未生效却已发布":
                journal = {"state": "reconciled_not_applied"}
            elif case == "ID 冲突":
                result["id"] += 1
            elif case == "ID 非正整数":
                result["id"] = True
            elif case == "SHA 不符":
                result["sha"] = "0" * 40
            elif case == "状态不符":
                result["state"] = "failure"
            elif case == "描述不符":
                result["description"] = "success"
            review._save(folder / "effects" / "status-success.json", journal)
        return original_status(sha, app_id)

    allowed = case.startswith("有效")
    with monkeypatch.context() as scoped:
        scoped.setattr(github, "review_status", read_status)
        actions = sweep.merge_actions(pulls, states)
    assert acts(actions, number) == ["update-branch" if allowed else "behind-waiting"]
    assert github.calls == ([("update", number, head)] if allowed else [])

    github.calls.clear()
    actions = sweep.merge_actions(pulls, states)
    assert acts(actions, number) == ["update-branch" if allowed else "behind-waiting"]
    if not allowed:
        assert actions[0]["queue_head"] is False
    expected = (number, head) if allowed else (1811, github._pr(1811)["head"]["sha"])
    assert github.calls == [("update", *expected)]


@pytest.mark.parametrize("change", [
    "未变化", "check run 失败", "远端否决", "远端错误", "本地否决", "本地错误", "仅本地发布记录", "登记损坏", "新审进程", "复核超时",
])
def test_update_rechecks_local_and_remote_gate_under_both_locks(lane, monkeypatch, change):
    sweep, host, github = make(lane, run=False, auto_merge=True)
    pr = lane.gateway.pr
    number, head = pr["number"], pr["head"]["sha"]
    lane.target(number, 1)
    github.states[number] = {"mergeable_state": "behind"}
    green(github, head, **{review.CONTEXT: "pending"})
    github.review_statuses[head] = {"sha": head, "state": "pending"}
    _more_pulls(lane, github, [1811])
    other = published_pass(lane, github._pr(1811), github)
    green(github, other.head_sha)
    plan_one, read_status, read_rows = sweep._plan_one, github.review_status, sweep.rows
    pr_lock, head_lock, update = lane._pr_lock, module.head_status, github.update_branch
    held, reads = [], []

    @contextmanager
    def track_pr(n, *, blocking=True):
        assert not held
        with pr_lock(n, blocking=blocking):
            if blocking:
                yield  # 计划阶段注入重审登记，仍走审查入口的阻塞锁。
                return
            held.append(n)
            try:
                yield
            finally:
                held.pop()

    @contextmanager
    def track_head(locks, repo, sha):
        assert held == [number if sha == head else other.pr_number]
        with head_lock(locks, repo, sha):
            held.append(sha)
            try:
                yield
            finally:
                held.pop()

    def plan(pull, *args, **kwargs):
        result = plan_one(pull, *args, **kwargs)
        if pull["number"] != number:
            return result
        assert result[2] == "update" and not held
        if change == "check run 失败":
            github.review_statuses[head] = {"id": 1002, "sha": head, "state": "failure",
                                            "description": "", "source": "check_run"}
        elif change in ("远端否决", "远端错误", "本地否决", "本地错误", "仅本地发布记录", "登记损坏"):
            latest = lane.target(number, 2)
            folder = lane.state_root / "runs" / latest.key
            state = "failure" if change.endswith("否决") else "error"
            terminal = {"id": 1002, "sha": head, "state": state,
                        "description": review._status_description(latest, state)}
            identity = {"run_id": latest.run_id, "target": asdict(latest)}
            if change.startswith("远端"):
                github.review_statuses[head] = terminal
            elif change.startswith("本地"):
                slots = [*MODELS, review._verifier_slot()] if state == "failure" else []
                for slot in slots:
                    _settled_worker(folder, latest, slot)
                review._save(folder / "outcome.json", {**identity, "verdict": "BLOCK" if state == "failure" else "FAILED",
                                                       "state": state, "publication": terminal, "dispatched_slots": slots})
                github.review_statuses[head] = {"state": "pending"}
            elif change == "仅本地发布记录":
                review._save(folder / "outcome.json", {**identity, "publication": terminal})
                github.review_statuses[head] = {"state": "pending"}
            else:
                review._save(folder / "target.json", {**asdict(latest), "review_contract": None})
                github.review_statuses[head] = {"state": "pending"}
        elif change == "新审进程":
            host.rows.append((4999, 1, "S", f"python -m pilot1742.external_review review-pr --attempt 2 --pr={number}"))
        return result

    def latest_status(sha, app):
        if sha == head:
            reads.append(tuple(held))
            if held and change == "复核超时":
                raise SourceUnreadable("审查状态", TimeoutError("追平前读取超时"))
        return read_status(sha, app)

    def rows():
        if held:
            assert len(held) == 2
        return read_rows()

    def update_under_locks(n, sha):
        assert held == [n, sha]
        update(n, sha)

    monkeypatch.setattr(sweep, "_plan_one", plan)
    monkeypatch.setattr(sweep, "rows", rows)
    monkeypatch.setattr(github, "review_status", latest_status)
    monkeypatch.setattr(lane, "_pr_lock", track_pr)
    monkeypatch.setattr(module, "head_status", track_head)
    monkeypatch.setattr(github, "update_branch", update_under_locks)
    pulls = github.open_pulls()
    states = {p["number"]: github.pr(p["number"]) for p in pulls}
    out = []
    if change == "复核超时":
        with pytest.raises(SourceUnreadable, match="追平前读取超时"):
            sweep.merge_actions(pulls, states, out=out)
        assert acts(out) == ["evidence-insufficient"]
        assert out[-1]["auto_merge_withdrawn"] and github.calls == [("disable", number)]
    else:
        actions = sweep.merge_actions(pulls, states)
        assert acts(actions, other.pr_number) == ["merged"]
        if change == "未变化":
            assert acts(actions) == ["update-branch"]
            assert github.calls == [("update", number, head), ("merge", other.pr_number, other.head_sha)]
        else:
            assert acts(actions) == ["behind-waiting"]
            assert actions[0]["review_contract"] == "追平前复核发现新审查或状态变更"
            assert github.calls == [("merge", other.pr_number, other.head_sha)]
    assert reads == ([()] if change in ("登记损坏", "新审进程") else [(), (number, head)])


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
    assert acts(actions) == ["behind-awaiting-update", "update-branch"]  # 不重审旧 head；先追平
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
    github.checks_by_head[head] = {"deepagents/review": "pending", "ci-ok": "success", "DevSkim": "success"}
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


BOUND = [{"context": "deepagents/review", "app_id": 5486877}, {"context": "ci-ok", "app_id": 15368}]


@pytest.mark.parametrize(("rules", "trusted"), [
    ({"strict": True, "checks": BOUND}, {"deepagents/review": 5486877, "ci-ok": 15368}),
    ({"strict": False, "checks": BOUND}, {}),
    ({"strict": True, "checks": [BOUND[0], {"context": "ci-ok", "app_id": None}, {"context": "x", "app_id": -1}]},
     {"deepagents/review": 5486877}),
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
    published_pass(lane, github=github)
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


@pytest.mark.parametrize("local", ["成功待对账", "失败已发布", "裁决损坏", "有效 PASS", "仅登记", "未登记"])
def test_current_pr_waiting_for_ci_yields_queue_head_when_local_outcome_blocks(lane, local):
    sweep, host, github = make(lane, run=False, auto_merge=True, max_running=0)
    _more_pulls(lane, github, [1811])
    head = github._pr(1810)["head"]["sha"]
    green(github, head, **{"ci-ok": "pending"})
    github.states[1811] = {"mergeable_state": "behind"}
    if local == "仅登记":
        lane.target(1810, 1)
    elif local != "未登记":
        target = published_pass(lane, github=github)
        folder = lane.state_root / "runs" / target.key
        path = folder / "outcome.json"
        outcome = review._read(path)
        publication = outcome.pop("publication")
        if local == "失败已发布":
            publication.update(state="failure", description=review._status_description(target, "failure"))
            review._save(folder / "effects" / "status-failure.json", {"state": "done", "result": publication})
        elif local == "成功待对账":
            review._save(folder / "effects" / "status-success.json", {"state": "pending"})
        elif local == "裁决损坏":
            outcome["state"] = "invalid"
        else:
            review._save(folder / "effects" / "status-success.json", {"state": "done", "result": publication})
        review._save(path, outcome)

    actions = sweep.tick()

    expected = "queued" if local in ("有效 PASS", "仅登记", "未登记") else "needs-reconcile"
    assert acts(actions, 1810) == [expected, "waiting"] and not host.spawned
    front = next(a for a in actions if a.get("pr") == 1810 and a["action"] == "waiting")
    allowed = local in ("有效 PASS", "仅登记", "未登记")
    assert front["checks"]["ci-ok"] == "pending" and front["queue_head"] is allowed
    assert acts(actions, 1811)[-1] == ("behind-waiting" if allowed else "update-branch")
    assert github.calls == ([] if allowed else [("update", 1811, github._pr(1811)["head"]["sha"])])


@pytest.mark.parametrize("stuck", ["review-failure", "dirty", "ci-failure", "needs-operator"])
def test_stuck_pr_does_not_hold_the_queue_head(lane, stuck):
    """队首卡住（独审已判失败、冲突、不落后却 CI 失败、审查要操作员处理）时，下一个落后的 PR 接替队首被追平。"""
    github = FakeGitHub(lane)
    _more_pulls(lane, github, [1811])
    head = lane.gateway.pr["head"]["sha"]
    github.states[1811] = {"mergeable_state": "behind"}
    github.states[1810] = {"mergeable_state": {"review-failure": "behind", "dirty": "dirty"}.get(stuck, "blocked")}
    if stuck == "review-failure":
        github.checks_by_head[head] = {"deepagents/review": "failure"}
    elif stuck == "ci-failure":
        github.checks_by_head[head] = {"ci-ok": "failure"}
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    if stuck == "needs-operator":
        sweep.decide = lambda pr, *rest, base=None: (("needs-operator", None) if pr["number"] == 1810
                                                    else ("behind-awaiting-update", None))
    sweep.tick()
    assert updates(github) == [("update", 1811, f"{1811:040d}")]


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
    published_pass(lane, github=github)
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


def _watch_host_git(monkeypatch):
    real_git = review._git
    calls = []

    def bounded_plumbing(root, *args, **kwargs):
        calls.append(args)
        assert args[0] != "diff", "宿主巡检不能生成文本补丁"
        assert kwargs.get("timeout") == 15.0, "宿主 Git 检查须限时"
        return real_git(root, *args, **kwargs)

    def full_patch_forbidden(*args, **kwargs):
        pytest.fail("宿主巡检不能解析完整补丁或重验工蜂证据")

    monkeypatch.setattr(review, "_git", bounded_plumbing)
    monkeypatch.setattr(module, "_git", bounded_plumbing)
    monkeypatch.setattr(review, "frozen_patch", full_patch_forbidden)
    monkeypatch.setattr(review.ExternalReview, "_reverify_graded", full_patch_forbidden)
    return calls


def test_launch_order_skips_git_for_registered_head_or_no_history(lane, monkeypatch):
    sweep, _, github = make(lane, run=False)
    _more_pulls(lane, github, [1811])
    published_pass(lane, github=github)
    calls = _watch_host_git(monkeypatch)

    assert [pr["number"] for pr in sweep.launch_order(github.open_pulls(), set())] == [1810, 1811]
    assert calls == []


def test_launch_order_falls_back_to_push_time_on_git_timeout(lane, env, monkeypatch):
    lane.review_pr(1810)
    _external_review._advance_main(lane, env)
    sweep, _, github = make(lane, run=False)
    other = copy.deepcopy(lane.gateway.pr)
    other["number"], other["head"]["sha"] = 1811, "f" * 40
    github.extra_pulls.append(other)
    github.committed = {other["head"]["sha"]: _ago(1), lane.gateway.pr["head"]["sha"]: _ago(10)}
    calls = []

    def git_timeout(root, *args, timeout=None):
        calls.append(args[0])
        assert timeout == 15.0
        raise subprocess.TimeoutExpired(args, timeout)

    monkeypatch.setattr(review, "_git", git_timeout)
    assert [pr["number"] for pr in sweep.launch_order(github.open_pulls(), set())] == [1811, 1810]
    assert calls == ["merge-base"]


@pytest.mark.skipif(not hasattr(_external_review, "_advance_main"), reason="需要 #1913 的补丁沿用与 _advance_main")
@pytest.mark.parametrize("entry", ["tick", "launch_order"])
@pytest.mark.parametrize("supervisor_live", [False, True])
def test_reuse_eligible_pr_launches_before_fresh_full_review(lane, env, monkeypatch, entry, supervisor_live):
    """1810 追平后补丁不变、可沿用已发布的 PASS（约 1 分钟）：排在号码更小、推送更新、要完整双审的 1809 前面。"""
    sweep, _, _ = make(lane)
    assert acts(sweep.tick()) == ["launch"]           # 1810 在旧 head 上完整双审、发布 PASS
    reviewed = lane.gateway.pr["head"]["sha"]
    historical = next((lane.state_root / "runs").glob("r*-p1810-*/target.json")).parent
    _external_review._advance_main(lane, env)          # main 前进、PR 追平：新 head，补丁不变
    github = FakeGitHub(lane)
    full = copy.deepcopy(lane.gateway.pr)
    full["number"], full["head"]["sha"] = 1809, reviewed  # 1809 从没审过：完整双审
    github.extra_pulls.append(full)
    github.committed = {reviewed: _ago(1), lane.gateway.pr["head"]["sha"]: _ago(10)}
    sweep, host, _ = make(lane, run=False, github=github, max_running=1)
    if supervisor_live:
        host.rows.append((7, 7, "S", f"supervisor --output-dir {historical}/{MODELS[0]}"))
    reads = []

    def read_rows():
        reads.append(None)
        return list(host.rows)

    def unbounded_ps():
        pytest.fail("巡检沿用排序不得调用无超时的进程表读取")

    monkeypatch.setattr(sweep, "rows", read_rows)
    monkeypatch.setattr(review, "_ps_rows", unbounded_ps)
    calls = _watch_host_git(monkeypatch)
    order = [1809, 1810] if supervisor_live else [1810, 1809]
    if entry == "tick":
        actions = sweep.tick()
        assert launched(actions) == order[:1] and acts(actions, order[1]) == ["queued"]
        assert [a["pr"] for a in actions if a.get("pr")] == order
    else:
        assert [pr["number"] for pr in sweep.launch_order(github.open_pulls(), set())] == order
    assert len(reads) == 1
    assert any(args[0] == "diff-tree" for args in calls)


def test_launch_order_propagates_process_table_timeout(lane, monkeypatch):
    sweep, _, github = make(lane, run=False)
    timeout = subprocess.TimeoutExpired(["ps"], 15)

    def read_rows():
        raise timeout

    monkeypatch.setattr(sweep, "rows", read_rows)
    with pytest.raises(SourceUnreadable) as caught:
        sweep.launch_order(github.open_pulls(), set())
    assert caught.value.source == "host process table" and caught.value.__cause__ is timeout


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

    def child(number, attempt, head, log, base, run_id):  # 子进程失败即退出，巡检只拿到 PID。
        host.spawned.append((number, attempt, head))
        with pytest.raises(IdentityError):
            lane.review_pr(number, attempt, expect_head=head, expect_base=base, expect_run_id=run_id)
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
    github.checks = lambda head, bindings: {name: state for name, state in github.checks_by_head.get(head, {}).items()
                                            if name in bindings}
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
    for call in (cli.open_pulls, lambda: cli.pr(5), lambda: cli.checks("a" * 40, BINDINGS),
                 lambda: cli.review_status("a" * 40, 5664795), cli.required_checks,
                 lambda: cli.pr_files(5), lambda: cli.merge(5, "a" * 40), lambda: cli.update_branch(5, "a" * 40),
                 lambda: cli.disable_auto_merge(5)):
        with pytest.raises(SourceUnreadable) as caught:
            call()
        assert "timed out after 7s" in str(caught.value) and caught.value.source.startswith("github")
    assert seen and all(t == 7 for t in seen)
    assert module.GhCli().timeout == module.GH_TIMEOUT_SECONDS > 0


@pytest.mark.parametrize("where", ["pr", "checks", "review_status", "required_checks"])
def test_timeout_mid_round_skips_the_round_without_merging(lane, capsys, where):
    """超时发生在本轮中途：整轮作废、记一行写明哪个源，不合入；serve 钩子不抛出，下一轮照常。"""
    clock = Clock()
    github = FakeGitHub(lane)
    green(github, lane.gateway.pr["head"]["sha"])
    published_pass(lane, github=github)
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


def test_green_but_unmergeable_pr_does_not_hold_the_queue_head(lane):
    """opus 低：不落后、三项全绿却停在 blocked（main 另有未满足的规则）的 PR 不占队首，下一个落后的照常追平。"""
    github = FakeGitHub(lane)
    _more_pulls(lane, github, [1811])
    github.states[1810] = {"mergeable_state": "blocked"}
    github.states[1811] = {"mergeable_state": "behind"}
    green(github, lane.gateway.pr["head"]["sha"])
    sweep, _, _ = make(lane, run=False, github=github, auto_merge=True)
    actions = sweep.tick()
    assert updates(github) == [("update", 1811, f"{1811:040d}")]
    assert next(a for a in actions if a.get("pr") == 1810 and a["action"] == "waiting")["queue_head"] is False


def test_done_with_mismatched_remote_status_does_not_hold_queue_head(lane):
    sweep, host, github = make(lane, run=False, auto_merge=True)
    _more_pulls(lane, github, [1811])
    github.states[1811] = {"mergeable_state": "behind"}
    target = published_pass(lane, github=github)
    head = target.head_sha
    green(github, head)
    github.review_statuses[head].update(id=10_002, description="另一轮在同一 head 发布的终态")

    actions = sweep.tick()
    assert acts(actions) == ["done", "waiting"] and not host.spawned
    assert next(a for a in actions if a.get("pr") == 1810 and a["action"] == "waiting")["queue_head"] is False
    assert acts(actions, 1811)[-1] == "update-branch"
    assert github.calls == [("update", 1811, f"{1811:040d}")]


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
    published_pass(lane, github._pr(1805), github)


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
    assert github.calls == [("disable", 1805), ("disable", 1810)]  # 列表已观测到挂载，旧的未挂载快照不可信。


def test_auto_merge_state_missing_from_pull_list_counts_as_armed(lane):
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
    green(github, f"{1805:040d}")
    green(github, lane.gateway.pr["head"]["sha"])
    published_pass(lane, github._pr(1805), github)
    published_pass(lane, github=github)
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
    timed_out = next(a for a in lines if a.get("pr") == 1810 and a["action"] == "write-unknown")
    assert timed_out["auto_merge_withdrawn"] and github.calls == [("disable", 1810)]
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
    calls = []
    def run(command, **kwargs):
        calls.append({"command": command, **kwargs})
    # 只拦截 sweep 的 fetch；提交预检仍走 external_review 的真实本地 git。
    monkeypatch.setattr(module, "subprocess", SimpleNamespace(run=run, CalledProcessError=subprocess.CalledProcessError))
    monkeypatch.setenv("HOME", str(tmp_path))
    monkeypatch.setenv("GH_TOKEN", "must-not-leak")
    monkeypatch.setenv("GITHUB_TOKEN", "must-not-leak")
    module.fetcher(tmp_path, "https://github.com/Newchanlun/NewChanlun.git")(7, "a" * 40, "b" * 40)
    seen, = calls
    command = seen["command"]
    helpers = [command[i + 1] for i, part in enumerate(command) if part == "-c" and
               command[i + 1].startswith("credential.helper=")]
    assert helpers == ["credential.helper=", "credential.helper=!gh auth git-credential"]
    assert command[command.index("fetch"):] == ["fetch", "--no-tags", "--quiet",
                                                "https://github.com/Newchanlun/NewChanlun.git", "main", "pull/7/head"]
    assert seen["timeout"] == module.FETCH_TIMEOUT_SECONDS == 120
    assert seen["env"]["HOME"] == str(tmp_path) and seen["env"]["GIT_TERMINAL_PROMPT"] == "0"
    assert not {"GH_TOKEN", "GITHUB_TOKEN"} & set(seen["env"])


def test_fetcher_does_not_fetch_after_commit_probe_timeout(monkeypatch, tmp_path):
    timeout = subprocess.TimeoutExpired("git cat-file", module.GIT_CHECK_TIMEOUT_SECONDS)

    def stalled(*args, **kwargs):
        assert kwargs["timeout"] == module.GIT_CHECK_TIMEOUT_SECONDS
        raise timeout

    monkeypatch.setattr(review, "_git", stalled)
    monkeypatch.setattr(module, "fetch_command", lambda *_args, **_kwargs: pytest.fail("不应发起 fetch"))
    with pytest.raises(subprocess.TimeoutExpired) as failure:
        module.fetcher(tmp_path)(7, "a" * 40, "b" * 40)
    assert failure.value is timeout


# ---- 第五轮（9ab8a495，run ba9fcac2）：原生 auto-merge 在仓库层关掉，sweep 每轮核对 ----

@pytest.mark.parametrize("setting", ["enabled", "unreadable"])
def test_repo_allowing_native_auto_merge_blocks_all_merges_and_updates(lane, setting):
    """有写权限的人能在两轮之间给触及两类的 PR 挂原生 auto-merge，sweep 看不见。所以仓库设置 allow_auto_merge
    必须是 false：为 true 或读不到时本轮谁都不合入、不追平，记 native-auto-merge-enabled；撤 auto-merge 照常做。"""
    github = FakeGitHub(lane)
    _more_pulls(lane, github, [1805, 1811])
    green(github, f"{1805:040d}")                                   # 本可合入
    published_pass(lane, github._pr(1805), github)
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


@pytest.mark.parametrize("setting", ["enabled", "unreadable"])
def test_initial_native_gate_withdraws_armed_waiting_pulls(lane, setting):
    sweep, _, github = make(lane, run=False, auto_merge=True, max_running=0)
    _more_pulls(lane, github, [1811, 1812])
    for number in (1810, 1811, 1812):
        head = github._pr(number)["head"]["sha"]
        green(github, head)
        github.review_statuses[head] = {"sha": head, "state": "success", "description": "旧契约已通过"}
    github.states[1810] = {"auto_merge": True}
    github.states[1811] = {"auto_merge": True, "mergeable_state": "behind"}
    github.allow_auto_merge = (lambda: True) if setting == "enabled" else _raise

    actions = sweep.tick()
    assert acts(actions, 1810) == ["queued", "waiting"]
    assert acts(actions, 1811)[-1] == "behind-waiting"
    assert github.calls == [("disable", 1810), ("disable", 1811)]
    assert [a["pr"] for a in actions if a.get("auto_merge_withdrawn")] == [1810, 1811]


@pytest.mark.parametrize(("first_write", "mount"), [
    (None, "初读"), (None, "复读开启"), (None, "复读不明"), (None, "仓库已开启"),
    ("merge", "复读开启"), ("update", "复读开启"), ("merge", "复读不明"), ("update", "复读不明"),
    ("merge", "初读不明"), ("update", "初读不明"),
])
def test_planning_native_observation_cancels_all_writes_and_rechecks_waiting_peers(
        lane, monkeypatch, first_write, mount):
    sweep, _, github = make(lane, run=False, auto_merge=True, max_running=0)
    first = lane.gateway.pr["number"]
    trigger, following = first + 1, first + 2
    _more_pulls(lane, github, [trigger, following])
    if mount == "仓库已开启":
        github.allow_auto_merge = lambda: True
    if first_write == "merge":
        green(github, published_pass(lane, github=github).head_sha)
    elif first_write == "update":
        github.states[first] = {"mergeable_state": "behind"}
    if first_write is not None:
        green(github, published_pass(lane, github._pr(following), github).head_sha)
    read, disable, plan = github.pr, github.disable_auto_merge, sweep._plan_one
    cli = module.GhCli()
    reads = {n: 0 for n in (first, trigger, following)}
    first_plan = []

    def raw_response(method, endpoint):
        n = int(endpoint.rsplit("/", 1)[1])
        assert (method, endpoint) == ("api", f"repos/{cli.repository}/pulls/{n}")
        reads[n] += 1
        state = read(n)
        raw = {**state,
               "head": {"sha": state["head"], "repo": {"id": state["head_repo_id"]}},
               "base": {"sha": state["base"], "ref": state["base_ref"], "repo": {"id": state["base_repo_id"]}},
               "auto_merge": {"merge_method": "squash"} if state["auto_merge"] else None}
        if n == trigger and reads[n] == (1 if mount.startswith("初读") else 2):
            if mount.endswith("不明"):
                raw.pop("auto_merge")
            else:
                raw["auto_merge"] = {"merge_method": "squash"}
        return json.dumps(raw)

    def remember_plan(pr, *args, **kwargs):
        result = plan(pr, *args, **kwargs)
        if pr["number"] == first:
            first_plan.append(result[2])
        return result

    def withdraw(n):
        if n == trigger:
            # 其他 PR 分类已完成，计划中的挂载快照都是 False。
            for peer in (first, following):
                github.states.setdefault(peer, {})["auto_merge"] = True
        disable(n)

    monkeypatch.setattr(cli, "_gh", raw_response)
    monkeypatch.setattr(github, "pr", cli.pr)
    monkeypatch.setattr(github, "disable_auto_merge", withdraw)
    monkeypatch.setattr(sweep, "_plan_one", remember_plan)
    actions = sweep.tick()

    planned = None if mount == "初读不明" else first_write
    assert first_plan == [planned] and reads == {first: 3, trigger: 2, following: 3}
    assert [a["action"] for a in actions if "pr" not in a] == ["native-auto-merge-enabled"]
    assert github.calls == [("disable", n) for n in (trigger, first, following)]
    assert acts(actions, trigger)[-1] == "waiting"
    assert acts(actions, first)[1] == ("behind-waiting" if first_write == "update" else "waiting")
    assert next(a for a in actions if a.get("pr") == first and "gate" in a)[
        "gate"] == "本轮未能确认 allow_auto_merge=false"


def test_planning_native_observation_invalidates_earlier_snapshots_on_timeout(lane, monkeypatch):
    sweep, _, github = make(lane, run=False, auto_merge=True, max_running=0)
    first, trigger = lane.gateway.pr["number"], 1811
    _more_pulls(lane, github, [trigger])
    read, checks, files = github.pr, github.checks, github.pr_files

    def read_files(n):
        if n == trigger:
            github.states[trigger] = {"auto_merge": True}
        return files(n)

    def read_checks(head, bindings):
        if head == github._pr(trigger)["head"]["sha"]:
            _hang()
        return checks(head, bindings)

    monkeypatch.setattr(github, "pr_files", read_files)
    monkeypatch.setattr(github, "checks", read_checks)
    with pytest.raises(SourceUnreadable) as caught:
        sweep.tick()
    assert read(first)["auto_merge"] is False
    assert any(a["action"] == "native-auto-merge-enabled" for a in caught.value.actions)
    assert github.calls == [("disable", first), ("disable", trigger)]


def test_initial_native_gate_keeps_armed_waiting_pull_in_fail_closed(lane, monkeypatch):
    sweep, _, github = make(lane, run=False, auto_merge=True, max_running=0)
    _more_pulls(lane, github, [1811])
    github.states[1810] = {"auto_merge": True}
    github.allow_auto_merge = lambda: True
    files = github.pr_files
    monkeypatch.setattr(github, "pr_files", lambda n: _hang() if n == 1811 else files(n))

    with pytest.raises(SourceUnreadable) as caught:
        sweep.tick()
    assert acts(caught.value.actions, 1810)[-1] == "fail-closed-withdraw"
    assert acts(caught.value.actions, 1811)[-1] == "fail-closed-withdraw"
    assert github.calls == [("disable", 1810), ("disable", 1811)]


@pytest.mark.parametrize("stage", ["required_checks", "allow_auto_merge", "下一张详情"])
@pytest.mark.parametrize("mount", [True, None], ids=["已挂载", "状态不明"])
def test_initial_native_observation_and_timeout_withdraw_all_active_pulls(lane, monkeypatch, stage, mount):
    sweep, _, github = make(lane, run=False, auto_merge=True, max_running=0)
    first, trigger, last = 1810, 1811, 1812
    _more_pulls(lane, github, [trigger, last] if stage == "下一张详情" else [trigger])
    github.states[trigger] = {"auto_merge": mount}
    assert github.pr(first)["auto_merge"] is False
    if stage == "下一张详情":
        read = github.pr
        monkeypatch.setattr(github, "pr", lambda number: _hang() if number == last else read(number))
    else:
        monkeypatch.setattr(github, stage, _hang)

    with pytest.raises(SourceUnreadable) as caught:
        sweep.tick()

    expected = [first, trigger, last] if stage == "下一张详情" else [first, trigger]
    assert github.calls == [("disable", number) for number in expected]
    if stage != "下一张详情":
        assert [a["action"] for a in caught.value.actions if "pr" not in a] == ["native-auto-merge-enabled"]


def test_enabled_native_gate_and_planning_timeout_withdraw_earlier_unarmed_pull(lane, monkeypatch):
    sweep, _, github = make(lane, run=False, auto_merge=True, max_running=0)
    first, last = 1810, 1811
    _more_pulls(lane, github, [last])
    files = github.pr_files
    classified = []

    def read_files(number):
        if number == last:
            assert classified == [first]
            _hang()
        return files(number)

    plan = sweep._plan_one

    def remember_plan(pr, *args, **kwargs):
        result = plan(pr, *args, **kwargs)
        classified.append(pr["number"])
        return result

    monkeypatch.setattr(github, "allow_auto_merge", lambda: True)
    monkeypatch.setattr(github, "pr_files", read_files)
    monkeypatch.setattr(sweep, "_plan_one", remember_plan)
    with pytest.raises(SourceUnreadable) as caught:
        sweep.tick()

    assert github.calls == [("disable", first), ("disable", last)]
    assert [a["action"] for a in caught.value.actions if "pr" not in a] == ["native-auto-merge-enabled"]


@pytest.mark.parametrize("checks", ["正常", "读取失败", "读取超时"])
@pytest.mark.parametrize("setting", ["enabled", "unreadable"])
def test_initial_native_gate_withdraws_pr_armed_after_first_read(lane, monkeypatch, checks, setting):
    sweep, _, github = make(lane, run=False, auto_merge=True, max_running=0)
    number = lane.gateway.pr["number"]
    read_pr, read_checks = github.pr, github.checks
    reads = []

    def read(n):
        reads.append(n)
        return {**read_pr(n), "auto_merge": len(reads) > 1}

    def check(*args):
        assert len(reads) == 2
        if checks == "读取超时":
            _hang()
        if checks == "读取失败":
            raise OSError("检查不可读")
        return read_checks(*args)

    monkeypatch.setattr(github, "pr", read)
    monkeypatch.setattr(github, "checks", check)
    monkeypatch.setattr(github, "allow_auto_merge", (lambda: True) if setting == "enabled" else _raise)
    if checks == "读取超时":
        with pytest.raises(SourceUnreadable) as caught:
            sweep.tick()
        assert acts(caught.value.actions, number)[-1] == "fail-closed-withdraw"
    else:
        actions = sweep.tick()
        assert acts(actions, number)[-1] == ("waiting" if checks == "正常" else "evidence-insufficient")
        assert actions[-1]["auto_merge_withdrawn"]
    assert github.calls == [("disable", number)]


def test_repo_with_native_auto_merge_disabled_merges_normally(lane):
    github = FakeGitHub(lane)
    green(github, lane.gateway.pr["head"]["sha"])
    published_pass(lane, github=github)
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    actions = sweep.tick()
    assert "native-auto-merge-enabled" not in [a["action"] for a in actions] and "merged" in acts(actions)


@pytest.mark.parametrize(("payload", "allowed"), [({"allow_auto_merge": False}, False), ({"allow_auto_merge": True}, True),
                                                  ({}, True), ({"allow_auto_merge": None}, True)])
def test_gh_reads_allow_auto_merge_and_only_trusts_explicit_false(monkeypatch, payload, allowed):
    cli = module.GhCli("Newchanlun/NewChanlun")
    calls = []
    monkeypatch.setattr(cli, "_gh", lambda *args: calls.append(args) or json.dumps(payload))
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


@pytest.mark.parametrize("resolved_app_id", [5664795, 1])
def test_gh_review_status_reads_latest_bound_bot_status(monkeypatch, resolved_app_id):
    cli = module.GhCli("Newchanlun/NewChanlun")
    head = "a" * 40
    bot = "newchanlun-review-gate"
    genuine = {**_status("deepagents/review", "pending", f"{bot}[bot]"), "id": 3, "description": "当前轮"}
    statuses = [{**genuine, "id": 7, "context": "ci-ok"},
                {**genuine, "id": 6, "creator": {"login": f"{bot}[bot]", "type": "User"}},
                {**genuine, "id": 5, "creator": {"login": "其他应用[bot]", "type": "Bot"}},
                {**genuine, "id": 4, "sha": "b" * 40}, genuine,
                {**genuine, "id": 2, "sha": head, "state": "success", "description": "前一轮"}]
    gh = _gh_fake(statuses, [], {bot: resolved_app_id})
    paths = []

    def fetch(*args):
        paths.append(next(a for a in args if a.startswith(("repos/", "apps/"))))
        return gh(*args)

    monkeypatch.setattr(cli, "_gh", fetch)
    if resolved_app_id == 5664795:
        status = cli.review_status(head, 5664795)
        assert f"repos/Newchanlun/NewChanlun/commits/{head}/statuses?per_page=100" in paths
        assert status == {"id": 3, "sha": head, "state": "pending", "description": "当前轮"}
    else:
        with pytest.raises(module.EvidenceInsufficient, match="无法核实审查 App 5664795 的 Bot 身份"):
            cli.review_status(head, 5664795)
    assert f"apps/{bot}" in paths


def _run(name, conclusion, app_id, run_id=1):
    return {"name": name, "status": "completed", "conclusion": conclusion, "app": {"id": app_id},
            "id": run_id, "started_at": f"2026-11-09T00:00:0{run_id}Z"}


def test_gh_review_status_refuses_unknown_bot_even_with_bound_check_run(monkeypatch):
    app_id = 42
    cli = module.GhCli("Newchanlun/NewChanlun")
    monkeypatch.setattr(cli, "_gh", _gh_fake([], [_run(review.CONTEXT, "success", app_id)]))
    with pytest.raises(module.EvidenceInsufficient, match="无法核实审查 App 42 的 Bot 身份"):
        cli.review_status("a" * 40, app_id)


@pytest.mark.parametrize("late", [False, True], ids=["计划阶段", "双锁复核"])
def test_unknown_review_bot_blocks_catchup(lane, monkeypatch, late):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    _more_pulls(lane, github, [1811])
    number, head = lane.gateway.pr["number"], lane.gateway.pr["head"]["sha"]
    other_head = github._pr(1811)["head"]["sha"]
    github.states[number] = {"mergeable_state": "behind"}
    github.states[1811] = {"mergeable_state": "behind"}
    cli = module.GhCli("Newchanlun/NewChanlun")
    app_id = github.required[review.CONTEXT]
    bot = "newchanlun-review-gate"
    monkeypatch.setattr(cli, "_gh", _gh_fake(
        [_status(review.CONTEXT, "failure", f"{bot}[bot]")], [], {bot: 1},
    ))
    reads = []

    def read_status(sha, app):
        if sha != head:
            return None
        reads.append(sha)
        if late:
            if len(reads) == 1:
                return None  # 计划时确认该 head 无状态。
            _assert_review_write_locks_held(lane, number, head)
        return cli.review_status(sha, app)

    assert cli.checks(head, {review.CONTEXT: app_id}) == {}
    monkeypatch.setattr(github, "review_status", read_status)
    actions = sweep.merge_actions(github.open_pulls(), {n: github.pr(n) for n in (number, 1811)})

    assert reads == [head] * (2 if late else 1)
    assert acts(actions, number) == ["evidence-insufficient"]
    assert "无法核实审查 App" in actions[0]["reason"]
    assert github.calls == ([] if late else [("update", 1811, other_head)])


BINDINGS = {"deepagents/review": 5486877, "ci-ok": 15368, "DevSkim": 15368}


def test_gh_review_status_bound_check_run_overrides_commit_status(lane, monkeypatch):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane, github=github)
    number, head = target.pr_number, target.head_sha
    app_id, slug = 5664795, "newchanlun-review-gate"
    cli = module.GhCli("Newchanlun/NewChanlun")
    publication = github.review_statuses[head]
    status = {**_status(review.CONTEXT, "success", f"{slug}[bot]"), **publication}
    runs = [_run(review.CONTEXT, "success", app_id, 8),
            _run(review.CONTEXT, "failure", app_id, 4),
            _run(review.CONTEXT, "success", 15368, 9),
            _run(review.CONTEXT, "success", app_id, 3)]
    runs[0]["started_at"] = "2026-11-09T00:00:00Z"  # 较早开始的 check run 即使 ID 大也不胜出。
    runs[-1]["started_at"] = runs[1]["started_at"]  # 同一时间按 ID 决胜。
    monkeypatch.setattr(cli, "_gh", _gh_fake([status], runs, {slug: app_id}))

    remote = cli.review_status(head, app_id)
    assert remote == {"id": 4, "sha": head, "state": "failure", "description": "", "source": "check_run"}
    assert cli.checks(head, {review.CONTEXT: app_id}) == {review.CONTEXT: "failure"}
    assert sweep._current_contract_passed(number, head, publication)
    assert not sweep._current_contract_passed(number, head, remote)
    assert not sweep._current_contract_passed(number, head, {**publication, "source": "check_run"})
    folder = lane.state_root / "runs" / target.key
    (folder / "outcome.json").unlink()
    old = replace(target, review_contract=_OLD_CONTRACT)
    review._save(folder / "target.json", asdict(old))
    old_status = {**remote, "description": review._status_description(old, "failure")}
    assert not sweep._can_update_branch(number, head, {k: v for k, v in old_status.items() if k != "source"})
    assert not sweep._can_update_branch(number, head, old_status)
    assert not sweep._can_update_branch(number, head, remote)


@pytest.mark.parametrize(("run_state", "commit_state", "merge_ok", "update_ok"), [
    ("success", "success", True, True),
    ("failure", "success", False, False),
    ("pending", "success", False, False),
    ("success", "failure", False, False),
    ("success", "error", False, False),
    ("failure", "failure", False, False),
    ("failure", "error", False, False),
    ("pending", "pending", False, False),
    ("failure", "pending", False, False),
    ("success", "pending", False, True),
    ("pending", None, False, False),
    ("failure", None, False, False),
    ("success", None, False, True),
])
def test_review_status_combines_bound_check_run_and_commit_receipt(
        lane, monkeypatch, run_state, commit_state, merge_ok, update_ok):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane, github=github)
    pr = lane.gateway.pr
    number, head = target.pr_number, target.head_sha
    app_id, slug = github.required[review.CONTEXT], "newchanlun-review-gate"
    cli = module.GhCli("Newchanlun/NewChanlun")
    commit = {**github.review_statuses[head], "state": commit_state}
    statuses = [] if commit_state is None else [{**_status(review.CONTEXT, commit_state, f"{slug}[bot]"), **commit}]
    run = _run(review.CONTEXT, run_state, app_id)
    if run_state == "pending":
        run.update(status="in_progress", conclusion=None)
    runs = [run, _run("ci-ok", "success", 15368), _run("DevSkim", "success", 15368)]
    monkeypatch.setattr(cli, "_gh", _gh_fake(statuses, runs, {slug: app_id}))
    monkeypatch.setattr(github, "checks", cli.checks)
    monkeypatch.setattr(github, "review_status", cli.review_status)

    remote = cli.review_status(head, app_id)
    if commit_state is None or (commit_state in ("pending", "success") and run_state != "success"):
        assert remote == {"id": run["id"], "sha": head, "state": run_state, "description": "", "source": "check_run"}
    else:
        assert remote == commit
    actions = sweep.merge_actions([pr], {number: github.pr(number)})
    assert acts(actions) == (["merged"] if merge_ok else ["waiting"])
    assert github.calls == ([("merge", number, head)] if merge_ok else [])

    github.calls.clear()
    github.states[number] = {"mergeable_state": "behind"}
    actions = sweep.merge_actions([pr], {number: github.pr(number)})
    assert acts(actions) == (["update-branch"] if update_ok else ["behind-waiting"])
    assert github.calls == ([("update", number, head)] if update_ok else [])


@pytest.mark.parametrize(("status", "run_id", "started_at", "winner", "state"), [
    ("queued", 8, None, 8, "pending"),
    ("queued", 2, "", 2, "pending"),
    ("queued", 2, 7, 2, "pending"),
    ("completed", 8, None, 8, "failure"),
    ("completed", 2, None, 4, "success"),
    ("queued", 8, "0", 8, "pending"),
    ("in_progress", 8, "not-a-time", 8, "pending"),
    ("completed", 2, "not-a-time", 4, "success"),
    ("completed", 8, "2026-11-09T00:00:01", 8, "failure"),
    ("completed", 8, "2026-11-09", 8, "failure"),
])
def test_gh_bound_check_run_without_start_time(monkeypatch, status, run_id, started_at, winner, state):
    head, app_id, slug = "a" * 40, 5664795, "newchanlun-review-gate"
    cli = module.GhCli("Newchanlun/NewChanlun")
    completed = _run(review.CONTEXT, "success", app_id, 4)
    unstarted = {**_run(review.CONTEXT, "failure", app_id, run_id), "status": status, "started_at": started_at}
    bindings = {review.CONTEXT: app_id}
    monkeypatch.setattr(cli, "_gh", _gh_fake([], [unstarted, completed], {slug: app_id}))

    assert cli._bound_check_runs(head, bindings)[review.CONTEXT]["id"] == winner
    assert cli.checks(head, bindings) == {review.CONTEXT: state}
    assert cli.review_status(head, app_id) == {
        "id": winner, "sha": head, "state": state, "description": "", "source": "check_run",
    }


@pytest.mark.parametrize(("utc", "offset", "winner", "state"), [
    ("2026-11-09T01:00:00Z", "2026-11-09T08:59:59+08:00", 4, "success"),
    ("2026-11-09T01:00:00Z", "2026-11-08T17:00:01-08:00", 8, "failure"),
    ("2026-11-09T01:00:00Z", "2026-11-08T17:00:00-08:00", 8, "failure"),
])
def test_gh_bound_check_run_orders_by_instant(monkeypatch, utc, offset, winner, state):
    head, app_id, slug = "a" * 40, 5664795, "newchanlun-review-gate"
    cli = module.GhCli("Newchanlun/NewChanlun")
    runs = [
        {**_run(review.CONTEXT, "success", app_id, 4), "started_at": utc},
        {**_run(review.CONTEXT, "failure", app_id, 8), "started_at": offset},
    ]
    bindings = {review.CONTEXT: app_id}
    monkeypatch.setattr(cli, "_gh", _gh_fake([], runs, {slug: app_id}))

    assert cli._bound_check_runs(head, bindings)[review.CONTEXT]["id"] == winner
    assert cli.checks(head, bindings) == {review.CONTEXT: state}
    assert cli.review_status(head, app_id) == {
        "id": winner, "sha": head, "state": state, "description": "", "source": "check_run",
    }


@pytest.mark.parametrize("behind", [False, True], ids=["合入", "追平"])
@pytest.mark.parametrize("started_at", [None, "0"])
def test_queued_check_without_start_time_blocks_write_under_both_locks(lane, monkeypatch, behind, started_at):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane, github=github)
    number, head = target.pr_number, target.head_sha
    app_id, slug = github.required[review.CONTEXT], "newchanlun-review-gate"
    if behind:
        github.states[number] = {"mergeable_state": "behind"}
    cli = module.GhCli("Newchanlun/NewChanlun")
    completed = _run(review.CONTEXT, "success", app_id, 4)
    runs = [completed, _run("ci-ok", "success", 15368), _run("DevSkim", "success", 15368)]
    publication = {**_status(review.CONTEXT, "success", f"{slug}[bot]"), **github.review_statuses[head]}
    monkeypatch.setattr(cli, "_gh", _gh_fake([publication], runs, {slug: app_id}))
    monkeypatch.setattr(github, "checks", cli.checks)
    reads = []

    def read_status(sha, app):
        if reads:
            _assert_review_write_locks_held(lane, number, head)
            runs.append({**_run(review.CONTEXT, None, app_id, 8), "status": "queued", "started_at": started_at})
        remote = cli.review_status(sha, app)
        reads.append(remote)
        return remote

    monkeypatch.setattr(github, "review_status", read_status)
    actions = sweep.merge_actions(github.open_pulls(), {number: github.pr(number)})

    assert reads == [github.review_statuses[head],
                     {"id": 8, "sha": head, "state": "pending", "description": "", "source": "check_run"}]
    assert acts(actions) == ["behind-waiting" if behind else "waiting"]
    assert github.calls == []


@pytest.mark.parametrize(("check_state", "commit_state"), [
    ("pending", None), (None, "pending"), ("success", "failure"), ("success", "error"),
], ids=["在途检查", "普通待审状态", "绿检查配失败状态", "绿检查配错误状态"])
def test_behind_queue_uses_effective_bound_review_status(lane, monkeypatch, check_state, commit_state):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    _more_pulls(lane, github, [1811])
    number, head = lane.gateway.pr["number"], lane.gateway.pr["head"]["sha"]
    other_head = github._pr(1811)["head"]["sha"]
    github.states[number] = github.states[1811] = {"mergeable_state": "behind"}
    app_id, slug = github.required[review.CONTEXT], "newchanlun-review-gate"
    cli = module.GhCli("Newchanlun/NewChanlun")
    statuses = [] if commit_state is None else [
        {**_status(review.CONTEXT, commit_state, f"{slug}[bot]"), "id": 1001, "sha": head, "description": "未绑定本地登记"},
    ]
    runs = [] if check_state is None else [_run(review.CONTEXT, check_state, app_id)]
    if check_state == "pending":
        runs[0].update(status="in_progress", conclusion=None)
    first = _gh_fake(statuses, runs, {slug: app_id})
    second = _gh_fake([], [], {slug: app_id})
    monkeypatch.setattr(cli, "_gh", lambda *args: (second if any(other_head in arg for arg in args) else first)(*args))
    monkeypatch.setattr(github, "checks", cli.checks)
    monkeypatch.setattr(github, "review_status", cli.review_status)

    pulls = github.open_pulls()
    actions = sweep.merge_actions(pulls, {pull["number"]: github.pr(pull["number"]) for pull in pulls})

    if check_state is None:
        assert acts(actions, number) == ["update-branch"]
        assert github.calls == [("update", number, head)]
    else:
        assert acts(actions, number) == ["behind-waiting"]
        assert actions[0]["queue_head"] is False and "review_contract" not in actions[0]
        assert acts(actions, 1811) == ["update-branch"]
        assert github.calls == [("update", 1811, other_head)]


@pytest.mark.parametrize(("state", "run_status", "behind"), [
    ("failure", "completed", False), ("error", "completed", False), ("unknown-bot", "completed", False),
    ("failure", "in_progress", False), ("error", "queued", False),
    ("failure", "queued", True), ("error", "in_progress", True),
])
def test_current_pr_waiting_for_ci_yields_queue_head_on_bound_review_failure(lane, monkeypatch, state, run_status, behind):
    sweep, _, github = make(lane, run=False, auto_merge=True, max_running=0)
    _more_pulls(lane, github, [1811])
    number, head = lane.gateway.pr["number"], lane.gateway.pr["head"]["sha"]
    github.states[1811] = {"mergeable_state": "behind"}
    if behind:
        github.states[number] = {"mergeable_state": "behind"}
    app_id, slug = github.required[review.CONTEXT], "newchanlun-review-gate"
    resolved = state != "unknown-bot"
    cli = module.GhCli("Newchanlun/NewChanlun")
    statuses = [{**_status(review.CONTEXT, state if resolved else "failure", f"{slug}[bot]"), "id": 1001, "sha": head}]
    runs = [{**_run(review.CONTEXT, "success" if run_status == "completed" else None, app_id), "status": run_status},
            {**_run("ci-ok", None, 15368), "status": "in_progress"},
            _run("DevSkim", "success", 15368)]
    monkeypatch.setattr(cli, "_gh", _gh_fake(statuses, runs, {slug: app_id if resolved else 1}))
    bindings = {**github.required, "DevSkim": 15368}
    assert cli.checks(head, bindings) == {
        review.CONTEXT: "failure" if resolved else "success", "ci-ok": "pending", "DevSkim": "success",
    }
    if resolved:
        status = cli.review_status(head, app_id)
        assert status is not None and status["state"] == state and status["id"] == 1001 and "source" not in status
    reads = []

    def read_review_status(sha, app):
        if sha == head:
            reads.append(sha)
            remote = cli.review_status(sha, app)
            assert remote is not None and remote["state"] == state
            return remote
        return None

    monkeypatch.setattr(github, "checks", lambda sha, bound: cli.checks(sha, bound) if sha == head else {})
    monkeypatch.setattr(github, "review_status", read_review_status)
    actions = sweep.tick()

    assert reads == ([] if resolved else [head])
    front = actions[-2]
    assert front["pr"] == number
    if resolved:
        assert front["action"] == ("behind-waiting" if behind else "waiting") and front["queue_head"] is False
    else:
        assert front["action"] == "evidence-insufficient" and "无法核实审查 App" in front["reason"]
    assert acts(actions, 1811)[-1] == "update-branch"
    assert github.calls == [("update", 1811, github._pr(1811)["head"]["sha"])]


def test_spoofed_same_name_checks_from_other_apps_do_not_count(monkeypatch):
    """opus 中：同仓 PR 可加一个叫 deepagents/review 或 DevSkim 的 job、或用别的身份发同名 status。
    只认分支保护（DevSkim 为 GATED_APP_IDS）绑定的来源 App，同名伪造的 success 不算。"""
    cli = module.GhCli("Newchanlun/NewChanlun")
    statuses = [_status("deepagents/review", "success", "someone-else[bot]"),   # 最新一条是伪造
                _status("deepagents/review", "failure", "newchanlun-deepagents-1742[bot]")]
    runs = [_run("deepagents/review", "success", 15368, 1),   # Actions 里的同名 job
            _run("DevSkim", "success", 99999, 2),             # 别的 App 跑的 DevSkim
            _run("ci-ok", "success", 15368, 3)]
    monkeypatch.setattr(cli, "_gh", _gh_fake(statuses, runs))
    assert cli.checks("a" * 40, BINDINGS) == {"deepagents/review": "failure", "ci-ok": "success"}


def test_genuine_checks_from_bound_apps_count(monkeypatch):
    cli = module.GhCli("Newchanlun/NewChanlun")
    statuses = [_status("deepagents/review", "success", "newchanlun-deepagents-1742[bot]")]
    runs = [_run("DevSkim", "success", 15368, 1), _run("ci-ok", "success", 15368, 2)]
    monkeypatch.setattr(cli, "_gh", _gh_fake(statuses, runs))
    assert cli.checks("a" * 40, BINDINGS) == {name: "success" for name in BINDINGS}


@pytest.mark.parametrize("apps", [{"newchanlun-deepagents-1742": 1, "github-actions": 15368}, None])
def test_status_from_unknown_or_mismatched_app_slug_fails_closed(monkeypatch, apps):
    """status 只露 bot 账号：bot 由 APP_SLUGS 推出并经 GET /apps/{slug} 核对 id；对不上或不在表里都不算。"""
    cli = module.GhCli("Newchanlun/NewChanlun")
    statuses = [_status("deepagents/review", "success", "newchanlun-deepagents-1742[bot]")]
    monkeypatch.setattr(cli, "_gh", _gh_fake(statuses, [], apps))
    bindings = BINDINGS if apps else {**BINDINGS, "deepagents/review": 424242}
    assert "deepagents/review" not in cli.checks("a" * 40, bindings)


@pytest.mark.parametrize("missing", ["enforce_admins", "strict", "binding"])
def test_protection_mismatch_never_merges(lane, missing):
    """分支保护任一不符（enforce_admins 关、strict 关、必需检查没绑定 app）：失败关闭，不合入、不追平。"""
    github = FakeGitHub(lane, required=() if missing != "binding" else ("deepagents/review",))
    green(github, lane.gateway.pr["head"]["sha"])
    if missing != "binding":
        github.checks = lambda head, bindings: dict(github.checks_by_head.get(head, {}))
    sweep, _, _ = make(lane, github=github, auto_merge=True)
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
    published_pass(lane, github=github)
    sweep, _, _ = make(lane, github=github, auto_merge=True)
    sweep.tick()
    assert ("merge", 1810, head) in github.calls


def test_executor_app_status_alone_does_not_satisfy_reviewer_binding(monkeypatch):
    """绑定审查 App 5664795 时，执行器 App 发的 deepagents/review=success 不算（合入看的检查只认绑定来源）。"""
    cli = module.GhCli("Newchanlun/NewChanlun")
    statuses = [_status("deepagents/review", "success", "newchanlun-deepagents-1742[bot]")]
    runs = [_run("DevSkim", "success", 15368, 1), _run("ci-ok", "success", 15368, 2)]
    apps = {"newchanlun-deepagents-1742": 5486877, "newchanlun-review-gate": 5664795, "github-actions": 15368}
    monkeypatch.setattr(cli, "_gh", _gh_fake(statuses, runs, apps))
    assert cli.checks("a" * 40, {**BINDINGS, "deepagents/review": 5664795}) == {"ci-ok": "success", "DevSkim": "success"}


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


@pytest.mark.parametrize("condition", [
    "clean exit", "mismatched outcome", "live pid", "live command", "bad process", "bad launch", "wrong receipt",
    "no pid or receipt", "symlink", "bad current outcome",
])
@pytest.mark.parametrize("current_contract", [False, True], ids=["退役契约", "较早当前契约"])
@pytest.mark.parametrize("behind", [False, True], ids=["合入", "追平"])
def test_superseded_outcome_damage_is_not_supervisor_damage(lane, condition, current_contract, behind):
    sweep, host, github = make(lane, run=False, auto_merge=True)
    pr = lane.gateway.pr
    number, head = pr["number"], pr["head"]["sha"]
    current = published_pass(lane, github=github, attempt=2)
    current_path = lane.state_root / "runs" / current.key / "outcome.json"
    old = replace(current, attempt=1, review_contract=review.REVIEW_CONTRACT if current_contract else _OLD_CONTRACT,
                  run_id=str(uuid.uuid4()),
                  registered_at_ns=current.registered_at_ns - 1)
    folder = lane.state_root / "runs" / old.key
    review._save(folder / "target.json", asdict(old))
    path = folder / "outcome.json"
    if condition == "mismatched outcome":
        review._save(path, {"target": asdict(current), "run_id": current.run_id})
    else:
        path.write_text("{")
    slot = "retired-finder"
    _settled_worker(folder, old, slot)
    worker = folder / slot
    launch = review._read(worker / "launch.json")
    review._save(worker / "supervisor.json", {**launch, "process_pid": 4200})
    if condition == "live pid":
        host.rows.append((4200, 4200, "S", "node"))
    elif condition == "live command":
        host.rows.append((4201, 4201, "S", f"node supervisor --output-dir {folder}/missing-slot"))
    elif condition == "bad process":
        (worker / "process.json").write_text("{")
    elif condition == "bad launch":
        (worker / "launch.json").write_text("{")
    elif condition == "wrong receipt":
        review._save(worker / "receipt.json", {**launch, "status": "completed", "launch_id": "另一派发"})
    elif condition == "no pid or receipt":
        (worker / "supervisor.json").unlink()
        (worker / "receipt.json").unlink()
    elif condition == "symlink":
        (folder / "retired-verifier").symlink_to(folder / "missing")
    elif condition == "bad current outcome":
        current_path.write_text("{")

    green(github, head)
    if behind:
        github.states[number] = {"mergeable_state": "behind"}
    clean_exit = condition in ("clean exit", "mismatched outcome")
    expected = "none" if clean_exit else "live" if condition in ("live pid", "live command") else "blocked"
    assert sweep._supervisor_activity(number, head, host.rows) == expected
    actions = sweep.merge_actions([pr], {number: github.pr(number)})
    assert acts(actions) == (["update-branch" if behind else "merged"] if clean_exit
                             else ["behind-waiting" if behind else "waiting"])
    assert github.calls == ([("update" if behind else "merge", number, head)] if clean_exit else [])


@pytest.mark.parametrize("damage", ["launch_id", "target", "non-terminal", "json", "dangling symlink"])
@pytest.mark.parametrize("behind", [False, True], ids=["合入", "追平"])
def test_conflicting_receipt_blocks_after_all_registered_pids_exit(lane, monkeypatch, damage, behind):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane, github=github)
    number, head = target.pr_number, target.head_sha
    worker, launch, _ = _detached_supervisor(lane, target, MODELS[0], pid_only=True)
    path = worker / "receipt.json"
    if damage == "json":
        path.write_text("{")
    elif damage == "dangling symlink":
        path.unlink()
        path.symlink_to(worker / "missing")
    else:
        fields = {"launch_id": {"launch_id": "另一派发"}, "target": {"head_sha": "0" * 40},
                  "non-terminal": {"status": "running"}}
        review._save(path, {**launch, "status": "completed", **fields[damage]})
    green(github, head)
    if behind:
        github.states[number] = {"mergeable_state": "behind"}
    monkeypatch.setattr(review, "_ps_rows", lambda: [])

    assert sweep._supervisor_activity(number, head, []) == "blocked"
    assert lane._dispatched_unfinished(worker.parent, target=target) == [worker.name]
    assert acts(sweep.merge_actions([lane.gateway.pr], {number: github.pr(number)})) == [
        "behind-waiting" if behind else "waiting"]
    assert not github.calls


@pytest.mark.parametrize("state", ["failure", "error"])
@pytest.mark.parametrize("local_conflict", [False, True])
@pytest.mark.parametrize("check_state", ["failure", "success"], ids=["检查失败", "检查成功但状态失败"])
def test_old_contract_remote_failure_never_allows_catchup(lane, state, local_conflict, check_state):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    target = lane.target(1810, 1)
    old = replace(target, review_contract=_OLD_CONTRACT)
    review._save(lane.state_root / "runs" / old.key / "target.json", asdict(old))
    number, head = target.pr_number, target.head_sha
    github.review_statuses[head] = {"id": 1001, "sha": head, "state": state,
                                   "description": review._status_description(old, state)}
    green(github, head, **{review.CONTEXT: check_state})
    github.states[number] = {"mergeable_state": "behind"}
    if local_conflict:
        latest = lane.target(number, 2)
        folder = lane.state_root / "runs" / latest.key
        review._save(folder / "outcome.json", {"run_id": latest.run_id, "target": asdict(latest),
                                               "verdict": "STALE", "stale_from_verdict": "PASS", "state": "success",
                                               "reused_from": {"run_id": old.run_id}})
        (lane.checkout_root / latest.run_id / MODELS[0]).mkdir(parents=True)
    actions = sweep.merge_actions([lane.gateway.pr], {number: github.pr(number)})
    assert acts(actions) == ["behind-waiting"] and actions[0]["queue_head"] is False
    assert not github.calls


@pytest.mark.parametrize("behind", [False, True], ids=["合入", "追平"])
@pytest.mark.parametrize("change", ["strict", "ci-ok", "app", "native", "required unreadable", "native unreadable",
                                    "gate timeout", "new trusted app", "review check failure"])
def test_merge_gate_is_read_again_under_both_write_locks(lane, monkeypatch, behind, change):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane, github=github)
    number, head = target.pr_number, target.head_sha
    green(github, head)
    github.states[number] = {"mergeable_state": "behind" if behind else "clean"}
    required, checks, status, plan_one = github.required_checks, github.checks, github.review_status, sweep._plan_one
    ready = False

    def plan(*args, **kwargs):
        nonlocal ready
        result = plan_one(*args, **kwargs)
        assert result[2] == ("update" if behind else "merge")
        ready = True
        return result

    def read_required():
        if ready:
            _assert_review_write_locks_held(lane, number, head)
            if change == "strict":
                return {}  # GhCli.required_checks 在 strict 关闭时不返回可信绑定。
            if change == "ci-ok":
                return {review.CONTEXT: github.required[review.CONTEXT]}
            if change in ("app", "new trusted app"):
                return {**required(), review.CONTEXT: 42}
            if change == "required unreadable":
                raise RuntimeError("保护规则不可读")
            if change == "gate timeout":
                _hang()
        return required()

    def read_native():
        if ready:
            _assert_review_write_locks_held(lane, number, head)
            if change == "native unreadable":
                raise RuntimeError("仓库设置不可读")
        return ready and change == "native"

    reads = []

    def read_checks(sha, bindings):
        if ready and change == "new trusted app":
            reads.append(("checks", bindings[review.CONTEXT]))
            return {review.CONTEXT: "failure"}
        if ready and change == "review check failure":
            return {**checks(sha, bindings), review.CONTEXT: "failure"}
        return checks(sha, bindings)

    def read_status(sha, app_id):
        if ready and change == "new trusted app":
            reads.append(("status", app_id))
            return {"state": "failure"}
        return status(sha, app_id)

    if change == "new trusted app":
        monkeypatch.setattr(sweep, "review_app", lambda: 42 if ready else github.required[review.CONTEXT])
    monkeypatch.setattr(sweep, "_plan_one", plan)
    monkeypatch.setattr(github, "required_checks", read_required)
    monkeypatch.setattr(github, "allow_auto_merge", read_native)
    monkeypatch.setattr(github, "checks", read_checks)
    monkeypatch.setattr(github, "review_status", read_status)
    out = []
    if change == "gate timeout":
        with pytest.raises(SourceUnreadable):
            sweep.merge_actions([lane.gateway.pr], {number: github.pr(number)}, out=out)
        assert acts(out) == ["evidence-insufficient"]
        assert out[-1]["auto_merge_withdrawn"] and github.calls == [("disable", number)]
    else:
        actions = sweep.merge_actions([lane.gateway.pr], {number: github.pr(number)})
        if change in ("native", "required unreadable", "native unreadable"):
            assert acts(actions) == ["evidence-insufficient"]
            assert actions[-1]["auto_merge_withdrawn"] and github.calls == [("disable", number)]
        else:
            assert acts(actions) == ["behind-waiting" if behind else "waiting"]
            assert actions[-1]["queue_head"] is False and not github.calls
            if change not in ("new trusted app", "review check failure"):
                assert actions[-1]["gate"]
    if change == "new trusted app":
        assert reads == [("checks", 42), ("status", 42)]


@pytest.mark.parametrize("setting", ["enabled", "unreadable"])
@pytest.mark.parametrize("peer_state", ["rearmed", "still disabled", "read timeout"])
def test_locked_native_gate_rechecks_previously_withdrawn_peer(lane, monkeypatch, setting, peer_state):
    sweep, _, github = make(lane, run=False, auto_merge=True, max_running=0)
    peer = lane.gateway.pr["number"]
    _more_pulls(lane, github, [1811, 1812])
    target = published_pass(lane, github._pr(1811), github)
    green(github, target.head_sha)
    read_pr, withdraw = github.pr, github.disable_auto_merge
    gate_reads, peer_reads = [], []

    def disable(number):
        withdraw(number)
        github.states.setdefault(number, {})["auto_merge"] = False

    def read_gate():
        gate_reads.append(None)
        if len(gate_reads) == 1:
            return False
        _assert_review_write_locks_held(lane, target.pr_number, target.head_sha)
        assert github.calls == [("disable", peer)]
        assert read_pr(peer)["auto_merge"] is False
        github.states[peer]["auto_merge"] = peer_state != "still disabled"
        if setting == "unreadable":
            raise OSError("仓库设置不可读")
        return True

    def read(number):
        if number == peer and len(gate_reads) < 2:
            raise OSError("计划阶段 PR 状态不可读，须先撤销")
        if len(gate_reads) == 2 and number != target.pr_number:
            peer_reads.append(number)
            if peer_state == "read timeout" and number == peer:
                _hang()
        return read_pr(number)

    monkeypatch.setattr(github, "allow_auto_merge", read_gate)
    monkeypatch.setattr(github, "pr", read)
    monkeypatch.setattr(github, "disable_auto_merge", disable)
    expected = [("disable", peer), ("disable", target.pr_number)]
    if peer_state == "read timeout":
        with pytest.raises(SourceUnreadable) as caught:
            sweep.tick()
        assert peer_reads == [peer]
        assert acts(caught.value.actions, peer)[-1] == "fail-closed-withdraw"
        assert github.calls == expected + [("disable", peer), ("disable", 1812)]
    else:
        sweep.tick()
        assert peer_reads == [peer, 1812]
        assert github.calls == expected + ([("disable", peer)] if peer_state == "rearmed" else [])


@pytest.mark.parametrize("write", ["merge", "update"])
@pytest.mark.parametrize("mount", ["armed", "null", "missing"])
def test_locked_pr_auto_merge_invalidates_repository_gate(lane, monkeypatch, write, mount):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    number, peer, later = 1810, 1811, 1812
    _more_pulls(lane, github, [peer, later])
    target = published_pass(lane, github=github)
    next_target = published_pass(lane, github._pr(later), github)
    green(github, target.head_sha)
    green(github, next_target.head_sha)
    github.states[number] = {"mergeable_state": "behind" if write == "update" else "clean"}
    github.files[peer] = [{"filename": "rust/src/trading/order.rs"}]
    read_pr = github.pr
    gate_reads, pr_reads = [], []

    def read_gate():
        gate_reads.append(None)
        if len(gate_reads) == 2:
            _assert_review_write_locks_held(lane, number, target.head_sha)
        return False

    def read_live(n):
        live = read_pr(n)
        if len(gate_reads) >= 2:
            pr_reads.append(n)
            if n == number:
                _assert_review_write_locks_held(lane, number, target.head_sha)
                # 人工确认类同伴在初读和计划时均未挂载。
                github.states[peer] = {"auto_merge": True}
                if mount == "missing":
                    live.pop("auto_merge")
                else:
                    live["auto_merge"] = True if mount == "armed" else None
        return live

    pulls = github.open_pulls()
    monkeypatch.setattr(github, "allow_auto_merge", read_gate)
    monkeypatch.setattr(github, "pr", read_live)
    actions = sweep.merge_actions(pulls, {pr["number"]: github.pr(pr["number"]) for pr in pulls})

    assert github.calls == [("disable", number), ("disable", peer)]
    assert len(gate_reads) == 2 and pr_reads == [number, peer, later]
    assert [a["action"] for a in actions if a.get("pr") is None] == ["native-auto-merge-enabled"]
    assert acts(actions, number) == ["evidence-insufficient"]
    assert acts(actions, peer) == ["native-auto-merge-withdraw", "needs-human-confirm"]
    assert acts(actions, later) == ["waiting"]
    assert [a["pr"] for a in actions if a.get("auto_merge_withdrawn")] == [number, peer]


@pytest.mark.parametrize("setting", ["enabled", "unreadable"])
@pytest.mark.parametrize("stage", ["pr_files", "pr"])
@pytest.mark.parametrize("timeout", [False, True])
def test_initial_native_gate_withdraws_when_pr_classification_cannot_finish(lane, monkeypatch, setting, stage, timeout):
    sweep, _, github = make(lane, run=False, auto_merge=True, max_running=0)
    number = lane.gateway.pr["number"]
    _more_pulls(lane, github, [1811, 1812])
    github.files[1811] = [{"filename": "credentials.json"}]
    github.states[number] = {"auto_merge": False}
    read = getattr(github, stage)
    reads = []

    def break_classification(n):
        if n == number:
            reads.append(n)
            if len(reads) == (1 if stage == "pr_files" else 2):
                github.states[n]["auto_merge"] = True
                if timeout:
                    github.states[1811] = {"auto_merge": True}
                    _hang()
                raise OSError("分类证据不可读")
        return read(n)

    monkeypatch.setattr(github, "allow_auto_merge", (lambda: True) if setting == "enabled" else _raise)
    monkeypatch.setattr(github, stage, break_classification)
    if timeout:
        with pytest.raises(SourceUnreadable) as caught:
            sweep.tick()
        assert acts(caught.value.actions, number)[-1] == "fail-closed-withdraw"
        assert github.calls == [("disable", n) for n in (number, 1811, 1812)]
    else:
        actions = sweep.tick()
        assert acts(actions, number)[-1] == "evidence-insufficient"
        assert github.calls == [("disable", number)]


@pytest.mark.parametrize(("mount", "armed"), [
    ({"auto_merge": None}, False), ({"auto_merge": {"merge_method": "squash"}}, True), ({}, None),
])
def test_gh_pr_reads_target_binding_from_single_response(monkeypatch, mount, armed):
    cli = module.GhCli()
    calls = []
    payload = {
        "head": {"sha": "a" * 40, "repo": None}, "base": {"sha": "b" * 40, "ref": "main", "repo": {"id": 42}},
        "state": "open", "draft": False, "changed_files": 1, "mergeable_state": "behind", **mount,
    }
    monkeypatch.setattr(cli, "_gh", lambda *args: calls.append(args) or json.dumps(payload))
    assert cli.pr(1810) == {
        "head": "a" * 40, "base": "b" * 40, "base_ref": "main", "base_repo_id": 42, "head_repo_id": None,
        "state": "open", "draft": False, "changed_files": 1, "mergeable_state": "behind", "auto_merge": armed,
    }
    assert calls == [("api", f"repos/{cli.repository}/pulls/1810")]


@pytest.mark.parametrize(("after_files", "change"), [
    (after_files, change)
    for after_files in (False, True)
    for change in ({"base_ref": "other"}, {"base_repo_id": 42}, {"head_repo_id": 42},
                   {"draft": True}, {"draft": None},
                   {"state": "closed"}, {"head": "e" * 40})
] + [
    (True, {"base": "e" * 40}),
])
def test_planning_rejects_pr_target_change(lane, after_files, change):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane, github=github)
    number = target.pr_number
    green(github, target.head_sha)
    pulls = github.open_pulls()
    states = {number: github.pr(number)}
    if after_files:
        github.states[number] = {**change, "auto_merge": True}
    else:
        states[number].update(change, auto_merge=True)

    actions = sweep.merge_actions(pulls, states)
    assert acts(actions, number) == ["head-moved"]
    assert github.calls == [("disable", number)]


@pytest.mark.parametrize("write", ["merge", "update"])
@pytest.mark.parametrize("change", [
    {"base_ref": "other"}, {"base": "e" * 40}, {"base_repo_id": 42}, {"head_repo_id": 42},
    {"draft": True}, {"draft": None}, {"state": "closed"}, {"state": None}, {"head": "e" * 40},
    {"mergeable_state": "blocked"}, "missing draft", "read error", "read timeout", "unchanged",
])
def test_write_rechecks_live_pr_binding_under_both_locks(lane, monkeypatch, write, change):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    target = published_pass(lane, github=github)
    number, head = target.pr_number, target.head_sha
    green(github, head)
    moved = isinstance(change, dict) or change == "missing draft"
    github.states[number] = {"mergeable_state": "behind" if write == "update" else "clean"}
    pulls = github.open_pulls()
    states = {number: github.pr(number)}
    plan_one, read = sweep._plan_one, github.pr
    planned = False
    read_locked = []

    def plan(*args, **kwargs):
        nonlocal planned
        result = plan_one(*args, **kwargs)
        assert result[2] == write
        planned = True
        return result

    def read_live(n):
        live = read(n)
        if not planned:
            return live
        _assert_review_write_locks_held(lane, number, head)
        read_locked.append(n)
        if change == "read timeout":
            _hang()
        if change == "read error":
            raise OSError("PR 状态不可读")
        if change == "missing draft":
            live.pop("draft")
        elif isinstance(change, dict):
            live.update(change)
        return live

    monkeypatch.setattr(sweep, "_plan_one", plan)
    monkeypatch.setattr(github, "pr", read_live)
    if change == "read timeout":
        with pytest.raises(SourceUnreadable):
            sweep.merge_actions(pulls, states)
    else:
        actions = sweep.merge_actions(pulls, states)
        if moved:
            assert acts(actions, number) == ["evidence-insufficient"]
            assert "PR 目标或可合入状态已变化" in actions[-1]["reason"]
    assert read_locked == [number]
    expected = [(write, number, head)] if change == "unchanged" else [] if moved else [("disable", number)]
    assert github.calls == expected


@pytest.mark.parametrize("mode", ["launch", "backoff", "queued", "unpublished", "done", "stale-done"])
def test_merge_cannot_use_current_contract_pass_for_different_base(lane, monkeypatch, mode):
    sweep, host, github = make(lane, run=True, auto_merge=True)
    target = ReviewTarget(**lane.review_pr(1810)["target"])
    green(github, target.head_sha)
    pr = lane.gateway.pr
    number, head = target.pr_number, target.head_sha
    new_base = git(lane.source, "rev-parse", f"{head}^")
    assert target.base_sha != new_base
    pr["base"]["sha"] = new_base  # main 前移到候选已有的首个提交；head 不变，PR 仍为 clean。
    if mode == "backoff":
        _more_pulls(lane, github, [1811])
        github.states[1811] = {"mergeable_state": "behind"}
        monkeypatch.setattr(sweep, "rate_limit_backoff", lambda: {"action": "rate-limit-backoff"})
    elif mode == "queued":
        sweep.max_running = 0
    elif mode in ("unpublished", "done", "stale-done"):
        path = lane.state_root / "runs" / target.key / "outcome.json"
        outcome = review._read(path)
        outcome.pop("publication")
        if mode == "unpublished":
            (path.parent / "effects" / "status-success.json").unlink()
        elif mode == "stale-done":
            outcome.update(verdict="STALE", stale_from_verdict="PASS")
        review._save(path, outcome)

    actions = sweep.tick()

    expected = {"backoff": "review-backoff", "queued": "queued", "unpublished": "needs-reconcile"}
    assert acts(actions, number) == [expected.get(mode, "launch"), "waiting"]
    waiting = next(a for a in actions if a.get("pr") == number and a["action"] == "waiting")
    launched = mode in ("launch", "done", "stale-done")
    assert waiting["queue_head"] is (launched or mode == "queued")
    assert waiting["review_contract"] == ("审查仍在进行" if launched else "当前审查契约未通过")
    if launched:
        assert host.spawned == [(number, 1, head)] and not github.calls
        _, latest, outcome = sweep._latest_current_run(sweep._registered_head_runs(number, head))
        assert latest.base_sha == new_base and outcome["publication"]["state"] == "success"
        assert acts(sweep.tick(), number) == ["done", "merged"]
        assert github.calls == [("merge", number, head)]
    else:
        assert not host.spawned
        if mode == "backoff":
            assert acts(actions, 1811)[-1] == "update-branch"
            assert github.calls == [("update", 1811, github._pr(1811)["head"]["sha"])]
        else:
            assert not github.calls


@pytest.mark.parametrize(("field", "value"), [
    ("merge_base_sha", None), ("controller_code_head", "x"), ("base_ref", ""),
    ("base_repository_id", True), ("head_repository_id", 0),
])
def test_invalid_registration_without_outcome_yields_catchup_queue(lane, field, value):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    assert not (folder / "outcome.json").exists()
    review._save(folder / "target.json", {**asdict(target), field: value})
    _more_pulls(lane, github, [1811])
    github.states.update({1810: {"mergeable_state": "behind"}, 1811: {"mergeable_state": "behind"}})
    pulls = github.open_pulls()

    with pytest.raises(ValueError, match="登记字段无效"):
        sweep._registered_head_runs(1810, target.head_sha)
    assert sweep._supervisor_activity(1810, target.head_sha, []) == "blocked"
    actions = sweep.merge_actions(pulls, {pr["number"]: github.pr(pr["number"]) for pr in pulls})
    assert acts(actions) == ["behind-waiting"] and actions[0]["queue_head"] is False
    assert github.calls == [("update", 1811, github._pr(1811)["head"]["sha"])]


@pytest.mark.parametrize("unsafe", ["missing ci-ok", "unsafe app"])
@pytest.mark.parametrize("old_failure", [False, True])
def test_r41_unsafe_branch_protection_never_plans_catchup(lane, unsafe, old_failure):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    pr = lane.gateway.pr
    number, head = pr["number"], pr["head"]["sha"]
    if unsafe == "missing ci-ok":
        github.required.pop("ci-ok")
    else:
        github.required[review.CONTEXT] = module.EXECUTOR_APP_ID
    if old_failure:
        current = lane.target(number, 1)
        old = replace(current, review_contract=_OLD_CONTRACT)
        folder = lane.state_root / "runs" / old.key
        review._save(folder / "target.json", asdict(old))
        github.review_statuses[head] = {
            "id": 12, "sha": head, "state": "failure", "description": review._status_description(old, "failure"),
        }
        github.checks_by_head[head] = {review.CONTEXT: "failure"}
    github.states[number] = {"mergeable_state": "behind"}

    actions = sweep.merge_actions([pr], {number: github.pr(number)})
    assert actions[0]["action"] == "auto-merge-unsafe"
    assert acts(actions) == ["behind-waiting"] and actions[1]["queue_head"] is False
    assert "gate" in actions[1] and not github.calls


@pytest.mark.parametrize("write", ["update", "merge"])
def test_r41_unsafe_branch_protection_blocks_stale_write_plan(lane, monkeypatch, write):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    pr = lane.gateway.pr
    target = published_pass(lane, github=github)
    green(github, target.head_sha)
    github.required[review.CONTEXT] = module.EXECUTOR_APP_ID
    monkeypatch.setattr(sweep, "_plan_one", lambda *args, **kwargs: ({"action": "test-plan"}, True, write))
    sweep.merge_actions([pr], {target.pr_number: github.pr(target.pr_number)})
    assert not github.calls


@pytest.mark.parametrize("conflict", _external_review._R41_REUSE_CONFLICTS)
@pytest.mark.parametrize("behind", [False, True])
def test_r41_reused_pass_with_dispatch_conflict_cannot_merge_or_catch_up(lane, conflict, behind):
    sweep, _, github = make(lane, run=False, auto_merge=True)
    pr = lane.gateway.pr
    target = published_pass(lane, github=github, reused=True)
    number, head = target.pr_number, target.head_sha
    folder = lane.state_root / "runs" / target.key
    path = folder / "outcome.json"
    outcome = review._read(path)
    _external_review._r41_add_reuse_conflict(lane, target, folder, outcome, conflict)
    review._save(path, outcome)
    green(github, head)
    if behind:
        github.states[number] = {"mergeable_state": "behind"}

    actions = sweep.merge_actions([pr], {number: github.pr(number)})
    assert acts(actions) == (["behind-waiting"] if behind else ["waiting"])
    assert not github.calls
