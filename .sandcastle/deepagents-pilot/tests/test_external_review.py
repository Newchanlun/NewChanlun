import copy
import errno
import hashlib
import json
import os
import shlex
import shutil
import subprocess
import sys
import uuid
from dataclasses import asdict
from pathlib import Path
from types import SimpleNamespace

import httpx
import pytest
from conftest import git

from pilot1742 import delivery, patch_read
from pilot1742 import external_review as module
from pilot1742.delivery import EffectPending, RepoGateway, Stale
from pilot1742.external_review import (
    CONTEXT,
    MODELS,
    TOKEN_PERMISSIONS,
    ExternalReview,
    ReviewGateway,
    ReviewTarget,
    StatusPublisher,
    load_target,
    validate_review,
)
from pilot1742.external_review import (
    docker_cli as real_docker_cli,
)
from pilot1742.github_app import (
    AppIdentity,
    GitHubAppClient,
    IdentityError,
    OutcomeUnknown,
)
from pilot1742.patch_read import WHOLE_PATCH, FrozenPatch, reads_candidate_patch

STATUS_TIME = "2026-11-28T13:03:48Z"
NEXT_STATUS_TIME = "2026-11-28T13:03:49Z"


class Gateway:
    bot = "newchanlun-deepagents-1742[bot]"
    def __init__(self, env):
        self.client = SimpleNamespace(identity=SimpleNamespace(repository_id=1150335160, repository=module.REPOSITORY,
                                                               app_id=5486877),
                                      _send=self._open_pulls, _request=self._repo, _ensure_token=lambda: "fixture")
        self.pr = {"number": 1810, "state": "open", "draft": False, "auto_merge": None,
                   "user": {"login": "business-owner"},
                   "base": {"repo": {"id": 1150335160}, "ref": "main", "sha": env.base},
                   "head": {"repo": {"id": 1150335160}, "ref": "feature/business", "sha": git(env.source, "rev-parse", "HEAD")}}
        self.other_pulls = []
        self.repository = {"id": 1150335160, "allow_auto_merge": False}
        self.rows, self.sent = [], []
        self.fault, self.hide, self.after_write = False, False, None
        self.reuse_status_time = NEXT_STATUS_TIME
        self.server_date = "Sat, 28 Nov 2026 13:03:50 GMT"
    def _open_pulls(self, method, path, token, *, params=None):
        if path == f"/repos/{module.REPOSITORY}":
            assert (method, token, params) == ("GET", "fixture", None)
            headers = {"Date": self.server_date} if self.server_date is not None else {}
            return httpx.Response(200, json=self.repository, headers=headers)
        assert (method, path, token, params) == ("GET", f"/repos/{module.REPOSITORY}/pulls", "fixture",
                                                 {**module.OPEN_PULL_PARAMS, "page": 1})
        return httpx.Response(200, json=[pr for pr in [self.pr, *self.other_pulls] if pr["state"] == "open"])
    def _repo(self, method, path, token):
        assert (method, path, token) == ("GET", f"/repos/{module.REPOSITORY}", "fixture")
        return dict(self.repository)
    def get_pr(self, number):
        assert number == 1810
        return copy.deepcopy(self.pr)
    def statuses(self, sha):
        if self.hide:
            return []
        return copy.deepcopy([{"created_at": STATUS_TIME, "updated_at": STATUS_TIME, "target_url": None, **r}
                              for r in self.rows if r["sha"] == sha])
    def set_status(self, sha, context, state, description):
        self.sent.append(state)
        if self.fault:
            raise OutcomeUnknown("已发送结果不明")
        row = {"id": len(self.rows) + 1, "sha": sha, "context": context, "state": state,
               "description": description, "creator": {"login": self.bot, "type": "Bot"}}
        if " reuse=" in description:
            row.update(created_at=self.reuse_status_time, updated_at=self.reuse_status_time)
        else:
            # 同一 SHA 显式重审时，后续状态不会倒退到前一次沿用的创建秒之前。
            stamp = next((r["created_at"] for r in self.rows if r["sha"] == sha and "created_at" in r), STATUS_TIME)
            row.update(created_at=stamp, updated_at=stamp)
        self.rows.insert(0, row)
        if self.after_write:
            self.after_write()
        return row


@pytest.fixture(autouse=True)
def vm_trims(monkeypatch):
    """#1986：测试里不碰真实 Colima。缺省 trim 换成记录器；需要别的行为的用例直接改 lane.vm_trim。"""
    calls = []
    monkeypatch.setattr(module, "trim_vm_disk", lambda root: calls.append(root) or {"state": "trimmed", "fixture": True})
    return calls


@pytest.fixture
def lane(env, monkeypatch):
    for i in range(2):
        (env.source / f"changed-{i}").write_text(str(i))
        git(env.source, "add", ".")
        git(env.source, "commit", "-qm", f"change-{i}")
    monkeypatch.setattr(module, "SOURCE_REPO", env.source)
    gateway = Gateway(env)
    return ExternalReview(gateway, source=env.source, state_root=env.home / "review",
                          checkout_root=env.home / "clones", poll_seconds=0.01,
                          launcher=[sys.executable, str(Path(__file__).with_name("external_review_child.py"))])


def test_business_owner_multi_commit_pr_and_idempotent_resume(lane):
    result = lane.review_pr(1810)
    assert result["verdict"] == "PASS"
    assert [r["model"] for r in result["reviews"]] == list(MODELS)
    assert len({r["session_id"] for r in result["reviews"]}) == 2
    assert lane.gateway.sent == ["pending", "success"]
    target = ReviewTarget(**result["target"])
    for model in MODELS:
        folder = lane.state_root / "runs" / target.key / model
        launch = json.loads((folder / "launch.json").read_text())
        assert "changed-0" in launch["prompt"] and "changed-1" in launch["prompt"]
        assert target.merge_base_sha == lane.gateway.pr["base"]["sha"]
        assert not Path(launch["checkout"]).exists()
        assert (folder / "events.jsonl").is_file() and (folder / "session.jsonl").is_file()
    before = sorted(lane.checkout_root.glob("*/*"))
    assert lane.review_pr(1810)["run_id"] == result["run_id"]
    assert sorted(lane.checkout_root.glob("*/*")) == before
    assert lane.gateway.sent == ["pending", "success"]


@pytest.mark.parametrize("draft", [True, False])
def test_draft_and_non_app_author_are_accepted(lane, draft):
    lane.gateway.pr["draft"] = draft
    assert load_target(lane.gateway, 1810)["head_ref"] == "feature/business"


@pytest.mark.parametrize("change", [lambda p: p.update(state="closed"),
    lambda p: p["base"].update(ref="other"), lambda p: p["head"]["repo"].update(id=9),
    lambda p: p["head"].update(sha="missing"), lambda p: p.pop("draft")])
def test_invalid_target_does_not_launch_or_publish(lane, change):
    change(lane.gateway.pr)
    with pytest.raises(IdentityError):
        lane.review_pr(1810)
    assert lane.gateway.sent == []
    assert not lane.checkout_root.exists()


def test_missing_source_objects_fail_before_pending(lane):
    lane.gateway.pr["head"]["sha"] = "f" * 40
    with pytest.raises(IdentityError, match="needs_source_sync"):
        lane.review_pr(1810)
    assert not lane.gateway.sent


def test_complete_block_maps_failure_and_is_not_retried(lane):
    lane.target(1810, 1)
    (lane.state_root / "runs" / "fake-mode").write_text("BLOCK")
    assert lane.review_pr(1810)["verdict"] == "BLOCK"
    assert lane.gateway.sent == ["pending", "failure"]
    assert lane.review_pr(1810)["verdict"] == "BLOCK"
    assert lane.gateway.sent == ["pending", "failure"]


@pytest.mark.parametrize("field", ["base", "head"])
def test_drift_prevents_publish_even_if_done(lane, field):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    publisher = StatusPublisher(lane.gateway, target, folder, lane.state_root / "locks")
    publisher.publish("pending")
    publisher.publish("success")
    lane.gateway.pr[field]["sha"] = "e" * 40
    with pytest.raises(Stale):
        publisher.publish("success")
    assert lane.gateway.sent == ["pending", "success"]


def test_post_write_drift_is_stale_not_success(lane):
    lane.gateway.after_write = lambda: lane.gateway.pr["head"].update(sha="e" * 40)
    result = lane.review_pr(1810)
    assert result["verdict"] == "STALE"
    assert lane.gateway.sent == ["pending"]


def test_unknown_write_only_reconciles_without_republish(lane):
    target = lane.target(1810, 1)
    lane.gateway.fault = True
    for _ in range(2):
        with pytest.raises(EffectPending):
            lane.review_pr(1810)
    assert lane.gateway.sent == ["pending"]
    lane.reconcile(target.run_id, "已核远端请求确未生效")
    lane.gateway.fault = False
    assert lane.review_pr(1810)["verdict"] == "PASS"
    assert lane.gateway.sent == ["pending", "pending", "success"]


def test_recovered_pending_must_still_be_current_when_quota_check_finishes(lane, monkeypatch):
    target = lane.target(1810, 1)
    write = lane.gateway.set_status

    def delivered_but_unconfirmed(*args):
        write(*args)
        lane.gateway.hide = True
        raise OutcomeUnknown("请求已到达，暂不可读")

    with monkeypatch.context() as fault:
        fault.setattr(lane.gateway, "set_status", delivered_but_unconfirmed)
        with pytest.raises(EffectPending):
            lane.review_pr(1810)
    lane.gateway.hide = False

    def supersede_during_quota():
        lane.gateway.rows.insert(0, {**lane.gateway.rows[0], "id": 999, "description": "其他发布覆盖"})

    monkeypatch.setattr(lane, "admit_quota", supersede_during_quota)
    monkeypatch.setattr(lane, "run_reviewers", lambda *_: pytest.fail("已认回的 pending 失效后不得启动模型"))
    with pytest.raises(module.PublicationNeedsReconcile, match="状态已被覆盖"):
        lane.review_pr(1810, expected_head_sha=target.head_sha, expected_base_sha=target.base_sha,
                       expected_run_id=target.run_id,
                       claim_resume=lambda: pytest.fail("状态失效不得消费续跑机会"))
    assert lane.gateway.sent == ["pending"]


def test_newer_failure_blocks_old_success_and_done(lane):
    lane.review_pr(1810)
    lane.gateway.rows.insert(0, {**lane.gateway.rows[0], "id": 999, "state": "failure"})
    with pytest.raises(EffectPending):
        lane.review_pr(1810)
    assert lane.gateway.sent == ["pending", "success"]


def test_upload_pass_is_not_a_launch_and_missing_supervisor_never_redispatches(lane):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    worker = folder / MODELS[0]
    worker.mkdir()
    (worker / "result.json").write_text('{"summary":"VERDICT: PASS"}')
    (worker / "launch.json").write_text(json.dumps({"model": MODELS[0], "launch_id": "test"}))
    for _ in range(2):
        with pytest.raises(EffectPending):
            lane.review_pr(1810)
    assert lane.gateway.sent == ["pending"]
    assert not lane.checkout_root.exists()


@pytest.mark.parametrize("mutation", [lambda r: r.update(status="failed"), lambda r: r.update(status="cancelled"),
    lambda r: r.update(turn_completed=False), lambda r: r.update(exit_code=1),
    lambda r: r.update(model="other"), lambda r: r.update(session_id="wrong"),
    lambda r: r.pop("filesystem"), lambda r: r["filesystem"].update(source_write="ALLOWED"),
    lambda r: r["after"].update(status=" M README"), lambda r: r.update(result={"summary": "VERDICT: PASS"})])
def test_terminal_receipt_requires_supervision_evidence(lane, mutation):
    result = lane.review_pr(1810)
    target = ReviewTarget(**result["target"])
    folder = lane.state_root / "runs" / target.key / MODELS[0]
    launch = json.loads((folder / "launch.json").read_text())
    receipt = json.loads((folder / "receipt.json").read_text())
    mutation(receipt)
    assert validate_review(target, launch, receipt, folder, lane.source).verdict == "FAILED"


RECONNECT_CASES = json.loads((Path(__file__).parent / "fixtures" / "codex-reconnect.json").read_text())


def _replace_fixture_session_final(path, final, *, session=None):
    rollout = [json.loads(line) for line in path.read_text().splitlines()]
    if session is not None:
        rollout[0]["payload"]["id"] = session
    rollout[-2]["payload"]["content"][0]["text"] = final
    rollout[-1]["payload"]["last_agent_message"] = final
    path.write_text("".join(json.dumps(row) + "\n" for row in rollout))


@pytest.mark.parametrize("scenario", RECONNECT_CASES["cases"], ids=lambda case: case["name"])
def test_reconnect_protocol_matches_child_supervision(lane, scenario):
    result = lane.review_pr(1810)
    target = ReviewTarget(**result["target"])
    folder = lane.state_root / "runs" / target.key / MODELS[0]
    launch = json.loads((folder / "launch.json").read_text())
    receipt = json.loads((folder / "receipt.json").read_text())
    session = RECONNECT_CASES["session_id"]
    events = [{"type": "thread.started", "thread_id": session},
              _command(f"git diff {target.merge_base_sha} {target.head_sha}"), *scenario["events"]]
    (folder / "events.jsonl").write_text("\n".join(json.dumps(e) for e in events) + "\n")
    final = next((event["item"]["text"] for event in reversed(events)
                  if event.get("item", {}).get("type") == "agent_message"), None)
    _replace_fixture_session_final(folder / "session.jsonl", final, session=session)
    receipt.update(session_id=session, result=scenario["result"], exit_code=scenario["exit_code"])
    outcome = validate_review(target, launch, receipt, folder, lane.source)
    assert outcome.verdict == scenario["verdict"], outcome.reason
    assert outcome.session_id == (None if scenario["verdict"] == "FAILED" else session)


def test_symlink_session_cannot_prove_pass(lane, tmp_path):
    result = lane.review_pr(1810)
    target = ReviewTarget(**result["target"])
    folder = lane.state_root / "runs" / target.key / MODELS[0]
    session = folder / "session.jsonl"
    other = tmp_path / "uploaded-pass"
    session.rename(other)
    session.symlink_to(other)
    assert validate_review(target, json.loads((folder / "launch.json").read_text()),
                           json.loads((folder / "receipt.json").read_text()), folder, lane.source).verdict == "FAILED"


def test_status_pagination_error_cannot_mean_absent_or_publish(lane):
    lane.gateway.statuses = lambda sha: (_ for _ in ()).throw(IdentityError("分页失败"))
    with pytest.raises(IdentityError):
        lane.review_pr(1810)
    assert not lane.gateway.sent


def test_set_status_retains_old_success_api():
    requests = []
    client = SimpleNamespace(identity=SimpleNamespace(repository="owner/repo"), bot_login="app[bot]",
                             api=lambda method, path, **kw: requests.append((method, path, kw)) or SimpleNamespace(data={}))
    gateway = RepoGateway(client)
    gateway.create_status("a" * 40, "old", "description")
    gateway.set_status("b" * 40, CONTEXT, "error", "review failed")
    assert [r[2]["json"]["state"] for r in requests] == ["success", "error"]
    assert "target_url" not in requests[1][2]["json"]
    with pytest.raises(ValueError):
        gateway.set_status("b" * 40, CONTEXT, "neutral", "bad")


def test_token_requests_only_external_review_permissions(tmp_path, monkeypatch):
    identity = AppIdentity(5486877, 179444545, 1150335160, "Newchanlun/NewChanlun",
                           "newchanlun-deepagents-1742", tmp_path / "unused.pem")
    captured = []
    import pilot1742.github_app as app
    monkeypatch.setattr(app, "_read_private_key", lambda path: b"fixture")
    monkeypatch.setattr(app.jwt, "encode", lambda *a, **kw: "fixture-jwt")
    def transport(request):
        if request.url.path == "/app":
            value = {"id": identity.app_id, "slug": identity.app_slug}
        elif request.url.path.endswith("/access_tokens"):
            captured.append(json.loads(request.content))
            value = {"token": "fixture", "permissions": TOKEN_PERMISSIONS, "expires_at": "2099-01-01T00:00:00Z"}
        else:
            value = {"id": identity.installation_id, "app_id": identity.app_id, "app_slug": identity.app_slug,
                     "account": {"login": "Newchanlun"}, "repository_selection": "selected",
                     "suspended_at": None, "permissions": app.INSTALLATION_PERMISSIONS}
        return httpx.Response(200, json=value)
    with GitHubAppClient(identity, permissions=TOKEN_PERMISSIONS, transport=httpx.MockTransport(transport)) as client:
        client._ensure_token()
    assert captured == [{"repository_ids": [1150335160], "permissions": {
        "metadata": "read", "contents": "read", "pull_requests": "read", "statuses": "write"}}]


def test_recover_after_spawn_without_second_model_call(lane, monkeypatch):
    original = module._save
    crashed = False
    def save(path, value):
        nonlocal crashed
        if path.name == "process.json" and not crashed:
            crashed = True
            raise KeyboardInterrupt("crash after spawn before process record")
        return original(path, value)
    monkeypatch.setattr(module, "_save", save)
    with pytest.raises(KeyboardInterrupt):
        lane.review_pr(1810)
    result = lane.review_pr(1810)
    assert result["verdict"] == "PASS"
    assert sorted((lane.state_root / "runs" / "launches").read_text().splitlines()) == sorted(MODELS)
    assert lane.gateway.sent == ["pending", "success"]


def test_new_attempt_supersedes_inflight_old_run(lane):
    first = lane.target(1810, 1)
    second = lane.target(1810, 2)
    old = StatusPublisher(lane.gateway, first, lane.state_root / "runs" / first.key, lane.state_root / "locks")
    new = StatusPublisher(lane.gateway, second, lane.state_root / "runs" / second.key, lane.state_root / "locks")
    old.publish("pending")
    new.publish("pending")
    new.publish("failure")
    with pytest.raises(Stale):
        old.publish("success")
    with pytest.raises(Stale):
        old.publish("pending")
    assert lane.gateway.sent == ["pending", "pending", "failure"]


def test_status_transport_pages_are_complete_and_failure_does_not_publish(lane):
    requests = []
    pr = lane.gateway.pr
    identity = AppIdentity(5486877, 179444545, 1150335160, "Newchanlun/NewChanlun",
                           "newchanlun-deepagents-1742", Path("/unused-fixture.pem"))
    def transport(request):
        requests.append(request)
        if request.url.path.endswith("/pulls/1810"):
            return httpx.Response(200, json=pr)
        page = int(request.url.params.get("page", "1"))
        if page == 1:
            url = f"https://api.github.com{request.url.path}?page=2"
            return httpx.Response(200, json=[], headers={"Link": f'<{url}>; rel="next last"'})
        return httpx.Response(500, json={"error": "fixture"})
    with GitHubAppClient(identity, permissions=TOKEN_PERMISSIONS, transport=httpx.MockTransport(transport)) as client:
        client._token = "fixture"
        client._expires_at = 99999999999
        lane.gateway = ReviewGateway(client)
        with pytest.raises(IdentityError):
            lane.review_pr(1810)
    assert len([r for r in requests if r.url.path.endswith("/statuses")]) == 2
    assert all(r.method == "GET" for r in requests)


def test_older_unstarted_target_cannot_supersede_newer_attempt(lane):
    first = lane.target(1810, 1)
    second = lane.target(1810, 2)
    new = StatusPublisher(lane.gateway, second, lane.state_root / "runs" / second.key, lane.state_root / "locks")
    new.publish("pending")
    old = StatusPublisher(lane.gateway, first, lane.state_root / "runs" / first.key, lane.state_root / "locks")
    with pytest.raises(Stale):
        old.publish("pending")
    assert lane.gateway.sent == ["pending"]


def test_publication_rechecks_controller_code(lane):
    target = lane.target(1810, 1)
    publisher = StatusPublisher(lane.gateway, target, lane.state_root / "runs" / target.key, lane.state_root / "locks")
    git(lane.source, "commit", "--allow-empty", "-qm", "controller advanced")
    with pytest.raises(Stale, match="controller"):
        publisher.publish("success")
    assert not lane.gateway.sent


@pytest.mark.parametrize("args", [["--help"], ["review-pr", "--help"], ["status", "--help"]])
def test_cli_help_is_offline(args):
    with pytest.raises(SystemExit) as caught:
        module.main(args)
    assert caught.value.code == 0


@pytest.mark.parametrize("number", ["0", "-1", "abc"])
def test_cli_rejects_invalid_pr_before_auth(number):
    with pytest.raises(SystemExit) as caught:
        module.main(["review-pr", "--pr", number, "--private-key", "/never-read.pem"])
    assert caught.value.code == 2


def test_cli_status_uses_no_auth(lane, monkeypatch, capsys):
    monkeypatch.setattr(module, "ExternalReview", lambda gateway: lane)
    monkeypatch.setattr(module, "ReviewAppClient", lambda *a, **kw: pytest.fail("status must stay offline"))
    assert module.main(["status", "--pr", "1810"]) == 0
    assert json.loads(capsys.readouterr().out) == []


@pytest.mark.parametrize("history_count", [1, 4])
def test_snapshot_omits_obsolete_blobs_but_preserves_graph_and_diff(lane, tmp_path, history_count):
    import os
    old = lane.source / "obsolete.bin"
    old_blobs = []
    for i in range(history_count):
        old.write_bytes(os.urandom(2 * 1024 * 1024))
        git(lane.source, "add", ".")
        git(lane.source, "commit", "-qm", f"unrelated old payload {i}")
        old_blobs.append(git(lane.source, "rev-parse", "HEAD:obsolete.bin"))
    old.unlink()
    git(lane.source, "add", ".")
    git(lane.source, "commit", "-qm", "remove old payload")
    base = git(lane.source, "rev-parse", "HEAD")
    git(lane.source, "checkout", "-qb", "candidate")
    (lane.source / "later").write_text("new PR\n")
    git(lane.source, "add", ".")
    git(lane.source, "commit", "-qm", "PR first")
    (lane.source / "later").write_text("whole PR\n")
    git(lane.source, "commit", "-am", "PR second", "-q")
    head = git(lane.source, "rev-parse", "HEAD")
    git(lane.source, "checkout", "-q", "main")
    (lane.source / "base-only").write_text("main advanced\n")
    git(lane.source, "add", ".")
    git(lane.source, "commit", "-qm", "base advanced")
    lane.gateway.pr["base"]["sha"] = git(lane.source, "rev-parse", "HEAD")
    lane.gateway.pr["head"]["sha"] = head
    target = lane.target(1810, 1)
    checkout = tmp_path / "snapshot"
    frozen = module.prepare_review(target, lane.source, checkout)
    assert frozen.changed_files == ("later",)
    assert git(checkout, "status", "--porcelain", "--untracked-files=all") == ""
    assert git(checkout, "rev-parse", "--abbrev-ref", "HEAD") == "HEAD"
    assert git(checkout, "merge-base", target.base_sha, head) == base
    assert git(checkout, "diff", "--binary", base, head) == git(lane.source, "diff", "--binary", base, head)
    assert git(checkout, "log", "--format=%H", head) == git(lane.source, "log", "--format=%H", head)
    import subprocess
    for old_blob in old_blobs:
        assert subprocess.run(["git", "-C", str(checkout), "cat-file", "-e", old_blob], capture_output=True).returncode != 0
    assert "remote" not in (checkout / ".git/config").read_text()
    assert not (checkout / ".git/objects/info/alternates").exists()
    assert not (checkout / ".git/hooks").exists()
    assert sum(p.stat().st_size for p in (checkout / ".git/objects").rglob("*.pack")) < 128 * 1024


def test_terminal_reclaims_only_checkout_and_retains_evidence(lane):
    result = lane.review_pr(1810)
    target = ReviewTarget(**result["target"])
    for model in MODELS:
        worker = lane.state_root / "runs" / target.key / model
        assert not Path(module._read(worker / "launch.json")["checkout"]).exists()
        for name in ("launch.json", "receipt.json", "events.jsonl", "session.jsonl"):
            assert (worker / name).is_file()
    assert lane.review_pr(1810)["verdict"] == "PASS"
    assert sorted((lane.state_root / "runs" / "launches").read_text().splitlines()) == sorted(MODELS)


@pytest.mark.parametrize("crash_point", ["during-prepare", "after-prepare"])
def test_prepare_interruption_recovers_without_duplicate_dispatch(lane, monkeypatch, crash_point):
    original = module.prepare_review
    crashed = False
    def prepare(target, source, checkout):
        nonlocal crashed
        if not crashed:
            crashed = True
            if crash_point == "during-prepare":
                checkout.mkdir(parents=True)
                (checkout / "partial").write_text("interrupted snapshot")
            else:
                original(target, source, checkout)
            raise KeyboardInterrupt("prepare interrupted")
        return original(target, source, checkout)
    monkeypatch.setattr(module, "prepare_review", prepare)
    with pytest.raises(KeyboardInterrupt):
        lane.review_pr(1810)
    assert lane.review_pr(1810)["verdict"] == "PASS"
    assert sorted((lane.state_root / "runs" / "launches").read_text().splitlines()) == sorted(MODELS)


def test_fresh_reviewers_run_concurrently_and_any_failure_fails_the_run(lane):
    lane.target(1810, 1)
    (lane.state_root / "runs" / "fake-mode").write_text("failed")
    result = lane.review_pr(1810)
    assert result["verdict"] == "FAILED"
    assert sorted((lane.state_root / "runs" / "launches").read_text().splitlines()) == sorted(MODELS)
    assert not list(lane.checkout_root.iterdir())


def test_reviewers_overlap_in_time(lane, monkeypatch):
    import threading
    started, both = [], threading.Event()
    real = lane.run_review
    def run_review(target, model, folder):
        started.append(model)
        if len(started) == len(MODELS):
            both.set()
        assert both.wait(30), "第二位 reviewer 没有在第一位结束前启动"
        return real(target, model, folder)
    monkeypatch.setattr(lane, "run_review", run_review)
    assert lane.review_pr(1810)["verdict"] == "PASS"


def test_resume_after_first_failure_stays_serial(lane):
    target = lane.target(1810, 1)
    (lane.state_root / "runs" / target.key / MODELS[0]).mkdir()
    (lane.state_root / "runs" / "fake-mode").write_text("failed")
    assert lane.review_pr(1810)["verdict"] == "FAILED"
    assert (lane.state_root / "runs" / "launches").read_text().splitlines() == [MODELS[0]]


def test_exited_supervisor_before_receipt_is_terminal_not_pending(lane):
    lane.launcher = [sys.executable, "-c", "raise SystemExit(3)"]
    result = lane.review_pr(1810)
    assert result["verdict"] == "FAILED"
    assert lane.gateway.sent == ["pending", "error"]
    assert lane.review_pr(1810)["verdict"] == "FAILED"


def test_stale_publication_preserves_completed_reviews(lane):
    def drift_after_success():
        if lane.gateway.sent[-1] == "success":
            lane.gateway.pr["head"]["sha"] = "e" * 40
    lane.gateway.after_write = drift_after_success
    result = lane.review_pr(1810)
    assert result["verdict"] == "STALE"
    assert [r["verdict"] for r in result["reviews"]] == ["PASS", "PASS"]


def test_low_space_refuses_registration_before_attempt_or_status(lane, monkeypatch):
    monkeypatch.setattr(module.shutil, "disk_usage", lambda path: SimpleNamespace(free=1))
    with pytest.raises(IdentityError, match="空间不足：2 份并发快照共需 .*可用 1 bytes；未登记 attempt"):
        lane.review_pr(1810)
    assert not list((lane.state_root / "runs").glob("*/target.json"))
    assert lane.gateway.sent == []
    assert not lane.checkout_root.exists()


def test_admission_counts_every_reviewer_snapshot(lane, monkeypatch):
    data = module.load_target(lane.gateway, 1810)
    merge_base = git(lane.source, "merge-base", data["base_sha"], data["head_sha"])
    probe = module.ReviewTarget(**data, merge_base_sha=merge_base, run_id="probe", attempt=1,
                                policy_version=module.POLICY, controller_code_head="x", registered_at_ns=0)
    _, single = module.snapshot_plan(lane.source, probe)
    monkeypatch.setattr(module.shutil, "disk_usage", lambda path: SimpleNamespace(free=single * len(MODELS) - 1))
    with pytest.raises(IdentityError, match=f"共需 {single * len(MODELS)} bytes"):
        lane.review_pr(1810)
    assert lane.gateway.sent == []


def test_cleanup_preserves_live_or_unknown_activity(lane, monkeypatch):
    result = lane.review_pr(1810)
    target = ReviewTarget(**result["target"])
    folder = lane.state_root / "runs" / target.key
    worker = folder / MODELS[0]
    checkout = lane.checkout_root / target.run_id / MODELS[0]
    checkout.mkdir(parents=True)
    (checkout / "retained").write_text("active source")
    monkeypatch.setattr(module, "_ps_rows", lambda: [(8123, 8123, "S", f"unknown-tool {checkout}")])
    assert not lane.cleanup_checkout(target, MODELS[0], folder)
    assert (checkout / "retained").exists()
    monkeypatch.setattr(module, "_ps_rows", lambda: [])
    assert lane.cleanup_checkout(target, MODELS[0], folder)
    assert (worker / "session.jsonl").is_file()


def test_cleanup_preserves_unconfirmed_container(lane):
    result = lane.review_pr(1810)
    target = ReviewTarget(**result["target"])
    folder = lane.state_root / "runs" / target.key
    worker = folder / MODELS[0]
    checkout = lane.checkout_root / target.run_id / MODELS[0]
    checkout.mkdir(parents=True)
    receipt = module._read(worker / "receipt.json")
    receipt["container_closed"] = False
    module._save(worker / "receipt.json", receipt)
    assert not lane.cleanup_checkout(target, MODELS[0], folder)
    assert checkout.exists()


@pytest.mark.parametrize("removed", [True, False])
def test_cleanup_removes_review_volume_the_supervisor_left(lane, removed):
    """#1986：监督删卷失败（volume_removed=false）时，宿主回收 checkout 时补删本 launch 的卷；删不掉记 retained，checkout 照删。"""
    result = lane.review_pr(1810)
    target = ReviewTarget(**result["target"])
    folder = lane.state_root / "runs" / target.key
    worker = folder / MODELS[0]
    checkout = lane.checkout_root / target.run_id / MODELS[0]
    checkout.mkdir(parents=True)
    volume = module.REVIEW_VOLUME_PREFIX + module._read(worker / "launch.json")["launch_id"]
    receipt = module._read(worker / "receipt.json")
    module._save(worker / "receipt.json", {**receipt, "volume": volume, "volume_removed": False})
    calls = []
    lane.remove_review_volume = lambda name: calls.append(name) or removed
    assert lane.cleanup_checkout(target, MODELS[0], folder)
    assert calls == [volume] and not checkout.exists()
    assert module._read(worker / "checkout-cleanup.json") == {
        "state": "removed", "checkout": str(checkout), "volume": volume, "volume_state": "removed" if removed else "retained"}
    # 监督已删掉的卷不再删；回执里不属于本 launch 的卷名拒绝，不删别的卷。
    calls.clear()
    module._save(worker / "receipt.json", {**receipt, "volume": volume, "volume_removed": True})
    assert lane.cleanup_checkout(target, MODELS[0], folder) and calls == []
    module._save(worker / "receipt.json", {**receipt, "volume": module.REVIEW_VOLUME_PREFIX + "0" * 36, "volume_removed": False})
    with pytest.raises(IdentityError, match="不属于本次 launch"):
        lane.cleanup_checkout(target, MODELS[0], folder)
    assert calls == []


class FakeDocker:
    """按标签列出的卷与容器；记录每条 docker 命令。rm/volume rm 真的把对象从列表里删掉。"""

    def __init__(self, volumes=(), containers=(), volume_rm_stderr=None):
        self.volumes = dict(volumes)        # name -> launch_id
        self.containers = dict(containers)  # id -> (launch_id, volume or None)
        self.volume_rm_stderr = volume_rm_stderr
        self.calls = []

    def __call__(self, args):
        self.calls.append(args)
        ok = lambda out="": subprocess.CompletedProcess(args, 0, out, "")
        if args[:2] == ["volume", "ls"]:
            return ok("".join(f"{n}\t{l}\n" for n, l in self.volumes.items()))
        if args[:2] == ["ps", "-a"] and "--format" in args:
            return ok("".join(f"{c}\t{l}\n" for c, (l, _) in self.containers.items()))
        if args[:2] == ["ps", "-a"]:
            volume = args[-1].removeprefix("volume=")
            return ok("".join(f"{c}\n" for c, (_, v) in self.containers.items() if v == volume))
        if args[:2] == ["rm", "-f"]:
            self.containers.pop(args[2], None)
            return ok()
        if args[:2] == ["volume", "rm"]:
            if self.volume_rm_stderr:
                return subprocess.CompletedProcess(args, 1, "", self.volume_rm_stderr)
            if any(v == args[2] for _, v in self.containers.values()):
                return subprocess.CompletedProcess(args, 1, "", "volume is in use")
            return ok() if self.volumes.pop(args[2], None) else subprocess.CompletedProcess(args, 1, "", "no such volume")
        raise AssertionError(args)


def test_remove_review_volume_removes_holders_first_and_only_accepts_review_names(lane):
    with pytest.raises(IdentityError):
        lane.remove_review_volume("f3-controller-data")
    name = module.REVIEW_VOLUME_PREFIX + "a" * 36
    # Sandcastle close 吞掉 rm 错误时残留的审阅容器、没删掉的辅助容器都会占住卷。
    lane.docker = FakeDocker({name: "a" * 36}, {"c1": ("a" * 36, name), "c2": ("x", None)})
    assert lane.remove_review_volume(name)
    assert lane.docker.calls == [["ps", "-a", "-q", "--filter", f"volume={name}"], ["rm", "-f", "c1"], ["volume", "rm", name]]
    assert lane.remove_review_volume(name)  # 已不存在也算删掉
    lane.docker = FakeDocker(volume_rm_stderr="volume is in use")
    assert not lane.remove_review_volume(name)


def test_reaper_removes_dead_launch_volume_and_containers_before_next_dispatch(lane, monkeypatch):
    """#1986 BLOCK：监督被 SIGTERM（Sandcastle 钩子 process.exit，finally 不跑、无回执）或 SIGKILL 打断后，
    合成回执没有 volume 字段、container_closed=false，卷和容器只剩标签。下一次派发前 reaper 必须按标签收掉。"""
    lane.launcher = [sys.executable, "-c", "raise SystemExit(3)"]  # 监督没写回执就退出
    assert lane.review_pr(1810)["verdict"] == "FAILED"
    first = ReviewTarget(**module._read(next((lane.state_root / "runs").glob("*/target.json"))))
    dead = module._read(lane.state_root / "runs" / first.key / MODELS[0] / "launch.json")["launch_id"]
    receipt = module._read(lane.state_root / "runs" / first.key / MODELS[0] / "receipt.json")
    assert "volume" not in receipt and receipt["container_closed"] is False
    # 存活 launch：别的 run 正在跑的监督（进程表里有它的 --output-dir）；未登记的 launch_id 不属于本 state_root。
    live_worker = lane.state_root / "runs" / "live-run" / MODELS[1]
    live_worker.mkdir(parents=True)
    live = str(uuid.uuid4())
    module._save(live_worker / "launch.json", {"launch_id": live})
    unknown = str(uuid.uuid4())
    vol = lambda launch: module.REVIEW_VOLUME_PREFIX + launch
    lane.docker = FakeDocker(
        {vol(dead): dead, vol(live): live, vol(unknown): unknown},
        {"review-dead": (dead, vol(dead)), "helper-dead": (dead, vol(dead)), "review-live": (live, vol(live)),
         "helper-unknown": (unknown, vol(unknown))})
    real_rows = module._ps_rows
    monkeypatch.setattr(module, "_ps_rows", lambda: [*real_rows(), (4242, 4242, "S", f"tsx worker --output-dir {live_worker}")])
    lane.launcher = [sys.executable, str(Path(__file__).with_name("external_review_child.py"))]
    assert lane.review_pr(1810, 2)["verdict"] == "PASS"
    assert vol(dead) not in lane.docker.volumes
    assert "review-dead" not in lane.docker.containers and "helper-dead" not in lane.docker.containers
    assert set(lane.docker.volumes) == {vol(live), vol(unknown)}
    assert set(lane.docker.containers) == {"review-live", "helper-unknown"}
    log = [json.loads(line) for line in (lane.state_root / "volume-reaper.jsonl").read_text().splitlines()]
    reaped = [e for e in log if e["action"] == "reaped"]
    assert reaped and reaped[0]["launch_id"] == dead and reaped[0]["volumes"] == [vol(dead)]
    assert any(e["action"] == "retained" and e["launch_id"] == unknown for e in log)
    assert not any(e.get("launch_id") == live for e in log)
    # 每轮一行计数：删掉的、留下的（未登记 launch）、存活 launch 占着的卷都报数。
    summaries = [e for e in log if e["action"] == "summary"]
    assert summaries[0] == {"at": summaries[0]["at"], "action": "summary", "reaped_volumes": 1, "retained_volumes": 1,
                            "live_volumes": 1}
    # 两位 reviewer 并发派发，各跑一轮 reaper，可能都看见同一个死卷；重复删除无害。
    assert all(s["retained_volumes"] == 1 and s["live_volumes"] == 1 for s in summaries)


def _dead_launch(lane, run):
    launch_id = str(uuid.uuid4())
    worker = lane.state_root / "runs" / run / MODELS[0]
    worker.mkdir(parents=True)
    module._save(worker / "launch.json", {"launch_id": launch_id})
    return launch_id, module.REVIEW_VOLUME_PREFIX + launch_id


def test_reaper_trims_vm_only_after_removing_a_volume(lane, vm_trims):
    """#1986：本轮删掉了卷才 trim，trim 以 checkout_root 为节流根、结果记进 reaper 日志；没删卷不 trim。"""
    dead, name = _dead_launch(lane, "dead-run")
    unknown = str(uuid.uuid4())
    lane.docker = FakeDocker({name: dead, module.REVIEW_VOLUME_PREFIX + unknown: unknown}, {"c1": (dead, name)})
    entries = lane.reap_review_volumes()
    assert vm_trims == [lane.checkout_root]
    assert entries[-1] == {"action": "vm_trim", "state": "trimmed", "fixture": True}
    # 再跑一轮：死卷已删，只剩未登记 launch 的卷（不碰）——没有删卷，不 trim。
    assert not any(e["action"] == "vm_trim" for e in lane.reap_review_volumes())
    # 卷删不掉（in use）也不 trim。
    stuck, stuck_name = _dead_launch(lane, "stuck-run")
    lane.docker = FakeDocker({stuck_name: stuck}, volume_rm_stderr="volume is in use")
    assert not any(e["action"] == "vm_trim" for e in lane.reap_review_volumes())
    assert vm_trims == [lane.checkout_root]
    log = [json.loads(line) for line in (lane.state_root / "volume-reaper.jsonl").read_text().splitlines()]
    assert [e["state"] for e in log if e["action"] == "vm_trim"] == ["trimmed"]


def test_vm_trim_failure_never_blocks_dispatch_or_changes_verdict(lane):
    """trim 抛错只记日志；派发照常、结论不变。"""
    dead, name = _dead_launch(lane, "dead-run")
    lane.docker = FakeDocker({name: dead})
    def broken(root):
        raise TimeoutError("colima hung")
    lane.vm_trim = broken
    assert lane.review_pr(1810)["verdict"] == "PASS"
    log = [json.loads(line) for line in (lane.state_root / "volume-reaper.jsonl").read_text().splitlines()]
    trims = [e for e in log if e["action"] == "vm_trim"]
    assert trims and trims[0]["state"] == "failed" and trims[0]["reason"] == "TimeoutError"
    assert name not in lane.docker.volumes


def test_reaper_failure_never_blocks_dispatch(lane):
    lane.docker = lambda args: subprocess.CompletedProcess(args, 125, "", "docker unavailable")
    assert lane.review_pr(1810)["verdict"] == "PASS"
    log = [json.loads(line) for line in (lane.state_root / "volume-reaper.jsonl").read_text().splitlines()]
    assert {e["reason"] for e in log} == {"docker_unavailable"}


def test_multiple_attempts_reclaim_each_checkout(lane):
    for attempt in (1, 2, 3):
        assert lane.review_pr(1810, attempt)["verdict"] == "PASS"
        assert not list(lane.checkout_root.iterdir())
    assert sorted((lane.state_root / "runs" / "launches").read_text().splitlines()) == sorted(list(MODELS) * 3)
    assert len(list((lane.state_root / "runs").glob("*/outcome.json"))) == 3


def test_no_intent_never_grants_checkout_deletion(lane):
    target = lane.target(1810, 1)
    checkout = lane.checkout_root / target.run_id / MODELS[0]
    checkout.mkdir(parents=True)
    assert not lane.cleanup_checkout(target, MODELS[0], lane.state_root / "runs" / target.key)
    assert checkout.exists()



def test_failed_spawn_has_terminal_receipt_and_reclaims_checkout(lane):
    lane.launcher = ["/nonexistent-fixture-launcher"]
    result = lane.review_pr(1810)
    assert result["verdict"] == "FAILED"
    assert lane.gateway.sent == ["pending", "error"]
    assert not list(lane.checkout_root.iterdir())
    target = ReviewTarget(**result["target"])
    worker = lane.state_root / "runs" / target.key / MODELS[0]
    assert module._read(worker / "receipt.json")["failure_reason"] == "SupervisorNotStarted"


def test_space_exhausted_after_prepare_stops_before_model(lane, monkeypatch):
    def disk_usage(path):  # 只有模型启动前对 checkout 本身的复查看到空间耗尽
        return SimpleNamespace(free=1 if Path(path).name in MODELS else 10**12)
    monkeypatch.setattr(module.shutil, "disk_usage", disk_usage)
    result = lane.review_pr(1810)
    assert result["verdict"] == "FAILED"
    assert "模型启动前" in result["reviews"][0]["reason"]
    assert not (lane.state_root / "runs" / "launches").exists()
    assert not list(lane.checkout_root.iterdir())


def _launches(lane):
    path = lane.state_root / "runs" / "launches"
    return len(path.read_text().splitlines()) if path.exists() else 0


def _advance_main(lane, env, *, conflict=False, rewrite=None):
    """main 前进后把 main 合进 PR head，模拟 strict 下的追平。"""
    src = env.source
    controller = git(src, "rev-parse", "HEAD")
    git(src, "checkout", "-q", lane.gateway.pr["base"]["sha"])
    (src / ("changed-0" if conflict else "unrelated")).write_text("main side\n" if conflict else f"main side {len(lane.gateway.rows)}\n")
    git(src, "add", ".")
    git(src, "commit", "--allow-empty", "-qm", "main advances")
    base = git(src, "rev-parse", "HEAD")
    git(src, "checkout", "-q", lane.gateway.pr["head"]["sha"])
    if conflict:
        assert subprocess.run(["git", "-C", str(src), "merge", "-q", "--no-edit", base],
                              capture_output=True).returncode != 0
        (src / "changed-0").write_text("0\nmain side\n")
        git(src, "add", ".")
        git(src, "commit", "-qm", "resolve conflict")
    else:
        git(src, "merge", "-q", "--no-edit", base)
    if rewrite is not None:
        (src / "changed-1").write_text(rewrite)
        git(src, "commit", "-qam", "patch changes")
    lane.gateway.pr["base"]["sha"], lane.gateway.pr["head"]["sha"] = base, git(src, "rev-parse", "HEAD")
    git(src, "checkout", "-q", controller)  # 宿主 controller 不随 PR 追平而变，只在部署时变


def test_same_patch_on_new_base_reuses_pass_without_model(lane, env):
    first = lane.review_pr(1810)
    _advance_main(lane, env)
    result = lane.review_pr(1810)
    assert result["verdict"] == "PASS" and result["reviews"] == []
    assert result["reused_from"]["run_id"] == first["run_id"]
    assert result["target"]["patch_id"] == first["target"]["patch_id"]
    assert result["target"]["merge_base_sha"] != first["target"]["merge_base_sha"]
    assert _launches(lane) == len(MODELS)
    assert lane.gateway.sent == ["pending", "success", "pending", "success"]
    row = lane.gateway.rows[0]
    assert result["registration_evidence"]["original_status_updated_at"] == STATUS_TIME
    assert module.github_second(row["created_at"]) - module.github_second(STATUS_TIME) == 1
    assert row["sha"] == lane.gateway.pr["head"]["sha"]
    assert f"reuse={first['run_id']} p={first['target']['patch_id'][7:19]}" in row["description"]
    assert len(row["description"]) <= 140
    assert lane.review_pr(1810)["publication"]["id"] == row["id"]  # 重跑只读回，不重发
    assert lane.gateway.sent == ["pending", "success", "pending", "success"]


@pytest.mark.parametrize("history", ["touch-and-revert", "second-parent-only"])
def test_r44_same_patch_without_clean_first_parent_history_gets_full_review(lane, env, history):
    original = ReviewTarget(**lane.review_pr(1810)["target"])
    src = env.source
    git(src, "checkout", "-q", original.base_sha)
    if history == "touch-and-revert":
        (src / "changed-0").write_text("main temporarily touches a patch path")
        git(src, "add", "changed-0")
        git(src, "commit", "-qm", "touch patch path")
        git(src, "revert", "--no-edit", "HEAD")
    else:
        # 原 base 仅为第二父；两父的树相同也不能当作第一父链上的原 base。
        tree = git(src, "rev-parse", f"{original.base_sha}^{{tree}}")
        side = git(src, "commit-tree", tree, "-m", "different first parent")
        tip = git(src, "commit-tree", tree, "-p", side, "-p", original.base_sha, "-m", "merge old base as side")
        git(src, "checkout", "-q", tip)
    base = git(src, "rev-parse", "HEAD")
    git(src, "checkout", "-q", original.head_sha)
    git(src, "merge", "-q", "--no-edit", base)
    lane.gateway.pr["base"]["sha"] = base
    lane.gateway.pr["head"]["sha"] = git(src, "rev-parse", "HEAD")
    git(src, "checkout", "-q", original.controller_code_head)

    result = lane.review_pr(1810)
    assert result["target"]["patch_id"] == original.patch_id
    assert not result["target"]["reuse_planned"] and "reused_from" not in result
    assert [review["model"] for review in result["reviews"]] == list(MODELS)
    assert _launches(lane) == 2 * len(MODELS)


@pytest.mark.parametrize("created", [STATUS_TIME, NEXT_STATUS_TIME])
def test_r44_reused_success_must_follow_original_update_not_creation(lane, env, created):
    first = lane.review_pr(1810)
    old = next(row for row in lane.gateway.rows if row["id"] == first["publication"]["id"])
    old["updated_at"] = NEXT_STATUS_TIME
    lane.gateway.reuse_status_time = created
    _advance_main(lane, env)
    target = lane.target(1810, 1)
    with pytest.raises(module.PublicationNeedsReconcile, match="严格晚于"):
        lane.review_pr(1810)
    folder = lane.state_root / "runs" / target.key
    saved = module._read(folder / "outcome.json")
    assert saved["registration_evidence"]["original_status_updated_at"] == NEXT_STATUS_TIME
    assert "publication" not in saved
    assert lane.publication_needs_reconcile(asdict(target))
    with pytest.raises(module.PublicationNeedsReconcile):
        lane.review_pr(1810)
    assert lane.gateway.sent == ["pending", "success", "pending", "success"]


def test_r44_reuse_does_not_send_success_in_original_update_second(lane, env, monkeypatch):
    lane.review_pr(1810)
    _advance_main(lane, env)
    with monkeypatch.context() as same_second:
        same_second.setattr(lane.gateway, "server_date", "Sat, 28 Nov 2026 13:03:48 GMT")
        with pytest.raises(EffectPending, match="未发送沿用 success"):
            lane.review_pr(1810)
    assert lane.gateway.sent == ["pending", "success", "pending"]
    assert lane.review_pr(1810)["publication"]["state"] == "success"
    assert _launches(lane) == len(MODELS)


def test_success_recovered_by_same_attempt_records_publication_and_is_reusable(lane, env, monkeypatch):
    # #1942 attempt 49285：终态 success 已送达但读回一直看不到，同一 attempt 重跑认回后 outcome 缺 publication，
    # 追平后同补丁没法沿用、整轮重审。
    monkeypatch.setattr(delivery, "READBACK_DELAYS", ())
    gateway = lane.gateway
    gateway.after_write = lambda: setattr(gateway, "hide", gateway.sent[-1] == "success")
    with pytest.raises(EffectPending):
        lane.review_pr(1810)
    gateway.hide, gateway.after_write = False, None
    first = lane.review_pr(1810)
    assert gateway.sent == ["pending", "success"]
    folder = lane.state_root / "runs" / ReviewTarget(**first["target"]).key
    saved = json.loads((folder / "outcome.json").read_text())
    assert saved["publication"]["state"] == "success" and saved["publication"]["id"] == gateway.rows[0]["id"]
    _advance_main(lane, env)
    result = lane.review_pr(1810)
    assert result["reused_from"]["run_id"] == first["run_id"] and result["reviews"] == []
    assert _launches(lane) == len(MODELS)


# 只改空白也必须重审：git patch-id 会忽略空白，所以补丁身份不用它。
@pytest.mark.parametrize("change", ["patch", "whitespace", "conflict"])
def test_changed_patch_or_conflict_resolution_is_reviewed_again(lane, env, change):
    first = lane.review_pr(1810)
    _advance_main(lane, env, conflict=change == "conflict",
                  rewrite={"patch": "changed again\n", "whitespace": " 1"}.get(change))
    result = lane.review_pr(1810)
    assert result["target"]["patch_id"] != first["target"]["patch_id"]
    assert "reused_from" not in result and len(result["reviews"]) == len(MODELS)
    assert _launches(lane) == 2 * len(MODELS)


@pytest.mark.parametrize("first_verdict", ["BLOCK", "FAILED"])
def test_non_pass_conclusion_is_not_reused(lane, env, first_verdict):
    launcher = lane.launcher
    if first_verdict == "BLOCK":
        (lane.state_root / "runs").mkdir(parents=True)
        (lane.state_root / "runs" / "fake-mode").write_text("BLOCK")
    else:
        lane.launcher = ["/nonexistent-fixture-launcher"]
    assert lane.review_pr(1810)["verdict"] == first_verdict
    (lane.state_root / "runs" / "fake-mode").unlink(missing_ok=True)
    lane.launcher = launcher
    _advance_main(lane, env)
    result = lane.review_pr(1810)
    assert result["verdict"] == "PASS" and "reused_from" not in result
    assert len(result["reviews"]) == len(MODELS)


@pytest.mark.parametrize("claim", ["PASS", "BLOCK"])
def test_zero_tool_conclusion_is_error_not_verdict(lane, claim):
    """#1968：没跑过任何命令的审查员说 PASS 不能放行，说 BLOCK 也不能否决；两种都只能是 error。"""
    _modes(lane, **{MODELS[0]: f"{claim}:notool", MODELS[1]: "PASS"})
    result = lane.review_pr(1810)
    assert result["verdict"] == "FAILED" and result["state"] == "error"
    assert lane.gateway.sent == ["pending", "error"]
    kimi, opus = result["reviews"]
    assert kimi["verdict"] == "FAILED" and "未读取冻结候选补丁" in kimi["reason"]
    assert opus["verdict"] == "PASS"


# lane 的冻结补丁在审查员日志里的样子（git diff merge-base head 的输出）
LANE_PATCH = "".join(f"diff --git a/changed-{i} b/changed-{i}\nnew file mode 100644\n--- /dev/null\n+++ b/changed-{i}\n"
                     f"@@ -0,0 +1 @@\n+{i}\n\\ No newline at end of file\n" for i in range(2))


def _command(script: str, exit_code: int = 0, output: str | None = LANE_PATCH) -> dict:
    """Codex 记录 command_execution 的真实形状：`/bin/bash -lc <shell 引号包好的脚本>`，输出在 aggregated_output；
    `output=None` 是这个字段没进日志。"""
    item = {"type": "command_execution", "command": f"/bin/bash -lc {shlex.quote(script)}",
            "status": "completed" if exit_code == 0 else "failed", "exit_code": exit_code}
    return {"type": "item.completed", "item": item if output is None else {**item, "aggregated_output": output}}


def _verdicts_with_commands(lane, claim: str, cases: dict) -> dict[str, module.ReviewOutcome]:
    """跑一次 PASS/BLOCK 审查，再把 events.jsonl 依次换成每个用例的命令序列重新判定。"""
    _modes(lane, **{model: claim for model in MODELS})
    target = ReviewTarget(**lane.review_pr(1810)["target"])
    folder = lane.state_root / "runs" / target.key / MODELS[0]
    events = [json.loads(line) for line in (folder / "events.jsonl").read_text().splitlines()]
    events = [e for e in events if e.get("item", {}).get("type") != "command_execution"]
    launch, receipt = json.loads((folder / "launch.json").read_text()), json.loads((folder / "receipt.json").read_text())
    outcomes = {}
    for case, commands in cases.items():
        (folder / "events.jsonl").write_text("\n".join(json.dumps(e) for e in [
            events[0], *(c(target) for c in commands), *events[1:]]) + "\n")
        outcomes[case] = validate_review(target, launch, receipt, folder, lane.source)
    return outcomes


def _diff(flags: str = "", tail: str = "") -> list:
    return [lambda t: _command(f"git diff {flags}{' ' if flags else ''}{t.merge_base_sha} {t.head_sha}{tail}")]


def _meta(t) -> str:
    """`git show --no-patch --format='%H%n%an%n%B' <head>` 的输出；提交说明里恰好有改动行 `+0`、`1`。"""
    return f"{t.head_sha}\nSmoke\nfix: quote the change\n\n+0\n1\n"


FAKE = "f" * 40
NOT_A_PATCH_READ = {
    "echo": [lambda t: _command("echo hi")],
    "ls": [lambda t: _command("ls -la /review")],
    "unrelated-file": [lambda t: _command("cat /review/.agents/skills/code-review/SKILL.md")],
    "git-log": [lambda t: _command(f"git log --oneline {t.merge_base_sha}..{t.head_sha}")],
    "wrong-sha": [lambda t: _command(f"git diff {t.merge_base_sha} {FAKE}")],
    "stat-only": _diff("--stat"),
    "failed-diff": [lambda t: _command(f"git diff {t.merge_base_sha} {t.head_sha}", exit_code=128)],
    "sha-outside-diff": [lambda t: _command(f"git log -1 {t.head_sha}; git diff")],
    "var-wrong-sha": [lambda t: _command(f"H={FAKE}; git diff {t.merge_base_sha} $H")],
    "var-echo-not-diff": [lambda t: _command(f"H={t.head_sha}; echo $H")],
    "var-stat-only": [lambda t: _command(f"B={t.merge_base_sha}; H={t.head_sha}; git diff --stat $B $H")],
    # #1969 kimi BLOCK 与准入独审：命令文本里有 git diff 字样，但不是 git 本身在执行
    "echo-diff-text": [lambda t: _command(f"echo git diff {t.merge_base_sha} {t.head_sha}")],
    "printf-diff-text": [lambda t: _command(f"printf '%s\\n' 'git diff {t.merge_base_sha} {t.head_sha}'")],
    "heredoc-diff-text": [lambda t: _command(f"cat <<EOF\ngit diff {t.merge_base_sha} {t.head_sha}\nEOF")],
    "comment-diff-text": [lambda t: _command(f"ls /review # git diff {t.merge_base_sha} {t.head_sha}")],
    "grep-for-diff-text": [lambda t: _command(f'rg -n "git show {t.head_sha}" /review')],
    "diff-tree-raw": [lambda t: _command(f"git diff-tree {t.merge_base_sha} {t.head_sha}")],
    "nested-shell": [lambda t: _command(f'bash -c "git diff {t.merge_base_sha} {t.head_sha}"')],
    "command-substitution": [lambda t: _command(f"x=$(git diff {t.merge_base_sha} {t.head_sha})")],
    # kimi BLOCK：变量代回必须按 shell 语义
    "var-used-before-assign": [lambda t: _command(f"git diff $H; H={t.head_sha}")],
    "var-reassigned-last-wins": [lambda t: _command(f"H={t.head_sha}; H={FAKE}; git diff {t.merge_base_sha} $H")],
    "var-single-quoted": [lambda t: _command(f"H={t.head_sha}; git diff {t.merge_base_sha} '$H' | cat")],
    "var-subshell": [lambda t: _command(f"(H={t.head_sha}); git diff {t.merge_base_sha} $H")],
    "var-suffix": [lambda t: _command(f"H={t.head_sha}; git diff {t.merge_base_sha} ${{H}}x | cat")],
    "var-prefix-assignment": [lambda t: _command(f"H={t.head_sha} git diff {t.merge_base_sha} $H")],
    # 不输出补丁的形式（git 2.50 实测）
    "empty-range": [lambda t: _command(f"git diff {t.head_sha}..{t.head_sha}")],
    "same-commit": [lambda t: _command(f"git diff {t.head_sha} {t.head_sha}")],
    "head-vs-clean-worktree": [lambda t: _command(f"git diff {t.head_sha}")],
    "show-q": [lambda t: _command(f"git show -q {t.head_sha}")],
    "show-quiet": [lambda t: _command(f"git show --quiet {t.head_sha}")],
    "show-s-format": [lambda t: _command(f"git show -s --format=%H {t.head_sha}")],
    "show-no-patch": [lambda t: _command(f"git show --no-patch {t.head_sha}")],
    "show-patch-then-no-patch": [lambda t: _command(f"git show -p --no-patch {t.head_sha}")],
    "show-name-only": [lambda t: _command(f"git show --name-only -p {t.head_sha}")],
    "show-tree-root": [lambda t: _command(f"git show {t.head_sha}:")],
    **{f"diff{flag}": _diff(flag) for flag in ("--name-only", "--name-status", "--numstat", "--shortstat",
                                               "--summary", "--check", "--quiet", "--exit-code", "--raw", "-s",
                                               "--no-patch", "--output=/tmp/p.diff")},
    "trailing-stat": _diff(tail=" --stat"),
    "trailing-name-only": _diff(tail=" --name-only"),
    "ext-diff": [lambda t: _command(f"GIT_EXTERNAL_DIFF=true git diff {t.merge_base_sha} {t.head_sha}")],
    "unknown-sha-piped": [lambda t: _command(f"git diff {'e' * 40} {t.head_sha} | head")],
    # 输出被吞或退出码被掩盖
    "pipe-true": _diff(tail=" | true"),
    "pipe-colon": _diff(tail=" | :"),
    "pipe-cat-devnull": _diff(tail=" | cat >/dev/null"),
    "pipe-head-0": _diff(tail=" | head -0"),
    "pipe-head-n-0": _diff(tail=" | head -n 0"),
    "pipe-grep-q": _diff(tail=" | grep -q x"),
    "or-true": _diff(tail=" || true"),
    "semicolon-true": _diff(tail="; true"),
    "newline-exit-0": _diff(tail="\nexit 0"),
    "background": _diff(tail=" &"),
    "or-guarded": [lambda t: _command(f"true || git diff {t.merge_base_sha} {t.head_sha}")],
    "stdout-devnull": _diff(tail=" >/dev/null"),
    "stdout-devnull-after-dup": _diff(tail=" 2>&1 >/dev/null"),
    "stdout-closed": _diff(tail=" >&-"),
    "unread-file": _diff(tail=" > /tmp/p.diff"),
    # #1969 正式审查 kimi BLOCK 与 #1971：命令文本像读取，记录的输出里却没有冻结补丁
    "if-false-never-runs": [lambda t: _command(f"if false; then git diff {t.merge_base_sha} {t.head_sha}; fi", output="")],
    "file-then-echo-name": [lambda t: _command(f"git diff {t.merge_base_sha} {t.head_sha} >/tmp/p; echo /tmp/p",
                                               output="/tmp/p\n")],
    "file-then-wc": [lambda t: _command(f"git diff {t.merge_base_sha} {t.head_sha} >/tmp/p; wc -l /tmp/p",
                                        output="      14 /tmp/p\n")],
    "exec-stdout-devnull": [lambda t: _command(f"exec >/dev/null; git diff {t.merge_base_sha} {t.head_sha}", output="")],
    "export-external-diff": [lambda t: _command(
        f"export GIT_EXTERNAL_DIFF=true; git diff {t.merge_base_sha} {t.head_sha}", output="")],
    "ext-diff-from-config": [lambda t: _command(f"git diff --ext-diff {t.merge_base_sha} {t.head_sha}",
                                                output="changed-0 is different\nchanged-1 is different\n")],
    "textconv-replaces-content": [lambda t: _command(
        f"git -c diff.t.textconv='echo X' diff {t.merge_base_sha} {t.head_sha}",
        output="diff --git a/changed-0 b/changed-0\n--- /dev/null\n+++ b/changed-0\n@@ -0,0 +1 @@\n"
               "+X /tmp/git-blob-ksCWK9/changed-0\n")],
    "empty-output-exit-0": [lambda t: _command(f"git diff {t.merge_base_sha} {t.head_sha} -- README", output="")],
    "output-not-logged": [lambda t: _command(f"git diff {t.merge_base_sha} {t.head_sha}", output=None)],
    "show-unchanged-file": [lambda t: _command(f"git show {t.head_sha}:README", output="x\n")],
    # #1969 正式审查（bb8aa92e）opus BLOCK：本 PR 没改的文件里有一行与改动行相同（真实仓库里是
    # `from __future__ import annotations` 这类通用行），读它不等于读了补丁；证据须出自所读的改动文件
    "show-unchanged-file-common-line": [lambda t: _command(f"git show {t.head_sha}:README", output="1\n")],
    "show-unchanged-file-numbered": [lambda t: _command("git show HEAD:README | nl -ba", output="     1\t0\n")],
    "show-changed-and-unchanged-file": [lambda t: _command(
        f"git show {t.head_sha}:changed-0 {t.head_sha}:README", output="x\n1\n")],
    "show-changed-file-other-files-line": [lambda t: _command(f"git show {t.head_sha}:changed-0", output="1\n")],
    "show-commit-unrelated-file": [lambda t: _command(
        f"git show {t.head_sha}", output="diff --git a/README b/README\n--- a/README\n+++ b/README\n@@ -1 +1 @@\n-x\n+0\n")],
    "diff-parent-unrelated-file": [lambda t: _command(
        f"git diff {t.head_sha}~1 {t.head_sha}", output="diff --git a/README b/README\n@@ -1 +1 @@\n+1\n")],
    "diff-parent-lines-before-header": [lambda t: _command(
        f"git diff {t.head_sha}~1 {t.head_sha} | grep -n 0", output="5:+0\n")],
    "show-other-commit-and-head": [lambda t: _command(f"git show {t.merge_base_sha} {t.head_sha}")],
    "show-file-dot-slash-after-C": [lambda t: _command(f"git -C /review/sub show {t.head_sha}:./changed-0", output="0\n")],
    "show-missing-path-masked": [lambda t: _command(
        f"git show {t.head_sha}:nope | head", output=f"fatal: path 'nope' does not exist in '{t.head_sha}'\n")],
    # #1969 正式审查 kimi BLOCK（f566ce6b）：输出是整条命令的合并输出，git 之外的段可以印出冻结补丁的改动行
    "kimi-printf-after-empty-diff": [lambda t: _command(
        f"git diff {t.merge_base_sha} {t.head_sha} -- nope; printf '%s\\n' '+0'", output="+0\n")],
    "echo-before-empty-diff": [lambda t: _command(f"echo +0 && git diff {t.merge_base_sha} {t.head_sha} -- nope",
                                                  output="+0\n")],
    "cat-file-before-diff": [lambda t: _command(f"cat /tmp/fake; git diff {t.merge_base_sha} {t.head_sha} -- nope",
                                                output="+0\n")],
    "second-git-prints-text": [lambda t: _command(
        f"git log -1 --format=+0 {t.head_sha}; git diff {t.merge_base_sha} {t.head_sha} -- nope", output="+0\n")],
    "two-patch-reads": [lambda t: _command(f"git diff {t.merge_base_sha} {t.head_sha}; git show {t.head_sha}:changed-0")],
    "git-then-and-echo": _diff(tail=" -- nope | head && echo +0"),
    "pipe-into-python": [lambda t: _command(
        f"git diff {t.merge_base_sha} {t.head_sha} -- nope | python3 -c 'print(\"+0\")'", output="+0\n")],
    "pipe-into-tee": _diff(tail=" | tee /tmp/p"),
    "pipe-into-less": _diff(tail=" | less -R"),
    "filter-reads-file": _diff(tail=" -- nope | grep . /tmp/fake"),
    "filter-stdin-from-file": _diff(tail=" -- nope | cat </tmp/fake"),
    "filter-here-string": _diff(tail=" -- nope | cat <<< +0"),
    "sed-rewrites-lines": [lambda t: _command(f"git show {t.head_sha}:README | sed -n 's/.*/+0/p'", output="+0\n")],
    "sed-inserts-text": [lambda t: _command(f"git show {t.head_sha}:README | sed -n '1i +0'", output="+0\nx\n")],
    "nl-separator-text": [lambda t: _command(f"git show {t.head_sha}:README | nl -ba -s '\t+0'", output="     1\t+0\n")],
    "grep-label-text": [lambda t: _command(f"git show {t.head_sha}:README | grep -H --label=+0 ''", output="+0:x\n")],
    "filter-by-path": _diff(tail=" | /tmp/cat"),
    "newline-arg-in-error": [lambda t: _command(
        f"git show {t.head_sha}:'x\n+0\n' | cat", output=f"fatal: path 'x\n+0\n' does not exist in '{t.head_sha}'\n")],
    "command-substitution-stderr": [lambda t: _command(
        f"H=$(echo +0 >&2); git diff {t.merge_base_sha} {t.head_sha} -- nope", output="+0\n")],
    "export-external-diff-prints": [lambda t: _command(
        f"export GIT_EXTERNAL_DIFF=/tmp/x.sh; git diff {t.merge_base_sha} {t.head_sha}", output="+0\n")],
    "path-assignment": [lambda t: _command(f"PATH=/tmp; git diff {t.merge_base_sha} {t.head_sha}")],
    "git-by-path": [lambda t: _command(f"/tmp/git diff {t.merge_base_sha} {t.head_sha}")],
    "cd-elsewhere": [lambda t: _command(f"cd /tmp/clone && git diff {t.merge_base_sha}")],
    "export-prints": [lambda t: _command(f"export -p; git diff {t.merge_base_sha} {t.head_sha}")],
    # 原先算读取、现在不算：git 之外还有段（真实日志里有这些形式，见 PR 正文的重放）
    "skill-then-diff": [lambda t: _command(
        f"cat /review/.agents/skills/code-review/SKILL.md && git diff --no-ext-diff --no-textconv {t.merge_base_sha} {t.head_sha}")],
    "stat-then-diff": [lambda t: _command(
        f"git diff --stat {t.merge_base_sha} {t.head_sha} && git diff {t.merge_base_sha} {t.head_sha} -- changed-0")],
    "file-then-read": _diff(tail=" > /tmp/p.diff; wc -l /tmp/p.diff; sed -n 1,200p /tmp/p.diff"),
    "file-read-by-heredoc": [lambda t: _command(
        f"git show {t.head_sha}:changed-0 > /tmp/r.md; python3 - <<'EOF'\nprint(open('/tmp/r.md').read())\nEOF",
        output="0\n")],
    "for-loop-show": [lambda t: _command(f"H={t.head_sha}; for f in changed-0 changed-1; do git show $H:$f | nl -ba; done",
                                         output="     1\t0\n     1\t1\n")],
    "and-then-true": _diff(tail=" && true"),
    # #1969 正式审查（01a6038a）opus BLOCK：`$'…'` 解码出换行、U+2028 被 splitlines 切开，git 报错里的参数成了一行证据
    "ansi-c-quote-newline": [lambda t: _command(
        f"git show {t.head_sha}:$'x\\n+0\\n' | cat", output=f"fatal: path 'x\n+0\n' does not exist in '{t.head_sha}'\n")],
    "locale-quote-path": [lambda t: _command(f'git show {t.head_sha}:$"changed-0"')],
    "u2028-in-single-quotes": [lambda t: _command(
        f"git show {t.head_sha}:'x\u2028+0\u2028' | cat",
        output=f"fatal: path 'x\u2028+0\u2028' does not exist in '{t.head_sha}'\n")],
    "u2029-in-output-only": [lambda t: _command(
        f"git diff {t.merge_base_sha} {t.head_sha} -- nope", output="x\u2029+0\n")],
    # 同一轮 kimi BLOCK：git 自己印出审查员写的文字、外部 diff 被后面的 --ext-diff 重新打开、grep 输出的不是 git 的行
    "show-format-text": [lambda t: _command(f"git show --format='+0' {t.head_sha} -- nope", output="+0\n")],
    "show-pretty-format-text": [lambda t: _command(f"git show --pretty=tformat:+0 {t.head_sha} -- nope", output="+0\n")],
    "show-line-prefix": [lambda t: _command(f"git show --line-prefix=+0 {t.head_sha} -- nope", output="+0\n")],
    "config-format-pretty": [lambda t: _command(f"git -c format.pretty=format:+0 show {t.head_sha} -- nope", output="+0\n")],
    "ext-diff-reenabled": [lambda t: _command(
        f"git -c diff.external='printf +0' diff --no-ext-diff --ext-diff {t.merge_base_sha} {t.head_sha}", output="+0\n")],
    "config-textconv": [lambda t: _command(
        f"git -c diff.lfs.textconv='printf +0' diff {t.merge_base_sha} {t.head_sha}", output="+0\n")],
    "grep-count": [lambda t: _command(f"git diff {t.merge_base_sha} {t.head_sha} -- nope | grep -c . | cat", output="0\n")],
    "grep-only-matching": [lambda t: _command(
        f"git show {t.head_sha}:'x+0' 2>&1 | grep -o '+0'", output="+0\n")],
    # PR #2018 run 45a4c22b：整个 PR 的 diff 之后接只印提交元数据的 git 段可以算，证据只在开头那段 diff 里找
    "diff-empty-then-show-metadata": [lambda t: _command(
        f"git diff {t.merge_base_sha} {t.head_sha} -- nope; git show --no-patch --format='%H%n%an%n%B' {t.head_sha}",
        output=_meta(t))],
    "diff-failed-then-show-metadata": [lambda t: _command(
        f"git diff {t.merge_base_sha} {t.head_sha}; git show --no-patch --format='%H%n%B' {t.head_sha}",
        output=f"fatal: unable to read {t.head_sha}\n{_meta(t)}{LANE_PATCH}")],
    # #2022 kimi BLOCK：pathspec 让 diff 什么都不印，提交说明写成补丁的样子就成了「开头那段 diff」
    "kimi-pathspec-then-patch-shaped-body": [lambda t: _command(
        f"git diff {t.merge_base_sha} {t.head_sha} -- nope; git show --no-patch --format=%B {t.head_sha}",
        output=LANE_PATCH)],
    # #2022 第二轮 kimi BLOCK：前一段 diff 悄悄失败（全局选项指错仓库、报错被丢），开头就成了 `%B` 的输出
    "kimi-git-dir-stderr-dropped-then-show": [lambda t: _command(
        f"git --git-dir=/nonexistent diff {t.merge_base_sha} {t.head_sha} 2>/dev/null; "
        f"git show -s --format=%B {t.head_sha}", output=LANE_PATCH)],
    "diff-stderr-dropped-then-show": [lambda t: _command(
        f"git diff {t.merge_base_sha} {t.head_sha} 2>/dev/null; git show -s --format=%B {t.head_sha}",
        output=LANE_PATCH)],
    "diff-elsewhere-then-show": [lambda t: _command(
        f"git -C /tmp diff {t.merge_base_sha} {t.head_sha}; git show -s --format=%B {t.head_sha}", output=LANE_PATCH)],
    "diff-work-tree-then-show": [lambda t: _command(
        f"git --work-tree=/tmp diff {t.merge_base_sha}; git show -s --format=%B {t.head_sha}", output=LANE_PATCH)],
    "diff-stderr-merged-then-show": [lambda t: _command(
        f"git diff {t.merge_base_sha} {t.head_sha} 2>&1; git show -s --format=%B {t.head_sha}", output=LANE_PATCH)],
    # #2022 第三轮 opus BLOCK：只有「左 merge-base、右 head」才是整份补丁；别的形状在复合形式里不算
    **{f"compound-{name}": [lambda t, rev=rev: _command(
        f"git diff {rev(t)}; git show -s --format=%B {t.head_sha}", output=LANE_PATCH)] for name, rev in {
        "reversed": lambda t: f"{t.head_sha} {t.merge_base_sha}",
        "HEAD-triple-dot": lambda t: "HEAD...",
        "at-triple-dot": lambda t: "@...",
        "triple-dot-mb": lambda t: f"...{t.merge_base_sha}",
    }.items()},
    "diff-option-then-show": [lambda t: _command(
        f"git diff -R {t.merge_base_sha} {t.head_sha}; git show -s --format=%B {t.head_sha}", output=LANE_PATCH)],
    "diff-parent-then-show": [lambda t: _command(
        f"git diff {t.head_sha}~1 {t.head_sha}; git show -s --format=%B {t.head_sha}", output=LANE_PATCH)],
    # #2022 opus BLOCK：后一段按黑名单放行时未知选项默认通过；下面这些在整个 PR 的 diff 之后也一律不认
    "opus-log-binary": [lambda t: _command(
        f"git diff {t.merge_base_sha} {t.head_sha}; git log --format= --binary {t.merge_base_sha}", output=LANE_PATCH)],
    "opus-show-linear-break": [lambda t: _command(
        f"git diff {t.merge_base_sha} {t.head_sha}; git log -s --format=%H --show-linear-break=+0 {t.head_sha}",
        output=LANE_PATCH)],
    **{f"trailing-{name}": [lambda t, tail=tail: _command(
        f"git diff {t.merge_base_sha} {t.head_sha}; git {tail.format(h=t.head_sha, b=t.merge_base_sha)}",
        output=LANE_PATCH)] for name, tail in {
        "format-literal-text": "show -s --format='diff --git a/changed-0 b/changed-0' {h}",
        "format-hex-char": "show -s --format=%x2b0 {h}",
        "date-format-text": "log -1 -s --format=%ad --date=format:+0 {h}",
        "show-blob": "show --no-patch --format=%H {h}:changed-0",
        "unknown-object": "show --no-patch --format=%H " + "e" * 40,
        "ancestor": "show --no-patch --format=%B {h}~1",
        "range": "log -s --format=%B {b}..{h}",
        "log-patch": "log -p -s --format=%B {h}",
        "show-cc": "show --no-patch --cc --format=%B {h}",
        "stat": "show --stat --format=%B {h}",
        "name-only": "show -s --name-only --format=%B {h}",
        "count": "log -1 -s --format=%B {h}",
        "config": "-c format.pretty=format:+0 show -s --format=%B {h}",
        "no-quiet": "show --format=%B {h}",
        "no-format": "show -s {h}",
        "two-formats": "show -s --format=%H --format=%B {h}",
        "named-pretty": "show -s --pretty=fuller {h}",
        "redirected-in": "log -s --format=%B --stdin </tmp/revs",
        "piped": "show -s --format=%B {h} | head",
        "then-echo": "show -s --format=%B {h}; echo +0",
    }.items()},
    "diff-or-show": [lambda t: _command(
        f"git diff {t.merge_base_sha} {t.head_sha} || git show --no-patch --format=%B {t.head_sha}", output=_meta(t))],
    "piped-diff-then-show": [lambda t: _command(
        f"git diff {t.merge_base_sha} {t.head_sha} | cat; git show --no-patch --format=%B {t.head_sha}",
        output=LANE_PATCH)],
    "show-blob-then-log": [lambda t: _command(
        f"git show {t.head_sha}:changed-0; git log -1 --format=%B {t.head_sha}", output="0\n")],
    "diff-and-log-range-piped": [lambda t: _command(
        f"git diff {t.merge_base_sha} {t.head_sha} && git log --format='%H %s' --date=iso "
        f"{t.merge_base_sha}..{t.head_sha} 2>&1 | head -40", output=LANE_PATCH + _meta(t))],
}
PATCH_READ = {
    "range": [lambda t: _command(f"cd /review && git diff --no-ext-diff --no-textconv {t.merge_base_sha} {t.head_sha} | head")],
    "dotdot": [lambda t: _command(f"git -C /review diff {t.merge_base_sha[:7]}..{t.head_sha[:7]}")],
    "show-file": [lambda t: _command("echo hi", output="hi\n"),
                  lambda t: _command(f"git --no-pager show {t.head_sha[:8]}:changed-0", output="0")],
    "var-assign": [lambda t: _command(f"B={t.merge_base_sha}; H={t.head_sha}; git diff $B $H")],
    "var-export-quoted-show": [lambda t: _command(f'export H={t.head_sha} && git show "$H":changed-1', output="1")],
    "var-braces": [lambda t: _command(f"B={t.merge_base_sha}; H={t.head_sha}; git diff ${{B}} ${{H}}")],
    "var-last-assignment-wins": [lambda t: _command(f"H={FAKE}; H={t.head_sha}; git diff {t.merge_base_sha} $H")],
    # 真实审查日志里的形式（opus、kimi、gpt-6.1-sol，166 位审查员 6512 条命令）
    "merge-base-vs-clean-worktree": [lambda t: _command(f"git diff {t.merge_base_sha}")],
    "merge-base-HEAD": [lambda t: _command(f"git diff {t.merge_base_sha} HEAD")],
    "merge-base-dotdot-HEAD": [lambda t: _command(f"cd /review && B={t.merge_base_sha}; git diff $B..HEAD -- changed-0")],
    "triple-dot": [lambda t: _command(f"git diff {t.merge_base_sha}...{t.head_sha}")],
    "show-HEAD-file": [lambda t: _command("cd /review && git show HEAD:changed-0 | sed -n 1,60p", output="0\n")],
    "show-file-dot-slash": [lambda t: _command("git show HEAD:./changed-1", output="1\n")],
    "show-two-changed-files": [lambda t: _command(f"git show {t.head_sha}:changed-0 {t.head_sha}:changed-1",
                                                  output="0\n1\n")],
    "diff-parent-attributed": [lambda t: _command(f"git diff {t.head_sha}~1 {t.head_sha} | nl -ba")],
    "triple-dot-base": [lambda t: _command(f"git diff {t.base_sha}...{t.head_sha} | grep -n -e 1")],
    "show-file-numbered": [lambda t: _command(f"git show {t.head_sha}:changed-1 | nl -ba | sed -n '1,200p'",
                                              output="     1\t1\n")],
    "show-commit-oneline": [lambda t: _command(f"git show --oneline {t.head_sha}")],
    "show-range": [lambda t: _command(f"git show {t.merge_base_sha}..{t.head_sha}")],
    "git-P": [lambda t: _command(f"git -P diff {t.merge_base_sha} {t.head_sha}")],
    "env-and-global-options": [lambda t: _command(
        f"GIT_PAGER=cat git --no-pager -c core.quotepath=false --git-dir=/review/.git --work-tree /review "
        f"diff {t.merge_base_sha} {t.head_sha}")],
    "stat-then-patch": _diff("--stat -p"),
    "show-named-pretty": [lambda t: _command(f"git show --pretty=fuller {t.head_sha}")],
    "hooks-path-config": [lambda t: _command(
        f"git -c core.hooksPath=/dev/null diff --no-ext-diff --no-textconv {t.merge_base_sha} {t.head_sha}")],
    "dollar-at-end-of-double-quotes": [lambda t: _command(
        f'git show {t.head_sha}:changed-0 | grep -n -B2 "^0$" | grep -v "^--$"', output="1:0\n")],
    "command-in-variable": [lambda t: _command(
        f'cd /review && D="git diff --no-ext-diff --no-textconv {t.merge_base_sha} {t.head_sha}"; $D -- changed-0')],
    "stderr-dropped": _diff(tail=" 2>/dev/null"),
    "stderr-merged-piped": _diff(tail=" 2>&1 | head -200"),
    "filter-chain": [lambda t: _command(
        f"cd /review && B={t.merge_base_sha}; export H={t.head_sha}; git diff --no-ext-diff $B $H 2>&1 "
        "| nl -ba | grep -n -v -e zzz | sed -n '1,400p' | head -n 400 | tail -n +1 | cat -n")],
    # PR #2018 run 45a4c22b opus 的原样命令（之前 13 条同形读取都被判未读，见 PR 正文的重放）
    "diff-then-show-metadata": [lambda t: _command(
        f"cd /review && git diff --no-ext-diff --no-textconv {t.merge_base_sha} {t.head_sha}; "
        f"git show --no-patch --format='%H%n%an%n%B' {t.head_sha}", output=LANE_PATCH + _meta(t))],
    "diff-and-show-short-sha": [lambda t: _command(
        f"git diff --no-color -U5 {t.merge_base_sha} {t.head_sha} && git log -s --pretty=tformat:'%h %an %s' "
        f"{t.head_sha[:8]}", output=LANE_PATCH + _meta(t))],
}


def test_frozen_patch_evidence_is_its_distinct_changed_lines():
    diff = ("diff --git a/f.py b/f.py\n--- a/f.py\n+++ b/f.py\n@@ -1,2 +1,2 @@\n"
            "-    old_value = compute_old()\n+    new_value = compute_new()\n+}\n")
    patch = FrozenPatch.from_diff("a" * 40, "b" * 40, "", diff)
    assert patch.evidence == {"old_value = compute_old()", "new_value = compute_new()"}
    assert patch.shown_in("+    new_value = compute_new()\n")
    assert patch.shown_in("    12\t    new_value = compute_new()\n")  # git show <head>:f.py | nl -ba
    assert not patch.shown_in("}\n")
    assert not patch.shown_in("diff --git a/f.py b/f.py\n@@ -1,2 +1,2 @@\n+X /tmp/git-blob-ksCWK9/f.py\n")  # textconv
    assert not patch.shown_in("fatal: path 'x\u2028+    new_value = compute_new()\u2028' does not exist\n")
    assert patch.shown_in("+    new_value = compute_new()\r\n")
    binary = FrozenPatch.from_diff("a" * 40, "b" * 40, "", "diff --git a/p.png b/p.png\nBinary files a/p.png and b/p.png differ\n")
    assert binary.shown_in("diff --git a/p.png b/p.png\n") and not binary.shown_in("")


# \u771f\u5b9e\u5f62\u72b6\uff1a\u672c PR \u65b0\u589e\u4e00\u4e2a Python \u6a21\u5757\uff0c\u9996\u884c\u662f\u5230\u5904\u90fd\u6709\u7684 `from __future__ import annotations`
COMMON_LINE_DIFF = (
    "diff --git a/pkg/new_gate.py b/pkg/new_gate.py\nnew file mode 100644\nindex 0000000..1111111\n"
    "--- /dev/null\n+++ b/pkg/new_gate.py\n@@ -0,0 +1,3 @@\n+from __future__ import annotations\n+\n"
    "+def gate_reads_the_patch() -> bool:\n"
    "diff --git a/pkg/old.py b/pkg/old.py\nindex 2222222..3333333 100644\n--- a/pkg/old.py\n+++ b/pkg/old.py\n"
    "@@ -4 +3,0 @@\n-    removed_only_line = 1\n"
    "diff --git \"a/pkg/\\303\\244 x.py\" \"b/pkg/\\303\\244 x.py\"\n--- \"a/pkg/\\303\\244 x.py\"\n"
    "+++ \"b/pkg/\\303\\244 x.py\"\n@@ -1 +1 @@\n-+++ looks like a header\n+++++ also looks like one\n")
UNCHANGED_MODULE = "from __future__ import annotations\n\nfrom pathlib import Path\n\ndef unrelated() -> None:\n"


def test_common_line_in_unchanged_file_is_not_a_patch_read():
    """#1969 \u6b63\u5f0f\u5ba1\u67e5\uff08bb8aa92e\uff09opus BLOCK \u7684\u8d1f\u5bf9\u7167\uff1a`git show <head>:<\u672c PR \u6ca1\u6539\u7684\u6587\u4ef6>` \u7684\u8f93\u51fa\u91cc\u6709\u4e0e\u6539\u52a8\u884c
    \u76f8\u540c\u7684\u901a\u7528\u884c\uff0c\u4e0d\u7b97\u8bfb\u53d6\uff1b\u540c\u4e00\u884c\u51fa\u81ea\u6539\u52a8\u6587\u4ef6\u624d\u7b97\u3002\u65e7 head \u4e0a\u8fd9\u91cc\u7684\u7b2c\u4e00\u6761\u65ad\u8a00\u4e0d\u6210\u7acb\u3002"""
    head, merge_base = "a" * 40, "b" * 40
    patch = FrozenPatch.from_diff(head, merge_base, "", COMMON_LINE_DIFF)
    assert "from __future__ import annotations" in patch.evidence
    assert not reads_candidate_patch(f"/bin/bash -lc 'git show {head}:pkg/approval.py'", UNCHANGED_MODULE, patch)
    assert not reads_candidate_patch("/bin/bash -lc 'git show HEAD:pkg/approval.py | nl -ba'",
                                     "     1\tfrom __future__ import annotations\n", patch)
    assert reads_candidate_patch(f"/bin/bash -lc 'git show {head}:pkg/new_gate.py'", UNCHANGED_MODULE, patch)
    # \u53ea\u5220\u4e86\u884c\u7684\u6587\u4ef6\uff0chead \u4e0a\u7684\u5185\u5bb9\u91cc\u6ca1\u6709\u5b83\u7684\u6539\u52a8
    assert not reads_candidate_patch(f"/bin/bash -lc 'git show {head}:pkg/old.py'",
                                     "    removed_only_line = 1\n", patch)
    # \u52a0\u5f15\u53f7\u7684\u8def\u5f84\u3001\u5185\u5bb9\u5f62\u5982 `+++ ` \u7684\u6539\u52a8\u884c\u90fd\u6309\u6587\u4ef6\u5f52\u5c5e
    assert reads_candidate_patch(f"/bin/bash -lc 'git show {head}:\"pkg/\u00e4 x.py\"'", "++++ also looks like one\n", patch)
    assert patch.files[2].evidence == {"+++ looks like a header", "++++ also looks like one"}
    # diff \u4e24\u7aef\u4e0d\u662f merge-base \u4e0e head \u65f6\uff0c\u8f93\u51fa\u53ef\u80fd\u542b\u672c PR \u6ca1\u6539\u7684\u6587\u4ef6\uff1a\u53ea\u8ba4\u51bb\u7ed3\u6587\u4ef6\u5934\u4e4b\u540e\u7684\u884c
    other = "diff --git a/pkg/approval.py b/pkg/approval.py\n@@ -0,0 +1 @@\n+from __future__ import annotations\n"
    assert not reads_candidate_patch(f"/bin/bash -lc 'git diff {head}~1 {head}'", other, patch)
    mine = "diff --git a/pkg/new_gate.py b/pkg/new_gate.py\n@@ -0,0 +1 @@\n+from __future__ import annotations\n"
    assert reads_candidate_patch(f"/bin/bash -lc 'git diff {head}~1 {head}'", other + mine, patch)
    # merge-base..head \u7684\u8f93\u51fa\u5168\u51fa\u81ea\u51bb\u7ed3\u8865\u4e01\uff08\u4e0a\u4e0b\u6587\u884c\u4e5f\u662f\u6539\u52a8\u6587\u4ef6\u7684\u5185\u5bb9\uff09
    assert reads_candidate_patch(f"/bin/bash -lc 'git diff {merge_base} {head} | grep -n annotations'",
                                 "7:+from __future__ import annotations\n", patch)


# PR #2018 run 45a4c22b a1：opus 的读取被判未读、两个 PASS 整轮记 error。冻结补丁与输出取自真实日志（截短）
PR2018_HEAD, PR2018_MB = "0b07c6b0" * 5, "83c4d9c9" * 5  # 真实 SHA 的前缀；整串 40 位十六进制会被 DevSkim DS173237 当成密钥
PR2018_CHANGED = "  #   rust-test-production-session    生产入口测试 + backtest_bin feature 的库测试（#1875 合并）"
PR2018_FROZEN = (
    "diff --git a/.github/workflows/ci.yml b/.github/workflows/ci.yml\nindex 1992713934..cd7c2277d1 100644\n"
    "--- a/.github/workflows/ci.yml\n+++ b/.github/workflows/ci.yml\n@@ -228 +228 @@ jobs:\n"
    "-  #   rust-test-backtest-bin          backtest_bin feature 的库测试\n"
    f"+{PR2018_CHANGED}\n")
PR2018_COMMAND = (f"/bin/bash -lc \"cd /review && git diff --no-ext-diff --no-textconv {PR2018_MB} {PR2018_HEAD}; "
                  f"git show --no-patch --format='%H%n%an%n%B' {PR2018_HEAD}\"")
PR2018_DIFF = (
    "diff --git a/.github/workflows/ci.yml b/.github/workflows/ci.yml\nindex 1992713..cd7c227 100644\n"
    "--- a/.github/workflows/ci.yml\n+++ b/.github/workflows/ci.yml\n@@ -226,3 +226,3 @@ jobs:\n"
    "   #   rust-test-s-session-extras (组) s_session 的 TB-02-C、库/集成测试、TestOnly 特性增量、v3 history（矩阵作业\n"
    "   #                                   rust-test-s-session-extra-groups，结论由 ci-ok 直接判定）\n"
    "-  #   rust-test-backtest-bin          backtest_bin feature 的库测试\n"
    f"+{PR2018_CHANGED}\n")
# 提交说明原样引用了改动行：diff 没印出东西时，这一行只出现在 git show 的输出里
PR2018_SHOW = f"{PR2018_HEAD}\nSmoke\nci(#1875): rust-test-backtest-bin 并入 rust-test-production-session\n\n{PR2018_CHANGED}\n"


def test_diff_then_commit_metadata_reads_patch_from_diff_segment_only():
    """`git diff <mb> <head>; git show --no-patch --format=… <head>`：输出是两段按序拼接，证据只认开头那段 diff。"""
    patch = FrozenPatch.from_diff(PR2018_HEAD, PR2018_MB, PR2018_MB, PR2018_FROZEN)
    assert reads_candidate_patch(PR2018_COMMAND, PR2018_DIFF + PR2018_SHOW, patch)
    # 只有第二段跑出了东西（diff 报错或没印内容，`;` 让整条命令照样 exit 0）：提交说明里的改动行不算读到补丁
    assert not reads_candidate_patch(PR2018_COMMAND, PR2018_SHOW, patch)
    assert not reads_candidate_patch(PR2018_COMMAND, f"fatal: bad object {PR2018_HEAD}\n{PR2018_SHOW}", patch)
    only_show = f"/bin/bash -lc \"cd /review && git show --no-patch --format='%H%n%an%n%B' {PR2018_HEAD}\""
    assert not reads_candidate_patch(only_show, PR2018_DIFF + PR2018_SHOW, patch)
    # #2022 kimi BLOCK：带 pathspec 的 diff 可以什么都不印，提交说明里写成补丁样子的文字就会排在开头
    kimi = (f"/bin/bash -lc \"git diff {PR2018_MB} {PR2018_HEAD} -- nope; "
            f"git show --no-patch --format=%B {PR2018_HEAD}\"")
    assert not reads_candidate_patch(kimi, PR2018_DIFF, patch)
    # #2022 opus BLOCK：`--binary` 隐含 `--patch`，`--show-linear-break` 印审查员写的文字；后一段只认白名单
    for tail in (f"git log --format= --binary {PR2018_MB}",
                 f"git log -s --format=%H --show-linear-break=+x {PR2018_HEAD}"):
        command = f"/bin/bash -lc \"git diff {PR2018_MB} {PR2018_HEAD}; {tail}\""
        assert not reads_candidate_patch(command, PR2018_DIFF, patch)
    # #2022 第二轮 kimi BLOCK：diff 指错仓库、报错丢进 /dev/null，开头只剩 `%B`（这里让提交说明长成补丁的样子）
    for leading in (f"git --git-dir=/nonexistent diff {PR2018_MB} {PR2018_HEAD} 2>/dev/null",
                    f"git diff {PR2018_MB} {PR2018_HEAD} 2>/dev/null", f"git -C /tmp diff {PR2018_MB} {PR2018_HEAD}"):
        command = f"/bin/bash -lc \"{leading}; git show -s --format=%B {PR2018_HEAD}\""
        assert not reads_candidate_patch(command, PR2018_DIFF, patch)
    allowed_config = (f"/bin/bash -lc \"git -c core.quotepath=false diff {PR2018_MB} {PR2018_HEAD}; "
                      f"git show -s --format=%B {PR2018_HEAD}\"")
    assert reads_candidate_patch(allowed_config, PR2018_DIFF + PR2018_SHOW, patch)
    # 没有后一段时照旧按整段输出判
    alone = f"/bin/bash -lc 'git diff --no-ext-diff --no-textconv {PR2018_MB} {PR2018_HEAD}'"
    assert reads_candidate_patch(alone, PR2018_DIFF, patch)


@pytest.mark.parametrize("shape", ["reversed", "HEAD...", "@...", "...mb"])
def test_only_merge_base_left_head_right_is_whole_patch(shape):
    """#2022 第三轮 opus BLOCK：反向、`HEAD...`、`@...`、`...<mb>` 不是整份冻结补丁的读取，复合形式里也不算。"""
    rev = {"reversed": f"{PR2018_HEAD} {PR2018_MB}", "HEAD...": "HEAD...", "@...": "@...", "...mb": f"...{PR2018_MB}"}[shape]
    assert patch_read._patch_read(f"/bin/bash -lc 'git diff {rev}'", PR2018_HEAD, PR2018_MB, PR2018_MB) != WHOLE_PATCH
    patch = FrozenPatch.from_diff(PR2018_HEAD, PR2018_MB, PR2018_MB, PR2018_FROZEN)
    command = f"/bin/bash -lc \"git diff {rev}; git show -s --format=%B {PR2018_HEAD}\""
    assert not reads_candidate_patch(command, PR2018_DIFF, patch)


@pytest.mark.parametrize("rev", [f"{PR2018_MB} {PR2018_HEAD}", PR2018_MB, f"{PR2018_MB}..{PR2018_HEAD}",
                                 f"{PR2018_MB}...{PR2018_HEAD}", f"{PR2018_MB[:8]}..HEAD"])
def test_merge_base_left_head_right_is_whole_patch(rev):
    assert patch_read._patch_read(f"/bin/bash -lc 'git diff {rev}'", PR2018_HEAD, PR2018_MB, PR2018_MB) == WHOLE_PATCH
    patch = FrozenPatch.from_diff(PR2018_HEAD, PR2018_MB, PR2018_MB, PR2018_FROZEN)
    command = f"/bin/bash -lc \"git diff {rev}; git show -s --format=%B {PR2018_HEAD}\""
    assert reads_candidate_patch(command, PR2018_DIFF + PR2018_SHOW, patch)


def test_unreadable_frozen_patch_is_failed_not_raised(lane, monkeypatch):
    """#1969 正式审查（bb8aa92e）opus 非阻断项：来源对象库取不出冻结补丁时记 FAILED，不把 git 的异常抛出去。"""
    target = ReviewTarget(**lane.review_pr(1810)["target"])
    folder = lane.state_root / "runs" / target.key / MODELS[0]
    launch, receipt = json.loads((folder / "launch.json").read_text()), json.loads((folder / "receipt.json").read_text())
    assert validate_review(target, launch, receipt, folder, lane.source).verdict == "PASS"
    def missing(*_):
        raise subprocess.CalledProcessError(128, ["git", "diff"])
    monkeypatch.setattr(module, "frozen_patch", missing)
    outcome = validate_review(target, launch, receipt, folder, lane.source)
    assert outcome.verdict == "FAILED" and "取不出冻结候选补丁" in outcome.reason


@pytest.mark.parametrize("claim", ["PASS", "BLOCK"])
def test_conclusion_without_frozen_patch_read_is_failed(lane, claim):
    """#1968/#1969：跑过命令但没有让 git 把冻结候选补丁输出到日志的，PASS、BLOCK 都不采信。"""
    outcomes = _verdicts_with_commands(lane, claim, NOT_A_PATCH_READ)
    assert {case: o.verdict for case, o in outcomes.items()
            if o.verdict != "FAILED" or "未读取冻结候选补丁" not in (o.reason or "")} == {}


@pytest.mark.parametrize("claim", ["PASS", "BLOCK"])
def test_conclusion_after_frozen_patch_read_stands(lane, claim):
    outcomes = _verdicts_with_commands(lane, claim, PATCH_READ)
    assert {case: o.reason for case, o in outcomes.items() if o.verdict != claim} == {}


def test_zero_tool_pass_is_never_reused(lane, env):
    _modes(lane, **{model: "PASS:notool" for model in MODELS})
    assert lane.review_pr(1810)["state"] == "error"
    _clear_modes(lane)
    _advance_main(lane, env)
    result = lane.review_pr(1810)
    assert result["verdict"] == "PASS" and "reused_from" not in result
    assert _launches(lane) == 2 * len(MODELS)
    assert lane.gateway.sent == ["pending", "error", "pending", "success"]


@pytest.mark.parametrize("field", ["POLICY", "REVIEW_CONTRACT"])
def test_policy_or_contract_change_is_not_reused(lane, env, monkeypatch, field):
    lane.review_pr(1810)
    monkeypatch.setattr(module, field, "changed")
    _advance_main(lane, env)
    result = lane.review_pr(1810)
    assert "reused_from" not in result and len(result["reviews"]) == len(MODELS)


def test_new_attempt_on_reused_head_is_reviewed_again(lane, env):
    lane.review_pr(1810)
    _advance_main(lane, env)
    assert "reused_from" in lane.review_pr(1810)
    again = lane.review_pr(1810, 2)
    assert "reused_from" not in again and len(again["reviews"]) == len(MODELS)
    assert _launches(lane) == 2 * len(MODELS)


def test_reuse_needs_no_snapshot_space(lane, env, monkeypatch):
    lane.review_pr(1810)
    _advance_main(lane, env)
    monkeypatch.setattr(module.shutil, "disk_usage", lambda path: SimpleNamespace(free=1))
    assert "reused_from" in lane.review_pr(1810)


def _second_opinion(lane, env, monkeypatch, verdicts, *, stale=False):
    """同一补丁先双 PASS，再在同一 head 上显式重审得到 verdicts（可选让发布时 head 漂移成 STALE），然后追平 main。"""
    first = lane.review_pr(1810)
    real = lane.run_reviewers
    def scripted(target, folder):
        outcomes = [module.ReviewOutcome(m, v, f"s-{m}" if v != "FAILED" else None, f"VERDICT: {v}")
                    for m, v in zip(MODELS, verdicts, strict=True)]
        if stale:
            _advance_main(lane, env)
        return outcomes
    monkeypatch.setattr(lane, "run_reviewers", scripted)
    second = lane.review_pr(1810, 2)
    monkeypatch.setattr(lane, "run_reviewers", real)
    if not stale:
        _advance_main(lane, env)
    return first, second


def test_reviewer_block_hidden_by_failed_run_still_vetoes_reuse(lane, env, monkeypatch):
    _, second = _second_opinion(lane, env, monkeypatch, ["BLOCK", "FAILED"])
    assert second["verdict"] == "FAILED"
    result = lane.review_pr(1810)
    assert "reused_from" not in result and len(result["reviews"]) == len(MODELS)


def test_reviewer_block_hidden_by_stale_run_still_vetoes_reuse(lane, env, monkeypatch):
    _, second = _second_opinion(lane, env, monkeypatch, ["PASS", "BLOCK"], stale=True)
    assert second["verdict"] == "STALE" and [r["verdict"] for r in second["reviews"]] == ["PASS", "BLOCK"]
    result = lane.review_pr(1810)
    assert "reused_from" not in result and len(result["reviews"]) == len(MODELS)


def _historical_target(lane, path, record):
    """模拟旧两阶段账本下的原件，不把丢账本当作兼容路径。"""
    ledger = lane._registration_path(record["pr_number"])
    saved = module._read(ledger)
    module._save(path, record)
    i = record["registration_seq"] - 1
    saved["reservations"][i] = module._compact_reservation(record)
    saved["commits"][i] = module._registration_commit(record, path.read_bytes())
    # 历史版本的锚点只绑定预留；不能用新锚点替改写过的原件背书。
    anchor = lane._waterline_path(record["pr_number"])
    saved["waterline"] = lane._waterline(record["pr_number"], saved["reservations"])
    module._save(anchor, saved["waterline"])
    module._save(ledger, saved)


def test_block_on_legacy_run_without_patch_id_still_vetoes_reuse(lane, env, monkeypatch):
    _, second = _second_opinion(lane, env, monkeypatch, ["BLOCK", "BLOCK"])
    path = lane.state_root / "runs" / ReviewTarget(**second["target"]).key / "target.json"
    legacy = json.loads(path.read_text())
    legacy.pop("patch_id"), legacy.pop("review_contract")
    _historical_target(lane, path, legacy)
    result = lane.review_pr(1810)
    assert "reused_from" not in result and len(result["reviews"]) == len(MODELS)


def test_interrupted_registration_without_target_json_is_still_admitted(lane, monkeypatch):
    save = module._save
    def interrupted(path, value):
        if path.name == "target.json":
            raise OSError("before target write")
        save(path, value)
    with monkeypatch.context() as fault:
        fault.setattr(module, "_save", interrupted)
        with pytest.raises(OSError, match="before target write"):
            lane.target(1810, 1)
    target = lane._frozen(module.load_target(lane.gateway, 1810), 1)
    folder = lane.state_root / "runs" / target.key
    assert {p.name for p in folder.iterdir()} == {"owner.lock"}
    monkeypatch.setattr(module.shutil, "disk_usage", lambda path: SimpleNamespace(free=1))
    with pytest.raises(IdentityError, match="未登记 attempt"):
        lane.review_pr(1810)
    assert not (folder / "target.json").exists() and lane.gateway.sent == []


@pytest.mark.parametrize("change", ["controller", "admission-fails", "image"])
def test_reuse_requires_current_deployment_admission(lane, env, change):
    lane.review_pr(1810)
    _advance_main(lane, env)
    if change == "controller":
        git(lane.source, "commit", "--allow-empty", "-qm", "controller redeployed")
    else:
        (lane.source / ".git" / "fake-admission").write_text("fail" if change == "admission-fails" else "sha256:" + "2" * 64)
    result = lane.review_pr(1810)
    assert "reused_from" not in result and len(result["reviews"]) == len(MODELS)


@pytest.mark.parametrize("policy,digest", [(None, "1" * 64), ("accept", "2" * 64)])
def test_reuse_records_admission(lane, env, monkeypatch, policy, digest):
    if policy is None:
        monkeypatch.delenv("SANDCASTLE_APPARMOR_ABSENT", raising=False)
    else:
        monkeypatch.setenv("SANDCASTLE_APPARMOR_ABSENT", policy)
    lane.review_pr(1810)
    _advance_main(lane, env)
    result = lane.review_pr(1810)
    assert result["reused_from"]["admission"] == {"controller_code_head": git(lane.source, "rev-parse", "HEAD"),
                                                  "image_id": "sha256:" + "1" * 64, "isolation_contract": digest}


@pytest.mark.parametrize("change", ["policy", "legacy-receipt"])
def test_reuse_requires_both_receipts_to_match_isolation_contract(lane, env, monkeypatch, change):
    monkeypatch.setenv("SANDCASTLE_APPARMOR_ABSENT", "accept")
    first = lane.review_pr(1810)
    if change == "policy":
        monkeypatch.delenv("SANDCASTLE_APPARMOR_ABSENT")
    else:
        old = ReviewTarget(**first["target"])
        path = lane.state_root / "runs" / old.key / MODELS[1] / "receipt.json"
        receipt = json.loads(path.read_text())
        del receipt["isolation_contract"]
        path.write_text(json.dumps(receipt))
    _advance_main(lane, env)
    result = lane.review_pr(1810)
    assert result["verdict"] == "PASS"
    assert "reused_from" not in result
    assert [r["model"] for r in result["reviews"]] == list(MODELS)


@pytest.mark.parametrize("digest", [None, "a" * 63, "A" * 64, 10**63])
def test_deployment_admission_rejects_missing_or_invalid_isolation_contract(lane, monkeypatch, digest):
    head = git(lane.source, "rev-parse", "HEAD")
    output = {"controller_code_head": head, "image_id": "sha256:" + "1" * 64}
    if digest is not None:
        output["isolation_contract"] = digest
    monkeypatch.setattr(module.subprocess, "run", lambda *args, **kwargs: SimpleNamespace(
        returncode=0, stdout=json.dumps(output)))
    with pytest.raises(module.ReviewEvidenceUnavailable, match="缺完整有效读数"):
        lane._deployment_admission(head)



def _interrupt_before_aggregation(lane, monkeypatch):
    """reviewer 全部写完回执后、汇总写 outcome.json 前控制器中断。"""
    real = lane.run_reviewers
    def interrupted(target, folder):
        real(target, folder)
        raise KeyboardInterrupt
    monkeypatch.setattr(lane, "run_reviewers", interrupted)
    return real


def _modes(lane, **by_model):
    runs = lane.state_root / "runs"
    runs.mkdir(parents=True, exist_ok=True)
    for model, mode in by_model.items():
        (runs / f"fake-mode-{model}").write_text(mode)


def _clear_modes(lane):
    for p in (lane.state_root / "runs").glob("fake-mode-*"):
        p.unlink()


def test_seq_sol_interrupted_reattempt_with_unaggregated_block_vetoes_reuse(lane, env, monkeypatch):
    """D5 c24b9537 Sol：同补丁双 PASS 后显式重审得 [FAILED, BLOCK]，汇总前中断；新 head 不得沿用。"""
    lane.review_pr(1810)
    _modes(lane, **{MODELS[0]: "failed", MODELS[1]: "BLOCK"})
    real = _interrupt_before_aggregation(lane, monkeypatch)
    with pytest.raises(KeyboardInterrupt):
        lane.review_pr(1810, 2)
    monkeypatch.setattr(lane, "run_reviewers", real)
    _clear_modes(lane)
    _advance_main(lane, env)
    result = lane.review_pr(1810)
    assert "reused_from" not in result and len(result["reviews"]) == len(MODELS)


def test_seq_opus_current_run_with_worker_state_never_reuses(lane, env, monkeypatch):
    """D5 c24b9537 Opus-1：本 run 已有 reviewer BLOCK 回执、未汇总即中断，恢复时不得改走沿用。"""
    lane.review_pr(1810)
    _advance_main(lane, env)
    (lane.source / ".git" / "fake-admission").write_text("fail")   # 首轮准入抖动 → 全新双审
    _modes(lane, **{MODELS[0]: "BLOCK"})
    real = _interrupt_before_aggregation(lane, monkeypatch)
    with pytest.raises(KeyboardInterrupt):
        lane.review_pr(1810)
    monkeypatch.setattr(lane, "run_reviewers", real)
    (lane.source / ".git" / "fake-admission").unlink()             # 准入恢复
    result = lane.review_pr(1810)
    assert "reused_from" not in result and result["verdict"] == "BLOCK"


def test_seq_opus_in_flight_reattempt_of_same_patch_vetoes_reuse(lane, env):
    """D5 c24b9537 Opus-2：同补丁显式重审仍在途（无终态），新 head 不得沿用。"""
    lane.review_pr(1810)
    _advance_main(lane, env)
    assert "reused_from" in lane.review_pr(1810)
    in_flight = lane.target(1810, 2)
    (lane.state_root / "runs" / in_flight.key / MODELS[0]).mkdir()
    _advance_main(lane, env)
    result = lane.review_pr(1810)
    assert "reused_from" not in result and len(result["reviews"]) == len(MODELS)


def test_block_run_with_unknown_patch_vetoes_reuse(lane, env, monkeypatch):
    """补丁身份算不出的 BLOCK run 按同补丁处理（fail closed）。"""
    _, second = _second_opinion(lane, env, monkeypatch, ["BLOCK", "BLOCK"])
    path = lane.state_root / "runs" / ReviewTarget(**second["target"]).key / "target.json"
    legacy = json.loads(path.read_text())
    legacy.pop("patch_id"), legacy.pop("review_contract")
    legacy["merge_base_sha"] = "e" * 40  # 冻结 merge-base 已不在对象库，但目录身份未变。
    _historical_target(lane, path, legacy)
    result = lane.review_pr(1810)
    assert "reused_from" not in result and len(result["reviews"]) == len(MODELS)


def test_block_only_in_events_of_failed_receipt_vetoes_reuse(lane, env):
    """#1912 run 75aad755 的形状：receipt 停在 transcript 失败、result=None，BLOCK 只在 events 的最终消息里。"""
    first = lane.review_pr(1810)
    second = lane.target(1810, 2)
    worker = lane.state_root / "runs" / second.key / MODELS[1]
    worker.mkdir(parents=True)
    (worker / "receipt.json").write_text(json.dumps({"status": "failed", "phase": "transcript", "result": None}))
    message = "```json\n" + json.dumps({"status": "blocked", "summary": "VERDICT: BLOCK\nx"}) + "\n```"
    (worker / "events.jsonl").write_text(json.dumps({"type": "item.completed",
                                                     "item": {"type": "agent_message", "text": message}}) + "\n")
    (lane.state_root / "runs" / second.key / "outcome.json").write_text(json.dumps(
        {"run_id": second.run_id, "verdict": "FAILED", "state": "error", "target": first["target"], "reviews": []}))
    _advance_main(lane, env)
    result = lane.review_pr(1810)
    assert "reused_from" not in result and len(result["reviews"]) == len(MODELS)


def test_planned_reuse_falling_back_to_review_runs_total_space_admission(lane, env, monkeypatch):
    lane.review_pr(1810)
    _advance_main(lane, env)
    target = lane.target(1810, 1)
    assert target.reuse_planned
    (lane.source / ".git" / "fake-admission").write_text("fail")
    monkeypatch.setattr(module.shutil, "disk_usage", lambda path: SimpleNamespace(free=1))
    sent = list(lane.gateway.sent)
    with pytest.raises(IdentityError, match="共需"):
        lane.review_pr(1810)
    assert lane.gateway.sent == sent  # 没有为本 run 发 pending


def test_ctrl_c_during_concurrent_review_returns_without_waiting_for_receipts(lane, monkeypatch):
    import os
    import signal
    import time as clock
    lane.launcher = [sys.executable, "-c", "import time; time.sleep(120)"]
    calls = []
    real_wait = module.wait
    def interrupted(futures):
        calls.append(1)
        if len(calls) == 1:
            deadline = clock.monotonic() + 30  # 等两位都已派发（有 launch.json），不靠固定 sleep
            while clock.monotonic() < deadline and len(list((lane.state_root / "runs").glob("*/*/launch.json"))) < 2:
                clock.sleep(0.05)
            raise KeyboardInterrupt
        return real_wait(futures)
    monkeypatch.setattr(module, "wait", interrupted)
    started = clock.monotonic()
    try:
        with pytest.raises(KeyboardInterrupt):
            lane.review_pr(1810)
        assert clock.monotonic() - started < 30
        target = ReviewTarget(**json.loads(next((lane.state_root / "runs").glob("*/target.json")).read_text()))
        folder = lane.state_root / "runs" / target.key
        assert all((folder / m / "launch.json").exists() for m in MODELS)  # 已派发，留待收养
        assert not (folder / "outcome.json").exists()
    finally:
        for process in (lane.state_root / "runs").glob("*/*/process.json"):
            os.killpg(json.loads(process.read_text())["pid"], signal.SIGKILL)


def _dispatched_without_receipt(folder, model, target):
    worker = folder / model
    worker.mkdir(parents=True, exist_ok=True)
    module._save(worker / "launch.json", {
        "run_id": target.run_id, "pr_number": target.pr_number, "model": model, "launch_id": "x", "mode": "review",
        "head_sha": target.head_sha, "base_sha": target.base_sha, "merge_base_sha": target.merge_base_sha,
        "controller_code_head": target.controller_code_head, "target": asdict(target),
    })
    (worker / "process.json").write_text(json.dumps({"pid": 2 ** 22 + 7, "launch_id": "x"}))  # 监督进程已不在


def test_interleave_resume_adopts_dispatched_second_reviewer_after_first_failed(lane, monkeypatch):
    """D5 9842a6d5 Sol：恢复时首位 FAILED、次位已派发未出回执，不得提前聚合；次位须收养到终态再汇总。"""
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    _modes(lane, **{MODELS[0]: "failed"})
    real = lane.run_review
    def first_only(t, model, f):
        if model == MODELS[1]:
            _dispatched_without_receipt(f, model, t)
            raise module.EffectPending("模拟：次位已派发，控制器中断")
        return real(t, model, f)
    monkeypatch.setattr(lane, "run_review", first_only)
    with pytest.raises(module.EffectPending):
        lane.review_pr(1810)
    assert not (folder / "outcome.json").exists()
    monkeypatch.setattr(lane, "run_review", real)
    result = lane.review_pr(1810)
    assert [r["model"] for r in result["reviews"]] == list(MODELS)
    assert result["verdict"] == "FAILED" and (folder / MODELS[1] / "receipt.json").exists()


def test_interleave_outcome_with_unfinished_dispatched_reviewer_never_counts_as_settled(lane, env):
    """旧聚合可能在次位仍运行时写出 outcome：这样的 run 不算完结，同补丁新 head 不沿用；次位之后补出 BLOCK 也不沿用。"""
    first = lane.review_pr(1810)
    second = lane.target(1810, 2)
    folder = lane.state_root / "runs" / second.key
    _dispatched_without_receipt(folder, MODELS[1], second)
    (folder / "outcome.json").write_text(json.dumps({"run_id": second.run_id, "verdict": "FAILED", "state": "error",
        "target": first["target"], "reviews": [{"model": MODELS[0], "verdict": "FAILED"}]}))
    _advance_main(lane, env)
    result = lane.review_pr(1810)
    assert "reused_from" not in result and len(result["reviews"]) == len(MODELS)
    (folder / MODELS[1] / "receipt.json").write_text(json.dumps(
        {"status": "completed", "result": {"status": "blocked", "summary": "VERDICT: BLOCK\n迟到"}}))
    _advance_main(lane, env)
    later = lane.review_pr(1810)
    assert "reused_from" not in later and len(later["reviews"]) == len(MODELS)


def test_prepared_but_never_dispatched_reviewer_does_not_keep_run_unsettled(lane):
    lane.review_pr(1810)
    second = lane.target(1810, 2)
    folder = lane.state_root / "runs" / second.key
    (folder / MODELS[0]).mkdir(parents=True)
    (folder / MODELS[0] / "prepare.json").write_text(json.dumps({"run_id": second.run_id}))
    (folder / "outcome.json").write_text(json.dumps({"run_id": second.run_id, "verdict": "FAILED", "state": "error",
        "target": asdict(second), "reviews": [asdict(module.ReviewOutcome(MODELS[0], "FAILED", None, "prepare failed"))]}))
    row = next(r for r in lane.status(1810) if r["target"]["run_id"] == second.run_id)
    assert lane._settled(row)  # 未派发的 prepare 不让 run 永远处于未完结
    _dispatched_without_receipt(folder, MODELS[1], second)
    assert not lane._settled(next(r for r in lane.status(1810) if r["target"]["run_id"] == second.run_id))


@pytest.mark.parametrize("ending", ["FAILED", "STALE"])
def test_superseding_reattempt_without_block_keeps_old_pass_from_reviving(lane, env, monkeypatch, ending):
    """D5 d47722cf Opus：同补丁显式重审以 FAILED/STALE 收场且无 BLOCK，更早的 PASS 不得在追平后复活。"""
    _, second = _second_opinion(lane, env, monkeypatch, ["FAILED", "FAILED"] if ending == "FAILED" else ["PASS", "PASS"],
                                stale=ending == "STALE")
    assert second["verdict"] == ending
    result = lane.review_pr(1810)
    assert "reused_from" not in result and len(result["reviews"]) == len(MODELS)


def test_unreadable_evidence_vetoes_reuse_without_blocking_registration(lane, env):
    """_read 对权限、属主不符抛 IdentityError：按 BLOCK 处理（不沿用），但不能让登记失败。"""
    first = lane.review_pr(1810)
    other = lane.target(1810, 2)
    worker = lane.state_root / "runs" / other.key / MODELS[0]
    worker.mkdir(parents=True)
    (worker / "receipt.json").write_text("{}")
    (worker / "receipt.json").chmod(0o666)  # 组/他人可写：_read 抛 IdentityError
    (lane.state_root / "runs" / other.key / "outcome.json").write_text(json.dumps(
        {"run_id": other.run_id, "verdict": "PASS", "state": "success", "target": first["target"], "reviews": []}))
    _advance_main(lane, env)
    result = lane.review_pr(1810)
    assert "reused_from" not in result and len(result["reviews"]) == len(MODELS)


def test_serial_resume_after_interrupt_is_not_stuck_on_stale_stop_flag(lane):
    target = lane.target(1810, 1)
    (lane.state_root / "runs" / target.key / MODELS[0]).mkdir()  # 走串行恢复
    lane._stop.set()                                                # 同一实例上一次被 Ctrl-C
    assert lane.review_pr(1810)["verdict"] == "PASS"


def test_race_superseding_registration_during_reuse_admission_blocks_reuse(lane, env, monkeypatch):
    """D5 f19adb21 Sol P1：H2 读完历史、等部署准入时，另一进程登记同补丁 H1 attempt2 并以 STALE 收场；H2 不得发布沿用。"""
    lane.review_pr(1810)
    h1 = lane.gateway.pr["head"]["sha"]
    _advance_main(lane, env)
    h2 = lane.gateway.pr["head"]["sha"]
    real = lane.reuse_admission
    calls = []
    def racing(target, source):
        calls.append(1)
        if len(calls) == 1:                           # 登记时那次判定不插入；竞态窗口在派发阶段读完历史之后
            return real(target, source)
        lane.gateway.pr["head"]["sha"] = h1           # 另一进程眼中的 PR 仍在 H1
        late = lane.target(1810, 2)
        lane.gateway.pr["head"]["sha"] = h2
        folder = lane.state_root / "runs" / late.key
        (folder / "outcome.json").write_text(json.dumps({"run_id": late.run_id, "verdict": "STALE",
                                                          "target": asdict(late), "reviews": []}))
        (folder / "outcome.json").chmod(0o600)
        return real(target, source)
    monkeypatch.setattr(lane, "reuse_admission", racing)
    result = lane.review_pr(1810)
    assert "reused_from" not in result and len(result["reviews"]) == len(MODELS)


def test_pass_message_quoting_block_is_not_block_evidence(lane, env):
    """D5 f19adb21 Sol P2：合法 PASS 在说明里提到 VERDICT: BLOCK，不得被当成 BLOCK 证据。"""
    first = lane.review_pr(1810)
    worker = lane.state_root / "runs" / ReviewTarget(**first["target"]).key / MODELS[0]
    text = json.dumps({"status": "completed", "summary": "VERDICT: PASS\n未发现会导致 VERDICT: BLOCK 的问题",
                       "findings": [], "validation": ["检查过 VERDICT: BLOCK 的触发条件"]})
    trace = worker / "events.jsonl"
    events = [json.loads(line) for line in trace.read_text().splitlines()]
    next(e for e in events if e.get("item", {}).get("type") == "agent_message")["item"]["text"] = text
    trace.write_text("".join(json.dumps(e) + "\n" for e in events))
    _replace_fixture_session_final(worker / "session.jsonl", text)
    receipt = module._read(worker / "receipt.json")
    receipt["result"] = json.loads(text)
    module._save(worker / "receipt.json", receipt)
    first["reviews"][0]["reason"] = receipt["result"]["summary"]
    module._save(worker.parent / "outcome.json", first)
    _advance_main(lane, env)
    assert lane.review_pr(1810)["reused_from"]["run_id"] == first["run_id"]


@pytest.mark.parametrize("damage", ["json", "mode"])
def test_damaged_history_outcome_vetoes_reuse_but_registration_proceeds(lane, env, damage):
    """D5 f19adb21 Sol P2：status() 读到损坏的历史 outcome 时退回双审，不让登记失败。"""
    first = lane.review_pr(1810)
    outcome = lane.state_root / "runs" / ReviewTarget(**first["target"]).key / "outcome.json"
    if damage == "json":
        outcome.write_text("{broken")
    else:
        outcome.chmod(0o666)
    _advance_main(lane, env)
    result = lane.review_pr(1810)
    assert "reused_from" not in result and len(result["reviews"]) == len(MODELS)


def test_registration_waits_for_inflight_reuse_publication(lane, env, monkeypatch):
    """并发合同：沿用从重读历史到发布 success 持有 PR 锁；期间另一实例的同 PR 登记必须等到发布之后。"""
    import threading
    import time as clock
    lane.review_pr(1810)
    h1 = lane.gateway.pr["head"]["sha"]
    _advance_main(lane, env)
    other_gateway = copy.copy(lane.gateway)
    other_gateway.pr = copy.deepcopy(lane.gateway.pr)
    other_gateway.pr["head"]["sha"] = h1
    other = ExternalReview(other_gateway, source=lane.source, state_root=lane.state_root,
                           checkout_root=lane.checkout_root, launcher=lane.launcher, poll_seconds=0.01)
    registered = {}
    def register():
        registered["target"] = other.target(1810, 2)
        registered["at"] = clock.monotonic()
    real = lane._publish_reuse
    def publishing(*args):
        thread = threading.Thread(target=register)
        thread.start()
        clock.sleep(0.5)
        assert "at" not in registered, "持 PR 锁期间另一实例完成了登记"
        result = real(*args)
        registered["published"] = clock.monotonic()
        publishing.thread = thread
        return result
    monkeypatch.setattr(lane, "_publish_reuse", publishing)
    result = lane.review_pr(1810)
    publishing.thread.join(30)
    assert "reused_from" in result and registered["at"] >= registered["published"] - 0.05

def _auth_broken(lane, monkeypatch, broken):
    real = lane.gateway.get_pr
    def get_pr(number):
        if broken["on"]:
            raise IdentityError("GitHub 返回 HTTP 401，未切换凭据来源")
        return real(number)
    monkeypatch.setattr(lane.gateway, "get_pr", get_pr)


def test_auth_failure_before_final_publish_is_pending_not_stale(lane, monkeypatch):
    """#1938 run 63919f86：双 PASS 后发布前预检 401，不得记 STALE；认证恢复后同 attempt 重跑补发，不重跑模型。"""
    broken = {"on": False}
    _auth_broken(lane, monkeypatch, broken)
    real_publish = module.StatusPublisher.publish
    def publish(self, state, *args):
        if state == "success" and not broken.get("done"):
            broken["on"] = broken["done"] = True  # 只在第一次发布 success 前断开认证
        return real_publish(self, state, *args)
    monkeypatch.setattr(module.StatusPublisher, "publish", publish)
    with pytest.raises(EffectPending, match="未判定漂移"):
        lane.review_pr(1810)
    target = ReviewTarget(**json.loads(next((lane.state_root / "runs").glob("*/target.json")).read_text()))
    saved = json.loads((lane.state_root / "runs" / target.key / "outcome.json").read_text())
    assert saved["verdict"] == "PASS" and "publication" not in saved
    broken["on"] = False
    launches = (lane.state_root / "runs" / "launches").read_text()
    result = lane.review_pr(1810)
    assert result["verdict"] == "PASS" and result["publication"]["state"] == "success"
    assert (lane.state_root / "runs" / "launches").read_text() == launches  # 没有重跑模型
    assert lane.gateway.sent[-1] == "success"


def _legacy_auth_stale(lane):
    """构造旧版本留下的形状：双审完整，发布前 401 被记为 STALE，只发过 pending。"""
    result = lane.review_pr(1810)
    target = ReviewTarget(**result["target"])
    folder = lane.state_root / "runs" / target.key
    saved = json.loads((folder / "outcome.json").read_text())
    saved.pop("publication")
    saved.update(verdict="STALE", reason="GitHub 返回 HTTP 401，未切换凭据来源")
    (folder / "outcome.json").write_text(json.dumps(saved))
    (folder / "outcome.json").chmod(0o600)
    lane.gateway.rows = [r for r in lane.gateway.rows if r["state"] != "success"]
    (folder / "effects" / "status-success.json").unlink()  # 原件 effects 只有 status-pending
    (folder / "status-success-response.json").unlink()
    return folder


def test_legacy_auth_stale_is_recovered_by_same_attempt_without_rerunning_models(lane):
    folder = _legacy_auth_stale(lane)
    launches = (lane.state_root / "runs" / "launches").read_text()
    result = lane.review_pr(1810)
    assert result["verdict"] == "PASS" and result["publication"]["state"] == "success"
    assert result["recovered_from_stale"]["reason"].startswith("GitHub 返回 HTTP 401")
    history = json.loads((folder / result["recovered_from_stale"]["history"]).read_text())
    assert history["verdict"] == "STALE"  # 原失败记录保留
    assert (lane.state_root / "runs" / "launches").read_text() == launches


def test_legacy_auth_stale_is_not_recovered_after_real_drift(lane):
    _legacy_auth_stale(lane)
    (lane.source / "changed-1").write_text("pushed\n")
    git(lane.source, "commit", "-qam", "push")
    lane.gateway.pr["head"]["sha"] = git(lane.source, "rev-parse", "HEAD")
    sent = list(lane.gateway.sent)
    assert lane.review_pr(1810, 1)["verdict"] in ("STALE", "PASS")  # 新 head 是另一个 run 键
    old = [r for r in lane.status(1810) if r["outcome"] and r["outcome"]["verdict"] == "STALE"]
    assert old and all("recovered_from_stale" not in r["outcome"] for r in old)
    assert sent == lane.gateway.sent[:len(sent)]


def test_legacy_auth_stale_with_tampered_receipt_is_not_recovered(lane):
    folder = _legacy_auth_stale(lane)
    receipt = json.loads((folder / MODELS[0] / "receipt.json").read_text())
    receipt["exit_code"] = 1
    (folder / MODELS[0] / "receipt.json").write_text(json.dumps(receipt))
    (folder / MODELS[0] / "receipt.json").chmod(0o600)
    sent = list(lane.gateway.sent)
    result = lane.review_pr(1810)
    assert result["verdict"] == "STALE" and "recovered_from_stale" not in result
    assert lane.gateway.sent == sent


def test_stale_recovery_is_decided_by_reverification_not_reason_text(lane):
    """恢复与否只看重验：原因文案写成漂移，但 PR、controller、取代关系与回执都仍成立时照常补发；
    真漂移（head 已动）由 test_legacy_auth_stale_is_not_recovered_after_real_drift 覆盖。"""
    folder = _legacy_auth_stale(lane)
    saved = json.loads((folder / "outcome.json").read_text())
    saved["reason"] = "PR base、head 或目标已漂移"
    (folder / "outcome.json").write_text(json.dumps(saved))
    (folder / "outcome.json").chmod(0o600)
    assert lane.review_pr(1810)["verdict"] == "PASS"


def _interrupt_before_reuse_success(lane, env, monkeypatch):
    """沿用路径：pending 已发、outcome 已存（PASS，reused_from），success 发布前被杀。"""
    lane.review_pr(1810)
    _advance_main(lane, env)
    real = module.StatusPublisher.publish
    def publish(self, state, *args):
        if state == "success":
            raise KeyboardInterrupt
        return real(self, state, *args)
    monkeypatch.setattr(module.StatusPublisher, "publish", publish)
    with pytest.raises(KeyboardInterrupt):
        lane.review_pr(1810)
    monkeypatch.setattr(module.StatusPublisher, "publish", real)
    target = ReviewTarget(**json.loads(next(p for p in (lane.state_root / "runs").glob("*/target.json")
                                              if json.loads(p.read_text())["head_sha"] == lane.gateway.pr["head"]["sha"]).read_text()))
    folder = lane.state_root / "runs" / target.key
    saved = json.loads((folder / "outcome.json").read_text())
    assert "reused_from" in saved and not (folder / "effects" / "status-success.json").exists()
    return folder


def test_resumed_reuse_does_not_publish_after_newer_same_head_attempt(lane, env, monkeypatch):
    """D5 b32b8b86 Sol P1：恢复旧 attempt 不得在同 head 新 attempt 登记后直接发布沿用 success。"""
    _interrupt_before_reuse_success(lane, env, monkeypatch)
    lane.target(1810, 2)                       # 同 head 新 attempt：已登记，尚未发 pending
    sent = list(lane.gateway.sent)
    result = lane.review_pr(1810, 1)
    assert result["verdict"] != "PASS" and "success" not in lane.gateway.sent[len(sent):]


def test_resumed_reuse_does_not_publish_after_admission_lost(lane, env, monkeypatch):
    """同一序列的另一反例：恢复前部署准入失效，不得发布沿用 success。"""
    _interrupt_before_reuse_success(lane, env, monkeypatch)
    (lane.source / ".git" / "fake-admission").write_text("sha256:" + "2" * 64)
    sent = list(lane.gateway.sent)
    result = lane.review_pr(1810, 1)
    assert result["verdict"] != "PASS" and "success" not in lane.gateway.sent[len(sent):]


def test_completed_publication_is_only_reconciled_not_regated(lane, env):
    """已完成发布的 run：之后即使有同 head 新 attempt 登记，再调用也只对账，不改写成 STALE。"""
    lane.review_pr(1810)
    _advance_main(lane, env)
    first = lane.review_pr(1810)
    assert first["publication"]["state"] == "success"
    lane.target(1810, 2)
    again = lane.review_pr(1810, 1)
    assert again["verdict"] == "PASS" and again["publication"] == first["publication"]


def test_resume_after_planned_reuse_fell_back_is_not_blocked_by_total_admission(lane, env, monkeypatch):
    """D5 b32b8b86 Opus 中：已转双审且有 worker 后，恢复不再按两份快照准入挡收养。"""
    lane.review_pr(1810)
    _advance_main(lane, env)
    target = lane.target(1810, 1)
    assert target.reuse_planned
    (lane.source / ".git" / "fake-admission").write_text("fail")       # 派发时不能沿用 → 双审
    real = _interrupt_before_aggregation(lane, monkeypatch)
    with pytest.raises(KeyboardInterrupt):
        lane.review_pr(1810)
    monkeypatch.setattr(lane, "run_reviewers", real)
    monkeypatch.setattr(module.shutil, "disk_usage", lambda path: SimpleNamespace(free=1))  # 恢复时空间偏紧
    result = lane.review_pr(1810)
    assert result["verdict"] == "PASS" and len(result["reviews"]) == len(MODELS)


def test_wrongly_typed_history_outcome_does_not_block_registration(lane, env):
    """D5 b32b8b86 Opus 低：合法 JSON 但 reviews/publication 类型错误，不沿用，登记照常。"""
    first = lane.review_pr(1810)
    outcome = lane.state_root / "runs" / ReviewTarget(**first["target"]).key / "outcome.json"
    bad = json.loads(outcome.read_text())
    bad["reviews"], bad["publication"] = ["x"], "y"
    outcome.write_text(json.dumps(bad))
    _advance_main(lane, env)
    result = lane.review_pr(1810)
    assert "reused_from" not in result and len(result["reviews"]) == len(MODELS)



def _dirty_executing_checkout(tmp_path):
    repo = tmp_path / "exec-checkout"
    (repo / ".sandcastle").mkdir(parents=True)
    git(tmp_path, "init", "-q", "-b", "main", str(repo))
    git(repo, "config", "user.name", "x")
    git(repo, "config", "user.email", "x@example.invalid")
    (repo / ".sandcastle" / "controller.py").write_text("# committed\n")
    git(repo, "add", ".")
    git(repo, "commit", "-qm", "controller B")
    (repo / ".sandcastle" / "controller.py").write_text("# committed\n# uncommitted edit\n")
    return repo


def test_controller_identity_is_the_executing_checkout_not_the_object_source(lane, monkeypatch, tmp_path):
    """D5 外独审 P1：执行代码所在检出不干净时拒绝；对象来源（source）不能替它出具身份。"""
    monkeypatch.setattr(module, "SOURCE_REPO", _dirty_executing_checkout(tmp_path))
    with pytest.raises(IdentityError, match="未提交"):
        lane.review_pr(1810)
    assert lane.gateway.sent == []


def test_cli_has_no_source_override():
    with pytest.raises(SystemExit):
        module.main(["review-pr", "--pr", "1810", "--private-key", "/never-read.pem", "--source", "/x"])


def test_migration_records_both_identities_requires_admission_and_is_never_reused(lane, env):
    """新部署补发旧 controller 下的 STALE：记录原审查与当前发布者两个身份，发布者须过部署准入，不冒充旧 controller。"""
    folder = _legacy_auth_stale(lane)
    review_controller = json.loads((folder / "target.json").read_text())["controller_code_head"]
    git(lane.source, "commit", "--allow-empty", "-qm", "controller redeployed")  # 新部署
    publisher = git(lane.source, "rev-parse", "HEAD")
    (lane.source / ".git" / "fake-admission").write_text("fail")
    with pytest.raises(module.ReviewEvidenceUnavailable, match="部署准入"):
        lane.migrate_stale(1810, 1)
    (lane.source / ".git" / "fake-admission").unlink()
    launches = (lane.state_root / "runs" / "launches").read_text()
    result = lane.migrate_stale(1810, 1)
    assert result["verdict"] == "PASS" and result["publication"]["state"] == "success"
    assert result["migrated"]["review_controller"] == review_controller
    assert result["migrated"]["publisher_controller"] == publisher != review_controller
    assert json.loads((folder / "target.json").read_text())["controller_code_head"] == review_controller
    assert (lane.state_root / "runs" / "launches").read_text() == launches  # 不重跑模型
    _advance_main(lane, env)
    git(lane.source, "checkout", "-q", publisher)
    later = lane.review_pr(1810)
    assert "reused_from" not in later and len(later["reviews"]) == len(MODELS)  # 迁移结论不作沿用来源


def test_reuse_success_delivered_but_journal_pending_is_claimed_not_restaled(lane, env, monkeypatch):
    """D5 外独审 N1：沿用 success 已送达、journal 仍 pending 时中断；恢复时即使准入失效，也先读回认领，不改记 STALE、不重发。"""
    lane.review_pr(1810)
    _advance_main(lane, env)
    def crash():
        if lane.gateway.sent[-1:] == ["success"]:
            raise KeyboardInterrupt
    lane.gateway.after_write = crash
    with pytest.raises(KeyboardInterrupt):
        lane.review_pr(1810)
    lane.gateway.after_write = None
    (lane.source / ".git" / "fake-admission").write_text("fail")
    sent = list(lane.gateway.sent)
    result = lane.review_pr(1810)
    assert result["verdict"] == "PASS" and result["publication"]["state"] == "success"
    assert lane.gateway.sent == sent


def test_any_pr_read_failure_at_final_publish_is_pending_not_stale(lane, monkeypatch):
    """D5 外独审 N2：按出处分类——最终发布时读取 PR 失败（如 token 刷新时安装身份不符）不判 STALE；恢复后同 attempt 补发。"""
    broken = {"on": False}
    real_get = lane.gateway.get_pr
    def get_pr(number):
        if broken["on"]:
            raise IdentityError("安装身份不符，字段 permissions")
        return real_get(number)
    monkeypatch.setattr(lane.gateway, "get_pr", get_pr)
    real_publish = module.StatusPublisher.publish
    def publish(self, state, *args):
        if state == "success" and not broken.get("done"):
            broken["on"] = broken["done"] = True
        return real_publish(self, state, *args)
    monkeypatch.setattr(module.StatusPublisher, "publish", publish)
    with pytest.raises(EffectPending, match="未判定漂移"):
        lane.review_pr(1810)
    broken["on"] = False
    launches = (lane.state_root / "runs" / "launches").read_text()
    result = lane.review_pr(1810)
    assert result["verdict"] == "PASS" and result["publication"]["state"] == "success"
    assert (lane.state_root / "runs" / "launches").read_text() == launches


@pytest.mark.parametrize("obstacle", ["repo-enabled", "repo-unknown", "target-mounted", "same-head-mounted",
                                      "same-head-unknown", "other-head-mounted", "other-head-unknown",
                                      "list-unreadable", "repo-unreadable"])
def test_unsafe_auto_merge_preserves_pass_without_sending_success(lane, monkeypatch, obstacle):
    gateway = lane.gateway
    original_get = gateway.get_pr

    with monkeypatch.context() as fault:
        if obstacle.startswith("repo-") and obstacle != "repo-unreadable":
            fault.setitem(gateway.repository, "allow_auto_merge", True if obstacle == "repo-enabled" else None)
        elif obstacle == "target-mounted":
            # 清单仍显示无挂载；目标 PR 详情的更新状态优先。
            fault.setattr(gateway, "get_pr", lambda n: {**original_get(n), "auto_merge": {}})
        elif obstacle.startswith(("same-head", "other-head")):
            other = {**gateway.pr, "number": 1811}
            if obstacle.startswith("other-head"):
                other["head"] = {**gateway.pr["head"], "sha": "a" * 40}
            if obstacle.endswith("-mounted"):
                other["auto_merge"] = {}
            else:
                del other["auto_merge"]
            fault.setattr(gateway, "other_pulls", [other])
        else:
            send = gateway.client._send
            endpoint = "/pulls" if obstacle == "list-unreadable" else ""

            def unreadable(method, path, token, **kwargs):
                if path == f"/repos/{module.REPOSITORY}{endpoint}":
                    raise IdentityError("GitHub 查询失败")
                return send(method, path, token, **kwargs)

            fault.setattr(gateway.client, "_send", unreadable)
        with pytest.raises(EffectPending, match="保留 PASS 待补发"):
            lane.review_pr(1810)
        [path] = (lane.state_root / "runs").glob("*/outcome.json")
        saved = json.loads(path.read_text())
        assert saved["verdict"] == "PASS" and len(saved["reviews"]) == 2 and "publication" not in saved
        assert gateway.sent == ["pending"] and not (path.parent / "effects/status-success.json").exists()

    launches = (lane.state_root / "runs" / "launches").read_text()
    result = lane.review_pr(1810)
    assert result["run_id"] == saved["run_id"] and result["publication"]["state"] == "success"
    assert gateway.sent == ["pending", "success"]
    assert (lane.state_root / "runs" / "launches").read_text() == launches


@pytest.mark.parametrize("other_mount", ["clear", "mounted", "unknown", "mounted-then-clear", "unknown-then-clear",
                                         "wrong-host", "wrong-repo", "page-loop", "last-without-next",
                                         "truncated-after-first", "changed-last", "clear-three-pages"])
def test_app_success_gate_requires_zero_mounts_even_on_other_heads_and_pages(lane, other_mount):
    pr = lane.gateway.pr
    other = {**pr, "number": 1811, "head": {**pr["head"], "sha": "a" * 40},
             "auto_merge": {} if other_mount.startswith("mounted") else None}
    if other_mount.startswith("unknown"):
        del other["auto_merge"]
    target = lane.target(1810, 1)
    identity = AppIdentity(5486877, 179444545, target.repository_id, module.REPOSITORY,
                           "newchanlun-deepagents-1742", Path("/unused-fixture.pem"))
    pages, rows = [], []
    repo_path = f"/repos/{module.REPOSITORY}"
    rejected_links = {
        "wrong-host": f"https://example.invalid{repo_path}/pulls?page=2",
        "wrong-repo": "https://api.github.com/repos/other/repo/pulls?page=2",
        "page-loop": f"https://api.github.com{repo_path}/pulls?page=1",
    }
    next_url = rejected_links.get(other_mount, f"https://api.github.com{repo_path}/pulls?page=2")
    third_url = f"https://api.github.com{repo_path}/pulls?page=3"
    fourth_url = f"https://api.github.com{repo_path}/pulls?page=4"
    three_pages = other_mount in ("truncated-after-first", "changed-last", "clear-three-pages")

    def full_page(first, start):
        return [first, *({**pr, "number": n} for n in range(start, start + 99))]

    def transport(request):
        path = request.url.path
        if path == repo_path:
            return httpx.Response(200, json={"id": target.repository_id, "allow_auto_merge": False})
        if path.endswith("/pulls/1810"):
            return httpx.Response(200, json=pr)
        if path.endswith("/pulls"):
            assert all(request.url.params[k] == str(v) for k, v in module.OPEN_PULL_PARAMS.items())
            page = request.url.params["page"]
            pages.append(page)
            if page == "1":
                relation = "last" if other_mount == "last-without-next" else "next"
                link = f'<{next_url}>; rel="{relation}"'
                if three_pages:
                    link += f', <{third_url}>; rel="last"'
                return httpx.Response(200, json=full_page(pr, 2000), headers={"Link": link})
            if page == "3":
                assert other_mount == "clear-three-pages"
                return httpx.Response(200, json=[{**other, "number": 1812}])
            assert page == "2"
            if other_mount == "changed-last":
                link = f'<{third_url}>; rel="next", <{fourth_url}>; rel="last"'
                return httpx.Response(200, json=[other], headers={"Link": link})
            if other_mount == "clear-three-pages":
                return httpx.Response(200, json=full_page(other, 2200), headers={"Link": f'<{third_url}>; rel="next"'})
            current = {**other, "auto_merge": None} if other_mount.endswith("-then-clear") and len(pages) > 2 else other
            return httpx.Response(200, json=[current])
        if "/commits/" in path and path.endswith("/statuses"):
            return httpx.Response(200, json=rows)
        assert request.method == "POST" and path == f"{repo_path}/statuses/{target.head_sha}"
        rows.insert(0, {**json.loads(request.content), "id": len(rows) + 1, "sha": target.head_sha,
                     "creator": {"login": identity.app_slug + "[bot]", "type": "Bot"},
                     "created_at": STATUS_TIME, "updated_at": STATUS_TIME, "target_url": None})
        return httpx.Response(201, json=rows[0])

    with GitHubAppClient(identity, permissions=TOKEN_PERMISSIONS, transport=httpx.MockTransport(transport)) as client:
        client._token = "fixture"
        client._expires_at = 99999999999
        publisher = StatusPublisher(ReviewGateway(client), target, lane.state_root / "test", lane.state_root / "locks")
        publisher.publish("pending")
        if other_mount not in ("clear", "clear-three-pages"):
            bad_last = other_mount in ("last-without-next", "truncated-after-first", "changed-last")
            reason = ("不是本仓紧邻页" if other_mount in rejected_links else
                      "分页矛盾" if bad_last else "原生 auto_merge 挂载")
            with pytest.raises(EffectPending, match=reason):
                publisher.publish("success")
            assert not (publisher.folder / "effects/status-success.json").exists()
        else:
            assert publisher.publish("success")["state"] == "success"
    if other_mount in rejected_links or other_mount == "last-without-next":
        assert pages == ["1"]
    elif other_mount in ("truncated-after-first", "changed-last"):
        assert pages == ["1", "2"]
    elif other_mount == "clear-three-pages":
        assert pages == ["1", "2", "3"] * 4  # 发送前与写后各取两遍稳定清单。
    else:
        assert pages == ["1", "2"] * (4 if other_mount == "clear" else 3 if other_mount.endswith("-then-clear") else 2)
    assert [r["state"] for r in rows] == (["success", "pending"] if other_mount in ("clear", "clear-three-pages")
                                         else ["pending"])


def _change_success_admission(gateway, change):
    if change == "repository":
        gateway.repository["allow_auto_merge"] = True
    elif change == "same-head":
        gateway.other_pulls.append({**gateway.pr, "number": 1811, "auto_merge": {}})
    elif change == "draft":
        gateway.pr["draft"] = True


@pytest.mark.parametrize("change", ["repository", "same-head", "draft", "superseded-pending", None])
def test_success_gates_after_latest_pending_status_pagination(lane, monkeypatch, change):
    monkeypatch.setitem(module.STATUS_PAGE_PARAMS, "per_page", 1)
    gateway = lane.gateway
    target = lane.target(1810, 1)
    publisher = StatusPublisher(gateway, target, lane.state_root / "runs" / target.key, lane.state_root / "status-locks")
    publisher.publish("pending")
    claims = []
    publisher.claim_send = lambda: claims.append(True)
    repo_calls, status_pages = [], []
    endpoint = f"/repos/{module.REPOSITORY}/commits/{target.head_sha}/statuses"
    read_page, statuses = gateway.client._send, gateway.statuses

    def send(method, path, token, *, params=None):
        if path == f"/repos/{module.REPOSITORY}":
            repo_calls.append(len(status_pages))
        if path != endpoint:
            return read_page(method, path, token, params=params)
        assert (method, token, params["per_page"]) == ("GET", "fixture", 1)
        page = params["page"]
        status_pages.append(page)
        rows = statuses(target.head_sha)
        if len(rows) == 1:
            rows.append({**rows[0], "id": 100, "context": "ci-ok"})
        if page == 1:
            link = f'<https://api.github.com{endpoint}?page=2>; rel="next last"'
            return httpx.Response(200, json=rows[:1], headers={"Link": link})
        assert page == 2
        if len(status_pages) == 8:  # 第二组双遍分页才是最终 pending 验证。
            assert not repo_calls
            _change_success_admission(gateway, change)
        if len(status_pages) in (6, 8) and change == "superseded-pending":
            rows[1]["context"] = "DeepAgents/Review"
        return httpx.Response(200, json=rows[1:])

    gateway.repo = module.REPOSITORY
    monkeypatch.setattr(gateway.client, "_send", send)
    monkeypatch.setattr(gateway, "statuses", lambda sha: ReviewGateway.statuses(gateway, sha))
    if change is not None:
        error = module.PublicationNeedsReconcile if change == "superseded-pending" else EffectPending
        with pytest.raises(error):
            publisher.publish("success")
        assert gateway.sent == ["pending"] and claims == []
        assert not (publisher.folder / "effects/status-success.json").exists()
        assert status_pages == [1, 2] * 4
        assert bool(repo_calls) == (change != "superseded-pending")
    else:
        assert publisher.publish("success")["state"] == "success"
        assert gateway.sent == ["pending", "success"] and claims == [True]
        assert status_pages == [1, 2] * 6
        assert repo_calls == [8, 8, 12, 12]


@pytest.mark.parametrize("change", ["repository", "same-head", "draft"])
def test_success_postcheck_failure_is_durable_and_never_claimed_as_pass(lane, monkeypatch, change):
    gateway = lane.gateway

    def after_write():
        if gateway.sent[-1] == "success":
            _change_success_admission(gateway, change)

    with monkeypatch.context() as patch:
        patch.setattr(gateway, "after_write", after_write)
        with pytest.raises(module.PublicationNeedsReconcile, match="已写入但写后复核失败"):
            lane.review_pr(1810)
    [row] = lane.status(1810)
    target = ReviewTarget(**row["target"])
    folder = lane.state_root / "runs" / target.key
    event = json.loads((folder / "pending-publication-reconcile.json").read_text())
    assert event["run_id"] == target.run_id and event["status_id"] == gateway.rows[0]["id"]
    assert event["effect"] == "status-success" and event["postcheck_error"]
    assert lane.publication_needs_reconcile(row["target"]) and "publication" not in row["outcome"]
    gateway.repository["allow_auto_merge"] = False
    gateway.other_pulls.clear()
    gateway.pr["draft"] = False
    with pytest.raises(module.PublicationNeedsReconcile, match="写后复核已失败"):
        lane.review_pr(1810)
    assert gateway.sent == ["pending", "success"]
    assert lane.status(1810) == [row]


@pytest.mark.parametrize(("link", "page", "next_page"), [
    ('<https://api.github.com/repositories/1150335160/pulls?page=2>; rel="next last"', 1, True),
    ('<https://api.github.com/repos/Newchanlun/NewChanlun/pulls?page=2>; rel="last"', 2, False),
    ('<https://api.github.com/repos/Newchanlun/NewChanlun/pulls?page=1>; rel="last"', 2, None),
    ('<https://api.github.com/repos/other/repo/pulls?page=2>; rel="last"', 2, None),
    ('<https://elsewhere.invalid/repositories/1150335160/pulls?page=2>; rel="last"', 2, None),
])
def test_open_pulls_validates_last_even_on_terminal_page(link, page, next_page):
    if next_page is None:
        with pytest.raises(ValueError, match=r"last 不是本仓有效页|分页矛盾"):
            module.page_links(link, module.REPOSITORY, module.REPOSITORY_ID, "/pulls", module.OPEN_PULL_PARAMS, page, None)[0]
    else:
        assert module.page_links(link, module.REPOSITORY, module.REPOSITORY_ID, "/pulls", module.OPEN_PULL_PARAMS, page, None)[0] is next_page


def test_auto_merge_guard_does_not_block_pending_or_failure(lane):
    lane.gateway.pr["auto_merge"] = {}
    lane.gateway.repository["allow_auto_merge"] = True
    target = lane.target(1810, 1)
    publisher = StatusPublisher(lane.gateway, target, lane.state_root / "test", lane.state_root / "locks")
    assert publisher.publish("pending")["state"] == "pending"
    assert publisher.publish("failure")["state"] == "failure"
    assert lane.gateway.sent == ["pending", "failure"]


@pytest.mark.parametrize(("obstacle", "trace"), [
    ("enabled-before-list", ["setting"]),
    ("residue", ["setting", "pulls", "pulls"]),
    ("enabled-after-list", ["setting", "pulls", "pulls", "setting"]),
    ("target-remounted", ["setting", "pulls", "pulls", "setting"]),
])
def test_success_checks_setting_before_inventory_and_again_before_send(lane, monkeypatch, obstacle, trace):
    gateway = lane.gateway
    seen = []
    get_pr, send = gateway.get_pr, gateway.client._send
    if obstacle == "enabled-before-list":
        gateway.repository["allow_auto_merge"] = True
    if obstacle == "residue":
        gateway.other_pulls = [{**gateway.pr, "number": 1811, "auto_merge": {}}]

    def read_repo():
        seen.append("setting")
        if seen.count("setting") == 2:
            if obstacle == "enabled-after-list":
                gateway.repository["allow_auto_merge"] = True
            if obstacle == "target-remounted":
                monkeypatch.setattr(gateway, "get_pr", lambda n: {**get_pr(n), "auto_merge": {}})
    def read_gate(method, path, token, **kwargs):
        if path == f"/repos/{module.REPOSITORY}":
            read_repo()
        else:
            seen.append("pulls")
            if obstacle == "enabled-before-list":
                gateway.repository["allow_auto_merge"] = False
        return send(method, path, token, **kwargs)

    with monkeypatch.context() as patch:
        patch.setattr(gateway.client, "_send", read_gate)
        # 即使仓库后来关闭或挂载后来撤除，本次也不能借后来读数补过准入。
        with pytest.raises(EffectPending, match="保留 PASS 待补发"):
            lane.review_pr(1810)
    [run] = lane.status(1810)
    folder = lane.state_root / "runs" / ReviewTarget(**run["target"]).key
    assert seen == trace and gateway.sent == ["pending"]
    assert run["outcome"]["verdict"] == "PASS" and "publication" not in run["outcome"]
    assert not (folder / "effects/status-success.json").exists()

    gateway.repository["allow_auto_merge"] = False
    gateway.other_pulls = []
    monkeypatch.setattr(gateway, "get_pr", get_pr)
    launches = (lane.state_root / "runs/launches").read_text()
    result = lane.review_pr(1810)
    assert result["run_id"] == run["target"]["run_id"] and result["publication"]["state"] == "success"
    assert gateway.sent == ["pending", "success"]
    assert (lane.state_root / "runs/launches").read_text() == launches


def test_expected_head_is_rechecked_after_freeze_before_registering(lane, monkeypatch):
    expected = lane.gateway.pr["head"]["sha"]
    freeze = lane._frozen

    def advance_during_freeze(*args):
        target = freeze(*args)
        lane.gateway.pr["head"]["sha"] = "a" * 40
        return target

    monkeypatch.setattr(lane, "_frozen", advance_during_freeze)
    with pytest.raises(IdentityError, match="预期 head"):
        lane.review_pr(1810, expected_head_sha=expected)
    assert lane.status(1810) == [] and lane.gateway.sent == []
    assert not (lane.state_root / "runs/launches").exists()


@pytest.mark.parametrize("field", ["head_ref", "merge_base_sha"])
def test_register_requires_full_frozen_coordinates_even_for_manual_review(lane, monkeypatch, field):
    freeze = lane._frozen

    def change_during_freeze(*args):
        target = freeze(*args)
        if field == "head_ref":
            lane.gateway.pr["head"]["ref"] = "other-label-for-same-head"
        else:
            monkeypatch.setattr(lane, "_merge_base", lambda _: target.head_sha)
        return target

    monkeypatch.setattr(lane, "_frozen", change_during_freeze)
    with pytest.raises(module.BindingDrift, match="坐标已漂移，未登记"):
        lane.target(1810, 1)
    assert lane.status(1810) == [] and lane.gateway.sent == []


def test_superseded_old_run_does_not_dispatch_models(lane):
    """D5 外独审 N3：同 head 更晚的 attempt 已登记时，旧 attempt 不发 pending、不派模型。"""
    lane.target(1810, 1)
    lane.target(1810, 2)
    result = lane.review_pr(1810, 1)
    assert result["verdict"] == "STALE" and lane.gateway.sent == []
    assert not (lane.state_root / "runs" / "launches").exists()


def _unknown_success_then_reconciled(lane, attempt=1):
    """终态 success 写入结果不明且读回不见（401 形态），主控按流程 reconcile 为未生效。"""
    real = lane.gateway.set_status
    def set_status(sha, context, state, description):
        if state == "success":
            lane.gateway.sent.append(state)
            raise OutcomeUnknown("已发送结果不明")
        return real(sha, context, state, description)
    lane.gateway.set_status = set_status
    with pytest.raises(EffectPending):
        lane.review_pr(1810, attempt)
    lane.gateway.set_status = real
    head = lane.gateway.pr["head"]["sha"]
    target = next(json.loads(p.read_text()) for p in (lane.state_root / "runs").glob(f"*-a{attempt}/target.json")
                  if json.loads(p.read_text())["head_sha"] == head)
    lane.reconcile(target["run_id"], "主控已核实 GitHub 上没有该 success")
    return list(lane.gateway.sent)


def test_reconciled_reuse_success_regates_admission_before_resend(lane, env):
    """#1913 独审 B1：对账为未生效后恢复，沿用结果必须重做部署准入；准入失效就不发 success。"""
    lane.review_pr(1810)
    _advance_main(lane, env)
    sent = _unknown_success_then_reconciled(lane)
    (lane.source / ".git" / "fake-admission").write_text("sha256:" + "2" * 64)
    result = lane.review_pr(1810)
    assert "success" not in lane.gateway.sent[len(sent):] and result["verdict"] == "STALE"


def test_reconciled_success_is_not_resent_after_newer_same_head_attempt(lane):
    """#1913 独审 B1：对账为未生效后，同 head 已登记更晚 attempt，旧 run 不再发 success。"""
    sent = _unknown_success_then_reconciled(lane)
    lane.target(1810, 2)
    result = lane.review_pr(1810, 1)
    assert "success" not in lane.gateway.sent[len(sent):] and result["verdict"] == "STALE"


def test_reconciled_success_passing_the_gate_is_resent(lane):
    """B1 正向：对账为未生效、门仍成立时照常补发。"""
    _unknown_success_then_reconciled(lane)
    result = lane.review_pr(1810)
    assert result["publication"]["state"] == "success"


def test_migration_is_retryable_after_transient_failure_mid_publish(lane, monkeypatch):
    """#1913 独审 N-a：迁移已重验写下结论、发布时读 PR 401；认证恢复后再迁移能补发，不必重跑模型。"""
    folder = _legacy_auth_stale(lane)
    git(lane.source, "commit", "--allow-empty", "-qm", "controller redeployed")
    real_get = lane.gateway.get_pr
    calls = {"n": 0}
    def get_pr(number):
        calls["n"] += 1
        if calls["n"] == 3:  # load_target、recover_stale.check_current 之后：publish 内的 check_current
            raise IdentityError("GitHub 返回 HTTP 401")
        return real_get(number)
    monkeypatch.setattr(lane.gateway, "get_pr", get_pr)
    before = list(lane.gateway.sent)
    with pytest.raises(EffectPending):
        lane.migrate_stale(1810, 1)
    monkeypatch.setattr(lane.gateway, "get_pr", real_get)
    assert lane.gateway.sent == before
    launches = (lane.state_root / "runs" / "launches").read_text()
    result = lane.migrate_stale(1810, 1)
    assert result["publication"]["state"] == "success" and result["recovered_from_stale"]["reason"].startswith("GitHub")
    assert (lane.state_root / "runs" / "launches").read_text() == launches
    with pytest.raises(IdentityError, match="只迁移未发布"):
        lane.migrate_stale(1810, 1)  # 已发布的不再迁移
    assert json.loads((folder / "outcome.json").read_text())["publication"]["state"] == "success"


def test_refused_migration_leaves_stale_on_disk(lane):
    """#1913 独审 N-b：迁移被同 head 更晚 attempt 取代时，磁盘 outcome 回到 STALE，不留未发布的 PASS。"""
    folder = _legacy_auth_stale(lane)
    git(lane.source, "commit", "--allow-empty", "-qm", "controller redeployed")
    lane.target(1810, 2)
    sent = list(lane.gateway.sent)
    result = lane.migrate_stale(1810, 1)
    assert "migration_refused" in result and lane.gateway.sent == sent
    assert json.loads((folder / "outcome.json").read_text())["verdict"] == "STALE"


def test_migration_refuses_changed_review_contract(lane, monkeypatch):
    """#1913 独审 N-c：合同（policy、模型、提示词）已变的旧结论不迁移，须新审。"""
    _legacy_auth_stale(lane)
    git(lane.source, "commit", "--allow-empty", "-qm", "controller redeployed with new contract")
    monkeypatch.setattr(module, "REVIEW_CONTRACT", "sha256:" + "f" * 64)
    with pytest.raises(IdentityError, match="合同"):
        lane.migrate_stale(1810, 1)


def test_migration_of_contractless_legacy_target_checks_dispatched_prompt(lane, monkeypatch):
    """旧 controller 登记的 target 未记合同：以实际派发给模型的提示词核对，提示词不同就不迁移。"""
    folder = _legacy_auth_stale(lane)
    target = json.loads((folder / "target.json").read_text())
    target["review_contract"] = ""
    _historical_target(lane, folder / "target.json", target)
    for path in [folder / "outcome.json", folder / "effects" / "status-pending.json"]:
        record = module._read(path)
        (record["what"] if path.name == "status-pending.json" else record)["target"]["review_contract"] = ""
        module._save(path, record)
    _legacy_worker_records(folder)
    git(lane.source, "commit", "--allow-empty", "-qm", "controller redeployed")
    original = module.PROMPT
    monkeypatch.setattr(module, "PROMPT", original + "\n新增一条审查要求")
    with pytest.raises(IdentityError, match="合同"):
        lane.migrate_stale(1810, 1)
    monkeypatch.setattr(module, "PROMPT", original)
    assert lane.migrate_stale(1810, 1)["publication"]["state"] == "success"


def _legacy_worker_records(folder):
    # origin/main 的 launch 只有顶层绑定；worker 原样复制除 prompt 外的 launch 字段。
    for model in MODELS:
        for name in ("launch.json", "receipt.json"):
            path = folder / model / name
            row = module._read(path)
            row.pop("target")
            module._save(path, row)


@pytest.mark.parametrize("field", ["run_id", "pr_number", "base_sha", "head_sha", "merge_base_sha",
                                  "controller_code_head", "launch_id", "target"])
@pytest.mark.parametrize("artifact", ["launch.json", "receipt.json"])
def test_r44_migration_refuses_tampered_legacy_binding(lane, artifact, field):
    folder = _legacy_auth_stale(lane)
    _legacy_worker_records(folder)
    path = folder / MODELS[0] / artifact
    row = module._read(path)
    row[field] = {**module._read(folder / "target.json"), "pr_number": 1} if field == "target" else "wrong"
    module._save(path, row)
    git(lane.source, "commit", "--allow-empty", "-qm", "controller redeployed")
    sent = lane.gateway.sent[:]
    with pytest.raises(module.OutcomeNeedsReconcile):
        lane.migrate_stale(1810, 1)
    assert lane.gateway.sent == sent
    assert module._read(folder / "outcome-reconcile.json")["run_id"] == module._read(folder / "target.json")["run_id"]


def test_nb_residual_retry_early_return_leaves_disk_pass(lane, monkeypatch):
    """#1944（#1913 独审 N-b' 残余，移植自非作者独审反例）：迁移瞬态失败后重试，`migrate_stale` 把
    `saved` 换成历史里更早的 STALE 记录；如果这次 `recover_stale` 重验又提前返回（这里用回执重验结果
    与原记录不一致模拟早退），磁盘此前仍留着上一轮迁移写下、未发布的 PASS。返回值须与磁盘一致地回到
    STALE，不能一个说 STALE、另一个仍是未发布的 PASS。"""
    folder = _legacy_auth_stale(lane)
    git(lane.source, "commit", "--allow-empty", "-qm", "controller redeployed")
    real_get = lane.gateway.get_pr
    calls = {"n": 0}
    def get_pr(number):
        calls["n"] += 1
        if calls["n"] == 3:
            raise IdentityError("GitHub 返回 HTTP 401")
        return real_get(number)
    monkeypatch.setattr(lane.gateway, "get_pr", get_pr)
    with pytest.raises(EffectPending):
        lane.migrate_stale(1810, 1)
    monkeypatch.setattr(lane.gateway, "get_pr", real_get)
    real_validate = module.validate_review
    def flip(*args, **kwargs):
        o = real_validate(*args, **kwargs)
        return module.ReviewOutcome(o.model, "BLOCK", o.session_id, o.reason) if o.model == module.MODELS[0] else o
    monkeypatch.setattr(module, "validate_review", flip)  # 模拟重验与原记录不一致 → recover_stale 早退
    sent_before = len(lane.gateway.sent)
    result = lane.migrate_stale(1810, 1)
    on_disk = json.loads((folder / "outcome.json").read_text())
    assert result["verdict"] == on_disk["verdict"] == "STALE", (result["verdict"], on_disk["verdict"], "publication" in on_disk)
    assert on_disk["recovery_refused"] == "重验结果与原记录不一致"
    assert "publication" not in on_disk
    assert len(lane.gateway.sent) == sent_before


def test_prompt_asks_for_standalone_diff_that_patch_read_accepts():
    """#1968：kimi 常把 diff 串在 cat/printf/--stat/--check 后面，守卫不认；提示词要求单独执行那条 diff，守卫不改。"""
    required = "git diff --no-ext-diff --no-textconv {merge_base} {head}"
    assert "先单独执行一条命令 " + required in module.PROMPT
    assert "不要接 &&、;、|" in module.PROMPT
    # 按提示词原样写出的那条命令（只替换两个 SHA，不加任何别的段）被现有 patch_read 判为读取
    command = required.format(merge_base=PR2018_MB, head=PR2018_HEAD)
    assert command in module.PROMPT.format(pr=1, base=PR2018_MB, merge_base=PR2018_MB, head=PR2018_HEAD, names="[]")
    patch = FrozenPatch.from_diff(PR2018_HEAD, PR2018_MB, PR2018_MB, PR2018_FROZEN)
    assert reads_candidate_patch(f"/bin/bash -lc '{command}'", PR2018_DIFF, patch)
    # 提示词劝阻的串接写法仍判未读（守卫行为不变）
    for chained in (f"cat SKILL.md && printf '--- DIFF ---' && {command}", f"{command} && git diff --check",
                    f"git diff --stat && {command}"):
        assert not reads_candidate_patch(f"/bin/bash -lc \"{chained}\"", PR2018_DIFF, patch)


# ---------------- Codex 额度耗尽时的临时组合（Kimi + Opus） ----------------

LEGACY_MODELS = ("gpt-6.1-sol", "claude-opus-5-5")
LEGACY_POLICY = "external-pr-v1"


def _contract(policy, models):
    return "sha256:" + hashlib.sha256(json.dumps([policy, models, module.PROMPT]).encode()).hexdigest()


def _use_contract(monkeypatch, models, policy):
    monkeypatch.setattr(module, "MODELS", models)
    monkeypatch.setattr(module, "POLICY", policy)
    monkeypatch.setattr(module, "REVIEW_CONTRACT", _contract(policy, models))


def test_fallback_pair_is_two_families_under_its_own_contract():
    assert MODELS == ("kimi-k3.1-pro", "claude-opus-5-5")
    assert len({model.split("-")[0] for model in MODELS}) == len(MODELS) == 2
    assert module.POLICY == "external-pr-v1-kimi" != LEGACY_POLICY
    assert module.REVIEW_CONTRACT == _contract(module.POLICY, MODELS) != _contract(LEGACY_POLICY, LEGACY_MODELS)


def test_pass_under_legacy_contract_is_not_reused_after_switch(lane, env, monkeypatch):
    current = (module.MODELS, module.POLICY)
    _use_contract(monkeypatch, LEGACY_MODELS, LEGACY_POLICY)
    first = lane.review_pr(1810)
    assert first["verdict"] == "PASS" and [r["model"] for r in first["reviews"]] == list(LEGACY_MODELS)
    _use_contract(monkeypatch, *current)
    _advance_main(lane, env)
    result = lane.review_pr(1810)
    assert "reused_from" not in result and [r["model"] for r in result["reviews"]] == list(MODELS)
    assert result["target"]["policy_version"] == "external-pr-v1-kimi"
    assert sorted((lane.state_root / "runs" / "launches").read_text().splitlines()[2:]) == sorted(MODELS)


@pytest.mark.parametrize("recorded_contract", [True, False])
def test_legacy_contract_stale_is_not_migrated(lane, monkeypatch, recorded_contract):
    current = (module.MODELS, module.POLICY)
    _use_contract(monkeypatch, LEGACY_MODELS, LEGACY_POLICY)
    folder = _legacy_auth_stale(lane)
    if not recorded_contract:  # 旧 controller 登记的 target 未记合同
        target = json.loads((folder / "target.json").read_text())
        target["review_contract"] = ""
        (folder / "target.json").write_text(json.dumps(target))
    _use_contract(monkeypatch, *current)
    git(lane.source, "commit", "--allow-empty", "-qm", "controller redeployed with fallback pair")
    sent = list(lane.gateway.sent)
    with pytest.raises(IdentityError, match="policy"):
        lane.migrate_stale(1810, 1)
    assert lane.gateway.sent == sent
    assert json.loads((folder / "outcome.json").read_text())["verdict"] == "STALE"


def test_block_left_by_retired_reviewer_still_vetoes_reuse(lane, env, monkeypatch):
    """换组合后，旧 run 里已退役 reviewer 留下的 BLOCK 证据仍算同补丁 BLOCK。"""
    current = (module.MODELS, module.POLICY)
    _use_contract(monkeypatch, LEGACY_MODELS, LEGACY_POLICY)
    _modes(lane, **{LEGACY_MODELS[0]: "BLOCK"})
    legacy = lane.review_pr(1810)
    _clear_modes(lane)
    folder = lane.state_root / "runs" / ReviewTarget(**legacy["target"]).key
    assert (folder / LEGACY_MODELS[0] / "receipt.json").exists()
    (folder / "outcome.json").write_text(json.dumps({**legacy, "verdict": "FAILED", "state": "error", "reviews": []}))
    _use_contract(monkeypatch, *current)
    assert lane.review_pr(1810, 2)["verdict"] == "PASS"
    _advance_main(lane, env)
    result = lane.review_pr(1810)
    assert "reused_from" not in result and [r["model"] for r in result["reviews"]] == list(MODELS)


@pytest.mark.parametrize("context", ["colima", None, "missing-context"])
def test_docker_context_at_admission_supervisor_and_recovery_boundaries(lane, monkeypatch, tmp_path, context):
    """真实子进程 + PATH 内假 docker：监督、准入、回收必须选同一 daemon，失败不改走默认。"""
    import os

    selected = context or "orbstack"
    if context is None:
        monkeypatch.delenv("DOCKER_CONTEXT", raising=False)
    else:
        monkeypatch.setenv("DOCKER_CONTEXT", context)
    for key in ("DOCKER_HOST", "DOCKER_CONFIG", "DOCKER_TLS_VERIFY", "DOCKER_CERT_PATH", "SECRET_TOKEN"):
        monkeypatch.setenv(key, "fixture-must-not-pass")
    monkeypatch.setenv("SANDCASTLE_MAIN_MODEL", "fixture-not-the-review-model")
    monkeypatch.setenv("CLIPROXY_LOCAL_KEY", "fixture-worker-only")
    monkeypatch.setenv("SANDCASTLE_APPARMOR_ABSENT", "accept")  # #2071：部署的 AppArmor 策略声明要到准入与监督子进程
    trace = tmp_path / "docker-calls.jsonl"
    binary = tmp_path / "bin"
    binary.mkdir()
    docker = binary / "docker"
    docker.write_text(f'''#!{sys.executable}
import json, os, sys
assert os.environ.get("DOCKER_CONTEXT") == {context!r}
assert not any(k in os.environ for k in ("DOCKER_HOST", "DOCKER_CONFIG", "DOCKER_TLS_VERIFY", "DOCKER_CERT_PATH", "SECRET_TOKEN", "SANDCASTLE_MAIN_MODEL"))
with open({str(trace)!r}, "a") as f:
    f.write(json.dumps({{"context": os.environ.get("DOCKER_CONTEXT", "orbstack"), "args": sys.argv[1:]}}) + "\\n")
if os.environ.get("DOCKER_CONTEXT") == "missing-context":
    sys.exit(7)
if sys.argv[1:4] == ["ps", "-a", "-q"]:
    print("a" * 64)
''')
    docker.chmod(0o700)
    monkeypatch.setenv("PATH", str(binary) + os.pathsep + os.environ["PATH"])
    # 绕过 conftest 的空 docker 替身，但只能命中上面的假可执行文件。
    lane.docker = real_docker_cli
    worker = tmp_path / "supervisor.py"
    worker.write_text(f'''
import json, os, runpy, subprocess, sys
from pathlib import Path
assert os.environ.get("DOCKER_CONTEXT") == {context!r}
assert not any(k in os.environ for k in ("DOCKER_HOST", "DOCKER_CONFIG", "DOCKER_TLS_VERIFY", "DOCKER_CERT_PATH", "SECRET_TOKEN", "SANDCASTLE_MAIN_MODEL"))
admission = sys.argv[1:] == ["--admission-only"]
assert os.environ.get("SANDCASTLE_APPARMOR_ABSENT") == "accept"
assert os.environ.get("CLIPROXY_LOCAL_KEY") == (None if admission else "fixture-worker-only")
if not admission:
    launch = json.loads((Path(sys.argv[-1]) / "launch.json").read_text())
    assert launch["model"] in {MODELS!r}
probe = subprocess.run(["docker", "info"], capture_output=True)
if probe.returncode:
    sys.exit(2)
runpy.run_path({lane.launcher[1]!r}, run_name="__main__")
''')
    lane.launcher = [sys.executable, str(worker)]
    controller = git(lane.source, "rev-parse", "HEAD")
    if context == "missing-context":
        with pytest.raises(module.ReviewEvidenceUnavailable, match="部署准入"):
            lane._deployment_admission(controller)
    else:
        assert lane._deployment_admission(controller) is not None
    result = lane.review_pr(1810)
    assert result["verdict"] == ("FAILED" if context == "missing-context" else "PASS")
    volume = module.REVIEW_VOLUME_PREFIX + str(uuid.uuid4())
    assert lane.remove_review_volume(volume) == (context != "missing-context")
    rows = [json.loads(line) for line in trace.read_text().splitlines()]
    assert {row["context"] for row in rows} == {selected}
    assert sum(row["args"] == ["info"] for row in rows) == 3  # 准入一次、两位监督各一次
    destructive = [row for row in rows if row["args"][0] == "rm" or row["args"][:2] == ["volume", "rm"]]
    assert bool(destructive) == (context != "missing-context")
    if destructive:
        assert [row["args"] for row in destructive] == [["rm", "-f", "a" * 64], ["volume", "rm", volume]]


@pytest.mark.parametrize("fault", ["no-directory", "no-target", "different-id", "no-outcome"])
def test_publish_only_requires_the_original_completed_run(lane, monkeypatch, fault):
    import shutil

    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    run_id = target.run_id
    if fault == "no-directory":
        shutil.rmtree(folder)
    elif fault == "no-target":
        (folder / "target.json").unlink()
    elif fault == "different-id":
        run_id = str(uuid.uuid4())
    monkeypatch.setattr(lane, "run_reviewers", lambda *_: pytest.fail("仅补发不得启动审查"))
    with pytest.raises(module.NeedsReconcile):
        lane.review_pr(1810, expected_head_sha=target.head_sha, expected_base_sha=target.base_sha,
                       expected_run_id=run_id, publish_only=True,
                       claim_resume=lambda: pytest.fail("未准入不得消费续跑权"))
    assert lane.gateway.sent == [] and not (folder / "outcome.json").exists()
    assert folder.exists() is (fault != "no-directory")


@pytest.mark.parametrize("field,value", [
    ("context", "DeepAgents/Review"),
    ("creator", {"login": "another[bot]", "type": "Bot"}),
    ("state", "failure"),
    ("target_url", "https://example.invalid/other"),
    ("description", "其他轮的 pending"),
    (None, None),
])
def test_bound_resume_checks_latest_pending_without_falling_back(lane, monkeypatch, field, value):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    publisher = StatusPublisher(lane.gateway, target, folder, lane.state_root / "status-locks")
    old = publisher.publish("pending")
    if field:
        lane.gateway.rows.append({**lane.gateway.rows[0], "id": old["id"] + 1, field: value})
    else:
        # Context 不同的最新状态不属于同一组，不能盖住本轮 pending。
        lane.gateway.rows.append({**lane.gateway.rows[0], "id": old["id"] + 1, "context": "unrelated"})
    kwargs = {"expected_head_sha": target.head_sha, "expected_base_sha": target.base_sha,
              "expected_run_id": target.run_id}
    if field:
        monkeypatch.setattr(lane, "run_reviewers", lambda *_: pytest.fail("被覆盖的 pending 不得派模型"))
        with pytest.raises(module.PublicationNeedsReconcile, match="状态已被覆盖"):
            lane.review_pr(1810, **kwargs, claim_resume=lambda: pytest.fail("不得认领"))
        assert lane.gateway.sent == ["pending"]
        assert lane.publication_needs_reconcile(asdict(target))
    else:
        assert lane.review_pr(1810, **kwargs)["publication"]["state"] == "success"
        assert lane.gateway.sent == ["pending", "success"]


@pytest.mark.parametrize("receipt", ["missing", "pending", "reconciled_not_applied", "wrong-run"])
def test_new_terminal_write_requires_own_confirmed_pending_receipt(lane, monkeypatch, receipt):
    monkeypatch.setitem(lane.gateway.repository, "allow_auto_merge", True)
    with pytest.raises(EffectPending, match="保留 PASS 待补发"):
        lane.review_pr(1810)
    monkeypatch.setitem(lane.gateway.repository, "allow_auto_merge", False)
    [row] = lane.status(1810)
    target = ReviewTarget(**row["target"])
    folder = lane.state_root / "runs" / target.key
    path = folder / "effects" / "status-pending.json"
    saved = json.loads(path.read_text())
    if receipt == "missing":
        path.unlink()
    elif receipt == "wrong-run":
        saved["what"]["target"]["run_id"] = str(uuid.uuid4())
        path.write_text(json.dumps(saved))
    else:
        path.write_text(json.dumps({**saved, "state": receipt}))
    # Even leaving the matching remote pending visible cannot replace the local receipt.
    with pytest.raises(module.PublicationNeedsReconcile, match="pending"):
        lane.review_pr(1810, expected_head_sha=target.head_sha, expected_base_sha=target.base_sha,
                       expected_run_id=target.run_id, publish_only=True,
                       claim_resume=lambda: pytest.fail("未取得发布准入不得认领"))
    assert lane.gateway.sent == ["pending"]
    assert not (folder / "effects" / "status-success.json").exists()
    assert lane.publication_needs_reconcile(row["target"])
    assert (folder / "pending-publication-reconcile.json").is_file()


def test_legacy_single_registration_can_read_back_existing_terminal_without_pending(lane):
    result = lane.review_pr(1810)
    target = ReviewTarget(**result["target"])
    folder = lane.state_root / "runs" / target.key
    lane._registration_path(1810).unlink()
    lane._waterline_path(1810).unlink()  # 全套原件模拟升级前的无序号登记，不是丢账事故。
    for path, field in [(folder / "target.json", ()), (folder / "outcome.json", ("target",)),
                        (folder / "effects" / "status-success.json", ("what", "target"))]:
        record = module._read(path)
        binding = record
        for key in field:
            binding = binding[key]
        binding.pop("registration_seq")
        binding.pop("prior_status_owner")
        module._save(path, record)
    _legacy_worker_records(folder)
    module._save(folder / "status-success-response.json",
                 {"run_id": target.run_id, "status_id": result["publication"]["id"]})
    (folder / "effects" / "status-pending.json").unlink()

    recovered = lane.review_pr(1810, expected_head_sha=target.head_sha, expected_base_sha=target.base_sha,
                               expected_run_id=target.run_id, publish_only=True,
                               claim_resume=lambda: pytest.fail("只读认回不得认领"))
    assert recovered["publication"] == result["publication"]
    assert lane.gateway.sent == ["pending", "success"]


def test_r59_baseline_published_terminal_can_reconcile_without_pending(lane):
    folder, result = _r59_baseline_run(lane)
    target = ReviewTarget(**result["target"])
    (folder / "effects" / "status-pending.json").unlink()
    before = _r59_bytes(folder)

    assert lane.review_pr(1810, expected_head_sha=target.head_sha, expected_base_sha=target.base_sha,
                          expected_run_id=target.run_id, publish_only=True,
                          claim_resume=lambda: pytest.fail("只读对账不得认领")) == result
    assert _r59_bytes(folder) == before and lane.gateway.sent == ["pending", "success"]


@pytest.mark.parametrize("contexts", [
    ("deepagents/review",),
    ("DeepAgents/ReView", "DEEPAGENTS/REVIEW"),
    ("other/check",),
])
def test_success_requires_direct_pending_predecessor_across_pages(lane, monkeypatch, contexts):
    monkeypatch.setitem(module.STATUS_PAGE_PARAMS, "per_page", 1)
    gateway = lane.gateway
    head = gateway.pr["head"]["sha"]
    endpoint = f"/repos/{module.REPOSITORY}/commits/{head}/statuses"
    read_pulls, statuses = gateway.client._send, gateway.statuses
    injected_ids, post_pages = [], []

    def read_page(method, path, token, *, params=None):
        if path == endpoint:
            page = params["page"]
            # 每页一条，写后的第一页只有本轮 success，覆盖写只能在后续页发现。
            rows = statuses(head)
            if gateway.sent[-1:] == ["success"]:
                post_pages.append(page)
            link = f'<https://api.github.com{endpoint}?page={page + 1}>; rel="next"'
            return httpx.Response(200, json=rows[page - 1:page], headers={"Link": link} if page < len(rows) else {})
        if path.endswith("/pulls") and gateway.sent == ["pending"] and not injected_ids:
            for context in contexts:
                status_id = len(gateway.rows) + 1
                gateway.rows.insert(0, {**gateway.rows[0], "id": status_id, "context": context, "state": "failure",
                                        "description": "foreign", "creator": {"login": "another-app[bot]", "type": "Bot"}})
                injected_ids.append(status_id)
        return read_pulls(method, path, token, params=params)

    gateway.repo = module.REPOSITORY
    monkeypatch.setattr(gateway.client, "_send", read_page)
    monkeypatch.setattr(gateway, "statuses", lambda sha: ReviewGateway.statuses(gateway, sha))
    if contexts == ("other/check",):
        assert lane.review_pr(1810)["publication"]["id"] == gateway.rows[0]["id"]
    else:
        with pytest.raises(module.PublicationNeedsReconcile, match="直接前驱"):
            lane.review_pr(1810)
        [row] = lane.status(1810)
        target = ReviewTarget(**row["target"])
        mark = module._read(lane.state_root / "runs" / target.key / "pending-publication-reconcile.json")
        assert (mark["run_id"], mark["pending_status_id"], mark["status_id"]) == (
            target.run_id, 1, gateway.rows[0]["id"])
        assert mark["intervening_status_ids"] == injected_ids and mark["predecessor_status_id"] == injected_ids[-1]
        assert lane.publication_needs_reconcile(row["target"]) and "publication" not in row["outcome"]
        with pytest.raises(module.PublicationNeedsReconcile, match="写后复核已失败"):
            lane.review_pr(1810)
    assert post_pages[:len(gateway.rows)] == list(range(1, len(gateway.rows) + 1))
    assert gateway.sent == ["pending", "success"]


def test_success_does_not_claim_a_newer_duplicate_of_post_response(lane, monkeypatch):
    gateway = lane.gateway

    def duplicate():
        if gateway.sent[-1] == "success":
            gateway.rows.insert(0, {**gateway.rows[0], "id": 3})

    monkeypatch.setattr(gateway, "after_write", duplicate)
    with pytest.raises(module.PublicationNeedsReconcile, match="success 仍是最新"):
        lane.review_pr(1810)
    [row] = lane.status(1810)
    target = ReviewTarget(**row["target"])
    mark = module._read(lane.state_root / "runs" / target.key / "pending-publication-reconcile.json")
    assert (mark["status_id"], mark["latest_status_id"]) == (2, 3)
    assert "publication" not in row["outcome"]


def test_success_resume_keeps_response_id_when_initial_readback_was_unavailable(lane, monkeypatch):
    gateway = lane.gateway
    read = gateway.statuses

    def unreadable_after_success(sha):
        if gateway.sent[-1:] == ["success"]:
            raise IdentityError("write returned, readback unavailable")
        return read(sha)

    with monkeypatch.context() as fault:
        fault.setattr(gateway, "statuses", unreadable_after_success)
        with pytest.raises(IdentityError, match="readback unavailable"):
            lane.review_pr(1810)
    [row] = lane.status(1810)
    target = ReviewTarget(**row["target"])
    folder = lane.state_root / "runs" / target.key
    assert module._read(folder / "status-success-response.json") == {
        "run_id": target.run_id, "status_id": 2, "target": asdict(target),
        "publisher": {"app_id": 5486877, "creator": gateway.bot},
    }
    with pytest.raises(EffectPending, match="不能对账为未生效"):
        lane.reconcile(target.run_id, "重复发送不应获准")
    gateway.rows.insert(0, {**gateway.rows[0], "id": 3})
    with pytest.raises(module.PublicationNeedsReconcile, match="success 仍是最新"):
        lane.review_pr(1810)
    path = folder / "pending-publication-reconcile.json"
    raw = path.read_bytes()
    assert (module._read(path)["status_id"], module._read(path)["latest_status_id"]) == (2, 3)
    monkeypatch.setattr(gateway, "statuses", lambda sha: pytest.fail("已标记写后失败，不再读回"))
    with pytest.raises(module.PublicationNeedsReconcile, match="写后复核已失败"):
        lane.review_pr(1810)
    assert path.read_bytes() == raw and gateway.sent == ["pending", "success"]


def _track_fsync(monkeypatch):
    calls = []
    real_fsync = os.fsync

    def record(fd):
        info = os.fstat(fd)
        calls.append((info.st_dev, info.st_ino))
        real_fsync(fd)

    monkeypatch.setattr(module.os, "fsync", record)
    return calls


def _inode(path):
    info = path.stat()
    return info.st_dev, info.st_ino


def test_save_syncs_new_directory_entries_and_final_rename(tmp_path, monkeypatch):
    calls = _track_fsync(monkeypatch)
    file = tmp_path / "new" / "nested" / "record.json"
    module._save(file, {"value": 1})
    assert calls == [_inode(tmp_path), _inode(file.parent.parent), _inode(file), _inode(file.parent)]
    assert json.loads(file.read_bytes()) == {"value": 1}


def test_registration_syncs_ledger_before_run_directory_failure_and_never_reuses_slot(lane, monkeypatch):
    calls = _track_fsync(monkeypatch)
    mkdir = module._mkdir_durable
    ledger = lane._registration_path(1810)

    def interrupted(path):
        if path.parent == lane.state_root / "runs":
            assert not path.exists()
            ledger_sync = [_inode(ledger), _inode(ledger.parent)]
            assert any(calls[i:i + 2] == ledger_sync for i in range(len(calls) - 1))
            assert module._read(ledger)["reservations"][0]["registration_seq"] == 1
            assert module._read(ledger)["commits"] == []
            raise OSError("injected run mkdir failure")
        return mkdir(path)

    with monkeypatch.context() as fault:
        fault.setattr(module, "_mkdir_durable", interrupted)
        with pytest.raises(OSError, match="run mkdir"):
            lane.target(1810, 1)
    assert lane.status(1810) == [] and not lane.gateway.sent
    assert (lane.state_root / "runs").is_dir() and not list((lane.state_root / "runs").iterdir())
    assert _inode(lane.state_root) in calls
    restarted = ExternalReview(lane.gateway, state_root=lane.state_root, checkout_root=lane.checkout_root, source=lane.source)
    target = restarted.target(1810, 1)
    path = restarted.state_root / "runs" / target.key / "target.json"
    assert target.registration_seq == 2
    anchor = restarted._waterline_path(1810)
    assert calls[-13:] == [_inode(restarted.state_root), _inode(path.parent.parent), _inode(path), _inode(path.parent),
                           _inode(path.parent.parent), _inode(path.with_name("before-first-pending.json")), _inode(path.parent),
                           _inode(restarted.state_root.parent), _inode(restarted.state_root), _inode(anchor),
                           _inode(anchor.parent), _inode(ledger), _inode(ledger.parent)]
    assert module._read(ledger)["commits"] == [module._registration_commit(asdict(target), path.read_bytes())]
    assert restarted.registration_status(1810)[1] == {target.run_id: 2}
    assert restarted.target(1810, 2).registration_seq == 3


@pytest.mark.parametrize("ledger_format", ["committed", "reserved", "no-ledger"])
def test_lost_target_with_block_receipt_never_reuses_previous_pass(lane, env, ledger_format):
    first = lane.review_pr(1810)
    second = lane.target(1810, 2)
    worker = lane.state_root / "runs" / second.key / MODELS[0]
    worker.mkdir()
    module._save(worker / "receipt.json", {"result": {"status": "blocked", "summary": "VERDICT: BLOCK"}})
    ledger = lane._registration_path(1810)
    if ledger_format == "reserved":
        record = module._read(ledger)
        record["commits"].pop()
        module._save(ledger, record)
    elif ledger_format == "no-ledger":
        ledger.unlink()
    (worker.parent / "target.json").unlink()
    _advance_main(lane, env)
    target = lane._frozen(module.load_target(lane.gateway, 1810), 1)
    assert target.patch_id == first["target"]["patch_id"]
    with pytest.raises(module.NeedsReconcile):
        lane.reuse_source(target)
    with pytest.raises(module.NeedsReconcile):
        lane.review_pr(1810)
    assert lane.gateway.sent == ["pending", "success"]


@pytest.mark.parametrize("damage", ["invalid-json", "digest-mismatch", "missing-commit", "old-ledger-gap"])
def test_committed_target_needs_exact_original(lane, damage):
    target = lane.target(1810, 1)
    path = lane.state_root / "runs" / target.key / "target.json"
    ledger = lane._registration_path(1810)
    if damage == "invalid-json":
        path.write_text("{")
    elif damage == "digest-mismatch":
        path.write_bytes(path.read_bytes() + b"\n")
    elif damage == "missing-commit":
        record = module._read(ledger)
        record["commits"].clear()
        module._save(ledger, record)
    elif damage == "old-ledger-gap":
        old = {k: getattr(target, k) for k in ("repository_id", "pr_number", "run_id", "registration_seq", "patch_id")}
        module._save(ledger, {"legacy_seal": None, "reservations": [old]})
        path.unlink()
    with pytest.raises(module.NeedsReconcile):
        lane.registration_status(1810)
    assert lane.gateway.sent == []


def test_complete_single_phase_ledger_migrates_without_rewriting_original(lane):
    first = lane.target(1810, 1)
    path = lane.state_root / "runs" / first.key / "target.json"
    original = path.read_bytes()
    ledger = lane._registration_path(1810)
    lane._waterline_path(1810).unlink()  # 单阶段原格式没有独立水位。
    module._save(ledger, {"legacy_seal": None, "reservations": [module._single_phase_reservation(asdict(first))]})
    assert lane.registration_status(1810)[1] == {first.run_id: 1}
    second = lane.target(1810, 2)
    assert path.read_bytes() == original
    assert module._read(ledger)["commits"][0] == module._registration_commit(asdict(first), original)
    assert lane.registration_status(1810)[1] == {first.run_id: 1, second.run_id: 2}


@pytest.mark.parametrize("damage", ["missing", "empty", "broken"])
def test_r42_lost_ledger_does_not_reconstruct_from_surviving_sequence(lane, monkeypatch, damage):
    first = lane.target(1810, 1)
    mkdir = module._mkdir_durable

    def interrupt_run_creation(path):
        if path.parent == lane.state_root / "runs":
            raise OSError("run mkdir interrupted")
        return mkdir(path)

    with monkeypatch.context() as fault:
        fault.setattr(module, "_mkdir_durable", interrupt_run_creation)
        with pytest.raises(OSError, match="run mkdir interrupted"):
            lane.target(1810, 2)
    path = lane._registration_path(1810)
    assert [v["registration_seq"] for v in module._read(path)["reservations"]] == [1, 2]
    if damage == "missing":
        path.unlink()
    else:
        path.write_text("" if damage == "empty" else "{")
    before = path.read_bytes() if path.exists() else None
    with pytest.raises(module.NeedsReconcile):
        lane.review_pr(1810, 2)
    with pytest.raises(module.NeedsReconcile):
        lane.registration_status(1810)
    with pytest.raises(module.NeedsReconcile):
        lane.would_reuse(module.load_target(lane.gateway, 1810))
    assert (path.read_bytes() if path.exists() else None) == before
    assert [p.name for p in (lane.state_root / "runs").iterdir()] == [first.key]
    assert not lane.gateway.sent


def _r42_registration_crash(lane, monkeypatch):
    first = lane.target(1810, 1)
    assert first.registration_seq == 1
    save = lane._save_registration
    crashed = []

    def crash(number, registration, *, reserve=False):
        if len(registration.commits) == 2:
            crashed.append(registration.commits[-1])
            raise KeyboardInterrupt("target durable, commit absent")
        save(number, registration, reserve=reserve)

    with monkeypatch.context() as fault:
        fault.setattr(lane, "_save_registration", crash)
        with pytest.raises(KeyboardInterrupt, match="target durable"):
            lane.review_pr(1810, 2)
    ledger = lane._registration_path(1810)
    new = module._read(ledger)["reservations"][1]["target"]
    target = ReviewTarget(**new)
    path = lane.state_root / "runs" / target.key / "target.json"
    assert crashed == [module._registration_commit(new, path.read_bytes())]
    assert [entry["run_id"] for entry in module._read(ledger)["commits"]] == [first.run_id]
    return first, target, ledger, path, crashed[0]


def test_r42_reconcile_commits_exact_durable_target_and_resumes(lane, monkeypatch):
    first, target, ledger, path, commit = _r42_registration_crash(lane, monkeypatch)
    raw = path.read_bytes()
    for action in (
        lambda: lane.registration_status(1810),
        lambda: lane.reuse_source(target),
        lambda: lane.review_pr(1810, 2),
        lambda: lane.review_pr(1810, 2, expected_head_sha=target.head_sha,
                               expected_base_sha=target.base_sha, expected_run_id=target.run_id),
    ):
        with pytest.raises(module.NeedsReconcile):
            action()
    offline = ExternalReview(None, state_root=lane.state_root)
    with pytest.raises(module.NeedsReconcile, match="--private-key"):
        offline.reconcile(target.run_id, "未发送")
    result = lane.reconcile(target.run_id, "核对本轮未发送")
    assert result == {"action": "registration-committed", **commit}
    assert path.read_bytes() == raw and module._read(ledger)["commits"][-1] == commit
    assert lane.registration_status(1810)[1] == {first.run_id: 1, target.run_id: 2}
    assert not lane.gateway.sent
    assert lane.review_pr(1810, 2)["run_id"] == target.run_id
    assert lane.gateway.sent == ["pending", "success"]


@pytest.mark.parametrize("damage", ["unreserved", "compact", "wrong-fields", "conflicting-commit",
                                    "prior-target-missing", "local-effect", "head-owner", "remote-effect", "unreadable"])
def test_r42_reconcile_quarantines_unproven_registration(lane, monkeypatch, damage):
    first, target, ledger, path, commit = _r42_registration_crash(lane, monkeypatch)
    saved = module._read(ledger)
    if damage == "unreserved":
        saved["reservations"].pop()
    elif damage == "compact":
        saved["reservations"][-1].pop("target")
    elif damage == "wrong-fields":
        module._save(path, {**asdict(target), "controller_code_head": "f" * 40})
    elif damage == "conflicting-commit":
        saved["commits"].append({**commit, "target_digest": "sha256:" + "f" * 64})
    elif damage == "prior-target-missing":
        (path.parents[1] / first.key / path.name).unlink()
    elif damage == "local-effect":
        module._save(path.parent / "effects" / "status-pending.json", {})
    elif damage == "head-owner":
        with module.head_status(lane.state_root / "status-locks", target.repository_id, target.head_sha) as owner:
            owner.take(target.run_id, asdict(target))
    elif damage == "remote-effect":
        lane.gateway.set_status(target.head_sha, CONTEXT, "pending", module._status_description(target, "pending"))
    elif damage == "unreadable":
        def unreadable(_sha):
            raise IdentityError("远端不可读")
        monkeypatch.setattr(lane.gateway, "statuses", unreadable)
    module._save(ledger, saved)
    initial = ledger.read_bytes(), list(lane.gateway.sent)
    with pytest.raises(module.NeedsReconcile):
        lane.reconcile(target.run_id, "尝试核实")
    assert (ledger.read_bytes(), lane.gateway.sent) == initial
    with pytest.raises(module.NeedsReconcile):
        lane.registration_status(1810)


@pytest.mark.parametrize("proof", ["same-app", "other-app", "missing-identity", "remote-creator",
                                  "remote-app-id", "remote-status-missing", "remote-unreadable"])
def test_r42_reuse_requires_same_app_and_exact_original_status(lane, env, monkeypatch, proof):
    first = lane.review_pr(1810)
    old = ReviewTarget(**first["target"])
    row = next(r for r in lane.gateway.rows if r["id"] == first["publication"]["id"])
    row["app_id"] = 5486877
    if proof == "other-app":
        lane.gateway.client.identity.app_id = 5664795
        lane.gateway.bot = "newchanlun-review-gate[bot]"
    elif proof == "missing-identity":
        path = lane.state_root / "runs" / old.key / "status-success-response.json"
        module._save(path, {"run_id": old.run_id, "status_id": row["id"]})
    elif proof == "remote-creator":
        row["creator"] = {"login": "newchanlun-review-gate[bot]", "type": "Bot"}
    elif proof == "remote-app-id":
        row["app_id"] = 5664795
    elif proof == "remote-status-missing":
        lane.gateway.rows.remove(row)
    elif proof == "remote-unreadable":
        statuses = lane.gateway.statuses

        def read(sha):
            if sha == old.head_sha:
                raise IdentityError("旧 head 认证失败")
            return statuses(sha)

        monkeypatch.setattr(lane.gateway, "statuses", read)

    _advance_main(lane, env)
    result = lane.review_pr(1810)
    assert result["verdict"] == "PASS"
    if proof == "same-app":
        assert result["reused_from"]["run_id"] == old.run_id
        assert not result["reviews"]
    else:
        assert "reused_from" not in result
        assert [r["model"] for r in result["reviews"]] == list(MODELS)
    assert lane.gateway.sent == ["pending", "success", "pending", "success"]


@pytest.mark.parametrize("artifact", ["outcome", "receipt", "launch", "journal", "response"])
def test_r42_reuse_rejects_mixed_or_unbound_artifacts(lane, env, monkeypatch, artifact):
    first = lane.review_pr(1810)
    old = ReviewTarget(**first["target"])
    folder = lane.state_root / "runs" / old.key
    if artifact == "outcome":
        _advance_main(lane, env)
        # 同库另一 PR 的 B 轮获真实双审；其完整原件和远端状态均存在，但不属于 A 的登记。
        with monkeypatch.context() as other:
            other.setitem(lane.gateway.pr, "number", 1811)
            other.setattr(lane.gateway, "get_pr", lambda number: copy.deepcopy(lane.gateway.pr))
            second = lane.review_pr(1811)
        assert second["reviews"]
        module._save(folder / "outcome.json", second)
    else:
        paths = {"receipt": folder / MODELS[0] / "receipt.json", "launch": folder / MODELS[1] / "launch.json",
                 "journal": folder / "effects" / "status-success.json",
                 "response": folder / "status-success-response.json"}
        path = paths[artifact]
        record = module._read(path)
        binding = record["what"] if artifact == "journal" else record
        binding["target"]["merge_base_sha"] = "f" * 40
        module._save(path, record)
    _advance_main(lane, env)
    result = lane.review_pr(1810)
    assert result["verdict"] == "PASS" and "reused_from" not in result
    assert [r["model"] for r in result["reviews"]] == list(MODELS)


def test_r42_status_pagination_detects_drift_before_context_filter(lane, monkeypatch):
    result = lane.review_pr(1810)
    target = ReviewTarget(**result["target"])
    gateway = lane.gateway
    endpoint = f"/repos/{module.REPOSITORY}/commits/{target.head_sha}/statuses"
    prior = gateway.statuses(target.head_sha)
    other = {"id": 100, "context": "ci-ok", "state": "success"}
    history = [*prior, *[{**other, "id": i} for i in range(3, 100)], other]
    pages = []

    def send(method, path, token, *, params):
        assert (method, path, token) == ("GET", endpoint, "fixture")
        page = params["page"]
        pages.append(page)
        if page == 1:
            first = history[:100]
            assert first[-1] == other
            history.insert(0, {**prior[0], "id": 101, "state": "failure"})
            return httpx.Response(200, json=first, headers={
                "Link": f'<https://api.github.com{endpoint}?per_page=100&page=2>; rel="next last"'})
        assert page == 2 and history[100:] == [other]
        return httpx.Response(200, json=history[100:])

    gateway.repo = module.REPOSITORY
    monkeypatch.setattr(gateway.client, "_send", send)
    monkeypatch.setattr(gateway, "statuses", lambda sha: ReviewGateway.statuses(gateway, sha))
    with pytest.raises(module.PublicationNeedsReconcile, match="重复 ID"):
        lane.review_pr(1810)
    assert pages == [1, 2] and gateway.sent == ["pending", "success"]


@pytest.mark.parametrize("entry", ["manual", "publish-only", "bound-review"])
@pytest.mark.parametrize("substitution", ["foreign-outcome", "relabelled-reviews"])
def test_r43_recovered_pass_requires_local_evidence(lane, entry, substitution):
    foreign = lane.review_pr(1810, 1)
    current = lane.target(1810, 2)
    folder = lane.state_root / "runs" / current.key
    StatusPublisher(lane.gateway, current, folder, lane.state_root / "status-locks").publish("pending")
    foreign.pop("publication")
    if substitution == "relabelled-reviews":
        foreign.update(run_id=current.run_id, target=asdict(current))
    module._save(folder / "outcome.json", foreign)
    sent = lane.gateway.sent[:]
    kwargs = {} if entry == "manual" else dict(expected_head_sha=current.head_sha,
        expected_base_sha=current.base_sha, expected_run_id=current.run_id, publish_only=entry == "publish-only")
    with pytest.raises(module.OutcomeNeedsReconcile):
        lane.review_pr(1810, 2, **kwargs)
    assert module._read(folder / "outcome-reconcile.json")["run_id"] == current.run_id
    assert lane.publication_needs_reconcile(asdict(current))
    assert lane.gateway.sent == sent and not (folder / "effects" / "status-success.json").exists()


@pytest.mark.parametrize("loss", ["none", "anchor", "competitor-outcome"])
def test_r43_reuse_freezes_locked_waterline_and_stale_competitor(lane, env, monkeypatch, loss):
    older = lane.target(1810, 1)
    with monkeypatch.context() as fault:
        def stale(_self):
            raise Stale("PR 在 pending 前漂移")
        fault.setattr(StatusPublisher, "check_current", stale)
        assert lane.review_pr(1810)["verdict"] == "STALE"
    stale_path = lane.state_root / "runs" / older.key / "outcome.json"
    _seal_stale_history(lane, stale_path.parent)
    assert not lane.gateway.sent
    _advance_main(lane, env)
    assert lane.review_pr(1810)["verdict"] == "PASS"
    _advance_main(lane, env)

    if loss == "anchor":
        # 升级前的完整双阶段账，没有独立水位，不能作为沿用依据。
        ledger_path = lane._registration_path(1810)
        ledger = module._read(ledger_path)
        del ledger["waterline"]
        module._save(ledger_path, ledger)
        lane._waterline_path(1810).unlink()
    target = lane.target(1810, 1)
    assert target.reuse_planned is (loss != "anchor")
    if loss == "competitor-outcome":
        stale_path.unlink()  # 已登记、原先证成可沿用，锁内重验时无法再证明旧轮完结。
    folder = lane.state_root / "runs" / target.key
    calls = _track_fsync(monkeypatch)
    send = lane.gateway.set_status
    checked = []

    def inspect_send(sha, context, state, description):
        if state == "success" and loss == "none":
            with open(lane.state_root / "pr-locks" / "p1810.lock", "rb+") as lock:
                with pytest.raises(BlockingIOError):
                    module.fcntl.flock(lock, module.fcntl.LOCK_EX | module.fcntl.LOCK_NB)
            outcome_path = folder / "outcome.json"
            proof = module._read(outcome_path)["registration_evidence"]
            assert proof["run_id"] == target.run_id and proof["max_reserved_seq"] == target.registration_seq == 3
            assert proof["ledger_digest"] == module._evidence_digest(lane._registration(1810).ledger())
            assert proof["latest_run_id"] == target.run_id
            entry = next(row for row in proof["entries"] if row["run_id"] == older.run_id)
            assert entry == {"registration_seq": 1, "run_id": older.run_id, "patch_id": target.patch_id,
                "head_sha": older.head_sha, "completion": "STALE", "publication": None, "receipts": {},
                "outcome_digest": module._evidence_digest(module._read(stale_path)),
                "status_history_seal_digest": module._evidence_digest(
                    module._read(stale_path.with_name("status-history-seal.json")))}
            assert any(calls[i:i + 2] == [_inode(outcome_path), _inode(folder)] for i in range(len(calls) - 1))
            checked.append(True)
        return send(sha, context, state, description)

    monkeypatch.setattr(lane.gateway, "set_status", inspect_send)
    result = lane.review_pr(1810)
    assert result["verdict"] == "PASS"
    assert ("reused_from" in result, bool(checked)) == (loss == "none", loss == "none")
    assert len(result["reviews"]) == (0 if loss == "none" else 2)


@pytest.mark.parametrize("cut", ["before-probe", "during-admission", "response-only", "unreadable"])
def test_r45_lost_reuse_intent_does_not_adopt_or_replace_evidence(lane, env, monkeypatch, cut):
    folder = _interrupt_before_reuse_success(lane, env, monkeypatch)
    path = folder / "outcome.json"
    saved = module._read(path)
    target = ReviewTarget(**saved["target"])
    reused = saved["reused_from"]["run_id"]
    journal = folder / "effects" / "status-success.json"
    response = folder / "status-success-response.json"

    def terminal():
        return lane.gateway.set_status(target.head_sha, CONTEXT, "success",
                                       module._status_description(target, "success", reused))

    if cut == "before-probe":
        terminal()
    elif cut == "during-admission":
        real = lane.reuse_admission

        def admit(target, source):
            outcome = real(target, source)
            terminal()  # 首次预检后才读得到既有写入。
            return outcome

        monkeypatch.setattr(lane, "reuse_admission", admit)
    elif cut == "response-only":
        module._save(response, module._success_receipt(target, 80, module._publisher(lane.gateway)))
    else:
        monkeypatch.setattr(lane.gateway, "statuses", lambda sha: (_ for _ in ()).throw(IdentityError("暂不可读")))

    before = path.read_bytes()
    sent = lane.gateway.sent.count("success")
    with pytest.raises(module.PublicationNeedsReconcile, match="须对账"):
        lane.review_pr(1810, expected_head_sha=target.head_sha, expected_base_sha=target.base_sha,
                       expected_run_id=target.run_id, publish_only=True)
    assert lane.gateway.sent.count("success") == sent + (cut == "during-admission")
    assert path.read_bytes() == before and not journal.exists()
    assert lane.publication_needs_reconcile(asdict(target))


def test_r45_missing_original_reuse_journal_after_actual_success(lane, env, monkeypatch):
    lane.review_pr(1810)
    _advance_main(lane, env)

    def crash():
        if lane.gateway.sent[-1] == "success":
            raise KeyboardInterrupt

    lane.gateway.after_write = crash
    with pytest.raises(KeyboardInterrupt):
        lane.review_pr(1810)
    lane.gateway.after_write = None
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    path = folder / "outcome.json"
    saved = module._read(path)
    journal = folder / "effects" / "status-success.json"
    assert "publication" not in saved and module._read(journal)["state"] == "pending"
    assert lane.gateway.statuses(target.head_sha)[0]["state"] == "success"
    journal.unlink()
    sent = list(lane.gateway.sent)

    save = module._save

    def interrupt(path, record):
        if path.name == "target.json":
            raise KeyboardInterrupt  # 新预留留在账中；如果重新枚举，水位已不同。
        save(path, record)

    with monkeypatch.context() as cut:
        cut.setattr(module, "_save", interrupt)
        with pytest.raises(KeyboardInterrupt):
            lane.target(1810, 2)
    assert module._read(lane._waterline_path(1810))["max_reserved_seq"] > saved["registration_evidence"]["max_reserved_seq"]

    with pytest.raises(module.PublicationNeedsReconcile, match="缺原沿用发送意图"):
        lane.review_pr(1810)
    assert not journal.exists() and module._read(path) == saved
    assert lane.gateway.sent == sent


def test_r45_proven_unsent_reuse_can_still_publish(lane, env, monkeypatch):
    folder = _interrupt_before_reuse_success(lane, env, monkeypatch)
    saved = module._read(folder / "outcome.json")
    result = lane.review_pr(1810)
    assert result["run_id"] == saved["run_id"]
    assert result["publication"]["state"] == "success" and result["reviews"] == []
    assert lane.gateway.sent == ["pending", "success"] * 2


@pytest.mark.parametrize(("state", "mode"), [("success", None), ("failure", "BLOCK"), ("error", "failed")])
def test_r47_direct_terminal_without_intent_or_response_is_quarantined(lane, monkeypatch, state, mode):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    if mode is not None:
        (folder.parent / "fake-mode").write_text(mode)
    path = folder / "outcome.json"
    effect = folder / "effects" / f"status-{state}.json"
    response = folder / "status-success-response.json"
    read_statuses = lane.gateway.statuses

    def interrupt_readback(sha):
        if lane.gateway.sent[-1:] == [state]:
            raise KeyboardInterrupt
        return read_statuses(sha)

    with monkeypatch.context() as crash:
        crash.setattr(lane.gateway, "statuses", interrupt_readback)
        with pytest.raises(KeyboardInterrupt):
            lane.review_pr(1810)
    before = path.read_bytes()
    assert "publication" not in module._read(path)
    assert module._read(effect)["state"] == "pending"
    assert response.exists() == (state == "success")
    effect.unlink()
    response.unlink(missing_ok=True)
    assert read_statuses(target.head_sha)[0]["state"] == state
    resume = dict(expected_head_sha=target.head_sha, expected_base_sha=target.base_sha,
                  expected_run_id=target.run_id, publish_only=True)

    for _ in range(2):
        with pytest.raises(module.PublicationNeedsReconcile, match="须对账"):
            lane.review_pr(1810, **resume)
    assert lane.publication_needs_reconcile(asdict(target))
    assert module._read(folder / "pending-publication-reconcile.json")["effect"] == f"status-{state}"
    assert path.read_bytes() == before and not effect.exists() and not response.exists()
    assert lane.gateway.sent == ["pending", state]


@pytest.mark.parametrize("entry", ["initial", "resume"])
@pytest.mark.parametrize("damage", ["pr_number", "target", "model"])
def test_r45_direct_aggregate_requires_both_worker_bindings(lane, monkeypatch, entry, damage):
    current = lane.target(1810, 1)
    folder = lane.state_root / "runs" / current.key
    worker = folder / MODELS[0]
    save = module._save

    def corrupt(record):
        if damage == "pr_number":
            return {**record, "pr_number": 1811}
        if damage == "target":
            return {**record, "target": {**record["target"], "pr_number": 1811}}
        return {**record, "model": MODELS[1]}

    if entry == "initial":
        def corrupt_launch(path, record):
            save(path, corrupt(record) if path == worker / "launch.json" else record)

        monkeypatch.setattr(module, "_save", corrupt_launch)
    else:
        def crash(path, record):
            if path == folder / "outcome.json":
                raise KeyboardInterrupt
            save(path, record)

        with monkeypatch.context() as cut:
            cut.setattr(module, "_save", crash)
            with pytest.raises(KeyboardInterrupt):
                lane.review_pr(1810)
        assert all((folder / model / "receipt.json").exists() for model in MODELS)
        path = worker / ("launch.json" if damage == "model" else "receipt.json")
        save(path, corrupt(module._read(path)))

    with pytest.raises(module.OutcomeNeedsReconcile, match="绑定不符"):
        lane.review_pr(1810)
    assert lane.gateway.sent == ["pending"]
    assert not (folder / "outcome.json").exists()
    assert module._read(folder / "outcome-reconcile.json")["run_id"] == current.run_id
    assert lane.status(1810)[0]["needs_reconcile"]


@pytest.mark.parametrize("trace", ["none", "publication", "intent-success", "intent-failure", "response"])
def test_r45_earlier_same_patch_stale_requires_zero_terminal_traces(lane, env, trace):
    stale = _legacy_auth_stale(lane)
    path = stale / "outcome.json"
    outcome = module._read(path)
    assert outcome["verdict"] == "STALE" and "publication" not in outcome
    _seal_stale_history(lane, stale)
    if trace == "publication":
        module._save(path, {**outcome, "publication": {"state": "success", "id": 4}})
    elif trace.startswith("intent-"):
        state = trace.removeprefix("intent-")
        module._save(stale / "effects" / f"status-{state}.json",
                     {"state": "pending", "what": {"target": outcome["target"], "state": state}})
    elif trace == "response":
        module._save(stale / "status-success-response.json", {"run_id": outcome["run_id"], "status_id": 4})

    _advance_main(lane, env)
    original = lane.review_pr(1810)
    assert original["verdict"] == "PASS" and len(original["reviews"]) == 2
    _advance_main(lane, env)
    result = lane.review_pr(1810)
    if trace == "none":
        assert result["reused_from"]["run_id"] == original["run_id"]
    else:
        assert "reused_from" not in result and len(result["reviews"]) == 2


def test_r45_readonly_legacy_waterline_and_upgrade_require_complete_history(lane):
    first = lane.target(1810, 1)
    ledger_path = lane._registration_path(1810)
    anchor = lane._waterline_path(1810)
    ledger = module._read(ledger_path)
    ledger["waterline"] = lane._waterline(1810, ledger["reservations"])
    module._save(anchor, ledger["waterline"])
    module._save(ledger_path, ledger)
    assert lane.status(1810)[0]["target"]["run_id"] == first.run_id
    assert module._read(anchor) == ledger["waterline"]

    lane.target(1810, 2)
    upgraded = module._read(anchor)
    assert upgraded["committed_count"] == 2
    ledger = module._read(ledger_path)
    assert ledger["waterline"] == upgraded

    # 旧格式有空号时，不能证明该号从未提交。
    ledger["waterline"] = lane._waterline(1810, ledger["reservations"])
    lost = ReviewTarget(**ledger["reservations"][-1]["target"])
    (lane.state_root / "runs" / lost.key / "target.json").unlink()
    ledger["commits"].pop()
    module._save(anchor, ledger["waterline"])
    module._save(ledger_path, ledger)
    with pytest.raises(module.NeedsReconcile):
        lane.status(1810)


def test_r45_registration_commit_anchor_ahead_requires_explicit_reconcile(lane, monkeypatch):
    first = lane.target(1810, 1)
    ledger = lane._registration_path(1810)
    anchor = lane._waterline_path(1810)
    save = module._save

    def interrupt(path, record):
        if path == ledger and len(record["commits"]) == 2:
            assert module._read(anchor)["committed_count"] == 2
            raise KeyboardInterrupt
        save(path, record)

    with monkeypatch.context() as cut:
        cut.setattr(module, "_save", interrupt)
        with pytest.raises(KeyboardInterrupt):
            lane.target(1810, 2)
    before = module._read(anchor)
    last = module._read(ledger)["reservations"][-1]["run_id"]
    with pytest.raises(module.NeedsReconcile):
        lane.status(1810)
    assert lane.reconcile(last, "核实未派发、未发布")["run_id"] == last
    assert module._read(anchor) == before
    assert lane.registration_status(1810)[1] == {first.run_id: 1, last: 2}
    assert not lane.gateway.sent


def test_r46_status_page_shift_cannot_hide_the_intervening_status_after_success(lane, monkeypatch):
    gateway = lane.gateway
    head = gateway.pr["head"]["sha"]
    endpoint = f"/repos/{module.REPOSITORY}/commits/{head}/statuses"
    single_page, read_pulls = gateway.statuses, gateway.client._send
    source, first_pass, pages = [], [], []
    intervening_id = 999

    def read_page(method, path, token, *, params):
        if path != endpoint:
            return read_pulls(method, path, token, params=params)
        page = params["page"]
        if gateway.sent[-1:] != ["success"]:
            assert page == 1
            return httpx.Response(200, json=single_page(head))
        if not pages:
            success, pending = single_page(head)
            source.extend([{**success, "created_at": NEXT_STATUS_TIME, "updated_at": NEXT_STATUS_TIME},
                           *[{"id": i, "context": "ci-ok"} for i in range(10, 109)],
                           {**pending, "id": intervening_id, "state": "failure"}, pending])
        part = source[(page - 1) * 100:page * 100]
        pages.append(page)
        if len(pages) <= 2:
            first_pass.extend(part)
        if len(pages) == 1:
            source.pop(1)  # 首次跨页时，第二页首条失败状态移入已读的第一页。
        headers = {"Link": f'<https://api.github.com{endpoint}?page=2>; rel="next last"'} if page == 1 else {}
        return httpx.Response(200, json=part, headers=headers)

    gateway.repo = module.REPOSITORY
    monkeypatch.setattr(gateway.client, "_send", read_page)
    monkeypatch.setattr(gateway, "statuses", lambda sha: ReviewGateway.statuses(gateway, sha))
    with pytest.raises(module.PublicationNeedsReconcile, match="直接前驱"):
        lane.review_pr(1810)
    assert [r["state"] for r in module.review_status_history(first_pass)] == ["pending", "success"]
    assert pages == [1, 2] * 3
    [row] = lane.status(1810)
    target = ReviewTarget(**row["target"])
    mark = module._read(lane.state_root / "runs" / target.key / "pending-publication-reconcile.json")
    assert mark["intervening_status_ids"] == [intervening_id]
    assert "publication" not in row["outcome"] and lane.publication_needs_reconcile(row["target"])
    assert gateway.sent == ["pending", "success"]


def test_r46_status_page_stability_compares_full_rows_and_is_bounded(monkeypatch):
    monkeypatch.setitem(module.STATUS_PAGE_PARAMS, "per_page", 1)
    endpoint, calls = "/commits/fixture/statuses", []

    def read_page(page):
        calls.append(page)
        if page == 1:
            return [{"id": 2, "description": str(len(calls))}], (
                f'<https://api.github.com/repos/{module.REPOSITORY}{endpoint}?page=2>; rel="next last"')
        return [{"id": 1}], None

    with pytest.raises(module.StatusPaginationDrift, match="连续两遍"):
        module.stable_status_pages(read_page, module.REPOSITORY, module.REPOSITORY_ID, endpoint)
    assert calls == [1, 2] * 4
    calls.clear()
    assert module.stable_status_pages(lambda p: (calls.append(p) or [{"id": 1}], None),
                                      module.REPOSITORY, module.REPOSITORY_ID, endpoint) == [{"id": 1}]
    assert calls == [1]


def test_r46_registration_retry_syncs_existing_run_parent_before_committing(lane, monkeypatch):
    runs = lane.state_root / "runs"
    ledger, anchor = lane._registration_path(1810), lane._waterline_path(1810)
    sync = module._fsync_dir

    def fail_after_mkdir(path):
        if path == runs:
            [folder] = runs.iterdir()
            assert folder.is_dir() and not list(folder.iterdir())
            raise OSError("runs fsync failed")
        sync(path)

    with monkeypatch.context() as fault:
        fault.setattr(module, "_fsync_dir", fail_after_mkdir)
        with pytest.raises(OSError, match="runs fsync failed"):
            lane.target(1810, 1)
    [folder] = runs.iterdir()
    path = folder / "target.json"
    assert not path.exists() and module._read(anchor)["committed_count"] == 0
    assert module._read(ledger)["commits"] == []
    calls = _track_fsync(monkeypatch)

    target = lane.target(1810, 1)
    assert target.key == folder.name and target.registration_seq == 2
    assert calls[-11:] == [_inode(path), _inode(folder), _inode(runs),
                           _inode(folder / "before-first-pending.json"), _inode(folder), _inode(lane.state_root.parent),
                           _inode(lane.state_root), _inode(anchor), _inode(anchor.parent),
                           _inode(ledger), _inode(ledger.parent)]
    assert module._read(anchor)["committed_count"] == 1
    assert module._read(ledger)["commits"] == [module._registration_commit(asdict(target), path.read_bytes())]
    assert not lane.gateway.sent


@pytest.mark.parametrize("trace", ["process", "outcome", "empty-worker", "never-dispatched"])
def test_r46_stale_reviewer_traces_require_original_launch_and_receipt(lane, env, trace):
    stale = _legacy_auth_stale(lane)
    worker = stale / MODELS[0]
    path = stale / "outcome.json"
    saved = module._read(path)
    if trace != "outcome":
        saved["reviews"] = saved["reviews"][1:]
    else:
        saved["reviews"][0]["model"] = "retired-reviewer"
    module._save(path, saved)
    if trace == "process":
        assert (worker / "process.json").is_file()
        (worker / "launch.json").unlink()
        (worker / "receipt.json").unlink()
    else:
        shutil.rmtree(worker)
        if trace == "empty-worker":
            worker.mkdir()
    _seal_stale_history(lane, stale)
    _advance_main(lane, env)
    original = lane.review_pr(1810)
    assert len(original["reviews"]) == 2
    _advance_main(lane, env)

    result = lane.review_pr(1810)
    assert result["verdict"] == "PASS"
    if trace == "never-dispatched":
        assert result["reused_from"]["run_id"] == original["run_id"]
    else:
        assert "reused_from" not in result and len(result["reviews"]) == 2


@pytest.mark.parametrize("remote", ["success", "failure", "error", "unreadable", "incomplete", "unstable", "clean"])
def test_r46_stale_requires_complete_remote_history_of_its_exact_old_run(lane, env, monkeypatch, remote):
    stale = _legacy_auth_stale(lane)
    outcome = module._read(stale / "outcome.json")
    older = ReviewTarget(**outcome["target"])
    assert not lane._has_terminal_publication_trace(stale, outcome)
    _seal_stale_history(lane, stale)
    _advance_main(lane, env)
    original = lane.review_pr(1810)
    assert len(original["reviews"]) == 2
    _advance_main(lane, env)
    gateway = lane.gateway
    read, read_pulls = gateway.statuses, gateway.client._send
    old_endpoint = f"/repos/{module.REPOSITORY}/commits/{older.head_sha}/statuses"
    old_pages = []
    [pending] = read(older.head_sha)
    terminal = remote in ("success", "failure", "error")
    status = remote if terminal else "failure"
    description = module._status_description(older, status)
    if not terminal:
        description = description.replace(f"run={older.run_id} ", f"run={older.run_id}-other ")
    historical = [*[{"id": i, "context": "ci-ok"} for i in range(10, 110)],
                  {**pending, "id": 999, "state": status, "description": description}, pending]

    def read_page(method, path, token, *, params=None):
        if "/statuses" not in path:
            return read_pulls(method, path, token, params=params)
        page = params["page"]
        if path != old_endpoint:
            assert page == 1
            return httpx.Response(200, json=read(path.split("/")[-2]))
        old_pages.append(page)
        if page == 1:
            return httpx.Response(200, json=historical[:100], headers={
                "Link": f'<https://api.github.com{old_endpoint}?page=2>; rel="next last"'})
        if remote == "unreadable":
            return httpx.Response(503)
        if remote == "incomplete":
            return httpx.Response(200, json=[])
        if remote == "unstable":
            return httpx.Response(200, json=[{**pending, "description": str(len(old_pages))}])
        return httpx.Response(200, json=historical[100:])

    gateway.repo = module.REPOSITORY
    monkeypatch.setattr(gateway.client, "_send", read_page)
    monkeypatch.setattr(gateway, "statuses", lambda sha: ReviewGateway.statuses(gateway, sha))
    result = lane.review_pr(1810)
    assert result["verdict"] == "PASS" and old_pages[:2] == [1, 2]
    if remote == "clean":
        assert result["reused_from"]["run_id"] == original["run_id"]
    else:
        assert "reused_from" not in result and len(result["reviews"]) == 2


@pytest.mark.parametrize("existing", [False, True])
def test_r48_reservation_recovers_waterline_before_ledger(lane, monkeypatch, existing):
    if existing:
        previous = lane.target(1810, 1)
    ledger, anchor = lane._registration_path(1810), lane._waterline_path(1810)
    save = module._save

    def crash(path, value):
        if path == ledger:
            assert module._read(anchor)["max_reserved_seq"] == 1 + existing
            raise KeyboardInterrupt("after waterline, before ledger")
        save(path, value)

    with monkeypatch.context() as fault:
        fault.setattr(module, "_save", crash)
        with pytest.raises(KeyboardInterrupt, match="after waterline"):
            lane.target(1810, 1 + existing)
    reserved = module._read(anchor)
    if not existing:
        assert not ledger.exists()
    restarted = ExternalReview(lane.gateway, state_root=lane.state_root, checkout_root=lane.checkout_root, source=lane.source)
    rows, order = restarted.registration_status(1810)
    assert len(rows) == len(order) == int(existing)
    assert module._read(anchor) == reserved
    assert ledger.exists() == existing  # 只读预检不回写。

    current = restarted.target(1810, 1 + existing)
    record = module._read(ledger)
    skipped = record["reservations"][int(existing)]
    assert skipped["run_id"] == reserved["latest_run_id"] != current.run_id
    assert skipped["registration_seq"] == 1 + existing and current.registration_seq == 2 + existing
    assert module._read(anchor)["max_reserved_seq"] == current.registration_seq
    assert [c["run_id"] for c in record["commits"]] == ([previous.run_id] if existing else []) + [current.run_id]
    assert restarted.target(1810, 2 + existing).registration_seq == 3 + existing
    assert not lane.gateway.sent


def test_r48_visible_unacknowledged_reservation_is_resynced_before_clearing_redo(lane, monkeypatch):
    ledger, anchor = lane._registration_path(1810), lane._waterline_path(1810)
    sync = module._fsync_dir

    def interrupt(path):
        if path == ledger.parent and ledger.exists():
            raise KeyboardInterrupt("ledger renamed, not synced")
        sync(path)

    with monkeypatch.context() as fault:
        fault.setattr(module, "_fsync_dir", interrupt)
        with pytest.raises(KeyboardInterrupt, match="ledger renamed"):
            lane.target(1810, 1)
    before = module._read(ledger)
    assert before["waterline"]["max_reserved_seq"] == 1
    assert "reservation_redo" in module._read(anchor)
    calls = _track_fsync(monkeypatch)
    with lane._pr_lock(1810):
        lane._registration(1810, repair_reservation=True)
    assert calls[-4:] == [_inode(ledger), _inode(ledger.parent), _inode(anchor), _inode(anchor.parent)]
    assert module._read(anchor) == before["waterline"] and module._read(ledger) == before
    assert lane.target(1810, 1).registration_seq == 2


@pytest.mark.parametrize("damage", ["response-missing", "publisher", "source-time"])
def test_r48_sent_reuse_cannot_confirm_without_original_publication(lane, env, damage):
    original = lane.review_pr(1810)
    _advance_main(lane, env)

    def crash():
        if lane.gateway.sent[-1] == "success":
            raise KeyboardInterrupt("after send, before readback")
    lane.gateway.after_write = crash
    with pytest.raises(KeyboardInterrupt, match="before readback"):
        lane.review_pr(1810)
    lane.gateway.after_write = None
    folder = lane.state_root / "runs" / ReviewTarget(**original["target"]).key
    response_path = folder / "status-success-response.json"
    if damage == "response-missing":
        response_path.unlink()
    elif damage == "publisher":
        response = module._read(response_path)
        response["publisher"]["app_id"] += 1
        module._save(response_path, response)
    else:
        old_row = next(r for r in lane.gateway.rows if r["id"] == original["publication"]["id"])
        old_row["updated_at"] = NEXT_STATUS_TIME
    [current] = [t for t in lane._registration(1810).targets.values() if t["run_id"] != original["run_id"]]
    outcome = lane.state_root / "runs" / ReviewTarget(**current).key / "outcome.json"
    before, sent = outcome.read_bytes(), lane.gateway.sent[:]
    with pytest.raises(module.NeedsReconcile):
        lane.review_pr(1810, expected_head_sha=current["head_sha"], expected_base_sha=current["base_sha"],
                       expected_run_id=current["run_id"], publish_only=True)
    assert outcome.read_bytes() == before and "publication" not in module._read(outcome)
    assert lane.gateway.sent == sent


@pytest.mark.parametrize("events", ["missing", "unreadable", "empty", "parseable"])
def test_r48_stale_failed_receipt_requires_worker_events_to_exclude_block(lane, env, monkeypatch, events):
    stale = _legacy_auth_stale(lane)
    worker = stale / MODELS[0]
    path = worker / "receipt.json"
    receipt = module._read(path)
    receipt.update(status="failed", result=None)
    module._save(path, receipt)
    log = worker / "events.jsonl"
    if events == "missing":
        log.unlink()
    elif events == "empty":
        log.write_text("")
    elif events == "unreadable":
        read = module._read_bytes

        def unreadable(path, **kwargs):
            if path == log:
                raise OSError("events cannot be read")
            return read(path, **kwargs)

        monkeypatch.setattr(module, "_read_bytes", unreadable)
    _seal_stale_history(lane, stale)
    _advance_main(lane, env)
    original = lane.review_pr(1810)
    assert len(original["reviews"]) == 2
    _advance_main(lane, env)
    result = lane.review_pr(1810)
    assert result["verdict"] == "PASS"
    if events == "parseable":
        assert result["reused_from"]["run_id"] == original["run_id"]
    else:
        assert "reused_from" not in result and len(result["reviews"]) == 2


@pytest.mark.parametrize("route", ["adopt", "recover"])
@pytest.mark.parametrize("record", ["target", "launch", "receipt"])
@pytest.mark.parametrize("failure", [5, 24, "binding"], ids=["EIO", "EMFILE", "binding"])
def test_r49_finished_reviewer_read_retries_without_outcome_quarantine(lane, monkeypatch, route, record, failure):
    if route == "adopt":
        real = _interrupt_before_aggregation(lane, monkeypatch)
        with pytest.raises(KeyboardInterrupt):
            lane.review_pr(1810)
        monkeypatch.setattr(lane, "run_reviewers", real)
        folder = next((lane.state_root / "runs").glob("*/target.json")).parent
    else:
        folder = _legacy_auth_stale(lane)
    path = (folder if record == "target" else folder / MODELS[0]) / f"{record}.json"
    # 在绑定点（而非最初的账本或 target 读取）注入故障。
    name = "check_current" if route == "adopt" else "recover_stale"
    owner = StatusPublisher if route == "adopt" else lane
    execute, read = getattr(owner, name), module._read
    injected = False
    sent, launches = lane.gateway.sent[:], _launches(lane)
    registered = read(folder / "target.json")
    claimed = []

    def once(p):
        nonlocal injected
        value = read(p)
        if p == path and not injected:
            injected = True
            if failure == "binding":
                return {**value, "run_id": "mismatch"}
            raise OSError(failure, "temporary reviewer evidence read failure")
        return value


    binding = dict(expected_head_sha=registered["head_sha"], expected_base_sha=registered["base_sha"],
                   expected_run_id=registered["run_id"], claim_resume=lambda: claimed.append(True))
    marker = folder / "outcome-reconcile.json"
    with monkeypatch.context() as fault:
        def execute_with_fault(*args, **kwargs):
            fault.setattr(module, "_read", once)
            return execute(*args, **kwargs)

        fault.setattr(owner, name, execute_with_fault)
        error = module.OutcomeNeedsReconcile if failure == "binding" else EffectPending
        with pytest.raises(error):
            lane.review_pr(1810, **binding)

    assert injected and lane.gateway.sent == sent
    if failure == "binding":
        assert read(marker)["run_id"] == registered["run_id"]
    else:
        assert not marker.exists() and not claimed
        result = lane.review_pr(1810, **binding)
        assert result["publication"]["state"] == "success" and claimed == [True]
        assert _launches(lane) == launches


@pytest.mark.parametrize("window", ["expired", "missing", "invalid", "sealed"])
def test_r49_old_stale_needs_retention_or_seal_even_when_remote_is_empty(lane, env, window):
    stale = _legacy_auth_stale(lane)
    older = ReviewTarget(**module._read(stale / "target.json"))
    if window != "missing":
        _seal_stale_history(lane, stale, window=window)
    lane.gateway.rows = [r for r in lane.gateway.rows if r["sha"] != older.head_sha]
    assert lane.gateway.statuses(older.head_sha) == []
    _advance_main(lane, env)
    original = lane.review_pr(1810)
    _advance_main(lane, env)
    result = lane.review_pr(1810)
    assert result["verdict"] == "PASS"
    if window == "sealed":
        assert result["reused_from"]["run_id"] == original["run_id"]
    else:
        assert "reused_from" not in result and len(result["reviews"]) == 2


def _seal_stale_history(lane, folder, *, window="sealed", damage=None):
    target = module._read(folder / "target.json")
    outcome = module._read(folder / "outcome.json")
    registration_date = "Fri, 27 Nov 2026 00:00:00 GMT"
    completion_date = "Sat, 28 Nov 2026 13:03:48 GMT"
    days = 1 if window == "expired" else 90
    for name, date, id_suffix, original in (
        ("registration", registration_date, "01", "target.json"),
        ("completion", completion_date, "02", "outcome.json"),
    ):
        module._save(folder / f"status-history-{name}.json", {
            "repository_id": target["repository_id"], "run_id": target["run_id"],
            "original_digest": module._evidence_digest((folder / original).read_bytes()),
            "date": date, "request_id": f"ABCD:00:{id_suffix}",
        })
    source = folder / "status-history-retention-source.json"
    module._save(source, {
        "repository_id": target["repository_id"], "scope": "commit-statuses", "retention_days": days,
        "effective_from": "2026-11-25T00:00:00Z", "effective_until": "2027-03-01T00:00:00Z",
        "locator": "https://policy.example.invalid/commit-statuses", "revision": "synthetic-retention-1",
    })
    module._save(folder / "status-history-retention.json", {
        "observed_at": "2026-11-26T00:00:00Z", "source_digest": module._evidence_digest(source.read_bytes()),
    })
    originals = {key: module._evidence_digest((folder / f"status-history-{key}.json").read_bytes())
                 for key in ("registration", "completion", "retention", "retention-source")}
    page = {"rows": lane.gateway.statuses(target["head_sha"]), "link": None, "date": NEXT_STATUS_TIME}
    seal = {
        "target": target, "outcome_digest": module._evidence_digest(outcome), "originals": originals,
        "registered_not_before": "unknown" if window == "invalid" else "2026-11-27T00:00:00Z",
        "completed_not_after": STATUS_TIME, "retention_days": days,
        "passes": [[{**page, "request_id": "ABCD:01:03"}], [{**page, "request_id": "ABCD:01:04"}]],
    }
    if damage == "replayed-read":
        seal["passes"][1] = seal["passes"][0]
    elif damage == "bare-retention":
        source.unlink()
    elif damage == "lower-drift":
        seal["registered_not_before"] = "2026-11-26T00:00:00Z"
    elif damage == "upper-drift":
        seal["completed_not_after"] = "2026-11-28T13:03:47Z"
    module._save(folder / "status-history-seal.json", seal)


@pytest.mark.parametrize("record", ["pending", "success-response"])
def test_r49_publication_receipt_transient_read_does_not_record_refusal(lane, monkeypatch, record):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    publisher = StatusPublisher(lane.gateway, target, folder, lane.state_root / "status-locks")
    publisher.publish("pending")
    if record == "success-response":
        publisher.publish("success")
        path = folder / "status-success-response.json"
    else:
        path = folder / "effects" / "status-pending.json"
    read = module._read
    injected = False

    def once(p):
        nonlocal injected
        if p == path and not injected:
            injected = True
            raise OSError(5, "temporary publication receipt read failure")
        return read(p)

    before = lane.gateway.sent[:]
    with monkeypatch.context() as fault:
        fault.setattr(module, "_read", once)
        with pytest.raises(EffectPending):
            publisher.publish("success")
    assert injected and lane.gateway.sent == before
    assert not (folder / "pending-publication-reconcile.json").exists()
    assert publisher.publish("success")["state"] == "success"
    assert lane.gateway.sent == ["pending", "success"]


@pytest.mark.parametrize("damage", ["journal-lost", "wrong-status-id"])
def test_r50_success_postcheck_retry_cannot_send_without_original_done(lane, monkeypatch, damage):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    publisher = StatusPublisher(lane.gateway, target, folder, lane.state_root / "status-locks")
    journal = module.Journal(folder / "effects")
    read = module._read

    def temporarily_unreadable(path):
        if path == journal.path("status-pending") and journal.done("status-success"):
            raise OSError(5, "temporary read after success")
        return read(path)

    publisher.publish("pending")
    with monkeypatch.context() as fault:
        fault.setattr(module, "_read", temporarily_unreadable)
        with pytest.raises(module.ReviewEvidenceUnavailable):
            publisher.publish("success")
    assert lane.retry_success_postcheck(target)
    if damage == "journal-lost":
        journal.path("status-success").unlink()
        (folder / "status-success-response.json").unlink()
    else:
        journal_path = journal.path("status-success")
        record = read(journal_path)
        record["result"]["id"] += 1
        module._save(journal_path, record)
    assert not lane.retry_success_postcheck(target)
    with pytest.raises(module.PublicationNeedsReconcile, match="写后重验的状态 ID 或发送日志不符"):
        publisher.publish("success")
    assert lane.gateway.sent == ["pending", "success"]


@pytest.mark.parametrize("when", ["precheck", "postcheck"])
def test_r51_success_rejects_same_empty_middle_page_before_or_after_send(lane, monkeypatch, when):
    gateway = lane.gateway
    original = gateway.client._send
    pages = []

    def inventory(method, path, token, *, params=None):
        inject = when == "precheck" or gateway.sent[-1:] == ["success"]
        if not inject or path != f"/repos/{module.REPOSITORY}/pulls":
            return original(method, path, token, params=params)
        page = params["page"]
        pages.append(page)
        rows = ([{**gateway.pr, "number": 1810 + i} for i in range(100)] if page == 1
                else [] if page == 2 else [{**gateway.pr, "number": 2000}])
        link = ({"Link": f'<https://api.github.com{path}?page={page + 1}>; rel="next"'}
                if page < 3 else {})
        return httpx.Response(200, json=rows, headers=link)

    monkeypatch.setattr(gateway.client, "_send", inventory)
    error = EffectPending if when == "precheck" else module.PublicationNeedsReconcile
    with pytest.raises(error, match="空页"):
        lane.review_pr(1810)
    assert pages == [1, 2]
    [row] = lane.status(1810)
    assert row["outcome"]["verdict"] == "PASS" and "publication" not in row["outcome"]
    folder = lane.state_root / "runs" / ReviewTarget(**row["target"]).key
    if when == "precheck":
        assert gateway.sent == ["pending"] and not (folder / "effects/status-success.json").exists()
    else:
        mark = module._read(folder / "pending-publication-reconcile.json")
        assert mark["status_id"] == gateway.rows[0]["id"] and "postcheck_error" in mark
        assert lane.publication_needs_reconcile(row["target"])
        with pytest.raises(module.PublicationNeedsReconcile):
            lane.review_pr(1810)
        assert gateway.sent == ["pending", "success"]


@pytest.mark.parametrize("fault", ["503", "503-under-lock", "timeout", "source-unreadable", "invalidated"])
def test_r51_unsent_reuse_pass_survives_temporary_origin_failure(lane, env, monkeypatch, fault):
    folder = _interrupt_before_reuse_success(lane, env, monkeypatch)
    registered = module._read(folder / "target.json")
    outcome = folder / "outcome.json"
    saved = outcome.read_bytes()
    original = module._read(outcome)["reused_from"]
    statuses = lane.gateway.statuses
    sent, launches = lane.gateway.sent[:], _launches(lane)
    claimed, reads = [], []
    binding = dict(expected_head_sha=registered["head_sha"], expected_base_sha=registered["base_sha"],
                   expected_run_id=registered["run_id"], publish_only=True,
                   claim_resume=lambda: claimed.append(True))

    def fetch(head):
        if head != original["head_sha"]:
            return statuses(head)
        reads.append(head)
        if fault == "503" or fault == "503-under-lock" and len(reads) == 2:
            raise OutcomeUnknown("GitHub 返回 HTTP 503")
        if fault == "timeout":
            raise TimeoutError("fixture")
        if fault == "source-unreadable":
            raise module.SourceUnreadable("old head statuses", TimeoutError("fixture"))
        if fault == "invalidated":
            return [{**row, "state": "failure"} if row["id"] == original["publication"]["id"] else row
                    for row in statuses(head)]
        return statuses(head)

    with monkeypatch.context() as patch:
        patch.setattr(lane.gateway, "statuses", fetch)
        if fault == "invalidated":
            assert lane.review_pr(1810, **binding)["verdict"] == "STALE"
        else:
            with pytest.raises(EffectPending, match="沿用来源"):
                lane.review_pr(1810, **binding)
            assert outcome.read_bytes() == saved and not list(folder.glob("outcome.reuse-invalidated-*.json"))
        assert len(reads) == (2 if fault == "503-under-lock" else 1)
        assert lane.gateway.sent == sent and not claimed and not (folder / "effects/status-success.json").exists()
    if fault != "invalidated":
        result = lane.review_pr(1810, **binding)
        assert result["run_id"] == registered["run_id"] and result["publication"]["state"] == "success"
        assert lane.gateway.sent == [*sent, "success"] and claimed == [True] and _launches(lane) == launches


@pytest.mark.parametrize("when", ["precheck", "postcheck"])
def test_r52_success_refuses_linked_empty_last_page(lane, monkeypatch, when):
    gateway = lane.gateway
    original = gateway.client._send
    pages = []

    def inventory(method, path, token, *, params=None):
        if path != f"/repos/{module.REPOSITORY}/pulls" or (when == "postcheck" and gateway.sent[-1:] != ["success"]):
            return original(method, path, token, params=params)
        page = params["page"]
        pages.append(page)
        if page == 1:
            return httpx.Response(200, json=[{**gateway.pr, "number": 1810 + i} for i in range(100)],
                                  headers={"Link": f'<https://api.github.com{path}?page=2>; rel="next"'})
        assert page == 2
        return httpx.Response(200, json=[])

    monkeypatch.setattr(gateway.client, "_send", inventory)
    error = EffectPending if when == "precheck" else module.PublicationNeedsReconcile
    with pytest.raises(error, match="空页"):
        lane.review_pr(1810)
    assert pages == [1, 2]  # 两遍均配置为同一缺页；第一遍已足以否决。
    [row] = lane.status(1810)
    assert row["outcome"]["verdict"] == "PASS" and "publication" not in row["outcome"]
    folder = lane.state_root / "runs" / ReviewTarget(**row["target"]).key
    if when == "precheck":
        assert gateway.sent == ["pending"] and not (folder / "effects/status-success.json").exists()
    else:
        mark = module._read(folder / "pending-publication-reconcile.json")
        assert mark["status_id"] == gateway.rows[0]["id"] and "postcheck_error" in mark
        with pytest.raises(module.PublicationNeedsReconcile):
            lane.review_pr(1810)
        assert gateway.sent == ["pending", "success"]


def test_r52_registered_run_cannot_publish_reuse_from_source_at_waterline(lane, env):
    first = lane.review_pr(1810)
    _advance_main(lane, env)
    coords_c = copy.deepcopy(lane.gateway.pr)
    _advance_main(lane, env)
    coords_b = copy.deepcopy(lane.gateway.pr)
    b = lane.target(1810, 1)  # 此时 A 可沿用，但 B 在 pending 前中断。
    assert b.reuse_planned and b.patch_id == first["target"]["patch_id"]

    lane.gateway.pr = coords_c
    c = lane.review_pr(1810)  # B 未完结，C 改走直接双审。
    c_target = ReviewTarget(**c["target"])
    assert c["verdict"] == "PASS" and "reused_from" not in c and c_target.patch_id == b.patch_id
    assert c_target.registration_seq == lane._registration(1810).anchor["max_reserved_seq"]
    assert c_target.registration_seq > b.registration_seq
    assert module._reuse_history_matches(lane.source, c_target, b)

    lane.gateway.pr = coords_b
    sent, launches = lane.gateway.sent[:], _launches(lane)
    resumed = lane.review_pr(1810)
    assert resumed["run_id"] == b.run_id and resumed["verdict"] == "PASS"
    assert "reused_from" not in resumed and len(resumed["reviews"]) == len(MODELS)
    assert lane.gateway.sent == [*sent, "pending", "success"] and _launches(lane) == launches + len(MODELS)
    reread = next(row for row in lane.status(1810) if row["target"]["run_id"] == b.run_id)
    assert reread["outcome"] == resumed


@pytest.mark.parametrize("route", ["stale", "migration"])
def test_r52_recover_stale_never_sends_with_invalid_terminal_journal(lane, route):
    folder = _legacy_auth_stale(lane)
    registered = module._read(folder / "target.json")
    if route == "migration":
        git(lane.source, "commit", "--allow-empty", "-qm", "controller redeployed")
    path = folder / "effects" / "status-success.json"
    module._save(path, {"state": "unknown", "pid": 123, "sent_at": 1,
                        "what": {"target": registered, "context": CONTEXT, "state": "success",
                                 "publisher": module._publisher(lane.gateway)}})
    original, sent, launches = path.read_bytes(), lane.gateway.sent[:], _launches(lane)
    assert [row["state"] for row in lane.gateway.statuses(registered["head_sha"])] == ["pending"]
    assert not (folder / "status-success-response.json").exists()
    recover = lane.migrate_stale if route == "migration" else lane.review_pr

    with pytest.raises(module.NeedsReconcile, match="终态发送日志"):
        recover(1810, 1)
    assert lane.gateway.sent == sent and _launches(lane) == launches
    assert path.read_bytes() == original and not (folder / "status-success-response.json").exists()
    assert lane.publication_needs_reconcile(registered)


@pytest.mark.parametrize("fault", ["timeout", "confirmed-conflict"])
def test_r52_unsent_reuse_survives_unavailable_previous_reuse_evidence(lane, env, monkeypatch, fault):
    first = lane.review_pr(1810)
    _advance_main(lane, env)
    folder = _interrupt_before_reuse_success(lane, env, monkeypatch)  # 先发布第二轮沿用，再中断第三轮。
    target = module._read(folder / "target.json")
    outcome = folder / "outcome.json"
    saved = outcome.read_bytes()
    origin_id = first["publication"]["id"]
    previous = next(row["outcome"] for row in lane.status(1810)
                    if row["target"]["registration_seq"] == 2)
    assert previous["reused_from"]["run_id"] == first["run_id"] and previous["publication"]
    assert module._read(outcome)["reused_from"]["run_id"] == first["run_id"]
    read = lane.gateway.statuses
    sent, launches = lane.gateway.sent[:], _launches(lane)
    claimed = []
    binding = dict(expected_head_sha=target["head_sha"], expected_base_sha=target["base_sha"],
                   expected_run_id=target["run_id"], publish_only=True, claim_resume=lambda: claimed.append(True))

    def fetch(head):
        if head != first["target"]["head_sha"]:
            return read(head)
        if fault == "timeout":
            raise TimeoutError("previous reuse cannot read origin")
        return [{**row, "state": "failure"} if row["id"] == origin_id else row for row in read(head)]

    with monkeypatch.context() as patch:
        patch.setattr(lane.gateway, "statuses", fetch)
        if fault == "timeout":
            with pytest.raises(EffectPending, match="暂不可读"):
                lane.review_pr(1810, **binding)
            assert outcome.read_bytes() == saved and not list(folder.glob("outcome.reuse-invalidated-*.json"))
        else:
            assert lane.review_pr(1810, **binding)["verdict"] == "STALE"
            [history] = folder.glob("outcome.reuse-invalidated-*.json")
            assert history.read_bytes() == saved
        assert lane.gateway.sent == sent and not claimed and not (folder / "effects/status-success.json").exists()
    if fault == "timeout":
        result = lane.review_pr(1810, **binding)
        assert result["run_id"] == target["run_id"] and result["publication"]["state"] == "success"
        assert lane.gateway.sent == [*sent, "success"] and claimed == [True] and _launches(lane) == launches


@pytest.mark.parametrize("route", ["stale", "migration"])
@pytest.mark.parametrize("field", ["target", "context", "state", "publisher"])
def test_r53_unbound_terminal_intent_cannot_adopt_matching_remote_success(lane, route, field):
    folder = _legacy_auth_stale(lane)
    target = ReviewTarget(**module._read(folder / "target.json"))
    if route == "migration":
        git(lane.source, "commit", "--allow-empty", "-qm", "controller redeployed")
    lane.gateway.set_status(target.head_sha, CONTEXT, "success", module._status_description(target, "success"))
    what = {"target": asdict(target), "context": CONTEXT, "state": "success",
            "publisher": module._publisher(lane.gateway)}
    what[field] = {
        "target": {**asdict(target), "run_id": str(uuid.uuid4()), "attempt": target.attempt + 1},
        "context": "other/check", "state": "failure",
        "publisher": {**module._publisher(lane.gateway), "app_id": 1},
    }[field]
    path = folder / "effects" / "status-success.json"
    module._save(path, {"state": "pending", "pid": 123, "sent_at": 1, "what": what})
    original, sent, launches = path.read_bytes(), lane.gateway.sent[:], _launches(lane)
    response = folder / "status-success-response.json"
    assert not response.exists() and lane.gateway.statuses(target.head_sha)[0]["state"] == "success"
    recover = lane.migrate_stale if route == "migration" else lane.review_pr

    with pytest.raises(module.PublicationNeedsReconcile):
        recover(1810, 1)
    assert path.read_bytes() == original and lane.publication_needs_reconcile(asdict(target))
    assert lane.gateway.sent == sent and _launches(lane) == launches and not response.exists()
    assert "publication" not in module._read(folder / "outcome.json")


@pytest.mark.parametrize("artifact", ["origin-response", "origin-journal", "competing-receipt", "other-patch-receipt"])
def test_r53_unsent_reuse_survives_eio_during_source_revalidation(lane, env, monkeypatch, artifact):
    other = None
    if artifact == "other-patch-receipt":
        coords = copy.deepcopy(lane.gateway.pr)
        _advance_main(lane, env, rewrite="another patch")
        other = ReviewTarget(**lane.review_pr(1810)["target"])
        lane.gateway.pr = coords
    folder = _interrupt_before_reuse_success(lane, env, monkeypatch)
    target = ReviewTarget(**module._read(folder / "target.json"))
    outcome = folder / "outcome.json"
    saved = outcome.read_bytes()
    origin = next(ReviewTarget(**row["target"]) for row in lane.status(1810)
                  if row["target"]["run_id"] == module._read(outcome)["reused_from"]["run_id"])
    origin_folder = lane.state_root / "runs" / origin.key
    if artifact in ("origin-response", "origin-journal"):
        name, path = "_reusable_publication", origin_folder / (
            "status-success-response.json" if artifact == "origin-response" else "effects/status-success.json")
    elif artifact == "competing-receipt":
        name, path = "_competition_evidence", origin_folder / MODELS[0] / "receipt.json"
    else:
        assert other is not None and other.patch_id != origin.patch_id
        name, path = "_reuse_enumeration", lane.state_root / "runs" / other.key / MODELS[0] / "receipt.json"

    failed_reads, claimed = [], []
    read = module._read_bytes
    reuse_source = lane.reuse_source
    check = getattr(lane, name)

    def read_with_eio(file, **kwargs):
        if file == path:
            failed_reads.append(file)
            raise OSError(errno.EIO, "temporary local read failure")
        return read(file, **kwargs)

    def check_with_eio(*args, **kwargs):
        with monkeypatch.context() as patch:
            patch.setattr(module, "_read_bytes", read_with_eio)
            return check(*args, **kwargs)

    def revalidate(*args, **kwargs):
        assert kwargs["revalidating"] is True  # 故障落在首次汇总检查之后，正是补发重新选择来源时。
        with monkeypatch.context() as patch:
            patch.setattr(lane, name, check_with_eio)
            return reuse_source(*args, **kwargs)

    sent, launches = lane.gateway.sent[:], _launches(lane)
    binding = dict(expected_head_sha=target.head_sha, expected_base_sha=target.base_sha,
                   expected_run_id=target.run_id, publish_only=True, claim_resume=lambda: claimed.append(True))
    with monkeypatch.context() as patch:
        patch.setattr(lane, "reuse_source", revalidate)
        with pytest.raises(module.ReviewEvidenceUnavailable, match="暂不可读"):
            lane.review_pr(1810, **binding)
    assert failed_reads == [path] and not claimed and lane.gateway.sent == sent
    assert outcome.read_bytes() == saved and not list(folder.glob("outcome.reuse-invalidated-*.json"))
    assert not (folder / "effects/status-success.json").exists()
    result = lane.review_pr(1810, **binding)
    assert result["run_id"] == target.run_id and result["publication"]["state"] == "success"
    assert lane.gateway.sent == [*sent, "success"] and claimed == [True] and _launches(lane) == launches


@pytest.mark.parametrize("damage", ["none", "no-events-and-nonzero", "nonzero", "no-session", "no-final"])
def test_r54_old_stale_needs_complete_reviewer_evidence(lane, env, damage):
    folder = _legacy_auth_stale(lane)
    _seal_stale_history(lane, folder)
    worker = folder / MODELS[0]
    events = worker / "events.jsonl"
    if damage in ("no-events-and-nonzero", "nonzero"):
        receipt = worker / "receipt.json"
        module._save(receipt, {**module._read(receipt), "exit_code": 1})
    if damage == "no-events-and-nonzero":
        events.unlink()
    elif damage == "no-session":
        (worker / "session.jsonl").unlink()
    elif damage == "no-final":
        events.write_text("".join(line for line in events.read_text().splitlines(keepends=True)
                                  if json.loads(line).get("item", {}).get("type") != "agent_message"))

    _advance_main(lane, env)
    original = lane.review_pr(1810)
    _advance_main(lane, env)
    result = lane.review_pr(1810)
    assert result["verdict"] == "PASS"
    if damage == "none":
        assert result["reused_from"]["run_id"] == original["run_id"] and not result["reviews"]
    else:
        assert "reused_from" not in result and len(result["reviews"]) == len(MODELS)


@pytest.mark.parametrize("response_shape", ["complete", "ids-only", "missing-publisher", "missing-base"])
def test_r54_direct_success_needs_bound_response_if_send_log_lost(lane, monkeypatch, response_shape):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    outcome = folder / "outcome.json"
    intent = folder / "effects/status-success.json"
    response = folder / "status-success-response.json"
    read_statuses = lane.gateway.statuses

    def interrupt(sha):
        if lane.gateway.sent[-1:] == ["success"]:
            raise KeyboardInterrupt("POST returned before readback")
        return read_statuses(sha)

    with monkeypatch.context() as fault:
        fault.setattr(lane.gateway, "statuses", interrupt)
        with pytest.raises(KeyboardInterrupt, match="POST returned"):
            lane.review_pr(1810)
    assert module._read(intent)["state"] == "pending"
    intent.unlink()
    raw = module._read(response)
    if response_shape in ("ids-only", "missing-publisher"):
        del raw["publisher"]
    if response_shape == "ids-only":
        del raw["target"]
    elif response_shape == "missing-base":
        del raw["target"]["base_sha"]
    module._save(response, raw)
    before, before_response = outcome.read_bytes(), response.read_bytes()
    assert "publication" not in module._read(outcome)
    assert read_statuses(target.head_sha)[0]["id"] == raw["status_id"]
    binding = dict(expected_head_sha=target.head_sha, expected_base_sha=target.base_sha,
                   expected_run_id=target.run_id, publish_only=True)
    if response_shape == "complete":
        assert lane.review_pr(1810, **binding)["publication"]["id"] == raw["status_id"]
        assert module._read(intent)["state"] == "done"
    else:
        with pytest.raises(module.PublicationNeedsReconcile):
            lane.review_pr(1810, **binding)
        assert lane.publication_needs_reconcile(asdict(target))
        assert not intent.exists() and outcome.read_bytes() == before
    assert lane.gateway.sent == ["pending", "success"] and response.read_bytes() == before_response


@pytest.mark.parametrize("damage", ["base_sha", "context", "state"])
@pytest.mark.parametrize("phase", ["before-post", "after-post"])
def test_r54_pending_receipt_requires_frozen_intent(lane, monkeypatch, damage, phase):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    path = folder / "effects/status-pending.json"
    write = lane.gateway.set_status
    tampered = []

    def send(sha, context, state, description):
        response = write(sha, context, state, description)
        if state == "success" and phase == "after-post":
            corrupt()
        return response

    def corrupt():
        record = module._read(path)
        what = record["what"]
        if damage == "base_sha":
            what["target"]["base_sha"] = "f" * 40
        else:
            what[damage] = "other/check" if damage == "context" else "success"
        module._save(path, record)
        tampered.append(path.read_bytes())

    monkeypatch.setattr(lane.gateway, "set_status", send)
    if phase == "before-post":
        with monkeypatch.context() as gate:
            gate.setitem(lane.gateway.repository, "allow_auto_merge", True)
            with pytest.raises(EffectPending, match="待补发"):
                lane.review_pr(1810)
        corrupt()
    with pytest.raises(module.PublicationNeedsReconcile, match="status-pending"):
        lane.review_pr(1810)
    assert lane.gateway.sent == (["pending"] if phase == "before-post" else ["pending", "success"])
    assert tampered == [path.read_bytes()]
    assert "publication" not in module._read(folder / "outcome.json")
    assert lane.publication_needs_reconcile(asdict(target))


@pytest.mark.parametrize("date", ["Sat, 28 Nov 2026 13:03:48 GMT", None, "invalid"])
def test_r54_reuse_clock_follows_github_not_host(lane, env, monkeypatch, date):
    lane.review_pr(1810)
    _advance_main(lane, env)
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    monkeypatch.setattr(module.time, "time", lambda: module.github_second(STATUS_TIME) + 60)
    monkeypatch.setattr(lane.gateway, "server_date", date)
    if date is not None and date != "invalid":
        lane.gateway.reuse_status_time = STATUS_TIME  # 若误发，GitHub 仍会写在原秒。
    with pytest.raises(EffectPending, match="未发送沿用 success"):
        lane.review_pr(1810)
    outcome = folder / "outcome.json"
    before = outcome.read_bytes()
    saved = module._read(outcome)
    assert saved["verdict"] == "PASS" and "reused_from" in saved and "publication" not in saved
    assert lane.gateway.sent == ["pending", "success", "pending"]
    assert not (folder / "effects/status-success.json").exists()
    binding = dict(expected_head_sha=target.head_sha, expected_base_sha=target.base_sha,
                   expected_run_id=target.run_id, publish_only=True)
    with pytest.raises(EffectPending, match="未发送沿用 success"):
        lane.review_pr(1810, **binding)
    assert outcome.read_bytes() == before and lane.gateway.sent == ["pending", "success", "pending"]
    lane.gateway.server_date = "Sat, 28 Nov 2026 13:03:49 GMT"
    lane.gateway.reuse_status_time = NEXT_STATUS_TIME
    result = lane.review_pr(1810, **binding)
    assert result["run_id"] == target.run_id and result["publication"]["state"] == "success"
    assert lane.gateway.sent == ["pending", "success"] * 2 and _launches(lane) == len(MODELS)


@pytest.mark.parametrize("failure", ["io", "timeout", "unreachable", "different-image", "different-contract",
                                    "different-controller"])
def test_r54_unsent_reuse_admission_distinguishes_unreadable_from_mismatch(lane, env, monkeypatch, failure):
    folder = _interrupt_before_reuse_success(lane, env, monkeypatch)
    target = ReviewTarget(**module._read(folder / "target.json"))
    outcome = folder / "outcome.json"
    before, sent, launches = outcome.read_bytes(), lane.gateway.sent[:], _launches(lane)
    claimed = []
    binding = dict(expected_head_sha=target.head_sha, expected_base_sha=target.base_sha,
                   expected_run_id=target.run_id, publish_only=True, claim_resume=lambda: claimed.append(True))
    run = subprocess.run

    def launch(argv, *args, **kwargs):
        if argv == [*lane.launcher, "--admission-only"]:
            if failure == "io":
                raise OSError(errno.EIO, "launcher I/O")
            if failure == "timeout":
                raise subprocess.TimeoutExpired(argv, 300)
            if failure == "unreachable":
                return subprocess.CompletedProcess(argv, 2, "", "launcher unavailable")
            actual = {"controller_code_head": target.controller_code_head, "image_id": "sha256:" + "1" * 64,
                      "isolation_contract": "1" * 64}
            field, value = {"different-image": ("image_id", "sha256:" + "2" * 64),
                            "different-contract": ("isolation_contract", "2" * 64),
                            "different-controller": ("controller_code_head", "2" * 40)}[failure]
            actual[field] = value
            return subprocess.CompletedProcess(argv, 0, json.dumps(actual), "")
        return run(argv, *args, **kwargs)

    with monkeypatch.context() as fault:
        fault.setattr(subprocess, "run", launch)
        if failure.startswith("different-"):
            result = lane.review_pr(1810, **binding)
            assert result["verdict"] == "STALE"
            assert (folder / result["invalidated_reuse"]["history"]).read_bytes() == before
        else:
            with pytest.raises(module.ReviewEvidenceUnavailable, match="部署准入"):
                lane.review_pr(1810, **binding)
            assert outcome.read_bytes() == before and not list(folder.glob("outcome.reuse-invalidated-*.json"))
    assert not claimed and lane.gateway.sent == sent and _launches(lane) == launches
    assert not (folder / "effects/status-success.json").exists()
    if not failure.startswith("different-"):
        result = lane.review_pr(1810, **binding)
        assert result["run_id"] == target.run_id and result["publication"]["state"] == "success"
        assert lane.gateway.sent == [*sent, "success"] and claimed == [True] and _launches(lane) == launches


@pytest.mark.parametrize("identity", ["creator-only", "matching", "app_id", "app", "both-conflict"])
def test_r55_direct_readback_requires_consistent_remote_app(lane, monkeypatch, identity):
    gateway = lane.gateway
    official = gateway.client.identity.app_id
    statuses = gateway.statuses

    def read(sha):
        rows = statuses(sha)
        for row in rows:
            if row["state"] != "success":
                continue
            if identity in ("matching", "app_id", "both-conflict"):
                row["app_id"] = official + (identity == "app_id")
            if identity in ("matching", "app", "both-conflict"):
                row["app"] = {"id": official + (identity != "matching")}
        return rows

    monkeypatch.setattr(gateway, "statuses", read)
    if identity in ("creator-only", "matching"):
        assert lane.review_pr(1810)["publication"]["state"] == "success"
        return
    with pytest.raises(module.PublicationNeedsReconcile):
        lane.review_pr(1810)
    [row] = lane.status(1810)
    assert "publication" not in row["outcome"]
    assert lane.publication_needs_reconcile(row["target"])
    assert gateway.sent == ["pending", "success"]


@pytest.mark.parametrize("field", ["base_sha", "context", "state", "none"])
def test_r55_interrupted_pending_requires_original_intent_before_readback(lane, field):
    gateway = lane.gateway

    def crash():
        raise KeyboardInterrupt("pending arrived before receipt")

    gateway.after_write = crash
    with pytest.raises(KeyboardInterrupt, match="before receipt"):
        lane.review_pr(1810)
    gateway.after_write = None
    [row] = lane.status(1810)
    target = ReviewTarget(**row["target"])
    folder = lane.state_root / "runs" / target.key
    path = folder / "effects/status-pending.json"
    record = module._read(path)
    assert record["state"] == "pending" and gateway.sent == ["pending"] and _launches(lane) == 0
    if field == "base_sha":
        record["what"]["target"][field] = "f" * 40
    elif field != "none":
        record["what"][field] = {"context": "other/check", "state": "success"}[field]
    module._save(path, record)
    original, claimed = path.read_bytes(), []
    binding = dict(expected_head_sha=target.head_sha, expected_base_sha=target.base_sha,
                   expected_run_id=target.run_id, claim_resume=lambda: claimed.append(True))
    if field == "none":
        assert lane.review_pr(1810, **binding)["publication"]["state"] == "success"
        assert gateway.sent == ["pending", "success"] and claimed == [True]
    else:
        with pytest.raises(module.PublicationNeedsReconcile, match="status-pending"):
            lane.review_pr(1810, **binding)
        assert path.read_bytes() == original and gateway.sent == ["pending"]
        assert not claimed and _launches(lane) == 0 and not (folder / "outcome.json").exists()
        assert lane.publication_needs_reconcile(asdict(target))


@pytest.mark.parametrize("damage", ["none", "metadata-only", "missing-completion", "conflicting-verdict", "conflicting-status", "bad-tail"])
def test_r56_competitor_session_cannot_hide_veto(lane, env, damage):
    competitor = _legacy_auth_stale(lane)
    _seal_stale_history(lane, competitor)
    _advance_main(lane, env)
    origin = lane.review_pr(1810)
    _advance_main(lane, env)
    worker = competitor / MODELS[0]
    session = worker / "session.jsonl"
    records = [json.loads(row) for row in session.read_text().splitlines()]
    if damage == "metadata-only":
        records = records[:1]
    elif damage == "missing-completion":
        records = [row for row in records if row["payload"].get("type") != "task_complete"]
    elif damage in ("conflicting-verdict", "conflicting-status"):
        for row in records:
            payload = row["payload"]
            if payload.get("phase") == "final_answer":
                text = payload["content"][0]
                output = json.loads(text["text"])
                output.update(status="blocked", summary="VERDICT: BLOCK" if damage == "conflicting-verdict" else output["summary"])
                text["text"] = json.dumps(output)
            elif payload.get("type") == "task_complete":
                payload["last_agent_message"] = text["text"]
    session.write_text("".join(json.dumps(row) + "\n" for row in records) + ("[\n" if damage == "bad-tail" else ""))
    launches = _launches(lane)
    result = lane.review_pr(1810)
    assert result["publication"]["state"] == "success"
    if damage == "none":
        assert result["reused_from"]["run_id"] == origin["run_id"] and _launches(lane) == launches
    else:
        assert "reused_from" not in result and _launches(lane) == launches + len(MODELS)
        assert [r["verdict"] for r in result["reviews"]] == ["PASS"] * len(MODELS)


@pytest.mark.parametrize("damage", ["none", "missing-note", "empty-note", "missing-at", "bad-at", "missing-history",
                                    "empty-history", "wrong-original", "missing-original-time", "missing-original-pid"])
def test_r57_reconciled_terminal_requires_original_intent_and_decision(lane, damage):
    sent = _unknown_success_then_reconciled(lane)
    [row] = lane.status(1810)
    target = ReviewTarget(**row["target"])
    folder = lane.state_root / "runs" / target.key
    path = folder / "effects/status-success.json"
    record = module._read(path)
    if damage == "missing-note":
        del record["note"]
    elif damage == "empty-note":
        record["note"] = " "
    elif damage == "missing-at":
        del record["at"]
    elif damage == "bad-at":
        record["at"] = True
    elif damage == "missing-history":
        del record["history"]
    elif damage == "empty-history":
        record["history"] = []
    elif damage == "wrong-original":
        record["history"][-1]["what"]["target"]["run_id"] = "different"
    elif damage == "missing-original-time":
        del record["history"][-1]["sent_at"]
    elif damage == "missing-original-pid":
        del record["history"][-1]["pid"]
    module._save(path, record)
    raw = path.read_bytes()
    assert sent == ["pending", "success"] and [r["state"] for r in lane.gateway.rows] == ["pending"]
    launches = _launches(lane)
    binding = dict(expected_head_sha=target.head_sha, expected_base_sha=target.base_sha,
                   expected_run_id=target.run_id, publish_only=True)
    if damage == "none":
        assert lane.review_pr(1810, **binding)["publication"]["state"] == "success"
        assert lane.gateway.sent == [*sent, "success"] and _launches(lane) == launches
    else:
        # 先记录实际远端请求，再断言异常；父头日志会明确显示二次 POST。
        error = None
        try:
            lane.review_pr(1810, **binding)
        except module.NeedsReconcile as exc:
            error = exc
        assert lane.gateway.sent == sent
        assert error is not None and lane.publication_needs_reconcile(row["target"])
        assert path.read_bytes() == raw and _launches(lane) == launches


@pytest.mark.parametrize("setting", [False, True, None])
def test_r58_final_repository_clock_read_checks_setting(lane, env, monkeypatch, setting):
    folder = _interrupt_before_reuse_success(lane, env, monkeypatch)
    gateway = lane.gateway
    read = gateway.client._send
    repository_reads = 0

    def get(method, path, token, **kwargs):
        nonlocal repository_reads
        response = read(method, path, token, **kwargs)
        if path == f"/repos/{module.REPOSITORY}":
            repository_reads += 1
            if repository_reads == 3:  # 两次发前安全读取通过，最后一次只在跨秒读数改变设置。
                data = response.json()
                if setting is None:
                    del data["allow_auto_merge"]
                else:
                    data["allow_auto_merge"] = setting
                return httpx.Response(200, json=data, headers=response.headers)
        return response

    monkeypatch.setattr(gateway.client, "_send", get)
    target = ReviewTarget(**module._read(folder / "target.json"))
    binding = dict(expected_head_sha=target.head_sha, expected_base_sha=target.base_sha,
                   expected_run_id=target.run_id, publish_only=True)
    before = gateway.sent[:]
    if setting is False:
        assert lane.review_pr(1810, **binding)["publication"]["state"] == "success"
        assert gateway.sent == [*before, "success"]
    else:
        with pytest.raises(EffectPending, match="allow_auto_merge"):
            lane.review_pr(1810, **binding)
        assert gateway.sent == before and not (folder / "effects/status-success.json").exists()
    assert repository_reads == (5 if setting is False else 3)


@pytest.mark.parametrize("damage", ["replayed-read", "bare-retention", "lower-drift", "upper-drift"])
def test_r58_old_stale_seal_requires_independent_originals(lane, env, damage):
    stale = _legacy_auth_stale(lane)
    older = ReviewTarget(**module._read(stale / "target.json"))
    _seal_stale_history(lane, stale, damage=damage)
    lane.gateway.rows = [r for r in lane.gateway.rows if r["sha"] != older.head_sha]
    _advance_main(lane, env)
    lane.review_pr(1810)
    _advance_main(lane, env)
    result = lane.review_pr(1810)
    assert result["verdict"] == "PASS"
    assert "reused_from" not in result and len(result["reviews"]) == 2


@pytest.mark.parametrize("change", ["other-patch", "same-patch"])
def test_r58_resume_compares_selected_origin_not_unrelated_receipts(lane, env, monkeypatch, change):
    initial = copy.deepcopy(lane.gateway.pr)
    _advance_main(lane, env, rewrite="different patch")
    earlier = lane.review_pr(1810)
    lane.gateway.pr = initial
    folder = _interrupt_before_reuse_success(lane, env, monkeypatch)
    target = ReviewTarget(**module._read(folder / "target.json"))
    before = module._read(folder / "outcome.json")
    old = lane.state_root / "runs" / ReviewTarget(**earlier["target"]).key / "outcome.json"
    completed = old.with_name("outcome.delayed")
    receipt = old.parent / MODELS[0] / "receipt.json"
    delayed = receipt.with_name("receipt.delayed")
    old.rename(completed)
    receipt.rename(delayed)
    admit = lane.reuse_admission

    def admission(target, source):
        actual = admit(target, source)
        delayed.rename(receipt)
        completed.rename(old)
        if change == "same-patch":
            old_success = source.outcome["publication"]["id"]
            lane.gateway.rows = [row for row in lane.gateway.rows if row["id"] != old_success]
        return actual

    monkeypatch.setattr(lane, "reuse_admission", admission)
    sent, launched = lane.gateway.sent[:], _launches(lane)
    result = lane.review_pr(1810, expected_head_sha=target.head_sha, expected_base_sha=target.base_sha,
                            expected_run_id=target.run_id, publish_only=True)
    if change == "other-patch":
        assert result["verdict"] == "PASS" and result["reused_from"] == before["reused_from"]
        entry = next(e for e in result["registration_evidence"]["entries"] if e["run_id"] == earlier["run_id"])
        assert entry["completion"] == "PASS" and entry["receipts"][MODELS[0]] == module._evidence_digest(
            receipt.read_bytes())
        assert lane.gateway.sent == [*sent, "success"]
    else:
        assert result["verdict"] == "STALE" and lane.gateway.sent == sent
    assert _launches(lane) == launched


@pytest.mark.parametrize("matching", [True, False])
def test_r58_incomplete_terminal_intent_is_quarantined_before_readback(lane, monkeypatch, matching):
    result = lane.review_pr(1810)
    target = ReviewTarget(**result["target"])
    folder = lane.state_root / "runs" / target.key
    result.pop("publication")
    module._save(folder / "outcome.json", result)
    (folder / "status-success-response.json").unlink()
    journal = folder / "effects/status-success.json"
    module._save(journal, {"state": "pending", "what": module._read(journal)["what"]})
    original = journal.read_bytes()
    if not matching:
        lane.gateway.rows = [row for row in lane.gateway.rows if row["state"] != "success"]
    reads, sent, launches = [], lane.gateway.sent[:], _launches(lane)
    statuses = lane.gateway.statuses

    def read(sha):
        reads.append(sha)
        return statuses(sha)

    monkeypatch.setattr(lane.gateway, "statuses", read)
    with pytest.raises(module.NeedsReconcile):
        lane.review_pr(1810, expected_head_sha=target.head_sha, expected_base_sha=target.base_sha,
                       expected_run_id=target.run_id, publish_only=True)
    assert reads == [] and lane.gateway.sent == sent and _launches(lane) == launches
    assert journal.read_bytes() == original
    assert lane.publication_needs_reconcile(asdict(target))


@pytest.mark.parametrize("state, relation", [("failure", "same"), ("error", "same"),
                                            ("failure", "earlier"), ("failure", "other"),
                                            ("failure", "other-app")])
def test_r58_conflicting_official_origin_terminal_vetoes_reuse(lane, env, state, relation):
    original = lane.review_pr(1810)
    target = ReviewTarget(**original["target"])
    row = next(row for row in lane.gateway.rows if row["state"] == "success")
    other = f"{target.run_id}-other" if relation == "other" else target.run_id
    stamp = "2026-11-28T13:03:47Z" if relation == "earlier" else NEXT_STATUS_TIME
    lane.gateway.rows.append({**row, "id": row["id"] + 10, "state": state,
                              "description": f"run={other} {state}", "created_at": stamp, "updated_at": stamp,
                              **({"app_id": lane.gateway.client.identity.app_id + 1} if relation == "other-app" else {})})
    _advance_main(lane, env)
    result = lane.review_pr(1810)
    assert result["verdict"] == "PASS"
    if relation in ("other", "other-app"):
        assert result["reused_from"]["run_id"] == original["run_id"]
    else:
        assert "reused_from" not in result and len(result["reviews"]) == 2


@pytest.mark.parametrize("replayed", [False, True])
def test_stale_seal_writer_captures_two_distinct_app_responses(lane, monkeypatch, replayed):
    folder = _legacy_auth_stale(lane)
    _seal_stale_history(lane, folder)
    (folder / "status-history-seal.json").unlink()
    registered = module._read(folder / "target.json")
    target = ReviewTarget(**registered)
    calls = []

    def get(method, path, token, *, params):
        assert (method, path, token, params) == (
            "GET", f"/repos/{module.REPOSITORY}/commits/{target.head_sha}/statuses", "fixture",
            {**module.STATUS_PAGE_PARAMS, "page": 1})
        calls.append(path)
        return httpx.Response(200, json=lane.gateway.statuses(target.head_sha), headers={
            "Date": "Sat, 28 Nov 2026 13:03:49 GMT", "X-GitHub-Request-Id": f"ABCD:02:{1 if replayed else len(calls)}",
        })

    monkeypatch.setattr(lane.gateway.client, "_send", get)
    before = lane.gateway.sent[:]
    if replayed:
        with pytest.raises(module.ReviewEvidenceUnavailable, match="有效保留期封存"):
            lane.seal_stale_history(target.run_id)
        assert not (folder / "status-history-seal.json").exists()
    else:
        receipt = lane.seal_stale_history(target.run_id)
        assert receipt == {"run_id": target.run_id, "seal_digest": lane._stale_status_history_seal(
            target, registered, folder, module._read(folder / "outcome.json"))}
        assert lane.seal_stale_history(target.run_id) == receipt  # 不用新的读数覆盖已归档原件。
    assert len(calls) == 2 and lane.gateway.sent == before


@pytest.mark.parametrize("state, damage", [("pending", {"pid": True}), ("failure", {"history": [None]}),
                                          ("error", {"sent_at": -1})])
def test_pending_status_intent_validation_is_shared_by_all_effects(lane, monkeypatch, state, damage):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    publisher = StatusPublisher(lane.gateway, target, folder, lane.state_root / "status-locks")
    if state != "pending":
        publisher.publish("pending")
    path = folder / "effects" / f"status-{state}.json"
    module._save(path, {"state": "pending", "what": {"target": asdict(target), "context": CONTEXT, "state": state},
                        **({"sent_at": 1, "pid": 1, "history": []} | damage)})
    original, sent = path.read_bytes(), lane.gateway.sent[:]

    def unexpected_read(_):
        pytest.fail("损坏的发送日志不能触发状态读回")

    monkeypatch.setattr(lane.gateway, "statuses", unexpected_read)
    with pytest.raises(module.PublicationNeedsReconcile):
        publisher.publish(state)
    assert path.read_bytes() == original and lane.gateway.sent == sent
    assert lane.publication_needs_reconcile(asdict(target))


def _r59_baseline_run(lane, *, completed=True):
    """按冻结 main 的 ReviewTarget、StatusPublisher 和 Journal 写出集合还原原件。"""
    outcome = lane.review_pr(1810)
    target = ReviewTarget(**outcome["target"])
    folder = lane.state_root / "runs" / target.key
    registered = {k: v for k, v in outcome["target"].items() if k not in ("registration_seq", "prior_status_owner")}
    lane._registration_path(1810).unlink()
    lane._waterline_path(1810).unlink()
    module._save(folder / "target.json", registered)
    _legacy_worker_records(folder)
    del outcome["target"]
    outcome["target"] = registered
    for state in ("pending", "success"):
        path = folder / f"effects/status-{state}.json"
        original = module._read(path)
        assert original["state"] == "done"
        module._save(path, {"state": "done", "result": original["result"], "recovered": False,
                            "what": {"target": registered, "context": module.CONTEXT, "state": state}})
    (folder / "status-success-response.json").unlink()  # 冻结 main 从未写独立 success 回执。
    if not completed:
        path = folder / "effects/status-success.json"
        module._save(path, {"state": "pending", "sent_at": 1.0, "pid": 501,
                            "what": {"target": registered, "context": module.CONTEXT, "state": "success"},
                            "history": []})
        outcome.pop("publication")
        lane.gateway.rows.pop(0)  # 已有原发送意图，但网络端未确认终态。
    module._save(folder / "outcome.json", outcome)
    return folder, outcome


def _r59_bytes(folder):
    return {p.relative_to(folder): p.read_bytes() if p.is_file() else None for p in folder.rglob("*")}


@pytest.mark.parametrize("fault", ["503", "429", "timeout", "enabled", "missing-field"])
def test_r59_success_postcheck_settings_retry_by_same_uuid(lane, monkeypatch, fault):
    gateway = lane.gateway
    initial_send = gateway.client._send
    repo_path = f"/repos/{module.REPOSITORY}"
    identity = AppIdentity(5486877, 179444545, module.REPOSITORY_ID, module.REPOSITORY,
                           "newchanlun-deepagents-1742", Path("/unused-fixture.pem"))
    active = True
    reads = []

    def transport(request):
        assert request.method == "GET" and request.url.path == repo_path
        if active and gateway.sent[-1:] == ["success"]:
            reads.append(fault)
            if fault == "timeout":
                raise httpx.ReadTimeout("fixture", request=request)
            if fault in ("503", "429"):
                return httpx.Response(int(fault), json={})
            data = {"id": module.REPOSITORY_ID}
            if fault == "enabled":
                data["allow_auto_merge"] = True
            return httpx.Response(200, json=data)
        return httpx.Response(200, json=gateway.repository)

    with GitHubAppClient(identity, transport=httpx.MockTransport(transport)) as app:
        monkeypatch.setattr(gateway.client, "_request", app._request)
        monkeypatch.setattr(gateway.client, "_send", lambda m, p, t, **kw:
                            app._send(m, p, t, **kw) if p == repo_path else initial_send(m, p, t, **kw))
        temporary = fault in ("503", "429", "timeout")
        error = module.ReviewEvidenceUnavailable if temporary else module.PublicationNeedsReconcile
        with pytest.raises(error):
            lane.review_pr(1810)
        [row] = lane.status(1810)
        target = ReviewTarget(**row["target"])
        folder = lane.state_root / "runs" / target.key
        journal = module._read(folder / "effects/status-success.json")
        marker = module._read(folder / "pending-publication-reconcile.json")
        assert reads == [fault] and journal["state"] == "done"
        assert marker["status_id"] == journal["result"]["id"] == gateway.rows[0]["id"]
        assert lane.retry_success_postcheck(target) is temporary
        active = False
        kwargs = dict(expected_head_sha=target.head_sha, expected_base_sha=target.base_sha,
                      expected_run_id=target.run_id, publish_only=True,
                      claim_resume=lambda: pytest.fail("写后重验不得消耗发送认领"))
        if temporary:
            assert marker["postcheck_retry"] is True
            assert lane.review_pr(1810, **kwargs)["publication"] == journal["result"]
        else:
            assert "postcheck_error" in marker
            with pytest.raises(module.PublicationNeedsReconcile):
                lane.review_pr(1810, **kwargs)
        assert gateway.sent == ["pending", "success"]


@pytest.mark.parametrize("field", ["head_sha", "run_id", "publisher", "exact"])
def test_r59_reconcile_validates_pending_intent_before_writing(lane, monkeypatch, capsys, field):
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    state = "success" if field == "publisher" else "pending"
    path = folder / f"effects/status-{state}.json"
    what = {"target": asdict(target), "context": module.CONTEXT, "state": state}
    if field == "publisher":
        what["publisher"] = {**module._publisher(lane.gateway), "app_id": 1}
    elif field == "head_sha":
        what["target"][field] = "f" * 40
    elif field == "run_id":
        what["target"][field] = str(uuid.uuid4())
    module._save(path, {"state": "pending", "sent_at": 1.0, "pid": 501, "what": what, "history": []})
    before = path.read_bytes()

    # 不读取私钥；官方发布者来自宿主身份配置的默认值。
    local = ExternalReview(None, state_root=lane.state_root)
    monkeypatch.setattr(module, "ExternalReview", lambda _: local)
    code = module.main(["reconcile", "--run-id", target.run_id, "--note", "离线夹具：已确认未生效"])
    output = json.loads(capsys.readouterr().out)
    if field == "exact":
        assert code == 0 and output["state"] == "reconciled_not_applied"
    else:
        assert code == module.RECONCILE_EXIT and "绑定不符" in output["reason"]
        assert path.read_bytes() == before
    assert not lane.gateway.sent


def test_r60_target_get_429_after_success_is_retryable(lane, monkeypatch):
    gateway = lane.gateway
    identity = AppIdentity(5486877, 179444545, module.REPOSITORY_ID, module.REPOSITORY,
                           "newchanlun-deepagents-1742", Path("/unused-fixture.pem"))
    limited = True
    reads = []

    def transport(request):
        assert (request.method, request.url.path) == ("GET", f"/repos/{module.REPOSITORY}/pulls/1810")
        if limited and gateway.sent[-1:] == ["success"]:
            [journal] = (lane.state_root / "runs").glob("*/effects/status-success.json")
            assert module._read(journal)["state"] == "done"
            reads.append(request.url.path)
            return httpx.Response(429, json={})
        return httpx.Response(200, json=gateway.pr)

    with GitHubAppClient(identity, transport=httpx.MockTransport(transport)) as client:
        client._token, client._expires_at = "fixture", 99999999999
        monkeypatch.setattr(gateway, "get_pr", ReviewGateway(client).get_pr)
        with pytest.raises(module.ReviewEvidenceUnavailable):
            lane.review_pr(1810)
        [row] = lane.status(1810)
        target = ReviewTarget(**row["target"])
        folder = lane.state_root / "runs" / target.key
        marker = module._read(folder / "pending-publication-reconcile.json")
        journal = module._read(folder / "effects/status-success.json")
        assert marker == {"run_id": target.run_id, "effect": "status-success",
                          "status_id": journal["result"]["id"], "postcheck_retry": True}
        assert len(reads) == 1 and lane.retry_success_postcheck(target)
        limited = False
        result = lane.review_pr(1810, expected_head_sha=target.head_sha, expected_base_sha=target.base_sha,
                                expected_run_id=target.run_id, publish_only=True,
                                claim_resume=lambda: pytest.fail("写后重验不得认领第二次发送"))
        assert result["run_id"] == target.run_id and result["publication"] == journal["result"]
        assert gateway.sent == ["pending", "success"] and _launches(lane) == len(MODELS)


@pytest.mark.parametrize("case", ["bound-refusal", "unbound-refusal", "foreign-refusal", "foreign-success"])
def test_r60_startup_receipt_requires_original_binding(lane, monkeypatch, case):
    run_review = lane.run_review
    model = MODELS[0]

    def review(target, reviewer, folder):
        if reviewer != model:
            return run_review(target, reviewer, folder)
        worker = folder / reviewer
        worker.mkdir(mode=0o700)
        launch = {"run_id": target.run_id, "launch_id": str(uuid.uuid4()), "pr_number": target.pr_number,
                  "model": reviewer, "head_sha": target.head_sha, "base_sha": target.base_sha,
                  "merge_base_sha": target.merge_base_sha, "controller_code_head": target.controller_code_head,
                  "checkout": str(lane.checkout_root / target.run_id / reviewer), "mode": "review",
                  "prompt": "fixture launch", "target": asdict(target)}
        module._save(worker / "launch.json", launch)
        receipt = {**launch, "status": "failed", "sandbox": "docker-read-only", "phase": "checkout",
                   "exit_code": None, "result": None, "session_id": None, "turn_completed": False,
                   "container_closed": True, "failure_reason": "Error"}
        receipt.pop("prompt")
        if case == "unbound-refusal":
            receipt = {key: value for key, value in receipt.items() if key not in launch}
            receipt.update(mode="review", phase="launch")
        if case.startswith("foreign-"):
            receipt["launch_id"] = str(uuid.uuid4())
        if case == "foreign-success":
            receipt.update(status="completed", phase="completed", exit_code=0, turn_completed=True,
                           result={"status": "completed", "summary": "VERDICT: PASS", "findings": [], "validation": []})
        module._save(worker / "receipt.json", receipt)
        return run_review(target, reviewer, folder)

    with monkeypatch.context() as patch:
        patch.setattr(lane, "run_review", review)
        if case == "bound-refusal":
            result = lane.review_pr(1810)
            assert result["verdict"] == "FAILED" and result["publication"]["state"] == "error"
            assert lane.gateway.sent == ["pending", "error"]
            assert lane.review_pr(1810) == result
        else:
            with pytest.raises(module.OutcomeNeedsReconcile):
                lane.review_pr(1810)
            assert lane.gateway.sent == ["pending"]
            [folder] = (lane.state_root / "runs").glob("*/outcome-reconcile.json")
            assert not folder.with_name("outcome.json").exists()


@pytest.mark.parametrize("readback", ["resume", "sweep", "reused-resume"])
def test_r60_app_switch_retains_pending_success_write_identity(lane, env, monkeypatch, readback):
    if readback == "reused-resume":
        lane.review_pr(1810)
        _advance_main(lane, env)
    real_save = module._save

    def save(path, value):
        real_save(path, value)
        if path.name == "status-success-response.json":
            raise KeyboardInterrupt("POST 响应已保存，发送日志尚未 done")

    with monkeypatch.context() as cut:
        cut.setattr(module, "_save", save)
        with pytest.raises(KeyboardInterrupt):
            lane.review_pr(1810)
    head = lane.gateway.pr["head"]["sha"]
    [registered] = [r for r in lane._registration(1810).targets.values() if r["head_sha"] == head]
    target = ReviewTarget(**registered)
    folder = lane.state_root / "runs" / target.key
    response = module._read(folder / "status-success-response.json")
    journal = folder / "effects/status-success.json"
    outcome = folder / "outcome.json"
    sent = ["pending", "success"] * (2 if readback == "reused-resume" else 1)
    before = journal.read_bytes(), outcome.read_bytes(), (folder / "status-success-response.json").read_bytes()
    saved = module._read(outcome)
    assert module._read(journal)["state"] == "pending" and "publication" not in saved
    assert ("reused_from" in saved) == (readback == "reused-resume")
    assert response["publisher"] == module._publisher(lane.gateway)
    lane.gateway.client.identity.app_id = 5664795
    lane.gateway.bot = "newchanlun-review-gate[bot]"
    if readback == "sweep":
        [row], _ = lane.registration_status(1810, persist_reconcile=True,
                                            publication_scope=(target.base_sha, target.head_sha,
                                                               module._publisher(lane.gateway)))
        assert row["needs_reconcile"] and row["outcome"] is None
    else:
        with pytest.raises(module.PublicationNeedsReconcile):
            lane.review_pr(1810, expected_head_sha=target.head_sha, expected_base_sha=target.base_sha,
                           expected_run_id=target.run_id, publish_only=True)
    marker = module._read(folder / "pending-publication-reconcile.json")
    assert marker["run_id"] == target.run_id and marker["effect"] == "status-success"
    assert marker["status_id"] == response["status_id"] and marker["publisher"] == response["publisher"]
    assert not (folder / "outcome-reconcile.json").exists()
    assert before == (journal.read_bytes(), outcome.read_bytes(), (folder / "status-success-response.json").read_bytes())
    assert lane.gateway.sent == sent and _launches(lane) == len(MODELS)


def test_r60_migrate_stale_leaves_unsealed_baseline_run_untouched(lane):
    folder, outcome = _r59_baseline_run(lane)
    registered = outcome["target"]
    target = ReviewTarget(**registered)
    outcome.pop("publication")
    outcome.update(verdict="STALE", reason="旧 controller 在发布终态前失去连接")
    module._save(folder / "outcome.json", outcome)
    (folder / "effects/status-success.json").unlink()
    lane.gateway.rows.pop(0)
    lane.gateway.sent.pop()
    with module.head_status(lane.state_root / "status-locks", target.repository_id, target.head_sha) as owner:
        owner.take(target.run_id, registered)
    assert [r["verdict"] for r in outcome["reviews"]] == ["PASS", "PASS"]
    assert lane.gateway.sent == ["pending"]
    assert lane._registration(1810).order() == {target.run_id: 1}
    git(lane.source, "commit", "--allow-empty", "-qm", "controller redeployed")
    (folder / "owner.lock").unlink()  # 旧轮即使没有锁文件也不能被迁移入口写入。
    before = _r59_bytes(folder)
    try:
        result = lane.migrate_stale(1810, 1)
    except module.NeedsReconcile as error:
        assert "seal-legacy" in str(error)
    else:
        pytest.fail(f"未拒绝未封存旧轮：{result['verdict']} / {result.get('publication')}")
    assert _r59_bytes(folder) == before
    assert lane.gateway.sent == ["pending"] and _launches(lane) == len(MODELS)


@pytest.mark.parametrize("fault", ["failure", "unreadable", "other-run", "none"])
@pytest.mark.parametrize("phase", ["select", "confirm"])
def test_r61_all_older_same_patch_rounds_require_remote_evidence(lane, env, monkeypatch, fault, phase):
    first = lane.review_pr(1810)
    _advance_main(lane, env)
    with monkeypatch.context() as direct:
        direct.setattr(lane, "reuse_admission", lambda *_: None)
        source = lane.review_pr(1810)
    assert "reused_from" not in source and first["target"]["patch_id"] == source["target"]["patch_id"]
    first_target = ReviewTarget(**first["target"])
    assert first_target.head_sha != source["target"]["head_sha"]
    _advance_main(lane, env)
    if phase == "confirm":
        # 远端已接收 success，但进程还没读回。使用冻结发送枚举复验。
        def interrupt():
            if lane.gateway.sent[-1] == "success":
                raise KeyboardInterrupt

        lane.gateway.after_write = interrupt
        with pytest.raises(KeyboardInterrupt):
            lane.review_pr(1810)
        lane.gateway.after_write = None
    read = lane.gateway.statuses
    seen = []

    def statuses(head):
        seen.append(head)
        rows = read(head)
        if head != first_target.head_sha:
            return rows
        if fault == "unreadable":
            raise TimeoutError("较早同补丁轮的完整状态页不可读")
        if fault in ("failure", "other-run"):
            other = first_target if fault == "failure" else module.replace(first_target, run_id=str(uuid.uuid4()))
            rows.insert(0, {**rows[0], "id": 90, "state": "failure",
                            "description": module._status_description(other, "failure")})
        return rows

    monkeypatch.setattr(lane.gateway, "statuses", statuses)
    forbidden = fault in ("failure", "unreadable")
    if phase == "select":
        result = lane.review_pr(1810)
        if forbidden:
            assert "reused_from" not in result and len(result["reviews"]) == 2
        else:
            assert result["reused_from"]["run_id"] == source["run_id"]
    else:
        current = lane.gateway.pr
        row = next(module._read(p) for p in (lane.state_root / "runs").glob("*/target.json")
                   if module._read(p)["head_sha"] == current["head"]["sha"])
        target = ReviewTarget(**row)
        folder = lane.state_root / "runs" / target.key
        before = lane.gateway.sent[:]
        resume = dict(expected_head_sha=target.head_sha, expected_base_sha=target.base_sha,
                      expected_run_id=target.run_id, publish_only=True)
        if forbidden:
            error = module.OutcomeNeedsReconcile if fault == "failure" else module.ReviewEvidenceUnavailable
            with pytest.raises(error):
                lane.review_pr(1810, **resume)
            assert "publication" not in module._read(folder / "outcome.json")
        else:
            assert lane.review_pr(1810, **resume)["reused_from"]["run_id"] == source["run_id"]
        assert lane.gateway.sent == before
    assert first_target.head_sha in seen


def test_r61_unsequenced_legacy_default_omission_cannot_execute(lane):
    folder, saved = _r59_baseline_run(lane)
    registered = saved["target"]
    registered.pop("reuse_planned")
    module._save(folder / "target.json", registered)
    saved.pop("publication")
    module._save(folder / "outcome.json", {**saved, "verdict": "STALE", "reason": "旧在途轮"})
    for state in ("pending", "success"):
        path = folder / f"effects/status-{state}.json"
        if state == "success":
            path.unlink()
        else:
            pending = module._read(path)
            pending["what"]["target"] = registered
            module._save(path, pending)
    lane.gateway.rows.pop(0)
    lane.gateway.sent.pop()
    target = ReviewTarget(**registered)
    with module.head_status(lane.state_root / "status-locks", target.repository_id, target.head_sha) as owner:
        owner.take(target.run_id, registered)
    git(lane.source, "commit", "--allow-empty", "-qm", "new controller")
    (folder / "owner.lock").unlink()
    before = _r59_bytes(folder)
    try:
        migrated = lane.migrate_stale(1810, 1)
    except module.NeedsReconcile as error:
        assert "seal-legacy" in str(error)
    else:
        pytest.fail(f"无账本序号的迁移竟返回 {migrated['verdict']}，远端写入：{lane.gateway.sent}")
    with pytest.raises(module.NeedsReconcile, match="seal-legacy"):
        lane.review_pr(1810, expected_head_sha=target.head_sha,
                       expected_base_sha=target.base_sha, expected_run_id=target.run_id, publish_only=True)
    assert _r59_bytes(folder) == before and lane.gateway.sent == ["pending"]


@pytest.mark.parametrize("flavor,damage", [
    (flavor, damage) for flavor in ("recovered", "migrated")
    for damage in ("none", "missing-history", "forged-history", "other-round", "remote")
] + [("migrated", "bad-admission")])
def test_r61_readonly_legacy_stale_recovery_uses_originals(lane, flavor, damage):
    folder, saved = _r59_baseline_run(lane)
    registered = saved["target"]
    history = folder / "outcome.stale-1234567890123456789.json"
    original = {k: v for k, v in saved.items() if k != "publication"}
    original.update(verdict="STALE", reason="旧 controller 在发布终态前认证失败")
    saved["recovered_from_stale"] = {"history": history.name, "reason": original["reason"]}
    if flavor == "migrated":
        git(lane.source, "commit", "--allow-empty", "-qm", "newly admitted controller")
        publisher = git(lane.source, "rev-parse", "HEAD")
        admission = lane._deployment_admission(publisher)
        saved["migrated"] = {"review_controller": registered["controller_code_head"],
                             "publisher_controller": publisher, "publisher_admission": admission}
        if damage == "bad-admission":
            saved["migrated"]["publisher_admission"]["controller_code_head"] = registered["controller_code_head"]
    if damage == "forged-history":
        original["reviews"] = [{**original["reviews"][0], "verdict": "BLOCK"}, original["reviews"][1]]
    if damage == "other-round":
        original["run_id"] = str(uuid.uuid4())
    if damage != "missing-history":
        module._save(history, original)
    if damage == "remote":
        lane.gateway.rows[0]["app_id"] = 1
    module._save(folder / "outcome.json", saved)
    (folder / "owner.lock").unlink()
    before = _r59_bytes(folder)
    resume = dict(expected_head_sha=registered["head_sha"], expected_base_sha=registered["base_sha"],
                  expected_run_id=registered["run_id"], publish_only=True)
    if damage == "none":
        assert lane.review_pr(1810, **resume) == saved
    else:
        with pytest.raises(module.NeedsReconcile):
            lane.review_pr(1810, **resume)
    assert _r59_bytes(folder) == before and lane.gateway.sent == ["pending", "success"]


@pytest.mark.parametrize("headers", [{"X-RateLimit-Remaining": "0"}, {"Retry-After": "30"},
                                     {"X-RateLimit-Remaining": "12"}], ids=["remaining", "retry-after", "permission"])
def test_r61_success_postcheck_distinguishes_rate_limit_403(lane, monkeypatch, headers):
    gateway = lane.gateway
    original = gateway.client._send
    active = True

    def send(method, path, token, **kwargs):
        if active and gateway.sent[-1:] == ["success"] and path == f"/repos/{module.REPOSITORY}":
            return httpx.Response(403, json={}, headers=headers)
        return original(method, path, token, **kwargs)

    monkeypatch.setattr(gateway.client, "_send", send)
    temporary = headers.get("X-RateLimit-Remaining") == "0" or "Retry-After" in headers
    expected = module.ReviewEvidenceUnavailable if temporary else module.PublicationNeedsReconcile
    with pytest.raises(expected):
        lane.review_pr(1810)
    [row] = lane.status(1810)
    target = ReviewTarget(**row["target"])
    folder = lane.state_root / "runs" / target.key
    mark = module._read(folder / "pending-publication-reconcile.json")
    assert mark["status_id"] == gateway.rows[0]["id"] and lane.retry_success_postcheck(target) is temporary
    active = False
    resume = dict(expected_head_sha=target.head_sha, expected_base_sha=target.base_sha,
                  expected_run_id=target.run_id, publish_only=True,
                  claim_resume=lambda: pytest.fail("写后读回不得重新发送"))
    if temporary:
        assert mark["postcheck_retry"] and "postcheck_error" not in mark
        assert lane.review_pr(1810, **resume)["publication"]["id"] == mark["status_id"]
    else:
        assert mark["postcheck_error"] and "postcheck_retry" not in mark
        with pytest.raises(module.PublicationNeedsReconcile):
            lane.review_pr(1810, **resume)
    assert gateway.sent == ["pending", "success"]


def _r62_unsent_direct_pass(lane, monkeypatch):
    with monkeypatch.context() as cut:
        cut.setitem(lane.gateway.repository, "allow_auto_merge", True)
        with pytest.raises(EffectPending, match="保留 PASS 待补发"):
            lane.review_pr(1810)
    [row] = lane.status(1810)
    target = ReviewTarget(**row["target"])
    return target, lane.state_root / "runs" / target.key


def _r62_resume(target):
    return dict(expected_head_sha=target.head_sha, expected_base_sha=target.base_sha,
                expected_run_id=target.run_id, publish_only=True)


@pytest.mark.parametrize("trace", ["same-run", "foreign-run", "foreign-context", "pending"])
def test_r62_s1_unbound_terminal_trace_is_not_a_receipt(lane, monkeypatch, trace):
    target, folder = _r62_unsent_direct_pass(lane, monkeypatch)
    pending = lane.gateway.rows[0]
    # 旧终态存在，但当前最新仍是确认过的 pending；不能靠「最新状态」挡第二次发送。
    historical = {**pending, "id": 80, "context": CONTEXT.upper(),
                  "created_at": "2026-11-28T13:03:47Z", "state": "failure",
                  "description": f"legacy status (run: {target.run_id.upper()}); not a receipt"}
    if trace == "foreign-run":
        historical["description"] = f"legacy status (run: {uuid.uuid4()})"
    elif trace == "foreign-context":
        historical["context"] = "unrelated/review"
    elif trace == "pending":
        historical["state"] = "pending"
    lane.gateway.rows.append(historical)
    original = (folder / "outcome.json").read_bytes()
    if trace == "same-run":
        with pytest.raises(module.PublicationNeedsReconcile):
            lane.review_pr(1810, **_r62_resume(target))
        assert lane.gateway.sent == ["pending"]
        assert not (folder / "effects/status-success.json").exists()
        assert (folder / "outcome.json").read_bytes() == original
    else:
        assert lane.review_pr(1810, **_r62_resume(target))["publication"]["state"] == "success"
        assert lane.gateway.sent == ["pending", "success"]


@pytest.mark.parametrize("history", ["empty", "missing-id", "visible", "sealed", "invalid-seal"])
def test_r62_s2_earlier_competitor_needs_its_published_status(lane, env, monkeypatch, history):
    older = lane.review_pr(1810)
    prior = ReviewTarget(**older["target"])
    folder = lane.state_root / "runs" / prior.key
    if history in ("sealed", "invalid-seal"):
        _seal_stale_history(lane, folder, damage="replayed-read" if history == "invalid-seal" else None)
    _advance_main(lane, env)
    with monkeypatch.context() as direct:
        direct.setattr(lane, "reuse_admission", lambda *_: None)
        source = lane.review_pr(1810)
    _advance_main(lane, env)
    if history != "visible":
        lane.gateway.rows = [row for row in lane.gateway.rows if row["sha"] != prior.head_sha
                             or history == "missing-id" and row["id"] != older["publication"]["id"]]
    result = lane.review_pr(1810)
    if history in ("visible", "sealed"):
        assert result["reused_from"]["run_id"] == source["run_id"]
        assert not result["reviews"]
        if history == "sealed":
            entry = next(e for e in result["registration_evidence"]["entries"] if e["run_id"] == prior.run_id)
            assert entry["status_history_seal_digest"] == module._evidence_digest(
                module._read(folder / "status-history-seal.json"))
            sent = lane.gateway.sent[:]
            target = ReviewTarget(**result["target"])
            assert lane.review_pr(1810, **_r62_resume(target)) == result
            lane.gateway.rows.append({"id": 90, "sha": prior.head_sha, "context": CONTEXT, "state": "failure",
                                      "description": module._status_description(prior, "failure"),
                                      "creator": {"login": lane.gateway.bot, "type": "Bot"}})
            with pytest.raises(module.OutcomeNeedsReconcile):
                lane.review_pr(1810, **_r62_resume(target))
            assert lane.gateway.sent == sent
    else:
        assert len(result["reviews"]) == len(MODELS) and "reused_from" not in result


@pytest.mark.parametrize("pending", ["missing", "foreign", "valid"])
def test_r62_s3_confirmed_success_still_requires_its_pending(lane, pending):
    outcome = lane.review_pr(1810)
    target = ReviewTarget(**outcome["target"])
    folder = lane.state_root / "runs" / target.key
    path = folder / "effects/status-pending.json"
    if pending == "missing":
        path.unlink()
    elif pending == "foreign":
        record = module._read(path)
        record["what"]["target"]["run_id"] = str(uuid.uuid4())
        module._save(path, record)
    if pending == "valid":
        assert lane.review_pr(1810, **_r62_resume(target)) == outcome
    else:
        with pytest.raises(module.NeedsReconcile):
            lane.review_pr(1810, **_r62_resume(target))
        assert lane.publication_needs_reconcile(outcome["target"])
        assert module._read(folder / "outcome.json") == outcome
    assert lane.gateway.sent == ["pending", "success"]


@pytest.mark.parametrize(("state", "shape"), [("failure", "pending"), ("error", "pending"),
                                              ("failure", "done"), ("error", "invalid"),
                                              ("error", "not-applied")])
def test_r62_a1_resume_pass_reconciles_conflicting_terminal_journals(lane, monkeypatch, state, shape):
    target, folder = _r62_unsent_direct_pass(lane, monkeypatch)
    journal = module.Journal(folder / "effects")
    effect = f"status-{state}"
    record = {"state": "pending", "what": {"target": asdict(target), "context": CONTEXT, "state": state},
              "sent_at": 1.0, "pid": 100, "history": []}
    journal._save(effect, record)
    if shape == "not-applied":
        journal.reconcile_not_applied(effect, "fixture: no write")
    elif shape != "pending":
        journal._save(effect, {**record, "state": shape})
    original = journal.path(effect).read_bytes()
    saved = (folder / "outcome.json").read_bytes()
    if shape == "not-applied":
        assert lane.review_pr(1810, **_r62_resume(target))["publication"]["state"] == "success"
        assert lane.gateway.sent == ["pending", "success"]
    else:
        with pytest.raises(module.NeedsReconcile):
            lane.review_pr(1810, **_r62_resume(target))
        assert lane.gateway.sent == ["pending"]
        assert (folder / "outcome.json").read_bytes() == saved
        assert not journal.path("status-success").exists()
    assert journal.path(effect).read_bytes() == original


@pytest.mark.parametrize("case", ["changed-enumeration", "wrong-old-binding", "write-rejected"])
def test_r62_a2_reconciled_reuse_revalidates_old_then_binds_new(lane, env, monkeypatch, case):
    initial = copy.deepcopy(lane.gateway.pr)
    _advance_main(lane, env, rewrite="different patch")
    earlier = lane.review_pr(1810)
    earlier_path = lane.state_root / "runs" / ReviewTarget(**earlier["target"]).key / "outcome.json"
    delayed = earlier_path.with_suffix(".delayed")
    earlier_path.rename(delayed)
    lane.gateway.pr = initial
    source = lane.review_pr(1810)
    _advance_main(lane, env)
    sent = _unknown_success_then_reconciled(lane)
    target = lane.target(1810, 1)
    folder = lane.state_root / "runs" / target.key
    journal = module.Journal(folder / "effects")
    effect = "status-success"
    record = journal.load(effect)
    old_proof = module._read(folder / "outcome.json")["registration_evidence"]
    old_digest = module._evidence_digest(old_proof)
    assert record["what"]["reuse_evidence_digest"] == old_digest
    delayed.rename(earlier_path)
    if case == "wrong-old-binding":
        record["what"]["reuse_evidence_digest"] = "sha256:" + "0" * 64
        record["history"][-1]["what"]["reuse_evidence_digest"] = "sha256:" + "0" * 64
        journal._save(effect, record)
        original = journal.path(effect).read_bytes()
        with pytest.raises(module.NeedsReconcile):
            lane.review_pr(1810, **_r62_resume(target))
        assert journal.path(effect).read_bytes() == original and lane.gateway.sent == sent
        return
    if case == "write-rejected":
        with monkeypatch.context() as fault:
            def reject(*args):
                raise module.RequestNotSent("fixture")
            fault.setattr(lane.gateway, "set_status", reject)
            with pytest.raises(module.RequestNotSent):
                lane.review_pr(1810, **_r62_resume(target))
        assert journal.load(effect) == record and lane.gateway.sent == sent
    result = lane.review_pr(1810, **_r62_resume(target))
    proof = result["registration_evidence"]
    assert result["reused_from"]["run_id"] == source["run_id"]
    assert next(e for e in proof["entries"] if e["run_id"] == earlier["run_id"])["completion"] == "PASS"
    new_digest = module._evidence_digest(proof)
    assert new_digest != old_digest and journal.load(effect)["what"]["reuse_evidence_digest"] == new_digest
    assert lane.gateway.sent == [*sent, "success"]


@pytest.mark.parametrize(("code", "headers"), [(429, {}), (403, {"X-RateLimit-Remaining": "0"}),
                                              (403, {"Retry-After": "30"}), (403, {}), (401, {})],
                         ids=["429", "remaining", "retry-after", "permission", "auth"])
def test_r62_a3_installation_refresh_rate_limit_is_a_postcheck_retry(lane, monkeypatch, code, headers):
    gateway = lane.gateway
    identity = AppIdentity(gateway.client.identity.app_id, 179444545, module.REPOSITORY_ID, module.REPOSITORY,
                           "newchanlun-deepagents-1742", Path("/unused-fixture.pem"))
    limited = True
    refreshes = []
    api = f"/repos/{module.REPOSITORY}"
    installation = f"/app/installations/{identity.installation_id}"

    def transport(request):
        path = request.url.path
        if path == "/app":
            return httpx.Response(200, json={"id": identity.app_id, "slug": identity.app_slug})
        if path == installation:
            return httpx.Response(200, json={"id": identity.installation_id, "app_id": identity.app_id,
                "app_slug": identity.app_slug, "account": {"login": identity.repository.split("/")[0]},
                "repository_selection": "selected", "suspended_at": None,
                "permissions": dict(identity.installation_permissions)})
        if path == installation + "/access_tokens":
            assert request.method == "POST"
            refreshes.append(path)
            if limited:
                return httpx.Response(code, headers=headers)
            return httpx.Response(201, json={"token": "fixture", "expires_at": "2099-01-01T00:00:00Z",
                                             "permissions": TOKEN_PERMISSIONS})
        assert request.method == "GET"
        if path == api:
            return httpx.Response(200, json=gateway.repository)
        assert path == api + "/pulls"
        return httpx.Response(200, json=[gateway.pr])

    monkeypatch.setattr("pilot1742.github_app._read_private_key", lambda _: b"fixture")
    monkeypatch.setattr("pilot1742.github_app.jwt.encode", lambda *a, **k: "fixture-jwt")
    client_type = getattr(module, "ReviewAppClient", GitHubAppClient)
    with client_type(identity, permissions=TOKEN_PERMISSIONS, transport=httpx.MockTransport(transport)) as client:
        client._token, client._expires_at = "fixture", 99999999999
        monkeypatch.setattr(gateway, "client", client)

        def expire_after_write():
            if gateway.sent[-1] == "success":
                client._expires_at = 0

        gateway.after_write = expire_after_write
        temporary = code == 429 or bool(headers)
        expected = module.ReviewEvidenceUnavailable if temporary else module.PublicationNeedsReconcile
        with pytest.raises(expected):
            lane.review_pr(1810)
        [row] = lane.status(1810)
        target = ReviewTarget(**row["target"])
        folder = lane.state_root / "runs" / target.key
        mark = module._read(folder / "pending-publication-reconcile.json")
        assert mark["status_id"] == gateway.rows[0]["id"]
        assert len(refreshes) == 1 and lane.retry_success_postcheck(target) is temporary
        limited = False
        resume = _r62_resume(target)
        if temporary:
            assert mark["postcheck_retry"] and "postcheck_error" not in mark
            result = lane.review_pr(1810, **resume, claim_resume=lambda: pytest.fail("unexpected send claim"))
            assert result["run_id"] == target.run_id and result["publication"]["id"] == mark["status_id"]
            assert len(refreshes) == 2
        else:
            assert mark["postcheck_error"] and "postcheck_retry" not in mark
            with pytest.raises(module.PublicationNeedsReconcile):
                lane.review_pr(1810, **resume)
    assert gateway.sent == ["pending", "success"]


@pytest.mark.parametrize("same_head", [True, False], ids=["existing-head", "fresh-head"])
def test_r62_a4_reuse_checks_one_history_per_head_per_pass(lane, env, monkeypatch, same_head):
    origin = lane.review_pr(1810)
    target_heads = {origin["target"]["head_sha"]}
    for _ in range(5):
        _advance_main(lane, env)
        result = lane.review_pr(1810)
        assert result["reused_from"]["run_id"] == origin["run_id"]
        target_heads.add(result["target"]["head_sha"])
    if not same_head:
        _advance_main(lane, env)
    data = load_target(lane.gateway, 1810)
    reads = []
    read = lane.gateway.statuses

    def statuses(sha):
        reads.append(sha)
        return read(sha)

    monkeypatch.setattr(lane.gateway, "statuses", statuses)
    assert lane.would_reuse(data) is not same_head
    if same_head:
        assert not reads
    else:
        assert set(reads) == target_heads and len(reads) == len(target_heads)
        # A new pass must not reuse the previous pass's cached approval.
        lane.gateway.rows = [row for row in lane.gateway.rows if row["id"] != origin["publication"]["id"]]
        assert not lane.would_reuse(data)
