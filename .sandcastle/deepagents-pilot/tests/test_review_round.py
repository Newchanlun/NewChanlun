"""#1928：通过真实宿主入口、隔离监督替身和本地 Git 快照验证单轮裁决。"""
import json
from pathlib import Path

import pytest
from conftest import git
from test_external_review import _advance_main, _modes
from test_external_review import lane as lane  # pytest fixtures
from test_external_review import vm_trims as vm_trims

from pilot1742 import external_review as review
from pilot1742.delivery import EffectPending, Stale
from pilot1742.domain import MODEL_FAMILY
from pilot1742.patch_read import covered_whole_patch_files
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


@pytest.mark.parametrize(("entries", "expected", "reason"), [
    ({"fake-verifier-max-lines": "8"}, "FAILED", "未完整读取"),
    ({"fake-verifier-cmd": "git show HEAD"}, "FAILED", "未完整读取"),
    ({"fake-verifier-cmd": _DIFF + " -- changed-0"}, "FAILED", "未完整读取"),
    ({"fake-verifier-cmd": _DIFF + " -- changed-0\n" + _DIFF + " -- changed-1"}, "PASS", ""),
    ({"fake-mode-grok-4.7": "VERIFIED:notool"}, "FAILED", "未完整读取"),
    ({"fake-mode-grok-4.7": "PASS"}, "FAILED", "VERDICT 不符"),
    ({"fake-verify": '["不是 JSON"]'}, "FAILED", "JSON"),
    ({"fake-verify": "[]"}, "FAILED", "缺少核实结论"),
    ({"fake-verifier-session": review.MODELS[0]}, "FAILED", "session"),
])
def test_verifier_coverage_and_protocol(lane, entries, expected, reason):
    _important(lane)
    _put(lane, "fake-verify", json.dumps("不成立"))
    for name, value in entries.items():
        if value == "git show HEAD":
            _last_commit_only(lane)
        else:
            _put(lane, name, value)
    result = lane.review_pr(1810)
    assert result["verdict"] == expected
    if expected == "FAILED":
        assert result["state"] == "error" and result["graded_round"] is None
        assert reason in result["verifier"]["reason"] + result["failure_reason"]
    else:
        assert result["state"] == "success"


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


def test_live_verifier_is_adopted_after_temporary_process_table_error(lane, monkeypatch):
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
        rows = real_ps()
        if not failed and (worker / "process.json").exists():
            assert review.supervisor_alive(worker, rows)
            assert not (worker / "receipt.json").exists()
            failed = True
            raise OSError("temporary ps failure")
        return rows

    adopted = False

    def release_live_verifier():
        nonlocal adopted
        rows = real_ps()
        if hold.exists() and review.supervisor_alive(worker, rows):
            hold.unlink()
            adopted = True
        return rows

    try:
        with monkeypatch.context() as scoped:
            scoped.setattr(review, "_ps_rows", fail_once)
            with pytest.raises(EffectPending, match="仍有已派发 reviewer 未到终态"):
                lane.review_pr(1810)
        assert failed and (worker / "launch.json").exists() and not (worker / "receipt.json").exists()
        assert not (folder / "outcome.json").exists() and lane.gateway.sent == ["pending"]
        launch_id = review._read(worker / "launch.json")["launch_id"]
        monkeypatch.setattr(review, "_ps_rows", release_live_verifier)
        result = lane.review_pr(1810)
        assert adopted and review._read(worker / "receipt.json")["launch_id"] == launch_id
        assert (result["verdict"], result["verifier"]["verdict"]) == ("BLOCK", "VERIFIED")
        assert _launches(lane).count(review.VERIFIER_MODEL) == 1
        assert lane.gateway.sent == ["pending", "failure"]
    finally:
        hold.unlink(missing_ok=True)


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


def _set_candidate(lane, name):
    """从原测试 PR 的 merge-base 起，造同一文件先后有两个相距很远的改动块。"""
    source = lane.source
    git(source, "checkout", "-qb", "same-file", lane.gateway.pr["base"]["sha"])
    path = source / name
    lines = [f"original line {i}\n" for i in range(30)]
    path.write_text("".join(lines))
    git(source, "add", name)
    git(source, "commit", "-qm", "candidate base")
    lane.gateway.pr["base"]["sha"] = git(source, "rev-parse", "HEAD")
    for row in (2, 27):
        lines[row] = f"changed candidate line {row}\n"
        path.write_text("".join(lines))
        git(source, "commit", "-qam", f"edit line {row}")
    _register_candidate(lane, name, git(source, "rev-parse", "HEAD"))


def _register_candidate(lane, name, head):
    lane.gateway.pr["head"]["sha"] = head
    _important(lane)
    _put(lane, "fake-findings", json.dumps([json.dumps({
        "severity": "重要", "location": f"{name}:3", "category": "正确性", "scenario": "测试失效场景",
    })]))
    _put(lane, "fake-verify", json.dumps("不成立"))


def _single_file_candidate(lane, before, after, *, attributes=None):
    source = lane.source
    name = "data.txt"
    git(source, "checkout", "-qb", "data-file", lane.gateway.pr["base"]["sha"])
    path = source / name
    path.write_text(before)
    if attributes is not None:
        (source / "old.txt").write_text("a file to rename\n")
    git(source, "add", ".")
    git(source, "commit", "-qm", "data base")
    base = git(source, "rev-parse", "HEAD")
    lane.gateway.pr["base"]["sha"] = base
    path.write_text(after)
    if attributes is not None:
        (source / ".gitattributes").write_text(attributes)
        git(source, "mv", "old.txt", "new.txt")
    git(source, "add", ".")
    git(source, "commit", "-qm", "data candidate")
    return name, base, git(source, "rev-parse", "HEAD")


def test_frozen_patch_uses_head_attributes_and_clean_review_config(lane, tmp_path):
    name, base, head = _single_file_candidate(lane, "original data\n", "modified data\n",
                                               attributes="data.txt -diff\n")
    source = lane.source
    git(source, "checkout", "-q", "--detach", base)
    info = source / ".git" / "info"
    info.mkdir(exist_ok=True)
    (info / "attributes").write_text("data.txt diff\n")
    for key, value in (("diff.algorithm", "histogram"), ("diff.noprefix", "true"), ("diff.renames", "false"),
                       ("core.abbrev", "8")):
        git(source, "config", key, value)
    _register_candidate(lane, name, head)
    target = lane.target(1810, 1)
    args = ("diff", "--no-ext-diff", "--no-textconv", "-U0", base, head)
    checkout = tmp_path / "review-snapshot"
    review.prepare_review(target, source, checkout, full_index=True)
    observed = review._git(checkout, *args).decode()
    patch = review.frozen_patch(source, target, full_index=True)
    assert observed == "".join("\n".join(file.u0_lines) + "\n" for file in patch.files)
    assert all(len(oid) == 40 for line in observed.split("\n") if line.startswith("index ")
               for oid in line.split()[1].split(".."))
    assert "Binary files a/data.txt and b/data.txt differ\n" in observed
    assert "rename from old.txt\nrename to new.txt\n" in observed
    assert "Binary files" not in review._git(source, *args).decode()
    _put(lane, "fake-verifier-cmd", _DIFF + " -U0")
    result = lane.review_pr(1810)
    assert (result["verdict"], result["state"], result["verifier"]["verdict"]) == ("PASS", "success", "VERIFIED")


@pytest.mark.parametrize("forged", [False, True])
def test_verifier_compares_control_characters_in_actual_jsonl_output(lane, forged):
    name, base, head = _single_file_candidate(lane, "original ordinary line\n",
                                              "updated with form\x0cfeed and line\u2028separator\n")
    _register_candidate(lane, name, head)
    if forged:
        diff = review._git(lane.source, "diff", base, head).decode()
        _put(lane, "fake-verifier-stdout", diff.replace("line\u2028separator", "line\u2028forged"))
    result = lane.review_pr(1810)
    if forged:
        assert (result["verdict"], result["state"]) == ("FAILED", "error")
        assert "未完整读取" in result["verifier"]["reason"]
    else:
        assert (result["verdict"], result["state"], result["verifier"]["verdict"]) == ("PASS", "success", "VERIFIED")


@pytest.mark.parametrize(("resume_at", "expected"), [(17, "PASS"), (18, "FAILED"), (None, "FAILED")])
def test_verifier_reads_over_one_mib_in_sed_segments(lane, resume_at, expected):
    limit = 1 << 20
    body = "".join(f"row-{i:02d}:" + "x" * 90_000 + "\n" for i in range(16))
    name, base, head = _single_file_candidate(lane, "", body)
    _register_candidate(lane, name, head)
    diff = review._git(lane.source, "diff", "-U0", base, head, "--", name)
    # Codex 保留前 1 MiB；第 17 行只留下前缀，应在下一条命令中重读。
    assert len(diff) > limit and diff[:limit].count(b"\n") == 16 and diff[limit - 1:limit] == b"x"
    command = _DIFF + f" -U0 -- {name} | sed -n "
    commands = [command + "'1,17p'"]
    if resume_at is not None:
        commands.append(command + f"'{resume_at},30p'")
    _put(lane, "fake-verifier-cmd", "\n".join(commands))
    _put(lane, "fake-verifier-max-bytes", str(limit))
    result = lane.review_pr(1810)
    assert result["verdict"] == expected
    assert lane.gateway.sent == ["pending", "success" if expected == "PASS" else "error"]
    if expected == "PASS":
        assert result["verifier"]["verdict"] == "VERIFIED"
    else:
        assert "未完整读取" in result["verifier"]["reason"]


@pytest.mark.parametrize("reading", ["first-hunk", "last-commit", "unquoted"])
def test_verifier_needs_complete_changes_to_the_same_file(lane, reading):
    _set_candidate(lane, "中文 my file.py" if reading == "unquoted" else "a.py")
    if reading == "first-hunk":
        pr = lane.gateway.pr
        diff = git(lane.source, "diff", pr["base"]["sha"], pr["head"]["sha"])
        _put(lane, "fake-verifier-stdout", "\n@@ ".join(diff.split("\n@@ ", 2)[:2]) + "\n")
    elif reading == "last-commit":
        _last_commit_only(lane)
    else:
        _put(lane, "fake-verifier-cmd", _DIFF.replace("git diff", "git -c core.quotePath=false diff"))
    result = lane.review_pr(1810)
    if reading == "unquoted":
        assert (result["verdict"], result["state"]) == ("PASS", "success")
        assert lane.gateway.sent == ["pending", "success"]
    else:
        assert (result["verdict"], result["state"]) == ("FAILED", "error")
        assert "未完整读取" in result["verifier"]["reason"]
        assert lane.gateway.sent == ["pending", "error"]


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
        _last_commit_only(lane)  # 原裁决就因覆盖不完整而失败，可以恢复 error。
    else:
        _put(lane, "fake-verify", json.dumps(judgment))
    stale = _publish_stale(lane, monkeypatch)
    launched = _launches(lane)
    assert stale["stale_from_verdict"] == expected
    recovered = lane.review_pr(1810)
    assert recovered["verdict"] == expected and recovered["graded_round"] == stale["graded_round"]
    assert recovered["publication"]["state"] == state and "recovered_from_stale" in recovered
    assert _launches(lane) == launched and lane.gateway.sent == ["pending", state]


@pytest.mark.parametrize("tamper", ["coverage", "prompt", "missing", "graded"])
def test_stale_refuses_changed_verifier_evidence(lane, monkeypatch, tamper):
    _important(lane)
    stale = _publish_stale(lane, monkeypatch)
    folder = _run_folder(lane, stale)
    if tamper == "coverage":
        log = folder / _VERIFIER / "events.jsonl"
        events = [json.loads(line) for line in log.read_text().splitlines()]
        item = events[1]["item"]
        item["aggregated_output"] = item["aggregated_output"].split("diff --git a/changed-1", 1)[0]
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
        assert covered_whole_patch_files(command, stdout, patch) == {f.identity for f in patch.files}
