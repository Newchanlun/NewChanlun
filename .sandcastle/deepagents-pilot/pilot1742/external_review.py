"""#1742 外部 PR 的宿主独审入口。候选内容不持有发布权限。

沿用（不调用模型）：新登记的 run 若在同 PR 找到已发布 success 的正式双审 PASS，且 patch_id、policy_version、
review_contract 全部相同，就在当前 head 上直接发布 success，outcome.json 的 reused_from 记录原 run 与原审结论。
任一不同、原结论非 PASS、同一补丁出现过 BLOCK、找不到原 run，或当前 head 上已有别的 run（显式重审）时照常双审。

patch_id 是 merge_base..head 每个改动路径的（路径、前后 mode、前后 blob）清单的 sha256，
即补丁内容逐字相同时才相等。不用 `git patch-id`：它忽略空白，缩进改动会被误判为同一补丁。
main 前进而 PR 改动的文件在 main 侧未变时 patch_id 不变；冲突解决或 main 也改了同一文件时会变，必须重审。
残余风险：同一补丁在新 base 上语义可能不同（例如 main 改了被调用方）。重审时模型会读新 base 上的相关源码，
沿用时不读。CI 会在新 head 上重跑；汇总门 ci-ok 是 main 的必需检查（#1742 裁定），CI 失败会拦住合入。
"""
from __future__ import annotations

import argparse
import fcntl
import hashlib
import json
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import threading
import time
import uuid
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor, wait
from contextlib import contextmanager
from dataclasses import asdict, dataclass, replace
from pathlib import Path
from typing import Any, Literal, cast

from .delivery import EffectPending, Journal, RepoGateway, Stale
from .domain import MODEL_FAMILY, parse_sha
from .github_app import (
    INSTALLATION_PERMISSIONS,
    AppIdentity,
    GitHubAppClient,
    IdentityError,
)
from .patch_read import FrozenPatch, reads_candidate_patch, reads_whole_candidate_patch
from .review_policy import (
    CONVERGENCE_CAP_MESSAGE,
    GradedFinding,
    PolicyProtocolError,
    PriorRound,
    RoundDecision,
    RoundPlan,
    _collect_known_ids,
    evaluate_round,
    important_candidates,
    merge_and_dedupe_findings,
    parse_finder_findings,
    parse_verifier_judgments,
    plan_round,
)
from .review_round import (
    FINDER_PROMPT,
    INCREMENTAL_FINDER_PROMPT,
    VERIFIER_PROMPT,
    candidates_json,
    deserialize_plan,
    load_prior_rounds,
    normalize_policy_round,
    serialize_plan,
    serialize_policy_round,
    status_description,
)
from .review_round import ReviewTarget as ReviewTarget
from .run import DEFAULT_HOME, SOURCE_REPO, _ps_rows, supervisor_alive
from .vm_trim import DOCKER_ENV, trim_vm_disk

# 宿主准入与监督需识别起草模型；Docker 回收仍使用原白名单。
REVIEW_WORKER_ENV = (*DOCKER_ENV, "SANDCASTLE_MAIN_MODEL", "SANDCASTLE_CONFIG_FILE")

# 发现者保留原组合，与 review_preflight.MODELS 一致。核实器另走独立家族。
MODELS = ("kimi-k3.1-pro", "claude-opus-5-5")
VERIFIER_MODEL = "grok-4.7"
POLICY = "external-pr-v2-verified"
CONTEXT = "deepagents/review"
TOKEN_PERMISSIONS = {"metadata": "read", "contents": "read", "pull_requests": "read", "statuses": "write"}
REPOSITORY_ID = 1150335160
REPOSITORY = "Newchanlun/NewChanlun"
# IDENTITY_CONFIG 不存在时沿用执行器 App；HOST 换审查专用 App 的步骤见 EXTERNAL-REVIEW.md「换用审查专用 App」。
DEFAULT_IDENTITY = {"app_id": 5486877, "installation_id": 179444545, "app_slug": "newchanlun-deepagents-1742",
                    "installation_permissions": INSTALLATION_PERMISSIONS}
STATE_ROOT = DEFAULT_HOME / "external-review"
# 发布 deepagents/review 的 App 身份的唯一来源。手动 review-pr、migrate-stale 与 review_sweep 派出的审查都读它，
# 没有命令行开关可漏传。
IDENTITY_CONFIG = STATE_ROOT / "app-identity.json"
STATUS_LOCKS = STATE_ROOT / "status-locks"
CHECKOUT_ROOT = DEFAULT_HOME / "checkouts" / "external-review"
SPACE_RESERVE = 256 * 1024 * 1024
# #1986：监督把 checkout 经 docker cp 灌进 VM 内的命名卷再只读挂载（不经 virtiofs），卷名与 worker 的 reviewVolumeName 一致。
REVIEW_VOLUME_PREFIX = "newchanlun-external-review-"
# worker 给每次 launch 起的卷和容器（辅助、快照、df）都打这个标签，值是 launch_id；reaper 按它回收孤儿。
REVIEW_LABEL = "newchanlun.external-review.launch"
# 每日额度闸：近 24 小时各 reviewer 回执记下的输入 token 合计超过此值时，新派发暂停并显式报出（不发 pending、不调模型）。
# 实测（2026-11-01..08）正常一天 0.06–0.43 G；未设环境变量时不启用，取值由用户按订阅额度定。
DAILY_INPUT_CAP_ENV = "NEWCHANLUN_REVIEW_DAILY_INPUT_CAP"
# 被关停的独审（触顶、超时、取消）没有收到 turn.completed，用量未报（usage.reported=false）。按命令数估算，
# 每条命令计一次请求：用窗口内报了用量的回执的「输入/命令」均值，没有可用样本时取实测每请求约 10 万 token
# （COST-AUDIT.md §1.1：每个请求重发约 10 万 token 上下文）。
UNREPORTED_TOKENS_PER_COMMAND = 100_000
PROMPT = FINDER_PROMPT
REVIEW_CONTRACT = "sha256:" + hashlib.sha256(json.dumps(
    [POLICY, MODELS, VERIFIER_MODEL, PROMPT, INCREMENTAL_FINDER_PROMPT, VERIFIER_PROMPT],
).encode()).hexdigest()


def _verifier_slot() -> str:
    return f"verifier-{VERIFIER_MODEL}"


@dataclass(frozen=True)
class FrozenReviewInput:
    checkout: Path
    changed_files: tuple[str, ...]
    prompt: str


@dataclass(frozen=True)
class ReviewOutcome:
    model: str
    verdict: str
    session_id: str | None
    reason: str
    findings: tuple[str, ...] = ()


def _message_blocks(text: str) -> bool:
    """最终消息是否为 BLOCK：能解析成结果对象就按 status 与 summary 首行判定（与 validate_review 同口径，
    说明里引用「VERDICT: BLOCK」不算）；解析不了才退回整段文本匹配（fail closed）。"""
    try:
        value = json.loads(unwrap_json_fence(text))
    except ValueError:
        return re.search(r"VERDICT:\s*BLOCK", text) is not None
    if not isinstance(value, dict):
        return re.search(r"VERDICT:\s*BLOCK", text) is not None
    first = str(value.get("summary", "")).splitlines()[:1]
    return value.get("status") == "blocked" or first == ["VERDICT: BLOCK"]


def _read(path: Path) -> dict:
    if path.parent.resolve() != path.parent.absolute():
        raise IdentityError("宿主回执目录含符号链接")
    descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(descriptor) as stream:
        info = os.fstat(stream.fileno())
        if not stat.S_ISREG(info.st_mode) or info.st_uid != os.getuid() or info.st_mode & 0o022:
            raise IdentityError("宿主回执文件类型、持有人或权限不符")
        value = json.load(stream)
    if not isinstance(value, dict):
        raise IdentityError("宿主回执不是对象")
    return value


def _save(path: Path, value: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    tmp = path.with_name(f"{path.name}.{os.getpid()}.tmp")
    with open(tmp, "w", opener=lambda p, f: os.open(p, f, 0o600)) as stream:
        json.dump(value, stream, ensure_ascii=False, indent=2)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(tmp, path)


@contextmanager
def _lock(folder: Path):
    folder.mkdir(parents=True, exist_ok=True, mode=0o700)
    if folder.is_symlink() or folder.resolve() != folder.absolute():
        raise IdentityError("宿主状态目录不能经过符号链接")
    info = folder.stat()
    if info.st_uid != os.getuid() or info.st_mode & 0o077:
        raise IdentityError("宿主状态目录必须归当前用户且权限为 0700")
    fd = os.open(folder / "owner.lock", os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600)
    try:
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise EffectPending("已有宿主控制进程持锁") from None
        yield
    finally:
        os.close(fd)


@dataclass(frozen=True)
class HeadOwnership:
    path: Path

    def owner(self) -> dict | None:
        return _read(self.path) if self.path.exists() else None

    def take(self, run_id: str, target: dict) -> None:
        _save(self.path, {"run_id": run_id, "target": target})


@contextmanager
def head_status(locks: Path, repository_id: int, head_sha: str) -> Iterator[HeadOwnership]:
    folder = locks / f"r{repository_id}-{head_sha}"
    with _lock(folder):
        yield HeadOwnership(folder / "publisher.json")


def latest_status(gateway: RepoGateway, sha: str) -> dict | None:
    """GitHub 返回最新在前。"""
    return next((s for s in gateway.statuses(sha) if s.get("context") == CONTEXT), None)


def git_environment() -> dict[str, str]:
    env = {k: os.environ[k] for k in ("PATH", "LANG", "LC_ALL", "TMPDIR") if k in os.environ}
    env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull, GIT_TERMINAL_PROMPT="0",
               GIT_OPTIONAL_LOCKS="0", GIT_NO_REPLACE_OBJECTS="1")
    return env


def _git(root: Path, *args: str, data: bytes | None = None) -> bytes:
    return subprocess.run(["git", "-c", "core.hooksPath=/dev/null", "-c", "core.fsmonitor=false",
                           "-C", str(root), *args], env=git_environment(), input=data,
                          check=True, capture_output=True).stdout


def check_controller(expected: str | None = None) -> str:
    """正在执行的 controller 代码身份：本模块所在仓库的 HEAD，且 .sandcastle 干净。不可由参数替换。"""
    head = _git(SOURCE_REPO, "rev-parse", "HEAD").decode().strip()
    if _git(SOURCE_REPO, "status", "--porcelain", "--", ".sandcastle").strip():
        raise IdentityError("controller .sandcastle 有未提交改动")
    if expected is not None and head != expected:
        raise IdentityError("controller 代码 head 已漂移")
    return head


def load_target(gateway: RepoGateway, pr_number: int) -> dict[str, Any]:
    if type(pr_number) is not int or pr_number <= 0:
        raise ValueError("PR 号必须是正整数")
    return parse_target(gateway, gateway.get_pr(pr_number), pr_number)


def parse_target(gateway: RepoGateway, pr: dict[str, Any], pr_number: int) -> dict[str, Any]:
    """从已读到的 PR 内容得出冻结目标；这里的不符是内容漂移，与读取时的认证或传输故障分开。"""
    try:
        base, head = pr["base"], pr["head"]
        repository_id = gateway.client.identity.repository_id
        if pr["number"] != pr_number or pr["state"] != "open":
            raise IdentityError("PR 必须仍然 open 且号码相符")
        if base["repo"]["id"] != repository_id or base["ref"] != "main":
            raise IdentityError("PR 目标必须是本仓库 main")
        if head["repo"]["id"] != repository_id:
            raise IdentityError("unsupported_head_repository")
        if type(pr["draft"]) is not bool or not all(isinstance(x, str) and x for x in (base["ref"], head["ref"])):
            raise IdentityError("PR 字段不完整")
        return dict(repository_id=repository_id, pr_number=pr_number,
                    base_repository_id=repository_id, base_ref=base["ref"], base_sha=str(parse_sha(base["sha"])),
                    head_repository_id=repository_id, head_ref=head["ref"], head_sha=str(parse_sha(head["sha"])))
    except (KeyError, TypeError, ValueError):
        raise IdentityError("PR 身份、分支或 SHA 字段不完整") from None


def patch_identity(source: Path, merge_base: str, head: str) -> str:
    # plumbing：不受 diff.ignoreSubmodules、diff.orderFile 等本地配置影响。
    raw = _git(source, "diff-tree", "-r", "--raw", "-z", "--no-renames", "--no-abbrev", merge_base, head)
    return "sha256:" + hashlib.sha256(raw).hexdigest()


def snapshot_plan(source: Path, target: ReviewTarget, *, extra_commits: tuple[str, ...] = ()) -> tuple[bytes, int]:
    """单份审阅快照的对象清单与所需字节：对象未压缩大小 + head 文件大小 + SPACE_RESERVE。"""
    snapshots = (target.base_sha, target.head_sha, target.merge_base_sha, *extra_commits)
    for sha in snapshots:
        try:
            _git(source, "cat-file", "-e", f"{parse_sha(sha)}^{{commit}}")
        except subprocess.CalledProcessError:
            raise IdentityError("needs_source_sync") from None
    objects = {line.split(b" ", 1)[0] for line in
               _git(source, "rev-list", "--objects", "--no-walk", *snapshots).splitlines()}
    # merge-base 需要祖先 commit，不需要祖先版本的树和 blob。
    objects.update(_git(source, "rev-list", target.base_sha, target.head_sha).splitlines())
    object_ids = b"\n".join(sorted(objects)) + b"\n"
    sizes = _git(source, "cat-file", "--batch-check=%(objectsize)", data=object_ids).splitlines()
    head_files = _git(source, "ls-tree", "-rl", target.head_sha).splitlines()
    worktree_bytes = sum(int(line.split(b"\t", 1)[0].split()[-1]) for line in head_files
                         if line.split()[1] == b"blob")
    return object_ids, sum(int(size) for size in sizes) + worktree_bytes + SPACE_RESERVE


def prepare_review(target: ReviewTarget, source: Path, checkout: Path, *, prompt: str | None = None,
                   extra_commits: tuple[str, ...] = ()) -> FrozenReviewInput:
    if checkout.exists():
        raise IdentityError("review checkout 已存在，不覆盖旧证据")
    object_ids, required = snapshot_plan(source, target, extra_commits=extra_commits)
    checkout.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    free = shutil.disk_usage(checkout.parent).free
    if free < required:
        raise IdentityError(f"空间不足：快照需要 {required} bytes，可用 {free} bytes；未启动模型")
    checkout.mkdir(mode=0o700)
    _git(checkout, "init", "-q", "--template=", "-b", "review")
    with tempfile.TemporaryFile(dir=checkout.parent) as ids:
        ids.write(object_ids)
        ids.seek(0)
        with subprocess.Popen(["git", "-C", str(source), "pack-objects", "--stdout"],
                              env=git_environment(), stdin=ids, stdout=subprocess.PIPE,
                              stderr=subprocess.DEVNULL) as pack:
            assert pack.stdout is not None
            try:
                indexed = subprocess.run(["git", "-C", str(checkout), "index-pack", "--stdin"],
                                         env=git_environment(), stdin=pack.stdout, capture_output=True)
            finally:
                pack.stdout.close()
            if pack.wait() != 0 or indexed.returncode != 0:
                raise IdentityError("needs_source_sync：审阅快照对象不完整")
    _git(checkout, "checkout", "-q", "--detach", target.head_sha)
    if (checkout / ".codex" / "config.toml").exists():
        raise IdentityError("候选含项目 .codex/config.toml，不能加载其工具或权限配置")
    merge_base = _git(checkout, "merge-base", target.base_sha, target.head_sha).decode().strip()
    if merge_base != target.merge_base_sha:
        raise IdentityError("merge-base 不符")
    names = _changed_files(checkout, target)
    return FrozenReviewInput(checkout, names, prompt if prompt is not None else review_prompt(target, names))


def _review_worker_env(extra: tuple[str, ...] = ()) -> dict[str, str]:
    env = {k: os.environ[k] for k in (*REVIEW_WORKER_ENV, *extra) if k in os.environ}
    if "SANDCASTLE_CONFIG_FILE" in env and not Path(env["SANDCASTLE_CONFIG_FILE"]).is_absolute():
        raise IdentityError("SANDCASTLE_CONFIG_FILE 必须为绝对路径")
    return env


def docker_cli(args: list[str]) -> subprocess.CompletedProcess:
    """跑一条 docker 命令；docker 不可用或超时记 returncode=125，不抛错。"""
    env = {k: os.environ[k] for k in DOCKER_ENV if k in os.environ}
    try:
        return subprocess.run(["docker", *args], env=env, capture_output=True, text=True, timeout=120)
    except (OSError, subprocess.TimeoutExpired):
        return subprocess.CompletedProcess(["docker", *args], 125, "", "docker unavailable")


def _changed_files(source: Path, target: ReviewTarget) -> tuple[str, ...]:
    return tuple(x.decode() for x in _git(source, "diff", "--name-only", "-z", "--no-ext-diff",
                                          target.merge_base_sha, target.head_sha).split(b"\0") if x)


def _format_prompt(template: str, target: ReviewTarget, names: tuple[str, ...], **values: str) -> str:
    return template.format(pr=target.pr_number, base=target.base_sha, merge_base=target.merge_base_sha,
                           head=target.head_sha, names=json.dumps(names, ensure_ascii=False), **values)


def review_prompt(target: ReviewTarget, names: tuple[str, ...], plan: RoundPlan | None = None) -> str:
    if plan is None or plan.incremental_from is None:
        return _format_prompt(PROMPT, target, names)
    return _format_prompt(INCREMENTAL_FINDER_PROMPT, target, names, incremental_from=plan.incremental_from,
                          open_important_json=candidates_json(plan.open_important))


def verifier_prompt(target: ReviewTarget, names: tuple[str, ...], important: tuple[GradedFinding, ...]) -> str:
    return _format_prompt(VERIFIER_PROMPT, target, names, candidates_json=candidates_json(important))


def unwrap_json_fence(text: str) -> str:
    """与 codex-child.ts unwrapJsonFence 同一规则：只剥整段一个 ```json 围栏，围栏外有其他文字原样返回。"""
    fenced = re.fullmatch(r"```(?:json)?[ \t]*\r?\n(.*?)\r?\n```", text.strip(), re.DOTALL)
    return fenced[1] if fenced else text


def frozen_patch(source: Path, target: ReviewTarget) -> FrozenPatch:
    return frozen_patch_range(source, target.merge_base_sha, target.head_sha, target.base_sha)


def frozen_patch_range(source: Path, diff_from: str, head_sha: str, base_sha: str) -> FrozenPatch:
    """controller 自己从对象库取冻结补丁（不跑审查员的命令）：关掉外部 diff 与 textconv，固定 a/ b/ 前缀。"""
    diff = _git(source, "diff", "--no-ext-diff", "--no-textconv", "--no-color", "-U0", "--src-prefix=a/",
                "--dst-prefix=b/", diff_from, head_sha)
    return FrozenPatch.from_diff(head_sha, diff_from, base_sha, diff.decode(errors="replace"))


def _is_strict_ancestor(source: Path, old_sha: str, new_sha: str) -> bool:
    if old_sha == new_sha:
        return False
    try:
        _git(source, "cat-file", "-e", f"{old_sha}^{{commit}}")
        _git(source, "merge-base", "--is-ancestor", old_sha, new_sha)
    except subprocess.CalledProcessError:
        return False
    return True


def validate_review(target: ReviewTarget, launch: dict, receipt: dict, folder: Path, source: Path, *,
                    role: Literal["finder", "verifier"] = "finder",
                    incremental_from: str | None = None, legacy: bool = False) -> ReviewOutcome:
    model = launch["model"]
    def failed(reason: str) -> ReviewOutcome:
        return ReviewOutcome(model, "FAILED", None, reason)
    binding = {"run_id": target.run_id, "model": model, "head_sha": target.head_sha,
               "base_sha": target.base_sha, "merge_base_sha": target.merge_base_sha,
               "controller_code_head": target.controller_code_head, "launch_id": launch["launch_id"]}
    if any(receipt.get(k) != v for k, v in binding.items()):
        return failed("监督回执与本次 launch intent 不符")
    if (receipt.get("status") != "completed" or receipt.get("mode") != "review"
            or receipt.get("sandbox") != "docker-read-only" or receipt.get("exit_code") != 0
            or not receipt.get("turn_completed") or not re.fullmatch(r"sha256:[a-f0-9]{64}", receipt.get("image_id", ""))
            or not re.fullmatch(r"[a-f0-9]{12,64}", receipt.get("container_id", ""))):
        code = receipt.get("failure_code")
        return failed("监督失败、取消或证据不完整" + (f"（failure_code={code}）" if isinstance(code, str) else ""))
    for phase in ("before", "after"):
        snapshot = receipt.get(phase) or {}
        if (snapshot.get("head") != target.head_sha or snapshot.get("status") != ""
                or snapshot.get("branch") != "HEAD"):
            return failed("review checkout 发生漂移或写入")
    fs = receipt.get("filesystem") or {}
    if (fs.get("source_write") != "EROFS" or fs.get("git_write") != "EROFS"
            or fs.get("host_read") not in ("ENOENT", "EACCES")
            or fs.get("state_write") not in ("ENOENT", "EACCES", "EROFS")):
        return failed("文件隔离物理探针缺失或未通过")
    session = receipt.get("session_id")
    if not isinstance(session, str) or not re.fullmatch(r"[a-zA-Z0-9-]{1,100}", session):
        return failed("缺少独立 session")
    try:
        with open(folder / "session.jsonl", opener=lambda p, f: os.open(p, f | os.O_NOFOLLOW)) as stream:
            first = json.loads(stream.readline())
        if first.get("type") != "session_meta" or first.get("payload", {}).get("id") != session:
            return failed("session 日志与 stdout 身份不符")
        if not (folder / "events.jsonl").is_file() or (folder / "events.jsonl").is_symlink():
            return failed("缺少宿主 stdout 日志")
        events = [json.loads(line) for line in (folder / "events.jsonl").read_text().splitlines() if line.strip()]
        turn_completed = False
        final_text = None
        patch_read = False
        full_patch = frozen_patch(source, target)
        patches = [full_patch]
        if role == "finder" and incremental_from:
            patches.append(frozen_patch_range(source, incremental_from, target.head_sha, target.base_sha))
        for event in events:
            kind = event.get("type")
            if kind == "error":
                reconnect = re.fullmatch(
                    r"Reconnecting\.\.\. ([1-9]\d*)/([1-9]\d*) \([^\r\n]+\)",  # 原因可为限流、401 等（#1913 run f19adb21）
                    event.get("message", ""), re.ASCII)
                if not reconnect or int(reconnect[1]) > int(reconnect[2]):
                    return failed("stdout 有失败终态")
                turn_completed, final_text = False, None
            elif kind in ("turn.failed", "turn.cancelled"):
                return failed("stdout 有失败终态")
            elif kind == "turn.completed":
                turn_completed = True
            elif kind == "item.completed" and event.get("item", {}).get("type") == "agent_message":
                text = event["item"].get("text")
                final_text = text if isinstance(text, str) else None  # 非字符串最终消息不可比对，按不符失败
            elif not patch_read and kind == "item.completed" and event.get("item", {}).get("type") == "command_execution":
                item = event["item"]
                if item.get("status") == "completed" and item.get("exit_code") == 0:
                    cmd, out = str(item.get("command", "")), str(item.get("aggregated_output") or "")
                    patch_read = (reads_whole_candidate_patch(cmd, out, full_patch) if role == "verifier"
                                  else any(reads_candidate_patch(cmd, out, patch) for patch in patches))
        if not turn_completed:
            return failed("stdout 缺少重连后 turn.completed")
        sessions = {e.get("thread_id") for e in events if e.get("type") == "thread.started"}
        if sessions != {session}:
            return failed("stdout session 不符")
        # #1968：审查容器里读代码的唯一手段是只读 shell。没有一条成功的 git diff/show 读到冻结候选、且记录的输出里
        # 有冻结补丁内容的结论（#1940 的 kimi BLOCK 零调用即编造；跑一次 echo 再编同理；#1969 未执行的 git、
        # 被外部 diff 或 textconv 换掉的输出同理）PASS、BLOCK 都不采信，记 FAILED，整轮发 error。
        if not patch_read:
            if role == "verifier":
                return failed("核实器未读取冻结候选补丁的完整 merge-base..head 范围")
            return failed("审查员未读取冻结候选补丁（无成功的 git diff/show 指名 head 并在输出里出现冻结补丁内容），"
                          "PASS/BLOCK 均不采信")
        output = receipt["result"]
        if final_text is None or json.loads(unwrap_json_fence(final_text)) != output:
            return failed("结果与监督 stdout 不符")
        if (not isinstance(output, dict) or set(output) != {"status", "summary", "findings", "validation"}
                or not isinstance(output["summary"], str)
                or not all(isinstance(output[k], list) and all(isinstance(x, str) for x in output[k])
                           for k in ("findings", "validation"))):
            return failed("结果不符合协议")
        for value in (output["summary"], *output["findings"], *output["validation"]):
            value.encode("utf-8")  # 宿主 JSON 记录只接收合法 Unicode
        line = output["summary"].splitlines()[0]
        findings = tuple(output["findings"])
        if role == "verifier":
            if output["status"] == "completed" and line == "VERDICT: VERIFIED":
                return ReviewOutcome(model, "VERIFIED", session, output["summary"], findings)
            return failed("核实未完成或缺少 VERDICT: VERIFIED")
        if output["status"] == "completed" and line == "VERDICT: PASS":
            return ReviewOutcome(model, "PASS", session, output["summary"], findings)
        if line == "VERDICT: BLOCK" and (output["status"] == "blocked" or legacy and output["status"] == "completed"):
            return ReviewOutcome(model, "BLOCK", session, output["summary"], findings)
        return failed("审阅未完成或 VERDICT 不符")
    except subprocess.CalledProcessError:
        # 来源对象库取不出冻结补丁（如旧 run 的 head 已被 gc）：证不了审查员读过补丁，记 FAILED，不中断流程
        return failed("取不出冻结候选补丁，无法核验审查员是否读取")
    except (OSError, KeyError, ValueError, TypeError, IndexError, AttributeError, RecursionError):
        return failed("缺日志、解析失败或日志不符")


def _merge_finders(plan: RoundPlan, outcomes: list[ReviewOutcome]) -> tuple[GradedFinding, ...]:
    if any(o.verdict == "FAILED" for o in outcomes):
        raise PolicyProtocolError("发现者未完成审阅")
    if tuple(o.model for o in outcomes) != MODELS:
        raise PolicyProtocolError("缺少本合同要求的发现者结论")
    sessions = {o.session_id for o in outcomes}
    if not all(sessions) or len(sessions) != len(MODELS):
        raise PolicyProtocolError("发现者缺少独立 session")
    parsed = []
    for outcome in outcomes:
        verdict = outcome.verdict
        if verdict != "PASS" and verdict != "BLOCK":
            raise PolicyProtocolError("发现者结论必须为 PASS 或 BLOCK")
        findings = parse_finder_findings(outcome.model, cast(Literal["PASS", "BLOCK"], verdict), outcome.findings)
        if bool(important_candidates(findings)) != (verdict == "BLOCK"):
            raise PolicyProtocolError("发现者结论与重要发现不一致")
        parsed.append(findings)
    return merge_and_dedupe_findings([plan.open_important, *parsed], plan.known_ids)


def _check_verifier_family() -> None:
    family = MODEL_FAMILY.get(VERIFIER_MODEL)
    if family is None or family in {MODEL_FAMILY[m] for m in MODELS}:
        raise PolicyProtocolError("核实器须来自独立模型家族")


def _decide_round(plan: RoundPlan, merged: tuple[GradedFinding, ...], outcomes: list[ReviewOutcome],
                  verifier: ReviewOutcome | None) -> RoundDecision:
    important = important_candidates(merged)
    if not important and verifier is None:
        return evaluate_round(plan, merged, {})
    _check_verifier_family()
    if verifier is None or verifier.model != VERIFIER_MODEL or verifier.verdict != "VERIFIED":
        raise PolicyProtocolError("缺少有效的独立核实结论")
    if not verifier.session_id or verifier.session_id in {o.session_id for o in outcomes}:
        raise PolicyProtocolError("核实器缺少独立 session")
    return evaluate_round(plan, merged, parse_verifier_judgments([f.id for f in important], verifier.findings))


class StatusPublisher:
    def __init__(self, gateway: RepoGateway, target: ReviewTarget, folder: Path, locks: Path,
                 controller: str | None = None):
        """controller：发布者（正在执行的代码）应有的身份，默认就是本 run 登记时的 controller；
        受管迁移由新部署补发旧 run 时，传入已准入的当前 controller。"""
        self.gateway, self.target, self.folder, self.locks = gateway, target, folder, locks
        self.controller = controller or target.controller_code_head

    def check_current(self) -> None:
        try:
            check_controller(self.controller)
        except IdentityError as error:
            raise Stale(str(error)) from error
        try:
            pr = self.gateway.get_pr(self.target.pr_number)
        except IdentityError as error:
            # 按出处分类：向 GitHub/App 读取 PR 时的任何失败（认证、token 刷新、安装、传输）都不是漂移。
            raise EffectPending(f"{error}；读取 PR 失败，未判定漂移，恢复后用同一 attempt 重跑以重验并补发") from error
        try:
            current = parse_target(self.gateway, pr, self.target.pr_number)
        except IdentityError as error:
            raise Stale(str(error)) from error
        if any(getattr(self.target, key) != value for key, value in current.items()):
            raise Stale("PR base、head 或目标已漂移")

    def publish(self, state: str, reused_from: str | None = None, *, detail: str | None = None) -> dict:
        target = self.target
        description = status_description(target.run_id, target.base_sha, target.head_sha, state)
        if reused_from:
            description += f" reuse={reused_from} p={target.patch_id[7:19]}"
        if detail:
            suffix = " " + detail[:139]
            description = description[:140 - len(suffix)] + suffix
        def probe() -> dict | None:
            latest = latest_status(self.gateway, target.head_sha)
            if (latest and latest.get("state") == state and latest.get("description") == description
                    and (latest.get("creator") or {}).get("login") == self.gateway.bot
                    and (latest.get("creator") or {}).get("type") == "Bot"
                    and latest.get("sha", target.head_sha) == target.head_sha):
                return {"id": latest["id"], "sha": target.head_sha, "state": state, "description": description}
            return None
        with head_status(self.locks, target.repository_id, target.head_sha) as ownership:
            self.check_current()
            journal = Journal(self.folder / "effects")
            effect = f"status-{state}"
            owner = ownership.owner()
            if owner and owner["run_id"] != target.run_id:
                if (state != "pending" or journal.load(effect) is not None
                        or owner["target"]["registered_at_ns"] >= target.registered_at_ns):
                    raise Stale("同一 head 已由更新的独审 run 接管，旧 run 不能覆盖其状态")
            if state == "pending" and (not owner or owner["run_id"] != target.run_id):
                ownership.take(target.run_id, asdict(target))
            if journal.done(effect):
                found = probe()
                if found is None:
                    raise EffectPending("该 run 的状态已被覆盖，不能复用旧 done 或重写")
                result = found
            else:
                result = journal.converge(effect, probe,
                    lambda: self.gateway.set_status(target.head_sha, CONTEXT, state, description),
                    idempotent=False, what={"target": asdict(target), "context": CONTEXT, "state": state})
            self.check_current()
            return result


class ExternalReview:
    def __init__(self, gateway: RepoGateway | None, *, state_root: Path = STATE_ROOT,
                 checkout_root: Path = CHECKOUT_ROOT, source: Path = SOURCE_REPO,
                 launcher: list[str] | None = None, poll_seconds: float = 1,
                 docker: Callable[[list[str]], subprocess.CompletedProcess] | None = None,
                 vm_trim: Callable[[Path], dict] | None = None):
        self.gateway, self.state_root, self.checkout_root, self.source = gateway, state_root, checkout_root, source
        self.docker = docker if docker is not None else (lambda args: docker_cli(args))
        # #1986：删卷后对 Colima VM 跑 fstrim；与 TS 监督共用 checkout_root 下的节流锁与时间戳（见 vm_trim）。
        self.vm_trim = vm_trim if vm_trim is not None else (lambda root: trim_vm_disk(root))
        # worker 与 controller 同源：都取正在执行的代码所在仓库（SOURCE_REPO），不随对象来源 source 变化。
        self.launcher = launcher or [str(SOURCE_REPO / "node_modules" / ".bin" / "tsx"),
                                     str(SOURCE_REPO / ".sandcastle" / "external-review-worker.mts")]
        self.poll_seconds = poll_seconds
        self._stop = threading.Event()

    def target(self, number: int, attempt: int) -> ReviewTarget:
        if type(attempt) is not int or attempt <= 0:
            raise ValueError("attempt 必须为正整数")
        if self.gateway is None:
            raise IdentityError("在线独审需要宿主 App 客户端")
        target = self._frozen(load_target(self.gateway, number), attempt)
        folder = self.state_root / "runs" / target.key
        # 以有效 target.json 判断是否已登记：_lock 会先建目录，建目录后、写 target.json 前中断时仍须准入。
        if not (folder / "target.json").exists():
            planned = self.reusable(target) is not None
            if not planned:
                self.admit_space(target)
            target = replace(target, reuse_planned=planned)
        with _lock(folder):
            if (folder / "target.json").exists():
                previous = ReviewTarget(**_read(folder / "target.json"))
                if previous.controller_code_head != target.controller_code_head:
                    raise IdentityError("controller 已变更，请用新 attempt 保留旧证据")
                return previous
            with self._pr_lock(target.pr_number):
                _save(folder / "target.json", asdict(target))
        return target

    def _frozen(self, data: dict[str, Any], attempt: int) -> ReviewTarget:
        """按 load_target 的结果冻结出 ReviewTarget（merge-base、补丁身份、controller 身份），不登记。"""
        try:
            merge_base = _git(self.source, "merge-base", "--all", data["base_sha"], data["head_sha"]).decode().splitlines()
            if len(merge_base) != 1:
                raise IdentityError("merge-base 不唯一")
            _git(self.source, "cat-file", "-e", f'{data["head_sha"]}^{{commit}}')
            patch = patch_identity(self.source, merge_base[0], data["head_sha"])
        except subprocess.CalledProcessError:
            raise IdentityError("needs_source_sync") from None
        head = check_controller()
        return ReviewTarget(**data, merge_base_sha=str(parse_sha(merge_base[0])), run_id=str(uuid.uuid4()),
                            attempt=attempt, policy_version=POLICY, controller_code_head=head,
                            registered_at_ns=time.time_ns(), patch_id=patch, review_contract=REVIEW_CONTRACT)

    def would_reuse(self, data: dict[str, Any]) -> bool:
        """这个 head 现在登记新 attempt 时，reuse_source 能否找到可沿用的 PASS（同 patch_id、policy、contract）。
        只读：不登记、不跑部署准入，供 sweep 排派发先后；沿不沿用仍由子进程登记与发布时判定。
        对象不在本机库、controller 不干净或任何读失败都返回 False。"""
        try:
            return self.reuse_source(self._frozen(data, 0)) is not None  # attempt 0 从不登记，撞不上已有 run 目录
        except (OSError, ValueError, KeyError, TypeError, IdentityError, subprocess.CalledProcessError):
            return False

    @contextmanager
    def _pr_lock(self, number: int) -> Iterator[None]:
        """同一 PR 的登记与沿用发布串行化（跨进程、跨 head、阻塞等待）。
        合同：发布沿用 success 时，所依据的历史读于本锁内，读后到发布前不可能再有同 PR 的新登记。"""
        folder = self.state_root / "pr-locks"
        folder.mkdir(parents=True, exist_ok=True, mode=0o700)
        fd = os.open(folder / f"p{number}.lock", os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX)
            yield
        finally:
            os.close(fd)

    def recent_input_tokens(self, window_seconds: int = 86400) -> int:
        """近 window 内结束的 reviewer 回执里记下的输入 token 合计（worker 写入 receipt.usage）。读不了的回执跳过；
        没有 usage 字段的旧回执（本闸上线前）记 0。用量未报的（usage.reported 为 false：被关停的独审）按命令数估算，
        不记 0——额度闸最要拦的正是这类失控的独审。"""
        cutoff = time.time() - window_seconds
        reported, unreported_commands, reported_commands = 0, 0, 0
        for path in (self.state_root / "runs").glob("*/*/receipt.json"):
            try:
                if path.stat().st_mtime < cutoff:
                    continue
                usage = _read(path).get("usage")
                if not isinstance(usage, dict):
                    continue
                commands = max(int(usage.get("commands", 0)), 0)
                if usage.get("reported", True):  # 早期回执无 reported 字段，只在收到 turn.completed 时有数
                    reported += int(usage.get("input_tokens", 0))
                    reported_commands += commands
                else:
                    unreported_commands += max(commands, 1)
            except (OSError, ValueError, TypeError, IdentityError):
                continue
        rate = reported // reported_commands if reported_commands else UNREPORTED_TOKENS_PER_COMMAND
        return reported + unreported_commands * rate

    def admit_quota(self) -> None:
        """每日额度闸：超出即暂停（EffectPending，显式原因），同一 attempt 之后可原样续跑。
        配置写错（非正整数）同样不派发，并报出变量名，而不是原生 ValueError 文案。"""
        raw = os.environ.get(DAILY_INPUT_CAP_ENV, "").strip()
        if not raw:
            return
        try:
            cap = int(raw.replace("_", ""))
        except ValueError:
            cap = 0
        if cap <= 0:
            raise ValueError(f"{DAILY_INPUT_CAP_ENV} 必须是正整数 token 数（如 400000000），当前值无效；未派模型")
        used = self.recent_input_tokens()
        if used >= cap:
            raise EffectPending(f"quota-paused：近 24 小时独审输入 {used} tokens ≥ 上限 {cap}（{DAILY_INPUT_CAP_ENV}）；"
                                "本 run 未派新模型，额度回落后用同一 attempt 重跑")

    def admit_space(self, target: ReviewTarget) -> None:
        """登记前总准入：所有 reviewer 并发，各要一份快照。不够就不登记 attempt、不写状态。"""
        plan = self._plan_for_target(target)
        extra = (plan.incremental_from,) if plan.incremental_from else ()
        _, single = snapshot_plan(self.source, target, extra_commits=extra)
        required = single * len(MODELS)
        volume = self.checkout_root
        while not volume.exists():
            volume = volume.parent
        available = shutil.disk_usage(volume).free
        if available < required:
            raise IdentityError(f"空间不足：{len(MODELS)} 份并发快照共需 {required} bytes（单份 {single}），"
                                f"{volume} 可用 {available} bytes；未登记 attempt，未启动模型")

    @staticmethod
    def _reviewers(folder: Path) -> list[str]:
        """run 目录下的全部 reviewer：当前 MODELS 加上目录里实有的 worker。换过审查员组合后，
        旧 run 里已退役 reviewer 的派发与 BLOCK 证据仍要算进完结与否决判断。"""
        present = {p.name for p in folder.iterdir() if p.name != "effects" and p.is_dir()} if folder.is_dir() else set()
        return [*MODELS, *sorted(present - set(MODELS))]

    @classmethod
    def _dispatched_unfinished(cls, folder: Path) -> list[str]:
        """已派发（有 launch.json）却还没有回执的 reviewer。只做过 prepare、从未派发的不算。"""
        return [m for m in cls._reviewers(folder)
                if (folder / m / "launch.json").exists() and not (folder / m / "receipt.json").exists()]

    def _settled(self, row: dict) -> bool:
        """可参与沿用判断的完结 run：顶层 outcome 存在，且所有已派发 reviewer 都有可读回执（证据完整）。
        outcome 存在本身不算完结：它可能写于另一位 reviewer 仍在运行时（例如 STALE，或旧版本的恢复聚合）。"""
        if not row["outcome"]:
            return False
        folder = self.state_root / "runs" / ReviewTarget(**row["target"]).key
        if self._dispatched_unfinished(folder):
            return False
        try:
            for model in self._reviewers(folder):
                if (folder / model / "receipt.json").exists():
                    _read(folder / model / "receipt.json")
        except (OSError, ValueError, IdentityError):
            return False
        return True

    def _reviewer_blocked(self, row: dict) -> bool:
        """该 run 任一 reviewer 留下过 BLOCK 证据就算，不只看汇总：outcome 的整轮与逐位结论、各 worker 的
        receipt 结果，以及 events 里的最终消息（receipt 未能消费结果时，例如 transcript 失败或汇总前中断）。"""
        saved = row["outcome"] or {}
        if (saved.get("verdict") in ("BLOCK", "BLOCK_CONVERGENCE_CAP")
                or any(r.get("verdict") == "BLOCK" for r in saved.get("reviews", []))):
            return True
        folder = self.state_root / "runs" / ReviewTarget(**row["target"]).key
        for model in self._reviewers(folder):
            worker = folder / model
            try:
                receipt = _read(worker / "receipt.json") if (worker / "receipt.json").exists() else {}
                found = receipt.get("result")
                result: dict = found if isinstance(found, dict) else {}
                if result.get("status") == "blocked" or str(result.get("summary", "")).startswith("VERDICT: BLOCK"):
                    return True
                if (worker / "events.jsonl").exists():
                    final = None  # 只看最终消息；中间说明里提到 BLOCK 不算
                    for line in (worker / "events.jsonl").read_text().splitlines():
                        event = json.loads(line) if line.strip() else {}
                        item = event.get("item") or {}
                        if event.get("type") == "item.completed" and item.get("type") == "agent_message":
                            final = str(item.get("text", ""))
                    if final is not None and _message_blocks(final):
                        return True
            except (OSError, ValueError, AttributeError, IdentityError):
                return True  # 证据读不了（含 _read 的权限、属主、符号链接拒绝）按 BLOCK 处理
        return False

    def _patch_of(self, old: dict) -> str | None:
        """旧 run 的补丁身份；没有 patch_id 字段的旧 run 按其冻结 SHA 现场重算，算不出时返回 None（调用方按同补丁处理）。"""
        if old.get("patch_id"):
            return old["patch_id"]
        try:
            return patch_identity(self.source, old["merge_base_sha"], old["head_sha"])
        except (subprocess.CalledProcessError, KeyError):
            return None

    def reuse_source(self, target: ReviewTarget) -> dict | None:
        """同 PR 中可沿用的正式 PASS 原件；规则见模块文档。只认真实双审，不认沿用产生的 success。
        同一补丁只要有过 BLOCK，就不沿用任何 PASS。历史读不了（JSON 损坏、权限、属主、符号链接）一律不沿用，
        是否仍可登记及双审由同合同历史准入决定。"""
        try:
            return self._reuse_source(target)
        except (OSError, ValueError, KeyError, TypeError, AttributeError, IdentityError):
            return None

    def _reuse_source(self, target: ReviewTarget) -> dict | None:
        if not target.patch_id or target.review_contract != REVIEW_CONTRACT:
            return None
        # 本 run 已有任何 worker 状态：双审已经开始，只能恢复双审，不能改走沿用。
        folder = self.state_root / "runs" / target.key
        if (folder / "plan.json").exists() or any((folder / slot).exists() for slot in (*MODELS, _verifier_slot())):
            return None
        rows = self.status(target.pr_number)
        # 当前 head 上已有别的 run，说明这是对同一 head 的再次 attempt，即要求重新独审，不沿用。
        if any(row["target"].get("head_sha") == target.head_sha and row["target"].get("run_id") != target.run_id
               for row in rows):
            return None
        # 同一补丁（补丁身份算不出的按同补丁）只要有 run 未完结（见 _settled：所有已派发 reviewer 都有
        # 可读回执才算，不看 outcome 是否存在），或任一 reviewer 留下过 BLOCK 证据，就不沿用（fail closed）。
        same = [row for row in rows if row["target"].get("run_id") != target.run_id
                and self._patch_of(row["target"]) in (target.patch_id, None)]
        if any(not self._settled(row) or self._reviewer_blocked(row) for row in same):
            return None
        # 最新有效裁定：来源只能是同补丁最晚登记的那次真实双 PASS；在它之后登记的同补丁 run
        # （例如以 FAILED、STALE 收场的显式重审）只要不是 PASS，旧 PASS 就已被取代，不得复活。
        def registered(row: dict) -> int:
            return int(row["target"].get("registered_at_ns", 0))
        for row in sorted(rows, key=registered, reverse=True):
            saved, old = row["outcome"], row["target"]
            if (not saved or not self._settled(row) or old["run_id"] == target.run_id
                    or old["repository_id"] != target.repository_id
                    or saved.get("verdict") != "PASS" or saved.get("state") != "success" or "reused_from" in saved
                    or "migrated" in saved
                    or (saved.get("publication") or {}).get("state") != "success"
                    or [(r["model"], r["verdict"]) for r in saved.get("reviews", [])]
                    != [(m, "PASS") for m in MODELS]
                    or old.get("controller_code_head") != target.controller_code_head
                    or old.get("policy_version") != target.policy_version
                    or old.get("review_contract") != target.review_contract
                    or old.get("patch_id") != target.patch_id):
                continue
            try:  # 不只信记录：按原 run 冻结的 SHA 重算补丁身份。
                if patch_identity(self.source, old["merge_base_sha"], old["head_sha"]) != target.patch_id:
                    continue
            except subprocess.CalledProcessError:
                continue
            if any(registered(other) > registered(row) and (other["outcome"] or {}).get("verdict") != "PASS"
                   for other in same):
                return None
            prior = self._prior_rounds(target, rows)
            if prior and prior[-1].open_important:
                return None
            return saved
        return None

    def reusable(self, target: ReviewTarget) -> tuple[dict, dict] | None:
        """可沿用的原件及本次部署准入；登记时的空间准入与发布前的沿用决定用同一判定。"""
        source = self.reuse_source(target)
        admission = self.reuse_admission(target, source) if source is not None else None
        return (source, admission) if source is not None and admission is not None else None

    def _deployment_admission(self, controller: str) -> dict | None:
        """与正式派发同一组部署准入（worker --admission-only，在正在执行的代码所在仓库运行）：controller 已提交、
        head 等于 controller，当前镜像和隔离合同有 accepted 记录。不通过返回 None。"""
        try:
            env = _review_worker_env()
            done = subprocess.run([*self.launcher, "--admission-only"], env=env, cwd=SOURCE_REPO, stdin=subprocess.DEVNULL,
                                  capture_output=True, text=True, timeout=300)
            admission = json.loads(done.stdout) if done.returncode == 0 else None
        except (OSError, subprocess.TimeoutExpired, ValueError, TypeError, IdentityError):
            return None
        if (not isinstance(admission, dict) or admission.get("controller_code_head") != controller
                or not re.fullmatch(r"sha256:[a-f0-9]{64}", str(admission.get("image_id", "")))):
            return None
        contract = admission.get("isolation_contract")
        if not isinstance(contract, str) or not re.fullmatch(r"[a-f0-9]{64}", contract):
            return None
        return {"controller_code_head": controller, "image_id": admission["image_id"], "isolation_contract": contract}

    def reuse_admission(self, target: ReviewTarget, source: dict) -> dict | None:
        """沿用前重做部署准入：原 run 两份回执的镜像和隔离合同都须一致，缺失或不符则照常双审。"""
        admission = self._deployment_admission(target.controller_code_head)
        if admission is None:
            return None
        try:
            old_folder = self.state_root / "runs" / ReviewTarget(**source["target"]).key
            receipts = [_read(old_folder / model / "receipt.json") for model in MODELS]
            images = {receipt.get("image_id") for receipt in receipts}
            contracts = {receipt.get("isolation_contract") for receipt in receipts}
        except (OSError, ValueError, TypeError, IdentityError):
            return None
        if images != {admission["image_id"]} or contracts != {admission["isolation_contract"]}:
            return None
        return admission

    def cleanup_checkout(self, target: ReviewTarget, model: str, folder: Path, *, preparing: bool = False) -> bool:
        worker = folder / model
        intent = worker / "prepare.json"
        if not intent.exists():
            return False
        owned = _read(intent)
        checkout = self.checkout_root / target.run_id / model
        if owned.get("run_id") != target.run_id or owned.get("checkout") != str(checkout):
            raise IdentityError("checkout 不属于本次 prepare intent")
        if checkout.is_symlink() or checkout.parent.resolve() != checkout.parent.absolute():
            raise IdentityError("checkout 回收路径含符号链接")
        rows = _ps_rows()
        receipt = _read(worker / "receipt.json") if (worker / "receipt.json").exists() else None
        pid = (_read(worker / "process.json") if (worker / "process.json").exists() else {}).get("pid")
        active = supervisor_alive(worker, rows) or any(
            not state.startswith("Z") and (str(checkout) in command or process == pid)
            for process, _, state, command in rows)
        if active or (not preparing and (receipt is None or not receipt.get("container_closed"))):
            _save(worker / "checkout-cleanup.json", {"state": "retained", "reason": "activity_or_container_unknown"})
            return False
        if preparing and ((worker / "launch.json").exists() or (worker / "process.json").exists()):
            raise EffectPending("已有 launch，不能按未派工 prepare 回收")
        if checkout.exists():
            shutil.rmtree(checkout)
        # 父目录 <run_id> 由同 run 的 reviewer 共用，等全部 reviewer 结束后由 review_pr 收走。
        cleanup: dict[str, Any] = {"state": "removed", "checkout": str(checkout)}
        # #1986：监督删卷失败（回执 volume_removed=false）时这里补删。卷名只认本次 launch 的，不信回执里别的名字。
        launch = _read(worker / "launch.json") if (worker / "launch.json").exists() else {}
        volume = (receipt or {}).get("volume")
        if volume is not None and (receipt or {}).get("volume_removed") is not True:
            if volume != REVIEW_VOLUME_PREFIX + str(launch.get("launch_id")):
                raise IdentityError("回执里的审阅卷不属于本次 launch")
            cleanup.update(volume=volume, volume_state="removed" if self.remove_review_volume(volume) else "retained")
        _save(worker / "checkout-cleanup.json", cleanup)
        return True

    def remove_review_volume(self, name: str) -> bool:
        """先删仍引用卷的容器（Sandcastle close 吞掉 rm 错误、残留的辅助容器会让删卷一直报 in use），再删卷。
        卷已不存在也算删掉；docker 不可用或删不掉返回 False。"""
        if not re.fullmatch(re.escape(REVIEW_VOLUME_PREFIX) + r"[a-f0-9-]{36}", name):
            raise IdentityError("审阅卷名不合规")
        holders = self.docker(["ps", "-a", "-q", "--filter", f"volume={name}"])
        if holders.returncode:
            return False
        for container in holders.stdout.split():
            self.docker(["rm", "-f", container])
        done = self.docker(["volume", "rm", name])
        return done.returncode == 0 or "no such volume" in done.stderr.lower()

    def reap_review_volumes(self) -> list[dict]:
        """#1986：回收已死 launch 留下的审阅卷与容器。监督被 SIGKILL、OOM、Mac 或 Colima 重启打断时，
        它自己的删卷（finally 与退出钩子）都跑不到，回执也可能缺 volume 字段，只能按标签找。
        只动本 state_root 登记过、监督进程已不在的 launch；未登记的 launch_id 一律不碰（可能属于别的 state_root）。
        先列 Docker 对象再取进程表：列出时已存在的对象，其监督要么仍在进程表里，要么已经退出。"""
        value = '{{.Label "' + REVIEW_LABEL + '"}}'
        volumes = self.docker(["volume", "ls", "--filter", f"label={REVIEW_LABEL}", "--format", "{{.Name}}\t" + value])
        containers = self.docker(["ps", "-a", "--filter", f"label={REVIEW_LABEL}", "--format", "{{.ID}}\t" + value])
        if volumes.returncode or containers.returncode:
            return self._reaper_log([{"action": "skipped", "reason": "docker_unavailable"}])
        owned: dict[str, dict[str, list[str]]] = {}
        for kind, listing in (("volumes", volumes), ("containers", containers)):
            for line in listing.stdout.splitlines():
                name, _, launch_id = line.partition("\t")
                if name.strip():
                    owned.setdefault(launch_id.strip(), {"volumes": [], "containers": []})[kind].append(name.strip())
        if not owned:
            return []
        rows = _ps_rows()
        workers: dict[str, Path] = {}
        for path in (self.state_root / "runs").glob("*/*/launch.json"):
            try:
                workers[str(_read(path)["launch_id"])] = path.parent
            except (OSError, ValueError, KeyError, TypeError, IdentityError):
                continue
        entries: list[dict[str, Any]] = []
        live_volumes = 0
        for launch_id, items in sorted(owned.items()):
            worker = workers.get(launch_id)
            if worker is not None and supervisor_alive(worker, rows):
                live_volumes += len(items["volumes"])
                continue
            if worker is None:
                entries.append({"action": "retained", "reason": "unknown_launch", "launch_id": launch_id, **items})
                continue
            for container in items["containers"]:
                self.docker(["rm", "-f", container])
            removed = [v for v in items["volumes"]
                       if v == REVIEW_VOLUME_PREFIX + launch_id and self.remove_review_volume(v)]
            entries.append({"action": "reaped", "launch_id": launch_id, "containers": items["containers"],
                            "volumes": removed, "retained_volumes": [v for v in items["volumes"] if v not in removed]})
        # 每轮一行计数：留下的卷（未登记 launch、删不掉）与存活 launch 占着的卷都报出来，不只记删掉的。
        retained = sum(len(e["volumes"]) for e in entries if e["action"] == "retained")
        retained += sum(len(e["retained_volumes"]) for e in entries if e["action"] == "reaped")
        reaped_volumes = sum(len(e["volumes"]) for e in entries if e["action"] == "reaped")
        entries.append({"action": "summary", "reaped_volumes": reaped_volumes,
                        "retained_volumes": retained, "live_volumes": live_volumes})
        # 删掉的卷在 VM 里释放的块要 fstrim 才还给宿主系统盘；本轮没删卷就不 trim。失败只记日志。
        if reaped_volumes:
            try:
                entries.append({"action": "vm_trim", **self.vm_trim(self.checkout_root)})
            except Exception as error:  # noqa: BLE001 — trim 是回收空间的附带动作，不影响派发
                entries.append({"action": "vm_trim", "state": "failed", "reason": type(error).__name__})
        return self._reaper_log(entries)

    def _reaper_log(self, entries: list[dict]) -> list[dict]:
        if entries:
            self.state_root.mkdir(parents=True, exist_ok=True)
            with open(self.state_root / "volume-reaper.jsonl", "a", opener=lambda p, f: os.open(p, f, 0o600)) as log:
                for entry in entries:
                    log.write(json.dumps({"at": time.time(), **entry}, ensure_ascii=False) + "\n")
        return entries

    def _prior_rounds(self, target: ReviewTarget, rows: list[dict] | None = None) -> tuple[PriorRound, ...]:
        try:
            return load_prior_rounds(
                self._status_rows(target.pr_number, previous_for=target) if rows is None else rows,
                repository_id=target.repository_id, policy_version=target.policy_version,
                review_contract=target.review_contract, current_run_id=target.run_id,
                runs_root=self.state_root / "runs",
            )
        except (OSError, ValueError, IdentityError) as error:
            raise PolicyProtocolError(f"同合同历史无法用于轮次裁决：{error}") from error

    def _plan_for_target(self, target: ReviewTarget) -> RoundPlan:
        plan = plan_round(self._prior_rounds(target), target.head_sha, target.merge_base_sha,
                          lambda old, new: _is_strict_ancestor(self.source, old, new))
        if plan.incremental_from and not frozen_patch_range(
            self.source, plan.incremental_from, target.head_sha, target.base_sha,
        ).files:
            plan = replace(plan, incremental_from=None)
        return plan

    def _load_or_freeze_plan(self, target: ReviewTarget, folder: Path) -> RoundPlan:
        path = folder / "plan.json"
        if os.path.lexists(path):
            return deserialize_plan(_read(path))
        with self._pr_lock(target.pr_number):
            plan = self._plan_for_target(target)
            _save(path, serialize_plan(plan))
        return plan

    def run_review(self, target: ReviewTarget, model: str, folder: Path) -> ReviewOutcome:
        plan_path = folder / "plan.json"
        plan = deserialize_plan(_read(plan_path)) if os.path.lexists(plan_path) else None
        incremental_from = plan.incremental_from if plan else None
        prompt = review_prompt(target, _changed_files(self.source, target), plan) if incremental_from else None
        return self._run_worker(target, model, model, folder, prompt=prompt,
                                extra_commits=(incremental_from,) if incremental_from else (),
                                role="finder", incremental_from=incremental_from)

    def run_verifier(self, target: ReviewTarget, folder: Path, important: tuple[GradedFinding, ...]) -> ReviewOutcome:
        _check_verifier_family()
        slot = _verifier_slot()
        if not (folder / slot / "launch.json").exists():
            self.admit_quota()
        try:
            prompt = verifier_prompt(target, _changed_files(self.source, target), important)
            return self._run_worker(target, VERIFIER_MODEL, slot, folder, prompt=prompt, extra_commits=(),
                                    role="verifier", incremental_from=None)
        except EffectPending:
            raise
        except Exception as error:
            return ReviewOutcome(VERIFIER_MODEL, "FAILED", None, str(error))

    def _validate_worker(self, target: ReviewTarget, model: str, worker: Path, *,
                         role: Literal["finder", "verifier"] = "finder", incremental_from: str | None = None,
                         prompt: str | None = None, legacy: bool = False) -> ReviewOutcome:
        try:
            launch = _read(worker / "launch.json")
            if launch.get("model") != model or (prompt is not None and launch.get("prompt") != prompt):
                return ReviewOutcome(model, "FAILED", None, "launch 模型或提示词与冻结审阅输入不符")
            return validate_review(target, launch, _read(worker / "receipt.json"), worker, self.source,
                                   role=role, incremental_from=incremental_from, legacy=legacy)
        except (OSError, ValueError, IdentityError, KeyError, TypeError, AttributeError):
            return ReviewOutcome(model, "FAILED", None, "launch 或监督回执缺失或损坏")

    def _run_worker(self, target: ReviewTarget, model: str, slot: str, folder: Path, *,
                    prompt: str | None, extra_commits: tuple[str, ...], role: Literal["finder", "verifier"],
                    incremental_from: str | None) -> ReviewOutcome:
        worker = folder / slot
        if worker.is_symlink():
            raise IdentityError("工蜂目录不能是符号链接")
        if not (worker / "launch.json").exists():
            env = _review_worker_env(("CLIPROXY_LOCAL_KEY",))
            checkout = self.checkout_root / target.run_id / slot
            # 每次派发前回收已死 launch 的孤儿卷与容器（VM 磁盘在 macOS 系统盘上）；回收失败不挡派发。
            try:
                self.reap_review_volumes()
            except Exception as error:  # noqa: BLE001 — 回收是兜底，失败只记日志
                self._reaper_log([{"action": "failed", "reason": type(error).__name__}])
            worker.mkdir(mode=0o700, exist_ok=True)
            if (worker / "prepare.json").exists() and not self.cleanup_checkout(target, slot, folder, preparing=True):
                raise EffectPending("prepare 仍有活动进程，不回收或重复派工")
            _save(worker / "prepare.json", {"run_id": target.run_id, "checkout": str(checkout)})
            frozen = (prepare_review(target, self.source, checkout, prompt=prompt, extra_commits=extra_commits)
                      if prompt is not None or extra_commits else prepare_review(target, self.source, checkout))
            if self._stop.is_set():
                raise EffectPending("控制器中断：未派发，prepare 留待同键重跑回收")
            if shutil.disk_usage(checkout).free < SPACE_RESERVE:
                raise IdentityError("空间不足：模型启动前剩余空间低于 256 MiB；未启动模型")
            launch = {"run_id": target.run_id, "launch_id": str(uuid.uuid4()), "pr_number": target.pr_number,
                      "model": model, "head_sha": target.head_sha, "base_sha": target.base_sha,
                      "merge_base_sha": target.merge_base_sha, "controller_code_head": target.controller_code_head,
                      "checkout": str(checkout), "prompt": frozen.prompt, "mode": "review"}
            _save(worker / "launch.json", launch)
            with open(worker / "supervisor.log", "ab", opener=lambda p, f: os.open(p, f, 0o600)) as log:
                try:
                    process = subprocess.Popen([*self.launcher, "--output-dir", str(worker)], env=env,
                                               stdin=subprocess.DEVNULL, stdout=log, stderr=log, start_new_session=True)
                except OSError:
                    _save(worker / "receipt.json", {**launch, "prompt": None, "status": "failed",
                          "failure_reason": "SupervisorNotStarted", "container_closed": True})
                    raise
            _save(worker / "process.json", {"pid": process.pid, "launch_id": launch["launch_id"]})
        else:
            process = None
        launch = _read(worker / "launch.json")
        while not (worker / "receipt.json").exists():
            if self._stop.is_set():
                raise EffectPending("控制器中断：已派发的 reviewer 留待按 launch 收养")
            rows = _ps_rows()
            if not supervisor_alive(worker, rows):
                if (worker / "receipt.json").exists():
                    break
                if process is not None and process.poll() is None:
                    time.sleep(self.poll_seconds)
                    continue
                recorded = _read(worker / "process.json") if (worker / "process.json").exists() else None
                exited = process is not None and process.returncode is not None
                if exited or (recorded and not any(p == recorded["pid"] and not state.startswith("Z")
                                                  for p, _, state, _ in rows)):
                    _save(worker / "receipt.json", {**launch, "prompt": None, "status": "failed",
                          "failure_reason": "SupervisorExitedWithoutReceipt", "container_closed": False})
                    break
                raise EffectPending("监督进程未见终态，请核本次 launch；重试使用新 attempt")
            time.sleep(self.poll_seconds)
        if process is not None:
            process.wait()
        outcome = self._validate_worker(target, model, worker, role=role, incremental_from=incremental_from, prompt=prompt)
        self.cleanup_checkout(target, slot, folder)
        return outcome

    def _superseded_on_head(self, target: ReviewTarget) -> bool:
        """同 head 上是否已有更晚登记的 attempt（显式重审）：有则本 run 的结论不再发布。"""
        for path in (self.state_root / "runs").glob(f"r*-p{target.pr_number}-*/target.json"):
            try:  # 只读 target.json；别的 run 的 outcome 损坏与此无关。读不了的无法证明同 head，跳过。
                other = _read(path)
                if (other.get("head_sha") == target.head_sha
                        and int(other.get("registered_at_ns", 0)) > target.registered_at_ns):
                    return True
            except (OSError, ValueError, TypeError, IdentityError):
                continue
        return False

    def _publish_final(self, target: ReviewTarget, folder: Path, publisher: StatusPublisher, result: dict) -> dict:
        """最终发布门（新审汇总、中断续发、STALE 恢复共用）：在 PR 锁内确认同 head 没有更晚登记的
        attempt 再发布终态；有就记 STALE（原审查明细保留），由新 attempt 接手。"""
        with self._pr_lock(target.pr_number):
            if self._superseded_on_head(target):
                raise Stale("同 head 已有更晚登记的 attempt，本 run 结论不再发布")
            result["publication"] = self._publish_outcome(publisher, result)
            _save(folder / "outcome.json", result)
        return result

    @staticmethod
    def _publish_outcome(publisher: StatusPublisher, result: dict) -> dict:
        if result["verdict"] == "BLOCK_CONVERGENCE_CAP":
            return publisher.publish(result["state"], detail=CONVERGENCE_CAP_MESSAGE)
        reused = result.get("reused_from")
        return publisher.publish(result["state"], reused["run_id"]) if reused else publisher.publish(result["state"])

    def _resume_publication(self, target: ReviewTarget, folder: Path, publisher: StatusPublisher, saved: dict) -> dict:
        """outcome 已存在时：终态已发布的只对账（不重新判定、不改写）；尚未发布的按来源分别过门——
        真实双审走 _publish_final；沿用结果重新做部署准入，并在 PR 锁内重读历史、确认来源未变，任何一项
        失效都不发布 success，记 STALE（原 outcome 另存为历史），由新 attempt 接手。"""
        reused = saved.get("reused_from") or {}
        record = Journal(folder / "effects").load(f"status-{saved['state']}")
        if record is not None and record["state"] in ("pending", "done"):
            # 终态已发出或已发布（journal 为 pending 或 done）：只对账。主控对账为 reconciled_not_applied 的
            # 等同未发布，下面照常过门（取代检查、沿用重做准入），不直接重发。publish 先读回远端，读到即认领；pending 读不到
            # 上抛待对账、不重发；done 被覆盖也上抛待对账。不重新过门，免得把远端已有的 success 记成「未发布」。
            saved["publication"] = self._publish_outcome(publisher, saved)
            # 认回后落盘，与正常发布同构；否则 outcome 缺 publication，沿用判定（_reuse_source）永远选不到本 run。
            _save(folder / "outcome.json", saved)
            return saved
        if not reused:
            return self._publish_final(target, folder, publisher, saved)
        source = self.reuse_source(target)
        admission = self.reuse_admission(target, source) if source is not None else None
        valid = source is not None and admission is not None and source["run_id"] == reused.get("run_id")
        if valid:
            with self._pr_lock(target.pr_number):
                current = self.reuse_source(target)
                if current is not None and current["run_id"] == reused.get("run_id"):
                    saved["policy_round"] = self._reuse_policy_round(target, current)
                    _save(folder / "outcome.json", saved)
                    saved["publication"] = publisher.publish("success", reused["run_id"])
                    _save(folder / "outcome.json", saved)
                    return saved
        history = f"outcome.reuse-invalidated-{time.time_ns()}.json"
        _save(folder / history, saved)
        result = {**saved, "verdict": "STALE", "stale_from_verdict": saved["verdict"],
                  "reason": "沿用在恢复时已失效（准入、历史或来源改变），未发布 success",
                  "invalidated_reuse": {"history": history}}
        _save(folder / "outcome.json", result)
        return result

    def _reuse_policy_round(self, target: ReviewTarget, source: dict) -> dict:
        policy = normalize_policy_round(source.get("policy_round"), "PASS")
        known_ids = _collect_known_ids(pair for prior in self._prior_rounds(target) for pair in prior.known_ids.items())
        return {**policy, "streak_round": 1, "incremental_from": None, "known_ids": known_ids}

    def _publish_reuse(self, target: ReviewTarget, folder: Path, publisher: StatusPublisher,
                       source: dict, admission: dict) -> dict:
        """在 _pr_lock 内调用：发布 pending、写 outcome、发布沿用 success。"""
        policy_round = self._reuse_policy_round(target, source)
        publisher.publish("pending")
        old = source["target"]
        reused_from = {"run_id": source["run_id"], "reviews": source["reviews"],
                       "publication": source["publication"], "admission": admission,
                       **{k: old[k] for k in ("head_sha", "base_sha", "merge_base_sha", "patch_id")}}
        result: dict[str, Any] = {"run_id": target.run_id, "verdict": "PASS", "state": "success",
                                  "target": asdict(target), "reviews": [], "reused_from": reused_from,
                                  "verifier": None, "policy_round": policy_round}
        _save(folder / "outcome.json", result)
        result["publication"] = publisher.publish("success", source["run_id"])
        _save(folder / "outcome.json", result)
        return result

    def run_reviewers(self, target: ReviewTarget, folder: Path) -> list[ReviewOutcome]:
        """全新派发时各 reviewer 并发（各用自己的 worker 目录和 checkout），全部结束后再汇总。
        已有任何 worker 状态即为恢复，按原顺序串行：第一位 FAILED 后不再派发新的 reviewer，但已派发的照样收养到终态
        （否则会在另一位仍在运行时写出 outcome）；待对账立即上抛。"""
        self._stop.clear()  # 同一实例上次被中断后，恢复不能卡在旧的停止标志上
        if any((folder / model).exists() for model in MODELS):
            outcomes: list[ReviewOutcome] = []
            for model in MODELS:
                if any(o.verdict == "FAILED" for o in outcomes) and not (folder / model / "launch.json").exists():
                    continue
                try:
                    outcomes.append(self.run_review(target, model, folder))
                except EffectPending:
                    raise
                except Exception as error:
                    outcomes.append(ReviewOutcome(model, "FAILED", None, str(error)))
            return outcomes
        with ThreadPoolExecutor(max_workers=len(MODELS)) as pool:
            futures = [pool.submit(self.run_review, target, model, folder) for model in MODELS]
            try:
                wait(futures)
            except BaseException:
                # Ctrl-C 等落在主线程：通知线程不再等回执，已派发的 reviewer 之后按 launch 收养（与串行时一致）。
                self._stop.set()
                wait(futures)
                raise
        outcomes = []
        for model, future in zip(MODELS, futures, strict=True):
            failure = future.exception()
            if isinstance(failure, EffectPending) or (failure is not None and not isinstance(failure, Exception)):
                raise failure  # 与串行一致：待对账和中断不折算成 FAILED。
            outcomes.append(future.result() if failure is None else ReviewOutcome(model, "FAILED", None, str(failure)))
        return outcomes

    @staticmethod
    def _round_result(plan: RoundPlan, outcomes: list[ReviewOutcome], folder: Path,
                      get_verifier: Callable[[tuple[GradedFinding, ...]], ReviewOutcome]) -> dict[str, Any]:
        """发布与恢复共用裁决逻辑；只有调用方决定派发核实器还是重验旧回执。"""
        result: dict[str, Any] = {"verifier": None}
        try:
            merged = _merge_finders(plan, outcomes)
            important = important_candidates(merged)
            verifier = None
            if important:
                verifier = get_verifier(important)
                result["verifier"] = asdict(verifier)
            elif (folder / _verifier_slot() / "launch.json").exists():
                raise PolicyProtocolError("未找到已派发核实器对应的重要发现")
            decision = _decide_round(plan, merged, outcomes, verifier)
            result.update(verdict=decision.verdict, state=decision.state,
                          policy_round=serialize_policy_round(plan, decision))
        except PolicyProtocolError as error:
            result.update(verdict="FAILED", state="error", reason=str(error))
        return result

    def review_pr(self, number: int, attempt: int = 1) -> dict:
        target = self.target(number, attempt)
        assert self.gateway is not None
        folder = self.state_root / "runs" / target.key
        with _lock(folder):
            publisher = StatusPublisher(self.gateway, target, folder, self.state_root / "status-locks")
            try:
                publisher.check_current()
                if (folder / "outcome.json").exists():
                    saved = _read(folder / "outcome.json")
                    if saved["verdict"] == "STALE":
                        # 不看原因文案：recover_stale 重验目标、controller、取代关系与全部回执，任何一项不满足原样返回。
                        return self.recover_stale(target, folder, publisher, saved)
                    return self._resume_publication(target, folder, publisher, saved)
                reuse = self.reusable(target) if target.reuse_planned else None
                if reuse is not None:
                    source, admission = reuse
                    with self._pr_lock(target.pr_number):
                        # 部署准入在锁外，可能耗时；锁内重读历史，来源仍是同一个才发布。
                        current = self.reuse_source(target)
                        if current is not None and current["run_id"] == source["run_id"]:
                            return self._publish_reuse(target, folder, publisher, current, admission)
                if target.reuse_planned and not any((folder / model).exists() for model in MODELS):
                    self.admit_space(target)  # 登记时因可沿用跳过了总准入，现在退回双审，补做
                if self._superseded_on_head(target):  # 已被同 head 更晚的 attempt 取代：不发 pending、不派模型
                    raise Stale("同 head 已有更晚登记的 attempt，本 run 不再派发")
                plan = self._load_or_freeze_plan(target, folder)
                if any(not (folder / model / "launch.json").exists() for model in MODELS):
                    # 本 run 还要派发新模型（全新派发，或恢复时有 reviewer 尚无 launch）就先过额度闸。
                    # 不按 worker 目录判断：目录在不等于已派发（prepare 中断时目录在、launch 不在）。
                    # 已派发的 reviewer 在自己的进程里照常跑到终态，额度回落后的重跑收养它。
                    self.admit_quota()
                publisher.publish("pending")
                outcomes = self.run_reviewers(target, folder)
                if set(self._dispatched_unfinished(folder)).intersection(MODELS):
                    raise EffectPending("仍有已派发发现者未到终态，不核实")
                result = {"run_id": target.run_id, "target": asdict(target), "reviews": [asdict(o) for o in outcomes],
                          **self._round_result(plan, outcomes, folder, lambda important: self.run_verifier(
                              target, folder, important,
                          ))}
                if self._dispatched_unfinished(folder):  # 含恢复中的核实器；必须到终态才能发布
                    raise EffectPending("仍有已派发工蜂未到终态，不汇总")
                _save(folder / "outcome.json", result)
                return self._publish_final(target, folder, publisher, result)
            except Stale as error:
                result = _read(folder / "outcome.json") if (folder / "outcome.json").exists() else {}
                if result.get("verdict") in ("PASS", "BLOCK", "BLOCK_CONVERGENCE_CAP", "FAILED"):
                    result.setdefault("stale_from_verdict", result["verdict"])
                result.update(run_id=target.run_id, verdict="STALE", reason=str(error), target=asdict(target))
                _save(folder / "outcome.json", result)
                return result
            finally:
                for model in self._reviewers(folder):
                    worker = folder / model
                    if (worker / "prepare.json").exists():
                        if (worker / "receipt.json").exists():
                            self.cleanup_checkout(target, model, folder)
                        elif not (worker / "launch.json").exists():
                            self.cleanup_checkout(target, model, folder, preparing=True)
                run_checkouts = self.checkout_root / target.run_id
                if run_checkouts.is_dir() and not run_checkouts.is_symlink() and not any(run_checkouts.iterdir()):
                    run_checkouts.rmdir()

    def recover_stale(self, target: ReviewTarget, folder: Path, publisher: StatusPublisher, saved: dict,
                      migration: dict | None = None) -> dict:
        """受管恢复：旧版本把 GitHub 认证/传输失败误记为 STALE（双审完整却没发布终态）。
        不重跑模型、不改旧记录：确认 PR 与 controller 仍是冻结目标，逐个重验已有回执且与原记录一致，
        原 STALE 记录另存为历史，再发布终态。任何一项不满足就返回 STALE，
        并把磁盘 outcome 写回这份 STALE（带上本次拒绝原因 `recovery_refused`）——重试分支可能先把 `saved` 换成历史里更早的
        STALE 记录（见 migrate_stale 的 history 回退），这时磁盘上留着的是上一次迁移写下、未发布的终态，
        原样 `return saved` 不会动磁盘，返回值与磁盘就此分叉（#1944）。"""
        def refuse(reason: str) -> dict:
            refused = {**saved, "recovery_refused": reason}
            _save(folder / "outcome.json", refused)
            return refused
        try:
            publisher.check_current()  # 精确 head、base、目标与 controller；认证仍坏会上抛 EffectPending
        except Stale as error:
            return refuse(str(error))
        verified_round = "policy_round" in saved or os.path.lexists(folder / "plan.json")
        if self._dispatched_unfinished(folder):
            return refuse("仍有已派发工蜂未到终态")
        plan = None
        try:
            if verified_round:
                plan = deserialize_plan(_read(folder / "plan.json"))
        except (OSError, ValueError, IdentityError) as error:
            return refuse(f"无法重验冻结轮次计划：{error}")
        recorded = [(r.get("model"), r.get("verdict")) for r in saved.get("reviews", [])]
        outcomes = []
        try:
            names = _changed_files(self.source, target) if plan is not None else ()
            for model in MODELS:
                worker = folder / model
                if not (worker / "launch.json").exists() or not (worker / "receipt.json").exists():
                    return refuse(f"{model} 缺少 launch.json 或 receipt.json，无法重验")
                outcomes.append(self._validate_worker(
                    target, model, worker, incremental_from=plan.incremental_from if plan else None,
                    prompt=review_prompt(target, names, plan) if plan else None, legacy=not verified_round,
                ))
        except (OSError, ValueError, IdentityError, subprocess.CalledProcessError) as error:
            return refuse(f"无法重验发现者回执：{error}")
        if [(o.model, o.verdict) for o in outcomes] != recorded:
            return refuse("重验结果与原记录不一致")
        if plan is not None:
            def revalidate_verifier(important: tuple[GradedFinding, ...]) -> ReviewOutcome:
                worker = folder / _verifier_slot()
                if not (worker / "launch.json").exists() or not (worker / "receipt.json").exists():
                    raise IdentityError("核实器缺少 launch.json 或 receipt.json，无法重验")
                return self._validate_worker(target, VERIFIER_MODEL, worker, role="verifier",
                                             prompt=verifier_prompt(target, names, important))

            try:
                recomputed = self._round_result(plan, outcomes, folder, revalidate_verifier)
                verdict = recomputed["verdict"]
                recorded_verdict = saved.get("stale_from_verdict")
                recorded_policy = saved.get("policy_round")
                if ("stale_from_verdict" not in saved and "publication" not in saved
                        and isinstance(recorded_policy, dict)):
                    # 旧版未发布的 STALE 可能没标原裁决；只认原 policy_round，不从重算结果反推。
                    recorded_verdict = recorded_policy.get("verdict")
                if verdict != recorded_verdict or recomputed["state"] != saved.get("state"):
                    return refuse("轮次重验结果与原记录不一致")
                if verdict == "FAILED":
                    if recorded_policy is not None:
                        return refuse("失败轮次不应包含 policy_round")
                elif recomputed["policy_round"] != normalize_policy_round(recorded_policy, verdict):
                    return refuse("轮次重验结果与原记录不一致")
            except (OSError, ValueError, IdentityError) as error:
                return refuse(f"无法重验轮次裁决：{error}")
        else:
            if target.policy_version == POLICY and target.review_contract == REVIEW_CONTRACT:
                return refuse("缺少本合同要求的轮次计划和裁决记录")
            sessions = [o.session_id for o in outcomes if o.session_id]
            if len(sessions) != len(set(sessions)):
                return refuse("两独审复用了 session")
            verdict = ("FAILED" if any(o.verdict == "FAILED" for o in outcomes) else
                       "BLOCK" if any(o.verdict == "BLOCK" for o in outcomes) else "PASS")
            recomputed = {"verdict": verdict, "state": {"PASS": "success", "BLOCK": "failure", "FAILED": "error"}[verdict]}
        history = f"outcome.stale-{time.time_ns()}.json"
        _save(folder / history, saved)
        result: dict[str, Any] = {"run_id": target.run_id, "target": asdict(target), **recomputed,
                  "reviews": [asdict(o) for o in outcomes],
                  "recovered_from_stale": {"reason": saved.get("reason"), "history": history},
                  **({"migrated": migration} if migration else {})}
        _save(folder / "outcome.json", result)
        return self._publish_final(target, folder, publisher, result)

    def migrate_stale(self, number: int, attempt: int) -> dict:
        """显式受管迁移：新部署的 controller 补发旧 controller 下双审完整却未发布终态的 STALE run。
        发布者身份取正在执行的代码（干净、已通过部署准入），与原审查 controller 分开记录，不冒充旧 controller；
        重验全部回执、当前 PR 与取代关系后补发，不重跑模型。迁移出的结论不作为沿用来源。"""
        assert self.gateway is not None
        current = load_target(self.gateway, number)
        matches = [p for p in (self.state_root / "runs").glob(
                   f"r{current['repository_id']}-p{number}-{current['base_sha']}-{current['head_sha']}-*-a{attempt}/target.json")]
        if len(matches) != 1:
            raise IdentityError("当前 PR base/head 下找不到唯一的该 attempt 旧 run")
        folder = matches[0].parent
        target = ReviewTarget(**_read(folder / "target.json"))
        publisher_head = check_controller()
        if publisher_head == target.controller_code_head:
            return self.review_pr(number, attempt)  # controller 未变：普通的同 controller 恢复
        admission = self._deployment_admission(publisher_head)
        if admission is None:
            raise IdentityError("当前发布者未通过部署准入，不迁移")
        if target.policy_version != POLICY or target.review_contract not in ("", REVIEW_CONTRACT):
            raise IdentityError("审查 policy 或合同已变更，须新审，不迁移")
        with _lock(folder):
            if not target.review_contract:  # 旧 target 未记合同，用实际派发的提示词确认
                plan_path = folder / "plan.json"
                plan = deserialize_plan(_read(plan_path)) if os.path.lexists(plan_path) else None
                expected_prompt = review_prompt(target, _changed_files(self.source, target), plan)
                for model in MODELS:
                    launch = folder / model / "launch.json"
                    if not launch.exists() or _read(launch).get("prompt") != expected_prompt:
                        raise IdentityError("原审查不是在当前审查合同下产生（模型或提示词不同），须新审，不迁移")
            saved = _read(folder / "outcome.json") if (folder / "outcome.json").exists() else {}
            if saved.get("migrated") and "publication" not in saved:
                # 上次迁移已重验并写下结论，但发布中途失败（认证或传输）：取回原 STALE 记录从头再迁移。
                saved = _read(folder / saved["recovered_from_stale"]["history"])
            if saved.get("verdict") != "STALE" or "publication" in saved:
                raise IdentityError("只迁移未发布终态的 STALE run")
            publisher = StatusPublisher(self.gateway, target, folder, self.state_root / "status-locks",
                                        controller=publisher_head)
            migration = {"review_controller": target.controller_code_head, "publisher_controller": publisher_head,
                         "publisher_admission": admission}
            try:
                return self.recover_stale(target, folder, publisher, saved, migration)
            except Stale as error:
                refused = {**saved, "migration_refused": str(error)}
                _save(folder / "outcome.json", refused)  # 已写下的迁移结论作废，磁盘回到 STALE
                return refused

    def status(self, number: int) -> list[dict]:
        if number <= 0:
            raise ValueError("PR 号必须是正整数")
        return self._status_rows(number)

    def _status_rows(self, number: int, *, previous_for: ReviewTarget | None = None) -> list[dict]:
        rows = []
        for path in sorted((self.state_root / "runs").glob(f"r*-p{number}-*/target.json")):
            target = _read(path)
            if previous_for and (target.get("run_id") == previous_for.run_id or any(
                target.get(key) != getattr(previous_for, key)
                for key in ("repository_id", "policy_version", "review_contract")
            )):
                continue
            outcome = path.with_name("outcome.json")
            rows.append({"target": target, "outcome": _read(outcome) if os.path.lexists(outcome) else None})
        return rows

    def reconcile(self, run_id: str, note: str) -> dict:
        if not note.strip() or not re.fullmatch(r"[a-f0-9-]{36}", run_id):
            raise ValueError("需精确 run-id 和已核实的对账事实")
        matches = [p for p in (self.state_root / "runs").glob("*/target.json") if _read(p)["run_id"] == run_id]
        if len(matches) != 1:
            raise IdentityError("run-id 不唯一或不存在")
        folder = matches[0].parent
        with _lock(folder):
            journal = Journal(folder / "effects")
            pending = [p.stem for p in journal.folder.glob("*.json") if _read(p)["state"] == "pending"]
            if len(pending) != 1:
                raise EffectPending("没有唯一待对账的状态写")
            return journal.reconcile_not_applied(pending[0], note)


def load_identity(config: Path, private_key: Path) -> AppIdentity:
    """发布状态所用的 App 身份。config 是仓库外的非秘密 JSON，字段恰为 DEFAULT_IDENTITY 的四个；
    config 不存在时用 DEFAULT_IDENTITY；存在（含悬空符号链接）但读不了或不合格就拒绝，不回退缺省。"""
    if not config.is_absolute():
        raise IdentityError("App 身份配置必须通过绝对文件路径明确指定")
    values: Any = DEFAULT_IDENTITY
    if os.path.lexists(config):
        directory = config.resolve().parent
        if any((ancestor / ".git").exists() for ancestor in (directory, *directory.parents)):
            raise IdentityError("App 身份配置必须保存在所有 Git 检出之外")
        try:
            values = json.loads(config.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            raise IdentityError("无法读取 App 身份配置") from None
        if not isinstance(values, dict) or set(values) != set(DEFAULT_IDENTITY):
            raise IdentityError("App 身份配置字段必须恰为 " + ", ".join(sorted(DEFAULT_IDENTITY)))
        if type(values["app_slug"]) is not str:
            raise IdentityError("App slug 格式不正确")
    return AppIdentity(values["app_id"], values["installation_id"], REPOSITORY_ID, REPOSITORY,
                       values["app_slug"], private_key, values["installation_permissions"])


def _positive(value: str) -> int:
    number = int(value)
    if number <= 0:
        raise argparse.ArgumentTypeError("必须为正整数")
    return number


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="pilot1742.external_review")
    sub = parser.add_subparsers(dest="command", required=True)
    review = sub.add_parser("review-pr")
    review.add_argument("--pr", required=True, type=_positive)
    review.add_argument("--attempt", type=_positive, default=1)
    review.add_argument("--private-key", required=True, type=Path)
    migrate = sub.add_parser("migrate-stale", help="新部署补发旧 controller 下双审完整却未发布终态的 STALE run")
    migrate.add_argument("--pr", required=True, type=_positive)
    migrate.add_argument("--attempt", type=_positive, default=1)
    migrate.add_argument("--private-key", required=True, type=Path)
    status_cmd = sub.add_parser("status")
    status_cmd.add_argument("--pr", required=True, type=_positive)
    reconcile = sub.add_parser("reconcile")
    reconcile.add_argument("--run-id", required=True)
    reconcile.add_argument("--note", required=True)
    args = parser.parse_args(argv)
    result: dict | list[dict]
    try:
        if args.command in ("review-pr", "migrate-stale"):
            identity = load_identity(IDENTITY_CONFIG, args.private_key)
            with GitHubAppClient(identity, permissions=TOKEN_PERMISSIONS) as client:
                client.verify()
                lane = ExternalReview(RepoGateway(client))
                result = (lane.review_pr(args.pr, args.attempt) if args.command == "review-pr"
                          else lane.migrate_stale(args.pr, args.attempt))
        else:
            lane = ExternalReview(None)  # 本地 status、对账不获取或读取任何凭据。
            result = lane.status(args.pr) if args.command == "status" else lane.reconcile(args.run_id, args.note)
        print(json.dumps(result, ensure_ascii=False, indent=2))
        return 0 if not isinstance(result, dict) or result.get("verdict", "PASS") == "PASS" else 1
    except (IdentityError, EffectPending, ValueError, OSError) as error:
        print(str(error), file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
