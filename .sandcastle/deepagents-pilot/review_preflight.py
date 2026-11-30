#!/usr/bin/env python3
"""#1742 正式独审 attempt 的启动前预检。只报告环境能否启动，不是审阅结果。

每项检查对应一种真实发生过的启动失败（对照表见 REVIEW-PREFLIGHT.md）：
  checkout_root_free_space       PR1866 A1/A2、PR1868 A3：双快照空间不足
  checkout_root_container_mount  PR1868 A1：容器里看到的 checkout_root 是空的
  route / roundtrip              PR1883 A1：Opus 被路由到 Antigravity，tool_choice=auto 上游 400
  credential:codex-host          #1323：宿主进程缺 CLIPROXY_LOCAL_KEY
"""
import argparse
import base64
import hashlib
import http.client
import importlib.util
import json
import os
import re
import shutil
import signal
import socket
import ssl
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
from pathlib import Path

import tomllib

# 与 pilot1742.external_review.SPACE_RESERVE 相同；预检不导入控制器，避免改变其加载面。
SPACE_RESERVE = 256 * 1024 * 1024
# 与 pilot1742.external_review.MODELS 相同（测试核对）。
MODELS = ("kimi-k3.1-pro", "claude-opus-5-5")
CLIPROXY_LOG_DIR = Path.home() / "Library/Application Support/CLIProxyLocal/auth/logs"
# 每个模型可接受的上游路线。Sol 走 Codex OAuth（chatgpt.com）；Kimi 走国内 kimi（api.kimi.com）或国际 kimi-ai
# （api.kimi.ai），CLIProxy 在两者间按同型号候选池切换（CLIProxyLocal ROUTING-KIMI-1696.md）；Opus 走 Claude OAuth。
ROUTES = {"gpt-6.1-sol": {("codex", "chatgpt.com")},
          "gpt-6.2-sol": {("codex:gpt-6.2-sol", "chatgpt.com")},
          "gpt-6.2-astra": {("codex:gpt-6.2-astra", "chatgpt.com")},
          "kimi-k3.1-pro": {("kimi", "api.kimi.com"), ("kimi-ai", "api.kimi.ai")},
          "claude-opus-5-5": {("claude", "api.anthropic.com")}}
# 报告里只回显这些已知路由，其余记作 "other"：日志字段来自上游，不能原样进报告
KNOWN_ROUTES = {*(route for routes in ROUTES.values() for route in routes),
                ("antigravity", "daily-cloudcode-pa.googleapis.com")}
PROVIDER = "cliproxy-local"
SCRUBBED_ENV = "CLIPROXY_LOCAL_KEY"
SHA_RE = re.compile(r"[0-9a-f]{40}")
RESPONSE_STATUSES = ("completed", "incomplete", "failed", "cancelled", "canceled", "in_progress", "queued")
CLEANUP_RESERVE = 3.0  # 总时限里留给回收与输出报告的秒数
OUTPUT_MARGIN = 0.5  # 回收之后杀进程组、删目录、输出报告所留的秒数（机器忙时也够）
# 上游错误只按固定词表分类，不把原文抄进报告（原文可能回显 key，且转义形态无法穷举）
ERROR_CLASSES = (("tool_choice", "tool_choice_unsupported"), ("预扣额度", "quota"), ("quota", "quota"),
                 ("insufficient", "quota"), ("invalid api key", "auth"), ("invalid bearer", "auth"), ("unauthorized", "auth"),
                 ("authentication", "auth"), ("rate limit", "rate_limit"), ("overloaded", "overloaded"),
                 ("model_not_found", "model_not_found"), ("not supported", "unsupported"))


TERMINAL_EVENTS = ("response.completed", "response.done", "response.incomplete", "response.failed", "response.cancelled", "response.canceled", "error")
CREDENTIAL_SOURCES = ("auth.command", "experimental_bearer_token", "env_key")
# 报告协议词表：字段名与枚举值都由本脚本写死、与 key 无关，原样输出不透露 key 的任何信息。
# 合法 key 可以是任意可见 ASCII（如 "ok"），与它们相同或是其子串时，脱敏也不能改写它们（调用方按字段与枚举读结论）。
PROTOCOL_FIELDS = frozenset({
    "kind", "is_review_result", "ready", "checks", "wall_seconds", "usage", "usage_error",
    "name", "class", "ok", "detail",
    "checkout_root", "free_bytes", "required_bytes", "per_snapshot_bytes", "snapshots",
    "image", "nonce_match", "docker_rc", "stderr",
    "scrubbed_env", "source", "proven_by", "error",
    "expected", "actual", "log_found", "session",
    "http_status", "terminal", "status", "length", "sha256_12", "exception", "errno", "not_sent"})
PROTOCOL_VALUES = frozenset({
    "review-preflight", "review-preflight-help",
    "checkout_root_free_space", "checkout_root_container_mount", "credential:codex-host", "probe_cleanup",
    "preflight_internal", *(f"{kind}:{model}" for kind in ("route", "roundtrip") for model in MODELS),
    "space", "mount", "credential", "route", "roundtrip", "cleanup", "tool",
    *TERMINAL_EVENTS, *RESPONSE_STATUSES, "other", *(label for _, label in ERROR_CLASSES), "unclassified",
    "http_error_body_too_large", "http_error_body_protocol_error",
    *(f"{provider}@{host}" for provider, host in KNOWN_ROUTES), *CREDENTIAL_SOURCES})


class Deadline:
    """一次预检的唯一时间来源：检查用到 work，回收与输出用到 total。"""

    def __init__(self, seconds: float):
        self.total = time.monotonic() + seconds
        self.work = self.total - min(CLEANUP_RESERVE, seconds / 2)

    def work_left(self) -> float:
        return max(0.0, self.work - time.monotonic())

    def total_left(self) -> float:
        return max(0.0, self.total - time.monotonic())


def run_bounded(cmd: list[str], timeout: float, *, data: bytes | None = None,
                env: dict | None = None, deadline: Deadline | None = None) -> subprocess.CompletedProcess:
    """预检里唯一的子进程原语：在独立进程组里运行，最多等 timeout 秒（超时抛 TimeoutExpired）；
    无论成败，返回前都杀掉整个进程组，包装脚本留下的后台子进程也一并结束。"""
    if timeout <= 0:
        raise subprocess.TimeoutExpired(cmd, 0)
    proc = subprocess.Popen(cmd, stdin=subprocess.PIPE if data is not None else subprocess.DEVNULL,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env, start_new_session=True)
    timed_out: subprocess.TimeoutExpired | None = None
    try:
        out, err = proc.communicate(data, timeout=min(timeout, deadline.work_left()) if deadline else timeout)
    except subprocess.TimeoutExpired as exc:
        timed_out = exc
        raise
    finally:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:  # 组内已无进程
            pass
        proc.wait()
        if timed_out is not None and proc.stdout is not None:
            try:
                fd = proc.stdout.fileno()
                os.set_blocking(fd, False)
                chunks: list[bytes] = []
                drained = 0
                while drained < 65536:
                    try:
                        chunk = os.read(fd, min(4096, 65536 - drained))
                    except BlockingIOError:
                        break
                    if not chunk:
                        break
                    chunks.append(chunk)
                    drained += len(chunk)
                if chunks:
                    timed_out.stdout = (timed_out.stdout or b"") + b"".join(chunks)
            except (OSError, ValueError):
                pass
        for stream in (proc.stdin, proc.stdout, proc.stderr):
            if stream:
                stream.close()
    return subprocess.CompletedProcess(cmd, proc.returncode, out, err)


def git_environment() -> dict[str, str]:
    """与 external_review.git_environment 相同：不读系统/全局配置、不跟随 replace 引用。"""
    env = {k: os.environ[k] for k in ("PATH", "LANG", "LC_ALL", "TMPDIR") if k in os.environ}
    env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull, GIT_TERMINAL_PROMPT="0",
               GIT_OPTIONAL_LOCKS="0", GIT_NO_REPLACE_OBJECTS="1")
    return env


def snapshot_bytes(source: Path, base: str, head: str, merge_base: str, deadline: Deadline | None = None) -> int:
    """单个模型审阅快照的所需字节，逐项复刻 external_review.prepare_review 的公式。"""
    deadline = deadline or Deadline(60)

    def git(*args: str, data: bytes | None = None) -> bytes:
        result = run_bounded(["git", "-C", str(source), *args], deadline.work_left(), data=data, env=git_environment())
        if result.returncode:
            raise subprocess.CalledProcessError(result.returncode, result.args)
        return result.stdout

    objects = {line.split(b" ", 1)[0] for line in git("rev-list", "--objects", "--no-walk", base, head, merge_base).splitlines()}
    objects.update(git("rev-list", base, head).splitlines())
    sizes = git("cat-file", "--buffer", "--batch-check=%(objectsize)", data=b"\n".join(sorted(objects)) + b"\n").splitlines()
    worktree = sum(int(line.split(b"\t", 1)[0].split()[-1]) for line in git("ls-tree", "-rl", head).splitlines()
                   if line.split()[1] == b"blob")
    return sum(int(size) for size in sizes) + worktree + SPACE_RESERVE


def check_space(args, deadline: Deadline) -> dict:
    per = snapshot_bytes(Path(args.source), args.base, args.head, args.merge_base, deadline)
    need = per * len(MODELS)
    existing = Path(args.checkout_root).absolute()
    while not existing.exists():
        existing = existing.parent
    free = shutil.disk_usage(existing).free
    return {"name": "checkout_root_free_space", "class": "space", "ok": free >= need,
            "detail": {"required_bytes": need, "per_snapshot_bytes": per, "snapshots": len(MODELS), "free_bytes": free}}


def check_mount(args, deadline: Deadline) -> tuple[dict, list[str]]:
    """宿主写一次性 nonce，审阅镜像经同样的只读 bind 挂载 checkout_root 读回；读不到即容器看见的不是真实文件。
    返回 (检查结果, 回收失败列表)。"""
    root = Path(args.checkout_root).absolute()  # docker bind 只接受绝对路径
    nonce = os.urandom(16).hex()
    container = f"preflight-{nonce[:16]}"
    probe = root / container
    detail: dict = {"checkout_root": str(root), "image": args.image}
    ok, cleanup, docker_called, container_done = False, [], False, False
    try:
        root.mkdir(parents=True, exist_ok=True, mode=0o700)
        probe.mkdir(mode=0o700)
        (probe / "nonce").write_text(nonce)
        docker_called = True
        # 与正式审阅容器相同，以宿主 uid:gid 运行（docker-isolation.mts）：探针目录是 0700，镜像用户与宿主不同时
        # 不带 --user 会因 EACCES 误拦健康环境
        result = run_bounded([*docker_command(getattr(args, "review_docker_context", None)), "run", "--rm", "--name", container, "--network", "none", "--read-only",
                              "--user", f"{os.getuid()}:{os.getgid()}",
                              "--mount", f"type=bind,src={root},dst=/checkouts,readonly",
                              "--entrypoint", "cat", args.image, f"/checkouts/{container}/nonce"],
                             deadline.work_left())  # 只受总工作时限约束，不另设固定上限
        seen = result.stdout.decode("utf-8", "replace").strip()
        # docker 约定：125 是 docker 自身出错（容器可能没跑完）；其余退出码来自容器里的命令，容器已跑完、--rm 已删
        container_done = result.returncode >= 0 and result.returncode != 125
        ok = result.returncode == 0 and seen == nonce
        detail.update(docker_rc=result.returncode, nonce_match=seen == nonce,
                      # daemon/registry 的自由文本不进报告，与上游错误正文同样只给分类、长度、摘要
                      stderr=_error_info(result.stderr.decode("utf-8", "replace").strip()))
    except subprocess.TimeoutExpired:
        detail["error"] = "docker run 超时"
    except Exception as error:
        detail["error"] = type(error).__name__
    finally:
        # docker run 被杀或非 0 退出时容器可能已建，--rm 不会清：总是 rm -f（容器不存在时也返回 0）。
        try:
            removed = run_bounded([*docker_command(getattr(args, "review_docker_context", None)), "rm", "-f", container], deadline.total_left() - OUTPUT_MARGIN)
            if removed.returncode:
                cleanup.append(f"docker rm -f {container} 退出 {removed.returncode}")
        except (OSError, subprocess.TimeoutExpired) as error:
            cleanup.append(f"docker rm -f {container} {type(error).__name__}")
        if docker_called and not container_done:
            # 客户端超时被杀或 docker 自身出错时，daemon 可能已收下创建请求并在 rm -f 之后才建出容器：如实报未确认
            cleanup.append(f"docker run 未正常结束，daemon 可能稍后仍建出容器 {container}；请稍后 docker rm -f {container} 确认")
        shutil.rmtree(probe, ignore_errors=True)
        if probe.exists():
            cleanup.append(f"探针目录 {probe} 未删净")
    return {"name": "checkout_root_container_mount", "class": "mount", "ok": ok, "detail": detail}, cleanup


class CredentialError(RuntimeError):
    pass


def _clean_key(value, source: str) -> str:
    """去掉首尾空白；只接受可见 ASCII（0x21–0x7E）的 key（HTTP 头安全）。不设长度或字符子集门槛——
    正式 worker 不设，预检多设就是误报；短 key、含转义的 key 由脱敏形态覆盖。不回显值。"""
    if not isinstance(value, str):
        raise CredentialError(f"{source} 的 key 不是字符串")
    key = value.strip()
    if not key:
        raise CredentialError(f"{source} 的 key 为空")
    if any(not 0x21 <= ord(ch) <= 0x7E for ch in key):
        raise CredentialError(f"{source} 的 key 含非可见 ASCII 字符")
    return key


def codex_accepts_config(codex_bin: str, codex_home: Path, env: dict, deadline: Deadline) -> None:
    """让宿主自己的 codex 离线加载这份配置（`codex features list`，约 50ms、不发请求）：
    provider/auth 字段组合与取值以 Codex 为准，预检不再自己抄一份校验规则。"""
    try:
        result = run_bounded([codex_bin, "features", "list"], deadline.work_left(), env=env)
    except subprocess.TimeoutExpired:
        raise CredentialError("codex 加载配置超时") from None
    except OSError as error:
        raise CredentialError(f"无法运行 codex（{type(error).__name__}）") from None
    if result.returncode != 0:
        # 只取 Codex 报错里的字段名，其余文本可能含配置取值，不进报告
        stderr = result.stderr.decode("utf-8", "replace")
        field = re.search(r"cannot be combined with ([A-Za-z_]+)", stderr)
        reason = f"provider auth cannot be combined with {field.group(1)}" if field else "配置无效"
        raise CredentialError(f"Codex 拒绝加载该配置（退出 {result.returncode}）：{reason}")


def provider_key(codex_home: Path, deadline: Deadline, codex_bin: str = "codex") -> tuple[str, str]:
    """按 Codex 宿主的 provider 配置取 key，且进程环境去掉 CLIPROXY_LOCAL_KEY（#1323 宿主就缺这个变量）。"""
    # 校验与 auth.command 用同一个环境：去掉 CLIPROXY_LOCAL_KEY、CODEX_HOME 指向被检查的配置目录
    env = {**{k: v for k, v in os.environ.items() if k != SCRUBBED_ENV}, "CODEX_HOME": str(codex_home)}
    codex_accepts_config(codex_bin, codex_home, env, deadline)
    path = codex_home / "config.toml"
    if not path.is_file():  # FIFO 等特殊文件读起来会无界阻塞
        raise CredentialError("Codex config.toml 不是普通文件")
    try:
        config = tomllib.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError) as error:
        raise CredentialError(f"读不到或解析不了 Codex config.toml（{type(error).__name__}）") from None
    providers = config.get("model_providers")
    entry = providers.get(PROVIDER) if isinstance(providers, dict) else None
    if not isinstance(entry, dict):
        raise CredentialError(f"{codex_home}/config.toml 没有 model_providers.{PROVIDER}")
    auth = entry.get("auth")
    if isinstance(auth, dict) and auth.get("command"):
        command, args, timeout_ms = auth["command"], auth.get("args", []), auth.get("timeout_ms", 5000)
        if (not isinstance(command, str) or not isinstance(args, list) or not all(isinstance(a, str) for a in args)
                or isinstance(timeout_ms, bool) or not isinstance(timeout_ms, int | float) or timeout_ms <= 0):
            raise CredentialError("model_providers.auth 的 command/args/timeout_ms 类型无效")
        timeout = min(timeout_ms / 1000, deadline.work_left())
        try:
            result = run_bounded([command, *args], timeout, env=env)
        except subprocess.TimeoutExpired:
            raise CredentialError(f"auth.command 超过 {timeout:g}s 未返回") from None
        except OSError as error:
            raise CredentialError(f"auth.command 无法执行（{type(error).__name__}）") from None
        if result.returncode != 0:
            raise CredentialError(f"auth.command 退出 {result.returncode}")
        return _clean_key(result.stdout.decode("utf-8", "replace"), "auth.command"), "auth.command"
    if entry.get("experimental_bearer_token"):
        return _clean_key(entry["experimental_bearer_token"], "experimental_bearer_token"), "experimental_bearer_token"
    if entry.get("env_key"):
        if not isinstance(entry["env_key"], str) or not env.get(entry["env_key"]):
            # 只回显已知变量名：误填的 key 本身也可能长得像变量名
            name = SCRUBBED_ENV if entry["env_key"] == SCRUBBED_ENV else "<配置的 env_key，不回显>"
            raise CredentialError(f"Missing environment variable: {name}")
        return _clean_key(env[entry["env_key"]], "env_key"), "env_key"
    raise CredentialError(f"model_providers.{PROVIDER} 未配置任何凭据来源")


def check_credential(args, deadline: Deadline) -> tuple[dict, str | None]:
    detail: dict = {"scrubbed_env": SCRUBBED_ENV}
    try:
        key, detail["source"] = provider_key(Path(args.codex_home), deadline, args.codex_bin)
    except CredentialError as error:
        key, detail["error"] = None, str(error)
    else:
        detail["proven_by"] = "两家 roundtrip 都用这把 key"
    return {"name": "credential:codex-host", "class": "credential", "ok": key is not None, "detail": detail}, key


def _secret_forms(secrets) -> list[str]:
    forms = set()
    for secret in secrets:
        if not secret:
            continue
        forms.add(secret.encode("utf-8", "surrogateescape").decode("utf-8", "replace"))
        try:  # key 里的 \uXXXX 之类转义被上游 JSON/TOML 解码后的形态
            decoded = json.loads(f'"{secret}"')
            if isinstance(decoded, str):
                forms.add(decoded)
        except ValueError:
            pass
        forms.update({secret, json.dumps(secret, ensure_ascii=False)[1:-1], json.dumps(secret)[1:-1],
                      repr(secret)[1:-1], secret.strip()})
    # 不按长度过滤：短 key 宁可过度脱敏也不漏（报告里已不含上游原文，剩下的几乎都是本脚本自己的文字）
    return sorted((f for f in forms if f), key=len, reverse=True)


def redact(text: str, secrets, limit: int | None = None) -> str:
    """抹掉 key 的各种形态（原文、JSON/repr 转义），长者优先；再截断，并清掉截断处残留的 key 前缀。"""
    if isinstance(secrets, str) or secrets is None:
        secrets = [secrets]
    forms = _secret_forms(secrets)
    for form in forms:
        text = text.replace(form, "<redacted>")
    if limit is not None and len(text) > limit:
        text = text[:limit]
        # 只有真的截断了，末尾才可能残留 key 前缀；未截断的协议字段不动。
        tail = max((k for form in forms for k in range(len(form) - 1, 1, -1) if text.endswith(form[:k])), default=0)
        if tail:
            text = text[:-tail] + "<redacted>"
    return text


def sanitize(value, secrets, limit: int = 500):
    """对报告逐字段脱敏后截断；在序列化之前做，保证输出仍是合法 JSON。"""
    if isinstance(value, dict):
        return {k if k in PROTOCOL_FIELDS else redact(str(k), secrets, limit): sanitize(v, secrets, limit)
                for k, v in value.items()}
    if isinstance(value, list):
        return [sanitize(v, secrets, limit) for v in value]
    if isinstance(value, str):
        return value if value in PROTOCOL_VALUES else redact(value, secrets, limit)
    return value


def _error_info(body: str) -> dict:
    """上游错误正文只给长度、sha256 前 12 位与固定词表分类，不抄原文。"""
    lowered = body.lower()
    kind = next((label for needle, label in ERROR_CLASSES if needle in lowered), "unclassified")
    return {"class": kind, "length": len(body), "sha256_12": hashlib.sha256(body.encode("utf-8", "replace")).hexdigest()[:12]}


def _extract_worker_result(stdout: bytes) -> dict | None:
    """从 --http-worker 的多行 JSON 输出中提取最后一条完整结果对象。"""
    for raw_line in reversed(stdout.splitlines()):
        line = raw_line.strip()
        if not line:
            continue
        try:
            parsed = json.loads(line)
        except ValueError:
            continue
        if isinstance(parsed, dict) and "ok" in parsed:
            return parsed
    return None


def _extract_status_hint(stdout: bytes) -> int | None:
    """从 --http-worker 提前刷出的状态提示行提取已解析的最终非 200 状态码（201–599）。"""
    for raw_line in reversed(stdout.splitlines()):
        line = raw_line.strip()
        if not line:
            continue
        try:
            parsed = json.loads(line)
        except ValueError:
            continue
        if isinstance(parsed, dict) and set(parsed) == {"status_hint"}:
            code = parsed["status_hint"]
            if isinstance(code, int) and not isinstance(code, bool) and 201 <= code <= 599:
                return code
    return None


def round_trip(url: str, key: str, model: str, session: str, deadline: Deadline) -> dict:
    """整个 HTTP 请求在独立进程组中运行，绝对工作期限到达后先回收再返回。"""
    if deadline.work_left() <= 0:
        return {"http_status": None, "terminal": None, "ok": False, "error": {"not_sent": "总时限已到"}}
    try:
        result = run_bounded(
            [sys.executable, "-I", str(Path(__file__).resolve()), "--http-worker"],
            deadline.work_left(), deadline=deadline,
            data=json.dumps([url, key, model, session, deadline.work, deadline.total]).encode())
        if result.returncode:
            hint = _extract_status_hint(result.stdout or b"")
            if hint is not None:
                return {
                    "http_status": hint,
                    "terminal": None,
                    "ok": False,
                    "error": {
                        "class": "http_error_body_protocol_error",
                        "length": 0,
                        "exception": "RuntimeError",
                        "errno": None,
                    },
                }
            raise RuntimeError("HTTP worker failed")
        parsed = _extract_worker_result(result.stdout or b"")
        if parsed is None:
            raise ValueError("HTTP worker produced no result")
        return parsed
    except subprocess.TimeoutExpired as error:
        hint = _extract_status_hint(error.stdout or b"")
        if hint is not None:
            return {
                "http_status": hint,
                "terminal": None,
                "ok": False,
                "error": {
                    "class": "http_error_body_protocol_error",
                    "length": 0,
                    "exception": "TimeoutError",
                    "errno": None,
                },
            }
        return {"http_status": None, "terminal": None, "ok": False,
                "error": {"exception": type(error).__name__, "errno": None}}
    except Exception as error:
        return {"http_status": None, "terminal": None, "ok": False,
                "error": {"exception": type(error).__name__, "errno": None}}


_MAX_STRICT_IDENTITY_BYTES = 512
_MAX_TRACKED_CONTENT_PARTS = 512


def _utf8_len_exceeds(val: str, limit: int = _MAX_STRICT_IDENTITY_BYTES) -> bool:
    return len(val.encode("utf-8")) > limit


_SSE_EVENT_SCHEMA_KEYS = frozenset({
    "type", "sequence_number", "response_id", "model", "error", "response", "message",
    "item", "item_id", "output_index", "content_index", "summary_index", "annotation", "annotation_index",
    "text", "delta", "refusal", "part", "transcript",
    "arguments", "input", "code", "name", "call_id",
})
_SSE_RESPONSE_SCHEMA_KEYS = frozenset({"id", "model", "status", "error", "incomplete_details", "output"})
_SSE_ITEM_SCHEMA_KEYS = frozenset({
    "id", "type", "role", "phase", "status", "content", "summary", "response_id",
    "call_id", "name", "server_label", "container_id", "arguments", "input", "code", "action", "queries", "result", "error",
})
_SSE_CONTENT_PART_SCHEMA_KEYS = frozenset({"type", "text", "refusal", "annotations", "data", "transcript"})


def _no_duplicate_keys(pairs: list[tuple[str, object]]) -> dict[str, object]:
    out: dict[str, object] = {}
    for key, value in pairs:
        if key in out:
            raise ValueError("duplicate JSON key")
        out[key] = value
    return out


def _check_canonical_schema_keys(obj: object, schema_keys: frozenset[str]) -> None:
    if not isinstance(obj, dict):
        return
    seen_lower: set[str] = set()
    for key in obj:
        lower = key.lower()
        if lower in seen_lower:
            raise ValueError(f"case-duplicate protocol JSON key: {key}")
        if key != lower and lower in schema_keys:
            raise ValueError(f"non-canonical protocol key case: {key}")
        seen_lower.add(lower)


_SSE_EXT_FIELD_RE = re.compile(r"^[A-Za-z][A-Za-z0-9_-]{0,127}$")
_SSE_STANDARD_FIELDS = frozenset({"data", "event", "id", "retry"})


def _is_valid_sse_extension_field(line: str) -> bool:
    """WHATWG SSE 允许接收方忽略合法扩展元数据字段（须含冒号，如 `x-proxy-meta: ...`），
    同时继续拒绝无冒号未知裸行、裸 JSON、非 token 行及标准字段大小写变体。"""
    if not line or line.startswith(":") or ":" not in line:
        return False
    name = line.split(":", 1)[0]
    if not _SSE_EXT_FIELD_RE.fullmatch(name):
        return False
    return name.lower() not in _SSE_STANDARD_FIELDS


def _extract_explicit_response_ids(event: dict, raw_inner: object) -> tuple[list[str], bool]:
    """提取事件中所有显式声明的响应 ID（顶层 response_id、response.id、item.response_id、
    response.output[*].response_id）；显式声明的 output/item 类型错误，或 ID 为 null、
    非字符串、空串或首尾空白均判非法。"""
    found: list[str] = []
    containers: list[tuple[dict, str]] = [(event, "response_id")]
    if isinstance(raw_inner, dict):
        containers.append((raw_inner, "id"))
        if "output" in raw_inner:
            raw_output = raw_inner["output"]
            if not isinstance(raw_output, list):
                return [], False
            for out_item in raw_output:
                if not isinstance(out_item, dict):
                    return [], False
                containers.append((out_item, "response_id"))
    if event.get("type") in ("response.output_item.added", "response.output_item.done"):
        if "item" not in event or not isinstance(event["item"], dict):
            return [], False
        containers.append((event["item"], "response_id"))
    elif "item" in event:
        return [], False
    for obj, key in containers:
        if key not in obj:
            continue
        val = obj[key]
        if not isinstance(val, str) or not val or val.strip() != val or _utf8_len_exceeds(val):
            return [], False
        found.append(val)
    return found, True


def _validate_sse_protocol_key_casing(event: object) -> None:
    if not isinstance(event, dict):
        return
    _check_canonical_schema_keys(event, _SSE_EVENT_SCHEMA_KEYS)
    resp = event.get("response")
    if isinstance(resp, dict):
        _check_canonical_schema_keys(resp, _SSE_RESPONSE_SCHEMA_KEYS)
        output = resp.get("output")
        if isinstance(output, list):
            for item in output:
                if isinstance(item, dict):
                    _check_canonical_schema_keys(item, _SSE_ITEM_SCHEMA_KEYS)
                    for parts_key in ("content", "summary"):
                        parts = item.get(parts_key)
                        if isinstance(parts, list):
                            for part in parts:
                                _check_canonical_schema_keys(part, _SSE_CONTENT_PART_SCHEMA_KEYS)
    item = event.get("item")
    if isinstance(item, dict):
        _check_canonical_schema_keys(item, _SSE_ITEM_SCHEMA_KEYS)
        for parts_key in ("content", "summary"):
            parts = item.get(parts_key)
            if isinstance(parts, list):
                for part in parts:
                    _check_canonical_schema_keys(part, _SSE_CONTENT_PART_SCHEMA_KEYS)
    part = event.get("part")
    if isinstance(part, dict):
        _check_canonical_schema_keys(part, _SSE_CONTENT_PART_SCHEMA_KEYS)


def _reject_json_constant(token: str) -> object:
    raise ValueError(f"non-JSON constant: {token}")


def _contains_surrogate(value: object) -> bool:
    if isinstance(value, str):
        return any(0xD800 <= ord(ch) <= 0xDFFF for ch in value)
    if isinstance(value, list):
        return any(_contains_surrogate(item) for item in value)
    if isinstance(value, dict):
        return any(_contains_surrogate(k) or _contains_surrogate(v) for k, v in value.items())
    return False


_TOOL_STATUS_ALLOWED_TYPES: dict[str, tuple[str, ...]] = {
    "searching": ("web_search_call", "file_search_call"),
    "interpreting": ("code_interpreter_call",),
    "generating": ("image_generation_call",),
    "calling": ("mcp_call",),
}
_COMMON_OUTPUT_ITEM_STATUSES = frozenset(
    ("in_progress", "completed", "incomplete", "failed", "cancelled", "canceled", "queued")
)
_DONE_OUTPUT_ITEM_STATUSES = frozenset(("completed", "incomplete", "failed", "cancelled", "canceled"))
_RESPONSE_LIFECYCLE_EVENTS = frozenset(("response.created", "response.queued", "response.in_progress"))
_TELEMETRY_EVENTS = frozenset(("codex.rate_limits", "codex.response.metadata", "response.metadata", "keepalive"))
_TELEMETRY_FORBIDDEN_KEYS = frozenset(
    (
        "response",
        "error",
        "item",
        "item_id",
        "output_index",
        "content_index",
        "text",
        "delta",
        "refusal",
        "part",
        "arguments",
        "input",
        "code",
        "call_id",
    )
)


_FAILURE_SUB_EVENT_SUFFIXES = (".failed", ".cancelled", ".canceled", ".incomplete")


def _is_failure_sub_event(ev_type: object) -> bool:
    return isinstance(ev_type, str) and ev_type.endswith(_FAILURE_SUB_EVENT_SUFFIXES)


def _is_non_blank_trimmed(val: object) -> bool:
    return isinstance(val, str) and bool(val) and val.strip() == val


def _has_valid_reasoning_parts(parts: object, expected_type: str, *, allow_string: bool = False) -> bool:
    if parts is None:
        return True
    if allow_string and isinstance(parts, str):
        return True
    if not isinstance(parts, list) or len(parts) > _MAX_TRACKED_CONTENT_PARTS:
        return False
    return all(
        isinstance(part, dict) and part.get("type") == expected_type and isinstance(part.get("text"), str)
        for part in parts
    )


def _has_valid_annotations(raw_anns: object) -> bool:
    if raw_anns is None:
        return True
    if not isinstance(raw_anns, list) or len(raw_anns) > _MAX_TRACKED_CONTENT_PARTS:
        return False
    return all(isinstance(ann, dict) and bool(ann) for ann in raw_anns)


def _has_valid_message_content(content: object) -> bool:
    if not isinstance(content, list) or len(content) > _MAX_TRACKED_CONTENT_PARTS:
        return False
    for part in content:
        if not isinstance(part, dict):
            return False
        ptype = part.get("type")
        if not isinstance(ptype, str) or not ptype.strip() or _utf8_len_exceeds(ptype):
            return False
        if ptype == "output_text":
            if not isinstance(part.get("text"), str):
                return False
            if "refusal" in part and part["refusal"] is not None and not isinstance(part["refusal"], str):
                return False
            if "annotations" in part and not _has_valid_annotations(part["annotations"]):
                return False
        elif ptype == "refusal":
            if not isinstance(part.get("refusal"), str):
                return False
            if "text" in part and part["text"] is not None and not isinstance(part["text"], str):
                return False
        elif ptype == "output_audio":
            if "text" in part and part["text"] is not None and not isinstance(part["text"], str):
                return False
            if "refusal" in part and part["refusal"] is not None and not isinstance(part["refusal"], str):
                return False
            if "data" in part and part["data"] is not None and not _is_valid_base64_audio_delta(part["data"]):
                return False
            if "transcript" in part and part["transcript"] is not None and not isinstance(part["transcript"], str):
                return False
        else:
            if "text" in part and part["text"] is not None and not isinstance(part["text"], str):
                return False
            if "refusal" in part and part["refusal"] is not None and not isinstance(part["refusal"], str):
                return False
    return True


def _is_valid_web_search_http_url(raw: object) -> bool:
    if not isinstance(raw, str) or not raw or raw.strip() != raw or len(raw) > 8192:
        return False
    if any(ord(ch) <= 0x20 or ord(ch) == 0x7F for ch in raw):
        return False
    try:
        parsed = urllib.parse.urlsplit(raw)
        _ = parsed.port
    except ValueError:
        return False
    return parsed.scheme.lower() in ("http", "https") and bool((parsed.hostname or "").strip())


def _is_valid_web_search_action(action: object) -> bool:
    if not isinstance(action, dict):
        return False
    atype = action.get("type")
    if not _is_non_blank_trimmed(atype) or _utf8_len_exceeds(atype):
        return False
    if atype == "search":
        has_q = False
        if "query" in action and action["query"] is not None:
            q = action["query"]
            if not isinstance(q, str) or not q.strip():
                return False
            has_q = True
        has_qs = False
        if "queries" in action and action["queries"] is not None:
            qs = action["queries"]
            if not isinstance(qs, list) or not qs or any(not isinstance(x, str) or not x.strip() for x in qs):
                return False
            has_qs = True
        return has_q or has_qs
    if atype == "open_page":
        if "url" not in action or action["url"] is None:
            return True
        return _is_valid_web_search_http_url(action["url"])
    if atype in ("find", "find_in_page"):
        pat = action.get("pattern")
        return _is_valid_web_search_http_url(action.get("url")) and isinstance(pat, str) and bool(pat.strip())
    return False


def _is_valid_base64_image_result(val: object) -> bool:
    if not isinstance(val, str) or not val or len(val) > MAX_SSE_EVENT_BYTES or len(val) % 4 != 0:
        return False
    if any(ch in val for ch in (" ", "\t", "\r", "\n")):
        return False
    try:
        decoded = base64.b64decode(val.encode("ascii"), validate=True)
    except Exception:
        return False
    return len(decoded) > 0 and base64.b64encode(decoded).decode("ascii") == val


def _is_valid_base64_audio_delta(val: object) -> bool:
    if not isinstance(val, str):
        return False
    if val == "":
        return True
    return _is_valid_base64_image_result(val)


class _AudioHashState:
    __slots__ = ("_h", "byte_len")

    def __init__(self) -> None:
        self._h = hashlib.sha256()
        self.byte_len = 0

    def update(self, data: bytes) -> None:
        self._h.update(data)
        self.byte_len += len(data)

    def hexdigest(self) -> str:
        return self._h.hexdigest()


def _audio_part_digests(part: dict) -> tuple[bool, str, bool, str]:
    raw_d = part.get("data")
    if isinstance(raw_d, str):
        decoded = base64.b64decode(raw_d.encode("ascii"), validate=True) if raw_d else b""
        has_d, d_sha = True, hashlib.sha256(decoded).hexdigest()
    else:
        has_d, d_sha = False, ""
    raw_t = part.get("transcript")
    if isinstance(raw_t, str):
        has_t, t_sha = True, hashlib.sha256(raw_t.encode("utf-8")).hexdigest()
    else:
        has_t, t_sha = False, ""
    return has_d, d_sha, has_t, t_sha


def _audio_expected_digests(
    c_idx: int,
    data_hashes: dict[int, _AudioHashState],
    data_done: dict[int, str],
    tr_hashes: dict[int, _AudioHashState],
    tr_done: dict[int, str],
) -> tuple[str | None, str | None]:
    exp_d = data_done.get(c_idx)
    if exp_d is None and c_idx in data_hashes:
        exp_d = data_hashes[c_idx].hexdigest()
    exp_t = tr_done.get(c_idx)
    if exp_t is None and c_idx in tr_hashes:
        exp_t = tr_hashes[c_idx].hexdigest()
    return exp_d, exp_t


def _audio_open_deltas_match(
    part: dict,
    open_d: _AudioHashState | None,
    open_t: _AudioHashState | None,
) -> bool:
    if open_d is not None:
        raw_d = part.get("data")
        if not isinstance(raw_d, str):
            return False
        dec_d = base64.b64decode(raw_d.encode("ascii"), validate=True) if raw_d else b""
        if len(dec_d) < open_d.byte_len or hashlib.sha256(dec_d[: open_d.byte_len]).hexdigest() != open_d.hexdigest():
            return False
    if open_t is not None:
        raw_t = part.get("transcript")
        if not isinstance(raw_t, str):
            return False
        enc_t = raw_t.encode("utf-8")
        if len(enc_t) < open_t.byte_len or hashlib.sha256(enc_t[: open_t.byte_len]).hexdigest() != open_t.hexdigest():
            return False
    return True


def _unkeyed_snapshot_audio_satisfied(
    raw_output: list,
    unkeyed_audio_open: set[tuple[int, str]],
    unkeyed_audio_done: set[tuple[int, str]],
    unkeyed_audio_data_hash: dict[int, _AudioHashState],
    unkeyed_audio_data_done: dict[int, str],
    unkeyed_audio_tr_hash: dict[int, _AudioHashState],
    unkeyed_audio_tr_done: dict[int, str],
    *,
    include_open: bool,
) -> bool:
    if not unkeyed_audio_done and (
        not include_open
        or not (
            unkeyed_audio_open
            or unkeyed_audio_data_hash
            or unkeyed_audio_data_done
            or unkeyed_audio_tr_hash
            or unkeyed_audio_tr_done
        )
    ):
        return True
    snap_audio_parts: dict[int, list[dict]] = {}
    for _it in raw_output:
        if (
            isinstance(_it, dict)
            and _it.get("type") == "message"
            and _it.get("role") == "assistant"
            and isinstance(_it.get("content"), list)
        ):
            for _ac_idx, _ac_part in enumerate(_it["content"]):
                if isinstance(_ac_part, dict) and _ac_part.get("type") == "output_audio":
                    snap_audio_parts.setdefault(_ac_idx, []).append(_ac_part)
    uk_cidxs = {c_i for c_i, _ in unkeyed_audio_done}
    if include_open:
        uk_cidxs |= (
            {c_i for c_i, _ in unkeyed_audio_open}
            | set(unkeyed_audio_data_hash)
            | set(unkeyed_audio_data_done)
            | set(unkeyed_audio_tr_hash)
            | set(unkeyed_audio_tr_done)
        )
    for _uk_cidx in uk_cidxs:
        _exp_d = (
            unkeyed_audio_data_done.get(_uk_cidx)
            if (_uk_cidx, "audio") in unkeyed_audio_done
            else None
        )
        _exp_t = (
            unkeyed_audio_tr_done.get(_uk_cidx)
            if (_uk_cidx, "transcript") in unkeyed_audio_done
            else None
        )
        _open_d = None if (not include_open or _exp_d is not None) else unkeyed_audio_data_hash.get(_uk_cidx)
        _open_t = None if (not include_open or _exp_t is not None) else unkeyed_audio_tr_hash.get(_uk_cidx)
        _cands = (
            snap_audio_parts.get(_uk_cidx, ())
            if _uk_cidx >= 0
            else [p for pl in snap_audio_parts.values() for p in pl]
        )
        if not any(
            _audio_digest_matches(_audio_part_digests(p), _exp_d, _exp_t)
            and ((_open_d is None and _open_t is None) or _audio_open_deltas_match(p, _open_d, _open_t))
            for p in _cands
        ):
            return False
    return True


def _audio_digest_matches(
    digest: tuple[bool, str, bool, str],
    exp_d: str | None,
    exp_t: str | None,
) -> bool:
    has_d, d_sha, has_t, t_sha = digest
    if exp_d is not None:
        if exp_d == "":
            if has_d:
                return False
        elif not has_d or d_sha != exp_d:
            return False
    if exp_t is not None:
        if exp_t == "":
            if has_t:
                return False
        elif not has_t or t_sha != exp_t:
            return False
    return True


def _is_valid_completed_item(item: dict) -> bool:
    if item.get("error") is not None:
        return False
    item_type = item.get("type")
    if item_type == "message":
        return item.get("role") == "assistant" and "content" in item and _has_valid_message_content(item["content"])
    if item_type == "function_call":
        return (
            _is_non_blank_trimmed(item.get("call_id"))
            and _is_non_blank_trimmed(item.get("name"))
            and isinstance(item.get("arguments"), str)
        )
    if item_type == "custom_tool_call":
        return (
            _is_non_blank_trimmed(item.get("call_id"))
            and _is_non_blank_trimmed(item.get("name"))
            and isinstance(item.get("input"), str)
        )
    if item_type in ("mcp_call", "mcp_approval_request"):
        return (
            _is_non_blank_trimmed(item.get("name"))
            and _is_non_blank_trimmed(item.get("server_label"))
            and isinstance(item.get("arguments"), str)
        )
    if item_type == "web_search_call":
        return _is_valid_web_search_action(item.get("action"))
    if item_type == "file_search_call":
        queries = item.get("queries")
        return isinstance(queries, list) and all(isinstance(q, str) for q in queries)
    if item_type == "code_interpreter_call":
        return _is_non_blank_trimmed(item.get("container_id")) and isinstance(item.get("code"), str)
    if item_type == "image_generation_call":
        return _is_valid_base64_image_result(item.get("result"))
    if item_type == "reasoning":
        return (
            ("summary" not in item or _has_valid_reasoning_parts(item["summary"], "summary_text"))
            and ("content" not in item or _has_valid_reasoning_parts(item["content"], "reasoning_text", allow_string=True))
        )
    return False


def _output_item_has_invalid_structure(item: object) -> bool:
    if not isinstance(item, dict):
        return True
    item_type = item.get("type")
    if not isinstance(item_type, str) or not item_type.strip() or _utf8_len_exceeds(item_type):
        return True
    if "id" in item:
        iid = item["id"]
        if not _is_non_blank_trimmed(iid) or _utf8_len_exceeds(iid):
            return True
    if "phase" in item and item["phase"] is not None:
        raw_phase = item["phase"]
        if not isinstance(raw_phase, str) or _utf8_len_exceeds(raw_phase):
            return True
    if item_type == "message":
        if "role" in item and item["role"] != "assistant":
            return True
        if "content" in item and item["content"] is not None and not _has_valid_message_content(item["content"]):
            return True
    else:
        if item_type == "reasoning":
            if "summary" in item and not _has_valid_reasoning_parts(item["summary"], "summary_text"):
                return True
            if "content" in item and not _has_valid_reasoning_parts(item["content"], "reasoning_text", allow_string=True):
                return True
        for t_meta_field in ("call_id", "name", "server_label", "container_id"):
            if t_meta_field in item and item[t_meta_field] is not None:
                mv = item[t_meta_field]
                if not isinstance(mv, str) or _utf8_len_exceeds(mv) or (mv != "" and not _is_non_blank_trimmed(mv)):
                    return True
    if "error" in item and item["error"] is not None:
        if not isinstance(item["error"], dict) or not item["error"]:
            return True
        if item.get("status") not in ("failed", "cancelled", "canceled"):
            return True
    if "status" in item:
        status = item["status"]
        if not isinstance(status, str):
            return True
        allowed_types = _TOOL_STATUS_ALLOWED_TYPES.get(status)
        if allowed_types is not None:
            if item_type not in allowed_types:
                return True
        elif status not in _COMMON_OUTPUT_ITEM_STATUSES:
            return True
        if item_type == "message" and status in ("completed", "incomplete"):
            if item.get("role") != "assistant" or "content" not in item or not _has_valid_message_content(item["content"]):
                return True
        elif item_type != "message" and status == "completed":
            if not _is_valid_completed_item(item):
                return True
    return False


def _bind_output_item(
    iid: str | None,
    idx: int | None,
    item_type: str | None,
    item_id_to_idx: dict[str, int],
    idx_to_item_id: dict[int, str],
    item_type_by_id: dict[str, str],
    item_type_by_idx: dict[int, str],
) -> bool:
    if iid is not None and idx is not None:
        if iid in item_id_to_idx and item_id_to_idx[iid] != idx:
            return False
        if idx in idx_to_item_id and idx_to_item_id[idx] != iid:
            return False
        item_id_to_idx[iid] = idx
        idx_to_item_id[idx] = iid
    eff_id = iid if iid is not None else (idx_to_item_id.get(idx) if idx is not None else None)
    eff_idx = idx if idx is not None else (item_id_to_idx.get(iid) if iid is not None else None)
    if item_type is not None:
        if eff_id is not None:
            prev_t = item_type_by_id.get(eff_id)
            if prev_t is not None and prev_t != item_type:
                return False
            item_type_by_id[eff_id] = item_type
        if eff_idx is not None:
            prev_t = item_type_by_idx.get(eff_idx)
            if prev_t is not None and prev_t != item_type:
                return False
            item_type_by_idx[eff_idx] = item_type
    elif eff_id is not None and eff_idx is not None:
        prev_id_t = item_type_by_id.get(eff_id)
        prev_idx_t = item_type_by_idx.get(eff_idx)
        if prev_id_t is not None and prev_idx_t is not None and prev_id_t != prev_idx_t:
            return False
        if prev_id_t is not None:
            item_type_by_idx[eff_idx] = prev_id_t
        elif prev_idx_t is not None:
            item_type_by_id[eff_id] = prev_idx_t
    return True


def _output_item_has_failure(item: object, *, require_completed: bool = False) -> bool:
    if _output_item_has_invalid_structure(item):
        return True
    assert isinstance(item, dict)
    if item.get("error") is not None:
        return True
    if require_completed:
        if "status" in item and item["status"] != "completed":
            return True
        return not _is_valid_completed_item(item)
    if "status" not in item:
        return False
    return item["status"] in ("failed", "cancelled", "canceled", "incomplete")


_MAX_INT64 = (1 << 63) - 1


def _valid_output_index(val: object) -> int | None:
    if isinstance(val, int) and not isinstance(val, bool) and 0 <= val <= _MAX_INT64:
        return val
    return None


def _valid_item_id(item: dict) -> str | None:
    iid = item.get("id")
    if _is_non_blank_trimmed(iid) and not _utf8_len_exceeds(iid):
        return iid
    return None


def _extract_output_item_id(event: dict, ev_item: dict) -> tuple[str | None, bool]:
    inner_id = _valid_item_id(ev_item)
    if "item_id" not in event:
        return inner_id, True
    raw_ev_iid = event["item_id"]
    if not _is_non_blank_trimmed(raw_ev_iid) or _utf8_len_exceeds(raw_ev_iid):
        return None, False
    if inner_id is not None and raw_ev_iid != inner_id:
        return None, False
    return raw_ev_iid, True


def _inferred_delta_item_type(ev_type: object, event: dict) -> str | None:
    if not isinstance(ev_type, str):
        return None
    if ev_type in ("response.content_part.added", "response.content_part.done"):
        part = event.get("part")
        if isinstance(part, dict):
            ptype = part.get("type")
            if ptype in ("output_text", "refusal", "output_audio"):
                return "message"
            if ptype in ("reasoning_text", "summary_text"):
                return "reasoning"
        return None
    if ev_type in (
        "response.output_text.delta",
        "response.output_text.done",
        "response.output_text.annotation.added",
        "response.refusal.delta",
        "response.refusal.done",
        "response.audio.delta",
        "response.audio.done",
        "response.audio.transcript.delta",
        "response.audio.transcript.done",
    ):
        return "message"
    if ev_type.startswith("response.function_call_arguments."):
        return "function_call"
    if ev_type.startswith("response.custom_tool_call_input."):
        return "custom_tool_call"
    if ev_type.startswith(("response.mcp_call_arguments.", "response.mcp_call.")):
        return "mcp_call"
    if ev_type.startswith("response.reasoning"):
        return "reasoning"
    if ev_type.startswith("response.code_interpreter_call"):
        return "code_interpreter_call"
    if ev_type.startswith("response.file_search_call"):
        return "file_search_call"
    if ev_type.startswith("response.web_search_call"):
        return "web_search_call"
    if ev_type.startswith("response.image_generation_call"):
        return "image_generation_call"
    return None


class _ExactJSONNumber:
    __slots__ = ("raw",)

    def __init__(self, raw: str) -> None:
        self.raw = raw


def _parse_exact_json_int(raw: str) -> int | _ExactJSONNumber:
    """小整数保留为 int 供协议索引字段校验，超长十进制整数保留原始文本避免 CPython 4300 位限制与 Go 分歧。"""
    if len(raw) <= 100:
        return int(raw)
    return _ExactJSONNumber(raw)


def _canonical_json_number(raw: str) -> str:
    """无损、不转浮点的精确十进制规范化，与 Go canonicalJSONNumber 逐字节一致。"""
    s = raw
    neg = False
    if s.startswith("-"):
        neg = True
        s = s[1:]
    e_idx = s.find("e")
    if e_idx < 0:
        e_idx = s.find("E")
    if e_idx >= 0:
        mantissa = s[:e_idx]
        exp_str = s[e_idx + 1:]
    else:
        mantissa = s
        exp_str = ""
    if "." in mantissa:
        int_part, frac_part = mantissa.split(".", 1)
    else:
        int_part, frac_part = mantissa, ""
    digits = (int_part + frac_part).lstrip("0")
    if not digits:
        return "0"
    trimmed = digits.rstrip("0")
    trailing_zeros = len(digits) - len(trimmed)
    digits = trimmed
    delta_exp = trailing_zeros - len(frac_part)
    if not exp_str:
        exp_val_str = "" if delta_exp == 0 else str(delta_exp)
    else:
        exp_neg = exp_str.startswith("-")
        exp_mag = exp_str[1:] if exp_str[0] in ("+", "-") else exp_str
        exp_mag = exp_mag.lstrip("0") or "0"
        if exp_mag == "0":
            exp_neg = False
        if len(exp_mag) <= 15:
            exp_int = (-int(exp_mag) if exp_neg else int(exp_mag)) + delta_exp
            exp_val_str = "" if exp_int == 0 else str(exp_int)
        else:
            # 线性时间十进制字符串加减 delta_exp，避免大整数进制转换开销且不触发 CPython int_max_str_digits。
            step = -delta_exp if exp_neg else delta_exp
            arr = [int(ch) for ch in exp_mag]
            if step > 0:
                carry = step
                for i in range(len(arr) - 1, -1, -1):
                    if carry == 0:
                        break
                    cur = arr[i] + carry
                    arr[i] = cur % 10
                    carry = cur // 10
                if carry > 0:
                    prefix_digits = [int(ch) for ch in str(carry)]
                    arr = prefix_digits + arr
            elif step < 0:
                borrow = -step
                for i in range(len(arr) - 1, -1, -1):
                    if borrow == 0:
                        break
                    cur = arr[i] - borrow
                    if cur >= 0:
                        arr[i] = cur
                        borrow = 0
                    else:
                        need = (-cur + 9) // 10
                        arr[i] = cur + need * 10
                        borrow = need
            mag_str = "".join(str(d) for d in arr).lstrip("0") or "0"
            exp_val_str = "" if mag_str == "0" else (f"-{mag_str}" if exp_neg else mag_str)
    prefix = "-" if neg else ""
    return f"{prefix}{digits}e{exp_val_str}" if exp_val_str else f"{prefix}{digits}"


def _canonical_json(obj: object) -> str:
    if isinstance(obj, _ExactJSONNumber):
        return _canonical_json_number(obj.raw)
    if isinstance(obj, int) and not isinstance(obj, bool):
        return _canonical_json_number(str(obj))
    if isinstance(obj, dict):
        return "{" + ",".join(
            f"{json.dumps(k, ensure_ascii=False)}:{_canonical_json(v)}"
            for k, v in sorted(obj.items())
        ) + "}"
    if isinstance(obj, list):
        return "[" + ",".join(_canonical_json(x) for x in obj) + "]"
    return json.dumps(obj, ensure_ascii=False)


def _unkeyed_done_fingerprint(item: dict) -> str:
    item_type = item.get("type")
    norm: dict[str, object] = {}
    for k, v in item.items():
        if k in ("id", "status", "response_id"):
            continue
        if item_type == "reasoning" and k == "summary" and (v is None or v == []):
            continue
        norm[k] = v
    return _canonical_json(norm)


def _record_and_check_message_phase(
    item_key: str | None,
    item: dict,
    message_kind_by_key: dict[str, str],
    *,
    is_done: bool,
) -> bool:
    if item.get("type") != "message":
        return True
    raw_phase = item.get("phase")
    if raw_phase is not None and (not isinstance(raw_phase, str) or _utf8_len_exceeds(raw_phase)):
        return False
    if item_key is None:
        return True
    phase = raw_phase or ""
    role = item.get("role")
    if role == "assistant" or (role is None and not is_done):
        if phase == "final_answer":
            next_kind = "final_answer"
        elif phase != "":
            next_kind = "commentary"
        elif role == "assistant" and is_done:
            next_kind = "final_answer"
        else:
            next_kind = "any"
    else:
        return True
    prev_kind = message_kind_by_key.get(item_key)
    if prev_kind is None or prev_kind == "any":
        message_kind_by_key[item_key] = next_kind
        return True
    if next_kind == "any" or next_kind == prev_kind:
        return True
    return False


def _canon_stream_key(eff_id: str | None, eff_idx: int | None) -> str | None:
    if eff_id is not None:
        return f"id:{eff_id}"
    if eff_idx is not None:
        return f"idx:{eff_idx}"
    return None


def _migrate_stream_content_key(eff_id: str | None, eff_idx: int | None, *maps: dict) -> bool:
    if eff_id is None or eff_idx is None:
        return True
    old_k, new_k = f"idx:{eff_idx}", f"id:{eff_id}"
    for m in maps:
        if old_k not in m:
            continue
        old_val = m.pop(old_k)
        if new_k not in m:
            m[new_k] = old_val
            continue
        cur_val = m[new_k]
        if isinstance(old_val, dict) and isinstance(cur_val, dict):
            for sub_k, sub_v in old_val.items():
                if sub_k not in cur_val:
                    cur_val[sub_k] = sub_v
                elif isinstance(sub_v, list) or cur_val[sub_k] != sub_v:
                    return False
        elif isinstance(old_val, str) and isinstance(cur_val, str):
            if old_val == "any" or old_val == cur_val:
                continue
            if cur_val == "any":
                m[new_k] = old_val
                continue
            return False
        else:
            return False
    return True


def _record_and_check_tool_meta(
    item_key: str | None,
    item: dict,
    tool_meta: dict[str, dict[str, str]],
    *,
    require_match_complete: bool = False,
    unkeyed_done_call_ids: set[str] | None = None,
    unkeyed_pending_call_ids: set[str] | None = None,
    is_unkeyed_done: bool = False,
    allow_unkeyed_done_promote: bool = False,
) -> bool:
    if item.get("type") == "message":
        return True
    for field in ("call_id", "name", "server_label", "container_id"):
        if field in item and item[field] is not None:
            val = item[field]
            if not isinstance(val, str) or _utf8_len_exceeds(val) or (val != "" and not _is_non_blank_trimmed(val)):
                return False
    raw_cid = item.get("call_id")
    has_cid = isinstance(raw_cid, str) and bool(raw_cid.strip())
    if item_key is None:
        if has_cid:
            if any(other_meta.get("call_id") == raw_cid for other_meta in tool_meta.values()):
                return False
            if unkeyed_done_call_ids is not None and raw_cid in unkeyed_done_call_ids:
                return False
            if unkeyed_pending_call_ids is not None and raw_cid in unkeyed_pending_call_ids:
                return False
            if is_unkeyed_done:
                if unkeyed_done_call_ids is not None:
                    unkeyed_done_call_ids.add(raw_cid)
            elif unkeyed_pending_call_ids is not None:
                unkeyed_pending_call_ids.add(raw_cid)
        return True
    meta = tool_meta.setdefault(item_key, {})
    for field in ("call_id", "name", "server_label", "container_id"):
        present = field in item
        val = item.get(field)
        has_val = isinstance(val, str) and bool(val.strip())
        prev = meta.get(field)
        if prev is not None:
            if has_val:
                if val != prev:
                    return False
            elif present or require_match_complete:
                return False
        elif has_val:
            if field == "call_id":
                for other_k, other_meta in tool_meta.items():
                    if other_k != item_key and other_meta.get("call_id") == val:
                        return False
                if unkeyed_pending_call_ids is not None and val in unkeyed_pending_call_ids:
                    return False
                if (
                    not allow_unkeyed_done_promote
                    and unkeyed_done_call_ids is not None
                    and val in unkeyed_done_call_ids
                ):
                    return False
            meta[field] = val
    return True


def _record_snapshot_prefixes(
    item_key: str | None,
    item: dict,
    part_types: dict[str, dict[int, str]],
    text_prefix: dict[str, dict[int, str]],
    text_seed: dict[str, dict[int, tuple[bool, str]]],
    refusal_prefix: dict[str, dict[int, str]],
    refusal_seed: dict[str, dict[int, tuple[bool, str]]],
    tool_prefix: dict[str, dict[str, str]],
    tool_seed: dict[str, dict[str, tuple[bool, str]]],
    text_deltas: dict[str, dict[int, list[str]]],
    refusal_deltas: dict[str, dict[int, list[str]]],
    tool_deltas: dict[str, dict[str, list[str]]],
    *,
    audio_payload_maps: tuple[
        dict[str, dict[int, _AudioHashState]],
        dict[str, dict[int, str]],
        dict[str, dict[int, _AudioHashState]],
        dict[str, dict[int, str]],
        dict[str, dict[int, bytes]],
        dict[str, dict[int, tuple[bool, bytes]]],
        dict[str, dict[int, str]],
        dict[str, dict[int, tuple[bool, str]]],
    ] | None = None,
) -> bool:
    if item_key is None:
        return True
    if item.get("type") == "message":
        content = item.get("content")
        if isinstance(content, list):
            for c_idx, part in enumerate(content):
                ptype = part["type"]
                prev_pt = part_types.get(item_key, {}).get(c_idx)
                if prev_pt is not None and prev_pt != ptype:
                    return False
                part_types.setdefault(item_key, {})[c_idx] = ptype
                if ptype == "output_text":
                    snap_t = part["text"]
                    prev_pref = text_prefix.get(item_key, {}).get(c_idx)
                    if prev_pref is not None and not snap_t.startswith(prev_pref):
                        return False
                    if snap_t != "":
                        text_prefix.setdefault(item_key, {})[c_idx] = snap_t
                        if c_idx not in text_deltas.get(item_key, {}):
                            item_seeds = text_seed.setdefault(item_key, {})
                            item_seeds[c_idx] = (True, snap_t)
                elif ptype == "refusal":
                    snap_r = part["refusal"]
                    prev_pref = refusal_prefix.get(item_key, {}).get(c_idx)
                    if prev_pref is not None and not snap_r.startswith(prev_pref):
                        return False
                    if snap_r != "":
                        refusal_prefix.setdefault(item_key, {})[c_idx] = snap_r
                        if c_idx not in refusal_deltas.get(item_key, {}):
                            item_seeds = refusal_seed.setdefault(item_key, {})
                            item_seeds[c_idx] = (True, snap_r)
                elif ptype == "output_audio" and audio_payload_maps is not None:
                    ad_h_map, ad_d_map, at_h_map, at_d_map, ad_pref_map, ad_seed_map, at_pref_map, at_seed_map = audio_payload_maps
                    raw_d = part.get("data")
                    dec_d = (
                        base64.b64decode(raw_d.encode("ascii"), validate=True)
                        if isinstance(raw_d, str) and raw_d
                        else (b"" if isinstance(raw_d, str) else None)
                    )
                    prev_d = ad_pref_map.get(item_key, {}).get(c_idx)
                    if prev_d is not None and (dec_d is None or not dec_d.startswith(prev_d)):
                        return False
                    if (
                        dec_d == b""
                        and c_idx in ad_h_map.get(item_key, {})
                        and ad_h_map[item_key][c_idx].hexdigest() != hashlib.sha256(b"").hexdigest()
                    ):
                        return False
                    if dec_d:
                        ad_pref_map.setdefault(item_key, {})[c_idx] = dec_d
                        if c_idx not in ad_h_map.get(item_key, {}) and c_idx not in ad_d_map.get(item_key, {}):
                            ad_seed_map.setdefault(item_key, {})[c_idx] = (True, dec_d)
                    raw_tr = part.get("transcript")
                    prev_tr = at_pref_map.get(item_key, {}).get(c_idx)
                    if prev_tr is not None and (not isinstance(raw_tr, str) or not raw_tr.startswith(prev_tr)):
                        return False
                    if (
                        raw_tr == ""
                        and c_idx in at_h_map.get(item_key, {})
                        and at_h_map[item_key][c_idx].hexdigest() != hashlib.sha256(b"").hexdigest()
                    ):
                        return False
                    if isinstance(raw_tr, str) and raw_tr != "":
                        at_pref_map.setdefault(item_key, {})[c_idx] = raw_tr
                        if c_idx not in at_h_map.get(item_key, {}) and c_idx not in at_d_map.get(item_key, {}):
                            at_seed_map.setdefault(item_key, {})[c_idx] = (True, raw_tr)
        return True
    for t_field in ("arguments", "input", "code"):
        if t_field not in item:
            continue
        snap_v = item[t_field]
        if snap_v is None:
            if (
                t_field in tool_prefix.get(item_key, {})
                or t_field in tool_deltas.get(item_key, {})
                or t_field in tool_seed.get(item_key, {})
            ):
                return False
            continue
        if not isinstance(snap_v, str):
            return False
        prev_pref = tool_prefix.get(item_key, {}).get(t_field)
        if prev_pref is not None and not snap_v.startswith(prev_pref):
            return False
        if snap_v != "":
            tool_prefix.setdefault(item_key, {})[t_field] = snap_v
            if t_field not in tool_deltas.get(item_key, {}):
                item_seeds = tool_seed.setdefault(item_key, {})
                item_seeds[t_field] = (True, snap_v)
    return True


def _record_reasoning_part_stream(
    skey: str,
    idx: int,
    kind: str,
    text: str,
    deltas_map: dict[str, dict[int, list[str]]],
    seed_map: dict[str, dict[int, tuple[bool, str]]],
    prefix_map: dict[str, dict[int, str]],
    done_map: dict[str, dict[int, str]],
    declared_map: dict[str, dict[int, bool]],
) -> bool:
    if kind == "initial":
        if idx in done_map.get(skey, {}):
            return False
        prev_pref = prefix_map.get(skey, {}).get(idx)
        existing_d = deltas_map.get(skey, {}).get(idx)
        existing_s = seed_map.get(skey, {}).get(idx)
        if text != "":
            if prev_pref is not None and not text.startswith(prev_pref):
                return False
            prefix_map.setdefault(skey, {})[idx] = text
            if existing_d is not None:
                if "".join(existing_d) != text:
                    return False
            elif existing_s is not None:
                if existing_s[1] != text:
                    return False
            else:
                seed_map.setdefault(skey, {})[idx] = (False, text)
            declared_map.setdefault(skey, {})[idx] = True
            return True
        if (existing_d is not None and "".join(existing_d) != "") or existing_s is not None or prev_pref is not None:
            return False
        declared_map.setdefault(skey, {})[idx] = True
        return True
    if kind == "delta":
        if idx in done_map.get(skey, {}):
            return False
        declared_map.setdefault(skey, {})[idx] = True
        if idx not in deltas_map.get(skey, {}) and idx in seed_map.get(skey, {}):
            deltas_map.setdefault(skey, {})[idx] = [seed_map[skey].pop(idx)[1]]
        deltas_map.setdefault(skey, {}).setdefault(idx, []).append(text)
        return True
    if kind == "done":
        d_chunks = deltas_map.get(skey, {}).get(idx)
        if d_chunks is not None and "".join(d_chunks) != text:
            return False
        s_entry = seed_map.get(skey, {}).get(idx)
        if s_entry is not None and not s_entry[0] and s_entry[1] != text:
            return False
        prev_pref = prefix_map.get(skey, {}).get(idx)
        if prev_pref is not None and not text.startswith(prev_pref):
            return False
        prev_done = done_map.get(skey, {}).get(idx)
        if prev_done is not None and prev_done != text:
            return False
        declared_map.setdefault(skey, {})[idx] = True
        done_map.setdefault(skey, {})[idx] = text
        return True
    if kind == "snapshot":
        prev_done = done_map.get(skey, {}).get(idx)
        if prev_done is not None and prev_done != text:
            return False
        prev_pref = prefix_map.get(skey, {}).get(idx)
        if prev_pref is not None and not text.startswith(prev_pref):
            return False
        if text != "":
            prefix_map.setdefault(skey, {})[idx] = text
            if idx not in deltas_map.get(skey, {}):
                seed_map.setdefault(skey, {})[idx] = (True, text)
        else:
            existing_d = deltas_map.get(skey, {}).get(idx)
            if (existing_d is not None and "".join(existing_d) != "") or prev_pref is not None:
                return False
        declared_map.setdefault(skey, {})[idx] = True
        return True
    return False


def _reasoning_maps_have_key(
    item_key: str,
    maps: tuple[
        dict[str, dict[int, list[str]]],
        dict[str, dict[int, tuple[bool, str]]],
        dict[str, dict[int, str]],
        dict[str, dict[int, str]],
        dict[str, dict[int, bool]],
    ],
) -> bool:
    return any(bool(m.get(item_key)) for m in maps)


def _item_matches_reasoning_parts(
    item_key: str,
    item: dict,
    field: str,
    expected_type: str,
    maps: tuple[
        dict[str, dict[int, list[str]]],
        dict[str, dict[int, tuple[bool, str]]],
        dict[str, dict[int, str]],
        dict[str, dict[int, str]],
        dict[str, dict[int, bool]],
    ],
    *,
    allow_snapshot_growth: bool = False,
) -> bool:
    deltas_map, seed_map, prefix_map, done_map, declared_map = maps
    raw_parts = item.get(field)
    parts: list[dict] = raw_parts if isinstance(raw_parts, list) else []
    for idx in declared_map.get(item_key, {}):
        if idx >= len(parts) or parts[idx].get("type") != expected_type:
            return False
    for idx, chunks in deltas_map.get(item_key, {}).items():
        if idx >= len(parts) or parts[idx].get("type") != expected_type:
            return False
        got_t = parts[idx].get("text")
        joined = "".join(chunks)
        if allow_snapshot_growth and idx not in done_map.get(item_key, {}):
            if not isinstance(got_t, str) or not got_t.startswith(joined):
                return False
        elif got_t != joined:
            return False
    for idx, final_t in done_map.get(item_key, {}).items():
        if idx >= len(parts) or parts[idx].get("type") != expected_type or parts[idx].get("text") != final_t:
            return False
    for idx, pref in prefix_map.get(item_key, {}).items():
        if idx >= len(parts) or parts[idx].get("type") != expected_type or not parts[idx].get("text", "").startswith(pref):
            return False
    if not allow_snapshot_growth:
        for idx, (from_snap, seed_str) in seed_map.get(item_key, {}).items():
            if not from_snap and (idx >= len(parts) or parts[idx].get("type") != expected_type or parts[idx].get("text") != seed_str):
                return False
    return True


def _verify_part_annotations(
    item_key: str | None,
    c_idx: int,
    part: dict,
    annotations_by_key: dict[str, dict[tuple[int, int], str]],
    annotations_done_by_key: dict[str, dict[int, tuple[str, ...]]],
    *,
    record: bool = True,
    freeze: bool = False,
) -> bool:
    if item_key is None:
        return True
    raw_anns = part.get("annotations")
    anns: list[dict] = raw_anns if isinstance(raw_anns, list) else []
    canon_anns = tuple(_canonical_json(ann) for ann in anns)
    frozen = annotations_done_by_key.get(item_key, {}).get(c_idx)
    if frozen is not None and canon_anns != frozen:
        return False
    tracked = annotations_by_key.get(item_key, {})
    for (t_cidx, a_idx), want_canon in tracked.items():
        if t_cidx != c_idx:
            continue
        if a_idx >= len(canon_anns) or canon_anns[a_idx] != want_canon:
            return False
    if record and canon_anns:
        bucket = annotations_by_key.setdefault(item_key, {})
        for a_idx, canon in enumerate(canon_anns):
            prev = bucket.get((c_idx, a_idx))
            if prev is not None and prev != canon:
                return False
            bucket[(c_idx, a_idx)] = canon
    if freeze:
        done_bucket = annotations_done_by_key.setdefault(item_key, {})
        if c_idx in done_bucket and done_bucket[c_idx] != canon_anns:
            return False
        done_bucket[c_idx] = canon_anns
    return True


def _item_matches_streamed_content(
    item_key: str | None,
    item: dict,
    text_deltas: dict[str, dict[int, list[str]]],
    text_done: dict[str, dict[int, str]],
    refusal_deltas: dict[str, dict[int, list[str]]],
    refusal_done: dict[str, dict[int, str]],
    tool_deltas: dict[str, dict[str, list[str]]],
    tool_done: dict[str, dict[str, str]],
    part_types: dict[str, dict[int, str]],
    text_prefix: dict[str, dict[int, str]],
    refusal_prefix: dict[str, dict[int, str]],
    tool_prefix: dict[str, dict[str, str]],
    text_seed: dict[str, dict[int, tuple[bool, str]]],
    refusal_seed: dict[str, dict[int, tuple[bool, str]]],
    tool_seed: dict[str, dict[str, tuple[bool, str]]],
    annotations_by_key: dict[str, dict[tuple[int, int], str]],
    annotations_done_by_key: dict[str, dict[int, tuple[str, ...]]],
    reasoning_summary_maps: tuple[
        dict[str, dict[int, list[str]]],
        dict[str, dict[int, tuple[bool, str]]],
        dict[str, dict[int, str]],
        dict[str, dict[int, str]],
        dict[str, dict[int, bool]],
    ],
    reasoning_content_maps: tuple[
        dict[str, dict[int, list[str]]],
        dict[str, dict[int, tuple[bool, str]]],
        dict[str, dict[int, str]],
        dict[str, dict[int, str]],
        dict[str, dict[int, bool]],
    ],
    *,
    audio_open_by_key: dict[str, dict[tuple[int, str], bool]] | None = None,
    audio_done_by_key: dict[str, dict[tuple[int, str], bool]] | None = None,
    audio_payload_maps: tuple[
        dict[str, dict[int, _AudioHashState]],
        dict[str, dict[int, str]],
        dict[str, dict[int, _AudioHashState]],
        dict[str, dict[int, str]],
        dict[str, dict[int, bytes]],
        dict[str, dict[int, tuple[bool, bytes]]],
        dict[str, dict[int, str]],
        dict[str, dict[int, tuple[bool, str]]],
    ] | None = None,
    allow_snapshot_growth: bool = False,
) -> bool:
    if item_key is None:
        return True
    item_type = item.get("type")
    status = item.get("status")
    is_completed = status == "completed" or (status is None and not allow_snapshot_growth)
    recorded_parts = part_types.get(item_key, {})
    recorded_anns = annotations_by_key.get(item_key, {})
    recorded_ann_done = annotations_done_by_key.get(item_key, {})
    has_unindexed_audio_open = bool(
        audio_open_by_key and any(c_idx < 0 for c_idx, _ in audio_open_by_key.get(item_key, ()))
    )
    has_unindexed_audio_done = bool(
        audio_done_by_key and any(c_idx < 0 for c_idx, _ in audio_done_by_key.get(item_key, ()))
    )
    has_unindexed_audio = has_unindexed_audio_open or has_unindexed_audio_done
    if audio_payload_maps is not None:
        ad_h = audio_payload_maps[0].get(item_key, {})
        ad_d = audio_payload_maps[1].get(item_key, {})
        at_h = audio_payload_maps[2].get(item_key, {})
        at_d = audio_payload_maps[3].get(item_key, {})
        ad_pref = audio_payload_maps[4].get(item_key, {})
        ad_seed = audio_payload_maps[5].get(item_key, {})
        at_pref = audio_payload_maps[6].get(item_key, {})
        at_seed = audio_payload_maps[7].get(item_key, {})
    else:
        ad_h = ad_d = at_h = at_d = ad_pref = ad_seed = at_pref = at_seed = {}
    tracked_audio_cidxs = set(ad_h) | set(ad_d) | set(at_h) | set(at_d) | set(ad_pref) | set(ad_seed) | set(at_pref) | set(at_seed)
    has_tracked_audio = bool(tracked_audio_cidxs) or has_unindexed_audio
    if item_type == "message":
        if (
            tool_deltas.get(item_key)
            or tool_done.get(item_key)
            or tool_prefix.get(item_key)
            or tool_seed.get(item_key)
            or _reasoning_maps_have_key(item_key, reasoning_summary_maps)
            or _reasoning_maps_have_key(item_key, reasoning_content_maps)
        ):
            return False
        content = item.get("content")
        has_done_parts = bool(
            text_done.get(item_key)
            or refusal_done.get(item_key)
            or recorded_ann_done
            or has_unindexed_audio_done
            or ad_d
            or at_d
        )
        has_tracked_parts = bool(
            recorded_parts
            or recorded_anns
            or has_tracked_audio
            or text_deltas.get(item_key)
            or text_prefix.get(item_key)
            or text_seed.get(item_key)
            or refusal_deltas.get(item_key)
            or refusal_prefix.get(item_key)
            or refusal_seed.get(item_key)
        )
        if is_completed or has_done_parts or has_tracked_parts:
            if not isinstance(content, list):
                return False
            if has_unindexed_audio and not any(part.get("type") == "output_audio" for part in content):
                return False
            check_audio_cidxs = set(ad_h) | set(ad_d) | set(at_h) | set(at_d)
            for ac_idx in check_audio_cidxs:
                if is_completed or not allow_snapshot_growth:
                    exp_d, exp_t = _audio_expected_digests(ac_idx, ad_h, ad_d, at_h, at_d)
                    open_d = open_t = None
                else:
                    exp_d, exp_t = ad_d.get(ac_idx), at_d.get(ac_idx)
                    open_d = None if exp_d is not None else ad_h.get(ac_idx)
                    open_t = None if exp_t is not None else at_h.get(ac_idx)
                if ac_idx >= 0:
                    if ac_idx >= len(content) or content[ac_idx].get("type") != "output_audio":
                        return False
                    if not _audio_digest_matches(_audio_part_digests(content[ac_idx]), exp_d, exp_t):
                        return False
                    if (open_d is not None or open_t is not None) and not _audio_open_deltas_match(
                        content[ac_idx], open_d, open_t
                    ):
                        return False
                else:
                    if not any(
                        part.get("type") == "output_audio"
                        and _audio_digest_matches(_audio_part_digests(part), exp_d, exp_t)
                        and ((open_d is None and open_t is None) or _audio_open_deltas_match(part, open_d, open_t))
                        for part in content
                    ):
                        return False
            for c_idx, pref_b in ad_pref.items():
                if c_idx >= len(content) or content[c_idx].get("type") != "output_audio":
                    return False
                raw_d = content[c_idx].get("data")
                if not isinstance(raw_d, str):
                    return False
                dec_d = base64.b64decode(raw_d.encode("ascii"), validate=True) if raw_d else b""
                if not dec_d.startswith(pref_b):
                    return False
            for c_idx, pref_t in at_pref.items():
                if c_idx >= len(content) or content[c_idx].get("type") != "output_audio":
                    return False
                raw_t = content[c_idx].get("transcript")
                if not isinstance(raw_t, str) or not raw_t.startswith(pref_t):
                    return False
            if is_completed or not allow_snapshot_growth:
                for c_idx, (from_snap, seed_b) in ad_seed.items():
                    if not from_snap:
                        if c_idx >= len(content) or content[c_idx].get("type") != "output_audio":
                            return False
                        raw_d = content[c_idx].get("data")
                        if not isinstance(raw_d, str):
                            return False
                        dec_d = base64.b64decode(raw_d.encode("ascii"), validate=True) if raw_d else b""
                        if dec_d != seed_b:
                            return False
                for c_idx, (from_snap, seed_t) in at_seed.items():
                    if not from_snap:
                        if c_idx >= len(content) or content[c_idx].get("type") != "output_audio" or content[c_idx].get("transcript") != seed_t:
                            return False
            for c_idx, exp_pt in recorded_parts.items():
                if c_idx >= len(content) or content[c_idx].get("type") != exp_pt:
                    return False
            for (c_idx, a_idx), want_canon in recorded_anns.items():
                if c_idx >= len(content) or content[c_idx].get("type") != "output_text":
                    return False
                anns = content[c_idx].get("annotations")
                if not isinstance(anns, list) or a_idx >= len(anns) or _canonical_json(anns[a_idx]) != want_canon:
                    return False
            for c_idx, frozen in recorded_ann_done.items():
                if c_idx >= len(content) or content[c_idx].get("type") != "output_text":
                    return False
                raw_anns = content[c_idx].get("annotations")
                actual = tuple(_canonical_json(a) for a in raw_anns) if isinstance(raw_anns, list) else ()
                if actual != frozen:
                    return False
            for c_idx, part in enumerate(content):
                if part.get("type") == "output_text":
                    if not _verify_part_annotations(
                        item_key,
                        c_idx,
                        part,
                        annotations_by_key,
                        annotations_done_by_key,
                        record=True,
                        freeze=is_completed,
                    ):
                        return False
            for c_idx, chunks in text_deltas.get(item_key, {}).items():
                if c_idx >= len(content) or content[c_idx].get("type") != "output_text":
                    return False
                got_t = content[c_idx].get("text")
                joined = "".join(chunks)
                if allow_snapshot_growth and not is_completed and c_idx not in text_done.get(item_key, {}):
                    if not isinstance(got_t, str) or not got_t.startswith(joined):
                        return False
                elif got_t != joined:
                    return False
            for c_idx, final_t in text_done.get(item_key, {}).items():
                if c_idx >= len(content) or content[c_idx].get("type") != "output_text" or content[c_idx].get("text") != final_t:
                    return False
            for c_idx, pref in text_prefix.get(item_key, {}).items():
                if c_idx >= len(content) or content[c_idx].get("type") != "output_text" or not content[c_idx].get("text", "").startswith(pref):
                    return False
            if not allow_snapshot_growth:
                for c_idx, (from_snap, seed_str) in text_seed.get(item_key, {}).items():
                    if not from_snap and (c_idx >= len(content) or content[c_idx].get("type") != "output_text" or content[c_idx].get("text") != seed_str):
                        return False
            for c_idx, chunks in refusal_deltas.get(item_key, {}).items():
                if c_idx >= len(content) or content[c_idx].get("type") != "refusal":
                    return False
                got_r = content[c_idx].get("refusal")
                joined = "".join(chunks)
                if allow_snapshot_growth and not is_completed and c_idx not in refusal_done.get(item_key, {}):
                    if not isinstance(got_r, str) or not got_r.startswith(joined):
                        return False
                elif got_r != joined:
                    return False
            for c_idx, final_r in refusal_done.get(item_key, {}).items():
                if c_idx >= len(content) or content[c_idx].get("type") != "refusal" or content[c_idx].get("refusal") != final_r:
                    return False
            for c_idx, pref in refusal_prefix.get(item_key, {}).items():
                if c_idx >= len(content) or content[c_idx].get("type") != "refusal" or not content[c_idx].get("refusal", "").startswith(pref):
                    return False
            if not allow_snapshot_growth:
                for c_idx, (from_snap, seed_str) in refusal_seed.get(item_key, {}).items():
                    if not from_snap and (c_idx >= len(content) or content[c_idx].get("type") != "refusal" or content[c_idx].get("refusal") != seed_str):
                        return False
        elif isinstance(content, list):
            for c_idx, part in enumerate(content):
                if part.get("type") == "output_text" and isinstance(part.get("annotations"), list):
                    if not _verify_part_annotations(
                        item_key,
                        c_idx,
                        part,
                        annotations_by_key,
                        annotations_done_by_key,
                        record=True,
                        freeze=False,
                    ):
                        return False
        return True
    if (
        has_tracked_audio
        or recorded_anns
        or recorded_ann_done
        or any(pt in ("output_text", "refusal", "output_audio") for pt in recorded_parts.values())
    ):
        return False
    if (
        text_deltas.get(item_key)
        or text_done.get(item_key)
        or text_prefix.get(item_key)
        or text_seed.get(item_key)
        or refusal_deltas.get(item_key)
        or refusal_done.get(item_key)
        or refusal_prefix.get(item_key)
        or refusal_seed.get(item_key)
    ):
        return False
    for field, final_v in tool_done.get(item_key, {}).items():
        if item.get(field) != final_v:
            return False
    for field, chunks in tool_deltas.get(item_key, {}).items():
        val = item.get(field)
        joined = "".join(chunks)
        if allow_snapshot_growth and not is_completed and field not in tool_done.get(item_key, {}):
            if not isinstance(val, str) or not val.startswith(joined):
                return False
        elif val != joined:
            return False
    for field, pref in tool_prefix.get(item_key, {}).items():
        val = item.get(field)
        if not isinstance(val, str) or not val.startswith(pref):
            return False
    if not allow_snapshot_growth:
        for field, (from_snap, seed_str) in tool_seed.get(item_key, {}).items():
            if not from_snap and item.get(field) != seed_str:
                return False
    if item_type == "reasoning":
        if not _item_matches_reasoning_parts(
            item_key, item, "summary", "summary_text", reasoning_summary_maps, allow_snapshot_growth=allow_snapshot_growth
        ):
            return False
        if not _item_matches_reasoning_parts(
            item_key, item, "content", "reasoning_text", reasoning_content_maps, allow_snapshot_growth=allow_snapshot_growth
        ):
            return False
        if not allow_snapshot_growth:
            for field, r_maps in (("summary", reasoning_summary_maps), ("content", reasoning_content_maps)):
                raw_rp = item.get(field)
                if isinstance(raw_rp, list):
                    for idx, rp in enumerate(raw_rp):
                        if not _record_reasoning_part_stream(item_key, idx, "done", rp["text"], *r_maps):
                            return False
    elif _reasoning_maps_have_key(item_key, reasoning_summary_maps) or _reasoning_maps_have_key(
        item_key, reasoning_content_maps
    ):
        return False
    return True


def _done_status_compatible(done_status: str | None, next_status: object) -> bool:
    if done_status == next_status:
        return True
    return (done_status is None and next_status == "completed") or (
        done_status == "completed" and next_status is None
    )


def _record_and_check_finalized_fp(
    eff_id: str | None,
    eff_idx: int | None,
    item: dict,
    finalized_fp_by_id: dict[str, tuple[str, str | None]],
    finalized_fp_by_idx: dict[int, tuple[str, str | None]],
) -> bool:
    fp = _unkeyed_done_fingerprint(item)
    st = item.get("status") if isinstance(item.get("status"), str) else None
    if eff_id is not None and eff_id in finalized_fp_by_id:
        prev_fp, prev_st = finalized_fp_by_id[eff_id]
        if prev_fp != fp or not _done_status_compatible(prev_st, st):
            return False
    if eff_idx is not None and eff_idx in finalized_fp_by_idx:
        prev_fp, prev_st = finalized_fp_by_idx[eff_idx]
        if prev_fp != fp or not _done_status_compatible(prev_st, st):
            return False
    if eff_id is not None:
        finalized_fp_by_id[eff_id] = (fp, st)
    if eff_idx is not None:
        finalized_fp_by_idx[eff_idx] = (fp, st)
    return True


def _snapshot_covers_done_items(
    done_item_ids: set[str],
    done_item_indices: set[int],
    completed_sub_item_ids: set[str],
    completed_sub_item_indices: set[int],
    unkeyed_done_items: list[tuple[str, str | None]],
    seen_done_ids: set[str],
    seen_done_indices: set[int],
    seen_comp_sub_ids: set[str],
    seen_comp_sub_indices: set[int],
    unmatched_completed_items: list[tuple[int, str | None, dict]],
    item_id_to_idx: dict[str, int],
    idx_to_item_id: dict[int, str],
) -> list[tuple[int, str | None]] | None:
    for did in done_item_ids:
        bound_idx = item_id_to_idx.get(did)
        if did not in seen_done_ids and (bound_idx is None or bound_idx not in seen_done_indices):
            return None
    for didx in done_item_indices:
        bound_id = idx_to_item_id.get(didx)
        if didx not in seen_done_indices and (bound_id is None or bound_id not in seen_done_ids):
            return None
    for cid in completed_sub_item_ids:
        bound_idx = item_id_to_idx.get(cid)
        if cid not in seen_comp_sub_ids and (bound_idx is None or bound_idx not in seen_comp_sub_indices):
            return None
    for cidx in completed_sub_item_indices:
        bound_id = idx_to_item_id.get(cidx)
        if cidx not in seen_comp_sub_indices and (bound_id is None or bound_id not in seen_comp_sub_ids):
            return None
    promoted: list[tuple[int, str | None]] = []
    if unkeyed_done_items:
        scan = 0
        for fp, done_st in unkeyed_done_items:
            found = False
            while scan < len(unmatched_completed_items):
                pos, eff_id, cand = unmatched_completed_items[scan]
                scan += 1
                if _unkeyed_done_fingerprint(cand) == fp and _done_status_compatible(
                    done_st, cand.get("status")
                ):
                    promoted.append((pos, eff_id))
                    found = True
                    break
            if not found:
                return None
    return promoted


def _unkeyed_pending_spec(item: dict, *, require_status: str | None = None, seq: int = 0) -> dict:
    spec: dict = {
        "seq": seq,
        "type": item["type"],
        "role": item.get("role"),
        "phase": item.get("phase") if isinstance(item.get("phase"), str) and item["phase"].strip() else None,
        "require_status": require_status,
        "meta": {
            f: item[f]
            for f in ("call_id", "name", "server_label", "container_id")
            if isinstance(item.get(f), str) and item[f].strip()
        },
        "tool_prefixes": {
            f: item[f]
            for f in ("arguments", "input", "code")
            if isinstance(item.get(f), str) and item[f] != ""
        },
        "content_parts": [],
        "reasoning_summary": [],
        "reasoning_content": [],
    }
    if item["type"] == "message" and isinstance(item.get("content"), list):
        for p in item["content"]:
            if isinstance(p, dict):
                pspec: dict = {"type": p.get("type")}
                if p.get("type") == "output_text":
                    if isinstance(p.get("text"), str):
                        pspec["text"] = p["text"]
                    raw_anns = p.get("annotations")
                    if isinstance(raw_anns, list) and raw_anns:
                        pspec["annotations"] = [_canonical_json(ann) for ann in raw_anns]
                elif p.get("type") == "refusal" and isinstance(p.get("refusal"), str):
                    pspec["refusal"] = p["refusal"]
                elif p.get("type") == "output_audio":
                    if isinstance(p.get("transcript"), str) and p["transcript"] != "":
                        pspec["transcript"] = p["transcript"]
                    if isinstance(p.get("data"), str) and p["data"] != "":
                        pspec["data_bytes"] = base64.b64decode(p["data"].encode("ascii"), validate=True)
                spec["content_parts"].append(pspec)
    elif item["type"] == "reasoning":
        for r_field, key in (("summary", "reasoning_summary"), ("content", "reasoning_content")):
            raw_rp = item.get(r_field)
            if isinstance(raw_rp, list):
                spec[key] = [
                    (rp.get("type"), rp.get("text", ""))
                    for rp in raw_rp
                    if isinstance(rp, dict)
                ]
    return spec


def _unkeyed_pending_matches(spec: dict, cand: dict) -> bool:
    want_type = spec.get("type")
    if want_type is not None and cand.get("type") != want_type:
        return False
    want_role = spec.get("role")
    if want_role is not None and cand.get("role") != want_role:
        return False
    want_phase = spec.get("phase")
    if want_phase is not None and cand.get("phase") != want_phase:
        return False
    req_status = spec.get("require_status")
    if req_status == "incomplete":
        if cand.get("status") != "incomplete" or cand.get("error") is not None:
            return False
    elif req_status == "failed":
        if cand.get("status") not in ("failed", "cancelled", "canceled") and cand.get("error") is None:
            return False
    for f, val in spec.get("meta", {}).items():
        if cand.get(f) != val:
            return False
    for f, pref in spec.get("tool_prefixes", {}).items():
        cv = cand.get(f)
        if not isinstance(cv, str) or not cv.startswith(pref):
            return False
    want_parts = spec.get("content_parts")
    if want_parts:
        cand_content = cand.get("content")
        if not isinstance(cand_content, list) or len(cand_content) < len(want_parts):
            return False
        for idx, pspec in enumerate(want_parts):
            cp = cand_content[idx]
            if not isinstance(cp, dict) or cp.get("type") != pspec.get("type"):
                return False
            if "text" in pspec:
                ct = cp.get("text")
                if not isinstance(ct, str) or not ct.startswith(pspec["text"]):
                    return False
            if "annotations" in pspec:
                cand_anns = cp.get("annotations")
                want_anns = pspec["annotations"]
                if not isinstance(cand_anns, list) or len(cand_anns) < len(want_anns):
                    return False
                for a_idx, want_ann in enumerate(want_anns):
                    if _canonical_json(cand_anns[a_idx]) != want_ann:
                        return False
            if "refusal" in pspec:
                cr = cp.get("refusal")
                if not isinstance(cr, str) or not cr.startswith(pspec["refusal"]):
                    return False
            if "transcript" in pspec:
                ctr = cp.get("transcript")
                if not isinstance(ctr, str) or not ctr.startswith(pspec["transcript"]):
                    return False
            if "data_bytes" in pspec:
                cd = cp.get("data")
                if not isinstance(cd, str):
                    return False
                try:
                    if not base64.b64decode(cd.encode("ascii"), validate=True).startswith(pspec["data_bytes"]):
                        return False
                except Exception:
                    return False
    for r_field, key in (("summary", "reasoning_summary"), ("content", "reasoning_content")):
        want_r = spec.get(key)
        if want_r:
            cand_r = cand.get(r_field)
            if not isinstance(cand_r, list) or len(cand_r) < len(want_r):
                return False
            for idx, (rtype, rtext) in enumerate(want_r):
                cr = cand_r[idx]
                if not isinstance(cr, dict) or cr.get("type") != rtype:
                    return False
                ct = cr.get("text")
                if not isinstance(ct, str) or not ct.startswith(rtext):
                    return False
    return True


def _match_unkeyed_pending_items(
    unkeyed_pending: list[dict],
    cand_items: list[tuple[int, str | None, dict]],
    promoted_seq_by_pos: dict[int, int] | None = None,
) -> list[tuple[int, str | None, dict]] | None:
    if not unkeyed_pending:
        return []
    if len(cand_items) < len(unkeyed_pending):
        return None
    adj: list[list[int]] = []
    for spec in unkeyed_pending:
        p_seq = spec.get("seq", 0)
        edges: list[int] = []
        for j, (pos, _, cand) in enumerate(cand_items):
            if promoted_seq_by_pos is not None and pos in promoted_seq_by_pos:
                if p_seq >= promoted_seq_by_pos[pos]:
                    continue
            if _unkeyed_pending_matches(spec, cand):
                edges.append(j)
        if not edges:
            return None
        adj.append(edges)
    match_right: list[int] = [-1] * len(cand_items)

    def _dfs(u: int, seen: list[bool]) -> bool:
        for v in adj[u]:
            if seen[v]:
                continue
            seen[v] = True
            if match_right[v] == -1 or _dfs(match_right[v], seen):
                match_right[v] = u
                return True
        return False

    for u in range(len(unkeyed_pending)):
        if not _dfs(u, [False] * len(cand_items)):
            return None
    return [cand_items[j] for j, u in enumerate(match_right) if u != -1]


def _bipartite_all_matched(adj: list[list[int]], right_count: int) -> list[int] | None:
    if not adj:
        return []
    for edges in adj:
        if not edges:
            return None
    match_right: list[int] = [-1] * right_count

    def _dfs(u: int, seen: list[bool]) -> bool:
        for v in adj[u]:
            if seen[v]:
                continue
            seen[v] = True
            if match_right[v] == -1 or _dfs(match_right[v], seen):
                match_right[v] = u
                return True
        return False

    for u in range(len(adj)):
        if not _dfs(u, [False] * right_count):
            return None
    return match_right


def _unkeyed_sub_req_matches_slot(req: dict, item: dict, slot_kind: str, slot_idx: int, slot_obj: object) -> bool:
    kind = req["kind"]
    if kind in ("part_exact", "part_prefix"):
        if slot_kind != "content_part" or item.get("type") != "message" or item.get("role") != "assistant":
            return False
        want_cidx = req.get("cidx")
        if want_cidx is not None and slot_idx != want_cidx:
            return False
        if not isinstance(slot_obj, dict) or slot_obj.get("type") != req["part_type"]:
            return False
        exact = kind == "part_exact"
        if "field" in req:
            val = slot_obj.get(req["field"])
            if not isinstance(val, str):
                return False
            if exact:
                if val != req["value"]:
                    return False
            elif not val.startswith(req["value"]):
                return False
        if "annotations" in req:
            cand_anns = slot_obj.get("annotations")
            want_anns = req["annotations"]
            if not isinstance(cand_anns, list):
                return False
            if exact:
                if len(cand_anns) != len(want_anns):
                    return False
                if any(_canonical_json(ca) != wa for ca, wa in zip(cand_anns, want_anns)):
                    return False
            else:
                if len(cand_anns) < len(want_anns):
                    return False
                if any(_canonical_json(cand_anns[i]) != wa for i, wa in enumerate(want_anns)):
                    return False
        if "transcript" in req:
            ctr = slot_obj.get("transcript")
            if not isinstance(ctr, str):
                return False
            if exact:
                if ctr != req["transcript"]:
                    return False
            elif not ctr.startswith(req["transcript"]):
                return False
        if "data_bytes" in req:
            cd = slot_obj.get("data")
            if not isinstance(cd, str):
                return False
            try:
                dec = base64.b64decode(cd.encode("ascii"), validate=True)
            except Exception:
                return False
            if exact:
                if dec != req["data_bytes"]:
                    return False
            elif not dec.startswith(req["data_bytes"]):
                return False
        return True
    if kind in ("reasoning_exact", "reasoning_prefix"):
        if slot_kind != req["r_field"] or item.get("type") != "reasoning":
            return False
        want_ridx = req.get("ridx")
        if want_ridx is not None and slot_idx != want_ridx:
            return False
        if not isinstance(slot_obj, dict) or slot_obj.get("type") != req["r_type"]:
            return False
        val = slot_obj.get("text")
        if not isinstance(val, str):
            return False
        return val == req["value"] if kind == "reasoning_exact" else val.startswith(req["value"])
    if kind in ("tool_exact", "tool_prefix"):
        if slot_kind != "tool_item" or item.get("type") != req["item_type"]:
            return False
        want_name = req.get("name")
        if want_name is not None and item.get("name") != want_name:
            return False
        val = item.get(req["field"])
        if not isinstance(val, str):
            return False
        return val == req["value"] if kind == "tool_exact" else val.startswith(req["value"])
    return False


def _unkeyed_sub_payloads_satisfied(
    cand_items: list[tuple[int, str | None, dict]],
    done_reqs: list[dict],
    prefix_reqs: list[dict],
    open_deltas: dict[tuple[str, int | None], list[str]],
) -> list[tuple[int, str | None]] | None:
    if not done_reqs and not prefix_reqs and not open_deltas:
        return []
    if not cand_items:
        return None
    slots: list[tuple[int, str | None, dict, str, int, object]] = []
    ann_slots: list[tuple[int, str | None, int, int, str]] = []
    for pos, eff_id, item in cand_items:
        itype = item.get("type")
        if itype == "message":
            raw_c = item.get("content")
            if isinstance(raw_c, list):
                for c_idx, part in enumerate(raw_c):
                    slots.append((pos, eff_id, item, "content_part", c_idx, part))
                    if isinstance(part, dict) and part.get("type") == "output_text":
                        raw_a = part.get("annotations")
                        if isinstance(raw_a, list):
                            for a_idx, ann in enumerate(raw_a):
                                ann_slots.append((pos, eff_id, c_idx, a_idx, _canonical_json(ann)))
        elif itype == "reasoning":
            for r_field in ("summary", "content"):
                raw_r = item.get(r_field)
                if isinstance(raw_r, list):
                    for r_idx, rp in enumerate(raw_r):
                        slots.append((pos, eff_id, item, r_field, r_idx, rp))
        else:
            slots.append((pos, eff_id, item, "tool_item", 0, item))

    matched_items: dict[int, str | None] = {}
    non_ann_done = [r for r in done_reqs if r["kind"] != "annotation"]
    ann_done = [r for r in done_reqs if r["kind"] == "annotation"]

    if non_ann_done:
        adj_done = [
            [
                j
                for j, (_, _, item, skind, sidx, sobj) in enumerate(slots)
                if _unkeyed_sub_req_matches_slot(req, item, skind, sidx, sobj)
            ]
            for req in non_ann_done
        ]
        m_done = _bipartite_all_matched(adj_done, len(slots))
        if m_done is None:
            return None
        for j, u in enumerate(m_done):
            if u != -1:
                pos, eff_id = slots[j][0], slots[j][1]
                matched_items[pos] = eff_id

    if ann_done:
        adj_ann = [
            [
                j
                for j, (_, _, c_idx, a_idx, ann_json) in enumerate(ann_slots)
                if (req.get("cidx") is None or c_idx == req["cidx"])
                and (req.get("aidx") is None or a_idx == req["aidx"])
                and ann_json == req["value"]
            ]
            for req in ann_done
        ]
        m_ann = _bipartite_all_matched(adj_ann, len(ann_slots))
        if m_ann is None:
            return None
        for j, u in enumerate(m_ann):
            if u != -1:
                pos, eff_id = ann_slots[j][0], ann_slots[j][1]
                matched_items[pos] = eff_id

    all_prefix_reqs = list(prefix_reqs)
    for (fam, fidx), chunks in open_deltas.items():
        joined_d = "".join(chunks)
        if fam == "output_text":
            all_prefix_reqs.append(
                {"kind": "part_prefix", "part_type": "output_text", "field": "text", "cidx": fidx, "value": joined_d}
            )
        elif fam == "refusal":
            all_prefix_reqs.append(
                {"kind": "part_prefix", "part_type": "refusal", "field": "refusal", "cidx": fidx, "value": joined_d}
            )
        elif fam == "reasoning_summary":
            all_prefix_reqs.append(
                {"kind": "reasoning_prefix", "r_field": "summary", "r_type": "summary_text", "ridx": fidx, "value": joined_d}
            )
        elif fam == "reasoning_content":
            all_prefix_reqs.append(
                {"kind": "reasoning_prefix", "r_field": "content", "r_type": "reasoning_text", "ridx": fidx, "value": joined_d}
            )
        elif fam.startswith("tool:"):
            _, ttype, tfield = fam.split(":", 2)
            all_prefix_reqs.append(
                {"kind": "tool_prefix", "item_type": ttype, "field": tfield, "value": joined_d}
            )

    for preq in all_prefix_reqs:
        hit = None
        for pos, eff_id, item, skind, sidx, sobj in slots:
            if _unkeyed_sub_req_matches_slot(preq, item, skind, sidx, sobj):
                hit = (pos, eff_id)
                break
        if hit is None:
            return None
        matched_items[hit[0]] = hit[1]

    return list(matched_items.items())


MAX_SSE_RESPONSE_BYTES = 4 * 1024 * 1024
MAX_SSE_EVENT_BYTES = 256 * 1024
SSE_READ_CHUNK_BYTES = 8192
MAX_HTTP_ERROR_BYTES = 65536
MAX_HTTP_HEADERS = 100
MAX_HTTP_HEADER_BYTES = 65536
_CHUNK_SIZE_HEX_RE = re.compile(rb"[0-9A-Fa-f]{1,16}")
_CONTENT_LENGTH_RE = re.compile(r"[0-9]{1,20}")
_HEADER_NAME_RE = re.compile(r"[!#$%&'*+\-.^_`|~0-9A-Za-z]+")
_HTTP_STATUS_LINE_RE = re.compile(rb"HTTP/1\.([01]) ([1-5][0-9]{2}) ([\t\x20-\x7e\x80-\xff]*)")
_TRAILER_FIELD_RE = re.compile(rb"[!#$%&'*+\-.^_`|~0-9A-Za-z]+:[\t\x20-\x7e\x80-\xff]*")
_FORBIDDEN_CHUNK_TRAILERS = frozenset({
    b"transfer-encoding", b"content-length", b"content-type", b"content-encoding", b"content-range",
    b"trailer", b"host", b"authorization", b"www-authenticate", b"proxy-authenticate", b"proxy-authorization",
    b"age", b"cache-control", b"expires", b"date", b"location", b"retry-after", b"vary", b"warning",
    b"max-forwards", b"te", b"connection", b"keep-alive", b"upgrade", b"expect", b"range",
    b"if-match", b"if-none-match", b"if-modified-since", b"if-unmodified-since", b"if-range",
})
_HTTP_CALL_STATE = threading.local()
_TCHAR_BYTES = frozenset(b"!#$%&'*+-.^_`|~0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz")


class _SSEReadLimitError(Exception):
    pass


class _HTTPStatusFramingError(http.client.HTTPException):
    """已解析最终非 200 状态码后在响应头读取或定界/编码校验处检出的协议错误，保留 status_code 以便报告。"""

    def __init__(
        self,
        status_code: int,
        message: str,
        *,
        exc_name: str = "HTTPException",
        errno: int | None = None,
    ):
        super().__init__(message)
        self.code = status_code
        self.exc_name = exc_name
        self.errno = errno


def _is_valid_chunk_ext(raw: bytes) -> bool:
    """按 RFC 9112 §7.1.1 线性校验首分号后的 chunk-ext 语法，无回溯风险。"""
    n = len(raw)
    i = 0
    while True:
        while i < n and raw[i] in (32, 9):
            i += 1
        name_start = i
        while i < n and raw[i] in _TCHAR_BYTES:
            i += 1
        if i == name_start:
            return False
        ws_start = i
        while i < n and raw[i] in (32, 9):
            i += 1
        if i == n:
            return i == ws_start
        if raw[i] == 61:  # '='
            i += 1
            while i < n and raw[i] in (32, 9):
                i += 1
            if i >= n:
                return False
            if raw[i] == 34:  # '"' quoted-string
                i += 1
                closed = False
                while i < n:
                    b = raw[i]
                    if b == 34:
                        i += 1
                        closed = True
                        break
                    if b == 92:  # '\\' quoted-pair
                        i += 1
                        if i >= n:
                            return False
                        qb = raw[i]
                        if not (qb in (9, 32) or 0x21 <= qb <= 0x7E or qb >= 0x80):
                            return False
                        i += 1
                    elif b in (9, 32, 0x21) or (0x23 <= b <= 0x5B) or (0x5D <= b <= 0x7E) or b >= 0x80:
                        i += 1
                    else:
                        return False
                if not closed:
                    return False
            else:
                val_start = i
                while i < n and raw[i] in _TCHAR_BYTES:
                    i += 1
                if i == val_start:
                    return False
            val_ws_start = i
            while i < n and raw[i] in (32, 9):
                i += 1
            if i == n:
                return i == val_ws_start
        if raw[i] == 59:  # ';'
            i += 1
            continue
        return False


def _read_exact_fp(fp, n: int) -> bytes:
    buf = bytearray()
    while len(buf) < n:
        part = fp.read(n - len(buf))
        if not part:
            raise http.client.IncompleteRead(bytes(buf))
        buf.extend(part)
    return bytes(buf)


class _StrictHTTPResponse:
    """绕过 CPython email.parser / HTTPResponse 的原始字节 HTTP/1.1 响应读取器：
    按 RFC 9112 逐行校验状态行、响应头、Content-Length / Transfer-Encoding、chunked 分帧与 trailer。"""

    def __init__(
        self,
        sock: socket.socket,
        fp,
        *,
        status: int,
        reason: str,
        headers: list[tuple[str, str]],
        chunked: bool,
        content_length: int | None,
    ):
        self._sock = sock
        self._fp = fp
        self.status = status
        self.reason = reason
        self.headers = headers
        self.chunked = chunked
        self.length = content_length
        self._closed = False
        self._body_started = False
        self.eof_reached = False

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.close()
        return False

    def isclosed(self) -> bool:
        return self._closed

    def close(self) -> None:
        if self._closed:
            return
        self._closed = True
        try:
            self._fp.close()
        except Exception:
            pass
        try:
            self._sock.close()
        except Exception:
            pass

    def _verify_clean_eof(self, deadline: Deadline | None) -> None:
        """单响应 Connection: close 连接在消息定界结束后必须干净 EOF，禁止尾随走私字节或拒绝关闭。"""
        try:
            if deadline is not None:
                rem = deadline.work_left()
                if rem <= 0:
                    raise TimeoutError("HTTP 响应收尾超时，未观测到连接关闭")
                self._sock.settimeout(rem)
            extra = self._fp.read(1)
            if extra:
                raise http.client.HTTPException("unexpected trailing bytes after HTTP message")
        finally:
            self.close()

    def _tighten_timeout(self, deadline: Deadline | None) -> bool:
        if deadline is None:
            return True
        rem = deadline.work_left()
        if rem <= 0:
            return False
        self._sock.settimeout(rem)
        return True

    def iter_body(
        self,
        deadline: Deadline | None,
        *,
        max_total_bytes: int,
        chunk_bytes: int = SSE_READ_CHUNK_BYTES,
    ):
        if self._body_started:
            raise http.client.HTTPException("response body already consumed")
        self._body_started = True
        total_bytes = 0
        fp = self._fp
        if self.chunked:
            framing_bytes = 0
            max_framing_bytes = max(4096, max_total_bytes)
            while True:
                if not self._tighten_timeout(deadline):
                    return
                size_line = fp.readline(http.client._MAXLINE + 1)
                if len(size_line) > http.client._MAXLINE:
                    raise http.client.LineTooLong("chunk size")
                if not size_line or not size_line.endswith(b"\r\n"):
                    raise http.client.IncompleteRead(b"")
                framing_bytes += len(size_line)
                if framing_bytes > max_framing_bytes:
                    self.close()
                    raise _SSEReadLimitError("chunked 分帧开销超过字节上限")
                size_head, sep, ext_raw = size_line[:-2].partition(b";")
                size_token = size_head.rstrip(b" \t") if sep else size_head
                if not _CHUNK_SIZE_HEX_RE.fullmatch(size_token):
                    raise http.client.HTTPException("invalid chunk size")
                if sep and not _is_valid_chunk_ext(ext_raw):
                    raise http.client.HTTPException("invalid chunk extension")
                chunk_size = int(size_token, 16)
                if chunk_size > 0 and self.status == 205:
                    raise http.client.HTTPException("205 response must not contain body content")
                if chunk_size == 0:
                    total_trailer_bytes = 0
                    while True:
                        if not self._tighten_timeout(deadline):
                            return
                        tline = fp.readline(http.client._MAXLINE + 1)
                        if len(tline) > http.client._MAXLINE:
                            raise http.client.LineTooLong("trailer line")
                        if not tline:
                            raise http.client.IncompleteRead(b"")
                        total_trailer_bytes += len(tline)
                        framing_bytes += len(tline)
                        if total_trailer_bytes > 65536:
                            raise http.client.LineTooLong("trailer section")
                        if framing_bytes > max_framing_bytes:
                            self.close()
                            raise _SSEReadLimitError("chunked 分帧开销超过字节上限")
                        if tline == b"\r\n":
                            break
                        if not tline.endswith(b"\r\n"):
                            raise http.client.IncompleteRead(b"")
                        if not _TRAILER_FIELD_RE.fullmatch(tline[:-2]):
                            raise http.client.HTTPException("invalid chunk trailer")
                        trailer_name = tline[:-2].split(b":", 1)[0].lower()
                        if trailer_name in _FORBIDDEN_CHUNK_TRAILERS:
                            raise http.client.HTTPException("forbidden chunk trailer")
                    self._verify_clean_eof(deadline)
                    self.eof_reached = True
                    return
                chunk_rem = chunk_size
                while chunk_rem > 0:
                    if not self._tighten_timeout(deadline):
                        return
                    remaining = max_total_bytes - total_bytes
                    read_size = min(chunk_bytes, chunk_rem, remaining + 1)
                    data = fp.read(read_size)
                    if not data:
                        raise http.client.IncompleteRead(b"")
                    chunk_rem -= len(data)
                    total_bytes += len(data)
                    if total_bytes > max_total_bytes:
                        raise _SSEReadLimitError("SSE 响应超过大小上限")
                    yield data
                framing_bytes += 2
                if framing_bytes > max_framing_bytes:
                    self.close()
                    raise _SSEReadLimitError("chunked 分帧开销超过字节上限")
                if not self._tighten_timeout(deadline):
                    return
                if _read_exact_fp(fp, 2) != b"\r\n":
                    raise http.client.HTTPException("invalid chunk terminator")
            return

        if self.length is not None:
            while self.length > 0:
                if not self._tighten_timeout(deadline):
                    return
                remaining = max_total_bytes - total_bytes
                read_size = min(chunk_bytes, self.length, remaining + 1)
                data = fp.read(read_size)
                if not data:
                    raise http.client.IncompleteRead(b"")
                self.length -= len(data)
                total_bytes += len(data)
                if total_bytes > max_total_bytes:
                    raise _SSEReadLimitError("SSE 响应超过大小上限")
                yield data
            self._verify_clean_eof(deadline)
            self.eof_reached = True
            return

        while True:
            if not self._tighten_timeout(deadline):
                return
            remaining = max_total_bytes - total_bytes
            read_size = min(chunk_bytes, remaining + 1)
            data = fp.read(read_size)
            if not data:
                break
            total_bytes += len(data)
            if total_bytes > max_total_bytes:
                raise _SSEReadLimitError("SSE 响应超过大小上限")
            yield data
        self.eof_reached = True
        self.close()

    def read(self, amt: int = MAX_HTTP_ERROR_BYTES) -> bytes:
        cap = MAX_HTTP_ERROR_BYTES if amt is None or amt < 0 else amt
        buf = bytearray()
        try:
            for chunk in self.iter_body(None, max_total_bytes=cap, chunk_bytes=min(SSE_READ_CHUNK_BYTES, max(1, cap))):
                buf.extend(chunk)
                if len(buf) >= cap:
                    break
        except _SSEReadLimitError:
            pass
        return bytes(buf[:cap])


def _open_http(request: urllib.request.Request, timeout: float) -> _StrictHTTPResponse:
    """直连目标代理发送 HTTP/1.1 请求（禁用环境代理与所有 3xx 重定向），
    并在原始字节边界严格校验响应状态行、响应头字段与定界头。"""
    parsed = urllib.parse.urlsplit(request.full_url)
    scheme = parsed.scheme.lower()
    if scheme not in ("http", "https") or not parsed.hostname or parsed.username is not None or parsed.password is not None:
        raise urllib.error.URLError("unsupported URL")
    host = parsed.hostname
    default_port = 443 if scheme == "https" else 80
    try:
        parsed_port = parsed.port
    except ValueError as err:
        raise urllib.error.URLError("invalid port") from err
    port = default_port if parsed_port is None else parsed_port
    if not (1 <= port <= 65535):
        raise urllib.error.URLError("invalid port")
    method = request.get_method()
    if not _HEADER_NAME_RE.fullmatch(method):
        raise urllib.error.URLError("invalid HTTP method")
    target = (parsed.path or "/") + (f"?{parsed.query}" if parsed.query else "")
    if any(ch in target for ch in ("\r", "\n", " ", "\t", "\x00")):
        raise urllib.error.URLError("invalid HTTP request target")
    body = request.data if isinstance(request.data, (bytes, bytearray)) else b""
    host_hdr = f"[{host}]" if ":" in host else host
    if port != default_port:
        host_hdr = f"{host_hdr}:{port}"
    req_lines = [
        f"{method} {target} HTTP/1.1",
        f"Host: {host_hdr}",
        "Connection: close",
        "Accept-Encoding: identity",
        f"Content-Length: {len(body)}",
    ]
    for name, val in request.header_items():
        if name.lower() in ("host", "connection", "content-length", "accept-encoding"):
            continue
        if not _HEADER_NAME_RE.fullmatch(name) or any(ch in val for ch in ("\r", "\n", "\x00")):
            raise urllib.error.URLError("invalid HTTP request header")
        req_lines.append(f"{name}: {val}")
    wire_head = ("\r\n".join(req_lines) + "\r\n\r\n").encode("latin-1")

    raw_sock = socket.create_connection((host, port), timeout=timeout)
    sock: socket.socket = raw_sock
    fp = None
    try:
        if scheme == "https":
            ctx = ssl.create_default_context()
            # 清除 OpenSSL 3.x 默认可能开启的 OP_IGNORE_UNEXPECTED_EOF，并禁用 suppress_ragged_eofs：
            # 对端若未发送 TLS close_notify 即断流，TLS 层必须抛出 SSLEOFError 而非当成正常 EOF。
            op_ignore_eof = getattr(ssl, "OP_IGNORE_UNEXPECTED_EOF", 0)
            if op_ignore_eof:
                ctx.options &= ~op_ignore_eof
            sock = ctx.wrap_socket(raw_sock, server_hostname=host, suppress_ragged_eofs=False)
        active_deadline = getattr(_HTTP_CALL_STATE, "deadline", None)
        on_final_status = getattr(_HTTP_CALL_STATE, "on_final_status", None)

        def _set_sock_budget() -> bool:
            if active_deadline is None:
                return True
            rem = active_deadline.work_left()
            if rem <= 0:
                return False
            sock.settimeout(rem)
            return True

        sock.settimeout(timeout)
        sock.sendall(wire_head)
        if body:
            sock.sendall(body)
        fp = sock.makefile("rb")
        total_hdr_bytes = 0
        total_hdr_count = 0
        info_responses = 0
        while True:
            if not _set_sock_budget():
                raise TimeoutError("HTTP response status timeout")
            status_line = fp.readline(http.client._MAXLINE + 1)
            if len(status_line) > http.client._MAXLINE:
                raise http.client.LineTooLong("status line")
            if not status_line or not status_line.endswith(b"\r\n"):
                raise http.client.BadStatusLine("malformed status line")
            total_hdr_bytes += len(status_line)
            m = _HTTP_STATUS_LINE_RE.fullmatch(status_line[:-2])
            if not m:
                if total_hdr_bytes > MAX_HTTP_HEADER_BYTES:
                    raise http.client.LineTooLong("header section")
                raise http.client.BadStatusLine("invalid status line")
            http_minor = m.group(1)
            status_code = int(m.group(2))
            reason = m.group(3).decode("latin-1")
            if status_code == 101:
                raise http.client.HTTPException("unsupported 101 Switching Protocols")

            is_final_non200 = 201 <= status_code <= 599
            if is_final_non200 and on_final_status is not None:
                on_final_status(status_code)
            if total_hdr_bytes > MAX_HTTP_HEADER_BYTES:
                if is_final_non200:
                    raise _HTTPStatusFramingError(status_code, "header section", exc_name="LineTooLong")
                raise http.client.LineTooLong("header section")

            def _framing_err(
                msg: str,
                *,
                exc_name: str = "HTTPException",
                errno: int | None = None,
                _code: int = status_code,
                _non200: bool = is_final_non200,
            ) -> http.client.HTTPException:
                if _non200:
                    return _HTTPStatusFramingError(_code, msg, exc_name=exc_name, errno=errno)
                return http.client.HTTPException(msg)

            raw_headers: list[tuple[str, str]] = []
            te_headers: list[str] = []
            cl_headers: list[str] = []
            ce_headers: list[str] = []
            trailer_headers: list[str] = []
            while True:
                if not _set_sock_budget():
                    if is_final_non200:
                        raise _HTTPStatusFramingError(
                            status_code,
                            "deadline exceeded reading HTTP response headers",
                            exc_name="TimeoutError",
                        )
                    raise TimeoutError("HTTP response header timeout")
                try:
                    hline = fp.readline(http.client._MAXLINE + 1)
                except (OSError, TimeoutError) as exc:
                    if is_final_non200:
                        raise _HTTPStatusFramingError(
                            status_code,
                            "error reading HTTP response headers",
                            exc_name=type(exc).__name__,
                            errno=getattr(exc, "errno", None),
                        ) from exc
                    raise
                if len(hline) > http.client._MAXLINE:
                    if is_final_non200:
                        raise _HTTPStatusFramingError(status_code, "header line", exc_name="LineTooLong")
                    raise http.client.LineTooLong("header line")
                if not hline:
                    if is_final_non200:
                        raise _HTTPStatusFramingError(status_code, "truncated HTTP response headers", exc_name="IncompleteRead")
                    raise http.client.IncompleteRead(b"")
                total_hdr_bytes += len(hline)
                if total_hdr_bytes > MAX_HTTP_HEADER_BYTES:
                    if is_final_non200:
                        raise _HTTPStatusFramingError(status_code, "header section", exc_name="LineTooLong")
                    raise http.client.LineTooLong("header section")
                if hline == b"\r\n":
                    break
                if not hline.endswith(b"\r\n"):
                    raise _framing_err("malformed HTTP response header line ending")
                line = hline[:-2]
                if not _TRAILER_FIELD_RE.fullmatch(line):
                    raise _framing_err("malformed HTTP response header")
                total_hdr_count += 1
                if total_hdr_count > MAX_HTTP_HEADERS:
                    raise _framing_err("too many HTTP response headers")
                raw_name, raw_val = line.split(b":", 1)
                hname = raw_name.decode("ascii")
                hval = raw_val.decode("latin-1").strip(" \t")
                raw_headers.append((hname, hval))
                lower_name = hname.lower()
                if lower_name == "transfer-encoding":
                    te_headers.append(hval)
                elif lower_name == "content-length":
                    cl_headers.append(hval)
                elif lower_name == "content-encoding":
                    ce_headers.append(hval)
                elif lower_name == "trailer":
                    trailer_headers.append(hval)

            if 100 <= status_code < 200:
                if http_minor == b"0":
                    raise http.client.HTTPException("HTTP/1.0 forbids 1xx response")
                if te_headers or cl_headers or trailer_headers:
                    raise http.client.HTTPException("forbidden framing header in 1xx response")
                info_responses += 1
                if info_responses > 4:
                    raise http.client.HTTPException("too many 1xx responses")
                continue
            break

        if http_minor == b"0" and te_headers:
            raise _framing_err("HTTP/1.0 forbids Transfer-Encoding")

        if trailer_headers:
            for hdr in trailer_headers:
                for part in hdr.split(","):
                    tok = part.strip(" \t").lower()
                    if not tok:
                        continue
                    tok_b = tok.encode("latin-1")
                    if not re.fullmatch(rb"[!#$%&'*+\-.^_`|~0-9a-z]+", tok_b) or tok_b in _FORBIDDEN_CHUNK_TRAILERS:
                        raise _framing_err("forbidden Trailer declaration")

        if ce_headers:
            ce_codings = [tok.strip(" \t").lower() for hdr in ce_headers for tok in hdr.split(",")]
            if not ce_codings or any(c != "identity" for c in ce_codings):
                raise _framing_err("unsupported Content-Encoding")
        if te_headers and cl_headers:
            raise _framing_err("conflicting Transfer-Encoding and Content-Length")
        chunked = False
        content_length: int | None = None
        if te_headers:
            codings = [tok.strip(" \t").lower() for hdr in te_headers for tok in hdr.split(",")]
            if codings != ["chunked"]:
                raise _framing_err("unsupported Transfer-Encoding")
            chunked = True
        elif cl_headers:
            parsed_lengths: set[int] = set()
            for hdr in cl_headers:
                for part in hdr.split(","):
                    tok = part.strip(" \t")
                    if not _CONTENT_LENGTH_RE.fullmatch(tok):
                        raise _framing_err("invalid Content-Length")
                    parsed_lengths.add(int(tok))
            if len(parsed_lengths) != 1:
                raise _framing_err("conflicting Content-Length")
            content_length = next(iter(parsed_lengths))
        if status_code == 204:
            if te_headers or cl_headers:
                raise _framing_err("forbidden framing header in 204 response")
            chunked = False
            content_length = 0
        elif status_code == 205:
            # RFC 9110 §15.3.6 / RFC 9112 §6.1：205 禁止正文内容，允许 Content-Length: 0 或仅含终止零块的 chunked 消息。
            if content_length is not None and content_length != 0:
                raise _framing_err("forbidden framing header in 205 response")
            if not chunked:
                content_length = 0
        elif status_code == 304:
            # RFC 9112 §6.1 / §6.3：304 可携带 Transfer-Encoding 或 Content-Length 描述对应 200 的编码/长度
            # （TE+CL 冲突与非法语法已在上文拒绝），但响应本身恒为零正文，后续仍须校验连接干净 EOF。
            chunked = False
            content_length = 0
        elif scheme == "http" and not chunked and content_length is None:
            raise _framing_err("plaintext HTTP response requires Content-Length or chunked framing")
    except Exception:
        if fp is not None:
            try:
                fp.close()
            except Exception:
                pass
        try:
            sock.close()
        except Exception:
            pass
        raise

    resp = _StrictHTTPResponse(
        sock,
        fp,
        status=status_code,
        reason=reason,
        headers=raw_headers,
        chunked=chunked,
        content_length=content_length,
    )
    if status_code != 200:
        hdr_msg = http.client.HTTPMessage()
        for hname, hval in raw_headers:
            hdr_msg.add_header(hname, hval)
        raise urllib.error.HTTPError(request.full_url, status_code, reason, hdr_msg, resp)
    return resp


def _iter_strict_http_body(
    response,
    deadline: Deadline | None,
    *,
    max_total_bytes: int,
    chunk_bytes: int = SSE_READ_CHUNK_BYTES,
):
    """严格有界读取 HTTP 响应体：真实连接经 _StrictHTTPResponse 原生 RFC 9112 分帧读取，测试桩走有界 read()。"""
    if isinstance(response, _StrictHTTPResponse):
        yield from response.iter_body(deadline, max_total_bytes=max_total_bytes, chunk_bytes=chunk_bytes)
        return
    total_bytes = 0
    while True:
        if deadline is not None and deadline.work_left() <= 0:
            return
        remaining = max_total_bytes - total_bytes
        read_size = min(chunk_bytes, remaining + 1)
        chunk = response.read(read_size)
        if not chunk:
            if (getattr(response, "length", None) or 0) > 0 or (
                getattr(response, "chunked", False) and getattr(response, "chunk_left", None) is not None
            ):
                raise http.client.IncompleteRead(b"")
            break
        total_bytes += len(chunk)
        if total_bytes > max_total_bytes:
            raise _SSEReadLimitError("SSE 响应超过大小上限")
        yield chunk


def _read_bounded_error_body(
    error: urllib.error.HTTPError,
    deadline: Deadline | None = None,
    *,
    max_bytes: int = MAX_HTTP_ERROR_BYTES,
) -> tuple[bytes | None, dict | None]:
    """严格有界读取并校验完整 HTTPError 正文；超限、截断或分帧异常不返回前缀，由调用方单独报告。"""
    if deadline is not None and deadline.work_left() <= 0:
        return None, {
            "class": "http_error_body_protocol_error",
            "length": 0,
            "exception": "TimeoutError",
            "errno": None,
        }
    raw_resp = getattr(error, "fp", None)
    if isinstance(raw_resp, _StrictHTTPResponse):
        buf = bytearray()
        try:
            for chunk in raw_resp.iter_body(
                deadline,
                max_total_bytes=max_bytes,
                chunk_bytes=min(SSE_READ_CHUNK_BYTES, max_bytes),
            ):
                buf.extend(chunk)
        except _SSEReadLimitError as exc:
            return None, {
                "class": "http_error_body_too_large",
                "length": 0,
                "exception": type(exc).__name__,
                "errno": None,
            }
        except (http.client.HTTPException, OSError, TimeoutError) as exc:
            return None, {
                "class": "http_error_body_protocol_error",
                "length": 0,
                "exception": type(exc).__name__,
                "errno": getattr(exc, "errno", None),
            }
        if not raw_resp.eof_reached:
            return None, {
                "class": "http_error_body_protocol_error",
                "length": 0,
                "exception": "TimeoutError",
                "errno": None,
            }
        return bytes(buf), None
    try:
        data = error.read(max_bytes)
        if not isinstance(data, (bytes, bytearray)):
            return None, {
                "class": "http_error_body_protocol_error",
                "length": 0,
                "exception": "TypeError",
                "errno": None,
            }
        if len(data) > max_bytes or (len(data) == max_bytes and error.read(1)):
            return None, {
                "class": "http_error_body_too_large",
                "length": 0,
                "exception": "_SSEReadLimitError",
                "errno": None,
            }
        if (getattr(error, "length", None) or 0) > 0 or (
            getattr(error, "chunked", False) and getattr(error, "chunk_left", None) is not None
        ):
            return None, {
                "class": "http_error_body_protocol_error",
                "length": 0,
                "exception": "IncompleteRead",
                "errno": None,
            }
        return bytes(data), None
    except _SSEReadLimitError as exc:
        return None, {
            "class": "http_error_body_too_large",
            "length": 0,
            "exception": type(exc).__name__,
            "errno": None,
        }
    except Exception as exc:
        return None, {
            "class": "http_error_body_protocol_error",
            "length": 0,
            "exception": type(exc).__name__,
            "errno": getattr(exc, "errno", None),
        }


def _iter_bounded_sse_lines(
    response,
    deadline: Deadline,
    *,
    max_total_bytes: int | None = None,
    max_line_bytes: int | None = None,
    chunk_bytes: int = SSE_READ_CHUNK_BYTES,
):
    """增量按块读取 SSE 流并执行总字节数与单行上限，未超限时必须读至 EOF 以保留截断传输检测。"""
    if max_total_bytes is None:
        max_total_bytes = MAX_SSE_RESPONSE_BYTES
    if max_line_bytes is None:
        max_line_bytes = MAX_SSE_EVENT_BYTES
    bom_checked = False
    bom_buf = bytearray()
    pending_cr = False
    line_buf = bytearray()

    for chunk in _iter_strict_http_body(response, deadline, max_total_bytes=max_total_bytes, chunk_bytes=chunk_bytes):
        if not bom_checked:
            need = 3 - len(bom_buf)
            bom_buf.extend(chunk[:need])
            rest = chunk[need:]
            if len(bom_buf) < 3 and b"\xef\xbb\xbf".startswith(bom_buf):
                continue
            bom_checked = True
            if bom_buf == b"\xef\xbb\xbf":
                chunk = rest
            else:
                chunk = bytes(bom_buf) + rest
            bom_buf.clear()
            if not chunk:
                continue

        idx = 0
        if pending_cr:
            pending_cr = False
            if chunk[0] == 10:
                idx = 1

        n = len(chunk)
        start = idx
        while idx < n:
            b = chunk[idx]
            if b == 13 or b == 10:
                if idx > start:
                    if len(line_buf) + (idx - start) > max_line_bytes:
                        raise _SSEReadLimitError("SSE 单行超过大小上限")
                    line_buf.extend(chunk[start:idx])
                yield bytes(line_buf)
                line_buf.clear()
                if b == 13:
                    if idx + 1 < n and chunk[idx + 1] == 10:
                        idx += 2
                    else:
                        if idx + 1 == n:
                            pending_cr = True
                        idx += 1
                else:
                    idx += 1
                start = idx
            else:
                idx += 1

        if start < n:
            if len(line_buf) + (n - start) > max_line_bytes:
                raise _SSEReadLimitError("SSE 单行超过大小上限")
            line_buf.extend(chunk[start:n])

    if not bom_checked and bom_buf:
        if len(line_buf) + len(bom_buf) > max_line_bytes:
            raise _SSEReadLimitError("SSE 单行超过大小上限")
        line_buf.extend(bom_buf)
    if line_buf:
        yield bytes(line_buf)


def _is_valid_media_type_params(raw_params: str) -> bool:
    """按 RFC 9110 §8.3.1 / §5.6.6 校验媒体类型参数列表（; key=val | ; key="quoted"）。"""
    raw = raw_params.encode("latin-1", "strict")
    i, n = 0, len(raw)
    while i < n:
        while i < n and raw[i] in (32, 9):
            i += 1
        if i == n:
            return True
        if raw[i] == 59:  # 空参数 `; ;`（RFC 9110 允许忽略）
            i += 1
            continue
        name_start = i
        while i < n and raw[i] in _TCHAR_BYTES:
            i += 1
        if i == name_start or i >= n or raw[i] != 61:  # '='
            return False
        i += 1
        if i >= n:
            return False
        if raw[i] == 34:  # '"'
            i += 1
            closed = False
            while i < n:
                b = raw[i]
                if b == 34:
                    i += 1
                    closed = True
                    break
                if b == 92:  # '\\'
                    i += 1
                    if i >= n:
                        return False
                    qb = raw[i]
                    if not (qb in (9, 32) or 0x21 <= qb <= 0x7E or qb >= 0x80):
                        return False
                    i += 1
                elif b in (9, 32, 0x21) or (0x23 <= b <= 0x5B) or (0x5D <= b <= 0x7E) or b >= 0x80:
                    i += 1
                else:
                    return False
            if not closed:
                return False
        else:
            val_start = i
            while i < n and raw[i] in _TCHAR_BYTES:
                i += 1
            if i == val_start:
                return False
        while i < n and raw[i] in (32, 9):
            i += 1
        if i == n:
            return True
        if raw[i] == 59:
            i += 1
            continue
        return False
    return True


def _is_event_stream_content_type(headers) -> bool:
    """严格核对 HTTP 200 响应携带唯一且合法的 text/event-stream Content-Type（允许 RFC 9110 合法参数）。"""
    if headers is None:
        return False
    if isinstance(headers, list):
        ct_vals = [v for k, v in headers if isinstance(k, str) and k.lower() == "content-type" and isinstance(v, str)]
    elif hasattr(headers, "get_all"):
        ct_vals = [v for v in (headers.get_all("Content-Type") or []) if isinstance(v, str)]
    elif isinstance(headers, dict):
        ct_vals = [v for k, v in headers.items() if isinstance(k, str) and k.lower() == "content-type" and isinstance(v, str)]
    else:
        return False
    if len(ct_vals) != 1:
        return False
    val = ct_vals[0].strip(" \t")
    media_part, sep, params_raw = val.partition(";")
    if media_part.rstrip(" \t").lower() != "text/event-stream":
        return False
    if sep:
        try:
            return _is_valid_media_type_params(params_raw)
        except UnicodeEncodeError:
            return False
    return True


def _round_trip_http(
    url: str,
    key: str,
    model: str,
    session: str,
    deadline: Deadline,
    *,
    on_final_status=None,
) -> dict:
    """一次最小往返，只探连通：responses + tools + tool_choice=auto + json_schema 输出格式。
    不代表 kimi 的生产请求形状（正式独审对 kimi 不带 --output-schema），也不验证回合内真实工具调用。"""
    body = {"model": model, "stream": True, "store": False, "reasoning": {"effort": "low"},
            "instructions": "Preflight connectivity check. Do not call tools.",
            "input": [{"role": "user", "content": [{"type": "input_text", "text": 'Return {"ok": true}.'}]}],
            "tools": [{"type": "function", "name": "noop", "description": "Never call this.", "strict": False,
                       "parameters": {"type": "object", "properties": {}, "additionalProperties": False}}],
            "tool_choice": "auto", "parallel_tool_calls": True,
            "text": {"format": {"type": "json_schema", "name": "preflight", "strict": True,
                                "schema": {"type": "object", "properties": {"ok": {"type": "boolean"}},
                                           "required": ["ok"], "additionalProperties": False}}}}
    request = urllib.request.Request(url.rstrip("/") + "/v1/responses", data=json.dumps(body).encode(), method="POST",
                                     headers={"Authorization": f"Bearer {key}", "Content-Type": "application/json",
                                              "Accept": "text/event-stream", "Session-Id": session,
                                              "X-Client-Request-Id": session})
    timeout = deadline.work_left()  # 只受总工作时限约束，不另设更短的固定上限
    if timeout <= 0:
        return {"http_status": None, "terminal": None, "ok": False, "error": {"not_sent": "总时限已到"}}
    prev_deadline = getattr(_HTTP_CALL_STATE, "deadline", None)
    prev_cb = getattr(_HTTP_CALL_STATE, "on_final_status", None)
    _HTTP_CALL_STATE.deadline = deadline
    _HTTP_CALL_STATE.on_final_status = on_final_status
    try:
        with _open_http(request, timeout=timeout) as response:
            is_sse_content_type = _is_event_stream_content_type(getattr(response, "headers", None))
            if not is_sse_content_type:
                return {"http_status": response.status, "terminal": None, "status": None, "ok": False,
                        "error": _error_info("响应 Content-Type 非 text/event-stream")}
            terminal, detail, status = None, "流在终态事件前结束", None
            has_response_dict = False
            seen_response_id: str | None = None
            lifecycle_phase = 0
            last_sequence_number: int | None = None
            saw_failed_output_item = False
            saw_unkeyed_pending_item = False
            unkeyed_event_seq = 0
            unkeyed_pending_items: list[dict] = []
            unkeyed_done_sub_reqs: list[dict] = []
            unkeyed_sub_prefix_reqs: list[dict] = []
            unkeyed_delta_open: dict[tuple[str, int | None], list[str]] = {}
            unkeyed_sub_bound_ids: set[str] = set()
            unkeyed_sub_bound_indices: set[int] = set()
            unkeyed_audio_open: set[tuple[int, str]] = set()
            unkeyed_audio_done: set[tuple[int, str]] = set()
            unkeyed_audio_data_hash: dict[int, _AudioHashState] = {}
            unkeyed_audio_data_done: dict[int, str] = {}
            unkeyed_audio_tr_hash: dict[int, _AudioHashState] = {}
            unkeyed_audio_tr_done: dict[int, str] = {}
            seen_done_audio_parts: dict[int, set[tuple[bool, str, bool, str]]] = {}
            seen_done_audio_total = 0
            unkeyed_finalized_items: list[tuple[str, str | None]] = []
            unkeyed_finalized_seqs: list[int] = []
            unkeyed_done_call_ids: set[str] = set()
            unkeyed_pending_call_ids: set[str] = set()
            pending_item_ids: set[str] = set()
            pending_item_indices: set[int] = set()
            declared_pending_item_ids: set[str] = set()
            declared_pending_item_indices: set[int] = set()
            done_item_ids: set[str] = set()
            done_item_indices: set[int] = set()
            finalized_item_ids: set[str] = set()
            finalized_item_indices: set[int] = set()
            finalized_fp_by_id: dict[str, tuple[str, str | None]] = {}
            finalized_fp_by_idx: dict[int, tuple[str, str | None]] = {}
            text_deltas_by_key: dict[str, dict[int, list[str]]] = {}
            text_seed_by_key: dict[str, dict[int, tuple[bool, str]]] = {}
            text_prefix_by_key: dict[str, dict[int, str]] = {}
            text_done_by_key: dict[str, dict[int, str]] = {}
            refusal_deltas_by_key: dict[str, dict[int, list[str]]] = {}
            refusal_seed_by_key: dict[str, dict[int, tuple[bool, str]]] = {}
            refusal_prefix_by_key: dict[str, dict[int, str]] = {}
            refusal_done_by_key: dict[str, dict[int, str]] = {}
            part_type_by_key: dict[str, dict[int, str]] = {}
            audio_open_by_key: dict[str, dict[tuple[int, str], bool]] = {}
            audio_done_by_key: dict[str, dict[tuple[int, str], bool]] = {}
            audio_data_hash_by_key: dict[str, dict[int, _AudioHashState]] = {}
            audio_data_done_by_key: dict[str, dict[int, str]] = {}
            audio_tr_hash_by_key: dict[str, dict[int, _AudioHashState]] = {}
            audio_tr_done_by_key: dict[str, dict[int, str]] = {}
            audio_data_prefix_by_key: dict[str, dict[int, bytes]] = {}
            audio_data_seed_by_key: dict[str, dict[int, tuple[bool, bytes]]] = {}
            audio_tr_prefix_by_key: dict[str, dict[int, str]] = {}
            audio_tr_seed_by_key: dict[str, dict[int, tuple[bool, str]]] = {}
            audio_payload_maps = (
                audio_data_hash_by_key,
                audio_data_done_by_key,
                audio_tr_hash_by_key,
                audio_tr_done_by_key,
                audio_data_prefix_by_key,
                audio_data_seed_by_key,
                audio_tr_prefix_by_key,
                audio_tr_seed_by_key,
            )
            annotations_by_key: dict[str, dict[tuple[int, int], str]] = {}
            annotations_done_by_key: dict[str, dict[int, tuple[str, ...]]] = {}
            reasoning_summary_deltas_by_key: dict[str, dict[int, list[str]]] = {}
            reasoning_summary_seed_by_key: dict[str, dict[int, tuple[bool, str]]] = {}
            reasoning_summary_prefix_by_key: dict[str, dict[int, str]] = {}
            reasoning_summary_done_by_key: dict[str, dict[int, str]] = {}
            reasoning_summary_declared_by_key: dict[str, dict[int, bool]] = {}
            reasoning_content_deltas_by_key: dict[str, dict[int, list[str]]] = {}
            reasoning_content_seed_by_key: dict[str, dict[int, tuple[bool, str]]] = {}
            reasoning_content_prefix_by_key: dict[str, dict[int, str]] = {}
            reasoning_content_done_by_key: dict[str, dict[int, str]] = {}
            reasoning_content_declared_by_key: dict[str, dict[int, bool]] = {}
            reasoning_summary_maps = (
                reasoning_summary_deltas_by_key,
                reasoning_summary_seed_by_key,
                reasoning_summary_prefix_by_key,
                reasoning_summary_done_by_key,
                reasoning_summary_declared_by_key,
            )
            reasoning_content_maps = (
                reasoning_content_deltas_by_key,
                reasoning_content_seed_by_key,
                reasoning_content_prefix_by_key,
                reasoning_content_done_by_key,
                reasoning_content_declared_by_key,
            )
            message_kind_by_key: dict[str, str] = {}
            tool_meta_by_key: dict[str, dict[str, str]] = {}
            tool_deltas_by_key: dict[str, dict[str, list[str]]] = {}
            tool_seed_by_key: dict[str, dict[str, tuple[bool, str]]] = {}
            tool_prefix_by_key: dict[str, dict[str, str]] = {}
            tool_done_by_key: dict[str, dict[str, str]] = {}
            max_output_index: int | None = None
            stream_content_maps = (
                text_deltas_by_key,
                text_seed_by_key,
                text_prefix_by_key,
                text_done_by_key,
                refusal_deltas_by_key,
                refusal_seed_by_key,
                refusal_prefix_by_key,
                refusal_done_by_key,
                part_type_by_key,
                audio_open_by_key,
                audio_done_by_key,
                audio_data_hash_by_key,
                audio_data_done_by_key,
                audio_tr_hash_by_key,
                audio_tr_done_by_key,
                audio_data_prefix_by_key,
                audio_data_seed_by_key,
                audio_tr_prefix_by_key,
                audio_tr_seed_by_key,
                annotations_by_key,
                annotations_done_by_key,
                reasoning_summary_deltas_by_key,
                reasoning_summary_seed_by_key,
                reasoning_summary_prefix_by_key,
                reasoning_summary_done_by_key,
                reasoning_summary_declared_by_key,
                reasoning_content_deltas_by_key,
                reasoning_content_seed_by_key,
                reasoning_content_prefix_by_key,
                reasoning_content_done_by_key,
                reasoning_content_declared_by_key,
                message_kind_by_key,
                tool_meta_by_key,
                tool_deltas_by_key,
                tool_seed_by_key,
                tool_prefix_by_key,
                tool_done_by_key,
            )
            failed_item_ids: set[str] = set()
            failed_item_indices: set[int] = set()
            incomplete_item_ids: set[str] = set()
            incomplete_item_indices: set[int] = set()
            completed_sub_item_ids: set[str] = set()
            completed_sub_item_indices: set[int] = set()
            item_id_to_idx: dict[str, int] = {}
            idx_to_item_id: dict[int, str] = {}
            item_type_by_id: dict[str, str] = {}
            item_type_by_idx: dict[int, str] = {}
            data_lines: list[str] = []
            event_data_bytes = 0
            event_name: str | None = None
            try:
                for raw in _iter_bounded_sse_lines(response, deadline):
                    if deadline.work_left() <= 0:
                        detail = "总时限内无终态事件"
                        break
                    try:
                        line = raw.decode("utf-8")
                    except UnicodeDecodeError:
                        detail = "SSE 包含非法 UTF-8 字节"
                        break
                    if line == "":
                        ev_name = event_name
                        event_name = None
                        if data_lines:
                            joined = "\n".join(data_lines).strip(" \t\r\n")
                            data_lines = []
                            event_data_bytes = 0
                            if joined == "[DONE]":
                                if ev_name is not None or terminal is None:
                                    detail = "SSE 存在提前或带事件名的 [DONE]"
                                    break
                                continue
                            if not joined:
                                if ev_name is not None:
                                    detail = "SSE 存在空数据事件"
                                    break
                                continue
                            if terminal is not None:
                                detail = "终态事件后出现多余数据事件"
                                break
                            if not joined.startswith("{"):
                                detail = "SSE 存在非 JSON 对象数据事件"
                                break
                            try:
                                event = json.loads(
                                    joined,
                                    object_pairs_hook=_no_duplicate_keys,
                                    parse_float=_ExactJSONNumber,
                                    parse_int=_parse_exact_json_int,
                                    parse_constant=_reject_json_constant,
                                )
                                if _contains_surrogate(event):
                                    raise ValueError("unpaired UTF-16 surrogate")
                                _validate_sse_protocol_key_casing(event)
                            except (ValueError, RecursionError):
                                detail = "SSE 数据帧 JSON 解析失败"
                                break
                            if not isinstance(event, dict) or not isinstance(event.get("type"), str) or not event["type"].strip():
                                detail = "SSE 数据事件缺少合法 type"
                                break
                            if ev_name is not None and event.get("type") != ev_name:
                                detail = "SSE 事件名与数据 type 不一致"
                                break
                            if "sequence_number" in event:
                                seq_num = _valid_output_index(event["sequence_number"])
                                if seq_num is None:
                                    detail = "SSE 事件 sequence_number 非法"
                                    break
                                if last_sequence_number is not None and seq_num <= last_sequence_number:
                                    detail = "SSE 事件 sequence_number 未严格递增"
                                    break
                                last_sequence_number = seq_num
                            raw_inner = event.get("response")
                            if raw_inner is not None and not isinstance(raw_inner, dict):
                                detail = "SSE 响应字段须为 JSON 对象"
                                break
                            inner = raw_inner if isinstance(raw_inner, dict) else {}
                            explicit_rids, rids_ok = _extract_explicit_response_ids(event, raw_inner)
                            if not rids_ok:
                                detail = "SSE 响应 ID 非法"
                                break
                            id_mismatch = False
                            for raw_rid in explicit_rids:
                                if seen_response_id is None:
                                    seen_response_id = raw_rid
                                elif raw_rid != seen_response_id:
                                    detail = "SSE 流内出现冲突的 response.id"
                                    id_mismatch = True
                                    break
                            if id_mismatch:
                                break
                            if event.get("type") in TERMINAL_EVENTS:
                                terminal = event.get("type")
                                has_response_dict = isinstance(raw_inner, dict)
                                # 只报已知枚举：上游任意值（可能以各种编码夹带 key）一律归一成 "other"，不进报告
                                status = inner.get("status") if inner.get("status") in RESPONSE_STATUSES else (
                                    None if inner.get("status") is None else "other")
                                detail = next(
                                    (val for val in (inner.get("error"), event.get("error"), event.get("message"))
                                     if val is not None),
                                    None,
                                )
                                if (
                                    detail is None
                                    and terminal == "response.completed"
                                    and inner.get("incomplete_details") is not None
                                ):
                                    detail = "response.completed 携带非空 incomplete_details"
                                elif detail is None and terminal == "response.incomplete":
                                    inc_details = inner.get("incomplete_details")
                                    if inc_details is not None:
                                        if not isinstance(inc_details, dict) or not inc_details:
                                            detail = "response.incomplete 携带非法 incomplete_details"
                                        elif "reason" in inc_details and (
                                            not isinstance(inc_details["reason"], str)
                                            or not inc_details["reason"].strip()
                                        ):
                                            detail = "response.incomplete 携带非法 incomplete_details.reason"
                                    if detail is None and "output" in inner:
                                        raw_output = inner.get("output")
                                        if not isinstance(raw_output, list) or any(
                                            _output_item_has_invalid_structure(it) for it in raw_output
                                        ):
                                            detail = "response.incomplete.output 包含非法输出项结构"
                                        else:
                                            seen_inc_ids: set[str] = set()
                                            seen_inc_indices: set[int] = set()
                                            seen_finalized_ids: set[str] = set()
                                            seen_finalized_indices: set[int] = set()
                                            seen_comp_sub_ids: set[str] = set()
                                            seen_comp_sub_indices: set[int] = set()
                                            seen_stream_keys: set[str] = set()
                                            unmatched_items: list[tuple[int, str | None, dict]] = []
                                            req_final_ids = finalized_item_ids | failed_item_ids | incomplete_item_ids
                                            req_final_indices = (
                                                finalized_item_indices | failed_item_indices | incomplete_item_indices
                                            )
                                            for pos, it in enumerate(raw_output):
                                                assert isinstance(it, dict)
                                                iid = _valid_item_id(it)
                                                if not _bind_output_item(
                                                    iid,
                                                    pos,
                                                    it["type"],
                                                    item_id_to_idx,
                                                    idx_to_item_id,
                                                    item_type_by_id,
                                                    item_type_by_idx,
                                                ):
                                                    detail = "response.incomplete 输出项身份或类型冲突"
                                                    break
                                                eff_id = iid if iid is not None else idx_to_item_id.get(pos)
                                                seen_inc_indices.add(pos)
                                                if eff_id is not None:
                                                    seen_inc_ids.add(eff_id)
                                                if not _migrate_stream_content_key(eff_id, pos, *stream_content_maps):
                                                    detail = "response.incomplete 输出项增量归属冲突"
                                                    break
                                                skey_inc = _canon_stream_key(eff_id, pos)
                                                if skey_inc is not None:
                                                    seen_stream_keys.add(skey_inc)
                                                allow_inc_promote = not (
                                                    (eff_id is not None and (
                                                        eff_id in finalized_item_ids
                                                        or eff_id in failed_item_ids
                                                        or eff_id in incomplete_item_ids
                                                        or eff_id in completed_sub_item_ids
                                                        or eff_id in pending_item_ids
                                                    ))
                                                    or pos in finalized_item_indices
                                                    or pos in failed_item_indices
                                                    or pos in incomplete_item_indices
                                                    or pos in completed_sub_item_indices
                                                    or pos in pending_item_indices
                                                )
                                                if not _record_and_check_tool_meta(
                                                    skey_inc,
                                                    it,
                                                    tool_meta_by_key,
                                                    require_match_complete=(it.get("status") in (None, "completed")),
                                                    unkeyed_done_call_ids=unkeyed_done_call_ids,
                                                    unkeyed_pending_call_ids=unkeyed_pending_call_ids,
                                                    allow_unkeyed_done_promote=allow_inc_promote,
                                                ):
                                                    detail = "response.incomplete 工具元数据冲突"
                                                    break
                                                if not _record_and_check_message_phase(
                                                    skey_inc,
                                                    it,
                                                    message_kind_by_key,
                                                    is_done=(it.get("status") in (None, "completed", "incomplete")),
                                                ):
                                                    detail = "response.incomplete 消息 phase 冲突"
                                                    break
                                                if not _item_matches_streamed_content(
                                                    skey_inc,
                                                    it,
                                                    text_deltas_by_key,
                                                    text_done_by_key,
                                                    refusal_deltas_by_key,
                                                    refusal_done_by_key,
                                                    tool_deltas_by_key,
                                                    tool_done_by_key,
                                                    part_type_by_key,
                                                    text_prefix_by_key,
                                                    refusal_prefix_by_key,
                                                    tool_prefix_by_key,
                                                    text_seed_by_key,
                                                    refusal_seed_by_key,
                                                    tool_seed_by_key,
                                                    annotations_by_key,
                                                    annotations_done_by_key,
                                                    reasoning_summary_maps,
                                                    reasoning_content_maps,
                                                    audio_open_by_key=audio_open_by_key,
                                                    audio_done_by_key=audio_done_by_key,
                                                    audio_payload_maps=audio_payload_maps,
                                                ):
                                                    detail = "response.incomplete 输出项与流式增量内容不一致"
                                                    break
                                                already_done = (eff_id is not None and eff_id in done_item_ids) or (
                                                    pos in done_item_indices
                                                )
                                                already_finalized = (
                                                    eff_id is not None and eff_id in finalized_item_ids
                                                ) or (pos in finalized_item_indices)
                                                already_comp_sub = (
                                                    eff_id is not None and eff_id in completed_sub_item_ids
                                                ) or (pos in completed_sub_item_indices)
                                                already_failed = (eff_id is not None and eff_id in failed_item_ids) or (
                                                    pos in failed_item_indices
                                                )
                                                already_incomplete = (
                                                    eff_id is not None and eff_id in incomplete_item_ids
                                                ) or (pos in incomplete_item_indices)
                                                if (already_done or already_comp_sub) and _output_item_has_failure(
                                                    it, require_completed=True
                                                ):
                                                    detail = "response.incomplete 已完成输出项状态回退"
                                                    break
                                                if (
                                                    already_failed
                                                    and it.get("status") not in ("failed", "cancelled", "canceled")
                                                    and it.get("error") is None
                                                ):
                                                    detail = "response.incomplete 已失败输出项状态冲突"
                                                    break
                                                if already_incomplete and (
                                                    it.get("status") != "incomplete" or it.get("error") is not None
                                                ):
                                                    detail = "response.incomplete 未完成输出项状态冲突"
                                                    break
                                                if already_finalized and not _record_and_check_finalized_fp(
                                                    eff_id,
                                                    pos,
                                                    it,
                                                    finalized_fp_by_id,
                                                    finalized_fp_by_idx,
                                                ):
                                                    detail = "response.incomplete 已收尾输出项内容或状态冲突"
                                                    break
                                                if already_comp_sub:
                                                    if eff_id is not None:
                                                        seen_comp_sub_ids.add(eff_id)
                                                    seen_comp_sub_indices.add(pos)
                                                in_req_final = (
                                                    already_finalized or already_failed or already_incomplete
                                                )
                                                already_pending_inc = (
                                                    eff_id is not None and eff_id in pending_item_ids
                                                ) or (pos in pending_item_indices)
                                                if in_req_final:
                                                    if eff_id is not None:
                                                        seen_finalized_ids.add(eff_id)
                                                    seen_finalized_indices.add(pos)
                                                elif not already_comp_sub and not already_pending_inc:
                                                    unmatched_items.append((pos, eff_id, it))
                                            inc_promoted: list[tuple[int, str | None]] | None = []
                                            if detail is None:
                                                inc_promoted = _snapshot_covers_done_items(
                                                    req_final_ids,
                                                    req_final_indices,
                                                    completed_sub_item_ids,
                                                    completed_sub_item_indices,
                                                    unkeyed_finalized_items,
                                                    seen_finalized_ids,
                                                    seen_finalized_indices,
                                                    seen_comp_sub_ids,
                                                    seen_comp_sub_indices,
                                                    unmatched_items,
                                                    item_id_to_idx,
                                                    idx_to_item_id,
                                                )
                                                if inc_promoted is None:
                                                    detail = "response.incomplete.output 遗漏已收尾输出项"
                                            if detail is None:
                                                for pid in declared_pending_item_ids:
                                                    b_idx = item_id_to_idx.get(pid)
                                                    if pid not in seen_inc_ids and (b_idx is None or b_idx not in seen_inc_indices):
                                                        detail = "response.incomplete.output 遗漏进行中输出项"
                                                        break
                                            if detail is None:
                                                for pidx in declared_pending_item_indices:
                                                    b_id = idx_to_item_id.get(pidx)
                                                    if pidx not in seen_inc_indices and (b_id is None or b_id not in seen_inc_ids):
                                                        detail = "response.incomplete.output 遗漏进行中输出项"
                                                        break
                                            if detail is None and unkeyed_pending_items:
                                                inc_promoted_seq = {
                                                    p_pos: d_seq
                                                    for (p_pos, _), d_seq in zip(inc_promoted or (), unkeyed_finalized_seqs)
                                                }
                                                if _match_unkeyed_pending_items(
                                                    unkeyed_pending_items,
                                                    unmatched_items,
                                                    promoted_seq_by_pos=inc_promoted_seq,
                                                ) is None:
                                                    detail = "response.incomplete.output 遗漏进行中输出项"
                                            if detail is None and (unkeyed_done_sub_reqs or unkeyed_sub_prefix_reqs or unkeyed_delta_open):
                                                inc_sub_cands = list(unmatched_items)
                                                inc_sub_seen_pos = {p_pos for p_pos, _, _ in inc_sub_cands}
                                                for pos, it in enumerate(raw_output):
                                                    if pos in inc_sub_seen_pos:
                                                        continue
                                                    iid_s = _valid_item_id(it)
                                                    eff_id_s = iid_s if iid_s is not None else idx_to_item_id.get(pos)
                                                    if pos in unkeyed_sub_bound_indices or (
                                                        eff_id_s is not None and eff_id_s in unkeyed_sub_bound_ids
                                                    ):
                                                        inc_sub_cands.append((pos, eff_id_s, it))
                                                if _unkeyed_sub_payloads_satisfied(
                                                    inc_sub_cands,
                                                    unkeyed_done_sub_reqs,
                                                    unkeyed_sub_prefix_reqs,
                                                    unkeyed_delta_open,
                                                ) is None:
                                                    detail = "response.incomplete.output 与无键已定稿或增量内容不一致"
                                            if detail is None:
                                                req_stream_keys = (
                                                    {k for k, v in text_done_by_key.items() if v}
                                                    | {k for k, v in refusal_done_by_key.items() if v}
                                                    | {k for k, v in tool_done_by_key.items() if v}
                                                    | {k for k, v in audio_done_by_key.items() if v}
                                                    | {k for k, v in annotations_by_key.items() if v}
                                                    | {k for k, v in annotations_done_by_key.items() if v}
                                                    | {k for k, v in reasoning_summary_done_by_key.items() if v}
                                                    | {k for k, v in reasoning_content_done_by_key.items() if v}
                                                )
                                                if req_stream_keys - seen_stream_keys:
                                                    detail = "response.incomplete.output 遗漏已定稿内容项"
                                            if detail is None and not _unkeyed_snapshot_audio_satisfied(
                                                raw_output,
                                                unkeyed_audio_open,
                                                unkeyed_audio_done,
                                                unkeyed_audio_data_hash,
                                                unkeyed_audio_data_done,
                                                unkeyed_audio_tr_hash,
                                                unkeyed_audio_tr_done,
                                                include_open=False,
                                            ):
                                                detail = "response.incomplete.output 缺少或矛盾于已定稿无键音频载荷"
                                if detail is None and terminal == "response.completed":
                                    if saw_failed_output_item:
                                        detail = "SSE 流包含失败输出项"
                                    else:
                                        raw_output = inner.get("output") if "output" in inner else None
                                        if "output" in inner and not isinstance(raw_output, list):
                                            detail = "response.completed.output 须为数组"
                                        elif raw_output is None or len(raw_output) == 0:
                                            if max_output_index is not None:
                                                seen_done_idx = set(done_item_indices) | {
                                                    item_id_to_idx[did]
                                                    for did in done_item_ids
                                                    if did in item_id_to_idx
                                                }
                                                if (
                                                    any(i < 0 or i > max_output_index for i in seen_done_idx)
                                                    or len(seen_done_idx) != max_output_index + 1
                                                ):
                                                    detail = "response.completed 空或缺失 output 存在索引缺口或未交付项"
                                            if detail is None and (
                                                unkeyed_audio_done
                                                or unkeyed_audio_data_hash
                                                or unkeyed_audio_data_done
                                                or unkeyed_audio_tr_hash
                                                or unkeyed_audio_tr_done
                                            ):
                                                uk_cidxs = (
                                                    {c_i for c_i, _ in unkeyed_audio_done}
                                                    | set(unkeyed_audio_data_hash)
                                                    | set(unkeyed_audio_data_done)
                                                    | set(unkeyed_audio_tr_hash)
                                                    | set(unkeyed_audio_tr_done)
                                                )
                                                for _uk_cidx in uk_cidxs:
                                                    _exp_d, _exp_t = _audio_expected_digests(
                                                        _uk_cidx,
                                                        unkeyed_audio_data_hash,
                                                        unkeyed_audio_data_done,
                                                        unkeyed_audio_tr_hash,
                                                        unkeyed_audio_tr_done,
                                                    )
                                                    _cands = (
                                                        seen_done_audio_parts.get(_uk_cidx, ())
                                                        if _uk_cidx >= 0
                                                        else [d for dl in seen_done_audio_parts.values() for d in dl]
                                                    )
                                                    if not any(_audio_digest_matches(d, _exp_d, _exp_t) for d in _cands):
                                                        detail = "response.completed 终态输出缺少或矛盾于无键音频载荷"
                                                        break
                                        elif any(
                                            _output_item_has_failure(it, require_completed=True)
                                            for it in raw_output
                                        ):
                                            detail = "response.completed 包含失败或未完成输出项"
                                        elif max_output_index is not None and len(raw_output) <= max_output_index:
                                            detail = "response.completed.output 长度小于已见最大 output_index"
                                        else:
                                            seen_finalized_ids = set()
                                            seen_finalized_indices = set()
                                            seen_comp_sub_ids = set()
                                            seen_comp_sub_indices = set()
                                            unmatched_items = []
                                            for pos, it in enumerate(raw_output):
                                                assert isinstance(it, dict)
                                                iid = _valid_item_id(it)
                                                if not _bind_output_item(
                                                    iid,
                                                    pos,
                                                    it["type"],
                                                    item_id_to_idx,
                                                    idx_to_item_id,
                                                    item_type_by_id,
                                                    item_type_by_idx,
                                                ):
                                                    detail = "response.completed 输出项身份或类型冲突"
                                                    break
                                                eff_id = iid if iid is not None else idx_to_item_id.get(pos)
                                                if not _migrate_stream_content_key(eff_id, pos, *stream_content_maps):
                                                    detail = "response.completed 输出项增量归属冲突"
                                                    break
                                                skey_comp = _canon_stream_key(eff_id, pos)
                                                allow_comp_promote = not (
                                                    (eff_id is not None and (
                                                        eff_id in finalized_item_ids
                                                        or eff_id in completed_sub_item_ids
                                                        or eff_id in pending_item_ids
                                                    ))
                                                    or pos in finalized_item_indices
                                                    or pos in completed_sub_item_indices
                                                    or pos in pending_item_indices
                                                )
                                                if not _record_and_check_tool_meta(
                                                    skey_comp,
                                                    it,
                                                    tool_meta_by_key,
                                                    require_match_complete=True,
                                                    unkeyed_done_call_ids=unkeyed_done_call_ids,
                                                    unkeyed_pending_call_ids=unkeyed_pending_call_ids,
                                                    allow_unkeyed_done_promote=allow_comp_promote,
                                                ):
                                                    detail = "response.completed 工具元数据冲突"
                                                    break
                                                if not _record_and_check_message_phase(
                                                    skey_comp,
                                                    it,
                                                    message_kind_by_key,
                                                    is_done=True,
                                                ):
                                                    detail = "response.completed 消息 phase 冲突"
                                                    break
                                                if not _item_matches_streamed_content(
                                                    skey_comp,
                                                    it,
                                                    text_deltas_by_key,
                                                    text_done_by_key,
                                                    refusal_deltas_by_key,
                                                    refusal_done_by_key,
                                                    tool_deltas_by_key,
                                                    tool_done_by_key,
                                                    part_type_by_key,
                                                    text_prefix_by_key,
                                                    refusal_prefix_by_key,
                                                    tool_prefix_by_key,
                                                    text_seed_by_key,
                                                    refusal_seed_by_key,
                                                    tool_seed_by_key,
                                                    annotations_by_key,
                                                    annotations_done_by_key,
                                                    reasoning_summary_maps,
                                                    reasoning_content_maps,
                                                    audio_open_by_key=audio_open_by_key,
                                                    audio_done_by_key=audio_done_by_key,
                                                    audio_payload_maps=audio_payload_maps,
                                                ):
                                                    detail = "response.completed 输出项与流式增量内容不一致"
                                                    break
                                                already_finalized = (
                                                    eff_id is not None and eff_id in finalized_item_ids
                                                ) or (pos in finalized_item_indices)
                                                already_comp_sub = (
                                                    eff_id is not None and eff_id in completed_sub_item_ids
                                                ) or (pos in completed_sub_item_indices)
                                                if already_finalized and not _record_and_check_finalized_fp(
                                                    eff_id,
                                                    pos,
                                                    it,
                                                    finalized_fp_by_id,
                                                    finalized_fp_by_idx,
                                                ):
                                                    detail = "response.completed 已完成输出项内容与先前终态不一致"
                                                    break
                                                if already_comp_sub:
                                                    if eff_id is not None:
                                                        seen_comp_sub_ids.add(eff_id)
                                                    seen_comp_sub_indices.add(pos)
                                                already_pending_comp = (
                                                    eff_id is not None and eff_id in pending_item_ids
                                                ) or (pos in pending_item_indices)
                                                if already_finalized:
                                                    if eff_id is not None:
                                                        seen_finalized_ids.add(eff_id)
                                                    seen_finalized_indices.add(pos)
                                                elif not already_comp_sub and not already_pending_comp:
                                                    unmatched_items.append((pos, eff_id, it))
                                                if iid is not None:
                                                    pending_item_ids.discard(iid)
                                                pending_item_indices.discard(pos)
                                                if iid is None and pos in idx_to_item_id:
                                                    pending_item_ids.discard(idx_to_item_id[pos])
                                            if detail is None and _snapshot_covers_done_items(
                                                finalized_item_ids,
                                                finalized_item_indices,
                                                completed_sub_item_ids,
                                                completed_sub_item_indices,
                                                unkeyed_finalized_items,
                                                seen_finalized_ids,
                                                seen_finalized_indices,
                                                seen_comp_sub_ids,
                                                seen_comp_sub_indices,
                                                unmatched_items,
                                                item_id_to_idx,
                                                idx_to_item_id,
                                            ) is None:
                                                detail = "response.completed.output 遗漏已完成输出项"
                                            if detail is None and (
                                                unkeyed_audio_done
                                                or unkeyed_audio_data_hash
                                                or unkeyed_audio_data_done
                                                or unkeyed_audio_tr_hash
                                                or unkeyed_audio_tr_done
                                            ):
                                                output_audio_parts: dict[int, list[tuple[bool, str, bool, str]]] = {}
                                                for _it in raw_output:
                                                    if (
                                                        isinstance(_it, dict)
                                                        and _it.get("type") == "message"
                                                        and _it.get("role") == "assistant"
                                                        and isinstance(_it.get("content"), list)
                                                    ):
                                                        for _ac_idx, _ac_part in enumerate(_it["content"]):
                                                            if isinstance(_ac_part, dict) and _ac_part.get("type") == "output_audio":
                                                                output_audio_parts.setdefault(_ac_idx, []).append(
                                                                    _audio_part_digests(_ac_part)
                                                                )
                                                uk_cidxs = (
                                                    {c_i for c_i, _ in unkeyed_audio_done}
                                                    | set(unkeyed_audio_data_hash)
                                                    | set(unkeyed_audio_data_done)
                                                    | set(unkeyed_audio_tr_hash)
                                                    | set(unkeyed_audio_tr_done)
                                                )
                                                for _uk_cidx in uk_cidxs:
                                                    _exp_d, _exp_t = _audio_expected_digests(
                                                        _uk_cidx,
                                                        unkeyed_audio_data_hash,
                                                        unkeyed_audio_data_done,
                                                        unkeyed_audio_tr_hash,
                                                        unkeyed_audio_tr_done,
                                                    )
                                                    _cands = (
                                                        output_audio_parts.get(_uk_cidx, ())
                                                        if _uk_cidx >= 0
                                                        else [d for dl in output_audio_parts.values() for d in dl]
                                                    )
                                                    if not any(_audio_digest_matches(d, _exp_d, _exp_t) for d in _cands):
                                                        detail = "response.completed 终态输出缺少或矛盾于无键音频载荷"
                                                        break
                                    if detail is None and (
                                        pending_item_ids
                                        or pending_item_indices
                                        or saw_unkeyed_pending_item
                                        or unkeyed_audio_open
                                        or any(audio_open_by_key.values())
                                    ):
                                        detail = "response.completed 存在未收尾的已开始输出项"
                                # 终态数据不等于代理 lifecycle 已收尾；读到 EOF 才关闭连接。
                            else:
                                ev_err = next(
                                    (val for val in (inner.get("error"), event.get("error")) if val is not None),
                                    None,
                                )
                                if ev_err is not None:
                                    detail = ev_err
                                    break
                                if inner.get("incomplete_details") is not None:
                                    detail = "非终态事件携带非空 incomplete_details"
                                    break
                                ev_type = event.get("type")
                                if ev_type == "response.output_item.done":
                                    ev_item = event.get("item")
                                    if _output_item_has_invalid_structure(ev_item):
                                        detail = "SSE 输出项结构非法"
                                        break
                                    if "output_index" in event and _valid_output_index(event["output_index"]) is None:
                                        detail = "SSE 输出项 output_index 非法"
                                        break
                                    assert isinstance(ev_item, dict)
                                    if "status" in ev_item and ev_item["status"] not in _DONE_OUTPUT_ITEM_STATUSES:
                                        detail = "SSE 输出项 done 状态非法"
                                        break
                                    if (
                                        ev_item.get("status") in (None, "completed")
                                        and not _is_valid_completed_item(ev_item)
                                    ):
                                        detail = "SSE 输出项 done 缺少必填字段"
                                        break
                                    iid, ok_iid = _extract_output_item_id(event, ev_item)
                                    if not ok_iid:
                                        detail = "SSE 输出项 item_id 与 item.id 冲突或非法"
                                        break
                                    idx = _valid_output_index(event.get("output_index"))
                                    if not _bind_output_item(
                                        iid,
                                        idx,
                                        ev_item["type"],
                                        item_id_to_idx,
                                        idx_to_item_id,
                                        item_type_by_id,
                                        item_type_by_idx,
                                    ):
                                        detail = "SSE 输出项身份或类型冲突"
                                        break
                                    eff_id = iid if iid is not None else (idx_to_item_id.get(idx) if idx is not None else None)
                                    eff_idx = idx if idx is not None else (item_id_to_idx.get(iid) if iid is not None else None)
                                    if eff_idx is not None:
                                        max_output_index = eff_idx if max_output_index is None else max(max_output_index, eff_idx)
                                    if not _migrate_stream_content_key(eff_id, eff_idx, *stream_content_maps):
                                        detail = "SSE 输出项 done 增量归属冲突"
                                        break
                                    skey_done = _canon_stream_key(eff_id, eff_idx)
                                    if (
                                        skey_done is not None
                                        and ev_item.get("status") in (None, "completed")
                                        and audio_open_by_key.get(skey_done)
                                    ):
                                        detail = "SSE 输出项 done 存在未收尾的音频或转写通道"
                                        break
                                    if not _record_and_check_tool_meta(
                                        skey_done,
                                        ev_item,
                                        tool_meta_by_key,
                                        require_match_complete=(ev_item.get("status") in (None, "completed")),
                                        unkeyed_done_call_ids=unkeyed_done_call_ids,
                                        unkeyed_pending_call_ids=unkeyed_pending_call_ids,
                                        is_unkeyed_done=(skey_done is None),
                                        allow_unkeyed_done_promote=False,
                                    ):
                                        detail = "SSE 输出项 done 工具元数据冲突"
                                        break
                                    if not _record_and_check_message_phase(
                                        skey_done,
                                        ev_item,
                                        message_kind_by_key,
                                        is_done=(ev_item.get("status") in (None, "completed", "incomplete")),
                                    ):
                                        detail = "SSE 输出项 done 消息 phase 冲突"
                                        break
                                    if not _item_matches_streamed_content(
                                        skey_done,
                                        ev_item,
                                        text_deltas_by_key,
                                        text_done_by_key,
                                        refusal_deltas_by_key,
                                        refusal_done_by_key,
                                        tool_deltas_by_key,
                                        tool_done_by_key,
                                        part_type_by_key,
                                        text_prefix_by_key,
                                        refusal_prefix_by_key,
                                        tool_prefix_by_key,
                                        text_seed_by_key,
                                        refusal_seed_by_key,
                                        tool_seed_by_key,
                                        annotations_by_key,
                                        annotations_done_by_key,
                                        reasoning_summary_maps,
                                        reasoning_content_maps,
                                        audio_open_by_key=audio_open_by_key,
                                        audio_done_by_key=audio_done_by_key,
                                        audio_payload_maps=audio_payload_maps,
                                    ):
                                        detail = "SSE 输出项 done 内容与流式增量不一致"
                                        break
                                    already_done = (eff_id is not None and eff_id in done_item_ids) or (
                                        eff_idx is not None and eff_idx in done_item_indices
                                    )
                                    already_comp_sub = (
                                        eff_id is not None and eff_id in completed_sub_item_ids
                                    ) or (eff_idx is not None and eff_idx in completed_sub_item_indices)
                                    already_failed = (eff_id is not None and eff_id in failed_item_ids) or (
                                        eff_idx is not None and eff_idx in failed_item_indices
                                    )
                                    already_incomplete = (
                                        eff_id is not None and eff_id in incomplete_item_ids
                                    ) or (eff_idx is not None and eff_idx in incomplete_item_indices)
                                    if _output_item_has_failure(ev_item, require_completed=True):
                                        if already_done or already_comp_sub:
                                            detail = "已完成输出项状态回退"
                                            break
                                        if (
                                            already_failed
                                            and ev_item.get("status") not in ("failed", "cancelled", "canceled")
                                            and ev_item.get("error") is None
                                        ):
                                            detail = "已失败输出项状态冲突"
                                            break
                                        if already_incomplete and (
                                            ev_item.get("status") != "incomplete" or ev_item.get("error") is not None
                                        ):
                                            detail = "未完成输出项状态冲突"
                                            break
                                        if (eff_id is not None or eff_idx is not None) and not _record_and_check_finalized_fp(
                                            eff_id,
                                            eff_idx,
                                            ev_item,
                                            finalized_fp_by_id,
                                            finalized_fp_by_idx,
                                        ):
                                            detail = "已收尾输出项内容与先前终态不一致"
                                            break
                                        saw_failed_output_item = True
                                        if eff_id is not None:
                                            pending_item_ids.discard(eff_id)
                                            declared_pending_item_ids.discard(eff_id)
                                            finalized_item_ids.add(eff_id)
                                        if eff_idx is not None:
                                            pending_item_indices.discard(eff_idx)
                                            declared_pending_item_indices.discard(eff_idx)
                                            finalized_item_indices.add(eff_idx)
                                        if eff_id is None and eff_idx is None:
                                            unkeyed_event_seq += 1
                                            unkeyed_finalized_items.append(
                                                (_unkeyed_done_fingerprint(ev_item), ev_item.get("status"))
                                            )
                                            unkeyed_finalized_seqs.append(unkeyed_event_seq)
                                        if ev_item.get("status") == "incomplete" and ev_item.get("error") is None:
                                            if eff_id is not None:
                                                incomplete_item_ids.add(eff_id)
                                            if eff_idx is not None:
                                                incomplete_item_indices.add(eff_idx)
                                        else:
                                            if eff_id is not None:
                                                failed_item_ids.add(eff_id)
                                            if eff_idx is not None:
                                                failed_item_indices.add(eff_idx)
                                    else:
                                        if already_failed or already_incomplete:
                                            detail = "异常输出项状态回退为 completed"
                                            break
                                        if (eff_id is not None or eff_idx is not None) and not _record_and_check_finalized_fp(
                                            eff_id,
                                            eff_idx,
                                            ev_item,
                                            finalized_fp_by_id,
                                            finalized_fp_by_idx,
                                        ):
                                            detail = "已完成输出项内容与先前终态不一致"
                                            break
                                        if (
                                            not already_done
                                            and ev_item.get("type") == "message"
                                            and ev_item.get("role") == "assistant"
                                            and ev_item.get("status") in (None, "completed")
                                            and isinstance(ev_item.get("content"), list)
                                        ):
                                            audio_cap_hit = False
                                            for _ac_idx, _ac_part in enumerate(ev_item["content"]):
                                                if isinstance(_ac_part, dict) and _ac_part.get("type") == "output_audio":
                                                    _d = _audio_part_digests(_ac_part)
                                                    _bucket = seen_done_audio_parts.setdefault(_ac_idx, set())
                                                    if _d not in _bucket:
                                                        if seen_done_audio_total >= 4096:
                                                            detail = "SSE 输出项音频摘要数量超限"
                                                            audio_cap_hit = True
                                                            break
                                                        _bucket.add(_d)
                                                        seen_done_audio_total += 1
                                            if audio_cap_hit:
                                                break
                                        if eff_id is not None:
                                            done_item_ids.add(eff_id)
                                            finalized_item_ids.add(eff_id)
                                            pending_item_ids.discard(eff_id)
                                            declared_pending_item_ids.discard(eff_id)
                                        if eff_idx is not None:
                                            done_item_indices.add(eff_idx)
                                            finalized_item_indices.add(eff_idx)
                                            pending_item_indices.discard(eff_idx)
                                            declared_pending_item_indices.discard(eff_idx)
                                        if eff_id is None and eff_idx is None:
                                            unkeyed_event_seq += 1
                                            unkeyed_finalized_items.append(
                                                (_unkeyed_done_fingerprint(ev_item), ev_item.get("status"))
                                            )
                                            unkeyed_finalized_seqs.append(unkeyed_event_seq)
                                elif ev_type == "response.output_item.added":
                                    ev_item = event.get("item")
                                    if _output_item_has_invalid_structure(ev_item):
                                        detail = "SSE 输出项结构非法"
                                        break
                                    if "output_index" in event and _valid_output_index(event["output_index"]) is None:
                                        detail = "SSE 输出项 output_index 非法"
                                        break
                                    assert isinstance(ev_item, dict)
                                    if ev_item.get("status") == "completed":
                                        detail = "SSE output_item.added 不得携带 completed 状态"
                                        break
                                    iid, ok_iid = _extract_output_item_id(event, ev_item)
                                    if not ok_iid:
                                        detail = "SSE 输出项 item_id 与 item.id 冲突或非法"
                                        break
                                    idx = _valid_output_index(event.get("output_index"))
                                    if not _bind_output_item(
                                        iid,
                                        idx,
                                        ev_item["type"],
                                        item_id_to_idx,
                                        idx_to_item_id,
                                        item_type_by_id,
                                        item_type_by_idx,
                                    ):
                                        detail = "SSE 输出项身份或类型冲突"
                                        break
                                    eff_id = iid if iid is not None else (idx_to_item_id.get(idx) if idx is not None else None)
                                    eff_idx = idx if idx is not None else (item_id_to_idx.get(iid) if iid is not None else None)
                                    if eff_idx is not None:
                                        max_output_index = eff_idx if max_output_index is None else max(max_output_index, eff_idx)
                                    if not _migrate_stream_content_key(eff_id, eff_idx, *stream_content_maps):
                                        detail = "SSE output_item.added 增量归属冲突"
                                        break
                                    if (
                                        (eff_id is not None and (
                                            eff_id in done_item_ids
                                            or eff_id in failed_item_ids
                                            or eff_id in incomplete_item_ids
                                            or eff_id in completed_sub_item_ids
                                        ))
                                        or (eff_idx is not None and (
                                            eff_idx in done_item_indices
                                            or eff_idx in failed_item_indices
                                            or eff_idx in incomplete_item_indices
                                            or eff_idx in completed_sub_item_indices
                                        ))
                                    ):
                                        detail = "已完成输出项重复出现 added 或状态回退"
                                        break
                                    skey_add = _canon_stream_key(eff_id, eff_idx)
                                    if not _record_and_check_tool_meta(
                                        skey_add,
                                        ev_item,
                                        tool_meta_by_key,
                                        require_match_complete=False,
                                        unkeyed_done_call_ids=unkeyed_done_call_ids,
                                        unkeyed_pending_call_ids=unkeyed_pending_call_ids,
                                        is_unkeyed_done=False,
                                        allow_unkeyed_done_promote=False,
                                    ):
                                        detail = "SSE output_item.added 工具元数据冲突"
                                        break
                                    if skey_add is not None:
                                        if not _record_and_check_message_phase(
                                            skey_add,
                                            ev_item,
                                            message_kind_by_key,
                                            is_done=False,
                                        ):
                                            detail = "SSE output_item.added 消息 phase 冲突"
                                            break
                                        bad_seed = False
                                        if ev_item["type"] == "message" and "content" in ev_item:
                                            raw_add_content = ev_item["content"]
                                            tracked_cidxs = (
                                                set(part_type_by_key.get(skey_add, ()))
                                                | {c_i for c_i, _ in annotations_by_key.get(skey_add, ())}
                                                | set(annotations_done_by_key.get(skey_add, ()))
                                                | set(text_deltas_by_key.get(skey_add, ()))
                                                | set(text_prefix_by_key.get(skey_add, ()))
                                                | set(text_seed_by_key.get(skey_add, ()))
                                                | set(text_done_by_key.get(skey_add, ()))
                                                | set(refusal_deltas_by_key.get(skey_add, ()))
                                                | set(refusal_prefix_by_key.get(skey_add, ()))
                                                | set(refusal_seed_by_key.get(skey_add, ()))
                                                | set(refusal_done_by_key.get(skey_add, ()))
                                            )
                                            has_unindexed_audio_add = any(
                                                c_idx < 0 for c_idx, _ in audio_open_by_key.get(skey_add, ())
                                            ) or any(
                                                c_idx < 0 for c_idx, _ in audio_done_by_key.get(skey_add, ())
                                            )
                                            if raw_add_content is None:
                                                if tracked_cidxs or has_unindexed_audio_add:
                                                    detail = "SSE output_item.added 以 null 清空已有消息分片"
                                                    bad_seed = True
                                            elif isinstance(raw_add_content, list):
                                                if any(c_idx >= len(raw_add_content) for c_idx in tracked_cidxs) or (
                                                    has_unindexed_audio_add
                                                    and not any(part.get("type") == "output_audio" for part in raw_add_content)
                                                ):
                                                    detail = "SSE output_item.added 截断已有消息分片"
                                                    bad_seed = True
                                            for c_idx, part in enumerate(
                                                raw_add_content if (not bad_seed and isinstance(raw_add_content, list)) else ()
                                            ):
                                                ptype = part.get("type")
                                                prev_pt = part_type_by_key.get(skey_add, {}).get(c_idx)
                                                if prev_pt is not None and prev_pt != ptype:
                                                    detail = "SSE output_item.added 内容分片类型冲突"
                                                    bad_seed = True
                                                    break
                                                part_type_by_key.setdefault(skey_add, {})[c_idx] = ptype
                                                if ptype == "output_text":
                                                    if c_idx in text_done_by_key.get(skey_add, {}) or c_idx in refusal_deltas_by_key.get(skey_add, {}) or c_idx in refusal_done_by_key.get(skey_add, {}) or c_idx in refusal_seed_by_key.get(skey_add, {}):
                                                        detail = "SSE output_item.added 文本分片状态冲突"
                                                        bad_seed = True
                                                        break
                                                    init_t = part["text"]
                                                    prev_pref = text_prefix_by_key.get(skey_add, {}).get(c_idx)
                                                    existing_d = text_deltas_by_key.get(skey_add, {}).get(c_idx)
                                                    existing_s = text_seed_by_key.get(skey_add, {}).get(c_idx)
                                                    if init_t != "":
                                                        if prev_pref is not None and not init_t.startswith(prev_pref):
                                                            detail = "SSE output_item.added 初始文本与前缀冲突"
                                                            bad_seed = True
                                                            break
                                                        text_prefix_by_key.setdefault(skey_add, {})[c_idx] = init_t
                                                        if existing_d is not None:
                                                            if "".join(existing_d) != init_t:
                                                                detail = "SSE output_item.added 初始文本与增量冲突"
                                                                bad_seed = True
                                                                break
                                                        elif existing_s is not None:
                                                            if existing_s[1] != init_t:
                                                                detail = "SSE output_item.added 初始文本冲突"
                                                                bad_seed = True
                                                                break
                                                        else:
                                                            text_seed_by_key.setdefault(skey_add, {})[c_idx] = (False, init_t)
                                                    elif (existing_d is not None and "".join(existing_d) != "") or existing_s is not None or prev_pref is not None:
                                                        detail = "SSE output_item.added 清空已有文本"
                                                        bad_seed = True
                                                        break
                                                    if not _verify_part_annotations(skey_add, c_idx, part, annotations_by_key, annotations_done_by_key, record=True):
                                                        detail = "SSE output_item.added 注解冲突或遗漏"
                                                        bad_seed = True
                                                        break
                                                elif ptype == "refusal":
                                                    if c_idx in refusal_done_by_key.get(skey_add, {}) or c_idx in text_deltas_by_key.get(skey_add, {}) or c_idx in text_done_by_key.get(skey_add, {}) or c_idx in text_seed_by_key.get(skey_add, {}):
                                                        detail = "SSE output_item.added refusal 分片状态冲突"
                                                        bad_seed = True
                                                        break
                                                    init_r = part["refusal"]
                                                    prev_pref = refusal_prefix_by_key.get(skey_add, {}).get(c_idx)
                                                    existing_d = refusal_deltas_by_key.get(skey_add, {}).get(c_idx)
                                                    existing_s = refusal_seed_by_key.get(skey_add, {}).get(c_idx)
                                                    if init_r != "":
                                                        if prev_pref is not None and not init_r.startswith(prev_pref):
                                                            detail = "SSE output_item.added 初始 refusal 与前缀冲突"
                                                            bad_seed = True
                                                            break
                                                        refusal_prefix_by_key.setdefault(skey_add, {})[c_idx] = init_r
                                                        if existing_d is not None:
                                                            if "".join(existing_d) != init_r:
                                                                detail = "SSE output_item.added 初始 refusal 与增量冲突"
                                                                bad_seed = True
                                                                break
                                                        elif existing_s is not None:
                                                            if existing_s[1] != init_r:
                                                                detail = "SSE output_item.added 初始 refusal 冲突"
                                                                bad_seed = True
                                                                break
                                                        else:
                                                            refusal_seed_by_key.setdefault(skey_add, {})[c_idx] = (False, init_r)
                                                    elif (existing_d is not None and "".join(existing_d) != "") or existing_s is not None or prev_pref is not None:
                                                        detail = "SSE output_item.added 清空已有 refusal"
                                                        bad_seed = True
                                                        break
                                                elif ptype == "output_audio":
                                                    _ad_has, _ad_sha, _at_has, _at_sha = _audio_part_digests(part)
                                                    _done_d = audio_data_done_by_key.get(skey_add, {}).get(c_idx)
                                                    _done_t = audio_tr_done_by_key.get(skey_add, {}).get(c_idx)
                                                    if not _audio_digest_matches((_ad_has, _ad_sha, _at_has, _at_sha), _done_d, _done_t):
                                                        detail = "SSE output_item.added 音频载荷与已定稿通道冲突"
                                                        bad_seed = True
                                                        break
                                                    _raw_d_add = part.get("data")
                                                    _dec_d_add = (
                                                        base64.b64decode(_raw_d_add.encode("ascii"), validate=True)
                                                        if isinstance(_raw_d_add, str) and _raw_d_add
                                                        else (b"" if isinstance(_raw_d_add, str) else None)
                                                    )
                                                    _prev_dp = audio_data_prefix_by_key.get(skey_add, {}).get(c_idx)
                                                    if _prev_dp is not None and (_dec_d_add is None or not _dec_d_add.startswith(_prev_dp)):
                                                        detail = "SSE output_item.added 音频数据与快照前缀冲突"
                                                        bad_seed = True
                                                        break
                                                    _raw_t_add = part.get("transcript")
                                                    _prev_tp = audio_tr_prefix_by_key.get(skey_add, {}).get(c_idx)
                                                    if _prev_tp is not None and (not isinstance(_raw_t_add, str) or not _raw_t_add.startswith(_prev_tp)):
                                                        detail = "SSE output_item.added 转写文本与快照前缀冲突"
                                                        bad_seed = True
                                                        break
                                                    _exp_d, _exp_t = _audio_expected_digests(
                                                        c_idx,
                                                        audio_data_hash_by_key.get(skey_add, {}),
                                                        audio_data_done_by_key.get(skey_add, {}),
                                                        audio_tr_hash_by_key.get(skey_add, {}),
                                                        audio_tr_done_by_key.get(skey_add, {}),
                                                    )
                                                    if _ad_has:
                                                        if _exp_d is not None:
                                                            if _exp_d != _ad_sha:
                                                                detail = "SSE output_item.added 初始音频数据与已有增量冲突"
                                                                bad_seed = True
                                                                break
                                                        elif _dec_d_add:
                                                            audio_data_prefix_by_key.setdefault(skey_add, {})[c_idx] = _dec_d_add
                                                            audio_data_seed_by_key.setdefault(skey_add, {})[c_idx] = (False, _dec_d_add)
                                                    if _at_has:
                                                        if _exp_t is not None:
                                                            if _exp_t != _at_sha:
                                                                detail = "SSE output_item.added 初始转写文本与已有增量冲突"
                                                                bad_seed = True
                                                                break
                                                        elif isinstance(_raw_t_add, str) and _raw_t_add:
                                                            audio_tr_prefix_by_key.setdefault(skey_add, {})[c_idx] = _raw_t_add
                                                            audio_tr_seed_by_key.setdefault(skey_add, {})[c_idx] = (False, _raw_t_add)
                                        elif ev_item["type"] == "reasoning":
                                            for r_field, r_maps in (
                                                ("summary", reasoning_summary_maps),
                                                ("content", reasoning_content_maps),
                                            ):
                                                if r_field not in ev_item:
                                                    continue
                                                raw_rp = ev_item[r_field]
                                                tracked_ridxs = (
                                                    set(r_maps[0].get(skey_add, ()))
                                                    | set(r_maps[1].get(skey_add, ()))
                                                    | set(r_maps[2].get(skey_add, ()))
                                                    | set(r_maps[3].get(skey_add, ()))
                                                    | set(r_maps[4].get(skey_add, ()))
                                                )
                                                if raw_rp is None:
                                                    if tracked_ridxs:
                                                        detail = f"SSE output_item.added 以 null 清空已有 reasoning {r_field}"
                                                        bad_seed = True
                                                        break
                                                elif isinstance(raw_rp, list):
                                                    if any(r_idx >= len(raw_rp) for r_idx in tracked_ridxs):
                                                        detail = f"SSE output_item.added 截断已有 reasoning {r_field}"
                                                        bad_seed = True
                                                        break
                                                    for r_idx, rp in enumerate(raw_rp):
                                                        if not _record_reasoning_part_stream(skey_add, r_idx, "initial", rp["text"], *r_maps):
                                                            detail = f"SSE output_item.added 初始 reasoning {r_field} 冲突"
                                                            bad_seed = True
                                                            break
                                                    if bad_seed:
                                                        break
                                                elif isinstance(raw_rp, str):
                                                    if tracked_ridxs:
                                                        detail = f"SSE output_item.added 以字符串覆盖已有 reasoning {r_field}"
                                                        bad_seed = True
                                                        break
                                        elif ev_item["type"] != "message":
                                            for t_field in ("arguments", "input", "code"):
                                                if t_field not in ev_item:
                                                    continue
                                                init_v = ev_item[t_field]
                                                prev_pref = tool_prefix_by_key.get(skey_add, {}).get(t_field)
                                                existing_td = tool_deltas_by_key.get(skey_add, {}).get(t_field)
                                                existing_ts = tool_seed_by_key.get(skey_add, {}).get(t_field)
                                                if init_v is None:
                                                    if (
                                                        t_field in tool_done_by_key.get(skey_add, {})
                                                        or prev_pref is not None
                                                        or existing_td is not None
                                                        or existing_ts is not None
                                                    ):
                                                        detail = f"SSE output_item.added 以 null 清空已有 {t_field}"
                                                        bad_seed = True
                                                        break
                                                    continue
                                                if not isinstance(init_v, str):
                                                    detail = f"SSE output_item.added {t_field} 类型非法"
                                                    bad_seed = True
                                                    break
                                                if init_v != "":
                                                    if t_field in tool_done_by_key.get(skey_add, {}):
                                                        detail = f"SSE output_item.added {t_field} 出现在 done 之后"
                                                        bad_seed = True
                                                        break
                                                    if prev_pref is not None and not init_v.startswith(prev_pref):
                                                        detail = f"SSE output_item.added 初始 {t_field} 与前缀冲突"
                                                        bad_seed = True
                                                        break
                                                    tool_prefix_by_key.setdefault(skey_add, {})[t_field] = init_v
                                                    if existing_td is not None:
                                                        if "".join(existing_td) != init_v:
                                                            detail = f"SSE output_item.added 初始 {t_field} 与增量冲突"
                                                            bad_seed = True
                                                            break
                                                    elif existing_ts is not None:
                                                        if existing_ts[1] != init_v:
                                                            detail = f"SSE output_item.added 初始 {t_field} 冲突"
                                                            bad_seed = True
                                                            break
                                                    else:
                                                        tool_seed_by_key.setdefault(skey_add, {})[t_field] = (False, init_v)
                                                else:
                                                    if t_field in tool_done_by_key.get(skey_add, {}) and tool_done_by_key[skey_add][t_field] != "":
                                                        detail = f"SSE output_item.added 空 {t_field} 与终态冲突"
                                                        bad_seed = True
                                                        break
                                                    if (
                                                        (prev_pref is not None and prev_pref != "")
                                                        or (existing_td is not None and "".join(existing_td) != "")
                                                        or (existing_ts is not None and existing_ts[1] != "")
                                                    ):
                                                        detail = f"SSE output_item.added 清空已有 {t_field}"
                                                        bad_seed = True
                                                        break
                                        if bad_seed:
                                            break
                                    if _output_item_has_failure(ev_item):
                                        saw_failed_output_item = True
                                        is_inc_item = ev_item.get("status") == "incomplete" and ev_item.get("error") is None
                                        if is_inc_item:
                                            if eff_id is not None:
                                                incomplete_item_ids.add(eff_id)
                                            if eff_idx is not None:
                                                incomplete_item_indices.add(eff_idx)
                                        else:
                                            if eff_id is not None:
                                                failed_item_ids.add(eff_id)
                                            if eff_idx is not None:
                                                failed_item_indices.add(eff_idx)
                                        if eff_id is None and eff_idx is None:
                                            if len(unkeyed_pending_items) >= _MAX_TRACKED_CONTENT_PARTS:
                                                detail = "SSE 未收尾输出项数量超过上限"
                                                break
                                            unkeyed_event_seq += 1
                                            unkeyed_pending_items.append(
                                                _unkeyed_pending_spec(
                                                    ev_item,
                                                    require_status="incomplete" if is_inc_item else "failed",
                                                    seq=unkeyed_event_seq,
                                                )
                                            )
                                    else:
                                        if eff_id is not None:
                                            pending_item_ids.add(eff_id)
                                            declared_pending_item_ids.add(eff_id)
                                        elif eff_idx is not None:
                                            pending_item_indices.add(eff_idx)
                                            declared_pending_item_indices.add(eff_idx)
                                        else:
                                            saw_unkeyed_pending_item = True
                                            if len(unkeyed_pending_items) >= _MAX_TRACKED_CONTENT_PARTS:
                                                detail = "SSE 未收尾输出项数量超过上限"
                                                break
                                            unkeyed_event_seq += 1
                                            unkeyed_pending_items.append(_unkeyed_pending_spec(ev_item, seq=unkeyed_event_seq))
                                elif ev_type in _TELEMETRY_EVENTS:
                                    if any(k in event for k in _TELEMETRY_FORBIDDEN_KEYS):
                                        detail = "SSE 元数据事件不得携带输出项或增量字段"
                                        break
                                else:
                                    if ev_type in ("response.content_part.added", "response.content_part.done"):
                                        raw_part = event.get("part")
                                        if not isinstance(raw_part, dict) or not _is_non_blank_trimmed(raw_part.get("type")) or _utf8_len_exceeds(raw_part["type"]):
                                            detail = f"SSE {ev_type} 缺少合法 part"
                                            break
                                        if raw_part["type"] == "output_text":
                                            if not isinstance(raw_part.get("text"), str):
                                                detail = f"SSE {ev_type} output_text 缺少合法 text"
                                                break
                                            if "refusal" in raw_part and raw_part["refusal"] is not None and not isinstance(raw_part["refusal"], str):
                                                detail = f"SSE {ev_type} output_text refusal 非法"
                                                break
                                            if "annotations" in raw_part and not _has_valid_annotations(raw_part["annotations"]):
                                                detail = f"SSE {ev_type} output_text annotations 非法"
                                                break
                                        elif raw_part["type"] == "refusal":
                                            if not isinstance(raw_part.get("refusal"), str):
                                                detail = f"SSE {ev_type} refusal 缺少合法 refusal"
                                                break
                                            if "text" in raw_part and raw_part["text"] is not None and not isinstance(raw_part["text"], str):
                                                detail = f"SSE {ev_type} refusal text 非法"
                                                break
                                        elif raw_part["type"] == "output_audio":
                                            if "text" in raw_part and raw_part["text"] is not None and not isinstance(raw_part["text"], str):
                                                detail = f"SSE {ev_type} output_audio text 非法"
                                                break
                                            if "refusal" in raw_part and raw_part["refusal"] is not None and not isinstance(raw_part["refusal"], str):
                                                detail = f"SSE {ev_type} output_audio refusal 非法"
                                                break
                                            if "data" in raw_part and raw_part["data"] is not None and not _is_valid_base64_audio_delta(raw_part["data"]):
                                                detail = f"SSE {ev_type} output_audio data Base64 非法"
                                                break
                                            if "transcript" in raw_part and raw_part["transcript"] is not None and not isinstance(raw_part["transcript"], str):
                                                detail = f"SSE {ev_type} output_audio transcript 非法"
                                                break
                                        elif raw_part["type"] in ("reasoning_text", "summary_text"):
                                            if not isinstance(raw_part.get("text"), str):
                                                detail = f"SSE {ev_type} {raw_part['type']} 缺少合法 text"
                                                break
                                        else:
                                            if "text" in raw_part and raw_part["text"] is not None and not isinstance(raw_part["text"], str):
                                                detail = f"SSE {ev_type} part text 非法"
                                                break
                                            if "refusal" in raw_part and raw_part["refusal"] is not None and not isinstance(raw_part["refusal"], str):
                                                detail = f"SSE {ev_type} part refusal 非法"
                                                break
                                    elif ev_type in ("response.reasoning_summary_part.added", "response.reasoning_summary_part.done"):
                                        raw_part = event.get("part")
                                        if (
                                            not isinstance(raw_part, dict)
                                            or raw_part.get("type") != "summary_text"
                                            or not isinstance(raw_part.get("text"), str)
                                        ):
                                            detail = f"SSE {ev_type} 缺少合法 summary_text part"
                                            break
                                    elif ev_type == "response.output_text.annotation.added":
                                        raw_ann = event.get("annotation")
                                        raw_ann_idx = _valid_output_index(event.get("annotation_index"))
                                        if (
                                            not isinstance(raw_ann, dict)
                                            or not raw_ann
                                            or raw_ann_idx is None
                                            or raw_ann_idx >= _MAX_TRACKED_CONTENT_PARTS
                                        ):
                                            detail = "SSE output_text.annotation.added 缺少合法 annotation 或 annotation_index"
                                            break
                                    elif ev_type in (
                                        "response.output_text.delta",
                                        "response.refusal.delta",
                                        "response.audio.delta",
                                        "response.audio.transcript.delta",
                                        "response.reasoning_summary_text.delta",
                                        "response.reasoning_text.delta",
                                        "response.reasoning_summary.delta",
                                        "response.reasoning.delta",
                                        "response.function_call_arguments.delta",
                                        "response.mcp_call_arguments.delta",
                                        "response.custom_tool_call_input.delta",
                                        "response.code_interpreter_call_code.delta",
                                    ):
                                        if not isinstance(event.get("delta"), str):
                                            detail = f"SSE {ev_type} 缺少合法 delta"
                                            break
                                        if ev_type == "response.audio.delta" and not _is_valid_base64_audio_delta(event.get("delta")):
                                            detail = "SSE response.audio.delta Base64 编码非法"
                                            break
                                    elif ev_type in (
                                        "response.output_text.done",
                                        "response.reasoning_summary_text.done",
                                        "response.reasoning_text.done",
                                        "response.reasoning_summary.done",
                                        "response.reasoning.done",
                                    ):
                                        if not isinstance(event.get("text"), str):
                                            detail = f"SSE {ev_type} 缺少合法 text"
                                            break
                                    elif ev_type == "response.refusal.done":
                                        if not isinstance(event.get("refusal"), str):
                                            detail = "SSE refusal.done 缺少合法 refusal"
                                            break
                                    elif ev_type == "response.audio.transcript.done":
                                        if "transcript" in event and event["transcript"] is not None and not isinstance(event["transcript"], str):
                                            detail = "SSE audio.transcript.done transcript 非法"
                                            break
                                    elif ev_type in (
                                        "response.function_call_arguments.done",
                                        "response.mcp_call_arguments.done",
                                    ):
                                        if not isinstance(event.get("arguments"), str):
                                            detail = "SSE 工具 done 缺少合法 arguments"
                                            break
                                        if "name" in event and event["name"] is not None:
                                            raw_ev_name = event["name"]
                                            if (
                                                not isinstance(raw_ev_name, str)
                                                or _utf8_len_exceeds(raw_ev_name)
                                                or (raw_ev_name != "" and not _is_non_blank_trimmed(raw_ev_name))
                                            ):
                                                detail = "SSE 工具参数 done name 非法"
                                                break
                                    elif ev_type == "response.custom_tool_call_input.done":
                                        if not isinstance(event.get("input"), str):
                                            detail = "SSE 工具 done 缺少合法 input"
                                            break
                                    elif ev_type == "response.code_interpreter_call_code.done":
                                        if not isinstance(event.get("code"), str):
                                            detail = "SSE 工具 done 缺少合法 code"
                                            break
                                    if "content_index" in event:
                                        pre_cidx = _valid_output_index(event["content_index"])
                                        if pre_cidx is None or pre_cidx >= _MAX_TRACKED_CONTENT_PARTS:
                                            detail = "SSE 增量事件 content_index 非法"
                                            break
                                    if "summary_index" in event:
                                        pre_sidx = _valid_output_index(event["summary_index"])
                                        if pre_sidx is None or pre_sidx >= _MAX_TRACKED_CONTENT_PARTS:
                                            detail = "SSE 增量事件 summary_index 非法"
                                            break
                                    if _is_failure_sub_event(ev_type):
                                        saw_failed_output_item = True
                                    if "item" in event:
                                        detail = "SSE 增量事件不得携带 item 字段"
                                        break
                                    if "item_id" in event:
                                        raw_ev_iid = event["item_id"]
                                        if not _is_non_blank_trimmed(raw_ev_iid) or _utf8_len_exceeds(raw_ev_iid):
                                            detail = "SSE 增量事件 item_id 非法"
                                            break
                                        ev_iid = raw_ev_iid
                                    else:
                                        ev_iid = None
                                    if "output_index" in event:
                                        ev_idx = _valid_output_index(event["output_index"])
                                        if ev_idx is None:
                                            detail = "SSE 增量事件 output_index 非法"
                                            break
                                    else:
                                        ev_idx = None
                                    if ev_iid is not None or ev_idx is not None:
                                        if not _bind_output_item(
                                            ev_iid,
                                            ev_idx,
                                            _inferred_delta_item_type(ev_type, event),
                                            item_id_to_idx,
                                            idx_to_item_id,
                                            item_type_by_id,
                                            item_type_by_idx,
                                        ):
                                            detail = "SSE 增量事件身份与 output_index 或类型冲突"
                                            break
                                        eff_id = ev_iid if ev_iid is not None else (
                                            idx_to_item_id.get(ev_idx) if ev_idx is not None else None
                                        )
                                        eff_idx = ev_idx if ev_idx is not None else (
                                            item_id_to_idx.get(ev_iid) if ev_iid is not None else None
                                        )
                                        if eff_idx is not None:
                                            max_output_index = eff_idx if max_output_index is None else max(max_output_index, eff_idx)
                                        if not _migrate_stream_content_key(eff_id, eff_idx, *stream_content_maps):
                                            detail = "SSE 增量事件归属冲突"
                                            break
                                        if (
                                            (eff_id is not None and (
                                                eff_id in done_item_ids
                                                or eff_id in failed_item_ids
                                                or eff_id in incomplete_item_ids
                                                or eff_id in completed_sub_item_ids
                                            ))
                                            or (eff_idx is not None and (
                                                eff_idx in done_item_indices
                                                or eff_idx in failed_item_indices
                                                or eff_idx in incomplete_item_indices
                                                or eff_idx in completed_sub_item_indices
                                            ))
                                        ):
                                            detail = "已完成输出项后出现多余增量事件"
                                            break
                                        if "content_index" in event:
                                            ev_cidx = _valid_output_index(event["content_index"])
                                            if ev_cidx is None:
                                                detail = "SSE 增量事件 content_index 非法"
                                                break
                                        else:
                                            ev_cidx = 0
                                        if "summary_index" in event:
                                            ev_sidx = _valid_output_index(event["summary_index"])
                                            if ev_sidx is None:
                                                detail = "SSE 增量事件 summary_index 非法"
                                                break
                                        else:
                                            ev_sidx = 0
                                        skey = _canon_stream_key(eff_id, eff_idx)
                                        if skey is not None:
                                            if ev_type == "response.content_part.added":
                                                part = event["part"]
                                                ptype = part["type"]
                                                prev_pt = part_type_by_key.get(skey, {}).get(ev_cidx)
                                                if prev_pt is not None and prev_pt != ptype:
                                                    detail = "SSE content_part.added 分片类型冲突"
                                                    break
                                                part_type_by_key.setdefault(skey, {})[ev_cidx] = ptype
                                                if ptype == "output_text":
                                                    if ev_cidx in text_done_by_key.get(skey, {}) or ev_cidx in refusal_deltas_by_key.get(skey, {}) or ev_cidx in refusal_done_by_key.get(skey, {}) or ev_cidx in refusal_seed_by_key.get(skey, {}):
                                                        detail = "SSE content_part.added 文本分片状态冲突"
                                                        break
                                                    init_t = part["text"]
                                                    prev_pref = text_prefix_by_key.get(skey, {}).get(ev_cidx)
                                                    if prev_pref is not None and not init_t.startswith(prev_pref):
                                                        detail = "SSE content_part.added 文本与快照前缀冲突"
                                                        break
                                                    existing_d = text_deltas_by_key.get(skey, {}).get(ev_cidx)
                                                    existing_s = text_seed_by_key.get(skey, {}).get(ev_cidx)
                                                    if init_t != "":
                                                        text_prefix_by_key.setdefault(skey, {})[ev_cidx] = init_t
                                                        if existing_d is not None:
                                                            if "".join(existing_d) != init_t:
                                                                detail = "SSE content_part.added 初始文本与增量冲突"
                                                                break
                                                        elif existing_s is not None:
                                                            if existing_s[1] != init_t:
                                                                detail = "SSE content_part.added 初始文本冲突"
                                                                break
                                                        else:
                                                            text_seed_by_key.setdefault(skey, {})[ev_cidx] = (False, init_t)
                                                    elif (existing_d is not None and "".join(existing_d) != "") or existing_s is not None or prev_pref is not None:
                                                        detail = "SSE content_part.added 清空已有文本"
                                                        break
                                                    if not _verify_part_annotations(skey, ev_cidx, part, annotations_by_key, annotations_done_by_key, record=True):
                                                        detail = "SSE content_part.added 注解冲突或遗漏"
                                                        break
                                                elif ptype == "refusal":
                                                    if ev_cidx in refusal_done_by_key.get(skey, {}) or ev_cidx in text_deltas_by_key.get(skey, {}) or ev_cidx in text_done_by_key.get(skey, {}) or ev_cidx in text_seed_by_key.get(skey, {}):
                                                        detail = "SSE content_part.added refusal 分片状态冲突"
                                                        break
                                                    init_r = part["refusal"]
                                                    prev_pref = refusal_prefix_by_key.get(skey, {}).get(ev_cidx)
                                                    if prev_pref is not None and not init_r.startswith(prev_pref):
                                                        detail = "SSE content_part.added refusal 与快照前缀冲突"
                                                        break
                                                    existing_d = refusal_deltas_by_key.get(skey, {}).get(ev_cidx)
                                                    existing_s = refusal_seed_by_key.get(skey, {}).get(ev_cidx)
                                                    if init_r != "":
                                                        refusal_prefix_by_key.setdefault(skey, {})[ev_cidx] = init_r
                                                        if existing_d is not None:
                                                            if "".join(existing_d) != init_r:
                                                                detail = "SSE content_part.added 初始 refusal 与增量冲突"
                                                                break
                                                        elif existing_s is not None:
                                                            if existing_s[1] != init_r:
                                                                detail = "SSE content_part.added 初始 refusal 冲突"
                                                                break
                                                        else:
                                                            refusal_seed_by_key.setdefault(skey, {})[ev_cidx] = (False, init_r)
                                                    elif (existing_d is not None and "".join(existing_d) != "") or existing_s is not None or prev_pref is not None:
                                                        detail = "SSE content_part.added 清空已有 refusal"
                                                        break
                                                elif ptype == "output_audio":
                                                    if (ev_cidx, "part") in audio_done_by_key.get(skey, {}):
                                                        detail = "SSE content_part.added 出现在音频 part done 之后"
                                                        break
                                                    _ad_has, _ad_sha, _at_has, _at_sha = _audio_part_digests(part)
                                                    _done_d = audio_data_done_by_key.get(skey, {}).get(ev_cidx)
                                                    _done_t = audio_tr_done_by_key.get(skey, {}).get(ev_cidx)
                                                    if not _audio_digest_matches((_ad_has, _ad_sha, _at_has, _at_sha), _done_d, _done_t):
                                                        detail = "SSE content_part.added 音频载荷与已定稿通道冲突"
                                                        break
                                                    _raw_d_cp = part.get("data")
                                                    _dec_d_cp = (
                                                        base64.b64decode(_raw_d_cp.encode("ascii"), validate=True)
                                                        if isinstance(_raw_d_cp, str) and _raw_d_cp
                                                        else (b"" if isinstance(_raw_d_cp, str) else None)
                                                    )
                                                    _prev_dp = audio_data_prefix_by_key.get(skey, {}).get(ev_cidx)
                                                    if _prev_dp is not None and (_dec_d_cp is None or not _dec_d_cp.startswith(_prev_dp)):
                                                        detail = "SSE content_part.added 音频数据与快照前缀冲突"
                                                        break
                                                    _raw_t_cp = part.get("transcript")
                                                    _prev_tp = audio_tr_prefix_by_key.get(skey, {}).get(ev_cidx)
                                                    if _prev_tp is not None and (not isinstance(_raw_t_cp, str) or not _raw_t_cp.startswith(_prev_tp)):
                                                        detail = "SSE content_part.added 转写文本与快照前缀冲突"
                                                        break
                                                    _exp_d, _exp_t = _audio_expected_digests(
                                                        ev_cidx,
                                                        audio_data_hash_by_key.get(skey, {}),
                                                        audio_data_done_by_key.get(skey, {}),
                                                        audio_tr_hash_by_key.get(skey, {}),
                                                        audio_tr_done_by_key.get(skey, {}),
                                                    )
                                                    if _ad_has:
                                                        if _exp_d is not None:
                                                            if _exp_d != _ad_sha:
                                                                detail = "SSE content_part.added 初始音频数据与已有增量冲突"
                                                                break
                                                        elif _dec_d_cp:
                                                            audio_data_prefix_by_key.setdefault(skey, {})[ev_cidx] = _dec_d_cp
                                                            audio_data_seed_by_key.setdefault(skey, {})[ev_cidx] = (False, _dec_d_cp)
                                                    if _at_has:
                                                        if _exp_t is not None:
                                                            if _exp_t != _at_sha:
                                                                detail = "SSE content_part.added 初始转写文本与已有增量冲突"
                                                                break
                                                        elif isinstance(_raw_t_cp, str) and _raw_t_cp:
                                                            audio_tr_prefix_by_key.setdefault(skey, {})[ev_cidx] = _raw_t_cp
                                                            audio_tr_seed_by_key.setdefault(skey, {})[ev_cidx] = (False, _raw_t_cp)
                                                elif ptype == "reasoning_text":
                                                    if not _record_reasoning_part_stream(skey, ev_cidx, "initial", part["text"], *reasoning_content_maps):
                                                        detail = "SSE content_part.added reasoning_text 冲突"
                                                        break
                                                elif ptype == "summary_text":
                                                    s_idx = ev_sidx if "summary_index" in event else ev_cidx
                                                    if not _record_reasoning_part_stream(skey, s_idx, "initial", part["text"], *reasoning_summary_maps):
                                                        detail = "SSE content_part.added summary_text 冲突"
                                                        break
                                            elif ev_type == "response.content_part.done":
                                                part = event["part"]
                                                ptype = part["type"]
                                                prev_pt = part_type_by_key.get(skey, {}).get(ev_cidx)
                                                if prev_pt is not None and prev_pt != ptype:
                                                    detail = "SSE content_part.done 分片类型冲突"
                                                    break
                                                part_type_by_key.setdefault(skey, {})[ev_cidx] = ptype
                                                if ptype == "output_text":
                                                    if ev_cidx in refusal_deltas_by_key.get(skey, {}) or ev_cidx in refusal_done_by_key.get(skey, {}) or ev_cidx in refusal_seed_by_key.get(skey, {}):
                                                        detail = "SSE content_part.done 与 refusal 分片冲突"
                                                        break
                                                    raw_t = part["text"]
                                                    d_chunks = text_deltas_by_key.get(skey, {}).get(ev_cidx)
                                                    if d_chunks is not None and "".join(d_chunks) != raw_t:
                                                        detail = "SSE content_part.done 与增量文本不一致"
                                                        break
                                                    s_entry = text_seed_by_key.get(skey, {}).get(ev_cidx)
                                                    if s_entry is not None and not s_entry[0] and s_entry[1] != raw_t:
                                                        detail = "SSE content_part.done 与初始文本不一致"
                                                        break
                                                    prev_pref = text_prefix_by_key.get(skey, {}).get(ev_cidx)
                                                    if prev_pref is not None and not raw_t.startswith(prev_pref):
                                                        detail = "SSE content_part.done 与快照前缀冲突"
                                                        break
                                                    prev_t = text_done_by_key.get(skey, {}).get(ev_cidx)
                                                    if prev_t is not None and prev_t != raw_t:
                                                        detail = "SSE content_part.done 文本冲突"
                                                        break
                                                    if not _verify_part_annotations(skey, ev_cidx, part, annotations_by_key, annotations_done_by_key, record=True, freeze=True):
                                                        detail = "SSE content_part.done 注解冲突或遗漏"
                                                        break
                                                    text_done_by_key.setdefault(skey, {})[ev_cidx] = raw_t
                                                elif ptype == "refusal":
                                                    if ev_cidx in text_deltas_by_key.get(skey, {}) or ev_cidx in text_done_by_key.get(skey, {}) or ev_cidx in text_seed_by_key.get(skey, {}):
                                                        detail = "SSE content_part.done 与文本分片冲突"
                                                        break
                                                    raw_r = part["refusal"]
                                                    d_chunks = refusal_deltas_by_key.get(skey, {}).get(ev_cidx)
                                                    if d_chunks is not None and "".join(d_chunks) != raw_r:
                                                        detail = "SSE content_part.done 与增量 refusal 不一致"
                                                        break
                                                    s_entry = refusal_seed_by_key.get(skey, {}).get(ev_cidx)
                                                    if s_entry is not None and not s_entry[0] and s_entry[1] != raw_r:
                                                        detail = "SSE content_part.done 与初始 refusal 不一致"
                                                        break
                                                    prev_pref = refusal_prefix_by_key.get(skey, {}).get(ev_cidx)
                                                    if prev_pref is not None and not raw_r.startswith(prev_pref):
                                                        detail = "SSE content_part.done 与快照 refusal 前缀冲突"
                                                        break
                                                    prev_r = refusal_done_by_key.get(skey, {}).get(ev_cidx)
                                                    if prev_r is not None and prev_r != raw_r:
                                                        detail = "SSE content_part.done refusal 冲突"
                                                        break
                                                    refusal_done_by_key.setdefault(skey, {})[ev_cidx] = raw_r
                                                elif ptype == "output_audio":
                                                    open_aud = audio_open_by_key.get(skey, {})
                                                    if (ev_cidx, "audio") in open_aud or (ev_cidx, "transcript") in open_aud:
                                                        detail = "SSE output_audio content_part.done 存在未收尾的音频或转写通道"
                                                        break
                                                    _ad_has, _ad_sha, _at_has, _at_sha = _audio_part_digests(part)
                                                    _exp_d, _exp_t = _audio_expected_digests(
                                                        ev_cidx,
                                                        audio_data_hash_by_key.get(skey, {}),
                                                        audio_data_done_by_key.get(skey, {}),
                                                        audio_tr_hash_by_key.get(skey, {}),
                                                        audio_tr_done_by_key.get(skey, {}),
                                                    )
                                                    if not _audio_digest_matches((_ad_has, _ad_sha, _at_has, _at_sha), _exp_d, _exp_t):
                                                        detail = "SSE output_audio content_part.done 载荷与增量不一致"
                                                        break
                                                    _raw_d_cpd = part.get("data")
                                                    _dec_d_cpd = (
                                                        base64.b64decode(_raw_d_cpd.encode("ascii"), validate=True)
                                                        if isinstance(_raw_d_cpd, str) and _raw_d_cpd
                                                        else (b"" if isinstance(_raw_d_cpd, str) else None)
                                                    )
                                                    _prev_dp_cpd = audio_data_prefix_by_key.get(skey, {}).get(ev_cidx)
                                                    if _prev_dp_cpd is not None and (_dec_d_cpd is None or not _dec_d_cpd.startswith(_prev_dp_cpd)):
                                                        detail = "SSE output_audio content_part.done 音频数据与快照前缀冲突"
                                                        break
                                                    _sd_cpd = audio_data_seed_by_key.get(skey, {}).get(ev_cidx)
                                                    if _sd_cpd is not None and not _sd_cpd[0] and _dec_d_cpd != _sd_cpd[1]:
                                                        detail = "SSE output_audio content_part.done 音频数据与初始值冲突"
                                                        break
                                                    _raw_t_cpd = part.get("transcript")
                                                    _prev_tp_cpd = audio_tr_prefix_by_key.get(skey, {}).get(ev_cidx)
                                                    if _prev_tp_cpd is not None and (not isinstance(_raw_t_cpd, str) or not _raw_t_cpd.startswith(_prev_tp_cpd)):
                                                        detail = "SSE output_audio content_part.done 转写文本与快照前缀冲突"
                                                        break
                                                    _st_cpd = audio_tr_seed_by_key.get(skey, {}).get(ev_cidx)
                                                    if _st_cpd is not None and not _st_cpd[0] and _raw_t_cpd != _st_cpd[1]:
                                                        detail = "SSE output_audio content_part.done 转写文本与初始值冲突"
                                                        break
                                                    audio_data_done_by_key.setdefault(skey, {})[ev_cidx] = _ad_sha if _ad_has else ""
                                                    audio_tr_done_by_key.setdefault(skey, {})[ev_cidx] = _at_sha if _at_has else ""
                                                    audio_done_by_key.setdefault(skey, {})[(ev_cidx, "part")] = True
                                                elif ptype == "reasoning_text":
                                                    if not _record_reasoning_part_stream(skey, ev_cidx, "done", part["text"], *reasoning_content_maps):
                                                        detail = "SSE content_part.done reasoning_text 冲突"
                                                        break
                                                elif ptype == "summary_text":
                                                    s_idx = ev_sidx if "summary_index" in event else ev_cidx
                                                    if not _record_reasoning_part_stream(skey, s_idx, "done", part["text"], *reasoning_summary_maps):
                                                        detail = "SSE content_part.done summary_text 冲突"
                                                        break
                                            elif ev_type == "response.reasoning_summary_part.added":
                                                if not _record_reasoning_part_stream(skey, ev_sidx, "initial", event["part"]["text"], *reasoning_summary_maps):
                                                    detail = "SSE reasoning_summary_part.added 冲突"
                                                    break
                                            elif ev_type in ("response.reasoning_summary_text.delta", "response.reasoning_summary.delta"):
                                                if not _record_reasoning_part_stream(skey, ev_sidx, "delta", event["delta"], *reasoning_summary_maps):
                                                    detail = f"SSE {ev_type} 出现在 done 之后"
                                                    break
                                            elif ev_type in ("response.reasoning_summary_text.done", "response.reasoning_summary.done"):
                                                if not _record_reasoning_part_stream(skey, ev_sidx, "done", event["text"], *reasoning_summary_maps):
                                                    detail = f"SSE {ev_type} 与增量推理摘要不一致"
                                                    break
                                            elif ev_type == "response.reasoning_summary_part.done":
                                                if not _record_reasoning_part_stream(skey, ev_sidx, "done", event["part"]["text"], *reasoning_summary_maps):
                                                    detail = "SSE reasoning_summary_part.done 与推理摘要不一致"
                                                    break
                                            elif ev_type in ("response.reasoning_text.delta", "response.reasoning.delta"):
                                                if not _record_reasoning_part_stream(skey, ev_cidx, "delta", event["delta"], *reasoning_content_maps):
                                                    detail = f"SSE {ev_type} 出现在 done 之后"
                                                    break
                                            elif ev_type in ("response.reasoning_text.done", "response.reasoning.done"):
                                                if not _record_reasoning_part_stream(skey, ev_cidx, "done", event["text"], *reasoning_content_maps):
                                                    detail = f"SSE {ev_type} 与增量推理正文不一致"
                                                    break
                                            elif ev_type == "response.output_text.delta":
                                                raw_d = event.get("delta")
                                                prev_pt = part_type_by_key.get(skey, {}).get(ev_cidx)
                                                if not isinstance(raw_d, str) or ev_cidx in text_done_by_key.get(skey, {}) or (prev_pt is not None and prev_pt != "output_text"):
                                                    detail = "SSE output_text.delta 非法或出现在 done 之后"
                                                    break
                                                part_type_by_key.setdefault(skey, {})[ev_cidx] = "output_text"
                                                if ev_cidx not in text_deltas_by_key.get(skey, {}) and ev_cidx in text_seed_by_key.get(skey, {}):
                                                    text_deltas_by_key.setdefault(skey, {})[ev_cidx] = [text_seed_by_key[skey].pop(ev_cidx)[1]]
                                                text_deltas_by_key.setdefault(skey, {}).setdefault(ev_cidx, []).append(raw_d)
                                            elif ev_type == "response.output_text.done":
                                                raw_t = event.get("text")
                                                prev_pt = part_type_by_key.get(skey, {}).get(ev_cidx)
                                                if not isinstance(raw_t, str) or (prev_pt is not None and prev_pt != "output_text"):
                                                    detail = "SSE output_text.done 缺少合法 text"
                                                    break
                                                d_chunks = text_deltas_by_key.get(skey, {}).get(ev_cidx)
                                                if d_chunks is not None and "".join(d_chunks) != raw_t:
                                                    detail = "SSE output_text.done 与增量文本不一致"
                                                    break
                                                s_entry = text_seed_by_key.get(skey, {}).get(ev_cidx)
                                                if s_entry is not None and not s_entry[0] and s_entry[1] != raw_t:
                                                    detail = "SSE output_text.done 与初始文本不一致"
                                                    break
                                                prev_pref = text_prefix_by_key.get(skey, {}).get(ev_cidx)
                                                if prev_pref is not None and not raw_t.startswith(prev_pref):
                                                    detail = "SSE output_text.done 与快照前缀冲突"
                                                    break
                                                prev_t = text_done_by_key.get(skey, {}).get(ev_cidx)
                                                if prev_t is not None and prev_t != raw_t:
                                                    detail = "SSE output_text.done 文本冲突"
                                                    break
                                                part_type_by_key.setdefault(skey, {})[ev_cidx] = "output_text"
                                                text_done_by_key.setdefault(skey, {})[ev_cidx] = raw_t
                                            elif ev_type == "response.refusal.delta":
                                                raw_d = event.get("delta")
                                                prev_pt = part_type_by_key.get(skey, {}).get(ev_cidx)
                                                if not isinstance(raw_d, str) or ev_cidx in refusal_done_by_key.get(skey, {}) or (prev_pt is not None and prev_pt != "refusal"):
                                                    detail = "SSE refusal.delta 非法或出现在 done 之后"
                                                    break
                                                part_type_by_key.setdefault(skey, {})[ev_cidx] = "refusal"
                                                if ev_cidx not in refusal_deltas_by_key.get(skey, {}) and ev_cidx in refusal_seed_by_key.get(skey, {}):
                                                    refusal_deltas_by_key.setdefault(skey, {})[ev_cidx] = [refusal_seed_by_key[skey].pop(ev_cidx)[1]]
                                                refusal_deltas_by_key.setdefault(skey, {}).setdefault(ev_cidx, []).append(raw_d)
                                            elif ev_type == "response.refusal.done":
                                                raw_r = event.get("refusal")
                                                prev_pt = part_type_by_key.get(skey, {}).get(ev_cidx)
                                                if not isinstance(raw_r, str) or (prev_pt is not None and prev_pt != "refusal"):
                                                    detail = "SSE refusal.done 缺少合法 refusal"
                                                    break
                                                d_chunks = refusal_deltas_by_key.get(skey, {}).get(ev_cidx)
                                                if d_chunks is not None and "".join(d_chunks) != raw_r:
                                                    detail = "SSE refusal.done 与增量内容不一致"
                                                    break
                                                s_entry = refusal_seed_by_key.get(skey, {}).get(ev_cidx)
                                                if s_entry is not None and not s_entry[0] and s_entry[1] != raw_r:
                                                    detail = "SSE refusal.done 与初始 refusal 不一致"
                                                    break
                                                prev_pref = refusal_prefix_by_key.get(skey, {}).get(ev_cidx)
                                                if prev_pref is not None and not raw_r.startswith(prev_pref):
                                                    detail = "SSE refusal.done 与快照前缀冲突"
                                                    break
                                                prev_r = refusal_done_by_key.get(skey, {}).get(ev_cidx)
                                                if prev_r is not None and prev_r != raw_r:
                                                    detail = "SSE refusal.done 内容冲突"
                                                    break
                                                part_type_by_key.setdefault(skey, {})[ev_cidx] = "refusal"
                                                refusal_done_by_key.setdefault(skey, {})[ev_cidx] = raw_r
                                            elif ev_type == "response.output_text.annotation.added":
                                                prev_pt = part_type_by_key.get(skey, {}).get(ev_cidx)
                                                if (
                                                    (prev_pt is not None and prev_pt != "output_text")
                                                    or ev_cidx in refusal_deltas_by_key.get(skey, {})
                                                    or ev_cidx in refusal_done_by_key.get(skey, {})
                                                    or ev_cidx in refusal_seed_by_key.get(skey, {})
                                                    or ev_cidx in refusal_prefix_by_key.get(skey, {})
                                                ):
                                                    detail = "SSE output_text.annotation.added 与已有分片类型冲突"
                                                    break
                                                part_type_by_key.setdefault(skey, {})[ev_cidx] = "output_text"
                                                ann_idx = event["annotation_index"]
                                                ann_canon = _canonical_json(event["annotation"])
                                                frozen_anns = annotations_done_by_key.get(skey, {}).get(ev_cidx)
                                                if frozen_anns is not None and (ann_idx >= len(frozen_anns) or frozen_anns[ann_idx] != ann_canon):
                                                    detail = "SSE output_text.annotation.added 违反已定稿注解列表"
                                                    break
                                                ann_bucket = annotations_by_key.setdefault(skey, {})
                                                prev_ann = ann_bucket.get((ev_cidx, ann_idx))
                                                if prev_ann is not None and prev_ann != ann_canon:
                                                    detail = "SSE output_text.annotation.added 注解冲突"
                                                    break
                                                ann_bucket[(ev_cidx, ann_idx)] = ann_canon
                                            elif ev_type in (
                                                "response.audio.delta",
                                                "response.audio.done",
                                                "response.audio.transcript.delta",
                                                "response.audio.transcript.done",
                                            ):
                                                audio_cidx = ev_cidx if "content_index" in event else -1
                                                if audio_cidx >= 0:
                                                    prev_pt = part_type_by_key.get(skey, {}).get(audio_cidx)
                                                    if (
                                                        (prev_pt is not None and prev_pt != "output_audio")
                                                        or audio_cidx in text_deltas_by_key.get(skey, {})
                                                        or audio_cidx in text_done_by_key.get(skey, {})
                                                        or audio_cidx in text_seed_by_key.get(skey, {})
                                                        or audio_cidx in text_prefix_by_key.get(skey, {})
                                                        or audio_cidx in refusal_deltas_by_key.get(skey, {})
                                                        or audio_cidx in refusal_done_by_key.get(skey, {})
                                                        or audio_cidx in refusal_seed_by_key.get(skey, {})
                                                        or audio_cidx in refusal_prefix_by_key.get(skey, {})
                                                    ):
                                                        detail = "SSE audio 事件与已有分片类型冲突"
                                                        break
                                                audio_closed = audio_done_by_key.get(skey, {})
                                                if ev_type == "response.audio.delta" and (
                                                    (audio_cidx, "audio") in audio_closed
                                                    or (audio_cidx >= 0 and (audio_cidx, "part") in audio_closed)
                                                ):
                                                    detail = "SSE audio.delta 出现在 done 之后"
                                                    break
                                                if ev_type == "response.audio.transcript.delta" and (
                                                    (audio_cidx, "transcript") in audio_closed
                                                    or (audio_cidx >= 0 and (audio_cidx, "part") in audio_closed)
                                                ):
                                                    detail = "SSE audio.transcript.delta 出现在 done 之后"
                                                    break
                                                if (
                                                    ev_type in ("response.audio.done", "response.audio.transcript.done")
                                                    and audio_cidx >= 0
                                                    and (audio_cidx, "part") in audio_closed
                                                ):
                                                    detail = f"SSE {ev_type} 出现在 content_part.done 之后"
                                                    break
                                                if audio_cidx >= 0:
                                                    part_type_by_key.setdefault(skey, {})[audio_cidx] = "output_audio"
                                                if ev_type == "response.audio.delta":
                                                    if audio_cidx in audio_data_done_by_key.get(skey, {}):
                                                        detail = "SSE audio.delta 出现在已定稿音频载荷之后"
                                                        break
                                                    _raw_ad = event["delta"]
                                                    _dec_ad = base64.b64decode(_raw_ad.encode("ascii"), validate=True) if _raw_ad else b""
                                                    _ah = audio_data_hash_by_key.setdefault(skey, {}).get(audio_cidx)
                                                    if _ah is None:
                                                        _ah = _AudioHashState()
                                                        if audio_cidx in audio_data_seed_by_key.get(skey, {}):
                                                            _ah.update(audio_data_seed_by_key[skey].pop(audio_cidx)[1])
                                                        audio_data_hash_by_key[skey][audio_cidx] = _ah
                                                    _ah.update(_dec_ad)
                                                    audio_open_by_key.setdefault(skey, {})[(audio_cidx, "audio")] = True
                                                elif ev_type == "response.audio.transcript.delta":
                                                    if audio_cidx in audio_tr_done_by_key.get(skey, {}):
                                                        detail = "SSE audio.transcript.delta 出现在已定稿转写载荷之后"
                                                        break
                                                    _th = audio_tr_hash_by_key.setdefault(skey, {}).get(audio_cidx)
                                                    if _th is None:
                                                        _th = _AudioHashState()
                                                        if audio_cidx in audio_tr_seed_by_key.get(skey, {}):
                                                            _th.update(audio_tr_seed_by_key[skey].pop(audio_cidx)[1].encode("utf-8"))
                                                        audio_tr_hash_by_key[skey][audio_cidx] = _th
                                                    _th.update(event["delta"].encode("utf-8"))
                                                    audio_open_by_key.setdefault(skey, {})[(audio_cidx, "transcript")] = True
                                                elif ev_type == "response.audio.done":
                                                    open_map = audio_open_by_key.get(skey)
                                                    if open_map is not None:
                                                        open_map.pop((audio_cidx, "audio"), None)
                                                        if not open_map:
                                                            audio_open_by_key.pop(skey, None)
                                                    _ah = audio_data_hash_by_key.get(skey, {}).get(audio_cidx)
                                                    if _ah is not None:
                                                        audio_data_done_by_key.setdefault(skey, {})[audio_cidx] = _ah.hexdigest()
                                                    else:
                                                        _sd_ad = audio_data_seed_by_key.get(skey, {}).get(audio_cidx)
                                                        if _sd_ad is not None and not _sd_ad[0]:
                                                            audio_data_done_by_key.setdefault(skey, {})[audio_cidx] = hashlib.sha256(_sd_ad[1]).hexdigest()
                                                    audio_done_by_key.setdefault(skey, {})[(audio_cidx, "audio")] = True
                                                elif ev_type == "response.audio.transcript.done":
                                                    open_map = audio_open_by_key.get(skey)
                                                    if open_map is not None:
                                                        open_map.pop((audio_cidx, "transcript"), None)
                                                        if not open_map:
                                                            audio_open_by_key.pop(skey, None)
                                                    _ev_tr = event.get("transcript")
                                                    if isinstance(_ev_tr, str):
                                                        _prev_tr_p = audio_tr_prefix_by_key.get(skey, {}).get(audio_cidx)
                                                        if _prev_tr_p is not None and not _ev_tr.startswith(_prev_tr_p):
                                                            detail = "SSE audio.transcript.done 与快照转写前缀冲突"
                                                            break
                                                        _st_td = audio_tr_seed_by_key.get(skey, {}).get(audio_cidx)
                                                        if _st_td is not None and not _st_td[0] and _ev_tr != _st_td[1]:
                                                            detail = "SSE audio.transcript.done 与初始转写文本冲突"
                                                            break
                                                        _want_t = hashlib.sha256(_ev_tr.encode("utf-8")).hexdigest()
                                                        _, _prev_t = _audio_expected_digests(
                                                            audio_cidx,
                                                            {},
                                                            {},
                                                            audio_tr_hash_by_key.get(skey, {}),
                                                            audio_tr_done_by_key.get(skey, {}),
                                                        )
                                                        if _prev_t is not None and _prev_t != _want_t:
                                                            detail = "SSE audio.transcript.done 与增量转写文本不一致"
                                                            break
                                                        audio_tr_done_by_key.setdefault(skey, {})[audio_cidx] = _want_t
                                                    else:
                                                        _th = audio_tr_hash_by_key.get(skey, {}).get(audio_cidx)
                                                        if _th is not None:
                                                            audio_tr_done_by_key.setdefault(skey, {})[audio_cidx] = _th.hexdigest()
                                                        else:
                                                            _st_td = audio_tr_seed_by_key.get(skey, {}).get(audio_cidx)
                                                            if _st_td is not None and not _st_td[0]:
                                                                audio_tr_done_by_key.setdefault(skey, {})[audio_cidx] = hashlib.sha256(_st_td[1].encode("utf-8")).hexdigest()
                                                    audio_done_by_key.setdefault(skey, {})[(audio_cidx, "transcript")] = True
                                            elif ev_type in (
                                                "response.function_call_arguments.delta",
                                                "response.mcp_call_arguments.delta",
                                                "response.custom_tool_call_input.delta",
                                                "response.code_interpreter_call_code.delta",
                                            ):
                                                t_field = (
                                                    "arguments"
                                                    if ev_type.endswith("_arguments.delta")
                                                    else ("input" if ev_type.endswith("_input.delta") else "code")
                                                )
                                                raw_d = event.get("delta")
                                                if not isinstance(raw_d, str) or t_field in tool_done_by_key.get(skey, {}):
                                                    detail = "SSE 工具增量事件非法或出现在 done 之后"
                                                    break
                                                if t_field not in tool_deltas_by_key.get(skey, {}) and t_field in tool_seed_by_key.get(skey, {}):
                                                    tool_deltas_by_key.setdefault(skey, {})[t_field] = [tool_seed_by_key[skey].pop(t_field)[1]]
                                                tool_deltas_by_key.setdefault(skey, {}).setdefault(t_field, []).append(raw_d)
                                            elif ev_type in (
                                                "response.function_call_arguments.done",
                                                "response.mcp_call_arguments.done",
                                                "response.custom_tool_call_input.done",
                                                "response.code_interpreter_call_code.done",
                                            ):
                                                t_field = (
                                                    "arguments"
                                                    if ev_type.endswith("_arguments.done")
                                                    else ("input" if ev_type.endswith("_input.done") else "code")
                                                )
                                                raw_v = event.get(t_field)
                                                if not isinstance(raw_v, str):
                                                    detail = f"SSE 工具 done 缺少合法 {t_field}"
                                                    break
                                                if (
                                                    ev_type in ("response.function_call_arguments.done", "response.mcp_call_arguments.done")
                                                    and "name" in event
                                                ):
                                                    raw_name = event["name"]
                                                    if raw_name is not None and (
                                                        not isinstance(raw_name, str)
                                                        or _utf8_len_exceeds(raw_name)
                                                        or (raw_name != "" and not _is_non_blank_trimmed(raw_name))
                                                    ):
                                                        detail = "SSE 工具参数 done name 非法"
                                                        break
                                                    if not _record_and_check_tool_meta(
                                                        skey,
                                                        {"type": "function_call", "name": raw_name},
                                                        tool_meta_by_key,
                                                        require_match_complete=False,
                                                        unkeyed_done_call_ids=unkeyed_done_call_ids,
                                                        unkeyed_pending_call_ids=unkeyed_pending_call_ids,
                                                    ):
                                                        detail = "SSE 工具参数 done name 与已声明工具名冲突"
                                                        break
                                                d_chunks = tool_deltas_by_key.get(skey, {}).get(t_field)
                                                if d_chunks is not None and "".join(d_chunks) != raw_v:
                                                    detail = f"SSE 工具 done 与增量 {t_field} 不一致"
                                                    break
                                                s_entry = tool_seed_by_key.get(skey, {}).get(t_field)
                                                if s_entry is not None and not s_entry[0] and s_entry[1] != raw_v:
                                                    detail = f"SSE 工具 done 与初始 {t_field} 不一致"
                                                    break
                                                prev_pref = tool_prefix_by_key.get(skey, {}).get(t_field)
                                                if prev_pref is not None and not raw_v.startswith(prev_pref):
                                                    detail = f"SSE 工具 done 与快照 {t_field} 前缀冲突"
                                                    break
                                                prev_v = tool_done_by_key.get(skey, {}).get(t_field)
                                                if prev_v is not None and prev_v != raw_v:
                                                    detail = f"SSE 工具 done {t_field} 冲突"
                                                    break
                                                tool_done_by_key.setdefault(skey, {})[t_field] = raw_v
                                        if _is_failure_sub_event(ev_type):
                                            if isinstance(ev_type, str) and ev_type.endswith(".incomplete"):
                                                if eff_id is not None:
                                                    incomplete_item_ids.add(eff_id)
                                                    pending_item_ids.discard(eff_id)
                                                    declared_pending_item_ids.discard(eff_id)
                                                if eff_idx is not None:
                                                    incomplete_item_indices.add(eff_idx)
                                                    pending_item_indices.discard(eff_idx)
                                                    declared_pending_item_indices.discard(eff_idx)
                                            else:
                                                if eff_id is not None:
                                                    failed_item_ids.add(eff_id)
                                                    pending_item_ids.discard(eff_id)
                                                    declared_pending_item_ids.discard(eff_id)
                                                if eff_idx is not None:
                                                    failed_item_indices.add(eff_idx)
                                                    pending_item_indices.discard(eff_idx)
                                                    declared_pending_item_indices.discard(eff_idx)
                                        else:
                                            if isinstance(ev_type, str) and ev_type.endswith(".completed"):
                                                if eff_id is not None:
                                                    completed_sub_item_ids.add(eff_id)
                                                if eff_idx is not None:
                                                    completed_sub_item_indices.add(eff_idx)
                                            if eff_id is not None:
                                                pending_item_ids.add(eff_id)
                                            elif eff_idx is not None:
                                                pending_item_indices.add(eff_idx)
                                    elif ev_type in (
                                        "response.audio.delta",
                                        "response.audio.done",
                                        "response.audio.transcript.delta",
                                        "response.audio.transcript.done",
                                    ):
                                        chan = "transcript" if ".transcript." in ev_type else "audio"
                                        unkeyed_cidx = (
                                            _valid_output_index(event["content_index"])
                                            if "content_index" in event
                                            else -1
                                        )
                                        assert unkeyed_cidx is not None
                                        uk_key = (unkeyed_cidx, chan)
                                        if ev_type.endswith(".delta"):
                                            if uk_key in unkeyed_audio_done:
                                                detail = f"SSE {ev_type} 出现在 done 之后"
                                                break
                                            if chan == "audio":
                                                _raw_ad = event["delta"]
                                                _dec_ad = base64.b64decode(_raw_ad.encode("ascii"), validate=True) if _raw_ad else b""
                                                _ah = unkeyed_audio_data_hash.get(unkeyed_cidx)
                                                if _ah is None:
                                                    _ah = _AudioHashState()
                                                    unkeyed_audio_data_hash[unkeyed_cidx] = _ah
                                                _ah.update(_dec_ad)
                                            else:
                                                _th = unkeyed_audio_tr_hash.get(unkeyed_cidx)
                                                if _th is None:
                                                    _th = _AudioHashState()
                                                    unkeyed_audio_tr_hash[unkeyed_cidx] = _th
                                                _th.update(event["delta"].encode("utf-8"))
                                            unkeyed_audio_open.add(uk_key)
                                        else:
                                            unkeyed_audio_open.discard(uk_key)
                                            if chan == "audio":
                                                _ah = unkeyed_audio_data_hash.get(unkeyed_cidx)
                                                if _ah is not None:
                                                    unkeyed_audio_data_done[unkeyed_cidx] = _ah.hexdigest()
                                            else:
                                                _ev_tr = event.get("transcript")
                                                if isinstance(_ev_tr, str):
                                                    _want_t = hashlib.sha256(_ev_tr.encode("utf-8")).hexdigest()
                                                    _, _prev_t = _audio_expected_digests(
                                                        unkeyed_cidx,
                                                        {},
                                                        {},
                                                        unkeyed_audio_tr_hash,
                                                        unkeyed_audio_tr_done,
                                                    )
                                                    if _prev_t is not None and _prev_t != _want_t:
                                                        detail = "SSE audio.transcript.done 与增量转写文本不一致"
                                                        break
                                                    unkeyed_audio_tr_done[unkeyed_cidx] = _want_t
                                                else:
                                                    _th = unkeyed_audio_tr_hash.get(unkeyed_cidx)
                                                    if _th is not None:
                                                        unkeyed_audio_tr_done[unkeyed_cidx] = _th.hexdigest()
                                            unkeyed_audio_done.add(uk_key)
                                    elif ev_type not in _RESPONSE_LIFECYCLE_EVENTS:
                                        saw_unkeyed_pending_item = True
                                        uk_cidx = _valid_output_index(event["content_index"]) if "content_index" in event else None
                                        uk_sidx = _valid_output_index(event["summary_index"]) if "summary_index" in event else None
                                        uk_aidx = _valid_output_index(event["annotation_index"]) if "annotation_index" in event else None
                                        if (
                                            len(unkeyed_done_sub_reqs)
                                            + len(unkeyed_sub_prefix_reqs)
                                            + len(unkeyed_delta_open)
                                            >= _MAX_TRACKED_CONTENT_PARTS
                                        ):
                                            detail = "SSE 无键子事件跟踪数量超过上限"
                                            break
                                        if ev_type == "response.output_text.delta":
                                            unkeyed_delta_open.setdefault(("output_text", uk_cidx), []).append(event["delta"])
                                        elif ev_type == "response.output_text.done":
                                            open_d = unkeyed_delta_open.pop(("output_text", uk_cidx), None)
                                            if open_d is not None and "".join(open_d) != event["text"]:
                                                detail = "SSE output_text.done 与增量文本不一致"
                                                break
                                            unkeyed_done_sub_reqs.append(
                                                {"kind": "part_exact", "part_type": "output_text", "field": "text", "cidx": uk_cidx, "value": event["text"]}
                                            )
                                        elif ev_type == "response.refusal.delta":
                                            unkeyed_delta_open.setdefault(("refusal", uk_cidx), []).append(event["delta"])
                                        elif ev_type == "response.refusal.done":
                                            open_d = unkeyed_delta_open.pop(("refusal", uk_cidx), None)
                                            if open_d is not None and "".join(open_d) != event["refusal"]:
                                                detail = "SSE refusal.done 与增量内容不一致"
                                                break
                                            unkeyed_done_sub_reqs.append(
                                                {"kind": "part_exact", "part_type": "refusal", "field": "refusal", "cidx": uk_cidx, "value": event["refusal"]}
                                            )
                                        elif ev_type == "response.output_text.annotation.added":
                                            unkeyed_done_sub_reqs.append(
                                                {"kind": "annotation", "cidx": uk_cidx, "aidx": uk_aidx, "value": _canonical_json(event["annotation"])}
                                            )
                                        elif ev_type in ("response.content_part.added", "response.content_part.done"):
                                            uk_part = event["part"]
                                            uk_ptype = uk_part["type"]
                                            uk_is_done = ev_type == "response.content_part.done"
                                            uk_target = unkeyed_done_sub_reqs if uk_is_done else unkeyed_sub_prefix_reqs
                                            if uk_ptype == "output_text":
                                                if uk_is_done:
                                                    open_d = unkeyed_delta_open.pop(("output_text", uk_cidx), None)
                                                    if open_d is not None and "".join(open_d) != uk_part["text"]:
                                                        detail = "SSE content_part.done 文本与增量不一致"
                                                        break
                                                uk_req: dict = {
                                                    "kind": "part_exact" if uk_is_done else "part_prefix",
                                                    "part_type": "output_text",
                                                    "field": "text",
                                                    "cidx": uk_cidx,
                                                    "value": uk_part["text"],
                                                }
                                                if isinstance(uk_part.get("annotations"), list) and (uk_is_done or uk_part["annotations"]):
                                                    uk_req["annotations"] = [_canonical_json(a) for a in uk_part["annotations"]]
                                                uk_target.append(uk_req)
                                            elif uk_ptype == "refusal":
                                                if uk_is_done:
                                                    open_d = unkeyed_delta_open.pop(("refusal", uk_cidx), None)
                                                    if open_d is not None and "".join(open_d) != uk_part["refusal"]:
                                                        detail = "SSE content_part.done refusal 与增量不一致"
                                                        break
                                                uk_target.append(
                                                    {
                                                        "kind": "part_exact" if uk_is_done else "part_prefix",
                                                        "part_type": "refusal",
                                                        "field": "refusal",
                                                        "cidx": uk_cidx,
                                                        "value": uk_part["refusal"],
                                                    }
                                                )
                                            elif uk_ptype == "output_audio":
                                                uk_areq: dict = {
                                                    "kind": "part_exact" if uk_is_done else "part_prefix",
                                                    "part_type": "output_audio",
                                                    "cidx": uk_cidx,
                                                }
                                                if isinstance(uk_part.get("transcript"), str) and (uk_is_done or uk_part["transcript"] != ""):
                                                    uk_areq["transcript"] = uk_part["transcript"]
                                                if isinstance(uk_part.get("data"), str) and (uk_is_done or uk_part["data"] != ""):
                                                    uk_areq["data_bytes"] = base64.b64decode(uk_part["data"].encode("ascii"), validate=True)
                                                uk_target.append(uk_areq)
                                            elif uk_ptype == "reasoning_text":
                                                if uk_is_done:
                                                    open_d = unkeyed_delta_open.pop(("reasoning_content", uk_cidx), None)
                                                    if open_d is not None and "".join(open_d) != uk_part["text"]:
                                                        detail = "SSE content_part.done reasoning_text 冲突"
                                                        break
                                                uk_target.append(
                                                    {
                                                        "kind": "reasoning_exact" if uk_is_done else "reasoning_prefix",
                                                        "r_field": "content",
                                                        "r_type": "reasoning_text",
                                                        "ridx": uk_cidx,
                                                        "value": uk_part["text"],
                                                    }
                                                )
                                            elif uk_ptype == "summary_text":
                                                uk_rs_idx = uk_sidx if "summary_index" in event else uk_cidx
                                                if uk_is_done:
                                                    open_d = unkeyed_delta_open.pop(("reasoning_summary", uk_rs_idx), None)
                                                    if open_d is not None and "".join(open_d) != uk_part["text"]:
                                                        detail = "SSE content_part.done summary_text 冲突"
                                                        break
                                                uk_target.append(
                                                    {
                                                        "kind": "reasoning_exact" if uk_is_done else "reasoning_prefix",
                                                        "r_field": "summary",
                                                        "r_type": "summary_text",
                                                        "ridx": uk_rs_idx,
                                                        "value": uk_part["text"],
                                                    }
                                                )
                                        elif ev_type in ("response.reasoning_summary_text.delta", "response.reasoning_summary.delta"):
                                            unkeyed_delta_open.setdefault(("reasoning_summary", uk_sidx), []).append(event["delta"])
                                        elif ev_type in (
                                            "response.reasoning_summary_text.done",
                                            "response.reasoning_summary.done",
                                            "response.reasoning_summary_part.done",
                                        ):
                                            uk_rval = event["part"]["text"] if ev_type == "response.reasoning_summary_part.done" else event["text"]
                                            open_d = unkeyed_delta_open.pop(("reasoning_summary", uk_sidx), None)
                                            if open_d is not None and "".join(open_d) != uk_rval:
                                                detail = f"SSE {ev_type} 与增量推理摘要不一致"
                                                break
                                            unkeyed_done_sub_reqs.append(
                                                {"kind": "reasoning_exact", "r_field": "summary", "r_type": "summary_text", "ridx": uk_sidx, "value": uk_rval}
                                            )
                                        elif ev_type == "response.reasoning_summary_part.added":
                                            unkeyed_sub_prefix_reqs.append(
                                                {"kind": "reasoning_prefix", "r_field": "summary", "r_type": "summary_text", "ridx": uk_sidx, "value": event["part"]["text"]}
                                            )
                                        elif ev_type in ("response.reasoning_text.delta", "response.reasoning.delta"):
                                            unkeyed_delta_open.setdefault(("reasoning_content", uk_cidx), []).append(event["delta"])
                                        elif ev_type in ("response.reasoning_text.done", "response.reasoning.done"):
                                            open_d = unkeyed_delta_open.pop(("reasoning_content", uk_cidx), None)
                                            if open_d is not None and "".join(open_d) != event["text"]:
                                                detail = f"SSE {ev_type} 与增量推理正文不一致"
                                                break
                                            unkeyed_done_sub_reqs.append(
                                                {"kind": "reasoning_exact", "r_field": "content", "r_type": "reasoning_text", "ridx": uk_cidx, "value": event["text"]}
                                            )
                                        elif ev_type in (
                                            "response.function_call_arguments.delta",
                                            "response.mcp_call_arguments.delta",
                                            "response.custom_tool_call_input.delta",
                                            "response.code_interpreter_call_code.delta",
                                        ):
                                            uk_ttype = _inferred_delta_item_type(ev_type, event) or ""
                                            uk_tfield = (
                                                "input"
                                                if ev_type == "response.custom_tool_call_input.delta"
                                                else "code"
                                                if ev_type == "response.code_interpreter_call_code.delta"
                                                else "arguments"
                                            )
                                            unkeyed_delta_open.setdefault((f"tool:{uk_ttype}:{uk_tfield}", None), []).append(event["delta"])
                                        elif ev_type in (
                                            "response.function_call_arguments.done",
                                            "response.mcp_call_arguments.done",
                                            "response.custom_tool_call_input.done",
                                            "response.code_interpreter_call_code.done",
                                        ):
                                            uk_ttype = _inferred_delta_item_type(ev_type, event) or ""
                                            uk_tfield = (
                                                "input"
                                                if ev_type == "response.custom_tool_call_input.done"
                                                else "code"
                                                if ev_type == "response.code_interpreter_call_code.done"
                                                else "arguments"
                                            )
                                            uk_tval = event[uk_tfield]
                                            uk_tname = None
                                            if ev_type == "response.function_call_arguments.done" and "name" in event:
                                                raw_uk_name = event["name"]
                                                if raw_uk_name is not None and (
                                                    not isinstance(raw_uk_name, str)
                                                    or _utf8_len_exceeds(raw_uk_name)
                                                    or (raw_uk_name != "" and not _is_non_blank_trimmed(raw_uk_name))
                                                ):
                                                    detail = "SSE 工具参数 done name 非法"
                                                    break
                                                if isinstance(raw_uk_name, str) and raw_uk_name != "":
                                                    uk_tname = raw_uk_name
                                            open_d = unkeyed_delta_open.pop((f"tool:{uk_ttype}:{uk_tfield}", None), None)
                                            if open_d is not None and "".join(open_d) != uk_tval:
                                                detail = f"SSE 工具 done 与增量 {uk_tfield} 不一致"
                                                break
                                            unkeyed_done_sub_reqs.append(
                                                {"kind": "tool_exact", "item_type": uk_ttype, "field": uk_tfield, "value": uk_tval, "name": uk_tname}
                                            )
                                        inferred_uk_type = _inferred_delta_item_type(ev_type, event)
                                        if not any(
                                            s.get("type") in (None, inferred_uk_type) for s in unkeyed_pending_items
                                        ):
                                            if len(unkeyed_pending_items) >= _MAX_TRACKED_CONTENT_PARTS:
                                                detail = "SSE 未收尾输出项数量超过上限"
                                                break
                                            inferred_uk_role = (
                                                "assistant"
                                                if inferred_uk_type == "message"
                                                and ev_type in (
                                                    "response.output_text.delta",
                                                    "response.output_text.done",
                                                    "response.output_text.annotation.added",
                                                    "response.refusal.delta",
                                                    "response.refusal.done",
                                                    "response.content_part.added",
                                                    "response.content_part.done",
                                                )
                                                else None
                                            )
                                            unkeyed_event_seq += 1
                                            unkeyed_pending_items.append(
                                                {"type": inferred_uk_type, "role": inferred_uk_role, "seq": unkeyed_event_seq}
                                            )
                                if ev_type == "response.created":
                                    if lifecycle_phase != 0:
                                        detail = "SSE 流 response.created 顺序非法或重复"
                                        break
                                    ev_status_created = inner.get("status")
                                    if ev_status_created == "in_progress":
                                        lifecycle_phase = 3
                                    elif ev_status_created == "queued":
                                        lifecycle_phase = 2
                                    else:
                                        lifecycle_phase = 1
                                elif ev_type == "response.queued":
                                    if lifecycle_phase > 2:
                                        detail = "SSE 流 response.queued 顺序非法"
                                        break
                                    lifecycle_phase = 2
                                elif ev_type == "response.in_progress":
                                    lifecycle_phase = 3
                                elif ev_type not in _TELEMETRY_EVENTS:
                                    if inner.get("status") == "queued":
                                        detail = "输出阶段事件不得回退 response.status 为 queued"
                                        break
                                    lifecycle_phase = 3
                                if isinstance(raw_inner, dict) and "output" in raw_inner:
                                    if ev_type not in _RESPONSE_LIFECYCLE_EVENTS:
                                        detail = "非生命周期事件不得携带 response.output 快照"
                                        break
                                    if not isinstance(raw_inner["output"], list):
                                        detail = "SSE 响应快照 output 须为数组"
                                        break
                                    if raw_inner["output"] and lifecycle_phase < 3:
                                        lifecycle_phase = 3
                                    bad_snap = False
                                    prev_done_ids = set(done_item_ids)
                                    prev_done_indices = set(done_item_indices)
                                    prev_pending_ids = set(pending_item_ids)
                                    prev_pending_indices = set(pending_item_indices)
                                    prev_finalized_ids = set(finalized_item_ids)
                                    prev_finalized_indices = set(finalized_item_indices)
                                    prev_req_final_ids = prev_finalized_ids | set(failed_item_ids) | set(incomplete_item_ids)
                                    prev_req_final_indices = (
                                        prev_finalized_indices | set(failed_item_indices) | set(incomplete_item_indices)
                                    )
                                    snap_seen_ids: set[str] = set()
                                    snap_seen_indices: set[int] = set()
                                    snap_seen_final_ids: set[str] = set()
                                    snap_seen_final_indices: set[int] = set()
                                    snap_seen_comp_sub_ids: set[str] = set()
                                    snap_seen_comp_sub_indices: set[int] = set()
                                    snap_unmatched_items: list[tuple[int, str | None, dict]] = []
                                    for pos, it in enumerate(raw_inner["output"]):
                                        if _output_item_has_invalid_structure(it):
                                            detail = "SSE 输出项结构非法"
                                            bad_snap = True
                                            break
                                        assert isinstance(it, dict)
                                        iid = _valid_item_id(it)
                                        if not _bind_output_item(
                                            iid,
                                            pos,
                                            it["type"],
                                            item_id_to_idx,
                                            idx_to_item_id,
                                            item_type_by_id,
                                            item_type_by_idx,
                                        ):
                                            detail = "SSE 输出项身份或类型冲突"
                                            bad_snap = True
                                            break
                                        eff_id = iid if iid is not None else idx_to_item_id.get(pos)
                                        max_output_index = pos if max_output_index is None else max(max_output_index, pos)
                                        if eff_id is not None:
                                            snap_seen_ids.add(eff_id)
                                        snap_seen_indices.add(pos)
                                        if not _migrate_stream_content_key(eff_id, pos, *stream_content_maps):
                                            detail = "非终态快照输出项增量归属冲突"
                                            bad_snap = True
                                            break
                                        already_done = (eff_id is not None and eff_id in prev_done_ids) or (
                                            pos in prev_done_indices
                                        )
                                        already_finalized = (
                                            eff_id is not None and eff_id in prev_finalized_ids
                                        ) or (pos in prev_finalized_indices)
                                        already_comp_sub_snap = (
                                            eff_id is not None and eff_id in completed_sub_item_ids
                                        ) or (pos in completed_sub_item_indices)
                                        already_pending_snap = (
                                            eff_id is not None and eff_id in prev_pending_ids
                                        ) or (pos in prev_pending_indices)
                                        skey_snap = _canon_stream_key(eff_id, pos)
                                        if not _record_and_check_tool_meta(
                                            skey_snap,
                                            it,
                                            tool_meta_by_key,
                                            require_match_complete=(it.get("status") == "completed"),
                                            unkeyed_done_call_ids=unkeyed_done_call_ids,
                                            unkeyed_pending_call_ids=unkeyed_pending_call_ids,
                                            allow_unkeyed_done_promote=not (
                                                already_finalized or already_comp_sub_snap or already_pending_snap
                                            ),
                                        ):
                                            detail = "非终态快照工具元数据冲突"
                                            bad_snap = True
                                            break
                                        if not _record_and_check_message_phase(
                                            skey_snap,
                                            it,
                                            message_kind_by_key,
                                            is_done=(it.get("status") in ("completed", "incomplete")),
                                        ):
                                            detail = "非终态快照消息 phase 冲突"
                                            bad_snap = True
                                            break
                                        if not _item_matches_streamed_content(
                                            skey_snap,
                                            it,
                                            text_deltas_by_key,
                                            text_done_by_key,
                                            refusal_deltas_by_key,
                                            refusal_done_by_key,
                                            tool_deltas_by_key,
                                            tool_done_by_key,
                                            part_type_by_key,
                                            text_prefix_by_key,
                                            refusal_prefix_by_key,
                                            tool_prefix_by_key,
                                            text_seed_by_key,
                                            refusal_seed_by_key,
                                            tool_seed_by_key,
                                            annotations_by_key,
                                            annotations_done_by_key,
                                            reasoning_summary_maps,
                                            reasoning_content_maps,
                                            audio_open_by_key=audio_open_by_key,
                                            audio_done_by_key=audio_done_by_key,
                                            audio_payload_maps=audio_payload_maps,
                                            allow_snapshot_growth=(not already_finalized and it.get("status") != "completed"),
                                        ):
                                            detail = "非终态快照输出项与流式增量不一致"
                                            bad_snap = True
                                            break
                                        if not already_done and it.get("status") != "completed":
                                            if it.get("type") == "reasoning" and skey_snap is not None:
                                                for r_field, r_maps in (
                                                    ("summary", reasoning_summary_maps),
                                                    ("content", reasoning_content_maps),
                                                ):
                                                    raw_rp = it.get(r_field)
                                                    if isinstance(raw_rp, list):
                                                        for r_idx, rp in enumerate(raw_rp):
                                                            if not _record_reasoning_part_stream(skey_snap, r_idx, "snapshot", rp["text"], *r_maps):
                                                                detail = f"非终态快照 reasoning {r_field} 前缀回退或冲突"
                                                                bad_snap = True
                                                                break
                                                    if bad_snap:
                                                        break
                                                if bad_snap:
                                                    break
                                            if not _record_snapshot_prefixes(
                                                skey_snap,
                                                it,
                                                part_type_by_key,
                                                text_prefix_by_key,
                                                text_seed_by_key,
                                                refusal_prefix_by_key,
                                                refusal_seed_by_key,
                                                tool_prefix_by_key,
                                                tool_seed_by_key,
                                                text_deltas_by_key,
                                                refusal_deltas_by_key,
                                                tool_deltas_by_key,
                                                audio_payload_maps=audio_payload_maps,
                                            ):
                                                detail = "非终态快照输出项前缀回退或冲突"
                                                bad_snap = True
                                                break
                                        already_comp_sub = (
                                            eff_id is not None and eff_id in completed_sub_item_ids
                                        ) or (pos in completed_sub_item_indices)
                                        already_failed = (eff_id is not None and eff_id in failed_item_ids) or (
                                            pos in failed_item_indices
                                        )
                                        already_incomplete = (
                                            eff_id is not None and eff_id in incomplete_item_ids
                                        ) or (pos in incomplete_item_indices)
                                        if (already_done or already_comp_sub) and _output_item_has_failure(
                                            it, require_completed=True
                                        ):
                                            detail = "已完成输出项状态回退"
                                            bad_snap = True
                                            break
                                        if (
                                            already_failed
                                            and it.get("status") not in ("failed", "cancelled", "canceled")
                                            and it.get("error") is None
                                        ):
                                            detail = "已失败输出项状态冲突"
                                            bad_snap = True
                                            break
                                        if already_incomplete and (
                                            it.get("status") != "incomplete" or it.get("error") is not None
                                        ):
                                            detail = "未完成输出项状态冲突"
                                            bad_snap = True
                                            break
                                        if already_finalized and not _record_and_check_finalized_fp(
                                            eff_id,
                                            pos,
                                            it,
                                            finalized_fp_by_id,
                                            finalized_fp_by_idx,
                                        ):
                                            detail = "非终态快照与先前终态内容冲突"
                                            bad_snap = True
                                            break
                                        if already_comp_sub:
                                            if eff_id is not None:
                                                snap_seen_comp_sub_ids.add(eff_id)
                                            snap_seen_comp_sub_indices.add(pos)
                                        in_prev_req = (
                                            already_finalized or already_failed or already_incomplete
                                        )
                                        already_pending_snap = (
                                            eff_id is not None and eff_id in prev_pending_ids
                                        ) or (pos in prev_pending_indices)
                                        if in_prev_req:
                                            if eff_id is not None:
                                                snap_seen_final_ids.add(eff_id)
                                            snap_seen_final_indices.add(pos)
                                        elif not already_comp_sub and not already_pending_snap:
                                            snap_unmatched_items.append((pos, eff_id, it))
                                        if _output_item_has_failure(it):
                                            saw_failed_output_item = True
                                            if eff_id is not None:
                                                pending_item_ids.discard(eff_id)
                                                declared_pending_item_ids.discard(eff_id)
                                            pending_item_indices.discard(pos)
                                            declared_pending_item_indices.discard(pos)
                                            if it.get("status") == "incomplete" and it.get("error") is None:
                                                if eff_id is not None:
                                                    incomplete_item_ids.add(eff_id)
                                                incomplete_item_indices.add(pos)
                                            else:
                                                if eff_id is not None:
                                                    failed_item_ids.add(eff_id)
                                                failed_item_indices.add(pos)
                                        elif it.get("status") == "completed":
                                            if not _record_and_check_finalized_fp(
                                                eff_id,
                                                pos,
                                                it,
                                                finalized_fp_by_id,
                                                finalized_fp_by_idx,
                                            ):
                                                detail = "非终态快照已完成输出项内容冲突"
                                                bad_snap = True
                                                break
                                            if eff_id is not None:
                                                done_item_ids.add(eff_id)
                                                finalized_item_ids.add(eff_id)
                                                pending_item_ids.discard(eff_id)
                                                declared_pending_item_ids.discard(eff_id)
                                            done_item_indices.add(pos)
                                            finalized_item_indices.add(pos)
                                            pending_item_indices.discard(pos)
                                            declared_pending_item_indices.discard(pos)
                                        elif not already_done:
                                            if eff_id is not None:
                                                pending_item_ids.add(eff_id)
                                                declared_pending_item_ids.add(eff_id)
                                            else:
                                                pending_item_indices.add(pos)
                                                declared_pending_item_indices.add(pos)
                                    if not bad_snap:
                                        for pid in prev_pending_ids:
                                            b_idx = item_id_to_idx.get(pid)
                                            if pid not in snap_seen_ids and (b_idx is None or b_idx not in snap_seen_indices):
                                                detail = "非终态响应快照遗漏进行中输出项"
                                                bad_snap = True
                                                break
                                    if not bad_snap:
                                        for pidx in prev_pending_indices:
                                            b_id = idx_to_item_id.get(pidx)
                                            if pidx not in snap_seen_indices and (b_id is None or b_id not in snap_seen_ids):
                                                detail = "非终态响应快照遗漏进行中输出项"
                                                bad_snap = True
                                                break
                                    if not bad_snap:
                                        promoted = _snapshot_covers_done_items(
                                            prev_req_final_ids,
                                            prev_req_final_indices,
                                            completed_sub_item_ids,
                                            completed_sub_item_indices,
                                            unkeyed_finalized_items,
                                            snap_seen_final_ids,
                                            snap_seen_final_indices,
                                            snap_seen_comp_sub_ids,
                                            snap_seen_comp_sub_indices,
                                            snap_unmatched_items,
                                            item_id_to_idx,
                                            idx_to_item_id,
                                        )
                                        if promoted is None:
                                            detail = "非终态响应快照遗漏已完成输出项"
                                            bad_snap = True
                                        elif promoted:
                                            for p_pos, p_id in promoted:
                                                p_item = raw_inner["output"][p_pos]
                                                _record_and_check_finalized_fp(
                                                    p_id,
                                                    p_pos,
                                                    p_item,
                                                    finalized_fp_by_id,
                                                    finalized_fp_by_idx,
                                                )
                                                finalized_item_indices.add(p_pos)
                                                pending_item_indices.discard(p_pos)
                                                declared_pending_item_indices.discard(p_pos)
                                                if p_id is not None:
                                                    finalized_item_ids.add(p_id)
                                                    pending_item_ids.discard(p_id)
                                                    declared_pending_item_ids.discard(p_id)
                                                if not _output_item_has_failure(p_item, require_completed=True):
                                                    done_item_indices.add(p_pos)
                                                    if p_id is not None:
                                                        done_item_ids.add(p_id)
                                    snap_promoted_seq = (
                                        {p_pos: d_seq for (p_pos, _), d_seq in zip(promoted or (), unkeyed_finalized_seqs)}
                                        if not bad_snap
                                        else {}
                                    )
                                    if not bad_snap and promoted:
                                        unkeyed_finalized_items.clear()
                                        unkeyed_finalized_seqs.clear()
                                        unkeyed_done_call_ids.clear()
                                    if not bad_snap and unkeyed_pending_items:
                                        if _match_unkeyed_pending_items(
                                            unkeyed_pending_items,
                                            snap_unmatched_items,
                                            promoted_seq_by_pos=snap_promoted_seq,
                                        ) is None:
                                            detail = "非终态响应快照遗漏进行中输出项"
                                            bad_snap = True
                                        else:
                                            unkeyed_pending_items.clear()
                                    if not bad_snap and (unkeyed_done_sub_reqs or unkeyed_sub_prefix_reqs or unkeyed_delta_open):
                                        snap_sub_cands = list(snap_unmatched_items)
                                        snap_sub_seen_pos = {p_pos for p_pos, _, _ in snap_sub_cands}
                                        for pos, it in enumerate(raw_inner["output"]):
                                            if pos in snap_sub_seen_pos:
                                                continue
                                            iid_s = _valid_item_id(it)
                                            eff_id_s = iid_s if iid_s is not None else idx_to_item_id.get(pos)
                                            if pos in unkeyed_sub_bound_indices or (
                                                eff_id_s is not None and eff_id_s in unkeyed_sub_bound_ids
                                            ):
                                                snap_sub_cands.append((pos, eff_id_s, it))
                                        matched_sub = _unkeyed_sub_payloads_satisfied(
                                            snap_sub_cands,
                                            unkeyed_done_sub_reqs,
                                            unkeyed_sub_prefix_reqs,
                                            unkeyed_delta_open,
                                        )
                                        if matched_sub is None:
                                            detail = "非终态响应快照与无键已定稿或增量内容不一致"
                                            bad_snap = True
                                        else:
                                            for m_pos, m_id in matched_sub:
                                                unkeyed_sub_bound_indices.add(m_pos)
                                                if m_id is not None:
                                                    unkeyed_sub_bound_ids.add(m_id)
                                    if not bad_snap and not _unkeyed_snapshot_audio_satisfied(
                                        raw_inner["output"],
                                        unkeyed_audio_open,
                                        unkeyed_audio_done,
                                        unkeyed_audio_data_hash,
                                        unkeyed_audio_data_done,
                                        unkeyed_audio_tr_hash,
                                        unkeyed_audio_tr_done,
                                        include_open=True,
                                    ):
                                        detail = "非终态响应快照缺少或矛盾于无键音频载荷"
                                        bad_snap = True
                                    if bad_snap:
                                        break
                                if ev_type in ("response.created", "response.queued", "response.in_progress") and not isinstance(raw_inner, dict):
                                    detail = "SSE 生命周期事件缺少合法 response 对象"
                                    break
                                ev_status = inner.get("status")
                                if ev_status is not None and (
                                    ev_status not in ("in_progress", "queued")
                                    or (ev_type == "response.queued" and ev_status != "queued")
                                    or (ev_type == "response.in_progress" and ev_status != "in_progress")
                                ):
                                    detail = "非终态事件携带非法状态"
                                    break
                        elif ev_name is not None:
                            detail = "SSE 存在无数据事件头"
                            break
                        continue
                    if line == "event" or line.startswith("event:"):
                        val = "" if line == "event" else line[6:]
                        if val.startswith(" "):
                            val = val[1:]
                        event_name = val
                    elif line == "data" or line.startswith("data:"):
                        val = "" if line == "data" else line[5:]
                        if val.startswith(" "):
                            val = val[1:]
                        event_data_bytes += len(val.encode("utf-8")) + (1 if data_lines else 0)
                        if event_data_bytes > MAX_SSE_EVENT_BYTES:
                            detail = "SSE 单事件超过大小上限"
                            data_lines = []
                            event_data_bytes = 0
                            break
                        data_lines.append(val)
                    elif line in ("id", "retry") or line.startswith((":", "id:", "retry:")) or _is_valid_sse_extension_field(line):
                        continue
                    else:
                        detail = "SSE 存在非法非协议行"
                        break
            except _SSEReadLimitError as limit_err:
                detail = str(limit_err)
                data_lines = []
                event_name = None
            if data_lines:
                trailing = "\n".join(data_lines).strip(" \t\r\n")
                if (trailing and (trailing != "[DONE]" or terminal is None)) or event_name is not None:
                    detail = "流尾存在未闭合 SSE 事件"
            elif event_name is not None:
                detail = "流尾存在未闭合 SSE 事件头"
            if deadline.work_left() <= 0:
                detail = "总时限内流未收尾"
            # 事件名成功还不够：须 HTTP 200、唯一合法的 text/event-stream Content-Type、存在合法 response 对象且 status 与终态事件一致，且 error/message 均须为 null/缺省。
            ok = (response.status == 200 and is_sse_content_type and detail is None and has_response_dict and (
                (terminal == "response.completed" and status == "completed")
                or (terminal == "response.incomplete" and status == "incomplete")
            ))
            text = (
                detail
                if isinstance(detail, str)
                else json.dumps(
                    detail,
                    ensure_ascii=False,
                    default=lambda o: o.raw if isinstance(o, _ExactJSONNumber) else str(o),
                )
                if detail is not None
                else ""
            )
            return {"http_status": response.status, "terminal": terminal, "status": status, "ok": ok,
                    "error": None if ok else _error_info(text)}
    except _HTTPStatusFramingError as error:
        return {
            "http_status": error.code,
            "terminal": None,
            "ok": False,
            "error": {
                "class": "http_error_body_protocol_error",
                "length": 0,
                "exception": error.exc_name,
                "errno": error.errno,
            },
        }
    except urllib.error.HTTPError as error:
        try:
            err_body, body_err = _read_bounded_error_body(error, deadline=deadline, max_bytes=MAX_HTTP_ERROR_BYTES)
        finally:
            try:
                error.close()
            except Exception:
                pass
        return {
            "http_status": error.code,
            "terminal": None,
            "ok": False,
            "error": _error_info(err_body.decode("utf-8", "replace")) if body_err is None and err_body is not None else body_err,
        }
    except Exception as error:  # 连接、协议等任何异常都只记类型与 errno，不带异常原文
        reason = getattr(error, "reason", None)
        return {"http_status": None, "terminal": None, "ok": False,
                "error": {"exception": type(error).__name__, "errno": getattr(reason, "errno", getattr(error, "errno", None))}}
    finally:
        _HTTP_CALL_STATE.deadline = prev_deadline
        _HTTP_CALL_STATE.on_final_status = prev_cb


# -I 不把脚本目录放入 sys.path；按当前脚本的相邻路径加载唯一解析实现。
_LOG_READER = Path(__file__).with_name("_review_preflight_log.py")
_log_spec = importlib.util.spec_from_file_location("_review_preflight_log", _LOG_READER)
_log_module = importlib.util.module_from_spec(_log_spec)
_log_spec.loader.exec_module(_log_module)
route_from_log = _log_module.route_from_log


def docker_command(context: str | None) -> list[str]:
    return ["docker", "--context", context] if context else ["docker"]


def _decode_routes(raw: bytes, session: str, labels: dict) -> list[tuple[str, str]] | None:
    payload = json.loads(raw, object_pairs_hook=_log_module._unique_object)
    if (not isinstance(payload, dict) or set(payload) != {"session", "complete_stable", "routes"}
            or payload["session"] != session or payload["complete_stable"] is not True
            or not isinstance(payload["routes"], list) or len(payload["routes"]) > 64
            or any(not isinstance(route, str) or route not in {*labels, "other"} for route in payload["routes"])):
        return None
    return [labels.get(route, ("other", "other")) for route in payload["routes"]]


def route_from_container(args, session: str, since: float, wait: float,
                         deadline: Deadline) -> list[tuple[str, str]] | None:
    """只接受完整白名单协议；读取失败、超时或多余输出均不能证明路由。"""
    budget = min(wait, deadline.work_left() - 0.25)
    if budget <= 0:
        return None
    labels = {"@".join(route): route for route in KNOWN_ROUTES}
    receipt = getattr(args, "proxy_receipt_container", None)
    cmd = [*docker_command(args.proxy_docker_context), "exec", receipt or args.proxy_log_container,
           "python3", "-I", "-c", _LOG_READER.read_text(),
           *(["--receipt", args.proxy_container_receipt_dir] if receipt else [args.proxy_container_log_dir]),
           session, str(since), str(time.time() + budget), str(budget), json.dumps(sorted(KNOWN_ROUTES))]
    try:
        result = run_bounded(cmd, budget)
        if result.returncode or result.stderr:
            return None
        return _decode_routes(result.stdout, session, labels)
    except (OSError, ValueError, subprocess.TimeoutExpired):
        return None


def route_from_host_receipt(directory: str, session: str, since: float, wait: float,
                            deadline: Deadline) -> list[tuple[str, str]] | None:
    budget = min(wait, deadline.work_left() - 0.25)
    if budget <= 0:
        return None
    labels = {"@".join(route): route for route in KNOWN_ROUTES}
    try:
        result = run_bounded([sys.executable, "-I", "-c", _LOG_READER.read_text(), "--receipt", directory,
                              session, str(since), str(time.time() + budget), str(budget),
                              json.dumps(sorted(KNOWN_ROUTES))], budget)
        if result.returncode or result.stderr:
            return None
        return _decode_routes(result.stdout, session, labels)
    except (OSError, ValueError, subprocess.TimeoutExpired):
        return None


def probe_model(args, model: str, key: str, deadline: Deadline) -> list[dict]:
    session = f"preflight-{uuid.uuid4()}"
    since = time.time()
    trip = round_trip(args.proxy_url, key, model, session, deadline)
    # 成功后等生产者完成收尾并原子发布；往返失败时只给证据读取 0.3 秒。
    wait = max(0.0, deadline.work_left() - 0.25)
    if not trip["ok"]:
        wait = min(wait, 0.3)
    if getattr(args, "proxy_log_container", None) or getattr(args, "proxy_receipt_container", None):
        attempts = route_from_container(args, session, since, wait, deadline)
    elif getattr(args, "proxy_receipt_dir", None):
        attempts = route_from_host_receipt(args.proxy_receipt_dir, session, since, wait, deadline)
    else:
        attempts = route_from_log(Path(args.proxy_log_dir), session, since, wait)
    expected = ROUTES[model]
    return [{"name": f"route:{model}", "class": "route", "ok": bool(attempts) and all(a in expected for a in attempts),
             "detail": {"expected": sorted("@".join(route) for route in expected), "actual": [f"{p}@{h}" if (p, h) in KNOWN_ROUTES else "other" for p, h in attempts or []],
                        "log_found": attempts is not None, "session": session}},
            {"name": f"roundtrip:{model}", "class": "roundtrip", "ok": trip["ok"], "detail": trip}]


def _guarded(name: str, kind: str, fn) -> dict:
    """检查自身异常按未通过处理，只记异常类型（不带可能含参数的原文）。"""
    try:
        return fn()
    except Exception as error:
        return {"name": name, "class": kind, "ok": False, "detail": {"error": type(error).__name__}}


def _deadline(text: str) -> float:
    value = float(text)
    if not 0 < value <= 60:  # 承诺单次墙钟 ≤60 秒；0 或负数只会让所有检查超时
        raise argparse.ArgumentTypeError("必须满足 0 < deadline ≤ 60")
    return value


def _sha(text: str) -> str:
    if not SHA_RE.fullmatch(text):
        raise argparse.ArgumentTypeError("必须是 40 位小写十六进制 commit SHA")
    return text


def _emit(report: dict, secrets=()) -> None:
    # ensure_ascii：孤立代理项、surrogateescape 参数都转成 \uXXXX，stdout 永远是合法 ASCII JSON
    print(json.dumps(sanitize(report, list(secrets)), ensure_ascii=True), flush=True)


class _Parser(argparse.ArgumentParser):
    def error(self, message):  # 退出码 2 专指“拦截”，用法错误用 3；stdout 仍给 JSON，stderr 同样脱敏
        secrets = [os.environ.get(SCRUBBED_ENV)]
        print(redact(f"review_preflight: {message}", secrets), file=sys.stderr)
        _emit({"kind": "review-preflight", "is_review_result": False, "ready": False, "usage_error": message}, secrets)
        sys.exit(3)

    def print_help(self, file=None):
        _emit({"kind": "review-preflight-help", "is_review_result": False, "usage": self.format_help()})


def main(argv=None) -> int:
    ap = _Parser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--source", required=True, help="控制器读取候选对象的仓库（ExternalReview.source）")
    ap.add_argument("--base", required=True, type=_sha)
    ap.add_argument("--head", required=True, type=_sha)
    ap.add_argument("--merge-base", required=True, type=_sha)
    ap.add_argument("--checkout-root", required=True, help="正式 attempt 将传给 ExternalReview 的 checkout_root")
    ap.add_argument("--image", default="sandcastle:newchanlun", help="与 external-review-worker.mts REVIEW_IMAGE 相同")
    ap.add_argument("--proxy-url", default="http://127.0.0.1:8318")  # DevSkim: ignore DS162092 有意使用本机回环（本地 CLIProxy / 测试假服务），非调试残留
    logs = ap.add_mutually_exclusive_group()
    logs.add_argument("--proxy-log-dir", default=str(CLIPROXY_LOG_DIR))
    logs.add_argument("--proxy-log-container", help="旧文本日志入口；不可信，不能证明路由")
    logs.add_argument("--proxy-receipt-dir", help="宿主可信结构化收据目录；不接受旧文本日志")
    logs.add_argument("--proxy-receipt-container", help="在代理容器内读取可信收据；不读取状态卷")
    ap.add_argument("--proxy-container-receipt-dir", help="容器内收据目录绝对路径")
    ap.add_argument("--proxy-docker-context", help="容器日志后端的显式 Docker context")
    ap.add_argument("--proxy-container-log-dir", help="代理容器内日志目录的绝对路径")
    ap.add_argument("--review-docker-context", help="审阅挂载探针的 Docker context；默认沿用当前环境")
    ap.add_argument("--codex-home", default=os.environ.get("CODEX_HOME", str(Path.home() / ".codex")),
                    help="宿主 Codex 配置目录；按其 model_providers.cliproxy-local 取 key")
    ap.add_argument("--codex-bin", default="codex", help="宿主使用的 codex 可执行文件，用于离线校验 provider 配置")
    ap.add_argument("--deadline", type=_deadline, default=55.0, help="总墙钟上限（秒，0 < x ≤ 60），超时的检查判失败")
    args = ap.parse_args(argv)
    if args.proxy_receipt_container:
        if (not args.proxy_docker_context or not args.proxy_container_receipt_dir
                or not args.proxy_container_receipt_dir.startswith("/") or args.proxy_container_log_dir):
            ap.error("收据容器须指定 proxy-docker-context 与绝对 proxy-container-receipt-dir，不得混用日志参数")
        if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]*", args.proxy_receipt_container):
            ap.error("proxy-receipt-container 必须是容器名称或 ID")
    elif args.proxy_log_container:
        if args.proxy_container_receipt_dir:
            ap.error("旧日志入口不能使用收据目录")
        if (not args.proxy_docker_context or not args.proxy_container_log_dir
                or not args.proxy_container_log_dir.startswith("/")):
            ap.error("容器日志后端须指定 proxy-docker-context 与绝对 proxy-container-log-dir")
        if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]*", args.proxy_log_container):
            ap.error("proxy-log-container 必须是容器名称或 ID")
    elif args.proxy_docker_context or args.proxy_container_log_dir or args.proxy_container_receipt_dir:
        ap.error("容器日志参数须与 proxy-log-container 一起使用")
    t0 = time.monotonic()
    deadline = Deadline(args.deadline)
    secrets = [os.environ.get(SCRUBBED_ENV)]
    try:
        checks = run_checks(args, deadline, secrets)
    except Exception as error:  # 主流程意外异常也要给出合法报告，退出码仍是 2
        checks = [{"name": "preflight_internal", "class": "tool", "ok": False, "detail": type(error).__name__}]
    ready = all(c["ok"] for c in checks)
    _emit({"kind": "review-preflight", "is_review_result": False, "ready": ready, "checks": checks,
           "wall_seconds": round(time.monotonic() - t0, 3)}, secrets)
    return 0 if ready else 2


def run_checks(args, deadline: Deadline, secrets: list) -> list[dict]:
    credential, key = check_credential(args, deadline)
    secrets.append(key)
    checks = [credential]
    # HTTP 子进程与挂载探针共享工作期限；线程须完成子进程回收后才能返回。
    probes: dict = {}
    threads = []
    try:
        if key is not None:
            for model in MODELS:
                def probe(m=model):
                    probes[m] = _guarded(f"roundtrip:{m}", "roundtrip", lambda: probe_model(args, m, key, deadline))
                thread = threading.Thread(target=probe)
                thread.start()
                threads.append(thread)
        checks.append(_guarded("checkout_root_free_space", "space", lambda: check_space(args, deadline)))
        mount, cleanup = check_mount(args, deadline)
        checks.append(mount)
        if cleanup:
            checks.append({"name": "probe_cleanup", "class": "cleanup", "ok": False, "detail": cleanup})
    finally:
        for thread in threads:
            thread.join()  # 各外部操作有界；包括异常出口也须先回收请求。
    for model in MODELS:
        result = probes.get(model)
        if result is None:
            reason = "凭据不可用，未发探测" if key is None else "总时限内未完成"
            result = [{"name": f"roundtrip:{model}", "class": "roundtrip", "ok": False, "detail": reason}]
        checks.extend(result if isinstance(result, list) else [result])
    return checks


if __name__ == "__main__":
    if sys.argv[1:] == ["--http-worker"]:
        url, key, model, session, work, total = json.load(sys.stdin)
        deadline = Deadline.__new__(Deadline)
        deadline.work, deadline.total = work, total

        def _emit_status_hint(code: int) -> None:
            sys.stdout.write(json.dumps({"status_hint": code}) + "\n")
            sys.stdout.flush()

        print(json.dumps(_round_trip_http(url, key, model, session, deadline, on_final_status=_emit_status_hint)), flush=True)
    else:
        sys.exit(main())
