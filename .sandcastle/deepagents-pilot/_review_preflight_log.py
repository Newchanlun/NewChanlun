"""#1742 私有日志读取器；宿主与容器使用同一解析实现。"""
import ctypes
import errno
import hashlib
import json
import os
import re
import signal
import stat
import sys
import time
from pathlib import Path


def route_from_log(log_dir: Path, session: str, since: float, wait: float) -> list[tuple[str, str]] | None:
    """v8.0.63 文本日志没有正文帧或可信完成标记，不能用作路由证明。

    保留旧入口与返回合同，但拒绝据此放行。恢复条件见 REVIEW-PREFLIGHT.md
    的“可信证据缺口”；不能用增加正则或等待文件稳定来替代生产者证据。
    """
    return None


SCHEMA = "cliproxy-preflight-v1"
REVIEW_SCHEMA = "cliproxy-review-v1"
SESSION = re.compile(r"preflight-[0-9a-f]{8}-[0-9a-f]{4}-4[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}")
REVIEW_FORMAL_LAUNCH = re.compile(r"review-[0-9a-f]{8}-[0-9a-f]{4}-4[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}")
REVIEW_PREFLIGHT_LAUNCH = re.compile(r"review-preflight-[0-9a-f]{8}-[0-9a-f]{4}-4[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}")
REVIEW_LAUNCH = re.compile(r"review-(?:preflight-)?[0-9a-f]{8}-[0-9a-f]{4}-4[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}")
REVIEW_SESSION = re.compile(r"[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}")
RECEIPT_ROUTES = frozenset({"codex:gpt-6.2-sol@chatgpt.com", "codex:gpt-6.2-astra@chatgpt.com",
                            "kimi@api.kimi.com", "kimi-ai@api.kimi.ai", "claude@api.anthropic.com",
                            "antigravity@daily-cloudcode-pa.googleapis.com", "other"})
REVIEW_RECEIPT_ROUTES = frozenset({"codex:gpt-6.2-sol@chatgpt.com", "codex:gpt-6.2-astra@chatgpt.com"})
SHA256_HEX = re.compile(r"[0-9a-f]{64}")
MAX_REVIEW_DURATION_NS = 7_200_000_000_000
MAX_REVIEW_RECEIPT_BYTES = 65536
MAX_REVIEW_RESPONSE_IDS = 512


def _unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate field")
        result[key] = value
    return result


_DARWIN_ACL_TYPE_EXTENDED = 0x00000100
_DARWIN_LIBSYSTEM = None
_DARWIN_LIBSYSTEM_FAILED = False
_LINUX_POSIX_ACL_ATTRS = ("system.posix_acl_access", "system.posix_acl_default")


def _darwin_acl_lib():
    global _DARWIN_LIBSYSTEM, _DARWIN_LIBSYSTEM_FAILED
    if _DARWIN_LIBSYSTEM is not None:
        return _DARWIN_LIBSYSTEM
    if _DARWIN_LIBSYSTEM_FAILED:
        return None
    try:
        lib = ctypes.CDLL("/usr/lib/libSystem.B.dylib", use_errno=True)
        lib.acl_get_fd_np.argtypes = [ctypes.c_int, ctypes.c_int]
        lib.acl_get_fd_np.restype = ctypes.c_void_p
        lib.acl_free.argtypes = [ctypes.c_void_p]
        lib.acl_free.restype = ctypes.c_int
        _DARWIN_LIBSYSTEM = lib
        return lib
    except (OSError, AttributeError):
        _DARWIN_LIBSYSTEM_FAILED = True
        return None


def _fd_has_no_extended_acl(fd: int) -> bool:
    """校验已打开描述符不存在扩展 ACL（macOS 经 acl_get_fd_np，Linux 经 fgetxattr）；无法验证时失败闭合。"""
    if sys.platform == "darwin":
        lib = _darwin_acl_lib()
        if lib is None:
            return False
        ctypes.set_errno(0)
        acl = lib.acl_get_fd_np(fd, _DARWIN_ACL_TYPE_EXTENDED)
        if acl:
            lib.acl_free(acl)
            return False
        return ctypes.get_errno() == errno.ENOENT
    if sys.platform.startswith("linux"):
        getxattr = getattr(os, "getxattr", None)
        if getxattr is None:
            return False
        for attr in _LINUX_POSIX_ACL_ATTRS:
            try:
                getxattr(fd, attr)
                return False
            except OSError as exc:
                # 仅 ENODATA 证明当前文件系统支持 POSIX ACL 接口且该对象未设 ACL；
                # ENOTSUP/EOPNOTSUPP（如 NFSv4 ACL 等非 POSIX 权限机制）一律失败闭合。
                if exc.errno == errno.ENODATA:
                    continue
                return False
        return True
    return False


def _trusted_fd(fd: int, *, is_dir: bool) -> os.stat_result | None:
    """校验已打开描述符的属主、私有权限与无扩展 ACL（仅当前有效用户可读写，禁止 group/other 任何位），防止非受信账户伪造收据。"""
    info = os.fstat(fd)
    ok_type = stat.S_ISDIR(info.st_mode) if is_dir else stat.S_ISREG(info.st_mode)
    if not ok_type or info.st_uid != os.geteuid() or (info.st_mode & 0o077):
        return None
    if not _fd_has_no_extended_acl(fd):
        return None
    return info


def _is_allowed_darwin_os_symlink(path_str: str) -> bool:
    if sys.platform != "darwin":
        return False
    want = {"/var": "private/var", "/tmp": "private/tmp", "/etc": "private/etc"}.get(path_str)
    if want is None:
        return False
    try:
        target = os.readlink(path_str)
    except OSError:
        return False
    return target in (want, "/" + want)


_DARWIN_O_SEARCH = 0x40100000  # macOS <sys/fcntl.h>: O_EXEC (0x40000000) | O_DIRECTORY (0x00100000)


def _ancestor_open_flags() -> int:
    """祖先目录仅需遍历权限（execute-only 0711），不得要求读权限（Linux 用 O_PATH，macOS 用 O_SEARCH）。"""
    traversal = getattr(os, "O_PATH", 0) or getattr(os, "O_SEARCH", 0)
    if not traversal and sys.platform == "darwin":
        traversal = _DARWIN_O_SEARCH
    if traversal:
        return traversal | os.O_DIRECTORY | os.O_NOFOLLOW
    return os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW


def _check_json_depth(raw: bytes, max_depth: int = 16) -> bool:
    """拒绝深层嵌套的畸形收据 JSON（合法收据嵌套深度不超过 2），防止 json.loads 触发 RecursionError。"""
    depth = 0
    in_str = False
    escaped = False
    for b in raw:
        if in_str:
            if escaped:
                escaped = False
            elif b == 92:  # backslash
                escaped = True
            elif b == 34:  # quote
                in_str = False
            continue
        if b == 34:
            in_str = True
        elif b in (91, 123):  # [ or {
            depth += 1
            if depth > max_depth:
                return False
        elif b in (93, 125):  # ] or }
            depth -= 1
            if depth < 0:
                return False
    return True


def _open_trusted_root_dir(root: Path) -> int | None:
    """从根目录逐段以 O_NOFOLLOW 打开 root，拒绝任意祖先符号链接（仅允许 macOS 固定 OS 链接），并校验属主与 0700 权限。
    无论绝对路径还是相对路径（如 --proxy-receipt-dir ./receipts），均在展开前统一拒绝 .. 分量，避免先消去不存在或符号链接段。"""
    raw_str = str(root)
    if not raw_str:
        return None
    raw_parts = raw_str.replace("\\", "/").split("/") if os.sep == "\\" else raw_str.split(os.sep)
    if any(part == ".." for part in raw_parts):
        return None
    if not root.is_absolute():
        cur = Path(os.getcwd())
        for part in raw_parts:
            if part in ("", "."):
                continue
            cur = cur / part
        root = cur
    parts = [p for p in root.parts[1:] if p not in ("", ".")]
    if not parts or any(p == ".." for p in parts):
        return None
    anc_flags = _ancestor_open_flags()
    leaf_flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
    cur_fd = os.open("/", anc_flags)
    cur_path = ""
    try:
        for idx, part in enumerate(parts):
            cur_path = f"{cur_path}/{part}"
            is_leaf = idx == len(parts) - 1
            open_flags = leaf_flags if is_leaf else anc_flags
            try:
                next_fd = os.open(part, open_flags, dir_fd=cur_fd)
            except FileNotFoundError:
                raise
            except OSError as exc:
                if exc.errno in (errno.ELOOP, errno.ENOTDIR) and _is_allowed_darwin_os_symlink(cur_path):
                    priv_fd = os.open("private", anc_flags, dir_fd=cur_fd)
                    try:
                        next_fd = os.open(part, open_flags, dir_fd=priv_fd)
                    finally:
                        os.close(priv_fd)
                else:
                    return None
            os.close(cur_fd)
            cur_fd = next_fd
        info = _trusted_fd(cur_fd, is_dir=True)
        if info is None or stat.S_IMODE(info.st_mode) != 0o700:
            return None
        fd = cur_fd
        cur_fd = -1
        return fd
    finally:
        if cur_fd >= 0:
            os.close(cur_fd)


def _read_exact_fd(fd: int, expected_size: int, max_bytes: int) -> bytes | None:
    if not 0 < expected_size <= max_bytes:
        return None
    limit = max_bytes + 1
    chunks: list[bytes] = []
    total = 0
    while True:
        chunk = os.read(fd, limit - total)
        if not chunk:
            break
        chunks.append(chunk)
        total += len(chunk)
        if total > max_bytes:
            return None
    if total != expected_size:
        return None
    return b"".join(chunks)


def route_from_receipt(root: Path, session: str, since: float, wait: float) -> list[tuple[str, str]] | None:
    """仅消费生产者原子发布的私有收据；正式调用在有截止时间的子进程中执行。"""
    if not SESSION.fullmatch(session):
        return None
    end = time.monotonic() + max(0, wait)
    while True:
        try:
            # 逐层禁止祖先与末段 symlink 并核验已打开 fd 的受信属主与私有权限；不跟随轮转目录或读取 FIFO/设备。
            parent = _open_trusted_root_dir(root)
            if parent is None:
                return None
            try:
                directory = os.open(session, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=parent)
            finally:
                os.close(parent)
            try:
                if _trusted_fd(directory, is_dir=True) is None:
                    return None
                fd = os.open("receipt.json", os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=directory)
            finally:
                os.close(directory)
            try:
                info = _trusted_fd(fd, is_dir=False)
                if info is None:
                    return None
                raw = _read_exact_fd(fd, info.st_size, 16384)
                if raw is None:
                    return None
            finally:
                os.close(fd)
            if not _check_json_depth(raw):
                return None
            payload = json.loads(raw, object_pairs_hook=_unique_object)
            if (not isinstance(payload, dict)
                    or set(payload) != {"schema", "session", "started_ns", "finished_ns", "complete", "routes"}
                    or payload["schema"] != SCHEMA or payload["session"] != session
                    or payload["complete"] is not True
                    or type(payload["started_ns"]) is not int or type(payload["finished_ns"]) is not int
                    or not int((since - 1) * 1e9) <= payload["started_ns"] <= payload["finished_ns"] <= time.time_ns()
                    or payload["finished_ns"] - payload["started_ns"] > 50_000_000_000
                    or not isinstance(payload["routes"], list) or not 1 <= len(payload["routes"]) <= 64
                    or any(not isinstance(route, str) or route not in RECEIPT_ROUTES for route in payload["routes"])):
                return None
            return [tuple(route.split("@")) if route != "other" else ("other", "other") for route in payload["routes"]]
        except FileNotFoundError:
            if time.monotonic() >= end:
                return None
            time.sleep(min(0.02, max(0, end - time.monotonic())))
        except (OSError, ValueError, TypeError, RecursionError):
            return None


def review_from_receipt(
    root: Path, launch: str, session: str, since: float, wait: float, *,
    expected_receipt_sha256: str = "", expected_response_id_sha256: str = "",
    expected_output_sha256: str = "", min_requests: int = 1, require_content_match: bool = True,
) -> dict | None:
    """消费代理为正式独审 launch 封存的不可变 cliproxy-review-v1 收据；必须提供代理封存接口确认返回的
    expected_receipt_sha256，防止仅凭尚未完成目录 fsync 的磁盘文件可见性放行。
    正式验收（require_content_match=True，默认）仅允许 review-<uuid4> 命名空间，并必须提供独立的
    expected_response_id_sha256、expected_output_sha256 与 min_requests >= 1，仅工具调用或仅过程消息
    无最终答复的轮次不得通过正式验收；预检探针（require_content_match=False）仅允许 review-preflight-<uuid4>。"""
    launch_pattern = REVIEW_FORMAL_LAUNCH if require_content_match else REVIEW_PREFLIGHT_LAUNCH
    if not launch_pattern.fullmatch(launch) or not REVIEW_SESSION.fullmatch(session):
        return None
    if not expected_receipt_sha256 or not SHA256_HEX.fullmatch(expected_receipt_sha256):
        return None
    if type(min_requests) is not int or min_requests < 1:
        return None
    if require_content_match:
        if not expected_response_id_sha256 or not SHA256_HEX.fullmatch(expected_response_id_sha256):
            return None
        if not expected_output_sha256 or not SHA256_HEX.fullmatch(expected_output_sha256):
            return None
    else:
        if expected_response_id_sha256 and not SHA256_HEX.fullmatch(expected_response_id_sha256):
            return None
        if expected_output_sha256 and not SHA256_HEX.fullmatch(expected_output_sha256):
            return None
    expected_keys = {
        "schema", "launch", "session", "started_ns", "finished_ns", "sealed_at_ns",
        "complete", "sealed", "tainted", "requests", "routes",
        "response_id_sha256s", "last_response_id_sha256", "last_output_sha256",
    }
    end = time.monotonic() + max(0, wait)
    while True:
        try:
            parent = _open_trusted_root_dir(root)
            if parent is None:
                return None
            try:
                directory = os.open(launch, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=parent)
            finally:
                os.close(parent)
            try:
                if _trusted_fd(directory, is_dir=True) is None:
                    return None
                fd = os.open("receipt.json", os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=directory)
            finally:
                os.close(directory)
            try:
                info = _trusted_fd(fd, is_dir=False)
                if info is None:
                    return None
                raw = _read_exact_fd(fd, info.st_size, MAX_REVIEW_RECEIPT_BYTES)
                if raw is None:
                    return None
            finally:
                os.close(fd)
            if not _check_json_depth(raw):
                return None
            payload = json.loads(raw, object_pairs_hook=_unique_object)
            now_ns = time.time_ns()
            if (not isinstance(payload, dict)
                    or set(payload) != expected_keys
                    or payload["schema"] != REVIEW_SCHEMA
                    or payload["launch"] != launch
                    or payload["tainted"] is not False
                    or type(payload["sealed"]) is not bool
                    or type(payload["complete"]) is not bool
                    or type(payload["requests"]) is not int
                    or not 0 <= payload["requests"] <= MAX_REVIEW_RESPONSE_IDS
                    or type(payload["started_ns"]) is not int
                    or type(payload["finished_ns"]) is not int
                    or type(payload["sealed_at_ns"]) is not int):
                return None
            if payload["sealed"] is not True:
                if payload["sealed_at_ns"] != 0:
                    return None
                # 合法未封存中间态（初始预留占位 requests=0、可恢复失败中间态 complete=False 且 requests>=1、
                # 或已完结待封存 complete=True 且 requests>=1）：校验时间窗与字段一致性后继续等待，损坏态立即失败。
                valid_window = (
                    int((since - 1) * 1e9) <= payload["started_ns"] <= payload["finished_ns"] <= now_ns
                    and payload["finished_ns"] - payload["started_ns"] <= MAX_REVIEW_DURATION_NS
                )
                is_unsealed_incomplete = (
                    valid_window
                    and payload["complete"] is False
                    and (
                        (payload["requests"] == 0 and payload["session"] in ("", session))
                        or (payload["requests"] >= 1 and payload["session"] == session)
                    )
                    and payload["routes"] == ["other"]
                    and payload["response_id_sha256s"] == []
                    and payload["last_response_id_sha256"] == ""
                    and payload["last_output_sha256"] == ""
                )
                is_unsealed_progress = (
                    valid_window
                    and payload["session"] == session
                    and payload["complete"] is True
                    and payload["requests"] >= 1
                    and isinstance(payload["routes"], list) and len(payload["routes"]) == 1
                    and isinstance(payload["routes"][0], str)
                    and payload["routes"][0] in REVIEW_RECEIPT_ROUTES
                    and isinstance(payload["response_id_sha256s"], list)
                    and len(payload["response_id_sha256s"]) == payload["requests"]
                    and all(
                        isinstance(item, str) and bool(SHA256_HEX.fullmatch(item))
                        for item in payload["response_id_sha256s"]
                    )
                    and len(set(payload["response_id_sha256s"])) == len(payload["response_id_sha256s"])
                    and isinstance(payload["last_response_id_sha256"], str)
                    and bool(SHA256_HEX.fullmatch(payload["last_response_id_sha256"]))
                    and payload["response_id_sha256s"][-1] == payload["last_response_id_sha256"]
                    and isinstance(payload["last_output_sha256"], str)
                    and (payload["last_output_sha256"] == "" or bool(SHA256_HEX.fullmatch(payload["last_output_sha256"])))
                )
                if not (is_unsealed_incomplete or is_unsealed_progress):
                    return None
                if time.monotonic() >= end:
                    return None
                time.sleep(min(0.02, max(0, end - time.monotonic())))
                continue
            if (payload["session"] != session
                    or payload["complete"] is not True
                    or payload["requests"] < 1
                    or not int((since - 1) * 1e9) <= payload["started_ns"] <= payload["finished_ns"] <= now_ns
                    or payload["finished_ns"] - payload["started_ns"] > MAX_REVIEW_DURATION_NS
                    or not payload["finished_ns"] <= payload["sealed_at_ns"] <= now_ns
                    or not isinstance(payload["routes"], list) or len(payload["routes"]) != 1
                    or not isinstance(payload["routes"][0], str)
                    or payload["routes"][0] not in REVIEW_RECEIPT_ROUTES
                    or not isinstance(payload["response_id_sha256s"], list)
                    or len(payload["response_id_sha256s"]) != payload["requests"]
                    or any(not isinstance(item, str) or not SHA256_HEX.fullmatch(item)
                           for item in payload["response_id_sha256s"])
                    or len(set(payload["response_id_sha256s"])) != len(payload["response_id_sha256s"])
                    or not isinstance(payload["last_response_id_sha256"], str)
                    or not SHA256_HEX.fullmatch(payload["last_response_id_sha256"])
                    or payload["response_id_sha256s"][-1] != payload["last_response_id_sha256"]
                    or not isinstance(payload["last_output_sha256"], str)
                    or (payload["last_output_sha256"] != "" and not SHA256_HEX.fullmatch(payload["last_output_sha256"]))):
                return None
            if hashlib.sha256(raw).hexdigest() != expected_receipt_sha256:
                return None
            matched = (
                payload["requests"] >= max(1, min_requests)
                and (not expected_response_id_sha256 or payload["last_response_id_sha256"] == expected_response_id_sha256)
                and (not expected_output_sha256 or payload["last_output_sha256"] == expected_output_sha256)
            )
            # 已封存收据不可变：与预期请求数、响应 ID 或输出摘要不符时立即失败闭合，不得继续等待或放行。
            if not matched:
                return None
            return {
                "routes": [tuple(payload["routes"][0].split("@"))],
                "requests": payload["requests"],
                "sealed": True,
                "response_id_sha256s": list(payload["response_id_sha256s"]),
                "last_response_id_sha256": payload["last_response_id_sha256"],
                "last_output_sha256": payload["last_output_sha256"],
            }
        except FileNotFoundError:
            if time.monotonic() >= end:
                return None
            time.sleep(min(0.02, max(0, end - time.monotonic())))
        except (OSError, ValueError, TypeError, RecursionError):
            return None


def main():
    # 绝对到期时间也约束 daemon 延迟启动的 exec；SIGALRM 覆盖阻塞读取与输出。
    arguments = sys.argv[1:]
    if arguments[:1] == ["--review-receipt"]:
        rest = arguments[1:]
        if len(rest) != 11:
            return 2
        (log_dir, launch, session, since, expires, budget, known_json,
         expected_receipt_sha, expected_rid, expected_out, raw_min) = rest
        min_reqs = int(raw_min)
        remaining = float(expires) - time.time()
        if not 0 < remaining <= float(budget):
            return 2
        signal.signal(signal.SIGALRM, lambda *_: os._exit(2))
        signal.setitimer(signal.ITIMER_REAL, remaining)
        known = {tuple(route): "@".join(route) for route in json.loads(known_json)}
        info = review_from_receipt(
            Path(log_dir), launch, session, float(since), remaining,
            expected_receipt_sha256=expected_receipt_sha,
            expected_response_id_sha256=expected_rid,
            expected_output_sha256=expected_out,
            min_requests=min_reqs,
            require_content_match=True,
        )
        print(json.dumps({
            "launch": launch,
            "session": session,
            "complete_stable": bool(info is not None and info.get("sealed") is True),
            "sealed": bool(info is not None and info.get("sealed") is True),
            "routes": [known.get(route, "other") for route in (info["routes"] if info else [])],
            "requests": info["requests"] if info else 0,
            "response_id_sha256s": info["response_id_sha256s"] if info else [],
            "last_response_id_sha256": info["last_response_id_sha256"] if info else "",
            "last_output_sha256": info["last_output_sha256"] if info else "",
        }), flush=True)
        return 0
    if arguments[:1] == ["--review-preflight-receipt"]:
        rest = arguments[1:]
        if len(rest) != 8:
            return 2
        log_dir, launch, session, since, expires, budget, known_json, expected_receipt_sha = rest
        remaining = float(expires) - time.time()
        if not 0 < remaining <= float(budget):
            return 2
        signal.signal(signal.SIGALRM, lambda *_: os._exit(2))
        signal.setitimer(signal.ITIMER_REAL, remaining)
        known = {tuple(route): "@".join(route) for route in json.loads(known_json)}
        info = review_from_receipt(
            Path(log_dir), launch, session, float(since), remaining,
            expected_receipt_sha256=expected_receipt_sha,
            require_content_match=False,
        )
        print(json.dumps({
            "launch": launch,
            "session": session,
            "preflight_sealed": bool(info is not None and info.get("sealed") is True),
            "sealed": bool(info is not None and info.get("sealed") is True),
            "routes": [known.get(route, "other") for route in (info["routes"] if info else [])],
            "requests": info["requests"] if info else 0,
            "response_id_sha256s": info["response_id_sha256s"] if info else [],
            "last_response_id_sha256": info["last_response_id_sha256"] if info else "",
            "last_output_sha256": info["last_output_sha256"] if info else "",
        }), flush=True)
        return 0
    receipt_mode = arguments[:1] == ["--receipt"]
    if receipt_mode:
        arguments = arguments[1:]
    log_dir, session, since, expires, budget, known_json = arguments
    remaining = float(expires) - time.time()
    if not 0 < remaining <= float(budget):
        return 2
    signal.signal(signal.SIGALRM, lambda *_: os._exit(2))
    signal.setitimer(signal.ITIMER_REAL, remaining)
    known = {tuple(route): "@".join(route) for route in json.loads(known_json)}
    reader = route_from_receipt if receipt_mode else route_from_log
    attempts = reader(Path(log_dir), session, float(since), remaining)
    print(json.dumps({"session": session, "complete_stable": attempts is not None,
                      "routes": [known.get(route, "other") for route in attempts or []]}), flush=True)
    return 0


if __name__ == "__main__":
    # traceback/路径/日志内容不能越过容器边界。
    try:
        with open(os.devnull, "w") as sink:
            os.dup2(sink.fileno(), 2)
        os._exit(main())
    except BaseException:
        os._exit(2)
