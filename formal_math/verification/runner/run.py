#!/usr/bin/env python3
"""#2312 第二片：formal_math 阻断门的运行骨架。七步固定顺序，前一步不绿即停；规则与信任前提见同目录 README.md。
必须以 `python3 -I` 运行。退出码 0 七步全绿、1 某步判红、2 无法判定（含 --until 提前停下）。"""
import sys

# 隔离检查。不带 -I 时脚本所在目录排在模块搜索路径最前面，同目录的 json.py、re.py 之类会顶替标准库，
# 所以检查通过之前只用内建模块：sys 与 posix 都在 sys.builtin_module_names 里（本机 Python 3.14.4 实测），
# 由 BuiltinImporter 在路径查找之前加载，路径上的同名文件顶替不了；os 不是内建模块，这里不用。
# 失败时先定下退出，再尽力写两行诊断（写不出就算了），最后 posix._exit(2)：不走异常处理与收尾钩子，
# 解释器不会再为打印回溯或刷新流去导入任何模块。
if not sys.flags.isolated:
    import posix
    for fd, line in ((2, "FM FAULT prepare NOT_ISOLATED - run.py 必须以 python3 -I 运行\n"),
                     (1, "FM RESULT FAULT prepare NOT_ISOLATED\n")):
        try:
            posix.write(fd, line.encode())
        except BaseException:  # noqa: BLE001
            pass
    posix._exit(2)

import codecs  # noqa: E402
import errno  # noqa: E402
import fcntl  # noqa: E402
from collections import defaultdict, deque, namedtuple  # noqa: E402
from contextlib import contextmanager  # noqa: E402
import hashlib  # noqa: E402
import json  # noqa: E402
import math  # noqa: E402
import os  # noqa: E402
import re  # noqa: E402
import resource  # noqa: E402
import selectors  # noqa: E402
import signal  # noqa: E402
import shutil  # noqa: E402
import stat  # noqa: E402
import struct  # noqa: E402
import subprocess  # noqa: E402
import tempfile  # noqa: E402
import time  # noqa: E402
import tomllib  # noqa: E402
import unicodedata  # noqa: E402
import zlib  # noqa: E402

USAGE = ("[--trusted-change-approved] [--bootstrap-trusted-from <提交>] [--until <1-7>] --repo <仓库> "
         "--base <基线提交> --head <被审提交> --branch <分支名> --workdir <工作目录> --packages <依赖目录>")
FLAG = b"--trusted-change-approved"
OPTIONS = (b"--bootstrap-trusted-from", b"--until", b"--repo", b"--base", b"--head", b"--branch",
           b"--workdir", b"--packages")
STEPS = ("precheck", "fetch", "auditor", "headers", "shape", "build", "env")
GATE = b"formal_math/verification"
TRUSTED_CODE = (GATE + b"/runner/run.py", GATE + b"/precheck/precheck.py", GATE + b"/auditor/lakefile.toml")
CONFIGS = (b"lakefile.toml", b"lake-manifest.json", b"lean-toolchain")
LAKE_NAMES = {*CONFIGS, b"lakefile.lean", b".lake"}
NEXT_GATE_ENTRIES = (b"verification/runner/run.py", b"verification/precheck/precheck.py",
                     b"verification/auditor/Main.lean",
                     b"verification/auditor/Auditor/EnvGates.lean",
                     b"verification/auditor/Auditor/Headers.lean",
                     b"verification/auditor/Auditor/Shape.lean",
                     *(b"verification/auditor/" + name for name in CONFIGS), *CONFIGS)
CONTENT_ROOTS = (b"Chan", b"ChanTest", b"ChanChallenge", b"ChanDyn", b"ChanExplore")
CONTENT_TOP = (b"Chan.lean", b"ChanExplore.lean")
ROOT_NAMES = {r.decode() for r in CONTENT_ROOTS}
TOOLCHAIN_ROOTS = {"Init", "Std", "Lean", "Lake"}
SEGMENT = re.compile(rb"[A-Za-z0-9_][A-Za-z0-9_.-]*")
MODULE = re.compile(rb"[A-Za-z][A-Za-z0-9_]*")
PACKAGE = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_-]*")
OID = re.compile(rb"[0-9a-f]{40}|[0-9a-f]{64}")
TREE_ENTRY = re.compile(rb"([0-7]{6}) (blob|tree|commit) ([0-9a-f]{40}|[0-9a-f]{64})\t(.+)", re.S)
PRECHECK_RED = re.compile(rb"PRECHECK RED ([A-Z_]+) (\S+) (.+)")
GIT_ENV = {"PATH": os.environ.get("PATH", os.defpath), "LC_ALL": "C", "GIT_NO_REPLACE_OBJECTS": "1",
           "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull, "GIT_GRAFT_FILE": os.devnull,
           "GIT_TERMINAL_PROMPT": "0", "GIT_OPTIONAL_LOCKS": "0", "GIT_NO_LAZY_FETCH": "1",
           "GIT_ALLOW_PROTOCOL": ""}
GIT_PREFIX = (b"git", b"-c", b"protocol.allow=never")
GIT_MEMORY_CONFIG = (b"-c", b"core.packedGitLimit=256m", b"-c", b"pack.windowMemory=128m",
                     b"-c", b"core.deltaBaseCacheLimit=64m")
GIT_MAX_AS_BYTES = 4 * 1024 * 1024 * 1024
MAX_COMMIT_BYTES = 1 * 1024 * 1024
TIMEOUT = {"git": 600, "precheck": 600, "auditor": 3600, "headers": 600, "shape": 3600, "build": 4 * 3600,
           "env": 3600}
LIMIT = 400
BUILD_LOG_LIMIT = 64 * 1024 * 1024
STDOUT_LIMIT = 64 * 1024 * 1024
STDERR_LIMIT = 64 * 1024 * 1024
LAKE_QUERY_ARG_BYTES = 32 * 1024
PACKAGE_MOUNT_LIMIT = 2048
PACKAGE_GIT_OBJECT_LIMIT = 16_384
PACKAGE_GIT_BYTES = 32 * 1024 * 1024
PACKAGE_HASH_FILE_BYTES = 16 * 1024 * 1024
PACKAGE_HASH_TOTAL_BYTES = 128 * 1024 * 1024
MAX_SEGMENT_BYTES = 255
MAX_REL_PATH_BYTES = 1024
PIPE_CHUNK_BYTES = 64 * 1024
TMPFS_BYTES = 256 * 1024 * 1024
TMPFS_MAX_INODES = 4096
RO_TMPFS_BYTES = max(4096, os.sysconf("SC_PAGE_SIZE"))
SYSTEM_MOUNT_ROOTS = ("/usr", "/bin", "/lib", "/lib64", "/lib32", "/sbin", "/etc", "/dev", "/proc")
HIDDEN_HOST_ROOTS = ("/home", "/root", "/run", "/var", "/tmp", "/Volumes")
TOOLCHAIN_REQUIRED_DIRS = ("bin", "lib")
TOOLCHAIN_OPTIONAL_DIRS = ("include", "src")
PACKAGE_MOUNT_ROOT = "/fm_packages"
PACKAGE_GIT_ROOT = "/fm_pkg"
CACHE_PROJECT = "/fm_cache_check"
MODULE_MASK_PATHS = ("/usr/lib/modules", "/lib/modules")
SANDBOX_RESERVED_PATHS = (PACKAGE_MOUNT_ROOT, PACKAGE_GIT_ROOT, "/fm_package_git", "/fm_hash", CACHE_PROJECT,
                          "/fm_step6_mods.txt", "/fm_step6_dirs.txt", "/fm_step6.py", "/fm_step6_exec.py",
                          "/tmp/home", *MODULE_MASK_PATHS)
AUDIT_ARCH_X86_64, AUDIT_ARCH_AARCH64 = 0xC000003E, 0xC00000B7
SECCOMP_ARCHES = {"x86_64": AUDIT_ARCH_X86_64, "aarch64": AUDIT_ARCH_AARCH64}
# (系统调用, x86_64 编号, aarch64 编号)
SECCOMP_SYSCALLS = (
    ("memfd_create", 319, 279), ("memfd_secret", 447, 447), ("shmget", 29, 194),
    ("io_uring_setup", 425, 425), ("mq_open", 240, 180), ("add_key", 248, 217),
    ("request_key", 249, 218), ("keyctl", 250, 219), ("userfaultfd", 323, 282), ("bpf", 321, 280),
)
BUILD_FILE_BYTES = 64 * 1024 * 1024
AUDITOR_FILE_BYTES = 256 * 1024 * 1024
PRLIMIT = b"/usr/bin/prlimit"
SANDBOX_MAX_AS_BYTES = 64 * 1024**3  # Lean 编译 Chan.Smoke 时 32 GiB 的虚拟地址空间硬限仍不足。
SANDBOX_MAX_NPROC = 1024
SANDBOX_MAX_NOFILE = 4096
SANDBOX_MAX_RSS_BYTES = 12 * 1024**3  # 77+ 模块 4 路并发构建峰值已越 8 GiB（托管 ubuntu-24.04 16 GiB，#2545）。
SANDBOX_MAX_PROCS = 256
CLOSURE_MAX_STEPS = 2_000_000
HEADER_MAX_RED_BYTES = 16 * 1024 * 1024
SHAPE_MAX_RED_BYTES = 16 * 1024 * 1024
SHAPE_MAX_CERT_ENTRIES = 200_000
SHAPE_MAX_CERT_BYTES = 16 * 1024 * 1024
ENV_MAX_LOCK_ROWS = 200_000
ENV_MAX_REDS = 20_000
ENV_MAX_RED_BYTES = 16 * 1024 * 1024
BUILD_LAKE_MAX_BYTES = 512 * 1024 * 1024
BUILD_LAKE_MAX_INODES = 20_000
DISK_POLL_SECONDS = 0.2
MAX_BLOB_BYTES = 16 * 1024 * 1024
MAX_FETCH_BYTES = 128 * 1024 * 1024
BLOB_CHUNK_BYTES = 64 * 1024
HEAD_TOOLCHAINS = (b"lean-toolchain", b"verification/auditor/lean-toolchain")
TOOLCHAIN_PIN = re.compile(rb"leanprover/lean4:v([0-9][0-9A-Za-z.-]*)\n?")


# 子进程的启动与登记之间只记录取消，登记后再处理。
STATE = {"step": "prepare", "output": None, "result": False, "child": None,
         "spawning": False, "pending_signal": None}


class Fault(Exception):
    """无法判定：args = (规则码, 对象, 说明)。"""


class Run:
    """一次运行的输入与中间产物；字段在各步里依次填上。"""
    certificate = None  # 第 5 步写出的派生凭证路径；第 7 步要求它就是第 5 步写的那一份
    package_fds = ()
    prechecked_role = None  # 只有第 1 步的绿行能确认角色


# ---- 输出：一切写进标准输出、标准错误的片段都经 safe() ----

def safe(x, spaces=False, limit=LIMIT):
    """可见 ASCII（反斜杠除外）与 Unicode 字母、数字、标点、符号原样保留；空格只在 spaces 时保留。
    其余一律写成可见形式：ASCII 控制字符与非 UTF-8 字节 `\\xNN`，其它码点（换行、行分隔符、方向控制、
    组合符、孤立代理项、未分配码点等）`\\uNNNN` 或 `\\UNNNNNNNN`。超过 limit 个字符截断并注明。"""
    if isinstance(x, bytes):
        x = x.decode("utf-8", "surrogateescape")
    elif not isinstance(x, str):
        x = str(x)
    out = []
    for i, ch in enumerate(x):
        if i >= limit:
            out.append("…[截断,余%d字符]" % (len(x) - i))
            break
        c = ord(ch)
        if 0x21 <= c < 0x7F and c != 0x5C or (spaces and c == 0x20):
            out.append(ch)
        elif c < 0x80 or 0xDC80 <= c <= 0xDCFF:
            out.append("\\x%02x" % (c & 0xFF))
        elif unicodedata.category(ch)[0] in "LNPS":
            out.append(ch)
        else:
            out.append("\\u%04x" % c if c <= 0xFFFF else "\\U%08x" % c)
    return "".join(out) or "-"


def emit(fd, kind, *fields):
    """写一行 `FM <kind> <字段…> <说明>`：最后一个字段可含空格，其余字段不含；全部经 safe()。
    本函数不抛异常，写不出时返回该异常。"""
    try:
        parts = [safe(f) for f in fields[:-1]] + [safe(fields[-1], spaces=True)] if fields else []
        data = ("FM %s %s\n" % (kind, " ".join(parts))).encode("utf-8")
        while data:
            written = os.write(fd, data)
            if not written:
                raise OSError(errno.EIO, "写入未推进")
            data = data[written:]
    except Exception as e:  # noqa: BLE001  输出函数自身失败也只能记下来
        return e


def log(tag, data):
    """子进程的输出不直接透传：逐行经 safe() 写成 `FM LOG <来源> <行>`。"""
    for line in (data or b"").split(b"\n"):
        if line.strip():
            err = emit(2, "LOG", tag, line)
            if err is not None and STATE["output"] is None:
                STATE["output"] = (2, err)


def kill_group(p):
    try:
        os.killpg(p.pid, signal.SIGKILL)
    except OSError:
        pass


def spawn_child(argv, **kw):
    STATE["spawning"] = True
    try:
        p = subprocess.Popen(argv, start_new_session=True, **kw)
        STATE["child"] = p
    finally:
        STATE["spawning"] = False
        sig, STATE["pending_signal"] = STATE["pending_signal"], None
        if sig is not None:
            on_signal(sig, None)
    return p


class PipeOutput:
    """按原始字节计费；保留 stdout，或只保留当前日志行的前缀。"""
    def __init__(self, limit, code, prog, tag, channel, *, capture=False):
        self.limit, self.code, self.prog = limit, code, prog
        self.tag, self.channel, self.capture = tag, channel, capture
        self.total, self.data = 0, bytearray()

    def read(self, fd):
        left = self.limit - self.total
        chunk = os.read(fd, min(PIPE_CHUNK_BYTES, left + 1))
        self.total += len(chunk)
        if self.capture:
            self.data.extend(chunk[:left])
        elif chunk:
            # safe() 只显示 LIMIT 个字符；留足 UTF-8 跨块边界与截断提示所需的字节。
            cap = 4 * (LIMIT + 1)
            parts = chunk[:left].split(b"\n")
            for i, part in enumerate(parts):
                self.data.extend(part[:cap - len(self.data)])
                if i < len(parts) - 1:
                    self.flush()
        else:
            self.flush()
        if self.total > self.limit:
            raise Fault(self.code, self.prog, "%s 超过 %d 字节" % (self.channel, self.limit))
        return bool(chunk)

    def flush(self):
        if self.data:
            if self.tag is not None:
                log(self.tag, bytes(self.data))
            self.data.clear()


def proc_children(pid):
    """读取各线程的直接子进程；内核不提供 children 文件时，由调用方回退到 PPid 快照。"""
    children = []
    try:
        with os.scandir(f"/proc/{pid}/task") as tasks:
            for task in tasks:
                try:
                    children.extend(map(int, read(task.path + "/children").split()))
                except FileNotFoundError:
                    # 线程消失与 CONFIG_PROC_CHILDREN 未启用都会返回 ENOENT。
                    try:
                        os.stat(task.path)
                    except (FileNotFoundError, ProcessLookupError):
                        continue
                    return None
                except ProcessLookupError:
                    continue
    except (FileNotFoundError, ProcessLookupError):
        pass
    return children


def proc_parents(known):
    children = defaultdict(list)
    with os.scandir("/proc") as entries:
        for entry in entries:
            if not entry.name.isdecimal():
                continue
            pid = int(entry.name)
            try:
                # comm 可含空格、换行和右括号；最后一个右括号才结束该字段。
                child_stat = read(entry.path + "/stat").rsplit(b")", 1)[1].split()
            except PermissionError:
                # hidepid=1：只略过确认不属于当前用户、也不在已知进程树里的进程。
                if pid in known:
                    raise
                try:
                    owner = entry.stat(follow_symlinks=False).st_uid
                except (FileNotFoundError, ProcessLookupError):
                    continue
                if owner == os.geteuid():
                    raise
                continue
            except (FileNotFoundError, ProcessLookupError):
                continue
            children[int(child_stat[1])].append(pid)
    return children


def check_proc_watch(p):
    """优先只读本进程树的驻留与换出内存、线程数。已退出的进程不再计费。"""
    try:
        pending, known = [p.pid], {p.pid}
        for pid in pending:
            children = proc_children(pid)
            if children is None:
                parents = proc_parents(known)
                # 保留直接遍历已确认的后代，再用 PPid 快照补齐其各自子树。
                for parent in pending:
                    for child in parents.get(parent, ()):
                        if child not in known:
                            known.add(child)
                            pending.append(child)
                break
            for child in children:
                if child not in known:
                    known.add(child)
                    pending.append(child)
        memory, threads = 0, 0
        for pid in pending:
            try:
                status = dict(line.split(b":", 1) for line in read(f"/proc/{pid}/status").split(b"\n")
                              if b":" in line)
                if b"VmRSS" not in status:
                    # status 的 State 与内存字段并非一个快照：进程可在读取时释放地址空间。
                    # statm 总是给出驻留页数；地址空间已释放时为零。
                    pages = read(f"/proc/{pid}/statm").split()
                    if len(pages) != 7:
                        raise ValueError("statm 字段不完整")
                    memory += int(pages[1]) * os.sysconf("SC_PAGE_SIZE")
            except (FileNotFoundError, ProcessLookupError):
                if pid == p.pid and p.poll() is None:
                    raise Fault("SANDBOX", "/proc", "读不到仍在运行的沙箱根进程")
                continue
            for field in (b"VmRSS", b"VmSwap"):
                if field in status:
                    value, unit = status[field].split()
                    if unit != b"kB":
                        raise ValueError("%s 单位不是 kB" % field.decode())
                    memory += int(value) * 1024
            threads += int(status[b"Threads"])
            if memory > SANDBOX_MAX_RSS_BYTES or threads > SANDBOX_MAX_PROCS:
                raise Fault("RESOURCE_LIMIT", p.pid, "沙箱进程树超限：RSS+Swap %d/%d 字节，线程 %d/%d" %
                            (memory, SANDBOX_MAX_RSS_BYTES, threads, SANDBOX_MAX_PROCS))
    except (OSError, IndexError, KeyError, ValueError) as e:
        raise Fault("SANDBOX", "/proc", "无法核对沙箱进程树：%s" % e) from None


def call(argv, timeout, code, tag, merge=False, *, proc_watch=False, input=None, startup_fd=None, exporter=None, **kw):
    """并发读两路输出与喂入输入；超时或越限立即杀整个进程组。"""
    data = memoryview(input) if input is not None else None
    if merge and data is not None:
        raise ValueError("合并构建日志的子进程不接受标准输入")
    try:
        p = spawn_child(argv, stdin=subprocess.PIPE if data else subprocess.DEVNULL,
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT if merge else subprocess.PIPE, **kw)
    except OSError as e:
        raise Fault("SANDBOX" if startup_fd is not None else code, argv[0],
                    "%s: %s" % (type(e).__name__, e.strerror or e))
    deadline = time.monotonic() + timeout
    next_scan = 0.0
    out = PipeOutput(BUILD_LOG_LIMIT, "BUILD_OUTPUT_LIMIT", argv[0], tag, "构建合并输出") if merge else \
        PipeOutput(STDOUT_LIMIT, "OUTPUT_LIMIT", argv[0], tag, "stdout", capture=True)
    err = PipeOutput(STDERR_LIMIT, "OUTPUT_LIMIT", argv[0], tag, "stderr")
    if exporter is not None:
        out = exporter
        err = PipeOutput(BUILD_LOG_LIMIT, "BUILD_OUTPUT_LIMIT", argv[0], tag, "构建合并输出")
    try:
        with selectors.DefaultSelector() as sel:
            for pipe, stream in ((p.stdout, out), (p.stderr, err), (p.stdin, None)):
                if pipe is not None:
                    os.set_blocking(pipe.fileno(), False)
                    sel.register(pipe, selectors.EVENT_WRITE if stream is None else selectors.EVENT_READ, stream)
            offset = 0
            while True:
                now = time.monotonic()
                if proc_watch and now >= next_scan:
                    check_proc_watch(p)
                    next_scan = time.monotonic() + DISK_POLL_SECONDS
                left = deadline - time.monotonic()
                if left <= 0:
                    raise Fault(code, argv[0], "超时（%g 秒）" % timeout)
                if not sel.get_map() and p.poll() is not None:
                    break
                delay = min(left, max(0, next_scan - time.monotonic())) if proc_watch else left
                if not sel.get_map():
                    try:
                        p.wait(timeout=delay)
                    except subprocess.TimeoutExpired:
                        pass
                    continue
                for key, _ in sel.select(delay):
                    pipe, stream = key.fileobj, key.data
                    try:
                        if stream is None:
                            try:
                                offset += os.write(key.fd, data[offset:offset + PIPE_CHUNK_BYTES])
                            except BrokenPipeError:
                                offset = len(data)
                            done = offset == len(data)
                        else:
                            done = not stream.read(key.fd)
                    except BlockingIOError:
                        continue
                    if done:
                        sel.unregister(pipe)
                        pipe.close()
    except BaseException:
        kill_group(p)
        p.wait()
        raise
    finally:
        for pipe in (p.stdin, p.stdout, p.stderr):
            if pipe is not None:
                pipe.close()
        STATE["child"] = None
    return subprocess.CompletedProcess(argv, p.returncode, None if merge or exporter is not None else out.data)


# ---- git 对象 ----

def git_argv(ctx, *args, allow_one=False):
    argv = [*GIT_PREFIX, *GIT_MEMORY_CONFIG]
    if ctx is not None:
        argv += [b"-C", ctx.repo, b"-c", b"advice.graftFileDeprecated=false"]
    argv.extend(args)
    if sys.platform == "linux":
        if allow_one:
            # prlimit 启动失败也退出 1；仅把已经执行的 Git 的退出 1 转为 42。
            argv = [b"/bin/sh", b"-c", b'"$@"; case $? in 1) exit 42;; 42) exit 125;; *) exit $?;; esac',
                    b"git-status", *argv]
        return [PRLIMIT, kernel_limit(b"as", resource.RLIMIT_AS, GIT_MAX_AS_BYTES), b"--", *argv]
    return argv


def require_git():
    p = call(git_argv(None, b"--version"), 60, "GIT", "git", env=GIT_ENV)
    if p.returncode:
        raise Fault("GIT", b"git", "git --version 退出 %d" % p.returncode)
    m = re.fullmatch(rb"git version ([0-9]{1,6})\.([0-9]{1,6})\.([0-9]{1,6})(?:[ .-][^\r\n]*)?",
                     p.stdout.strip())
    if not m or tuple(map(int, m.groups())) < (2, 30, 0):
        raise Fault("GIT_VERSION", "git", "只读离线验证需要 Git >= 2.30.0")


def git(ctx, *args, data=None, ok=(0,)):
    argv = git_argv(ctx, *args, allow_one=1 in ok)
    kw = {"input": data} if data is not None else {}
    p = call(argv, TIMEOUT["git"], "GIT", "git", env=GIT_ENV, **kw)
    if sys.platform == "linux" and p.returncode == 1:
        raise Fault("GIT", args[0], "Git 或 prlimit 退出 1")
    rc = 1 if sys.platform == "linux" and 1 in ok and p.returncode == 42 else p.returncode
    if rc not in ok:
        raise Fault("GIT", args[0], "git 退出 %d" % p.returncode)
    return rc, bytes(p.stdout)


def commit(ctx, rev):
    # 解引用表达式（包括 Git ^{commit}）会读取对象正文或走历史；此处只解析名字。
    if re.search(rb"[\^~:\x00-\x20\x7f]|@\{|\.\.", rev):
        raise Fault("BAD_REV", rev, "要求直接指向提交的引用或对象名")
    rc, out = git(ctx, b"rev-parse", b"--verify", b"--quiet", b"--end-of-options", rev, ok=(0, 1))
    if rc or not OID.fullmatch(out.strip()):
        raise Fault("BAD_REV", rev, "解析不出提交")
    oid = out.strip()
    size = object_sizes(ctx, [oid], b"commit", bad_kind="BAD_REV")[oid]
    if size > MAX_COMMIT_BYTES:
        raise Fault("COMMIT_LIMIT", oid, "提交 %d 字节，超过 %d 字节上限" % (size, MAX_COMMIT_BYTES))
    return oid


def object_at(ctx, rev, path):
    rc, out = git(ctx, b"rev-parse", b"--verify", b"--quiet", b"--end-of-options", rev + b":" + path, ok=(0, 1))
    return None if rc else out.strip()


def tree(ctx, rev, path):
    """`<提交>:<路径>` 下的全部条目 [(相对路径, 模式, 类型, 对象)]，不经检出、不读 .gitattributes。"""
    out = git(ctx, b"ls-tree", b"-r", b"-z", b"--end-of-options", rev + b":" + path)[1]
    entries = []
    for rec in out.split(b"\0")[:-1]:
        m = TREE_ENTRY.fullmatch(rec)
        if not m:
            raise Fault("GIT", b"ls-tree", "输出无法解读")
        mode, kind, oid, rel = m.groups()
        entries.append((rel, mode, kind, oid))
    return entries


def object_sizes(ctx, oids, kind, *, bad_kind="GIT"):
    """仅仅读对象元数据，逐项核对对象名、类型和字节数。"""
    uniq = sorted(set(oids))
    if not all(OID.fullmatch(oid) for oid in uniq):
        raise Fault("GIT", b"cat-file", "对象名不合法")
    out = git(ctx, b"cat-file", b"--batch-check=%(objectname) %(objecttype) %(objectsize)",
              data=b"".join(o + b"\n" for o in uniq))[1].split(b"\n")
    if len(out) != len(uniq) + 1 or out[-1]:
        raise Fault("GIT", b"cat-file", "对象元数据行数不符或缺尾换行")
    sizes = {}
    for oid, line in zip(uniq, out):
        head = line.split(b" ")
        if len(head) != 3 or head[0] != oid or not re.fullmatch(rb"[0-9]{1,20}", head[2]):
            raise Fault("GIT", oid, "对象元数据无法解读或对象缺失")
        if head[1] != kind:
            raise Fault(bad_kind, oid, "对象不是 " + kind.decode())
        sizes[oid] = int(head[2])
    return sizes


def blob_sizes(ctx, oids):
    """总量按写出的文件计，同一个 blob 写两次也计两次。"""
    sizes = object_sizes(ctx, oids, b"blob")
    for oid, size in sizes.items():
        if size > MAX_BLOB_BYTES:
            raise Fault("FETCH_LIMIT", oid, "单文件 %d 字节，超过 %d 字节上限" % (size, MAX_BLOB_BYTES))
    total = sum(sizes[oid] for oid in oids)
    if total > MAX_FETCH_BYTES:
        raise Fault("FETCH_LIMIT", b"cat-file", "待取文件共 %d 字节，超过 %d 字节上限" % (total, MAX_FETCH_BYTES))
    return sizes


@contextmanager
def blob_stream(ctx, oids, sizes):
    """一个 batch 进程按请求顺序送原始内容；调用方逐对象、逐块消费，不把整批放进内存。"""
    deadline = time.monotonic() + TIMEOUT["git"]

    def remaining():
        left = deadline - time.monotonic()
        if left <= 0:
            raise Fault("GIT", b"cat-file", "读取对象超时")
        return left

    # 请求经临时文件送入，避免同时向两个有界管道读写而互锁。
    with tempfile.TemporaryFile(dir=ctx.workdir) as request:
        for oid in oids:
            request.write(oid + b"\n")
        request.seek(0)
        try:
            p = spawn_child(git_argv(ctx, b"cat-file", b"--batch"), env=GIT_ENV, stdin=request,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        except OSError as e:
            raise Fault("GIT", b"cat-file", e.strerror) from e
        try:
            with p.stdout as pipe, p.stderr as err, selectors.DefaultSelector() as sel:
                fd = pipe.fileno()
                diagnostics = PipeOutput(STDERR_LIMIT, "OUTPUT_LIMIT", b"git", "git", "stderr")
                for stream in (pipe, err):
                    os.set_blocking(stream.fileno(), False)
                    sel.register(stream, selectors.EVENT_READ)

                def take(n):
                    while sel.get_map():
                        events = sel.select(remaining())
                        if not events:
                            raise Fault("GIT", b"cat-file", "读取对象超时")
                        chunk = None
                        for key, _ in events:
                            try:
                                if key.fd == fd:
                                    chunk = os.read(fd, n)
                                    if not chunk:
                                        sel.unregister(pipe)
                                elif not diagnostics.read(key.fd):
                                    sel.unregister(err)
                            except BlockingIOError:
                                continue
                        if chunk:
                            return chunk
                    return b""

                def expect(want, oid):
                    # 头行和尾换行长度已知；不允许元数据与实际响应不符。
                    while want:
                        piece = take(len(want))
                        if not piece or not want.startswith(piece):
                            raise Fault("GIT", oid, "对象头或尾换行与预检不符")
                        want = want[len(piece):]

                def chunks(oid):
                    left = sizes[oid]
                    expect(b"%s blob %d\n" % (oid, left), oid)
                    while left:
                        data = take(min(left, BLOB_CHUNK_BYTES))
                        if not data:
                            raise Fault("GIT", oid, "对象内容提前结束")
                        left -= len(data)
                        yield data
                    expect(b"\n", oid)

                yield chunks
                if take(1):
                    raise Fault("GIT", b"cat-file", "输出多出字节")
            if p.wait(timeout=remaining()):
                raise Fault("GIT", b"cat-file", "git 退出 %d" % p.returncode)
        except subprocess.TimeoutExpired:
            raise Fault("GIT", b"cat-file", "读取对象超时") from None
        finally:
            if p.returncode is None:
                kill_group(p)
                p.wait()
            STATE["child"] = None


def blobs(ctx, oids):
    """预检、工具链、声明锁等需在内存使用的少量对象，也先检查大小。"""
    uniq = sorted(set(oids))
    sizes = blob_sizes(ctx, uniq)
    with blob_stream(ctx, uniq, sizes) as chunks:
        return {oid: b"".join(chunks(oid)) for oid in uniq}


# ---- JSON：严格 UTF-8、拒绝重复键、拒绝孤立代理项与非有限数 ----

def unique_object(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError("重复键")
        obj[key] = value
    return obj


def reject_constant(name):
    raise ValueError("非有限数 %s" % name)


def finite_float(token):
    value = float(token)
    if not math.isfinite(value):
        raise ValueError("non-finite float")
    return value


def no_surrogates(value):
    stack = [value]
    while stack:
        item = stack.pop()
        if isinstance(item, str):
            if any(0xD800 <= ord(c) <= 0xDFFF for c in item):
                return False
        elif isinstance(item, list):
            stack.extend(item)
        elif isinstance(item, dict):
            stack.extend(item.keys())
            stack.extend(item.values())
    return True


def strict_json(data, code, what):
    try:
        value = json.loads(data.decode("utf-8"), object_pairs_hook=unique_object,
                           parse_constant=reject_constant, parse_float=finite_float)
    except (UnicodeDecodeError, ValueError, RecursionError) as e:
        raise Fault(code, what, "JSON 无法解读：%s" % type(e).__name__)
    if not no_surrogates(value):
        raise Fault(code, what, "JSON 字符串含孤立代理项")
    return value


# ---- 文件系统 ----

def mkdir(path, mode):
    os.mkdir(path, mode)
    os.chmod(path, mode)


def write_files(root, files, *, remaining=None):
    """逐个写字节串或字节块流；文件 0644、目录 0755，已存在或遇到符号链接即失败。"""
    made = set()
    for rel, data in files:
        if remaining is not None:
            remaining()
        parts = rel.split("/")
        for i in range(1, len(parts)):
            d = os.path.join(root, *parts[:i])
            if d not in made:
                if not os.path.isdir(d) or os.path.islink(d):
                    mkdir(d, 0o755)
                made.add(d)
        fd = os.open(os.path.join(root, *parts), os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o644)
        try:
            os.fchmod(fd, 0o644)
            for chunk in (data,) if isinstance(data, bytes) else data:
                view = memoryview(chunk)
                while view:
                    if remaining is not None:
                        remaining()
                    view = view[os.write(fd, view[:BLOB_CHUNK_BYTES]):]
        finally:
            os.close(fd)


def read(path):
    with open(path, "rb") as f:
        return f.read()


def inside(a, b):
    return a == b or a.startswith(b.rstrip(os.sep) + os.sep)


def bad_search_path(path):
    return any(ch in path for ch in ":\r\n\0")


Mount = namedtuple("Mount", "id parent dev root point")
NSFS_ROOT = re.compile(rb"[a-z][a-z_]*:\[[0-9]+\]")


def parse_mountinfo(data):
    def path(field, *, nsfs_root=False):
        decoded = re.sub(rb"\\([0-7]{3})", lambda m: bytes([int(m[1], 8)]), field)
        if not decoded.startswith(b"/"):
            if not (nsfs_root and NSFS_ROOT.fullmatch(field)):
                raise ValueError("mountinfo 路径不是绝对路径")
        if b"\0" in decoded:
            raise ValueError("mountinfo 路径含 NUL")
        return os.fsdecode(decoded)

    mounts = []
    for line in data.split(b"\n"):
        if not line:
            continue
        # 内核用 ASCII 空格分隔；路径内的 CR、VT、FF 不转义。
        fields = line.split(b" ")
        if len(fields) < 10 or not all(fields[:6]):
            raise ValueError("mountinfo 固定字段不完整")
        end = fields.index(b"-", 6)
        if len(fields) != end + 4 or not all(fields[6:end]) or not fields[end + 1]:
            raise ValueError("mountinfo 字段数错误")
        major, minor = fields[2].split(b":")
        if not all(n.isdigit() for n in (fields[0], fields[1], major, minor)):
            raise ValueError("mountinfo 挂载 ID 或设备号不是 ASCII 数字")
        point = path(fields[4])
        nsfs_root = (fields[end + 1] == b"nsfs" and major == b"0" and
                     bool(os.path.normpath(point).lstrip("/")))
        mounts.append(Mount(int(fields[0]), int(fields[1]), (int(major), int(minor)),
                            path(fields[3], nsfs_root=nsfs_root), point))
    if not any(m.point == "/" for m in mounts):
        raise ValueError("mountinfo 缺少根挂载")
    return mounts


def host_mounts(code, obj):
    if sys.platform != "linux":
        return []
    try:
        return parse_mountinfo(read("/proc/self/mountinfo"))
    except (OSError, ValueError) as e:
        raise Fault(code, obj, "无法核对宿主挂载表：%s" % type(e).__name__) from e


def mount_origin(path, mounts):
    """按路径段取最长挂载点；同点叠挂时使用没有被下一层遮住的挂载。"""
    path = os.path.normpath(path)
    covering = defaultdict(list)
    for mount in mounts:
        if inside(path, mount.point):
            covering[mount.point].append(mount)
    if not covering:
        return None, None
    mount = None
    for point in sorted(covering, key=len):
        same_point = covering[point]
        if mount is None:
            ids = {m.id for m in same_point}
            mount = next(m for m in same_point if m.parent not in ids or m.parent == m.id)
        else:
            # 上层改向后，旧分支更深的挂载虽仍在表里，已不是 P 的来源。
            next_mount = next((m for m in same_point if m.parent == mount.id), None)
            if next_mount is None:
                continue
            mount = next_mount
        children = {m.parent: m for m in same_point if m.parent != m.id}
        while mount.id in children:
            mount = children[mount.id]
    source = os.path.normpath(os.path.join(mount.root, os.path.relpath(path, mount.point)))
    return mount, (mount.dev, source)


def visible_submounts(path, mounts):
    points = dict.fromkeys(m.point for m in mounts if m.point != path and inside(m.point, path))
    for point in points:
        mount, _ = mount_origin(point, mounts)
        if mount is not None and mount.point == point:
            yield point


def subtree_origins(path, mounts):
    points = (path, *visible_submounts(path, mounts))
    return tuple(origin for point in points if (origin := mount_origin(point, mounts)[1]) is not None)


def origin_overlaps(a, b):
    return a[0] == b[0] and (inside(a[1], b[1]) or inside(b[1], a[1]))


def paths_overlap(left, right, mounts):
    left, right = os.path.normpath(left), os.path.normpath(right)
    if inside(left, right) or inside(right, left):
        return True
    a, b = subtree_origins(left, mounts), subtree_origins(right, mounts)
    return any(origin_overlaps(x, y) for x in a for y in b)


def submount(path, mounts):
    return next((m.point for m in mounts if m.point != path and inside(m.point, path)), None)


def step_remaining(name, code, number):
    timeout = TIMEOUT[name]
    deadline = time.monotonic() + timeout

    def remaining():
        left = deadline - time.monotonic()
        if left <= 0:
            raise Fault(code, name, "超时：第 %d 步总耗时超过 %d 秒" % (number, timeout))
        return left

    return remaining


# ---- 沙箱 ----

def kernel_limit(option, kind, wanted):
    cur_soft, cur_hard = resource.getrlimit(kind)
    eff_hard = wanted if cur_hard == resource.RLIM_INFINITY else min(wanted, cur_hard)
    eff_soft = eff_hard if cur_soft == resource.RLIM_INFINITY else min(eff_hard, cur_soft)
    return b"--%s=%d:%d" % (option, eff_soft, eff_hard)


def seccomp_policy():
    machine = os.uname().machine
    if machine not in SECCOMP_ARCHES:
        raise Fault("SANDBOX", machine, "没有对应的 seccomp 策略")
    column = 1 if machine == "x86_64" else 2
    return SECCOMP_ARCHES[machine], {entry[0]: entry[column] for entry in SECCOMP_SYSCALLS}


def seccomp_bpf(arch, syscalls):
    # classic BPF: LD W ABS；JEQ/JGE K；RET K。seccomp_data 的 nr、arch 位于偏移 0、4。
    load, eq, ge, ret = 0x20, 0x15, 0x35, 0x06
    deny, allow = 0x00050000 | errno.EPERM, 0x7FFF0000
    instructions = [(load, 0, 0, 4), (eq, 1, 0, arch), (ret, 0, 0, deny), (load, 0, 0, 0)]
    if arch == AUDIT_ARCH_X86_64:  # x32 与原生 x86_64 共用 audit arch，另查 syscall 编号标记。
        instructions += [(ge, 0, 1, 0x40000000), (ret, 0, 0, deny),
                         # Linux 5.4 之前也接受 512–547 内不带标记的 x32 调用。
                         (ge, 0, 2, 512), (ge, 1, 0, 548), (ret, 0, 0, deny)]
    for nr in syscalls.values():
        instructions += [(eq, 0, 1, nr), (ret, 0, 0, deny)]
    instructions.append((ret, 0, 0, allow))
    return b"".join(struct.pack("=HBBI", *insn) for insn in instructions)


@contextmanager
def seccomp_pipe():
    payload = seccomp_bpf(*seccomp_policy())
    reader, writer = os.pipe()
    try:
        try:
            if os.write(writer, payload) != len(payload):
                raise Fault("SANDBOX", "seccomp", "无法完整写入 BPF 策略")
        finally:
            os.close(writer)
        yield reader
    finally:
        os.close(reader)


def isolated_system_origin(origin, system_roots, host):
    return not any(origin_overlaps(origin, (other.dev, other.root)) and
                   not any(inside(other.point, allow) for allow in system_roots) for other in host)


def allowed_system_source(origin, system_roots, slash_origin, hidden_origins, host):
    if origin is None or any(origin_overlaps(origin, hidden) for hidden in hidden_origins):
        return False
    dev, root = origin
    if slash_origin is not None and dev == slash_origin[0]:
        if not inside(root, slash_origin[1]):
            return False
        rel = os.path.relpath(root, slash_origin[1])
        mapped = os.path.normpath("/" + rel)
        return any(inside(mapped, allow) for allow in system_roots)
    if not isolated_system_origin(origin, system_roots, host):
        return False
    if root == "/":
        return True
    # 外盘子树须有可见、隔离的系统整根挂载作来源；单独一个 bind 不建立信任。
    return any(other.dev == dev and other.root == "/" and
               any(inside(other.point, allow) for allow in system_roots) and
               mount_origin(other.point, host)[0] == other and
               isolated_system_origin((dev, "/"), system_roots, host) for other in host)


def allowed_submount_origin(point, system_roots, system_origins, slash_origin, hidden_origins, host):
    origin = mount_origin(point, host)[1]
    if origin is None or any(origin_overlaps(origin, hidden) for hidden in hidden_origins):
        return False
    dev, root = origin
    if any(dev == allowed_dev and inside(root, allowed_root) for allowed_dev, allowed_root in system_origins):
        return True
    if (slash_origin is not None and dev == slash_origin[0]) or root != "/":
        return False
    # 独立文件系统的整根可挂在系统目录内，但同一设备不得另在白名单之外出现。
    return isolated_system_origin(origin, system_roots, host)


def toolchain_binds(prefix):
    required = [os.path.join(prefix, rel) for rel in TOOLCHAIN_REQUIRED_DIRS]
    optional = (os.path.join(prefix, rel) for rel in TOOLCHAIN_OPTIONAL_DIRS)
    return [("--ro-bind", path, path) for path in (*required, *filter(os.path.lexists, optional))]


def sandbox_mounts(ctx, binds, *, build, toolchain=None):
    """空根只挂系统运行所需路径和当前步骤的输入；不从宿主机根目录继承任何东西。"""
    mounts = [("--bind", os.path.join(ctx.workdir, "step6", "mnt-tmp"), "/tmp")] if build else []
    mounts.append(("--ro-bind", "/usr", "/usr"))
    system_roots = ["/usr"]
    for path in ("/bin", "/lib", "/lib64", "/lib32", "/sbin"):
        if os.path.islink(path):
            mounts.append(("--symlink", os.readlink(path), path))
        elif os.path.isdir(path):
            mounts.append(("--ro-bind", path, path))
            system_roots.append(path)
    for path in ("/etc/ld.so.cache", "/etc/ld.so.conf", "/etc/ld.so.conf.d",
                 "/etc/alternatives", "/etc/passwd", "/etc/group"):
        if os.path.exists(path):
            mounts.append(("--ro-bind", path, path))
            system_roots.append(path)
    mask_paths = MODULE_MASK_PATHS if "/lib" in system_roots else MODULE_MASK_PATHS[:1]
    masked = [p for p in mask_paths if os.path.isdir(p) and not os.path.islink(p) and os.path.realpath(p) == p]
    for path in masked:
        mounts.extend((("--size", str(RO_TMPFS_BYTES)), ("--tmpfs", path), ("--remount-ro", path)))
    explicit = len(mounts)
    mounts += binds
    if prefix := toolchain or getattr(ctx, "prefix", None):
        # 独立安装的父路径由 bwrap 建立；也遮掉 /usr/local 等已经由系统绑定带入的兄弟项。
        overlay = any(prefix != path and inside(prefix, path) for path in system_roots)
        if overlay:
            mounts.extend((("--size", str(RO_TMPFS_BYTES)), ("--tmpfs", prefix)))
        mounts.extend(toolchain_binds(prefix))
        if overlay:
            mounts.append(("--remount-ro", prefix))
    host = host_mounts("SANDBOX", "mountinfo")
    slash_origin = mount_origin("/", host)[1]
    hidden_origins = [origin for path in HIDDEN_HOST_ROOTS for p in {path, os.path.realpath(path)}
                      for origin in subtree_origins(p, host)]
    system_origins = []
    for src in system_roots:
        origin = mount_origin(os.path.realpath(src), host)[1]
        if not allowed_system_source(origin, system_roots, slash_origin, hidden_origins, host):
            raise Fault("SANDBOX", src, "系统只读挂载源不在允许的系统来源内")
        system_origins.append(origin)
    policies = [(root, False) for root in ctx.repo_paths]
    policies += [(ctx.packages, True), (ctx.workdir, True)]
    if trusted := getattr(ctx, "trusted_dir", None):
        policies.append((trusted, not build))
    protected = [(root, os.path.realpath(root), allow) for root, allow in policies]
    for index, (kind, *parts) in enumerate(mounts):
        if kind not in ("--bind", "--ro-bind"):
            continue
        src, dst = parts
        real = os.path.realpath(src)
        # 显式选取的源可位于工作区或依赖内；递归带入的子挂载不继承这一许可。
        selected = (build and index == 0) or explicit <= index < explicit + len(binds)
        for point in visible_submounts(real, host):
            if any(paths_overlap(point, root_real, host) for _, root_real, _ in protected):
                raise Fault("SANDBOX", point, "沙箱递归挂载会带入与受保护路径重叠的子挂载")
            if dst == real and any(inside(point, path) for path in masked):
                continue
            if not allowed_submount_origin(point, system_roots, system_origins, slash_origin, hidden_origins, host):
                raise Fault("SANDBOX", point, "沙箱递归挂载会带入未允许来源的子挂载")
        for root, root_real, allow in protected:
            if selected and allow and inside(src, root) and inside(real, root_real):
                continue
            if paths_overlap(real, root_real, host):
                raise Fault("SANDBOX", src, "沙箱挂载源与受保护路径重叠：" + root)
    ro_size = os.fsencode(str(RO_TMPFS_BYTES))
    tmp_ro = [] if build else [b"--remount-ro", b"/tmp"]
    tmp_mount = [] if build else [b"--size", ro_size, b"--tmpfs", b"/tmp", b"--dir", b"/tmp/home"]
    return [b"bwrap", *tmp_mount, b"--dev", b"/dev", b"--size", ro_size, b"--tmpfs", b"/dev/shm",
            # 不暴露可分配伪终端的 devpts；保留 /dev/null 等独立设备。
            b"--size", ro_size, b"--tmpfs", b"/dev/pts", b"--remount-ro", b"/dev/pts",
            b"--proc", b"/proc", b"--remount-ro", b"/proc", *(os.fsencode(a) for mount in mounts for a in mount),
            b"--remount-ro", b"/", b"--remount-ro", b"/dev", b"--remount-ro", b"/dev/shm", *tmp_ro]


def sandbox_limits(file_bytes=BUILD_FILE_BYTES):
    return [kernel_limit(b"as", resource.RLIMIT_AS, SANDBOX_MAX_AS_BYTES),
            kernel_limit(b"nproc", resource.RLIMIT_NPROC, SANDBOX_MAX_NPROC),
            kernel_limit(b"fsize", resource.RLIMIT_FSIZE, file_bytes)]


def sandbox(ctx, argv, binds, env, cwd, timeout, code, tag, merge=False, *, limits=None, exporter=None, premount=None,
            toolchain=None):
    """bwrap：最小挂载、断网、清环境；沙箱顶层进程被信号终止统一归入无法判定。"""
    fs = os.fsencode
    args = sandbox_mounts(ctx, binds, build=premount is not None or exporter is not None, toolchain=toolchain)
    args.append(b"--clearenv")
    base = {"HOME": "/tmp/home", "TMPDIR": "/tmp", "LANG": "C.UTF-8",
            "LEAN_NUM_THREADS": "4", "PATH": "/usr/bin:/bin"}
    if prefix := getattr(ctx, "prefix", None):
        base["PATH"] = os.path.join(prefix, "bin") + ":" + base["PATH"]
    for key, value in {**base, **env}.items():
        args += [b"--setenv", fs(key), fs(value)]
    limits = sandbox_limits() if limits is None else limits
    # prlimit 失败不会启动 bwrap；独立的 bwrap 回执区分启动故障和命令自身的退出码。
    info, writer = os.pipe2(os.O_CLOEXEC | os.O_NONBLOCK)
    try:
        with seccomp_pipe() as policy:
            if exporter is not None:
                args.append(b"--as-pid-1")
            if premount is not None:
                args = [b"/usr/bin/unshare", b"-U", b"-r", b"-m", b"/usr/bin/python3", b"-I", fs(premount),
                        *args, b"--uid", b"65534", b"--gid", b"65534"]
            args += [b"--info-fd", fs(str(writer)), b"--unshare-all", b"--unshare-user", b"--disable-userns",
                     b"--add-seccomp-fd", fs(str(policy)), b"--die-with-parent", b"--new-session",
                     b"--chdir", fs(cwd), b"--", *(fs(a) for a in argv)]
            p = call([PRLIMIT, *limits, b"--", *args], timeout, code, tag, merge=merge, exporter=exporter,
                     proc_watch=True, startup_fd=info, pass_fds=(writer, policy), env={"PATH": GIT_ENV["PATH"]})
        os.close(writer)
        writer = None
        try:
            started = bool(os.read(info, 4096))
        except BlockingIOError:
            started = False
        if not started:
            raise Fault("SANDBOX", argv[0], "prlimit、预挂载或 bwrap 未完成启动（退出 %d）" % p.returncode)
    finally:
        if writer is not None:
            os.close(writer)
        os.close(info)
    if p.returncode >= 128 or p.returncode < 0:
        raise Fault("SIGNAL", argv[0], "沙箱内进程被信号终止（退出 %d）" % p.returncode)
    return p


# ---- 第 1 步：预检（第一片，取自受信提交） ----

def unescape(obj):
    """预检把对象栏转义成 `\\xNN`；还原成原字节，再由 safe() 统一转义，避免二次转义。"""
    return re.sub(rb"\\x([0-9a-f]{2})", lambda m: bytes([int(m[1], 16)]), obj)


def step_precheck(ctx):
    path = os.path.join(ctx.workdir, "step1")
    mkdir(path, 0o700)
    oid = object_at(ctx, ctx.trusted, TRUSTED_CODE[1])
    write_files(path, [("precheck.py", blobs(ctx, [oid])[oid])])
    argv = [sys.executable, "-I", os.path.join(path, "precheck.py"), *([FLAG] if ctx.approved else []),
            ctx.repo, ctx.base, ctx.head, ctx.branch]
    p = call(argv, TIMEOUT["precheck"], "PRECHECK", "precheck",
             env={"PATH": GIT_ENV["PATH"]})
    lines = bytes(p.stdout).split(b"\n")
    if lines[-1] != b"":
        raise Fault("PRECHECK_OUTPUT", b"stdout", "预检输出没有以换行结尾")
    lines = lines[:-1]
    if p.returncode == 0 and len(lines) == 1 and lines[0].startswith(b"PRECHECK GREEN OK " + ctx.head + b" role="):
        note = lines[0][len(b"PRECHECK GREEN OK ") + len(ctx.head) + 1:]
        ctx.prechecked_role = note.removeprefix(b"role=")
        return [], note
    reds = [PRECHECK_RED.fullmatch(line) for line in lines]
    if p.returncode == 1 and reds and all(reds):
        return [(m[1].decode(), unescape(m[2]), m[3].decode("utf-8", "surrogateescape")) for m in reds], ""
    raise Fault("PRECHECK_EXIT", b"precheck.py", "预检退出 %d，输出 %d 行，无法解读为绿或红" % (p.returncode, len(lines)))


# ---- 第 2 步：取料 ----

def direct_packages(path):
    try:
        config = tomllib.loads(read(path).decode("utf-8"))
    except (UnicodeDecodeError, tomllib.TOMLDecodeError):
        # 无效构建配置仍由第 6 步的 Lake 诊断判 BUILD_WFAIL。
        return []
    requires = config.get("require", [])
    if not isinstance(requires, list) or not all(
            isinstance(dep, dict) and isinstance(dep.get("name"), str) and PACKAGE.fullmatch(dep["name"])
            for dep in requires):
        raise Fault("INPUT", "formal_math/lakefile.toml", "直接依赖的包名或格式不合")
    return [dep["name"] for dep in requires]


def valid_git_pin(kind, rev):
    return (kind == "git" and isinstance(rev, str) and rev.isascii() and
            OID.fullmatch(rev.lower().encode("ascii")) is not None)


def manifest_packages(manifest):
    """返回清单顺序中的包元数据。直接依赖也必须有清单版本，不能检查未钉选的缓存。"""
    obj = "formal_math/lake-manifest.json"
    entries = manifest.get("packages") if isinstance(manifest, dict) else None
    if not isinstance(entries, list):
        raise Fault("PACKAGES", obj, "包清单必须含 packages 数组")
    packages = {}
    for item in entries:
        name = item.get("name") if isinstance(item, dict) else None
        if not isinstance(name, str) or not PACKAGE.fullmatch(name) or name in packages:
            raise Fault("PACKAGES", obj, "包名不合文法或重复")
        rev, config, url = item.get("rev"), item.get("configFile"), item.get("url")
        if not valid_git_pin(item.get("type"), rev):
            raise Fault("PACKAGES", name, "依赖包必须是 git 类型且 rev 为 40 或 64 位十六进制 OID")
        if not isinstance(config, str) or not config.endswith((".toml", ".lean")):
            raise Fault("PACKAGES", name, "依赖包 configFile 必须指向 Lake TOML 或 Lean 配置")
        if not isinstance(url, str) or not url or any(unicodedata.category(c) == "Cc" for c in url):
            raise Fault("PACKAGES", name, "依赖包 URL 缺失或含控制字符")
        packages[name] = (rev.lower().encode("ascii"), item.get("subDir"), config, url)
    return packages


def package_link(root, path):
    target = os.readlink(path)
    if os.path.isabs(target):
        raise Fault("PACKAGES", path, "依赖包不允许绝对符号链接")
    if (not inside(os.path.normpath(os.path.join(os.path.dirname(path), target)), root) or
            not inside(os.path.realpath(path, strict=True), root)):
        raise Fault("PACKAGES", path, "依赖包符号链接解析到包外")


def check_package_links(path):
    # 先于 Git 和 Lake 检查整个包（含 .git、源码、.lake），不跟随目录链接。
    ignores = []
    stack = [path]
    while stack:
        with os.scandir(stack.pop()) as entries:
            for entry in entries:
                if entry.is_symlink():
                    package_link(path, entry.path)
                elif entry.is_dir(follow_symlinks=False):
                    stack.append(entry.path)
                elif not entry.is_file(follow_symlinks=False):
                    raise Fault("PACKAGES", entry.path, "依赖缓存不能包含设备、管道或套接字")
                elif entry.name == ".gitignore" and not inside(entry.path, os.path.join(path, ".git")):
                    ignores.append(os.fsencode(os.path.relpath(entry.path, path)))
    return ignores


def package_path(root, base, rel, field, *, no_links=False, allow_missing=False):
    if (not isinstance(rel, str) or not rel or bad_search_path(rel) or os.path.isabs(rel) or
            ".." in rel.split("/")):
        raise Fault("PACKAGES", base, f"{field} 必须是包内的相对路径，不能有 ..")
    path = os.path.join(base, rel)
    current = base
    missing = False
    for part in rel.split("/"):
        current = os.path.join(current, part)
        try:
            mode = os.lstat(current).st_mode
        except FileNotFoundError:
            if not allow_missing:
                raise
            missing = True
            break
        if stat.S_ISLNK(mode):
            if no_links:
                raise Fault("PACKAGES", current, f"{field} 不允许符号链接")
            if os.path.isabs(os.readlink(current)):
                raise Fault("PACKAGES", current, f"{field} 不允许绝对符号链接")
    real = os.path.realpath(path, strict=not missing)
    if not inside(real, root) or bad_search_path(real):
        raise Fault("PACKAGES", path, f"{field} 解析到包外或不能加入 Lean 搜索路径")
    return real


def check_package_overlap(ctx, paths, mounts):
    packages = os.path.realpath(ctx.packages)
    # 根目录不是宿主绑定源；单独拒绝，否则每个绝对路径都与 / 重叠。
    if packages == "/" or any(paths_overlap(packages, real, mounts)
                              for path in paths for real in (path, os.path.realpath(path))):
        raise Fault("PACKAGES", ctx.packages, "依赖目录与系统挂载、工具链、仓库或工作目录重叠")


def check_mount_snapshot(ctx):
    prefix = getattr(ctx, "prefix", None) or getattr(ctx, "package_hash_prefix", None)
    mounts = host_mounts("PACKAGES", ctx.packages)
    protected = [(ctx.packages, "PACKAGES"), (ctx.workdir, "PACKAGES")]
    if prefix:
        protected.append((prefix, "TOOLCHAIN"))
    pinned = getattr(ctx, "package_mounts", {})
    for path, code in protected:
        if point := submount(path, mounts):
            raise Fault(code, point, "依赖目录、工作目录或工具链内部不允许子挂载")
        identity = mount_origin(path, mounts)
        if pinned.setdefault(path, identity) != identity:
            raise Fault(code, path, "审阅期间宿主挂载来源发生变化")
    ctx.package_mounts = pinned
    check_package_overlap(ctx, (*SYSTEM_MOUNT_ROOTS, *ctx.repo_paths, ctx.workdir, *((prefix,) if prefix else ())),
                          mounts)
    return mounts


def open_package_snapshot(ctx, packages):
    """一直持有目录锁与目录 fd；所有后续阶段都按同一根和包目录复核。"""
    check_mount_snapshot(ctx)
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
    ctx.package_fds, ctx.package_dirs, ctx.package_files = [], {}, {}
    ctx.package_search_dirs, ctx.package_views = {}, {}
    ctx.package_sidecars = {}
    ctx.package_hash_bytes = 0
    ctx.package_tree_count = 0
    ctx.package_git_objects = ctx.package_git_bytes = 0
    path = ctx.packages
    try:
        root = os.open(path, flags)
        ctx.package_fds.append(root)
        fcntl.flock(root, fcntl.LOCK_SH | fcntl.LOCK_NB)
        ctx.package_dirs[path] = root, os.fstat(root)
        for name in packages:
            path = os.path.join(ctx.packages, name)
            if not os.path.isdir(path) or os.path.islink(path):
                raise Fault("PACKAGES", path, "依赖包必须是真实目录")
            fd = os.open(name, flags, dir_fd=root)
            ctx.package_fds.append(fd)
            ctx.package_dirs[path] = fd, os.fstat(fd)
    except BlockingIOError as e:
        raise Fault("PACKAGES", path, "依赖缓存正被独占，无法取得共享锁") from e
    except OSError as e:
        raise Fault("PACKAGES", path, "无法固定依赖缓存目录：%s" % type(e).__name__) from e


def file_stamp(st):
    return st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns


def snapshot_line(tag, line):
    err = emit(2, "LOG", tag, line)
    if err is not None and STATE["output"] is None:
        STATE["output"] = (2, err)


def snapshot_text(tag, key, value):
    """长路径分段走 safe()，留出字段名和段号的空间。"""
    width = LIMIT // 2
    total = (len(value) + width - 1) // width
    for index in range(total):
        snapshot_line(tag, f"{key}[{index + 1}/{total}]={value[index * width:(index + 1) * width]}")


def snapshot_kind(st):
    return {
        stat.S_IFREG: "regular", stat.S_IFDIR: "directory", stat.S_IFLNK: "symlink",
        stat.S_IFIFO: "fifo", stat.S_IFSOCK: "socket", stat.S_IFCHR: "character", stat.S_IFBLK: "block",
    }.get(stat.S_IFMT(st.st_mode), "other")


def log_snapshot_kind(tag, expected, observed):
    snapshot_line(tag, f"first.kind={expected} mode=unavailable")
    snapshot_line(tag, f"reread.kind={snapshot_kind(observed)} mode={observed.st_mode:#o}")


def log_package_file(path, first, reread, *, pins=None, observed=None, unavailable=False,
                     dangling=False, link_target=None):
    """记录完整指纹。"""
    tag = "package-snapshot"

    def fields(fingerprint):
        real, stamp, digest = fingerprint
        return dict(zip(("real", "dev", "ino", "size", "mtime_ns", "sha256"),
                        (real, *stamp, digest.hex() if digest is not None else None)))

    prior = fields(first) if first is not None else None
    current = fields(reread) if reread is not None else None
    if prior is None or current is None:
        diff = ["presence"] if prior != current else []
    else:
        diff = [key for key in prior if current[key] is not None and prior[key] != current[key]]
    if unavailable:
        diff = [key for key in diff if key != "presence"] + ["availability"]
    if observed is not None and not stat.S_ISREG(observed.st_mode):
        diff.append("kind")
    keys = ("boundary", "optional")
    changed_pins = [key for key, old, new in zip(keys, *pins) if old != new] if pins is not None else []
    snapshot_text(tag, "path", path)
    snapshot_line(tag, "diff=[%s]" % ",".join((*diff, *changed_pins)))
    for label, values in (("first", prior), ("reread", current)):
        if values is None:
            state = "unavailable" if label == "reread" and unavailable else "missing"
            snapshot_line(tag, f"{label} {state}")
            continue
        meta = " ".join(f"{key}={value if value is not None else 'unavailable'}"
                        for key, value in values.items() if key != "real")
        state = "dangling" if label == "reread" and dangling else "present"
        snapshot_line(tag, f"{label} {state} {meta}")
        snapshot_text(tag, label + ".real", values["real"] if values["real"] is not None else "unavailable")
    if observed is not None:
        log_snapshot_kind(tag, "regular" if first is not None else "missing", observed)
    if dangling:
        if link_target is None:
            snapshot_line(tag, "reread.target=unavailable")
        else:
            snapshot_text(tag, "reread.target", link_target)
    if changed_pins:
        for label, (boundary, optional) in zip(("first", "reread"), pins):
            if "boundary" in changed_pins:
                snapshot_text(tag, label + ".boundary", boundary)
            if "optional" in changed_pins:
                snapshot_line(tag, f"{label}.optional={str(optional).lower()}")


def directory_stamp_diff(first, reread, names):
    if first is None or reread is None:
        return ["presence"] if first != reread else []
    return [key for key, old, new in zip(names, first, reread) if old != new]


def log_package_dir(path, first, reread, *, unavailable=False):
    def stamp(st):
        return None if st is None else (st.st_mode, stat.S_ISDIR(st.st_mode), st.st_dev, st.st_ino)

    tag = "package-dir-snapshot"
    first, reread = stamp(first), stamp(reread)
    diff = directory_stamp_diff(first, reread, ("mode", "is_dir", "dev", "ino"))
    if unavailable:
        diff = [key for key in diff if key != "presence"] + ["availability"]
    snapshot_text(tag, "path", path)
    snapshot_line(tag, "diff=[%s]" % ",".join(diff))
    for label, state in (("first", first), ("reread", reread)):
        if state is None:
            status = "unavailable" if label == "reread" and unavailable else "missing"
            snapshot_line(tag, f"{label} {status}")
        else:
            mode, is_dir, dev, ino = state
            snapshot_line(tag, f"{label} present mode={mode:#o} is_dir={str(is_dir).lower()} dev={dev} ino={ino}")


def log_package_search_dir(path, first, reread, *, observed=None, unavailable=False):
    tag = "package-search-snapshot"
    diff = []
    if reread[0] is not None and first[0] != reread[0]:
        diff.append("current")
    first_links, reread_links = first[1], reread[1]
    if isinstance(reread_links, dict):
        links_changed = first_links != reread_links
    else:
        # 解析中断时，未读取的后缀不是链接消失的证据。
        links_changed = (len(reread_links) > len(first_links)
                         or any(old != new for old, new in zip(first_links.items(), reread_links)))
    if links_changed:
        diff.append("links")
    diff.extend(["availability"] if unavailable else directory_stamp_diff(first[2], reread[2], ("dev", "ino")))
    if observed is not None:
        diff.append("kind")
    snapshot_text(tag, "path", path)
    snapshot_line(tag, "diff=[%s]" % ",".join(diff))
    for label, (current, links, stamp) in (("first", first), ("reread", reread)):
        if stamp is None:
            state = "unavailable" if label == "reread" and unavailable else "missing"
        else:
            state = f"present dev={stamp[0]} ino={stamp[1]}"
        snapshot_line(tag, f"{label} {state}")
        snapshot_text(tag, label + ".current", current if current is not None else "unavailable")
        snapshot_line(tag, f"{label}.links={len(links)}")
        for i, (link, target) in enumerate(links.items() if isinstance(links, dict) else links, 1):
            snapshot_text(tag, f"{label}.links.{i}.path", link)
            snapshot_text(tag, f"{label}.links.{i}.target", target)
    if observed is not None:
        log_snapshot_kind(tag, "directory" if first[2] is not None else "missing", observed)


def cache_fingerprint(path, boundary, *, optional=False, remaining=None, previous=None):
    if remaining is not None:
        remaining()

    def report(reread, **kwargs):
        if previous is not None:
            log_package_file(path, previous[2], reread, pins=(previous[:2], (boundary, optional)), **kwargs)

    def report_missing():
        if optional and previous is not None:
            # strict realpath 已报缺失；只查目录项，不再访问链接目标。
            try:
                st = os.lstat(path)
            except FileNotFoundError:
                pass
            except OSError:
                report(None, unavailable=True)
                return
            else:
                if stat.S_ISLNK(st.st_mode):
                    try:
                        target = os.readlink(path)
                    except OSError:
                        target = None
                    report((None, file_stamp(st), None), observed=st, dangling=True, link_target=target)
                else:
                    report((None, file_stamp(st), None), observed=st, unavailable=True)
                return
        report(None)

    @contextmanager
    def read_file(real, report_fault=False):
        if not inside(real, boundary):
            if report_fault:
                report((real, (None,) * 4, None), unavailable=True)
            raise Fault("PACKAGES", path, "缓存文件解析到包外")
        fd = os.open(real, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
        try:
            stream = os.fdopen(fd, "rb")
        except BaseException:
            os.close(fd)
            raise
        with stream:
            st = os.fstat(stream.fileno())
            if not stat.S_ISREG(st.st_mode):
                if report_fault:
                    report((real, file_stamp(st), None), observed=st)
                raise Fault("PACKAGES", path, "缓存指纹只接受普通文件")
            hasher = hashlib.sha256()
            while True:
                if remaining is not None:
                    remaining()
                chunk = stream.read(BLOB_CHUNK_BYTES)
                if not chunk:
                    break
                hasher.update(chunk)
            digest = hasher.digest()
            yield real, file_stamp(st), digest

    def checked_read(real):
        with read_file(real, report_fault=True) as first:
            try:
                st = os.stat(path)
            except OSError as e:
                log_package_file(path, first, None, unavailable=not isinstance(e, FileNotFoundError))
                raise Fault("PACKAGES", path, "无法读取缓存文件指纹：%s" % type(e).__name__) from e
            stamp = file_stamp(st)
            if first[1] != stamp:
                # 漂移已确定。仅当一次诊断补读仍与复读印记一致，才给它配摘要。
                real, digest = None, None
                try:
                    resolved = os.path.realpath(path, strict=True)
                    if file_stamp(os.stat(resolved)) == stamp:
                        real = resolved
                        if stat.S_ISREG(st.st_mode):
                            with read_file(real) as (_, observed, hashed):
                                if (observed == stamp == file_stamp(os.stat(path))
                                        and real == os.path.realpath(path, strict=True)):
                                    digest = hashed
                except (Fault, OSError):
                    pass  # 元数据已观察到；摘要若不可得，不覆盖原有 PACKAGES 故障。
                log_package_file(path, first, (real, stamp, digest), observed=None if stat.S_ISREG(st.st_mode) else st)
                raise Fault("PACKAGES", path, "读取时缓存文件发生变化")
            return first

    real = None
    try:
        try:
            real = os.path.realpath(path, strict=True)
        except FileNotFoundError:
            if optional and not os.path.lexists(path):
                return None
            raise
        return checked_read(real)
    except OSError as e:
        if isinstance(e, FileNotFoundError):
            report_missing()
        elif previous is not None:
            # fdopen 可先拒绝目录。只复读包内元数据，不读替代物的内容。
            try:
                st = os.lstat(real) if real is not None and inside(real, boundary) else None
            except OSError:
                st = None
            if st is None:
                report(None, unavailable=True)
            else:
                report((real, file_stamp(st), None), observed=st, unavailable=stat.S_ISREG(st.st_mode))
        raise Fault("PACKAGES", path, "无法读取缓存文件指纹：%s" % type(e).__name__) from e


def pin_package_file(ctx, path, boundary, *, optional=False, remaining=None):
    previous = ctx.package_files.get(path)
    fingerprint = cache_fingerprint(path, boundary, optional=optional, remaining=remaining,
                                    previous=previous)
    entry = boundary, optional, fingerprint
    recorded = ctx.package_files.setdefault(path, entry)
    if recorded != entry:
        log_package_file(path, recorded[2], fingerprint, pins=(recorded[:2], entry[:2]))
        raise Fault("PACKAGES", path, "依赖缓存文件在审阅期间发生变化")
    return fingerprint


def resolve_package_links(path, boundary, visible=None, *, read_links=None):
    """逐段解析相对链接；给定沙箱视图时，每一跳都须可见。"""
    links, current = {}, boundary
    pending = deque(os.path.relpath(path, boundary).split(os.sep))
    follow = 0
    try:
        while pending:
            part = pending.popleft()
            if part in ("", "."):
                continue
            if part == "..":
                if current == boundary:
                    raise Fault("PACKAGES", path, "Lake 缓存目录的链接越过包边界")
                current = os.path.dirname(current)
                continue
            candidate = os.path.join(current, part)
            if visible is not None and not visible(candidate):
                return None, links
            try:
                st = os.lstat(candidate)
            except FileNotFoundError:
                st = None  # 保留 Lake 尚未物化的路径；权限等其他故障不能当成非链接。
            if st is not None and stat.S_ISLNK(st.st_mode):
                target = os.readlink(candidate)
                if read_links is not None:
                    read_links.append((candidate, target))
                follow += 1
                if os.path.isabs(target) or follow > 40:
                    raise Fault("PACKAGES", candidate, "Lake 缓存目录存在绝对链接或链接环")
                links[candidate] = target
                pending.extendleft(reversed(target.split(os.sep)))
            else:
                current = candidate
    except OSError as e:
        raise Fault("PACKAGES", path, "无法复核依赖包的链接链：%s" % type(e).__name__) from e
    return current, links


def cache_directory_snapshot(path, boundary, remaining, *, previous=None):
    """记录原始路径实际经过的每一条链接，包括相对目标中的下一跳。"""
    remaining()
    read_links = [] if previous is not None else None
    try:
        current, links = resolve_package_links(path, boundary, read_links=read_links)
    except Fault:
        if previous is not None:
            # 解析失败时不复探目标；保留此前读到的每一跳，包括导致失败的目标。
            log_package_search_dir(path, previous, (None, read_links, None), unavailable=True)
        raise
    try:
        try:
            st = os.stat(current)
        except FileNotFoundError:
            st = None  # Lake 可返回尚未物化的缓存目录。
        if st is not None and not stat.S_ISDIR(st.st_mode):
            if previous is not None:
                log_package_search_dir(path, previous, (current, links, (st.st_dev, st.st_ino)), observed=st)
            raise Fault("PACKAGES", path, "Lake 的 LEAN_PATH 条目不是目录")
        return current, links, None if st is None else (st.st_dev, st.st_ino)
    except OSError as e:
        if previous is not None:
            log_package_search_dir(path, previous, (None, links, None), unavailable=True)
        raise Fault("PACKAGES", path, "无法复核 Lake 缓存目录的链接链：%s" % type(e).__name__) from e


def check_package_snapshot(ctx, remaining=None):
    if remaining is None:
        remaining = lambda: None
    remaining()
    check_mount_snapshot(ctx)
    for path, (fd, first) in ctx.package_dirs.items():
        remaining()
        current = None
        try:
            current = os.lstat(path)
            pinned = os.fstat(fd)
        except OSError as e:
            log_package_dir(path, first, current, unavailable=not isinstance(e, FileNotFoundError))
            raise Fault("PACKAGES", path, "依赖缓存目录已不可达") from e
        if not stat.S_ISDIR(current.st_mode) or (current.st_dev, current.st_ino) != (pinned.st_dev, pinned.st_ino):
            log_package_dir(path, first, current)
            raise Fault("PACKAGES", path, "依赖缓存目录在审阅期间被替换")
    for path, (boundary, expected) in ctx.package_search_dirs.items():
        current = cache_directory_snapshot(path, boundary, remaining, previous=expected)
        if current != expected:
            log_package_search_dir(path, expected, current)
            raise Fault("PACKAGES", path, "Lake 缓存目录在审阅期间改向或被替换")
    for path, (boundary, optional, expected) in ctx.package_files.items():
        current = cache_fingerprint(path, boundary, optional=optional, remaining=remaining,
                                    previous=(boundary, optional, expected))
        if current != expected:
            log_package_file(path, expected, current)
            raise Fault("PACKAGES", path, "依赖缓存文件在审阅期间发生变化")


def package_git_layout(path):
    gitdir = os.path.join(path, ".git")
    objects, index = (os.path.join(gitdir, name) for name in ("objects", "index"))
    for entry, kind in ((gitdir, stat.S_ISDIR), (objects, stat.S_ISDIR), (index, stat.S_ISREG)):
        try:
            mode = os.lstat(entry).st_mode
        except OSError as e:
            raise Fault("PACKAGES", entry, "无法读取依赖包 Git 元数据") from e
        if not kind(mode):
            raise Fault("PACKAGES", entry, "依赖包须有真实的 .git、objects 目录和普通 index 文件")
    for name in ("commondir", "objects/info/alternates", "objects/info/http-alternates"):
        if os.path.lexists(os.path.join(gitdir, name)):
            raise Fault("PACKAGES", gitdir, "依赖包不能引用其他 Git 元数据或对象库")


PACKAGE_TREE_READER = r"""
from collections import deque
import hashlib
import re
import subprocess
import sys

# argv 已由运行器固定；清单的完整 OID 只作为数据传入。
*git, command, kind, rev, object_cap, byte_cap = sys.argv[1:]
objects_left, bytes_left = int(object_cap), int(byte_cap)
out = sys.stdout.buffer
width = len(rev) // 2
algorithm = "sha256" if width == 32 else "sha1"  # DevSkim: ignore DS126858 复现 Git 对象格式
oid_pattern = re.compile(rb"[0-9a-f]{%d}" % (2 * width))

def require(condition):
    if not condition:
        raise ValueError("invalid Git object")

def verify(kind, oid, body):
    digest = hashlib.new(algorithm, usedforsecurity=False)
    digest.update(b"%s %d\0" % (kind, len(body)))
    digest.update(body)
    require(digest.hexdigest().encode("ascii") == oid)

def emit_object(kind, oid, body):
    global objects_left, bytes_left
    header = b"%s %d\0" % (kind, len(body))
    objects_left -= 1
    bytes_left -= len(header) + len(body)
    require(objects_left >= 0 and bytes_left >= 0)
    out.write(b"object %s %d\0" % (oid, len(header) + len(body)))
    out.write(header)
    out.write(body)

def tree_entries(oid, batch):
    batch.stdin.write(oid + b"\n")
    batch.stdin.flush()
    fields = batch.stdout.readline(256).rstrip(b"\n").split(b" ")
    require(len(fields) == 3 and fields[:2] == [oid, b"tree"] and fields[2].isdigit())
    size = int(fields[2])
    require(objects_left > 0 and size <= min(bytes_left, 16 * 1024 * 1024))
    raw = batch.stdout.read(size)
    require(len(raw) == size and batch.stdout.read(1) == b"\n")
    verify(b"tree", oid, raw)
    emit_object(b"tree", oid, raw)
    previous, cursor, names, entries = b"", 0, set(), []
    while cursor < size:
        space = raw.index(b" ", cursor)
        nul = raw.index(b"\0", space + 1)
        mode, name = raw[cursor:space], raw[space + 1:nul]
        cursor = nul + 1 + width
        require(cursor <= size and mode in (b"40000", b"100644", b"100755", b"120000"))
        require(name and name.lower() not in (b".", b"..", b".git") and b"/" not in name and name not in names)
        order = name + (b"/" if mode == b"40000" else b"")
        require(previous < order)
        previous = order
        names.add(name)
        entries.append((mode, raw[nul + 1:cursor].hex().encode("ascii"), name))
    return entries

def main():
    with subprocess.Popen([*git, command, kind, rev], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL) as p:
        raw = p.stdout.read(1024 * 1024 + 1)
        if len(raw) > 1024 * 1024:
            p.kill()
        require(p.wait() == 0 and len(raw) <= 1024 * 1024)
    verify(b"commit", rev.encode("ascii"), raw)
    emit_object(b"commit", rev.encode("ascii"), raw)
    line, lf, _ = raw.partition(b"\n")
    require(lf and line.startswith(b"tree ") and oid_pattern.fullmatch(line[5:]))
    todo, parsed = deque([(b"", line[5:])]), {}
    with subprocess.Popen([*git, "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.DEVNULL) as batch:
        try:
            while todo:
                prefix, tree = todo.popleft()
                if tree not in parsed:
                    parsed[tree] = tree_entries(tree, batch)
                for mode, oid, name in parsed[tree]:
                    rel = prefix + name
                    if mode == b"40000":
                        todo.append((rel + b"/", oid))
                    out.write(b"%s %s %s\0" % (mode, oid, rel))
            batch.stdin.close()
            require(batch.wait() == 0)
        finally:
            if batch.poll() is None:
                batch.kill()

try:
    main()
except (OSError, ValueError):
    sys.exit(2)
"""


def package_git(ctx, path, *args, overlays=(), ok=(0,), tree=False):
    # PATH 是调用方给的受信输入；非系统 Git（包括 S42 的见证器）只挂载可执行文件。
    binary = shutil.which("git", path=GIT_ENV["PATH"])
    if binary is None:
        raise Fault("PACKAGES", path, "未找到 Git")
    binary = os.path.realpath(binary)
    binds = [("--ro-bind", path, PACKAGE_GIT_ROOT), *overlays]
    if not inside(binary, "/usr"):
        binds.append(("--ro-bind", binary, "/fm_package_git"))
        binary = "/fm_package_git"
    argv = [binary, *GIT_PREFIX[1:], *GIT_MEMORY_CONFIG, b"--no-optional-locks", b"-C",
            PACKAGE_GIT_ROOT, b"-c", b"safe.directory=/fm_pkg", b"-c", b"advice.graftFileDeprecated=false",
            b"-c", b"core.fsmonitor=false",
            b"-c", b"core.hooksPath=/dev/null", b"-c", b"core.ignoreStat=false", *args]
    if tree:
        argv = ["/usr/bin/python3", "-I", "-c", PACKAGE_TREE_READER, *argv,
                str(PACKAGE_GIT_OBJECT_LIMIT - ctx.package_git_objects), str(PACKAGE_GIT_BYTES - ctx.package_git_bytes)]
    limit = kernel_limit(b"as", resource.RLIMIT_AS, GIT_MAX_AS_BYTES)
    # Git 配置语法错误可能附带凭据原文；stderr 计费但不进入日志。
    p = sandbox(ctx, argv, binds, {**GIT_ENV, "PATH": "/usr/bin:/bin"}, PACKAGE_GIT_ROOT,
                TIMEOUT["git"], "PACKAGES", None, limits=[limit])
    if p.returncode not in ok:
        raise Fault("PACKAGES", path, "依赖包 Git %s 查验失败（退出 %d）" % (os.fsdecode(args[0]), p.returncode))
    return p.returncode, bytes(p.stdout)


def check_package_blob(root, name, mode, oid, *, copy=None, charge=None):
    path = os.path.join(os.fsencode(root), name)
    if any(part in (b"", b".", b"..", b".git") for part in name.split(b"/")):
        raise Fault("PACKAGES", name, "Git 跟踪路径不是包内工作树路径")
    if os.path.realpath(os.path.dirname(path), strict=True) != os.path.dirname(path):
        raise Fault("PACKAGES", path, "Git 跟踪文件的父目录不是实际目录")
    st = os.lstat(path)
    algorithm = "sha256" if len(oid) == 64 else "sha1"  # DevSkim: ignore DS126858 复现 Git blob 对象格式
    digest = hashlib.new(algorithm, usedforsecurity=False)
    if mode == b"120000" and stat.S_ISLNK(st.st_mode):
        data = os.readlink(path)
        digest.update(b"blob %d\0" % len(data))
        digest.update(data)
    elif mode in (b"100644", b"100755") and stat.S_ISREG(st.st_mode):
        if bool(st.st_mode & stat.S_IXUSR) != (mode == b"100755"):
            raise Fault("PACKAGES", path, "Git 跟踪文件的可执行位漂移")
        with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK), "rb") as stream:
            opened = os.fstat(stream.fileno())
            if file_stamp(opened) != file_stamp(st) or not stat.S_ISREG(opened.st_mode):
                raise Fault("PACKAGES", path, "Git 跟踪文件在读取前发生变化")
            if charge is not None:
                charge(path, st.st_size)
            digest.update(b"blob %d\0" % st.st_size)
            left = st.st_size
            while left:
                chunk = stream.read(min(left, BLOB_CHUNK_BYTES))
                if not chunk:
                    raise Fault("PACKAGES", path, "Git 跟踪文件在读取时缩短")
                left -= len(chunk)
                digest.update(chunk)
                if copy is not None:
                    copy(chunk)
    else:
        raise Fault("PACKAGES", path, "Git 跟踪条目类型不受支持或工作树类型漂移")
    if digest.hexdigest().encode("ascii") != oid or file_stamp(os.lstat(path)) != file_stamp(st):
        raise Fault("PACKAGES", path, "Git 跟踪文件内容与清单 rev 不一致")
    return st


def package_tree_records(path, validated):
    """可信读取器的输出：NUL 分隔的路径元数据，或长度前置的已验对象。"""
    objects, tracked, cursor = {}, {}, 0
    while cursor < len(validated):
        end = validated.find(b"\0", cursor)
        if end < 0:
            raise Fault("PACKAGES", path, "无法解读已验证 Git 树清单")
        mode, oid, field = validated[cursor:end].split(b" ", 2)
        cursor = end + 1
        if mode == b"object":
            end = cursor + int(field)
            if end > len(validated):
                raise Fault("PACKAGES", path, "已验证 Git 对象帧提前结束")
            objects[oid] = memoryview(validated)[cursor:end]
            cursor = end
        else:
            tracked[field] = mode, oid
    return tracked, objects


def package_index_entry(name, mode, oid, st, *, replayed_link):
    # Git v2：十个网络序 uint32、原始 OID、标志、路径及 1–8 个 NUL。
    cs, cn = divmod(st.st_ctime_ns, 10**9)
    ms, mn = divmod(st.st_mtime_ns, 10**9)
    fields = (cs, cn, ms, mn, st.st_dev, st.st_ino, int(mode, 8), st.st_uid, st.st_gid, st.st_size)
    item = struct.pack("!10I", *(n & 0xFFFFFFFF for n in fields))
    # bwrap 重建链接时产生新的 lstat 时间；只对已验且在只读视图重建的链接置 CE_VALID。
    flags = min(len(name), 0xFFF) | (0x8000 if replayed_link else 0)
    item += bytes.fromhex(oid.decode("ascii")) + struct.pack("!H", flags) + name
    return item + b"\0" * (8 - len(item) % 8)


def charge_package_git(ctx, path, size):
    ctx.package_git_bytes += size
    if ctx.package_git_bytes > PACKAGE_GIT_BYTES:
        raise Fault("PACKAGES", path, "生成的依赖 Git 对象与索引超过累计字节上限")


def check_package_revision(ctx, path, rev, ignores, cache_rel):
    def inspect(*args, **kwargs):
        return package_git(ctx, path, *args, **kwargs)

    _, locations = inspect(b"rev-parse", b"--show-toplevel", b"--absolute-git-dir", b"--git-common-dir")
    paths = locations.removesuffix(b"\n").split(b"\n")
    pkg = os.fsencode(PACKAGE_GIT_ROOT)
    # Git 2.30 的 --git-common-dir 可以相对于 -C 的包根。
    if (len(paths) != 3 or paths[:2] != [pkg, pkg + b"/.git"]
            or os.path.normpath(os.path.join(pkg, paths[2])) != pkg + b"/.git"):
        raise Fault("PACKAGES", path, "Git 工作树顶层不等于包根或 Git 元数据不在 .git 内")
    code, validated = inspect(b"cat-file", b"commit", rev, tree=True, ok=(0, 2))
    if code:
        raise Fault("PACKAGES", path, "依赖清单 rev 不是提交，或提交/树对象格式、哈希与 OID 不符，或超出对象预算")
    tracked, objects = package_tree_records(path, validated)
    _, head = inspect(b"rev-parse", b"--verify", b"--quiet", b"HEAD")
    if head.removesuffix(b"\n").lower() != rev:
        raise Fault("PACKAGES", path, "依赖缓存 HEAD 与清单 rev 不匹配")
    _, entries = inspect(b"ls-files", b"-v", b"-z")
    if entries and (not entries.endswith(b"\0") or re.search(rb"(?:\A|\0)(?!H |\Z)", entries)):
        raise Fault("PACKAGES", path, "依赖包 Git 索引含稀疏检出或被忽略的跟踪项（标记不是 H）")
    staged, _ = inspect(b"diff-index", b"--cached", b"--quiet", b"--ignore-submodules=none", b"HEAD", b"--", ok=(0, 1))
    if staged:
        raise Fault("PACKAGES", path, "依赖包 Git 索引与 HEAD 树不一致")

    stats = {}
    for name, (mode, oid) in tracked.items():
        if mode != b"40000":
            stats[name] = check_package_blob(path, name, mode, oid)
        elif not stat.S_ISDIR(os.lstat(os.path.join(os.fsencode(path), name)).st_mode):
            raise Fault("PACKAGES", name, "Git 树目录不是实际目录")

    # 只信任上面已比对 blob 的 .gitignore；不读 info/exclude 或 core.excludesFile。
    # 未跟踪的 .gitignore 仍在工作树枚举内，但不能用自己的规则把自己或其他项藏起来。
    overlays = [("--ro-bind", "/dev/null", os.path.join(PACKAGE_GIT_ROOT, os.fsdecode(rel))) for rel in ignores if rel not in tracked]
    excludes = [b":!.lake"]
    if cache_rel != b".lake":
        excludes.append(b":(exclude,literal)" + cache_rel)
    _, changes = inspect(b"ls-files", b"--others", b"--exclude-per-directory=.gitignore",
                         b"-z", b"--", b".", *excludes, overlays=overlays)
    if changes:
        raise Fault("PACKAGES", path, "依赖包 Git 工作树在 .lake 之外有未跟踪文件")
    ctx.package_tree_count += len(objects) - 1
    ctx.package_git_objects += len(objects)
    return tracked, objects, stats


PACKAGE_HASH_CHECK = """import Lake.Build.Trace
def main (args : List String) : IO Unit := do
  for (expected, i) in args.zipIdx do
    let path : System.FilePath := ⟨s!"/fm_hash/{i}"⟩
    let textMatches ← try
      pure ((← Lake.computeFileHash path (text := true)).hex == expected)
    catch _ => pure false
    let verified ← if textMatches then pure true
      else (·.hex == expected) <$> Lake.computeFileHash path (text := false)
    IO.println (if verified then "1" else "0")
"""


def charge_package_hash(ctx, path, size):
    if size > PACKAGE_HASH_FILE_BYTES:
        raise Fault("PACKAGES", path, "待核验的依赖 .hash 单文件超过 %d 字节上限" % PACKAGE_HASH_FILE_BYTES)
    ctx.package_hash_bytes += size
    if ctx.package_hash_bytes > PACKAGE_HASH_TOTAL_BYTES:
        raise Fault("PACKAGES", path, "待核验的依赖 .hash 累计超过 %d 字节上限" % PACKAGE_HASH_TOTAL_BYTES)


def package_hash_claims(path, tracked, charge):
    """只从钉选的普通文件对读取声明；非 Lake trace 或非单一 .art 输出不参与。"""
    regular = (b"100644", b"100755")
    for trace, (mode, oid) in tracked.items():
        if mode not in regular or not trace.endswith(b".trace"):
            continue
        base = trace.removesuffix(b".trace")
        sidecar = base + b".hash"
        if (tracked.get(base, (None,))[0] not in regular
                or base.lower().endswith(b".lean") or base.rsplit(b"/", 1)[-1].lower() in LAKE_NAMES
                or sidecar in tracked):
            continue
        data = bytearray()
        st = check_package_blob(path, trace, mode, oid, copy=data.extend, charge=charge)
        try:
            value = strict_json(data, "PACKAGES", trace)
        except Fault:
            continue
        output = value.get("outputs") if isinstance(value, dict) else None
        if isinstance(output, str) and re.fullmatch(r"[0-9a-f]{16}\.art", output):
            yield base, trace, output[:16], st, hashlib.sha256(data).digest()


def package_sidecars(ctx, path, tracked):
    def charge(src, size):
        charge_package_hash(ctx, src, size)

    claims = []
    for claim in package_hash_claims(path, tracked, charge):
        if len(claims) >= PACKAGE_MOUNT_LIMIT:
            raise Fault("PACKAGES", path, "待核验的依赖 .hash 超过挂载数量上限")
        claims.append(claim)
    if not claims:
        return {}
    if not hasattr(ctx, "package_hash_prefix"):
        pin = read(os.path.join(ctx.audited, "lean-toolchain"))
        ctx.package_hash_prefix = getattr(ctx, "prefix", None) or resolve_toolchain(
            pin, (*ctx.repo_paths, ctx.packages, ctx.workdir, *SANDBOX_RESERVED_PATHS))
        check_mount_snapshot(ctx)
    prefix = ctx.package_hash_prefix
    sidecars = {}
    with tempfile.TemporaryDirectory(prefix="hash-input-", dir=ctx.workdir) as stage:
        write_files(stage, [("Check.lean", PACKAGE_HASH_CHECK.encode())])
        checked = []
        # 只挂钉选基文件，不复制依赖字节、不挂宿主 .hash，也不执行依赖的 Lake 配置。
        binds = [("--ro-bind", os.path.join(stage, "Check.lean"), "/fm_hash/Check.lean")]
        for i, (base, _, _, _, _) in enumerate(claims):
            src = os.path.join(path, os.fsdecode(base))
            digest = hashlib.sha256()
            base_st = check_package_blob(path, base, *tracked[base], copy=digest.update, charge=charge)
            checked.append((base_st, digest.digest()))
            binds.append(("--ro-bind", src, f"/fm_hash/{i}"))
        p = sandbox(ctx, [os.path.join(prefix, "bin", "lean"), "--run", "/fm_hash/Check.lean",
                          *(expected for _, _, expected, _, _ in claims)],
                    binds, {}, "/fm_hash", TIMEOUT["git"], "PACKAGES", None, toolchain=prefix)
        matches = bytes(p.stdout).splitlines()
        if p.returncode or len(matches) != len(checked) or not all(row in (b"0", b"1") for row in matches):
            raise Fault("PACKAGES", path, "依赖 .hash 的 Lake 内容哈希核验未完成")
    if b"1" not in matches:
        return sidecars
    root = tempfile.mkdtemp(prefix="package-hashes-", dir=ctx.workdir)
    for i, (claim, stamps, match) in enumerate(zip(claims, checked, matches)):
        if match != b"1":
            continue
        base, trace, expected, trace_st, trace_digest = claim
        base_st, base_digest = stamps
        for rel, st, digest in ((base, base_st, base_digest), (trace, trace_st, trace_digest)):
            src = os.path.join(path, os.fsdecode(rel))
            ctx.package_files[src] = path, False, (src, file_stamp(st), digest)
        filename = str(i)
        # Lake 4.36 的 Hash.load? 只接受 16 个字符；换行会触发原位重算。
        write_files(root, [(filename, expected.encode("ascii"))])
        src = os.path.join(root, filename)
        os.chmod(src, 0o444)
        stamp = max(os.stat(src).st_mtime_ns, base_st.st_mtime_ns)
        os.utime(src, ns=(stamp, stamp))
        sidecars[base + b".hash"] = src
    return sidecars


def split_package_ancestors(split, rel):
    while rel not in split:
        split.add(rel)
        if not rel:
            break
        rel = rel.rpartition(b"/")[0]


def excluded_package_path(rel, omitted):
    while rel:
        if rel in omitted:
            return True
        rel = rel.rpartition(b"/")[0]
    return False


def package_cache_relative(path, project):
    return os.fsencode(os.path.relpath(os.path.join(project, ".lake"), path))


def package_view(path, tracked, cache_rel, sidecars=()):
    """差异只影响其父目录链；其余已核验干净的子树可整棵只读挂入。"""
    children = defaultdict(dict)
    for rel, (mode, _) in tracked.items():
        parent, _, name = rel.rpartition(b"/")
        children[parent][name] = mode
    split, omitted = set(), set()
    root = os.fsencode(path)
    stack = [(b"", False)]
    while stack:
        rel, cache = stack.pop()
        with os.scandir(os.path.join(root, rel)) as entries:
            for entry in entries:
                key = entry.name.lower()
                item = rel + b"/" + entry.name if rel else entry.name
                directory = entry.is_dir(follow_symlinks=False)
                mode = children[rel].get(entry.name)
                if key == b".git" or (rel == cache_rel and key == b"packages"):
                    mode = None
                elif item == cache_rel:
                    if not directory:
                        raise Fault("PACKAGES", item, "依赖项目 .lake 必须是真实目录")
                    # 逐个挂载缓存子项，从不绑定整棵 .lake（含未来出现的 packages）。
                    split_package_ancestors(split, item)
                    mode = b"cache"
                elif key == b".lake":
                    mode = None
                elif cache:
                    # 保留 build、config 及自定义缓存目录；缓存根的文件仅接受 Lake 产物。
                    if rel != cache_rel or directory or entry.is_symlink() or key.endswith(
                            (b".olean", b".olean.private", b".olean.server", b".ilean", b".trace", b".hash",
                             b".ir", b".ir.sig")):
                        mode = b"40000" if directory else b"cache-file"
                    else:
                        mode = None
                if mode is None:
                    children[rel].pop(entry.name, None)
                    # 被排除的目录只记录前缀，不逐个记录后代。
                    omitted.add(item)
                    split_package_ancestors(split, rel)
                else:
                    children[rel][entry.name] = mode
                    if mode in (b"40000", b"cache"):
                        stack.append((item, cache or mode == b"cache"))
    for rel in sidecars:
        parent, _, name = rel.rpartition(b"/")
        if excluded_package_path(parent, omitted):
            continue
        omitted.discard(rel)  # 合成值取代同名、未跟踪的宿主 .hash。
        split_package_ancestors(split, parent)
        children[parent][name] = b"sidecar"
    return children, split, omitted


def package_index(ctx, stub, rev, tracked, stats, split):
    header = struct.pack("!4sII", b"DIRC", 2, len(stats))
    algorithm = "sha256" if len(rev) == 64 else "sha1"  # DevSkim: ignore DS126858 Git v2 索引校验和
    digest = hashlib.new(algorithm, header, usedforsecurity=False)
    charge_package_git(ctx, stub, len(header) + digest.digest_size)
    yield header
    for name in sorted(stats):
        mode, oid = tracked[name]
        replayed_link = mode == b"120000" and name.rpartition(b"/")[0] in split
        row = package_index_entry(name, mode, oid, stats[name], replayed_link=replayed_link)
        charge_package_git(ctx, stub, len(row))
        digest.update(row)
        yield row
    yield digest.digest()


def write_package_stub(ctx, name, rev, url, objects, tracked, stats):
    root = os.path.join(ctx.workdir, "package-git")
    stub = os.path.join(root, name)
    mkdir(stub, 0o755)
    # 双引号和反斜杠按 Git config 文法转义；清单解析已拒绝控制字符。
    quoted = url.replace("\\", "\\\\").replace('"', '\\"')
    sha256 = len(rev) == 64
    # 只读挂载可重映射 UID/GID；仍保留模式、大小及时间的 stat 快速路径。
    config = (f"[core]\n\trepositoryformatversion = {int(sha256)}\n\tfilemode = true\n\tbare = false\n"
              "\tcheckStat = minimal\n"
              f'[remote "origin"]\n\turl = "{quoted}"\n')
    if sha256:
        config += "[extensions]\n\tobjectFormat = sha256\n"
    def files():
        yield "HEAD", rev + b"\n"
        yield "config", config.encode()
        yield "index", package_index(ctx, stub, rev, tracked, stats, ctx.package_views[name][1])
        for oid, raw in objects.items():
            loose = zlib.compress(raw, level=1)
            charge_package_git(ctx, stub, max(len(raw), len(loose)))
            yield "objects/" + oid[:2].decode("ascii") + "/" + oid[2:].decode("ascii"), loose

    write_files(stub, files())
    mkdir(os.path.join(stub, "refs"), 0o555)
    for directory, _, names in os.walk(stub, topdown=False):
        for entry in names:
            os.chmod(os.path.join(directory, entry), 0o444)
        os.chmod(directory, 0o555)


def package_binds(ctx, mount_root):
    binds = [("--size", str(RO_TMPFS_BYTES)), ("--tmpfs", mount_root)]
    safe_dirs = []
    for name in ctx.manifest_packages:
        host = os.path.join(ctx.packages, name)
        mount = os.path.join(mount_root, name)
        stub = os.path.join(ctx.workdir, "package-git", name)
        children, split, _ = ctx.package_views[name]
        sidecars = ctx.package_sidecars[name]
        stack = [b""]
        while stack:
            rel = stack.pop()
            src, dst = (os.path.join(root, os.fsdecode(rel)) if rel else root for root in (host, mount))
            if rel in split:
                binds.append(("--dir", dst))
                stack.extend(rel + b"/" + entry if rel else entry for entry in sorted(children[rel], reverse=True))
            elif rel in sidecars:
                binds.append(("--ro-bind", sidecars[rel], dst))
            elif os.path.islink(src):
                package_link(host, src)
                binds.append(("--symlink", os.readlink(src), dst))
            else:
                binds.append(("--ro-bind", src, dst))
            if len(binds) > PACKAGE_MOUNT_LIMIT:
                raise Fault("PACKAGES", host, "依赖只读挂载超过数量上限")
        binds.append(("--ro-bind", stub, mount + "/.git"))
        quoted = mount.replace("\\", "\\\\").replace('"', '\\"')
        safe_dirs.append(f'\tdirectory = "{quoted}"\n')
    if safe_dirs:
        # 同一挂载根（形状与环境审计）复用同一份受信配置。
        root = os.path.join(ctx.workdir, "package-git")
        role = ("shape" if mount_root == PACKAGE_MOUNT_ROOT else
                "cache" if mount_root == CACHE_PACKAGES_DIR else "build")
        filename = f"safe-{role}.conf"
        config = os.path.join(root, filename)
        if not os.path.exists(config):
            write_files(root, [(filename, ("[safe]\n" + "".join(safe_dirs)).encode())])
            os.chmod(config, 0o444)
        binds.append(("--ro-bind", config, "/tmp/home/.gitconfig"))
    if len(binds) > PACKAGE_MOUNT_LIMIT:
        raise Fault("PACKAGES", ctx.packages, "依赖只读挂载超过数量上限")
    return binds + [("--remount-ro", mount_root)]


def package_sandbox_path(ctx, path):
    rel = os.path.relpath(path, ctx.packages)
    name, _, rest = rel.partition(os.sep)
    if name not in ctx.manifest_packages or ".git" in rest.split(os.sep):
        raise Fault("PACKAGES", path, "路径不在沙箱可见的清单包工作树中")
    return os.path.join(PACKAGE_MOUNT_ROOT, rel)


def visible_package_source(ctx, path):
    name, _, rel = os.path.relpath(path, ctx.packages).partition(os.sep)
    if not rel:
        return name in ctx.package_views
    rel = os.fsencode(rel)
    parent, _, child = rel.rpartition(b"/")
    children, _, omitted = ctx.package_views[name]
    return child in children.get(parent, ()) and not excluded_package_path(rel, omitted)


def toml_source_dirs(path, config):
    try:
        parsed = tomllib.loads(read(config).decode("utf-8"))
    except (UnicodeDecodeError, tomllib.TOMLDecodeError) as e:
        raise Fault("PACKAGES", config, "依赖包 TOML 无法解读") from e
    libs = parsed.get("lean_lib", [])
    if not isinstance(libs, list) or not all(isinstance(lib, dict) for lib in libs):
        raise Fault("PACKAGES", config, "依赖包 lean_lib 必须是表数组")

    def src_dir(base, table):
        directory = package_path(path, base, table.get("srcDir", "."), "srcDir")
        if not stat.S_ISDIR(os.stat(directory).st_mode):
            raise Fault("PACKAGES", directory, "srcDir 必须指向目录")
        return directory

    package_src = src_dir(path, parsed)
    return list(dict.fromkeys(src_dir(package_src, lib) for lib in libs)) if libs else [package_src]


def has_package_file(root, suffix, *, config=None, boundary=None, visible=None):
    boundary = root if boundary is None else boundary
    stack, seen = [root], set()
    while stack:
        directory = stack.pop()
        try:
            real = os.path.realpath(directory, strict=True)
        except FileNotFoundError:
            if directory == root and not os.path.lexists(root):
                continue  # Lake 可返回尚未物化的缓存目录。
            raise
        if not inside(real, boundary):
            raise Fault("PACKAGES", directory, "目录符号链接解析到包外")
        if visible is not None and resolve_package_links(directory, boundary, visible)[0] is None:
            continue
        st = os.stat(real)
        ident = st.st_dev, st.st_ino
        if ident in seen:
            continue
        seen.add(ident)
        with os.scandir(real) as entries:
            for entry in entries:
                if config is not None and entry.name in (".lake", ".git"):
                    continue
                if visible is not None and not visible(entry.path):
                    continue
                target = entry.path
                if entry.is_symlink():
                    target = (resolve_package_links(entry.path, boundary, visible)[0] if visible is not None
                              else os.path.realpath(entry.path, strict=True))
                    if target is None:
                        continue
                if not inside(target, boundary):
                    raise Fault("PACKAGES", entry.path, "符号链接解析到包外")
                if config is not None and {".lake", ".git"}.intersection(os.path.relpath(target, boundary).split(os.sep)):
                    continue
                if entry.is_dir():
                    stack.append(target)
                elif entry.name.endswith(suffix) and target != config and entry.is_file():
                    return True
    return False


def check_package_roots(caches):
    for path in caches:
        try:
            with os.scandir(path) as entries:
                for entry in entries:
                    root = entry.name.partition(".")[0]
                    if root in ROOT_NAMES:
                        raise Fault("PACKAGES", entry.path, "依赖缓存含与内容根重名的模块")
                    if root in TOOLCHAIN_ROOTS:
                        raise Fault("PACKAGES", entry.path, "依赖缓存含与工具链根重名的模块")
        except FileNotFoundError:
            continue  # 间接依赖可没有预编译目录；直接依赖另查 .olean。
        except OSError as e:
            raise Fault("PACKAGES", path, "无法检查依赖缓存顶层：%s" % type(e).__name__) from e


def package_project(path, subdir):
    return path if subdir is None else package_path(path, path, subdir, "subDir", no_links=True)


def package_source_layout(ctx, path, boundary, config_file, tracked):
    try:
        config = package_path(path, path, config_file, "configFile")
    except FileNotFoundError as e:
        raise Fault("PACKAGES", os.path.join(path, config_file), "依赖包缺 lakefile 配置") from e
    if not os.path.isfile(config) or not visible_package_source(ctx, config):
        raise Fault("PACKAGES", config, "依赖包缺 lakefile 配置")
    raw = os.path.normpath(os.path.join(path, config_file))
    visible = lambda candidate: visible_package_source(ctx, candidate)
    resolved, links = resolve_package_links(raw, boundary, visible)
    regular = (b"100644", b"100755")

    def tracked_mode(candidate):
        rel = os.fsencode(os.path.relpath(candidate, boundary))
        return tracked.get(rel, (None,))[0] if b".lake" not in rel.split(b"/") else None

    if (resolved != config or tracked_mode(raw) not in (*regular, b"120000") or
            tracked_mode(config) not in regular or any(tracked_mode(link) != b"120000" for link in links)):
        raise Fault("PACKAGES", raw, "依赖包 configFile 及链接目标必须是清单 rev 中的跟踪配置，且不在 .lake")
    if pin_package_file(ctx, raw, boundary)[0] != config:
        raise Fault("PACKAGES", raw, "依赖包 configFile 在核验期间改向")
    if not has_package_file(path, ".lean", config=config, boundary=boundary,
                            visible=lambda p: visible_package_source(ctx, p)):
        raise Fault("PACKAGES", path, "依赖包在 .lake 之外没有 Lean 源码")
    return (toml_source_dirs(path, config), []) if config_file.endswith(".toml") else ([], [path])


def check_packages(ctx, packages):
    direct = direct_packages(os.path.join(ctx.audited, "lakefile.toml"))
    for name in direct:
        if name not in packages:
            raise Fault("PACKAGES", name, "直接依赖缺少清单版本")
    sources, dynamic = [], []
    if packages:
        mkdir(os.path.join(ctx.workdir, "package-git"), 0o700)
    for name, (rev, subdir, config_file, url) in packages.items():
        path = os.path.join(ctx.packages, name)
        try:
            ignores = check_package_links(path)
            package_git_layout(path)
            project = package_project(path, subdir)
            cache_rel = package_cache_relative(path, project)
            tracked, objects, stats = check_package_revision(ctx, path, rev, ignores, cache_rel)
            ctx.package_sidecars[name] = sidecars = package_sidecars(ctx, path, tracked)
            ctx.package_views[name] = package_view(path, tracked, cache_rel, sidecars)
            dirs, scanned = package_source_layout(ctx, project, path, config_file, tracked)
            sources.extend(dirs)
            dynamic.extend(scanned)
            write_package_stub(ctx, name, rev, url, objects, tracked, stats)
        except OSError as e:
            raise Fault("PACKAGES", path, "无法读取依赖包：%s" % type(e).__name__) from e
    return direct, tuple(dict.fromkeys(sources)), dynamic


def trusted_file(rel, mode, kind):
    return mode == b"100644" and kind == b"blob" and all(SEGMENT.fullmatch(s) for s in rel.split(b"/"))


def fs_limit(workdir, name, fallback):
    try:
        value = os.pathconf(workdir, name)
    except (OSError, ValueError):
        return fallback
    return value if value > 0 else fallback


def material_path_ok(path, target, limits):
    """Git 路径与当前宿主上的绝对目标都按字节计；PC_PATH_MAX 含末尾 NUL。"""
    path_max, name_max = limits
    return (len(path) <= MAX_REL_PATH_BYTES and len(target) < path_max and
            all(len(seg) <= MAX_SEGMENT_BYTES and len(seg) <= name_max for seg in path.split(b"/")))


def artifact_path_overflow(rel, audited_root, limits):
    # 同一目录下只需检查最长后缀；和导出验形共用产物表。
    for prefix, suffix in LONGEST_ARTIFACT_SUFFIXES:
        artifact = b".lake/" + prefix + rel[:-5] + suffix
        if not material_path_ok(artifact, os.path.join(audited_root, artifact), limits):
            return artifact
    return None


def next_gate_reds(ctx, head_tree, content_bytes, trusted_root, limits):
    """只看候选门禁的 Git 元数据，不取料、不执行。预算按最终写出的路径计数。"""
    files = [(rel, mode, kind, oid) for rel, mode, kind, oid in head_tree if rel.startswith(b"verification/")]
    reds = [("TRUSTED_TREE_FORM", b"formal_math/" + rel, "下一轮门禁目录只接受路径合规的 100644 普通 blob")
            for rel, mode, kind, _ in files if not trusted_file(rel, mode, kind)]
    for rel, _, _, _ in files:
        path = b"formal_math/" + rel
        if not material_path_ok(path, os.path.join(trusted_root, rel), limits):
            reds.append(("TRUSTED_TREE_FORM", path, "下一轮门禁路径超出仓库或物化目标长度上限"))
    if reds:
        return reds
    try:
        sizes = object_sizes(ctx, [oid for _, _, _, oid in files], b"blob", bad_kind="TRUSTED_TREE_FORM")
    except Fault as f:
        if f.args[0] == "TRUSTED_TREE_FORM":
            return [f.args]
        raise
    for rel, _, _, oid in files:
        if sizes[oid] > MAX_BLOB_BYTES:
            reds.append(("TRUSTED_FETCH_LIMIT", b"formal_math/" + rel,
                         "下一轮单文件 %d 字节，超过 %d 字节上限" % (sizes[oid], MAX_BLOB_BYTES)))
    total = content_bytes + sum(sizes[oid] for _, _, _, oid in files)
    if total > MAX_FETCH_BYTES:
        reds.append(("TRUSTED_FETCH_LIMIT", GATE, "下一轮取料共 %d 字节，超过 %d 字节上限" % (total, MAX_FETCH_BYTES)))
    return reds


def step_fetch(ctx):
    ctx.trusted_dir, ctx.audited = os.path.join(ctx.workdir, "trusted"), os.path.join(ctx.workdir, "audited")
    trusted_root, audited_root = os.fsencode(ctx.trusted_dir), os.fsencode(ctx.audited)
    limits = (fs_limit(ctx.workdir, "PC_PATH_MAX", 4096),
              fs_limit(ctx.workdir, "PC_NAME_MAX", MAX_SEGMENT_BYTES))
    trusted_files = []
    for rel, mode, kind, oid in tree(ctx, ctx.trusted, GATE):
        if not trusted_file(rel, mode, kind):
            raise Fault("TRUSTED_TREE", GATE + b"/" + rel, "受信提交的门禁目录里有非常规条目")
        if not material_path_ok(GATE + b"/" + rel, os.path.join(trusted_root, b"verification", rel), limits):
            raise Fault("TRUSTED_TREE", GATE + b"/" + rel, "受信门禁路径超出仓库或物化目标长度上限")
        trusted_files.append((rel.decode("ascii"), oid))
    if object_at(ctx, ctx.head, b"formal_math") is None:
        raise Fault("NO_PACKAGE", ctx.head, "被审提交没有 formal_math/")
    base_tree = tree(ctx, ctx.base, b"formal_math")
    head_tree = base_tree if ctx.base == ctx.head else tree(ctx, ctx.head, b"formal_math")
    base_configs = [e for e in base_tree if e[0] in CONFIGS]
    head_configs = [e for e in head_tree if e[0] in CONFIGS]
    approved_infra = ctx.approved and ctx.prechecked_role == b"infra"
    use_head = approved_infra and head_configs != base_configs
    if approved_infra:
        entries = {rel: (mode, kind, oid) for rel, mode, kind, oid in head_tree if rel in NEXT_GATE_ENTRIES}
        missing = [path for path in NEXT_GATE_ENTRIES if entries.get(path, ())[:2] != (b"100644", b"blob")]
        if missing:
            return [("TRUSTED_ENTRY_MISSING", b"formal_math/" + path, "下一轮门禁入口必须是 100644 普通文件")
                    for path in missing], ""
        ctx.head_toolchains = tuple(entries[path][2] for path in HEAD_TOOLCHAINS)
    config_entries = head_configs if use_head else base_configs
    source = "已批准的 infra 候选提交" if use_head else "基线"
    configs = []
    for name in CONFIGS:
        entry = [e for e in config_entries if e[0] == name]
        if len(entry) != 1 or entry[0][1] != b"100644" or entry[0][2] != b"blob":
            raise Fault("HEAD_CONFIG" if use_head else "BASE_CONFIG", b"formal_math/" + name,
                        source + "缺这个构建配置文件或文件不是普通文件")
        configs.append((name.decode("ascii"), entry[0][3]))
    reds, content = [], []
    for rel, mode, kind, oid in head_tree:
        parts = rel.split(b"/")
        if not (parts[0] in CONTENT_ROOTS and len(parts) > 1 or rel.endswith(b".lean") and len(parts) == 1):
            continue
        stems = parts[:-1] + [parts[-1][:-5] if parts[-1].endswith(b".lean") else b""]
        if mode != b"100644" or kind != b"blob" or not all(MODULE.fullmatch(s) for s in stems) or \
                len(parts) == 1 and rel not in CONTENT_TOP:
            reds.append(("CONTENT_PATH", b"formal_math/" + rel, "内容文件须是模块名文法的 100644 .lean 普通文件"))
            continue
        path = b"formal_math/" + rel
        if not material_path_ok(path, os.path.join(audited_root, rel), limits):
            reds.append(("TRUSTED_TREE_FORM" if approved_infra else "CONTENT_PATH", path,
                         "内容路径超出仓库或物化目标长度上限"))
            continue
        if overflow := artifact_path_overflow(rel, audited_root, limits):
            reds.append(("CONTENT_PATH", path, "该模块的物化产物路径超出长度上限：" + overflow.decode("ascii")))
            continue
        content.append((rel.decode("ascii"), oid))
    if reds:
        return reds, ""
    if not content:
        raise Fault("NO_CONTENT", ctx.head, "被审提交没有内容文件")
    input_oids = [oid for _, oid in configs + content]
    if approved_infra:
        input_sizes = object_sizes(ctx, input_oids, b"blob")
        reds = next_gate_reds(ctx, head_tree, sum(input_sizes[oid] for oid in input_oids), trusted_root, limits)
        if reds:
            return reds, ""
    oids = [oid for _, oid in trusted_files] + input_oids
    sizes = blob_sizes(ctx, oids)
    mkdir(ctx.trusted_dir, 0o700)
    mkdir(ctx.audited, 0o700)
    with blob_stream(ctx, oids, sizes) as chunks:
        write_files(ctx.trusted_dir, (("verification/" + rel, chunks(oid)) for rel, oid in trusted_files))
        write_files(ctx.audited, ((rel, chunks(oid)) for rel, oid in configs))
        write_files(ctx.audited, ((rel, utf8_chunks(chunks(oid), rel, reds)) for rel, oid in content))
    if reds:
        return reds, ""
    # 钉选依赖和源码布局；第 5 步用所选配置解析缓存路径，第 7 步复用。
    manifest = strict_json(read(os.path.join(ctx.audited, "lake-manifest.json")), "PACKAGES",
                           "formal_math/lake-manifest.json")
    ctx.manifest_packages = packages = manifest_packages(manifest)
    open_package_snapshot(ctx, packages)
    ctx.direct_packages, ctx.package_sources, ctx.package_dynamic = check_packages(ctx, packages)
    check_package_snapshot(ctx)
    ctx.content = sorted(rel for rel, _ in content)
    ctx.modules = [rel[:-5].replace("/", ".") for rel in ctx.content]
    ctx.lock = object_at(ctx, ctx.head, b"formal_math/statement-lock.json")
    return [], "受信 %d 个文件，内容 %d 个模块，配置取自%s，%d 个依赖缓存 HEAD 匹配清单且工作树干净，核验 %d 棵 Git 树" % (
        len(trusted_files), len(content), source, len(packages), ctx.package_tree_count)


def utf8_chunks(chunks, rel, reds):
    """边写边检查 UTF-8（字符可跨块）；即使判红也读完，以继续核对 git 协议与其余文件。"""
    decoder = codecs.getincrementaldecoder("utf-8")()
    for chunk in chunks:
        if decoder is not None:
            try:
                decoder.decode(chunk)
            except UnicodeDecodeError:
                decoder = None
        yield chunk
    if decoder is not None:
        try:
            decoder.decode(b"", final=True)
            return
        except UnicodeDecodeError:
            pass
    reds.append(("CONTENT_ENCODING", "formal_math/" + rel, "内容文件不是合法的 UTF-8"))


# ---- 第 3 步：构建审计程序（受信目录，来源与配置都取自受信提交） ----

def toolchain_forbidden(paths):
    return {p for path in paths for p in (os.path.abspath(path), os.path.realpath(path))}


def toolchain_overlaps(roots, mounts, *paths):
    return any(paths_overlap(p, root, mounts) for path in paths
               for p in (os.path.abspath(path), os.path.realpath(path)) for root in roots)


def toolchain_covers_hidden(prefix, mounts):
    home = os.environ.get("HOME")
    hidden = toolchain_forbidden((*HIDDEN_HOST_ROOTS, *((home,) if home else ())))
    origin = mount_origin(prefix, mounts)[1]
    for path in hidden:
        other = mount_origin(path, mounts)[1]
        if inside(path, prefix) or (origin is not None and other is not None and
                                    origin[0] == other[0] and inside(other[1], origin[1])):
            return True
    return False


def toolchain_layout(prefix, roots, mounts):
    """宿主版本探针前，核对工具、库、头文件及源码树。"""
    prefix = os.path.abspath(prefix)

    def overlaps_forbidden(*paths):
        return toolchain_overlaps(roots, mounts, *paths)

    try:
        real_prefix = os.path.realpath(prefix, strict=True)
        if toolchain_covers_hidden(real_prefix, mounts):
            return False
        bin_dir = os.path.join(real_prefix, "bin")
        lean, lake = (os.path.join(bin_dir, name) for name in ("lean", "lake"))
        real_bin = os.path.realpath(bin_dir, strict=True)
        if overlaps_forbidden(prefix, bin_dir, lean, lake):
            return False
        if real_bin == real_prefix or not inside(real_bin, real_prefix):
            return False
        if bad_search_path(real_prefix) or bad_search_path(real_bin):
            return False
        if bad_search_path(prefix) or submount(real_prefix, mounts):
            return False

        def confined(path):
            def within(p):
                return p != real_prefix and inside(p, real_prefix) and not bad_search_path(p)

            if not within(path):
                return None
            # 逐跳解析：最终回到安装树，也不能经过树外的链接目标。
            real, pending = real_prefix, deque(path[len(real_prefix) + 1:].split("/"))
            hops = 0
            while pending:
                part = pending.popleft()
                if part in ("", "."):
                    continue
                if part == "..":
                    if real == real_prefix:
                        return None
                    real = os.path.dirname(real)
                    continue
                if real == real_prefix and part not in (*TOOLCHAIN_REQUIRED_DIRS, *TOOLCHAIN_OPTIONAL_DIRS):
                    return None
                entry = os.path.join(real, part)
                mode = os.lstat(entry).st_mode
                if not stat.S_ISLNK(mode):
                    if pending and not stat.S_ISDIR(mode):
                        return None
                    real = entry
                    continue
                hops += 1
                target = os.readlink(entry)
                if hops > 40 or bad_search_path(target):
                    return None
                if os.path.isabs(target):
                    if not within(target):
                        return None
                    real = real_prefix
                    target = target[len(real_prefix) + 1:]
                pending.extendleft(reversed(target.split("/")))
            if not within(real) or overlaps_forbidden(path, real):
                return None
            return real

        if not all(confined(p) for p in (lean, lake)):
            return False
        trees = [real_bin]
        for rel in ("lib", "lib/lean", *TOOLCHAIN_OPTIONAL_DIRS, "src/lean"):
            path = os.path.join(real_prefix, rel)
            if rel not in ("lib", "lib/lean") and not os.path.lexists(path):
                continue
            real = confined(path)
            if real is None or not os.path.isdir(real):
                return False
            trees.append(real)

        # 安装根已核对来源且无子挂载；普通后代沿用该来源，只有链接需重验真实路径。
        # 目录链接可跨已选子树；扫描其实际目录，但不重复遍历。
        seen = set()
        while trees:
            directory = trees.pop()
            if directory in seen:
                continue
            seen.add(directory)
            with os.scandir(directory) as entries:
                for entry in entries:
                    if bad_search_path(entry.path):
                        return False
                    if entry.is_symlink():
                        real = confined(entry.path)
                        if real is None:
                            return False
                        if os.path.isdir(real):
                            trees.append(real)
                    elif entry.is_dir(follow_symlinks=False):
                        trees.append(entry.path)
                    elif not entry.is_file(follow_symlinks=False):
                        return False
        return True
    except OSError:
        return False


def resolve_toolchain(pin, forbidden_roots=()):
    """只查已安装目录；不向 PATH 里的 Elan 代理询问 prefix。"""
    m = TOOLCHAIN_PIN.fullmatch(pin)
    if not m:
        raise Fault("TOOLCHAIN", b"formal_math/lean-toolchain", "工具链文件不合 leanprover/lean4:v<版本>")
    version = m[1].decode()
    home = os.environ.get("HOME")
    elan_home = os.environ.get("ELAN_HOME") or (os.path.join(home, ".elan") if home else "")
    elan_bin = os.path.join(os.path.realpath(elan_home), "bin") if elan_home else None

    def is_proxy(path):
        real = os.path.realpath(path)
        return (elan_bin is not None and any(inside(p, elan_bin) for p in (os.path.abspath(path), real))) or any(
            os.path.lexists(os.path.join(os.path.dirname(p), "elan")) for p in (path, real))

    mounts = host_mounts("TOOLCHAIN", "mountinfo")
    roots = toolchain_forbidden(forbidden_roots)

    def overlaps_forbidden(*paths):
        return toolchain_overlaps(roots, mounts, *paths)

    def matches(prefix):
        real_prefix = os.path.realpath(prefix)
        if not toolchain_layout(prefix, roots, mounts):
            return False
        bin_dir = os.path.join(real_prefix, "bin")
        lean, lake = (os.path.join(bin_dir, name) for name in ("lean", "lake"))
        if not all(os.path.isfile(p) and os.access(p, os.X_OK) and not is_proxy(p) for p in (lean, lake)):
            return False
        env = {"PATH": bin_dir + ":/usr/bin:/bin", "LANG": "C.UTF-8"}
        try:
            v = call([lean, "--version"], 60, "TOOLCHAIN", "toolchain", env=env)
            if v.returncode or not v.stdout.startswith(b"Lean (version " + m[1] + b","):
                return False
            v = call([lake, "--version"], 60, "TOOLCHAIN", "toolchain", env=env)
            return v.returncode == 0 and re.search(rb"Lean version " + re.escape(m[1]) + rb"(?=[\s,)]|$)",
                                                   bytes(v.stdout)) is not None
        except Fault as e:
            if e.args[0] != "TOOLCHAIN":
                raise
            return False

    if elan_home:
        prefix = os.path.join(elan_home, "toolchains", "leanprover--lean4---v" + version)
        if matches(prefix):
            return os.path.realpath(prefix)
    for folder in os.get_exec_path():
        candidate = os.path.join(folder, "lean")
        if overlaps_forbidden(folder, candidate, os.path.join(folder, "lake")) or not os.path.isfile(candidate) or \
                not os.access(candidate, os.X_OK) or is_proxy(candidate):
            continue
        prefix = os.path.realpath(os.path.join(os.path.dirname(os.path.realpath(candidate)), ".."))
        if matches(prefix):
            return prefix
    raise Fault("TOOLCHAIN", "lean", "没有找到本地已安装且版本匹配的 Lean/Lake 工具链 v" + version)


def step_auditor(ctx):
    if ctx.approved and ctx.prechecked_role == b"infra":
        main_pin, auditor_pin = ctx.head_toolchains
        pins = blobs(ctx, [main_pin, auditor_pin])
        if pins[main_pin] != pins[auditor_pin]:
            raise Fault("TOOLCHAIN_MISMATCH", b"formal_math/" + HEAD_TOOLCHAINS[1], "候选提交的两份工具链文件不同")
    pkg = os.path.join(ctx.trusted_dir, "verification", "auditor")
    toolchain = read(os.path.join(ctx.audited, "lean-toolchain"))
    if not os.path.isfile(os.path.join(pkg, "lean-toolchain")) or read(os.path.join(pkg, "lean-toolchain")) != toolchain:
        raise Fault("TOOLCHAIN_MISMATCH", b"auditor/lean-toolchain", "审计程序与被审包的工具链文件不同")
    ctx.prefix = getattr(ctx, "package_hash_prefix", None)
    forbidden = (*ctx.repo_paths, ctx.packages, ctx.workdir, *SANDBOX_RESERVED_PATHS)
    if ctx.prefix is None:
        ctx.prefix = resolve_toolchain(toolchain, forbidden)
    elif not toolchain_layout(ctx.prefix, toolchain_forbidden(forbidden), host_mounts("TOOLCHAIN", ctx.prefix)):
        raise Fault("TOOLCHAIN", ctx.prefix, "第 2 步选定的工具链不再满足安装路径约束")
    check_mount_snapshot(ctx)
    ctx.toolchain_version = TOOLCHAIN_PIN.fullmatch(toolchain)[1].decode()
    lake = os.path.join(ctx.prefix, "bin", "lake")
    # 编译器需要可写临时目录，但只有审计项目可写；保留宿主产物原路径。
    with tempfile.TemporaryDirectory(prefix=".fm-tmp-", dir=pkg) as scratch:
        binds = [("--bind", pkg, pkg)]
        p = sandbox(ctx, [lake, "build"], binds, {"HOME": scratch, "TMPDIR": scratch},
                    pkg, TIMEOUT["auditor"], "AUDITOR_BUILD", "auditor", merge=True,
                    limits=sandbox_limits(AUDITOR_FILE_BYTES))
    ctx.auditor = os.path.join(pkg, ".lake", "build", "bin", "fm_audit")
    if p.returncode or os.path.islink(ctx.auditor) or not os.path.isfile(ctx.auditor):
        raise Fault("AUDITOR_BUILD", pkg, "受信审计程序构建失败（退出 %d）" % p.returncode)
    digest = hashlib.sha256(read(ctx.auditor)).hexdigest()
    return [], "binary=%s sha256=%s" % (ctx.auditor, digest)


def write_manifest(ctx, filename, value):
    write_files(ctx.trusted_dir, [(filename, json.dumps(value, separators=(",", ":")).encode())])
    path = os.path.join(ctx.trusted_dir, filename)
    os.chmod(path, 0o444)
    return path


def manifest_args(ctx, name, value):
    return ["--manifest", write_manifest(ctx, name + "-manifest.json", value)]


def run_auditor(ctx, command, binds, env, timeout, *, header_budget=None, shape_budget=None, shape_files=None,
                env_budget=None):
    """在沙箱里跑受信审计程序，逐行严格解析 JSON；退出码只用于核对，不用于下结论。
    第 5 步传入本组文件与跨组预算。第 7 步只保留限长诊断与声明摘要。"""
    if header_budget is not None:
        header_budget.spend()
        timeout = header_budget.deadline - time.monotonic()
    p = sandbox(ctx, [ctx.auditor, command, *ctx.auditor_args], binds, env, ctx.audited, timeout,
                "HEADER_LIMIT" if header_budget is not None else "AUDITOR", command)
    if not p.stdout.endswith(b"\n"):
        raise Fault("AUDITOR_OUTPUT", command, "审计程序输出没有以换行结尾（退出 %d）" % p.returncode)
    rows, findings, result, start = [], [], None, 0
    env_modules = set(ctx.modules) if command == "env" else None
    locks = {}
    while start < len(p.stdout):
        if header_budget is not None:
            header_budget.spend()
        end = p.stdout.index(b"\n", start)
        row = strict_json(p.stdout[start:end], "AUDITOR_OUTPUT", command)
        start = end + 1
        if start == len(p.stdout):
            result = row
        elif isinstance(row, list) and row[:1] == ["finding"]:
            if len(row) != 6 or not all(isinstance(x, str) for x in row):
                raise Fault("AUDITOR_OUTPUT", command, "发现行无法解读")
            if env_modules is not None:
                env_budget.red(findings, env_diagnostic(row))
                del row
                continue
            _, _, path, line, code, detail = row
            if header_budget is not None:
                header_budget.red(findings, code, path, line, detail)
                if code == "HEADER_PARSE":
                    header_budget.unparsed.add(path)
            elif shape_budget is not None:
                if row[1] != command:
                    raise Fault("AUDITOR_OUTPUT", command, "发现行与子命令不匹配")
                if path not in shape_files:
                    raise Fault("AUDITOR_OUTPUT", command, "发现行不属于本组请求的文件")
                shape_budget.red(findings, code, path, line, detail)
            else:
                findings.append(row)
        elif env_modules is not None:
            if not (isinstance(row, list) and len(row) == 4 and row[0] == "lock" and
                    isinstance(row[1], str) and isinstance(row[2], str) and row[2] in env_modules and
                    isinstance(row[3], list)):
                raise Fault("AUDITOR_OUTPUT", "env", "锁行无法解读")
            name, mod = row[1:3]
            if name in locks:
                raise Fault("AUDITOR_OUTPUT", "env", f"声明名重复：{header_fragment(name)}")
            if len(locks) >= ENV_MAX_LOCK_ROWS:
                raise Fault("ENV_LIMIT", "env", "锁行超过 %d 条" % ENV_MAX_LOCK_ROWS)
            payload = json.dumps(row[3], ensure_ascii=False, separators=(",", ":")).encode("utf-8")
            locks[name] = (mod, hashlib.sha256(payload).hexdigest())
            del row, payload
        elif command == "shape" and shape_budget is not None and not (isinstance(row, list) and row[:1] == ["file"]):
            check_shape_row(row, "derive", 4, shape_files)
            shape_budget.derive([row[2], *row[3:]])
        else:
            rows.append(row)
    if command in ("shape", "shape-closure") and p.returncode == 2 and not (rows or findings) and \
            isinstance(result, list) and len(result) == 4 and result[:3] == ["fault", command, "PACKAGES"] and \
            isinstance(result[3], str):
        raise Fault("PACKAGES", command, result[3])
    if not (isinstance(result, list) and len(result) == 4 and result[:2] == ["result", command] and
            result[2] in ("red", "green") and type(result[3]) is int):
        raise Fault("AUDITOR_OUTPUT", command, "缺少结果行（退出 %d）" % p.returncode)
    if (result[2] == "red") != bool(findings) or p.returncode != (1 if findings else 0):
        raise Fault("AUDITOR_OUTPUT", command, "判定、发现与退出码 %d 不一致" % p.returncode)
    want = len(ctx.modules) if shape_files is None else len(shape_files)
    if result[3] != want:
        raise Fault("MODULE_COUNT", command, "审计程序审过 %d 个模块，应为 %d 个" % (result[3], want))
    return findings, locks if env_modules is not None else rows


# ---- 第 4 步：头部规则 ----

PROOF_LANES = {"Chan.Thm", "Chan.Proofs", "Chan.Exec"}
FOUNDATION = {"Chan.Defs", "Chan.Proxy", "Chan.Hypotheses"}
AUDIT_LANES = {"Chan.Audit", "Chan.Audit.Literal"}
EXTERNAL = {"Lean", "Init", "Std", "Mathlib", "Batteries", "Aesop", "Qq", "Plausible",
            "ProofWidgets", "LeanSearchClient", "ImportGraph", "Cli", "Lake"}


def lane(module):
    for prefix in (
        "Chan.Audit.Literal", "Chan.Defs", "Chan.Proxy", "Chan.Hypotheses", "Chan.Thm",
        "Chan.Proofs", "Chan.Exec", "Chan.Audit", "Chan.Final", "ChanChallenge",
        "ChanDyn", "ChanTest", "ChanExplore",
    ):
        if module == prefix or module.startswith(prefix + "."):
            return prefix
    return "Chan" if module == "Chan" or module.startswith("Chan.") else ""


def allowed_edge(src, dst, local, transitive=False):
    a, b = lane(src), lane(dst)
    if dst not in local:
        external = dst.partition(".")[0]
        if a in {"ChanChallenge", "Chan.Audit.Literal"}:
            return external in {"Mathlib", "Init"}
        return external in EXTERNAL
    if not a or not b:
        return False
    if a == "ChanExplore":
        return True
    if b == "ChanExplore":
        return False
    if a in {"ChanChallenge", "Chan.Audit.Literal"}:
        return b in {
            "Chan.Defs", "Chan.Hypotheses", "Chan.Audit.Literal",
        }
    if a == "Chan.Defs":
        return b == "Chan.Defs"
    if a in {"Chan.Proxy", "Chan.Hypotheses"}:
        return b in {a, "Chan.Defs"}
    if a in PROOF_LANES:
        return b in FOUNDATION | PROOF_LANES
    if a in AUDIT_LANES:
        return b in FOUNDATION | PROOF_LANES | AUDIT_LANES
    if a == "Chan.Final":
        return b == "Chan.Thm" or transitive and b in FOUNDATION | PROOF_LANES
    if a == "ChanDyn":
        return b in FOUNDATION | PROOF_LANES | AUDIT_LANES | {"Chan", "Chan.Final", "ChanDyn"}
    if a == "ChanTest":
        return b not in {"ChanChallenge", "ChanExplore"}
    return b not in {"ChanChallenge", "ChanDyn", "ChanTest"}


class HeaderBudget:
    def __init__(self):
        self.deadline = time.monotonic() + TIMEOUT["headers"]
        self.steps = self.red_bytes = 0
        self.unparsed = set()

    def spend(self, count=1):
        self.steps += count
        if self.steps > CLOSURE_MAX_STEPS or time.monotonic() >= self.deadline:
            raise Fault("HEADER_LIMIT", "headers", "头部检查工作量或时限超出（%d/%d 步）" %
                        (self.steps, CLOSURE_MAX_STEPS))

    def red(self, reds, code, path, line, detail):
        self.spend(0)
        diagnostic = source_diagnostic(code, path, line, detail)
        self.red_bytes += sum(len(part.encode("utf-8")) for part in diagnostic)
        if self.red_bytes > HEADER_MAX_RED_BYTES:
            raise Fault("HEADER_LIMIT", "headers", "头部诊断超过 %d 字节" % HEADER_MAX_RED_BYTES)
        reds.append(diagnostic)


def header_fragment(value, limit=LIMIT):
    # 先截原字符串再拼接；最终 emit() 仍负责转义，不在这里预转义。
    return value if len(value) <= limit else value[:limit - 1] + "…"


def source_diagnostic(code, path, line, detail):
    prefix, suffix = "formal_math/", ":" + header_fragment(str(line), 32)
    return (header_fragment(code),
            prefix + header_fragment(path, LIMIT - len(prefix) - len(suffix)) + suffix,
            header_fragment(detail))


def import_closure(graph, mod_of, local, budget):
    rev_graph = {m: [] for m in graph}
    lanes = defaultdict(list)
    for path, module in mod_of.items():
        budget.spend()
        lanes[lane(module)].append((path, module))
        for dst, _ in graph.get(module, ()):
            budget.spend()
            rev_graph.setdefault(dst, []).append(module)

    reds = []
    for sources in lanes.values():
        rep = sources[0][1]
        witnesses = {}
        routes = defaultdict(list)
        pending = deque()

        def remember(node, target, via):
            seen = witnesses.setdefault(node, [])
            if len(seen) < 2 and target not in seen:
                seen.append(target)
                routes[via].append((node, target))
                pending.append((node, target))

        for target in rev_graph:
            budget.spend()
            if not allowed_edge(rep, target, local, transitive=True):
                remember(target, target, None)
        # 每点至多传播两个不同见证，保留见证路径以区分经过源模块的回边。
        while pending:
            node, target = pending.popleft()
            for importer in rev_graph[node]:
                budget.spend()
                remember(importer, target, (node, target))

        entered, exited = {}, {}
        walk = [(root, False) for root in routes.get(None, ())]
        while walk:
            budget.spend()
            node, leaving = walk.pop()
            if leaving:
                exited[node] = len(entered)
            else:
                entered[node] = len(entered)
                walk.append((node, True))
                walk.extend((child, False) for child in routes.get(node, ()))

        for path, module in sources:
            without_source = None
            for dst, line in graph.get(module, ()):
                budget.spend()
                target_found = None
                returns_to_source = False
                for target in witnesses.get(dst, ()):
                    root = (module, target)
                    if target == module or (root in entered and
                            entered[root] <= entered[dst, target] < exited[root]):
                        returns_to_source = True
                    else:
                        target_found = target
                        break
                # 只有见证路径构成环时，才为这个源补算一次去掉它的传播；
                # 同一源的全部回边复用结果，并仍受同一工作量限制。
                if target_found is None and returns_to_source and dst != module:
                    if without_source is None:
                        without_source = {}
                        queue = deque()
                        for seed, _ in routes[None]:
                            budget.spend()
                            if seed != module:
                                without_source[seed] = seed
                                queue.append(seed)
                        while queue:
                            node = queue.popleft()
                            for importer in rev_graph[node]:
                                budget.spend()
                                if importer != module and importer not in without_source:
                                    without_source[importer] = without_source[node]
                                    queue.append(importer)
                    target_found = without_source.get(dst)
                if target_found is not None:
                    half = (LIMIT - 16) // 2  # 给两段模块名和连接词留位置。
                    budget.red(reds, "IMPORT_CLOSURE", path, line,
                               f"经 {header_fragment(dst, half)} 间接导入 {header_fragment(target_found, half)}")
    return reds


def step_headers(ctx):
    budget = HeaderBudget()
    mod_of = dict(zip(ctx.content, ctx.modules))
    ctx.auditor_args = manifest_args(ctx, "headers", [(mod, rel) for rel, mod in mod_of.items()])
    binds = [("--ro-bind", ctx.audited, ctx.audited), ("--ro-bind", ctx.trusted_dir, ctx.trusted_dir)]
    reds, rows = run_auditor(ctx, "headers", binds, {}, TIMEOUT["headers"], header_budget=budget)
    source = {}
    for row in rows:
        budget.spend()
        if not (isinstance(row, list) and len(row) == 5 and row[0] == "header" and isinstance(row[1], str) and
                row[1] in mod_of and row[1] not in source and row[2] == mod_of[row[1]] and
                isinstance(row[3], bool) and isinstance(row[4], list) and
                all(isinstance(i, list) and len(i) == 4 and isinstance(i[0], str) and type(i[1]) is int and
                    isinstance(i[2], bool) and isinstance(i[3], bool) for i in row[4])):
            raise Fault("AUDITOR_OUTPUT", "headers", "头部记录无法解读")
        budget.spend(len(row[4]))
        source[row[1]] = (row[3], [(dst, line, import_all) for dst, line, import_all, _ in row[4]])
    if source.keys() | budget.unparsed != set(ctx.content) or source.keys() & budget.unparsed:
        raise Fault("AUDITOR_OUTPUT", "headers", "头部记录与请求的文件不一一对应")
    local = set(ctx.modules)
    graph = {}
    for path, (is_module, imports) in source.items():
        module = mod_of[path]
        graph[module] = []
        if not is_module:
            continue  # MODULE_FIRST 已由审计程序报出。
        for dst, line, _ in imports:
            budget.spend()
            graph[module].append((dst, line))
            if dst == "Mathlib":
                budget.red(reds, "WHOLE_MATHLIB", path, line, "请只导入所需的 Mathlib 子模块")
            elif not allowed_edge(module, dst, local):
                budget.red(reds, "IMPORT_EDGE", path, line, f"禁止导入 {header_fragment(dst, LIMIT - 5)}")
    if reds:
        budget.spend(0)
        return reds, ""
    return import_closure(graph, mod_of, local, budget), "%d 个文件头" % len(source)


# ---- 第 5 步：源码形状（第四片） ----

class ShapeBudget:
    def __init__(self):
        self.cert = []
        self.red_bytes, self.cert_bytes = 0, 2  # 证书最外层的方括号。

    def red(self, reds, code, path, line, detail):
        diagnostic = source_diagnostic(code, path, line, detail)
        self.red_bytes += sum(len(part.encode()) for part in diagnostic)
        if self.red_bytes > SHAPE_MAX_RED_BYTES:
            raise Fault("SHAPE_LIMIT", "shape", "形状诊断共超过 %d 字节" % SHAPE_MAX_RED_BYTES)
        reds.append(diagnostic)

    def derive(self, record):
        if len(self.cert) >= SHAPE_MAX_CERT_ENTRIES:
            raise Fault("SHAPE_LIMIT", "shape", "派生证书超过 %d 条" % SHAPE_MAX_CERT_ENTRIES)
        encoded = json.dumps(record, separators=(",", ":")).encode()
        self.cert_bytes += len(encoded) + bool(self.cert)
        if self.cert_bytes > SHAPE_MAX_CERT_BYTES:
            raise Fault("SHAPE_LIMIT", "shape", "派生证书超过 %d 字节" % SHAPE_MAX_CERT_BYTES)
        self.cert.append((record, encoded))

    def encoded_cert(self):
        # 按原记录顺序规则排序，分隔符与上面的字节计费一致。
        yield b"["
        for i, (_, encoded) in enumerate(sorted(self.cert, key=lambda item: item[0])):
            if i:
                yield b","
            yield encoded
        yield b"]"


def check_shape_row(row, kind, width, files):
    """核对标签、本组文件、对应模块与 width 个非负整数。"""
    if not (isinstance(row, list) and len(row) == 3 + width and row[0] == kind and isinstance(row[1], str) and
            row[1] in files and row[2] == files[row[1]] and
            all(type(x) is int and x >= 0 for x in row[3:])):
        raise Fault("AUDITOR_OUTPUT", "shape", "%s 行无法解读" % kind)


def discover_source_dirs(package, roots, remaining, visible):
    """Lean 配置不执行；遍历可见源码树，找包含所需顶层模块名的目录。"""
    found = defaultdict(set)
    stack = [package]
    try:
        while stack:
            directory = stack.pop()
            remaining()
            with os.scandir(directory) as entries:
                for entry in entries:
                    if entry.name in (".lake", ".git"):
                        continue
                    if not visible(entry.path):
                        continue
                    link = entry.is_symlink()
                    if link:
                        real = os.path.realpath(entry.path, strict=True)
                        if not inside(real, package) or {".lake", ".git"}.intersection(
                                os.path.relpath(real, package).split(os.sep)):
                            raise Fault("PACKAGES", entry.path, "源码树符号链接解析到包外或缓存元数据")
                    if entry.is_dir():
                        if not link:  # 包内别名的实际目录会遍历，不沿链接递归。
                            stack.append(entry.path)
                        root = entry.name
                    elif entry.name.endswith(".lean") and entry.is_file():
                        root = entry.name[:-5]
                    else:
                        continue
                    if root in roots:
                        if bad_search_path(directory):
                            raise Fault("PACKAGES", directory, "源码目录不能加入 Lean 搜索路径")
                        found[root].add(directory)
    except OSError as e:
        raise Fault("PACKAGES", package, "无法扫描依赖源码树：%s" % type(e).__name__) from e
    return found


OLEAN_MAGIC = b"olean\x02\x01"
OLEAN_VERSION_BYTES = 33
OLEAN_GITHASH_BYTES = 41


def check_olean_header(path, version, githash):
    # Lean 4.36 的固定头：7 字节标识、33 字节以 NUL 填充的版本、41 字节 Git 哈希字段。
    expected = OLEAN_MAGIC + version.ljust(OLEAN_VERSION_BYTES, b"\0") + githash.ljust(OLEAN_GITHASH_BYTES, b"\0")
    try:
        with open(path, "rb") as stream:
            header = stream.read(len(expected))
    except OSError as e:
        raise Fault("PACKAGES", path, "无法读取预编译 .olean 文件头") from e
    if header != expected:
        raise Fault("PACKAGES", path, "预编译 .olean 魔数、Lean 版本或 githash 与工具链不符")


CACHE_LAKE_DIR = CACHE_PROJECT + "/.lake"
CACHE_PACKAGES_DIR = CACHE_LAKE_DIR + "/packages"


def shape_cache_lake(ctx, args, remaining):
    # 只给 Lake 三份已选配置，不挂载供形状审计读取的候选源码。
    binds = [("--ro-bind", os.path.join(ctx.audited, name), CACHE_PROJECT + "/" + name)
             for name in map(os.fsdecode, CONFIGS)]
    binds += [("--size", str(TMPFS_BYTES)), ("--tmpfs", CACHE_LAKE_DIR), *package_binds(ctx, CACHE_PACKAGES_DIR)]
    lake = os.path.join(ctx.prefix, "bin", "lake")
    return sandbox(ctx, [lake, "--no-build", "--no-cache", *args], binds, {}, CACHE_PROJECT,
                   remaining(), "PACKAGES", "shape-cache")


def cache_host_raw(ctx, path, mount_root):
    prefix = mount_root + "/"
    name, sep, rel = path.removeprefix(prefix).partition("/")
    if not (path.startswith(prefix) and name in ctx.manifest_packages and sep and rel):
        raise Fault("PACKAGES", path, "Lake 缓存路径不在清单包目录内")
    if bad_search_path(rel) or rel.startswith("/") or ".." in rel.split("/"):
        raise Fault("PACKAGES", path, "Lake 缓存路径不能含 .. 或无效字符")
    return os.path.join(ctx.packages, name, rel), name


def cache_host_path(ctx, path, *, directory=False):
    """将 Lake 路径映射回钉选包。只有搜索目录可以尚未物化。"""
    raw, name = cache_host_raw(ctx, path, CACHE_PACKAGES_DIR)
    root = os.path.join(ctx.packages, name)
    try:
        real = package_path(root, root, os.path.relpath(raw, root), "Lake 缓存路径", allow_missing=directory)
        if real == root or inside(real, os.path.join(root, ".git")):
            raise Fault("PACKAGES", path, "Lake 缓存路径不能指向包根或 Git 元数据")
        if directory:
            try:
                mode = os.stat(real).st_mode
            except FileNotFoundError:
                return real, name
            if not stat.S_ISDIR(mode):
                raise Fault("PACKAGES", real, "Lake 的 LEAN_PATH 条目不是目录")
    except OSError as e:
        raise Fault("PACKAGES", path, "无法读取 Lake 缓存路径：%s" % type(e).__name__) from e
    return real, name


def resolve_package_caches(ctx, remaining):
    caches, visible_direct = {}, set()

    def visible(path):
        return visible_package_source(ctx, path)
    if not ctx.manifest_packages:
        return caches
    result = shape_cache_lake(ctx, ["env", "printenv", "LEAN_PATH"], remaining)
    output = os.fsdecode(bytes(result.stdout))
    if result.returncode or not output.endswith("\n") or any(ch in output[:-1] for ch in "\r\n\0"):
        raise Fault("PACKAGES", ctx.packages, "无法从 Lake 取得单行 LEAN_PATH（退出 %d）" % result.returncode)
    for path in output[:-1].split(":"):
        if not path.startswith("/") or ".." in path.split("/"):
            raise Fault("PACKAGES", path, "Lake 的 LEAN_PATH 条目必须是绝对路径且不能含 ..")
        path = os.path.normpath(path)
        if path == CACHE_LAKE_DIR + "/build/lib/lean" or inside(path, ctx.prefix):
            continue
        real, name = cache_host_path(ctx, path, directory=True)
        raw, _ = cache_host_raw(ctx, path, CACHE_PACKAGES_DIR)
        boundary = os.path.join(ctx.packages, name)
        snapshot = cache_directory_snapshot(raw, boundary, remaining)
        entry = boundary, snapshot
        if snapshot[0] != real or ctx.package_search_dirs.setdefault(raw, entry) != entry:
            raise Fault("PACKAGES", raw, "读取时 Lake 缓存目录发生变化")
        caches[real] = name
        if name in ctx.direct_packages and resolve_package_links(raw, boundary, visible)[0] is not None:
            visible_direct.add(real)
    check_package_roots(caches)
    for name in ctx.direct_packages:
        remaining()
        try:
            if any(pkg == name and cache in visible_direct and has_package_file(
                    cache, ".olean", boundary=os.path.join(ctx.packages, name), visible=visible)
                   for cache, pkg in caches.items()):
                continue
        except OSError as e:
            raise Fault("PACKAGES", name, "无法扫描直接依赖缓存：%s" % type(e).__name__) from e
        raise Fault("PACKAGES", name, "Lake 解析的直接依赖缓存缺预编译 .olean")
    return caches


def lake_query_batches(targets, limit):
    batch, size = [], 0
    for target in targets:
        cost = len(target.encode("utf-8")) + 1 + struct.calcsize("P")
        if cost > limit:
            raise Fault("PACKAGES", target, "单个 Lake query 目标超过 %d 字节的参数预算" % limit)
        if size + cost > limit:
            yield batch
            batch, size = [], 0
        batch.append(target)
        size += cost
    if batch:
        yield batch


def shape_binds(ctx):
    return [("--ro-bind", ctx.audited, ctx.audited), *package_binds(ctx, PACKAGE_MOUNT_ROOT),
            ("--ro-bind", ctx.trusted_dir, ctx.trusted_dir)]


def shape_cache_env(ctx):
    return {"LEAN_PATH": ":".join(package_cache_search(ctx)), "LEAN_SYSROOT": ctx.prefix}


def shape_cache_targets(ctx, modules, remaining):
    libs = sorted(modules)
    index = getattr(ctx, "shape_closure_runs", 0)
    ctx.shape_closure_runs = index + 1
    ctx.auditor_args = manifest_args(ctx, f"shape-closure-{index}", {
        "libs": libs, "caches": [package_sandbox_path(ctx, p) for p in ctx.package_caches]})
    findings, rows = run_auditor(ctx, "shape-closure", shape_binds(ctx), shape_cache_env(ctx), remaining(),
                                 shape_files=libs)
    if findings:
        raise Fault("AUDITOR_OUTPUT", "shape-closure", "闭包枚举不应返回诊断")
    targets, seen = {}, set()
    for row in rows:
        if not (isinstance(row, list) and len(row) == 4 and row[0] == "module" and
                all(isinstance(s, str) and s for s in row[1:])):
            raise Fault("AUDITOR_OUTPUT", "shape-closure", "闭包模块行无法解读")
        _, module, path, real = row
        if module in seen:
            raise Fault("AUDITOR_OUTPUT", "shape-closure", "闭包模块重复")
        seen.add(module)
        if module.partition(".")[0] in TOOLCHAIN_ROOTS:
            if real == ctx.prefix or not inside(real, ctx.prefix):
                raise Fault("PACKAGES", real, "工具链模块不在工具链目录")
            continue
        if ":" in module:
            raise Fault("PACKAGES", module, "模块名不能用作 Lake 目标")
        raw, owner = cache_host_raw(ctx, path, PACKAGE_MOUNT_ROOT)
        expected, _ = cache_host_raw(ctx, real, PACKAGE_MOUNT_ROOT)
        if not any(pkg == owner and expected != root and inside(expected, root)
                   for root, pkg in ctx.package_caches.items()):
            raise Fault("PACKAGES", real, "非工具链模块不在本包的 Lake 缓存目录")
        targets[f"@{owner}/+{module}:olean"] = raw, expected
    if "Init" not in seen:
        raise Fault("AUDITOR_OUTPUT", "shape-closure", "闭包缺隐式工具链导入")
    ctx.shape_closure_count = len(seen)
    log("shape-closure", f"{len(seen)} 个模块（含工具链），{len(targets)} 个包缓存目标".encode())
    return targets


def verify_shape_cache(ctx, modules, remaining):
    targets = shape_cache_targets(ctx, modules, remaining)
    if not targets:
        return {}
    bin_dir = os.path.join(ctx.prefix, "bin")
    lean = os.path.join(bin_dir, "lean")
    env = {"PATH": bin_dir + ":/usr/bin:/bin", "LANG": "C.UTF-8"}
    p = call([lean, "--githash"], min(60, remaining()), "PACKAGES", "shape-cache", env=env)
    githash = bytes(p.stdout).removesuffix(b"\n")
    if p.returncode or not re.fullmatch(rb"[0-9a-f]{40}", githash):
        raise Fault("PACKAGES", lean, "无法读取受信 Lean 的 githash")
    verified = {}
    for target, (path, expected) in targets.items():
        owner, module = target[1:].split("/+", 1)
        boundary = os.path.join(ctx.packages, owner)
        real, _, olean_digest = pin_package_file(ctx, path, boundary, remaining=remaining)
        if real != expected:
            raise Fault("PACKAGES", path, "沙箱与宿主解析的 .olean 路径不同")
        files = {".olean": olean_digest.hex()}
        for suffix in (".trace", ".olean.private", ".olean.server", ".ir", ".ir.sig"):
            for stem in {path.removesuffix(".olean"), real.removesuffix(".olean")}:
                pinned = pin_package_file(ctx, stem + suffix, boundary, optional=True, remaining=remaining)
                if pinned is not None and suffix != ".trace" and stem == real.removesuffix(".olean"):
                    files[suffix] = pinned[2].hex()
        targets[target] = real
        check_olean_header(real, ctx.toolchain_version.encode("ascii"), githash)
        verified[module.removesuffix(":olean")] = {"path": package_sandbox_path(ctx, real), "files": files}

    for batch in lake_query_batches(targets, LAKE_QUERY_ARG_BYTES):
        result = shape_cache_lake(ctx, ["query", *batch], remaining)
        if result.returncode:
            raise Fault("PACKAGES", ctx.packages, "Lake 预编译 trace 核验失败（退出 %d）" % result.returncode)
        output = bytes(result.stdout).split(b"\n")
        if output[-1] != b"" or len(output) != len(batch) + 1:
            raise Fault("PACKAGES", ctx.packages, "Lake query 返回路径行数与目标数不一致")
        for target, line in zip(batch, output[:-1]):
            real, _ = cache_host_path(ctx, os.fsdecode(line))
            if real != targets[target]:
                raise Fault("PACKAGES", line, "Lake query 与形状审计选中的 .olean 不是同一文件")
    return verified


def package_cache_search(ctx):
    return [package_sandbox_path(ctx, path) for path in ctx.package_search_dirs]


def shape_source_paths(ctx, libraries, remaining):
    roots = {lib.partition(".")[0] for lib in libraries}
    discovered = defaultdict(set)
    for package in ctx.package_dynamic:
        for root, dirs in discover_source_dirs(package, roots, remaining,
                                               lambda p: visible_package_source(ctx, p)).items():
            discovered[root].update(dirs)
    return discovered


def shape_source_env(ctx, libs, discovered):
    roots = {lib.partition(".")[0] for lib in libs}
    extra = sorted({d for root in roots for d in discovered[root]})
    lean_src = os.path.join(ctx.prefix, "src", "lean")
    sources = dict.fromkeys([*(package_sandbox_path(ctx, p) for p in (*ctx.package_sources, *extra)),
                             os.path.join(lean_src, "lake"), lean_src])
    return {"LEAN_SRC_PATH": ":".join(sources)}


def shape_manifest(libs, files):
    return {"libs": libs, "files": files}


def step_shape(ctx):
    """先由 shape-plan 按模块制的导入规则算出每个文件在真实构建里加载的库模块，按集合分组；每组一个沙箱进程，
    只加载这组库导入（被审产物目录不在搜索路径上），只解析不精化。派生目标类语法节点的位置写成派生证书，
    放在受信目录下交给第 7 步。"""
    remaining = step_remaining("shape", "AUDITOR", 5)
    check_package_snapshot(ctx, remaining)
    binds = shape_binds(ctx)
    ctx.package_caches = resolve_package_caches(ctx, remaining)
    env = {"LEAN_PATH": ":".join(package_cache_search(ctx)), "LEAN_SYSROOT": ctx.prefix}
    mod_of = dict(zip(ctx.content, ctx.modules))
    budget = ShapeBudget()
    ctx.auditor_args = manifest_args(ctx, "shape-plan", [(mod, rel) for rel, mod in mod_of.items()])
    findings, rows = run_auditor(ctx, "shape-plan", binds, env, remaining(),
                                 shape_budget=budget, shape_files=mod_of)
    if findings:
        if any(code != "SHAPE_IMPORT" for code, _, _ in findings):
            raise Fault("AUDITOR_OUTPUT", "shape-plan", "分组计划返回了非 SHAPE_IMPORT 诊断")
        return findings, "%d 个文件存在缺失的包内导入" % len(ctx.content)
    groups, planned = {}, set()
    for row in rows:
        if not (isinstance(row, list) and len(row) == 4 and row[0] == "plan" and isinstance(row[1], str) and
                            row[1] in mod_of and row[1] not in planned and row[2] == mod_of[row[1]] and
                            isinstance(row[3], list) and all(isinstance(x, str) and x and "\0" not in x and
                                                             not x.startswith("-") for x in row[3])):
            raise Fault("AUDITOR_OUTPUT", "shape-plan", "分组行无法解读")
        planned.add(row[1])
        groups.setdefault(tuple(sorted(set(row[3]))), []).append(row[1])
    if planned != set(ctx.content):
        raise Fault("AUDITOR_OUTPUT", "shape-plan", "分组行与请求的文件不一一对应")
    libraries = {lib for libs in groups for lib in libs}
    verified = verify_shape_cache(ctx, libraries, remaining)
    verified_path = write_manifest(ctx, "shape-verified.json", verified)
    check_package_snapshot(ctx, remaining)
    discovered = shape_source_paths(ctx, libraries, remaining)
    reds, seen, commands = [], set(), 0
    for i, (libs, paths) in enumerate(sorted(groups.items())):
        group_env = {**env, **shape_source_env(ctx, libs, discovered)}
        files = {rel: mod_of[rel] for rel in paths}
        ctx.auditor_args = ["--verified", verified_path, *manifest_args(
            ctx, f"shape-group-{i}", shape_manifest(libs, [(mod, rel) for rel, mod in files.items()]))]
        group_binds = binds
        snap_dir = None
        if verified and any(lib.partition(".")[0] not in TOOLCHAIN_ROOTS for lib in libs):
            snap_dir = os.path.join(ctx.workdir, f"shape-snap-{i}")
            mkdir(snap_dir, 0o700)
            group_binds = [*binds, ("--bind", snap_dir, snap_dir)]
            group_env["TMPDIR"] = snap_dir
        try:
            findings, rows = run_auditor(ctx, "shape", group_binds, group_env, remaining(),
                                         shape_budget=budget, shape_files=files)
        except Fault:
            check_package_snapshot(ctx, remaining)
            raise
        finally:
            if snap_dir is not None:
                shutil.rmtree(snap_dir, ignore_errors=True)
        for row in rows:
            check_shape_row(row, "file", 1, files)
        if sorted(r[1] for r in rows) != sorted(files):
            raise Fault("AUDITOR_OUTPUT", "shape", "文件行与本组请求的文件不一一对应")
        reds.extend(findings)
        commands += sum(r[3] for r in rows)
        seen.update(files)
    if seen != set(ctx.content):
        raise Fault("AUDITOR_OUTPUT", "shape", "有文件没有被任何一组审过")
    check_package_snapshot(ctx, remaining)
    ctx.certificate = os.path.join(ctx.trusted_dir, "derived.json")
    write_files(ctx.trusted_dir, [("derived.json", budget.encoded_cert())])
    detail = "%d 个文件分 %d 组库导入，%d 条命令，%d 个派生目标类节点" % (
        len(ctx.content), len(groups), commands, len(budget.cert))
    detail += "；传递闭包 %d 个模块（含工具链）" % ctx.shape_closure_count
    if verified:
        detail += "；%d 个外部模块通过 Lake 只读缓存核验" % len(verified)
    remaining()
    return reds, detail


# ---- 第 6 步：沙箱构建 ----

# Lake 4.36.0 在 .lake 里为每个内容模块 A/B/C 放的文件（真实仓库与自测构建实测），以及其余允许出现的目录项。
LIB_SUFFIXES = (".olean", ".olean.hash", ".olean.private", ".olean.private.hash", ".olean.server",
                ".olean.server.hash", ".ilean", ".ilean.hash", ".ir", ".ir.hash", ".ir.sig", ".ir.sig.hash", ".trace")
IR_SUFFIXES = (".c", ".c.hash", ".setup.json")
ARTIFACT_SUFFIXES = (("build/lib/lean/", frozenset(LIB_SUFFIXES)), ("build/ir/", frozenset(IR_SUFFIXES)))
LONGEST_ARTIFACT_SUFFIXES = tuple((p.encode("ascii"), max(s, key=len).encode("ascii"))
                                  for p, s in ARTIFACT_SUFFIXES)
CONFIG_DIR = re.compile(r"config/[0-9]+")
CONFIG_FILE = re.compile(r"config/[0-9]+/lakefile\.olean(\.trace)?")


STEP6_BUILD_RED = 122

# unshare 的私有挂载命名空间先施加字节与 inode 硬限，再由原进程 exec bwrap。
# 这个启动器和两个空挂载点只存在于宿主工作目录；沙箱内只绑定两个 tmpfs 本身。
PREMOUNT_HELPER = r'''
import os
import subprocess
import sys

for name, child, size, inodes in MOUNTS:
    mountpoint = os.path.join(os.path.dirname(__file__), name)
    options = f"size={size},nr_inodes={inodes},mode=0755,nosuid,nodev"
    subprocess.run(["/usr/bin/mount", "-n", "-t", "tmpfs", "-o", options, "tmpfs", mountpoint], check=True)
    path = os.path.join(mountpoint, child)
    os.mkdir(path, 0o755)
    os.chmod(path, 0o755)

os.execv("/usr/bin/bwrap", sys.argv[1:])
'''


STEP6_EXEC = '''import os, sys
fd, cmd = int(sys.argv[1]), sys.argv[2:]
os.write(fd, b"P"); os.set_inheritable(fd, False)
try: os.execv(cmd[0], cmd)
except OSError: os.write(fd, b"E"); os._exit(126)
'''


# 辅助器写自运行器本身（受信 blob），不挂载受信目录。
# stdout 专用于导出，Lake 的两个标准输出都转至辅助器 stderr。
STEP6_HELPER = r'''
import ctypes

PR_SET_DUMPABLE, PR_GET_DUMPABLE = 4, 3
libc = ctypes.CDLL(None, use_errno=True)
if libc.prctl(PR_SET_DUMPABLE, 0, 0, 0, 0) != 0 or libc.prctl(PR_GET_DUMPABLE, 0, 0, 0, 0) != 0:
    raise SystemExit(2)

import errno
from itertools import chain
import os
import re
import resource
import selectors
import signal
import stat
import struct
import subprocess
import sys
import time

FRAME = struct.Struct("!IIBQ")  # 路径长度，含类型的 st_mode，帧类型，内容长度
DIR = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
CONFIG = re.compile(CONFIG)
CONFIG_DIR = re.compile(CONFIG_DIR)
root = sys.argv[1]
tmp, tmp_inodes, byte_max, inode_max = map(int, sys.argv[2:6])
bin_dir, version = sys.argv[6:8]
args = sys.argv[8:]
sep = args.index("--")
limits, command = args[:sep], args[sep + 1:]
prlimit = ["/usr/bin/prlimit", *limits, "--"]


class DiskLimit(Exception):
    pass


def tmpfs_usage(path, vfs, byte_cap, inode_cap):
    if not vfs.f_bavail or not vfs.f_ffree or vfs.f_files - vfs.f_ffree > inode_cap:
        print(f"step6: {path} 的 tmpfs 空间或 inode 耗尽／超限", file=sys.stderr)
        raise DiskLimit()
    return (vfs.f_bavail * vfs.f_frsize <= min(65536, byte_cap // 64)
            or vfs.f_ffree <= max(1, min(64, inode_cap // 64)))


def probe_namespaces():
    denied = []
    for name, flag in (("CLONE_NEWUSER", 0x10000000), ("CLONE_NEWNS", 0x00020000)):
        ctypes.set_errno(0)
        rc = libc.unshare(flag)
        error = ctypes.get_errno()
        if rc != -1 or error not in (errno.ENOSPC, errno.EPERM, errno.EUSERS, errno.EACCES):
            raise ValueError(f"unshare({name}) 未被内核拒绝（退出 {rc}，errno={error}）")
        denied.append(f"{name}={error}")
    print("step6: 内核已拒绝 unshare：" + " ".join(denied), file=sys.stderr, flush=True)


def probe_seccomp():
    for name, args in (("memfd_create", (b"probe", 0)), ("shmget", (0, 4096, 0o1600))):
        ctypes.set_errno(0)
        rc = libc.syscall(SYSCALLS[name], *args)
        error = ctypes.get_errno()
        if rc != -1 or error != errno.EPERM:
            raise ValueError(f"{name} 未被 seccomp 以 EPERM 拒绝（退出 {rc}，errno={error}）")
    print("step6: seccomp 已拒绝 memfd_create/shmget（EPERM）", file=sys.stderr, flush=True)


def probe():
    if os.getpid() != 1:  # 整个构建进程树由本 PID 命名空间收尾。
        raise ValueError("不是沙箱 PID 1")
    if (os.getuid(), os.getgid()) != (65534, 65534):
        raise ValueError("构建必须以 UID/GID 65534 运行")
    probe_namespaces()
    probe_seccomp()
    with open("/proc/self/mountinfo", "rb") as f:
        mounts = {}
        for line in f:
            line = line.rstrip(b"\n")
            if not line:
                continue
            fields = line.split(b" ")
            if len(fields) < 10 or not all(fields[:6]):
                raise ValueError("mountinfo 固定字段不完整")
            end = fields.index(b"-", 6)
            if len(fields) != end + 4 or not all(fields[6:end]) or not fields[end + 1]:
                raise ValueError("mountinfo 字段数错误")
            mounts[fields[4]] = fields[end + 1]
    shm = max(4096, os.sysconf("SC_PAGE_SIZE"))
    caps = []
    for path, size, inodes in (("/tmp", tmp, tmp_inodes), ("/dev/shm", shm, None), (root, byte_max, inode_max)):
        key = os.fsencode(path).replace(b"\\", b"\\134").replace(b" ", b"\\040").replace(b"\t", b"\\011")
        vfs = os.statvfs(path)
        if mounts.get(key) != b"tmpfs" or not 0 < vfs.f_blocks * vfs.f_frsize <= size:
            raise ValueError(f"{path} 不是带容量上限的 tmpfs")
        if inodes is not None:
            if not 0 < vfs.f_files <= inodes:
                raise ValueError(f"{path} 没有生效的 tmpfs inode 硬限额")
            if vfs.f_flag & os.ST_RDONLY:
                raise ValueError(f"{path} 没有可写挂载")
            tmpfs_usage(path, vfs, size, inodes)
            caps.append(vfs.f_files)
    for path in ("/", "/dev", "/dev/shm", "/dev/pts", "/proc", os.path.dirname(root),
                 root + "/packages", "/fm_step6.py", "/fm_step6_exec.py", "/fm_step6_mods.txt"):
        if not os.statvfs(path).f_flag & os.ST_RDONLY:
            raise ValueError(f"{path} 没有只读挂载")
    expected = {}
    for arg in limits:
        key, value = arg.removeprefix("--").split("=")
        expected[key] = tuple(map(int, value.split(":")))
    for key in ("as", "nproc", "fsize", "nofile"):
        if resource.getrlimit(getattr(resource, "RLIMIT_" + key.upper())) != expected[key]:
            raise ValueError(f"{key} 限额未生效")
    pin = version.encode()
    for tool in ("lean", "lake"):
        result = subprocess.run([*prlimit, os.path.join(bin_dir, tool), "--version"],
                                stdout=subprocess.PIPE, close_fds=True, timeout=60)
        matched = (result.stdout.startswith(b"Lean (version " + pin + b",") if tool == "lean" else
                   re.search(rb"Lean version " + re.escape(pin) + rb"(?=[\s,)]|$)", result.stdout) is not None)
        if result.returncode or not matched:
            raise ValueError(f"{tool} --version 启动失败或与钉选版本 {version} 不符（退出 {result.returncode}）")
    print(f"step6: tmpfs/prlimit 已核对；Lean/Lake {version}；UID/GID 65534；辅助器不可调试",
          file=sys.stderr, flush=True)
    print(f"step6: 内核 inode 硬限 /tmp={caps[0]} .lake={caps[1]}", file=sys.stderr, flush=True)


def walk(fd, parent="", descend=None):
    """用目录 fd 枚举，packages 只记沙箱里的挂载点，不读取依赖树。"""
    try:
        names = os.scandir(fd)
    except OSError as exc:
        if exc.errno != errno.EACCES:
            raise
        yield parent, os.fstat(fd), 3, fd, None
        return
    with names:
        try:
            first = next(names, None)  # scandir 可能到首次读取才检查权限。
        except PermissionError:
            yield parent, os.fstat(fd), 3, fd, None
            return
        yield parent, os.fstat(fd), 0, fd, None
        if first is None:
            return
        for entry in chain((first,), names):
            name = entry.name
            rel = parent + "/" + name if parent else name
            if rel == "packages":
                continue
            st = None
            try:
                st = entry.stat(follow_symlinks=False)
                child = (os.open(name, DIR, dir_fd=fd)
                         if stat.S_ISDIR(st.st_mode) and (descend is None or descend(rel)) else None)
            except (FileNotFoundError, NotADirectoryError):
                yield rel, None, 2, fd, name
                continue
            except OSError as exc:
                if exc.errno == errno.ELOOP:
                    yield rel, None, 2, fd, name
                    continue
                if exc.errno == errno.EACCES:
                    yield rel, st, 3 if st is not None else 2, fd, name
                    continue
                raise
            if child is None:
                yield rel, st, 0, fd, name
            else:
                try:
                    yield from walk(child, rel, descend)
                finally:
                    os.close(child)


def watch(fd):
    tmp_near = tmpfs_usage("/tmp", os.statvfs("/tmp"), tmp, tmp_inodes)
    lake_near = tmpfs_usage(root, os.fstatvfs(fd), byte_max, inode_max)
    total, inodes = 0, 1  # packages 挂载点
    for _, st, _, _, _ in walk(fd):
        inodes += 1
        total += max(st.st_size, st.st_blocks * 512) if st is not None else 0
        if total > byte_max or inodes > inode_max:
            raise DiskLimit()
    return tmp_near or lake_near


def stop_build(p):
    if p.poll() is None:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    # Lake 退出后，后台作业也不能继续修改 .lake。PID 1 收割所有后代再打包。
    try:
        os.kill(-1, signal.SIGKILL)
    except ProcessLookupError:
        pass
    p.wait()
    while True:
        try:
            os.waitpid(-1, 0)
        except ChildProcessError:
            return


def monitor_build(p, fd, near):
    # 退出前清理可能先于下一次采样；锁存曾观察到的用量及构建输出里的系统错误。
    disk_errors = (b"No space left on device", b"Disk quota exceeded",
                   *(f"[Errno {code}]".encode("ascii") for code in (errno.ENOSPC, errno.EDQUOT)))
    tail_size = max(map(len, disk_errors)) - 1
    tail, reported = b"", False
    with p.stdout, selectors.DefaultSelector() as logs:
        logs.register(p.stdout, selectors.EVENT_READ)

        def relay(timeout):
            for key, _ in logs.select(timeout):
                data = os.read(key.fd, 65536)
                if not data:
                    logs.unregister(key.fileobj)
                    continue
                if not reported:
                    observe(data)
                sys.stderr.buffer.write(data)
                sys.stderr.buffer.flush()

        def observe(data):
            nonlocal tail, reported
            window = tail + data
            reported = any(marker in window for marker in disk_errors)
            tail = window[-tail_size:]

        try:
            next_check = 0
            while p.poll() is None:
                now = time.monotonic()
                if now >= next_check:
                    near = watch(fd) or near
                    next_check = time.monotonic() + 0.2
                relay(max(0, next_check - time.monotonic()))
            near = watch(fd) or near
        finally:
            stop_build(p)
            # 后代已收割；退出前的最后一段诊断也必须纳入判定。
            while logs.get_map():
                relay(None)
    return near or reported


def export(fd, mod_paths, dir_paths):
    out = sys.stdout.buffer

    def module_file(rel):
        for prefix, suffixes in ARTIFACT_SUFFIXES:
            if rel.startswith(prefix):
                stem, dot, tail = rel[len(prefix):].partition(".")
                return bool(dot) and stem in mod_paths and dot + tail in suffixes
        return False

    def frame(rel, mode, flag, size=0):
        path = os.fsencode(rel)
        out.write(FRAME.pack(len(path), mode, flag, size))
        out.write(path)
    def allowed_dir(rel):
        return rel in dir_paths or CONFIG_DIR.fullmatch(rel)

    frame("packages", stat.S_IFDIR | 0o755, 0)
    for rel, st, flag, parent, name in walk(fd, descend=allowed_dir):
        mode = st.st_mode if st is not None else 0
        if not (stat.S_ISREG(mode) and not (mode & 0o7111) and mode & 0o400 and
                (module_file(rel) or CONFIG.fullmatch(rel))):
            frame(rel, mode, flag)
        elif st.st_size > FILE_BYTES:
            frame(rel, mode, 5)
        else:
            with os.fdopen(os.open(name, os.O_RDONLY | os.O_NOFOLLOW, dir_fd=parent), "rb") as f:
                if os.fstat(f.fileno()) != st:
                    raise ValueError("产物读取前的元信息不一致")
                frame(rel, mode, 1, st.st_size)
                left = st.st_size
                while left:
                    data = f.read(min(left, 65536))
                    if not data:
                        raise ValueError("产物提前结束")
                    out.write(data)
                    left -= len(data)
    frame("", 0, 4)
    out.flush()


def main():
    try:
        probe()
        with open("/fm_step6_mods.txt", encoding="ascii") as f:
            mod_paths = {line.rstrip("\n") for line in f}
        with open("/fm_step6_dirs.txt", encoding="ascii") as f:
            dir_paths = {line.rstrip("\n") for line in f}
        fd = os.open(root, DIR)
    except DiskLimit:
        return 120
    except (OSError, ValueError, KeyError, subprocess.TimeoutExpired) as exc:
        print("step6 probe:", exc, file=sys.stderr)
        return 2
    try:
        near = watch(fd)
        r_fd, w_fd = os.pipe()
        with os.fdopen(r_fd, "rb") as receipt:
            try:
                os.set_inheritable(w_fd, True)
                p = subprocess.Popen([*prlimit, sys.executable, "-I", "/fm_step6_exec.py", str(w_fd), *command],
                                     pass_fds=(w_fd,), stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                     close_fds=True, start_new_session=True)
            finally:
                os.close(w_fd)
            disk_limited = monitor_build(p, fd, near)
            ack = receipt.read(3)  # 已无写端；最多只需三字节即可拒绝任何超长回执。
        if ack != b"P":
            reason = {b"": "未进入启动器", b"PE": "lake exec 失败"}.get(ack, "启动回执不合")
            print(f"step6: {reason}（退出 {p.returncode}）", file=sys.stderr)
            return 2
        if p.returncode < 0:
            return 128 - p.returncode
        if p.returncode:
            if disk_limited:
                return 120
            print(f"lake build --wfail 退出 {p.returncode}", file=sys.stderr)
            return STEP6_BUILD_RED
        watch(fd)
    except (DiskLimit, RecursionError):
        return 120
    except OSError as exc:
        print("step6 build:", exc, file=sys.stderr)
        return 120 if exc.errno in (errno.ENOSPC, errno.EDQUOT) else 121
    try:
        export(fd, mod_paths, dir_paths)
    except (OSError, ValueError, RecursionError) as exc:
        print("step6 export:", exc, file=sys.stderr)
        return 121
    return 0


raise SystemExit(main())
'''


class BuildExport:
    """在 selector 里增量解帧；计费先于保留文件字节。"""
    FRAME = struct.Struct("!IIBQ")
    PATH_MAX = 4096
    KINDS = {stat.S_IFREG, stat.S_IFDIR, stat.S_IFLNK, stat.S_IFIFO, stat.S_IFSOCK, stat.S_IFBLK, stat.S_IFCHR}

    def __init__(self, root):
        self.root = root
        self.entries = {}
        self.buf = bytearray()
        self.total = self.count = 0
        self.pending = None
        self.ended = False

    def bad(self, detail):
        raise Fault("BUILD_EXPORT", self.root, detail)

    def disk_limit(self):
        raise Fault("BUILD_DISK_LIMIT", self.root, "导出超过 .lake 的字节数或目录项上限")

    def read(self, fd):
        chunk = os.read(fd, PIPE_CHUNK_BYTES)
        if not chunk:
            if self.buf or self.pending is not None or self.entries and not self.ended:
                self.bad("导出帧提前结束")
            return False
        self.buf.extend(chunk)
        while self.buf:
            if self.ended:
                self.bad("结束帧后还有数据")
            if self.pending is not None:
                rel, mode, left, data = self.pending
                n = min(left, len(self.buf))
                data.extend(self.buf[:n])
                del self.buf[:n]
                if n < left:
                    self.pending = (rel, mode, left - n, data)
                else:
                    self.entries[rel] = (mode, 1, data)
                    self.pending = None
                continue
            if len(self.buf) < self.FRAME.size:
                break
            length, mode, flag, size = self.FRAME.unpack_from(self.buf)
            if length > self.PATH_MAX or flag > 5 or flag != 1 and size:
                self.bad("导出帧头非法")
            end = self.FRAME.size + length
            if len(self.buf) < end:
                break
            rel = os.fsdecode(bytes(self.buf[self.FRAME.size:end]))
            del self.buf[:end]
            if flag == 4:
                if rel or mode:
                    self.bad("结束帧非法")
                self.ended = True
                continue
            kind = stat.S_IFMT(mode)
            if (rel and any(p in ("", ".", "..") or "\0" in p for p in rel.split("/")) or rel in self.entries or
                    mode > 0xFFFF or (mode != 0 if flag == 2 else kind not in self.KINDS) or
                    flag in (1, 5) and kind != stat.S_IFREG or
                    (flag == 3 or not rel or rel == "packages") and kind != stat.S_IFDIR):
                self.bad("导出路径、模式或类型非法")
            self.count += 1
            self.total += size
            if (flag == 5 or size > BUILD_FILE_BYTES or self.total > BUILD_LAKE_MAX_BYTES or
                    self.count > BUILD_LAKE_MAX_INODES):
                self.disk_limit()
            if size:
                self.pending = (rel, mode, size, bytearray())
            else:
                self.entries[rel] = (mode, flag, b"" if flag == 1 else None)
        return True

    def finish(self):
        if not self.ended or "" not in self.entries or "packages" not in self.entries:
            self.bad("导出缺根目录、packages 挂载点或结束帧")
        for rel in self.entries:
            if rel:
                parent = self.entries.get(rel.rpartition("/")[0])
                if parent is None or not stat.S_ISDIR(parent[0]) or parent[1] != 0 and rel != "packages":
                    self.bad("导出缺少可读的父目录")
        return self.entries


def artifact_layout(ctx):
    mod_paths = {m.replace(".", "/") for m in ctx.modules}
    dirs = {"build", "packages", "config", "build/lib", "build/lib/lean", "build/ir"}
    for stem in mod_paths:
        parent = stem.rpartition("/")[0]
        while parent and "build/lib/lean/" + parent not in dirs:
            dirs.update(("build/lib/lean/" + parent, "build/ir/" + parent))
            parent = parent.rpartition("/")[0]
    return mod_paths, dirs


def artifact_file(rel, mod_paths):
    # 模块路径段不含点；第一个点之后须完整匹配对应目录的后缀。
    for prefix, suffixes in ARTIFACT_SUFFIXES:
        if rel.startswith(prefix):
            stem, dot, tail = rel[len(prefix):].partition(".")
            return bool(dot) and stem in mod_paths and dot + tail in suffixes
    return False


def artifact_reds(ctx, entries, layout):
    """被审构建可写的整个 .lake 逐项过形状表：在导出的目录项表上检查，不读取宿主路径。
    - ARTIFACT_ROOT：build/lib/lean 顶层不是内容根（第 7 步的搜索路径上它排在工具链库之前，会遮住 Init 等）；
    - ARTIFACT_FORM：不是普通文件或目录（符号链接、设备、管道、套接字），目录不是属主可读写进入或带特殊位，
      文件带执行位或特殊位、属主不可读，目录列不出；
    - EXTRA_ARTIFACT：形状表外的目录项（名字带多余的点、隐藏名、没有源码的模块、依赖挂载点下有东西等）；
    - NO_ARTIFACT：内容模块缺 .olean。"""
    mod_paths, dirs = layout
    children = defaultdict(list)
    for rel in sorted(entries):
        if rel:
            children[rel.rpartition("/")[0]].append(rel)
    reds, good = [], set()

    def red(code, rel, msg):
        reds.append((code, "formal_math/.lake/" + rel if rel else "formal_math/.lake", msg))

    def visit(rel):
        kind, flag, _ = entries[rel]
        mode = stat.S_IMODE(kind)
        if flag == 2:
            return red("ARTIFACT_FORM", rel, "读不到目录项")
        if rel.startswith("build/lib/lean/") and rel.count("/") == 3 and \
                rel.rsplit("/", 1)[1].split(".")[0] not in ROOT_NAMES:
            return red("ARTIFACT_ROOT", rel, "产物目录顶层只许内容根")
        if not (stat.S_ISDIR(kind) or stat.S_ISREG(kind)):
            return red("ARTIFACT_FORM", rel, "不是普通文件或目录")
        if rel and not (rel in dirs or CONFIG_DIR.fullmatch(rel) if stat.S_ISDIR(kind)
                        else artifact_file(rel, mod_paths) or CONFIG_FILE.fullmatch(rel)):
            return red("EXTRA_ARTIFACT", rel, "形状表外的目录项")
        if stat.S_ISREG(kind):
            if mode & 0o7111 or not mode & 0o400:
                return red("ARTIFACT_FORM", rel, "文件模式 %o 不合（不许执行位与特殊位，属主须可读）" % mode)
            good.add(rel)
            return
        if mode & 0o7000 or mode & 0o700 != 0o700:
            return red("ARTIFACT_FORM", rel, "目录模式 %o 不合（属主须可读写进入，不许特殊位）" % mode)
        if flag == 3:
            return red("ARTIFACT_FORM", rel, "目录列不出")
        for child in children[rel]:
            visit(child)

    visit("")
    for m in ctx.modules:
        stem = m.replace(".", "/")
        if "build/lib/lean/%s.olean" % stem not in good:
            reds.append(("NO_ARTIFACT", "formal_math/%s.lean" % stem, "默认目标的构建没有产出这个模块的 .olean"))
    return reds


def step_build(ctx):
    remaining = step_remaining("build", "BUILD", 6)
    check_package_snapshot(ctx, remaining)
    lake_dir = os.path.join(ctx.audited, ".lake")
    if len(ctx.modules) > BUILD_LAKE_MAX_INODES:
        raise Fault("BUILD_DISK_LIMIT", lake_dir, "模块数 %d 超过 .lake inode 上限 %d" %
                    (len(ctx.modules), BUILD_LAKE_MAX_INODES))
    mkdir(lake_dir, 0o755)  # 只给 bwrap 一个空挂载点；沙箱退出前不写任何产物。
    step6 = os.path.join(ctx.workdir, "step6")
    mkdir(step6, 0o700)
    helper = os.path.join(step6, "helper.py")
    launcher = os.path.join(step6, "exec.py")
    mods_file, dirs_file = (os.path.join(step6, name) for name in ("mods.txt", "dirs.txt"))
    layout = artifact_layout(ctx)
    suffixes = tuple((prefix, tuple(sorted(suffixes))) for prefix, suffixes in ARTIFACT_SUFFIXES)
    config = ("ARTIFACT_SUFFIXES = tuple((p, frozenset(s)) for p, s in %r)\n"
              "CONFIG_DIR = %r\nCONFIG = %r\nFILE_BYTES = %d\nSTEP6_BUILD_RED = %d\nSYSCALLS = %r\n") % (
        suffixes, CONFIG_DIR.pattern, CONFIG_FILE.pattern,
        BUILD_FILE_BYTES, STEP6_BUILD_RED, seccomp_policy()[1])
    mounts = [("mnt-tmp", "home", TMPFS_BYTES, TMPFS_MAX_INODES),
              ("mnt-lake", "packages", BUILD_LAKE_MAX_BYTES, BUILD_LAKE_MAX_INODES)]
    for name, *_ in mounts:
        mkdir(os.path.join(step6, name), 0o700)
    premount = os.path.join(step6, "premount.py")
    write_files(step6, [("helper.py", (config + STEP6_HELPER).encode()), ("exec.py", STEP6_EXEC.encode()),
                        ("mods.txt", ((stem + "\n").encode("ascii") for stem in layout[0])),
                        ("dirs.txt", ((rel + "\n").encode("ascii") for rel in sorted(layout[1]))),
                        ("premount.py", ("MOUNTS = %r\n" % mounts + PREMOUNT_HELPER).encode())])
    os.chmod(helper, 0o444)
    os.chmod(launcher, 0o444)
    os.chmod(mods_file, 0o444)
    os.chmod(dirs_file, 0o444)
    packages = os.path.join(lake_dir, "packages")
    binds = [("--ro-bind", ctx.audited, ctx.audited),
             ("--bind", os.path.join(step6, "mnt-lake"), lake_dir),
             *package_binds(ctx, packages),
             ("--ro-bind", mods_file, "/fm_step6_mods.txt"),
             ("--ro-bind", dirs_file, "/fm_step6_dirs.txt"),
             ("--ro-bind", helper, "/fm_step6.py"), ("--ro-bind", launcher, "/fm_step6_exec.py")]
    limits = [*sandbox_limits(), kernel_limit(b"nofile", resource.RLIMIT_NOFILE, SANDBOX_MAX_NOFILE)]
    exporter = BuildExport(lake_dir)
    bin_dir = os.path.join(ctx.prefix, "bin")
    try:
        p = sandbox(ctx, ["/usr/bin/python3", "-I", "/fm_step6.py", lake_dir,
                          str(TMPFS_BYTES), str(TMPFS_MAX_INODES),
                          str(BUILD_LAKE_MAX_BYTES), str(BUILD_LAKE_MAX_INODES), bin_dir, ctx.toolchain_version,
                          *limits, "--", os.path.join(bin_dir, "lake"), "build", "--wfail"], binds, {}, ctx.audited,
                    remaining(), "BUILD", "build", limits=limits, exporter=exporter, premount=premount)
    finally:
        check_package_snapshot(ctx, remaining)
        remaining()
    if p.returncode == 120:
        raise Fault("BUILD_DISK_LIMIT", lake_dir, "/tmp 或 .lake 达到容量或 inode 上限")
    if p.returncode == STEP6_BUILD_RED:
        return [("BUILD_WFAIL", b"formal_math/lakefile.toml", "lake build --wfail 失败")], ""
    if p.returncode:
        raise Fault("SANDBOX", "/fm_step6.py", "第 6 步辅助器退出 %d，未确认构建结果" % p.returncode)
    entries = exporter.finish()
    remaining()
    reds = artifact_reds(ctx, entries, layout)
    if not reds:
        if any(stat.S_ISREG(mode) and flag != 1 for mode, flag, _ in entries.values()):
            raise Fault("BUILD_EXPORT", lake_dir, "缺少通过验形的文件内容")
        for rel, (mode, _, data) in sorted(entries.items()):
            remaining()
            if not rel:
                continue
            if stat.S_ISDIR(mode):
                mkdir(os.path.join(lake_dir, rel), 0o755)
            else:
                write_files(lake_dir, [(rel, (data,))], remaining=remaining)
    remaining()
    return reds, "" if reds else "%d 个模块都有产物，.lake 全部目录项合乎形状表" % len(ctx.content)


# ---- 第 7 步：环境层与声明锁 ----

def env_diagnostic(row):
    _, gate, path, declaration, code, detail = row
    if gate not in ("3", "6a", "15"):
        raise Fault("AUDITOR_OUTPUT", "env", "发现行的门号无法解读")
    obj = header_fragment(header_fragment(path) + ":" + header_fragment(declaration))
    return header_fragment(code), obj, header_fragment(detail)


class EnvBudget:
    def __init__(self):
        self.reds = self.red_bytes = 0

    def red(self, findings, diagnostic):
        self.reds += 1
        if self.reds > ENV_MAX_REDS:
            raise Fault("ENV_LIMIT", "env", "环境诊断超过 %d 条" % ENV_MAX_REDS)
        self.red_bytes += sum(len(part.encode("utf-8")) for part in diagnostic)
        if self.red_bytes > ENV_MAX_RED_BYTES:
            raise Fault("ENV_LIMIT", "env", "环境诊断共超过 %d 字节" % ENV_MAX_RED_BYTES)
        findings.append(diagnostic)


def compare_lock(expect, actual, budget):
    reds = []
    for name in sorted(actual.keys() | expect.keys()):
        if name not in actual:
            code, prefix, detail = "LOCK_REMOVED", "formal_math/statement-lock.json:", "锁定声明不在环境中"
        else:
            mod, digest = actual[name]
            if name in expect and digest == expect[name]:
                continue
            code = "LOCK_CHANGED" if name in expect else "LOCK_UNLISTED"
            prefix = "formal_math/" + header_fragment(mod.replace(".", "/")) + ".lean:"
            detail = f"现算 {digest}"
        obj = header_fragment(prefix + header_fragment(name))
        budget.red(reds, (code, obj, header_fragment(detail)))
    return reds


def step_env(ctx):
    """派生证书由第 5 步写在受信目录下（ctx.certificate），这里再核对一次它在受信目录里。"""
    remaining = step_remaining("env", "AUDITOR", 7)
    certificate = ctx.certificate
    if certificate is None or certificate != os.path.join(ctx.trusted_dir, "derived.json"):
        raise Fault("NO_CERTIFICATE", "derived.json", "没有第 5 步产出的派生凭证")
    if ctx.lock is None:
        raise Fault("INPUT", "formal_math/statement-lock.json", "被审提交没有锁文件")
    expect = strict_json(blobs(ctx, [ctx.lock])[ctx.lock], "INPUT", "formal_math/statement-lock.json")
    if not isinstance(expect, dict):
        raise Fault("INPUT", "formal_math/statement-lock.json", "锁文件须是对象")
    if len(expect) > ENV_MAX_LOCK_ROWS:
        raise Fault("ENV_LIMIT", "formal_math/statement-lock.json", "候选锁条目超过 %d 条" % ENV_MAX_LOCK_ROWS)
    if certificate is not None and not inside(os.path.realpath(certificate), ctx.trusted_dir):
        raise Fault("CERTIFICATE", certificate, "派生证书必须在受信目录下")
    check_package_snapshot(ctx, remaining)
    check_package_roots(ctx.package_caches)
    # 第 6 步已按 ARTIFACT_ROOT 验形，不会遮住依赖库或工具链。
    search = [os.path.join(ctx.audited, ".lake", "build", "lib", "lean")]
    search.extend(package_cache_search(ctx))
    ctx.auditor_args = ["--derived", certificate, *manifest_args(ctx, "env", ctx.modules)]
    binds = [("--ro-bind", ctx.audited, ctx.audited), *package_binds(ctx, PACKAGE_MOUNT_ROOT),
             ("--ro-bind", ctx.trusted_dir, ctx.trusted_dir)]
    env = {"LEAN_PATH": ":".join(search), "LEAN_SYSROOT": ctx.prefix}
    budget = EnvBudget()
    try:
        findings, locks = run_auditor(ctx, "env", binds, env, remaining(), env_budget=budget)
    finally:
        check_package_snapshot(ctx, remaining)
        remaining()
    return findings + compare_lock(expect, locks, budget), "%d 个模块，%d 条锁行" % (len(ctx.modules), len(locks))



STEP_FUNCS = (step_precheck, step_fetch, step_auditor, step_headers, step_shape, step_build, step_env)


# ---- 入口 ----

def parse(argv):
    opts, approved = {}, False
    args = [os.fsencode(a) for a in argv]
    while args:
        a = args.pop(0)
        if a == FLAG and not approved:
            approved = True
        elif a in OPTIONS and a not in opts and args and args[0] and not args[0].startswith(b"-"):
            opts[a] = args.pop(0)
        else:
            raise Fault("USAGE", a, "用法：run.py " + USAGE)
    missing = [o for o in OPTIONS[2:] if o not in opts]
    until = opts.get(b"--until", b"7")
    if missing or not re.fullmatch(rb"[1-7]", until):
        raise Fault("USAGE", (missing or [b"--until"])[0], "用法：run.py " + USAGE)
    return opts, approved, int(until)


def check_workdir_overlap(path, protected, mounts):
    path = os.path.normpath(path)
    ancestor = path
    while not os.path.lexists(ancestor):
        ancestor = os.path.dirname(ancestor)
    real_ancestor = os.path.realpath(ancestor)
    # 把尚未创建的目录投影到实际祖先下；共享祖先（如 /tmp）不等于共享工作目录。
    real = os.path.normpath(os.path.join(real_ancestor, os.path.relpath(path, ancestor)))
    _, parent_origin = mount_origin(real_ancestor, mounts)
    for root in protected:
        if paths_overlap(path, root, mounts) or (real != path and paths_overlap(real, root, mounts)):
            raise Fault("WORKDIR", path, "工作目录与受保护路径重叠：" + root)
        if inside(real_ancestor, root) or (parent_origin is not None and
                any(parent_origin[0] == dev and inside(parent_origin[1], source)
                    for dev, source in subtree_origins(root, mounts))):
            raise Fault("WORKDIR", ancestor, "工作目录祖先位于受保护路径内：" + root)


def prepare_workdir(path):
    uid, ancestors = os.geteuid(), []
    parent = os.path.dirname(path)
    while True:
        ancestors.append(parent)
        above = os.path.dirname(parent)
        if above == parent:
            break
        parent = above
    # 从根向下核对：确认父目录保护了目录项后，再信任该目录项。
    for parent in reversed(ancestors):
        try:
            st = os.lstat(parent)
        except OSError as e:
            raise Fault("WORKDIR", parent, "无法核对工作目录祖先：%s" % e.strerror) from None
        sticky_root = st.st_uid == 0 and (st.st_mode & stat.S_ISVTX) != 0
        if not stat.S_ISDIR(st.st_mode) or st.st_uid not in (0, uid) or (st.st_mode & 0o022 and not sticky_root):
            raise Fault("WORKDIR", parent, "工作目录祖先须为 root 或当前用户拥有的真实目录，且不得供其他用户写入"
                        "（root 所有且带粘滞位的目录除外）")
    try:
        try:
            os.mkdir(path, 0o700)
            created = True
        except FileExistsError:
            created = False
        fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        try:
            st = os.fstat(fd)
            if st.st_uid != uid:
                raise Fault("WORKDIR", path, "工作目录必须由当前有效用户拥有")
            if created:
                os.fchmod(fd, 0o700)
            elif st.st_mode & 0o077:
                raise Fault("WORKDIR", path, "已有工作目录不得给组或其他用户访问权限")
            if os.listdir(fd):
                raise Fault("WORKDIR", path, "工作目录必须为空")
        finally:
            os.close(fd)
    except OSError as e:
        raise Fault("WORKDIR", path, "无法创建或打开私有工作目录：%s" % e.strerror) from None


def prepare(argv):
    opts, approved, until = parse(argv)
    require_git()
    ctx = Run()
    ctx.repo, ctx.approved, ctx.until, ctx.branch = os.path.realpath(opts[b"--repo"]), approved, until, opts[b"--branch"]
    _, is_bare = git(ctx, b"rev-parse", b"--is-bare-repository")
    if is_bare not in (b"true\n", b"false\n"):
        raise Fault("REPO", ctx.repo, "无法确定仓库是否为裸仓库")
    ctx.repo_paths = [os.fsdecode(ctx.repo)]
    if is_bare == b"false\n":
        try:
            _, top = git(ctx, b"rev-parse", b"--show-toplevel", ok=(0,))
        except Fault as e:
            if e.args[:2] != ("GIT", b"rev-parse"):
                raise
            raise Fault("REPO", ctx.repo, "非裸仓库无法确定工作树顶层；请传入工作树根目录") from None
        top_real = os.path.realpath(os.path.join(os.fsdecode(ctx.repo), os.fsdecode(top.removesuffix(b"\n"))))
        if top_real != os.fsdecode(ctx.repo):
            raise Fault("REPO", ctx.repo, "非裸仓库请传入工作树根目录")
        ctx.repo_paths.append(top_real)
    ctx.base, ctx.head = commit(ctx, opts[b"--base"]), commit(ctx, opts[b"--head"])
    ctx.bootstrap = b"--bootstrap-trusted-from" in opts
    ctx.trusted = commit(ctx, opts[b"--bootstrap-trusted-from"]) if ctx.bootstrap else ctx.base
    workdir = os.path.join(os.getcwd(), os.fsdecode(opts[b"--workdir"])).rstrip("/") or "/"
    # 保留原路径供 lstat 逐级检查；只对用于后续步骤的路径做词法规范化。
    ctx.workdir = "/" + os.path.abspath(workdir).lstrip("/")
    packages = os.path.abspath(os.fsdecode(opts[b"--packages"]))
    ctx.packages = os.path.join(os.path.realpath(os.path.dirname(packages)), os.path.basename(packages)).rstrip("/") or "/"
    if bad_search_path(ctx.workdir):
        raise Fault("WORKDIR", ctx.workdir, "工作目录路径不得含冒号（Lean 搜索路径以冒号分隔）、换行或 NUL")
    reserved = (*SYSTEM_MOUNT_ROOTS, *SANDBOX_RESERVED_PATHS)
    system_paths = {*reserved, *(os.path.realpath(path) for path in reserved)}
    if bad_search_path(ctx.packages):
        raise Fault("PACKAGES", ctx.packages, "依赖目录路径不得含冒号（Lean 搜索路径以冒号分隔）、换行或 NUL")
    if ctx.packages == "/":
        raise Fault("PACKAGES", ctx.packages, "根目录不能用作依赖目录")
    for flag in (b"--absolute-git-dir", b"--git-common-dir"):
        _, out = git(ctx, b"rev-parse", flag)
        ctx.repo_paths.append(os.path.realpath(os.path.join(os.fsdecode(ctx.repo), os.fsdecode(out.removesuffix(b"\n")))))
    workdir_protected = (*sorted(system_paths), *ctx.repo_paths, ctx.packages, os.path.realpath(ctx.packages))
    check_workdir_overlap(ctx.workdir, workdir_protected, host_mounts("WORKDIR", ctx.workdir))
    check_mount_snapshot(ctx)
    if not os.path.isdir(ctx.packages) or os.path.islink(ctx.packages):
        raise Fault("PACKAGES", ctx.packages, "依赖目录不存在")
    prepare_workdir(workdir)
    return ctx


def finish(status, *fields):
    """结果行：整次运行至多写一次，用一次 os.write 写整行（不超过 PIPE_BUF，管道上要么整行写出要么一字未写）。
    返回是否整行写出。"""
    if STATE["result"]:
        return False
    STATE["result"] = True
    try:
        parts = [safe(f) for f in fields[:-1]] + [safe(fields[-1], spaces=True)]
        data = ("FM RESULT %s %s\n" % (status, " ".join(parts))).encode("utf-8")
        return len(data) <= 4096 and os.write(1, data) == len(data)
    except Exception:  # noqa: BLE001
        return False


def on_signal(signum, frame):
    """SIGINT、SIGTERM：杀掉正在运行的子进程组，尽力写一行 FAULT 与结果行，立即以 2 退出。"""
    if STATE["spawning"]:
        STATE["pending_signal"] = signum
        return
    if STATE["child"] is not None:
        kill_group(STATE["child"])
    emit(2, "FAULT", STATE["step"], "SIGNAL", "-", "运行脚本收到信号 %d，中止" % signum)
    finish("FAULT", STATE["step"], "SIGNAL")
    os._exit(2)


def main(argv, steps=STEP_FUNCS, start=1):
    """start 只给自测的旁路用例用（从第 2 步直接起跑）；命令行入口恒从第 1 步开始。
    标准输出至多一行结果行；有绿结果行则退出码为 0；退出码为 0 则恰有一行绿结果行且它是标准输出最后一行。"""
    STATE.update(step="prepare", output=None, result=False, child=None, spawning=False, pending_signal=None)
    for sig in (signal.SIGINT, signal.SIGTERM):
        signal.signal(sig, on_signal)

    def out(kind, *fields):
        err = emit(1, kind, *fields)
        if err is not None and STATE["output"] is None:
            STATE["output"] = (1, err)

    def fault(f):
        code, obj, msg = (tuple(f.args) + ("-", "-", "-"))[:3]
        emit(2, "FAULT", STATE["step"], code, obj, msg)
        finish("FAULT", STATE["step"], code)
        return 2

    def lost():
        emit(2, "FAULT", "output", "OUTPUT", "stdout", "结果行写不出")
        return 2

    def output_fault():
        STATE["step"] = "output"
        fd, err = STATE["output"]
        return fault(Fault("OUTPUT", "stdout" if fd == 1 else "stderr",
                           "前面有输出行写不出：%s" % type(err).__name__))

    ctx = None
    try:
        ctx = prepare(argv)
        mode = "bootstrap" if ctx.bootstrap else "baseline"
        out("MODE", mode, b"trusted=" + ctx.trusted, b"base=" + ctx.base, b"head=" + ctx.head,
            "自举模式：受信代码取自调用方指定的提交，不保证来自主干" if ctx.bootstrap else "受信代码取自基线")
        missing = [p for p in TRUSTED_CODE if object_at(ctx, ctx.trusted, p) is None]
        if missing:
            raise Fault("NO_TRUSTED_CODE", missing[0], "受信提交缺门禁代码；自举须显式给 --bootstrap-trusted-from")
        me = git(ctx, b"hash-object", b"--no-filters", b"--stdin", data=read(os.path.abspath(__file__)))[1].strip()
        if me != object_at(ctx, ctx.trusted, TRUSTED_CODE[0]):
            raise Fault("RUNNER_MISMATCH", me, "正在运行的 run.py 不是受信提交里的那一份")
        out("RUNNER", b"blob=" + me, b"from=" + ctx.trusted + b":" + TRUSTED_CODE[0])
        for n, (name, step) in enumerate(zip(STEPS, steps), 1):
            if n < start:
                continue
            if n > ctx.until:
                finish("PARTIAL", "只跑到第 %d 步，没有做完整判定" % ctx.until)
                return 2
            STATE["step"], began = name, time.monotonic()
            try:
                reds, note = step(ctx)
            except Exception:
                out("STEP", n, name, "FAULT", "%.1fs" % (time.monotonic() - began))
                raise
            for code, obj, msg in sorted(set(reds), key=lambda r: (safe(r[0]), safe(r[1]), safe(r[2]))):
                out("RED", name, code, obj, msg)
            out("STEP", n, name, "RED" if reds else "GREEN", "%.1fs" % (time.monotonic() - began), note)
            if reds:
                if STATE["output"] is not None:
                    return output_fault()
                return 1 if finish("RED", "第 %d 步 %s 判红，后面的步骤没有跑" % (n, name)) else lost()
        if STATE["output"] is not None:
            return output_fault()
        return 0 if finish("GREEN", "七步全绿") else lost()
    except Fault as f:
        return fault(f)
    except Exception as e:  # noqa: BLE001  意外一律归入无法判定
        return fault(Fault("INTERNAL", "-", "%s: %s" % (type(e).__name__, e)))
    finally:
        if ctx is not None:
            for fd in reversed(ctx.package_fds):
                os.close(fd)


if __name__ == "__main__":
    try:
        code = main(sys.argv[1:])
    except BaseException:  # noqa: BLE001  连 main 的兜底都失败时仍以无法判定结束
        code = 2
    raise SystemExit(code)
