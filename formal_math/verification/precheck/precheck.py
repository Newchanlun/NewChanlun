#!/usr/bin/env python3
"""#2312 第一片：formal_math 合入前的纯静态预检，只读 git 对象。规则与信任前提见同目录 README.md。
用法：precheck.py [--trusted-change-approved] <仓库> <基线提交> <被审提交> <分支名>；退出码 0 绿、1 红、2 无法判定。"""
import errno
import os
import re
import selectors
import signal
import stat
import subprocess
import sys
import time
from collections import deque
from itertools import islice

FLAG = b"--trusted-change-approved"
FM_ROOT, FM = b"formal_math", b"formal_math/"
GATE_DIR = FM + b"verification"
# 最后一项只为清理现存文件而列：infra 获放行可删它，形状规则仍不许任何被审提交含它。
TRUSTED_FILES = (FM + b"lakefile.toml", FM + b"lake-manifest.json", FM + b"lean-toolchain",
                 FM + b"ChanTest/Probe.lean", b"scripts/fm_env.sh", b".github/workflows/formal-math.yml",
                 FM + b".gitignore")
TRUSTED = TRUSTED_FILES + (GATE_DIR,)
TRUSTED_SURFACE = TRUSTED_FILES + (GATE_DIR + b"/",)
OUTSIDE = tuple(p for p in TRUSTED_FILES if not p.startswith(FM))
ANCESTORS = {p[:i] for p in OUTSIDE for i in range(len(p)) if p[i:i + 1] == b"/"}
MANAGED_CASE = {p.lower(): p for p in (FM_ROOT, *OUTSIDE, *ANCESTORS)}
ROLES = {
    b"decl": tuple(FM + p for p in (
        b"Chan/Defs/", b"Chan/Hypotheses/", b"Chan/Audit/Literal/", b"Chan/Proxy/", b"ChanChallenge/", b"ChanDyn/",
        b"sources/", b"blueprint/", b"statement-lock.json", b"formalization.yaml", b"garbage-signoffs.yaml",
        b"HISTORY.md")),
    b"proof": tuple(FM + p for p in (
        b"Chan/Thm/", b"Chan/Proofs/", b"Chan/Exec/", b"Chan/Final/", b"Chan/Final.lean", b"Chan.lean",
        b"ChanTest/", b"ChanDyn/", b"ChanExplore/", b"ChanExplore.lean")),
    b"audit": tuple(FM + p for p in (
        b"Chan/Audit/Math/", b"Chan/Audit/Separation/", b"Chan/Audit/Cases/", b"ChanTest/")),
    b"infra": TRUSTED_SURFACE + (FM + b"README.md",),
}
TREE, BLOB = b"tree", b"blob"
FILE_MODE, TREE_MODE = b"100644", b"40000"  # 树对象里实际记录的模式串，目录不带前导 0
CONTENT_ROOTS = (b"Chan", b"ChanTest", b"ChanChallenge", b"ChanDyn", b"ChanExplore")
TOP = dict.fromkeys(CONTENT_ROOTS + (b"verification", b"sources", b"blueprint"), TREE)
TOP.update(dict.fromkeys((b"Chan.lean", b"ChanExplore.lean", b"lakefile.toml", b"lake-manifest.json",
                          b"lean-toolchain", b"README.md", b"HISTORY.md", b"formalization.yaml",
                          b"statement-lock.json", b"garbage-signoffs.yaml"), BLOB))
LAKE_NAMES = {b"lakefile.toml", b"lakefile.lean", b"lake-manifest.json", b"lean-toolchain", b".lake"}
LAKE_ALLOWED = set(TRUSTED_FILES[:3]) | {GATE_DIR + b"/auditor/" + n for n in (
    b"lakefile.toml", b"lake-manifest.json", b"lean-toolchain")}
WORD = rb"[A-Za-z0-9]+(?:[._-][A-Za-z0-9]+)*"
BRANCH = re.compile(rb"(decl|proof|audit|infra)/" + WORD + rb"(?:/" + WORD + rb")*")
SEGMENT = re.compile(rb"[A-Za-z0-9_]+(?:[.-][A-Za-z0-9_]+)*")
MODULE = re.compile(rb"[A-Za-z][A-Za-z0-9_]*")
OID = re.compile(rb"[0-9a-f]{40}|[0-9a-f]{64}")
FULL_OID = re.compile(rb"[0-9a-fA-F]{40}|[0-9a-fA-F]{64}")
HEADER_KEY = re.compile(rb"[\x21-\x7e]+")
IDENT_TS = re.compile(rb"([+-])?([0-9]+)")
IDENT_TZ = re.compile(rb"[+-][0-9]{4}")
MAX_IDENT_TS = (1 << 63) - 1
ENTRY = re.compile(rb"([0-7]{1,6}) ([^\0/]+)\0")
HFS_IGNORABLE = frozenset({
    0x200C, 0x200D, 0x200E, 0x200F,
    0x202A, 0x202B, 0x202C, 0x202D, 0x202E,
    0x206A, 0x206B, 0x206C, 0x206D, 0x206E, 0x206F, 0xFEFF,
})
HFS_IGNORABLE_BYTES = frozenset(chr(c).encode("utf-8") for c in HFS_IGNORABLE)
GIT_ENV = {"PATH": os.environ.get("PATH", os.defpath), "LC_ALL": "C", "GIT_NO_REPLACE_OBJECTS": "1",
           "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull, "GIT_GRAFT_FILE": os.devnull,
           "GIT_TERMINAL_PROMPT": "0", "GIT_OPTIONAL_LOCKS": "0", "GIT_NO_LAZY_FETCH": "1",
           "GIT_ALLOW_PROTOCOL": ""}
GIT_VERSION = re.compile(rb"git version ([0-9]+)\.([0-9]+)\.([0-9]+)(?:[ .-][^\r\n]*)?")
PRLIMIT = b"/usr/bin/prlimit"
GIT_MAX_AS_BYTES = 4 * 1024 * 1024 * 1024
MAX_COMMIT_BYTES = 1 * 1024 * 1024
MAX_ANCESTOR_COMMITS = 100_000
MAX_ANCESTOR_BYTES = 64 * 1024 * 1024
MAX_SEGMENT_BYTES = 255
MAX_REL_PATH_BYTES = 1024
MAX_TREE_BYTES = 16 * 1024 * 1024
MAX_TOTAL_TREE_BYTES = 64 * 1024 * 1024
MAX_TREE_ENTRIES = 200_000
MAX_TOTAL_PATH_BYTES = 64 * 1024 * 1024
OBJECT_BATCH_COUNT = 512
OBJECT_METADATA = b"--batch-check=%(objectname) %(objecttype) %(objectsize)"
MAX_GIT_STDOUT_BYTES = 256 * 1024
MAX_GIT_STDERR_CAPTURE_BYTES = 64 * 1024
MAX_CAT_HEADER_BYTES = 4096


class Fault(Exception):
    """运行故障或无法判定：args = (故障码, 对象, 说明)。"""


def git_argv(gitdir, *args, ok=(0,)):
    if sys.platform != "linux":
        raise Fault("GIT", b"prlimit", "预检仅支持在具备 /usr/bin/prlimit 内存硬限额的 Linux 环境运行")
    import resource
    argv = [b"git", b"-c", b"protocol.allow=never", b"-c", b"advice.graftFileDeprecated=false",
            b"-c", b"core.packedGitLimit=256m", b"-c", b"pack.windowMemory=128m",
            b"-c", b"core.deltaBaseCacheLimit=64m"]
    if gitdir is not None:
        argv.extend((b"--git-dir", gitdir))
    argv.extend(args)
    cur_soft, cur_hard = resource.getrlimit(resource.RLIMIT_AS)
    eff_hard = GIT_MAX_AS_BYTES if cur_hard == resource.RLIM_INFINITY else min(GIT_MAX_AS_BYTES, cur_hard)
    eff_soft = eff_hard if cur_soft == resource.RLIM_INFINITY else min(eff_hard, cur_soft)
    if 1 in ok:
        # prlimit 启动失败也退出 1；仅把已经执行的 Git 的退出 1 转为 42。
        argv = [b"/bin/sh", b"-c", b'"$@"; case $? in 1) exit 42;; 42) exit 125;; *) exit $?;; esac',
                b"git-status", *argv]
    argv = [PRLIMIT, b"--as=%d:%d" % (eff_soft, eff_hard), b"--", *argv]
    return argv, True


def open_std_fd(fd):
    """在创建任何子进程管道之前探测标准描述符是否原本打开；关闭时返回 None，避免后续复用 fd 0/1/2。"""
    try:
        os.fstat(fd)
        return fd
    except OSError:
        return None


OUT_FD = open_std_fd(1)
ERR_FD = open_std_fd(2)


STDERR_FORWARD_TIMEOUT_SEC = 0.05
STDERR_FORWARD_TOTAL_BUDGET_SEC = 0.25
STDOUT_WRITE_TIMEOUT_SEC = 1.0
RED_EMIT_TOTAL_BUDGET_SEC = 5.0
KILL_WAIT_TIMEOUT_SEC = 1.0
MAX_RECORD_BYTES = 4096
GIT_TIMEOUT_SEC = 30
ACTIVE_PROCS = set()
STDERR_NEEDS_LF = False
STDERR_FORWARD_WAIT_SPENT = 0.0
STDERR_FORWARD_MUTED = False
_IN_CANCEL_CLEANUP = False
CANCEL_SIGNALS = tuple(s for s in (signal.SIGTERM, signal.SIGINT, getattr(signal, "SIGHUP", None)) if s is not None)


class CancelledBySignal(BaseException):
    """收到外部取消信号时由信号处理器抛出，沿正常控制流统一清理子进程组后按原信号终止。"""

    def __init__(self, signum):
        self.signum = signum


_WRITE_ALARM_REPEAT_SEC = 0.02
_LIBC_WRITE = False
_LIBC_CLOSE_RANGE = False
_LIBC_PRCTL = False
_PR_SET_PDEATHSIG = 1
_KILLPG_VERIFIED = False


def _get_libc_write():
    """惰性解析带线程局部 errno 的 libc write(2)，避开 os.write 的 PEP 475 自动重试以原子区分成功写出与 EINTR 中断。"""
    global _LIBC_WRITE
    if _LIBC_WRITE is False:
        try:
            import ctypes
            fn = ctypes.CDLL(None, use_errno=True).write
            fn.argtypes = (ctypes.c_int, ctypes.c_char_p, ctypes.c_size_t)
            fn.restype = ctypes.c_ssize_t
            _LIBC_WRITE = fn
        except (AttributeError, ImportError, OSError):
            _LIBC_WRITE = None
    return _LIBC_WRITE


def _get_libc_close_range():
    """惰性解析带线程局部 errno 的 libc close_range(2)，供 /proc/self/fd 与 /dev/fd 不可用时在内核直接关闭全部高号描述符。"""
    global _LIBC_CLOSE_RANGE
    if _LIBC_CLOSE_RANGE is False:
        try:
            import ctypes
            fn = ctypes.CDLL(None, use_errno=True).close_range
            fn.argtypes = (ctypes.c_uint, ctypes.c_uint, ctypes.c_int)
            fn.restype = ctypes.c_int
            _LIBC_CLOSE_RANGE = fn
        except (AttributeError, ImportError, OSError):
            _LIBC_CLOSE_RANGE = None
    return _LIBC_CLOSE_RANGE


def _get_libc_prctl():
    """惰性解析带线程局部 errno 的 libc prctl(2)，供子进程在 execve 前绑定 PR_SET_PDEATHSIG(SIGKILL)。"""
    global _LIBC_PRCTL
    if _LIBC_PRCTL is False:
        try:
            import ctypes
            fn = ctypes.CDLL(None, use_errno=True).prctl
            fn.argtypes = (ctypes.c_int, ctypes.c_ulong, ctypes.c_ulong, ctypes.c_ulong, ctypes.c_ulong)
            fn.restype = ctypes.c_int
            _LIBC_PRCTL = fn
        except (AttributeError, ImportError, OSError):
            _LIBC_PRCTL = None
    return _LIBC_PRCTL


def _set_pdeathsig_sigkill(parent_pid):
    """在子进程 execve 前绑定内核 PR_SET_PDEATHSIG(SIGKILL) 并复核父进程未先退出，防止清理受阻或父进程退出时遗留子进程。"""
    fn = _get_libc_prctl()
    if fn is None:
        raise OSError(errno.ENOSYS, "运行环境缺少内核 prctl(PR_SET_PDEATHSIG)，拒绝启动子进程")
    import ctypes
    ctypes.set_errno(0)
    if fn(_PR_SET_PDEATHSIG, signal.SIGKILL, 0, 0, 0) != 0:
        err = ctypes.get_errno() or errno.ENOSYS
        raise OSError(err, "内核 prctl(PR_SET_PDEATHSIG) 绑定失败：%s" % os.strerror(err))
    if os.getppid() != parent_pid:
        os._exit(255)


def _raise_cancel(signum, _frame):
    global _IN_CANCEL_CLEANUP
    if not _IN_CANCEL_CLEANUP:
        _IN_CANCEL_CLEANUP = True
        raise CancelledBySignal(signum)


def _noop_write_alarm(_signum, _frame):
    """空操作 SIGALRM 处理器：仅借 SA_RESTART=0 让阻塞中的内核 write(2) 返回 EINTR，绝不抛异常覆盖已成功写入的字节数。"""
    return None


def _raw_write_once(fd, chunk):
    """直接执行单次内核 write(2)（不经 PEP 475 重试）：成功返回已写字节数，中断或错误抛出对应 OSError（含 EINTR）。"""
    import ctypes
    fn = _get_libc_write()
    if fn is None:
        raise OSError(errno.ENOSYS, os.strerror(errno.ENOSYS))
    ctypes.set_errno(0)
    n = fn(fd, chunk, len(chunk))
    if n < 0:
        err = ctypes.get_errno()
        raise OSError(err, os.strerror(err))
    return n


def _write_bounded(fd, data, *, idle_timeout=None, deadline=None, private_nonblock=False, single_write=False):
    """在不修改共享 fd O_NONBLOCK 标志且不误信 poll(POLLOUT) 的前提下，以无异常周期性 SIGALRM + 单次内核 write(2) 中断阻塞写、对非阻塞 EAGAIN 退避重试，返回 (已写字节数, None或OSError)；仅预检独占的私有非阻塞管道可走免定时快路径。"""
    if not data:
        return 0, None
    if fd is None:
        return 0, OSError(errno.EBADF, os.strerror(errno.EBADF))
    if idle_timeout is None and deadline is None:
        idle_timeout = STDOUT_WRITE_TIMEOUT_SEC

    started = time.monotonic()
    idle_limit = (started + idle_timeout) if idle_timeout is not None else None
    total = 0
    retry_sleep = 0.002
    if private_nonblock:
        # 仅预检独占且已成功设置 O_NONBLOCK 的内部管道（如常驻 cat-file 私有输入管道）走免信号快路径，绝不对调用方共享描述符假设 O_NONBLOCK 标志不会被并发清除。
        while total < len(data):
            now = time.monotonic()
            lims = [x for x in (idle_limit, deadline) if x is not None]
            rem = min(lims) - now
            if rem <= 0:
                return total, OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))
            try:
                written = os.write(fd, data[total:total + 4096])
            except OSError as e:
                if e.errno in (errno.EAGAIN, errno.EWOULDBLOCK):
                    left = min(lims) - time.monotonic()
                    if left <= 0:
                        return total, OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))
                    time.sleep(min(retry_sleep, left))
                    retry_sleep = min(retry_sleep * 2, 0.02)
                    continue
                return total, e
            if written <= 0:
                return total, OSError(errno.EIO, os.strerror(errno.EIO))
            total += written
            retry_sleep = 0.002
            if idle_timeout is not None:
                idle_limit = time.monotonic() + idle_timeout
        return total, None

    early_lims = [x for x in (idle_limit, deadline) if x is not None]
    if min(early_lims) - started <= 0:
        return 0, OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))

    can_itimer = False
    can_pkill = False
    sigalrm_free = False
    alrm = getattr(signal, "SIGALRM", None)
    itimer = getattr(signal, "ITIMER_REAL", None)
    if alrm is not None:
        can_itimer = itimer is not None and hasattr(signal, "setitimer")
        can_pkill = hasattr(signal, "pthread_kill")
        if can_itimer or can_pkill:
            # 仅在调用方未占用 SIGALRM/ITIMER_REAL（无自定义处理器、无活动定时器、未被屏蔽且无待处理信号）
            # 且具备单次内核 write(2) 与 siginterrupt 能力时才借用 SIGALRM；
            # 定时器占用核验独立于能否启表，全部核验为只读且先于任何信号变更，无法确认空闲时拒绝借用。
            try:
                cur_handler = signal.getsignal(alrm)
                if not (_get_libc_write() is not None and hasattr(signal, "siginterrupt") and itimer is not None and hasattr(signal, "getitimer") and hasattr(signal, "pthread_sigmask") and hasattr(signal, "sigpending")):
                    sigalrm_free = False
                else:
                    cur_mask = signal.pthread_sigmask(signal.SIG_BLOCK, set())
                    pending = signal.sigpending()
                    cur_timer = signal.getitimer(itimer)
                    if cur_handler in (signal.SIG_DFL, signal.SIG_IGN) and alrm not in cur_mask and alrm not in pending and not (cur_timer and cur_timer[0] > 0):
                        sigalrm_free = True
            except (AttributeError, OSError, ValueError):
                sigalrm_free = False
    if not sigalrm_free:
        # 对阻塞描述符缺乏可用信号中断原语或调用方已占用 SIGALRM 时（无论管道、终端还是阻塞普通文件），一律拒绝进入无保护阻塞写且不触碰调用方信号状态。
        return 0, OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))

    prev_handler = None
    pkill_verified = False
    timer_armed = False
    result_err = None
    restore_err = None
    try:
        try:
            prev_handler = signal.signal(alrm, _noop_write_alarm)
            signal.siginterrupt(alrm, True)
        except (AttributeError, OSError, ValueError):
            result_err = OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))
        while result_err is None and total < len(data):
            now = time.monotonic()
            lims = []
            if idle_limit is not None:
                lims.append(idle_limit)
            if deadline is not None:
                lims.append(deadline)
            rem = min(lims) - now
            if rem <= 0:
                result_err = OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))
                break
            written = -1
            retry = False
            timer_started = False
            wd_pair = None
            chunk = bytes(data[total:total + 4096])
            try:
                if can_itimer:
                    # 先登记 timer_started 与 timer_armed 再启表，确保任何异常路径都尝试停表。
                    timer_started = True
                    timer_armed = True
                    try:
                        # 周期重复间隔消除一次性 SIGALRM 在进入内核 write(2) 前送达导致的阻塞挂起窗口。
                        signal.setitimer(itimer, max(0.001, rem), _WRITE_ALARM_REPEAT_SEC)
                    except OSError:
                        timer_started = False
                        timer_armed = False
                        can_itimer = False
                if not timer_started:
                    if not can_pkill or ACTIVE_PROCS:
                        result_err = OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))
                        break
                    import threading
                    main_tid = threading.get_ident()
                    if not pkill_verified:
                        # 先从独立工作线程实测一次跨线程 pthread_kill(main_tid, SIGALRM)，确认运行环境既允许建线程又允许跨线程发信号后再进入阻塞写。
                        probe_ok = [False]

                        def _probe_pkill(_tid=main_tid):
                            try:
                                signal.pthread_kill(_tid, alrm)
                                probe_ok[0] = True
                            except Exception:
                                pass

                        pt = threading.Thread(target=_probe_pkill, daemon=True)
                        try:
                            pt.start()
                        except RuntimeError:
                            can_pkill = False
                            result_err = OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))
                            break
                        pt.join()
                        time.monotonic()
                        if not probe_ok[0]:
                            can_pkill = False
                            result_err = OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))
                            break
                        pkill_verified = True
                    stop_ev = threading.Event()
                    wd_wait = max(0.001, min(lims) - time.monotonic())

                    def _watch(_tid=main_tid, _ev=stop_ev, _wait=wd_wait):
                        alrm_blocked = False
                        if hasattr(signal, "pthread_sigmask"):
                            try:
                                signal.pthread_sigmask(signal.SIG_BLOCK, {alrm, *CANCEL_SIGNALS})
                                alrm_blocked = True
                            except OSError:
                                pass
                        if not _ev.wait(_wait):
                            while not _ev.is_set():
                                delivered = False
                                try:
                                    signal.pthread_kill(_tid, alrm)
                                    delivered = True
                                except OSError:
                                    if alrm_blocked:
                                        try:
                                            os.kill(os.getpid(), alrm)
                                            delivered = True
                                        except OSError:
                                            delivered = False
                                if not delivered:
                                    if _ev.is_set() or ACTIVE_PROCS:
                                        return
                                    # 仅在 ACTIVE_PROCS 为空（无活跃 Git 子进程）时允许进入看门狗回退；若两种唤醒原语均失效且主线程仍阻塞超时，直接退 2 失败闭合，绝不挂起或遗留子进程。
                                    os._exit(2)
                                _ev.wait(_WRITE_ALARM_REPEAT_SEC)

                    wd = threading.Thread(target=_watch, daemon=True)
                    # 先登记停止事件与线程句柄再启动，确保任何时刻都能在 finally 停止并回收看门狗。
                    wd_pair = (stop_ev, wd)
                    try:
                        wd.start()
                    except RuntimeError:
                        wd_pair = None
                        result_err = OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))
                        break
                written = _raw_write_once(fd, chunk)
            except OSError as e:
                if e.errno == errno.EINTR:
                    if min(lims) - time.monotonic() <= 0:
                        result_err = OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))
                        break
                    retry = True
                elif e.errno in (errno.EAGAIN, errno.EWOULDBLOCK):
                    retry = True
                else:
                    result_err = e
                    break
            finally:
                if timer_started:
                    try:
                        signal.setitimer(itimer, 0.0, 0.0)
                        timer_armed = False
                    except OSError as e:
                        if restore_err is None:
                            restore_err = e
                if wd_pair is not None:
                    wd_pair[0].set()
                    if wd_pair[1].is_alive():
                        wd_pair[1].join()
            if written > 0:
                total += written
                if single_write and written < len(chunk):
                    result_err = OSError(errno.EIO, "短写（%d/%d 字节），拒绝分片提交" % (written, len(data)))
                    break
                retry_sleep = 0.002
                if idle_timeout is not None:
                    idle_limit = time.monotonic() + idle_timeout
            if timer_armed:
                break
            if retry:
                left = min(lims) - time.monotonic()
                if left <= 0:
                    result_err = OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))
                    break
                time.sleep(min(retry_sleep, left))
                retry_sleep = min(retry_sleep * 2, 0.02)
                continue
            if written <= 0:
                result_err = OSError(errno.EIO, os.strerror(errno.EIO))
                break
    finally:
        if prev_handler is not None:
            if timer_armed and itimer is not None and hasattr(signal, "setitimer"):
                try:
                    signal.setitimer(itimer, 0.0, 0.0)
                    timer_armed = False
                except OSError as e:
                    if restore_err is None:
                        restore_err = e
            if not timer_armed:
                # 仅在确认定时器已停用后才排净滞后信号并恢复原处理器，避免活跃周期定时器命中 SIG_DFL 误杀进程。
                time.monotonic()
                try:
                    signal.signal(alrm, prev_handler)
                except (AttributeError, OSError, ValueError) as e:
                    if restore_err is None:
                        restore_err = e if isinstance(e, OSError) else OSError(errno.EIO, str(e))
    return total, (result_err if result_err is not None else restore_err)


def write_bounded_fd(fd, data, *, idle_timeout=None, deadline=None, private_nonblock=False):
    """按无进展空闲上限或硬截止时间限时写出，成功返回 None，失败或运行期基础设施异常返回 OSError（绝不泄露未捕获 Exception 覆盖退出码 2）。"""
    try:
        return _write_bounded(fd, data, idle_timeout=idle_timeout, deadline=deadline, private_nonblock=private_nonblock)[1]
    except Exception as e:
        return OSError(errno.EIO, "%s: %s" % (type(e).__name__, e))


def forward_stderr(data, deadline=None):
    """按原始文件描述符有界转发 Git 诊断，不改共享 fd 阻塞标志；全进程累计转发耗时受总预算约束（含慢速间歇读出导致的成功写等待），耗尽后丢弃剩余诊断以免持续背压耗尽 Git 期限；记录已写出末尾是否缺换行，避免后续结构化 FAULT 粘连残行。"""
    global STDERR_NEEDS_LF, STDERR_FORWARD_WAIT_SPENT, STDERR_FORWARD_MUTED
    if not data or ERR_FD is None or STDERR_FORWARD_MUTED:
        return
    rem_budget = STDERR_FORWARD_TOTAL_BUDGET_SEC - STDERR_FORWARD_WAIT_SPENT
    if rem_budget <= 0:
        STDERR_FORWARD_MUTED = True
        return
    t0 = time.monotonic()
    cap = t0 + min(STDERR_FORWARD_TIMEOUT_SEC, rem_budget)
    limit = cap if deadline is None else min(deadline, cap)
    written, err = _write_bounded(ERR_FD, data, deadline=limit)
    elapsed = max(0.0, time.monotonic() - t0)
    if written > 0:
        STDERR_NEEDS_LF = data[written - 1:written] != b"\n"
    if err is not None and err.errno in (errno.EPIPE, errno.EBADF):
        STDERR_FORWARD_MUTED = True
    else:
        STDERR_FORWARD_WAIT_SPENT += max(elapsed, 0.005) if err is not None else elapsed
        if STDERR_FORWARD_WAIT_SPENT >= STDERR_FORWARD_TOTAL_BUDGET_SEC:
            STDERR_FORWARD_MUTED = True


def kill_process_group(proc):
    """在屏蔽取消信号的保护下，仅在进程仍在活跃登记、组长未回收且内核 waitid(WNOWAIT) 确认归属仍属本进程时强杀进程组、限时回收并注销；若 waitid 不可用或返回非 ECHILD 错误则拒绝凭数字 PGID 发信号并报 GIT 清理故障。"""
    old_mask = None
    if CANCEL_SIGNALS:
        try:
            old_mask = signal.pthread_sigmask(signal.SIG_BLOCK, CANCEL_SIGNALS)
        except (AttributeError, OSError):
            old_mask = None
    cleanup_err = None
    try:
        if proc in ACTIVE_PROCS and proc.returncode is None:
            owned = False
            if not (hasattr(os, "waitid") and hasattr(os, "P_PID") and hasattr(os, "WEXITED") and hasattr(os, "WNOWAIT")):
                cleanup_err = Fault("GIT", b"waitid", "清理阶段缺少 waitid(WNOWAIT) 能力，拒绝凭数字 PGID 发信号")
            else:
                while True:
                    try:
                        os.waitid(os.P_PID, proc.pid, os.WEXITED | os.WNOWAIT | os.WNOHANG)
                        owned = True
                        break
                    except InterruptedError:
                        continue
                    except ChildProcessError:
                        owned = False
                        break
                    except OSError as e:
                        cleanup_err = Fault("GIT", b"waitid", "清理阶段 waitid 核验归属失败（%s），拒绝凭数字 PGID 发信号" % (e.strerror or e))
                        break
            reaped = False
            pg_cleared = False
            if owned:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                    pg_cleared = True
                except OSError as e:
                    if e.errno == errno.ESRCH:
                        kill_self_err = None
                        try:
                            proc.kill()
                        except ProcessLookupError:
                            pass
                        except OSError as e2:
                            if e2.errno != errno.ESRCH:
                                kill_self_err = e2
                                cleanup_err = Fault("GIT", b"git", "清理 Git 进程失败：%s" % (e2.strerror or e2))
                        try:
                            os.killpg(proc.pid, signal.SIGKILL)
                            if kill_self_err is None:
                                pg_cleared = True
                        except OSError as e3:
                            if e3.errno == errno.ESRCH:
                                if kill_self_err is None:
                                    pg_cleared = True
                            elif cleanup_err is None:
                                cleanup_err = Fault("GIT", b"git", "清理 Git 进程组失败：%s" % (e3.strerror or e3))
                    else:
                        # 进程组尚未确认清空时不回收组长、不注销登记，保持组长 PID 钉死以便后续有界重试安全核验归属；仍尽最大努力终止组长本身以免退出前继续运行。
                        try:
                            proc.kill()
                        except OSError:
                            pass
                        cleanup_err = Fault("GIT", b"git", "清理 Git 进程组失败：%s" % (e.strerror or e))
                if pg_cleared:
                    try:
                        proc.wait(timeout=KILL_WAIT_TIMEOUT_SEC)
                        reaped = True
                    except subprocess.TimeoutExpired:
                        if cleanup_err is None:
                            cleanup_err = Fault("GIT", b"git", "回收 Git 子进程超时")
                    except OSError as e:
                        if e.errno == errno.ECHILD:
                            reaped = True
                        elif cleanup_err is None:
                            cleanup_err = Fault("GIT", b"git", "回收 Git 子进程失败：%s" % (e.strerror or e))
            if (pg_cleared and (proc.returncode is not None or reaped)) or (not owned and cleanup_err is None):
                ACTIVE_PROCS.discard(proc)
        else:
            ACTIVE_PROCS.discard(proc)
    finally:
        if old_mask is not None:
            try:
                signal.pthread_sigmask(signal.SIG_SETMASK, old_mask)
            except (AttributeError, OSError) as e:
                if cleanup_err is None:
                    cleanup_err = Fault("GIT", b"sigmask", "恢复取消信号掩码失败（%s）" % (getattr(e, "strerror", None) or e))
    if cleanup_err is not None:
        raise cleanup_err


def wait_and_cleanup_group(proc, deadline):
    """先用 WNOWAIT 确认组长已退出并保持 PID 钉死不回收，在组长未回收时清扫进程组，最后回收组长并注销登记；若遇 ECHILD、waitid/sigmask 故障或 killpg 无权清扫则立即报 GIT 故障。"""
    if not (hasattr(os, "waitid") and hasattr(os, "P_PID") and hasattr(os, "WEXITED") and hasattr(os, "WNOWAIT")):
        raise Fault("GIT", b"waitid", "运行环境缺少 waitid(WNOWAIT) 能力，无法安全清理 Git 进程组")
    wait_sleep = 0.002
    while True:
        try:
            info = os.waitid(os.P_PID, proc.pid, os.WEXITED | os.WNOWAIT | os.WNOHANG)
        except InterruptedError:
            continue
        except ChildProcessError:
            ACTIVE_PROCS.discard(proc)
            raise Fault("GIT", b"git", "无法取得 Git 子进程真实退出状态（ECHILD）")
        except OSError as e:
            raise Fault("GIT", b"waitid", "waitid 核验子进程状态失败：%s" % (e.strerror or e))
        if info is not None:
            break
        rem = deadline - time.monotonic()
        if rem <= 0:
            raise subprocess.TimeoutExpired(proc.args, GIT_TIMEOUT_SEC)
        time.sleep(min(wait_sleep, rem))
        wait_sleep = min(wait_sleep * 2, 0.01)
    old_mask = None
    mask_err = None
    if CANCEL_SIGNALS:
        try:
            old_mask = signal.pthread_sigmask(signal.SIG_BLOCK, CANCEL_SIGNALS)
        except (AttributeError, OSError) as e:
            mask_err = e
    restore_err = None
    try:
        kill_err = None
        if proc.returncode is None:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            except OSError as e:
                if e.errno != errno.ESRCH:
                    kill_err = e
            if kill_err is not None:
                # 进程组清扫失败时不提前回收组长、不注销登记，保留未回收组长供上层异常路径与最终清理安全重试。
                raise Fault("GIT", b"git", "清理 Git 进程组失败：%s" % (kill_err.strerror or kill_err))
            rc = proc.wait(timeout=KILL_WAIT_TIMEOUT_SEC)
        else:
            rc = proc.returncode
        ACTIVE_PROCS.discard(proc)
        if mask_err is not None:
            raise Fault("GIT", b"sigmask", "清理 Git 进程组时无法屏蔽取消信号：%s" % (getattr(mask_err, "strerror", None) or mask_err))
    finally:
        if old_mask is not None:
            try:
                signal.pthread_sigmask(signal.SIG_SETMASK, old_mask)
            except (AttributeError, OSError) as e:
                restore_err = e
    if restore_err is not None:
        raise Fault("GIT", b"sigmask", "恢复取消信号掩码失败（%s）" % (getattr(restore_err, "strerror", None) or restore_err))
    return rc


def _communicate_unreaped(proc, data, deadline, *, capture_err=False):
    """在不提前回收子进程组长的前提下收完有界 stdout 并流式转发 stderr（仅 capture_err 时保留有界诊断用于分类），杜绝异常输出耗尽主进程内存。"""
    sel = selectors.DefaultSelector()
    out_chunks, err_chunks = [], []
    out_bytes = err_bytes = 0
    in_view = memoryview(data) if data else None
    in_pos = 0
    try:
        if proc.stdin is not None:
            if in_view:
                in_fd = proc.stdin.fileno()
                try:
                    import fcntl
                    fl = fcntl.fcntl(in_fd, fcntl.F_GETFL)
                    fcntl.fcntl(in_fd, fcntl.F_SETFL, fl | os.O_NONBLOCK)
                except (ImportError, OSError):
                    pass
                sel.register(in_fd, selectors.EVENT_WRITE, "in")
            else:
                try:
                    proc.stdin.close()
                except OSError:
                    pass
        if proc.stdout is not None:
            sel.register(proc.stdout.fileno(), selectors.EVENT_READ, "out")
        if proc.stderr is not None:
            sel.register(proc.stderr.fileno(), selectors.EVENT_READ, "err")
        while sel.get_map():
            rem = deadline - time.monotonic()
            if rem <= 0:
                raise subprocess.TimeoutExpired(proc.args, GIT_TIMEOUT_SEC)
            events = sel.select(rem)
            if not events:
                raise subprocess.TimeoutExpired(proc.args, GIT_TIMEOUT_SEC)
            for key, _ in events:
                if key.data == "in":
                    try:
                        n = os.write(key.fd, in_view[in_pos:in_pos + 65536])
                        if n <= 0:
                            in_pos = len(in_view)
                        else:
                            in_pos += n
                    except BlockingIOError:
                        continue
                    except BrokenPipeError:
                        in_pos = len(in_view)
                    if in_pos >= len(in_view):
                        sel.unregister(key.fd)
                        try:
                            proc.stdin.close()
                        except OSError:
                            pass
                elif key.data == "out":
                    chunk = os.read(key.fd, 65536)
                    if not chunk:
                        sel.unregister(key.fd)
                    else:
                        out_bytes += len(chunk)
                        if out_bytes > MAX_GIT_STDOUT_BYTES:
                            raise Fault("GIT", b"git", "git 标准输出超过上限")
                        out_chunks.append(chunk)
                else:
                    chunk = os.read(key.fd, 65536)
                    if not chunk:
                        sel.unregister(key.fd)
                    else:
                        forward_stderr(chunk, deadline=deadline)
                        if capture_err:
                            err_bytes += len(chunk)
                            if err_bytes > MAX_GIT_STDERR_CAPTURE_BYTES:
                                raise Fault("GIT", b"git", "git 标准错误超过上限")
                            err_chunks.append(chunk)
    finally:
        sel.close()
        for stream in (proc.stdin, proc.stdout, proc.stderr):
            try:
                if stream is not None:
                    stream.close()
            except OSError:
                pass
    return b"".join(out_chunks), b"".join(err_chunks)


def cleanup_active_procs():
    """在屏蔽取消信号的保护下清理并回收全部仍登记为活跃的子进程组；单项清理故障不中断其余项清理，汇总后上抛首个故障。"""
    old_mask = None
    if CANCEL_SIGNALS:
        try:
            old_mask = signal.pthread_sigmask(signal.SIG_BLOCK, CANCEL_SIGNALS)
        except (AttributeError, OSError):
            old_mask = None
    first_err = None
    try:
        for proc in list(ACTIVE_PROCS):
            try:
                kill_process_group(proc)
            except Fault as f:
                if first_err is None:
                    first_err = f
    finally:
        if old_mask is not None:
            try:
                signal.pthread_sigmask(signal.SIG_SETMASK, old_mask)
            except (AttributeError, OSError) as e:
                if first_err is None:
                    first_err = Fault("GIT", b"sigmask", "恢复取消信号掩码失败（%s）" % (getattr(e, "strerror", None) or e))
    if first_err is not None:
        raise first_err


def _require_waitid():
    """启动任何 Git 子进程前确认内核与沙箱允许 waitid(WNOWAIT)，避免运行期 EPERM/ENOSYS 导致无法安全核验归属或遗留进程组。"""
    if not (hasattr(os, "waitid") and hasattr(os, "P_PID") and hasattr(os, "WEXITED") and hasattr(os, "WNOWAIT")):
        raise Fault("GIT", b"waitid", "运行环境缺少 waitid(WNOWAIT) 能力，拒绝启动 Git 子进程")
    try:
        os.waitid(os.P_PID, os.getpid(), os.WEXITED | os.WNOWAIT | os.WNOHANG)
    except ChildProcessError:
        return
    except OSError as e:
        raise Fault("GIT", b"waitid", "运行环境拒绝 waitid(WNOWAIT)（%s），拒绝启动 Git 子进程" % (e.strerror or e))


def _require_killpg(deadline=None):
    """启动任何 Git 工作负载前，以零外部命令的受控探针子进程实测 setsid + PR_SET_PDEATHSIG + killpg(SIGKILL) + waitpid 清理能力；拒绝或未按 SIGKILL 终止即关闭控制管道促其自退并回收，绝不启动 Git 或遗留进程。"""
    global _KILLPG_VERIFIED
    if _KILLPG_VERIFIED:
        return
    if not hasattr(os, "killpg"):
        raise Fault("GIT", b"killpg", "运行环境缺少 killpg 能力，拒绝启动 Git 子进程")
    try:
        os.killpg(os.getpgrp(), 0)
    except OSError as e:
        raise Fault("GIT", b"killpg", "运行环境拒绝 killpg（%s），拒绝启动 Git 子进程" % (e.strerror or e))
    if deadline is not None and deadline - time.monotonic() <= 0:
        raise subprocess.TimeoutExpired(b"killpg-probe", GIT_TIMEOUT_SEC)
    _get_libc_prctl()
    r_r = r_w = p_r = p_w = None
    old_mask = None
    restore_err = None
    probe_pid = None
    probe_reaped = False
    probe_st = None
    kill_err = None
    try:
        try:
            r_r, r_w = os.pipe()
            r_r = _lift_pipe_fd(r_r)
            r_w = _lift_pipe_fd(r_w)
            p_r, p_w = os.pipe()
            p_r = _lift_pipe_fd(p_r)
            p_w = _lift_pipe_fd(p_w)
        except OSError as e:
            raise Fault("GIT", b"killpg", "创建 killpg 预检管道失败：%s" % (e.strerror or e))
        if CANCEL_SIGNALS:
            try:
                old_mask = signal.pthread_sigmask(signal.SIG_BLOCK, CANCEL_SIGNALS)
            except OSError as e:
                raise Fault("GIT", b"sigmask", "killpg 预检阶段拒绝屏蔽取消信号（%s），拒绝启动 Git 子进程" % (e.strerror or e))
        parent_pid = os.getpid()
        try:
            probe_pid = os.fork()
        except OSError as e:
            raise Fault("GIT", b"killpg", "创建 killpg 预检子进程失败：%s" % (e.strerror or e))
        if probe_pid == 0:
            try:
                _close_fd_quiet(r_r)
                _close_fd_quiet(p_w)
                os.setsid()
                _set_pdeathsig_sigkill(parent_pid)
                os.write(r_w, b"1")
                _close_fd_quiet(r_w)
                while True:
                    try:
                        if not os.read(p_r, 1):
                            break
                    except InterruptedError:
                        continue
                os._exit(0)
            except BaseException:
                os._exit(255)
        _close_fd_quiet(r_w); r_w = None
        _close_fd_quiet(p_r); p_r = None
        probe_end = time.monotonic() + KILL_WAIT_TIMEOUT_SEC
        if deadline is not None:
            probe_end = min(probe_end, deadline)
        ready = b""
        sel = selectors.DefaultSelector()
        try:
            sel.register(r_r, selectors.EVENT_READ)
            while not ready:
                rem = probe_end - time.monotonic()
                if rem <= 0:
                    break
                if sel.select(min(rem, 0.05)):
                    try:
                        ch = os.read(r_r, 1)
                    except InterruptedError:
                        continue
                    if not ch:
                        break
                    ready += ch
        finally:
            sel.close()
        if ready != b"1":
            kill_err = Fault("GIT", b"killpg", "killpg 预检子进程未能完成 setsid/PR_SET_PDEATHSIG 就绪，拒绝启动 Git 子进程")
        else:
            try:
                os.killpg(probe_pid, signal.SIGKILL)
            except OSError as e:
                kill_err = Fault("GIT", b"killpg", "运行环境拒绝 killpg(SIGKILL)（%s），拒绝启动 Git 子进程" % (e.strerror or e))
            else:
                wait_end = time.monotonic() + KILL_WAIT_TIMEOUT_SEC
                sleep_s = 0.002
                while True:
                    try:
                        wpid, st = os.waitpid(probe_pid, os.WNOHANG)
                    except InterruptedError:
                        continue
                    except ChildProcessError:
                        probe_reaped = True
                        break
                    if wpid == probe_pid:
                        probe_reaped = True
                        probe_st = st
                        break
                    rem = wait_end - time.monotonic()
                    if rem <= 0:
                        break
                    time.sleep(min(sleep_s, rem))
                    sleep_s = min(sleep_s * 2, 0.01)
                if not (probe_reaped and probe_st is not None and os.WIFSIGNALED(probe_st) and os.WTERMSIG(probe_st) == signal.SIGKILL):
                    kill_err = Fault("GIT", b"killpg", "killpg(SIGKILL) 未能终止预检进程组，拒绝启动 Git 子进程")
    finally:
        _close_fd_quiet(p_w)
        _close_fd_quiet(r_r)
        _close_fd_quiet(r_w)
        _close_fd_quiet(p_r)
        if probe_pid is not None and probe_pid != 0 and not probe_reaped:
            try:
                os.kill(probe_pid, signal.SIGKILL)
            except OSError:
                pass
            reap_end = time.monotonic() + KILL_WAIT_TIMEOUT_SEC
            sleep_s = 0.002
            while True:
                try:
                    wpid, _ = os.waitpid(probe_pid, os.WNOHANG)
                except InterruptedError:
                    continue
                except ChildProcessError:
                    probe_reaped = True
                    break
                if wpid == probe_pid:
                    probe_reaped = True
                    break
                rem = reap_end - time.monotonic()
                if rem <= 0:
                    break
                time.sleep(min(sleep_s, rem))
                sleep_s = min(sleep_s * 2, 0.01)
        if old_mask is not None:
            try:
                signal.pthread_sigmask(signal.SIG_SETMASK, old_mask)
            except (AttributeError, OSError) as e:
                restore_err = e
    if restore_err is not None:
        raise Fault("GIT", b"sigmask", "恢复取消信号掩码失败（%s）" % (getattr(restore_err, "strerror", None) or restore_err))
    if kill_err is not None:
        raise kill_err
    _KILLPG_VERIFIED = True


def _waitstatus_to_exitcode(st):
    """兼容 Python 3.8（无 os.waitstatus_to_exitcode）将 waitpid 原始状态解码为返回码。"""
    if hasattr(os, "waitstatus_to_exitcode"):
        return os.waitstatus_to_exitcode(st)
    if os.WIFEXITED(st):
        return os.WEXITSTATUS(st)
    if os.WIFSIGNALED(st):
        return -os.WTERMSIG(st)
    raise ValueError("invalid wait status: %r" % (st,))


class _ChildProc:
    """受控独立会话子进程句柄：保证 fork 后立即入册，启动握手受截止时间与取消信号约束。"""

    def __init__(self, pid, args):
        self.pid = pid
        self.args = args
        self.stdin = None
        self.stdout = None
        self.stderr = None
        self.returncode = None

    def kill(self):
        if self.returncode is None:
            os.kill(self.pid, signal.SIGKILL)

    def poll(self):
        if self.returncode is not None:
            return self.returncode
        while True:
            try:
                wpid, st = os.waitpid(self.pid, os.WNOHANG)
                break
            except InterruptedError:
                continue
        if wpid == self.pid:
            self.returncode = _waitstatus_to_exitcode(st)
        return self.returncode

    def wait(self, timeout=None):
        if self.returncode is not None:
            return self.returncode
        end = None if timeout is None else (time.monotonic() + timeout)
        sleep_s = 0.002
        while True:
            if self.poll() is not None:
                return self.returncode
            if end is not None:
                rem = end - time.monotonic()
                if rem <= 0:
                    raise subprocess.TimeoutExpired(self.args, timeout)
                time.sleep(min(sleep_s, rem))
            else:
                time.sleep(sleep_s)
            sleep_s = min(sleep_s * 2, 0.01)


def _close_fd_quiet(fd):
    if fd is not None:
        try:
            os.close(fd)
        except OSError:
            pass


def _lift_pipe_fd(fd):
    """把低于 3 的管道描述符抬升到 >= 3 且保持 O_CLOEXEC，避免调用方关闭 0/1/2 时子进程 dup2 撞号。"""
    if fd < 3:
        import fcntl
        nfd = fcntl.fcntl(fd, fcntl.F_DUPFD_CLOEXEC, 3)
        os.close(fd)
        return nfd
    return fd


def _close_nonstd_fds(keep_fd):
    """仅经 fork 前预热的内核 close_range(2) 直接关闭 [3, keep_fd-1] 与 [keep_fd+1, UINT_MAX] 全部非标准描述符，不信任可能不完整的 /proc/self/fd 或 /dev/fd 视图，也不按 RLIMIT_NOFILE 封顶；内核 close_range 不可用或失败时一律在 execve 前闭环报错。"""
    fn = _get_libc_close_range()
    if fn is None:
        raise OSError(errno.ENOSYS, "运行环境缺少内核 close_range(2)，无法保证完整关闭子进程非标准描述符，拒绝继续启动子进程")
    import ctypes
    if keep_fd > 3:
        ctypes.set_errno(0)
        if fn(3, keep_fd - 1, 0) != 0:
            err = ctypes.get_errno() or errno.ENOSYS
            raise OSError(err, "内核 close_range(2) 关闭子进程非标准描述符失败：%s" % os.strerror(err))
    start_hi = max(3, keep_fd + 1)
    if start_hi <= 0xFFFFFFFF:
        ctypes.set_errno(0)
        if fn(start_hi, 0xFFFFFFFF, 0) != 0:
            err = ctypes.get_errno() or errno.ENOSYS
            raise OSError(err, "内核 close_range(2) 关闭子进程非标准描述符失败：%s" % os.strerror(err))


def spawn_process(argv, *, stderr=subprocess.PIPE, deadline=None):
    """在极短屏蔽取消信号的临界区内 fork 并登记独立会话子进程，随后解除屏蔽并按截止时间等待 exec 握手，启动超时或取消时仍可强杀并回收尚未完成 exec 的子进程。"""
    _require_waitid()
    if not hasattr(os, "fork"):
        raise Fault("GIT", b"git", "运行环境缺少 fork，拒绝启动 Git 子进程")
    chld = getattr(signal, "SIGCHLD", None)
    if chld is None:
        raise Fault("GIT", b"sigchld", "运行环境缺少 SIGCHLD，无法确认默认处置，拒绝启动 Git 子进程")
    try:
        cur_chld = signal.getsignal(chld)
        if cur_chld == signal.SIG_IGN:
            signal.signal(chld, signal.SIG_DFL)
        elif cur_chld != signal.SIG_DFL:
            raise Fault("GIT", b"sigchld", "检测到非默认 SIGCHLD 处理器，无法保证子进程归属，拒绝启动 Git 子进程")
    except (OSError, ValueError) as e:
        raise Fault("GIT", b"sigchld", "无法确认或恢复 SIGCHLD 默认处置（%s），拒绝启动 Git 子进程" % (getattr(e, "strerror", None) or e))
    if CANCEL_SIGNALS and not hasattr(signal, "pthread_sigmask"):
        raise Fault("GIT", b"sigmask", "运行环境缺少 pthread_sigmask，拒绝启动 Git 子进程")
    if deadline is not None and deadline - time.monotonic() <= 0:
        raise subprocess.TimeoutExpired(argv, GIT_TIMEOUT_SEC)
    # 在 fork 前预热 libc close_range / prctl 与 ctypes，并实测 killpg(SIGKILL) 清理能力，避免子进程 fork 后加载动态库或在无清理权限环境下启动 Git。
    _get_libc_close_range()
    _get_libc_prctl()
    _require_killpg(deadline=deadline)
    argv_bytes = [os.fsencode(a) for a in argv]
    exe = argv_bytes[0]
    exec_paths = (exe,) if b"/" in exe else tuple(os.path.join(os.fsencode(d), exe) for d in os.get_exec_path(GIT_ENV))
    in_r = in_w = out_r = out_w = err_r = err_w = ep_r = ep_w = None
    proc = None
    try:
        try:
            in_r, in_w = os.pipe()
            in_r = _lift_pipe_fd(in_r)
            in_w = _lift_pipe_fd(in_w)
            out_r, out_w = os.pipe()
            out_r = _lift_pipe_fd(out_r)
            out_w = _lift_pipe_fd(out_w)
            if stderr == subprocess.PIPE:
                err_r, err_w = os.pipe()
                err_r = _lift_pipe_fd(err_r)
                err_w = _lift_pipe_fd(err_w)
            ep_r, ep_w = os.pipe()
            ep_r = _lift_pipe_fd(ep_r)
            ep_w = _lift_pipe_fd(ep_w)
            os.set_inheritable(ep_w, False)
        except OSError as e:
            raise Fault("GIT", b"git", "%s: %s" % (type(e).__name__, e.strerror or e))
        old_mask = None
        if CANCEL_SIGNALS:
            try:
                old_mask = signal.pthread_sigmask(signal.SIG_BLOCK, CANCEL_SIGNALS)
            except OSError as e:
                raise Fault("GIT", b"sigmask", "运行环境拒绝屏蔽取消信号（%s），拒绝启动 Git 子进程" % (e.strerror or e))
        restore_err = None
        parent_pid = os.getpid()
        try:
            try:
                pid = os.fork()
            except OSError as e:
                raise Fault("GIT", b"git", "%s: %s" % (type(e).__name__, e.strerror or e))
            if pid == 0:
                try:
                    try:
                        os.setsid()
                        _set_pdeathsig_sigkill(parent_pid)
                        for rsig in (signal.SIGPIPE, getattr(signal, "SIGXCPU", None), getattr(signal, "SIGXFSZ", None),
                                     getattr(signal, "SIGALRM", None), *CANCEL_SIGNALS):
                            if rsig is not None:
                                try:
                                    signal.signal(rsig, signal.SIG_DFL)
                                except (OSError, ValueError):
                                    pass
                        if old_mask is not None:
                            signal.pthread_sigmask(signal.SIG_SETMASK, old_mask)
                        os.dup2(in_r, 0)
                        os.dup2(out_w, 1)
                        if err_w is not None:
                            os.dup2(err_w, 2)
                        _close_nonstd_fds(ep_w)
                        last_err = None
                        for cand in exec_paths:
                            try:
                                os.execve(cand, argv_bytes, GIT_ENV)
                            except (FileNotFoundError, NotADirectoryError) as e:
                                last_err = e
                        if last_err is not None:
                            raise last_err
                        raise FileNotFoundError(errno.ENOENT, os.strerror(errno.ENOENT), exe)
                    except OSError as e:
                        msg = b"%d:%s" % (e.errno or 0, (e.strerror or "").encode("utf-8", "replace"))
                        try:
                            pos = 0
                            while pos < len(msg):
                                pos += os.write(ep_w, msg[pos:])
                        except OSError:
                            pass
                    except BaseException as e:
                        msg = b"0:%s" % type(e).__name__.encode("ascii", "replace")
                        try:
                            pos = 0
                            while pos < len(msg):
                                pos += os.write(ep_w, msg[pos:])
                        except OSError:
                            pass
                finally:
                    os._exit(255)
            proc = _ChildProc(pid, argv)
            ACTIVE_PROCS.add(proc)
        finally:
            if old_mask is not None:
                try:
                    signal.pthread_sigmask(signal.SIG_SETMASK, old_mask)
                except (AttributeError, OSError) as e:
                    restore_err = e
        _close_fd_quiet(in_r); in_r = None
        _close_fd_quiet(out_w); out_w = None
        _close_fd_quiet(err_w); err_w = None
        _close_fd_quiet(ep_w); ep_w = None
        if restore_err is not None:
            raise Fault("GIT", b"sigmask", "恢复取消信号掩码失败（%s）" % (getattr(restore_err, "strerror", None) or restore_err))
        proc.stdin = os.fdopen(in_w, "wb", buffering=0); in_w = None
        proc.stdout = os.fdopen(out_r, "rb", buffering=0); out_r = None
        if err_r is not None:
            proc.stderr = os.fdopen(err_r, "rb", buffering=0); err_r = None
        err_chunks = []
        err_bytes = 0
        sel = selectors.DefaultSelector()
        try:
            sel.register(ep_r, selectors.EVENT_READ)
            while sel.get_map():
                if deadline is not None:
                    rem = deadline - time.monotonic()
                    if rem <= 0:
                        raise subprocess.TimeoutExpired(argv, GIT_TIMEOUT_SEC)
                    events = sel.select(rem)
                    if not events:
                        raise subprocess.TimeoutExpired(argv, GIT_TIMEOUT_SEC)
                else:
                    sel.select()
                chunk = os.read(ep_r, 4096)
                if not chunk:
                    sel.unregister(ep_r)
                else:
                    err_chunks.append(chunk)
                    err_bytes += len(chunk)
                    if err_bytes >= 4096:
                        sel.unregister(ep_r)
        finally:
            sel.close()
            _close_fd_quiet(ep_r); ep_r = None
        if err_chunks:
            err_raw = b"".join(err_chunks)
            parts = err_raw.split(b":", 1)
            detail = parts[1].decode("utf-8", "replace") if len(parts) == 2 and parts[1] else err_raw.decode("utf-8", "replace")
            raise Fault("GIT", b"git", "启动子进程失败：%s" % detail)
        return proc
    except BaseException as exc:
        if proc is not None:
            try:
                kill_process_group(proc)
            except Fault:
                if not isinstance(exc, (CancelledBySignal, KeyboardInterrupt, SystemExit)):
                    raise
            finally:
                for stream in (proc.stdin, proc.stdout, proc.stderr):
                    try:
                        if stream is not None:
                            stream.close()
                    except OSError:
                        pass
        raise
    finally:
        for fd in (in_r, in_w, out_r, out_w, err_r, err_w, ep_r, ep_w):
            _close_fd_quiet(fd)


def git(gitdir, *args, ok=(0,), data=b"", capture_err=False):
    """git 的标准错误统一经管道流式转发，避免断管时普通警告触发 SIGPIPE 改变退出码；单次调用设超时、限响应长度并在回收组长前清理进程组。"""
    argv, limited = git_argv(gitdir, *args, ok=ok)
    deadline = time.monotonic() + GIT_TIMEOUT_SEC
    try:
        proc = spawn_process(argv, deadline=deadline)
    except subprocess.TimeoutExpired:
        raise Fault("GIT", args[0], "git 启动超时")
    try:
        out, err = _communicate_unreaped(proc, data, deadline, capture_err=capture_err)
        wait_and_cleanup_group(proc, deadline)
    except subprocess.TimeoutExpired:
        kill_process_group(proc)
        raise Fault("GIT", args[0], "git 执行超时")
    except BaseException as exc:
        try:
            kill_process_group(proc)
        except Fault:
            if not isinstance(exc, (CancelledBySignal, KeyboardInterrupt, SystemExit)):
                raise
        raise
    if limited and proc.returncode == 1:
        raise Fault("GIT", args[0], "Git 或 prlimit 退出 1")
    rc = 1 if limited and 1 in ok and proc.returncode == 42 else proc.returncode
    if rc not in ok:
        raise Fault("GIT", args[0], "git 退出 %d" % proc.returncode)
    return (rc, out, err) if capture_err else (rc, out)


def require_git():
    version = GIT_VERSION.fullmatch(git(None, b"--version")[1].strip())
    ver = tuple(map(int, version.groups())) if version else (0, 0, 0)
    if ver < (2, 30, 0):
        raise Fault("GIT_VERSION", b"git", "预检要求 Git 2.30.0 或更新版本")
    return ver


def _open_reg(path, flags, *, nofollow, fault_obj, fault_msg):
    """以 O_NONBLOCK（及可选 O_NOFOLLOW）非阻塞打开文件并用 fstat 核验普通文件类型，消除 lstat->open 间替换为 FIFO 的阻塞窗口。"""
    extra = getattr(os, "O_NONBLOCK", 0) | (getattr(os, "O_NOFOLLOW", 0) if nofollow else 0)
    fd = os.open(path, flags | extra)
    try:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise Fault("GIT", fault_obj, fault_msg)
        return fd
    except BaseException:
        os.close(fd)
        raise


def resolve_git_dir(repo):
    """按文件系统真实路径定位并核验独立的 Git 目录；所有后续命令以 --git-dir 绑定，彻底禁用向上发现外层仓库。"""
    if not os.path.isdir(repo):
        raise Fault("GIT", repo, "仓库路径不存在或不是目录")
    repo_real = os.path.realpath(repo)
    dotgit = os.path.join(repo_real, b".git")
    if os.path.isdir(dotgit):
        gitdir = dotgit
    elif os.path.isfile(dotgit):
        try:
            with open(dotgit, "rb",
                      opener=lambda p, f: _open_reg(p, f, nofollow=False, fault_obj=dotgit, fault_msg="gitfile 不是普通文件")) as f:
                raw = f.read(65537)
        except OSError as e:
            raise Fault("GIT", dotgit, "%s: %s" % (type(e).__name__, e.strerror))
        if len(raw) > 65536 or not raw.startswith(b"gitdir: "):
            raise Fault("GIT", dotgit, "gitfile 格式无效")
        target = raw[8:].rstrip(b"\r\n")
        if not target or b"\x00" in target:
            raise Fault("GIT", dotgit, "gitfile 目标路径无效")
        gitdir = target if os.path.isabs(target) else os.path.join(repo_real, target)
    elif (os.path.isfile(os.path.join(repo_real, b"HEAD")) or os.path.islink(os.path.join(repo_real, b"HEAD"))) and \
            os.path.isdir(os.path.join(repo_real, b"objects")):
        gitdir = repo_real
    else:
        raise Fault("GIT", repo, "参数不是独立的 Git 工作树根或裸仓库")
    if not os.path.isdir(gitdir):
        raise Fault("GIT", gitdir, "Git 目录不存在或不是目录")
    gitdir = os.path.realpath(gitdir)
    if not os.path.isdir(gitdir):
        raise Fault("GIT", gitdir, "Git 目录不存在或不是目录")
    common_git_dir(gitdir)
    check_head_entry(gitdir)
    # 零输入 cat-file --batch-check 核验仓库目录与 HEAD 语法，且不递归解引用 HEAD 目标（跨 Git 2.30+ 均不触碰目标引用）。
    git(gitdir, b"cat-file", b"--batch-check")
    return gitdir


def repo_oid_len(gitdir):
    """只读探测仓库的对象哈希十六进制宽度（40 位或 64 位）。"""
    _, out = git(gitdir, b"hash-object", b"--stdin", data=b"")
    oid = out.strip()
    if not OID.fullmatch(oid):
        raise Fault("GIT", b"hash-object", "无法确定仓库对象哈希长度")
    return len(oid)


def is_symlink_symref(target):
    """按 Git 文件引用后端判定：仅当符号链接目标字面以 refs/ 开头且为合法引用名时视作符号引用。"""
    if not target.startswith(b"refs/") or b"\x00" in target:
        return False
    rc, _ = git(None, b"check-ref-format", target, ok=(0, 1))
    return rc == 0


def check_head_entry(gitdir):
    """核验 HEAD 文件类型：只接受普通文件或合法 refs/... 符号链接，防止非标准链接伪装分离 HEAD 或特殊文件阻塞。"""
    head_file = os.path.join(gitdir, b"HEAD")
    try:
        st = os.lstat(head_file)
        link = os.readlink(head_file) if stat.S_ISLNK(st.st_mode) else None
    except OSError as e:
        raise Fault("GIT", b"HEAD", "读取 HEAD 符号引用失败：%s" % (e.strerror or e))
    if link is not None:
        if is_symlink_symref(link):
            return True, link
        raise Fault("GIT", b"HEAD", "无法核验非标准符号链接 HEAD")
    if not stat.S_ISREG(st.st_mode):
        raise Fault("GIT", b"HEAD", "无法核验非常规文件 HEAD")
    return False, None


def direct_head_target(gitdir, git_ver):
    """读取 HEAD 的直接（单跳）符号引用目标；先核验 HEAD 文件类型，分离 HEAD 返回 None，无法核验单跳目标时报 GIT。"""
    is_link, link = check_head_entry(gitdir)
    if git_ver >= (2, 39, 0):
        rc, out = git(gitdir, b"symbolic-ref", b"--no-recurse", b"--quiet", b"HEAD", ok=(0, 1))
        return out.strip() if rc == 0 else None
    if is_link:
        return link
    head_file = os.path.join(gitdir, b"HEAD")
    try:
        with open(head_file, "rb",
                  opener=lambda p, f: _open_reg(p, f, nofollow=True, fault_obj=b"HEAD", fault_msg="HEAD 不是普通文件，无法核验")) as f:
            raw = f.read(65537)
    except OSError as e:
        raise Fault("GIT", b"HEAD", "读取 HEAD 符号引用失败：%s" % (e.strerror or e))
    if len(raw) > 65536:
        raise Fault("GIT", b"HEAD", "无法核验 HEAD 单跳符号引用目标")
    if raw.startswith(b"ref:"):
        target = raw[4:].strip()
        if b"\x00" in target:
            raise Fault("GIT", b"HEAD", "无法核验 HEAD 单跳符号引用目标")
        return target
    rc, _ = git(gitdir, b"symbolic-ref", b"--quiet", b"HEAD", ok=(0, 1))
    if rc != 0:
        return None
    raise Fault("GIT", b"HEAD", "无法核验 HEAD 单跳符号引用目标")


def _read_detached_head_oid(gitdir, oid_len=None):
    """以 O_NOFOLLOW 单次原子读取 .git/HEAD 普通文件，在同一快照内同时核验分离形态与完整对象名。"""
    head_file = os.path.join(gitdir, b"HEAD")
    try:
        with open(head_file, "rb",
                  opener=lambda p, f: _open_reg(p, f, nofollow=True, fault_obj=b"HEAD",
                                                fault_msg="分离 HEAD 不是普通文件，无法核验")) as f:
            raw = f.read(65537)
    except OSError as e:
        raise Fault("GIT", b"HEAD", "读取分离 HEAD 失败：%s" % (e.strerror or e))
    if len(raw) > 65536 or b"\x00" in raw:
        raise Fault("GIT", b"HEAD", "分离 HEAD 内容无法解读")
    if raw.startswith(b"ref:"):
        raise Fault("GIT", b"HEAD", "解析期间分离 HEAD 发生切换，拒绝采信不一致快照")
    if raw.endswith(b"\r\n"):
        cand = raw[:-2]
    elif raw.endswith(b"\n"):
        cand = raw[:-1]
    else:
        cand = raw
    if not FULL_OID.fullmatch(cand) or (oid_len is not None and len(cand) != oid_len):
        raise Fault("GIT", b"HEAD", "分离 HEAD 内容无法解读")
    return cand.lower()


PER_WORKTREE_REFS = (b"refs/bisect/", b"refs/worktree/", b"refs/rewritten/")
MAX_SYMREF_HOPS = 16


def check_packed_refs(common_dir):
    """若共享目录存在 packed-refs，确认其为普通文件，防止 FIFO 或非常规文件在 Git 读取时阻塞。"""
    packed_refs = os.path.join(common_dir, b"packed-refs")
    try:
        pst = os.lstat(packed_refs)
    except OSError as e:
        if e.errno == errno.ENOENT:
            return
        raise Fault("GIT", packed_refs, "检查 packed-refs 失败：%s" % (e.strerror or e))
    if not stat.S_ISREG(pst.st_mode):
        raise Fault("GIT", packed_refs, "packed-refs 不是普通文件，无法核验")


def common_git_dir(gitdir):
    """返回仓库共享引用根目录（普通/裸仓库为 gitdir，链接工作树为 commondir 指向的目录），并核验 commondir 与 packed-refs 为普通文件。"""
    common_file = os.path.join(gitdir, b"commondir")
    try:
        st = os.lstat(common_file)
    except OSError as e:
        if e.errno == errno.ENOENT:
            check_packed_refs(gitdir)
            return gitdir
        raise Fault("GIT", common_file, "检查 commondir 失败：%s" % (e.strerror or e))
    if not stat.S_ISREG(st.st_mode):
        raise Fault("GIT", common_file, "commondir 不是普通文件，无法核验")
    try:
        with open(common_file, "rb",
                  opener=lambda p, f: _open_reg(p, f, nofollow=True, fault_obj=common_file, fault_msg="commondir 不是普通文件，无法核验")) as f:
            raw = f.read(65537)
    except OSError as e:
        raise Fault("GIT", common_file, "读取 commondir 失败：%s" % (e.strerror or e))
    if len(raw) > 65536 or b"\x00" in raw:
        raise Fault("GIT", common_file, "commondir 格式无法解读")
    # Git 读取 commondir 时剥离末尾所有连续 CR/LF（不剥离空格或制表符）。
    rel = raw.rstrip(b"\r\n")
    if not rel:
        raise Fault("GIT", common_file, "commondir 为空")
    target = rel if os.path.isabs(rel) else os.path.join(gitdir, rel)
    if not os.path.isdir(target):
        raise Fault("GIT", common_file, "commondir 指向目录不存在")
    common_real = os.path.realpath(target)
    check_packed_refs(common_real)
    return common_real


def ref_base_dir(gitdir, common_dir, ref):
    """按 Git 工作树引用归属规则返回 ref 唯一对应的松散引用根目录。"""
    return gitdir if ref.startswith(PER_WORKTREE_REFS) else common_dir


def exact_loose_ref_in_dir(base_dir, ref):
    """自顶向下逐段核对 base_dir 下松散引用 ref：已存在的父目录不得为符号链接，无松散叶子返回 None，仅大小写折叠命中返回 False，精确命中返回 lstat 结果。"""
    parts = ref.split(b"/")
    if any(p in (b"", b".", b"..") or b"\x00" in p or b"\n" in p or b"\r" in p for p in parts):
        raise Fault("GIT", ref, "符号引用目标无法核验")
    cur = base_dir
    case_mismatch = False
    for idx, part in enumerate(parts):
        is_leaf = (idx == len(parts) - 1)
        nxt = os.path.join(cur, part)
        try:
            st = os.lstat(nxt)
        except OSError as e:
            if e.errno in (errno.ENOENT, errno.ENOTDIR):
                return None
            raise Fault("GIT", ref, "检查松散引用失败：%s" % (e.strerror or e))
        if not is_leaf:
            if stat.S_ISLNK(st.st_mode):
                raise Fault("GIT", ref, "引用目录路径含符号链接或非真实目录，无法核验")
            if not stat.S_ISDIR(st.st_mode):
                return None
            try:
                with os.scandir(cur) as entries:
                    exact_hit = any(entry.name == part for entry in entries)
            except OSError as e:
                if e.errno in (errno.ENOENT, errno.ENOTDIR):
                    return None
                raise Fault("GIT", ref, "读取引用目录失败：%s" % (e.strerror or e))
            if not exact_hit:
                try:
                    os.lstat(nxt)
                except OSError as e:
                    if e.errno in (errno.ENOENT, errno.ENOTDIR):
                        return None
                    raise Fault("GIT", ref, "检查松散引用失败：%s" % (e.strerror or e))
                case_mismatch = True
            cur = nxt
            continue
        if stat.S_ISDIR(st.st_mode):
            return None
        try:
            with os.scandir(cur) as entries:
                exact_hit = any(entry.name == part for entry in entries)
        except OSError as e:
            if e.errno in (errno.ENOENT, errno.ENOTDIR):
                return None
            raise Fault("GIT", ref, "读取引用目录失败：%s" % (e.strerror or e))
        if not exact_hit:
            try:
                os.lstat(nxt)
            except OSError as e:
                if e.errno in (errno.ENOENT, errno.ENOTDIR):
                    return None
                raise Fault("GIT", ref, "检查松散引用失败：%s" % (e.strerror or e))
            case_mismatch = True
        if case_mismatch:
            return False
        return st


def verify_loose_ref_case(gitdir, ref, orig, git_ver):
    """在大小写不敏感的文件系统上按引用真实归属核验松散引用及符号引用链的逐字节大小写，无法核实时故障退 2。"""
    common_dir = common_git_dir(gitdir)
    cur_ref = ref
    for _ in range(MAX_SYMREF_HOPS):
        base_dir = ref_base_dir(gitdir, common_dir, cur_ref)
        st = exact_loose_ref_in_dir(base_dir, cur_ref)
        if st is False:
            raise Fault("BAD_REV", orig, "引用名大小写与仓库松散引用不一致")
        if st is None:
            return
        matched_path = os.path.join(base_dir, *cur_ref.split(b"/"))
        if stat.S_ISLNK(st.st_mode):
            try:
                target = os.readlink(matched_path)
            except OSError as e:
                if e.errno in (errno.ENOENT, errno.ENOTDIR):
                    return
                raise Fault("GIT", cur_ref, "读取符号链接引用失败：%s" % (e.strerror or e))
            # 仅接受 Git 标准的 refs/... 符号链接引用；非标准文件系统符号链接不跟随打开，直接闭环报 GIT 退 2。
            if is_symlink_symref(target):
                cur_ref = target
                continue
            raise Fault("GIT", cur_ref, "松散引用为非标准文件系统符号链接，无法核验")
        if not stat.S_ISREG(st.st_mode):
            raise Fault("GIT", cur_ref, "松散引用不是普通文件，无法核验")
        try:
            with open(matched_path, "rb",
                      opener=lambda p, f: _open_reg(p, f, nofollow=True, fault_obj=cur_ref, fault_msg="松散引用不是普通文件，无法核验")) as f:
                raw = f.read(65537)
        except OSError as e:
            if e.errno in (errno.ENOENT, errno.ENOTDIR):
                return
            raise Fault("GIT", cur_ref, "读取松散引用失败：%s" % (e.strerror or e))
        if len(raw) > 65536:
            raise Fault("GIT", cur_ref, "松散引用文件超过大小上限")
        if raw.startswith(b"ref:"):
            target = raw[4:].strip()
            if target == b"HEAD":
                head_target = direct_head_target(gitdir, git_ver)
                if head_target is None:
                    return
                if not head_target.startswith(b"refs/"):
                    raise Fault("GIT", cur_ref, "符号引用目标无法核验")
                cur_ref = head_target
                continue
            if not target.startswith(b"refs/"):
                raise Fault("GIT", cur_ref, "符号引用目标无法核验")
            cur_ref = target
            continue
        if not FULL_OID.fullmatch(raw.strip()):
            raise Fault("GIT", cur_ref, "松散引用内容无法解读")
        return
    raise Fault("GIT", ref, "符号引用链超过最大核验深度")


def lookup_ref(gitdir, ref, orig, oid_len=None, git_ver=(2, 39, 0)):
    """按精确引用名查询单条对象名（show-ref --verify --hash 不做前缀展开，也不解引用附注标签）。"""
    # 先核对引用名语法（不触碰仓库文件），再在调用 Git 前完成松散引用与非常规文件核验，防止 FIFO 等阻塞或绕过。
    cf_rc, _ = git(None, b"check-ref-format", ref, ok=(0, 1))
    if cf_rc:
        raise Fault("BAD_REV", orig, "解析不出提交")
    verify_loose_ref_case(gitdir, ref, orig, git_ver)
    rc, out, err = git(gitdir, b"show-ref", b"--verify", b"--hash", b"--", ref, ok=(0, 128), capture_err=True)
    if rc:
        # 仅凭 O(1) 单引用接口区分缺失与损坏，不调用 rev-parse 或 for-each-ref：
        # 1) symbolic-ref --quiet 退 128 表示引用文件损坏，退 0 表示符号引用存在但目标分支缺失或损坏；
        # 2) show-ref 在引用存在但对象缺失时报 bad ref；只有精确报 "'<ref>' - not a valid ref" 且非符号引用才判 BAD_REV。
        sym_rc, _ = git(gitdir, b"symbolic-ref", b"--quiet", ref, ok=(0, 1))
        err_lines = [line for line in err.splitlines() if line]
        missing_ref = bool(err_lines) and err_lines[-1] == b"fatal: '%s' - not a valid ref" % ref and all(
            line.startswith((b"warning:", b"hint:")) for line in err_lines[:-1])
        if sym_rc == 0 or not missing_ref:
            raise Fault("GIT", ref, "引用指向缺失对象、符号引用失效或仓库损坏")
        raise Fault("BAD_REV", orig, "解析不出提交")
    if not out.endswith(b"\n") or out.count(b"\n") != 1 or not OID.fullmatch(out[:-1]) or (
            oid_len is not None and len(out[:-1]) != oid_len):
        raise Fault("GIT", b"show-ref", "引用输出无法解读")
    return out[:-1]


def resolve(repo, rev, git_ver=(2, 39, 0), oid_len=None):
    # 只接收 HEAD、完整引用名（refs/...）或与仓库哈希格式一致的完整提交对象名（不区分大小写）。
    # 拒绝一切短引用名（含 ORIG_HEAD 等仓库级短名）、缩写对象名、git describe 与解引用表达式。
    if re.search(rb"[\^~:\x00-\x20\x7f*?\[\\]|@\{|\.\.", rev):
        raise Fault("BAD_REV", rev, "只接受 HEAD、refs/ 完整引用名或完整提交对象名")
    if rev == b"HEAD":
        target = direct_head_target(repo, git_ver)
        if target is not None:
            if not target.startswith(b"refs/"):
                raise Fault("BAD_REV", rev, "解析不出提交")
            oid = lookup_ref(repo, target, rev, oid_len, git_ver)
            # 尽最大努力复核符号 HEAD：先后核对直接目标与当前 show-ref --verify --hash HEAD 一致，
            # 捕获可观测的并发切分支或目标前移；文件引用后端无锁跨文件读无法提供全原子快照，
            # 严格快照隔离须由调用方传入不可变完整提交对象名（见 README）。
            if direct_head_target(repo, git_ver) != target:
                raise Fault("GIT", b"HEAD", "解析期间 HEAD 目标发生变更，拒绝采信不一致快照")
            rc_h, out_h = git(repo, b"show-ref", b"--verify", b"--hash", b"--", b"HEAD", ok=(0, 128))
            if rc_h or not out_h.endswith(b"\n") or out_h.count(b"\n") != 1 or out_h[:-1] != oid:
                raise Fault("GIT", b"HEAD", "解析期间 HEAD 指向的提交发生变更，拒绝采信不一致快照")
            return oid
        # 分离 HEAD 以 O_NOFOLLOW 单次读取 .git/HEAD 在同一快照内同时核验分离形态与完整对象名，
        # 随后仅对不可变对象名执行 cat-file -e 核验存在性，不再二次读取 HEAD。
        oid = _read_detached_head_oid(repo, oid_len)
        rc_e, _ = git(repo, b"cat-file", b"-e", oid, ok=(0, 1))
        if rc_e:
            raise Fault("GIT", b"HEAD", "分离 HEAD 指向缺失对象或仓库损坏")
        return oid
    if rev.startswith(b"refs/"):
        return lookup_ref(repo, rev, rev, oid_len, git_ver)
    if FULL_OID.fullmatch(rev):
        if oid_len is not None and len(rev) != oid_len:
            raise Fault("BAD_REV", rev, "只接受与仓库哈希格式一致的完整提交对象名")
        return rev.lower()
    raise Fault("BAD_REV", rev, "只接受 HEAD、refs/ 完整引用名或完整提交对象名")


def check_ident(oid, val):
    """按 Git 2.30+ fsck_ident 规则校验 author / committer 身份行正文。"""
    lt = val.find(b"<")
    if lt < 0:
        raise Fault("GIT", oid, "提交身份行缺少邮箱")
    if lt == 0 or val[lt - 1] != 0x20 or b">" in val[:lt]:
        raise Fault("GIT", oid, "提交身份行姓名格式无法解读")
    gt = val.find(b">", lt + 1)
    if gt < 0 or b"<" in val[lt + 1:gt]:
        raise Fault("GIT", oid, "提交身份行邮箱格式无法解读")
    rest = val[gt + 1:]
    if not rest.startswith(b" "):
        raise Fault("GIT", oid, "提交身份行日期前缺少空格")
    p = rest[1:]
    if p.startswith(b"0") and not p.startswith(b"0 "):
        raise Fault("GIT", oid, "提交身份行时间戳不得零填充")
    ts, sep, tz = p.lstrip().partition(b" ")
    m = IDENT_TS.fullmatch(ts)
    if not m:
        raise Fault("GIT", oid, "提交身份行时间戳无法解读")
    sign, digits = m.group(1), m.group(2).lstrip(b"0") or b"0"
    if (sign == b"-" and digits != b"0") or len(digits) > 19 or int(digits) > MAX_IDENT_TS:
        raise Fault("GIT", oid, "提交身份行时间戳无法解读")
    if not sep or not IDENT_TZ.fullmatch(tz):
        raise Fault("GIT", oid, "提交身份行时区无法解读")


def parse_commit_headers(oid, raw):
    """按 Git 提交头文法校验空行前的全部头行（tree、parent*、author、committer 及附加头），返回 (tree_oid, parents)（均规范为小写）。"""
    # 逐行拆出空行前的全部提交头，先统一拦截 NUL（nulInHeader）与缺换行（unterminatedHeader）。
    lines, pos = [], 0
    while pos < len(raw):
        end = raw.find(b"\n", pos)
        line = raw[pos:] if end < 0 else raw[pos:end]
        if not line:
            break
        if b"\x00" in line:
            raise Fault("GIT", oid, "提交头包含 NUL 字节")
        if end < 0:
            raise Fault("GIT", oid, "提交头缺少换行符")
        lines.append(line)
        pos = end + 1
    if not lines or not lines[0].startswith(b"tree "):
        raise Fault("GIT", oid, "提交缺少 tree 首行")
    tree_oid = lines[0][5:]
    if len(tree_oid) != len(oid) or not FULL_OID.fullmatch(tree_oid):
        raise Fault("GIT", oid, "提交的 tree 行无法解读")
    parents, idx = [], 1
    while idx < len(lines) and lines[idx].startswith(b"parent "):
        parent = lines[idx][7:]
        if len(parent) != len(oid) or not FULL_OID.fullmatch(parent):
            raise Fault("GIT", oid, "提交的 parent 行无法解读")
        parents.append(parent.lower())
        idx += 1
    if idx >= len(lines) or not lines[idx].startswith(b"author "):
        raise Fault("GIT", oid, "提交缺少合法的 author 行")
    check_ident(oid, lines[idx][7:])
    idx += 1
    if idx >= len(lines) or not lines[idx].startswith(b"committer "):
        raise Fault("GIT", oid, "提交缺少合法的 committer 行")
    check_ident(oid, lines[idx][10:])
    idx += 1
    while idx < len(lines):
        line = lines[idx]
        if line.startswith(b" "):
            raise Fault("GIT", oid, "提交头出现意外续行")
        key, sep, val = line.partition(b" ")
        if not sep or not HEADER_KEY.fullmatch(key):
            raise Fault("GIT", oid, "提交头行格式无法解读")
        if key in (b"tree", b"parent", b"author", b"committer"):
            raise Fault("GIT", oid, "提交头出现重复或乱序的固定字段")
        has_val = bool(val.strip())
        idx += 1
        while idx < len(lines) and lines[idx].startswith(b" "):
            has_val = has_val or bool(lines[idx][1:].strip())
            idx += 1
        if not has_val:
            raise Fault("GIT", oid, "提交附加头缺少值")
    return tree_oid.lower(), parents


def root_tree(repo, commit):
    # ^{tree} 解引用会读取根树正文。经统一提交头校验解析 tree 与全部连续 parent 行。
    sizes = check_commits(repo, [commit])
    body = objects(repo, [commit], sizes=sizes, want_kind=b"commit")[commit][1].tobytes()
    return parse_commit_headers(commit, body)[0]


def is_tree(mode):
    return int(mode, 8) & 0o170000 == 0o040000


def objects(repo, oids, sizes=None, *, want_kind=TREE, missing_kind="GIT"):
    """默认仅取 {对象: (类型, 字节数)}；给出已核准的大小时才读取指定类型的正文。"""
    stream = CatFileStream(repo, b"--batch" if sizes is not None else OBJECT_METADATA)
    in_cancel = False
    try:
        found = stream.query(oids, sizes=sizes, want_kind=want_kind, close_stdin=True, missing_kind=missing_kind)
        stream.close(check_eof=True)
        return found
    except (CancelledBySignal, KeyboardInterrupt, SystemExit):
        in_cancel = True
        raise
    finally:
        try:
            stream.close(check_eof=False)
        except Fault:
            if not in_cancel:
                raise


class CatFileStream:
    """复用常驻 cat-file 进程，遵守同样的离线配置与 Linux 地址空间限额，统一转发标准错误并施加单步/收尾超时与进程组清理。"""

    def __init__(self, repo, mode):
        self.repo, self.mode, self.proc = repo, mode, None
        self.buf, self.sel, self.in_fd, self.out_fd, self.err_fd = bytearray(), None, None, None, None
        self.in_nonblock = False

    def _start(self, deadline=None):
        if self.proc is None:
            argv, _ = git_argv(self.repo, b"cat-file", self.mode)
            try:
                proc = spawn_process(argv, deadline=deadline if deadline is not None else time.monotonic() + GIT_TIMEOUT_SEC)
            except subprocess.TimeoutExpired:
                raise Fault("GIT", b"cat-file", "cat-file 启动超时")
            try:
                in_fd, out_fd, err_fd = proc.stdin.fileno(), proc.stdout.fileno(), proc.stderr.fileno()
                in_nonblock = False
                # 私有输入管道设为 O_NONBLOCK：不触碰调用方共享标准流，且即使运行环境禁用全部信号定时器仍可限时写出。
                try:
                    import fcntl
                    fl = fcntl.fcntl(in_fd, fcntl.F_GETFL)
                    fcntl.fcntl(in_fd, fcntl.F_SETFL, fl | os.O_NONBLOCK)
                    in_nonblock = True
                except (ImportError, OSError):
                    pass
                sel = selectors.DefaultSelector()
                sel.register(out_fd, selectors.EVENT_READ, "out")
                sel.register(err_fd, selectors.EVENT_READ, "err")
            except BaseException as exc:
                try:
                    kill_process_group(proc)
                except Fault:
                    if not isinstance(exc, (CancelledBySignal, KeyboardInterrupt, SystemExit)):
                        raise
                finally:
                    for stream in (proc.stdin, proc.stdout, proc.stderr):
                        try:
                            stream.close()
                        except OSError:
                            pass
                raise
            self.proc, self.buf, self.in_fd, self.out_fd, self.err_fd, self.sel, self.in_nonblock = (
                proc, bytearray(), in_fd, out_fd, err_fd, sel, in_nonblock
            )
        return self.proc

    def _drain_stderr(self, deadline):
        if self.sel is None:
            return
        while self.err_fd in self.sel.get_map():
            if time.monotonic() >= deadline:
                raise Fault("GIT", b"cat-file", "cat-file 执行超时")
            ready = [k for k, _ in self.sel.select(0) if k.data == "err"]
            if not ready:
                return
            chunk = os.read(self.err_fd, 65536)
            if not chunk:
                self.sel.unregister(self.err_fd)
            else:
                forward_stderr(chunk, deadline=deadline)

    def _step(self, deadline, *, max_out=65536):
        rem = deadline - time.monotonic()
        if rem <= 0:
            raise Fault("GIT", b"cat-file", "cat-file 执行超时")
        events = self.sel.select(rem)
        if not events:
            raise Fault("GIT", b"cat-file", "cat-file 执行超时")
        for key, _ in events:
            chunk = os.read(key.fd, 65536 if key.data == "err" else max_out)
            if not chunk:
                self.sel.unregister(key.fd)
            elif key.data == "err":
                forward_stderr(chunk, deadline=deadline)
            else:
                self.buf.extend(chunk)

    def _readline(self, deadline):
        while True:
            idx = self.buf.find(b"\n")
            if idx >= 0:
                if idx >= MAX_CAT_HEADER_BYTES:
                    raise Fault("GIT", b"cat-file", "cat-file 响应头超长")
                line = bytes(self.buf[:idx + 1])
                del self.buf[:idx + 1]
                return line
            if len(self.buf) > MAX_CAT_HEADER_BYTES:
                raise Fault("GIT", b"cat-file", "cat-file 响应头超长")
            if self.out_fd not in self.sel.get_map():
                line = bytes(self.buf)
                self.buf.clear()
                return line
            self._step(deadline, max_out=MAX_CAT_HEADER_BYTES + 1)

    def _read_exact(self, n, deadline):
        while len(self.buf) < n:
            if self.out_fd not in self.sel.get_map():
                raise Fault("GIT", b"cat-file", "cat-file 输出提前结束")
            self._step(deadline)
        data = bytes(self.buf[:n])
        del self.buf[:n]
        return data

    def query(self, oids, sizes=None, *, want_kind=TREE, close_stdin=False, missing_kind="GIT"):
        body = sizes is not None
        oids, found = sorted(set(oids)), {}
        if not oids:
            return found
        proc = self._start(time.monotonic() + GIT_TIMEOUT_SEC)
        try:
            for oid in oids:
                deadline = time.monotonic() + GIT_TIMEOUT_SEC
                # 逐条写入单条 OID 并立即排空对应响应，避免小管道缓冲下与子进程互相阻塞；写入同样受同一截止时间约束。
                self._drain_stderr(deadline)
                werr = write_bounded_fd(self.in_fd, oid + b"\n", deadline=deadline, private_nonblock=self.in_nonblock)
                if werr is not None:
                    if werr.errno == errno.ETIMEDOUT:
                        raise Fault("GIT", b"cat-file", "cat-file 输入写入超时")
                    raise Fault("GIT", b"cat-file", "%s: %s" % (type(werr).__name__, werr.strerror))
                line = self._readline(deadline)
                if not line.endswith(b"\n"):
                    raise Fault("GIT", oid, "cat-file 输出无法解读或对象缺失")
                head = line[:-1].split(b" ")
                if head == [oid, b"missing"]:
                    raise Fault(missing_kind, oid, "解析不出提交" if missing_kind == "BAD_REV" else "对象缺失")
                if len(head) != 3 or head[0] != oid or not head[2].isdigit():
                    raise Fault("GIT", oid, "cat-file 输出无法解读或对象缺失")
                kind, size = head[1], int(head[2])
                if body:
                    if kind != want_kind or size != sizes[oid]:
                        raise Fault("GIT", oid, "cat-file 正文与已核对的元数据不符")
                    raw = self._read_exact(size + 1, deadline)
                    if raw[-1:] != b"\n":
                        raise Fault("GIT", oid, "cat-file 正文与已核对的元数据不符")
                    found[oid] = (kind, memoryview(raw)[:-1])
                else:
                    found[oid] = (kind, size)
            if close_stdin:
                try:
                    proc.stdin.close()
                except OSError:
                    pass
            return found
        except BaseException as exc:
            try:
                self.close(check_eof=False)
            except Fault:
                if not isinstance(exc, (CancelledBySignal, KeyboardInterrupt, SystemExit)):
                    raise
            raise

    def close(self, *, check_eof=True):
        proc, self.proc = self.proc, None
        sel = self.sel
        if proc is None:
            return
        in_cancel = False
        try:
            try:
                proc.stdin.close()
            except OSError:
                pass
            if check_eof:
                deadline = time.monotonic() + GIT_TIMEOUT_SEC
                tail = bool(self.buf)
                self.buf.clear()
                if sel is not None:
                    # 首个额外 stdout 字节即可定罪，立即停读避免异常包装进程持续输出撑爆主进程内存。
                    while sel.get_map() and not tail:
                        rem = deadline - time.monotonic()
                        if rem <= 0:
                            raise Fault("GIT", b"cat-file", "cat-file 执行超时")
                        events = sel.select(rem)
                        if not events:
                            raise Fault("GIT", b"cat-file", "cat-file 执行超时")
                        for key, _ in events:
                            if key.data == "err":
                                chunk = os.read(key.fd, 65536)
                                if not chunk:
                                    sel.unregister(key.fd)
                                else:
                                    forward_stderr(chunk, deadline=deadline)
                            else:
                                chunk = os.read(key.fd, 64)
                                if not chunk:
                                    sel.unregister(key.fd)
                                else:
                                    tail = True
                                    sel.unregister(key.fd)
                                    break
                    sel.close()
                    sel = self.sel = None
                proc.stdout.close()
                proc.stderr.close()
                if tail:
                    raise Fault("GIT", b"cat-file", "cat-file 输出有多余字节")
                try:
                    rc = wait_and_cleanup_group(proc, deadline)
                except subprocess.TimeoutExpired:
                    raise Fault("GIT", b"cat-file", "cat-file 退出等待超时")
                if rc != 0:
                    raise Fault("GIT", b"cat-file", "git 退出 %d" % rc)
            else:
                if sel is not None:
                    sel.close()
                    sel = self.sel = None
                self.buf.clear()
                proc.stdout.close()
                proc.stderr.close()
        except (CancelledBySignal, KeyboardInterrupt, SystemExit):
            in_cancel = True
            raise
        finally:
            self.sel = None
            if sel is not None:
                sel.close()
            for stream in (proc.stdout, proc.stderr):
                try:
                    stream.close()
                except OSError:
                    pass
            try:
                kill_process_group(proc)
            except Fault:
                if not in_cancel:
                    raise


def check_commits(repo, oids, *, bad_kind="GIT", reader=None):
    sizes = {}
    items = (reader.query(oids, missing_kind=bad_kind).items() if reader is not None
             else objects(repo, oids, missing_kind=bad_kind).items())
    for oid, (kind, size) in items:
        if kind != b"commit":
            raise Fault(bad_kind, oid, "对象不是提交")
        if size > MAX_COMMIT_BYTES:
            raise Fault("COMMIT_LIMIT", oid, "提交 %d 字节，超过 %d 字节上限" % (size, MAX_COMMIT_BYTES))
        sizes[oid] = size
    return sizes


def is_ancestor(repo, base, head, *, head_size=None, head_parents=None):
    """从被审提交沿原始 parent 头遍历；复用常驻 cat-file 进程，每批在读取正文前验明类型、大小与累计预算。"""
    if base == head:
        return True
    pending, seen, total_bytes = deque(), {head}, 0

    def charge(size):
        nonlocal total_bytes
        total_bytes += size
        if total_bytes > MAX_ANCESTOR_BYTES:
            raise Fault("COMMIT_LIMIT", head, "祖先遍历累计提交字节超限（%d）" % MAX_ANCESTOR_BYTES)

    def enqueue(parents):
        for parent in parents:
            if parent not in seen:
                if len(seen) >= MAX_ANCESTOR_COMMITS:
                    raise Fault("COMMIT_LIMIT", head, "祖先遍历累计提交数超限（%d）" % MAX_ANCESTOR_COMMITS)
                seen.add(parent)
                pending.append(parent)

    if head_parents is not None:
        charge(head_size)
        if base in head_parents:
            return True
        enqueue(head_parents)
        if not pending:
            return False
    else:
        pending.append(head)
    meta = CatFileStream(repo, OBJECT_METADATA)
    bodies = CatFileStream(repo, b"--batch")
    in_cancel = False
    try:
        while pending:
            batch = [pending.popleft() for _ in range(min(len(pending), OBJECT_BATCH_COUNT))]
            sizes = check_commits(repo, batch, reader=meta)
            charge(sum(sizes.values()))
            found = False
            for oid, (_, body) in bodies.query(batch, sizes=sizes, want_kind=b"commit").items():
                _, parents = parse_commit_headers(oid, body.tobytes())
                if base in parents:
                    found = True
                enqueue(parents)
            if found:
                meta.close(check_eof=True)
                bodies.close(check_eof=True)
                return True
        meta.close(check_eof=True)
        bodies.close(check_eof=True)
        return False
    except (CancelledBySignal, KeyboardInterrupt, SystemExit):
        in_cancel = True
        raise
    finally:
        close_err = None
        for st in (meta, bodies):
            try:
                st.close(check_eof=False)
            except Fault as f:
                if close_err is None:
                    close_err = f
        if close_err is not None and not in_cancel:
            raise close_err


def batches(items):
    items = iter(items)
    while batch := list(islice(items, OBJECT_BATCH_COUNT)):
        yield batch


class TreeBudget:
    """每份提交清单独立计费；重复引用按遍历的每条路径记账。"""

    def __init__(self):
        self.tree_bytes = self.entries = self.path_bytes = 0

    def add_tree(self, path, size):
        if size > MAX_TREE_BYTES:
            raise Fault("TREE_LIMIT", path, "单树字节超限")
        self.tree_bytes += size
        if self.tree_bytes > MAX_TOTAL_TREE_BYTES:
            raise Fault("TREE_LIMIT", path, "累计树字节超限")

    def add_entry(self, path, name):
        self.entries += 1
        if self.entries > MAX_TREE_ENTRIES:
            raise Fault("TREE_LIMIT", path, "树条目超限")
        self.path_bytes += len(path) + bool(path) + len(name)
        if self.path_bytes > MAX_TOTAL_PATH_BYTES:
            raise Fault("TREE_LIMIT", path, "累计路径字节超限")


def read_trees(repo, paths, sizes):
    if paths:
        bodies = objects(repo, sizes, sizes=sizes)
        for path, oid in paths:
            yield path, bodies[oid][1]


def tree_bodies(repo, level, red, budget):
    for batch in batches(level):
        meta = objects(repo, (oid for _, oid in batch))
        trees = []
        for path, oid in batch:
            kind, size = meta[oid]
            if kind != TREE:
                if not path:
                    raise Fault("GIT", oid, "提交的根树指向非树对象")
                red("TREE_FORM", path, "目录条目指向的不是树对象")
                continue
            budget.add_tree(path, size)
            trees.append((path, oid))
        # 类型、单树大小和累计预算都先验明。正文按总字节切批，且不复制已读正文。
        paths, sizes, reserved = [], {}, 0
        for path, oid in trees:
            size = meta[oid][1]
            if oid not in sizes and reserved + size > MAX_TREE_BYTES:
                yield from read_trees(repo, paths, sizes)
                paths, sizes, reserved = [], {}, 0
            if oid not in sizes:
                sizes[oid] = size
                reserved += size
            paths.append((path, oid))
        yield from read_trees(repo, paths, sizes)


def is_reserved_git_name(name):
    """按 Git protectNTFS 与 protectHFS 各自独立的语义流式识别保留路径名，不叠加规则且保持常数额外内存。"""
    n = len(name)
    start = 0
    while start <= n:
        end = name.find(b"\\", start)
        if end < 0:
            end = n
        seg_len = end - start
        if (seg_len == 1 and name[start] == 46) or (seg_len == 2 and name[start:end] == b".."):
            return True
        colon = name.find(b":", start, end)
        hi = end if colon < 0 else colon
        while hi > start and name[hi - 1] in (46, 32):
            hi -= 1
        if hi - start in (4, 5) and name[start:hi].lower() in (b".git", b"git~1"):
            return True
        if end == n:
            break
        start = end + 1
    pos, matched = 0, 0
    while pos < n:
        byte = name[pos]
        if byte < 0x80:
            low = byte | 0x20 if 0x41 <= byte <= 0x5A else byte
            if matched < 4 and low == b".git"[matched]:
                matched += 1
                pos += 1
                continue
            return False
        if pos + 3 <= n and name[pos:pos + 3] in HFS_IGNORABLE_BYTES:
            pos += 3
            continue
        return False
    return matched == 4


def managed(path):
    return path == FM_ROOT or path.startswith(FM) or path in OUTSIDE or path in ANCESTORS


def inventory(repo, commit, red, budget, *, prune_long=False, check_shape=False, root=None):
    """第 2 条：从提交的根树起逐层读原始树对象，得受管范围的清单 {路径: (原始模式, 对象)}，目录节点在内。
    读到的每一层都核对：能解析、条目名非空且不含 /、名字唯一、按 git 顺序严格递增、目录条目指向树对象。
    check_shape 为真时，受管条目的单项形状检查在读出该条目时立即执行，早于子树展开。
    prune_long 为真时，候选提交中路径已超长（单段 > 255 或全长 > 1024）的目录只登记节点并校验对象类型，不再继续展开子树。"""
    hash_len, found, extra_dirs, pruned, shape_seen = len(commit) // 2, {}, [], set(), {}
    level = [(b"", root if root is not None else root_tree(repo, commit))]
    while level:
        nxt = []
        for path, body in tree_bodies(repo, level, red, budget):
            names, last, pos = set(), b"", 0
            while pos < len(body):
                m = ENTRY.match(body, pos)
                if not m or m.end() + hash_len > len(body):
                    red("TREE_FORM", path, "树对象无法逐条解析（含空名或名字含 /）")
                    break
                mode, name = m.groups()
                budget.add_entry(path, name)
                child, pos = body[m.end():m.end() + hash_len].hex().encode(), m.end() + hash_len
                sub = path + b"/" + name if path else name
                key = name + b"/" if is_tree(mode) else name
                if name in names or key <= last:
                    red("TREE_FORM", sub, "同一目录里条目名重复或未按 git 顺序排列")
                names.add(name)
                last = max(last, key)
                reserved = is_reserved_git_name(name)
                if reserved:
                    red("TREE_FORM", sub, "树条目使用了 Git 保留名字")
                exact = MANAGED_CASE.get(sub.lower())
                if exact is not None and sub != exact:
                    red("PATH_GRAMMAR", sub, "与受管路径 %s 只差大小写" % exact.decode())
                if managed(sub):
                    if sub not in found:
                        found[sub] = (mode, child)
                        if check_shape:
                            shape_entry(sub, mode, shape_seen, red)
                        if is_tree(mode):
                            if reserved:
                                pruned.add(sub)
                                extra_dirs.append((sub, child))
                            elif prune_long and sub.startswith(FM) and (
                                    len(name) > MAX_SEGMENT_BYTES or len(sub) > MAX_REL_PATH_BYTES):
                                pruned.add(sub)
                                extra_dirs.append((sub, child))
                            else:
                                nxt.append((sub, child))
                elif is_tree(mode):
                    extra_dirs.append((sub, child))
        level = nxt
    return found, extra_dirs, pruned


def file_objects(repo, tree, extra_dirs, red):
    """第 2 条续：清单里每个文件条目（子模块除外）指向 blob，已读树里的非受管与剪枝目录条目指向 tree。只核类型，不读内容。"""
    files = ((p, oid) for p, (mode, oid) in tree.items() if int(mode, 8) & 0o170000 not in (0o040000, 0o160000))
    for batch in batches(files):
        kinds = objects(repo, (oid for _, oid in batch))
        for path, oid in batch:
            if kinds[oid][0] != BLOB:
                red("TREE_FORM", path, "文件条目指向的不是 blob，而是 %s" % kinds[oid][0].decode())
    for batch in batches(extra_dirs):
        kinds = objects(repo, (oid for _, oid in batch))
        for path, oid in batch:
            if kinds[oid][0] != TREE:
                red("TREE_FORM", path, "目录条目指向的不是树，而是 %s" % kinds[oid][0].decode())


def normative(repo, commit, red, budget, with_shape=False, root=None):
    """第 2 条：取清单并核其规范性（树对象逐层核对、文件与已读目录的对象类型）。基线与被审提交走同一个函数。
    with_shape 时逐项形状检查在读树入队前执行，空子树检查在核文件对象类型前执行，使对象缺失退 2 时形状红项已报出。"""
    tree, extra_dirs, pruned = inventory(repo, commit, red, budget, prune_long=with_shape,
                                         check_shape=with_shape, root=root)
    if with_shape:
        shape(tree, red, pruned, entries_checked=True)
    file_objects(repo, tree, extra_dirs, red)
    return tree


def within(path, rules):
    return any(path.startswith(r) if r.endswith(b"/") else path == r for r in rules)


def allowed(path, before, after, rules):
    """第 4 条：两侧都只是目录节点（或不存在）时，按目录判：落在表项之内，或是某个表项的祖先目录。"""
    if all(v is None or is_tree(v[0]) for v in (before, after)):
        return within(path + b"/", rules) or any(r.startswith(path + b"/") for r in rules)
    return within(path, rules)


def shape_entry(path, mode, seen, red):
    """第 6 条单项检查：单个受管条目的模式、路径长度、Lake 名、路径文法、大小写碰撞、顶层与内容根形状。"""
    want = TREE_MODE if path in ANCESTORS or path == FM_ROOT else FILE_MODE if path in OUTSIDE else None
    bad_mode = False
    if mode != want and (want or mode not in (FILE_MODE, TREE_MODE)):
        bad_mode = True
        red("MODE", path, "原始模式为 %s，只许 100644 文件与 40000 目录" % mode.decode())
    if not path.startswith(FM):
        return
    rel = path[len(FM):]
    parts = rel.split(b"/")
    if parts[-1].lower() in LAKE_NAMES and (mode != FILE_MODE or path not in LAKE_ALLOWED):
        red("LAKE_FILE", path, "formal_math 下此位置不许出现 Lake 配置名")
    too_long = len(path) > MAX_REL_PATH_BYTES or any(len(seg) > MAX_SEGMENT_BYTES for seg in parts)
    if too_long:
        red("PATH_GRAMMAR", path, "路径超过 %d 字节或路径段超过 %d 字节" %
            (MAX_REL_PATH_BYTES, MAX_SEGMENT_BYTES))
        return
    if not all(SEGMENT.fullmatch(s) for s in parts):
        red("PATH_GRAMMAR", path, "路径段不合 ASCII 白名单文法")
        return
    twin = seen.setdefault(rel.lower(), rel)
    if twin != rel:
        red("PATH_GRAMMAR", path, "与 %s 只差大小写" % twin.decode())
    if bad_mode:
        return
    kind = TREE if mode == TREE_MODE else BLOB
    if len(parts) == 1:
        if TOP.get(rel) != kind:
            red("TOP_LEVEL", path, "formal_math 顶层不许此名字或此类型")
    elif parts[0] in CONTENT_ROOTS:
        name = parts[-1]
        stem = name if kind == TREE else name[:-5] if name.endswith(b".lean") else b""
        if not MODULE.fullmatch(stem):
            red("CONTENT_SHAPE", path, "内容根下只许模块名文法的目录与 .lean 文件")


def shape(tree, red, pruned=(), *, entries_checked=False):
    """第 6 条：被审提交受管清单的形状，目录节点也在内。"""
    files = [p for p, (mode, _) in tree.items() if not is_tree(mode)]
    dirs = {p for p, (mode, _) in tree.items() if is_tree(mode) and (p == FM_ROOT or p.startswith(FM))}
    nonempty = set(pruned)
    for item in (*files, *pruned):
        parent = item.rpartition(b"/")[0]
        while parent and parent not in nonempty:
            nonempty.add(parent)
            parent = parent.rpartition(b"/")[0]
    for path in sorted(dirs - nonempty):
        red("EMPTY_TREE", path, "目录节点下没有任何文件")
    if not entries_checked:
        seen = {}
        for path, (mode, _) in tree.items():
            shape_entry(path, mode, seen, red)


def check(repo, base, head, branch, approved, red):
    git_ver = require_git()
    repo = resolve_git_dir(repo)
    oid_len = repo_oid_len(repo)
    base, head = resolve(repo, base, git_ver, oid_len), resolve(repo, head, git_ver, oid_len)
    endpoint_sizes = check_commits(repo, [base, head], bad_kind="BAD_REV")
    endpoint_bodies = objects(repo, list(dict.fromkeys([base, head])), sizes=endpoint_sizes, want_kind=b"commit")
    base_tree, _ = parse_commit_headers(base, endpoint_bodies[base][1].tobytes())
    head_tree, head_parents = parse_commit_headers(head, endpoint_bodies[head][1].tobytes())
    if not is_ancestor(repo, base, head, head_size=endpoint_sizes[head], head_parents=head_parents):
        raise Fault("NOT_ANCESTOR", base, "基线不是被审提交的祖先")
    m = BRANCH.fullmatch(branch)
    role = m.group(1) if m else None

    def base_red(code, path, detail):
        if code == "PATH_GRAMMAR":
            red(code, path, detail)
        else:
            base_form.append((code, path, detail))

    # 被审清单的第 2、6 条无条件执行，并在读基线清单之前做完：基线不规范退 2 时，被审提交的红项已先报出。
    new = normative(repo, head, red, TreeBudget(), with_shape=True, root=head_tree)
    base_form = []
    old = normative(repo, base, base_red, TreeBudget(), root=base_tree)
    if base_form:
        raise Fault("BASE_FORM", base_form[0][1], "基线树不规范：" + base_form[0][2])
    # 第 3 条：受信文件的祖先目录只受形状约束，不进改动集合；受管文件的增删改由其自身条目体现。
    changed = sorted(p for p in set(old) | set(new) if p not in ANCESTORS and old.get(p) != new.get(p))
    if changed and role is None:
        red("BRANCH_ROLE", branch, "分支名解析不出角色，却改了 formal_math 或受信文件")
    elif changed:
        for path in changed:
            if not allowed(path, old.get(path), new.get(path), ROLES[role]) or (
                    role != b"infra" and path in TRUSTED_FILES):
                status = "A" if path not in old else "D" if path not in new else "M"
                red("PATH_SCOPE", path, "%s 角色不得改此路径（%s）" % (role.decode(), status))
        if role == b"infra" and not approved and any(p == GATE_DIR or within(p, TRUSTED_SURFACE) for p in changed):
            red("TRUST_UNAPPROVED", branch, "改了受信文件，调用方未给放行开关")
    if role != b"infra":
        for path in TRUSTED:
            if old.get(path) != new.get(path):
                red("TRUSTED_DRIFT", path, "与基线不是同一对象（含原始模式）")
    return head, role


def format_record(kind, code, obj, msg, *, leading_lf=False):
    """构造严格不超过 MAX_RECORD_BYTES（PIPE_BUF）的完整单行记录，避免管道背压截断成残行。"""
    prefix = (b"\n" if leading_lf else b"") + (b"PRECHECK %s %s " % (kind, code.encode()))
    msg_bytes = msg.encode("utf-8")
    if len(msg_bytes) > 1024:
        msg_bytes = msg_bytes[:1021].decode("utf-8", "ignore").encode("utf-8") + b"..."
    suffix = b" " + msg_bytes + b"\n"
    obj = obj or b"-"
    budget = MAX_RECORD_BYTES - len(prefix) - len(suffix)
    parts, used, last = [], 0, len(obj) - 1
    for idx, c in enumerate(obj):
        tok = bytes([c]) if 0x21 <= c < 0x7F and c != 0x5C else b"\\x%02x" % c
        if (idx < last and used + len(tok) > budget - 3) or (idx == last and used + len(tok) > budget):
            parts.append(b"...")
            break
        parts.append(tok)
        used += len(tok)
    return prefix + b"".join(parts) + suffix


def emit(fd, kind, code, obj, msg, *, idle_timeout=None, deadline=None, leading_lf=False, commit_on_full_write=False):
    """构造完整单行记录（<= PIPE_BUF）并按无进展等待上限或总截止时间一次性原子写出；写不出或超时返回精确 OSError。"""
    if fd is None:
        return OSError(errno.EBADF, os.strerror(errno.EBADF))
    record = format_record(kind, code, obj, msg, leading_lf=leading_lf)
    if idle_timeout is not None or deadline is not None:
        if commit_on_full_write:
            try:
                written, err = _write_bounded(fd, record, idle_timeout=idle_timeout, deadline=deadline, single_write=True)
            except Exception as e:
                return OSError(errno.EIO, "%s: %s" % (type(e).__name__, e))
            if written == len(record):
                return None
            return err or OSError(errno.EIO, os.strerror(errno.EIO))
        return write_bounded_fd(fd, record, idle_timeout=idle_timeout, deadline=deadline)
    try:
        while record:
            record = record[os.write(fd, record):]
    except OSError as e:
        return e


def _terminate_cancelled(cancelled_sig):
    try:
        signal.signal(cancelled_sig, signal.SIG_DFL)
        signal.pthread_sigmask(signal.SIG_UNBLOCK, {cancelled_sig})
    except (AttributeError, OSError, ValueError):
        pass
    try:
        os.kill(os.getpid(), cancelled_sig)
    except OSError:
        pass
    # 若解除屏蔽或重新发信号失败导致进程未按原信号终止，按故障退 2，绝不隐式返回 None 退 0。
    emit(ERR_FD, b"FAULT", "GIT", b"cancel", "取消信号无法按原信号终止，按故障中止",
         idle_timeout=STDERR_FORWARD_TIMEOUT_SEC, leading_lf=STDERR_NEEDS_LF)
    return 2


def main(argv):
    global OUT_FD, ERR_FD, STDERR_NEEDS_LF, STDERR_FORWARD_WAIT_SPENT, STDERR_FORWARD_MUTED, _IN_CANCEL_CLEANUP
    OUT_FD, ERR_FD, STDERR_NEEDS_LF, STDERR_FORWARD_WAIT_SPENT, STDERR_FORWARD_MUTED, _IN_CANCEL_CLEANUP = (
        open_std_fd(1), open_std_fd(2), False, 0.0, False, False
    )
    reds, fault, head, role = set(), None, b"", None
    try:
        try:
            if sys.platform == "linux" and os.getpid() == 1:
                raise Fault("GIT", b"pid1", "拒绝以 Linux PID 1 运行预检（PID 1 内核忽略 SIG_DFL 取消信号），请经 init 或外壳启动")
            chld = getattr(signal, "SIGCHLD", None)
            if chld is not None:
                try:
                    if signal.getsignal(chld) == signal.SIG_IGN:
                        signal.signal(chld, signal.SIG_DFL)
                except (OSError, ValueError):
                    pass
            for sig in CANCEL_SIGNALS:
                try:
                    signal.signal(sig, _raise_cancel)
                    if hasattr(signal, "siginterrupt"):
                        signal.siginterrupt(sig, True)
                except (OSError, ValueError) as e:
                    raise Fault("GIT", b"cancel", "无法注册取消信号处理器（%s），拒绝启动 Git 子进程" % (getattr(e, "strerror", None) or e))
            if CANCEL_SIGNALS:
                if not hasattr(signal, "pthread_sigmask"):
                    raise Fault("GIT", b"cancel", "运行环境缺少 pthread_sigmask，无法确保取消信号可送达，拒绝启动 Git 子进程")
                try:
                    signal.pthread_sigmask(signal.SIG_UNBLOCK, CANCEL_SIGNALS)
                except OSError as e:
                    raise Fault("GIT", b"cancel", "无法解除取消信号屏蔽（%s），拒绝启动 Git 子进程" % (e.strerror or e))
            args = [os.fsencode(a) for a in argv[1:]]
            approved, args = (True, args[1:]) if args[:1] == [FLAG] else (False, args)
            if len(args) != 4 or any(not a or a.startswith(b"-") for a in args[:3]) or args[3].startswith(b"-"):
                raise Fault("USAGE", b"-", "用法：[%s] <仓库> <基线> <被审> <分支名>" % FLAG.decode())
            head, role = check(*args, approved, lambda code, obj, msg: reds.add((code, obj, msg)))
        except Fault as f:
            fault = f.args
        except Exception as e:  # 意外一律归入无法判定，不落成 1
            fault = ("INTERNAL", b"-", type(e).__name__)
        # 独立 CLI 进程在最终清理期间先屏蔽取消信号、清扫全部活跃子进程、排净屏蔽前已入队的 Python 取消回调并核验待决取消信号；
        # 活跃子进程清理完成后仍在屏蔽期内将取消信号交回内核 SIG_DFL 再解除屏蔽，随后写出判定结果：
        # 整个切换原子完成且无未屏蔽竞态窗口；若任一步失败则在写出任何绿行前即记为 GIT 故障并退 2；
        # 解除屏蔽后直至输出背压、返回退出码与 atexit/解释器关闭全程由内核 SIG_DFL 直接按原信号终止，绝不吞信号退 0。
        cleanup_fault = None
        block_ok = True
        if CANCEL_SIGNALS:
            try:
                signal.pthread_sigmask(signal.SIG_BLOCK, CANCEL_SIGNALS)
            except (AttributeError, OSError) as e:
                block_ok = False
                cleanup_fault = Fault("GIT", b"sigmask", "清理前屏蔽取消信号失败（%s）" % (getattr(e, "strerror", None) or e))
        try:
            cleanup_active_procs()
        except Fault as f:
            if cleanup_fault is None:
                cleanup_fault = f
        if CANCEL_SIGNALS:
            if block_ok:
                # 取消信号已屏蔽，不会再有新的 C 处理器触发；先排净屏蔽前已入队的 Python 取消回调。
                time.monotonic()
            if not hasattr(signal, "sigpending"):
                if cleanup_fault is None:
                    cleanup_fault = Fault("GIT", b"cancel", "运行环境缺少 sigpending，无法核验清理期取消信号")
            else:
                try:
                    pending = signal.sigpending() & set(CANCEL_SIGNALS)
                except OSError as e:
                    if cleanup_fault is None:
                        cleanup_fault = Fault("GIT", b"cancel", "核验清理期取消信号失败（%s）" % (e.strerror or e))
                else:
                    for sig in CANCEL_SIGNALS:
                        if sig in pending:
                            _IN_CANCEL_CLEANUP = True
                            raise CancelledBySignal(sig)
            if block_ok and not ACTIVE_PROCS:
                for sig in CANCEL_SIGNALS:
                    try:
                        signal.signal(sig, signal.SIG_DFL)
                    except (OSError, ValueError) as e:
                        if cleanup_fault is None:
                            cleanup_fault = Fault("GIT", b"cancel", "交回取消信号默认处置失败（%s）" % (getattr(e, "strerror", None) or e))
            try:
                signal.pthread_sigmask(signal.SIG_UNBLOCK, CANCEL_SIGNALS)
            except (AttributeError, OSError) as e:
                if cleanup_fault is None:
                    cleanup_fault = Fault("GIT", b"sigmask", "恢复取消信号可送达状态失败（%s）" % (getattr(e, "strerror", None) or e))
        if cleanup_fault is not None and fault is None:
            fault = cleanup_fault.args
        if reds:
            red_deadline = time.monotonic() + RED_EMIT_TOTAL_BUDGET_SEC
            for code, obj, msg in sorted(reds):
                if time.monotonic() >= red_deadline:
                    break
                if emit(OUT_FD, b"RED", code, obj, msg, idle_timeout=STDOUT_WRITE_TIMEOUT_SEC,
                        deadline=red_deadline) is not None:
                    break
        if fault is None and not reds:
            err = emit(OUT_FD, b"GREEN", "OK", head, "role=" + (role.decode() if role else "-"),
                       idle_timeout=STDOUT_WRITE_TIMEOUT_SEC, commit_on_full_write=True)
            if err is None:
                return 0
            fault = ("OUTPUT", b"stdout", "绿行写不出：%s" % (err.strerror or type(err).__name__))
        if fault:
            emit(ERR_FD, b"FAULT", *fault, idle_timeout=STDERR_FORWARD_TIMEOUT_SEC, leading_lf=STDERR_NEEDS_LF)
            return 2
        return 1
    except CancelledBySignal as c:
        _IN_CANCEL_CLEANUP = True
        if CANCEL_SIGNALS:
            try:
                signal.pthread_sigmask(signal.SIG_BLOCK, CANCEL_SIGNALS)
            except (AttributeError, OSError):
                pass
        try:
            cleanup_active_procs()
        except Fault:
            pass
        return _terminate_cancelled(c.signum)


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
