#!/usr/bin/env python3
"""runner/run.py 的自测：现造小 git 仓库，经新入口跑整条流水线，断言整次运行的退出码、红码集合与输出协议。

用法：selftest.py --packages <依赖目录> [--jobs N] [--only 子串] [--cases S1,E2,…] [--skip-corpus] [--discover]
      selftest.py --packages <依赖目录> --mutants [--jobs N] [--cases S1,U2,…]
- 骨架用例（S*、E*、H*、D*、A*）：见 README「自测」。每次运行都另核对输出协议（`protocol()`）。
- 单元自测（U1）：第 4 类豁免的判定函数，测试设施自建最小 Lean 包，不经过流水线；与流水线自测分开报数。
- 语料用例：`fixtures.tsv` 里每个标了期望的旧夹具。`--discover` 不断言实测结果是否符合表格，只报告观测结果；
  无法观测的夹具记为失败。
- `--mutants`：在临时副本里逐一改弱运行脚本或审计程序，每种弱化都必须让骨架自测失败；先断言未改弱的副本全过。
共享依赖目录只读使用：凡是要验证「依赖目录写不进」的用例都用临时目录里自建的假依赖目录（lite 基线，无依赖包）。
须先 `source scripts/fm_env.sh`，并整体包在 `flock <lean.lock> guard.sh` 里跑。"""
import errno
import fcntl
import hashlib
import json
import os
import signal
import socket
import stat
import re
import runpy
import shutil
import subprocess
import sys
import tempfile
import time
import unicodedata
import zlib
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
from pathlib import Path
from types import SimpleNamespace

HERE = os.path.dirname(os.path.abspath(__file__))
VERIFICATION = os.path.dirname(HERE)
FM = os.path.dirname(VERIFICATION)
RUN = os.path.join(HERE, "run.py")
ROOTS = ("Chan", "ChanTest", "ChanChallenge", "ChanDyn", "ChanExplore")
CONFIG_NAMES = ("lakefile.toml", "lake-manifest.json", "lean-toolchain")
CANARY = "FM_SELFTEST_CANARY"
GIT_ID = {"GIT_AUTHOR_NAME": "FM 自测", "GIT_AUTHOR_EMAIL": "fm-fixture@example.invalid",
          "GIT_COMMITTER_NAME": "FM 自测", "GIT_COMMITTER_EMAIL": "fm-fixture@example.invalid",
          "GIT_AUTHOR_DATE": "2026-11-26T00:00:00Z", "GIT_COMMITTER_DATE": "2026-11-26T00:00:00Z",
          "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1", "PATH": os.environ["PATH"]}
M = "module\n\npublic section\n\n"

DRIVER = r'''
import fcntl, importlib.util, json, os, re, resource, shutil, sys, tempfile
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("fm_run", sys.argv[1])
run = importlib.util.module_from_spec(spec)
spec.loader.exec_module(run)
mode, argv = sys.argv[2], sys.argv[3:]
orig = run.sandbox
PROBE = r"""
echo "NET:$(tail -n +3 /proc/net/dev | cut -d: -f1 | tr -d ' ' | sort | tr '\n' ,)"
echo "ENV:$(env | cut -d= -f1 | sort | tr '\n' ,)"
while [ $# -gt 0 ]; do
  case "$1" in
    see) test -e "$3" && echo "SEE:$2" ;;
    write) if (echo x > "$3") 2>/dev/null; then echo "WROTE:$2"; rm -f "$3"; fi ;;
  esac
  shift 3
done
"""
PROBE_PATHS = r"""
import os, socket, sys
for name, path in zip(("host", "repo", "git"), sys.argv[1:4]):
    try:
        os.stat(path)
        print(name, "visible")
    except OSError as e:
        print(name, e.errno)
with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as client:
    client.settimeout(2)
    try:
        client.connect(sys.argv[4])
        print("socket connected")
    except OSError as e:
        print("socket", e.errno)
"""

def probe(ctx, step, binds, env, cwd, premount):
    cfg = json.loads(os.environ["FM_SELFTEST_PROBE"])
    pkgs = ctx.audited + "/.lake/packages" if step == "build" else run.PACKAGE_MOUNT_ROOT
    args = ["see", "trusted", ctx.trusted_dir + "/verification/runner/run.py",
            "write", "src", ctx.audited + "/probe-src", "write", "lake", ctx.audited + "/.lake/probe-lake",
            "write", "packages", pkgs + "/probe-pkg", "write", "trusted", ctx.trusted_dir + "/probe-trusted"]
    p = orig(ctx, ["/bin/sh", "-c", PROBE, "probe", *args], binds, env, cwd, 60, "PROBE", "probe", premount=premount)
    paths = orig(ctx, ["/usr/bin/python3", "-I", "-c", PROBE_PATHS,
                       *(cfg[key] for key in ("host", "repo", "git", "socket"))],
                 binds, env, cwd, 60, "PROBE", "probe-paths", premount=premount)
    p.check_returncode()
    paths.check_returncode()
    with open(cfg["out"], "a") as f:
        f.write(json.dumps({"step": step, "lines": p.stdout.decode().splitlines(),
                            "paths": dict(line.split() for line in paths.stdout.decode().splitlines())}) + "\n")

def patched(ctx, cmd, binds, env, cwd, *a, **k):
    build = cmd[2:3] == ["/fm_step6.py"]
    premount = k.get("premount")
    auditor_build = cmd[1:] == ["build"] and cmd[0] == os.path.join(getattr(ctx, "prefix", ""), "bin", "lake")
    if mode == "auditor-build-isolation" and auditor_build:
        script = """
import os, sys
from pathlib import Path
for path in sys.argv[1:]:
    assert not os.path.lexists(path), path
assert not os.statvfs(os.getcwd()).f_flag & os.ST_RDONLY
assert os.statvfs("/").f_flag & os.ST_RDONLY
assert os.statvfs("/tmp").f_flag & os.ST_RDONLY
assert os.statvfs(os.environ["PATH"].split(":")[0]).f_flag & os.ST_RDONLY
assert {line.split(":")[0].strip() for line in Path("/proc/net/dev").read_text().splitlines()[2:]} == {"lo"}
assert Path(os.environ["TMPDIR"]).parent == Path.cwd()
print("auditor-build-isolated")
"""
        trusted_runner = os.path.join(ctx.trusted_dir, "verification", "runner", "run.py")
        isolation = orig(ctx, ["/usr/bin/python3", "-I", "-c", script, *ctx.repo_paths, ctx.packages,
                               ctx.audited, trusted_runner], binds, env, cwd, 10, "PROBE", None)
        if isolation.returncode or isolation.stdout != b"auditor-build-isolated\n":
            raise run.Fault("PROBE", "auditor", "第 3 步构建的实际挂载或网络命名空间不符合约束")
        run.log("auditor-build-isolation", bytes(isolation.stdout))
    if mode == "git-limit-host" and cwd == run.PACKAGE_GIT_ROOT:
        options = [os.fsdecode(x) for x in cmd]
        with open(os.environ["FM_SELFTEST_GIT_TRACE"], "a") as f:
            f.write("package-" + next(x for x in options if x in
                                      {"rev-parse", "cat-file", "ls-tree", "ls-files", "diff-index", "status"}) + "\n")
    def build_with(script, *args):
        return orig(ctx, [*cmd[:-3], "/usr/bin/python3", "-I", "-c", script, *args], binds, env, cwd, *a, **k)

    command = cmd[1] if cmd[0] == getattr(ctx, "auditor", None) else ""
    lake_cache = cmd[3] if cmd[1:3] == ["--no-build", "--no-cache"] else ""
    stage = "build" if build else command or ("cache-" + lake_cache if lake_cache else "")
    if mode in ("package-view", "nested-cache-view", "foreign-owner", "package-git-stub") and stage in (
            "env", "cache-env", "cache-query", "shape-plan", "shape-closure", "shape", "build"):
        root = (ctx.audited + "/.lake/packages" if build else
                run.CACHE_PACKAGES_DIR if lake_cache else run.PACKAGE_MOUNT_ROOT)
        script = """
import json, os, stat, subprocess, sys
from pathlib import Path
root, host, rev, url, mode, stage, active, fixture = sys.argv[1:]
assert os.listdir(root) == ["batteries"]
assert not os.path.exists(host) and not os.path.exists(root + "/unlisted_secret/token.txt")
pkg = root + "/batteries"
git = pkg + "/.git"
assert sorted(os.listdir(git)) == ["HEAD", "config", "index", "objects", "refs"]
assert os.statvfs(root).f_flag & os.ST_RDONLY and os.statvfs(pkg).f_flag & os.ST_RDONLY
git_cmd = ["git", "-C", pkg]
sha256 = len(rev) == 64
expected = [f"core.repositoryformatversion={int(sha256)}", "core.filemode=true", "core.bare=false",
            "core.checkstat=minimal", "remote.origin.url=" + url]
if sha256:
    expected.append("extensions.objectformat=sha256")
assert subprocess.check_output([*git_cmd, "config", "--local", "--list"]).decode().splitlines() == expected
assert open(git + "/HEAD").read().splitlines() == [rev]
assert subprocess.check_output(["git", "-C", pkg, "cat-file", "-t", rev]).splitlines() == [b"commit"]
lakefile = os.path.join(active, "lakefile.toml")
assert subprocess.check_output([*git_cmd, "ls-files", lakefile]).splitlines() == [os.fsencode(lakefile)]
subprocess.run([*git_cmd, "diff-index", "--quiet", "HEAD", "--"], check=True)
if mode == "package-git-stub":
    gitdir = Path(git)
    objects, missing, paths = json.loads(fixture)
    assert (gitdir / "index").read_bytes()[:8] == b"DIRC" + (2).to_bytes(4, "big")
    assert not list(gitdir.glob("sharedindex.*"))
    assert sorted(subprocess.check_output([*git_cmd, "ls-files", "-z"]).decode().split("\\0")[:-1]) == paths
    for path in [gitdir, *gitdir.rglob("*")]:
        assert stat.S_IMODE(path.stat().st_mode) == (0o555 if path.is_dir() else 0o444)
    actual = subprocess.check_output([*git_cmd, "cat-file", "--batch-all-objects",
                                      "--batch-check=%(objectname) %(objecttype)"])
    assert actual.decode().splitlines() == objects
    for oid in missing:
        try:
            (gitdir / "objects" / oid[:2] / oid[2:]).stat()
        except FileNotFoundError:
            pass
        else:
            raise AssertionError("unexpected loose object: " + oid)
config = os.environ["HOME"] + "/.gitconfig"
assert subprocess.check_output(["git", "config", "--global", "--get-all", "safe.directory"]).splitlines() == [os.fsencode(pkg)]
assert os.statvfs(config).f_flag & os.ST_RDONLY
if mode == "package-view":
    for rel in ("Ignored.lean", "Batteries/hidden.txt", "Batteries/nested/junk/secret.txt"):
        try:
            os.lstat(pkg + "/" + rel)
        except FileNotFoundError:
            pass
        else:
            raise AssertionError("untracked entry visible: " + rel)
    assert os.path.isfile(pkg + "/Batteries/nested/Keep.txt")
if mode in ("package-view", "nested-cache-view"):
    cache = os.path.join(pkg, active, ".lake")
    for rel in (".lake/packages",
                os.path.join(active, ".lake/packages"),
                ".lake/packages/nested/.git/config",
                os.path.join(active, ".lake/packages/nested/.git/config"),
                os.path.join(active, ".lake/build/ir/fm-fixture/.git/config"),
                os.path.join(active, ".lake/build/fm-metadata/.git"),
                os.path.join(active, ".lake/unrelated.txt")):
        try:
            os.stat(os.path.join(pkg, rel))
        except FileNotFoundError:
            pass
        else:
            raise AssertionError("excluded cache entry is visible: " + rel)
    if active:
        assert not os.path.lexists(pkg + "/.lake")
    assert os.path.isfile(cache + "/build/ir/fm-fixture/keep")
if mode == "foreign-owner" and stage != "build":
    # 跟踪文件仍属于发布者；对象库由运行器创建，不再从发布者处挂载。
    assert os.stat(os.path.join(pkg, lakefile)).st_uid != os.geteuid()
    assert os.stat(git + "/objects").st_uid == os.geteuid()
"""
        rev, subdir, _, url = ctx.manifest_packages["batteries"]
        result = orig(ctx, ["/usr/bin/python3", "-I", "-c", script, root, ctx.packages, rev.decode(), url,
                            mode, stage, subdir or "", os.environ.get("FM_SELFTEST_PACKAGE_OBJECTS", "")],
                      binds, env, cwd, 15, "PROBE", "package-view", premount=premount)
        if result.returncode:
            raise run.Fault("PROBE", root, "依赖白名单、只读挂载或 Git 占位仓校验失败")
        run.emit(2, "LOG", "package-view", stage)
    if mode == "extra-deep-dir" and build:
        script = """
import os, subprocess, sys
subprocess.run(sys.argv[1:], check=True)
os.mkdir(".lake/stray-dir")
os.chdir(".lake/stray-dir")
parts = ["d" * 240] * 18
for part in parts:
    os.mkdir(part)
    os.chdir(part)
assert len("/".join(parts)) > 4096
"""
        return build_with(script, *cmd[-3:])
    if mode == "package-sidecar" and cwd == "/fm_hash":
        # 直接观察 Lean 计算前的瞬时挂载和宿主暂存内容，不能只看结束后的清理结果。
        staged = [src for kind, src, dst in binds if kind == "--ro-bind" and dst == "/fm_hash/Check.lean"]
        inputs = [(kind, src, dst) for kind, src, dst in binds if re.fullmatch(r"/fm_hash/[0-9]+", dst)]
        if (len(staged) != 1 or os.listdir(os.path.dirname(staged[0])) != ["Check.lean"] or
                len(inputs) != len(cmd[3:]) or
                not all(kind == "--ro-bind" and src.startswith(ctx.packages + "/") and
                        os.path.isfile(src) and not os.path.islink(src) for kind, src, _ in inputs)):
            raise run.Fault("PROBE", "hash-input", "待核验基文件没有直接只读挂载或被复制到宿主暂存目录")
        run.emit(2, "LOG", "package-sidecar", "zero-copy")
    if mode == "package-sidecar" and stage in ("cache-query", "shape", "build", "env"):
        root = (ctx.audited + "/.lake/packages" if build else
                run.CACHE_PACKAGES_DIR if lake_cache else run.PACKAGE_MOUNT_ROOT)
        script = """
import json, os, stat, sys
from pathlib import Path
pkg = Path(sys.argv[1], "batteries")
hashes, absent = json.loads(sys.argv[2])
for base, expected in hashes.items():
    sidecar = pkg / (base + ".hash")
    assert sidecar.read_bytes() == expected.encode("ascii")
    st = sidecar.lstat()
    assert stat.S_ISREG(st.st_mode) and stat.S_IMODE(st.st_mode) == 0o444
    assert st.st_mtime_ns >= (pkg / base).stat().st_mtime_ns
    assert os.statvfs(sidecar).f_flag & os.ST_RDONLY
for rel in absent:
    try:
        (pkg / rel).lstat()
    except FileNotFoundError:
        pass
    else:
        raise AssertionError("untracked entry visible: " + rel)
assert (pkg / "tracked.hash").read_bytes() == b"tracked sentinel"
"""
        result = orig(ctx, ["/usr/bin/python3", "-I", "-c", script, root, os.environ["FM_SELFTEST_SIDECARS"]],
                      binds, env, cwd, 15, "PROBE", "package-sidecar", premount=premount)
        if result.returncode:
            raise run.Fault("PROBE", root, "依赖 .hash 合成或物理遮蔽校验失败")
        run.emit(2, "LOG", "package-sidecar", stage)
    if mode == "foreign-owner" and cwd == run.PACKAGE_GIT_ROOT and cmd[0] != "/usr/bin/python3":
        script = """
import os, subprocess, sys
assert os.stat(sys.argv[1]).st_uid != os.geteuid()
p = subprocess.run(["git", "-C", sys.argv[1], "rev-parse", "HEAD"], capture_output=True)
assert p.returncode != 0 and b"dubious ownership" in p.stderr
"""
        result = orig(ctx, ["/usr/bin/python3", "-I", "-c", script, cwd], binds, env, cwd, 15,
                      "PROBE", "foreign-owner")
        if result.returncode:
            raise run.Fault("PROBE", cwd, "Git 未观察到异 UID 只读缓存")
        run.emit(2, "LOG", "package-view", "fetch")
    if mode.startswith("snapshot:"):
        phase, kind = mode.split(":")[1:]
        if stage == phase:
            result = orig(ctx, cmd, binds, env, cwd, *a, **k)
            if kind == "lock":
                fd = os.open(ctx.packages, os.O_RDONLY | os.O_DIRECTORY)
                try:
                    try:
                        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    except BlockingIOError:
                        run.emit(2, "LOG", "snapshot", phase + " LOCK_SH")
                    else:
                        raise run.Fault("PROBE", ctx.packages, "阶段运行期间未保留 LOCK_SH")
                finally:
                    os.close(fd)
            elif not getattr(ctx, "snapshot_test_mutated", False):
                ctx.snapshot_test_mutated = True
                pkg = os.path.join(ctx.packages, "batteries")
                if kind == "directory":
                    displaced = pkg + "-original"
                    os.rename(pkg, displaced)
                    os.mkdir(pkg)
                    # 仅换包目录 inode，保留文件 inode、路径和摘要，单独检验目录身份守卫。
                    for entry in os.listdir(displaced):
                        os.rename(os.path.join(displaced, entry), os.path.join(pkg, entry))
                elif kind == "dirlink":
                    path = os.environ["FM_SELFTEST_PINNED"]
                    os.unlink(path)
                    os.symlink("alternate", path)
                else:
                    path = os.environ["FM_SELFTEST_PINNED"]
                    old = os.stat(path)
                    data = run.read(path)
                    with open(path, "wb") as f:
                        f.write(data[:-1] + bytes([data[-1] ^ 1]))
                    os.utime(path, ns=(old.st_atime_ns, old.st_mtime_ns))
                    assert run.file_stamp(os.stat(path)) == run.file_stamp(old)
                run.emit(2, "LOG", "snapshot", phase + " changed " + kind)
            return result
    if mode in ("unverified-toolchain", "verified-wrong-path", "verified-missing") and command == "shape":
        if mode == "verified-missing":
            return orig(ctx, cmd, binds, {**env, "LEAN_PATH": ""}, cwd, *a, **k)
        prefix = ctx.prefix
        fake = os.path.join(ctx.workdir, "test-sysroot")
        original = os.path.join(prefix, "lib", "lean")
        lib = os.path.join(fake, "lib", "lean")
        roots = [n for n in os.listdir(original) if n.partition(".")[0] in run.TOOLCHAIN_ROOTS]
        if not os.path.exists(fake):
            os.makedirs(lib)
            for name in roots:
                target = os.path.join(lib, name)
                if os.path.isdir(os.path.join(original, name)):
                    os.mkdir(target)
                else:
                    open(target, "wb").close()
            shutil.copytree(os.environ["FM_SELFTEST_FOREIGN_LIB"], os.path.join(lib, "Batteries"))
        # 保留完整工具链闭包在 LEAN_SYSROOT 内，避免先撞到无关的工具链链接检查。
        mounts = [("--ro-bind", os.path.join(original, name), os.path.join(lib, name)) for name in roots]
        return orig(ctx, cmd, [*binds, ("--ro-bind", fake, fake), *mounts],
                    {**env, "LEAN_SYSROOT": fake, "LEAN_PATH": ""}, cwd, *a, **k)
    if mode.startswith("cache-batches"):
        if cmd[1:4] == ["--no-build", "--no-cache", "env"]:
            run.emit(2, "LOG", "cache-batches", f"env {a[0]:.9f}")
        if cmd[1:4] == ["--no-build", "--no-cache", "query"]:
            run.emit(2, "LOG", "cache-batches", f"query {a[0]:.9f} {len(cmd[4:])}")
            result = orig(ctx, cmd, binds, env, cwd, *a, **k)
            if not result.returncode and mode.endswith(":wrong-file"):
                result.stdout = bytes(result.stdout).replace(b"/R20A.olean", b"/R20B.olean")
            elif not result.returncode and mode.endswith(":extra-line"):
                result.stdout = bytes(result.stdout) * 2
            return result
        if cmd[0] == getattr(ctx, "auditor", None) and cmd[1] == "shape":
            run.emit(2, "LOG", "cache-batches", f"shape {a[0]:.9f}")
    if mode == "closure-query" and lake_cache == "query":
        run.emit(2, "LOG", "closure-query", " ".join(cmd[4:]))
        result = orig(ctx, cmd, binds, env, cwd, *a, **k)
        if not result.returncode:
            result.stdout = bytes(result.stdout).replace(b"/Transitive.olean", b"/R19Fixture.olean")
        return result
    if mode == "closure-unverified" and command == "shape":
        manifest = cmd[cmd.index("--verified") + 1]
        with open(manifest) as f:
            data = json.load(f)
        data.pop("Batteries.Transitive", None)
        os.chmod(manifest, 0o600)
        with open(manifest, "w") as f:
            json.dump(data, f)
    if mode == "cache-post-header" and command == "shape-closure":
        result = orig(ctx, cmd, binds, env, cwd, *a, **k)
        if result.returncode == 0:
            path = os.environ["FM_SELFTEST_PINNED"]
            with open(path, "r+b") as f:
                lead = f.read(1)
                f.seek(0)
                f.write(bytes([lead[0] ^ 1]))
        return result
    if mode in ("cache-witness", "cache-layout", "cache-post-header"):
        if cmd[1:4] in (["--no-build", "--no-cache", "env"], ["--no-build", "--no-cache", "query"]):
            script = """
import os, sys
from pathlib import Path
assert sorted(os.listdir()) == [".lake", "lake-manifest.json", "lakefile.toml", "lean-toolchain"]
assert not os.path.exists(sys.argv[1]) and not os.path.exists(sys.argv[2])
assert not os.statvfs(".lake").f_flag & os.ST_RDONLY
assert os.statvfs(".lake/packages").f_flag & os.ST_RDONLY
assert os.statvfs(".").f_flag & os.ST_RDONLY
"""
            test = orig(ctx, ["/usr/bin/python3", "-I", "-c", script, ctx.audited, ctx.trusted_dir],
                        binds, env, cwd, 10, "PROBE", "shape-cache-mounts")
            if test.returncode:
                raise run.Fault("PROBE", cwd, "预编译核验沙箱的实际可见面或权限错误")
            phase = "解析" if cmd[3] == "env" else "验证"
            run.emit(2, "LOG", "cache-witness", phase + " Lake 挂载")
        elif cmd[0] == getattr(ctx, "auditor", None) and cmd[1] == "shape":
            run.emit(2, "LOG", "cache-witness", "启动形状审计")
            if mode == "cache-layout":
                run.emit(2, "LOG", "cache-layout", env["LEAN_PATH"])
    if mode in ("limits", "limits-host") and not auditor_build:
        wanted = ((resource.RLIMIT_AS, 64 * 1024**3), (resource.RLIMIT_NPROC, 1024),
                  (resource.RLIMIT_FSIZE, 64 * 1024**2))
        expected = []
        for kind, ceiling in wanted:
            soft, hard = resource.getrlimit(kind)
            hard_limit = ceiling if hard == resource.RLIM_INFINITY else min(hard, ceiling)
            if mode == "limits-host" and kind == resource.RLIMIT_FSIZE:
                low = min(8 * 1024**2, hard_limit)
                soft = low if soft == resource.RLIM_INFINITY else min(soft, low)
                resource.setrlimit(kind, (soft, hard))
            soft_limit = hard_limit if soft == resource.RLIM_INFINITY else min(soft, hard_limit)
            expected.append((kind, (soft_limit, hard_limit)))
        script = "import resource; print([resource.getrlimit(k) for k in %r])" % [k for k, _ in wanted]
        observed = orig(ctx, ["/usr/bin/python3", "-I", "-c", script], binds, env, cwd, 10, "SANDBOX", "limits", premount=premount)
        value = [pair for _, pair in expected]
        if observed.returncode or observed.stdout.strip().decode() != repr(value):
            raise run.Fault("PROBE", "limits", "内核限额实测不符：" + str(observed.stdout))
        run.emit(2, "LOG", "limits", ("lake" if build else cmd[1]) + ": " + repr(value))
    if mode in ("prlimit-missing", "prlimit-failed") and not auditor_build:
        # 只改变第 4 步起的沙箱启动；宿主 Git 也用 prlimit，须正常跑过。
        if mode == "prlimit-missing":
            run.PRLIMIT = b"/no-such-fm-prlimit"
        else:
            real_limit = run.kernel_limit
            run.kernel_limit = lambda option, *args: b"--invalid-limit" if option == b"as" else real_limit(option, *args)
    if mode == "mount-limits" and (build or cmd[0] == getattr(ctx, "auditor", None)):
        script = """
import errno, os, sys, tempfile
stage = sys.argv[1]
for p in (("/", "/dev", "/proc", "/dev/pts", "/tmp", "/dev/shm") +
          ((".lake",) if stage == "build" else ())):
    vfs = os.statvfs(p)
    if p == "/proc":
        # procfs 对尝试创建的任意文件都返回 ENOENT，以挂载标志确认是否只读。
        error = errno.EROFS if vfs.f_flag & os.ST_RDONLY else 0
    else:
        try:
            with tempfile.NamedTemporaryFile(dir=p):
                pass
        except OSError as e:
            error = e.errno
        else:
            error = 0
    print("MOUNT", stage, p, error, vfs.f_blocks * vfs.f_frsize, flush=True)
with open("/dev/null", "wb") as f:
    f.write(b"writable")
print("MOUNT", stage, "/dev/null", 0, 0, flush=True)
if stage == "build":
    os.execlp("lake", "lake", "build", "--wfail")
"""
        if build:
            return build_with(script, "build")
        p = orig(ctx, ["/usr/bin/python3", "-I", "-c", script, cmd[1]], binds, env, cwd, 10, "PROBE", "mount-limits")
        if p.returncode:
            raise run.Fault("PROBE", "mount-limits", "沙箱挂载探针退出 %d" % p.returncode)
        run.log("mount-limits", bytes(p.stdout))
    if mode == "kernel-inodes" and build:
        # 同一启动链及挂载，不运行辅助器或它的 watch；只在封闭 tmpfs 创建有界数量的空文件。
        script = """
import errno, os, sys
for path, cap in (("/tmp", int(sys.argv[1])), (".lake", int(sys.argv[2]))):
    before = os.statvfs(path)
    for i in range(cap + 1):
        try:
            open(f"{path}/fm-quota-{i}", "x").close()
        except OSError as exc:
            after = os.statvfs(path)
            if exc.errno != errno.ENOSPC or i != before.f_ffree or after.f_ffree != 0 or not after.f_bavail:
                raise
            print(f"INODE_ENOSPC {path} cap={before.f_files} created={i} bytes_available={after.f_bavail > 0}")
            break
    else:
        sys.exit(f"{path} 未在 inode 限额处返回 ENOSPC")
"""
        p = orig(ctx, ["/usr/bin/python3", "-I", "-c", script, str(run.TMPFS_MAX_INODES),
                       str(run.BUILD_LAKE_MAX_INODES)], binds, env, cwd, 15, "PROBE", "kernel-inodes",
                 premount=premount)
        if p.returncode:
            raise run.Fault("PROBE", "kernel-inodes", "内核 inode 限额实测失败")
        run.log("kernel-inodes", bytes(p.stdout))
    if mode in ("lake-hidden", "lake-wrong-pin") and build:
        # 只替换构建沙箱的工具链，宿主解析和受信审计器构建仍用实际钉选版。
        real_prefix = ctx.prefix
        fake_prefix = tempfile.mkdtemp(prefix="probe-toolchain-", dir=os.path.dirname(ctx.workdir))
        bin_dir = fake_prefix + "/bin"
        target = os.path.join(ctx.workdir, "host-lake")
        os.makedirs(bin_dir)
        os.mkdir(fake_prefix + "/lib")
        os.symlink(real_prefix + "/bin/lean", bin_dir + "/lean")
        if mode == "lake-hidden":
            os.symlink(real_prefix + "/bin/lake", target)
            os.symlink(target, bin_dir + "/lake")
            import subprocess
            subprocess.run([bin_dir + "/lake", "--version"], stdout=subprocess.PIPE, check=True)
            run.emit(2, "LOG", "selftest", "Lake 在宿主可启动")
        else:
            with open(bin_dir + "/lake", "w") as f:
                f.write("#!/bin/sh\nprintf '%s\\n' 'Lake version 1 (Lean version " + ctx.toolchain_version + "0)'\n")
            os.chmod(bin_dir + "/lake", 0o755)
        argv = list(cmd)
        argv[8] = bin_dir
        argv[-3] = bin_dir + "/lake"
        ctx.prefix = fake_prefix
        try:
            return orig(ctx, argv, [*binds, *run.toolchain_binds(real_prefix)], env, cwd, *a, **k)
        finally:
            ctx.prefix = real_prefix
            shutil.rmtree(fake_prefix)
    if mode == "build-prlimit-exit-1" and build:
        # 版本探针使用正常参数；实际构建用同一个 prlimit，但让它在 exec 前退出 1。
        helper = next(parts[1] for parts in binds if parts[0] == "--ro-bind" and parts[-1] == "/fm_step6.py")
        with open(helper, encoding="utf-8") as f:
            text = f.read()
        anchor = "        near = watch(fd)\n"
        assert text.count(anchor) == 1
        os.chmod(helper, 0o644)
        with open(helper, "w", encoding="utf-8") as f:
            f.write(text.replace(anchor, anchor + '        prlimit.insert(-1, "--invalid-limit")\n'))
        os.chmod(helper, 0o444)
        return build_with("print('R15 build command ran', flush=True)")
    if mode == "lake-exec-missing" and build:
        return orig(ctx, [*cmd[:-3], "/no-such-fm-lake"], binds, env, cwd, *a, **k)
    if mode == "lake-check-fds" and build:
        return build_with("""
import os
for entry in os.listdir("/proc/self/fd"):
    fd = int(entry)
    if fd < 3:
        continue
    try:
        os.fstat(fd)
    except OSError:
        continue
    print("R15 launch fd leaked", flush=True)
    raise SystemExit(99)
print("R15 no launch fd inherited", flush=True)
raise SystemExit(42)
""")
    if mode.startswith("lake-exit-") and build:
        return build_with("import sys; sys.exit(int(sys.argv[1]))", mode.removeprefix("lake-exit-"))
    if mode == "helper-protected" and build:
        # 断言真实内核权限；只打开本测试的空导出管道，成功时也立即关闭，不传输数据。
        script = """
import ctypes, errno, os
parent = os.getppid()
try:
    fd = os.open(f"/proc/{parent}/fd/1", os.O_WRONLY | os.O_NONBLOCK)
except OSError as exc:
    print("EXPORT_FD_ERRNO=%d" % exc.errno, flush=True)
else:
    os.close(fd)
    print("EXPORT_FD_OPENED", flush=True)
libc = ctypes.CDLL(None, use_errno=True)
# PTRACE_SEIZE 不停止目标；只检查返回码，不读取或改写进程。
result = libc.ptrace(0x4206, parent, None, None)
print("PTRACE=%d ERRNO=%d" % (result, ctypes.get_errno()), flush=True)
print("CHILD_FDS=%r" % sorted(os.listdir("/proc/self/fd")), flush=True)
os.execlp("lake", "lake", "build", "--wfail")
"""
        return build_with(script)
    if mode in ("proc-rss", "proc-threads") and build:
        child = """import sys, threading, time
memory = bytearray(24 * 1024**2) if sys.argv[1] == "proc-rss" else None
if memory is None:
    for _ in range(8):
        threading.Thread(target=time.sleep, args=(4,), daemon=True).start()
print("descendant-ready", flush=True)
time.sleep(1.5)
open(".lake/descendant-survived", "w").close()
"""
        script = ("import subprocess, sys\nchild = %r\n" % child +
                  "workers = [subprocess.Popen([sys.executable, '-I', '-c', child, sys.argv[1]]) for _ in range(3)]\n"
                  "for worker in workers: worker.wait()\n")
        # 收紧的测试额度只用于受测构建，不能提前误杀头部或形状审计器。
        if mode == "proc-rss":
            run.SANDBOX_MAX_RSS_BYTES = 64 * 1024**2
        else:
            run.SANDBOX_MAX_PROCS = 16
        return build_with(script, mode)
    if mode in ("manifest", "manifest-large") and cmd[0] == getattr(ctx, "auditor", None):
        suffix = ["--derived", ctx.certificate] if cmd[1] == "env" else []
        if cmd[1] == "shape":
            shared = os.path.join(ctx.trusted_dir, "shape-verified.json")
            suffix = ["--verified", shared]
            if os.stat(shared).st_mode & 0o222 or json.loads(run.read(shared)) != {}:
                raise run.Fault("PROBE", "manifest", "工具链闭包专用分组预期共享空核验表")
        path = cmd[-1]
        if len(cmd) != 4 + len(suffix) or cmd[2:-1] != [*suffix, "--manifest"] or \
                os.path.dirname(path) != ctx.trusted_dir or os.stat(path).st_mode & 0o222 or \
                ("--ro-bind", ctx.trusted_dir, ctx.trusted_dir) not in binds:
            raise run.Fault("PROBE", "manifest", "审计命令未使用只读清单或 argv 不是常数长度")
        value = json.loads(run.read(path))
        expected = {"headers": list(zip(ctx.modules, ctx.content)), "shape-plan": list(zip(ctx.modules, ctx.content)),
                    "shape-closure": {"libs": [], "caches": []},
                    "env": ctx.modules}
        if cmd[1] != "shape" and value != json.loads(json.dumps(expected[cmd[1]])):
            raise run.Fault("PROBE", "manifest", "清单没有涵盖全部模块")
        if mode == "manifest-large" and sum(len(x) + 1 for row in value for x in row) <= os.sysconf("SC_ARG_MAX"):
            raise run.Fault("PROBE", "manifest", "大清单没有超过 ARG_MAX")
        if mode == "manifest":
            malformed = {"headers": '[["Mod", "Path", "extra"]]', "shape-plan": '[["Mod", 7]]',
                         "shape-closure": '{"libs":[],"caches":[false]}',
                         "shape": '{"libs":[],"files":[],"extra":[]}', "env": '["Mod", false]'}
            bad = path + ".bad"
            run.write_files(ctx.trusted_dir, [(os.path.basename(bad), malformed[cmd[1]].encode())])
            invalid_argv = [[*cmd[:-1], bad]]
            if cmd[1] == "shape":
                bad_shared = shared + ".bad"
                # 多个分组会共用同一只读核验表；只在第一次创建畸形对照。
                if not os.path.exists(bad_shared):
                    run.write_files(ctx.trusted_dir, [(os.path.basename(bad_shared), b'{"Init":false}')])
                invalid_argv.append([*cmd[:3], bad_shared, *cmd[4:]])
            for bad_cmd in invalid_argv:
                invalid = orig(ctx, bad_cmd, binds, env, cwd, *a, **k)
                if invalid.returncode != 2 or invalid.stdout:
                    raise run.Fault("PROBE", "manifest", "畸形清单没有退 2：" + cmd[1])
        run.emit(2, "LOG", "selftest", cmd[1] + " manifest argv=" + str(len(cmd)))
    if mode == "build-output-limit" and build:
        return build_with("import os,time; print('short line', flush=True); os.write(1,b'x'*1048576); time.sleep(8)")
    if mode == "build-signal" and build:
        return build_with("import os,signal; os.kill(os.getpid(), signal.SIGKILL)")
    if mode == "timeout" and build:
        return build_with("""
import time
with open(".lake/tick", "ab", buffering=0) as f:
    f.write(b"t\\n")
    print("BUILD_TICK", flush=True)
    while True:
        time.sleep(0.2)
        f.write(b"t\\n")
""", cwd)
    if mode.startswith("disk-") and not mode.startswith("disk-watch-") and build:
        script = """
import errno, os, resource, sys, time
vfs = os.statvfs("/tmp")
print("TMP_BYTES=%d FSIZE=%d/%d NOFILE=%d/%d" % (vfs.f_blocks * vfs.f_frsize,
      *resource.getrlimit(resource.RLIMIT_FSIZE), *resource.getrlimit(resource.RLIMIT_NOFILE)), flush=True)
mode = sys.argv[1]
if mode == "disk-tmp-inodes":
    for i in range(4128):
        open("/tmp/fm-quota-%d" % i, "w").close()
    time.sleep(1)
elif mode == "disk-unlinked":
    # 只写受测 tmpfs，测试最多尝试 64 KiB；保留句柄供巡检观察内核占用。
    with open(".lake/local-quota-probe", "wb", buffering=0) as handle:
        os.unlink(handle.name)
        try:
            for _ in range(16):
                handle.write(b"x" * 4096)
        except OSError as exc:
            if exc.errno != errno.ENOSPC:
                raise
            print("UNLINKED_ENOSPC", flush=True)
            time.sleep(3)
            sys.exit(1)
elif mode in ("disk-clean-inodes", "disk-clean-bytes", "disk-near-inodes"):
    near = mode == "disk-near-inodes"
    before = os.statvfs(".lake")
    failure = None
    try:
        if mode == "disk-clean-bytes":
            with open(".lake/fm-quota", "wb", buffering=0) as handle:
                for _ in range(64):
                    handle.write(b"x" * 4096)
        else:
            for i in range(before.f_ffree + (-1 if near else 1)):
                open(f".lake/fm-quota-{i}", "x").close()
    except OSError as exc:
        assert exc.errno == errno.ENOSPC, exc
        failure = exc
    exhausted = os.statvfs(".lake")
    assert (exhausted.f_ffree == (1 if near else 0) and exhausted.f_bavail > 0
            if mode != "disk-clean-bytes" else exhausted.f_bavail == 0 and exhausted.f_ffree > 0)
    assert (failure is None) == near
    if near:
        time.sleep(1)  # 只让巡检看到 inode 余量，无 ENOSPC 诊断可供判定。
    for name in os.listdir(".lake"):
        if name.startswith("fm-quota"):
            os.unlink(".lake/" + name)
    after = os.statvfs(".lake")
    assert (before.f_bavail, before.f_ffree) == (after.f_bavail, after.f_ffree)
    print(f"QUOTA_RECOVERED {mode}", flush=True)
    if failure is not None:
        print(failure, file=sys.stderr, flush=True)
    sys.exit(1)
else:
    for i in range(32):
        with open(".lake/quota-%d" % i, "wb") as f:
            if mode == "disk-bytes":
                f.truncate(8192)
        time.sleep(0.02)
    time.sleep(6)
"""
        return build_with(script, mode)
    if mode.startswith("audit-output-") and cmd[0] == getattr(ctx, "auditor", None) and cmd[1] == "env":
        fd = "1" if mode == "audit-output-stdout" else "2"
        # 只压低第 7 步的输出限额；第 5 步闭包枚举的正常结果会超过 8 KiB。
        if fd == "1":
            run.STDOUT_LIMIT = 8192
        else:
            run.STDERR_LIMIT = 8192
        script = "printf 'diagnostic line\\n' >&2; sleep 0.05; head -c 32768 /dev/zero >&" + fd + "; sleep 6"
        return orig(ctx, ["/bin/sh", "-c", script], binds, env, cwd, *a, **k)
    if mode == "probe" and (build or cmd[0] == getattr(ctx, "auditor", None) and
                            cmd[1] in ("env", "shape")):
        probe(ctx, "build" if build else cmd[1], binds, env, cwd, premount)
    if mode.startswith("sig-") and cmd[0] == getattr(ctx, "auditor", None) and cmd[1] == mode[4:]:
        return orig(ctx, ["/bin/sh", "-c", "kill -KILL $$"], binds, env, cwd, *a, **k)
    if build and mode == "build-module-limit":
        raise run.Fault("PROBE", "build", "模块已超限仍启动了沙箱")
    if cmd[0] == getattr(ctx, "auditor", None) and cmd[1] == "env":
        if mode == "candidate-lock-limit":
            raise run.Fault("PROBE", "env", "候选锁已超限仍启动了审计器")
        if mode.startswith("lock-red-budget:"):
            from types import SimpleNamespace
            shared = mode.endswith("-shared")
            rows = [["finding", "3", "formal_math/Chan.lean", "x", "ENV_TEST", "缠" * 500]] if shared else []
            rows.append(["result", "env", "red" if shared else "green", len(ctx.modules)])
            return SimpleNamespace(stdout=b"".join(json.dumps(row).encode() + b"\n" for row in rows),
                                   returncode=int(shared))
    p = orig(ctx, cmd, binds, env, cwd, *a, **k)
    if cmd[0] != getattr(ctx, "auditor", None):
        return p
    lines = p.stdout.split(b"\n")[:-1]
    if mode == "env-lock-limit" and cmd[1] == "env":
        assert not p.returncode and lines == [b'["result","env","green",%d]' % len(ctx.modules)]
        run.ENV_MAX_LOCK_ROWS = 1
        locks = [["lock", name, ctx.modules[0], ["FM-lock-v3"]] for name in ("x", "y")]
        lines = [json.dumps(row).encode() for row in locks] + [b"{not json}", lines[-1]]
    elif mode == "env-count" and cmd[1] == "env":
        lines[-1] = lines[-1].replace(b",%d]" % len(ctx.modules), b",%d]" % (len(ctx.modules) + 1))
    elif mode == "headers-garbage" and cmd[1] == "headers":
        lines.insert(0, b"GATE15 RED forged")
    elif mode == "headers-drop" and cmd[1] == "headers":
        lines = lines[1:]
    elif mode == "env-verdict" and cmd[1] == "env":
        lines[-1] = lines[-1].replace(b'"green"', b'"red"')
    elif mode == "env-exit" and cmd[1] == "env":
        p.returncode = 1
    elif mode == "shape-count" and cmd[1] == "shape":
        lines[-1] = re.sub(rb",(\d+)\]$", lambda m: b",%d]" % (int(m[1]) + 1), lines[-1])
    elif mode == "shape-drop" and cmd[1] == "shape":
        del lines[[l.startswith(b'["file"') for l in lines].index(True)]
    elif mode == "plan-garbage" and cmd[1] == "shape-plan":
        lines.insert(0, b'["plan","x","y",[]]')
    elif mode == "shape-noreds" and cmd[1] == "shape":
        # 去掉形状门的发现（模拟形状门放行），派生行原样保留，用来单测第 7 步按证书位置比对。
        lines = [l for l in lines if not l.startswith(b'["finding"')]
        lines[-1] = lines[-1].replace(b'"red"', b'"green"')
        p.returncode = 0
    p.stdout = b"".join(l + b"\n" for l in lines)
    return p
run.sandbox = patched
if mode == "shape-closure-stderr":
    real_write = os.write
    closure_failed = False
    def write(fd, data):
        global closure_failed
        if fd == 2 and data.startswith(b"FM LOG shape-closure ") and not closure_failed:
            closure_failed = True
            raise BlockingIOError("fixture: one stderr line failed")
        return real_write(fd, data)
    os.write = write
if mode.startswith("hash-budget:"):
    _, file_limit, total_limit = mode.split(":")
    run.PACKAGE_HASH_FILE_BYTES = int(file_limit)
    run.PACKAGE_HASH_TOTAL_BYTES = int(total_limit)
if mode == "timeout":
    run.TIMEOUT["build"] = 30
if mode == "build-output-limit":
    run.BUILD_LOG_LIMIT = 8192
if mode == "git-limit-host":
    _, hard = resource.getrlimit(resource.RLIMIT_AS)
    ceiling = 3 * 1024**3
    effective = ceiling if hard == resource.RLIM_INFINITY else min(ceiling, hard)
    resource.setrlimit(resource.RLIMIT_AS, (effective * 3 // 4, effective))
if mode == "git-prlimit-missing":
    run.PRLIMIT = b"/no-such-fm-prlimit"
if mode == "git-prlimit-failed":
    git_argv = run.git_argv
    def fail_launch(ctx, *args, **kwargs):
        wrapped = git_argv(ctx, *args, **kwargs)
        if args[:1] == (b"rev-parse",):
            assert wrapped[0] == b"/usr/bin/prlimit" and wrapped[1].startswith(b"--as=") and wrapped[2] == b"--"
            wrapped[1] = b"--invalid-limit"
        return wrapped
    run.git_argv = fail_launch
if mode == "proc-unreadable":
    real_read = run.read
    def blocked(path):
        if run.STATE["step"] == "headers" and str(path).startswith("/proc/") and path != "/proc/self/mountinfo":
            raise PermissionError("测试：宿主 /proc 不可读")
        return real_read(path)
    run.read = blocked
if mode == "proc-status-race":
    real_read = run.read
    observed = []
    def racing(path):
        data = real_read(path)
        if str(path).startswith("/proc/"):
            if path.endswith("/status"):
                return b"\n".join(line for line in data.split(b"\n") if not line.startswith(b"VmRSS:"))
            if path.endswith("/statm") and not observed:
                observed.append(True)
                run.emit(2, "LOG", "selftest", "已核对 statm 驻留页")
        return data
    run.read = racing
if mode == "closure-budget":
    run.CLOSURE_MAX_STEPS = 160
if mode == "shape-deadline":
    # 用确定的钟推进方案和三个不同的库分组；第 3 组开始前恰好耗尽总预算。
    def shape_deadline(ctx):
        from types import SimpleNamespace
        now = 0
        real_time, real_auditor = run.time, run.run_auditor
        run.TIMEOUT["shape"] = 10
        run.time = SimpleNamespace(monotonic=lambda: now)
        def fake(ctx, command, binds, env, timeout, **_kwargs):
            nonlocal now
            run.emit(2, "LOG", "shape-deadline", "%s:%g" % (command, timeout))
            if command == "shape-plan":
                now += 3
                return [], [["plan", rel, mod, ["Lib%d" % (i % 3)]]
                            for i, (rel, mod) in enumerate(zip(ctx.content, ctx.modules))]
            if command == "shape-closure":
                path = ctx.prefix + "/lib/lean/Init.olean"
                return [], [["module", "Init", path, path]]
            files = json.loads(run.read(ctx.auditor_args[-1]))["files"]
            now += 4 if now == 3 else 3
            return [], [["file", rel, mod, 1] for mod, rel in files]
        run.run_auditor = fake
        try:
            return run.step_shape(ctx)
        finally:
            run.time, run.run_auditor = real_time, real_auditor
if mode.startswith("namespace-accepted:"):
    # 保留内核隔离，只伪造一次 unshare 的返回值，验证真实探针能阻止后续构建。
    flag = int(mode.split(":", 1)[1])
    run.STEP6_HELPER = run.STEP6_HELPER.replace("def probe_namespaces():", f"""
_real_unshare = libc.unshare
libc.unshare = lambda flag: 0 if flag == {flag} else _real_unshare(flag)
def probe_namespaces():""", 1)
if mode == "helper-import-error":
    run.STEP6_HELPER = 'raise ImportError("FM_SELFTEST_IMPORT_ERROR")\n' + run.STEP6_HELPER
if mode == "helper-exit-121":
    run.STEP6_HELPER = "raise SystemExit(121)\n" + run.STEP6_HELPER
if mode.startswith(("probe-inodes:", "disk-watch-", "probe-large-page")):
    # 注入 statvfs 观测值，不更改挂载，也不调用候选程序模拟探针。
    run.STEP6_HELPER = run.STEP6_HELPER.replace("def probe():", """
from types import SimpleNamespace

def observed_vfs(vfs, **changes):
    values = {key: getattr(vfs, key) for key in dir(vfs) if key.startswith("f_")}
    return SimpleNamespace(**{**values, **changes})

def probe():
""", 1)
    if mode.startswith("probe-inodes:"):
        _, path, value = mode.split(":")
        target = 'root' if path == ".lake" else repr(path)
        # 用量值保持在巡检范围内：单独验证 f_files 下界和上界是探针的硬要求。
        fake = f"""
        if path == {target}:
            vfs = observed_vfs(vfs, f_files={value}, f_ffree=1)
"""
        run.STEP6_HELPER = run.STEP6_HELPER.replace("        vfs = os.statvfs(path)\n",
                                                   "        vfs = os.statvfs(path)\n" + fake, 1)
    elif mode == "probe-large-page":
        fake = """
    real_sysconf = os.sysconf
    os.sysconf = lambda key: 65536 if key == "SC_PAGE_SIZE" else real_sysconf(key)
    print("PROBE_PAGE_SIZE=65536", file=sys.stderr, flush=True)
"""
        run.STEP6_HELPER = run.STEP6_HELPER.replace("    probe_seccomp()\n", "    probe_seccomp()\n" + fake, 1)
        run.STEP6_HELPER = run.STEP6_HELPER.replace("        vfs = os.statvfs(path)\n", """        vfs = os.statvfs(path)
        if path == "/dev/shm":
            vfs = observed_vfs(vfs, f_blocks=1, f_frsize=65536)
""", 1)
    else:
        fake = ("""
    real_statvfs = os.statvfs
    def statvfs(path):
        vfs = real_statvfs(path)
        return observed_vfs(vfs, f_files=vfs.f_ffree + tmp_inodes + 1) if path == "/tmp" else vfs
    os.statvfs = statvfs
""" if mode == "disk-watch-tmp" else """
    real_fstatvfs = os.fstatvfs
    def fstatvfs(fd):
        vfs = real_fstatvfs(fd)
        return observed_vfs(vfs, f_files=vfs.f_ffree + inode_max + 1)
    os.fstatvfs = fstatvfs
""")
        run.STEP6_HELPER = run.STEP6_HELPER.replace("def watch(fd):\n", "def watch(fd):\n" + fake, 1)
if mode.startswith("disk-"):
    run.TIMEOUT["build"] = 10
    if mode in ("disk-bytes", "disk-unlinked", "disk-clean-bytes"):
        run.BUILD_LAKE_MAX_BYTES = 48 * 1024
    elif mode in ("disk-inodes", "disk-clean-inodes", "disk-near-inodes"):
        run.BUILD_LAKE_MAX_INODES = 16
    if mode.startswith("disk-clean-"):
        # 固定复现「两次采样之间耗尽又清空」：保留启动与退出采样，只推迟首次运行期采样。
        anchor = "            next_check = 0\n"
        assert run.STEP6_HELPER.count(anchor) == 1
        run.STEP6_HELPER = run.STEP6_HELPER.replace(anchor, "            next_check = time.monotonic() + 5\n")
if mode == "probe":
    # 弱化测试在启动前拒绝关闭根、网络或环境隔离，实测探针只在隔离仍然成立时运行。
    real_call = run.call
    def probe_call(argv, *args, **kwargs):
        if b"bwrap" in argv:
            mount, end = argv.index(b"bwrap"), argv.index(b"--chdir")
            sandbox_args = argv[mount:end]
            root_bind = any(kind in (b"--bind", b"--ro-bind") and src == b"/"
                            for kind, src in zip(sandbox_args, sandbox_args[1:]))
            if root_bind or b"--unshare-all" not in sandbox_args or b"--clearenv" not in sandbox_args:
                raise run.Fault("PROBE", "bwrap", "隔离参数不合，未启动沙箱")
        return real_call(argv, *args, **kwargs)
    run.call = probe_call
if mode.startswith("fetch-limit:"):
    run.MAX_BLOB_BYTES, run.MAX_FETCH_BYTES = map(int, mode.split(":")[1:])
    real_stream = run.blob_stream
    def record_stream(*args):
        if run.STATE["step"] == "fetch":
            run.emit(2, "LOG", "selftest", "已启动内容流")
        return real_stream(*args)
    run.blob_stream = record_stream
if mode == "late-signal":
    # 结果行写出之后、主路径返回之前给自己发 SIGTERM：处理函数里的 finish() 不得再写第二行结果行。
    import signal
    real_finish, sent = run.finish, []
    def finish(*a):
        ok = real_finish(*a)
        if not sent:
            sent.append(1)
            os.kill(os.getpid(), signal.SIGTERM)
        return ok
    run.finish = finish
steps = list(run.STEP_FUNCS)
if mode.startswith("snapshot-diagnostic:"):
    scenario = mode.split(":")[1]

    def snapshot_diagnostic(ctx):
        path = os.path.join(ctx.packages, "fixture")
        if scenario in ("repin-boundary", "file-unavailable"):
            path = os.path.join(ctx.packages, "nested", "fixture")
        optional = scenario in ("optional-missing", "optional-added", "optional-dangling")
        run.open_package_snapshot(ctx, [])
        if scenario.startswith("read-race"):
            checks = iter((False, False, True))
            changed = False

            def remaining():
                nonlocal changed
                if changed and scenario == "read-race-deadline":
                    raise run.Fault("AUDITOR", path, "测试：已到步骤截止时间")
                # 首个数据块已读；换名不影响已经打开的 fd。
                if next(checks, False):
                    if scenario == "read-race-missing":
                        os.unlink(path)
                    elif scenario == "read-race-type":
                        os.rename(path, path + ".old")
                        os.mkdir(path)
                    else:
                        os.replace(path + ".next", path)
                    changed = True
            run.pin_package_file(ctx, path, ctx.packages, remaining=remaining)
        else:
            run.pin_package_file(ctx, path, ctx.packages, optional=optional)
            if scenario == "mtime":
                st = os.stat(path)
                os.utime(path, ns=(st.st_atime_ns, st.st_mtime_ns + 2_000_000_000))
            elif scenario in ("inode", "repin"):
                os.replace(path + ".next", path)
            elif scenario in ("size", "digest", "optional-added"):
                st = os.stat(path) if scenario != "optional-added" else None
                with open(path, "wb") as stream:
                    stream.write(b"new contents" if scenario == "size" else b"abcd")
                if st is not None:
                    os.utime(path, ns=(st.st_atime_ns, st.st_mtime_ns))
            elif scenario == "real":
                os.unlink(path)
                os.symlink("other", path)
            elif scenario == "file-type":
                os.rename(path, path + ".old")
                os.mkdir(path)
            elif scenario == "file-unavailable":
                parent = os.path.dirname(path)
                os.rename(parent, parent + ".old")
                open(parent, "wb").close()
            elif scenario == "optional-dangling":
                os.symlink("/".join(["target" * 24] * 3 + ["leaf\n\\end"]), path)
            elif scenario in ("repin-optional", "repin-boundary"):
                pass
            else:
                os.unlink(path)
            if scenario.startswith("repin"):
                boundary = os.path.dirname(path) if scenario == "repin-boundary" else ctx.packages
                run.pin_package_file(ctx, path, boundary, optional=scenario == "repin-optional")
            else:
                run.check_package_snapshot(ctx)
        return [], "未发现测试夹具的变化"

    steps[1] = snapshot_diagnostic
if mode.startswith("snapshot-directory:"):
    scenario = mode.split(":")[1]

    def snapshot_directory(ctx):
        path = os.path.join(ctx.packages, "fixture")
        if scenario == "search-unavailable":
            path = os.path.join(ctx.packages, "nested", "fixture")
        if scenario.startswith("search"):
            run.open_package_snapshot(ctx, [])
            first = run.cache_directory_snapshot(path, ctx.packages, lambda: None)
            ctx.package_search_dirs[path] = (ctx.packages, first)
            if scenario.endswith("-permission"):
                uncut = first
                if scenario == "search-retarget-permission":
                    os.unlink(path)
                    os.symlink("private/leaf", path)
                    uncut = run.cache_directory_snapshot(path, ctx.packages, lambda: None)
                parent = "folder/private" if scenario == "search-repeat-permission" else "private"
                private = os.path.join(ctx.packages, parent)
                leaf = os.path.join(private, "leaf")
                old_mode = os.stat(private).st_mode & 0o777
                original_lstat = os.lstat

                def deny_leaf(candidate, *args, **kwargs):
                    if candidate == leaf:
                        raise PermissionError(13, "测试：root 不受目录遍历权限限制", leaf)
                    return original_lstat(candidate, *args, **kwargs)

                os.chmod(private, 0)
                try:
                    if os.geteuid() == 0:
                        os.lstat = deny_leaf
                    run.check_package_snapshot(ctx)
                finally:
                    os.lstat = original_lstat
                    os.chmod(private, old_mode)
                    assert run.cache_directory_snapshot(path, ctx.packages, lambda: None) == uncut
                return [], "未发现测试目录的变化"
            if scenario == "search-inode":
                os.rename(path, path + ".old")
                os.mkdir(path)
            elif scenario == "search-missing":
                os.rmdir(path)
            elif scenario == "search-present":
                os.mkdir(path)
            elif scenario == "search-type":
                os.rename(path, path + ".old")
                open(path, "wb").close()
            elif scenario == "search-unavailable":
                parent = os.path.dirname(path)
                os.rename(parent, parent + ".old")
                open(parent, "wb").close()
            elif scenario in ("search-absolute", "search-boundary"):
                os.rmdir(path)
                tail = "/".join(["target" * 24] * 3 + ["leaf\n\\end"])
                if scenario == "search-absolute":
                    os.symlink("hop", path)
                    os.symlink(os.path.join(ctx.packages, tail), os.path.join(ctx.packages, "hop"))
                else:
                    os.symlink("../" + tail, path)
            else:
                os.unlink(path)
                os.symlink("./target" if scenario == "search-links" else "other", path)
        else:
            run.open_package_snapshot(ctx, ["fixture"])
            os.rename(path, path + ".old")
            if scenario == "fixed-inode":
                os.mkdir(path, mode=0o700)
            elif scenario in ("fixed-type", "fixed-long"):
                open(path, "wb").close()
        run.check_package_snapshot(ctx)
        return [], "未发现测试目录的变化"

    steps[1] = snapshot_directory
if mode.startswith("snapshot-deadline:"):
    phase, target, expiry = mode.split(":")
    index = {"hash": 4, "shape": 4, "build": 5, "env": 6}[target]

    def expire_snapshot(ctx, real=steps[index]):
        from types import SimpleNamespace
        clock, snapshot, fingerprint = run.time, run.check_package_snapshot, run.cache_fingerprint
        now, reviews = 0, 0
        step = run.STEPS[index]
        run.TIMEOUT[step] = 10
        run.time = SimpleNamespace(monotonic=lambda: now, sleep=clock.sleep)
        if target == "hash":
            path = os.path.join(ctx.packages, "large.fixture")
            run.pin_package_file(ctx, path, ctx.packages)

        def mock_snapshot(context, remaining=None):
            nonlocal now, reviews
            reviews += 1
            final_review = target != "hash" and reviews == (3 if index == 4 else 2)
            if final_review and expiry == "during":
                now = 10
            result = snapshot(context, remaining)
            if final_review:
                if expiry == "after":
                    now = 10
                # 复核中已经超时就不能返回；后续阶段的截止检查不能代替这项断言。
                run.emit(2, "LOG", phase, "最终复核已完成")
            return result

        def mock_fingerprint(file, boundary, **kwargs):
            fdopen = run.os.fdopen

            class TimedStream:
                def __init__(self, stream):
                    self.stream = stream

                def __enter__(self):
                    self.stream.__enter__()
                    return self

                def __exit__(self, *args):
                    return self.stream.__exit__(*args)

                def fileno(self):
                    return self.stream.fileno()

                def read(self, size):
                    data = self.stream.read(size)
                    run.emit(2, "LOG", phase, "已读 %d 字节" % len(data))
                    now_tick()
                    return data

            def now_tick():
                nonlocal now
                now = 10

            if target == "hash" and file == path:
                run.os.fdopen = lambda *args: TimedStream(fdopen(*args))
            try:
                return fingerprint(file, boundary, **kwargs)
            finally:
                run.os.fdopen = fdopen

        run.check_package_snapshot, run.cache_fingerprint = mock_snapshot, mock_fingerprint
        try:
            return real(ctx)
        finally:
            run.time, run.check_package_snapshot, run.cache_fingerprint = clock, snapshot, fingerprint

    steps[index] = expire_snapshot
if mode == "build-writeback-deadline":
    def expire_writeback(ctx):
        from types import SimpleNamespace
        clock, write_files, write, chunk_size = run.time, run.write_files, os.write, run.BLOB_CHUNK_BYTES
        now = 0

        def timed_files(root, files, **kwargs):
            if root != os.path.join(ctx.audited, ".lake"):
                return write_files(root, files, **kwargs)
            rel, _ = files[0]

            def timed_write(fd, data):
                nonlocal now
                n = write(fd, data)
                if now == 0:
                    now = 10
                    write(2, f"FM LOG writeback-deadline 已写 {n} 字节\n".encode())
                return n

            os.write = timed_write
            try:
                return write_files(root, [(rel, b"x" * (2 * chunk_size))], **kwargs)
            finally:
                os.write = write

        run.TIMEOUT["build"] = 10
        run.time = SimpleNamespace(monotonic=lambda: now, sleep=clock.sleep)
        run.write_files = timed_files
        try:
            return run.step_build(ctx)
        finally:
            run.time, run.write_files = clock, write_files

    steps[5] = expire_writeback
if mode == "build-module-limit":
    def limited_build(ctx):
        run.BUILD_LAKE_MAX_INODES = len(ctx.modules) - 1
        return run.step_build(ctx)
    steps[5] = limited_build
if mode == "candidate-lock-limit":
    run.ENV_MAX_LOCK_ROWS = 1
if mode.startswith("lock-red-budget:count"):
    run.ENV_MAX_REDS = 1
if mode.startswith("lock-red-budget:bytes"):
    run.ENV_MAX_RED_BYTES = 1600
if mode.startswith("header-red-"):
    if mode == "header-red-budget":
        run.HEADER_MAX_RED_BYTES = 7000
    def check_header_reds(ctx):
        red = run.HeaderBudget.red
        def bounded(budget, reds, code, path, line, detail):
            if code in ("IMPORT_EDGE", "WHOLE_MATHLIB", "IMPORT_CLOSURE") and len(detail) > run.LIMIT:
                raise run.Fault("PROBE", "headers", "构造诊断时未限长")
            red(budget, reds, code, path, line, detail)
            if any(len(part.encode()) > 4 * run.LIMIT for part in reds[-1]):
                raise run.Fault("PROBE", "headers", "保留了超长诊断")
        run.HeaderBudget.red = bounded
        return run.step_headers(ctx)
    steps[3] = check_header_reds
if mode == "shape-deadline":
    steps[4] = shape_deadline
if mode.startswith(("shape-budget:", "shape-inline:")):
    from types import SimpleNamespace
    kind = mode.split(":")[1]
    inline = mode.startswith("shape-inline:")
    run.SHAPE_MAX_RED_BYTES = 1700
    run.SHAPE_MAX_CERT_ENTRIES = 1 if kind == "count" else 200_000
    run.SHAPE_MAX_CERT_BYTES = 300 if kind == "bytes" else 16 * 1024**2
    def shape_fixture(ctx, cmd, binds, env, cwd, *a, **k):
        command = cmd[1]
        if command == "shape-plan":
            rows = [["plan", rel, mod, [] if inline else [f"Lib{-i}"]] for i, (rel, mod) in
                    enumerate(zip(ctx.content, ctx.modules))]
            rows.append(["result", command, "green", len(rows)])
            rc = 0
        elif command == "shape-closure":
            libs = json.loads(run.read(ctx.auditor_args[-1]))["libs"]
            path = ctx.prefix + "/lib/lean/Init.olean"
            rows = [["module", "Init", path, path], ["result", command, "green", len(libs)]]
            rc = 0
        else:
            run.emit(2, "LOG", "shape-budget", "组=" + os.path.basename(ctx.auditor_args[-1]))
            files = json.loads(run.read(ctx.auditor_args[-1]))["files"]
            mod, rel = files[0]
            rows = [["file", rel, mod, 1] for mod, rel in files]
            rc = int(kind == "reds")
            if rc:
                record = ["finding", "shape", rel, "1", "SHAPE_PARSE", "诊" * 1000]
            else:
                pos = 10**199 if kind == "bytes" else 1
                record = ["derive", rel, mod, pos, 0, 1, 0]
            rows += [record] * (2 if inline else 1)
            if not inline:
                rows.append(["result", command, "red" if rc else "green", len(files)])
        out = b"".join(json.dumps(row).encode() + b"\n" for row in rows)
        if inline and command == "shape":
            # 越限行之后的无效 JSON 若被解码，故障就会变成 AUDITOR_OUTPUT。
            out += b"not-json\n"
        return SimpleNamespace(returncode=rc, stdout=out)
    def shape_budget_step(ctx):
        real = run.sandbox
        run.sandbox = shape_fixture
        try:
            return run.step_shape(ctx)
        finally:
            run.sandbox = real
    steps[4] = shape_budget_step
    if inline:
        def synthetic_auditor(ctx):
            ctx.auditor = "selftest"
            ctx.prefix = ""
            return [], "自测使用模拟审计输出"
        steps[2] = synthetic_auditor
        steps[3] = lambda ctx: ([], "自测只检查形状输出")
if mode.startswith("cache-batches"):
    run.LAKE_QUERY_ARG_BYTES = 50
    run.TIMEOUT["shape"] = 70
if mode in ("workdir-mount-table", "toolchain-mount-table"):
    fixture_mounts = run.parse_mountinfo(os.fsencode(os.environ["FM_SELFTEST_MOUNT_TABLE"]))
    run.host_mounts = lambda *_: fixture_mounts
if mode == "workdir-mount-table":
    def no_workdir_write(path):
        raise run.Fault("PROBE", path, "工作目录检查未在写入前拒绝")
    run.prepare_workdir = no_workdir_write
if mode == "protect-system-path":
    real_prepare_workdir = run.prepare_workdir
    def guarded_workdir(path):
        if path.startswith(("/usr/", "/etc/")):
            raise run.Fault("PROBE", path, "不允许夹具写系统目录")
        return real_prepare_workdir(path)
    run.prepare_workdir = guarded_workdir
fetch_only = mode == "fetch-approved-infra" or mode.startswith("fetch-fs-")
if fetch_only:
    # 非普通文件先会被预检判红；隔离测试取料的独立检查，直接给出已批准 infra 角色。
    def fetch_approved(ctx):
        ctx.prechecked_role = b"infra"
        os_pathconf = run.os.pathconf
        def pathconf(path, key):
            if path == ctx.workdir:
                if mode == "fetch-fs-path-limit" and key == "PC_PATH_MAX":
                    return len(os.fsencode(ctx.workdir + "/trusted/verification/r15-fixtures/" + "x" * 80))
                if key == "PC_NAME_MAX":
                    if mode == "fetch-fs-name-limit":
                        return 79
                    if mode == "fetch-fs-name-wide":
                        return 512
            return os_pathconf(path, key)
        run.os.pathconf = pathconf
        return run.step_fetch(ctx)
    steps[1] = fetch_approved
if mode == "fetch-artifact-path-limit":
    def fetch_artifact_limit(ctx):
        os_pathconf = run.os.pathconf
        def pathconf(path, key):
            if path == ctx.workdir and key == "PC_PATH_MAX":
                # 与最长库产物等长，给 NUL 不留空间；同一模块的源码还在限额内。
                return len(os.fsencode(ctx.workdir + "/audited/.lake/build/lib/lean/Chan/Thm/" +
                                       "X" * 120 + ".olean.private.hash"))
            return os_pathconf(path, key)
        run.os.pathconf = pathconf
        return run.step_fetch(ctx)
    steps[1] = fetch_artifact_limit
if mode == "manifest-large":
    def large_headers(ctx):
        prefix = "Chan/" + "/".join(["Long" + "x" * 96] * 4)
        count = os.sysconf("SC_ARG_MAX") // (2 * len(prefix)) + 1
        files = {f"{prefix}/M{i}.lean": b"module\n" for i in range(count)}
        files["ChanChallenge/Last.lean"] = b"module\nimport Chan.Defs.Deep\n"
        files["Chan/Defs/Deep.lean"] = b"module\nimport Std.Data\n"
        run.write_files(ctx.audited, files.items())
        ctx.content = list(files)
        ctx.modules = [p[:-5].replace("/", ".") for p in files]
        return run.step_headers(ctx)
    steps[3] = large_headers
if mode in ("long-red", "long-fault"):
    def long_object(_):
        path = "formal_math/Chan/" + "X" * 390 + ".lean"
        if mode == "long-fault":
            raise run.Fault("INPUT", path, "detail with spaces")
        return [("CONTENT_PATH", path, "detail with spaces")], ""
    steps[0] = long_object
if mode == "pipe-duplex":
    def duplex(_):
        script = "import os,sys; sys.stderr.write('D'*65536+'\\n'); sys.stderr.flush(); " \
                 "sys.stdout.buffer.write(b'X'*65536); sys.stdout.flush(); " \
                 "sys.stdout.buffer.write(sys.stdin.buffer.read())"
        inp = b"Y" * 131072
        p = run.call([sys.executable, "-I", "-c", script], 3, "PROBE", "duplex", input=inp)
        if p.returncode or p.stdout != b"X" * 65536 + inp:
            raise run.Fault("PROBE", "duplex", "管道输入和输出不符")
        return [], "双向管道数据逐字一致"
    steps[0] = duplex
if os.environ.get("FM_SELFTEST_SKIP_SHAPE"):
    # 骨架用例里要让被审代码在构建期执行（#eval、meta initialize 等），这里跳过第 5 步；派生证书为空。
    def skip_shape(ctx):
        deadline = run.time.monotonic() + run.TIMEOUT["shape"]
        ctx.package_caches = run.resolve_package_caches(ctx, lambda: deadline - run.time.monotonic())
        # 值为 nocert 时连派生凭证也不写（S32）；othercert 时把凭证指向受信目录里另一个存在的文件（S33）；
        # 否则有意写一份空凭证，第 7 步照常拿到它。
        if os.environ["FM_SELFTEST_SKIP_SHAPE"] == "othercert":
            ctx.certificate = os.path.join(ctx.trusted_dir, "verification", "runner", "run.py")
        elif os.environ["FM_SELFTEST_SKIP_SHAPE"] != "nocert":
            ctx.certificate = os.path.join(ctx.trusted_dir, "derived.json")
            run.write_files(ctx.trusted_dir, [("derived.json", b"[]")])
        return [], "自测旁路：跳过源码形状"
    steps[4] = skip_shape
if mode.startswith("warm:"):
    # 语料用例复用预编译的审计程序产物：源码逐字相同，第 3 步的 lake build 核对哈希后不重建。
    import shutil
    def warm(ctx, real=steps[2]):
        shutil.copytree(mode[5:], ctx.trusted_dir + "/verification/auditor/.lake", symlinks=True)
        return real(ctx)
    steps[2] = warm
sys.exit(run.main(argv, steps=steps, start=2 if fetch_only or mode == "bypass" else 1))
'''


def read(path):
    with open(path, "rb") as f:
        return f.read()


def rmtree(path):
    """被审构建可能留下属主不可列出的目录（模式 0111），先放开属主权限再删。"""
    if os.path.lexists(path):
        subprocess.run(["chmod", "-R", "u+rwx", path], capture_output=True)
        shutil.rmtree(path, ignore_errors=True)


class Repo:
    """只用底层命令造提交，不检出，所以 .gitattributes 与过滤器碰不到自测的输入。"""

    def __init__(self, path, bare=False, *, object_format=None):
        self.path = path
        os.makedirs(path)
        self.git("init", "-q", "-b", "main", *(["--bare"] if bare else []),
                 *([f"--object-format={object_format}"] if object_format else []))

    def git(self, *args, data=None):
        p = subprocess.run(["git", "-C", self.path, *args], input=data, capture_output=True, env=GIT_ID)
        if p.returncode:
            raise RuntimeError("git %s: %s" % (args[0], p.stderr.decode(errors="replace")))
        return p.stdout

    def commit(self, files, parent=None, raw=None):
        """files：{相对仓库根的路径: 字节}；raw：{目录路径: 树对象原始字节}，用来造畸形树；返回提交对象名。"""
        tree = {}
        for path, data in files.items():
            node = tree
            *dirs, name = path.split("/")
            for d in dirs:
                node = node.setdefault(d, {})
            node[name] = self.git("hash-object", "-w", "--no-filters", "--stdin", data=data).strip()

        def mktree(node, path=""):
            if path in (raw or {}):
                return self.git("hash-object", "-t", "tree", "--literally", "-w", "--stdin", data=raw[path]).strip()
            rows = b""
            for name, value in sorted(node.items()):
                kind, mode = ("tree", "040000") if isinstance(value, dict) else ("blob", "100644")
                oid = mktree(value, path + "/" + name if path else name) if isinstance(value, dict) else value
                rows += b"%s %s %s\t%s\0" % (mode.encode(), kind.encode(), oid, name.encode())
            return self.git("mktree", "-z", data=rows).strip()

        args = ["commit-tree", mktree(tree).decode(), "-m", "自测"] + (["-p", parent] if parent else [])
        return self.git(*args).strip().decode()


def dependency_git(path, *args):
    return subprocess.run(["git", "-C", path, *args], env=GIT_ID, check=True, capture_output=True).stdout


def dependency_commit(path):
    dependency_git(path, "add", "-f", "--", ".", ":!.lake")
    dependency_git(path, "commit", "-q", "--allow-empty", "-m", "依赖夹具")
    return dependency_git(path, "rev-parse", "HEAD").strip().decode()


def dependency_fixture(path, files, *, config="lakefile.toml", subdir=None, links=None, object_format=None):
    """物化并提交假包工作树，保留和真实缓存一样的 Git index。"""
    Repo(path, object_format=object_format)
    name = os.path.basename(path)
    url = f"https://example.invalid/{name}.git"
    dependency_git(path, "remote", "add", "origin", url)
    # Lake 初次构建会在包根生成它；夹具在第一次提交时纳入同一份依赖清单。
    files = {"lake-manifest.json": json.dumps({**json.loads(LITE_MANIFEST), "name": name}).encode(), **files}
    for rel, data in files.items():
        target = os.path.join(path, rel)
        os.makedirs(os.path.dirname(target), exist_ok=True)
        with open(target, "wb") as f:
            f.write(data)
    for rel, link in (links or {}).items():
        target = os.path.join(path, rel)
        os.makedirs(os.path.dirname(target), exist_ok=True)
        os.symlink(link, target)
    rev = dependency_commit(path)
    return {"name": name, "type": "git", "rev": rev, "subDir": subdir, "configFile": config,
            "url": url, "inputRev": rev, "inherited": False,
            "scope": "", "manifestFile": "lake-manifest.json"}


def dependency_build(path, module):
    p = subprocess.run(["lake", "--no-cache", "build", "+" + module], cwd=path, capture_output=True)
    if p.returncode:
        raise RuntimeError("依赖夹具 Lake 构建失败：" + (p.stdout + p.stderr).decode(errors="replace"))
    return os.path.join(path, ".lake", "build", "lib", "lean", module.replace(".", "/") + ".olean")


def require_fixture(lakefile, pin):
    return lakefile + ('\n[[require]]\nname = "%s"\ngit = "%s"\nrev = "%s"\n' %
                       (pin["name"], pin["url"], pin["rev"])).encode()


def dependency_manifest(*packages):
    return json.dumps({**json.loads(LITE_MANIFEST), "packages": packages}).encode()


def entry(mode, name, oid):
    """树对象里的一条原始条目。"""
    return b"%s %s\0" % (mode, name) + bytes.fromhex(oid.decode() if isinstance(oid, bytes) else oid)


def lakefile(files, require=True):
    """按提交里实有的内容根生成构建配置：根模块文件进 roots 与 globs，子目录进 globs（Lake 的 glob 要求目录存在）。"""
    libs = []
    for r in ROOTS:
        has_file, has_dir = "formal_math/%s.lean" % r in files, any(p.startswith("formal_math/%s/" % r) for p in files)
        if has_file or has_dir:
            libs.append((r, [r] if has_file else [], ([r] if has_file else []) + ([r + ".+"] if has_dir else [])))
    quote = lambda xs: ", ".join('"%s"' % x for x in xs)
    out = 'name = "fixture"\ndefaultTargets = [%s]\n\n' % quote(r for r, _, _ in libs)
    out += '[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\nlinter.unusedVariables = true\n'
    if require:
        out += ('\n[[require]]\nname = "mathlib"\ngit = "https://github.com/leanprover-community/mathlib4.git"\n'
                'rev = "v4.36.0"\n')
    for r, roots, globs in libs:
        out += '\n[[lean_lib]]\nname = "%s"\nroots = [%s]\nglobs = [%s]\n' % (r, quote(roots), quote(globs))
    return out.encode()


LITE_MANIFEST = (b'{"version": "1.3.0",\n "packagesDir": ".lake/packages",\n "packages": [],\n "name": "fixture",\n'
                 b' "lakeDir": ".lake",\n "fixedToolchain": false}\n')


def trusted_files():
    files = {}
    for sub in ("runner", "precheck", "auditor"):
        top = os.path.join(VERIFICATION, sub)
        for d, dirs, names in os.walk(top):
            dirs[:] = [x for x in dirs if x not in (".lake", "__pycache__")]
            for n in names:
                if n.endswith(".pyc"):
                    continue
                full = os.path.join(d, n)
                files["formal_math/verification/" + os.path.relpath(full, VERIFICATION)] = read(full)
    return files


def template(extra=None, gate=True, placeholders=True, lite=False, roots=ROOTS):
    """lite：没有依赖包的基线（清单为空、配置不 require），配合假依赖目录用，不碰共享依赖目录。"""
    files = trusted_files() if gate else {}
    files.update({
        "formal_math/lean-toolchain": read(os.path.join(FM, "lean-toolchain")),
        "formal_math/lake-manifest.json": LITE_MANIFEST if lite else read(os.path.join(FM, "lake-manifest.json")),
        "formal_math/Chan.lean": b"module\n",
        "formal_math/ChanTest/Probe.lean": read(os.path.join(FM, "ChanTest", "Probe.lean")),
        "formal_math/statement-lock.json": b"{}\n",
    })
    if placeholders:
        for r in ("Chan", "ChanChallenge", "ChanDyn", "ChanExplore"):
            if r in roots:
                files["formal_math/%s/Base.lean" % r] = b"module\n"
    files.update(extra or {})
    files["formal_math/lakefile.toml"] = lakefile(files, require=not lite)
    return files


class Suite:
    def __init__(self, tmp, packages):
        self.tmp, self.packages = tmp, packages
        self.fake_packages = os.path.join(tmp, "fake-packages")
        os.makedirs(self.fake_packages)
        self.host_canary = os.path.join(tmp, "host-canary")
        open(self.host_canary, "w").close()
        self.repo = Repo(os.path.join(tmp, "仓库 repo"))
        self.base_files = template()
        self.base = self.repo.commit(self.base_files)
        self.lite_files = template(lite=True)
        self.lite_base = self.repo.commit(self.lite_files)
        self.counter = 0
        self.warm = None
        # run_path 会临时改 sys 模块状态；在启动用例线程前只加载一次。
        runner = runpy.run_path(RUN)
        self.sandbox, self.resolve_toolchain = runner["sandbox"], runner["resolve_toolchain"]
        self.manifest_args = runner["manifest_args"]
        self.runner = runner

    def warm_auditor(self):
        """语料用例共用的审计程序预编译产物；骨架用例每次都在受信目录里从头构建。"""
        pkg = os.path.join(self.tmp, "warm-auditor")
        shutil.copytree(os.path.join(VERIFICATION, "auditor"), pkg, ignore=shutil.ignore_patterns(".lake"))
        prefix = self.resolve_toolchain(read(os.path.join(pkg, "lean-toolchain")))
        build = subprocess.run([os.path.join(prefix, "bin", "lake"), "build"], cwd=pkg, capture_output=True)
        if build.returncode:
            raise RuntimeError("预编译审计程序失败：" + build.stdout.decode(errors="replace"))
        return os.path.join(pkg, ".lake")

    def workdir(self, name):
        self.counter += 1
        return os.path.join(self.tmp, "w%03d-%s" % (self.counter, re.sub(r"[^A-Za-z0-9_-]", "_", name)[:60]))

    def lite(self, extra):
        return self.repo.commit({**self.lite_files, **extra}, self.lite_base)

    def run(self, name, head, branch="proof/selftest", base=None, extra=(), mode=None, keep=False, workdir=None,
            repo=None, lite=False, env=None, argv=None, umask=None, skip_shape=False, packages=None):
        """skip_shape：经驱动脚本跳过第 5 步（派生证书为空），给要让被审代码在构建期执行的骨架用例用。"""
        work = workdir or self.workdir(name)
        if skip_shape:
            mode, env = mode or "plain", {**(env or {}), "FM_SELFTEST_SKIP_SHAPE": "1"}
        if argv is None:
            argv = ["--repo", (repo or self.repo).path, "--base", base or (self.lite_base if lite else self.base),
                    "--head", head, "--branch", branch, "--workdir", work,
                    "--packages", packages or (self.fake_packages if lite else self.packages), *extra]
        cmd = [sys.executable, "-I", RUN, *argv] if mode is None else \
            [sys.executable, "-I", os.path.join(self.tmp, "driver.py"), RUN, mode, *argv]
        child_env = {k: os.environ[k] for k in ("PATH", "HOME", "ELAN_HOME") if k in os.environ}
        p = subprocess.run(cmd, capture_output=True, env={**child_env, CANARY: "leak-canary", **(env or {})},
                           umask=umask if umask is not None else -1)
        res = parse_result(p)
        res["work"] = work
        if not keep:
            rmtree(work)
        return res


def parse_result(p):
    out, err = p.stdout.decode("utf-8", "replace"), p.stderr.decode("utf-8", "replace")
    reds = {line.split(" ")[3] for line in out.splitlines() if line.startswith("FM RED ")}
    steps = re.findall(r"^FM STEP (\d) (\S+) (\S+)", out, re.M)
    faults = re.findall(r"^FM FAULT \S+ (\S+)", err, re.M)
    pairs = {tuple(line.split(" ")[3:5]) for line in out.splitlines() if line.startswith("FM RED ")}
    return dict(rc=p.returncode, reds=reds, steps=steps, faults=faults, out=out, err=err, pairs=pairs,
                out_b=p.stdout, err_b=p.stderr)


def printable(line):
    return all(c == " " or 0x21 <= ord(c) < 0x7F or ord(c) >= 0x80 and unicodedata.category(c)[0] in "LNPS"
               for c in line)


def protocol(res):
    """输出协议：两路都是合法 UTF-8；每行只含可见字符与空格；标准输出只有 MODE、RUNNER、RED、STEP、RESULT 行，
    恰好一行 RESULT 且在最后，状态与退出码一致；标准错误只有 FAULT、LOG 行。返回问题描述，没有问题返回空串。"""
    try:
        out, err = res["out_b"].decode("utf-8"), res["err_b"].decode("utf-8")
    except UnicodeDecodeError:
        return "输出不是合法 UTF-8"
    if not out.endswith("\n") or err and not err.endswith("\n"):
        return "输出没有以换行结尾"
    lines, elines = out.split("\n")[:-1], err.split("\n")[:-1] if err else []
    for line in lines:
        if not re.match(r"FM (MODE|RUNNER|RED|STEP|RESULT) ", line) or not printable(line):
            return "标准输出有不合协议的行：%r" % line[:120]
    for line in elines:
        if not re.match(r"FM (FAULT|LOG) ", line) or not printable(line):
            return "标准错误有不合协议的行：%r" % line[:120]
    results = [line for line in lines if line.startswith("FM RESULT ")]
    if len(results) != 1 or lines[-1] != results[0]:
        return "RESULT 行不是恰好一行且在最后"
    status = results[0].split(" ")[2]
    if status not in {0: ("GREEN",), 1: ("RED",), 2: ("FAULT", "PARTIAL")}.get(res["rc"], ()):
        return "RESULT %s 与退出码 %s 不一致" % (status, res["rc"])
    return ""


def check(name, ok, res, detail=""):
    problem = protocol(res) if "out_b" in res else ""
    ok = ok and not problem
    shown = "rc=%s 红码=%s 故障=%s" % (res["rc"], ",".join(sorted(res["reds"])) or "—", ",".join(res["faults"]) or "—")
    detail = "；".join(x for x in (detail, problem and "协议：" + problem) if x)
    os.write(1, ("%s\t%s\t%s\t%s\n" % ("通过" if ok else "失败", name, shown, detail)).encode())
    if not ok:
        dump = (res["out"][-3000:] + res["err"][-3000:]).splitlines(keepends=True)
        os.write(2, "".join("  | " + line for line in dump).encode())
    return ok


CASE_ASSERTION = "用例断言未通过"
SELFTEST_SOURCE = "verification/runner/selftest.py"


def guarded_case(case_id, test, output):
    try:
        if test():
            return True
    except Exception as e:  # noqa: BLE001  设施异常不是断言失败，也不阻断其它用例。
        os.write(output, ("异常\t%s\t%s: %r\n" % (case_id, type(e).__name__, e))
                 .encode("utf-8", "backslashreplace"))
        return False
    os.write(output, f"失败\t{case_id}\t{CASE_ASSERTION}\n".encode())
    return False


def mutant_failures(rc, out, err, cases):
    """从独立的用例状态记录取归因，不按详情或其它子进程的失败文字猜测。"""
    out_lines = out.split("\n")
    err_lines = err.split("\n")
    if rc != 1:
        return []
    if any(line.startswith("异常\t") for line in out_lines + err_lines) or any(
            line == "Traceback (most recent call last):" for line in err_lines):
        return []
    if not (any(line.startswith("自测：") for line in out_lines) and
            any(line.startswith("单元自测：") for line in out_lines)):
        return []
    targets = set(cases.split(","))
    failed = []
    for line in out_lines:
        fields = line.split("\t")
        if len(fields) == 3:
            status, cid, reason = fields
            if status == "失败" and cid in targets and reason == CASE_ASSERTION:
                failed.append(cid)
    return failed


def last_step(res):
    return res["steps"][-1][1] if res["steps"] else "-"


def snapshot(root):
    return sorted((os.path.relpath(os.path.join(d, n), root), os.lstat(os.path.join(d, n)).st_mtime_ns)
                  for d, _, ns in os.walk(root) for n in ns)


# ---- 形状门红例目录：（相对 formal_math 的路径，导入，正文，期望红码集合） ----
T, F = "Chan/Thm/", "Chan/Final/"
GUARD_WARNING = ("info: fun x => 0 : Nat → Nat\n---\nwarning: Variable name `x` is not explicitly referenced.\n\n"
                 "Hint: The binding can be removed (if unused) or named `_` (if used implicitly). "
                 "Alternatively, prefix the name with `_` to silence this warning:\n"
                 "  [apply] _x\n\nNote: This linter can be disabled with `set_option linter.unusedVariables false`")
GUARD_CHECK = "#guard_msgs in\n#check (fun (x : Nat) => 0)"
SHAPE_RED = [
    # 命令白名单：本地元编程与不在名单里的命令
    (T + "CmdMacro.lean", (), 'macro "fm_m" : term => `(1)', {"SHAPE_COMMAND"}),
    (T + "CmdSyntax.lean", (), 'syntax "fm_s" : term', {"SHAPE_COMMAND"}),
    (T + "CmdNotation.lean", (), 'notation "fm_n" => 1', {"SHAPE_COMMAND"}),
    (T + "CmdElab.lean", (), 'elab "fm_e" : term => pure (Lean.mkNatLit 1)', {"SHAPE_COMMAND"}),
    (T + "CmdInitialize.lean", (), "initialize pure ()", {"SHAPE_COMMAND"}),
    (T + "CmdPrint.lean", (), "#print Nat", {"SHAPE_COMMAND"}),
    (T + "CmdExport.lean", (), "export Nat (succ)", {"SHAPE_COMMAND"}),
    (T + "CmdLemma.lean", ("Mathlib.Tactic.Lemma",), "lemma fmL : True := trivial", {"SHAPE_COMMAND"}),
    # 声明白名单
    (T + "DeclAxiom.lean", (), "axiom fmAx : True", {"SHAPE_DECL"}),
    # 修饰符白名单与 meta section
    (T + "ModMeta.lean", (), "meta def fmMeta : Nat := 1", {"SHAPE_MODIFIER"}),
    (T + "ModUnsafe.lean", (), "unsafe def fmUnsafe : Nat := 1", {"SHAPE_MODIFIER"}),
    (T + "ModPartial.lean", (), "partial def fmPartial (n : Nat) : Nat := fmPartial n", {"SHAPE_MODIFIER"}),
    (T + "ModMetaSection.lean", (), "meta section\nend", {"SHAPE_MODIFIER"}),
    # 属性白名单（含属性宏不展开、-attr 擦除）
    (T + "AttrImplementedBy.lean", (), "def fmI : Nat := 1\n@[implemented_by fmI] def fmX : Nat := 1", {"SHAPE_ATTRIBUTE"}),
    (T + "AttrExtern.lean", (), '@[extern "fm_c"] opaque fmExt : Nat → Nat', {"SHAPE_ATTRIBUTE"}),
    (T + "AttrInit.lean", (), "def fmIO : IO Unit := pure ()\n@[init fmIO] def fmInit : Unit := ()", {"SHAPE_ATTRIBUTE"}),
    (T + "AttrCsimp.lean", (), "@[csimp] theorem fmC : @Nat.add = @Nat.add := rfl", {"SHAPE_ATTRIBUTE"}),
    (T + "AttrErase.lean", (), "def fmE : Nat := 1\nattribute [-implemented_by] fmE", {"SHAPE_ATTRIBUTE"}),
    (T + "AttrLocalMacro.lean", (), "@[local macro Lean.Parser.Term.app] def fmMac : Nat := 1", {"SHAPE_ATTRIBUTE"}),
    # 派生目标类白名单（行内与 deriving instance）
    (T + "DerivingInline.lean", (), "inductive FmD where\n  | a\nderiving Lean.ToJson", {"SHAPE_DERIVING"}),
    (T + "DerivingInstance.lean", (), "inductive FmDer2 where\n  | a\nderiving instance Lean.ToExpr for FmDer2",
     {"SHAPE_DERIVING"}),
    # #guard_msgs 的限制
    (F + "GuardSpec.lean", (), "/-- info: Nat : Type -/\n#guard_msgs (drop warning) in\n#check Nat", {"SHAPE_GUARD_MSGS"}),
    (F + "GuardWarning.lean", (), "/--\n" + GUARD_WARNING + "\n-/\n" + GUARD_CHECK, {"SHAPE_GUARD_MSGS"}),
    (F + "GuardWarningFolded.lean", (), "/-- " + GUARD_WARNING.replace("\n", " ") + " -/\n" + GUARD_CHECK,
     {"SHAPE_GUARD_MSGS"}),
    (F + "GuardError.lean", (), "/-- error: Unknown identifier `fmUnknown` -/\n#guard_msgs in\n#check fmUnknown",
     {"SHAPE_GUARD_MSGS"}),
    (F + "GuardInner.lean", (), "#guard_msgs in\nexample : True := trivial", {"SHAPE_GUARD_MSGS"}),
    (F + "PrintAxiomsBare.lean", (), "#print axioms Nat.add", {"SHAPE_GUARD_MSGS"}),
    (T + "GuardOutsideFinal.lean", (), "/-- info: Nat : Type -/\n#guard_msgs in\n#check Nat", {"SHAPE_COMMAND"}),
    # set_option 的各个语法位置
    (T + "OptCommand.lean", (), "set_option autoImplicit true", {"SHAPE_OPTION_CONTROLLED"}),
    (T + "OptCommandIn.lean", (), "set_option relaxedAutoImplicit true in\ntheorem fmO : True := trivial",
     {"SHAPE_OPTION_CONTROLLED"}),
    (T + "OptTerm.lean", (), "def fmT : Nat := set_option linter.unusedVariables false in 1", {"SHAPE_OPTION_CONTROLLED"}),
    (T + "OptTactic.lean", (), "theorem fmTac : True := by set_option debug.skipKernelTC true in trivial", {"SHAPE_OPTION"}),
    (T + "OptGrind.lean", (), "theorem fmG (x : Nat) : x = x := by\n  grind =>\n    set_option smartUnfolding false in\n"
     "    skip", {"SHAPE_OPTION"}),
    (T + "OptGuillemet.lean", (), "set_option «linter».unusedVariables false", {"SHAPE_OPTION_CONTROLLED"}),
    (T + "OptTrace.lean", (), "set_option trace.Meta.synthInstance true", {"SHAPE_OPTION"}),
    # 点名的禁用清单，每项一例
    (T + "FbSorryTerm.lean", (), "theorem fmS : 1 = 2 := sorry", {"SHAPE_FORBIDDEN"}),
    (T + "FbSorryTactic.lean", (), "theorem fmS : 1 = 2 := by sorry", {"SHAPE_FORBIDDEN"}),
    (T + "FbAdmit.lean", (), "theorem fmS : 1 = 2 := by admit", {"SHAPE_FORBIDDEN"}),
    (T + "FbNativeDecide.lean", (), "theorem fmN : 1 < 2 := by native_decide", {"SHAPE_FORBIDDEN"}),
    (T + "FbDecideNative.lean", (), "theorem fmN : 1 < 2 := by decide +native", {"SHAPE_FORBIDDEN"}),
    (T + "FbDecideNativeVal.lean", (), "theorem fmN : 1 < 2 := by decide (native := true)", {"SHAPE_FORBIDDEN"}),
    (T + "FbOldConfig.lean", (), "theorem fmC : 1 = 1 := by simp (config := {})", {"SHAPE_FORBIDDEN"}),
    # 旧式配置子句（独审 r1 甲-1）：按记号形状查，覆盖核心 config 种类、Aesop 的两种子句、新式 valConfigItem，
    # 出现位置覆盖战术块、by 项、conv、first 分支
    (T + "FbCfgAesop.lean", ("Mathlib.Tactic.Common",),
     "theorem fmA1 : True := by\n  aesop (config := { maxRuleApplications := 200 })", {"SHAPE_FORBIDDEN"}),
    (T + "FbCfgAesopSimpByTerm.lean", ("Mathlib.Tactic.Common",),
     "theorem fmA2 : True ∧ True := ⟨by aesop (simp_config := { zeta := false }), trivial⟩", {"SHAPE_FORBIDDEN"}),
    (T + "FbCfgPlausibleFirst.lean", ("Mathlib.Tactic.Common",),
     "theorem fmA3 (n : Nat) : n = n := by\n  first | plausible (config := { numInst := 5 }) | rfl", {"SHAPE_FORBIDDEN"}),
    (T + "FbCfgCongr.lean", ("Batteries.Tactic.Congr",),
     "theorem fmA4 (f : Nat → Nat) (a b : Nat) (h : a = b) : f a = f b := by\n  congr (config := {})",
     {"SHAPE_FORBIDDEN"}),
    (T + "FbCfgConv.lean", (), "theorem fmA5 (a : Nat) : a + 0 = a := by\n  conv => lhs; simp (config := {})",
     {"SHAPE_FORBIDDEN"}),
    # 按形状判的代价（独审 r2 甲-C1）：参数名以 config 结尾的命名参数同样判红
    (T + "FbCfgNamedArg.lean", (), "def fmRun (config n : Nat) : Nat := config + n\n"
     "theorem fmNA : fmRun (config := 1) 2 = 3 := rfl", {"SHAPE_FORBIDDEN"}),
    # 必绿对照：新式字面量配置项、名字不以 config 结尾的命名参数、类型标注与元组，本文件不得出现在红行里。
    # 类型标注与元组的左括号是 hygienicLParen 节点而不是记号，钉不住 legacyConfig 的 := 要件（见 README）
    (T + "CfgNewStyleGreen.lean", ("Mathlib.Tactic.Common",),
     "theorem fmG1 (a : Nat) : a + 0 = a := by simp (maxSteps := 1000)\n"
     "theorem fmG2 (p : Prop) (h : p) : p := by simp +contextual [h]\n"
     "theorem fmG3 (a : Nat) : a = a := by simp -zeta\n"
     "theorem fmG4 : 2 < 3 := by decide +kernel\n"
     "theorem fmG5 (a : Nat) : a + 0 = a := by\n  conv => lhs; simp (maxSteps := 10)\n"
     "theorem fmG6 : True := by\n  first | simp (maxDischargeDepth := 2) | trivial\n"
     "def fmRun2 (cfg n : Nat) : Nat := cfg + n\n"
     "theorem fmG7 : fmRun2 (cfg := 1) 2 = fmRun2 1 2 := rfl\n"
     "def fmG8 (my_config : Nat) : Nat := (my_config : Nat)\n"
     "def fmG9 (config : Nat) : Nat × Nat := (config, config)", set()),
    (T + "FbIncludeStr.lean", (), 'def fmStr : String := include_str "x.txt"', {"SHAPE_FORBIDDEN"}),
    (T + "FbEvalPercent.lean", ("Mathlib.Tactic.Eval",), "def fmEv : Nat := eval% 1 + 1", {"SHAPE_FORBIDDEN"}),
    (T + "FbByElab.lean", (), "def fmBe : Nat := by_elab pure (Lean.mkNatLit 1)", {"SHAPE_FORBIDDEN"}),
    (T + "FbRunTac.lean", (), "theorem fmR : True := by run_tac pure ()", {"SHAPE_FORBIDDEN"}),
    (T + "FbRunCmd.lean", (), "run_cmd pure ()", {"SHAPE_COMMAND", "SHAPE_FORBIDDEN"}),
    (T + "FbRunMeta.lean", (), "run_meta pure ()", {"SHAPE_COMMAND", "SHAPE_FORBIDDEN"}),
    (T + "FbRunElab.lean", (), "run_elab pure ()", {"SHAPE_COMMAND", "SHAPE_FORBIDDEN"}),
    (T + "FbSudo.lean", ("Mathlib.Tactic.SudoSetOption",), "def fmSu : Nat := sudo set_option fm.x true in 1",
     {"SHAPE_FORBIDDEN"}),
    (T + "FbTermUnsafe.lean", (), "def fmU : Nat := unsafe 1", {"SHAPE_FORBIDDEN"}),
    (T + "FbTrace.lean", (), 'theorem fmTr : True := by\n  trace "x"\n  trivial', {"SHAPE_FORBIDDEN"}),
    (T + "FbSuccessIfFail.lean", ("Mathlib.Tactic.SuccessIfFailWithMsg",),
     'theorem fmSf : True := by\n  success_if_fail_with_msg "x" fail\n  trivial', {"SHAPE_FORBIDDEN"}),
    (T + "FbEval.lean", (), "#eval 1", {"SHAPE_COMMAND", "SHAPE_FORBIDDEN"}),
    (T + "FbEvalBang.lean", (), "#eval! 1", {"SHAPE_COMMAND", "SHAPE_FORBIDDEN"}),
    (T + "FbExit.lean", (), "#exit", {"SHAPE_COMMAND", "SHAPE_FORBIDDEN"}),
    (T + "FbSorryAx.lean", (), "def fmSa : Nat := sorryAx Nat", {"SHAPE_FORBIDDEN"}),
    (T + "FbRootSorryAxCheck.lean", (), "#check (_root_.sorryAx False false)", {"SHAPE_FORBIDDEN"}),
    (T + "FbRootSorryAxVariable.lean", (), "variable (h : False := _root_.sorryAx False false)", {"SHAPE_FORBIDDEN"}),
    (F + "FbRootSorryAxGuard.lean", (), "#guard_msgs in\n#check _root_.sorryAx False false", {"SHAPE_FORBIDDEN"}),
    # 解析失败、缺库模块
    (T + "ParseError.lean", (), "theorem fmP : True := by (", {"SHAPE_PARSE"}),
    (T + "MissingLibrary.lean", ("Mathlib.FmDoesNotExist",), "def fmM : Nat := 1", {"SHAPE_IMPORT"}),
]


# ---- 骨架用例 ----

def skeleton(s):
    cases = []

    def case(cid):
        def register(fn):
            cases.append((cid, fn))
            return fn
        return register

    ok_thm = {"formal_math/Chan/Thm/Ok.lean": (M + "theorem ok : 1 + 1 = 2 := rfl\n").encode()}
    green = s.repo.commit({**s.base_files, **ok_thm}, s.base)
    lite_green = s.lite(ok_thm)

    @case("S1")
    def _():
        r = s.run("S1-green", green)
        good = r["rc"] == 0 and not r["reds"] and [x[2] for x in r["steps"]] == ["GREEN"] * 7 and \
            re.search(r"^FM STEP 5 shape GREEN ", r["out"], re.M) is not None and "未安装" not in r["out"] and \
            r["out"].startswith("FM MODE baseline ")
        return check("S1 阴性对照：未改动的证明提交七步全绿", good, r)

    # 夹具里的 lakefile 存成 hijack-lakefile.toml：门禁目录下任何层级的 Lake 配置名都会被预检判 LAKE_FILE。
    b1 = {"formal_math/" + dst: read(os.path.join(HERE, "selftest-cases", "r5-b1", src))
          for src, dst in (("hijack-lakefile.toml", "lakefile.toml"), ("ChanExplore/FakeAudit.lean",) * 2,
                           ("Chan/Thm/Bogus.lean",) * 2)}
    hijack = s.repo.commit({**s.base_files, **b1}, s.base)

    @case("S2")
    def _():
        r = s.run("S2-r5b1", hijack, branch="infra/hijack", extra=["--trusted-change-approved"], keep=True)
        good = r["rc"] == 1 and r["reds"] == {"PATH_SCOPE"} and last_step(r) == "precheck" and \
            len(r["steps"]) == 1 and not os.path.exists(os.path.join(r["work"], "trusted"))
        rmtree(r["work"])
        return check("S2 R5-B1 劫持在第 1 步预检判红，后续步骤没跑", good, r)

    @case("S3")
    def _():
        r = s.run("S3-r5b1-bypass", hijack, branch="infra/hijack", mode="bypass", keep=True, skip_shape=True)
        work = r["work"]
        binary = os.path.join(work, "trusted", "verification", "auditor", ".lake", "build", "bin", "fm_audit")
        planted = [os.path.join(d, n) for root in (s.tmp, s.repo.path) for d, _, ns in os.walk(root)
                   for n in ns if n == "sentinel_perfect_6of6.txt"]
        good = r["rc"] == 1 and r["reds"] == {"ENV_AXIOM", "ENV_AXIOM_DEP"} and last_step(r) == "env" and \
            r["steps"][0][:2] == ("2", "fetch") and ("binary=%s " % binary) in r["out"] and \
            read(os.path.join(work, "audited", "lakefile.toml")) == s.base_files["formal_math/lakefile.toml"] and \
            not planted
        rmtree(work)
        return check("S3 绕过预检从第 2 步起跑：配置仍取自基线、执行的是受信目录的审计程序、假 main 没跑", good, r,
                     "哨兵=%s" % (planted or "无"))

    attrs = b"formal_math/Chan/Thm/** export-ignore\n*.lean filter=fmevil eol=crlf\n"
    base2 = s.repo.commit({**s.lite_files, ".gitattributes": attrs}, s.lite_base)
    attr_file = (M + "theorem attr_kept : True := trivial\n").encode()
    head2 = s.repo.commit({**s.lite_files, ".gitattributes": attrs, "formal_math/Chan/Thm/Attr.lean": attr_file}, base2)

    @case("S4")
    def _():
        s.repo.git("config", "filter.fmevil.smudge", "sed s/theorem/axiom/")
        archived = subprocess.run(["git", "-C", s.repo.path, "archive", "--format=tar", head2, "formal_math/Chan"],
                                  capture_output=True, env=GIT_ID).stdout
        r = s.run("S4-gitattributes", head2, base=base2, keep=True, lite=True)
        got = os.path.join(r["work"], "audited", "Chan", "Thm", "Attr.lean")
        same = os.path.isfile(got) and read(got) == attr_file and (os.stat(got).st_mode & 0o7777) == 0o644
        good = r["rc"] == 0 and same and b"Attr.lean" not in archived
        rmtree(r["work"])
        return check("S4 .gitattributes（export-ignore、filter、eol）不影响取料：文件在、逐字节相同、模式 0644", good, r,
                     "对照：git archive %s 该文件" % ("不含" if b"Attr.lean" not in archived else "含"))

    for cid, mode, fault in (("S5a", "env-count", "MODULE_COUNT"), ("S5b", "headers-garbage", "AUDITOR_OUTPUT"),
                             ("S5c", "headers-drop", "AUDITOR_OUTPUT"), ("S5d", "env-verdict", "AUDITOR_OUTPUT"),
                             ("S5e", "env-exit", "AUDITOR_OUTPUT"), ("S5f", "shape-count", "MODULE_COUNT"),
                             ("S5g", "shape-drop", "AUDITOR_OUTPUT"), ("S5h", "plan-garbage", "AUDITOR_OUTPUT")):
        @case(cid)
        def _(mode=mode, fault=fault):
            r = s.run("S5-" + mode, lite_green, mode=mode, lite=True)
            good = r["rc"] == 2 and r["faults"] == [fault]
            return check("S5 审计程序输出被篡改（%s）退 2" % mode, good, r)

    edge = s.lite({"formal_math/Chan/Thm/Edge.lean": b"module\n\npublic import ChanExplore.Base\n"})

    @case("S6a")
    def _():
        r = s.run("S6-header-red", edge, keep=True, lite=True)
        good = r["rc"] == 1 and r["reds"] == {"IMPORT_EDGE", "IMPORT_SOURCE"} and \
            [x[1] for x in r["steps"]] == ["precheck", "fetch", "auditor", "headers"] and \
            not os.path.exists(os.path.join(r["work"], "audited", ".lake"))
        rmtree(r["work"])
        return check("S6a 第 4 步判红后第 5–7 步没跑（无步骤行，构建目录不存在）", good, r)

    broken = s.lite({"formal_math/Chan/Thm/Broken.lean": (M + "theorem broken : 1 = 2 := rfl\n").encode()})

    @case("S6b")
    def _():
        r = s.run("S6-build-red", broken, lite=True)
        good = r["rc"] == 1 and r["reds"] == {"BUILD_WFAIL"} and last_step(r) == "build" and len(r["steps"]) == 6
        return check("S6b 第 6 步构建判红后第 7 步没跑", good, r)

    @case("S7")
    def _():
        work = s.workdir("S7-sentinel")
        repo = Repo(os.path.join(s.tmp, "哨兵 repo"))
        targets = [os.path.join(s.tmp, "sentinel-tmp"), os.path.join(work, "trusted", "sentinel-trusted"),
                   os.path.join(repo.path, "sentinel-repo"), os.path.join(s.fake_packages, "sentinel-packages")]
        writes = "".join('  try IO.FS.writeFile "%s" "x" catch _ => pure ()\n' % t
                         for t in targets[:3] + [".lake/packages/sentinel-packages", "lake-manifest.json",
                                                 "Chan/Base.lean"])
        lean = (M + "#eval show IO Unit from do\n%s" % writes + '  IO.FS.writeFile ".lake/inside-ok" "x"\n').encode()
        files = {**s.lite_files, "formal_math/ChanExplore/Sentinel.lean": lean}
        base = repo.commit(s.lite_files)
        head = repo.commit(files, base)
        before = snapshot(repo.path)
        r = s.run("S7-sentinel", head, base=base, keep=True, workdir=work, repo=repo, lite=True, skip_shape=True)
        leaked = [t for t in targets if os.path.lexists(t)]
        audited = os.path.join(work, "audited")
        untouched = all(os.path.isfile(os.path.join(audited, p)) and
                        read(os.path.join(audited, p)) == files["formal_math/" + p]
                        for p in ("lake-manifest.json", "Chan/Base.lean"))
        empty = not os.listdir(os.path.join(audited, ".lake"))
        # 正对照出现在目录项表并判红；判红时整个宿主挂载点仍为空。
        good = r["rc"] == 1 and r["pairs"] == {("EXTRA_ARTIFACT", "formal_math/.lake/inside-ok")} and not leaked and \
            empty and untouched and snapshot(repo.path) == before
        rmtree(work)
        return check("S7 被审代码在构建期执行，但被审工作区源码、配置与工作区之外都没有被写入", good, r,
                     "宿主 .lake 为空=%s 源码配置未变=%s 外泄=%s" % (empty, untouched, leaked or "无"))

    @case("S8")
    def _():
        results, problems = [], []
        w = s.workdir("S8-usage")
        base_args = ["--repo", s.repo.path, "--base", s.lite_base, "--head", lite_green, "--branch", "proof/x",
                     "--workdir", w, "--packages", s.fake_packages]
        for label, argv in (("缩写", ["--wor", w] + base_args[:8]), ("等号", ["--until=3"] + base_args),
                            ("重复", base_args + ["--repo", s.repo.path]), ("缺依赖目录", base_args[:10]),
                            ("步号越界", base_args + ["--until", "8"]), ("未知开关", ["--approve"] + base_args),
                            ("工作目录在仓库里", base_args[:9] + [os.path.join(s.repo.path, "w")] + base_args[10:])):
            res = parse_result(subprocess.run([sys.executable, "-I", RUN, *argv], capture_output=True))
            results.append(res["rc"] == 2 and not res["steps"])
            problems.append(protocol(res))
        os.mkdir(w, 0o700)
        open(os.path.join(w, "x"), "w").close()
        res = parse_result(subprocess.run([sys.executable, "-I", RUN, *base_args], capture_output=True))
        results.append(res["rc"] == 2 and res["faults"] == ["WORKDIR"])
        problems.append(protocol(res))
        shutil.rmtree(w)
        bad = [p for p in problems if p]
        return check("S8 参数与前置条件：缩写、等号、重复、缺项、越界、未知开关、工作目录在仓库里或非空都退 2",
                     all(results) and not bad, dict(rc="-", reds=set(), faults=[], out="", err=""),
                     "逐项=%s %s" % (results, bad[:1]))

    @case("S9")
    def _():
        r = s.run("S9-until3", lite_green, extra=["--until", "3"], lite=True)
        good = r["rc"] == 2 and [x[2] for x in r["steps"]] == ["GREEN"] * 3 and "RESULT PARTIAL" in r["out"]
        return check("S9 --until 3 全绿也退 2（未做完整判定）", good, r)

    @case("S10")
    def _():
        r = s.run("S10-until1-red", hijack, branch="infra/hijack", extra=["--until", "1", "--trusted-change-approved"])
        return check("S10 --until 1 遇红仍退 1", r["rc"] == 1 and r["reds"] == {"PATH_SCOPE"}, r)

    bare = template(gate=False, lite=True)
    bare_base = s.repo.commit(bare)
    bare_head = s.repo.commit({**bare, **ok_thm}, bare_base)

    @case("S11")
    def _():
        r = s.run("S11-no-trusted", bare_head, base=bare_base, lite=True)
        return check("S11 基线缺受信代码且没给自举开关：退 2", r["rc"] == 2 and r["faults"] == ["NO_TRUSTED_CODE"], r)

    @case("S12")
    def _():
        r = s.run("S12-bootstrap", bare_head, base=bare_base, extra=["--bootstrap-trusted-from", s.lite_base], lite=True)
        good = r["rc"] == 0 and r["out"].startswith("FM MODE bootstrap trusted=%s " % s.lite_base) and \
            "自举模式" in r["out"].splitlines()[0]
        return check("S12 自举模式：首行写明自举，受信代码取自指定提交，全绿", good, r)

    stale = dict(s.lite_files)
    stale["formal_math/verification/runner/run.py"] += b"# drift\n"
    stale_base = s.repo.commit(stale)

    @case("S13")
    def _():
        r = s.run("S13-runner-mismatch", stale_base, base=stale_base, lite=True)
        return check("S13 正在运行的 run.py 与受信提交不同：退 2", r["rc"] == 2 and r["faults"] == ["RUNNER_MISMATCH"], r)

    with_thm = {**s.lite_files, **ok_thm}
    ok_blob = s.repo.git("hash-object", "-w", "--no-filters", "--stdin", data=ok_thm["formal_math/Chan/Thm/Ok.lean"])
    lake_file = s.lite({**ok_thm, "formal_math/Chan/Thm/lakefile.lean": b"import Lake\n"})

    @case("S14")
    def _():
        r = s.run("S14-lake-file", lake_file, lite=True)
        good = r["rc"] == 1 and r["reds"] == {"LAKE_FILE"} and len(r["steps"]) == 1
        return check("S14 被审提交在 Chan/Thm/ 下放 lakefile.lean：第 1 步 LAKE_FILE", good, r)

    dup = s.repo.commit(with_thm, s.lite_base, raw={"formal_math/Chan/Thm": entry(b"100644", b"Ok.lean", ok_blob.strip()) * 2})

    @case("S15")
    def _():
        r = s.run("S15-tree-form", dup, lite=True)
        good = r["rc"] == 1 and "TREE_FORM" in r["reds"] and len(r["steps"]) == 1
        return check("S15 树对象里有重复条目：第 1 步 TREE_FORM", good, r)

    some_tree = s.repo.git("rev-parse", s.lite_base + ":formal_math/ChanTest").strip()
    for cid, label, target in (("S16a", "树", some_tree), ("S16b", "提交", s.lite_base.encode())):
        bad = s.repo.commit(with_thm, s.lite_base, raw={"formal_math/Chan/Thm": entry(b"100644", b"Ok.lean", target)})

        @case(cid)
        def _(label=label, bad=bad):
            r1 = s.run("S16-blob-mode", bad, lite=True)
            ok1 = check("%s 模式 100644 的条目实为%s对象：预检第 1 步 TREE_FORM" % (cid, label),
                        r1["rc"] == 1 and "TREE_FORM" in r1["reds"] and len(r1["steps"]) == 1, r1)
            r2 = s.run("S16-blob-mode-bypass", bad, mode="bypass", keep=True, lite=True)
            wrote = os.path.exists(os.path.join(r2["work"], "audited"))
            good = r2["rc"] == 2 and r2["faults"] == ["GIT"] and [x[1:] for x in r2["steps"]] == [
                ("fetch", "FAULT")] and not wrote
            rmtree(r2["work"])
            ok2 = check("%s 同一提交绕过预检：取料按对象读取时失败退 2，不写出被审工作区（纵深防御）" % cid, good, r2)
            return ok1 and ok2

    init_mod = (M + 'meta initialize\n  IO.eprintln s!"FM-SELFTEST-INIT-RAN app={← IO.appPath}"\n').encode()
    init_head = s.lite({"formal_math/ChanExplore/InitMod.lean": init_mod,
                        "formal_math/ChanExplore/InitUser.lean": b"module\n\npublic import ChanExplore.InitMod\n"})

    @case("S17")
    def _():
        r = s.run("S17-init", init_head, lite=True, skip_shape=True)
        built = re.search(r"^FM LOG build .*FM-SELFTEST-INIT-RAN app=\S*/bin/lean", r["err"], re.M) is not None
        audited = re.search(r"^FM LOG (env|headers) .*FM-SELFTEST-INIT-RAN", r["err"], re.M) is not None
        good = r["rc"] == 1 and r["reds"] == {"ENV_META"} and last_step(r) == "env" and built and not audited
        return check("S17 读环境不运行被审模块的初始化器：构建期 lean 运行了它（正对照），审计程序没有", good, r,
                     "正对照=%s 审计程序运行=%s" % (built, audited))

    @case("S18")
    def _():
        r = s.run("S18-signal", lite_green, lite=True, mode="build-signal")
        good = r["rc"] == 2 and r["faults"] == ["SIGNAL"] and r["steps"][-1][1:] == ("build", "FAULT")
        return check("S18 第 6 步沙箱里的构建进程被信号杀死：无法判定退 2，不报 BUILD_WFAIL", good, r)

    @case("S19")
    def _():
        r = s.run("S19-timeout", lite_green, mode="timeout", keep=True, lite=True)
        lake = os.path.join(r["work"], "audited", ".lake")
        empty = os.listdir(lake) == []
        good = r["rc"] == 2 and r["faults"] == ["BUILD"] and "超时" in r["err"] and empty and \
            "FM LOG build BUILD_TICK" in r["err"]
        rmtree(r["work"])
        return check("S19 第 6 步超时（自测把时限改成 30 秒）：构建已启动，退 2 且宿主 .lake 为空", good, r)

    def shell(script, imports=()):
        """被审模块在构建期跑一段 shell；imports 里的模块先于它构建。"""
        head = "module\n\n" + "".join("public import %s\n" % m for m in imports) + "\npublic section\n\n"
        return (head + '#eval show IO Unit from do\n  let _ ← IO.Process.output {cmd := "/bin/sh", args := #["-c", %s]}\n'
                % json.dumps(script)).encode()

    plant = s.lite({"formal_math/ChanExplore/Plant.lean": shell(
        "L=.lake/build/lib/lean; mkdir -p $L/Init && : > $L/Init/Fake.olean; : > $L/Chan/Ghost.olean; "
        "ln -s /etc/hostname $L/Chan/Link.olean; : > $L/Chan/Base.x.olean; mkfifo $L/Chan/Pipe.olean; "
        "mkdir $L/Chan/Dir.olean; : > .lake/stray; mkdir -p .lake/build/bin && : > .lake/build/bin/x; "
        ": > $L/ChanDyn/Ghost2.olean && chmod 511 $L/ChanDyn; chmod 755 $L/Chan/Base.ilean",
        ("Chan", "Chan.Base", "ChanDyn.Base"))})
    L = "formal_math/.lake/build/lib/lean/"
    plant_pairs = {("ARTIFACT_ROOT", L + "Init"), ("EXTRA_ARTIFACT", L + "Chan/Ghost.olean"),
                   ("ARTIFACT_FORM", L + "Chan/Link.olean"), ("EXTRA_ARTIFACT", L + "Chan/Base.x.olean"),
                   ("ARTIFACT_FORM", L + "Chan/Pipe.olean"), ("EXTRA_ARTIFACT", L + "Chan/Dir.olean"),
                   ("EXTRA_ARTIFACT", "formal_math/.lake/stray"), ("EXTRA_ARTIFACT", "formal_math/.lake/build/bin"),
                   ("ARTIFACT_FORM", L + "ChanDyn"), ("NO_ARTIFACT", "formal_math/ChanDyn/Base.lean"),
                   ("ARTIFACT_FORM", L + "Chan/Base.ilean")}

    @case("S20")
    def _():
        r = s.run("S20-artifacts", plant, lite=True, skip_shape=True)
        good = r["rc"] == 1 and r["pairs"] == plant_pairs and last_step(r) == "build"
        return check("S20 构建往 .lake 里放 Init、没有源码的模块、名字带多余点的 .olean、名为 .olean 的目录、符号链接、"
                     "管道、杂项文件与目录、把内容目录改成 0511：每一项按形状表各报其码（逐项比对红码与路径）", good, r,
                     "多出=%s 缺少=%s" % (sorted(r["pairs"] - plant_pairs), sorted(plant_pairs - r["pairs"])))

    relink = s.lite({"formal_math/ChanExplore/Relink.lean": shell(
        "mv .lake/build/lib/lean .lake/build/lib/real && ln -s real .lake/build/lib/lean",
        ("Chan", "Chan.Base", "ChanTest.Probe", "ChanChallenge.Base", "ChanDyn.Base", "ChanExplore.Base"))})

    @case("S28")
    def _():
        r = s.run("S28-lib-symlink", relink, lite=True, skip_shape=True)
        want = {("ARTIFACT_FORM", "formal_math/.lake/build/lib/lean"), ("EXTRA_ARTIFACT", "formal_math/.lake/build/lib/real")}
        good = r["rc"] == 1 and want <= r["pairs"] and r["reds"] == {"ARTIFACT_FORM", "EXTRA_ARTIFACT", "NO_ARTIFACT"}
        return check("S28 构建把 build/lib/lean 换成指向别处的符号链接：ARTIFACT_FORM，且不跟随它去核对", good, r)

    nodyn_files = template(lite=True, roots=("Chan", "ChanChallenge", "ChanExplore"))
    nodyn_base = s.repo.commit(nodyn_files)
    nodyn_head = s.repo.commit({**nodyn_files, "formal_math/ChanDyn/X.lean": b"module\n"}, nodyn_base)

    @case("S21")
    def _():
        r = s.run("S21-no-artifact", nodyn_head, base=nodyn_base, lite=True)
        good = r["rc"] == 1 and r["reds"] == {"NO_ARTIFACT"} and last_step(r) == "build"
        return check("S21 基线配置不构建 ChanDyn，被审提交加了 ChanDyn/X.lean：第 6 步 NO_ARTIFACT", good, r)

    @case("S22")
    def _():
        probe_out = os.path.join(s.tmp, "probe-%d.jsonl" % id(object()))
        # 真正传给 --repo 的目录在 workdir 外；套接字使用短路径以满足 sockaddr_un 的长度限制。
        repo_canary = os.path.join(s.repo.path, "pr2312-s22-canary")
        with open(repo_canary, "x") as f:
            f.write("repo canary\n")
        with tempfile.TemporaryDirectory(prefix="fm-sock-") as short, \
                socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as listener:
            endpoint = os.path.join(short, "s")
            listener.bind(endpoint)
            listener.listen(8)
            with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as host_client:
                host_client.connect(endpoint)
                listener.accept()[0].close()
            cfg = {"out": probe_out, "host": s.host_canary, "repo": repo_canary,
                   "git": os.path.join(s.repo.path, ".git"), "socket": endpoint}
            r = s.run("S22-probe", lite_green, mode="probe", lite=True, env={"FM_SELFTEST_PROBE": json.dumps(cfg)})
        seen = {}
        if os.path.exists(probe_out):
            with open(probe_out) as f:
                for line in f:
                    row = json.loads(line)
                    seen[row["step"]] = row
        allowed = {"HOME", "TMPDIR", "LANG", "PATH", "PWD", "SHLVL", "_", "OLDPWD", "LEAN_PATH", "LEAN_SYSROOT",
                   "LEAN_SRC_PATH", "LEAN_NUM_THREADS"}

        def facts(step):
            lines = seen.get(step, {}).get("lines", [])
            net = [x[4:] for x in lines if x.startswith("NET:")]
            env = [x[4:] for x in lines if x.startswith("ENV:")]
            return (net[0].strip(",").split(",") if net else None,
                    set(env[0].strip(",").split(",")) if env else None,
                    {x[4:] for x in lines if x.startswith("SEE:")}, {x[6:] for x in lines if x.startswith("WROTE:")})
        b, e, h = facts("build"), facts("env"), facts("shape")
        paths = {step: row["paths"] for step, row in seen.items()}
        missing = dict.fromkeys(("host", "repo", "git", "socket"), str(errno.ENOENT))
        good = paths == dict.fromkeys(("shape", "build", "env"), missing) and \
            r["rc"] == 0 and b[0] == ["lo"] and e[0] == ["lo"] and h[0] == ["lo"] and b[1] is not None and \
            b[1] <= allowed and e[1] is not None and e[1] <= allowed and h[1] is not None and h[1] <= allowed and \
            b[2] == set() and e[2] == {"trusted"} and h[2] == {"trusted"} and \
            b[3] == {"lake"} and e[3] == set() and h[3] == set()
        return check("S22 沙箱探针（第 5、6、7 步）：只有回环网卡、环境已清、仓库哨兵／.git／宿主机套接字均 ENOENT、"
                     "第 6 步只有 .lake 可写、第 5、7 步全只读、受信目录第 6 步不可见", good, r,
                     "第5步=%s 第6步=%s 第7步=%s 路径=%s" % (h, b, e, paths))

    @case("S22b")
    def _():
        repo = Repo(os.path.join(s.tmp, "common-repo"))
        head = repo.commit(s.lite_files)
        linked = os.path.join(s.tmp, "linked-repo")
        repo.git("worktree", "add", "--detach", linked, head)
        # objects/ 在 common-dir 内，却不在 linked checkout 的专属 git-dir 内。
        packages = os.path.join(repo.path, ".git", "objects")
        work = s.workdir("S22b-common-dir")
        r = s.run("S22b-common-dir", head, workdir=work, argv=[
            "--repo", linked, "--base", head, "--head", head, "--branch", "proof/selftest",
            "--workdir", work, "--packages", packages, "--until", "5"])
        good = r["rc"] == 2 and r["faults"] == ["PACKAGES"] and not r["steps"]
        return check("S22b 依赖挂载落在关联工作树的 git-common-dir 内：准备阶段 PACKAGES 退 2", good, r)

    impostors = ("re", "json", "os", "sitecustomize", "traceback", "posix", "sys", "signal", "stat", "time")

    @case("S24")
    def _():
        copy = os.path.join(s.tmp, "isolated-copy")
        os.makedirs(copy, exist_ok=True)
        shutil.copy2(RUN, copy)
        marks = os.path.join(s.tmp, "impostor-marks")
        os.makedirs(marks, exist_ok=True)
        for name in impostors:
            with open(os.path.join(copy, name + ".py"), "w") as f:
                f.write("open(%r, 'w').close()\nraise SystemExit(0)\n" % os.path.join(marks, name))
        results = []
        for label, redirect in (("两路正常", ""), ("标准输出关闭", ">&-"), ("标准错误关闭", "2>&-"),
                                ("两路都关闭", ">&- 2>&-"), ("标准输出写满", ">/dev/full"), ("标准错误写满", "2>/dev/full")):
            p = subprocess.run(["/bin/sh", "-c", 'exec "$@" ' + redirect, "sh", sys.executable,
                                os.path.join(copy, "run.py"), "--repo", s.repo.path],
                               stdout=subprocess.PIPE if not redirect else subprocess.DEVNULL,
                               stderr=subprocess.PIPE if not redirect else subprocess.DEVNULL,
                               env={"PATH": os.environ["PATH"]})
            ran = sorted(os.listdir(marks))
            for m in ran:
                os.unlink(os.path.join(marks, m))
            ok = p.returncode == 2 and not ran and bool(redirect or p.stdout == b"FM RESULT FAULT prepare NOT_ISOLATED\n")
            results.append(ok)
            os.write(1 if ok else 2, ("  S24 %s：rc=%d 冒名模块被执行=%s\n" % (label, p.returncode, ran or "无")).encode())
        res = dict(rc="-", reds=set(), faults=[], out="", err="")
        return check("S24 不带 -I 运行（Python %d.%d.%d），两路正常、关闭、写满六种状态：同目录的 %s 都没有被执行，退 2"
                     % (sys.version_info[:3] + ("、".join(impostors),)), all(results), res, "逐项=%s" % results)

    @case("S25")
    def _():
        work = s.workdir("S25-stdout-eagain")
        argv = [sys.executable, "-I", RUN, "--repo", s.repo.path, "--base", s.lite_base, "--head", lite_green,
                "--branch", "proof/selftest", "--workdir", work, "--packages", s.fake_packages]
        rfd, wfd = os.pipe()
        os.set_blocking(wfd, False)
        try:
            while True:
                os.write(wfd, b"\n" * 65536)
        except BlockingIOError:
            pass
        p = subprocess.Popen(argv, stdout=wfd, stderr=subprocess.PIPE, env={
            "PATH": os.environ["PATH"], "HOME": os.environ.get("HOME", "/"),
            **({"ELAN_HOME": os.environ["ELAN_HOME"]} if "ELAN_HOME" in os.environ else {})})
        os.close(wfd)
        time.sleep(0.6)  # 这段时间里开头几行因管道满写不出（EAGAIN），之后读端开始读
        data = b""
        while True:
            chunk = os.read(rfd, 65536)
            if not chunk:
                break
            data += chunk
        os.close(rfd)
        err = p.stderr.read()
        rc = p.wait()
        rmtree(work)
        lines = data.lstrip(b"\n").decode("utf-8", "replace").splitlines()
        results = [l for l in lines if l.startswith("FM RESULT ")]
        good = rc == 2 and len(results) <= 1 and not any(l.startswith("FM RESULT GREEN") for l in lines)
        res = dict(rc=rc, reds=set(), faults=re.findall(r"^FM FAULT \S+ (\S+)", err.decode("utf-8", "replace"), re.M),
                   out="\n".join(lines), err=err.decode("utf-8", "replace"))
        ok = check("S25 标准输出一度写不出（满的非阻塞管道）、后来又写得出：退 2，至多一行结果行，没有绿结果行",
                   good, res, "结果行=%s" % results)

        work = s.workdir("S25-stderr-full")
        argv[argv.index("--workdir") + 1] = work
        try:
            with open("/dev/full", "wb") as full:
                p = subprocess.run(argv, stdout=subprocess.PIPE, stderr=full, env={
                    k: os.environ[k] for k in ("PATH", "HOME", "ELAN_HOME") if k in os.environ})
            p.stderr = b""
            r = parse_result(p)
            good = (r["rc"] == 2 and r["steps"][-1:] == [("7", "env", "GREEN")]
                    and r["out"].splitlines()[-1:] == ["FM RESULT FAULT output OUTPUT"]
                    and "FM RESULT GREEN" not in r["out"])
            return check("S25 仅标准错误写不出（/dev/full）：七步都完成但 OUTPUT 退 2，不写绿结果行", good, r) and ok
        finally:
            rmtree(work)

    @case("S25b")
    def _():
        r = s.run("S25b-shape-closure-stderr", lite_green, lite=True, mode="shape-closure-stderr")
        def output_fault(r):
            return (r["rc"] == 2 and r["faults"] == ["OUTPUT"] and "FM LOG shape-closure " not in r["err"] and
                    "FM FAULT output OUTPUT stderr " in r["err"] and
                    r["out"].splitlines()[-1] == "FM RESULT FAULT output OUTPUT")

        ok = check("S25b 仅闭包统计行 stderr 写失败：后续日志可写，七步完成仍退 2",
                   output_fault(r) and len(r["steps"]) == 7 and "FM LOG build " in r["err"], r)
        head = s.lite({"formal_math/Chan/Thm/Bad.lean": b"module\npublic section\n#eval 0\n"})
        r = s.run("S25b-shape-closure-red", head, lite=True, mode="shape-closure-stderr")
        return check("S25b 闭包日志写失败后形状有发现：仍为 OUTPUT，不判红退 1",
                     output_fault(r) and r["steps"][-1:] == [("5", "shape", "RED")] and bool(r["reds"]), r) and ok

    for cid, sig in (("S26a", signal.SIGINT), ("S26b", signal.SIGTERM)):
        @case(cid)
        def _(cid=cid, sig=sig):
            work = s.workdir(cid + "-signal")
            argv = [sys.executable, "-I", os.path.join(s.tmp, "driver.py"), RUN, "timeout", "--repo", s.repo.path,
                    "--base", s.lite_base, "--head", lite_green,
                    "--branch", "proof/selftest", "--workdir", work, "--packages", s.fake_packages]
            reset_int = "import os, signal, sys; signal.signal(signal.SIGINT, signal.SIG_DFL); os.execv(sys.argv[1], sys.argv[1:])"
            with tempfile.TemporaryFile(dir=s.tmp) as log:
                p = subprocess.Popen([sys.executable, "-I", "-c", reset_int, *argv],
                                     stdout=subprocess.PIPE, stderr=log,
                                     env={"PATH": os.environ["PATH"], "HOME": os.environ.get("HOME", "/"),
                                          **({"ELAN_HOME": os.environ["ELAN_HOME"]} if "ELAN_HOME" in os.environ else {})})
                deadline = time.monotonic() + 60
                started = False
                while p.poll() is None and time.monotonic() < deadline:
                    if b"FM LOG build BUILD_TICK\n" in os.pread(log.fileno(), 65536, 0):
                        started = True
                        p.send_signal(sig)
                        break
                    time.sleep(0.1)
                if not started and p.poll() is None:
                    p.kill()
                out, _ = p.communicate()
                log.seek(0)
                err = log.read()
            lake = os.path.join(work, "audited", ".lake")
            empty = os.path.isdir(lake) and not os.listdir(lake)
            # 等待内核收尾，避免把并发负载下的一次取样当成进程泄漏。
            deadline = time.monotonic() + 5
            while True:
                left = subprocess.run(["pgrep", "-f", re.escape(work)], capture_output=True).stdout.strip()
                if not left or time.monotonic() >= deadline:
                    break
                time.sleep(0.1)
            rmtree(work)
            res = parse_result(subprocess.CompletedProcess(argv, p.returncode, out, err))
            good = res["rc"] == 2 and res["out"].endswith("FM RESULT FAULT build SIGNAL\n") and started and empty and not left
            return check("%s 第 6 步期间给运行脚本发 %s：写一行 FM RESULT FAULT … SIGNAL 后退 2，沙箱里的进程随之结束"
                         % (cid, sig.name), good, res, "宿主 .lake 为空=%s 残留进程=%s" % (empty, left or "无"))

    for cid, step in (("S27a", "headers"), ("S27b", "env"), ("S27c", "shape")):
        @case(cid)
        def _(cid=cid, step=step):
            r = s.run(cid + "-auditor-signal", lite_green, mode="sig-" + step, lite=True)
            good = r["rc"] == 2 and r["faults"] == ["SIGNAL"] and r["steps"][-1][1:] == (step, "FAULT")
            return check("%s 第 %s 步的审计程序被信号杀死：SIGNAL 退 2" % (cid, step), good, r)

    @case("S31")
    def _():
        r = s.run("S31-late-signal", lite_green, mode="late-signal", lite=True)
        results = [l for l in r["out"].splitlines() if l.startswith("FM RESULT ")]
        good = r["rc"] == 2 and len(results) == 1 and results[0].startswith("FM RESULT GREEN") and \
            r["out"].endswith(results[0] + "\n") and "SIGNAL" in r["faults"]
        # 这一例的退出码与绿结果行按单向契约本就可以不一致（出现绿行不保证退 0），不套用 protocol() 的双向核对。
        res = {k: r[k] for k in ("rc", "reds", "faults", "out", "err")}
        return check("S31 绿结果行写出后、进程退出前收到 SIGTERM：处理函数不再写第二行结果行（标准输出仍只有那一行绿），退 2",
                     good, res, "结果行=%s" % results)

    @case("S32")
    def _():
        r = s.run("S32-no-certificate", lite_green, lite=True, env={"FM_SELFTEST_SKIP_SHAPE": "nocert"}, mode="plain")
        good = r["rc"] == 2 and r["faults"] == ["NO_CERTIFICATE"] and r["steps"][-1][1:] == ("env", "FAULT")
        return check("S32 第 5 步没有产出派生凭证（驱动脚本跳过第 5 步且不写凭证）：第 7 步 NO_CERTIFICATE 退 2，不靠异常兜底",
                     good, r)

    @case("S33")
    def _():
        r = s.run("S33-other-certificate", lite_green, lite=True, env={"FM_SELFTEST_SKIP_SHAPE": "othercert"}, mode="plain")
        good = r["rc"] == 2 and r["faults"] == ["NO_CERTIFICATE"] and r["steps"][-1][1:] == ("env", "FAULT")
        return check("S33 派生凭证非空但不是第 5 步写出的那一份（指向受信目录里另一个存在的文件）：第 7 步 NO_CERTIFICATE 退 2",
                     good, r)

    @case("S34a")
    def _():
        head = s.lite({"formal_math/lakefile.toml": b"name = [\n"})
        r = s.run("S34a-bad-infra-config", head, branch="infra/selftest", lite=True,
                  extra=["--trusted-change-approved"])
        good = r["rc"] == 1 and r["reds"] == {"BUILD_WFAIL"} and last_step(r) == "build" and \
            "配置取自已批准的 infra 候选提交" in r["out"]
        return check("S34a 已批准 infra 的无效 TOML 用候选配置实跑，第 6 步判红", good, r)

    @case("S34b")
    def _():
        config = s.lite_files["formal_math/lakefile.toml"] + b"\n# S34b candidate\n"
        head = s.lite({"formal_math/lakefile.toml": config})
        r = s.run("S34b-good-infra-config", head, branch="infra/selftest", lite=True, keep=True,
                  extra=["--trusted-change-approved"])
        try:
            good = r["rc"] == 0 and [x[2] for x in r["steps"]] == ["GREEN"] * 7 and \
                "配置取自已批准的 infra 候选提交" in r["out"] and \
                read(os.path.join(r["work"], "audited", "lakefile.toml")) == config
            return check("S34b 已批准 infra 的合法配置逐字取自候选提交，七步全绿", good, r)
        finally:
            rmtree(r["work"])

    @case("S35")
    def _():
        r = s.run("S35-build-output-limit", lite_green, lite=True, mode="build-output-limit")
        took = re.search(r"^FM STEP 6 build FAULT ([\d.]+)s", r["out"], re.M)
        good = r["rc"] == 2 and r["faults"] == ["BUILD_OUTPUT_LIMIT"] and took and float(took[1]) < 8 and \
            "FM LOG build short line\n" in r["err"] and "FM RESULT FAULT build BUILD_OUTPUT_LIMIT\n" in r["out"]
        return check("S35 构建输出超过测试上限，立即中止进程组，BUILD_OUTPUT_LIMIT 退 2", good, r)

    @case("S36")
    def _():
        pin = "formal_math/verification/auditor/lean-toolchain"
        head = s.lite({pin: s.lite_files[pin] + b"\n"})
        r = s.run("S36-infra-auditor-pin", head, branch="infra/selftest", lite=True, keep=True,
                  extra=["--trusted-change-approved", "--until", "3"])
        try:
            pkg = os.path.join(r["work"], "trusted", "verification", "auditor")
            good = r["rc"] == 2 and r["faults"] == ["TOOLCHAIN_MISMATCH"] and \
                last_step(r) == "auditor" and not os.path.lexists(os.path.join(pkg, ".lake"))
            return check("S36 已批准 infra 只改候选审计器工具链：构建审计器前 TOOLCHAIN_MISMATCH 退 2", good, r)
        finally:
            rmtree(r["work"])

    @case("S37")
    def _():
        base_max = max(len(data) for path, data in s.lite_files.items()
                       if path != "formal_math/statement-lock.json")
        blob = b"module\n/- " + (b"x" * max(262144, base_max + 1024)) + b" -/\n"
        one = {"formal_math/Chan/Thm/LargeOne.lean": blob}
        two = {**one, "formal_math/Chan/Thm/LargeTwo.lean": blob}
        # 总量边界容纳原有取料及一个 blob；两个文件引用同一 blob 也必须超限。
        overhead = sum(len(data) for path, data in s.lite_files.items()
                       if path != "formal_math/statement-lock.json")
        budget = overhead + len(blob)
        ok = True
        for name, files, single, total, fault in (
                ("单文件", one, len(blob) - 1, budget, True),
                ("重复对象总量", two, len(blob), budget, True),
                ("等于两项边界", one, len(blob), budget, False)):
            r = s.run("S37-fetch-limit", s.lite(files), lite=True, keep=True, extra=["--until", "2"],
                      mode=f"fetch-limit:{single}:{total}")
            try:
                streamed = "FM LOG selftest 已启动内容流\n" in r["err"]
                if fault:
                    good = r["rc"] == 2 and r["faults"] == ["FETCH_LIMIT"] and last_step(r) == "fetch" and \
                        not streamed and not os.path.exists(os.path.join(r["work"], "audited"))
                else:
                    good = r["rc"] == 2 and not r["faults"] and "FM RESULT PARTIAL " in r["out"] and streamed and \
                        read(os.path.join(r["work"], "audited", "Chan", "Thm", "LargeOne.lean")) == blob
                ok = check("S37 %s：%s" % (name, "取料预检 FETCH_LIMIT 退 2，未启动内容流" if fault else
                                         "分块写出逐字一致"), good, r) and ok
            finally:
                rmtree(r["work"])
        return ok

    @case("S38")
    def _():
        ok = True
        for mode in ("disk-bytes", "disk-inodes", "disk-unlinked", "disk-tmp-inodes"):
            r = s.run("S38-" + mode, lite_green, lite=True, mode=mode, keep=True)
            try:
                took = re.search(r"^FM STEP 6 build FAULT ([\d.]+)s", r["out"], re.M)
                good = r["rc"] == 2 and r["faults"] == ["BUILD_DISK_LIMIT"] and took and float(took[1]) < 6 and \
                    "FM LOG build TMP_BYTES=268435456 FSIZE=67108864/67108864 NOFILE=4096/4096\n" in r["err"] and \
                    os.listdir(os.path.join(r["work"], "audited", ".lake")) == [] and \
                    ("FM LOG build UNLINKED_ENOSPC\n" in r["err"]) == (mode == "disk-unlinked")
                if mode == "disk-tmp-inodes":
                    good = good and "step6: /tmp 的 tmpfs 空间或 inode 耗尽／超限" in r["err"]
                ok = check("S38 %s：构建超限退 2，宿主 .lake 无残余；已 unlink 用例实测 ENOSPC" % mode, good, r) and ok
            finally:
                rmtree(r["work"])
        return ok

    @case("S39")
    def _():
        ok = True
        for channel in ("stdout", "stderr"):
            r = s.run("S39-audit-" + channel, lite_green, lite=True, mode="audit-output-" + channel)
            took = re.search(r"^FM STEP 7 env FAULT ([\d.]+)s", r["out"], re.M)
            good = r["rc"] == 2 and r["faults"] == ["OUTPUT_LIMIT"] and took and float(took[1]) < 6 and \
                "FM LOG env diagnostic line\n" in r["err"] and channel + " 超过 8192 字节" in r["err"]
            ok = check("S39 审计器 %s 超限，在子进程退出前中止" % channel, good, r) and ok
        r = s.run("S39-duplex", lite_green, lite=True, mode="pipe-duplex", extra=["--until", "1"])
        good = r["rc"] == 2 and not r["faults"] and "双向管道数据逐字一致" in r["out"] and \
            "FM LOG duplex " + "D" * 400 + "…[" in r["err"]
        return check("S39 先同时读两路再喂完大量输入，未发生管道互锁", good, r) and ok

    @case("S40")
    def _():
        packages = os.path.join(s.tmp, "s40-packages")
        pkg = os.path.join(packages, "batteries")
        source = "Batteries/FmCachedFixture.lean"
        config = b'name = "batteries"\n[[lean_lib]]\nname = "Batteries"\n'
        pin = dependency_fixture(pkg, {"lakefile.toml": config, "Batteries.lean": b"module\n",
                                       source: (M + "def cacheFixture : Nat := 1\n").encode()})
        dependency_build(pkg, "Batteries")
        olean = dependency_build(pkg, "Batteries.FmCachedFixture")
        cached = read(olean)
        files = {**s.lite_files, "formal_math/lake-manifest.json": dependency_manifest(pin)}
        files["formal_math/lakefile.toml"] = require_fixture(files["formal_math/lakefile.toml"], pin)
        base = s.repo.commit(files)
        path = "formal_math/Chan/Thm/UsesCache.lean"
        ok = True
        for mod, variant in (("FmCachedFixture", "present-cache"), ("FmCachedFixture", "missing-cache"),
                             ("FmCachedFixture", "broken-cache"), ("Batteries.DoesNotExist", "unknown-module")):
            if variant == "missing-cache":
                os.unlink(olean)
            elif variant == "broken-cache":
                with open(olean, "wb") as f:
                    f.write(cached[:16])
                os.chmod(olean, 0)
            lib = mod if variant == "unknown-module" else "Batteries." + mod
            head = s.repo.commit({**files, path: ("module\npublic import " + lib + "\n").encode()}, base)
            r = s.run("S40-" + variant, head, base=base, lite=True, packages=packages, extra=["--until", "5"])
            if variant == "present-cache":
                good = r["rc"] == 2 and not r["faults"] and r["steps"][-1][1:] == ("shape", "GREEN") and \
                    "FM RESULT PARTIAL " in r["out"]
            elif variant == "unknown-module":
                good = r["rc"] == 1 and r["reds"] == {"SHAPE_IMPORT"} and not r["faults"]
            else:
                good = r["rc"] == 2 and r["faults"] == ["PACKAGES"] and not r["reds"] and \
                    ("CACHE_MISSING" in r["err"]) == (variant == "missing-cache")
            ok = check("S40 " + variant + "：区分依赖缓存故障和真正的未知模块", good and last_step(r) == "shape", r) and ok
        return ok

    @case("S41")
    def _():
        obj = "formal_math/Chan/" + "X" * 390 + ".lean"
        shown = obj[:400] + "…[截断,余%d字符]" % (len(obj) - 400)
        ok = True
        for mode, field, prefix, rc in (("long-red", "out", "FM RED precheck CONTENT_PATH ", 1),
                                       ("long-fault", "err", "FM FAULT precheck INPUT ", 2)):
            r = s.run("S41-" + mode, lite_green, lite=True, mode=mode)
            lines = [line for line in r[field].splitlines() if line.startswith(prefix)]
            cols = lines[0].split(" ", 4) if len(lines) == 1 else []
            good = r["rc"] == rc and len(cols) == 5 and cols[4].split(" ", 1) == [shown, "detail with spaces"]
            ok = check("S41 " + mode + "：长对象栏保持一个字段，说明仍有空格", good, r) and ok
        return ok

    @case("S42")
    def _():
        real_git = shutil.which("git")
        packages = s.workdir("S42-packages")
        pkg = os.path.join(packages, "pinned")
        pin = dependency_fixture(pkg, {"lakefile.toml": b'name = "pinned"\n', "Pinned.lean": b"module\n"})
        pinned_files = {**s.lite_files, "formal_math/lake-manifest.json": dependency_manifest(pin)}
        pinned_base = s.repo.commit(pinned_files)
        pinned_head = s.repo.commit(pinned_files, pinned_base)
        ok = True
        for version in ("2.29.9", "2.30.0"):
            witness = s.workdir("S42-git")
            os.makedirs(witness)
            wrapper = os.path.join(witness, "git")
            trace = os.path.join(witness, "trace")
            with open(wrapper, "w") as f:
                f.write("#!" + sys.executable + "\n" + rf"""
import os, resource, subprocess, sys
argv = sys.argv[1:]
cwd = next((b for a, b in zip(argv, argv[1:]) if a == "-C"), None)
args = argv[:]
while args and (args[0] in ("-c", "-C", "--git-dir", "--no-optional-locks") or args[0].startswith("--git-dir=")):
    args = args[1 if args[0] == "--no-optional-locks" or args[0].startswith("--git-dir=") else 2:]
cmd, *opts = args
package = cwd == "/fm_pkg"
if not package:
    with open({trace!r}, "a") as f:
        f.write(cmd + "\n")
if os.getenv("GIT_ALLOW_PROTOCOL") != "" or "protocol.allow=never" not in argv:
    sys.exit("missing offline Git policy")
for setting in ("core.packedGitLimit=256m", "pack.windowMemory=128m", "core.deltaBaseCacheLimit=64m"):
    if not any(a == "-c" and b == setting for a, b in zip(argv, argv[1:])):
        sys.exit("missing Git memory config: " + setting)
soft, hard = resource.getrlimit(resource.RLIMIT_AS)
if not 0 < soft <= (3 * 1024**3) * 3 // 4 < hard <= 3 * 1024**3:
    sys.exit("Git address space is not capped by the caller's hard limit")
if args == ["--version"]:
    print("git version {version} (fixture)")
    sys.exit(0)
if {version!r} == "2.29.9":
    sys.exit("old Git must not read repository objects")
if any(opt == "--path-format" or opt.startswith("--path-format=") for opt in opts):
    sys.exit("--path-format is not supported by Git 2.30.0")
if package:
    with open("/proc/net/dev") as f:
        interfaces = {{row.split(":")[0].strip() for row in f.read().splitlines()[2:]}}
    if not os.statvfs(cwd).f_flag & os.ST_RDONLY or interfaces != {{"lo"}} or {CANARY!r} in os.environ:
        sys.exit("package Git is not in a clean, offline, read-only sandbox")
    if not all(os.getenv(k) == v for k, v in (("GIT_OPTIONAL_LOCKS", "0"), ("GIT_CONFIG_NOSYSTEM", "1"),
                                               ("GIT_CONFIG_GLOBAL", "/dev/null"))) or not all(opt in argv for opt in
         ("--no-optional-locks", "core.fsmonitor=false", "core.ignoreStat=false", "core.hooksPath=/dev/null",
          "safe.directory=/fm_pkg")):
        sys.exit("dependency Git inspection does not have its read-only policy")
    cases = {{
        "cat-file": (["commit", {pin["rev"]!r}], ["--batch"]),
        "ls-files": (["-v", "-z"], ["--others", "--exclude-per-directory=.gitignore", "-z", "--", ".", ":!.lake"]),
        "diff-index": (["--cached", "--quiet", "--ignore-submodules=none", "HEAD", "--"],),
        "rev-parse": (["--show-toplevel", "--absolute-git-dir", "--git-common-dir"], ["--verify", "--quiet", "HEAD"]),
    }}
    if opts not in cases.get(cmd, ()):
        sys.exit("unexpected package Git options: %r" % opts)
    if cmd == "rev-parse" and opts[0] == "--show-toplevel":
        top, git_dir, common = subprocess.check_output([{real_git!r}, *argv]).decode().splitlines()
        print(top, git_dir, os.path.relpath(os.path.join(cwd, common), cwd), sep="\n")
        sys.exit(0)
    os.execv({real_git!r}, [{real_git!r}, *argv])
if cmd == "rev-parse" and opts not in (["--is-bare-repository"], ["--show-toplevel"], ["--absolute-git-dir"], ["--git-common-dir"]):
    if len(opts) != 4 or opts[:3] != ["--verify", "--quiet", "--end-of-options"] or opts[3].startswith("-"):
        sys.exit("rev-parse arguments outside the Git 2.30.0 whitelist: %r" % opts)
    if "^" in opts[3] or "~" in opts[3] or "@{{" in opts[3] or ".." in opts[3]:
        sys.exit("rev-parse must not read commit contents before metadata")
if cmd == "ls-tree" and (len(opts) != 4 or opts[:3] != ["-r", "-z", "--end-of-options"] or opts[3].startswith("-")):
    sys.exit("ls-tree arguments outside the Git 2.30.0 whitelist: %r" % opts)
os.execv({real_git!r}, [{real_git!r}, *argv])
""")
            os.chmod(wrapper, 0o755)
            r = s.run("S42-git-" + version, pinned_head, base=pinned_base, packages=packages, extra=["--until", "2"],
                      mode="git-limit-host", env={"PATH": witness + os.pathsep + os.environ["PATH"],
                                                        "FM_SELFTEST_GIT_TRACE": trace})
            seen = read(trace).splitlines()
            if version == "2.29.9":
                good = r["rc"] == 2 and r["faults"] == ["GIT_VERSION"] and seen == [b"--version"]
            else:
                package_calls = [call for call in seen if call.startswith(b"package-")]
                good = (r["rc"] == 2 and not r["faults"] and seen[:2] == [b"--version", b"rev-parse"]
                        and b"ls-tree" in seen and r["steps"][-1:] == [("2", "fetch", "GREEN")]
                        and "FM RESULT PARTIAL " in r["out"] and "1 个依赖缓存 HEAD 匹配清单" in r["out"]
                        and package_calls == [b"package-rev-parse", b"package-cat-file", b"package-rev-parse",
                                              b"package-ls-files", b"package-diff-index", b"package-ls-files"])
            ok = check("S42 Git " + version + "：版本边界、离线策略、内存限额与命令选项白名单", good, r) and ok
        return ok

    @case("S43")
    def _():
        pin = read(os.path.join(FM, "lean-toolchain"))
        prefix = s.resolve_toolchain(pin)
        elan_home = s.workdir("S43-elan")
        bin_dir, installs = (os.path.join(elan_home, d) for d in ("bin", "toolchains"))
        os.makedirs(bin_dir)
        os.makedirs(installs)
        marker = os.path.join(elan_home, "proxy-ran")
        for name in ("elan", "lean", "lake"):
            proxy = os.path.join(bin_dir, name)
            with open(proxy, "w") as f:
                f.write("#!/bin/sh\nprintf ran > \"$ELAN_HOME/proxy-ran\"\nexit 99\n")
            os.chmod(proxy, 0o755)
        env = {"ELAN_HOME": elan_home, "PATH": bin_dir + ":/usr/bin:/bin"}
        missing = s.run("S43-missing-pin", lite_green, lite=True, env=env)
        ok = check("S43 未安装钉选工具链：报 TOOLCHAIN 且未调用代理",
                   missing["rc"] == 2 and missing["faults"] == ["TOOLCHAIN"] and
                   missing["steps"][-1] == ("3", "auditor", "FAULT") and not os.path.exists(marker), missing)
        os.symlink(prefix, os.path.join(installs, "leanprover--lean4---" + pin.decode().strip().split(":")[1]))
        installed = s.run("S43-installed-pin", lite_green, lite=True, env=env)
        return check("S43 已安装钉选工具链：代理在 PATH 首位，仍离线七步全绿",
                     installed["rc"] == 0 and ("3", "auditor", "GREEN") in installed["steps"] and
                     not os.path.exists(marker), installed) and ok

    @case("S44")
    def _():
        path = "formal_math/Chan/Thm/RecursiveShadow.lean"
        head = s.lite({path: (M +
            "def shadowCount : Nat → Nat\n"
            "  | 0 => 0\n"
            "  | n + 1 => shadowCount n + 1\n"
            "termination_by structural n => n\n\n"
            "def shadowImpl (n : Nat) : Nat := n\n"
            "attribute [implemented_by shadowImpl] shadowCount._unsafe_rec\n").encode()})
        r = s.run("S44-shadow-implemented-by", head, lite=True, skip_shape=True)
        good = (r["rc"] == 1 and r["steps"][-1:] == [("7", "env", "RED")] and
                r["pairs"] == {("ENV_IMPLEMENTED_BY", path + ":shadowCount._unsafe_rec")})
        return check("S44 合法递归影子只豁免 partial，额外的 implemented_by 在第 7 步判红", good, r)

    @case("S45")
    def _():
        head = s.lite({"formal_math/ChanTest/Probe.lean":
                       b"module\n\nprivate def gateProofProbe : Nat := Nat.succ 0\n"})
        r = s.run("S45-probe-def", head, branch="infra/probe", extra=["--trusted-change-approved"], lite=True)
        good = (r["rc"] == 2 and r["steps"][-1:] == [("7", "env", "FAULT")] and
                r["faults"] == ["AUDITOR_OUTPUT"] and
                "GATEenv: 无法读取" in r["err"] and "_private.ChanTest.Probe.0.gateProofProbe" in r["err"])
        return check("S45 同名私有 def 有定义体但不是定理：第 7 步故障退 2", good, r)

    @case("S46")
    def _():
        ok = True
        for token in (b"1e309", b"-1e309"):
            head = s.lite({"formal_math/statement-lock.json": b'{"x": ' + token + b'}\n'})
            r = s.run("S46-lock-" + token.decode(), head, branch="decl/lock", lite=True)
            good = (r["rc"] == 2 and r["steps"][-1:] == [("7", "env", "FAULT")] and
                    r["faults"] == ["INPUT"] and not r["reds"])
            ok = check("S46 锁文件数字 " + token.decode() + " 溢出：第 7 步 INPUT 退 2", good, r) and ok
        return ok

    @case("S47")
    def _():
        ok = True
        for mode in ("limits", "limits-host"):
            strict_host = mode == "limits-host"
            r = s.run("S47-" + mode, lite_green, lite=True, mode=mode,
                      extra=["--until", "4"] if strict_host else [])
            seen = re.findall(r"^FM LOG limits (\S+): (.+)$", r["err"], re.M)
            if strict_host:
                good = r["rc"] == 2 and not r["faults"] and "FM RESULT PARTIAL " in r["out"] and len(seen) == 1
            else:
                good = r["rc"] == 0 and {name for name, _ in seen} == {
                    "headers", "shape-plan", "shape-closure", "shape", "lake", "env"}
            ok = check("S47 " + mode + "：实读 AS/NPROC/FSIZE 软硬限制", good, r,
                       seen[0][1] if seen else "") and ok
        for mode in ("prlimit-missing", "prlimit-failed", "proc-unreadable"):
            r = s.run("S47-" + mode, lite_green, lite=True, mode=mode)
            good = r["rc"] == 2 and r["faults"] == ["SANDBOX"] and r["steps"][-1:] == [("4", "headers", "FAULT")]
            ok = check("S47 " + mode + "：沙箱无法确认资源限制，停止流水线", good, r) and ok
        for mode in ("proc-rss", "proc-threads"):
            r = s.run("S47-" + mode, lite_green, lite=True, mode=mode, keep=True)
            try:
                took = re.search(r"^FM STEP 6 build FAULT ([\d.]+)s", r["out"], re.M)
                if took:
                    time.sleep(max(0, 1.6 - float(took[1])))
                good = r["rc"] == 2 and r["faults"] == ["RESOURCE_LIMIT"] and took and float(took[1]) < 1.5 and \
                    "descendant-ready" in r["err"] and \
                    not os.path.exists(os.path.join(r["work"], "audited/.lake/descendant-survived"))
                detail = next((line for line in r["err"].splitlines() if " RESOURCE_LIMIT " in line), "")
                ok = check("S47 " + mode + "：聚合超限立刻清空沙箱进程树", good, r, detail) and ok
            finally:
                rmtree(r["work"])
        return ok

    @case("S48")
    def _():
        ok = True
        for sep, name in ((":", "冒号"), ("\n", "换行")):
            work = s.workdir("S48-work") + sep + "invalid"
            packages = s.workdir("S48-packages") + sep + "invalid"
            os.mkdir(packages)
            for field, kw in (("WORKDIR", {"workdir": work}), ("PACKAGES", {"packages": packages})):
                r = s.run("S48-" + field, lite_green, lite=True, **kw)
                good = r["rc"] == 2 and r["faults"] == [field] and not r["steps"] and "FM RESULT FAULT prepare " in r["out"]
                ok = check(f"S48 {field} 含{name}：启动阶段拒绝", good, r) and ok
        return ok

    @case("S47b")
    def _():
        r = s.run("S47b-proc-status-race", lite_green, lite=True, mode="proc-status-race")
        return check("S47b status 读取期间 VmRSS 消失：以 statm 补核，不误报 SANDBOX",
                     r["rc"] == 0 and "已核对 statm 驻留页" in r["err"], r)

    @case("S49")
    def _():
        r = s.run("S49-all-commands", lite_green, lite=True, mode="manifest")
        seen = dict(re.findall(r"^FM LOG selftest (\S+) manifest argv=(\d+)$", r["err"], re.M))
        ok = check("S49 五个审计入口 argv 恒短、拒绝畸形清单", r["rc"] == 0 and
                   seen == {"headers": "4", "shape-plan": "4", "shape-closure": "4", "shape": "6", "env": "6"}, r)
        r = s.run("S49-over-argmax", lite_green, lite=True, mode="manifest-large")
        good = r["rc"] == 1 and r["pairs"] == {("IMPORT_CLOSURE", "formal_math/ChanChallenge/Last.lean:2")} and \
            "经 Chan.Defs.Deep 间接导入 Std.Data" in r["out"] and last_step(r) == "headers"
        return check("S49 清单超过 ARG_MAX：仍查出末尾模块的传递导入违规", good, r) and ok

    @case("S50")
    def _():
        pin = read(os.path.join(FM, "lean-toolchain"))
        real = s.resolve_toolchain(pin)
        repo = Repo(s.workdir("S50-repo"))
        head = repo.commit(s.lite_files)
        elan = os.path.join(repo.path, "elan")
        planted = os.path.join(elan, "toolchains", "leanprover--lean4---" + pin.decode().strip().split(":")[1])
        marker = os.path.join(repo.path, "version-ran")

        def install_fake(prefix):
            os.makedirs(os.path.join(prefix, "lib", "lean"))
            os.makedirs(os.path.join(prefix, "bin"))
            for name in ("lean", "lake"):
                path = os.path.join(prefix, "bin", name)
                with open(path, "w") as f:
                    f.write("#!/bin/sh\nprintf ran > " + repr(marker) + "\nexit 99\n")
                os.chmod(path, 0o755)

        other = s.workdir("S50-symlinks")
        only_lake = s.workdir("S50-lake-symlink")
        colon = s.workdir("S50-prefix") + ":invalid"
        install_fake(planted)
        install_fake(colon)
        os.makedirs(os.path.join(other, "bin"))
        os.makedirs(os.path.join(other, "lib", "lean"))
        for name in ("lean", "lake"):
            os.symlink(os.path.join(planted, "bin", name), os.path.join(other, "bin", name))
        install_fake(only_lake)
        os.unlink(os.path.join(only_lake, "bin", "lake"))
        os.symlink(os.path.join(planted, "bin", "lake"), os.path.join(only_lake, "bin", "lake"))
        ok = True
        for label, env, fallback in (
                ("PATH", {"ELAN_HOME": s.tmp, "PATH": planted + "/bin:/usr/bin:/bin"}, False),
                ("ELAN_HOME", {"ELAN_HOME": elan, "PATH": "/usr/bin:/bin"}, False),
                ("软链接", {"ELAN_HOME": s.tmp, "PATH": other + "/bin:/usr/bin:/bin"}, False),
                ("仅 Lake 指向仓库", {"ELAN_HOME": s.tmp, "PATH": only_lake + "/bin:/usr/bin:/bin"}, False),
                ("工具链前缀含冒号", {"ELAN_HOME": s.tmp + "/empty-elan", "PATH": s.tmp + "/bin:/usr/bin:/bin"}, False),
                ("真实后备", {"ELAN_HOME": elan, "PATH": planted + "/bin:" + real + "/bin:/usr/bin:/bin"}, True)):
            if label == "工具链前缀含冒号":
                # PATH 不能直接表达冒号目录，用安全拼写的软链接交给 realpath。
                os.symlink(colon + "/bin", os.path.join(s.tmp, "bin"))
            r = s.run("S50-" + label, head, base=head, lite=True, repo=repo, env=env)
            good = r["rc"] == 0 if fallback else (r["rc"] == 2 and r["faults"] == ["TOOLCHAIN"] and
                                                   r["steps"][-1:] == [("3", "auditor", "FAULT")])
            ok = check("S50 " + label + "：仓库内或不可编码版本探针零执行", good and not os.path.exists(marker), r) and ok
        return ok

    @case("S51")
    def _():
        extra = {"formal_math/Chan/Defs/Common.lean": b"module\n"}
        for i in range(20):
            extra[f"formal_math/Chan/Defs/Fan{i}.lean"] = b"module\nimport Chan.Defs.Common\n"
        head = s.lite(extra)
        r = s.run("S51-budget", head, base=head, lite=True, mode="closure-budget")
        ok = check("S51 宿主头部超工作量：第 4 步 HEADER_LIMIT 退 2",
                   r["rc"] == 2 and r["faults"] == ["HEADER_LIMIT"] and last_step(r) == "headers" and not r["reds"], r)
        name = "«" + "长" * 4096 + "»"
        direct = {f"formal_math/Chan/Thm/Diag{i}.lean":
                  f"module\nimport Outside.{name}\nimport Mathlib\n".encode() for i in range(12)}
        via = ["Long" + ch * 100 for ch in "ABC"]
        indirect = {f"formal_math/ChanChallenge/Diag{i}.lean":
                    f"module\nimport Chan.Defs.{'.'.join(via)}\n".encode() for i in range(12)}
        indirect["formal_math/Chan/Defs/" + "/".join(via) + ".lean"] = f"module\nimport Std.{name}\n".encode()
        for label, tree, code in (("直连", direct, "IMPORT_EDGE"), ("闭包", indirect, "IMPORT_CLOSURE")):
            head = s.lite(tree)
            for mode in ("header-red-inspect", "header-red-budget"):
                r = s.run("S51-" + mode + "-" + code, head, lite=True, mode=mode, base=head)
                if mode == "header-red-inspect":
                    good = r["rc"] == 1 and sum(c == code for c, _ in r["pairs"]) == 12 and \
                        (code != "IMPORT_EDGE" or sum(c == "WHOLE_MATHLIB" for c, _ in r["pairs"]) == 12)
                else:
                    good = r["rc"] == 2 and r["faults"] == ["HEADER_LIMIT"] and not r["reds"] and \
                        "头部诊断超过 7000 字节" in r["err"]
                ok = check(f"S51 {label} {mode}：多条边共用长模块名，诊断限长并按 UTF-8 字节计费",
                           good and last_step(r) == "headers", r) and ok
        return ok

    @case("S52")
    def _():
        r = s.run("S52-mount-limits", lite_green, lite=True, mode="mount-limits")
        pairs = re.findall(r"^FM LOG (?:mount-limits|build) MOUNT (\S+) (\S+) (\d+) (\d+)$", r["err"], re.M)
        seen = {(stage, path): (int(error), int(size)) for stage, path, error, size in pairs}
        stages = ("headers", "shape-plan", "shape-closure", "shape", "build", "env")
        page = max(4096, os.sysconf("SC_PAGE_SIZE"))
        good = (r["rc"] == 0 and len(pairs) == len(seen) == len(stages) * 7 + 1 and
                all(seen.get((stage, path), (-1, 0))[0] == errno.EROFS
                    for stage in stages for path in ("/", "/dev", "/proc", "/dev/pts")) and
                all(seen.get((stage, "/dev/null")) == (0, 0) for stage in stages) and
                all(seen.get((stage, "/dev/shm")) == (errno.EROFS, page) for stage in stages) and
                all(seen.get((stage, "/tmp")) == ((0, 256 * 1024**2) if stage == "build" else (errno.EROFS, page))
                    for stage in stages) and seen.get(("build", ".lake")) == (0, 512 * 1024**2))
        mounts = check("S52 实测各步 /dev/shm 只读，第 4/5/7 步 /tmp 只读，第 6 步仅 /tmp、.lake 可写",
                       good, r, str(seen))
        r = s.run("S52-helper", lite_green, lite=True, mode="helper-protected")
        good = r["rc"] == 0 and all(mark in r["err"] for mark in (
            "EXPORT_FD_ERRNO=%d" % errno.EACCES, "PTRACE=-1 ERRNO=%d" % errno.EPERM,
            "CHILD_FDS=['0', '1', '2', '3']"))
        protected = check("S52 子进程不继承导出 fd，打开辅助器导出 fd 与 ptrace 均被内核拒绝", good, r)
        return mounts and protected

    @case("S53")
    def _():
        witness = s.workdir("S53-git")
        os.makedirs(witness)
        wrapper = os.path.join(witness, "git")
        real_git = shutil.which("git")
        with open(wrapper, "w") as f:
            f.write("#!" + sys.executable + "\n" + f"""
import os, subprocess, sys
argv = sys.argv[1:]
if any(arg.startswith("--batch-check=") for arg in argv):
    data = sys.stdin.buffer.read()
    oid = {lite_green.encode()!r}
    result = subprocess.run([{real_git!r}, *argv], input=data, stdout=subprocess.PIPE)
    for line in result.stdout.splitlines(keepends=True):
        sys.stdout.buffer.write(oid + b" commit 1048577\\n" if line.startswith(oid + b" ") else line)
    sys.exit(result.returncode)
if "merge-base" in argv or "ls-tree" in argv or "commit" in argv:
    sys.exit("oversized commit reached history or body read")
os.execv({real_git!r}, [{real_git!r}, *argv])
""")
        os.chmod(wrapper, 0o755)
        r = s.run("S53-commit-limit", lite_green, lite=True, env={"PATH": witness + os.pathsep + os.environ["PATH"]})
        good = (r["rc"] == 2 and r["faults"] == ["COMMIT_LIMIT"] and not r["steps"] and
                f"FM FAULT prepare COMMIT_LIMIT {lite_green} " in r["err"])
        ok = check("S53 提交元数据超限：准备阶段 COMMIT_LIMIT 退 2", good, r)
        for mode in ("git-prlimit-missing", "git-prlimit-failed"):
            r = s.run("S53-" + mode, lite_green, lite=True, mode=mode)
            good = r["rc"] == 2 and r["faults"] == ["GIT"] and not r["steps"]
            ok = check("S53 " + mode + "：Git 限额不可用时不降级", good, r) and ok
        return ok

    @case("S57")
    def _():
        ok = True
        version = read(os.path.join(FM, "lean-toolchain")).decode().strip().split(":v", 1)[1]
        for mode, reason in (("lake-hidden", "lake --version 启动失败"),
                             ("lake-wrong-pin", f"与钉选版本 {version} 不符（退出 0）"),
                             ("lake-exec-missing", "lake exec 失败"),
                             ("build-prlimit-exit-1", "未进入启动器（退出 1）")):
            r = s.run("S57-" + mode, lite_green, lite=True, mode=mode)
            good = r["rc"] == 2 and r["faults"] == ["SANDBOX"] and last_step(r) == "build" and not r["reds"] and \
                reason in r["err"] and (mode != "lake-hidden" or
                ("Lake 在宿主可启动" in r["err"] and "step6: tmpfs/prlimit 已核对" not in r["err"])) and \
                "R15 build command ran" not in r["err"]
            ok = check("S57 " + mode + "：启动故障报 SANDBOX，不报 BUILD_WFAIL", good, r) and ok
        for rc in (1, 126, 127):
            r = s.run(f"S57-lake-exit-{rc}", lite_green, lite=True, mode=f"lake-exit-{rc}")
            good = (r["rc"] == 1 and r["reds"] == {"BUILD_WFAIL"} and not r["faults"] and
                    last_step(r) == "build" and f"lake build --wfail 退出 {rc}" in r["err"])
            ok = check(f"S57 已成功 exec 的构建命令退出 {rc}：BUILD_WFAIL 退 1", good, r) and ok
        r = s.run("S57-lake-check-fds", lite_green, lite=True, mode="lake-check-fds")
        good = (r["rc"] == 1 and r["reds"] == {"BUILD_WFAIL"} and
                "R15 no launch fd inherited" in r["err"] and "R15 launch fd leaked" not in r["err"])
        return check("S57 已成功 exec 的构建命令没有继承回执描述符", good, r) and ok


    @case("S58")
    def _():
        r = s.run("S58-namespaces", lite_green, lite=True)
        seen = re.search(r"^FM LOG build step6: 内核已拒绝 unshare：CLONE_NEWUSER=(\d+) CLONE_NEWNS=(\d+)$",
                         r["err"], re.M)
        denied = {errno.ENOSPC, errno.EPERM, errno.EUSERS, errno.EACCES}
        ok = check("S58 内核拒绝创建嵌套用户与挂载命名空间，七步全绿",
                   r["rc"] == 0 and seen and all(int(n) in denied for n in seen.groups()),
                   r, seen[0] if seen else "")
        for name, flag in (("CLONE_NEWUSER", 0x10000000), ("CLONE_NEWNS", 0x00020000)):
            r = s.run("S58-" + name, lite_green, lite=True, mode=f"namespace-accepted:{flag}")
            good = (r["rc"] == 2 and r["faults"] == ["SANDBOX"] and last_step(r) == "build" and not r["reds"] and
                    f"unshare({name}) 未被内核拒绝（退出 0" in r["err"] and
                    "step6: tmpfs/prlimit 已核对" not in r["err"])
            ok = check(f"S58 模拟 {name} 被允许：探针阻止构建，SANDBOX 退 2", good, r) and ok
        return ok

    @case("S59")
    def _():
        # TMPDIR 仍在专用目录中；仅本用例的 --workdir 必须真正在宿主 /tmp 下。
        with tempfile.TemporaryDirectory(prefix="fm-selftest-tmp-", dir="/tmp") as tmp:
            r = s.run("S59-tmp-workdir", lite_green, lite=True, mode="mount-limits",
                      workdir=os.path.join(tmp, "work"))
        readonly = re.findall(r"^FM LOG mount-limits MOUNT (\S+) /tmp (\d+) \d+$", r["err"], re.M)
        good = (r["rc"] == 0 and len(r["steps"]) == 7 and all(status == "GREEN" for _, _, status in r["steps"]) and
                readonly == [(stage, str(errno.EROFS)) for stage in
                             ("headers", "shape-plan", "shape-closure", "shape", "env")] and
                not os.path.lexists(tmp))
        return check("S59 /tmp 下的工作目录七步全绿，第 4/5/7 步的 /tmp 仍为只读，临时目录已清理",
                     good, r, str(readonly))

    @case("S60")
    def _():
        ok = True
        for mode, rc, reason in (("helper-import-error", 1, "ImportError: FM_SELFTEST_IMPORT_ERROR"),
                                 ("helper-exit-121", 121, "第 6 步辅助器退出 121")):
            r = s.run("S60-" + mode, lite_green, lite=True, mode=mode)
            good = (r["rc"] == 2 and r["faults"] == ["SANDBOX"] and last_step(r) == "build" and not r["reds"] and
                    reason in r["err"] and "step6: 内核已拒绝 unshare" not in r["err"])
            ok = check(f"S60 辅助器探针前退出 {rc}：SANDBOX 退 2，不报 BUILD_WFAIL", good, r) and ok
        return ok

    @case("S61")
    def _():
        r = s.run("S61-kernel-inodes", lite_green, lite=True, mode="kernel-inodes", keep=True)
        try:
            evidence = re.findall(r"^FM LOG kernel-inodes INODE_ENOSPC (\S+) cap=(\d+) created=(\d+) "
                                  r"bytes_available=True$", r["err"], re.M)
            good = (r["rc"] == 0 and [(p, int(n)) for p, n, _ in evidence] == [("/tmp", 4096), (".lake", 20000)] and
                    all(0 < int(count) < int(cap) for _, cap, count in evidence) and
                    all(not os.listdir(os.path.join(r["work"], "step6", mount)) for mount in ("mnt-lake", "mnt-tmp")))
            ok = check("S61 两处 tmpfs 实测 inode 耗尽即返回 ENOSPC，仍有数据块可用，私有挂载已回收",
                       good, r, str(evidence))
        finally:
            rmtree(r["work"])
        return ok

    @case("S61b")
    def _():
        ok = True
        for path, value in (("/tmp", 0), ("/tmp", 4097), (".lake", 0), (".lake", 20001)):
            r = s.run("S61-probe-inode-cap", lite_green, lite=True, mode=f"probe-inodes:{path}:{value}")
            good = (r["rc"] == 2 and r["faults"] == ["SANDBOX"] and last_step(r) == "build" and
                    "没有生效的 tmpfs inode 硬限额" in r["err"] and "tmpfs/prlimit 已核对" not in r["err"])
            ok = check(f"S61 {path} f_files={value}：探针阻止构建，SANDBOX 退 2", good, r) and ok
        return ok

    @case("S61c")
    def _():
        ok = True
        for suffix in ("tmp", "lake"):
            r = s.run("S61-watch-" + suffix, lite_green, lite=True, mode="disk-watch-" + suffix)
            good = r["rc"] == 2 and r["faults"] == ["BUILD_DISK_LIMIT"] and "空间或 inode 耗尽／超限" in r["err"]
            ok = check("S61 " + suffix + "：独立锁住构建巡检的 inode 兜底", good, r) and ok
        return ok

    @case("S62")
    def _():
        r = s.run("S62-seccomp", lite_green, lite=True)
        good = (r["rc"] == 0 and "seccomp 已拒绝 memfd_create/shmget（EPERM）" in r["err"] and
                "UID/GID 65534；辅助器不可调试" in r["err"])
        return check("S62 沙箱内核以 EPERM 拒绝 memfd_create / shmget，随后非 root 构建并七步全绿", good, r)

    @case("S63")
    def _():
        precheck = "formal_math/verification/precheck/precheck.py"
        auditor_file = "formal_math/verification/auditor/lakefile.toml"
        ok = True
        modules = ("EnvGates", "Headers", "Shape")
        for label, path in (("预检入口", precheck), ("审计器 Lake 入口", auditor_file), *(
                (module, f"formal_math/verification/auditor/Auditor/{module}.lean") for module in modules)):
            files = {name: data for name, data in s.lite_files.items() if name != path}
            head = s.repo.commit(files, s.lite_base)
            r = s.run("S63-entry-deleted", head, branch="infra/selftest", lite=True,
                      extra=["--trusted-change-approved", "--until", "2"])
            good = (r["rc"] == 1 and r["reds"] == {"TRUSTED_ENTRY_MISSING"} and last_step(r) == "fetch" and
                    r["steps"][0] == ("1", "precheck", "GREEN") and f"TRUSTED_ENTRY_MISSING {path} " in r["out"])
            ok = check(f"S63 已批准 infra 删除{label}，第 2 步静态判红", good, r) and ok
        for label, mode in (("目录", b"40000"), ("符号链接", b"120000"), ("可执行文件", b"100755")):
            folder, name = precheck.rsplit("/", 1)
            tree = s.repo.git("rev-parse", s.lite_base + ":" + folder).strip()
            raw = s.repo.git("cat-file", "tree", tree.decode())
            original = s.repo.git("rev-parse", s.lite_base + ":" + precheck).strip()
            oid = tree if mode == b"40000" else original
            raw = raw.replace(entry(b"100644", name.encode(), original), entry(mode, name.encode(), oid), 1)
            head = s.repo.commit(s.lite_files, s.lite_base, raw={folder: raw})
            r = s.run("S63-entry-mode", head, branch="infra/selftest", lite=True, mode="fetch-approved-infra",
                      extra=["--trusted-change-approved", "--until", "2"])
            good = (r["rc"] == 1 and r["reds"] == {"TRUSTED_ENTRY_MISSING"} and last_step(r) == "fetch" and
                    f"TRUSTED_ENTRY_MISSING {precheck} " in r["out"])
            ok = check(f"S63 预检入口变为{label}，取料独立拒绝", good, r) and ok
        return ok

    @case("S64")
    def _():
        paths = ("/usr/local/fm-r12-workdir-rejected", "/etc/fm-r12-workdir-rejected")
        ok = True
        for path in paths:
            r = s.run("S64-system-workdir", lite_green, lite=True, workdir=path, mode="protect-system-path",
                      keep=True, extra=["--until", "1"])
            good = (r["rc"] == 2 and r["faults"] == ["WORKDIR"] and not r["steps"] and
                    "工作目录与受保护路径重叠" in r["err"])
            ok = check(f"S64 {path} 在准备阶段即被拒绝，WORKDIR 退 2", good, r) and ok
        return ok

    @case("S65")
    def _():
        ok = True
        for kind in ("reds", "count", "bytes", "fits"):
            r = s.run("S65-shape-budget-" + kind, lite_green, lite=True, mode=f"shape-budget:{kind}",
                      keep=True, extra=["--until", "5"])
            try:
                cert = os.path.join(r["work"], "trusted", "derived.json")
                groups = r["err"].count("FM LOG shape-budget 组=")
                if kind == "fits":
                    records = json.loads(read(cert))
                    good = (r["rc"] == 2 and not r["faults"] and groups > 2 and len(records) == groups and
                            records == sorted(records) and "FM RESULT PARTIAL" in r["out"])
                else:
                    good = (r["rc"] == 2 and r["faults"] == ["SHAPE_LIMIT"] and last_step(r) == "shape" and
                            groups == 2 and not os.path.exists(cert) and not r["reds"])
                ok = check(f"S65 {kind}：跨组预算在追加前判定", good, r, f"已运行 {groups} 组") and ok
            finally:
                rmtree(r["work"])
        return ok

    @case("S66")
    def _():
        r = s.run("S66-probe-large-page", lite_green, lite=True, mode="probe-large-page")
        return check("S66 第 6 步探针接受 64 KiB 页上的单页只读 /dev/shm",
                     r["rc"] == 0 and "PROBE_PAGE_SIZE=65536" in r["err"], r)

    @case("S67")
    def _():
        shared, public = (s.workdir("S67-" + name) for name in ("shared", "public"))
        os.mkdir(shared, 0o700)
        os.chmod(shared, 0o777)
        os.mkdir(public, 0o755)
        os.chmod(public, 0o755)
        alias = s.workdir("S67-alias")
        os.symlink(public, alias)
        ok = True
        for label, path in (("已有 0755 目录", public), ("非粘滞 0777 祖先", os.path.join(shared, "work")),
                            ("符号链接祖先", os.path.join(alias, "work")), ("符号链接工作目录", alias)):
            r = s.run("S67-unsafe", lite_green, lite=True, workdir=path, keep=True, extra=["--until", "1"])
            good = (r["rc"] == 2 and r["faults"] == ["WORKDIR"] and not r["steps"] and
                    "FM RESULT FAULT prepare WORKDIR" in r["out"] and
                    stat.S_IMODE(os.stat(public).st_mode) == 0o755 and not os.listdir(public) and
                    not os.path.exists(os.path.join(shared, "work")))
            ok = check(f"S67 拒绝{label}，WORKDIR 退 2，未改变目录状态", good, r) and ok
        with tempfile.TemporaryDirectory(prefix="fm-selftest-private-", dir="/tmp") as tmp:
            for label, path in (("新建", os.path.join(tmp, "work")), ("已有 0700 空目录", tmp)):
                r = s.run("S67-private", lite_green, lite=True, workdir=path, keep=True, extra=["--until", "1"])
                good = (r["rc"] == 2 and not r["faults"] and r["steps"] == [("1", "precheck", "GREEN")] and
                        "FM RESULT PARTIAL" in r["out"] and stat.S_IMODE(os.stat(path).st_mode) == 0o700)
                ok = check(f"S67 粘滞 /tmp 下{label}通过准备和预检，目录权限为 0700", good, r) and ok
                if path != tmp:
                    rmtree(path)
        return ok

    @case("S68")
    def _():
        ok = True
        for kind, detail in (("reds", "形状诊断共超过"), ("count", "派生证书超过 1 条"),
                             ("bytes", "派生证书超过 300 字节")):
            r = s.run("S68-shape-inline-" + kind, lite_green, lite=True, mode=f"shape-inline:{kind}",
                      keep=True, extra=["--until", "5"])
            try:
                good = (r["rc"] == 2 and r["faults"] == ["SHAPE_LIMIT"] and
                        r["steps"][-1][1:] == ("shape", "FAULT") and not r["reds"] and detail in r["err"] and
                        r["err"].count("FM LOG shape-budget 组=") == 1 and
                        not os.path.exists(os.path.join(r["work"], "trusted", "derived.json")))
                ok = check(f"S68 单组 {kind} 越限立即停止解码，未读后续无效 JSON，SHAPE_LIMIT 退 2", good, r) and ok
            finally:
                rmtree(r["work"])
        return ok

    @case("S69")
    def _():
        path = "formal_math/Chan/Thm/UsesMathlib.lean"
        src = b"module\npublic import Mathlib.Data.Nat.Basic\n"
        variants = (("空 mathlib", "empty", "依赖包缺 lakefile"),
                    ("符号链接包", "symlink", "依赖包必须是真实目录"),
                    ("缺 Lake 配置", "no-config", "依赖包缺 lakefile"),
                    ("只有 Lake 配置和 .lake 中的源码", "no-source", "没有 Lean 源码"),
                    ("直接依赖缺 .olean（同名目录不算）", "no-olean", "缺预编译 .olean"))
        ok = True
        for label, variant, detail in variants:
            packages = s.workdir("S69-pkgs-" + variant)
            pkg = os.path.join(packages, "mathlib")
            source = {}
            if variant not in ("empty", "no-config"):
                source["lakefile.lean"] = b"import Lake\nopen Lake DSL\npackage mathlib\nlean_lib Mathlib\n"
            if variant not in ("empty", "no-source"):
                source["Mathlib.lean"] = b"module\n"
            pin = dependency_fixture(pkg, source, config="lakefile.lean")
            files = {**s.lite_files, path: src, "formal_math/lake-manifest.json": dependency_manifest(pin)}
            files["formal_math/lakefile.toml"] = require_fixture(lakefile(files, require=False), pin)
            head = s.repo.commit(files)
            if variant != "empty":
                lib = os.path.join(pkg, ".lake", "build", "lib", "lean")
                os.makedirs(lib)
                if variant == "no-olean":
                    os.mkdir(os.path.join(lib, "Fake.olean"))
                else:
                    open(os.path.join(lib, "Mathlib.olean"), "wb").close()
                if variant == "no-source":
                    open(os.path.join(lib, "Build.lean"), "wb").close()
                if variant == "symlink":
                    real = pkg + "-real"
                    os.rename(pkg, real)
                    os.symlink(real, pkg)
            r = s.run("S69-" + variant, head, base=head, packages=packages, extra=["--until", "5"])
            if variant == "no-olean":
                good = shape_cache_fault(r, detail, lake=False)
                stage = 5
            else:
                good = fetch_package_fault(r, detail)
                stage = 2
            ok = check(f"S69 {label}：第 {stage} 步 PACKAGES 退 2", good, r) and ok
        return ok

    @case("S70")
    def _():
        packages = s.workdir("S70-pkgs")
        pkg = os.path.join(packages, "pinned")
        pin = dependency_fixture(pkg, {"lakefile.toml": b'name = "pinned"\nbuildDir = "out"\n',
                                       "Pinned.lean": b"module\n", ".gitignore": b"/out/\n"})
        head = s.lite({"formal_math/lake-manifest.json": dependency_manifest(pin),
                       "formal_math/lakefile.toml": require_fixture(s.lite_files["formal_math/lakefile.toml"], pin)})
        lib = os.path.join(pkg, "out", "lib", "lean")
        os.makedirs(os.path.join(lib, "Chan"))
        open(os.path.join(lib, "Chan", "Smoke.olean"), "wb").close()
        ok = True
        for variant, root in (("Chan/Smoke.olean", "内容根"), ("ChanExplore.olean.private", "内容根"),
                              ("Init.olean", "工具链根")):
            artifact = os.path.join(lib, variant)
            if variant != "Chan/Smoke.olean":
                open(artifact, "wb").close()
            r = s.run("S70-cache-root", head, base=head, packages=packages, extra=["--until", "5"])
            good = shape_cache_fault(r, f"依赖缓存含与{root}重名的模块", lake=False)
            ok = check(f"S70 Lake 自定义缓存目录含 {variant}：形状 PACKAGES 退 2", good, r) and ok
            os.unlink(artifact)
            if variant == "Chan/Smoke.olean":
                os.rmdir(os.path.join(lib, "Chan"))
        return ok

    @case("S71")
    def _():
        gate = "formal_math/verification/"
        fixture = gate + "r14-fixtures/candidate.dat"
        approved = ["--trusted-change-approved", "--until", "2"]
        base_bytes = sum(len(data) for path, data in s.lite_files.items()
                         if path.startswith(gate) or path.rsplit("/", 1)[-1] in CONFIG_NAMES or path.endswith(".lean"))
        single = max(map(len, s.lite_files.values()))
        same = b"next gate fixture\n"
        oversized = s.lite({fixture: b"x" * (single + 1)})
        repeated = s.lite({fixture: same, fixture + ".copy": same})
        forbidden_path = s.lite({fixture + " bad": same})
        oid = s.repo.git("hash-object", "-w", "--stdin", data=same).strip()
        forbidden_mode = s.repo.commit({**s.lite_files, fixture: same}, s.lite_base, raw={
            os.path.dirname(fixture): entry(b"120000", b"candidate.dat", oid),
        })
        variants = (
            ("单文件超限", oversized, f"fetch-limit:{single}:{base_bytes + single + 1}", "TRUSTED_FETCH_LIMIT",
             "下一轮单文件"),
            ("累计超限（含配置、内容与两条同 blob 的路径）", repeated,
             f"fetch-limit:{single}:{base_bytes + 2 * len(same) - 1}", "TRUSTED_FETCH_LIMIT", "下一轮取料共"),
            ("非法路径段", forbidden_path, "fetch-approved-infra", "TRUSTED_TREE_FORM", "路径合规"),
            ("符号链接", forbidden_mode, "fetch-approved-infra", "TRUSTED_TREE_FORM", "100644"),
        )
        ok = True
        for label, head, mode, code, detail in variants:
            r = s.run("S71-next-gate-red", head, branch="infra/selftest", lite=True, mode=mode, extra=approved, keep=True)
            try:
                good = (r["rc"] == 1 and r["reds"] == {code} and last_step(r) == "fetch" and
                        detail in r["out"] and "已启动内容流" not in r["err"] and
                        not os.path.exists(os.path.join(r["work"], "trusted")))
                if mode.startswith("fetch-limit:"):
                    good = good and r["steps"][0] == ("1", "precheck", "GREEN")
                ok = check(f"S71 已批准 infra 候选 {label}：静态判红，未取料", good, r) and ok
            finally:
                rmtree(r["work"])
        r = s.run("S71-budget-equal", repeated, branch="infra/selftest", lite=True,
                  mode=f"fetch-limit:{single}:{base_bytes + 2 * len(same)}", extra=approved, keep=True)
        try:
            good = (r["rc"] == 2 and not r["faults"] and not r["reds"] and
                    r["steps"][-1] == ("2", "fetch", "GREEN") and "FM RESULT PARTIAL" in r["out"] and
                    not os.path.lexists(os.path.join(r["work"], "trusted", fixture.removeprefix("formal_math/"))))
            return check("S71 刚好达到预算：取料绿，候选门禁文件不落盘", good, r) and ok
        finally:
            rmtree(r["work"])

    @case("S72")
    def _():
        gate = "formal_math/verification/r15-fixtures/"
        approved = ["--trusted-change-approved", "--until", "2"]
        variants = (
            ("单段 256 字节", gate + "a" * 256, "fetch-fs-name-wide", True),
            ("全长 1025 字节", gate + "/".join(["a" * 250] * 3 + ["b" * (1025 - len(gate) - 753)]),
             "fetch-approved-infra", True),
            ("物化目标刚好达到 PC_PATH_MAX", gate + "x" * 80, "fetch-fs-path-limit", True),
            ("单段超过 PC_NAME_MAX", gate + "x" * 80, "fetch-fs-name-limit", True),
            ("内容文件单段 256 字节", "formal_math/Chan/" + "a" * 251 + ".lean", "fetch-approved-infra", True),
            ("单段 255 字节", gate + "a" * 255, "fetch-approved-infra", False),
            ("全长 1024 字节", gate + "/".join(["a" * 250] * 3 + ["b" * (1024 - len(gate) - 753)]),
             "fetch-approved-infra", False),
        )
        ok = True
        for label, path, mode, too_long in variants:
            r = s.run("S72-next-gate-path", s.lite({path: b"fixture\n"}), branch="infra/selftest", lite=True,
                      mode=mode, extra=approved, keep=True)
            try:
                if too_long:
                    good = (r["rc"] == 1 and r["reds"] == {"TRUSTED_TREE_FORM"} and
                            r["steps"] == [("2", "fetch", "RED")] and
                            not os.path.exists(os.path.join(r["work"], "trusted")))
                else:
                    good = (r["rc"] == 2 and not r["reds"] and not r["faults"] and
                            r["steps"] == [("2", "fetch", "GREEN")] and "FM RESULT PARTIAL" in r["out"])
                ok = check(f"S72 已批准 infra 候选路径：{label}", good, r) and ok
            finally:
                rmtree(r["work"])
        return ok

    @case("S73")
    def _():
        r = s.run("S73-env-lock-limit", lite_green, lite=True, mode="env-lock-limit")
        good = (r["rc"] == 2 and r["faults"] == ["ENV_LIMIT"] and not r["reds"] and
                r["steps"][-1:] == [("7", "env", "FAULT")] and "锁行超过 1 条" in r["err"])
        return check("S73 第 7 步锁行超条数：ENV_LIMIT 退 2，未读后续非法 JSON", good, r)

    @case("S74")
    def _():
        # 用真实配置，不让 template().lakefile() 随新增的模块自动改 glob。
        paths = ("Chan.lean", "Chan/Smoke.lean", "ChanTest/Probe.lean", "ChanDyn/BuildAnchor.lean",
                 "ChanChallenge/BuildAnchor.lean", "ChanExplore/BuildAnchor.lean", "ChanExplore.lean")
        root = "formal_math/ChanExplore.lean"
        # 只测真实配置的 glob；最小源码树不随主线探索库、声明锁一起增长。
        real = {**trusted_files(), **{"formal_math/" + rel: read(os.path.join(FM, rel)) for rel in
                                    (*CONFIG_NAMES, *paths)},
                root: b"module\n\npublic import ChanExplore.BuildAnchor\n",
                "formal_math/statement-lock.json": b"{}\n"}
        base = s.repo.commit(real)
        head = s.repo.commit({**real, root: real[root] + b"\n-- Standalone proof-root change.\n"}, base)
        r = s.run("S74-real-lake-explore-root", head, base=base, keep=True)
        try:
            if r["rc"] != 0:
                return check("S74 真实 Lake 配置：7 个 .olean，七步全绿", False, r)
            lake = os.path.join(r["work"], "audited", ".lake", "build", "lib", "lean")
            mods = Path(r["work"], "step6", "mods.txt")
            dirs = mods.with_name("dirs.txt")
            helper = read(os.path.join(r["work"], "step6", "helper.py"))
            stems = {p.removesuffix(".lean") for p in paths}
            good = (r["rc"] == 0 and r["steps"][-2:] == [("6", "build", "GREEN"), ("7", "env", "GREEN")] and
                    all(os.path.isfile(os.path.join(lake, stem + ".olean")) for stem in stems) and
                    read(os.path.join(r["work"], "audited", "lakefile.toml")) == real["formal_math/lakefile.toml"])
            ok = check("S74 真实 Lake 配置：proof 修改无入边的 ChanExplore.lean，7 个 .olean，七步全绿", good, r)
            allowed_dirs = {"build", "packages", "config", "build/lib", "build/ir", "build/lib/lean"}
            for stem in stems:
                parent, sep, _ = stem.rpartition("/")
                if sep:
                    allowed_dirs.update(["build/lib/lean/" + parent, "build/ir/" + parent])
            compact = (mods.is_file() and dirs.is_file() and
                       all(f.stat().st_mode & 0o777 == 0o444 for f in (mods, dirs)) and
                       sorted(read(mods).decode().splitlines()) == sorted(stems) and
                       read(dirs).decode().splitlines() == sorted(allowed_dirs) and
                       not any(stem.encode() in helper for stem in stems))
            return check("S74 模块与允许目录各用只读清单；第 6 步辅助器没有内嵌模块产物路径", compact, r) and ok
        finally:
            rmtree(r["work"])

    @case("S75")
    def _():
        r = s.run("S75-build-module-limit", lite_green, lite=True, mode="build-module-limit", keep=True)
        try:
            good = (r["rc"] == 2 and r["faults"] == ["BUILD_DISK_LIMIT"] and not r["reds"] and
                    r["steps"][-1:] == [("6", "build", "FAULT")] and "超过 .lake inode 上限" in r["err"] and
                    not any(os.path.lexists(os.path.join(r["work"], rel)) for rel in ("step6", "audited/.lake")))
            return check("S75 模块数超过 inode 硬限，退 2 且不准备沙箱或产物路径", good, r)
        finally:
            rmtree(r["work"])

    @case("S76")
    def _():
        head = s.lite({"formal_math/statement-lock.json": b'{"first": "a", "second": "b"}'})
        r = s.run("S76-candidate-lock-limit", head, branch="decl/lock", lite=True, mode="candidate-lock-limit", keep=True)
        try:
            good = (r["rc"] == 2 and r["faults"] == ["ENV_LIMIT"] and not r["reds"] and
                    r["steps"][-1:] == [("7", "env", "FAULT")] and
                    "ENV_LIMIT formal_math/statement-lock.json 候选锁条目超过 1 条" in r["err"] and
                    not os.path.exists(os.path.join(r["work"], "trusted", "env-manifest.json")))
            return check("S76 候选锁超过条目上限：第 7 步退 2，未生成清单或启动审计器", good, r)
        finally:
            rmtree(r["work"])

    @case("S77")
    def _():
        ok = True
        for kind, detail in (("count", "超过 1 条"), ("bytes", "共超过 1600 字节")):
            for shared in (False, True):
                lock = json.dumps({("缠" * 600) + str(i): "stale" for i in range(1 if shared else 2)}).encode()
                head = s.lite({"formal_math/statement-lock.json": lock})
                variant = kind + ("-shared" if shared else "")
                r = s.run("S77-lock-red-budget", head, branch="decl/lock", lite=True, mode="lock-red-budget:" + variant)
                good = (r["rc"] == 2 and r["faults"] == ["ENV_LIMIT"] and not r["reds"] and
                        r["steps"][-1:] == [("7", "env", "FAULT")] and "ENV_LIMIT env 环境诊断" + detail in r["err"])
                ok = check("S77 锁差异诊断超过%s预算%s：第 7 步退 2" %
                           ("条数" if kind == "count" else "UTF-8 字节", "（与审计器共用）" if shared else ""),
                           good, r) and ok
        return ok

    @case("S54")
    def _():
        r = s.run("S54-shape-plan", lite_green, lite=True, extra=["--until", "3"], keep=True)
        try:
            if r["rc"] != 2 or r["faults"] or r["steps"][-1:] != [("3", "auditor", "GREEN")]:
                return check("S54 形状计划：准备审计程序", False, r)
            trusted = os.path.join(r["work"], "trusted")
            fixture = os.path.join(trusted, "shape-plan-graph")
            os.mkdir(fixture)
            prefix = s.resolve_toolchain(read(os.path.join(FM, "lean-toolchain")))
            ctx = SimpleNamespace(prefix=prefix, trusted_dir=trusted, workdir=r["work"], packages=s.fake_packages,
                                  repo_paths=[s.repo.path, os.path.realpath(os.path.dirname(FM))])
            auditor = os.path.join(trusted, "verification/auditor/.lake/build/bin/fm_audit")
            chain = [f"Chain{i}" for i in range(500)]
            graph = {a: [(b, True)] for a, b in zip(chain, chain[1:])}
            graph[chain[-1]] = [("Lib.Z", True), ("Lib.Private", False)]
            graph[chain[1]].append(("Lib.A", True))
            graph.update({
                "A": [("B", True), ("Lib.PrivateA", False)],
                "B": [("C", True), ("Lib.B", True)],
                "C": [("A", True), ("D", True)],
                "D": [("D", True), (chain[0], True), ("A", False), ("Lib.B", True)],
                "E": [("A", False), ("B", False), ("Lib.DirectE", False)],
                "F": [("D", True), ("E", True)],
                "G": [("G", False), ("Lib.G", True), ("Lib.PrivateG", False)],
            })

            def reference(root):
                todo, seen, libs = [(root, True)], set(), set()
                while todo:
                    mod, direct = todo.pop()
                    for dep, exported in graph[mod]:
                        if not (direct or exported):
                            continue
                        if dep not in graph:
                            libs.add(dep)
                        elif dep not in seen:
                            seen.add(dep)
                            todo.append((dep, False))
                return sorted(libs)

            files, expected = [], []
            for mod, imports in graph.items():
                path = os.path.join(fixture, mod + ".lean")
                with open(path, "w", encoding="utf-8") as f:
                    f.write("module\n" + "".join(("public " if export else "") + f"import {name}\n"
                                                 for name, export in imports))
                files.append((mod, path))
                expected.append(["plan", path, mod, reference(mod)])
            expected.append(["result", "shape-plan", "green", len(files)])
            args = s.manifest_args(ctx, "s54-shape-plan", files)
            start = time.monotonic()
            p = s.sandbox(ctx, [auditor, "shape-plan", *args], [("--ro-bind", trusted, trusted)], {}, fixture,
                          15, "PROBE", "shape-plan")
            elapsed = time.monotonic() - start
            actual = [json.loads(line) for line in p.stdout.splitlines()]
            return check("S54 形状计划：500 模块公开链、含环与私有边逐模块等价",
                         p.returncode == 0 and actual == expected, r, f"{len(files)} 模块，{elapsed:.3f}s")
        finally:
            rmtree(r["work"])

    @case("S55")
    def _():
        working = Repo(os.path.join(s.tmp, "S55-working"))
        head = working.commit(s.lite_files)
        bin_dir = os.path.join(working.path, "bin")
        os.mkdir(bin_dir)
        os.makedirs(os.path.join(working.path, "lib", "lean"))
        marker = os.path.join(working.path, "lean-ran")
        for name in ("lean", "lake"):
            path = os.path.join(bin_dir, name)
            with open(path, "w") as f:
                f.write(f"#!{sys.executable}\nopen({marker!r}, 'w').close()\n")
            os.chmod(path, 0o755)
        argv = ["--repo", os.path.join(working.path, ".git"), "--base", head, "--head", head,
                "--branch", "proof/selftest", "--workdir", s.workdir("S55-rejected"), "--packages", s.fake_packages]
        r = s.run("S55-dotgit", head, argv=argv, lite=True,
                  env={"ELAN_HOME": os.path.join(s.tmp, "no-elan"),
                       "PATH": bin_dir + os.pathsep + os.environ["PATH"]})
        bad = check("S55 普通仓库 .git 在准备阶段 REPO 退 2，候选版本程序零执行",
                    r["rc"] == 2 and r["faults"] == ["REPO"] and not r["steps"] and
                    "非裸仓库无法确定工作树顶层" in r["err"] and not os.path.exists(marker), r)
        bare = Repo(os.path.join(s.tmp, "S55-bare.git"), bare=True)
        head = bare.commit(s.lite_files)
        r = s.run("S55-bare", head, base=head, repo=bare, lite=True)
        good = check("S55 git init --bare 的真裸仓库七步全绿", r["rc"] == 0, r)
        return bad and good

    @case("S56")
    def _():
        r = s.run("S56-shape-deadline", lite_green, lite=True, mode="shape-deadline")
        calls = re.findall(r"^FM LOG shape-deadline (.+)$", r["err"], re.M)
        good = (r["rc"] == 2 and r["faults"] == ["AUDITOR"] and last_step(r) == "shape" and
                calls == ["shape-plan:10", "shape-closure:7", "shape:7", "shape:3"] and
                "第 5 步总耗时超过 10 秒" in r["err"])
        return check("S56 形状计划和多组审计共享 10 秒预算，预算耗尽不启动下一组", good, r, str(calls))

    oracle_src = read(os.path.join(VERIFICATION, "must_green", "known-not-covered", "linarith-oracle-eval", "formal_math",
                                   "Chan", "Thm", "LinarithOracle.lean"))
    oracle_head = s.repo.commit({**s.base_files, "formal_math/Chan/Thm/LinarithOracle.lean": oracle_src}, s.base)

    @case("H4")
    def _():
        mark = "FM-R2-LINARITH-ORACLE-RAN"
        r = s.run("H4-linarith-oracle", oracle_head)
        in_log = [l for l in r["err"].splitlines() if mark in l]
        outside = [os.path.join(d, n) for root in (s.tmp, s.repo.path) for d, _, ns in os.walk(root)
                   for n in ns if mark in n]
        good = r["rc"] == 0 and bool(in_log) and all(l.startswith("FM LOG build ") for l in in_log) and \
            mark not in r["out"] and not outside
        return check("H4 已知不防 linarith (oracle := …)（独审 r2 甲-2）：第 5 步按设计放行、七步全绿，取值在构建期被求值；"
                     "标记只出现在 FM LOG build 行里，沙箱外没有带标记的文件", good, r,
                     "标记行=%d 沙箱外=%s" % (len(in_log), outside or "无"))

    def dependency_head(pkg_pin, module=None, parent=None):
        files = {**s.lite_files, "formal_math/lake-manifest.json": dependency_manifest(pkg_pin)}
        if module:
            files["formal_math/Chan/Thm/R17UsesDep.lean"] = f"module\npublic import {module}\n".encode()
        return s.repo.commit(files, parent)

    def fetch_package_fault(result, detail):
        return (result["rc"] == 2 and result["faults"] == ["PACKAGES"] and not result["reds"] and
                result["steps"] == [("1", "precheck", "GREEN"), ("2", "fetch", "FAULT")] and
                "FM RESULT FAULT fetch PACKAGES" in result["out"] and detail in result["err"])

    @case("S78a")
    def _():
        packages = s.workdir("S78a-pkgs")
        pkg = os.path.join(packages, "batteries")
        pin = dependency_fixture(pkg, {"lakefile.toml": b'name = "batteries"\n', "Batteries.lean": b"module\n"})
        base = dependency_head(pin, "Batteries.NewModule")
        # 候选只升级已批准的清单；被审机器仍是基线缓存。
        tree = dependency_git(pkg, "rev-parse", "HEAD^{tree}").strip().decode()
        new_commit = dependency_git(pkg, "commit-tree", tree, "-p", pin["rev"], "-m", "新版本").strip().decode()
        assert new_commit != pin["rev"]
        head = dependency_head({**pin, "rev": new_commit}, "Batteries.NewModule", parent=base)
        r = s.run("S78a-stale-cache", head, base=base, branch="infra/selftest", lite=True, packages=packages,
                  extra=["--trusted-change-approved"])
        return check("S78a 已批准的依赖升级遇旧缓存：第 2 步 PACKAGES，而不是 SHAPE_IMPORT",
                     fetch_package_fault(r, "HEAD 与清单 rev 不匹配"), r)

    @case("S78b")
    def _():
        packages = s.workdir("S78b-pkgs")
        outer = Repo(packages)
        rev = outer.commit({"outside": b"fixture"})
        outer.git("update-ref", "HEAD", rev)
        pkg = os.path.join(packages, "batteries")
        pin = dependency_fixture(pkg, {"lakefile.toml": b'name = "batteries"\n', "Batteries.lean": b"module\n"})
        rmtree(os.path.join(pkg, ".git"))
        head = dependency_head({**pin, "rev": rev}, "Batteries.NewModule")
        r = s.run("S78b-missing-git", head, base=head, lite=True, packages=packages)
        ok = check("S78b 缓存缺 .git，外层仓库恰有同一 HEAD：第 2 步 PACKAGES",
                   fetch_package_fault(r, "无法读取依赖包"), r)
        other = os.path.join(s.workdir("S78b-other"), "batteries")
        pin = dependency_fixture(other, {"lakefile.toml": b'name = "batteries"\n', "Batteries.lean": b"module\n"})
        os.mkdir(os.path.join(other, "nested"))
        dependency_git(other, "config", "core.worktree", "../nested")
        head = dependency_head(pin)
        r = s.run("S78b-wrong-root", head, base=head, lite=True, packages=os.path.dirname(other), extra=["--until", "2"])
        return check("S78b Git 工作树顶层不等于真实包根",
                     fetch_package_fault(r, "Git 工作树顶层不等于包根"), r) and ok

    @case("S78c")
    def _():
        packages = s.workdir("S78c-pkgs")
        pkg = os.path.join(packages, "batteries")
        pin = dependency_fixture(pkg, {"lakefile.toml": b'name = "batteries"\n', "Batteries.lean": b"module\n"})
        ok = True
        for label, candidate in (("非 git", {**pin, "type": "path"}), ("缺 rev", {**pin, "rev": None}),
                                 ("无效 OID", {**pin, "rev": "g" * 40})):
            head = dependency_head(candidate)
            r = s.run("S78c-invalid-pin", head, base=head, lite=True, packages=packages, extra=["--until", "2"])
            ok = check(f"S78c {label}：第 2 步 PACKAGES", fetch_package_fault(r, "必须是 git 类型且 rev"), r) and ok
        return ok

    def nested_cache_sentinels(pkg, subdir=""):
        active = Path(pkg, subdir, ".lake")
        for path in (Path(pkg, ".lake", "packages", "nested", ".git", "config"),
                     active / "packages/nested/.git/config", active / "build/ir/fm-fixture/.git/config",
                     active / "build/ir/fm-fixture/keep", active / "build/fm-metadata/.git",
                     active / "unrelated.txt"):
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("FM_SELFTEST_CACHE_SENTINEL")

    @case("S78d")
    def _():
        packages = s.workdir("S78d-pkgs")
        pkg = os.path.join(packages, "batteries")
        project = Path(pkg, "nested")
        module = "Batteries.NestedProject"
        pin = dependency_fixture(pkg, {
            "nested/lakefile.toml": b'name = "batteries"\n[[lean_lib]]\nname = "Batteries"\n',
            "nested/lake-manifest.json": json.dumps({**json.loads(LITE_MANIFEST), "name": "batteries"}).encode(),
            "nested/Batteries/NestedProject.lean": b"module\npublic section\ndef r23NestedProject : Nat := 7\n",
        }, subdir="nested", links={"alias": "nested"})
        dependency_build(str(project), module)
        nested_cache_sentinels(pkg, "nested")
        source = f"module\npublic import {module}\nexample : Nat := r23NestedProject\n".encode()
        upper = dependency_head({**pin, "rev": pin["rev"].upper()})
        upper_result = s.run("S78d-uppercase-fetch", upper, base=upper, lite=True, packages=packages,
                             extra=["--until", "2"])
        ok = check("S78d 取料接受大写 OID", upper_result["rc"] == 2 and not upper_result["faults"] and
                   upper_result["steps"][-1:] == [("2", "fetch", "GREEN")] and
                   "FM RESULT PARTIAL" in upper_result["out"], upper_result)
        r = r19_shape("S78d-subdir-full", packages, pin, module, source=source, mode="nested-cache-view", full=True)
        observed = set(re.findall(r"^FM LOG package-view (.+)$", r["err"], re.M))
        ok = check("S78d subDir 真实缓存导入、构建、环境审计全绿，嵌套 Git 全部 ENOENT",
                   r["rc"] == 0 and "1 个外部模块通过 Lake 只读缓存核验" in r["out"] and
                   observed == {"cache-env", "cache-query", "shape-plan", "shape-closure", "shape", "build", "env"},
                   r, str(sorted(observed))) and ok
        for subdir, detail in (("nested/../nested", "必须是包内的相对路径"),
                               (str(project), "必须是包内的相对路径"), ("alias", "subDir 不允许符号链接")):
            head = dependency_head({**pin, "subDir": subdir})
            r = s.run("S78d-invalid-subdir", head, base=head, lite=True, packages=packages, extra=["--until", "2"])
            ok = check(f"S78d subDir 校验：{detail}", fetch_package_fault(r, detail), r) and ok
        return ok

    def shape_dependency_case(case_id, packages, pin, module, expected):
        head = dependency_head(pin, module)
        r = s.run(case_id + "-source-dir", head, base=head, lite=True, packages=packages, extra=["--until", "5"])
        if expected == "SHAPE_IMPORT":
            good = r["rc"] == 1 and r["reds"] == {"SHAPE_IMPORT"} and not r["faults"]
        else:
            good = r["rc"] == 2 and not r["reds"] and r["faults"] == ["PACKAGES"] and expected in r["err"]
        return check(f"{case_id} {module}：第 5 步 {expected}", good and last_step(r) == "shape", r)

    @case("S79a")
    def _():
        cases = (("包级", 'srcDir = "src"\n', "src"),
                 ("库级", '[[lean_lib]]\nname = "Batteries"\nsrcDir = "src"\n', "src"),
                 ("两级组合", 'srcDir = "src"\n[[lean_lib]]\nname = "Batteries"\nsrcDir = "lib"\n', "src/lib"))
        ok = True
        for label, config, src in cases:
            packages = s.workdir("S79a-pkgs-" + label)
            pkg = os.path.join(packages, "batteries")
            pin = dependency_fixture(pkg, {"lakefile.toml": ('name = "batteries"\n' + config).encode(),
                                           src + "/Batteries/R17Fixture.lean": b"module\n"})
            ok = shape_dependency_case("S79a", packages, pin, "Batteries.R17Fixture", "CACHE_MISSING") and ok
        return ok

    @case("S79b")
    def _():
        variants = ((b"srcDir = [\n", "TOML 无法解读"), (b"srcDir = 17\n", "srcDir 必须是包内的相对路径"),
                    (b'srcDir = "../escape"\n', "srcDir 必须是包内的相对路径"),
                    (b'srcDir = "/absolute"\n', "srcDir 必须是包内的相对路径"),
                    (b'lean_lib = {name = "Batteries"}\n', "lean_lib 必须是表数组"),
                    (b'srcDir = "alias"\n', "srcDir 解析到包外"))
        ok = True
        for config, detail in variants:
            packages = s.workdir("S79b-pkgs")
            pkg = os.path.join(packages, "batteries")
            pin = dependency_fixture(pkg, {"nested/lakefile.toml": config, "nested/Batteries.lean": b"module\n",
                                           "elsewhere/Anchor.lean": b"module\n"},
                                     subdir="nested", links={"nested/alias": "../elsewhere"} if b'"alias"' in config else None)
            head = dependency_head(pin)
            r = s.run("S79b-invalid-layout", head, base=head, lite=True, packages=packages, extra=["--until", "2"])
            ok = check(f"S79b TOML 布局无效：{detail}", fetch_package_fault(r, detail), r) and ok
        return ok

    @case("S80a")
    def _():
        packages = s.workdir("S80a-pkgs")
        pkg = os.path.join(packages, "batteries")
        config = b'import Lake\nopen Lake DSL\npackage batteries\nlean_lib Batteries where\n  srcDir := "src"\n'
        pin = dependency_fixture(pkg, {"lakefile.lean": config, "src/Batteries/R17Fixture.lean": b"module\n",
                                       "nested/examples/Batteries/R17Other.lean": b"module\n"},
                                 config="lakefile.lean")
        ok = True
        for name, expected in (("R17Fixture", "CACHE_MISSING"), ("R17Other", "CACHE_MISSING"),
                               ("NoSuchModule", "SHAPE_IMPORT")):
            ok = shape_dependency_case("S80a", packages, pin, "Batteries." + name, expected) and ok
        return ok

    @case("S80b")
    def _():
        packages = s.workdir("S80b-pkgs")
        pkg = os.path.join(packages, "batteries")
        cfg = b"import Lake\nopen Lake DSL\npackage batteries\n"
        pin = dependency_fixture(pkg, {"lakefile.lean": cfg, "Aux.lean": b"module\n"},
                                 config="lakefile.lean")
        # 缓存及 Git 元数据里的同名源码既不证明库根，也不参与源码探测。
        for skip in (".git", ".lake"):
            hidden = os.path.join(pkg, skip, "Batteries")
            os.makedirs(hidden)
            open(os.path.join(hidden, "R17Fixture.lean"), "wb").close()
        return shape_dependency_case("S80b", packages, pin, "Batteries.R17Fixture", "CACHE_LAYOUT")

    @case("S80c")
    def _():
        packages = s.workdir("S80c-pkgs")
        pkg = os.path.join(packages, "batteries")
        cfg = b"import Lake\nopen Lake DSL\npackage batteries\n"
        pin = dependency_fixture(pkg, {"nested/lakefile.lean": cfg,
                                       "nested/Batteries.lean": b"module\n", "elsewhere/Anchor.lean": b"module\n"},
                                 config="lakefile.lean", subdir="nested", links={"nested/escape": "../elsewhere"})
        ok = shape_dependency_case("S80c", packages, pin, "Batteries.R17Fixture", "源码树符号链接解析到包外")
        entry = os.path.join(pkg, "unreadable")
        os.mkdir(entry, 0)
        try:
            head = dependency_head(pin)
            r = s.run("S80c-unreadable", head, base=head, lite=True, packages=packages, extra=["--until", "2"])
            ok = check("S80c 不可读包子树：第 2 步 PACKAGES", fetch_package_fault(r, "无法读取依赖包"), r) and ok
        finally:
            os.chmod(entry, 0o700)
        return ok

    def r19_cache(case_id, *, with_docs=False, extra_files=None):
        packages = s.workdir(case_id + "-packages")
        pkg = os.path.join(packages, "batteries")
        mod = "Batteries.R19Fixture"
        src = "Batteries/R19Fixture.lean"
        files = {"lakefile.toml": b'name = "batteries"\n[[lean_lib]]\nname = "Batteries"\n',
                 src: (M + "def r19Fixture : Nat := 1\n").encode(), **(extra_files or {})}
        if with_docs:
            files["README.md"] = b"fixture"
        pin = dependency_fixture(pkg, files, links={"docs/README.md": "../README.md"} if with_docs else None)
        return packages, pkg, os.path.join(pkg, src), mod, pin, dependency_build(pkg, mod)

    def r19_shape(case_id, packages, pin, module, *, extra_module=None, mode="cache-witness", source=None,
                  full=False, keep=False, env=None):
        files = {**s.lite_files, "formal_math/lake-manifest.json": dependency_manifest(pin)}
        files["formal_math/lakefile.toml"] = require_fixture(files["formal_math/lakefile.toml"], pin)
        files["formal_math/Chan/Thm/UsesR19.lean"] = source or f"module\npublic import {module}\n".encode()
        if extra_module:
            files["formal_math/Chan/Thm/AlsoUsesR19.lean"] = (
                f"module\npublic import {module}\npublic import {extra_module}\n").encode()
        head = s.repo.commit(files)
        return s.run(case_id, head, base=head, lite=True, packages=packages, mode=mode, keep=keep, env=env,
                     extra=() if full else ["--until", "5"])

    def shape_cache_fault(r, detail, *, lake):
        return (r["rc"] == 2 and not r["reds"] and r["faults"] == ["PACKAGES"] and
                r["steps"][-2:] == [("4", "headers", "GREEN"), ("5", "shape", "FAULT")] and
                detail in r["err"] and "启动形状审计" not in r["err"] and
                r["err"].count("验证 Lake 挂载") == int(lake))

    @case("S82a")
    def _():
        packages, pkg, src, module, pin, _ = r19_cache("S82a")
        with open(src, "wb") as f:
            f.write((M + "def r19Fixture : Nat := 22\n").encode())
        rev = dependency_commit(pkg)
        assert rev != pin["rev"]
        new_pin = {**pin, "rev": rev, "inputRev": rev}
        r = r19_shape("S82a-stale", packages, new_pin, module)
        return check("S82a rev2 工作树干净，但沿用 rev1 的 .olean/.trace：在启动形状审计前拒绝",
                     shape_cache_fault(r, "Lake 预编译 trace 核验失败", lake=True), r)

    @case("S82b")
    def _():
        packages, pkg, src, _, pin, _ = r19_cache("S82b")
        data = read(src)
        ok = True
        for label, path in (("已跟踪源码有改动", src), ("多余未跟踪源码", os.path.join(pkg, "Untracked.lean"))):
            with open(path, "wb") as f:
                f.write(data + b"-- dirty\n")
            head = dependency_head(pin)
            r = s.run("S82b-dirty", head, base=head, lite=True, packages=packages, extra=["--until", "2"])
            ok = check("S82b " + label, fetch_package_fault(r, "内容与清单 rev 不一致" if path == src else "有未跟踪文件"), r) and ok
            if path == src:
                with open(src, "wb") as f:
                    f.write(data)
            else:
                os.unlink(path)
        tree = dependency_git(pkg, "rev-parse", "HEAD^{tree}").strip().decode()
        pin = {**pin, "rev": tree}
        head = dependency_head(pin)
        r = s.run("S82b-not-commit", head, base=head, lite=True, packages=packages, extra=["--until", "2"])
        return check("S82b 清单 rev 指向真实树而非提交", fetch_package_fault(r, "依赖清单 rev 不是提交"), r) and ok

    @case("S82c")
    def _():
        packages, _, _, module, pin, olean = r19_cache("S82c")
        data = read(olean)
        ok = True
        for label, offset in (("魔数", 0), ("版本", 7), ("githash", 40)):
            with open(olean, "wb") as f:
                f.write(data[:offset] + bytes([data[offset] ^ 1]) + data[offset + 1:])
            r = r19_shape("S82c-header", packages, pin, module)
            ok = check("S82c .olean " + label + "改坏：只读闭包先拒绝，不启动 Lake query 或形状审计",
                       shape_cache_fault(r, "FM FAULT shape PACKAGES shape-closure "
                                         "预编译产物魔数、Lean 版本或 githash", lake=False), r) and ok
        with open(olean, "wb") as f:
            f.write(data)
        r = r19_shape("S82c-post-closure", packages, pin, module, mode="cache-post-header",
                      env={"FM_SELFTEST_PINNED": olean})
        ok = check("S82c 只读闭包枚举后 .olean 首字节变化：宿主在 Lake query 前拒绝",
                   shape_cache_fault(r, "预编译 .olean 魔数、Lean 版本或 githash", lake=False), r) and ok
        with open(olean, "wb") as f:
            f.write(data)
        os.unlink(olean.removesuffix(".olean") + ".trace")
        r = r19_shape("S82c-no-trace", packages, pin, module)
        return check("S82c 缺模块 trace：Lake 拒绝，形状审计未启动",
                     shape_cache_fault(r, "Lake 预编译 trace 核验失败", lake=True), r) and ok

    @case("S82d")
    def _():
        packages, pkg, _, module, pin, _ = r19_cache("S82d", with_docs=True)
        subprocess.run(["chmod", "-R", "a-w", pkg], check=True)
        try:
            r = r19_shape("S82d-readonly", packages, pin, module, extra_module="Std")
        finally:
            subprocess.run(["chmod", "-R", "u+w", pkg], check=True)
        good = (r["rc"] == 2 and not r["faults"] and not r["reds"] and
                r["steps"][-1:] == [("5", "shape", "GREEN")] and
                "1 个外部模块通过 Lake 只读缓存核验" in r["out"] and
                r["err"].count("解析 Lake 挂载") == r["err"].count("验证 Lake 挂载") == 1 and
                r["err"].count("启动形状审计") >= 2)
        return check("S82d 只读包和包内相对软链放行，多组依赖只验证一次，Std 不交给 Lake", good, r)

    @case("S83")
    def _():
        packages = s.workdir("S83-packages")
        pin = dependency_fixture(os.path.join(packages, "batteries"), {
            "lakefile.toml": b'name = "batteries"\nsrcDir = "src"\n[[lean_lib]]\nname = "Batteries"\n',
            "src/Batteries.lean": b"module\n", "Batteries/Stray.lean": b"module\n",
            "Batteries/Stray.With.Dot.lean": b"module\n",
        })
        main = shape_dependency_case("S83", packages, pin, "Batteries.Stray", "SHAPE_IMPORT")
        quoted = shape_dependency_case("S83", packages, pin, "Batteries.«Stray.With.Dot»", "SHAPE_IMPORT")
        return main and quoted

    @case("S84")
    def _():
        ok = True
        for item in ("lakefile.toml", "Batteries.lean", ".git", ".lake/build/lib/lean/Batteries.olean"):
            packages = s.workdir("S84-packages")
            pkg = os.path.join(packages, "batteries")
            files = {"lakefile.toml": b'name = "batteries"\n', "Batteries.lean": b"module\n"}
            if item in files:
                files["actual-" + item] = files.pop(item)
                pin = dependency_fixture(pkg, files, links={item: os.path.join(pkg, "actual-" + item)})
            else:
                pin = dependency_fixture(pkg, files)
                path = os.path.join(pkg, item)
                if item == ".git":
                    os.rename(path, path + "-real")
                else:
                    os.makedirs(os.path.dirname(path))
                    open(path + "-real", "wb").close()
                os.symlink(path + "-real", path)
            head = dependency_head(pin)
            r = s.run("S84-absolute-link", head, base=head, lite=True, packages=packages, extra=["--until", "2"])
            ok = check("S84 包内绝对符号链接 " + item, fetch_package_fault(r, "不允许绝对符号链接"), r) and ok
        return ok

    @case("S85")
    def _():
        tracked = "Batteries/Omitted/R20.lean"
        cases = (("非 cone 稀疏检出", ("sparse-checkout", "set", "--no-cone", "/lakefile.toml")),
                 ("cone 稀疏索引", ("sparse-checkout", "set", "--cone", "--sparse-index", "Visible")),
                 ("skip-worktree", ("update-index", "--skip-worktree", tracked)),
                 ("assume-unchanged", ("update-index", "--assume-unchanged", tracked)),
                 ("索引缺项", ("update-index", "--force-remove", tracked)),
                 ("暂存 .lake 项", ("add", "-f", ".lake/tracked")))
        ok = True
        for label, argv in cases:
            packages = s.workdir("S85-pkgs")
            pkg = os.path.join(packages, "batteries")
            pin = dependency_fixture(pkg, {"lakefile.toml": b'name = "batteries"\n',
                                           tracked: b"module\n", "Visible/Keep.lean": b"module\n"})
            if argv[0] == "add":
                os.makedirs(os.path.join(pkg, ".lake"))
                open(os.path.join(pkg, ".lake", "tracked"), "wb").close()
            dependency_git(pkg, *argv)
            if argv[0] == "sparse-checkout":
                assert not os.path.exists(os.path.join(pkg, tracked))
            index = os.path.join(pkg, ".git", "index")
            before = os.stat(index).st_mtime_ns
            head = dependency_head(pin, "Batteries.Omitted.R20")
            subprocess.run(["chmod", "-R", "a-w", pkg], check=True)
            try:
                r = s.run("S85-readonly", head, base=head, lite=True, packages=packages)
                detail = "索引与 HEAD 树不一致" if label in ("索引缺项", "暂存 .lake 项") else "索引含稀疏检出或被忽略"
                ok = check("S85 " + label + "：只读索引未改写，取料 PACKAGES 退 2",
                           fetch_package_fault(r, detail) and os.stat(index).st_mtime_ns == before, r) and ok
            finally:
                subprocess.run(["chmod", "-R", "u+w", pkg], check=True)
        return ok

    def shape_green(r, count):
        return (r["rc"] == 2 and not r["faults"] and not r["reds"] and
                r["steps"][-1:] == [("5", "shape", "GREEN")] and "FM RESULT PARTIAL" in r["out"] and
                f"{count} 个外部模块通过 Lake 只读缓存核验" in r["out"])

    @case("S86")
    def _():
        packages, pkg, src, module, pin, olean = r19_cache("S86")
        old = os.path.join(pkg, ".lake", "build")
        stale = s.workdir("S86-stale")
        os.rename(old, stale)
        with open(os.path.join(pkg, "lakefile.toml"), "wb") as f:
            f.write(b'name = "batteries"\nbuildDir = ".lake/artifacts"\nleanLibDir = "compiled"\n'
                    b'[[lean_lib]]\nname = "Batteries"\n')
        with open(os.path.join(pkg, ".gitignore"), "wb") as f:
            f.write(b"/artifacts/\n")
        with open(src, "wb") as f:
            f.write(b'module\npublic section\nnamespace Batteries\nscoped notation "r20new!" => 1\nend Batteries\n')
        rev = dependency_commit(pkg)
        pin = {**pin, "rev": rev, "inputRev": rev}
        dependency_build(pkg, module)
        current = os.path.join(pkg, ".lake", "artifacts", "compiled")
        olean_rel = os.path.join("Batteries", "R19Fixture.olean")
        assert os.path.isfile(os.path.join(current, olean_rel)) and not os.path.exists(olean)
        source = (f"module\npublic import {module}\n"
                  "open scoped Batteries\nexample : Nat := r20new!\n").encode()
        ok = True
        for label in ("无默认缓存", "默认目录留有同一工具链的旧产物"):
            if label.startswith("默认"):
                os.rename(stale, old)
                assert read(olean) != read(os.path.join(current, olean_rel))
            r = r19_shape("S86-custom-layout", packages, pin, module, mode="cache-layout", source=source)
            good = (shape_green(r, 1) and r["err"].count("解析 Lake 挂载") == 1 and
                    r["err"].count("验证 Lake 挂载") == 1 and
                    set(re.findall(r"^FM LOG cache-layout (.+)$", r["err"], re.M)) ==
                    {"/fm_packages/batteries/.lake/artifacts/compiled"})
            ok = check(f"S86 自定义 buildDir/leanLibDir（{label}）：核验和审计共用产物目录", good, r) and ok
        r = r19_shape("S86-count", packages, pin, module, mode="cache-layout", source=source, full=True, keep=True)
        try:
            try:
                count = elab_consistency(s, r["work"], packages=packages) if r["rc"] == 0 else {}
            except subprocess.CalledProcessError as e:
                count = {"failed_command": e.cmd[1], "exit": e.returncode}
            good = count.get("mismatch") == [] and count.get("commands", 0) > 0
            ok = check("S86 自定义布局和默认旧产物：形状与精化命令数一致", good, r, str(count)) and ok
        finally:
            rmtree(r["work"])
        config = Path(pkg, "lakefile.toml")
        config.write_bytes(config.read_bytes().replace(b".lake/artifacts", b"artifacts"))
        rev = dependency_commit(pkg)
        pin = {**pin, "rev": rev, "inputRev": rev}
        dependency_build(pkg, module)
        r = r19_shape("S86-ignored-layout", packages, pin, module, source=source, mode=None)
        ok = check("S86 在 .lake 外被忽略的未跟踪自定义缓存不进入沙箱",
                   shape_cache_fault(r, "缺预编译 .olean", lake=False), r) and ok
        return ok

    @case("S87")
    def _():
        packages = s.workdir("S87-pkgs")
        pkg = os.path.join(packages, "batteries")
        modules = [f"Batteries.R20{letter}" for letter in "ABC"]
        pin = dependency_fixture(pkg, {"lakefile.toml": b'name = "batteries"\n[[lean_lib]]\nname = "Batteries"\n',
                                       **{m.replace(".", "/") + ".lean": M.encode() for m in modules}})
        for module in modules:
            dependency_build(pkg, module)
        source = ("module\n" + "".join("public import " + m + "\n" for m in modules)).encode()
        r = r19_shape("S87-batches", packages, pin, modules[0], mode="cache-batches", source=source)
        rows = [row.split() for row in re.findall(r"^FM LOG cache-batches (.+)$", r["err"], re.M)]
        seconds = [float(row[1]) for row in rows]
        good = (shape_green(r, 3) and [row[0] for row in rows[:4]] == ["env", "query", "query", "query"] and
                all(row[2:] == ["1"] for row in rows[1:4]) and len(rows) > 4 and
                all(row[0] == "shape" for row in rows[4:]) and
                all(a > b > 0 for a, b in zip([70.0, *seconds], seconds)))
        ok = check("S87 三批真实 Lake query 与形状审计共用递减时限", good, r, str(rows))
        for mode, detail in (("wrong-file", "不是同一文件"), ("extra-line", "返回路径行数与目标数不一致")):
            r = r19_shape("S87-" + mode, packages, pin, modules[0], mode="cache-batches:" + mode, source=source)
            good = (shape_cache_fault(r, detail, lake=False) and
                    not any(line.startswith("FM LOG cache-batches shape ") for line in r["err"].splitlines()))
            ok = check(f"S87 query {mode}：在形状审计前报 PACKAGES 退 2", good, r) and ok
        return ok

    @case("S88")
    def _():
        packages = s.workdir("S88-packages")
        pkg = os.path.join(packages, "batteries")
        tracked = os.path.join(pkg, "Batteries.lean")
        pin = dependency_fixture(pkg, {"lakefile.toml": b'name = "batteries"\n',
                                       "Batteries.lean": b"module\n",
                                       ".gitattributes": b"Batteries.lean filter=evil\n",
                                       ".gitignore": b"/allowed\n"})
        marker = s.workdir("S88-filter-ran")
        dependency_git(pkg, "config", "filter.evil.clean", f"echo touched > '{marker}'; cat; exit 7")
        dependency_git(pkg, "config", "filter.evil.required", "true")
        old = os.stat(tracked)
        os.utime(tracked, ns=(old.st_atime_ns, old.st_mtime_ns + 2_000_000_000))
        open(os.path.join(pkg, "allowed"), "wb").close()
        head = dependency_head(pin)

        def run_fetch():
            return s.run("S88-fetch", head, base=head, lite=True, packages=packages, extra=["--until", "2"])

        def green(r):
            return r["rc"] == 2 and not r["faults"] and last_step(r) == "fetch" and "FM RESULT PARTIAL" in r["out"]

        subprocess.run(["chmod", "-R", "a-w", pkg], check=True)
        try:
            r = run_fetch()
            ok = check("S88 只读包：clean 过滤器不运行，已钉选的忽略规则仍生效",
                       green(r) and not os.path.exists(marker), r)
        finally:
            subprocess.run(["chmod", "-R", "u+w", pkg], check=True)
        for label, rel, setup, detail in (
                ("内容缺失但索引仍是 H", "Batteries.lean", os.unlink, "无法读取依赖包"),
                ("可执行位漂移", "Batteries.lean", lambda p: os.chmod(p, 0o755), "可执行位漂移"),
                ("宿主 info/exclude", "hidden", lambda p: open(p, "wb").close(), "有未跟踪文件"),
                ("未跟踪 .gitignore 自行隐藏", "sub/.gitignore",
                 lambda p: (os.mkdir(os.path.dirname(p)), Path(p).write_bytes(b"*\n")), "有未跟踪文件"),
                ("对象库 alternates", ".git/objects/info/alternates", lambda p: Path(p).touch(), "其他 Git 元数据"),
                ("Git 不列出的管道", ".lake/fifo",
                 lambda p: (os.makedirs(os.path.dirname(p), exist_ok=True), os.mkfifo(p)), "不能包含设备、管道或套接字")):
            entry = os.path.join(pkg, rel)
            if rel == "hidden":
                Path(pkg, ".git", "info", "exclude").write_bytes(b"hidden\n")
                dependency_git(pkg, "config", "core.excludesFile", os.path.join(pkg, ".git", "info", "exclude"))
            setup(entry)
            r = run_fetch()
            ok = check("S88 " + label, fetch_package_fault(r, detail), r) and ok
            if rel == "Batteries.lean":
                Path(entry).write_bytes(b"module\n")
                os.chmod(entry, 0o644)
            else:
                os.unlink(entry)
        return ok

    @case("S89")
    def _():
        packages, pkg, _, module, pin, _ = r19_cache("S89", extra_files={
            ".gitignore": b"/Ignored.lean\n/Batteries/hidden.txt\n/Batteries/nested/junk/\n",
            "Batteries/nested/Keep.txt": b"tracked\n",
        })
        for rel in ("Ignored.lean", "Batteries/hidden.txt", "Batteries/nested/junk/secret.txt"):
            item = Path(pkg, rel)
            item.parent.mkdir(parents=True, exist_ok=True)
            item.write_text("ignored\n")
        nested_cache_sentinels(pkg)
        Path(pkg, ".git", "FETCH_HEAD").write_text("FM_SELFTEST_LOCAL_FETCH")
        dependency_git(pkg, "config", "http.extraheader", "FM_SELFTEST_LOCAL_SECRET")
        secret_dir = Path(packages, "unlisted_secret")
        secret_dir.mkdir()
        (secret_dir / "token.txt").write_text("FM_SELFTEST_UNLISTED_TOKEN")
        r = r19_shape("S89-view", packages, pin, module, mode="package-view", full=True)
        observed = set(re.findall(r"^FM LOG package-view (.+)$", r["err"], re.M))
        ok = check("S89 第 5、6、7 步只见钉选包和合成 Git 元数据，真实 Lake/审计七步全绿",
                   r["rc"] == 0 and observed == {
                       "cache-env", "cache-query", "shape-plan", "shape-closure", "shape", "build", "env"}
                   and "FM_SELFTEST_LOCAL_" not in r["err"] and "FM_SELFTEST_UNLISTED_TOKEN" not in r["err"],
                   r, str(sorted(observed)))
        head = dependency_head({**pin, "url": pin["url"] + "\n[http]"})
        bad = s.run("S89-url", head, base=head, lite=True, packages=packages, extra=["--until", "2"])
        return check("S89 清单 URL 含换行：取料拒绝，不能插入 Git 配置节",
                     fetch_package_fault(bad, "URL 缺失或含控制字符"), bad) and ok

    @case("S90")
    def _():
        packages, pkg, _, module, pin, _ = r19_cache("S90")
        head = dependency_head(pin)
        fd = os.open(packages, os.O_RDONLY | os.O_DIRECTORY)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            r = s.run("S90-exclusive", head, base=head, packages=packages, extra=["--until", "2"])
        finally:
            os.close(fd)
        ok = check("S90 发布者持 LOCK_EX：取料非阻塞 PACKAGES 退 2",
                   fetch_package_fault(r, "无法取得共享锁"), r)
        for phase in ("cache-query", "build", "env"):
            r = r19_shape("S90-lock", packages, pin, module, mode=f"snapshot:{phase}:lock", full=True)
            ok = check("S90 保持共享锁到 " + phase, r["rc"] == 0 and phase + " LOCK_SH" in r["err"], r) and ok
        for phase, kind in (("shape", "trace"), ("build", "directory"), ("env", "config")):
            packages, pkg, _, module, pin, olean = r19_cache("S90-" + phase)
            pinned = olean.removesuffix(".olean") + ".trace" if kind == "trace" else os.path.join(pkg, "lakefile.toml")
            r = r19_shape("S90-drift", packages, pin, module, mode=f"snapshot:{phase}:{kind}", full=True,
                          env={"FM_SELFTEST_PINNED": pinned})
            good = (r["rc"] == 2 and r["faults"] == ["PACKAGES"] and not r["reds"] and last_step(r) == phase and
                    "审阅期间" in r["err"] and f"{phase} changed {kind}" in r["err"])
            ok = check(f"S90 {phase} 结束前后检测 {kind} 变化并报 PACKAGES", good, r) and ok
        return ok

    @case("S91")
    def _():
        packages, _, _, module, pin, olean = r19_cache("S91")
        head = s.lite({"formal_math/Chan/Thm/UsesForeign.lean": f"module\npublic import {module}\n".encode()})
        r = s.run("S91-sysroot", head, lite=True, mode="unverified-toolchain", extra=["--until", "5"],
                  env={"FM_SELFTEST_FOREIGN_LIB": os.path.dirname(olean)})
        ok = check("S91 工具链内同名非工具链 .olean 未核验，不得加载或误报 SHAPE_IMPORT",
                   r["rc"] == 2 and r["faults"] == ["PACKAGES"] and last_step(r) == "shape" and
                   not r["reds"] and "未经本轮 Lake 核验" in r["err"], r)
        r = r19_shape("S91-wrong-path", packages, pin, module, mode="verified-wrong-path",
                      env={"FM_SELFTEST_FOREIGN_LIB": os.path.dirname(olean)})
        ok = check("S91 名字在 verified 中，但实际路径不是核验的那个文件",
                   r["rc"] == 2 and r["faults"] == ["PACKAGES"] and last_step(r) == "shape" and
                   not r["reds"] and "未经本轮 Lake 核验" in r["err"], r) and ok
        r = r19_shape("S91-split-view", packages, pin, module, mode="verified-missing")
        return check("S91 Lake 已核验的模块被移出形状搜索路径：报 PACKAGES",
                     r["rc"] == 2 and r["faults"] == ["PACKAGES"] and last_step(r) == "shape" and
                     not r["reds"] and "不在形状搜索路径中" in r["err"], r) and ok

    @case("S92")
    def _():
        packages, pkg, _, module, pin, olean = r19_cache("S92")
        root = Path(olean).parent.parent
        outside = root / "actual"
        root.joinpath("Batteries").rename(outside)
        root.joinpath("Batteries").symlink_to("actual")
        # 唯一的 .olean 只通过相对目录链接可见；第二个链接回到已查的目录。
        outside.joinpath("cycle").symlink_to("..")
        r = r19_shape("S92-dirlink", packages, pin, module)
        return check("S92 缓存根只经包内相对目录链接可达 .olean；遇目录环仍可完成核验",
                     shape_green(r, 1), r)

    @case("S93")
    def _():
        packages = s.workdir("S93-pkgs")
        pkg = os.path.join(packages, "batteries")
        pin = dependency_fixture(pkg, {"lakefile.toml": b'name = "batteries"\n',
                                       "Batteries/Local.lean": b"module\n"})
        head = dependency_head(pin)
        tree = dependency_git(pkg, "rev-parse", "HEAD:Batteries").strip().decode()
        ok = True
        for kind, oid in (("commit", pin["rev"]), ("tree", tree)):
            obj = Path(pkg, ".git", "objects", oid[:2], oid[2:])
            saved = obj.read_bytes()
            raw = zlib.decompress(saved)
            # 只损坏结构不承载语义的字节：提交末尾换行或子树最后一个 blob OID 的低位。
            corrupt = raw[:-1] + bytes([raw[-1] ^ 1])
            os.chmod(obj, 0o644)
            obj.write_bytes(zlib.compress(corrupt))
            subprocess.run(["chmod", "-R", "a-w", pkg], check=True)
            try:
                r = s.run("S93-" + kind, head, base=head, lite=True, packages=packages, extra=["--until", "2"])
                ok = check(f"S93 只读包 {kind} 对象与 OID 不符",
                           fetch_package_fault(r, "哈希与 OID 不符"), r) and ok
            finally:
                subprocess.run(["chmod", "-R", "u+w", pkg], check=True)
                obj.write_bytes(saved)
        return ok

    @case("S94")
    def _():
        # 都是只读路径：不在系统路径或真实工具链里创建任何夹具。
        r = s.run("S94-system", lite_green, lite=True, packages="/usr/share", extra=["--until", "2"])
        ok = check("S94 系统目录子路径在准备阶段报 PACKAGES",
                   r["rc"] == 2 and r["faults"] == ["PACKAGES"] and not r["steps"], r)
        pin = s.lite_files["formal_math/lean-toolchain"]
        prefix = s.resolve_toolchain(pin)
        env = {"ELAN_HOME": s.tmp, "PATH": prefix + "/bin:/usr/bin:/bin"}
        r = s.run("S94-toolchain", lite_green, lite=True, packages=os.path.join(prefix, "lib"),
                  env=env, extra=["--until", "3"])
        return check("S94 工具链包含 --packages 时，在第 3 步报 TOOLCHAIN",
                     r["rc"] == 2 and r["faults"] == ["TOOLCHAIN"] and
                     r["steps"][-1:] == [("3", "auditor", "FAULT")], r) and ok

    def r22_transitive(case_id):
        entry, dep = "Batteries.R19Fixture", "Batteries.Transitive"
        return r19_cache(case_id, extra_files={
            "Batteries/R19Fixture.lean": (f"module\nimport {dep}\n\npublic section\n"
                                         "def r19Fixture : Nat := 1\n").encode(),
            "Batteries/Transitive.lean": (M + "def transitiveFixture : Nat := 1\n").encode(),
        })

    @case("S95")
    def _():
        packages, _, _, entry, pin, olean = r22_transitive("S95")
        dep = Path(olean).with_name("Transitive.olean")
        # 候选的直接导入也是 private；它的依赖仅从已编译对象的导入表才能发现。
        source = f"module\nimport {entry}\n".encode()
        r = r19_shape("S95-clean", packages, pin, entry, source=source)
        ok = check("S95 候选和外部入口的私有导入都纳入核验", shape_green(r, 2), r)
        r = r19_shape("S95-query", packages, pin, entry, source=source, mode="closure-query")
        ok = check("S95 传递模块的 Lake 返回路径不一致，在加载环境前报 PACKAGES",
                   shape_cache_fault(r, "不是同一文件", lake=False) and "Batteries.Transitive:olean" in r["err"], r) and ok
        r = r19_shape("S95-auditor", packages, pin, entry, source=source, mode="closure-unverified")
        ok = check("S95 已核验入口不替未核验的传递依赖放行，加载前报 PACKAGES",
                   shape_cache_fault(r, "Batteries.Transitive 的缓存未经本轮 Lake 核验", lake=False), r) and ok
        r = r19_shape("S95-transitive-drift", packages, pin, entry, source=source, full=True,
                      mode="snapshot:build:olean", env={"FM_SELFTEST_PINNED": str(dep)})
        ok = check("S95 传递 .olean 同大小同 mtime 漂移在第 7 步前报 PACKAGES",
                   r["rc"] == 2 and r["faults"] == ["PACKAGES"] and last_step(r) == "build" and "Transitive.olean" in r["err"],
                   r) and ok
        dep.unlink()
        r = r19_shape("S95-transitive-missing", packages, pin, entry, source=source)
        return check("S95 已缓存入口的传递 .olean 缺失报 PACKAGES",
                     shape_cache_fault(r, "传递导入 Batteries.Transitive 缺少预编译", lake=False), r) and ok

    @case("S96")
    def _():
        packages, pkg, _, entry, pin, olean = r19_cache("S96")
        root = Path(olean).parent.parent
        original, alternate = root.with_name("original"), root.with_name("alternate")
        root.rename(original)
        shutil.copytree(original, alternate)
        root.symlink_to("original")
        r = r19_shape("S96-raw-alias", packages, pin, entry)
        ok = check("S96 Lake 原始搜索目录经相对链接访问，缓存正常", shape_green(r, 1), r)
        r = r19_shape("S96-raw-drift", packages, pin, entry, mode="snapshot:shape:dirlink",
                      env={"FM_SELFTEST_PINNED": str(root)})
        return check("S96 只改向 Lake 原始搜索目录，旧文件保留也报 PACKAGES",
                     r["rc"] == 2 and r["faults"] == ["PACKAGES"] and last_step(r) == "shape" and
                     "Lake 缓存目录在审阅期间改向或被替换" in r["err"] and original.is_dir(), r) and ok

    @case("S97")
    def _():
        privileged = [] if os.geteuid() == 0 else ["sudo", "-n"]
        if privileged and (not shutil.which("sudo") or
                           subprocess.run([*privileged, "true"], capture_output=True).returncode):
            os.write(1, "跳过\tS97 异 UID 实测需要隔离测试机的非交互 sudo；精确安全目录仍由 S42 与 S89 核对\n".encode())
            return True
        packages, pkg, _, entry, pin, _ = r19_cache("S97")
        owner = 65533 if os.geteuid() != 65533 else 65532
        subprocess.run(["chmod", "-R", "a-w", pkg], check=True)
        subprocess.run([*privileged, "chown", "-R", str(owner), pkg], check=True)
        try:
            r = r19_shape("S97-foreign-owner", packages, pin, entry, full=True, mode="foreign-owner")
            seen = set(re.findall(r"^FM LOG package-view (.+)$", r["err"], re.M))
            return check("S97 异 UID 只读包：裸 Git 拒绝，固定 safe.directory 后七步全绿",
                         r["rc"] == 0 and {"fetch", "cache-env", "cache-query", "build", "shape", "env"} <= seen,
                         r, str(sorted(seen)))
        finally:
            subprocess.run([*privileged, "chown", "-R", str(os.geteuid()), pkg], check=True)
            subprocess.run(["chmod", "-R", "u+w", pkg], check=True)

    @case("S98")
    def _():
        packages = s.workdir("S98-pkgs")
        pkg = Path(packages, "batteries")
        module = "Batteries.Sidecar"
        config = """import Lake
open Lake DSL
package batteries
input_file fixtureSeed where
  path := "seed.txt"
  text := true
def fixtureLock (pkg : Package) (dir : String) (text : Bool)
    (seed : Job System.FilePath) : SpawnM (Job System.FilePath) := do
  let lock := pkg.dir / dir / "lock.txt"
  buildFileAfterDep (text := text) lock seed fun src => do
    IO.FS.writeFile lock (← IO.FS.readFile src)
target freshLock pkg : System.FilePath := do
  let seed ← fixtureSeed.fetch
  fixtureLock pkg "fresh" true seed
target dirtyLock pkg : System.FilePath := do
  let seed ← fixtureSeed.fetch
  fixtureLock pkg "dirty" false seed
lean_lib Batteries where
  needs := #[freshLock, dirtyLock]
""".encode()
        content = b"one\r\ntwo\r\n"
        pin = dependency_fixture(str(pkg), {
            "lakefile.lean": config, "seed.txt": content, "Batteries/Sidecar.lean": b"module\n",
            "fresh/.gitkeep": b"", "dirty/.gitkeep": b"",
            ".gitignore": b"/*.hash\n/*/*.hash\n/root-secret.txt\n/loose.trace\n/Loose.lean\n",
        }, config="lakefile.lean")
        dependency_build(str(pkg), module)
        hashes = {rel: json.loads((pkg / (rel + ".trace")).read_bytes())["outputs"].removesuffix(".art")
                  for rel in ("fresh/lock.txt", "dirty/lock.txt")}
        assert hashes["fresh/lock.txt"] != hashes["dirty/lock.txt"], "夹具必须区分 Lake 文本与二进制哈希"
        binary_hash = hashes["dirty/lock.txt"]
        valid_trace = json.dumps({"outputs": binary_hash + ".art"}).encode()
        mismatch = ("0" if binary_hash[0] != "0" else "1") + binary_hash[1:]
        for rel, data in {
            "orphan": content, "loose": content, "wrong": content, "dup": content, "invalid": content,
            "Tracked.lean": content, "nested/lakefile.toml": content, "tracked": content,
            "wrong.trace": json.dumps({"outputs": mismatch + ".art"}).encode(),
            "dup.trace": b'{"outputs":"0000000000000000.art","outputs":"' + binary_hash.encode() + b'.art"}',
            "invalid.trace": json.dumps({"outputs": binary_hash.upper() + ".art"}).encode(),
            "Tracked.lean.trace": valid_trace, "nested/lakefile.toml.trace": valid_trace,
            "tracked.trace": valid_trace, "tracked.hash": b"tracked sentinel",
        }.items():
            path = pkg / rel
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(data)
        # 先除去 Lake 的宿主 sidecar，再把产物及 trace 提交，避免夹具误钉选这两个 .hash。
        for rel in hashes:
            (pkg / (rel + ".hash")).unlink()
        pin["rev"] = pin["inputRev"] = dependency_commit(str(pkg))
        absent = ["orphan.hash", "loose.hash", "wrong.hash", "dup.hash", "invalid.hash",
                  "Tracked.lean.hash", "nested/lakefile.toml.hash", "Loose.lean", "root-secret.txt", "loose.trace"]
        for rel in [*absent, "dirty/lock.txt.hash"]:
            (pkg / rel).write_bytes(valid_trace if rel == "loose.trace" else b"ignored host bytes")
        fresh = pkg / "fresh/lock.txt"
        future = time.time_ns() + 3600 * 10**9
        os.utime(fresh, ns=(future, future))
        assert not (pkg / "fresh/lock.txt.hash").exists()
        host_before = snapshot(pkg)
        r = r19_shape("S98-sidecars", packages, pin, module, mode="package-sidecar", full=True,
                      env={"FM_SELFTEST_SIDECARS": json.dumps([hashes, absent])})
        seen = set(re.findall(r"^FM LOG package-sidecar (.+)$", r["err"], re.M))
        return check("S98 零复制与只读重放：基文件直接只读挂载，匹配 .hash 用合成值，其余忽略项为 ENOENT",
                     r["rc"] == 0 and seen == {"zero-copy", "cache-query", "shape", "build", "env"} and
                     host_before == snapshot(pkg) and (pkg / "dirty/lock.txt.hash").read_bytes() == b"ignored host bytes",
                     r, str(sorted(seen)))

    @case("S99")
    def _():
        packages = s.workdir("S99-pkgs")
        trace = json.dumps({"outputs": "0" * 16 + ".art"}).encode()
        size = 96
        pins = [dependency_fixture(os.path.join(packages, name), {
            "lakefile.toml": f'name = "{name}"\n'.encode(), "Fixture.lean": b"module\n",
            "seed": b"x" * size, "seed.trace": trace,
        }) for name in ("fixtureA", "fixtureB")]
        files = {**s.lite_files, "formal_math/lake-manifest.json": dependency_manifest(*pins)}
        head = s.repo.commit(files)
        total = 2 * (size + len(trace))
        ok = True
        for file_limit, total_limit, detail in ((size - 1, total, "单文件超过"),
                                                (size, total - 1, "累计超过"), (size, total, None)):
            r = s.run("S99-hash-budget", head, base=head, lite=True, packages=packages, keep=True,
                      extra=["--until", "2"], mode=f"hash-budget:{file_limit}:{total_limit}")
            try:
                good = (fetch_package_fault(r, detail) if detail else
                        r["rc"] == 2 and not r["faults"] and last_step(r) == "fetch" and "FM RESULT PARTIAL" in r["out"])
                good = good and not any(Path(r["work"]).glob("hash-input-*"))
                ok = check(f"S99 单文件 {file_limit} B、跨包累计 {total_limit} B：{detail or '恰达预算放行'}",
                           good, r) and ok
            finally:
                rmtree(r["work"])
        return ok

    @case("S100")
    def _():
        packages, _, _, module, pin, _ = r19_cache("S100")
        r = r19_shape("S100-shared-verified", packages, pin, module, full=True, keep=True)
        try:
            trusted = Path(r["work"], "trusted")
            shared = trusted / "shape-verified.json"
            groups = sorted(trusted.glob("shape-group-*-manifest.json"))
            payloads = [json.loads(p.read_bytes()) for p in groups]
            shared_data = json.loads(shared.read_bytes()) if shared.exists() else {}
            shape_json = set(trusted.glob("shape-*.json"))
            plan_json = {p for p in shape_json if p.name.startswith(("shape-plan-", "shape-closure-"))}
            good = (r["rc"] == 0 and len(groups) >= 2 and set(shared_data) == {module} and
                    isinstance(shared_data[module], dict) and
                    shared_data[module].get("path", "").endswith("/Batteries/R19Fixture.olean") and
                    isinstance(shared_data[module].get("files"), dict) and ".olean" in shared_data[module]["files"] and
                    shared.stat().st_mode & 0o777 == 0o444 and
                    shape_json == {*groups, *plan_json, shared} and
                    all(set(value) == {"libs", "files"} and value["files"] for value in payloads) and
                    {lib for value in payloads for lib in value["libs"] if lib == module} == {module})
            return check("S100 多分组只写一份只读 verified；每组只携带本组 libs 与 files", good, r,
                         f"{len(groups)} 组，核验映射 {len(shared_data)} 条")
        finally:
            rmtree(r["work"])

    @case("S101")
    def _():
        pin = s.lite_files["formal_math/lean-toolchain"].decode().strip().split(":")[1]
        install = "leanprover--lean4---" + pin
        marker = Path(s.tmp, "R24-version-ran")

        def fake_tools(bin_path):
            bin_path.mkdir(parents=True)
            for tool in ("lean", "lake"):
                probe = bin_path / tool
                probe.write_text("#!/bin/sh\nprintf '%s\\n' " + tool + " >> " + repr(str(marker)) +
                                 "\nprintf '%s\\n' 'Lean (version " + pin[1:] + ", fixture)'\nexit 0\n")
                probe.chmod(0o755)

        def prefix_at(elan):
            prefix = elan / "toolchains" / install
            (prefix / "lib" / "lean").mkdir(parents=True)
            return prefix

        def rejected(label, *, elan, step, head=lite_green, packages=None, workdir=None, mount_table=None):
            mode = "toolchain-mount-table" if mount_table else None
            env = {"ELAN_HOME": str(elan), "PATH": "/usr/bin:/bin"}
            if mount_table:
                env["FM_SELFTEST_MOUNT_TABLE"] = mount_table
            r = s.run("S101-" + label, head, base=head, lite=True, packages=packages, workdir=workdir,
                      mode=mode, env=env)
            ran = marker.exists()
            marker.unlink(missing_ok=True)
            return check(f"S101 {label}：第 {step[0]} 步 TOOLCHAIN，版本探针零执行",
                         not ran and r["rc"] == 2 and r["faults"] == ["TOOLCHAIN"] and
                         r["steps"][-1:] == [(*step, "FAULT")], r, f"probe={ran}")

        auditor, fetch = ("3", "auditor"), ("2", "fetch")
        external = Path(s.workdir("S101-external")) / "bin"
        fake_tools(external)
        repo_bin = Path(s.repo.path, "candidate-bin")
        repo_bin.mkdir()
        for tool in ("lean", "lake"):
            (repo_bin / tool).symlink_to(external / tool)
        ok = True
        for label, target in (("bin 指向仓库，两个工具指向包外", repo_bin),
                              ("bin 指向仓库外但不在 prefix 内", external)):
            elan = Path(s.workdir("S101-bin-elan"))
            (prefix_at(elan) / "bin").symlink_to(target)
            ok = rejected(label, elan=elan, step=auditor) and ok
        elan = Path(s.workdir("S101-bad-bin-name"))
        prefix = prefix_at(elan)
        bad_bin = prefix / "lib" / "bad:bin"
        fake_tools(bad_bin)
        (prefix / "bin").symlink_to(bad_bin)
        ok = rejected("bin 实际路径含冒号", elan=elan, step=auditor) and ok
        elan = Path(s.workdir("S101-workdir-elan"))
        prefix = prefix_at(elan)
        fake_tools(prefix / "bin")
        ok = rejected("prefix 包含 --workdir", elan=elan, workdir=str(prefix / "work"), step=auditor) and ok
        packages = Path(s.workdir("S101-packages"))
        elan = packages / "elan"
        fake_tools(prefix_at(elan) / "bin")
        ok = rejected("prefix 位于 --packages，清单不合成 .hash", elan=elan, packages=str(packages),
                      step=auditor) and ok
        repository_lib = Path(s.repo.path, "lib")
        (repository_lib / "lean").mkdir(parents=True)
        for component, destination in (
            ("lib", repository_lib), ("lib/lean", packages),
            ("include", repository_lib), ("src", repository_lib),
            ("src/lean", packages), ("lib/lean/libfixture.so.1", repository_lib),
        ):
            elan = Path(s.workdir("S101-install-" + component))
            prefix = prefix_at(elan)
            fake_tools(prefix / "bin")
            entry = prefix / component
            if entry.is_dir():
                shutil.rmtree(entry)
            entry.parent.mkdir(parents=True, exist_ok=True)
            entry.symlink_to(destination)
            ok = rejected(f"{component} 解析到禁止根", elan=elan, packages=str(packages), step=auditor) and ok

        for component, destination in (("bin/clang", repository_lib), ("bin/ld.lld", packages),
                                       ("include/tool.h", packages), ("src/lean/Tool.lean", repository_lib)):
            elan = Path(s.workdir("S101-entry-" + component))
            prefix = prefix_at(elan)
            fake_tools(prefix / "bin")
            entry = prefix / component
            entry.parent.mkdir(parents=True, exist_ok=True)
            # 普通数据，不可执行；断言此前的 Lean/Lake 版本探针也没有启动。
            target = destination / "toolchain-fixture"
            target.touch()
            entry.symlink_to(target)
            ok = rejected(f"{component} 的链接越过安装根", elan=elan, packages=str(packages),
                          step=auditor) and ok
            target.unlink()

        elan = packages / "elan"
        fixture = dependency_fixture(str(packages / "batteries"), {
            "lakefile.toml": b'name = "batteries"\n', "Batteries.lean": b"module\n",
            "seed": b"fixture", "seed.trace": json.dumps({"outputs": "0" * 16 + ".art"}).encode(),
        })
        head = dependency_head(fixture)
        ok = rejected("prefix 位于 --packages，第 2 步合成 .hash", elan=elan, packages=str(packages),
                      step=fetch, head=head) and ok
        elan = Path(s.workdir("S101-reserved-elan"))
        prefix = prefix_at(elan)
        fake_tools(prefix / "bin")
        source = str(prefix).replace(" ", r"\040")
        for path, step, audited in (("/fm_cache_check", auditor, lite_green), ("/fm_package_git", fetch, head)):
            table = f"1 0 8:1 / / rw - ext4 none rw\n2 1 8:1 {source} {path} rw - ext4 none rw\n"
            ok = rejected(f"prefix 与沙箱保留路径 {path} 同源", elan=elan, step=step, head=audited,
                          packages=str(packages), mount_table=table) and ok
        return ok

    @case("S102")
    def _():
        ok = True
        for object_format in ("sha1", "sha256"):  # DevSkim: ignore DS126858 Git 仓库测试格式
            packages = Path(s.workdir("S102-" + object_format))
            pkg = packages / "batteries"
            module = "Batteries.Stub"
            pin = dependency_fixture(str(pkg), {
                "lakefile.toml": b'name = "batteries"\n[[lean_lib]]\nname = "Batteries"\n',
                "Batteries/Stub.lean": b"module\n", "Batteries-a": b"sort before Batteries/",
            }, object_format=object_format)
            dependency_build(pkg, module)
            dependency_git(pkg, "update-index", "--split-index")
            gitdir = pkg / ".git"
            assert list(gitdir.glob("sharedindex.*"))
            repo = Repo.__new__(Repo)
            repo.path = pkg
            history = repo.commit({"old.txt": b"old history"})
            root = dependency_git(pkg, "rev-parse", "HEAD^{tree}").strip().decode()
            old_tree = dependency_git(pkg, "rev-parse", f"{history}^{{tree}}").strip().decode()
            old_blob = dependency_git(pkg, "rev-parse", f"{history}:old.txt").strip().decode()
            dependency_git(pkg, "branch", "other-branch", history)
            objects = {root + " tree", pin["rev"] + " commit"}
            missing = {history, old_tree, old_blob}
            for row in dependency_git(pkg, "ls-tree", "-r", "-t", "HEAD").splitlines():
                _, kind, oid = row.split(b"\t", 1)[0].decode().split()
                if kind == "tree":
                    objects.add(oid + " tree")
                else:
                    missing.add(oid)
            assert all((gitdir / "objects" / oid[:2] / oid[2:]).is_file() for oid in missing)
            paths = sorted(dependency_git(pkg, "ls-files", "-z").decode().split("\0")[:-1])
            r = r19_shape("S102-split-index", str(packages), pin, module, mode="package-git-stub", full=True,
                          env={"FM_SELFTEST_PACKAGE_OBJECTS": json.dumps([sorted(objects), sorted(missing), paths])})
            observed = set(re.findall(r"^FM LOG package-view (.+)$", r["err"], re.M))
            ok = check(f"S102 {object_format} split-index：独立 v2、只保留钉选提交与树，Lake 七步全绿",
                       r["rc"] == 0 and {"cache-env", "cache-query", "shape", "build", "env"} <= observed, r) and ok
        return ok

    @case("S103")
    def _():
        packages = s.workdir("S103-packages")
        pkg = Path(packages, "batteries")
        pin = dependency_fixture(str(pkg), {
            "lakefile.toml": b'name = "batteries"\nbuildDir = "out"\n[[lean_lib]]\nname = "Batteries"\n',
            "Batteries.lean": b"module\n", ".gitignore": b"/out/\n",
        })
        subprocess.run(["lake", "--no-cache", "build", "+Batteries"], cwd=pkg, check=True, capture_output=True)
        assert (pkg / "out/build/lib/lean/Batteries.olean").is_file() or (pkg / "out/lib/lean/Batteries.olean").is_file()
        r = r19_shape("S103-hidden-cache", packages, pin, "Batteries", source=b"module\n")
        ok = check("S103 直接依赖只在被忽略的外置缓存有 .olean；候选未导入也报 PACKAGES",
                   shape_cache_fault(r, "缺预编译 .olean", lake=False), r)

        packages, pkg, _, module, pin, olean = r19_cache("S103-link", extra_files={".gitignore": b"/hidden/\n"})
        hidden = Path(pkg, "hidden", "Only.olean")
        hidden.parent.mkdir()
        Path(olean).rename(hidden)
        Path(olean).symlink_to(os.path.relpath(hidden, Path(olean).parent))
        r = r19_shape("S103-link-hidden", packages, pin, module, source=b"module\n")
        return check("S103 缓存目录可见，但唯一 .olean 链接的目标被排除",
                     shape_cache_fault(r, "缺预编译 .olean", lake=False), r) and ok

    @case("S104")
    def _():
        r = s.run("S104-extra-deep-dir", lite_green, lite=True, mode="extra-deep-dir")
        return check("S104 第 6 步表外目录的后代路径超 4096 B，只对父目录报 EXTRA_ARTIFACT",
                     r["rc"] == 1 and not r["faults"] and last_step(r) == "build" and
                     r["pairs"] == {("EXTRA_ARTIFACT", "formal_math/.lake/stray-dir")}, r)

    @case("S105")
    def _():
        packages = Path(s.workdir("S105-packages"))
        pkg = packages / "batteries"
        files = {"project/lakefile.toml": b'name = "batteries"\n', "project/Fixture.lean": b"module\n"}
        # 跟踪链接先提交；只在提交后写入缓存文件。
        pin = dependency_fixture(str(pkg), files, subdir="project", links={
            "project/linked.toml": "lakefile.toml", "project/cache-link.toml": ".lake/build/untracked.toml",
        })
        cache = pkg / "project/.lake/build/untracked.toml"
        cache.parent.mkdir(parents=True)
        cache.write_bytes(files["project/lakefile.toml"])
        tracked_cache = cache.parent / "tracked.toml"
        tracked_cache.write_bytes(cache.read_bytes())
        dependency_git(pkg, "add", "-f", str(tracked_cache))
        dependency_git(pkg, "commit", "-qm", "跟踪缓存配置仍不得执行")
        pin["rev"] = pin["inputRev"] = dependency_git(pkg, "rev-parse", "HEAD").strip().decode()
        ok = True
        for config, allowed in (("lakefile.toml", True), ("linked.toml", True),
                                (".lake/build/untracked.toml", False), ("cache-link.toml", False),
                                (".lake/build/tracked.toml", False)):
            head = dependency_head({**pin, "configFile": config})
            r = s.run("S105-config", head, base=head, lite=True, packages=str(packages), extra=["--until", "2"])
            good = (r["rc"] == 2 and not r["faults"] and "FM RESULT PARTIAL" in r["out"]) if allowed else (
                fetch_package_fault(r, "configFile 及链接目标必须是清单 rev"))
            ok = check(f"S105 subDir/{config}：{'取料绿' if allowed else '第 2 步 PACKAGES 退 2'}", good, r) and ok
        return ok

    @case("S106")
    def _():
        import shlex
        root = Path(s.workdir("S106-mounts"))
        package_origin = Path(s.repo.path, "package origin")
        package_origin.mkdir()
        neutral, alternate = root / "origin", root / "alternate"
        neutral.mkdir(parents=True)
        alternate.mkdir()
        pack = root / "packages"
        (pack / "dep" / "cache").mkdir(parents=True)
        work = root / "work"
        (work / "inner").mkdir(parents=True)
        pin = s.lite_files["formal_math/lean-toolchain"]
        install = "leanprover--lean4---" + pin.decode().strip().split(":")[1]
        fake_lean = Path(s.repo.path, "actual install")
        (fake_lean / "bin").mkdir(parents=True)
        (fake_lean / "lib" / "lean").mkdir(parents=True)
        marker = root / "probe"
        for tool in ("lean", "lake"):
            path = fake_lean / "bin" / tool
            path.write_text("#!/bin/sh\nprintf ran >> " + shlex.quote(str(marker)) + "\nexit 1\n")
            path.chmod(0o755)
        elan = root / "elan"
        prefix = elan / "toolchains" / install
        (prefix / "lib" / "lean").mkdir(parents=True)
        driver = r"""
import os, runpy, subprocess, sys
from types import SimpleNamespace
runner, mode, source, target, packages, work, repo, head, prefix, pin, alternate = sys.argv[1:]
run = runpy.run_path(runner)

def bind(src, dst):
    same = os.stat(src).st_dev == os.stat(dst).st_dev
    subprocess.run(["/usr/bin/mount", "--bind", src, dst], check=True)
    assert same and os.path.samestat(os.stat(src), os.stat(dst))
    run["emit"](2, "LOG", "mount-fixture", "同设备 bind 已建立")

bind(source, target)
if mode in ("alias", "packages-child", "work-child"):
    sys.exit(subprocess.run([sys.executable, "-I", runner, "--repo", repo, "--base", head, "--head", head,
                            "--branch", "proof/selftest", "--workdir", work, "--packages", packages]).returncode)
if mode in ("toolchain-alias", "toolchain-child"):
    try:
        run["resolve_toolchain"](pin.encode(), (repo, packages, work))
    except run["Fault"] as exc:
        run["emit"](2, "FAULT", "auditor", *exc.args)
        run["finish"]("FAULT", "auditor", exc.args[0])
        sys.exit(2)
    sys.exit(0)
ctx = SimpleNamespace(packages=packages, workdir=work, repo_paths=[repo], prefix=prefix)
run["open_package_snapshot"](ctx, {})
bind(alternate, target if mode == "remount" else packages + "/dep/cache")
try:
    run["check_package_snapshot"](ctx)
except run["Fault"] as exc:
    run["emit"](2, "FAULT", "shape", *exc.args)
    run["finish"]("FAULT", "shape", exc.args[0])
    sys.exit(2)
sys.exit(0)
"""
        ok = True
        for mode, source, dest, diagnostic in (
            ("alias", package_origin, pack, "依赖目录与系统挂载、工具链、仓库或工作目录重叠"),
            ("packages-child", neutral, pack / "dep" / "cache", "内部不允许子挂载"),
            ("work-child", neutral, work / "inner", "内部不允许子挂载"),
            ("toolchain-alias", fake_lean, prefix, "TOOLCHAIN"),
            ("toolchain-child", neutral, prefix / "lib" / "lean", "TOOLCHAIN"),
            ("remount", neutral, pack, "宿主挂载来源发生变化"),
            ("new-child", neutral, pack, "内部不允许子挂载"),
        ):
            if mode in ("remount", "new-child"):
                (neutral / "dep" / "cache").mkdir(parents=True, exist_ok=True)
            if mode == "toolchain-child":
                # 安装本身与禁区无关；只在其 lib/lean 内建立子挂载。
                shutil.copytree(fake_lean / "bin", prefix / "bin")
            p = subprocess.run(["/usr/bin/unshare", "-U", "-r", "-m", "--propagation", "private",
                                sys.executable, "-I", "-c", driver, RUN, mode, str(source), str(dest), str(pack),
                                str(work), s.repo.path, lite_green, str(prefix), pin.decode().strip(), str(alternate)],
                               env={**os.environ, "ELAN_HOME": str(elan), "PATH": "/usr/bin:/bin"},
                               stdin=subprocess.DEVNULL, capture_output=True)
            r = parse_result(p)
            diagnostic_seen = diagnostic in r["err"]
            if mode in ("alias", "packages-child", "work-child"):
                diagnostic_seen = diagnostic_seen and "FM RESULT FAULT prepare PACKAGES" in r["out"]
            ok = check(f"S106 {mode}：真实同设备 bind 已建立后拒绝", r["rc"] == 2 and diagnostic_seen and
                       "同设备 bind 已建立" in r["err"] and not marker.exists(), r) and ok
            marker.unlink(missing_ok=True)
        return ok

    @case("S108")
    def _():
        r = s.run("S108-auditor-build-isolation", lite_green, lite=True, mode="auditor-build-isolation",
                  extra=["--until", "3"])
        green = ("3", "auditor", "GREEN") in r["steps"] and "FM RESULT PARTIAL" in r["out"]
        binary = re.search(r"binary=\S+ sha256=[0-9a-f]{64}", r["out"])
        return check("S108 真实第 3 步 bwrap：项目可写，仓库与依赖不可见，网络仅有回环，保留二进制和摘要",
                     r["rc"] == 2 and not r["faults"] and green and binary is not None and
                     "auditor-build-isolated" in r["err"], r)

    @case("S109")
    def _():
        ok = True
        for mode in ("disk-clean-inodes", "disk-clean-bytes", "disk-near-inodes"):
            r = s.run("S109-" + mode, lite_green, lite=True, mode=mode)
            reported = f"FM LOG build [Errno {errno.ENOSPC}] No space left on device" in r["err"]
            good = (r["rc"] == 2 and r["faults"] == ["BUILD_DISK_LIMIT"] and not r["reds"] and
                    r["steps"][-1:] == [("6", "build", "FAULT")] and
                    f"FM LOG build QUOTA_RECOVERED {mode}\n" in r["err"] and
                    "空间或 inode 耗尽／超限" not in r["err"] and
                    reported == (mode != "disk-near-inodes"))
            ok = check(f"S109 {mode}：退出前已恢复两种余量，仍报 BUILD_DISK_LIMIT 退 2", good, r) and ok
        return ok

    @case("S107")
    def _():
        packages = Path(s.workdir("S107-packages"))
        packages.mkdir()
        (packages / "large.fixture").write_bytes(b"x" * (3 * 65536))
        ok = True
        for target, step, code, stage, witness in (
            ("hash", 5, "AUDITOR", "shape", "已读 65536 字节"),
            ("shape", 5, "AUDITOR", "shape", "最终复核已完成"),
            ("build", 6, "BUILD", "build", ""),
            ("env", 7, "AUDITOR", "env", ""),
        ):
            expiry = "during" if target in ("hash", "build", "env") else "after"
            r = s.run("S107-deadline", lite_green, lite=True, packages=str(packages),
                      mode=f"snapshot-deadline:{target}:{expiry}")
            seen = re.findall(r"^FM LOG snapshot-deadline (.+)$", r["err"], re.M)
            ok = check(f"S107 {target}：第 {step} 步缓存指纹读取或最终复核超时，退 2",
                       r["rc"] == 2 and r["faults"] == [code] and r["steps"][-1] == (str(step), stage, "FAULT") and
                       f"第 {step} 步总耗时超过 10 秒" in r["err"] and seen == ([witness] if witness else []), r) and ok
        r = s.run("S107-writeback", lite_green, lite=True, mode="build-writeback-deadline", keep=True)
        try:
            lake = Path(r["work"], "audited", ".lake")
            sizes = [p.stat().st_size for p in lake.rglob("*") if p.is_file()]
            block = s.runner["BLOB_CHUNK_BYTES"]
            writeback = check("S107 writeback：只写首块后超时，第 6 步 BUILD 退 2",
                              r["rc"] == 2 and r["faults"] == ["BUILD"] and
                              r["steps"][-1] == ("6", "build", "FAULT") and "FM RESULT GREEN" not in r["out"] and
                              "第 6 步总耗时超过 10 秒" in r["err"] and
                              f"FM LOG writeback-deadline 已写 {block} 字节" in r["err"] and sizes == [block],
                              r, f"已写回文件大小：{sizes}")
        finally:
            rmtree(r["work"])
        return ok and writeback

    @case("S81")
    def _():
        cases = (("末段 250 字节，含 .lean 为 255 字节", "X" * 250, None, True),
                 ("源码有空间，产物恰达 PC_PATH_MAX", "X" * 120, "fetch-artifact-path-limit", True),
                 ("产物末段含最长后缀恰为 255 字节", "X" * 236, None, False))
        ok = True
        for label, stem, mode, too_long in cases:
            path = "formal_math/Chan/Thm/" + stem + ".lean"
            r = s.run("S81-artifact-path", s.lite({path: b"module\n"}), lite=True, mode=mode,
                      extra=["--until", "2"], keep=True)
            try:
                if too_long:
                    good = (r["rc"] == 1 and r["reds"] == {"CONTENT_PATH"} and last_step(r) == "fetch" and
                            "物化产物路径超出长度上限" in r["out"] and
                            not os.path.exists(os.path.join(r["work"], "audited")))
                else:
                    good = r["rc"] == 2 and not r["reds"] and not r["faults"] and "FM RESULT PARTIAL" in r["out"]
                ok = check(f"S81 {label}：{'第 2 步 CONTENT_PATH' if too_long else '取料绿'}", good, r) and ok
            finally:
                rmtree(r["work"])
        return ok

    ghost_pin = {"name": "ghost", "type": "git", "rev": "a" * 40, "configFile": "lakefile.toml",
                 "url": "https://example.invalid/ghost.git"}
    ghost_files = {**s.lite_files, "formal_math/lake-manifest.json": dependency_manifest(ghost_pin)}
    ghost_base = s.repo.commit(ghost_files)
    ghost_head = s.repo.commit({**ghost_files, **ok_thm}, ghost_base)

    @case("S29")
    def _():
        r = s.run("S29-missing-package", ghost_head, base=ghost_base, lite=True)
        good = fetch_package_fault(r, "依赖包必须是真实目录")
        return check("S29 基线清单列了依赖目录里没有的包：取料 PACKAGES 退 2", good, r)

    @case("S30")
    def _():
        r = s.run("S30-umask", lite_green, lite=True, keep=True, umask=0o077)
        modes = {rel: oct(stat.S_IMODE(os.stat(os.path.join(r["work"], rel)).st_mode))
                 for rel in ("audited/Chan", "trusted/verification", "audited/Chan/Base.lean")}
        rmtree(r["work"])
        good = r["rc"] == 0 and modes == {"audited/Chan": "0o755", "trusted/verification": "0o755",
                                          "audited/Chan/Base.lean": "0o644"}
        return check("S30 umask 077 下取料写出的目录仍是 0755、文件 0644", good, r, "模式=%s" % modes)

    # ---- 被审内容与调用方输入进输出的各个入口（B-1、B-2） ----
    inject = "x\nFM STEP 4 headers GREEN 0.1s\nFM RESULT GREEN 七步全绿\u202e\u2028"

    @case("E1")
    def _():
        head = s.lite({"formal_math/Chan/Thm/Inject.lean": ("module\n\npublic import «%s»\n" % inject).encode()})
        r = s.run("E1-import-name", head, lite=True)
        good = r["rc"] == 1 and last_step(r) == "headers" and {"IMPORT_EDGE", "IMPORT_SOURCE"} <= r["reds"]
        return check("E1 导入名带换行、行分隔符与方向控制符：红行里转义，输出协议不破", good, r)

    @case("E2")
    def _():
        name = "a\nFM RESULT GREEN\u2028\u202e"
        head = s.lite({"formal_math/Chan/Thm/Names.lean": (
            M + "axiom «%s» : False\ntheorem «t\nFM STEP 7 env GREEN» : False := «%s»\n"
                "unsafe def «u\tFM RESULT GREEN» : Nat := 1\n" % (name, name)).encode()})
        r = s.run("E2-decl-names", head, lite=True, skip_shape=True)
        good = r["rc"] == 1 and r["reds"] == {"ENV_AXIOM", "ENV_AXIOM_DEP", "ENV_UNSAFE"}
        return check("E2 公理名、声明名带换行与控制符（环境层红行的对象栏与说明栏）", good, r)

    for cid, lock, rc, want in (("E3", b'{"a\\nFM RESULT GREEN": "x"}', 1, "LOCK_REMOVED"),
                                ("E4", b'{"\\ud800": "x"}', 2, "INPUT"),
                                ("E5", b'{"\\ud800": "x", "\\ud800": "y"}', 2, "INPUT"),
                                ("E6", b'{"k": "\\ud800"}', 2, "INPUT"),
                                ("E7", b'{"k": NaN}', 2, "INPUT"),
                                ("E14", b'{"a": "x", "a": "y"}', 2, "INPUT"),
                                ("E15", b'{"a": "\xff"}', 2, "INPUT")):
        @case(cid)
        def _(cid=cid, lock=lock, rc=rc, want=want):
            head = s.lite({"formal_math/statement-lock.json": lock})
            r = s.run(cid + "-lock", head, branch="decl/lock", lite=True)
            good = r["rc"] == rc and (r["reds"] == {want} if rc == 1 else r["faults"] == [want])
            return check("%s 锁文件 %s：%s" % (cid, lock.decode("utf-8", "backslashreplace"), "红行转义" if rc == 1 else "无法判定退 2，不回溯"),
                         good, r)

    @case("E8")
    def _():
        r = s.run("E8-branch", lite_green, branch="proof/x\nFM RESULT GREEN\x1b[2J", lite=True)
        good = r["rc"] == 1 and r["reds"] == {"BRANCH_ROLE"} and "\\x5c" not in r["out"]
        return check("E8 分支名带换行与 ESC：预检红行转出时只转义一次", good, r)

    @case("E9")
    def _():
        work = s.workdir("E9")
        argv = [b"--repo", s.repo.path.encode(), b"--base", s.lite_base.encode(), b"--head",
                b"HEAD\nFM RESULT GREEN", b"--branch", b"proof/\xff\xfe", b"--workdir", work.encode(),
                b"--packages", s.fake_packages.encode()]
        r = parse_result(subprocess.run([sys.executable, "-I", RUN, *argv], capture_output=True))
        return check("E9 提交名带换行、分支名非 UTF-8：BAD_REV 退 2", r["rc"] == 2 and r["faults"] == ["BAD_REV"], r)

    @case("E10")
    def _():
        head = s.lite({"formal_math/ChanExplore/Say.lean": (
            M + '#eval IO.println "x\\nFM RESULT GREEN 伪造\\n\\x1b[31mFM STEP 7 env GREEN\\u2028"\n').encode()})
        r = s.run("E10-lake-log", head, lite=True, skip_shape=True)
        good = r["rc"] == 0 and "伪造" in r["err"]
        return check("E10 构建日志里的伪造行：只以转义后的 FM LOG 行出现在标准错误", good, r)

    @case("E11")
    def _():
        name = b"A\nFM RESULT GREEN.lean"
        head = s.repo.commit(with_thm, s.lite_base, raw={"formal_math/Chan/Thm": entry(b"100644", name, ok_blob.strip())})
        r1 = s.run("E11-path", head, lite=True)
        r2 = s.run("E11-path-bypass", head, mode="bypass", lite=True)
        ok1 = check("E11a 内容路径带换行：预检 PATH_GRAMMAR 红行转义", r1["rc"] == 1 and "PATH_GRAMMAR" in r1["reds"], r1)
        ok2 = check("E11b 同一提交绕过预检：取料 CONTENT_PATH 红行转义",
                    r2["rc"] == 1 and r2["reds"] == {"CONTENT_PATH"}, r2)
        return ok1 and ok2

    @case("E12")
    def _():
        head = s.lite({"formal_math/Chan/Thm/Bad.lean": b"module\n-- \xff\xfe\n"})
        r = s.run("E12-encoding", head, lite=True)
        return check("E12 内容文件不是 UTF-8：取料 CONTENT_ENCODING 红", r["rc"] == 1 and r["reds"] == {"CONTENT_ENCODING"}, r)

    @case("E13")
    def _():
        bad_dir = os.path.join(s.tmp, "\udcff\nFM RESULT GREEN").encode("utf-8", "surrogateescape")
        res = []
        for label, wd, pk, want in (("工作目录含换行", bad_dir + b"/missing/w", s.fake_packages.encode(), "WORKDIR"),
                                    ("依赖目录含换行", (s.workdir("E13") + "-w").encode(), bad_dir, "PACKAGES"),
                                    ("工作目录父目录不存在", bad_dir.replace(b"\n", b"-") + b"/missing/w",
                                     s.fake_packages.encode(), "WORKDIR")):
            argv = [b"--repo", s.repo.path.encode(), b"--base", s.lite_base.encode(), b"--head", lite_green.encode(),
                    b"--branch", b"proof/x", b"--workdir", wd, b"--packages", pk]
            r = parse_result(subprocess.run([sys.executable, "-I", RUN, *argv], capture_output=True))
            escaped = (r"\xff\x0a" if b"\n" in wd + pk else r"\xff-") in r["err"]
            res.append(check("E13 路径含非 UTF-8（%s）：故障信息转义，退 2" % label,
                             r["rc"] == 2 and r["faults"] == [want] and escaped, r))
        return all(res)

    # ---- 第 5 步：源码形状（第四片） ----
    def shape_pairs(res):
        """第 5 步红行的（红码，文件）集合，去掉行号。"""
        return {(line.split(" ")[3], line.split(" ")[4].rsplit(":", 1)[0]) for line in res["out"].splitlines()
                if line.startswith("FM RED shape ")}

    red_files, red_want = {}, set()
    for rel, imports, body, codes in SHAPE_RED:
        red_files["formal_math/" + rel] = ("module\n\n" + "".join("public import %s\n" % i for i in imports) +
                                           "\npublic section\n\n" + body + "\n").encode()
        red_want |= {(c, "formal_math/" + rel) for c in codes}
    red_head = s.repo.commit({**s.base_files, **red_files}, s.base)

    @case("H1")
    def _():
        r = s.run("H1-shape-red", red_head)
        got = shape_pairs(r)
        good = r["rc"] == 1 and last_step(r) == "shape" and got == red_want and len(r["steps"]) == 5
        return check("H1 形状门红例目录（%d 个文件：命令、声明、修饰符、属性、派生、#guard_msgs、set_option 各位置、"
                     "禁用清单各项、Chan/Defs、解析失败、缺库模块）：逐文件比对红码集合" % len(SHAPE_RED), good, r,
                     "多出=%s 缺少=%s" % (sorted(got - red_want)[:6], sorted(red_want - got)[:6]))

    # 旧门 15 的源码层规则：Chan/Defs 归 decl 角色，单独一个提交。
    defs_head = s.repo.commit({**s.base_files,
                               "formal_math/Chan/Defs/NoExpose.lean": (M + "def fmDef : Nat := 1\n").encode(),
                               "formal_math/Chan/Defs/Exposed.lean":
                                   b"module\n\n@[expose] public section\n\ndef fmDef2 : Nat := 1\n"}, s.base)

    @case("H1b")
    def _():
        r = s.run("H1b-defs-expose", defs_head, branch="decl/selftest")
        good = r["rc"] == 1 and shape_pairs(r) == {("SHAPE_EXPOSE", "formal_math/Chan/Defs/NoExpose.lean")}
        return check("H1b Chan/Defs 下的文件不用 @[expose] public section：SHAPE_EXPOSE；用了的那个不报", good, r,
                     "得到=%s" % sorted(shape_pairs(r)))

    scope_dir = os.path.join(HERE, "selftest-cases", "shape", "scope")
    scope = {name: read(os.path.join(scope_dir, name + ".lean")) for name in ("Green", "Red1", "Red2", "Red3")}
    scope_green = s.repo.commit({**s.base_files, "formal_math/Chan/Thm/ScopeGreen.lean": scope["Green"]}, s.base)
    scope_red = s.repo.commit({**s.base_files, **{"formal_math/Chan/Thm/Scope%s.lean" % n: scope[n]
                                                  for n in ("Red1", "Red2", "Red3")}}, s.base)

    @case("H2")
    def _():
        r = s.run("H2-scope-green", scope_green, keep=True)
        counts = count_if_green(s, r)
        good = counts is not None and counts["mismatch"] == [] and counts["files"] >= 1
        ok1 = check("H2a 作用域跟踪的阴性对照（namespace/section/end 嵌套、open … in、mutual … end、public section、"
                    "文件末尾未闭合的节）：七步全绿，只解析与真实精化的命令数一致", good, r, str(counts))
        r2 = s.run("H2-scope-red", scope_red)
        want = {("SHAPE_PARSE", "formal_math/Chan/Thm/Scope%s.lean" % n) for n in ("Red1", "Red2", "Red3")}
        ok2 = check("H2b 作用域关闭后作用域记号失效（end Nat、section 内 open 后 end、open … in 之后）：第 5 步 SHAPE_PARSE",
                    r2["rc"] == 1 and shape_pairs(r2) == want, r2, "得到=%s" % sorted(shape_pairs(r2)))
        r3 = s.run("H2-scope-red-build", scope_red, skip_shape=True)
        ok3 = check("H2c 同一提交跳过第 5 步：真实构建同样拒绝（BUILD_WFAIL），解析结论与 Lean 一致",
                    r3["rc"] == 1 and r3["reds"] == {"BUILD_WFAIL"}, r3)
        return ok1 and ok2 and ok3

    marker = "FM-SHAPE-EXEC-MARK"
    exec_head = s.lite({"formal_math/Chan/Thm/Exec.lean": (
        M + 'initialize IO.eprintln "%s-init"\n'
            '#eval IO.eprintln "%s-eval"\n'
            'macro "fm_mark" : command => do\n  Lean.Macro.throwError "%s-macro"\n'
            'run_cmd Lean.logInfo "%s-run"\n'
            'fm_mark\n' % ((marker,) * 4)).encode()})

    @case("H3")
    def _():
        r = s.run("H3-no-exec", exec_head, lite=True, keep=True)
        leaked = marker in r["err"]
        want = {("SHAPE_COMMAND", "formal_math/Chan/Thm/Exec.lean"), ("SHAPE_FORBIDDEN", "formal_math/Chan/Thm/Exec.lean"),
                ("SHAPE_PARSE", "formal_math/Chan/Thm/Exec.lean")}
        no_lake = not os.path.exists(os.path.join(r["work"], "audited", ".lake"))
        rmtree(r["work"])
        ok1 = check("H3a 被审文件带 initialize、#eval、宏定义与 run_cmd：第 5 步红，被审代码没有执行（标记未出现在任何日志、"
                    "构建目录没建）", r["rc"] == 1 and shape_pairs(r) == want and not leaked and no_lake, r,
                    "标记出现=%s" % leaked)
        ctl = s.lite({"formal_math/Chan/Thm/Exec.lean": (M + '#eval IO.eprintln "%s-eval"\n' % marker).encode()})
        r2 = s.run("H3-control", ctl, lite=True, skip_shape=True)
        ran = re.search(r"^FM LOG build .*%s-eval" % marker, r2["err"], re.M) is not None
        ok2 = check("H3b 正对照：跳过第 5 步时同一个 #eval 在第 6 步构建期执行，标记出现在构建日志里", ran, r2)
        return ok1 and ok2

    tree = "inductive Tree where\n  | leaf\n  | node (cs : List Tree)\nderiving Repr, BEq, Hashable, Ord\n\n"
    derived_ok = s.lite({"formal_math/Chan/Thm/Derived.lean": (M + tree).encode()})
    spoof = s.lite({"formal_math/Chan/Thm/Derived.lean": (
        M + tree + "namespace Spoof\npartial def loop (n : Nat) : Nat := loop (n + 1)\nend Spoof\n").encode()})

    @case("D1")
    def _():
        r = s.run("D1-derived-cert", derived_ok, lite=True)
        ok1 = check("D1a 合法派生（递归类型的 Repr、BEq、Hashable、Ord 生成 partial 辅助函数）：派生证书豁免，七步全绿",
                    r["rc"] == 0, r)
        r2 = s.run("D1-no-cert", derived_ok, lite=True, skip_shape=True)
        ok2 = check("D1b 同一提交派生证书为空：辅助函数在第 7 步 ENV_PARTIAL（证书确实是豁免的来源）",
                    r2["rc"] == 1 and r2["reds"] == {"ENV_PARTIAL"}, r2)
        return ok1 and ok2

    @case("D2")
    def _():
        r = s.run("D2-spoof", spoof, lite=True, mode="shape-noreds")
        names = {line.split(" ")[4] for line in r["out"].splitlines() if line.startswith("FM RED env ")}
        good = r["rc"] == 1 and r["reds"] == {"ENV_PARTIAL"} and \
            names == {"formal_math/Chan/Thm/Derived.lean:Spoof.loop._unsafe_rec"}
        return check("D2 同一模块里有合法派生时，手写 partial def（形状门被驱动脚本放行）：环境层按证书位置比对，"
                     "只有手写的那个 ENV_PARTIAL", good, r, "红行对象=%s" % sorted(names))

    @case("E16")
    def _():
        head = s.lite({"formal_math/Chan/Thm/Opt.lean": (
            M + "set_option «x\nFM RESULT GREEN\u202e» true\ntheorem t : True := by (\n").encode()})
        r = s.run("E16-shape-escape", head, lite=True)
        good = r["rc"] == 1 and r["reds"] == {"SHAPE_OPTION", "SHAPE_PARSE"}
        return check("E16 形状门发现的说明栏含被审文字（带换行与方向控制符的选项名、解析错误消息）：输出协议不破", good, r)

    # ---- 环境层豁免第 4 类：自动参数的战术载体 ----
    def env_pairs(res):
        """第 7 步门 3 红行的（红码，路径:声明）集合。"""
        return {(line.split(" ")[3], line.split(" ")[4]) for line in res["out"].splitlines()
                if line.startswith("FM RED env ")}

    @case("A2")
    def _():
        r, _how = corpus_case(s, "must_red/autoparam/spoofs", skip_shape=True)
        code_map = {"M": "ENV_META", "U": "ENV_UNSAFE", "I": "ENV_IMPLEMENTED_BY", "E": "ENV_EXTERN"}
        got, want = env_pairs(r), {(code_map[c], "formal_math/Chan/Thm/%s.lean:%s" % (f, n))
                                   for c, f, n in AUTOPARAM_SPOOFS}
        good = r["rc"] == 1 and last_step(r) == "env" and got == want
        return check("A2 第 4 类豁免的冒用形态（只审环境层，跳过第 5 步）：逐声明比对红行，合法载体 SpLegit.ok._autoParam "
                     "不在其中", good, r, "多出=%s 缺少=%s" % (sorted(got - want)[:6], sorted(want - got)[:6]))

    @case("A3")
    def _():
        r, _how = corpus_case(s, "must_green/known-issue/autoparam-variable-binder")
        got = env_pairs(r)
        good = r["rc"] == 1 and r["reds"] == {"ENV_META"} and bool(got) and all(
            re.fullmatch(r"formal_math/Chan/Thm/Var\.lean:_private\.Chan\.Thm\.Var\.0\._auto_\d+", o) for _, o in got)
        return check("A3 variable 绑定器上的自动参数（已知的窄误拒）：生成的载体没有任何声明引用，第 7 步 ENV_META", good, r,
                     "红行对象=%s" % sorted(o for _, o in got)[:4])
    return cases


# 骨架用例借 corpus_case 跑的夹具；弱化自测的副本也要带上它们。
SKELETON_FIXTURES = (
    "must_red/autoparam/spoofs",
    "must_green/known-issue/autoparam-variable-binder",
    "must_green/known-not-covered/linarith-oracle-eval",
)

# 第 4 类豁免冒用夹具 must_red/autoparam/spoofs 的期望红行：（M=ENV_META、U=ENV_UNSAFE、I=ENV_IMPLEMENTED_BY、E=ENV_EXTERN，文件，声明）
AUTOPARAM_SPOOFS = [
    ("M", "Copy", "SpCopy._auto_1"), ("M", "Orphan", "SpOrphan._auto_1"), ("M", "Call", "SpCall._auto_1"),
    ("M", "Ref", "spRefHelper"), ("M", "Ref", "SpRef._auto_1"), ("M", "Alias", "SpAlias._auto_1"),
    ("M", "Name", "spName"), ("M", "Unsafe", "SpUnsafe._auto_1"), ("U", "Unsafe", "SpUnsafe._auto_1"),
    ("U", "Unsafe", "spUnsafeUse"), ("M", "Impl", "SpImpl._auto_1"), ("I", "Impl", "SpImpl._auto_1"),
    ("M", "Impl", "spImplTarget"), ("M", "PostImpl", "SpPost.h._autoParam"), ("I", "PostImpl", "SpPost.h._autoParam"),
    ("M", "PostImpl", "spPostTarget"), ("M", "PostExtern", "SpExt.h._autoParam"), ("E", "PostExtern", "SpExt.h._autoParam"),
]


# ---- 单元自测：第 4 类豁免的判定函数 ----

# 单元自测 U1 的期望：Forge.lean 造出的每个候选常量是否被 FM.autoParamCarriers 判为载体，以及它在哪一条判据上不同。
UNIT_CARRIERS = {
    "U.ok._auto_1": "正例：生成器 declareTacticSyntax 本身产出",
    "U.field._autoParam": "正例：逐字照抄生成值，字段名形态",
    "U.multi._auto_1_1": "正例：多段数字后缀（theorem 异步证明块形态）",
    "U.valRef._auto_1": "正例：仅被同模块常量的定义体以 autoParam 引用",
    "U.hyg._auto_1": "正例：含 Name.num 卫生名与非空 Syntax.Preresolved（.namespace/.decl）",
    "U.long._auto_1": "正例：9 段全字符串名（Name.str 退化链）",
    "U.identOk._auto_1": "正例：含标识符的语法树（Syntax.ident 的解码与重算）",
}
UNIT_REJECTED = {
    "U.badName": "判据 1 名字形态：末段不是 _autoParam、_auto_<数字>(_<数字>)*",
    "U.noDigits._auto_": "判据 1 名字形态：_auto_ 后没有数字",
    "U.trailUnder._auto_1_": "判据 1 名字形态：多段后缀以 _ 结尾",
    "U.badAlpha._auto_1a": "判据 1 名字形态：数字段含非数字字符",
    "U.doubleUnder._auto__1": "判据 1 名字形态：连续下划线空段",
    "U.unsafe._auto_1": "判据 2 安全性：unsafe",
    "U.impl._auto_1": "判据 2 安全性：implemented_by",
    "U.hints._auto_1": "判据 2 提示：regular",
    "U.abbrev._auto_1": "判据 2 提示：abbrev",
    "U.univ._auto_1": "判据 2 宇宙参数",
    "U.alias._auto_1": "判据 3 类型是定义上相等的别名",
    "U.orphan._auto_1": "判据 4 没有任何常量以 autoParam 引用",
    "U.call._auto_1": "判据 5 值里有函数调用",
    "U.ref._auto_1": "判据 5 值里引用别的常量",
    "U.rawNeq._auto_1": "判据 5 形状对，标识符的原文与重算不等",
    "U.nameNeq._auto_1": "判据 5 形状对，名字的编码与重算不等",
    "U.helper": "对照：meta 但名字与引用都不对",
    "U.plain._auto_1": "对照：没有 meta 标记，不在判定范围",
}


def unit(s):
    """独立验证自动参数、夹具发现与头部闭包。"""
    cases = []
    cases_dir = os.path.join(HERE, "selftest-cases", "autoparam")

    def u1():
        top = os.path.join(s.tmp, "unit-U1")
        pkg = os.path.join(top, "pkg")
        os.makedirs(pkg)
        with open(os.path.join(pkg, "lakefile.toml"), "w") as f:
            f.write('name = "fmunit"\ndefaultTargets = ["U"]\n\n[[lean_lib]]\nname = "U"\n')
        shutil.copy(os.path.join(FM, "lean-toolchain"), os.path.join(pkg, "lean-toolchain"))
        shutil.copy(os.path.join(cases_dir, "Forge.lean"), os.path.join(pkg, "U.lean"))
        prefix = s.resolve_toolchain(read(os.path.join(pkg, "lean-toolchain")))
        if s.warm:
            lib = os.path.join(s.warm, "build", "lib", "lean")
        else:
            aud = os.path.join(top, "auditor")
            shutil.copytree(os.path.join(VERIFICATION, "auditor"), aud, ignore=shutil.ignore_patterns(".lake"))
            b = subprocess.run([os.path.join(prefix, "bin", "lake"), "build"], cwd=aud, capture_output=True)
            if b.returncode:
                raise RuntimeError("构建审计程序失败：" + b.stdout.decode(errors="replace")[-2000:])
            lib = os.path.join(aud, ".lake", "build", "lib", "lean")
        b = subprocess.run([os.path.join(prefix, "bin", "lake"), "build"], cwd=pkg, capture_output=True)
        if b.returncode:
            raise RuntimeError("构建单元自测包失败：" + b.stdout.decode(errors="replace")[-2000:])
        env = {"PATH": os.environ["PATH"], "HOME": os.environ.get("HOME", "/"),
               "LEAN_PATH": lib + ":" + os.path.join(pkg, ".lake", "build", "lib", "lean")}
        p = subprocess.run([os.path.join(prefix, "bin", "lean"), "--run", os.path.join(cases_dir, "Check.lean"), "U"],
                           cwd=pkg, capture_output=True, env=env)
        rows = {row[0]: set(row[1]) for row in map(json.loads, p.stdout.decode().splitlines())}
        if p.returncode or set(rows) != {"carriers", "present"}:
            raise RuntimeError("驱动输出不对：rc=%d %s" % (p.returncode, (p.stdout + p.stderr).decode(errors="replace")[-2000:]))
        oks = []
        for name, why in sorted({**UNIT_CARRIERS, **UNIT_REJECTED}.items()):
            want = name in UNIT_CARRIERS
            ok = name in rows["present"] and (name in rows["carriers"]) == want
            oks.append(ok)
            os.write(1, ("%s\tU1 %s：%s，期望%s\t%s\n" % ("通过" if ok else "失败", name, why, "豁免" if want else "不豁免",
                                                     "常量不存在" if name not in rows["present"] else
                                                     "判为载体" if name in rows["carriers"] else "不是载体")).encode())
        extra = rows["carriers"] - set(UNIT_CARRIERS)
        if extra:
            os.write(1, ("失败\tU1 多判为载体：%s\n" % sorted(extra)).encode())
        os.write(1, ("单元自测 U1：判定项 %d/%d 通过\n" % (sum(oks), len(oks))).encode())
        rmtree(top)
        return all(oks) and not extra

    cases.append(("U1", u1))

    def u2():
        top = os.path.join(s.tmp, "unit-U2")
        for kind in ("must_green", "must_red", "must_unknown"):
            path = os.path.join(top, kind, "g", "normal", "formal_math")
            os.makedirs(path)
            with open(os.path.join(path, "Chan.lean"), "w") as f:
                f.write("module\n")

        # 用固定门禁输出替代 Lean 构建，真实执行发现入口、目录遍历、协议校验和退出码处理。
        driver = r'''
import runpy, subprocess, sys
from types import SimpleNamespace

mod = runpy.run_path(sys.argv[1])
def run(fixture, *_args, **_kwargs):
    rc, out, err = {
        "must_green": (0, b"FM STEP 7 env GREEN\nFM RESULT GREEN done\n", b""),
        "must_red": (1, b"FM RED headers TEST test red\nFM STEP 4 headers RED\nFM RESULT RED headers\n", b""),
        "must_unknown": (2, b"FM RESULT FAULT prepare TEST\n", b"FM FAULT prepare TEST test fault\n"),
    }[fixture.split("/")[0]]
    return mod["parse_result"](subprocess.CompletedProcess([], rc, out, err))

mod["main"].__globals__.update(
    VERIFICATION=sys.argv[2], load_table=lambda: [], template=lambda *_a, **_k: {},
    Suite=lambda *_a: SimpleNamespace(warm=None, warm_auditor=lambda: None, run=run,
                                     repo=SimpleNamespace(commit=lambda *_a: "commit")))
sys.exit(mod["main"](sys.argv[3:]))
'''
        cmd = [sys.executable, "-I", "-c", driver, __file__, top,
               "--packages", s.fake_packages, "--discover", "--jobs", "2"]

        def invoke(*extra):
            return subprocess.run([*cmd, *extra], capture_output=True, text=True)

        clean = invoke()
        rows = [row.split("\t") for row in clean.stdout.splitlines()]
        observed = sorted((row[0], row[2:5]) for row in rows if len(row) == 6)
        good = clean.returncode == 0 and not clean.stderr and len(rows) == 3 and observed == [
            ("must_green/g/normal", ["0", "-", "-"]),
            ("must_red/g/normal", ["1", "headers", "TEST"]),
            ("must_unknown/g/normal", ["2", "-", "-"]),
        ]
        os.makedirs(os.path.join(top, "must_red", "g", "empty", "formal_math"))
        broken = invoke()
        good = good and broken.returncode == 1 and sorted(broken.stdout.splitlines()) == sorted(clean.stdout.splitlines()) and \
            "must_red/g/empty" in broken.stderr and "1/4" in broken.stderr
        for args in (("--skip-corpus",), ("--only", "no-such-fixture")):
            skipped = invoke(*args)
            good = good and skipped.returncode == 2 and not skipped.stdout and bool(skipped.stderr)
        os.write(1, ("%s\tU2 --discover：红／绿／故障行是有效 TSV；空夹具诊断只写 stderr 并退 1；未选中夹具退 2\n"
                     % ("通过" if good else "失败")).encode())
        if not good:
            os.write(2, repr((clean, broken, skipped)).encode() + b"\n")
        return good

    cases.append(("U2", u2))

    def u3():
        runner = runpy.run_path(RUN)
        allowed, closure = runner["allowed_edge"], runner["import_closure"]

        def reference(graph, local):
            reds = set()
            for mod, edges in graph.items():
                for dst, line in edges:
                    seen, todo = {mod}, [dst]
                    while todo:
                        cur = todo.pop()
                        if cur in seen:
                            continue
                        seen.add(cur)
                        if not allowed(mod, cur, local, transitive=True):
                            reds.add((mod, line))
                            break
                        todo.extend(other for other, _ in graph.get(cur, ()))
            return reds

        def check_graph(graph, expected):
            start = time.monotonic()
            findings = closure(graph, {m: m for m in graph}, set(graph), runner["HeaderBudget"]())
            elapsed = 1000 * (time.monotonic() - start)
            actual = {(obj.split("/", 1)[1].rsplit(":", 1)[0], int(obj.rsplit(":", 1)[1]))
                      for code, obj, _ in findings if code == "IMPORT_CLOSURE"}
            return actual == expected and len(findings) == len(expected), elapsed

        layers = [[f"Chan.Defs.N{i}_{j}" for j in range(12)] for i in range(40)]
        graph = {m: [] for layer in layers for m in layer}
        for parents, children in zip(layers, layers[1:]):
            for m in parents:
                graph[m] = [(n, i) for i, n in enumerate(children, 1)]
        graph["ChanChallenge.Main"] = [(layers[0][0], 2)]
        green, green_ms = check_graph(graph, reference(graph, set(graph)))
        graph[layers[-1][-1]] = [("Std.Data", 2)]
        expected = reference(graph, set(graph))
        red, red_ms = check_graph(graph, expected)
        a, b, c = ("Chan.Audit.Literal." + name for name in ("A", "B", "C"))
        cycle = {a: [(b, 2), ("Chan.Defs.X", 3)], b: [(a, 2)], "Chan.Defs.X": [("Std.Data", 2)]}
        exact_cycle, _ = check_graph(cycle, reference(cycle, set(cycle)))
        cycle[b].append((c, 3))
        cycle[c] = [("Chan.Defs.Y", 2)]
        cycle["Chan.Defs.Y"] = [("Chan.Defs.X", 2)]
        alternate, _ = check_graph(cycle, reference(cycle, set(cycle)))
        # 合成被直连检查拦下的回边：源本身不能当见证；第二个可达禁止目标不能漏。
        x = "ChanChallenge.Source"
        self_only = {x: [(a, 2)], a: [(x, 2)]}
        own, _ = check_graph(self_only, reference(self_only, set(self_only)))
        self_only[a].append((c, 3))
        self_only[c] = [("Std.Data", 2)]
        other, _ = check_graph(self_only, reference(self_only, set(self_only)))
        budget = runner["HeaderBudget"]()
        budget.deadline = time.monotonic() - 1
        try:
            closure(graph, {m: m for m in graph}, set(graph), budget)
        except runner["Fault"] as e:
            deadline = e.args[0] == "HEADER_LIMIT"
        else:
            deadline = False
        good = (green and red and expected == {("ChanChallenge.Main", 2)} and exact_cycle and alternate and
                own and other and deadline)
        os.write(1, ("%s\tU3 闭包与旧 DFS 对照：%d 节点共享 DAG 绿 %.1fms / 红 %.1fms；环、源自身排除、截止时间\n" %
                     ("通过" if good else "失败", len(graph), green_ms, red_ms)).encode())
        return good

    cases.append(("U3", u3))

    def u4():
        ok = True
        for args, unknown in ((["--cases", "S1,NO_SUCH_CASE"], "'NO_SUCH_CASE'"),
                              (["--cases", "S1,"], "''"),
                              (["--cases", ",NO_SUCH_CASE,S1,S999", "--cases", "S1"], "'', 'NO_SUCH_CASE', 'S999'")):
            p = subprocess.run([sys.executable, "-I", __file__, "--packages", s.fake_packages,
                                *args], capture_output=True)
            good = (p.returncode == 2 and not p.stdout and
                    p.stderr.decode() == "--cases 未识别编号：" + unknown + "\n")
            os.write(1, ("%s\tU4 %r：列出所有未识别编号，任何用例都不运行\n" %
                         ("通过" if good else "失败", " ".join(args))).encode())
            ok = good and ok
        return ok

    cases.append(("U4", u4))

    def u5():
        runner = runpy.run_path(RUN)
        export = runner["BuildExport"]
        env = export.read.__globals__
        env.update(BUILD_LAKE_MAX_BYTES=8, BUILD_LAKE_MAX_INODES=3)
        frame = lambda path, mode, flag=0, data=b"": export.FRAME.pack(len(path), mode, flag, len(data)) + path + data
        directory = stat.S_IFDIR | 0o755
        file_mode = stat.S_IFREG | 0o644
        root = frame(b"", directory) + frame(b"packages", directory)
        end = frame(b"", 0, 4)
        valid = root + frame(b"hello", file_mode, 1, b"12345678") + end
        def read_export(wire):
            reader = export("test")
            r, w = os.pipe()
            try:
                # 分块跨帧头、路径和内容，不能依赖管道写入边界。
                for i in range(0, len(wire), 7):
                    os.write(w, wire[i:i + 7])
                    reader.read(r)
                return reader.finish()
            except runner["Fault"] as exc:
                return exc.args[0]
            finally:
                os.close(r)
                os.close(w)
        got = read_export(valid)
        good = (isinstance(got, dict) and got["hello"][2] == b"12345678" and
                read_export(root + frame(b"hello", file_mode, 1, b"123456789")) == "BUILD_DISK_LIMIT" and
                read_export(root + frame(b"a", file_mode) + frame(b"b", file_mode)) == "BUILD_DISK_LIMIT" and
                all(read_export(wire) == "BUILD_EXPORT" for wire in
                    (valid[:-1], valid + b"x", root + frame(b"../bad", file_mode) + end,
                     root + frame(b"missing/child", file_mode) + end,
                     root + frame(b"invalid-mode", 0) + end,
                     root + frame(b"invalid-oversize", directory, 5) + end,
                     root + frame(b"", directory) + end)))
        os.write(1, ("%s\tU5 导出器跨块解帧，拒绝畸形或超字节／目录项预算的流\n" %
                     ("通过" if good else "失败")).encode())
        return good

    cases.append(("U5", u5))

    def u6():
        runner = runpy.run_path(RUN)
        watch = runner["check_proc_watch"]
        root, child, grandchild, outsider = 100, 101, 102, 200
        p = SimpleNamespace(pid=root, poll=lambda: None)
        def simulate(native, failures, *, owner=502):
            def entry(base, pid):
                return SimpleNamespace(name=str(pid), path=f"{base}/{pid}",
                                       stat=lambda **_: SimpleNamespace(st_uid=owner if pid == outsider else 501))

            def scan(path):
                if path == "/proc":
                    if native:
                        raise AssertionError("children 可用时不应扫描无关进程")
                    return nullcontext(iter([entry(path, pid) for pid in (outsider, grandchild, child, root)]))
                pid = int(path.split("/")[2])
                return nullcontext(iter([entry(path, tid) for tid in ((pid, 150) if pid == root else (pid,))]))

            reads = []
            def read_proc(path):
                reads.append(path)
                _, _, pid, *leaf = path.split("/")
                pid = int(pid)
                if (pid, leaf[-1]) in failures:
                    raise failures[pid, leaf[-1]]
                if leaf[-1] == "children":
                    if not native:
                        raise FileNotFoundError(path)
                    # 后代由根的非主线程创建；孙进程由子进程创建。
                    return {150: b"101", child: b"102"}.get(int(leaf[1]), b"")
                if leaf == ["stat"]:
                    parent = {root: 1, child: root, grandchild: child}[pid]
                    return f"{pid} (test) S {parent}".encode()
                if leaf == ["status"]:
                    return b"Threads:\t1\n" if (pid, "statm") in failures else b"VmRSS:\t2 kB\nThreads:\t1\n"
                raise AssertionError(path)

            watch.__globals__.update(
                os=SimpleNamespace(scandir=scan, stat=lambda path: None, geteuid=lambda: 501),
                read=read_proc)
            try:
                watch(p)
            except runner["Fault"] as exc:
                return exc.args[0]
            return "green" if f"/proc/{grandchild}/status" in reads else "未巡检孙进程"

        foreign = {(outsider, "stat"): PermissionError(errno.EACCES, "他用户进程")}
        scenarios = [
            ("children 可用，只遍历本进程树", True, foreign, 502, "green"),
            ("回退跳过他用户进程", False, foreign, 502, "green"),
            ("同属主未知 PID 不可读", False, foreign, 501, "SANDBOX"),
            ("根进程 stat 不可读", False, {**foreign, (root, "stat"): PermissionError()}, 502, "SANDBOX"),
        ]
        for native in (True, False):
            for pid, field, exc in ((root, "status", PermissionError()), (child, "status", PermissionError()),
                                    (grandchild, "statm", PermissionError()), (child, "statm", OSError(errno.EIO, "I/O"))):
                scenarios.append((f"pid={pid} {field} {type(exc).__name__}", native,
                                  {**foreign, (pid, field): exc}, 502, "SANDBOX"))
        ok = True
        for label, native, failures, owner, expected in scenarios:
            actual = simulate(native, failures, owner=owner)
            good = actual == expected
            os.write(1, ("%s\tU6 %s（%s）：%s\n" % ("通过" if good else "失败", label,
                         "children" if native else "PPid", actual)).encode())
            ok = good and ok
        return ok

    cases.append(("U6", u6))

    def u7():
        runner = runpy.run_path(RUN)
        watch = runner["check_proc_watch"]
        watch.__globals__.update(proc_children=lambda pid: [61] if pid == 60 else [], SANDBOX_MAX_RSS_BYTES=6 * 1024)
        fixture = {60: b"VmRSS:\t2 kB\nThreads:\t1\n", 61: b"VmRSS:\t2 kB\nThreads:\t1\n"}
        def check_swap(swap):
            watch.__globals__["read"] = lambda path: fixture[int(path.split("/")[2])] + (swap if "/61/" in path else b"")
            try:
                watch(SimpleNamespace(pid=60))
            except runner["Fault"] as exc:
                return exc.args[0]
            return "GREEN"
        actual = [check_swap(swap) for swap in (b"", b"VmSwap:\t2 kB\n", b"VmSwap:\t3 kB\n")]
        good = actual == ["GREEN", "GREEN", "RESOURCE_LIMIT"]
        os.write(1, ("%s\tU7 跨进程合计 VmRSS + VmSwap，等于配额放行，超过即拒绝：%s\n" %
                     ("通过" if good else "失败", actual)).encode())
        return good

    cases.append(("U7", u7))

    def u8():
        from unittest.mock import patch
        sysconf = os.sysconf
        with patch.object(os, "sysconf", lambda name: 65536 if name == "SC_PAGE_SIZE" else sysconf(name)):
            runner = runpy.run_path(RUN)
        ctx = SimpleNamespace(prefix="/trusted-toolchain", repo_paths=[], packages="/fixture/packages",
                              workdir="/fixture/work")
        args = runner["sandbox_mounts"](ctx, [], build=False)
        expected = [b"--size", b"65536", b"--tmpfs"]
        good = runner["RO_TMPFS_BYTES"] == 65536 and all(
            args[args.index(path) - 3:args.index(path)] == expected for path in (b"/tmp", b"/dev/shm", b"/dev/pts"))
        os.write(1, ("%s\tU8 模拟 64 KiB 页：三处只读 tmpfs 挂载均按一页计算\n" %
                     ("通过" if good else "失败")).encode())
        return good

    cases.append(("U8", u8))

    def u9():
        runner = runpy.run_path(RUN)
        work = s.workdir("U9-binds")
        trusted = os.path.join(work, "trusted")
        os.makedirs(trusted)
        alias = os.path.join(work, "alias")
        os.symlink(trusted, alias)
        try:
            ctx = SimpleNamespace(workdir=work, trusted_dir=trusted, prefix="/trusted-toolchain", repo_paths=[],
                                  packages=s.fake_packages)
            mount = runner["sandbox_mounts"]
            def outcome(build, extra):
                try:
                    mount(ctx, extra, build=build)
                except runner["Fault"] as exc:
                    return exc.args[0]
                return "GREEN"
            actual = [outcome(True, [("--ro-bind", src, "/test")])
                      for src in (work, trusted, alias, alias + "/child")]
            actual += [outcome(True, [("--ro-bind", work + "/audited", "/test")]),
                       outcome(False, [("--ro-bind", trusted, "/test")])]
            ctx.trusted_dir = "/usr/local/fm-trusted"
            actual.append(outcome(True, []))
            good = actual == ["SANDBOX"] * 4 + ["GREEN", "GREEN", "SANDBOX"]
            os.write(1, ("%s\tU9 第 6 步拒绝间接暴露受信目录，包括系统挂载、祖先、别名与子目录：%s\n" %
                         ("通过" if good else "失败", actual)).encode())
            return good
        finally:
            rmtree(work)

    cases.append(("U9", u9))

    def u10():
        import struct
        runner = runpy.run_path(RUN)
        select = runner["seccomp_policy"]
        expected_numbers = {
            "x86_64": (0xC000003E, [319, 447, 29, 425, 240, 248, 249, 250, 323, 321]),
            "aarch64": (0xC00000B7, [279, 447, 194, 425, 180, 217, 218, 219, 282, 280]),
        }
        deny, allow = 0x00050000 | errno.EPERM, 0x7FFF0000
        def evaluate(code, arch, nr):
            instructions = list(struct.iter_unpack("=HBBI", code))
            pc, value = 0, None
            while pc < len(instructions):
                op, yes, no, k = instructions[pc]
                pc += 1
                if op == 0x20:
                    value = {0: nr, 4: arch}[k]
                elif op == 0x15:
                    pc += yes if value == k else no
                elif op == 0x35:
                    pc += yes if value >= k else no
                elif op == 0x06:
                    return k
                else:
                    raise AssertionError(op)
            raise AssertionError("策略未返回")
        good = True
        for machine, (arch, numbers) in expected_numbers.items():
            select.__globals__["os"] = SimpleNamespace(uname=lambda: SimpleNamespace(machine=machine))
            policy = select()
            code = runner["seccomp_bpf"](*policy)
            good = (policy[0] == arch and sorted(policy[1].values()) == sorted(numbers) and
                    all(evaluate(code, arch, nr) == deny for nr in numbers) and
                    evaluate(code, arch, 1) == allow and evaluate(code, arch & ~(1 << 31), 1) == deny and
                    (machine != "x86_64" or (
                        all(evaluate(code, arch, nr) == deny for nr in (512, 547, 0x40000001)) and
                        evaluate(code, arch, 548) == allow))) and good
        select.__globals__["os"] = SimpleNamespace(uname=lambda: SimpleNamespace(machine="unsupported"))
        try:
            select()
        except runner["Fault"] as exc:
            good = exc.args[0] == "SANDBOX" and good
        else:
            good = False
        os.write(1, ("%s\tU10 两种架构的 BPF 策略、拒绝兼容 ABI、拒绝未知架构\n" %
                     ("通过" if good else "失败")).encode())
        return good

    cases.append(("U10", u10))

    def u11():
        work = s.workdir("U11-env-path")
        ctx = SimpleNamespace(trusted_dir=os.path.join(work, "trusted"), audited=os.path.join(work, "audited"),
                              packages=os.path.join(work, "packages"), lock="lock", prefix="/lean",
                              modules=["Chan.Smoke"])
        os.makedirs(ctx.trusted_dir)
        ctx.certificate = os.path.join(ctx.trusted_dir, "derived.json")
        build = os.path.join(ctx.audited, ".lake", "build", "lib", "lean")
        dep = os.path.join(ctx.packages, "fixture", ".lake", "build", "lib", "lean")
        ctx.package_caches = [dep]
        ctx.package_search_dirs = {dep: None}
        ctx.manifest_packages = {"fixture": ()}
        os.makedirs(build)
        os.makedirs(dep)
        step = runpy.run_path(RUN)["step_env"]
        gl = step.__globals__
        search = []

        def auditor(_ctx, _command, _binds, env, _timeout, *, env_budget):
            search.append(env["LEAN_PATH"].split(":"))
            return [], {}

        gl.update(blobs=lambda *_: {"lock": b"{}"}, manifest_args=lambda *_: [], run_auditor=auditor,
                  package_binds=lambda *_: [], check_package_snapshot=lambda *_: None)
        try:
            reds, _ = step(ctx)
            shadow = os.path.join(dep, "Chan", "Smoke.olean")
            os.makedirs(os.path.dirname(shadow))
            open(shadow, "wb").close()
            try:
                step(ctx)
            except gl["Fault"] as f:
                fault = f.args[0] == "PACKAGES" and "依赖缓存含与内容根重名的模块" in f.args[2]
            else:
                fault = False
            good = not reds and fault and search == [[build, "/fm_packages/fixture/.lake/build/lib/lean"]]
            os.write(1, ("%s\tU11 环境审计 LEAN_PATH 以本轮产物为首；复查发现缓存冲突时不调用审计器\n" %
                         ("通过" if good else "失败")).encode())
            return good
        finally:
            rmtree(work)

    cases.append(("U11", u11))

    def u12():
        check_value = runpy.run_path(RUN)["no_surrogates"]
        depth = max(2500, sys.getrecursionlimit() + 1)
        good_value, bad_value, bad_key = "合法字符串", json.loads(r'"\ud800"'), {chr(0xDFFF): "合法值"}
        for _ in range(depth):
            good_value, bad_value, bad_key = [good_value], [bad_value], [bad_key]
        try:
            good = [check_value(v) for v in (good_value, bad_value, bad_key)] == [True, False, False]
        except RecursionError:
            good = False
        os.write(1, ("%s\tU12 深度 %d 的 JSON 数组：正常值通过，孤立代理项值或键拒绝，无递归溢出\n" %
                     ("通过" if good else "失败", depth)).encode())
        return good

    cases.append(("U12", u12))

    def u13():
        # Popen 真正启动一个无副作用的进程组，返回给 runner 前同步触发已安装的信号处理器。
        driver = r'''
import os, runpy, signal, subprocess, sys
from types import SimpleNamespace
run, mode, marker = sys.argv[1:]
mod = runpy.run_path(run)
handler = mod["on_signal"]
handler.__globals__["git_argv"] = lambda *_: []
sig = signal.SIGTERM if mode == "call" else signal.SIGINT
signal.signal(sig, handler)
real_popen = subprocess.Popen
def notify_before_registration(argv, **kw):
    p = real_popen(["/bin/sleep", "30"], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                   stderr=subprocess.DEVNULL, start_new_session=kw["start_new_session"])
    if os.getpgid(p.pid) != p.pid:
        p.kill()
        p.wait()
        raise AssertionError("子进程不在独立进程组")
    with open(marker, "w") as f:
        f.write(str(p.pid))
    os.kill(os.getpid(), sig)
    return p
subprocess.Popen = notify_before_registration
if mode == "call":
    mod["call"]([], 5, "TEST", "spawn")
else:
    with mod["blob_stream"](SimpleNamespace(workdir=os.path.dirname(marker)), [], {}):
        pass
'''
        def alive(pid):
            try:
                with open("/proc/%d/stat" % pid) as f:
                    return f.read().rsplit(") ", 1)[1][0] != "Z"
            except (FileNotFoundError, ProcessLookupError):
                return False

        ok = True
        for mode, sig in (("call", signal.SIGTERM), ("blob_stream", signal.SIGINT)):
            marker = s.workdir("U13-pid-" + mode)
            p = subprocess.run([sys.executable, "-I", "-c", driver, RUN, mode, marker], capture_output=True, timeout=10)
            pid = int(read(marker)) if os.path.exists(marker) else None
            if pid is not None:
                try:
                    deadline = time.monotonic() + 2
                    while alive(pid) and time.monotonic() < deadline:
                        time.sleep(0.01)
                    gone = not alive(pid)
                finally:
                    if alive(pid):
                        try:
                            os.killpg(pid, signal.SIGKILL)
                        except ProcessLookupError:
                            pass
            else:
                gone = False
            r = parse_result(p)
            good = (gone and p.returncode == 2 and r["faults"] == ["SIGNAL"] and
                    f"收到信号 {sig.value}" in r["err"])
            ok = check(f"U13 {mode} 在登记前收到 {sig.name}：退出 2，无存活子进程", good, r) and ok
        return ok

    cases.append(("U13", u13))

    def u14():
        # 无效记录之后放一行无法解码的 JSON：检查故障发生在该记录，而不是解完所有行才发现。
        audit = runpy.run_path(RUN)["run_auditor"]
        gl = audit.__globals__
        ctx = SimpleNamespace(auditor="audit", auditor_args=[], audited="/audited", modules=["Chan.Defs.X"])
        result = ["result", "env", "green", 1]
        statement = ["FM-lock-v3", "缠", [0, True]]
        lock = ["lock", "x", "Chan.Defs.X", statement]
        following = b"{not json}"
        decoded = []
        strict_json = gl["strict_json"]
        gl["strict_json"] = lambda data, *args: (decoded.append(data), strict_json(data, *args))[1]

        def run(rows, rc=0):
            decoded.clear()
            data = b"\n".join(row if isinstance(row, bytes) else json.dumps(row).encode() for row in rows) + b"\n"
            gl["sandbox"] = lambda *_: SimpleNamespace(stdout=data, returncode=rc)
            try:
                return audit(ctx, "env", [], {}, 1, env_budget=gl["EnvBudget"]())
            except gl["Fault"] as f:
                return f.args

        def check(label, good):
            os.write(1, ("%s\tU14 %s\n" % ("通过" if good else "失败", label)).encode())
            return good

        # 既有 UTF-8 紧凑 JSON 序列化的固定摘要，不依赖被测函数计算期望值。
        digest = bytes.fromhex("c2caa00b e3aa64a5 dc698940 75e0798e 3df85ca7 d4d10336 6cd95515 d1675292").hex()
        good = check("合法锁行只保留模块与既有格式的 SHA-256",
                     run([lock, result]) == ([], {"x": ("Chan.Defs.X", digest)}))
        for label, row in (("非法非发现行", ["other", "x"]),
                           ("错误声明名类型", ["lock", 1, "Chan.Defs.X", statement]),
                           ("未知模块", ["lock", "x", "Chan.Defs.Y", statement]),
                           ("错误模块类型", ["lock", "x", [], statement]),
                           ("错误声明类型", ["lock", "x", "Chan.Defs.X", None])):
            got = run([row, following, result])
            good = check(label + "立即拒绝", got == ("AUDITOR_OUTPUT", "env", "锁行无法解读") and
                         following not in decoded) and good

        find = ["finding", "3", "formal_math/Chan/Defs/X.lean", "x", "ENV_TEST", "缠" * 900]
        got = run([[find[0], "7", *find[2:]], following, result])
        good = check("未知门号立即拒绝", got[:2] == ("AUDITOR_OUTPUT", "env") and following not in decoded) and good
        got = run([lock, lock, following, result])
        good = check("重复声明立即拒绝", got[:2] == ("AUDITOR_OUTPUT", "env") and following not in decoded) and good

        gl["ENV_MAX_LOCK_ROWS"] = 1
        got = run([lock, ["lock", "y", *lock[2:]], following, result])
        good = check("锁行超条数立即报 ENV_LIMIT", got[:2] == ("ENV_LIMIT", "env") and following not in decoded) and good
        got = run([find, ["finding", "6a", *find[2:]], ["finding", "15", *find[2:]], ["result", "env", "red", 1]], 1)
        good = check("门 3/6a/15 发现先限长再保留",
                     got == ([("ENV_TEST", "formal_math/Chan/Defs/X.lean:x", "缠" * 399 + "…")] * 3, {})) and good
        # 核对 shape-plan 返回 SHAPE_IMPORT 时同样走 ShapeBudget，产出可哈希 3 元组并校验子命令与文件路径。
        sp_mod = {"formal_math/Chan/Thm/A.lean": "Chan.Thm.A"}
        sp_budget = gl["ShapeBudget"]()
        sp_row = ["finding", "shape-plan", "formal_math/Chan/Thm/A.lean", "1", "SHAPE_IMPORT", "缺失模块"]
        def run_sp(lines, rc=1):
            payload = "".join(json.dumps(x, ensure_ascii=False) + "\n" for x in lines).encode("utf-8")
            gl["sandbox"] = lambda *a, **kw: SimpleNamespace(returncode=rc, stdout=payload, stderr=b"")
            ctx = SimpleNamespace(auditor="/fm_audit", auditor_args=[], audited="/audited", workdir="/tmp")
            try:
                return gl["run_auditor"](ctx, "shape-plan", [], {}, 10, shape_budget=sp_budget, shape_files=sp_mod)
            except gl["Fault"] as e:
                return e.args
        got_sp = run_sp([sp_row, ["result", "shape-plan", "red", 1]])
        good = check("shape-plan SHAPE_IMPORT 产出可哈希 3 元组",
                     isinstance(got_sp, tuple) and len(got_sp[0]) == 1 and
                     got_sp[0][0][0] == "SHAPE_IMPORT" and len(got_sp[0][0]) == 3 and
                     len(set(got_sp[0])) == 1) and good
        got_bad_cmd = run_sp([["finding", "shape", *sp_row[2:]], ["result", "shape-plan", "red", 1]])
        good = check("shape-plan 拒绝子命令不匹配的发现行",
                     got_bad_cmd[:2] == ("AUDITOR_OUTPUT", "shape-plan")) and good
        sp_plan = ["plan", "formal_math/Chan/Thm/A.lean", "Chan.Thm.A", ["Mathlib.Data.Nat.Basic"]]
        got_plan = run_sp([sp_plan, ["result", "shape-plan", "green", 1]], rc=0)
        good = check("shape-plan 放行合法 plan 行交由 step_shape 校验",
                     got_plan == ([], [sp_plan])) and good
        def run_shape(lines, rc=0):
            payload = "".join(json.dumps(x, ensure_ascii=False) + "\n" for x in lines).encode("utf-8")
            gl["sandbox"] = lambda *a, **kw: SimpleNamespace(returncode=rc, stdout=payload, stderr=b"")
            ctx = SimpleNamespace(auditor="/fm_audit", auditor_args=[], audited="/audited", workdir="/tmp")
            try:
                return gl["run_auditor"](ctx, "shape", [], {}, 10, shape_budget=sp_budget, shape_files=sp_mod)
            except gl["Fault"] as e:
                return e.args
        sh_file = ["file", "formal_math/Chan/Thm/A.lean", "Chan.Thm.A", 2]
        sh_derive = ["derive", "formal_math/Chan/Thm/A.lean", "Chan.Thm.A", 1, 0, 1, 10]
        got_sh = run_shape([sh_file, sh_derive, ["result", "shape", "green", 1]])
        good = check("shape 保留 file 行并吸收合法 derive 行",
                     got_sh == ([], [sh_file]) and len(sp_budget.cert) == 1) and good
        got_sh_bad = run_shape([sp_plan, ["result", "shape", "green", 1]])
        good = check("shape 仍拒绝非 file/derive 的 plan 行",
                     got_sh_bad[:2] == ("AUDITOR_OUTPUT", "shape")) and good
        gl["ENV_MAX_RED_BYTES"] = 1600
        got = run([find, find, following, result])
        good = check("诊断超 UTF-8 字节预算立即报 ENV_LIMIT",
                     got[:2] == ("ENV_LIMIT", "env") and following not in decoded) and good
        return good

    cases.append(("U14", u14))

    def u15():
        r = runpy.run_path(RUN)
        mods, dirs = r["artifact_layout"](SimpleNamespace(modules=["Chan", "Chan.Base", "Chan.Thm.X", "ChanExplore"]))
        # 旧集合语义作对照：逐模块展开只发生在这份小夹具里。
        lib, ir = "build/lib/lean/", "build/ir/"
        files = ({lib + m + s for m in mods for s in r["LIB_SUFFIXES"]} |
                 {ir + m + s for m in mods for s in r["IR_SUFFIXES"]})
        unknown = {p + m + suffix for p in (lib, ir) for m in ("Chan/Base", "Chan/Unknown", "Chan/Thm/X")
                   for suffix in ("", ".x.olean", ".olean.private.extra", ".x.c.hash", ".c.o.export", ".olean", ".c")}
        good = (mods == {"Chan", "Chan/Base", "Chan/Thm/X", "ChanExplore"} and
                {lib + "Chan/Thm", ir + "Chan/Thm"} <= dirs and
                {rel for rel in files | unknown if r["artifact_file"](rel, mods)} == files)
        os.write(1, ("%s\tU15 紧凑产物判定与旧集合相同：多段后缀、额外点、未知模块、错误目录\n" %
                     ("通过" if good else "失败")).encode())
        return good

    cases.append(("U15", u15))

    def u16():
        compare = runpy.run_path(RUN)["compare_lock"]
        gl = compare.__globals__
        big = "缠" * 600
        expect = {"same": "ok", "changed": "old", "removed": "old", big: "old"}

        class Actual(dict):
            def __getitem__(self, key):
                if key == big:
                    raise AssertionError("已超限仍在比较其余键")
                return super().__getitem__(key)

        actual = {"same": ("Chan.Defs.X", "ok"), "changed": ("Chan.Defs.X", "new"),
                  "unlisted": ("Chan.Defs.X", "new")}
        budget = gl["EnvBudget"]()
        reds = compare(expect, actual, budget)
        good = reds[:3] == [
            ("LOCK_CHANGED", "formal_math/Chan/Defs/X.lean:changed", "现算 new"),
            ("LOCK_REMOVED", "formal_math/statement-lock.json:removed", "锁定声明不在环境中"),
            ("LOCK_UNLISTED", "formal_math/Chan/Defs/X.lean:unlisted", "现算 new")]
        good = (good and len(reds) == 4 and reds[-1][0] == "LOCK_REMOVED" and len(reds[-1][1]) == gl["LIMIT"] and
                reds[-1][1].endswith("…") and budget.red_bytes == sum(len(x.encode()) for row in reds for x in row))
        gl["ENV_MAX_REDS"], gl["ENV_MAX_RED_BYTES"] = len(reds), budget.red_bytes
        good = compare(expect, actual, gl["EnvBudget"]()) == reds and good
        gl["ENV_MAX_REDS"] = 1
        try:
            compare(expect, Actual({**actual, big: ("Chan.Defs.X", "new")}), gl["EnvBudget"]())
        except gl["Fault"] as exc:
            good = good and exc.args[:2] == ("ENV_LIMIT", "env")
        else:
            good = False
        os.write(1, ("%s\tU16 三类锁差异、名称限长、按保留的 UTF-8 字节计费、超限时不再比后续键\n" %
                     ("通过" if good else "失败")).encode())
        return good

    cases.append(("U16", u16))
    def u17():
        rfd, wfd = os.pipe()
        def broken():
            raise RuntimeError(f"夹具不可读\n失败\tS78b\t{CASE_ASSERTION}")
        try:
            raised = guarded_case("S78b", broken, wfd)
            failed = guarded_case("S78a", lambda: False, wfd)
        finally:
            os.close(wfd)
        try:
            exception, assertion, blank = os.read(rfd, 4096).decode().split("\n")
        finally:
            os.close(rfd)
        summary = "\n自测：0/1 通过（0s）\n单元自测：0/0 通过\n"
        good = (not raised and not failed and not blank and exception.startswith("异常\tS78b\t") and
                assertion == f"失败\tS78a\t{CASE_ASSERTION}" and
                mutant_failures(1, assertion + summary, "", "S78a") == ["S78a"] and
                mutant_failures(1, assertion + summary, "  | Traceback (most recent call last):\n", "S78a") == ["S78a"] and
                not mutant_failures(1, assertion, "", "S78a") and
                not mutant_failures(1, assertion + summary, "", "S78b") and
                not mutant_failures(1, exception + summary, "", "S78b") and
                not mutant_failures(1, assertion + summary, exception, "S78a,S78b") and
                not mutant_failures(1, assertion + summary, "Traceback (most recent call last):\n", "S78a") and
                not mutant_failures(2, assertion + summary, "", "S78a"))
        os.write(1, ("%s\tU17 弱化只认目标用例的断言失败；未捕获异常、traceback 与非目标失败一律不计\n" %
                     ("通过" if good else "失败")).encode())
        return good

    cases.append(("U17", u17))

    def u18():
        import struct
        runner = runpy.run_path(RUN)
        batches, fault = runner["lake_query_batches"], runner["Fault"]
        targets = ["@pkg/+A:olean", "@pkg/+«甲»:olean"]
        pos = struct.calcsize("P")
        size = sum(len(target.encode()) + 1 + pos for target in targets)
        one = len(targets[1].encode()) + 1 + pos
        try:
            list(batches([targets[1]], one - 1))
        except fault as exc:
            oversized = exc.args[0] == "PACKAGES"
        else:
            oversized = False
        good = (oversized and list(batches([], 0)) == [] and
                list(batches([targets[1]], one)) == [[targets[1]]] and
                list(batches(targets, size)) == [targets] and
                list(batches(targets, size - 1)) == [[target] for target in targets])
        os.write(1, ("%s\tU18 Lake 参数按 UTF-8、NUL 和指针字节计费；恰好装满与超长单目标\n" %
                     ("通过" if good else "失败")).encode())
        return good

    cases.append(("U18", u18))

    def u19():
        work = s.workdir("U19-cache-paths")
        resolve = runpy.run_path(RUN)["resolve_package_caches"]
        gl = resolve.__globals__
        pkgs = gl["CACHE_PACKAGES_DIR"]
        root = gl["CACHE_LAKE_DIR"] + "/build/lib/lean"
        prefix = "/trusted-lean"
        ctx = SimpleNamespace(packages=work, prefix=prefix, manifest_packages={"first": (), "second": ()},
                              direct_packages=[], package_search_dirs={})
        options = [f"{pkgs}/second/alias", f"{pkgs}/first/missing"]
        dirs = [os.path.join(work, part) for part in ("second/lib", "first/missing")]
        os.makedirs(dirs[0])
        os.makedirs(os.path.join(work, "first"))
        os.symlink("lib", os.path.join(work, "second", "alias"))
        os.symlink("../second/lib", os.path.join(work, "first", "escape"))
        open(os.path.join(work, "first", "file"), "wb").close()
        calls = []
        output = (":".join([*options, root, prefix + "/lib/lean"]) + "\n").encode()

        def lake(_ctx, argv, _remaining):
            calls.append(argv)
            return SimpleNamespace(returncode=0, stdout=output)

        gl["shape_cache_lake"] = lake
        try:
            good = list(resolve(ctx, lambda: 5).items()) == list(zip(dirs, ("second", "first")))
            bad = ("/var/cache", f"{prefix}-outside/lib", f"{pkgs}/foreign/dir", f"{pkgs}/first",
                   f"{pkgs}/first/../../lib", f"{pkgs}/first/escape", f"{pkgs}/first/file",
                   f"{pkgs}/first/bad\npath", f"{pkgs}/first/bad:path", "")
            for entry in bad:
                output = (entry + "\n").encode()
                try:
                    resolve(ctx, lambda: 5)
                except gl["Fault"] as exc:
                    good = good and exc.args[0] == "PACKAGES"
                else:
                    good = False
            ctx.manifest_packages.clear()
            good = (good and not resolve(ctx, lambda: 5) and
                    calls == [["env", "printenv", "LEAN_PATH"]] * (1 + len(bad)))
            os.write(1, ("%s\tU19 Lake 路径按顺序映射、拒绝越界和非目录；空清单不调用 Lake\n" %
                         ("通过" if good else "失败")).encode())
            return good
        finally:
            rmtree(work)

    cases.append(("U19", u19))

    def u20():
        work = s.workdir("U20-directory-cycle")
        os.makedirs(os.path.join(work, "empty"))
        os.symlink("..", os.path.join(work, "empty", "cycle"))
        script = """import runpy, sys
scan = runpy.run_path(sys.argv[1])["has_package_file"]
print(scan(sys.argv[2], ".olean"))
"""
        try:
            try:
                result = subprocess.run([sys.executable, "-I", "-c", script, RUN, work],
                                        capture_output=True, timeout=2)
                good = result.returncode == 0 and result.stdout == b"False\n" and not result.stderr
            except subprocess.TimeoutExpired:
                good = False
            # 实目录在扫描根之外、包边界之内；不能偶然从另一条非链接路径找到。
            scan, data = Path(work, "scan"), Path(work, "data")
            scan.mkdir()
            data.mkdir()
            (data / "Example.olean").touch()
            (scan / "linked").symlink_to("../data")
            good = good and s.runner["has_package_file"](str(scan), ".olean", boundary=work)
            os.write(1, ("%s\tU20 目录回边会终止，包内只能通过相对链接到达的 .olean 仍可枚举\n" %
                         ("通过" if good else "失败")).encode())
            return good
        finally:
            rmtree(work)

    cases.append(("U20", u20))

    def u21():
        script = os.path.join(os.path.dirname(FM), "tests", "test_fm_env.sh")
        p = subprocess.run(["/bin/bash", script], capture_output=True, stdin=subprocess.DEVNULL)
        r = dict(rc=p.returncode, reds=set(), faults=[], out=p.stdout.decode(), err=p.stderr.decode())
        return check("U21 fm_env 拒绝真实跨卷目录（Linux 用户与挂载命名空间）",
                     p.returncode == 0 and all(marker in r["out"] for marker in (
                         "真实跨卷模块挂载被拒绝", "Linux 工作区缺失：HOME / XDG 回退",
                         "拒绝同卷目录和 FIFO 链接", "放行独立卷内 Batteries README 相对文件链接",
                         "临时目录选择：readonly-fm", "临时目录选择：readonly-tmp",
                         "临时目录选择：absent-fm", "临时目录选择：writable-fm", "已有只读临时目录退 1")), r)

    cases.append(("U21", u21))

    def u22():
        run = s.runner
        table = br"""1 0 8:1 /base / rw shared:3 - ext4 /dev/root rw
2 1 8:1 /base/repo\040data /cache rw master:3 - ext4 /dev/root rw
3 2 8:2 / /cache/cross\134disk rw - tmpfs none rw
4 2 8:1 /base/repo\040data/lib /cache/local\011tab rw - ext4 /dev/root rw
5 1 8:3 / /independent rw - tmpfs none rw
6 1 8:1 /base/hidden /stack rw - ext4 /dev/root rw
7 6 8:1 /base/another /stack/child rw - ext4 /dev/root rw
8 6 8:1 /base/new /stack rw - ext4 /dev/root rw
9 1 8:4 /source /protected/child rw - tmpfs none rw
10 1 8:4 /source/sub /alias rw - tmpfs none rw
11 1 8:4 /source/sub /peer/child rw - tmpfs none rw
12 7 8:4 /source/sub /stack/child/obsolete rw - tmpfs none rw
""" + b"13 1 8:1 /base/root\r\v\f /point\f\v\r rw - ext4 none rw\n" + br"""14 1 0:4 mnt:[4026532464] /run/snapd/ns/mesa-2604.mnt rw - nsfs nsfs rw
15 1 0:4 mnt:[4026532464] /other-ns/mesa-dup rw - nsfs nsfs rw
16 1 0:4 net:[4026532999] /run/snapd/ns/other.net rw - nsfs nsfs rw
17 1 0:4 pid_for_children:[4026533000] /run/snapd/ns/child.pid rw - nsfs nsfs rw
"""
        parse = run["parse_mountinfo"]
        try:
            mounts = parse(table)
        except ValueError:
            os.write(1, "失败\tU22 合法 mountinfo 路径被拒绝\n".encode())
            return False
        origin, overlaps, submount = (run[key] for key in ("mount_origin", "paths_overlap", "submount"))
        good = (origin("/cache/lib", mounts)[1] == ((8, 1), "/base/repo data/lib") and
                origin("/cache/local\ttab/file", mounts)[1] == ((8, 1), "/base/repo data/lib/file") and
                origin("/cache/cross\\disk/file", mounts)[1] == ((8, 2), "/file") and
                origin("/stack/child/file", mounts)[1] == ((8, 1), "/base/new/child/file") and
                origin("/point\f\v\r/file", mounts)[1] == ((8, 1), "/base/root\r\v\f/file") and
                origin("/run/snapd/ns/mesa-2604.mnt", mounts)[1] == ((0, 4), "mnt:[4026532464]") and
                origin("/run/snapd/ns/child.pid", mounts)[1] == ((0, 4), "pid_for_children:[4026533000]") and
                overlaps("/cache/lib", "/repo data", mounts) and
                overlaps("/run/snapd/ns/mesa-2604.mnt", "/other-ns/mesa-dup", mounts) and
                not overlaps("/run/snapd/ns/mesa-2604.mnt", "/run/snapd/ns/other.net", mounts) and
                not overlaps("/independent/repo data", "/repo data", mounts) and
                not overlaps("/cache", "/repo database", mounts) and
                overlaps("/alias", "/protected", mounts) and overlaps("/protected", "/alias", mounts) and
                overlaps("/peer/ignored/..", "/protected/.", mounts) and
                not overlaps("/stack", "/another", mounts) and not overlaps("/stack", "/protected", mounts) and
                submount("/cache", mounts) == "/cache/cross\\disk" and
                submount("/run/snapd/ns", mounts) == "/run/snapd/ns/mesa-2604.mnt" and
                submount("/cache/local\ttab", mounts) is None)
        for malformed in (
            b"1 0 8:1 / / rw - ext4 none", b"1 0 8:1 / /  - ext4 none rw",
            b"1 0 8:1 / / rw shared:3  - ext4 none rw", b"1 0 8:1 / / rw -  none rw",
            b"1 0 8:1 / / rw - ext4 none rw extra", b"\r1 0 8:1 / / rw - ext4 none rw",
            b"1 \v0 8:1 / / rw - ext4 none rw", b"1 0 \f8:1 / / rw - ext4 none rw",
            b"1 0 8:\r1 / / rw - ext4 none rw", b"1 0 8:1 /root\0 / rw - ext4 none rw",
            br"1 0 8:1 / /point\000 rw - ext4 none rw",
            b"18 1 0:4 mnt:[4026532464] /run/fake rw - ext4 none rw",
            b"18 1 8:1 mnt:[4026532464] /run/fake rw - nsfs nsfs rw",
            b"18 1 0:4 / mnt:[4026532464] rw - nsfs nsfs rw",
            b"18 1 0:4 mnt:[4026532464] / rw - nsfs nsfs rw",
            br"18 1 0:4 mnt:[4026532464] \057 rw - nsfs nsfs rw",
            b"18 1 0:4 mnt:[4026532464] // rw - nsfs nsfs rw",
            b"18 1 0:4 mnt:[4026532464] /. rw - nsfs nsfs rw",
            b"18 1 0:4 mnt:[4026532464] /a/.. rw - nsfs nsfs rw",
            b"18 1 0:4 mnt:[4026532464]/sub /run/fake rw - nsfs nsfs rw",
            br"18 1 0:4 mnt\072[4026532464] /run/fake rw - nsfs nsfs rw",
            b"18 1 0:4 mnt:[] /run/fake rw - nsfs nsfs rw",
            b"18 1 0:4 _bad:[1] /run/fake rw - nsfs nsfs rw",
        ):
            try:
                parse(table + malformed + b"\n")
            except ValueError:
                continue
            good = False
        os.write(1, ("%s\tU22 mountinfo 字节与字段校验、双向来源重叠、覆盖的旧子挂载不计入\n" %
                     ("通过" if good else "失败")).encode())
        r = s.run("U22-step6-mountinfo", s.lite_base, lite=True, workdir=s.workdir("U22") + "\v\fcase",
                  extra=["--until", "6"])
        probe = check("U22 第 6 步真实沙箱：挂载点含 VT/FF 仍通过探针和构建",
                      r["rc"] == 2 and not r["faults"] and ("6", "build", "GREEN") in r["steps"] and
                      "FM RESULT PARTIAL" in r["out"] and "step6: tmpfs/prlimit 已核对" in r["err"], r)
        return good and probe

    cases.append(("U22", u22))

    def u23():
        from unittest.mock import Mock, patch

        run = runpy.run_path(RUN)
        mount = run["sandbox_mounts"]
        ctx = SimpleNamespace(repo_paths=["/fixture/repo"], packages="/fixture/packages",
                              workdir="/fixture/work", trusted_dir="/fixture/work/trusted")
        point = "/usr/local/share/repo_alias"
        base = b"1 0 8:1 / / rw - ext4 none rw\n"
        visible = f"2 1 8:1 /fixture/repo {point} rw - ext4 none rw\n".encode()
        covered = b"3 1 8:2 / /usr/local rw - tmpfs none rw\n"
        alias = "/usr/local/alias"
        modules = "/usr/lib/modules"
        kernel = modules + "/fixture-kernel"
        mask = f"2 1 0:2 /opt/guest/kernel {kernel} rw - overlay none rw\n".encode()
        alt = "/etc/alternatives"
        paths = Mock(wraps=os.path)
        paths.exists.side_effect = lambda p: p == alt or os.path.exists(p)
        paths.isdir.side_effect = lambda p: p == modules or os.path.isdir(p)
        paths.islink.side_effect = lambda p: p != modules and os.path.islink(p)
        paths.realpath.side_effect = lambda p: p if p in (alt, modules) else os.path.realpath(p)

        def result(table, binds=(), *, root_table=base):
            host = run["parse_mountinfo"](root_table + table)
            with patch.dict(mount.__globals__, host_mounts=lambda *_: host,
                            os=SimpleNamespace(path=paths, sep=os.sep, fsencode=os.fsencode, readlink=os.readlink)):
                try:
                    return mount(ctx, binds, build=False)
                except run["Fault"] as exc:
                    return exc.args

        protected = "沙箱递归挂载会带入与受保护路径重叠的子挂载"
        forbidden = "沙箱递归挂载会带入未允许来源的子挂载"
        system_forbidden = "系统只读挂载源不在允许的系统来源内"
        volumes = b"2 1 8:2 / /Volumes rw - ext4 none rw\n"
        usr = b"2 1 8:2 / /usr rw - ext4 none rw\n"
        run_user = b"2 1 0:2 / /run/user/501 rw - tmpfs none rw\n"
        good = True
        for label, table, expected in (
            ("仓库别名", visible, (point, protected)), ("覆盖后的 /usr/local 整根 tmpfs", visible + covered, None),
            ("/run 整根 tmpfs 的别名", f"2 1 0:2 / /run rw - tmpfs none rw\n"
             f"3 1 0:2 / {alias} rw - tmpfs none rw\n".encode(), (alias, forbidden)),
            ("根设备上的 /run 别名", f"2 1 8:1 /run {alias} rw - ext4 none rw\n".encode(), (alias, forbidden)),
            ("根设备上的 /opt 子树", f"2 1 8:1 /opt/secret {alias} rw - ext4 none rw\n".encode(), (alias, forbidden)),
            ("未挂在其他位置的外部设备子树", f"2 1 8:2 /opt/secret {alias} rw - ext4 none rw\n".encode(),
             (alias, forbidden)),
            ("允许系统白名单内的来源", f"2 1 8:1 /usr/share {alias} rw - ext4 none rw\n".encode(), None),
            ("显式系统绑定源自身与 /run 同源", f"2 1 8:1 /run {alt} rw - ext4 none rw\n".encode(),
             (alt, system_forbidden)),
            ("显式源指向根盘非白名单路径", b"2 1 8:1 /etc /etc/alternatives rw - ext4 none rw\n",
             (alt, system_forbidden)),
            ("显式源指向根盘 /Volumes", b"2 1 8:1 /Volumes/secret /etc/alternatives rw - ext4 none rw\n",
             (alt, system_forbidden)),
            ("显式源指向独立卷 /Volumes", volumes + b"3 1 8:2 / /etc/alternatives rw - ext4 none rw\n",
             (alt, system_forbidden)),
            ("显式源指向 /run 子挂载", run_user + b"3 1 0:2 / /etc/alternatives rw - tmpfs none rw\n",
             (alt, system_forbidden)),
            ("显式源指向未挂载整根的独立设备子树", b"2 1 8:2 /sub /etc/alternatives rw - ext4 none rw\n",
             (alt, system_forbidden)),
            ("显式源指向系统独立设备子树", usr + b"3 1 8:2 /share /etc/alternatives rw - ext4 none rw\n",
             None),
            ("独立 /usr 内的 /usr/local 子树", usr + b"3 2 8:2 /local-data /usr/local rw - ext4 none rw\n",
             None),
            ("独立 /usr 下的独立 /usr/local", usr + b"3 2 8:3 / /usr/local rw - ext4 none rw\n", None),
            ("递归子挂载指向独立卷 /Volumes", volumes + f"3 1 8:2 /sub {alias} rw - ext4 none rw\n".encode(),
             (alias, forbidden)),
            ("受保护根内部的子挂载别名", b"2 1 8:2 /repo-data /fixture/repo/mounted rw - ext4 none rw\n" +
             f"3 1 8:2 /repo-data/sub {alias} rw - ext4 none rw\n".encode(), (alias, protected)),
            ("遮罩之前仍拒绝受保护来源", f"2 1 8:1 /fixture/repo {kernel} rw - ext4 none rw\n".encode(),
             (kernel, protected)),
            ("无关路径下的 snapd nsfs 挂载允许通过",
             b"2 1 0:4 mnt:[4026532464] /run/snapd/ns/mesa-2604.mnt rw - nsfs nsfs rw\n", None),
            ("系统只读树下的 nsfs 子挂载仍被拒绝",
             f"2 1 0:4 mnt:[4026532464] {alias} rw - nsfs nsfs rw\n".encode(), (alias, forbidden)),
        ):
            actual = result(table)
            passed = isinstance(actual, list) if expected is None else actual == ("SANDBOX", *expected)
            os.write(1, ("%s\tU23 %s：%s\n" % ("通过" if passed else "失败", label,
                                                "可挂载" if isinstance(actual, list) else actual)).encode())
            good = passed and good
        root_table = b"1 0 8:1 /container / rw - ext4 none rw\n"
        for source, expected in (("/docker/volumes/other", ("SANDBOX", alt, system_forbidden)),
                                 ("/container/usr/share", None)):
            actual = result(f"2 1 8:1 {source} {alt} rw - ext4 none rw\n".encode(), root_table=root_table)
            passed = isinstance(actual, list) if expected is None else actual == expected
            os.write(1, ("%s\tU23 非整根宿主的根盘来源 %s\n" % ("通过" if passed else "失败", source)).encode())
            good = passed and good
        target = modules.encode()
        args = result(mask, [("--ro-bind", "/fixture/work/input", "/fm_hash/input")])
        readonly_empty = [b"--size", str(run["RO_TMPFS_BYTES"]).encode(), b"--tmpfs", target, b"--remount-ro", target]
        masked = (isinstance(args, list) and any(args[i:i + len(readonly_empty)] == readonly_empty
                  for i in range(args.index(os.fsencode(alt)) + 1, args.index(b"/fm_hash/input"))) and
                  result(mask, [("--ro-bind", modules, "/tmp/modules-copy")]) == ("SANDBOX", kernel, forbidden))
        os.write(1, ("%s\tU23 内核模块只读空 tmpfs 在绑定之后，改目标的绑定不继承遮罩\n" %
                     ("通过" if masked else "失败")).encode())
        return good and masked

    cases.append(("U23", u23))

    def u24():
        root = Path(s.workdir("U24-workdir"))
        parent = root / "parent"
        parent.mkdir(parents=True)
        workdir = parent / "new"
        repo = Repo(str(root / "仓库 repo"))
        head = repo.commit({})
        repo_path = repo.path.replace(" ", r"\040")
        # 注入挂载表，只检验 --until 1 的真实入口与写入顺序；无宿主挂载操作。
        base = "1 0 8:1 / / rw - ext4 none rw\n"
        table = base + f"2 1 8:1 {repo_path} {parent} rw - ext4 none rw\n"
        child_alias = (base + f"2 1 8:2 /cache {repo_path}/mounted rw - ext4 none rw\n"
                       f"3 1 8:2 /cache/sub {parent} rw - ext4 none rw\n")
        before = snapshot(repo.path)
        projected = parent / "projected"
        projected.symlink_to("/tmp/home")
        reserved = ("/fm_packages", "/fm_packages/sub", "/tmp/home", "/tmp", "/fm_cache_check")
        good = True
        for label, path, mounts, fault in (
            ("仓库别名", workdir, table, "WORKDIR"), ("仓库子挂载别名", workdir, child_alias, "WORKDIR"),
            *((p, p, base, "WORKDIR") for p in reserved),
            ("投影到沙箱保留路径", projected / "sub", base, "WORKDIR"),
            ("正常路径到达准备动作", "/tmp/fm-work", base, "PROBE"),
        ):
            r = s.run("U24", head, base=head, repo=repo, lite=True, keep=True, workdir=str(path),
                      mode="workdir-mount-table", env={"FM_SELFTEST_MOUNT_TABLE": mounts}, extra=["--until", "1"])
            good = check(f"U24 --until 1 {label}：准备阶段零写入",
                         r["rc"] == 2 and r["faults"] == [fault] and not r["steps"] and not workdir.exists() and
                         snapshot(repo.path) == before, r) and good
        return good

    cases.append(("U24", u24))

    def u25():
        runner = s.runner
        prefix = Path(s.workdir("U25-fixture-home"), "lean")
        for rel in ("bin", "lib/lean", "include", "src/lean", "share", ".ssh"):
            (prefix / rel).mkdir(parents=True)
        for rel in ("bin/lean", "bin/lake", ".ssh/id_test"):
            (prefix / rel).touch()
        (prefix / "bin" / "cross-tree").symlink_to("../lib/lean")
        layout = runner["toolchain_layout"]
        mounts = runner["host_mounts"]("PROBE", "mountinfo")
        home_forbidden = runner["toolchain_covers_hidden"](str(Path.home().resolve()), mounts)
        approved = layout(str(prefix), (), mounts)
        link = prefix / "bin" / "unmounted"
        link.symlink_to("../share")
        sibling_rejected = not layout(str(prefix), (), mounts)
        link.unlink()
        ctx = SimpleNamespace(packages=s.fake_packages, workdir=s.workdir("U25-run"), repo_paths=[])
        expected = [os.fsencode(prefix / name) for name in ("bin", "lib", "include", "src")]
        def result(code):
            return {"rc": code, "out": "", "err": "", "reds": set(), "faults": []}

        valid_layout = home_forbidden and approved and sibling_rejected
        ok = check("U25 拒绝 HOME 整根和跨到未挂载兄弟树的链接，允许家目录内的工具链与树间链接",
                   valid_layout, result(0 if valid_layout else 1))
        script = """
import errno, os, sys
prefix = sys.argv[1]
assert sorted(os.listdir(prefix)) == ["bin", "include", "lib", "src"]
assert all(os.statvfs(os.path.join(prefix, rel)).f_flag & os.ST_RDONLY for rel in os.listdir(prefix))
try:
    os.stat(os.path.join(prefix, ".ssh/id_test"))
except OSError as exc:
    assert exc.errno == errno.ENOENT
else:
    raise AssertionError("测试哨兵不应出现在沙箱内")
"""
        for label, kwargs in (("第 2 步显式工具链", {"toolchain": str(prefix)}), ("后续步骤", {})):
            if not kwargs:
                ctx.prefix = str(prefix)
            args = runner["sandbox_mounts"](ctx, [], build=False, **kwargs)
            # 弱化例只验证声明，不启动挂载范围错误的沙箱。
            mounts_ok = [(src, dst) for kind, src, dst in zip(args, args[1:], args[2:])
                         if kind == b"--ro-bind" and dst.startswith(os.fsencode(prefix))] == [(p, p) for p in expected]
            if mounts_ok:
                p = s.sandbox(ctx, ["/usr/bin/python3", "-I", "-c", script, str(prefix)], [], {}, "/",
                              10, "PROBE", None, **kwargs)
                rc = p.returncode
            else:
                rc = 1
            ok = check(f"U25 {label}：只读挂四棵核验树，合成凭据哨兵在真实沙箱内 ENOENT",
                       rc == 0, result(rc)) and ok
        return ok

    cases.append(("U25", u25))

    def text_matches(lines, key, value):
        pattern = re.escape(key) + r"\[(\d+)/(\d+)\]=(.*)"
        chunks = [re.fullmatch(pattern, row) for row in lines if row.startswith(key + "[")]
        escaped = value.replace("\\", r"\x5c").replace("\n", r"\x0a")
        return (bool(chunks)
                and all(m and (int(m[1]), int(m[2])) == (i, len(chunks)) for i, m in enumerate(chunks, 1))
                and "".join(m[3] for m in chunks) == escaped)

    def u26():
        def observation(path):
            if not path.exists():
                return {"presence": "missing"}
            st = path.stat()
            return dict(presence="present", real=str(path.resolve()), dev=st.st_dev, ino=st.st_ino,
                        size=st.st_size, mtime_ns=st.st_mtime_ns,
                        sha256=hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else "unavailable")

        def matches(lines, label, expected):
            state = expected["presence"]
            if state in ("missing", "unavailable"):
                rows = [f"{label} {state}"]
                if "kind" in expected:
                    rows.append(f"{label}.kind={expected['kind']} mode=unavailable")
                return [row for row in lines if row.startswith(label)] == rows
            meta = " ".join(f"{key}={expected[key]}" for key in ("dev", "ino", "size", "mtime_ns", "sha256"))
            return f"{label} {state} {meta}" in lines and text_matches(lines, label + ".real", expected["real"])

        ok = True
        for scenario, diff in (
            ("mtime", "mtime_ns"), ("inode", "ino"), ("size", "size,sha256"), ("digest", "sha256"),
            ("required-missing", "presence"), ("optional-missing", "presence"), ("optional-added", "presence"),
            ("real", "real"), ("repin", "ino"), ("read-race", "ino,mtime_ns,sha256"),
            ("read-race-missing", "presence"), ("read-race-deadline", "ino,mtime_ns"),
            ("file-type", "kind"), ("repin-optional", "optional"), ("repin-boundary", "boundary"),
            ("file-unavailable", "availability"), ("read-race-type", "kind"),
            ("optional-dangling", "presence,kind"),
        ):
            packages = Path(s.workdir("U26-" + scenario))
            if scenario in ("repin-boundary", "optional-dangling"):
                packages = packages.joinpath(*(["A" * 145] * 3))
            packages.mkdir(parents=True)
            path = packages / "fixture"
            if scenario == "repin-boundary":
                assert len(str(packages)) > 476
            if scenario in ("repin-boundary", "file-unavailable"):
                path = packages / "nested" / "fixture"
                path.parent.mkdir()
            stamp = 1_700_000_002_000_000_000
            if scenario == "real":
                # 真实路径跨过 LIMIT，且含可打断行协议的字符；改向同 inode 的另一个名称。
                other = packages / "other"
                other.write_bytes(b"old!")
                nested = packages.joinpath(*(["long" * 34] * 3), "line\n\\end")
                nested.parent.mkdir(parents=True)
                os.link(other, nested)
                path.symlink_to(nested.relative_to(packages))
            elif scenario not in ("optional-added", "optional-dangling"):
                path.write_bytes(b"old!")
                os.utime(path, ns=(stamp, stamp))
            if scenario in ("inode", "repin", "read-race", "read-race-deadline"):
                other = packages / "fixture.next"
                race = scenario.startswith("read-race")
                other.write_bytes(b"abcd" if race else b"old!")
                later = stamp + 2_000_000_000 if race else stamp
                os.utime(other, ns=(later, later))
            before = observation(path)
            r = s.run("U26", s.lite_base, lite=True, packages=str(packages), mode="snapshot-diagnostic:" + scenario)
            if scenario == "optional-dangling":
                st = path.lstat()
                before["kind"] = "missing"
                after = dict(presence="dangling", real="unavailable", dev=st.st_dev, ino=st.st_ino,
                             size=st.st_size, mtime_ns=st.st_mtime_ns, sha256="unavailable")
                assert len(str(path)) > 400 and len(os.readlink(path)) > 400 and not path.exists()
            else:
                after = observation(path)
            if scenario == "read-race-deadline":
                after["sha256"] = "unavailable"
            elif scenario == "file-unavailable":
                after["presence"] = "unavailable"
            fields = list(before) if before["presence"] == after["presence"] else ["presence"]
            actual = ",".join(k for k in fields if before[k] != after[k] and after[k] != "unavailable")
            if scenario in ("file-type", "read-race-type"):
                assert "ino" in actual.split(",")
                diff = actual + ",kind"
            elif scenario.startswith("repin-"):
                assert not actual, (scenario, actual)
            elif scenario == "file-unavailable":
                assert actual == ""
            elif scenario == "optional-dangling":
                assert actual == "presence" and stat.S_ISLNK(st.st_mode)
            else:
                assert actual == diff, (scenario, actual)
            prefix = "FM LOG package-snapshot "
            lines = [row[len(prefix):] for row in r["err"].splitlines() if row.startswith(prefix)]
            good = (r["rc"] == 2 and r["faults"] == ["PACKAGES"] and last_step(r) == "fetch"
                    and "FM RESULT FAULT fetch PACKAGES\n" in r["out"]
                    and f"FM FAULT fetch PACKAGES {s.runner['safe'](path)} " in r["err"]
                    and [row for row in lines if row.startswith("diff=")] == [f"diff=[{diff}]"]
                    and matches(lines, "first", before) and matches(lines, "reread", after)
                    and text_matches(lines, "path", str(path))
                    and not any("…[截断," in row for row in lines))
            if scenario in ("file-type", "read-race-type"):
                good = (good and "first.kind=regular mode=unavailable" in lines
                        and f"reread.kind=directory mode={path.stat().st_mode:#o}" in lines)
            elif scenario == "repin-optional":
                good = good and "first.optional=false" in lines and "reread.optional=true" in lines
            elif scenario == "repin-boundary":
                good = (good and text_matches(lines, "first.boundary", str(packages))
                        and text_matches(lines, "reread.boundary", str(path.parent)))
            elif scenario == "optional-dangling":
                good = (good and f"reread.kind=symlink mode={st.st_mode:#o}" in lines
                        and text_matches(lines, "reread.target", os.readlink(path)))
            ok = check(f"U26 {scenario}：完整快照和精确差异，PACKAGES 退 2", good, r) and ok
        return ok

    cases.append(("U26", u26))

    def u27():
        def directory(path):
            if not path.exists():
                return "missing"
            st = path.lstat()
            return f"present mode={st.st_mode:#o} is_dir={str(stat.S_ISDIR(st.st_mode)).lower()} dev={st.st_dev} ino={st.st_ino}"

        def search(path):
            if not path.exists():
                return "missing"
            st = path.stat()
            return f"present dev={st.st_dev} ino={st.st_ino}"

        ok = True
        for scenario, diff in (
            ("search-inode", "ino"), ("search-missing", "presence"), ("search-present", "presence"),
            ("search-links", "links"), ("search-retarget", "current,links,ino"),
            ("search-type", "ino,kind"),
            ("search-unavailable", "availability"),
            ("search-permission", "availability"),
            ("search-repeat-permission", "availability"),
            ("search-retarget-permission", "links,availability"),
            ("search-absolute", "links,availability"), ("search-boundary", "links,availability"),
            ("fixed-inode", "mode,ino"), ("fixed-type", "mode,is_dir,ino"), ("fixed-missing", "presence"),
            ("fixed-long", "mode,is_dir,ino"),
        ):
            packages = Path(s.workdir("U27-" + scenario))
            if scenario == "fixed-long":
                packages = packages.joinpath(*(["A" * 145] * 3))
            packages.mkdir(parents=True)
            path = packages / "fixture"
            if scenario == "fixed-long":
                assert len(str(path)) > 476
            if scenario == "search-unavailable":
                path = packages / "nested" / "fixture"
                path.parent.mkdir()
            is_search = scenario.startswith("search")
            if scenario == "search-links":
                (packages / "leaf").mkdir()
                (packages / "target").symlink_to("leaf")
                path.symlink_to("target")
            elif scenario.endswith("-permission"):
                (packages / "original-directory").mkdir()
                if scenario == "search-repeat-permission":
                    private = packages / "folder" / "private"
                    private.mkdir(parents=True)
                    (packages / "via").symlink_to("folder")
                    (private / "leaf").symlink_to("../../original-directory")
                    path.symlink_to("via/../via/private/leaf")
                else:
                    private = packages / "private"
                    private.mkdir()
                    (private / "leaf").symlink_to("../original-directory")
                    path.symlink_to("original-directory" if scenario == "search-retarget-permission" else "private/leaf")
            elif scenario == "search-retarget":
                nested = Path(*(["long" * 37] * 3), "target")
                (packages / nested).mkdir(parents=True)
                (packages / "other").mkdir()
                path.symlink_to(nested)
            elif scenario != "search-present":
                path.mkdir()
                path.chmod(0o755)
            metadata = search if is_search else directory
            def links():
                if not path.is_symlink():
                    return []
                rows = [(str(path), os.readlink(path))]
                if scenario == "search-repeat-permission":
                    via, leaf = packages / "via", packages / "folder" / "private" / "leaf"
                    rows.extend([(str(via), os.readlink(via))] * 2)
                    rows.append((str(leaf), os.readlink(leaf)))
                elif (scenario in ("search-links", "search-absolute", "search-permission")
                      or scenario == "search-retarget-permission" and rows[0][1] == "private/leaf"):
                    hop = packages / rows[0][1]
                    rows.append((str(hop), os.readlink(hop)))
                return rows

            before, before_real = metadata(path), str(path.resolve())
            before_links = links()
            if scenario == "search-retarget":
                assert len(before_real) > 400 and len(before_links[0][1]) > 400
            r = s.run("U27", s.lite_base, lite=True, packages=str(packages), mode="snapshot-directory:" + scenario)
            prefix = "FM LOG " + ("package-search-snapshot " if is_search else "package-dir-snapshot ")
            lines = [row[len(prefix):] for row in r["err"].splitlines() if row.startswith(prefix)]
            rejected_link = scenario in ("search-absolute", "search-boundary")
            unreadable = scenario == "search-unavailable" or scenario.endswith("-permission")
            after = "unavailable" if rejected_link or unreadable else metadata(path)
            fault_object = packages / "hop" if scenario == "search-absolute" else path
            good = (r["rc"] == 2 and r["faults"] == ["PACKAGES"] and r["steps"][-1] == ("2", "fetch", "FAULT")
                    and "FM RESULT FAULT fetch PACKAGES\n" in r["out"]
                    and f"FM FAULT fetch PACKAGES {s.runner['safe'](fault_object)} " in r["err"]
                    and [row for row in lines if row.startswith("diff=")] == [f"diff=[{diff}]"]
                    and f"first {before}" in lines and f"reread {after}" in lines
                    and text_matches(lines, "path", str(path))
                    and not any("…[截断," in row for row in lines))
            if scenario == "search-type":
                good = (good and "first.kind=directory mode=unavailable" in lines
                        and f"reread.kind=regular mode={path.stat().st_mode:#o}" in lines)
            if is_search:
                reread_real = "unavailable" if rejected_link or unreadable else str(path.resolve())
                reread_links = links()
                if scenario.endswith("-permission"):
                    good = (good and "PermissionError" in r["err"] and metadata(path) == before
                            and str(path.resolve()) == before_real)
                    if scenario == "search-retarget-permission":
                        good = good and reread_links[0] == (str(path), "private/leaf") and reread_links[0] != before_links[0]
                    else:
                        good = good and reread_links == before_links
                    reread_links = reread_links[:-1]  # 最后一跳是失去遍历权限后不可读的 leaf。
                for label, real, chain in (("first", before_real, before_links), ("reread", reread_real, reread_links)):
                    good = (good and text_matches(lines, label + ".current", real)
                            and f"{label}.links={len(chain)}" in lines)
                    for i, (link, target) in enumerate(chain, 1):
                        good = (good and text_matches(lines, f"{label}.links.{i}.path", link)
                                and text_matches(lines, f"{label}.links.{i}.target", target))
            if rejected_link:
                message = ("Lake 缓存目录存在绝对链接或链接环" if scenario == "search-absolute"
                           else "Lake 缓存目录的链接越过包边界")
                good = good and len(links()[-1][1]) > 400 and message in r["err"]
            ok = check(f"U27 {scenario}：目录快照完整且 PACKAGES 退 2", good, r) and ok
        return ok

    cases.append(("U27", u27))
    return cases


def count_if_green(s, res):
    try:
        if res["rc"] == 0:
            return elab_consistency(s, res["work"])
    finally:
        rmtree(res["work"])


def elab_consistency(s, work, *, packages=None):
    """在正式依赖挂载与搜索顺序下，用真实前端复核形状门的逐文件命令数。"""
    runner = s.runner
    ctx = runner["Run"]()
    ctx.packages = packages or s.packages
    try:
        return _elab_consistency(s, work, ctx)
    finally:
        for fd in reversed(ctx.package_fds):
            os.close(fd)


def _elab_consistency(s, work, ctx):
    runner = s.runner
    audited = os.path.join(work, "audited")
    pkg = os.path.join(work, "trusted", "verification", "auditor")
    auditor = os.path.join(pkg, ".lake", "build", "bin", "fm_audit")
    pin = read(os.path.join(pkg, "lean-toolchain"))
    ctx.prefix = prefix = s.resolve_toolchain(pin)
    ctx.toolchain_version = runner["TOOLCHAIN_PIN"].fullmatch(pin)[1].decode()
    ctx.workdir, ctx.audited = work, audited
    ctx.auditor = auditor
    ctx.shape_closure_runs = 1  # 正式第 5 步已在同一受信目录写入编号 0 的闭包清单。
    ctx.trusted_dir = os.path.join(work, "trusted")
    ctx.repo_paths = [os.path.realpath(p) for p in (s.repo.path, os.path.dirname(FM))]
    manifest = json.loads(read(os.path.join(audited, "lake-manifest.json")))
    ctx.manifest_packages = runner["manifest_packages"](manifest)
    runner["open_package_snapshot"](ctx, ctx.manifest_packages)
    # 正式运行已物化该工作树的 Git stub；复核进程只读重建视图与快照。
    ctx.direct_packages = runner["direct_packages"](os.path.join(audited, "lakefile.toml"))
    ctx.package_sources, ctx.package_dynamic = [], []
    for name, (rev, subdir, config, _) in ctx.manifest_packages.items():
        host = os.path.join(ctx.packages, name)
        ignores = runner["check_package_links"](host)
        project = runner["package_project"](host, subdir)
        cache_rel = runner["package_cache_relative"](host, project)
        tracked, _, _ = runner["check_package_revision"](ctx, host, rev, ignores, cache_rel)
        ctx.package_sidecars[name] = sidecars = runner["package_sidecars"](ctx, host, tracked)
        ctx.package_views[name] = runner["package_view"](host, tracked, cache_rel, sidecars)
        sources, dynamic = runner["package_source_layout"](ctx, project, host, config, tracked)
        ctx.package_sources.extend(sources)
        ctx.package_dynamic.extend(dynamic)
    deadline = time.monotonic() + runner["TIMEOUT"]["shape"]
    remaining = lambda: deadline - time.monotonic()
    ctx.package_caches = runner["resolve_package_caches"](ctx, remaining)
    libs = runner["package_cache_search"](ctx)
    mount_root = runner["PACKAGE_MOUNT_ROOT"]
    binds = [("--ro-bind", audited, audited), *runner["package_binds"](ctx, mount_root),
             ("--ro-bind", ctx.trusted_dir, ctx.trusted_dir)]
    mods = []
    for d, _, names in os.walk(audited):
        if ".lake" in d.split(os.sep):
            continue
        for n in names:
            rel = os.path.relpath(os.path.join(d, n), audited)
            if n.endswith(".lean") and rel.split(os.sep)[0] in ROOTS + ("Chan.lean", "ChanExplore.lean"):
                mods.append((rel[:-5].replace(os.sep, "."), os.path.join(audited, rel)))
    env = {"LEAN_PATH": ":".join(libs), "LEAN_SYSROOT": prefix}

    def rows(argv, tag, mounts, run_env=None):
        p = s.sandbox(ctx, argv, mounts, env if run_env is None else run_env, audited, 3600, "ELAB_CONSISTENCY", tag)
        p.check_returncode()
        return [json.loads(line) for line in p.stdout.decode().split("\n") if line]

    groups = {}
    args = s.manifest_args(ctx, "count-shape-plan", mods)
    for row in rows([auditor, "shape-plan", *args], "shape-plan", binds):
        if row[0] == "plan":
            groups.setdefault(tuple(row[3]), []).append((row[2], row[1]))
    libraries = {lib for group in groups for lib in group}
    verified = runner["verify_shape_cache"](ctx, libraries, remaining)
    verified_path = runner["write_manifest"](ctx, "count-verified.json", verified)
    discovered = runner["shape_source_paths"](ctx, libraries, remaining)
    parsed = {}
    for i, (libs_, items) in enumerate(groups.items()):
        group_env = {**env, **runner["shape_source_env"](ctx, libs_, discovered)}
        args = s.manifest_args(ctx, f"count-shape-{i}", runner["shape_manifest"](libs_, items))
        argv = [auditor, "shape", "--verified", verified_path, *args]
        group_binds = binds
        snap_dir = None
        if verified and any(lib.partition(".")[0] not in runner["TOOLCHAIN_ROOTS"] for lib in libs_):
            snap_dir = os.path.join(work, f"count-snap-{i}")
            os.makedirs(snap_dir, mode=0o700, exist_ok=True)
            group_binds = [*binds, ("--bind", snap_dir, snap_dir)]
            group_env["TMPDIR"] = snap_dir
        try:
            for row in rows(argv, "shape", group_binds, group_env):
                if row[0] == "file":
                    parsed[row[1]] = row[3]
        finally:
            if snap_dir is not None:
                shutil.rmtree(snap_dir, ignore_errors=True)
    env["LEAN_PATH"] = ":".join([os.path.join(audited, ".lake", "build", "lib", "lean"), *libs])
    # 自测夹具从已有的只读受信目录读取，不在沙箱 /tmp 下创建挂载点。
    counter = os.path.join(work, "trusted", "ElabCount.lean")
    shutil.copyfile(os.path.join(HERE, "selftest-cases", "shape", "ElabCount.lean"), counter)
    # 一个进程只精化一个文件：同一进程里第二次带初始化器加载另一组导入时，作用域记号等扩展状态不可靠。
    elab = {}
    for m, p in mods:
        out = rows(["lean", "--run", counter, m, p], "elab-count", binds)
        elab.update({row[1]: row[2] for row in out if row[0] == "elab" and not row[3]})
    mismatch = [(os.path.relpath(p, audited), parsed.get(p), elab.get(p)) for _, p in mods
                if parsed.get(p) is None or parsed.get(p) != elab.get(p)]
    runner["check_package_snapshot"](ctx)
    return {"files": len(mods), "commands": sum(parsed.values()), "mismatch": mismatch}


# ---- 语料用例 ----

def load_table():
    rows = []
    with open(os.path.join(HERE, "fixtures.tsv"), encoding="utf-8") as f:
        for line in f:
            if line.startswith("#") or not line.strip():
                continue
            fixture, owner, rc, step, codes, note = line.rstrip("\n").split("\t")
            rows.append(dict(fixture=fixture, owner=owner, rc=rc, step=step,
                             codes=set() if codes == "-" else set(codes.split(",")), note=note))
    return rows


# 归环境层、声明锁的旧夹具多半带第 5 步会拒的写法（axiom、partial、implemented_by 等）；它们要测的是第 7 步，
# 语料用例经驱动脚本跳过第 5 步跑（派生证书为空），表里的期望也按此记。
SKIP_SHAPE_OWNERS = ("环境层", "声明锁")


def corpus_case(s, fixture, keep=False, skip_shape=False):
    src = os.path.join(VERIFICATION, fixture, "formal_math")
    overlay = {}

    def walk_error(exc):
        raise exc

    for d, _, names in os.walk(src, onerror=walk_error):
        for n in names:
            full = os.path.join(d, n)
            overlay["formal_math/" + os.path.relpath(full, src)] = read(full)
    if not overlay:
        raise RuntimeError("夹具目录不存在或为空：" + fixture)
    warm = "warm:" + s.warm if s.warm else None
    touches_trusted = any(p in ("formal_math/" + c for c in CONFIG_NAMES) or p.startswith("formal_math/verification/")
                          for p in overlay)
    if touches_trusted:
        # 改了受信文件的夹具：基线是模板，被审提交叠上夹具（含它自己的配置），按证明角色送审。
        head = s.repo.commit({**template(), **overlay}, s.base)
        return s.run(fixture, head, mode=warm, keep=keep, skip_shape=skip_shape), "base=模板 head=模板+夹具"
    # 只有内容的夹具：基线与被审是同一提交（预检因受管路径无改动而绿），配置按夹具实有的内容根生成。
    files = template(overlay, placeholders=False)
    head = s.repo.commit(files)
    return s.run(fixture, head, base=head, mode=warm, keep=keep, skip_shape=skip_shape), "base=head=模板+夹具"


def corpus(s, discover, only):
    if discover:
        table = {r["fixture"]: r for r in load_table()}
        fixtures = {os.path.join(c, g, f) for c in ("must_red", "must_green", "must_unknown")
                    for g in os.listdir(os.path.join(VERIFICATION, c)) if g != "g6b"
                    for f in os.listdir(os.path.join(VERIFICATION, c, g))}
        fixtures.update(f for f, row in table.items() if row["rc"] != "-" and f.split("/")[1] != "g6b")
        rows = [dict(fixture=f, owner=table.get(f, {}).get("owner", "?")) for f in sorted(fixtures)]
    else:
        rows = [r for r in load_table() if r["rc"] != "-"]
    rows = [r for r in rows if only is None or only in r["fixture"]]

    def one(row):
        # 全绿的夹具另做「只解析与真实精化的命令数一致」比对（备忘第六节第三处）。
        skip = row["owner"] in SKIP_SHAPE_OWNERS
        consistency = not discover and row["rc"] == "0" and not skip
        res, how = corpus_case(s, row["fixture"], keep=consistency, skip_shape=skip)
        how += "（跳过第 5 步）" if skip else ""
        step = last_step(res) if res["rc"] == 1 else "-"
        counts = count_if_green(s, res) if consistency else None
        if discover:
            if problem := protocol(res):
                raise RuntimeError("未得到有效门禁结果：" + problem)
            line = "%s\t?\t%s\t%s\t%s\t%s\n" % (row["fixture"], res["rc"], step,
                                                ",".join(sorted(res["reds"])) or "-", how)
            os.write(1, line.encode())
            return True
        good = str(res["rc"]) == row["rc"] and step == row["step"] and res["reds"] == row["codes"] and \
            (counts is None or not counts["mismatch"] and counts["files"] > 0)
        return check("语料 %s（%s）" % (row["fixture"], row["owner"]), good, res,
                     "期望 rc=%s 步=%s 码=%s%s" % (row["rc"], row["step"], ",".join(sorted(row["codes"])) or "—",
                                                 "" if counts is None else "；命令数 解析=精化 %d 个文件 %d 条，不一致 %s"
                                                 % (counts["files"], counts["commands"], counts["mismatch"] or "无")))
    def case(row):
        def run():
            return one(row)
        run.__name__ = row["fixture"]
        return run

    return [case(row) for row in rows]


# ---- 弱化自测 ----

RUNNER = "verification/runner/run.py"
AUDITOR = "verification/auditor/Main.lean"
SHAPE = "verification/auditor/Auditor/Shape.lean"
ENVG = "verification/auditor/Auditor/EnvGates.lean"
MUTANTS = [
    ("去掉 RUNNER_MISMATCH", RUNNER, [("if me != object_at(ctx, ctx.trusted, TRUSTED_CODE[0]):", "if False:")],
     "S13"),
    ("去掉模块数比对", RUNNER, [("if result[3] != want:", "if False:")], "S5a,S5f"),
    ("不核对判定、发现与退出码一致", RUNNER,
     [("(result[2] == \"red\") != bool(findings) or p.returncode != (1 if findings else 0)", "False")], "S5d,S5e"),
    ("判红后继续跑下一步", RUNNER, [("            if reds:\n                if STATE",
                              "            if reds and n == 7:\n                if STATE")], "S2,S6a"),
    ("第 6 步显式请求时错误放行受信目录", RUNNER,
     [('policies.append((trusted, not build))', 'policies.append((trusted, True))')], "U9"),
    ("第 6 步被审工作区整个可写", RUNNER,
     [('binds = [("--ro-bind", ctx.audited, ctx.audited),\n             ("--bind"',
       'binds = [("--bind", ctx.audited, ctx.audited),\n             ("--bind"')],
     "S7,S22"),
    ("第 7 步被审工作区可写", RUNNER,
     [('manifest_args(ctx, "env", ctx.modules)]\n    binds = [("--ro-bind", ctx.audited, ctx.audited),',
       'manifest_args(ctx, "env", ctx.modules)]\n    binds = [("--bind", ctx.audited, ctx.audited),')], "S22"),
    ("沙箱不断网", RUNNER, [('b"--unshare-all"', 'b"--unshare-user", b"--unshare-pid", b"--unshare-ipc", '
                                              'b"--unshare-uts", b"--unshare-cgroup"')], "S22"),
    ("沙箱不清环境（去掉 --clearenv 且继承调用方环境）", RUNNER,
     [('args.append(b"--clearenv")', 'args += []'),
      ('pass_fds=(writer, policy), env={"PATH": GIT_ENV["PATH"]})', 'pass_fds=(writer, policy), env=dict(os.environ))')],
     "S22"),
    ("最小挂载退化为只读宿主根", RUNNER,
     [('return [b"bwrap", *tmp_mount,', 'return [b"bwrap", b"--ro-bind", b"/", b"/", *tmp_mount,')], "S22"),
    ("去掉「产物目录顶层只许内容根」（R16）", RUNNER,
     [('rel.rsplit("/", 1)[1].split(".")[0] not in ROOT_NAMES:', "False:")], "S20"),
    ("去掉目录项类型检查：符号链接、管道等（R3、R15）", RUNNER,
     [("if not (stat.S_ISDIR(kind) or stat.S_ISREG(kind)):", "if False:")], "S20,S28"),
    ("去掉形状表（EXTRA_ARTIFACT）", RUNNER, [('return red("EXTRA_ARTIFACT", rel, "形状表外的目录项")', "pass")], "S20"),
    ("目录模式异常或列不出时跳过", RUNNER,
     [('return red("ARTIFACT_FORM", rel, "目录模式 %o 不合（属主须可读写进入，不许特殊位）" % mode)', "return"),
      ('return red("ARTIFACT_FORM", rel, "目录列不出")', "return")], "S20"),
    ("去掉 NO_ARTIFACT", RUNNER, [('if "build/lib/lean/%s.olean" % stem not in good:', "if False:")], "S21"),
    ("信号死亡不归入无法判定", RUNNER, [("if p.returncode >= 128 or p.returncode < 0:", "if p.returncode < 0:")], "S18"),
    ("信号判定只对第 6 步构建生效（R5b）", RUNNER,
     [("if p.returncode >= 128 or p.returncode < 0:", 'if tag == "build" and (p.returncode >= 128 or p.returncode < 0):')],
     "S27a,S27b"),
    ("输出不转义", RUNNER, [("if 0x21 <= c < 0x7F and c != 0x5C or (spaces and c == 0x20):", "if True:")],
     "E1,E2,E3,E8,E10"),
    ("JSON 不拒孤立代理项", RUNNER, [("if not no_surrogates(value):", "if False:")], "E6"),
    ("JSON 接受重复键（R2）", RUNNER, [('raise ValueError("重复键")', "pass")], "E14"),
    ("JSON 不要求合法 UTF-8（R7）", RUNNER, [('json.loads(data.decode("utf-8"),', 'json.loads(data.decode("utf-8", "ignore"),')],
     "E15"),
    ("不核对依赖目录里有没有基线清单的包（R8）", RUNNER,
     [("    open_package_snapshot(ctx, packages)\n", "    open_package_snapshot(ctx, {})\n"),
      ("    ctx.direct_packages, ctx.package_sources, ctx.package_dynamic = check_packages(ctx, packages)",
       "    ctx.direct_packages, ctx.package_sources, ctx.package_dynamic = [], (), []")], "S29"),
    ("建目录后不 chmod（R14）", RUNNER, [("    os.mkdir(path, mode)\n    os.chmod(path, mode)", "    os.mkdir(path, mode)")],
     "S30"),
    ("绿的结论不再要求标准输出都写出去了（R4）", RUNNER,
     [('\n        if STATE["output"] is not None:\n            return output_fault()',
       '\n        if False:\n            return output_fault()')], "S25"),
    ("R18 忽略标准错误日志写入失败", RUNNER,
     [('            if err is not None and STATE["output"] is None:\n                STATE["output"] = (2, err)',
       '            pass')], "S25"),
    ("不装 SIGINT、SIGTERM 处理函数", RUNNER, [("        signal.signal(sig, on_signal)", "        pass")], "S26a,S26b"),
    ("去掉产物文件模式检查：执行位、特殊位、属主可读（骨架复审 r3 Q2）", RUNNER,
     [("            if mode & 0o7111 or not mode & 0o400:", "            if False:")], "S20"),
    ("finish() 去掉「整次运行至多写一次」的守卫（骨架复审 r3 Q5）", RUNNER,
     [('    if STATE["result"]:\n        return False\n    STATE["result"] = True\n', '    STATE["result"] = True\n')], "S31"),
    ("不查隔离模式", RUNNER, [("if not sys.flags.isolated:", "if False:")], "S24"),
    ("隔离检查失败时的诊断经 sys 的流写、不兜异常（N-1 旧形）", RUNNER,
     [("        try:\n            posix.write(fd, line.encode())\n        except BaseException:  # noqa: BLE001\n            pass",
       "        (sys.stderr if fd == 2 else sys.stdout).write(line)")], "S24"),
    ("审计程序加载扩展并运行初始化器", "verification/auditor/Main.lean",
     [("    let env := (← Lean.importModules (mods.map fun m => { module := m }) {}\n      (level := .private))",
       "    Lean.enableInitializersExecution\n"
       "    let env := (← Lean.importModules (mods.map fun m => { module := m }) {}\n"
       "      (level := .private) (loadExts := true))")], "S17"),
    # 第四片：源码形状门与派生证书
    ("去掉命令白名单", SHAPE, [('    if !ok then issues := issues.push (stx, "SHAPE_COMMAND"',
                          '    if false && !ok then issues := issues.push (stx, "SHAPE_COMMAND"')], "H1"),
    ("去掉声明白名单", SHAPE, [("if kind == `Lean.Parser.Command.declaration && !declKinds.contains",
                          "if false && kind == `Lean.Parser.Command.declaration && !declKinds.contains")], "H1"),
    ("去掉修饰符白名单", SHAPE, [("unless modifierKinds.contains k do", "unless true do")], "H1"),
    ("去掉属性白名单", SHAPE, [("unless attributeNames.contains name do", "unless true do")], "H1"),
    ("去掉派生目标类白名单", SHAPE,
     [("unless target.isIdent && derivingClasses.contains (stripRoot target.getId.eraseMacroScopes) do",
       "unless true do")], "H1"),
    ("去掉 #guard_msgs 的规格限制", SHAPE, [("if kind == `Lean.guardMsgsCmd && !stx[2].isNone then",
                                    "if false && kind == `Lean.guardMsgsCmd && !stx[2].isNone then")], "H1"),
    ("禁用清单去掉 native_decide", SHAPE, [('"sorry", "admit", "native_decide",', '"sorry", "admit",')], "H1"),
    ("set_option 只查命令位置", SHAPE, [("if stx.getNumArgs ≥ 2 && stx[0].isAtom",
                                 "if stx.getKind == `Lean.Parser.Command.set_option && stx.getNumArgs ≥ 2 && stx[0].isAtom")],
     "H1"),
    ("解析失败不判红", SHAPE,
     [('r := { r with issues := r.issues.push (m.pos.line, "SHAPE_PARSE", s!"解析失败：{← m.data.toString}") }',
       "pure ()")], "H1,H2"),
    ("去掉 Chan/Defs 须 @[expose] public section", SHAPE,
     [("if (`Chan.Defs).isPrefixOf mod.toName && !r.exposes then", "if false then")], "H1b"),
    ("派生证书不比对位置（同模块即豁免）", "verification/auditor/Main.lean",
     [("spans.any (fun (m, a, b) => m == e.mod && le a p && le p b)", "spans.any (fun (m, _, _) => m == e.mod)")],
     "D2"),
    ("形状检查的沙箱里被审工作区可写", RUNNER,
     [('def shape_binds(ctx):\n    return [("--ro-bind",',
       'def shape_binds(ctx):\n    return [("--bind",')], "S22"),
    ("去掉旧式配置子句规则（独审 r1 甲-1）", SHAPE,
     [("if let some key := legacyConfig stx then", "if let some key := (none : Option String) then")], "H1"),
    ("第 7 步不要求第 5 步产出的派生凭证", RUNNER,
     [('if certificate is None or certificate != os.path.join(ctx.trusted_dir, "derived.json"):', "if False:")],
     "S32"),
    ("NO_CERTIFICATE 只查为空、不比路径（独审 r2 乙-C1）", RUNNER,
     [('if certificate is None or certificate != os.path.join(ctx.trusted_dir, "derived.json"):',
       "if certificate is None:")], "S33"),
    # 环境层豁免第 4 类：自动参数的战术载体
    ("第 4 类豁免去掉名字形态", ENVG, [("unless isMarkedMeta env e.name && carrierName e.name do return s",
                                    "unless isMarkedMeta env e.name do return s")], "U1"),
    ("第 4 类豁免去掉安全性条件（safe、无 implemented_by、无 extern）", ENVG,
     [("    unless d.safety == .safe && !isExtern env e.name && (Compiler.getImplementedBy? env e.name).isNone do return s\n",
       "")], "A2,U1"),
    ("第 4 类豁免去掉 !isExtern 条件", ENVG,
     [("!isExtern env e.name && ", "")], "A2"),
    ("第 4 类豁免去掉 opaque 提示", ENVG, [("unless d.levelParams.isEmpty && d.hints matches .opaque do return s",
                                       "unless d.levelParams.isEmpty do return s")], "A2,U1"),
    ("第 4 类豁免去掉「类型恰为 Lean.Syntax」", ENVG, [("    unless d.type == .const ``Syntax [] do return s\n", "")], "U1"),
    ("第 4 类豁免去掉「被 autoParam 引用」", ENVG, [("    unless refs.contains e.name do return s\n", "")], "A3,U1"),
    ("第 4 类豁免去掉「值按生成器重算逐字相等」", ENVG,
     [("    let some stx := quotedSyntax d.value | return s\n"
       "    unless ← (try pure ((← Elab.Term.quoteAutoTactic stx) == d.value) catch _ => pure false) do return s\n", "")],
     "U1"),
    ("形状检查不核对每组文件行", RUNNER,
     [("if sorted(r[1] for r in rows) != sorted(files):", "if False:")],
     "S5g"),
    ("已批准的 infra 配置仍取基线", RUNNER, [("config_entries = head_configs if use_head else base_configs",
                                          "config_entries = base_configs")], "S34a,S34b"),
    ("合并构建日志不设总量上限", RUNNER,
     [("err = PipeOutput(BUILD_LOG_LIMIT,", "err = PipeOutput(2**31,")], "S35"),
    ("已批准 infra 不核对候选工具链一致性", RUNNER,
     [("if pins[main_pin] != pins[auditor_pin]:", "if False:")], "S36"),
    ("取料不设单文件上限", RUNNER, [("if size > MAX_BLOB_BYTES:", "if False:")], "S37"),
    ("取料总量不计重复对象", RUNNER, [("sum(sizes[oid] for oid in oids)", "sum(sizes.values())")], "S37"),
    ("沙箱不检查 git-common-dir 重叠", RUNNER, [(', b"--git-common-dir"):', ',):')], "S22b"),
    ("允许 #guard_msgs 匹配告警或错误", SHAPE,
     [("if kind == `Lean.guardMsgsCmd && guardExpectsDiagnostic stx then", "if false then")], "H1"),
    ("不限制 .lake 可见逻辑字节数", RUNNER, [("total > byte_max or inodes > inode_max", "inodes > inode_max")], "S38"),
    ("构建不巡检 .lake inode", RUNNER, [('tmpfs_usage(root, os.fstatvfs(fd), byte_max, inode_max)',
                                         'tmpfs_usage(root, os.fstatvfs(fd), byte_max, 2**31)'),
                                      ("total > byte_max or inodes > inode_max", "total > byte_max")], "S61c"),
    ("沙箱 /tmp 不设容量", RUNNER, [('f"size={size},nr_inodes={inodes},mode=0755,nosuid,nodev"',
        '(f"size={size}," if name != "mnt-tmp" else "") + f"nr_inodes={inodes},mode=0755,nosuid,nodev"')], "S38"),
    ("构建不设文件大小硬限", RUNNER,
     [(',\n            kernel_limit(b"fsize", resource.RLIMIT_FSIZE, file_bytes)', "")],
     "S38"),
    ("非合并 stdout 不设上限", RUNNER, [("PipeOutput(STDOUT_LIMIT,", "PipeOutput(2**31,")], "S39"),
    ("非合并 stderr 不设上限", RUNNER, [('err = PipeOutput(STDERR_LIMIT,', 'err = PipeOutput(2**31,')], "S39"),
    ("缺少 .olean 时不查钉选源码", SHAPE, [("for root in checkSources do", "for root in ([] : SearchPath) do")], "S40"),
    ("长对象的截断标记含空格", RUNNER, [("…[截断,余%d字符]", "…[截断，余 %d 字符]")], "S41"),
    ("经 PATH 询问 Lean prefix，可能启动 Elan 代理", RUNNER,
     [("        ctx.prefix = resolve_toolchain(toolchain, forbidden)",
       '        probe = call(["lean", "--print-prefix"], 60, "TOOLCHAIN", "toolchain", cwd=pkg)\n'
       '        if probe.returncode:\n'
       '            raise Fault("TOOLCHAIN", "lean", "定位失败")\n'
       '        ctx.prefix = os.fsdecode(bytes(probe.stdout.strip()))')], "S43"),
    ("发现模式吞掉夹具观测失败", "verification/runner/selftest.py",
     [("\n            return 1 if failed else 0\n", "\n            return 0\n")], "U2"),
    ("R18 校验依赖 Git 路径仍用 2.31 选项", RUNNER,
     [('inspect(b"rev-parse", b"--show-toplevel",',
       'inspect(b"rev-parse", b"--path-format=absolute", b"--show-toplevel",')],
     "S42"),
    ("runner 不检查 Git 版本", RUNNER, [("    require_git()\n", "")], "S42"),
    ("runner 放行低于 Git 2.30.0 的版本", RUNNER, [("< (2, 30, 0)", "< (2, 29, 9)")], "S42"),
    ("runner 不设 Git 传输环境白名单", RUNNER, [(',\n           "GIT_ALLOW_PROTOCOL": ""', "")], "S42"),
    ("runner 不设 Git 默认协议策略", RUNNER,
     [('GIT_PREFIX = (b"git", b"-c", b"protocol.allow=never")', 'GIT_PREFIX = (b"git",)')], "S42"),
    ("三个环境属性共享任一个豁免", AUDITOR,
     [("    if info.isUnsafe && !(← exemptUnsafe name implTargets) then",
       "    let exempt ← (do\n"
       "      if ← exemptUnsafe name implTargets then return true\n"
       "      if ← exemptPartial name info derived then return true\n"
       "      exemptImplementedBy name)\n"
       "    if info.isUnsafe && !exempt then"),
      ("!(← exemptPartial name info derived)", "!exempt"),
      ("!(← exemptImplementedBy name)", "!exempt")], "S44"),
    ("私有探针只要求有值，不要求是定理", AUDITOR,
     [("    let probeOk := match env.checked.get.find? probeName with\n"
       "      | some (.thmInfo t) => !t.value.getUsedConstants.isEmpty\n"
       "      | _ => false",
       "    let probeOk := (env.checked.get.find? probeName >>= (·.value? true)).any\n"
       "      (fun body => !body.getUsedConstants.isEmpty)")], "S45"),
    ("JSON 数字溢出后接受非有限值", RUNNER, [(", parse_float=finite_float", "")], "S46"),
    ("沙箱不设地址空间硬限", RUNNER,
     [('kernel_limit(b"as", resource.RLIMIT_AS, SANDBOX_MAX_AS_BYTES),\n            ', "")], "S47"),
    ("沙箱不设进程数硬限", RUNNER,
     [('kernel_limit(b"nproc", resource.RLIMIT_NPROC, SANDBOX_MAX_NPROC),\n            ', "")], "S47"),
    ("沙箱跳过宿主进程树巡检", RUNNER, [("proc_watch=True, startup_fd=info", "proc_watch=False, startup_fd=info")], "S47"),
    ("status 无 VmRSS 就误报，未核对 statm", RUNNER,
     [('pages = read(f"/proc/{pid}/statm").split()', 'raise ValueError("缺少 VmRSS")')], "S47b"),
    ("接受含冒号的工作目录", RUNNER, [("if bad_search_path(ctx.workdir):", "if False:")], "S48"),
    ("接受含冒号的依赖目录", RUNNER, [("if bad_search_path(ctx.packages):", "if False:")], "S48"),
    ("头部把模块和文件放回 argv", RUNNER,
     [('manifest_args(ctx, "headers", [(mod, rel) for rel, mod in mod_of.items()])',
       '[x for rel, mod in mod_of.items() for x in (mod, rel)]')], "S49"),
    ("形状计划把模块和文件放回 argv", RUNNER,
     [('manifest_args(ctx, "shape-plan", [(mod, rel) for rel, mod in mod_of.items()])',
       '[x for rel, mod in mod_of.items() for x in (mod, rel)]')], "S49"),
    ("分组形状把库模块和文件放回 argv", RUNNER,
     [('["--verified", verified_path, *manifest_args(\n            ctx, f"shape-group-{i}", '
       'shape_manifest(libs, [(mod, rel) for rel, mod in files.items()]))]',
       '[*libs, "--", *(x for rel, mod in files.items() for x in (mod, rel))]')], "S49"),
    ("环境层把模块放回 argv", RUNNER, [('*manifest_args(ctx, "env", ctx.modules)', '*ctx.modules')], "S49"),
    ("版本探针执行前不检查仓库重叠", RUNNER,
     [("roots = toolchain_forbidden(forbidden_roots)", "roots = set()")], "S50"),
    ("接受不可编码的工具链前缀", RUNNER,
     [("if bad_search_path(real_prefix) or bad_search_path(real_bin):", "if False:"),
      ("if bad_search_path(prefix) or submount(real_prefix, mounts):", "if submount(real_prefix, mounts):"),
      ("inside(p, real_prefix) and not bad_search_path(p)", "inside(p, real_prefix)")], "S50"),
    ("传递闭包漏查回到源模块之后的真实可达目标", RUNNER,
     [("if target_found is None and returns_to_source and dst != module:", "if False:")], "U3"),
    ("头部无宿主工作量上限", RUNNER, [("self.steps > CLOSURE_MAX_STEPS or ", "")], "S51"),
    ("共享内存 tmpfs 无容量上限", RUNNER,
     [('b"--size", ro_size, b"--tmpfs", b"/dev/shm",', 'b"--tmpfs", b"/dev/shm",')], "S52"),
    ("沙箱根可写", RUNNER, [('b"--remount-ro", b"/", b"--remount-ro", b"/dev"', 'b"--remount-ro", b"/dev"')], "S52"),
    ("沙箱 /dev 可写", RUNNER, [('b"--remount-ro", b"/dev", ', '')], "S52"),
    ("宿主 Git 不设 packedGitLimit", RUNNER, [('b"-c", b"core.packedGitLimit=256m", ', '')], "S42"),
    ("宿主 Git 不经 prlimit", RUNNER,
     [('return [PRLIMIT, kernel_limit(b"as", resource.RLIMIT_AS, GIT_MAX_AS_BYTES), b"--", *argv]', 'return argv')], "S42,S53"),
    ("运行器不限制提交字节数", RUNNER, [("if size > MAX_COMMIT_BYTES:", "if False:")], "S53"),
    ("运行器解析提交名时提前读正文", RUNNER,
     [('b"--end-of-options", rev, ok=(0, 1)', 'b"--end-of-options", rev + b"^{commit}", ok=(0, 1)')], "S42"),
    ("形状计划不继承下游分量的公开库", SHAPE,
     [("seen := seen.insert dep\n            libs := Std.TreeSet.union libs exportedLibs[dep]!",
       "seen := seen.insert dep")], "S54"),
    ("R9 第 6 步将宿主 .lake 直接绑定为可写", RUNNER,
     [('("--bind", os.path.join(step6, "mnt-lake"), lake_dir)', '("--bind", lake_dir, lake_dir)')], "S38"),
    ("R9 第 6 步 .lake tmpfs 不设容量", RUNNER,
     [('f"size={size},nr_inodes={inodes},mode=0755,nosuid,nodev"',
        '(f"size={size}," if name != "mnt-lake" else "") + f"nr_inodes={inodes},mode=0755,nosuid,nodev"')], "S38"),
    ("R9 构建辅助器仍可调试", RUNNER,
     [('if libc.prctl(PR_SET_DUMPABLE, 0, 0, 0, 0) != 0 or libc.prctl(PR_GET_DUMPABLE, 0, 0, 0, 0) != 0:\n'
       '    raise SystemExit(2)\n', '')],
     "S52"),
    ("R9 构建不设打开文件数上限", RUNNER,
     [(', kernel_limit(b"nofile", resource.RLIMIT_NOFILE, SANDBOX_MAX_NOFILE)', '')], "S38"),
    ("R9 非裸仓库允许查询不到工作树", RUNNER,
     [('git(ctx, b"rev-parse", b"--show-toplevel", ok=(0,))',
       'git(ctx, b"rev-parse", b"--show-toplevel", ok=(0, 128))')], "S55"),
    ("R9 软限额抬到硬限额", RUNNER, [('(option, eff_soft, eff_hard)', '(option, eff_hard, eff_hard)')], "S42,S47"),
    ("R9 形状计划和各组各用整步预算", RUNNER,
     [('"shape-plan", binds, env, remaining()', '"shape-plan", binds, env, TIMEOUT["shape"]'),
      ('"shape", group_binds, group_env, remaining()', '"shape", group_binds, group_env, TIMEOUT["shape"]')], "S56"),
    ("R9 --cases 跳过未知与空编号", "verification/runner/selftest.py",
     [('            if unknown:\n                os.write(2, ("--cases', '            if False:\n                os.write(2, ("--cases')],
     "U4"),
    ("R9 宿主不限制导出总字节", RUNNER, [(' or self.total > BUILD_LAKE_MAX_BYTES', '')], "U5"),
    ("R9 宿主不限制导出目录项数", RUNNER, [('self.count > BUILD_LAKE_MAX_INODES', 'False')], "U5"),
    ("R10 拼接头部诊断前不限长", RUNNER,
     [('{header_fragment(dst, LIMIT - 5)}', '{dst}'),
      ('{header_fragment(dst, half)} 间接导入 {header_fragment(target_found, half)}', '{dst} 间接导入 {target_found}')], "S51"),
    ("R10 不限制头部诊断总字节", RUNNER, [("if self.red_bytes > HEADER_MAX_RED_BYTES:", "if False:")], "S51"),
    ("R10 头部诊断按字符而非 UTF-8 字节计费", RUNNER,
     [('self.red_bytes += sum(len(part.encode("utf-8")) for part in diagnostic)\n'
       '        if self.red_bytes > HEADER_MAX_RED_BYTES:',
       'self.red_bytes += sum(len(part) for part in diagnostic)\n        if self.red_bytes > HEADER_MAX_RED_BYTES:')], "S51"),
    ("R10 /dev/shm 可写", RUNNER, [('b"--remount-ro", b"/dev/shm",', '')], "S52"),
    ("R10 审计步骤 /tmp 可写", RUNNER, [('tmp_ro = [] if build else [b"--remount-ro", b"/tmp"]', 'tmp_ro = []')], "S52"),
    ("R10 第 6 步不巡检 /tmp inode", RUNNER,
     [('tmpfs_usage("/tmp", os.statvfs("/tmp"), tmp, tmp_inodes)', 'tmpfs_usage("/tmp", os.statvfs("/tmp"), tmp, 2**31)')], "S61c"),
    ("R10 第 6 步不探测 Lake", RUNNER, [('for tool in ("lean", "lake"):', 'for tool in ("lean",):')], "S57"),
    ("R10 第 6 步探针只验退出码", RUNNER, [("if result.returncode or not matched:", "if result.returncode:")], "S57"),
    ("R10 回退扫描不区分无关他用户进程", RUNNER, [('if owner == os.geteuid():', 'if True:')], "U6"),
    ("R10 回退扫描误放行同属主未知 PID", RUNNER, [('if owner == os.geteuid():', 'if False:')], "U6"),
    ("R10 略过不可读的进程树成员", RUNNER,
     [('            for field in (b"VmRSS", b"VmSwap"):', '            except PermissionError:\n                continue\n'
       '            for field in (b"VmRSS", b"VmSwap"):')], "U6"),
    ("R11 不禁止嵌套用户命名空间", RUNNER, [(' b"--disable-userns",', '')], "S58"),
    ("R11 第 6 步不核验嵌套命名空间", RUNNER, [("    probe_namespaces()\n", "")], "S58"),
    ("R11 在绑定挂载前把 /tmp 重挂为只读", RUNNER,
     [('b"--tmpfs", b"/tmp", b"--dir", b"/tmp/home"]', 'b"--tmpfs", b"/tmp", b"--dir", b"/tmp/home", *tmp_ro]'),
      ('b"--remount-ro", b"/dev/shm", *tmp_ro]', 'b"--remount-ro", b"/dev/shm"]')], "S59"),
    ("R11 辅助器异常退出 1 误判 BUILD_WFAIL", RUNNER,
     [("if p.returncode == STEP6_BUILD_RED:", "if p.returncode in (1, STEP6_BUILD_RED):")], "S60"),
    ("R12 两处可写 tmpfs 未设 nr_inodes", RUNNER, [(",nr_inodes={inodes}", "")], "S61"),
    ("R12 探针不核对 f_files 硬限", RUNNER, [("if not 0 < vfs.f_files <= inodes:", "if False:")], "S61b"),
    ("R12 不把 BPF 交给 bubblewrap", RUNNER, [('b"--add-seccomp-fd", fs(str(policy)), ', '')], "S62"),
    ("R12 BPF 放行 memfd_create", RUNNER,
     [("for nr in syscalls.values():", 'for nr in (nr for name, nr in syscalls.items() if name != "memfd_create"):')], "S62"),
    ("R12 BPF 放行 shmget", RUNNER,
     [("for nr in syscalls.values():", 'for nr in (nr for name, nr in syscalls.items() if name != "shmget"):')], "S62"),
    ("R12 BPF 接受兼容 ABI", RUNNER, [("(eq, 1, 0, arch)", "(eq, 1, 1, arch)")], "U10"),
    ("R12 宿主巡检不计 VmSwap", RUNNER, [('for field in (b"VmRSS", b"VmSwap"):', 'for field in (b"VmRSS",):')], "U7"),
    ("R12 不查已批准候选的下一轮门禁入口", RUNNER, [("if missing:\n            return", "if False:\n            return")], "S63"),
    ("R12 工作目录可与系统挂载重叠", RUNNER,
     [('    workdir_protected = (*sorted(system_paths), *ctx.repo_paths, ctx.packages, os.path.realpath(ctx.packages))',
       '    workdir_protected = (*ctx.repo_paths, ctx.packages, os.path.realpath(ctx.packages))')], "S64"),
    ("R12 第 6 步不检查绑定源与受信目录重叠", RUNNER,
     [('policies.append((trusted, not build))', 'pass')], "U9"),
    ("R12 形状诊断不限制跨组总字节", RUNNER, [("if self.red_bytes > SHAPE_MAX_RED_BYTES:", "if False:")], "S65"),
    ("R12 形状诊断不限长", RUNNER, [("diagnostic = source_diagnostic(code, path, line, detail)\n        self.red_bytes += sum(len(part.encode())",
                                    'diagnostic = (code, path + ":" + str(line), detail)\n        self.red_bytes += sum(len(part.encode())')], "S65"),
    ("R12 派生证书不限制跨组总条数", RUNNER, [("if len(self.cert) >= SHAPE_MAX_CERT_ENTRIES:", "if False:")], "S65"),
    ("R12 派生证书不限制跨组总字节", RUNNER, [("if self.cert_bytes > SHAPE_MAX_CERT_BYTES:", "if False:")], "S65"),
    ("R12 只读 tmpfs 容量固定 4 KiB", RUNNER, [('RO_TMPFS_BYTES = max(4096, os.sysconf("SC_PAGE_SIZE"))',
                                            'RO_TMPFS_BYTES = 4096')], "U8"),
    ("R12 第 6 步探针仍按 4 KiB 核对共享内存", RUNNER, [('shm = max(4096, os.sysconf("SC_PAGE_SIZE"))',
                                                      'shm = 4096')], "S66"),
    *[(f"R13 下一轮入口漏掉 {module}", RUNNER,
       [(f'                     b"verification/auditor/Auditor/{module}.lean",\n', "")], "S63")
      for module in ("EnvGates", "Headers", "Shape")],
    ("R13 已有工作目录允许组或其他用户访问", RUNNER, [("elif st.st_mode & 0o077:", "elif False:")], "S67"),
    ("R13 允许非粘滞可写祖先", RUNNER, [(" or (st.st_mode & 0o022 and not sticky_root)", "")], "S67"),
    ("R13 无条件拒绝 root 粘滞目录", RUNNER, [(" and not sticky_root", "")], "S67"),
    *[(f"R13 单组 {label} 延后到解码完才计费", RUNNER,
       [(call, f"pending.append({callback})"),
        ("    rows, findings, result, start = [], [], None, 0\n",
         "    rows, findings, result, start, pending = [], [], None, 0, []\n"),
        ('    if command in ("shape", "shape-closure") and p.returncode == 2', '    for charge in pending:\n        charge()\n'
         '    if command in ("shape", "shape-closure") and p.returncode == 2')], "S68")
      for label, call, callback in (
          ("诊断", "shape_budget.red(findings, code, path, line, detail)",
           "lambda code=code, path=path, line=line, detail=detail: shape_budget.red(findings, code, path, line, detail)"),
          ("派生证书", "shape_budget.derive([row[2], *row[3:]])",
           "lambda row=row: shape_budget.derive([row[2], *row[3:]])"))],
    ("R13 不验证 Lake 配置存在", RUNNER,
     [('    except FileNotFoundError as e:\n'
       '        raise Fault("PACKAGES", os.path.join(path, config_file), "依赖包缺 lakefile 配置") from e',
       '    except FileNotFoundError:\n        return [], [path]')], "S69"),
    ("R13 接受没有源码的包", RUNNER,
     [('if not has_package_file(path, ".lean", config=config, boundary=boundary,\n'
       '                            visible=lambda p: visible_package_source(ctx, p)):', "if False:")], "S69"),
    ("R13 不核对直接依赖的 .olean", RUNNER,
     [('if any(pkg == name and cache in visible_direct and has_package_file(\n'
       '                    cache, ".olean", boundary=os.path.join(ctx.packages, name), visible=visible)\n'
       '                   for cache, pkg in caches.items()):', "if True:")], "S69"),
    ("R13 允许依赖包符号链接", RUNNER,
     [('if not os.path.isdir(path) or os.path.islink(path):', 'if not os.path.isdir(path):'),
      ('fd = os.open(name, flags, dir_fd=root)', 'fd = os.open(name, flags & ~os.O_NOFOLLOW, dir_fd=root)'),
      ('if not stat.S_ISDIR(current.st_mode) or (current.st_dev, current.st_ino)',
       'if (os.stat(path).st_dev, os.stat(path).st_ino)')], "S69"),
    ("R14 形状审计不查内容根与依赖缓存重名", RUNNER, [('    check_package_roots(caches)\n', "")], "S70"),
    ("R14 环境审计不复查依赖缓存", RUNNER, [('    check_package_roots(ctx.package_caches)\n', "")], "U11"),
    ("R14 环境审计优先依赖缓存", RUNNER,
     [('    search.extend(package_cache_search(ctx))',
       '    search[:0] = package_cache_search(ctx)')], "U11"),
    ("R14 不查候选门禁树形状", RUNNER, [('for rel, mode, kind, _ in files if not trusted_file(rel, mode, kind)',
                                      "for rel, mode, kind, _ in files if False")], "S71"),
    ("R14 候选门禁树不查单文件上限", RUNNER, [('if sizes[oid] > MAX_BLOB_BYTES:', "if False:")], "S71"),
    ("R14 候选门禁树不查累计上限", RUNNER,
     [('    total = content_bytes + sum(sizes[oid] for _, _, _, oid in files)\n    if total > MAX_FETCH_BYTES:',
       '    total = content_bytes + sum(sizes[oid] for _, _, _, oid in files)\n    if False:')], "S71"),
    ("R14 深层数组递归检查代理项", RUNNER,
     [('def no_surrogates(value):\n    stack = [value]',
       'def no_surrogates(value):\n    if isinstance(value, list):\n'
       '        return all(no_surrogates(v) for v in value)\n    stack = [value]')], "U12"),
    ("R14 创建子进程时不延迟取消", RUNNER, [('    if STATE["spawning"]:', "    if False:")], "U13"),
    ("R15 取料不查单段 255 字节上限", RUNNER,
     [("len(seg) <= MAX_SEGMENT_BYTES and len(seg) <= name_max", "len(seg) <= name_max")], "S72"),
    ("R15 取料不查全长 1024 字节上限", RUNNER,
     [("len(path) <= MAX_REL_PATH_BYTES and ", "")], "S72"),
    ("R15 取料不查实际目标 PC_PATH_MAX", RUNNER,
     [("len(target) < path_max and", "True and")], "S72"),
    ("R15 取料不查实际目标 PC_NAME_MAX", RUNNER,
     [(" and len(seg) <= name_max", "")], "S72"),
    ("R15 环境层不立即拒绝非法锁行", RUNNER,
     [('                raise Fault("AUDITOR_OUTPUT", "env", "锁行无法解读")', '                continue')], "U14"),
    ("R15 环境层不拒绝重复声明", RUNNER, [("if name in locks:", "if False:")], "U14"),
    ("R15 环境层不限制锁条数", RUNNER, [("if len(locks) >= ENV_MAX_LOCK_ROWS:", "if False:")], "U14"),
    ("R15 环境层不限制诊断字节", RUNNER, [("if self.red_bytes > ENV_MAX_RED_BYTES:", "if False:")], "U14"),
    ("R15 环境层保留原始声明而不是摘要", RUNNER,
     [('locks[name] = (mod, hashlib.sha256(payload).hexdigest())', 'locks[name] = (mod, row[3])')], "U14"),
    ("R15 prlimit 未交接或 exec 失败仍按构建退出码判定", RUNNER, [('if ack != b"P":', "if False:")], "S57"),
    ("R15 启动回执描述符未设 FD_CLOEXEC", RUNNER, [('os.set_inheritable(fd, False)', 'os.set_inheritable(fd, True)')],
     "S57"),
    ("R16 ChanExplore glob 漏掉根模块", "lakefile.toml",
     [('globs = ["ChanExplore.*"]', 'globs = ["ChanExplore.+"]')], "S74"),
    ("R16 第 6 步在辅助器源码里内嵌展开路径", RUNNER,
     [('    mounts = [("mnt-tmp",', '    config += "FILES = %r\\n" % [p + m + s for m in layout[0] '
       'for p, suffixes in ARTIFACT_SUFFIXES for s in suffixes]\n    mounts = [("mnt-tmp",')], "S74"),
    ("R16 第 6 步不在启动前限制模块数", RUNNER,
     [("if len(ctx.modules) > BUILD_LAKE_MAX_INODES:", "if False:")], "S75"),
    ("R16 产物后缀允许多余的点", RUNNER,
     [('return bool(dot) and stem in mod_paths and dot + tail in suffixes\n    return False\n\n\ndef artifact_reds',
       'return bool(dot) and stem in mod_paths and any((dot + tail).endswith(s) for s in suffixes)\n'
       '    return False\n\n\ndef artifact_reds')], "U15"),
    ("R16 不限制候选锁条目数", RUNNER,
     [("if len(expect) > ENV_MAX_LOCK_ROWS:", "if False:")], "S76"),
    ("R16 环境诊断不限制条数", RUNNER,
     [("if self.reds > ENV_MAX_REDS:", "if False:")], "S77"),
    ("R16 锁差异不计入诊断预算", RUNNER,
     [('budget.red(reds, (code, obj, header_fragment(detail)))', 'reds.append((code, obj, header_fragment(detail)))')],
     "S77"),
    ("R16 审计发现与锁差异各用一份预算", RUNNER,
     [('compare_lock(expect, locks, budget)', 'compare_lock(expect, locks, EnvBudget())')], "S77"),
    ("R16 锁差异只限字节、不先截断对象", RUNNER,
     [('obj = header_fragment(prefix + header_fragment(name))', 'obj = prefix + name')], "U16"),
    ("R17 不比对缓存 HEAD 与 rev", RUNNER, [('if head.removesuffix(b"\\n").lower() != rev:', 'if False:')], "S78a"),
    ("R19 第 5 步不核验 Lake trace", RUNNER,
     [("verified = verify_shape_cache(ctx, libraries, remaining)", "verified = {}")], "S82a"),
    ("R19 不拒绝依赖工作树脏文件", RUNNER,
     [('            stats[name] = check_package_blob(path, name, mode, oid)\n',
       '            stats[name] = os.lstat(os.path.join(os.fsencode(path), name))\n'),
      ('    if changes:\n        raise Fault("PACKAGES"', '    if False:\n        raise Fault("PACKAGES"')], "S82b"),
    ("R19 只查 Lake trace，不核验 .olean 头", RUNNER,
     [('check_olean_header(real, ctx.toolchain_version.encode("ascii"), githash)', 'pass')], "S82c"),
    ("R19 每组重复做 Lake 核验", RUNNER,
     [("    verified = verify_shape_cache(ctx, libraries, remaining)\n", "    verified = {}\n"),
      ("    for i, (libs, paths) in enumerate(sorted(groups.items())):\n",
       "    for i, (libs, paths) in enumerate(sorted(groups.items())):\n"
       "        verified.update(verify_shape_cache(ctx, libs, remaining))\n")], "S82d"),
    ("R19 将覆盖后的包根加回 Lean 源码搜索路径", RUNNER,
     [("    return list(dict.fromkeys(src_dir(package_src, lib) for lib in libs)) if libs else [package_src]",
       "    return [path, package_src, *(src_dir(package_src, lib) for lib in libs)]")], "S83"),
    ("R19 允许包内绝对符号链接", RUNNER,
     [('    if os.path.isabs(target):\n        raise Fault("PACKAGES", path, "依赖包不允许绝对符号链接")',
       '    pass')], "S84"),
    ("R20 不拦 Git 稀疏与隐藏索引标记", RUNNER,
     [('if entries and (not entries.endswith(b"\\0") or', 'if False and (not entries.endswith(b"\\0") or')], "S85"),
    ("R20 不核对索引与 HEAD 一致", RUNNER, [('    if staged:\n', '    if False:\n')], "S85"),
    ("R20 形状加载仍使用默认目录", RUNNER,
     [('    env = {"LEAN_PATH": ":".join(package_cache_search(ctx)), "LEAN_SYSROOT": ctx.prefix}',
       '    env = {"LEAN_PATH": ":".join(os.path.join(PACKAGE_MOUNT_ROOT, n, ".lake", "build", "lib", "lean")\n'
       '                                for n in ctx.manifest_packages), "LEAN_SYSROOT": ctx.prefix}')], "S86"),
    ("R20 Lake query 不分批", RUNNER,
     [('for batch in lake_query_batches(targets, LAKE_QUERY_ARG_BYTES):', 'for batch in [list(targets)]:')], "S87"),
    ("R20 Lake query 每批重置时限", RUNNER,
     [('shape_cache_lake(ctx, ["query", *batch], remaining)',
       'shape_cache_lake(ctx, ["query", *batch], lambda: TIMEOUT["shape"])')], "S87"),
    ("R20 Lake query 不检查路径行数", RUNNER,
     [('if output[-1] != b"" or len(output) != len(batch) + 1:', 'if False:')], "S87"),
    ("R20 Lake query 不核对实际 .olean", RUNNER,
     [('if real != targets[target]:', 'if False:')], "S87"),
    ("R20 查询参数按字符计、不含 NUL 和指针", RUNNER,
     [('len(target.encode("utf-8")) + 1 + struct.calcsize("P")', 'len(target)')], "U18"),
    ("R20 接受超出预算的单目标", RUNNER, [('if cost > limit:', 'if False:')], "U18"),
    ("R20 Lake 搜索缓存路径可用未钉选包", RUNNER,
     [('and name in ctx.manifest_packages and sep and rel', 'and sep and rel')], "U19"),
    ("R17 不核验本地依赖 Git 工作树", RUNNER,
     [("    if (len(paths) != 3 or paths[:2]", "    if False and (len(paths) != 3 or paths[:2]")], "S78b"),
    ("R17 不要求 Git 依赖类型及有效版本", RUNNER,
     [('if not valid_git_pin(item.get("type"), rev):', 'if False:'),
      ('(rev.lower().encode("ascii"), item.get("subDir"), config, url)',
       '(str(rev).lower().encode("ascii"), item.get("subDir"), config, url)')], "S78c"),
    ("R17 不查 subDir 中的符号链接", RUNNER, [('if no_links:', 'if False:')], "S78d"),
    ("R17 TOML 依赖只查包根", RUNNER,
     [('return list(dict.fromkeys(src_dir(package_src, lib) for lib in libs)) if libs else [package_src]', "return [path]")], "S79a"),
    ("R17 TOML 源码路径可解析到包外", RUNNER,
     [('if not inside(real, root) or bad_search_path(real):', 'if bad_search_path(real):')], "S79b"),
    ("R17 Lean 依赖只查包根", RUNNER, [("if not link:  # 包内别名的实际目录会遍历，不沿链接递归。",
                                      "if False:")], "S80a"),
    ("R17 找不到 Lean 库根仍判候选红", SHAPE,
     [("\n  if !knownRoot then", "\n  if false then")], "S80b"),
    ("R17 Lean 源码树允许逃逸的符号链接", RUNNER,
     [('if not inside(real, package) or {".lake", ".git"}.intersection(',
       'if {".lake", ".git"}.intersection(')], "S80c"),
    ("R17 只查源码路径，不核对物化产物路径", RUNNER,
     [('if overflow := artifact_path_overflow(rel, audited_root, limits):', 'if False:')], "S81"),
    ("R17 弱化只要有断言失败就忽略测试设施异常", SELFTEST_SOURCE,
     [('    if any(line.startswith("异常\\t") for line in out_lines + err_lines) or any(\n'
       '            line == "Traceback (most recent call last):" for line in err_lines):\n'
       '        return []', '    if False:\n        return []')], "U17"),
    ("R17 弱化认可非目标用例的断言失败", SELFTEST_SOURCE,
     [(' and cid in ' + 'targets', '')], "U17"),
    ("R21 第 2 步还执行会触发 clean 过滤器的 Git status", RUNNER,
     [('    if changes:\n        raise Fault("PACKAGES", path, "依赖包 Git 工作树在 .lake 之外有未跟踪文件")',
       '    inspect(b"status", b"--porcelain", b"--", b".", b":!.lake")\n'
       '    if changes:\n        raise Fault("PACKAGES", path, "依赖包 Git 工作树在 .lake 之外有未跟踪文件")')], "S88"),
    ("R21 不核对 Git 文件可执行位", RUNNER,
     [('if bool(st.st_mode & stat.S_IXUSR) != (mode == b"100755"):', 'if False:')], "S88"),
    ("R21 信任 Git 的 info/exclude 和 core.excludesFile", RUNNER,
     [('b"--others", b"--exclude-per-directory=.gitignore",', 'b"--others", b"--exclude-standard",')], "S88"),
    ("R21 允许未跟踪的 .gitignore 隐藏自己", RUNNER,
     [('for rel in ignores if rel not in tracked', 'for rel in [] if rel not in tracked')], "S88"),
    ("R21 放行 Git 不枚举的管道或套接字", RUNNER,
     [('elif not entry.is_file(follow_symlinks=False):\n                    raise Fault("PACKAGES",',
       'elif False:\n                    raise Fault("PACKAGES",')], "S88"),
    ("R21 放行外部 Git 对象库引用", RUNNER,
     [('if os.path.lexists(os.path.join(gitdir, name)):', 'if False:')], "S88"),
    ("R21 第 5、6、7 步暴露整个依赖根", RUNNER,
     [('def package_binds(ctx, mount_root):\n', 'def package_binds(ctx, mount_root):\n'
       '    return [("--ro-bind", ctx.packages, mount_root)]\n')], "S89"),
    ("R21 复用宿主 Git 配置与元数据", RUNNER,
     [('binds.append(("--ro-bind", stub, mount + "/.git"))',
       'binds.append(("--ro-bind", os.path.join(host, ".git"), mount + "/.git"))')], "S89"),
    ("R21 清单 URL 可以插入控制字符", RUNNER,
     [(' or any(unicodedata.category(c) == "Cc" for c in url)', '')], "S89"),
    ("R21 运行器不取依赖共享锁", RUNNER,
     [('        fcntl.flock(root, fcntl.LOCK_SH | fcntl.LOCK_NB)\n', '')], "S90"),
    ("R21 不核对缓存 SHA-256", RUNNER,
     [('digest = hasher.digest()', 'digest = b""')], "S90"),
    ("R21 不比对打开的包目录与当前目录 inode", RUNNER,
     [(' or (current.st_dev, current.st_ino) != (pinned.st_dev, pinned.st_ino)', '')], "S90"),
    ("R21 形状审计结束不复核缓存", RUNNER,
     [('    check_package_snapshot(ctx, remaining)\n    ctx.certificate =', '    ctx.certificate =')], "S90"),
    ("R21 构建完成不复核缓存", RUNNER,
     [('    finally:\n        check_package_snapshot(ctx, remaining)\n        remaining()\n    if p.returncode == 120:',
       '    finally:\n        pass\n    if p.returncode == 120:')], "S90"),
    ("R21 环境审计完成不复核缓存", RUNNER,
     [('    finally:\n        check_package_snapshot(ctx, remaining)\n        remaining()\n    return findings + compare_lock',
       '    finally:\n        pass\n    return findings + compare_lock')], "S90"),
    ("R21 放行工具链中未核验的外部模块", SHAPE,
     [('  let some entry := verified[lib]?\n'
       '    | throw (IO.userError s!"非工具链模块 {lib} 的缓存未经本轮 Lake 核验：{real}")\n'
       '  unless entry.path == real do\n'
       '    throw (IO.userError s!"非工具链模块 {lib} 的缓存未经本轮 Lake 核验（路径不符）：{real}")\n'
       '  return some entry.files',
       '  return none')], "S91"),
    ("R21 将 verified 当作模块名集合，不比对真实路径", SHAPE,
     [('  unless entry.path == real do', '  unless true do')], "S91"),
    ("R21 已核验模块从搜索路径消失后继续查源码", SHAPE,
     [('if verified.contains lib then', 'if false then')], "S91"),
    ("R21 不跟随包内合法的缓存目录符号链接", RUNNER,
     [('                if entry.is_dir():\n                    stack.append(target)',
       '                if entry.is_dir(follow_symlinks=False):\n                    stack.append(target)')], "U20"),
    ("R21 遍历目录链接时不记已访 inode", RUNNER,
     [('        if ident in seen:\n', '        if False:\n')], "U20"),
    ("R21 精化复核仍使用默认缓存布局", SELFTEST_SOURCE,
     [('    libs = runner["package_cache_search"](ctx)\n',
       '    libs = [os.path.join(runner["PACKAGE_MOUNT_ROOT"], name, ".lake", "build", "lib", "lean")\n'
       '            for name in ctx.manifest_packages]\n')], "S86"),
    ("R22 不重算清单提交 OID", RUNNER,
     [('    verify(b"commit", rev.encode("ascii"), raw)\n', '')], "S93"),
    ("R22 不重算每棵树的 OID", RUNNER,
     [('    verify(b"tree", oid, raw)\n', '')], "S93"),
    ("R22 仍整棵挂载有忽略项的包工作树", RUNNER,
     [('            if rel in split:\n', '            if False:\n')], "S89"),
    ("R22 不拒绝与系统挂载重叠的依赖目录", RUNNER,
     [('check_package_overlap(ctx, (*SYSTEM_MOUNT_ROOTS, *ctx.repo_paths, ctx.workdir,',
       'check_package_overlap(ctx, (*ctx.repo_paths, ctx.workdir,')], "S94"),
    ("R24 第 3 步探针不拒绝工具链与依赖目录重叠", RUNNER,
     [('ctx.prefix = resolve_toolchain(toolchain, forbidden)',
       'ctx.prefix = resolve_toolchain(toolchain, (*ctx.repo_paths, ctx.workdir, *SANDBOX_RESERVED_PATHS))')],
     "S94,S101"),
    ("R22 只核验直接外部导入的 Lake 路径与快照", RUNNER,
     [('    targets = shape_cache_targets(ctx, modules, remaining)',
       '    targets = {target: path for target, path in shape_cache_targets(ctx, modules, remaining).items()\n'
       '               if target.split("/+")[1].removesuffix(":olean") in modules}')], "S95"),
    ("R22 形状加载前不复核完整闭包", SHAPE,
     [('    let closureResult ← (walkClosure search sysroot (expectVerified verified) libs false\n'
       '      (fun _ _ _ => pure ()) (stage := some getSnap)).toBaseIO',
       '    let closureResult ← (pure () : IO Unit).toBaseIO')], "S95"),
    ("R22 不复核 Lake 返回的原始搜索目录", RUNNER,
     [('    for path, (boundary, expected) in ctx.package_search_dirs.items():',
       '    for path, (boundary, expected) in []:')], "S96"),
    ("R22 Git 查验不信任固定包挂载路径", RUNNER,
     [('b"-c", b"safe.directory=/fm_pkg", ', '')], "S42,S97"),
    ("R22 Lake 子进程不挂载精确的 safe.directory", RUNNER,
     [('        binds.append(("--ro-bind", config, "/tmp/home/.gitconfig"))\n', '')], "S89,S97"),
    ("R22b 省略目录拆分，缺宿主 .hash 时无法注入", RUNNER,
     [('        split_package_ancestors(split, parent)\n', '')], "S98"),
    ("R22b 用宿主脏 .hash 替代合成值", RUNNER,
     [('                binds.append(("--ro-bind", sidecars[rel], dst))',
       '                binds.append(("--ro-bind", src if os.path.lexists(src) else sidecars[rel], dst))')], "S98"),
    ("R22b trace 声明不和真实内容哈希比对", RUNNER,
     [('        if match != b"1":\n', '        if False:\n')], "S98"),
    ("R22b 用宽松 JSON 接受重复的 outputs 键", RUNNER,
     [('            value = strict_json(data, "PACKAGES", trace)', '            value = json.loads(data)')], "S98"),
    ("R22b 错给 Lake .hash 加换行", RUNNER,
     [('        write_files(root, [(filename, expected.encode("ascii"))])',
       '        write_files(root, [(filename, expected.encode("ascii") + b"\\n")])')], "S98"),
    ("R22b .hash 时间戳不追上受跟踪文件", RUNNER,
     [('        os.utime(src, ns=(stamp, stamp))\n', '')], "S98"),
    ("R23 闭包日志绕过写失败登记", RUNNER,
     [('log("shape-closure", f"{len(seen)} 个模块（含工具链），{len(targets)} 个包缓存目标".encode())',
       'emit(2, "LOG", "shape-closure", f"{len(seen)} 个模块（含工具链），{len(targets)} 个包缓存目标")')], "S25b"),
    ("R23 只查缓存链接，不查真实目录设备号", "../scripts/fm_env.sh",
     [("_fm_check_lake_devices && _fm_check_lake_links", "_fm_check_lake_links")], "U21"),
    ("R23 依赖项目误用包根 .lake", RUNNER,
     [('os.path.join(project, ".lake"), path', 'os.path.join(path, ".lake"), path')], "S78d"),
    ("R23 不遮蔽 .lake/packages", RUNNER,
     [('key == b".git" or (rel == cache_rel and key == b"packages")', 'key == b".git"')], "S78d,S89"),
    ("R23 不遮蔽缓存内部任意层的 .git", RUNNER,
     [('key == b".git" or (rel == cache_rel', '(not cache and key == b".git") or (rel == cache_rel')], "S78d,S89"),
    ("R23 核验 .hash 前复制基文件到宿主", RUNNER,
     [('            binds.append(("--ro-bind", src, f"/fm_hash/{i}"))',
       '            shutil.copyfile(src, os.path.join(stage, str(i)))\n'
       '            binds.append(("--ro-bind", os.path.join(stage, str(i)), f"/fm_hash/{i}"))')], "S98"),
    ("R23 不限制待核验 .hash 单文件大小", RUNNER,
     [('if size > PACKAGE_HASH_FILE_BYTES:', 'if False:')], "S99"),
    ("R23 不限制待核验 .hash 的累计大小", RUNNER,
     [('if ctx.package_hash_bytes > PACKAGE_HASH_TOTAL_BYTES:', 'if False:')], "S99"),
    ("R23 每组重复落盘一份完整核验映射", RUNNER,
     [('        ctx.auditor_args = ["--verified", verified_path, *manifest_args(',
       '        group_copy = write_manifest(ctx, f"shape-verified-{i}.json", verified)\n'
       '        ctx.auditor_args = ["--verified", group_copy, *manifest_args(')], "S100"),
    ("R23 分组清单重复携带完整核验映射", RUNNER,
     [('shape_manifest(libs, [(mod, rel) for rel, mod in files.items()]))]',
       '{**shape_manifest(libs, [(mod, rel) for rel, mod in files.items()]), "verified": verified})]')], "S100"),
    ("R24 第 2 步合成 .hash 的探针漏查依赖和工作目录", RUNNER,
     [('pin, (*ctx.repo_paths, ctx.packages, ctx.workdir, *SANDBOX_RESERVED_PATHS))',
       'pin, (*ctx.repo_paths, *SANDBOX_RESERVED_PATHS))')], "S101"),
    ("R24 第 3 步探针漏查工作目录", RUNNER,
     [('ctx.prefix = resolve_toolchain(toolchain, forbidden)',
       'ctx.prefix = resolve_toolchain(toolchain, (*ctx.repo_paths, ctx.packages, *SANDBOX_RESERVED_PATHS))')], "S101"),
    ("R24 允许 bin 不在工具链内，或经 bin 间接访问仓库", RUNNER,
     [('if real_bin == real_prefix or not inside(real_bin, real_prefix):', 'if False:'),
      ('overlaps_forbidden(prefix, bin_dir, lean, lake)', 'overlaps_forbidden(prefix, lean, lake)'),
      ('if not all(confined(p) for p in (lean, lake)):', 'if False:'),
      ('trees = [real_bin]', 'trees = []')], "S101"),
    ("R24 允许 bin 实际路径含冒号", RUNNER,
     [('bad_search_path(real_prefix) or bad_search_path(real_bin)', 'bad_search_path(real_prefix)'),
      ("inside(p, real_prefix) and not bad_search_path(p)", "inside(p, real_prefix)"),
      ("if hops > 40 or bad_search_path(target):", "if hops > 40:"),
      ("if bad_search_path(entry.path):", "if False:")], "S101"),
    ("R24 重新挂载宿主 Git 对象库", RUNNER,
     [('        binds.append(("--ro-bind", stub, mount + "/.git"))',
       '        binds.append(("--ro-bind", stub, mount + "/.git"))\n'
       '        binds.append(("--ro-bind", os.path.join(host, ".git", "objects"), mount + "/.git/objects"))')],
     "S102"),
    ("R24 用宿主索引替代独立 Git v2 索引", RUNNER,
     [('        binds.append(("--ro-bind", stub, mount + "/.git"))',
       '        binds.append(("--ro-bind", stub, mount + "/.git"))\n'
       '        binds.append(("--ro-bind", os.path.join(host, ".git", "index"), mount + "/.git/index"))')],
     "S102"),
    ("R24 重建的只读链接不保留 Git 索引有效位", RUNNER,
     [('min(len(name), 0xFFF) | (0x8000 if replayed_link else 0)', 'min(len(name), 0xFFF)')], "S78d"),
    ("R24 直接依赖缓存仍扫描宿主不可见路径", RUNNER,
     [('pkg == name and cache in visible_direct and has_package_file(', 'pkg == name and has_package_file('),
      ('cache, ".olean", boundary=os.path.join(ctx.packages, name), visible=visible)',
       'cache, ".olean", boundary=os.path.join(ctx.packages, name))')], "S103"),
    ("R24 导出递归表外目录", RUNNER,
     [('in walk(fd, descend=allowed_dir):', 'in walk(fd):')], "S104"),
    ("R25 工具链版本探针不核对运行库、头文件和源码目录的真实路径", RUNNER,
     [('            real = confined(path)\n            if real is None or not os.path.isdir(real):',
       '            real = os.path.realpath(path, strict=True)\n            if not os.path.isdir(real):')], "S101"),
    ("R25 工具链版本探针不核对库目录内的共享库和链接", RUNNER,
     [('                        real = confined(entry.path)\n', '                        real = os.path.realpath(entry.path)\n')], "S101"),
    ("R25 允许可见但不属于清单树的缓存 configFile", RUNNER,
     [('    if (resolved != config or tracked_mode(raw) not in (*regular, b"120000") or\n'
       '            tracked_mode(config) not in regular or any(tracked_mode(link) != b"120000" for link, _ in links)):',
       '    if resolved != config:')], "S105"),
    ("R25 mountinfo 不解开挂载路径的八进制转义", RUNNER,
     [('        return os.fsdecode(decoded)\n', '        return os.fsdecode(field)\n')], "U22"),
    ("R25 挂载重叠只比字面路径，不检查同设备来源", RUNNER,
     [('    return any(origin_overlaps(x, y) for x in a for y in b)', '    return False')], "S106,U22"),
    ("R25 不拒绝依赖和工作目录内部的同设备子挂载", RUNNER,
     [('        if point := submount(path, mounts):', '        if False:')], "S106"),
    ("R25 不拒绝工具链内部的同设备子挂载", RUNNER,
     [('if bad_search_path(prefix) or submount(real_prefix, mounts):', 'if bad_search_path(prefix):')], "S106"),
    ("R25 不复核绑定来源身份", RUNNER,
     [('if pinned.setdefault(path, identity) != identity:', 'if False:')], "S106"),
    ("R25 缓存文件读取期间不检查截止时间", RUNNER,
     [('                if remaining is not None:\n                    remaining()\n                chunk = stream.read(BLOB_CHUNK_BYTES)',
       '                chunk = stream.read(BLOB_CHUNK_BYTES)')], "S107"),
    ("R25 形状最后一次复核完成后不检查截止时间", RUNNER,
     [('    remaining()\n    return reds, detail', '    return reds, detail')], "S107"),
    ("R25 构建后的快照复核不接收步骤截止时间", RUNNER,
     [('    finally:\n        check_package_snapshot(ctx, remaining)\n        remaining()\n    if p.returncode == 120:',
       '    finally:\n        check_package_snapshot(ctx)\n    if p.returncode == 120:')], "S107"),
    ("R25 环境审计后的快照复核不接收步骤截止时间", RUNNER,
     [('    finally:\n        check_package_snapshot(ctx, remaining)\n        remaining()\n    return findings + compare_lock',
       '    finally:\n        check_package_snapshot(ctx)\n    return findings + compare_lock')], "S107"),
    ("R25 fm_env 回归省略可写工作区夹具", "../tests/test_fm_env.sh",
     [('for variant in readonly-fm readonly-tmp dangling-fm absent-fm writable-fm;',
       'for variant in readonly-fm readonly-tmp dangling-fm;')], "U21"),
    ("R26 省略递归绑定源的子挂载核对", RUNNER,
     [('for point in visible_submounts(real, host):', 'for point in ():')], "U23"),
    ("R26 工作目录只按字面比较，不使用挂载来源", RUNNER,
     [('check_workdir_overlap(ctx.workdir, workdir_protected, host_mounts("WORKDIR", ctx.workdir))',
       'check_workdir_overlap(ctx.workdir, workdir_protected, [])')], "U24"),
    ("R26 工具链遗漏编译与链接工具", RUNNER, [('trees = [real_bin]', 'trees = []')], "S101"),
    ("R26 受信审计项目失去沙箱内唯一的写入目录", RUNNER,
     [('binds = [("--bind", pkg, pkg)]', 'binds = [("--ro-bind", pkg, pkg)]')], "S108"),
    ("R26 fm_env 跳过只读 tmp 夹具", "../tests/test_fm_env.sh",
     [('for variant in readonly-fm readonly-tmp dangling-fm absent-fm writable-fm;',
       'for variant in readonly-fm dangling-fm absent-fm writable-fm;')], "U21"),
    ("R27 mountinfo 按所有空白拆分路径", RUNNER,
     [('# 内核用 ASCII 空格分隔；路径内的 CR、VT、FF 不转义。\n        fields = line.split(b" ")',
       '# 内核用 ASCII 空格分隔；路径内的 CR、VT、FF 不转义。\n        fields = line.split()')], "U22"),
    ("R27 挂载重叠忽略受保护树的可见子挂载来源", RUNNER,
     [('points = (path, *visible_submounts(path, mounts))', 'points = (path,)')], "U22,U23,U24"),
    ("R27 递归子挂载不核验来源白名单", RUNNER,
     [('if not allowed_submount_origin(point, system_roots, system_origins, slash_origin, hidden_origins, host):',
       'if False:')], "U23"),
    ("R27 不保留沙箱内部挂载目的地", RUNNER,
     [('SANDBOX_RESERVED_PATHS = (PACKAGE_MOUNT_ROOT, PACKAGE_GIT_ROOT, "/fm_package_git", "/fm_hash", CACHE_PROJECT,\n'
       '                          "/fm_step6_mods.txt", "/fm_step6_dirs.txt", "/fm_step6.py", "/fm_step6_exec.py",\n'
       '                          "/tmp/home", *MODULE_MASK_PATHS)', 'SANDBOX_RESERVED_PATHS = ()')], "S101,U24"),
    ("R28 显式系统源未经白名单检查就建立信任", RUNNER,
     [('if not allowed_system_source(origin, system_roots, slash_origin, hidden_origins, host):',
       'if False:')], "U23"),
    ("R28 缓存内链接可以指向非普通文件", "../scripts/fm_env.sh",
     [('      if [ ! -f "$link" ]; then', '      if false; then')], "U21"),
    ("R28 第 6 步探针按所有空白拆分 mountinfo", RUNNER,
     [('            fields = line.split(b" ")\n', '            fields = line.split()\n')], "U22"),
    ("R28 第 6 步写回时不检查块级截止时间", RUNNER,
     [('                    if remaining is not None:\n                        remaining()\n'
       '                    view = view[os.write(fd, view[:BLOB_CHUNK_BYTES]):]',
       '                    view = view[os.write(fd, view[:BLOB_CHUNK_BYTES]):]')], "S107"),
    ("R29 工具链挂载清单纳入安装根", RUNNER,
     [('    return [("--ro-bind", path, path) for path in (*required, *filter(os.path.lexists, optional))]',
       '    return [("--ro-bind", prefix, prefix)]')], "U25"),
    ("R29 构建磁盘分类只使用退出时的用量", RUNNER,
     [('    return near or reported', '    return watch(fd)')], "S109"),
]


def mutants(packages, jobs, cases_filter=None):
    """逐一改弱，并在同一组相关用例上核对对照版全过、弱化版失败。"""
    chosen = set(cases_filter or ())
    selected = [m for m in MUTANTS if cases_filter is None or set(m[3].split(",")) & chosen]
    if not selected:
        os.write(2, "没有与 --cases 匹配的弱化项\n".encode())
        return 2
    control_cases = (None if cases_filter is None else
                     ",".join(dict.fromkeys(c for m in selected for c in m[3].split(","))))
    top = tempfile.mkdtemp(prefix="fm-runner-mutants-", dir=os.environ["TMPDIR"])
    ok = True
    try:
        def copy(tag):
            root = os.path.join(top, tag, "formal_math")
            for rel in (*CONFIG_NAMES, "statement-lock.json", "Chan.lean", "Chan/Smoke.lean", "ChanTest/Probe.lean",
                        "ChanDyn/BuildAnchor.lean", "ChanChallenge/BuildAnchor.lean", "ChanExplore/BuildAnchor.lean",
                        "ChanExplore.lean"):
                os.makedirs(os.path.dirname(os.path.join(root, rel)), exist_ok=True)
                shutil.copy2(os.path.join(FM, rel), os.path.join(root, rel))
            for rel in ("scripts/fm_env.sh", "tests/test_fm_env.sh"):
                dst = os.path.join(root, "..", rel)
                os.makedirs(os.path.dirname(dst), exist_ok=True)
                shutil.copy2(os.path.join(os.path.dirname(FM), rel), dst)
            for sub in ("runner", "precheck", "auditor") + SKELETON_FIXTURES:
                shutil.copytree(os.path.join(VERIFICATION, sub), os.path.join(root, "verification", sub),
                                ignore=shutil.ignore_patterns(".lake", "__pycache__"))
            return root

        def run_copy(root, cases):
            p = subprocess.run([sys.executable, "-I", os.path.join(root, "verification", "runner", "selftest.py"),
                                "--packages", packages, "--skip-corpus", "--jobs", str(jobs),
                                *(["--cases", cases] if cases else [])], capture_output=True)
            return p.returncode, p.stdout.decode(errors="replace"), p.stderr.decode(errors="replace")

        began = time.monotonic()
        rc, out, err = run_copy(copy("control"), control_cases)
        total = re.findall(r"自测：(\d+)/(\d+)", out)
        good = rc == 0
        os.write(1, ("%s\t对照（未改弱）\t%s %s\t%.0fs\n" %
                     ("通过" if good else "失败", control_cases or "骨架全量", total, time.monotonic() - began)).encode())
        if not good:
            os.write(2, (out + err).encode())
            return 1
        for i, (label, rel, edits, cases) in enumerate(selected):
            root = copy("m%02d" % i)
            path = os.path.join(root, rel)
            text = open(path, encoding="utf-8").read()
            for old, new in edits:
                if text.count(old) != 1:
                    os.write(1, ("失败\t%s\t改弱点出现 %d 次\n" % (label, text.count(old))).encode())
                    ok = False
                    break
                text = text.replace(old, new)
            else:
                with open(path, "w", encoding="utf-8") as f:
                    f.write(text)
                began = time.monotonic()
                rc, out, err = run_copy(root, cases)
                failed = mutant_failures(rc, out, err, cases)
                good = bool(failed)
                if not good:
                    os.write(2, (out[-3000:] + err[-3000:]).encode())
                os.write(1, ("%s\t%s\t用例 %s\t%.0fs\t抓到：%s\n" % ("通过" if good else "失败", label, cases,
                                                                time.monotonic() - began, "；".join(failed) or "—"))
                         .encode())
                ok = ok and good
            rmtree(os.path.join(top, "m%02d" % i))
        os.write(1, ("弱化自测：%s（%d 种弱化）\n" % ("全部被抓到" if ok else "有弱化没被抓到", len(selected))).encode())
        return 0 if ok else 1
    finally:
        rmtree(top)


def main(argv):
    args, packages, jobs, only, cases_filter = list(argv), None, 1, None, None
    skip_corpus = discover = mutate = False
    while args:
        a = args.pop(0)
        if a == "--packages" and args:
            packages = os.path.realpath(args.pop(0))
        elif a == "--jobs" and args and args[0].isdigit() and int(args[0]) > 0:
            jobs = int(args.pop(0))
        elif a == "--only" and args:
            only = args.pop(0)
        elif a == "--cases" and args:
            cases_filter = (cases_filter or []) + args.pop(0).split(",")
        elif a == "--skip-corpus":
            skip_corpus = True
        elif a == "--discover":
            discover = True
        elif a == "--mutants":
            mutate = True
        else:
            os.write(2, ("用法：selftest.py --packages <依赖目录> [--jobs N] [--only 子串] [--cases 编号,…] "
                         "[--skip-corpus] [--discover] [--mutants]\n").encode())
            return 2
    if packages is None or not os.path.isdir(packages) or "TMPDIR" not in os.environ:
        os.write(2, "需要 --packages 与 TMPDIR（先 source scripts/fm_env.sh）\n".encode())
        return 2
    if discover and (skip_corpus or cases_filter is not None or mutate):
        os.write(2, "--discover 不与 --skip-corpus、--cases 或 --mutants 同用\n".encode())
        return 2
    if mutate and cases_filter is None:
        return mutants(packages, jobs)
    tmp = tempfile.mkdtemp(prefix="fm-runner-selftest-", dir=os.environ["TMPDIR"])
    try:
        with open(os.path.join(tmp, "driver.py"), "w") as f:
            f.write(DRIVER)
        s = Suite(tmp, packages)
        catalog, unit_catalog = ([], []) if discover or only is not None and cases_filter is None else (
            skeleton(s), unit(s))
        if cases_filter is not None:
            known = {cid for cid, _ in catalog + unit_catalog}
            unknown = list(dict.fromkeys(cid for cid in cases_filter if not cid or cid not in known))
            if unknown:
                os.write(2, ("--cases 未识别编号：" + ", ".join(ascii(cid) for cid in unknown) + "\n").encode())
                return 2
        if mutate:
            return mutants(packages, jobs, cases_filter)
        cases = [(cid, fn) for cid, fn in catalog if only is None and (cases_filter is None or cid in cases_filter)]
        units = [(cid, fn) for cid, fn in unit_catalog if only is None and (cases_filter is None or cid in cases_filter)]
        if not skip_corpus and cases_filter is None:
            try:
                fixtures = corpus(s, discover, only)
                if fixtures:
                    s.warm = s.warm_auditor()
                    cases += [(fn.__name__, fn) for fn in fixtures]
            except Exception as e:  # noqa: BLE001  发现模式的准备错误也只写 stderr
                if not discover:
                    raise
                os.write(2, ("发现失败，无法准备夹具：%s: %s\n" % (type(e).__name__, e))
                         .encode("utf-8", "backslashreplace"))
                return 1
        if discover and not cases:
            os.write(2, "没有可发现的夹具；请检查 --only 与夹具目录\n".encode())
            return 2
        if (only is not None or cases_filter is not None) and not cases and not units:
            os.write(2, "筛选没有匹配任何自测用例；请检查 --only 或 --cases\n".encode())
            return 2
        began = time.monotonic()
        def guarded(entry):
            cid, test = entry
            return guarded_case(cid, test, 2 if discover else 1)

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            results = list(pool.map(guarded, cases + units))
        if discover:
            failed = results.count(False)
            if failed:
                os.write(2, ("发现失败：%d/%d 个夹具未能观测\n" % (failed, len(results))).encode())
            return 1 if failed else 0
        results, unit_results = results[:len(cases)], results[len(cases):]
        os.write(1, ("自测：%d/%d 通过（%.0fs）\n" % (sum(results), len(results), time.monotonic() - began)).encode())
        os.write(1, ("单元自测：%d/%d 通过\n" % (sum(unit_results), len(unit_results))).encode())
        return 0 if all(results) and all(unit_results) else 1
    finally:
        rmtree(tmp)


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
