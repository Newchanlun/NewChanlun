#!/usr/bin/env bash
# CI 用：在下载 Mathlib 前验证 R21 的宿主沙箱前提。
# 探针失败即红，绝不退回无沙箱运行。
# 本文件在仓内保持 100644 模式（precheck.py 要求），一律以 `bash sandbox_setup.sh` 调用。
set -euo pipefail

if ! command -v bwrap >/dev/null 2>&1; then
  sudo apt-get update -qq
  sudo apt-get install -y -qq bubblewrap
fi

bwrap --version
for f in kernel/apparmor_restrict_unprivileged_userns kernel/unprivileged_userns_clone user/max_user_namespaces; do
  if [ -r "/proc/sys/$f" ]; then
    printf '%s=%s\n' "$f" "$(cat "/proc/sys/$f")"
  fi
done

if [ ! -x /usr/bin/prlimit ] || ! /usr/bin/prlimit --as=4294967296 -- /bin/true; then
  echo "::error::R21 宿主探针失败：/usr/bin/prlimit 无法启动受限进程" >&2
  exit 2
fi
if ! LC_ALL=C /usr/bin/prlimit --as=4294967296 -- git --version | python3 -I -c '
import re, sys
m = re.fullmatch(rb"git version ([0-9]{1,6})\.([0-9]{1,6})\.([0-9]{1,6})(?:[ .-][^\r\n]*)?", sys.stdin.buffer.read().strip())
sys.exit(0 if m and tuple(map(int, m.groups())) >= (2, 30, 0) else 1)
'; then
  echo "::error::R21 宿主探针失败：需要 Git >= 2.30.0" >&2
  exit 2
fi

namespace_probe() {
  /usr/bin/unshare -U -r -m -- /bin/true &&
    /usr/bin/bwrap --ro-bind / / --unshare-all --unshare-user -- /bin/true
}
if ! namespace_probe; then
  if [ "$(cat /proc/sys/kernel/apparmor_restrict_unprivileged_userns 2>/dev/null || echo 0)" = 1 ] &&
     [ "${GITHUB_ACTIONS:-}" = true ] && [ "${RUNNER_ENVIRONMENT:-}" = github-hosted ]; then
    # 只在作业独占的 GitHub 托管 VM 放开 Ubuntu 24.04 的 AppArmor 用户命名空间限制。
    sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0
  fi
  if ! namespace_probe; then
    echo "::error::R21 宿主探针失败：unshare -U -r -m 或 bwrap 用户命名空间不可用" >&2
    exit 2
  fi
fi

probe=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/fm-sandbox-probe-XXXXXX")
trap 'rm -rf -- "$probe"' EXIT
mkdir -- "$probe/mnt"
# 实际加载 classic BPF，并用 R21 同样会拒绝的 memfd_create 验证生效。
python3 -I -c '
import errno, os, struct, sys
nr = {"x86_64": 319, "aarch64": 279}[os.uname().machine]
for row in ((0x20, 0, 0, 0), (0x15, 0, 1, nr), (0x06, 0, 0, 0x50000 | errno.EPERM), (0x06, 0, 0, 0x7fff0000)):
    sys.stdout.buffer.write(struct.pack("=HBBI", *row))
' >"$probe/filter"

if ! FM_SANDBOX_PROBE_SECRET=must-not-leak \
  /usr/bin/prlimit --as=4294967296 -- /usr/bin/unshare -U -r -m --propagation private -- \
  /bin/bash -euc '
    /usr/bin/mount -n -t tmpfs -o size=268435456,nr_inodes=4096,mode=0755,nosuid,nodev tmpfs "$1"
    test "$(stat -f -c %T "$1")" = tmpfs
    exec /usr/bin/bwrap --ro-bind / / --proc /proc --dev /dev --bind "$1" /tmp \
      --clearenv --unshare-all --unshare-user --disable-userns --add-seccomp-fd 3 \
      --die-with-parent --new-session --uid 65534 --gid 65534 --chdir /tmp -- \
      /usr/bin/python3 -I -c "$2"
  ' probe "$probe/mnt" '
import errno, os
vfs = os.statvfs("/tmp")
assert 0 < vfs.f_blocks * vfs.f_frsize <= 268435456 and 0 < vfs.f_files <= 4096, "tmpfs 配额未生效"
assert os.getuid() == os.getgid() == 65534, "沙箱 UID/GID 不符"
assert "FM_SANDBOX_PROBE_SECRET" not in os.environ, "环境变量泄漏"
with open("/proc/net/dev", encoding="ascii") as net:
    assert all(line.split(":")[0].strip() == "lo" for line in net.read().splitlines()[2:]), "沙箱内有非回环接口"
try:
    os.close(os.memfd_create("fm-probe"))
except OSError as exc:
    assert exc.errno == errno.EPERM, "seccomp 未返回 EPERM"
else:
    raise SystemExit("seccomp 未拒绝 memfd_create")
' 3<"$probe/filter"; then
  echo "::error::R21 宿主探针失败：私有 tmpfs、bwrap --disable-userns/--add-seccomp-fd 或断网清环境不满足" >&2
  exit 2
fi

echo "R21 宿主探针通过：Git、prlimit、私有限额 tmpfs、bubblewrap 用户命名空间、seccomp、断网和清环境"
