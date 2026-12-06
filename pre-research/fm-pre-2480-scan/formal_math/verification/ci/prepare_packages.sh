#!/usr/bin/env bash
# CI 联网段最后一步：严格按基线提交（main）的 lakefile.toml / lake-manifest.json / lean-toolchain
# 在独立暂存目录下载并解包依赖（Mathlib 缓存），移至只读目录 --out 后删除暂存目录。
# PR 里的任何文件均不参与本步骤。
# 本文件在仓内保持 100644 模式，一律以 `bash prepare_packages.sh ...` 调用。
set -euo pipefail

unset PYTHONPATH PYTHONSTARTUP PYTHONHOME PYTHONUSERBASE

repo=""
base=""
out_dir=""
while [ "$#" -gt 0 ]; do
  case "$1" in
    --repo) repo=${2:?}; shift 2 ;;
    --base) base=${2:?}; shift 2 ;;
    --out) out_dir=${2:?}; shift 2 ;;
    *) echo "prepare_packages.sh: 未知参数: $1" >&2; exit 2 ;;
  esac
done
[ -n "$repo" ] && [ -n "$base" ] && [ -n "$out_dir" ] || {
  echo "用法：bash prepare_packages.sh --repo <仓库> --base <基线提交> --out <依赖输出目录>" >&2
  exit 2
}

here=$(cd -P -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
while [ "$out_dir" != "/" ] && [ "${out_dir%/}" != "$out_dir" ]; do
  out_dir=${out_dir%/}
done
if [ -e "$out_dir" ] || [ -L "$out_dir" ]; then
  echo "prepare_packages.sh: 输出目录已存在，拒绝覆盖: $out_dir" >&2
  exit 2
fi

out_parent=$(dirname -- "$out_dir")
mkdir -p -- "$out_parent"
# 与发布目标同一文件系统；完整校验之后先移入同父目录再冻结权限，最后同父目录重命名发布。
# 跨父目录移动只读目录在 POSIX/Linux 非 root 下需写源目录 `..` 会触发 EACCES；同父目录改名不写 `..`。
stage=$(mktemp -d "$out_parent/fm-dep-stage-XXXXXX")
pub_stage=""
cleanup_tree() {
  local target=$1
  [ -n "$target" ] || return 0
  if [ -e "$target" ] || [ -L "$target" ]; then
    python3 -I - "$target" <<'PY' || true
import os
import shutil
import stat
import sys

def unlock_and_remove(root):
    try:
        st = os.lstat(root)
    except FileNotFoundError:
        return
    if stat.S_ISLNK(st.st_mode) or not stat.S_ISDIR(st.st_mode):
        try:
            os.unlink(root)
        except OSError:
            pass
        return
    stack = [root]
    while stack:
        cur = stack.pop()
        try:
            os.chmod(cur, stat.S_IMODE(os.lstat(cur).st_mode) | 0o700)
            with os.scandir(cur) as it:
                for entry in it:
                    st = entry.stat(follow_symlinks=False)
                    if stat.S_ISDIR(st.st_mode):
                        stack.append(entry.path)
                    elif not stat.S_ISLNK(st.st_mode):
                        try:
                            os.chmod(entry.path, stat.S_IMODE(st.st_mode) | 0o600)
                        except OSError:
                            pass
        except OSError:
            pass
    shutil.rmtree(root, ignore_errors=True)

unlock_and_remove(sys.argv[1])
PY
  fi
}
cleanup() {
  cleanup_tree "$stage"
  cleanup_tree "$pub_stage"
}
trap cleanup EXIT

python3 -I "$here/materialize.py" configs --repo "$repo" --base "$base" --out "$stage" >/dev/null

echo "::group::lake exe cache get (base configs only)"
(cd "$stage" && env -i HOME="$HOME" PATH="$PATH" LANG=C.UTF-8 \
  ELAN_HOME="${ELAN_HOME:-$HOME/.elan}" MATHLIB_CACHE_DIR="$HOME/.cache/mathlib" \
  GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null GIT_TERMINAL_PROMPT=0 \
  lake exe cache get)
echo "::endgroup::"

[ -d "$stage/.lake/packages" ] || {
  echo "prepare_packages.sh: lake exe cache get 未产出 .lake/packages" >&2
  exit 2
}

python3 -I "$here/materialize.py" verify-packages \
  --file "$stage/lake-manifest.json" --packages "$stage/.lake/packages"
# 先移至同父目录再去掉全部写位作为纵深防御，最后同父目录重命名发布（沙箱里再叠加 --ro-bind）。
pub_stage=$(mktemp -d "$out_parent/fm-dep-pub-XXXXXX")
python3 -I - "$stage/.lake/packages" "$pub_stage" "$out_dir" <<'PY'
import os
import stat
import sys

def fail_walk(err):
    raise err

src, pub, dst = sys.argv[1], sys.argv[2], sys.argv[3]
os.rename(src, pub)
for root, dirs, files in os.walk(pub, topdown=False, onerror=fail_walk):
    for name in (*files, *dirs):
        path = os.path.join(root, name)
        st = os.lstat(path)
        if not stat.S_ISLNK(st.st_mode):
            os.chmod(path, stat.S_IMODE(st.st_mode) & ~0o222)
os.chmod(pub, stat.S_IMODE(os.lstat(pub).st_mode) & ~0o222)
if os.path.lexists(dst):
    sys.stderr.write(f"prepare_packages.sh: 输出目录已存在，拒绝覆盖: {dst}\n")
    raise SystemExit(2)
os.rename(pub, dst)
PY
pub_stage=""
du -sh "$out_dir" || true
df -h / || true
