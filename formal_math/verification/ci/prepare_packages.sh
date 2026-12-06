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

env_extra=()
if [ -n "${TMPDIR:-}" ]; then
  env_extra+=(TMPDIR="$TMPDIR")
fi

echo "::group::lake exe cache get (base configs only)"
(cd "$stage" && env -i HOME="$HOME" PATH="$PATH" LANG=C.UTF-8 \
  ELAN_HOME="${ELAN_HOME:-$HOME/.elan}" MATHLIB_CACHE_DIR="$HOME/.cache/mathlib" \
  GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null GIT_TERMINAL_PROMPT=0 \
  ${env_extra[@]+"${env_extra[@]}"} \
  lake exe cache get)
echo "::endgroup::"

[ -d "$stage/.lake/packages" ] || {
  echo "prepare_packages.sh: lake exe cache get 未产出 .lake/packages" >&2
  exit 2
}

# 先核验已下载依赖包与清单 rev 一致，再用 --no-build --no-cache 重放全部已解包 .olean，
# 让 Lake 4.36.0 补齐缺失或非 16 位十六进制的 `.hash` 边车（例如去除前导 0 的 15 字节文件），
# 避免后续只读挂载下 `lake --no-build query` / `lake build` 写 `.hash` 触发 EROFS。
python3 -I "$here/materialize.py" verify-packages \
  --file "$stage/lake-manifest.json" --packages "$stage/.lake/packages" >/dev/null

echo "::group::lake --no-build --no-cache query (prewarm .hash sidecars)"
python3 -I - "$stage" "${ELAN_HOME:-$HOME/.elan}" "${TMPDIR:-}" <<'PY'
import json
import os
import stat
import struct
import subprocess
import sys

def fail_walk(err):
    raise err

stage, elan_home, caller_tmpdir = sys.argv[1], sys.argv[2], sys.argv[3]
manifest_path = os.path.join(stage, "lake-manifest.json")
pkgs_dir = os.path.join(stage, ".lake", "packages")
with open(manifest_path, "rb") as stream:
    manifest = json.load(stream)

targets = []
for entry in manifest.get("packages") or []:
    name = entry["name"]
    lean_lib = os.path.join(pkgs_dir, name, ".lake", "build", "lib", "lean")
    if not os.path.lexists(lean_lib):
        continue
    if os.path.islink(lean_lib) or not os.path.isdir(lean_lib):
        sys.stderr.write(f"prepare_packages.sh: 非法构建目录: {lean_lib}\n")
        raise SystemExit(2)
    for root, dirs, files in os.walk(lean_lib, onerror=fail_walk):
        dirs.sort()
        files.sort()
        for d in dirs:
            dp = os.path.join(root, d)
            if os.path.islink(dp):
                sys.stderr.write(f"prepare_packages.sh: 非法构建子目录链接: {dp}\n")
                raise SystemExit(2)
        for fn in files:
            if not fn.endswith(".olean"):
                continue
            full = os.path.join(root, fn)
            st = os.lstat(full)
            if not stat.S_ISREG(st.st_mode):
                sys.stderr.write(f"prepare_packages.sh: 非普通 .olean 文件: {full}\n")
                raise SystemExit(2)
            rel = os.path.relpath(full, lean_lib)
            mod = rel[:-6].replace(os.sep, ".")
            targets.append(f"@{name}/+{mod}:olean")

targets.sort()
if targets:
    env = {
        "HOME": os.environ.get("HOME", ""),
        "PATH": os.environ.get("PATH", ""),
        "LANG": "C.UTF-8",
        "ELAN_HOME": elan_home,
        "GIT_CONFIG_NOSYSTEM": "1",
        "GIT_CONFIG_GLOBAL": "/dev/null",
        "GIT_TERMINAL_PROMPT": "0",
        "GIT_ALLOW_PROTOCOL": "",
    }
    if caller_tmpdir:
        env["TMPDIR"] = caller_tmpdir
    arg_limit = 131072
    ptr_size = struct.calcsize("P")
    batches = []
    batch, size = [], 0
    for target in targets:
        cost = len(target.encode("utf-8")) + 1 + ptr_size
        if batch and size + cost > arg_limit:
            batches.append(batch)
            batch, size = [], 0
        batch.append(target)
        size += cost
    if batch:
        batches.append(batch)
    for idx, batch in enumerate(batches, 1):
        res = subprocess.run(
            ["lake", "--no-build", "--no-cache", "query", *batch],
            cwd=stage,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        if res.returncode != 0:
            if res.stderr:
                sys.stderr.write(res.stderr)
            if res.stdout:
                sys.stderr.write(res.stdout)
            sys.stderr.write(
                f"prepare_packages.sh: prewarm batch {idx}/{len(batches)} failed (exit {res.returncode})\n"
            )
            raise SystemExit(res.returncode)
        raw_lines = res.stdout.split("\n")
        if raw_lines[-1] != "" or len(raw_lines) != len(batch) + 1:
            sys.stderr.write(
                f"prepare_packages.sh: prewarm batch {idx}/{len(batches)} returned mismatched line count\n"
            )
            raise SystemExit(2)
    sys.stdout.write(
        f"prepare_packages.sh: prewarmed {len(targets)} package module(s) across {len(batches)} batch(es)\n"
    )
PY
echo "::endgroup::"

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
