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
if [ -e "$out_dir" ] || [ -L "$out_dir" ]; then
  echo "prepare_packages.sh: 输出目录已存在，拒绝覆盖: $out_dir" >&2
  exit 2
fi

mkdir -p -- "$(dirname -- "$out_dir")"
# 与发布目标同一文件系统；完整校验且冻结之后，才以目录重命名发布。
stage=$(mktemp -d "$(dirname -- "$out_dir")/fm-dep-stage-XXXXXX")
trap 'chmod -R u+w -- "$stage" 2>/dev/null || true; rm -rf -- "$stage"' EXIT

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
# 去掉全部写位作为纵深防御；沙箱里再叠加 --ro-bind。
chmod -R a-w -- "$stage/.lake/packages"
mv -T -- "$stage/.lake/packages" "$out_dir"
du -sh "$out_dir" || true
df -h / || true
