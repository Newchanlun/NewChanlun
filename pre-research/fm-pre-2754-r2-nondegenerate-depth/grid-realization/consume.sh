#!/usr/bin/env bash
# 从全新的第三方目录导入。只读试例；原试例旁的任何旧 olean 均不进入搜索。
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
. "$src/toolchain.sh"
test "$#" -eq 1 || { echo '用法：bash consume.sh <独立验例.lean>' >&2; exit 2; }
test -f "$BUILD_DIR/GridConstruct/Realize.olean" && test ! -e "$BUILD_DIR/Realize.olean" || { echo '请先用全新输出目录重建第二版。' >&2; exit 2; }
scratch=$(mktemp -d "${TMPDIR:-/tmp}/grid-v2-consume.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
cp "$1" "$scratch/Consumer.lean"
cd "$scratch"
"$LEAN_BIN" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R "$scratch" Consumer.lean
