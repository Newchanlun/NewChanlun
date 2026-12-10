#!/usr/bin/env bash
# 读取已构建的依赖，只在临时目录编译本证据包。
set -euo pipefail
repo=$(cd "${1:?请提供已构建 formal_math 与 formal_lab 的 NewChanlun 检出路径}" && pwd -P)
src=$(cd "$(dirname "$0")" && pwd -P)
math="${FM_MATH_LAKE:-$repo/formal_math/.lake}"
lab="${FM_LAB_LAKE:-$repo/formal_lab/.lake}"
test -f "$math/build/lib/lean/Chan/Proofs/CanonicalTowerExistence.olean" || { echo '请先准备 formal_math 的构建产物。' >&2; exit 2; }
test -f "$lab/build/lib/lean/ChanLab/Proved/Maximality/Defs.olean" || { echo '请先在指定基线构建 ChanLab.Proved.Maximality.Defs。' >&2; exit 2; }
lean=$(cd "$repo/formal_math" && elan which lean)
build=$(mktemp -d "${TMPDIR:-/tmp}/fm-2754-XXXXXX")
trap 'rm -rf -- "$build"' EXIT
deps="$build:$lab/build/lib/lean:$math/build/lib/lean"
for dep in "$math"/packages/*/.lake/build/lib/lean; do
  if [ -d "$dep" ]; then deps="$deps:$dep"; fi
done
export LEAN_PATH="$deps"
check() {
  "$lean" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -R "$src/$1" -o "$build/$2.olean" "$src/$1/$2.lean"
}
check two-lift TwoLift
check max-lift Compare
check canonical-motif Aligned
check canonical-motif Ledgers
check rule-lift Selection
for module in Cell Tile Coarse Row Zig Depth Decimal Realize; do check inflate-depth "$module"; done
