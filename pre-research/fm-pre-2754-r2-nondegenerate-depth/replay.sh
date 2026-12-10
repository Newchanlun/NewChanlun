#!/usr/bin/env bash
# 读取已构建的依赖，只在临时目录编译本证据包。
set -euo pipefail
repo=$(cd "${1:?请提供已构建 formal_math 与 formal_lab 的 NewChanlun 检出路径}" && pwd -P)
src=$(cd "$(dirname "$0")" && pwd -P)
math="${FM_MATH_LAKE:-$repo/formal_math/.lake}"
lab="${FM_LAB_LAKE:-$repo/formal_lab/.lake}"
test -f "$math/build/lib/lean/Chan/Proofs/CanonicalTowerExistence.olean" || { echo '请先准备 formal_math 的构建产物。' >&2; exit 2; }
mode=${2:-all}
case "$mode" in all|canonical-depth|stream-depth|universal-stream|incremental-ticks|bounded-stream|grid-depth|incremental-row0|incremental-row1|incremental-tower|grid-realization) ;; *) echo "第二参数可取 canonical-depth、stream-depth、universal-stream、incremental-ticks、bounded-stream、grid-depth、incremental-row0、incremental-row1、incremental-tower 或 grid-realization（省略为全部）。" >&2; exit 2;; esac
if [ "$mode" = all ]; then
test -f "$lab/build/lib/lean/ChanLab/Proved/Maximality/Defs.olean" || { echo '请先在指定基线构建 ChanLab.Proved.Maximality.Defs。' >&2; exit 2; }
fi
lean=$(cd "$repo/formal_math" && elan which lean)
build=$(mktemp -d "${TMPDIR:-/tmp}/fm-2754-XXXXXX")
trap 'rm -rf -- "$build"' EXIT
deps="$lab/build/lib/lean:$math/build/lib/lean"
for dep in "$math"/packages/*/.lake/build/lib/lean; do
  if [ -d "$dep" ]; then deps="$deps:$dep"; fi
done
export LEAN_PATH="$build:$deps"
check() {
  "$lean" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -R "$src/$1" -o "$build/$2.olean" "$src/$1/$2.lean"
}
if [ "$mode" = all ]; then
check two-lift TwoLift
check max-lift Compare
check canonical-motif Aligned
check canonical-motif Ledgers
check rule-lift Selection
for module in Cell Tile Coarse Row Zig Depth Decimal Realize; do check inflate-depth "$module"; done
fi
# 流证书使用同一组规范深度模块；整套重放只编一次。
if [ "$mode" != canonical-depth ]; then
  fixed="$build/stream"
  if { [ "$mode" = universal-stream ] || [ "$mode" = incremental-ticks ] || [ "$mode" = grid-depth ] || [ "$mode" = incremental-row0 ] || [ "$mode" = incremental-row1 ] || [ "$mode" = incremental-tower ]; } && [ -n "${STREAM_OLEAN_DIR:-}" ]; then
    fixed="$STREAM_OLEAN_DIR"
  else
    REPO_DIR="$repo" CHAN_OLEAN_DIR="$math/build/lib/lean" MATHLIB_SEARCH_PATH="$deps" BUILD_DIR="$build/stream" LEAN_BIN="$lean" bash "$src/stream-depth/rebuild.sh"
  fi
  if [ "$mode" = all ] || [ "$mode" = universal-stream ] || [ "$mode" = bounded-stream ] || [ "$mode" = grid-realization ]; then
    STREAM_OLEAN_DIR="$fixed" MATHLIB_SEARCH_PATH="$deps" BUILD_DIR="$build/universal" LEAN_BIN="$lean" bash "$src/universal-stream/rebuild.sh"
  fi
  if [ "$mode" = all ] || [ "$mode" = bounded-stream ] || [ "$mode" = grid-realization ]; then
    FIXED_OLEAN_DIR="$fixed" UNIVERSAL_OLEAN_DIR="$build/universal" MATHLIB_SEARCH_PATH="$deps" BUILD_DIR="$build/bounded" LEAN_BIN="$lean" bash "$src/bounded-stream/rebuild.sh"
  fi
  if [ "$mode" = all ] || [ "$mode" = grid-realization ]; then
    FIXED_OLEAN_DIR="$fixed" UNIVERSAL_OLEAN_DIR="$build/universal" BOUNDED_OLEAN_DIR="$build/bounded" MATHLIB_SEARCH_PATH="$deps" BUILD_DIR="$build/realization" LEAN_BIN="$lean" bash "$src/grid-realization/rebuild.sh"
  fi
  if [ "$mode" = all ] || [ "$mode" = incremental-ticks ] || [ "$mode" = incremental-row0 ] || [ "$mode" = incremental-row1 ] || [ "$mode" = incremental-tower ]; then
    STREAM_OLEAN_DIR="$fixed" MATHLIB_SEARCH_PATH="$deps" BUILD_DIR="$build/incremental" LEAN_BIN="$lean" bash "$src/incremental-ticks/rebuild.sh"
  fi
  if [ "$mode" = all ] || [ "$mode" = incremental-row0 ] || [ "$mode" = incremental-row1 ] || [ "$mode" = incremental-tower ]; then
    TICKS_OLEAN_DIR="$build/incremental" STREAM_OLEAN_DIR="$fixed" REPO_DIR="$repo" MATHLIB_SEARCH_PATH="$deps" BUILD_DIR="$build/row0" LEAN_BIN="$lean" bash "$src/incremental-row0/rebuild.sh"
  fi
  if [ "$mode" = all ] || [ "$mode" = incremental-row1 ] || [ "$mode" = incremental-tower ]; then
    (cd "$build/row0" && LEAN_BIN="$lean" LEAN_PATH="$build/row0:$build/incremental:$fixed:$deps" python3 "$src/incremental-row0/prepare.py" "$repo" Chan.Proofs.RealEndpoints)
    ROW0_OLEAN_DIR="$build/row0" TICKS_OLEAN_DIR="$build/incremental" STREAM_OLEAN_DIR="$fixed" MATHLIB_SEARCH_PATH="$deps" BUILD_DIR="$build/row1" LEAN_BIN="$lean" bash "$src/incremental-row1/rebuild.sh"
  fi
  if [ "$mode" = all ] || [ "$mode" = incremental-tower ]; then
    ROW1_OLEAN_DIR="$build/row1" ROW0_OLEAN_DIR="$build/row0" TICKS_OLEAN_DIR="$build/incremental" STREAM_OLEAN_DIR="$fixed" MATHLIB_SEARCH_PATH="$deps" BUILD_DIR="$build/tower" LEAN_BIN="$lean" bash "$src/incremental-tower/rebuild.sh"
  fi
  if [ "$mode" = all ] || [ "$mode" = grid-depth ]; then
    STREAM_OLEAN_DIR="$fixed" MATHLIB_SEARCH_PATH="$deps" BUILD_DIR="$build/grid" LEAN_BIN="$lean" bash "$src/grid-depth/rebuild.sh"
  fi
  exit 0
fi
# 新母形会导入另一个 Cell/Tile/Depth 等，不能读取旧包输出。
mkdir -p "$build/canonical/ChanLab/Proved/Tower"
export LEAN_PATH="$build/canonical:$deps"
ccheck() {
  "$lean" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -R "$src/canonical-depth" -o "$build/canonical/$1.olean" "$src/canonical-depth/$1.lean"
}
for module in Cell Tile Coarse Row Zig Depth Decimal Realize Shift ScoreShift Stamps ScoreMs CellRank CanonRow Online; do ccheck "$module"; done
for module in Evaluator Prefix; do
  name="ChanLab/Proved/Tower/$module"
  "$lean" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -R "$repo/formal_lab" -o "$build/canonical/$name.olean" "$repo/formal_lab/$name.lean"
done
for module in Published Trigger CanonicalDepth; do ccheck "$module"; done
