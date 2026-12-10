#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
: "${ROW1_OLEAN_DIR:?请指定第 1 行模块目录}" "${ROW0_OLEAN_DIR:?请指定第 0 行模块目录}" "${TICKS_OLEAN_DIR:?请指定逐笔模块目录}" "${STREAM_OLEAN_DIR:?请指定固定层流模块目录}" "${MATHLIB_SEARCH_PATH:?请指定同版依赖}" "${LEAN_BIN:?请指定 Lean 4.36.0 可执行文件}" "${BUILD_DIR:?请指定不存在的绝对输出目录}"
test -f "$ROW1_OLEAN_DIR/Identity.olean" && test -f "$ROW0_OLEAN_DIR/Events.olean" && test -f "$TICKS_OLEAN_DIR/Interface.olean" && test -f "$STREAM_OLEAN_DIR/Stream.olean" || { echo '四项上游须与本包基线匹配。' >&2; exit 2; }
mkdir "$BUILD_DIR"; cd "$BUILD_DIR"
export LEAN_PATH="$ROW1_OLEAN_DIR:$ROW0_OLEAN_DIR:$TICKS_OLEAN_DIR:$STREAM_OLEAN_DIR:$BUILD_DIR:$MATHLIB_SEARCH_PATH"
"$LEAN_BIN" --version
for m in Transducer Cascade Bridge Refinement PricesTower OnlineEvents Consumer; do
  "$LEAN_BIN" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R "$src" -o "$BUILD_DIR/$m.olean" "$src/$m.lean"
done
mkdir external; cp "$src/ReadTower.lean" external/; cd external
"$LEAN_BIN" -j1 -DwarningAsError=true ReadTower.lean
