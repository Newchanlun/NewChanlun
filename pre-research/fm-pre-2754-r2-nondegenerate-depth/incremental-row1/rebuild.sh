#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
: "${ROW0_OLEAN_DIR:?请提供第 0 行输出目录}" "${TICKS_OLEAN_DIR:?请提供逐笔封段输出目录}" "${STREAM_OLEAN_DIR:?请提供固定层流输出目录}" "${MATHLIB_SEARCH_PATH:?请提供同版 Mathlib 的模块路径}" "${LEAN_BIN:?请提供 Lean 4.36.0 可执行文件}" "${BUILD_DIR:?请提供尚不存在的绝对目录}"
test -f "$ROW0_OLEAN_DIR/Events.olean" && test -f "$ROW0_OLEAN_DIR/Chan/Proofs/RealEndpoints.olean" && test -f "$TICKS_OLEAN_DIR/Interface.olean" && test -f "$STREAM_OLEAN_DIR/Stream.olean" || { echo '缺少第 0 行、封段、固定流或真实端点模块。' >&2; exit 2; }
mkdir "$BUILD_DIR"; cd "$BUILD_DIR"
export LEAN_PATH="$ROW0_OLEAN_DIR:$TICKS_OLEAN_DIR:$STREAM_OLEAN_DIR:$BUILD_DIR:$MATHLIB_SEARCH_PATH"
"$LEAN_BIN" --version
for m in CursorLaw Lift Batch Prices Identity Case Joined Long; do
  "$LEAN_BIN" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R "$src" -o "$BUILD_DIR/$m.olean" "$src/$m.lean"
done
mkdir external
cp "$src/ConsumeRow1.lean" external/
cd external
"$LEAN_BIN" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true ConsumeRow1.lean
