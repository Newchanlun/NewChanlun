#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
: "${OF1_UNIVERSAL:?请指定通用流模块目录}" "${OF1_STREAM:?请指定固定层流模块目录}" "${MATHLIB_SEARCH_PATH:?请指定同版 Mathlib 的模块路径}" "${LEAN_BIN:?请指定 Lean 4.36.0 可执行文件}" "${BUILD_DIR:?请指定尚不存在的绝对输出目录}"
test -f "$OF1_UNIVERSAL/Universal.olean" && test -f "$OF1_STREAM/Stream.olean" || { echo '缺少匹配的通用流或固定层流模块。' >&2; exit 2; }
mkdir "$BUILD_DIR"; cd "$BUILD_DIR"
export LEAN_PATH="$OF1_UNIVERSAL:$OF1_STREAM:$BUILD_DIR:$MATHLIB_SEARCH_PATH"
"$LEAN_BIN" --version
for m in Reclock Tower Quote Spliced Deadline Examples; do
 "$LEAN_BIN" -j1 -DwarningAsError=true -DautoImplicit=false -R "$src" -o "$BUILD_DIR/$m.olean" "$src/$m.lean"
done
mkdir external; cp "$src/ReadDeadline.lean" external/; cd external
"$LEAN_BIN" -j1 -DwarningAsError=true -DautoImplicit=false ReadDeadline.lean
