#!/usr/bin/env bash
# 只写新的输出目录；给 Realize 使用独立模块名，以免遮蔽上游同名模块。
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
out=${BUILD_DIR:?请提供绝对路径，目录须尚不存在}
: "${BOUNDED_OLEAN_DIR:?请提供有界流模块目录}" "${UNIVERSAL_OLEAN_DIR:?请提供通用流模块目录}" "${FIXED_OLEAN_DIR:?请提供固定层流模块目录}" "${MATHLIB_SEARCH_PATH:?请提供同版 Mathlib 模块路径}" "${LEAN_BIN:?请提供 Lean 4.36.0 可执行文件}"
test -f "$BOUNDED_OLEAN_DIR/Bounded.olean" && test -f "$UNIVERSAL_OLEAN_DIR/Universal.olean" && test -f "$FIXED_OLEAN_DIR/Stream.olean" || { echo '上游模块不齐。' >&2; exit 2; }
mkdir "$out"; mkdir "$out/GridConstruct"
cp "$src/Realize.lean" "$out/GridConstruct/Realize.lean"
export LEAN_PATH="$out:$BOUNDED_OLEAN_DIR:$UNIVERSAL_OLEAN_DIR:$FIXED_OLEAN_DIR:$MATHLIB_SEARCH_PATH"
"$LEAN_BIN" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R "$src" -o "$out/Ranks.olean" "$src/Ranks.lean"
"$LEAN_BIN" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R "$out" -o "$out/GridConstruct/Realize.olean" "$out/GridConstruct/Realize.lean"
printf 'import GridConstruct.Realize\n#print axioms R2.GridRealization.gridRealizes\n' | "$LEAN_BIN" -j1 --stdin
