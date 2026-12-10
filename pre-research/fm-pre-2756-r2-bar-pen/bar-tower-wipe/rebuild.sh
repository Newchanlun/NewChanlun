#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
: "${FORMAL_MATH_OLEAN_DIR:?请指定 formal_math 的模块根}" "${FORMAL_LAB_OLEAN_DIR:?请指定 formal_lab 的模块根}" "${MATHLIB_SEARCH_PATH:?请指定同版 Mathlib 的模块路径}" "${LEAN_BIN:?请指定 Lean 4.36.0 可执行文件}" "${BUILD_DIR:?请指定尚不存在的绝对目录}"
test -f "$FORMAL_MATH_OLEAN_DIR/Chan/Proofs/CanonicalTowerExistence.olean" && test -f "$FORMAL_LAB_OLEAN_DIR/ChanLab/Proved/Tower/Prefix.olean" || { echo '须提供对应的 Chan 和 ChanLab 模块根。' >&2; exit 2; }
mkdir "$BUILD_DIR"; cd "$BUILD_DIR"
export LEAN_PATH="$BUILD_DIR:$FORMAL_LAB_OLEAN_DIR:$FORMAL_MATH_OLEAN_DIR:$MATHLIB_SEARCH_PATH"
for module in WF1E61RevDefs BarTower Publication; do
 "$LEAN_BIN" -j1 -R "$src" -DautoImplicit=false -DwarningAsError=true -o "$BUILD_DIR/$module.olean" "$src/$module.lean"
done
