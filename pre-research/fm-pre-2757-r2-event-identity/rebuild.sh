#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
: "${CHAN_LIBRARY:?请指定已编项目的模块根目录}" "${LEAN_BIN:?请指定 Lean 4.36.0 的可执行文件}" "${MATHLIB_SEARCH_PATH:?请指定同版 Mathlib 依赖目录列表}" "${BUILD_DIR:?请指定不存在的绝对输出目录}"
test -f "$CHAN_LIBRARY/Chan/Proofs/CanonicalTowerHistory.olean" && test -f "$CHAN_LIBRARY/Chan/Proofs/CenterBasics.olean" || { echo '缺少 CanonicalTowerHistory.olean 或 CenterBasics.olean。' >&2; exit 2; }
mkdir "$BUILD_DIR"; cd "$BUILD_DIR"; mkdir -p Chan/Proofs
# Lean 按根模块查找。同一个 Chan 根内只读映射底座，唯独本次附带的项目模块在此重新出件。
ln -s "$CHAN_LIBRARY/Chan/Defs" Chan/Defs
for f in "$CHAN_LIBRARY"/Chan/Proofs/*; do
  case "${f##*/}" in Fm10bExpandBranch.*) ;; *) ln -s "$f" Chan/Proofs/ ;; esac
done
export LEAN_PATH="$BUILD_DIR:$MATHLIB_SEARCH_PATH"
"$LEAN_BIN" --version
for m in Chan/Proofs/Fm10bExpandBranch Original Local Seed Event Contract Witness; do
  "$LEAN_BIN" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R "$src" -o "$BUILD_DIR/$m.olean" "$src/$m.lean"
done
mkdir external; cp "$src/ReadEventIdentity.lean" external/; cd external
"$LEAN_BIN" -j1 -DwarningAsError=true ReadEventIdentity.lean
