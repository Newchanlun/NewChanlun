#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
: "${CHAN_LIBRARY:?请提供与 1003df70fb 匹配的工程模块}" "${MATHLIB_SEARCH_PATH:?请提供同版 Mathlib 依赖}" "${LEAN_BIN:?请提供 Lean 4.36.0 可执行文件}" "${BUILD_DIR:?请提供尚不存在的绝对输出目录}"
for m in CanonicalTowerHistory CenterBasics AltBasics OrderIntervals Fm10bExpandBranch; do
  test -f "$CHAN_LIBRARY/Chan/Proofs/$m.olean" || { echo "缺少 $m.olean" >&2; exit 2; }
done
mkdir "$BUILD_DIR"; cd "$BUILD_DIR"; mkdir -p Chan/Audit/Separation
ln -s "$CHAN_LIBRARY/Chan/Defs" Chan/Defs; ln -s "$CHAN_LIBRARY/Chan/Proofs" Chan/Proofs
export LEAN_PATH="$BUILD_DIR:$MATHLIB_SEARCH_PATH"
run() { "$LEAN_BIN" -j1 -R "$BUILD_DIR" -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$1.olean" "$1.lean"; }
"$LEAN_BIN" --version
m=Chan/Audit/Separation/Fm60bLegacyTally
cp "$src/WF1R60RevMTally.lean" "$m.lean"; run "$m"
mkdir external
sed '1s/^import WF1R60RevMTally$/import Chan.Audit.Separation.Fm60bLegacyTally/' "$src/Audit.lean" > external/UseTally.lean
(cd external && "$LEAN_BIN" -j1 -DwarningAsError=true UseTally.lean)
if [ -n "${WF1_KERNEL:-}" ]; then
  : "${REPO_DIR:?编译原 Kernel 时请提供含基线 Git 对象的项目检出}"
  mkdir -p Chan/Audit/Cases ChanTest
  f=Chan/Audit/Cases/Fm85AuthorCases
  git -C "$REPO_DIR" show "1003df70fb14f6b63fd1eb06b862ffc1f16fc607:formal_math/$f.lean" > "$f.lean"
  run "$f"
  python3 "$src/kernel-import.py" "$WF1_KERNEL" "$BUILD_DIR/ChanTest/Fm60bKernelCases.lean"
  run ChanTest/Fm60bKernelCases
  echo '原 Kernel 判例已通过正式名导入。'
fi
