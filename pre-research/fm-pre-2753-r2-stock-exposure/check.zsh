#!/usr/bin/env zsh
set -euo pipefail
src=${0:A:h}
if (( $# != 1 )); then
  print -u2 '用法：zsh check.zsh /path/to/NewChanlun（含固定 Fin 提交与配套 Mathlib 缓存；详见 结果.md）'
  exit 2
fi
repo=${1:A}
rev=8d1b97f326d97fd262e4ddd0df0f523117616355
if ! git -C "$repo" cat-file -e "$rev^{commit}" 2>/dev/null; then
  print -u2 "缺少固定 Fin 提交：git -C \"$repo\" fetch origin $rev"
  exit 2
fi
if [[ -z ${MATHLIB_SEARCH_PATH:-} ]]; then
  roots=("$repo"/formal_math/.lake/packages/*/.lake/build/lib/lean(N/))
  if (( ${#roots} == 0 )); then
    print -u2 '缺少 Mathlib 构建产物：请先按 结果.md 准备固定版本缓存，或提供 MATHLIB_SEARCH_PATH。'
    exit 2
  fi
  MATHLIB_SEARCH_PATH="${(j.:.)roots}"
fi
typeset -a lean
if [[ -n ${LEAN_BIN:-} ]]; then lean=("$LEAN_BIN"); else lean=(elan run leanprover/lean4:v4.36.0 lean); fi
version=$("${lean[@]}" --version)
[[ "$version" == 'Lean (version 4.36.0,'* ]] || { print -u2 "需要 Lean 4.36.0，当前为 $version"; exit 2; }
work=$(mktemp -d "${TMPDIR:-/tmp}/stock-exposure.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work:$MATHLIB_SEARCH_PATH"
mkdir -p "$work/ChanLab/Proved/"{Fin/Expiry,Signal}
for file in ChanLab/Proved/Signal/AmericanCRR ChanLab/Proved/Fin/Expiry/Renewal; do
  git -C "$repo" show "$rev:formal_lab/$file.lean" > "$work/$file.lean"
  "${lean[@]}" -j1 -R "$work" -o "$work/$file.olean" "$work/$file.lean"
done
print -r -- "$version"
"${lean[@]}" -j1 -DwarningAsError=true "$src/StockExposure.lean"
