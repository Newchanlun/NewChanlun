#!/bin/zsh
set -eu
src=${0:A:h}
: "${1:?指定尚不存在的仓外输出目录}"
out=${1:A}
if [[ -z "${DEPENDENCY_LEAN_PATH:-}" ]]; then
  source /Volumes/AgentStorage/fm-2756-three-independent-TDRg7U5H/env.zsh
  H=/Volumes/AgentStorage/2756-head-independent-PKg39Lv4/build
  T=/Volumes/AgentStorage/fm-2756-three-independent-TDRg7U5H/build
  DEPENDENCY_LEAN_PATH="$H:$T:$CONT_OLEAN_DIR:$SEG_OLEAN_DIR:$WIPE_OLEAN_DIR:$MATHLIB_SEARCH_PATH"
fi
: "${LEAN_BIN:=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}"
mkdir "$out"
export LEAN_PATH="$out:$DEPENDENCY_LEAN_PATH"
cd "$out"
"$LEAN_BIN" --version
for m in Local Stack Shrink RawClock Paths Belt Readout Threshold Residual Controls Consumer; do
  cp "$src/$m.lean" .
  print -- "+ $m"
  "$LEAN_BIN" -R "$out" -j1 -M2100 -DwarningAsError=true -o "$m.olean" "$m.lean"
done
