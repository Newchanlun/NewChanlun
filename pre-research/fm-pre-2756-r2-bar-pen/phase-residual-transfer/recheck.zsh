#!/bin/zsh
set -eu
src=${0:A:h}
: "${1:?复算写入一个尚不存在的仓外目录}"
out=${1:A}
if [[ -z "${DEPENDENCY_LEAN_PATH:-}" ]]; then
  source /Volumes/AgentStorage/fm-2756-three-independent-TDRg7U5H/env.zsh
  P=/Volumes/AgentStorage/2756-quiet.xXMHIcml/final-check
  M=/Volumes/AgentStorage/2756-mixed.gSil5PUk/delivery-check
  R=/Volumes/AgentStorage/2756-seg-fsm.oU024Kpk/final-check
  H=/Volumes/AgentStorage/2756-head-independent-PKg39Lv4/build
  T=/Volumes/AgentStorage/fm-2756-three-independent-TDRg7U5H/build
  DEPENDENCY_LEAN_PATH="$P:$M:$R:$H:$T:$CONT_OLEAN_DIR:$SEG_OLEAN_DIR:$WIPE_OLEAN_DIR:$MATHLIB_SEARCH_PATH"
fi
: "${LEAN_BIN:=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}"
mkdir "$out"
export LEAN_PATH="$out:$DEPENDENCY_LEAN_PATH"
cd "$out"
"$LEAN_BIN" --version
for m in CountBase Counter Rigidity Rail Edges Fold Wave Small Evidence Pump PhaseConsumer; do
  cp "$src/$m.lean" .
  print -- "+ $m"
  "$LEAN_BIN" -R "$out" -j1 -M1900 -DwarningAsError=true -o "$m.olean" "$m.lean"
done
