#!/usr/bin/env bash
set -euo pipefail

ROOT="/Volumes/AgentStorage/fm/work/fm-pre-2560-land"
FM="$ROOT/checkout/formal_math"
OUT="$ROOT/local-build"
PKGS="/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages"
LEAN_BIN="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"

rm -rf "$OUT"
mkdir -p "$OUT"

LP="$OUT"
for d in "$PKGS"/*/.lake/build/lib/lean; do
  if [ -d "$d" ]; then
    LP="$LP:$d"
  fi
done
export LEAN_PATH="$LP"

compile_mod() {
  local mod="$1"
  local rel="${mod//.//}.lean"
  local olean="$OUT/${mod//.//}.olean"
  mkdir -p "$(dirname "$olean")"
  local t0 t1
  t0=$(python3 -c 'import time; print(time.time())')
  "$LEAN_BIN" \
    -DautoImplicit=false \
    -DrelaxedAutoImplicit=false \
    -Dlinter.unusedVariables=true \
    -DwarningAsError=true \
    -R "$FM" \
    -o "$olean" \
    "$FM/$rel"
  t1=$(python3 -c 'import time; print(time.time())')
  python3 -c "print(f'OK  $mod  ({float($t1)-float($t0):.2f}s)')"
}

# 主干依赖模块
for m in \
  Chan.Defs.Order.Bar \
  Chan.Defs.Order.IntervalAlg \
  Chan.Defs.Path.Symmetry \
  Chan.Defs.Alt.Basic \
  Chan.Defs.Base.Kline \
  Chan.Defs.Base.Fractal \
  Chan.Defs.Base.Pen \
  Chan.Defs.Base.Segment \
  Chan.Proofs.PenBridge \
  Chan.Proofs.PenSublist
do
  compile_mod "$m"
done

# 新增 9 个模块
for m in \
  Chan.Proofs.PenInvariantsBase \
  Chan.Proofs.PenInvariantsOldDecomp \
  Chan.Proofs.PenInvariantsBudget \
  Chan.Proofs.PenInvariantsPolarity \
  Chan.Proofs.PenInvariantsDecomp \
  Chan.Proofs.PenInvariantsState \
  Chan.Proofs.PenInvariantsDual \
  Chan.Proofs.PenInvariantsUniqueness \
  ChanTest.PenInvariantsWitnesses
do
  compile_mod "$m"
done
