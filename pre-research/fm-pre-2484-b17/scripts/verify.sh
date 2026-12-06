#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
PKGS="/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages"
LEAN="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
FM_SRC="${1:-/Volumes/AgentStorage/fm/tmp/work-2484-b17/repo/formal_math}"
WORK="${2:-$ROOT/build/verify_work}"

mkdir -p "$WORK/base" "$WORK/out/Chan/Proofs" "$WORK/tmp"
python3 "$ROOT/scripts/build_deps.py" "$FM_SRC" "$WORK/base" "$WORK/tmp" \
  Chan.Hypotheses.Dynamics Chan.Defs.Dynamics.Divergence Chan.Defs.Level.SameLevel Chan.Defs.Level.NoCap

rm -rf "$WORK/out"
cp -R "$WORK/base" "$WORK/out"
mkdir -p "$WORK/out/Chan/Proofs"

LP="$WORK/out"
for p in "$PKGS"/*/.lake/build/lib/lean; do LP="$LP:$p"; done
export LEAN_PATH="$LP" TMPDIR="$WORK/tmp"

"$LEAN" --threads=2 -DwarningAsError=true -DautoImplicit=false \
  -R "$ROOT/lean" -o "$WORK/out/Chan/Proofs/DynamicsCrossing.olean" \
  "$ROOT/lean/Chan/Proofs/DynamicsCrossing.lean"

"$LEAN" --threads=2 -DwarningAsError=true -DautoImplicit=false \
  -R "$ROOT/lean" -o "$WORK/out/BridgeEvidence.olean" \
  "$ROOT/lean/BridgeEvidence.lean"

"$LEAN" --threads=2 -DwarningAsError=true -DautoImplicit=false \
  -R "$ROOT/lean" "$ROOT/lean/AuditAxioms.lean"
