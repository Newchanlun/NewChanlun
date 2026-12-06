#!/usr/bin/env bash
set -euo pipefail
ROOT="/Volumes/AgentStorage/fm/tmp/fm-pre-2493-dual-audit"
LEAN_SH="$ROOT/scripts/lean.sh"
OUT="$ROOT/build/research-lib/Dual2493"
mkdir -p "$OUT"

MODS=(
  Dual2493/PartADesign.lean
  Dual2493/PartB2InterfaceLaws.lean
  Dual2493/PartB2CanonicalTower.lean
  Dual2493/PartB2History.lean
  Dual2493/PartB1DivFrame.lean
  Dual2493/PartB3ShapeAndNucleation.lean
  Dual2493/PartDWitnesses.lean
  Dual2493/PartB1MarketWitness.lean
)

for f in "${MODS[@]}"; do
  base="$(basename "$f" .lean)"
  echo "[BUILD] Dual2493.$base"
  "$LEAN_SH" research \
    -D autoImplicit=false \
    -D relaxedAutoImplicit=false \
    -D linter.unusedVariables=true \
    -D warningAsError=true \
    -o "$OUT/$base.olean" \
    "$f"
  echo "[OK] Dual2493.$base"
done

echo "[AUDIT] Dual2493.AuditAllAxioms"
"$LEAN_SH" research \
  -D autoImplicit=false \
  -D relaxedAutoImplicit=false \
  Dual2493/AuditAllAxioms.lean > "$ROOT/logs/axioms.log" 2>&1
tail -n 1 "$ROOT/logs/axioms.log"
echo "ALL RESEARCH MODULES AND AXIOM AUDIT PASSED."
