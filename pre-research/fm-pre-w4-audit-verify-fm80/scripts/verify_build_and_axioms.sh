#!/usr/bin/env bash
set -euo pipefail

REPO="/var/tmp/fm-pre-w4-audit-verify-fm80/repo"
cd "$REPO"
source scripts/fm_env.sh
cd "$REPO/formal_math"

MODULES=(
  "Chan.Audit.Separation.Fm80LevelRules"
  "Chan.Audit.Math.Fm80LevelLiteral"
  "Chan.Audit.Separation.Fm80Decomp"
  "Chan.Audit.Separation.Fm80Base"
  "Chan.Audit.Separation.Fm80Centers"
  "Chan.Audit.Separation.Fm80UpperScan"
  "Chan.Audit.Math.Fm80FixedExpansion"
)

for mod in "${MODULES[@]}"; do
  echo "=== BUILD $mod ==="
  lake build --wfail --offline "$mod"
done

echo "=== PRINT AXIOMS ==="
lake env lean --stdin <<'EOF'
import Chan.Audit.Separation.Fm80LevelRules
import Chan.Audit.Math.Fm80LevelLiteral
import Chan.Audit.Separation.Fm80Decomp
import Chan.Audit.Separation.Fm80Base
import Chan.Audit.Separation.Fm80Centers
import Chan.Audit.Separation.Fm80UpperScan
import Chan.Audit.Math.Fm80FixedExpansion

#print axioms Chan.Audit.Separation.Fm80LevelRules.threeMainlineRules
#print axioms Chan.Audit.Separation.Fm80LevelRules.threeLiteralReadouts
#print axioms Chan.Audit.Math.Fm80LevelLiteral.refuteLiteralLevelAgreement
#print axioms Chan.Audit.Math.Fm80LevelLiteral.literalThreeSeparate
#print axioms Chan.Audit.Separation.Fm80Decomp.sameRawThirdSellSeparates
#print axioms Chan.Audit.Separation.Fm80Base.firstCentersFromOneFeed
#print axioms Chan.Audit.Separation.Fm80Centers.fullHullVsZ
#print axioms Chan.Audit.Separation.Fm80Centers.directionVsParity
#print axioms Chan.Audit.Separation.Fm80UpperScan.oldScannerOutsideCandidates
#print axioms Chan.Audit.Math.Fm80FixedExpansion.fixedWindowsSeparate
#print axioms Chan.Audit.Math.Fm80FixedExpansion.refuteFixedCutEquivalence
EOF
