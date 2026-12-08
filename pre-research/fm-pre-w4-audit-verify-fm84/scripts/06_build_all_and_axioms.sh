#!/usr/bin/env bash
set -euo pipefail

export PATH="/home/silencehan/.elan/toolchains/leanprover--lean4---v4.36.0/bin:/usr/bin:/bin"
unset LEAN_SYSROOT
cd /var/tmp/fm-pre-w4-audit-verify-fm84/repo/formal_math

MODULES=(
  "Chan.Audit.Math.Fm84B31"
  "Chan.Audit.Math.Fm84B37"
  "Chan.Audit.Math.Fm84EmptyTower"
  "Chan.Audit.Math.Fm84M14"
  "Chan.Audit.Separation.Fm84BasesAndRules"
  "Chan.Audit.Separation.Fm84Pending"
  "Chan.Audit.Separation.Fm84TiedCuts"
)

for mod in "${MODULES[@]}"; do
  echo "=== BUILDING $mod ==="
  lake build --offline --wfail "$mod"
done

echo "=== CHECKING AXIOMS ==="
cat <<'EOF' | lake env lean --stdin
import Chan.Audit.Math.Fm84B31
import Chan.Audit.Math.Fm84B37
import Chan.Audit.Math.Fm84EmptyTower
import Chan.Audit.Math.Fm84M14
import Chan.Audit.Separation.Fm84BasesAndRules
import Chan.Audit.Separation.Fm84Pending
import Chan.Audit.Separation.Fm84TiedCuts

#print axioms Chan.Audit.Math.Fm84EmptyTower.legacyExistenceByEmptyTower
#print axioms Chan.Audit.Math.Fm84EmptyTower.silentExistenceByEmptyTower
#print axioms Chan.Audit.Math.Fm84EmptyTower.emptyTowerCannotSupplyFirstCut

#print axioms Chan.Audit.Math.Fm84M14.twoPricesDifferentSigns
#print axioms Chan.Audit.Math.Fm84M14.proxyOnTwoPrices
#print axioms Chan.Audit.Math.Fm84M14.refutePointwiseSignEquiv

#print axioms Chan.Audit.Math.Fm84B31.strengthenedPullbackClosure
#print axioms Chan.Audit.Math.Fm84B31.pairwiseFiniteSeparation
#print axioms Chan.Audit.Math.Fm84B31.pairwiseUpperSuffixOutside

#print axioms Chan.Audit.Math.Fm84B37.seedCore
#print axioms Chan.Audit.Math.Fm84B37.countBoundary
#print axioms Chan.Audit.Math.Fm84B37.withinNineWindow
#print axioms Chan.Audit.Math.Fm84B37.refuteNoUpgradeBoundary
#print axioms Chan.Audit.Math.Fm84B37.endingGeometryDoesNotSupplyMonitor
#print axioms Chan.Audit.Math.Fm84B37.midpointExitWithoutThird

#print axioms Chan.Audit.Separation.Fm84BasesAndRules.differentBasesDifferentFirstLayer
#print axioms Chan.Audit.Separation.Fm84BasesAndRules.differentBasesDifferentDepth
#print axioms Chan.Audit.Separation.Fm84BasesAndRules.differentRulesDifferentFirstCut

#print axioms Chan.Audit.Separation.Fm84Pending.twoExtensionReads
#print axioms Chan.Audit.Separation.Fm84Pending.exactExtensionImage
#print axioms Chan.Audit.Separation.Fm84Pending.currentReadNotConfirmed
#print axioms Chan.Audit.Separation.Fm84Pending.completedCanonical

#print axioms Chan.Audit.Separation.Fm84TiedCuts.tieRuleInterfaceLaws
#print axioms Chan.Audit.Separation.Fm84TiedCuts.tiedFirstCuts
#print axioms Chan.Audit.Separation.Fm84TiedCuts.existsWithoutCanonicalUnique
EOF
