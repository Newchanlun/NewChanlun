#!/usr/bin/env bash
set -euo pipefail

cd /var/tmp/fm-pre-w4-audit-verify-fm82/repo
source scripts/fm_env.sh
cd formal_math

MODULES=(
  Chan.Audit.Separation.Fm82ThirdPoints
  Chan.Audit.Math.Fm82ThirdPointRefutation
  Chan.Audit.Cases.Fm82Lesson54
  Chan.Audit.Separation.Fm82SecondBuy
  Chan.Audit.Separation.Fm82WeakSafety
  Chan.Audit.Separation.Fm82Oscillation
  Chan.Audit.Cases.Fm82BottomThirdSell
)

echo "=== STEP 1: lake build --wfail per module ==="
for m in "${MODULES[@]}"; do
  echo "--- Building $m ---"
  lake build --wfail "$m"
done

echo "=== STEP 2: #print axioms for every theorem ==="
cat > /var/tmp/fm-pre-w4-audit-verify-fm82/check_axioms.lean <<'EOF'
import Chan.Audit.Separation.Fm82ThirdPoints
import Chan.Audit.Math.Fm82ThirdPointRefutation
import Chan.Audit.Cases.Fm82Lesson54
import Chan.Audit.Separation.Fm82SecondBuy
import Chan.Audit.Separation.Fm82WeakSafety
import Chan.Audit.Separation.Fm82Oscillation
import Chan.Audit.Cases.Fm82BottomThirdSell

#print axioms Chan.Audit.Separation.Fm82ThirdPoints.firstShapeDoesNotFallThrough
#print axioms Chan.Audit.Separation.Fm82ThirdPoints.templateAndGeometry
#print axioms Chan.Audit.Separation.Fm82ThirdPoints.fixedPairSeparates
#print axioms Chan.Audit.Separation.Fm82ThirdPoints.destroyedButEntryOutside
#print axioms Chan.Audit.Separation.Fm82ThirdPoints.destroyedButNotListed
#print axioms Chan.Audit.Separation.Fm82ThirdPoints.destroyedButOnlyPseudo
#print axioms Chan.Audit.Math.Fm82ThirdPointRefutation.refuteFixedPairUnderAlternating
#print axioms Chan.Audit.Cases.Fm82Lesson54.counterfactualFourLegSell
#print axioms Chan.Audit.Cases.Fm82Lesson54.equalBoundaryStillOscillates
#print axioms Chan.Audit.Separation.Fm82SecondBuy.v4WeakButV1Rejects
#print axioms Chan.Audit.Separation.Fm82SecondBuy.bothPassWhenLowHolds
#print axioms Chan.Audit.Separation.Fm82WeakSafety.firstBuyAndBreakEvenByFormation
#print axioms Chan.Audit.Separation.Fm82WeakSafety.noStrictProfitByFormation
#print axioms Chan.Audit.Separation.Fm82WeakSafety.noStrictProfitEvenWithoutDeadline
#print axioms Chan.Audit.Separation.Fm82Oscillation.oscillationWithoutAnyClass
#print axioms Chan.Audit.Cases.Fm82BottomThirdSell.thirdSellThenNonBreakingSecondBuy
#print axioms Chan.Audit.Cases.Fm82BottomThirdSell.integerProjectionExact
#print axioms Chan.Audit.Cases.Fm82BottomThirdSell.computedScenarioSeparates
#print axioms Chan.Audit.Cases.Fm82BottomThirdSell.literalSeparationFromHistory
EOF

lake env lean /var/tmp/fm-pre-w4-audit-verify-fm82/check_axioms.lean

echo "=== STEP 3: Static banned-keyword scan ==="
for rel in \
  Chan/Audit/Separation/Fm82ThirdPoints.lean \
  Chan/Audit/Math/Fm82ThirdPointRefutation.lean \
  Chan/Audit/Cases/Fm82Lesson54.lean \
  Chan/Audit/Separation/Fm82SecondBuy.lean \
  Chan/Audit/Separation/Fm82WeakSafety.lean \
  Chan/Audit/Separation/Fm82Oscillation.lean \
  Chan/Audit/Cases/Fm82BottomThirdSell.lean
do
  echo "--- Scanning $rel ---"
  grep -nE '\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|partial|set_option)\b|#eval' "$rel" || echo "CLEAN"
done
