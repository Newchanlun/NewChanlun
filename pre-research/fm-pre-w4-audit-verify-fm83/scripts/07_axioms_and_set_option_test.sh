#!/usr/bin/env bash
set -euo pipefail

WORKDIR="/var/tmp/fm-pre-w4-audit-verify-fm83"
source "${WORKDIR}/repo/scripts/fm_env.sh"
cd "${WORKDIR}/repo/formal_math"

echo "=== 1. Build LiteralRefutations (--wfail) and Fm83NestLiteral (without --wfail for axiom probe) ==="
lake build --wfail Chan.Audit.Math.LiteralRefutations
lake build Chan.Audit.Math.Fm83NestLiteral

echo "=== 2. #print axioms for all public theorems ==="
cat > "${WORKDIR}/probe_axioms.lean" <<'EOF'
import Chan.Audit.Math.Fm83NestLiteral
import Chan.Audit.Math.Fm83Return
import Chan.Audit.Separation.Fm83Consol
import Chan.Audit.Separation.Fm83Nest
import Chan.Audit.Separation.Fm83TrendKind
import Chan.Audit.Separation.Fm83Turn
import Chan.Audit.Separation.Fm83Windows
import Chan.Audit.Math.LiteralRefutations

#print axioms Chan.Audit.Math.Fm83NestLiteral.b20_marketTraceChecks
#print axioms Chan.Audit.Math.Fm83NestLiteral.refute_b20_everyValidNestChainHasAllSameLevelDivProposal
#print axioms Chan.Audit.Math.Fm83Return.b17_trendNeedNotReturn
#print axioms Chan.Audit.Separation.Fm83Consol.b15_singleCenterConsolNotTrend
#print axioms Chan.Audit.Separation.Fm83Consol.b16_samePrefixDifferentConfirmation
#print axioms Chan.Audit.Separation.Fm83Consol.b16_postHocCannotBePrefixSignal
#print axioms Chan.Audit.Separation.Fm83Consol.b16_confirmationUsesOwnReturnGuard
#print axioms Chan.Audit.Separation.Fm83Consol.b17_crossingNeedNotTouch
#print axioms Chan.Audit.Separation.Fm83Nest.b20_mainAndStrictSeparate
#print axioms Chan.Audit.Separation.Fm83TrendKind.b22_formingAndFinishedSeparate
#print axioms Chan.Audit.Separation.Fm83Turn.wit_C3_smallDiv_not_implies_reverseThird
#print axioms Chan.Audit.Separation.Fm83Turn.wit_C3_smallDiv_and_reverseThird_both_true
#print axioms Chan.Audit.Separation.Fm83Turn.wit_C3_reverseThird_not_implies_smallDiv
#print axioms Chan.Audit.Separation.Fm83Turn.b18_finishedTurnWithoutThreeLabels
#print axioms Chan.Audit.Separation.Fm83Turn.b21_smallTriggerWithoutBigDivergence
#print axioms Chan.Audit.Separation.Fm83Turn.b21_bigTurnWithoutSmallTrigger
#print axioms Chan.Audit.Separation.Fm83Windows.b19_twoLegalDecompositions
#print axioms Chan.Audit.Separation.Fm83Windows.b18_independentDivergentExit
#print axioms Chan.Audit.Separation.Fm83Windows.b18_directReversalWithoutIndependentExit
#print axioms Chan.Audit.Math.LiteralRefutations.refute_b23_unconditionalHigherCenterWithoutLivenessLiteral
EOF

lake env lean "${WORKDIR}/probe_axioms.lean"

echo "=== 3. Test deleting set_option lines in each of the 5 files ==="
TEST_FILES=(
  "Chan/Audit/Separation/Fm83Consol.lean:Chan.Audit.Separation.Fm83Consol"
  "Chan/Audit/Separation/Fm83Nest.lean:Chan.Audit.Separation.Fm83Nest"
  "Chan/Audit/Separation/Fm83Turn.lean:Chan.Audit.Separation.Fm83Turn"
  "Chan/Audit/Separation/Fm83Windows.lean:Chan.Audit.Separation.Fm83Windows"
  "Chan/Audit/Math/Fm83NestLiteral.lean:Chan.Audit.Math.Fm83NestLiteral"
)

for item in "${TEST_FILES[@]}"; do
  rel="${item%%:*}"
  mod="${item##*:}"
  echo "--- Testing ${rel} WITHOUT set_option ---"
  grep -v '^set_option ' "${WORKDIR}/drafts/${rel}" > "${rel}"
  if lake build --wfail "${mod}"; then
    echo "RESULT ${rel}: PASS_WITHOUT_SET_OPTION (zero warnings)"
  else
    echo "RESULT ${rel}: FAILED_WITHOUT_SET_OPTION"
  fi
  cp "${WORKDIR}/drafts/${rel}" "${rel}"
done

echo "--- Testing Fm83NestLiteral WITHOUT set_option AND fixing unused hk on L181 ---"
grep -v '^set_option ' "${WORKDIR}/drafts/Chan/Audit/Math/Fm83NestLiteral.lean" \
  | sed 's/else if hk : k = 0 then analyseW1 k h/else if k = 0 then analyseW1 k h/' \
  > "Chan/Audit/Math/Fm83NestLiteral.lean"
if lake build --wfail Chan.Audit.Math.Fm83NestLiteral; then
  echo "RESULT Fm83NestLiteral (no set_option + fix hk): PASS_ZERO_WARNINGS"
else
  echo "RESULT Fm83NestLiteral (no set_option + fix hk): FAILED"
fi
cp "${WORKDIR}/drafts/Chan/Audit/Math/Fm83NestLiteral.lean" "Chan/Audit/Math/Fm83NestLiteral.lean"
