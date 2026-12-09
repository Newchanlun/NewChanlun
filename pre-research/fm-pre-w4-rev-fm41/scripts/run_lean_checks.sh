#!/usr/bin/env bash
set -euo pipefail

OUT="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm41"
REPO="/var/tmp/fm-pre-w4-rev-fm41/repo/formal_math"

cd "$REPO"
source ../scripts/fm_env.sh

echo "=== 1. Strict typecheck Fm41Stmts.revised.lean ==="
lake env lean \
  -DautoImplicit=false \
  -DrelaxedAutoImplicit=false \
  -Dlinter.unusedVariables=true \
  "$OUT/inputs/Fm41Stmts.revised.lean" \
  > "$OUT/logs/stmts_revised_typecheck.log" 2>&1
echo "stmts_revised_typecheck EXIT=$?"

echo "=== 2. Strict typecheck Fm41Witnesses.revised.lean + #print axioms ==="
TMP_WIT="$OUT/scripts/CheckWitnessAxioms.lean"
cp "$OUT/inputs/Fm41Witnesses.revised.lean" "$TMP_WIT"
cat << 'EOF' >> "$TMP_WIT"

section AxiomCheck
open ChanTest.DivergenceWitnesses
#print axioms wit_divConfirmed_not_prefix_determined
#print axioms wit_sellTrend_divergentExit_and_firstSell
#print axioms wit_fixture_multibar_nondegenerate_and_nested
#print axioms wit_trendEndClassify_nonexhaustive
#print axioms wit_firstPoint_and_confirmedCase_boundaries
#print axioms wit_trendSide_classifyTrend_alignment_and_counterexamples
#print axioms wit_smallToBig_separation_and_premise
#print axioms wit_extreme_force_four_combinations
#print axioms wit_double_divergence_and_third_center_case
#print axioms wit_extremeRef_1101_c4_true_c3_false
#print axioms wit_prefix_and_mirror_premises_satisfiable
end AxiomCheck
EOF

lake env lean \
  -DautoImplicit=false \
  -DrelaxedAutoImplicit=false \
  -Dlinter.unusedVariables=true \
  "$TMP_WIT" \
  > "$OUT/logs/witnesses_revised_axioms.log" 2>&1
echo "witnesses_revised_axioms EXIT=$?"

echo "=== 3. VerifyProofs.lean (independent full proofs + axioms) ==="
lake env lean \
  -DautoImplicit=false \
  -DrelaxedAutoImplicit=false \
  -Dlinter.unusedVariables=true \
  "$OUT/scripts/VerifyProofs.lean" \
  > "$OUT/logs/verify_proofs.log" 2>&1
echo "verify_proofs EXIT=$?"

echo "=== 4. ProbesRev.lean (trivial tactic probes) ==="
lake env lean \
  -DautoImplicit=false \
  -DrelaxedAutoImplicit=false \
  -DmaxErrors=100000 \
  "$OUT/scripts/ProbesRev.lean" \
  > "$OUT/logs/probes_rev.log" 2>&1 || true
echo "probes_rev DONE"
