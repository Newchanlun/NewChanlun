#!/usr/bin/env bash
set -euo pipefail
REPO="/var/tmp/fm-pre-w4-cex-fm50/repo"
OUT="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm50"
WORK="/var/tmp/fm-pre-w4-cex-fm50/check"

echo "=== Banned constructs check on Fm50Witnesses.lean ==="
grep -nE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|set_option)\b' "$WORK/Fm50Witnesses.lean" || echo "NONE"

echo "=== Banned constructs check on Fm50Stmts.lean (excluding sorry) ==="
grep -nE '\b(admit|axiom|native_decide|unsafe|implemented_by|set_option)\b' "$WORK/Fm50Stmts.lean" || echo "NONE"

cat "$WORK/Fm50Witnesses.lean" > "$WORK/Fm50WitnessesAxioms.lean"
cat >> "$WORK/Fm50WitnessesAxioms.lean" <<'EOF'

#print axioms ChanTest.LivenessWitnesses.wit_prefixOf_basic
#print axioms ChanTest.LivenessWitnesses.wit_prefixObservable_open_and_complement_fails
#print axioms ChanTest.LivenessWitnesses.wit_prefixObservable_countable_inter_fails
#print axioms ChanTest.LivenessWitnesses.wit_eventuallyStable_not_prefixObservable_and_not_confirmed
#print axioms ChanTest.LivenessWitnesses.wit_confirmed_and_delayedCausal_premises
#print axioms ChanTest.LivenessWitnesses.wit_decompExistsSpec_badNoLawsRule
#print axioms ChanTest.LivenessWitnesses.wit_wsCenter_props
#print axioms ChanTest.LivenessWitnesses.wit_unboundedWeakSafety_without_weakSafety
#print axioms ChanTest.LivenessWitnesses.wit_immediate_registration_premises
#print axioms ChanTest.LivenessWitnesses.wit_carryNine_perLayer_true_uniform_false
#print axioms ChanTest.LivenessWitnesses.wit_carryNine_uniform_bound_one
#print axioms ChanTest.LivenessWitnesses.wit_minThree_tower_premises
EOF

source "$REPO/scripts/fm_env.sh"
cd "$REPO/formal_math"
echo "=== #print axioms ==="
lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false "$WORK/Fm50WitnessesAxioms.lean" 2>&1
