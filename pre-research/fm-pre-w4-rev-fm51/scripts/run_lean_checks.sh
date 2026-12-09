#!/usr/bin/env bash
set -euo pipefail

OUT_DIR="/mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm51"

orb -m ubuntu bash -lc "
set -euo pipefail
cd /var/tmp/fm-pre-w4-rev-fm51/repo
source scripts/fm_env.sh
cd formal_math

mkdir -p /var/tmp/fm-pre-w4-rev-fm51/work

# 1. Typecheck Fm51Stmts.revised.lean
cp ${OUT_DIR}/inputs/Fm51Stmts.revised.lean /var/tmp/fm-pre-w4-rev-fm51/work/Fm51Stmts.lean
lake env lean /var/tmp/fm-pre-w4-rev-fm51/work/Fm51Stmts.lean > ${OUT_DIR}/logs/typecheck_stmts_revised.log 2>&1
echo 'STMTS_TYPECHECK=OK'

# 2. Typecheck Fm51Witnesses.revised.lean with -DwarningAsError=true + #print axioms for all 22 theorems
cp ${OUT_DIR}/inputs/Fm51Witnesses.revised.lean /var/tmp/fm-pre-w4-rev-fm51/work/Fm51WitnessesCheck.lean
cat <<'EOF' >> /var/tmp/fm-pre-w4-rev-fm51/work/Fm51WitnessesCheck.lean

#print axioms ChanTest.HypothesesWitnesses.wit_nonIdenticalTrading_sat
#print axioms ChanTest.HypothesesWitnesses.wit_inertiaHyp_violated
#print axioms ChanTest.HypothesesWitnesses.wit_symUnimodalBarGroupHyp_violated_and_odd_sat
#print axioms ChanTest.HypothesesWitnesses.wit_efficientPriceMarket_violated
#print axioms ChanTest.HypothesesWitnesses.wit_linearPullbackHyp_violated_all_params
#print axioms ChanTest.HypothesesWitnesses.wit_dynamicsHypBundle_sat
#print axioms ChanTest.HypothesesWitnesses.wit_drop_exhaustion_counterexample
#print axioms ChanTest.HypothesesWitnesses.wit_drop_pullback_zero_field
#print axioms ChanTest.HypothesesWitnesses.wit_drop_pullback_full_model
#print axioms ChanTest.HypothesesWitnesses.wit_linear_pullback_insufficient_for_crossing
#print axioms ChanTest.HypothesesWitnesses.wit_drop_divNow_separates_divReturnsToCenterHyp
#print axioms ChanTest.HypothesesWitnesses.wit_boundedTerm_drop_liveness
#print axioms ChanTest.HypothesesWitnesses.wit_boundedTerm_drop_stepsMonotone
#print axioms ChanTest.HypothesesWitnesses.wit_boundedTerm_drop_carryCapBridge
#print axioms ChanTest.HypothesesWitnesses.wit_quadratic_window_tight
#print axioms ChanTest.HypothesesWitnesses.wit_hypotheses_cross_without_core_hit
#print axioms ChanTest.HypothesesWitnesses.wit_fixed_inertia_needs_outward_velocity
#print axioms ChanTest.HypothesesWitnesses.wit_halfPeakArea_nonsym_counterexample
#print axioms ChanTest.HypothesesWitnesses.wit_stmts_premises_part1
#print axioms ChanTest.HypothesesWitnesses.wit_stmts_premises_part2
#print axioms ChanTest.HypothesesWitnesses.wit_inertia_constants_closed_form
#print axioms ChanTest.HypothesesWitnesses.wit_inertia_bounds_fail_without_inertia
EOF
lake env lean -DwarningAsError=true /var/tmp/fm-pre-w4-rev-fm51/work/Fm51WitnessesCheck.lean > ${OUT_DIR}/logs/kernel_witnesses_revised.log 2>&1
echo 'WITNESSES_KERNEL=OK'

# 3. Run trivial tactic probes on the 6 replaced/added statements
cp ${OUT_DIR}/scripts/Probes6.lean /var/tmp/fm-pre-w4-rev-fm51/work/Probes6.lean
set +e
lake env lean -DmaxErrors=10000 /var/tmp/fm-pre-w4-rev-fm51/work/Probes6.lean > ${OUT_DIR}/logs/probes6.log 2>&1
PROBE_RC=\$?
set -e
echo \"PROBES6_RC=\${PROBE_RC}\"
"
