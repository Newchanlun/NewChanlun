#!/usr/bin/env bash
set -euo pipefail

TC="/home/silencehan/.elan/toolchains/leanprover--lean4---v4.36.0/bin"
unset LEAN_SYSROOT
export PATH="${TC}:${PATH}"

WS="/var/tmp/fm-pre-w4-rev-fm25/formal_math"
IN="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm25/inputs"
LOGS="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm25/logs"
SCRATCH="${WS}/ScratchRev"

mkdir -p "$SCRATCH" "$LOGS"
cp "${IN}/Fm25Stmts.revised.lean" "${SCRATCH}/Fm25Stmts.lean"
cp "${IN}/Fm25Witnesses.revised.lean" "${SCRATCH}/Fm25Witnesses.lean"

cd "$WS"

echo "=== 1. Type-check Fm25Stmts.revised.lean ==="
lake env lean "${SCRATCH}/Fm25Stmts.lean" 2>&1 | tee "${LOGS}/check_stmts_rev.log"
echo "sorry count: $(grep -c "declaration uses 'sorry'" "${LOGS}/check_stmts_rev.log" || true)"

echo "=== 2. Type-check Fm25Witnesses.revised.lean + #print axioms ==="
cat "${SCRATCH}/Fm25Witnesses.lean" > "${SCRATCH}/Fm25WitnessesAxioms.lean"
cat >> "${SCRATCH}/Fm25WitnessesAxioms.lean" << 'EOF'

#print axioms ChanTest.SignalWitnesses.phase_non_monotone_osc_dep_osc
#print axioms ChanTest.SignalWitnesses.strongest_dual_view_third_buy_coincide
#print axioms ChanTest.SignalWitnesses.completeness_structural_consolidation_counterexample
#print axioms ChanTest.SignalWitnesses.nondiv_trend_end_reading_sensitive
#print axioms ChanTest.SignalWitnesses.consolidation_end_signal_in_alt_ledger
#print axioms ChanTest.SignalWitnesses.same_rule_two_decomps_opposite_thirdSell
#print axioms ChanTest.SignalWitnesses.same_rule_two_decomps_opposite_thirdSell_full
#print axioms ChanTest.SignalWitnesses.fm82_bottom_views_opposite_thirdSell_at_9
#print axioms ChanTest.SignalWitnesses.v4_vs_v1_min_length_ten
#print axioms ChanTest.SignalWitnesses.premise_witness_first_and_second_sell
#print axioms ChanTest.SignalWitnesses.premise_witness_third_and_pseudo_both_sides
#print axioms ChanTest.SignalWitnesses.premise_witness_dual_decomp_mirror
#print axioms ChanTest.SignalWitnesses.fixture_transition_only_ok
#print axioms ChanTest.SignalWitnesses.fixture_oscillation_both_ok
#print axioms ChanTest.SignalWitnesses.fixture_second_strength_three_tiers_ok
#print axioms ChanTest.SignalWitnesses.fixture_divframe_trend_ok
#print axioms ChanTest.SignalWitnesses.fixture_divframe_consol_ok
#print axioms ChanTest.SignalWitnesses.premise_witness_recent_and_rhythm
EOF

lake env lean "${SCRATCH}/Fm25Witnesses.lean" 2>&1 | tee "${LOGS}/check_witnesses_rev.log"
lake env lean "${SCRATCH}/Fm25WitnessesAxioms.lean" 2>&1 | tee "${LOGS}/check_witnesses_axioms.log"

echo "=== 3. Banned constructs scan ==="
grep -nE '\b(native_decide|axiom|unsafe|implemented_by|set_option|#eval)\b' \
  "${IN}/Fm25Stmts.revised.lean" "${IN}/Fm25Witnesses.revised.lean" \
  | tee "${LOGS}/banned_scan.log" || echo "ZERO_HITS"
