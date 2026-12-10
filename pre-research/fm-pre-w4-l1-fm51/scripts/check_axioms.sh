#!/usr/bin/env bash
set -euo pipefail

orb -m ubuntu bash -lc '
set -euo pipefail
cd /var/tmp/fm-pre-w4-l1-fm51/repo
source scripts/fm_env.sh
cd formal_math
cat > /var/tmp/fm-pre-w4-l1-fm51/check_axioms.lean << "EOF"
import Chan.Proofs.HypothesesBasics
import ChanTest.HypothesesWitnesses

#print axioms Chan.Proofs.HypothesesBasics.exists_efficient_nonIdentical_market_for_path
#print axioms Chan.Proofs.HypothesesBasics.exists_efficient_identical_market_for_path
#print axioms Chan.Proofs.HypothesesBasics.efficientPriceMarket_exists_value
#print axioms Chan.Proofs.HypothesesBasics.livenessHyp_posAffine_iff
#print axioms Chan.Proofs.HypothesesBasics.inertiaHyp_posAffine_iff
#print axioms Chan.Proofs.HypothesesBasics.exhaustionHyp_posScale_iff
#print axioms Chan.Proofs.HypothesesBasics.exhaustionHyp_residual_posAffine_iff
#print axioms Chan.Proofs.HypothesesBasics.pullbackHyp_posAffine_iff
#print axioms Chan.Proofs.HypothesesBasics.linearPullbackHyp_posAffine_iff
#print axioms Chan.Proofs.HypothesesBasics.symUnimodalBarGroupHyp_posScale_iff
#print axioms Chan.Proofs.HypothesesBasics.halfPeakArea_scale
#print axioms Chan.Proofs.HypothesesBasics.sum_eq_two_mul_halfPeakArea_of_reverse
#print axioms Chan.Proofs.HypothesesBasics.divReturnsToCenterHyp_posAffine_iff
#print axioms Chan.Proofs.HypothesesBasics.tradePrice_mapMarketAffine
#print axioms Chan.Proofs.HypothesesBasics.efficientPriceMarket_posAffine_iff
#print axioms Chan.Proofs.HypothesesBasics.nonIdenticalTrading_mapMarketAffine_iff
#print axioms Chan.Proofs.HypothesesBasics.crossing_in_quadratic_window
#print axioms Chan.Proofs.HypothesesBasics.crossingWindowBound_satisfies_quadratic
#print axioms Chan.Proofs.HypothesesBasics.crossing_in_closed_window
#print axioms Chan.Proofs.HypothesesBasics.core_hit_in_window_of_step_le_width
#print axioms Chan.Proofs.HypothesesBasics.core_hit_in_closed_window
#print axioms Chan.Proofs.HypothesesBasics.macd_dif_dea_le_at_top_of_inertia
#print axioms Chan.Proofs.HypothesesBasics.price_rises_of_dea_gt_of_inertia
#print axioms Chan.Proofs.HypothesesBasics.green_bar_before_top_of_dea_gt_of_inertia
#print axioms Chan.Proofs.HypothesesBasics.adversarial_extension_avoids_crossing
#print axioms Chan.Proofs.HypothesesBasics.adversarial_extension_refutes_divReturnsToCenterHyp
#print axioms Chan.Proofs.HypothesesBasics.adversarial_extension_fixed_inertia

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
lake --offline env lean /var/tmp/fm-pre-w4-l1-fm51/check_axioms.lean
rm -f /var/tmp/fm-pre-w4-l1-fm51/check_axioms.lean
'
