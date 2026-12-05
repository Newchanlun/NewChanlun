import ChanExplore.ComboStable
import ChanExplore.ComboWellFormed
import ChanExplore.ComboVariants
import ChanExplore.ComboVariantsAgree
import ChanTest.ComboExtremaWitness
import ChanTest.ComboVariantsWitness
import ChanTest.ComboVariantsTable26

/-! # 票 #2474 第二步全部新增公开定理的公理核检清单 -/

-- ChanExplore.ComboStable (12 theorems)
#print axioms FM33.Combo.Stable.observeBreakFractal81_noGap_eq
#print axioms FM33.Combo.Stable.observeBreakFractal81_kind
#print axioms FM33.Combo.Stable.observeBreakFractal81_append
#print axioms FM33.Combo.Stable.secondFractal81_two_none
#print axioms FM33.Combo.Stable.rewrite_tail_no_winner81
#print axioms FM33.Combo.Stable.walkB81_stable
#print axioms FM33.Combo.Stable.combo_stable
#print axioms FM33.Combo.Stable.combo_stable_append
#print axioms FM33.Combo.Stable.combo_stable_endpoints
#print axioms FM33.Combo.Stable.connectPivots_chain
#print axioms FM33.Combo.Stable.connectPivots_geometry
#print axioms FM33.Combo.Stable.combo_stable_connectPivots

-- ChanExplore.ComboWellFormed (16 theorems)
#print axioms FM33.Combo.WellFormed.mark_le
#print axioms FM33.Combo.WellFormed.mark_even
#print axioms FM33.Combo.WellFormed.cutAt_bounds
#print axioms FM33.Combo.WellFormed.cutAt_even_chain
#print axioms FM33.Combo.WellFormed.sweep_even
#print axioms FM33.Combo.WellFormed.sweep_chain
#print axioms FM33.Combo.WellFormed.edit_len
#print axioms FM33.Combo.WellFormed.edit_even
#print axioms FM33.Combo.WellFormed.edit_chain
#print axioms FM33.Combo.WellFormed.reduceB_len_step
#print axioms FM33.Combo.WellFormed.walkB81_fuel_indep
#print axioms FM33.Combo.WellFormed.combo_deterministic
#print axioms FM33.Combo.WellFormed.walkB81_wellformed_base
#print axioms FM33.Combo.WellFormed.walkB81_wellformed_chain
#print axioms FM33.Combo.WellFormed.combo_wellformed_uncond
#print axioms FM33.Combo.WellFormed.combo_wellformed

-- ChanExplore.ComboVariants (4 theorems)
#print axioms FM33.Combo.Variants.atTimeWith_combo
#print axioms FM33.Combo.Variants.winnerWith_combo
#print axioms FM33.Combo.Variants.walkBWith_combo
#print axioms FM33.Combo.Variants.traceBWith_combo

-- ChanExplore.ComboVariantsAgree (26 theorems)
#print axioms FM33.Combo.Variants.Agree.atTimeWith_congr_mem
#print axioms FM33.Combo.Variants.Agree.winnerWith_congr
#print axioms FM33.Combo.Variants.Agree.walkBWith_congr_brk
#print axioms FM33.Combo.Variants.Agree.walkBWith_congr_red
#print axioms FM33.Combo.Variants.Agree.stdFeatureSeq_eq_klineFeatureSeq
#print axioms FM33.Combo.Variants.Agree.D1SafeSeq_of_len_le_two
#print axioms FM33.Combo.Variants.Agree.D1SafeSeq_of_inclusionFree
#print axioms FM33.Combo.Variants.Agree.breakPure81_short_after
#print axioms FM33.Combo.Variants.Agree.breakPure81_D1_eq_of_safe
#print axioms FM33.Combo.Variants.Agree.traceD1_eq_combo
#print axioms FM33.Combo.Variants.Agree.traceD1_eq_combo_short
#print axioms FM33.Combo.Variants.Agree.observeBreakFractal81_D2_locked_second
#print axioms FM33.Combo.Variants.Agree.observeBreakFractal81_D2_locked_noGap
#print axioms FM33.Combo.Variants.Agree.observeBreakFractal81_D2_eq
#print axioms FM33.Combo.Variants.Agree.breakPure81_D2_eq_of_safe
#print axioms FM33.Combo.Variants.Agree.D2GapUnchanged_of_hasGap
#print axioms FM33.Combo.Variants.Agree.D2GapUnchanged_of_no_cross
#print axioms FM33.Combo.Variants.Agree.D2GapUnchanged_of_two_pens
#print axioms FM33.Combo.Variants.Agree.traceD2_eq_combo
#print axioms FM33.Combo.Variants.Agree.traceD2_eq_combo_short
#print axioms FM33.Combo.Variants.Agree.sweep_eq_sweep1_iff
#print axioms FM33.Combo.Variants.Agree.sweep_eq_sweep1_of_len_le_three
#print axioms FM33.Combo.Variants.Agree.splice_range_contained
#print axioms FM33.Combo.Variants.Agree.sweep_eq_sweep1_of_no_double_contain
#print axioms FM33.Combo.Variants.Agree.traceD3_eq_combo
#print axioms FM33.Combo.Variants.Agree.traceD3_eq_combo_short

-- ChanTest.ComboExtremaWitness (23 theorems)
#print axioms FM33.Combo.ExtremaWitness.confStart6_raw_faithful
#print axioms FM33.Combo.ExtremaWitness.confStart6_dir_valid
#print axioms FM33.Combo.ExtremaWitness.confStart6_raw_valid
#print axioms FM33.Combo.ExtremaWitness.confStart6_dir_trace
#print axioms FM33.Combo.ExtremaWitness.confStart6_raw_trace
#print axioms FM33.Combo.ExtremaWitness.confStart6_dir_violates_start
#print axioms FM33.Combo.ExtremaWitness.confStart6_raw_violates_start
#print axioms FM33.Combo.ExtremaWitness.confEnd8_raw_faithful
#print axioms FM33.Combo.ExtremaWitness.confEnd8_dir_valid
#print axioms FM33.Combo.ExtremaWitness.confEnd8_raw_valid
#print axioms FM33.Combo.ExtremaWitness.confEnd8_dir_trace
#print axioms FM33.Combo.ExtremaWitness.confEnd8_raw_trace
#print axioms FM33.Combo.ExtremaWitness.confEnd8_dir_violates_end
#print axioms FM33.Combo.ExtremaWitness.confEnd8_raw_violates_end
#print axioms FM33.Combo.ExtremaWitness.confBoth8_raw_faithful
#print axioms FM33.Combo.ExtremaWitness.confBoth8_raw_trace
#print axioms FM33.Combo.ExtremaWitness.confBoth8_raw_violates_both
#print axioms FM33.Combo.ExtremaWitness.openStart3_raw_faithful
#print axioms FM33.Combo.ExtremaWitness.openStart3_raw_violates_start
#print axioms FM33.Combo.ExtremaWitness.openEnd3_raw_faithful
#print axioms FM33.Combo.ExtremaWitness.openEnd3_raw_violates_end
#print axioms FM33.Combo.ExtremaWitness.confirmed_start_not_always_extreme
#print axioms FM33.Combo.ExtremaWitness.confirmed_end_not_always_extreme

-- ChanTest.ComboVariantsWitness (17 theorems)
#print axioms FM33.Combo.Variants.Witness.d1_10_raw_faithful
#print axioms FM33.Combo.Variants.Witness.d1_10_raw_valid
#print axioms FM33.Combo.Variants.Witness.d1_10_dir_diverge
#print axioms FM33.Combo.Variants.Witness.d1_10_raw_diverge
#print axioms FM33.Combo.Variants.Witness.d2_8_raw_faithful
#print axioms FM33.Combo.Variants.Witness.d2_8_raw_valid
#print axioms FM33.Combo.Variants.Witness.d2_8_dir_diverge
#print axioms FM33.Combo.Variants.Witness.d2_8_raw_diverge
#print axioms FM33.Combo.Variants.Witness.d3_row10_raw_faithful
#print axioms FM33.Combo.Variants.Witness.d3_row10_dir_diff
#print axioms FM33.Combo.Variants.Witness.d3_row10_raw_diff
#print axioms FM33.Combo.Variants.Witness.d3_seg11_raw_faithful
#print axioms FM33.Combo.Variants.Witness.d3_seg11_raw_valid
#print axioms FM33.Combo.Variants.Witness.d3_seg11_raw_diverge
#print axioms FM33.Combo.Variants.Witness.d3_seg11_p5_raw_faithful
#print axioms FM33.Combo.Variants.Witness.d3_seg11_p5_dir_diverge
#print axioms FM33.Combo.Variants.Witness.d3_seg11_p5_raw_diverge

-- ChanTest.ComboVariantsTable26 (78 theorems)
#print axioms FM33.Combo.Variants.Table26.d1_79_upper
#print axioms FM33.Combo.Variants.Table26.d2_79_upper
#print axioms FM33.Combo.Variants.Table26.d3_79_upper
#print axioms FM33.Combo.Variants.Table26.d1_79_lower
#print axioms FM33.Combo.Variants.Table26.d2_79_lower
#print axioms FM33.Combo.Variants.Table26.d3_79_lower
#print axioms FM33.Combo.Variants.Table26.d1_79_lower_mod
#print axioms FM33.Combo.Variants.Table26.d2_79_lower_mod
#print axioms FM33.Combo.Variants.Table26.d3_79_lower_mod
#print axioms FM33.Combo.Variants.Table26.d1_79_upper_nt1
#print axioms FM33.Combo.Variants.Table26.d2_79_upper_nt1
#print axioms FM33.Combo.Variants.Table26.d3_79_upper_nt1
#print axioms FM33.Combo.Variants.Table26.d1_79_upper_nt2
#print axioms FM33.Combo.Variants.Table26.d2_79_upper_nt2
#print axioms FM33.Combo.Variants.Table26.d3_79_upper_nt2
#print axioms FM33.Combo.Variants.Table26.d1_81_1a
#print axioms FM33.Combo.Variants.Table26.d2_81_1a
#print axioms FM33.Combo.Variants.Table26.d3_81_1a
#print axioms FM33.Combo.Variants.Table26.d1_81_1b
#print axioms FM33.Combo.Variants.Table26.d2_81_1b
#print axioms FM33.Combo.Variants.Table26.d3_81_1b
#print axioms FM33.Combo.Variants.Table26.d1_81_1c
#print axioms FM33.Combo.Variants.Table26.d2_81_1c
#print axioms FM33.Combo.Variants.Table26.d3_81_1c
#print axioms FM33.Combo.Variants.Table26.d1_81_1d
#print axioms FM33.Combo.Variants.Table26.d2_81_1d
#print axioms FM33.Combo.Variants.Table26.d3_81_1d
#print axioms FM33.Combo.Variants.Table26.d1_81_1e
#print axioms FM33.Combo.Variants.Table26.d2_81_1e
#print axioms FM33.Combo.Variants.Table26.d3_81_1e
#print axioms FM33.Combo.Variants.Table26.d1_81_1f
#print axioms FM33.Combo.Variants.Table26.d2_81_1f
#print axioms FM33.Combo.Variants.Table26.d3_81_1f
#print axioms FM33.Combo.Variants.Table26.d1_81_1g
#print axioms FM33.Combo.Variants.Table26.d2_81_1g
#print axioms FM33.Combo.Variants.Table26.d3_81_1g
#print axioms FM33.Combo.Variants.Table26.d1_81_1h
#print axioms FM33.Combo.Variants.Table26.d2_81_1h
#print axioms FM33.Combo.Variants.Table26.d3_81_1h
#print axioms FM33.Combo.Variants.Table26.d1_81_1i
#print axioms FM33.Combo.Variants.Table26.d2_81_1i
#print axioms FM33.Combo.Variants.Table26.d3_81_1i
#print axioms FM33.Combo.Variants.Table26.d1_81_2a
#print axioms FM33.Combo.Variants.Table26.d2_81_2a
#print axioms FM33.Combo.Variants.Table26.d3_81_2a
#print axioms FM33.Combo.Variants.Table26.d1_81_2b
#print axioms FM33.Combo.Variants.Table26.d2_81_2b
#print axioms FM33.Combo.Variants.Table26.d3_81_2b
#print axioms FM33.Combo.Variants.Table26.d1_81_2c
#print axioms FM33.Combo.Variants.Table26.d2_81_2c
#print axioms FM33.Combo.Variants.Table26.d3_81_2c
#print axioms FM33.Combo.Variants.Table26.d1_81_2d
#print axioms FM33.Combo.Variants.Table26.d2_81_2d
#print axioms FM33.Combo.Variants.Table26.d3_81_2d
#print axioms FM33.Combo.Variants.Table26.d1_81_2e
#print axioms FM33.Combo.Variants.Table26.d2_81_2e
#print axioms FM33.Combo.Variants.Table26.d3_81_2e
#print axioms FM33.Combo.Variants.Table26.d1_81_2f
#print axioms FM33.Combo.Variants.Table26.d2_81_2f
#print axioms FM33.Combo.Variants.Table26.d3_81_2f
#print axioms FM33.Combo.Variants.Table26.d1_81_2g
#print axioms FM33.Combo.Variants.Table26.d2_81_2g
#print axioms FM33.Combo.Variants.Table26.d3_81_2g
#print axioms FM33.Combo.Variants.Table26.d1_81_2h
#print axioms FM33.Combo.Variants.Table26.d2_81_2h
#print axioms FM33.Combo.Variants.Table26.d3_81_2h
#print axioms FM33.Combo.Variants.Table26.d1_81_2i
#print axioms FM33.Combo.Variants.Table26.d2_81_2i
#print axioms FM33.Combo.Variants.Table26.d3_81_2i
#print axioms FM33.Combo.Variants.Table26.d1_78_52
#print axioms FM33.Combo.Variants.Table26.d2_78_52
#print axioms FM33.Combo.Variants.Table26.d3_78_52
#print axioms FM33.Combo.Variants.Table26.d1_67_28_up
#print axioms FM33.Combo.Variants.Table26.d2_67_28_up
#print axioms FM33.Combo.Variants.Table26.d3_67_28_up
#print axioms FM33.Combo.Variants.Table26.d1_67_28_down
#print axioms FM33.Combo.Variants.Table26.d2_67_28_down
#print axioms FM33.Combo.Variants.Table26.d3_67_28_down
