import Chan.Proofs.PenInvariantsBase
import Chan.Proofs.PenInvariantsOldDecomp
import Chan.Proofs.PenInvariantsBudget
import Chan.Proofs.PenInvariantsPolarity
import Chan.Proofs.PenInvariantsDecomp
import Chan.Proofs.PenInvariantsState
import Chan.Proofs.PenInvariantsDual
import Chan.Proofs.PenInvariantsUniqueness
import ChanTest.PenInvariantsWitnesses

-- 1. Check all qualified names cited in docstrings
#check @Chan.Defs.Base.IsInclusionFree
#check @Chan.Defs.Base.LocalFractal.center
#check @Chan.Defs.Base.LocalFractal.extreme
#check @Chan.Defs.Base.LocalFractal.first
#check @Chan.Defs.Base.PenPivotCluster
#check @Chan.Defs.Base.PenRule.requireDisjointFractal
#check @Chan.Defs.Base.PenTiePolicy.preferEarlier
#check @Chan.Defs.Base.PenTiePolicy.preferLater
#check @Chan.Defs.Base.ValidPenDecomp
#check @Chan.Defs.Base.ValidPenPair
#check @Chan.Defs.Base.classifyTriple
#check @Chan.Defs.Base.disjointFractalPenRule
#check @Chan.Defs.Base.klineNormalize
#check @Chan.Defs.Base.newPenRule
#check @Chan.Defs.Base.oldPenRule
#check @Chan.Defs.Base.parsePens
#check @Chan.Defs.Base.penChainUndominated
#check @Chan.Defs.Base.penChoicesSaturated
#check @Chan.Defs.Base.penOnlineState
#check @Chan.Defs.Base.penPivots
#check @Chan.Defs.Base.penPivots.betterExtreme
#check @Chan.Defs.Base.penPivots.equalExtreme
#check @Chan.Defs.Base.penPivots.linkPivot
#check @Chan.Defs.Base.penPivots.penRepair
#check @Chan.Defs.Base.penPivots.preferPivot
#check @Chan.Defs.Base.penPivots.rewindPivots
#check @Chan.Defs.Base.penPivots.saturatePivots
#check @Chan.Defs.Base.penPivots.stepPivots
#check @Chan.Defs.Base.scanFractalsFrom
#check @Chan.Defs.Base.scanLocalFractals
#check @Chan.Defs.Base.sixBarPenRule
#check @Chan.Defs.Path.dualBar
#check @Chan.Proofs.PenBridge.penPivots_isChain_validPenPair
#check @Chan.Proofs.PenInvariantsBudget.chainPotential
#check @Chan.Proofs.PenInvariantsBudget.pivotRank
#check @Chan.Proofs.PenInvariantsDual.dualLocalFractal
#check @Chan.Proofs.PenInvariantsOldDecomp.ValidPenDecompOld
#check @Chan.Proofs.PenSublist.penPivots_sublist

-- 2. Check exact match with #2321 closeout 4.2
section ExactBudget
open Chan.Defs.Base
universe u
theorem closeout42_exact1 {P : Type u} [LinearOrder P] (r : PenRule)
    (bars : List (MergedBar P)) (tie : PenTiePolicy) :
    let allPivots := scanLocalFractals bars
    let edge := fun a b => decide (ValidPenPair r bars a b)
    let init := ((allPivots.foldl (penPivots.stepPivots edge) []).head?.map
      (fun c => (c.first.1 :: c.first.2).reverse)).getD []
    let out := penPivots.saturatePivots tie edge allPivots (2 * allPivots.length ^ 2 + 1) init
    penPivots.penRepair tie edge allPivots none out = none :=
  Chan.Proofs.PenInvariantsBudget.r5_saturatePivots_reaches_fixpoint r bars tie

theorem closeout42_exact2 {P : Type u} [LinearOrder P] (r : PenRule)
    (bars : List (MergedBar P)) (tie : PenTiePolicy) :
    let allPivots := scanLocalFractals bars
    let edge := fun a b => decide (ValidPenPair r bars a b)
    let init := ((allPivots.foldl (penPivots.stepPivots edge) []).head?.map
      (fun c => (c.first.1 :: c.first.2).reverse)).getD []
    let out := penPivots.saturatePivots tie edge allPivots (2 * allPivots.length ^ 2 + 1) init
    penPivots.penRepair tie edge allPivots none out = none :=
  Chan.Proofs.PenInvariantsBudget.r5_penPivots_budget_sufficient r bars tie
end ExactBudget

-- 3. Print axioms for every public theorem
#print axioms Chan.Proofs.PenInvariantsBase.scanFractalsFrom_spec
#print axioms Chan.Proofs.PenInvariantsBase.scanLocalFractals_pairwise_first
#print axioms Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem?
#print axioms Chan.Proofs.PenInvariantsBase.sublist_of_pairwise_lt_subset
#print axioms Chan.Proofs.PenInvariantsBase.linkPivot_preserves_inv
#print axioms Chan.Proofs.PenInvariantsBase.rewindPivots_preserves_inv
#print axioms Chan.Proofs.PenInvariantsBase.stepPivots_preserves_inv
#print axioms Chan.Proofs.PenInvariantsBase.foldl_stepPivots_inv
#print axioms Chan.Proofs.PenInvariantsBase.penRepair_preserves_all
#print axioms Chan.Proofs.PenInvariantsBase.saturatePivots_preserves_all
#print axioms Chan.Proofs.PenInvariantsOldDecomp.penChoicesSaturatedOld_of_new
#print axioms Chan.Proofs.PenInvariantsOldDecomp.validPenDecompOld_of_validPenDecomp
#print axioms Chan.Proofs.PenInvariantsBudget.preferPivot_irrefl
#print axioms Chan.Proofs.PenInvariantsBudget.preferPivot_trans
#print axioms Chan.Proofs.PenInvariantsBudget.pivotRank_pos
#print axioms Chan.Proofs.PenInvariantsBudget.pivotRank_le_length
#print axioms Chan.Proofs.PenInvariantsBudget.pivotRank_lt_of_prefer
#print axioms Chan.Proofs.PenInvariantsBudget.chainPotential_le_two_mul_sq
#print axioms Chan.Proofs.PenInvariantsBudget.penRepair_potential_lt
#print axioms Chan.Proofs.PenInvariantsBudget.saturatePivots_fixpoint_of_budget
#print axioms Chan.Proofs.PenInvariantsBudget.r5_penPivots_budget_sufficient
#print axioms Chan.Proofs.PenInvariantsBudget.r5_saturatePivots_reaches_fixpoint
#print axioms Chan.Proofs.PenInvariantsBudget.penChoicesSaturated_of_penRepair_none
#print axioms Chan.Proofs.PenInvariantsBudget.penPivots_choicesSaturated
#print axioms Chan.Proofs.PenInvariantsPolarity.betterExtreme_eq_true_iff
#print axioms Chan.Proofs.PenInvariantsPolarity.inv_p1_stack_bottom_kind
#print axioms Chan.Proofs.PenInvariantsPolarity.inv_p2_stack_bottom_monotone_replace
#print axioms Chan.Proofs.PenInvariantsPolarity.inv_p3_penPivots_has_global_best
#print axioms Chan.Proofs.PenInvariantsPolarity.inv_p3_penPivots_has_global_extreme
#print axioms Chan.Proofs.PenInvariantsDecomp.inv1_nonempty_of_scan_nonempty
#print axioms Chan.Proofs.PenInvariantsDecomp.inv1_chainUndominated
#print axioms Chan.Proofs.PenInvariantsDecomp.inv1_choicesSaturated
#print axioms Chan.Proofs.PenInvariantsDecomp.inv1_validPenDecomp
#print axioms Chan.Proofs.PenInvariantsDecomp.inv1_validPenDecompOld
#print axioms Chan.Proofs.PenInvariantsState.penPivots_eq_nil_iff_scanLocalFractals_eq_nil
#print axioms Chan.Proofs.PenInvariantsState.penOnlineState_eq_none_iff_penPivots_eq_nil
#print axioms Chan.Proofs.PenInvariantsState.item7_penOnlineState_none_equiv
#print axioms Chan.Proofs.PenInvariantsDual.isInclusionFree_dualMergedBar_iff
#print axioms Chan.Proofs.PenInvariantsDual.classifyTriple_dual
#print axioms Chan.Proofs.PenInvariantsDual.dualLocalFractal_extreme
#print axioms Chan.Proofs.PenInvariantsDual.scanLocalFractals_dual
#print axioms Chan.Proofs.PenInvariantsDual.validPenPair_dual
#print axioms Chan.Proofs.PenInvariantsDual.inv2_penPivots_dual
#print axioms Chan.Proofs.PenInvariantsDual.inv2_parsePens_dual
#print axioms Chan.Proofs.PenInvariantsDual.inv2_penOnlineState_dual
#print axioms Chan.Proofs.PenInvariantsDual.validPenDecompOld_dual
#print axioms Chan.Proofs.PenInvariantsDual.inv2_validPenDecomp_dual
#print axioms Chan.Proofs.PenInvariantsDual.klineNormalize_dual
#print axioms Chan.Proofs.PenInvariantsDual.inv2_parsePens_klineNormalize_dual
#print axioms Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule
#print axioms Chan.Proofs.PenInvariantsUniqueness.item5_tu12_unique_decomp
#print axioms Chan.Proofs.PenInvariantsUniqueness.item6_r10_unique_decomp_disjoint
#print axioms ChanTest.PenInvariantsWitnesses.witness_saw7_steps
#print axioms ChanTest.PenInvariantsWitnesses.witness_saw13_steps
#print axioms ChanTest.PenInvariantsWitnesses.witness_climb14_steps
#print axioms ChanTest.PenInvariantsWitnesses.witness_climb24_steps
#print axioms ChanTest.PenInvariantsWitnesses.witness_climb14_preferLater_rank_increase
#print axioms ChanTest.PenInvariantsWitnesses.witness_climb24_preferLater_rank_increase
#print axioms ChanTest.PenInvariantsWitnesses.witness_climb14_preferEarlier_rank_drop
#print axioms ChanTest.PenInvariantsWitnesses.witness_choicesSaturated_not_fixpoint
#print axioms ChanTest.PenInvariantsWitnesses.witness_r10_disjoint_switch_separation
#print axioms ChanTest.PenInvariantsWitnesses.witness_dual_top_to_bottom
