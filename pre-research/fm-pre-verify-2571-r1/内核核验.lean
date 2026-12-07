import Chan.Proofs.PenInvariantsBase
import Chan.Proofs.PenInvariantsBudget
import Chan.Proofs.PenInvariantsDecomp
import Chan.Proofs.PenInvariantsDual
import Chan.Proofs.PenInvariantsOldDecomp
import Chan.Proofs.PenInvariantsPolarity
import Chan.Proofs.PenInvariantsState
import Chan.Proofs.PenInvariantsUniqueness
import ChanTest.PenInvariantsWitnesses
import Chan.Defs.Base.Pen
import Chan.Defs.Path.Symmetry
import Chan.Proofs.PenInvariantsBase
import Chan.Proofs.PenInvariantsOldDecomp
import Chan.Proofs.PenInvariantsPolarity
import Chan.Proofs.PenSublist
#check @Chan.Defs.Base.IsInclusionFree
#check @Chan.Defs.Base.LocalFractal.center
#check @Chan.Defs.Base.LocalFractal.extreme
#check @Chan.Defs.Base.LocalFractal.first
#check @Chan.Defs.Base.PenPivotCluster
#check @Chan.Defs.Base.PenRule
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
#check @Chan.Proofs.PenBridge.parsePens_length_eq
#check @Chan.Proofs.PenBridge.penPivots_isChain_validPenPair
#check @Chan.Proofs.PenInvariantsBudget.chainPotential
#check @Chan.Proofs.PenInvariantsBudget.penPivots_choicesSaturated
#check @Chan.Proofs.PenInvariantsBudget.pivotRank
#check @Chan.Proofs.PenInvariantsDual.dualLocalFractal
#check @Chan.Proofs.PenInvariantsOldDecomp.ValidPenDecompOld
#check @Chan.Proofs.PenInvariantsPolarity.inv_p3_penPivots_has_global_best
#check @Chan.Proofs.PenSublist.penPivots_sublist
#check @Chan.Proofs.PenSublist.penPivots_subset_scanLocalFractals
#check @ChanTest.PenInvariantsWitnesses.witness_choicesSaturated_not_fixpoint
#check @ChanTest.PenInvariantsWitnesses.witness_climb14_preferEarlier_rank_drop
#check @ChanTest.PenInvariantsWitnesses.witness_r10_disjoint_switch_separation
set_option pp.fullNames true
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
#print axioms Chan.Proofs.PenInvariantsDecomp.inv1_nonempty_of_scan_nonempty
#print axioms Chan.Proofs.PenInvariantsDecomp.inv1_chainUndominated
#print axioms Chan.Proofs.PenInvariantsDecomp.inv1_choicesSaturated
#print axioms Chan.Proofs.PenInvariantsDecomp.inv1_validPenDecomp
#print axioms Chan.Proofs.PenInvariantsDecomp.inv1_validPenDecompOld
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
#print axioms Chan.Proofs.PenInvariantsOldDecomp.penChoicesSaturatedOld_of_new
#print axioms Chan.Proofs.PenInvariantsOldDecomp.validPenDecompOld_of_validPenDecomp
#print axioms Chan.Proofs.PenInvariantsPolarity.betterExtreme_eq_true_iff
#print axioms Chan.Proofs.PenInvariantsPolarity.inv_p1_stack_bottom_kind
#print axioms Chan.Proofs.PenInvariantsPolarity.inv_p2_stack_bottom_monotone_replace
#print axioms Chan.Proofs.PenInvariantsPolarity.inv_p3_penPivots_has_global_best
#print axioms Chan.Proofs.PenInvariantsPolarity.inv_p3_penPivots_has_global_extreme
#print axioms Chan.Proofs.PenInvariantsState.penPivots_eq_nil_iff_scanLocalFractals_eq_nil
#print axioms Chan.Proofs.PenInvariantsState.penOnlineState_eq_none_iff_penPivots_eq_nil
#print axioms Chan.Proofs.PenInvariantsState.item7_penOnlineState_none_equiv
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
#check @Chan.Proofs.PenInvariantsBudget.r5_penPivots_budget_sufficient
#check @Chan.Proofs.PenInvariantsBudget.r5_saturatePivots_reaches_fixpoint
#check @Chan.Proofs.PenInvariantsDecomp.inv1_chainUndominated
#check @Chan.Proofs.PenInvariantsDecomp.inv1_choicesSaturated
#check @Chan.Proofs.PenInvariantsDecomp.inv1_nonempty_of_scan_nonempty
#check @Chan.Proofs.PenInvariantsDecomp.inv1_validPenDecomp
#check @Chan.Proofs.PenInvariantsDecomp.inv1_validPenDecompOld
#check @Chan.Proofs.PenInvariantsDual.inv2_parsePens_dual
#check @Chan.Proofs.PenInvariantsDual.inv2_parsePens_klineNormalize_dual
#check @Chan.Proofs.PenInvariantsDual.inv2_penOnlineState_dual
#check @Chan.Proofs.PenInvariantsDual.inv2_penPivots_dual
#check @Chan.Proofs.PenInvariantsDual.inv2_validPenDecomp_dual
#check @Chan.Proofs.PenInvariantsPolarity.inv_p1_stack_bottom_kind
#check @Chan.Proofs.PenInvariantsPolarity.inv_p2_stack_bottom_monotone_replace
#check @Chan.Proofs.PenInvariantsPolarity.inv_p3_penPivots_has_global_best
#check @Chan.Proofs.PenInvariantsPolarity.inv_p3_penPivots_has_global_extreme
#check @Chan.Proofs.PenInvariantsState.item7_penOnlineState_none_equiv
#check @Chan.Proofs.PenInvariantsUniqueness.item5_tu12_unique_decomp
#check @Chan.Proofs.PenInvariantsUniqueness.item6_r10_unique_decomp_disjoint
#check @Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule
open Chan.Defs.Base
section
universe u
variable {P : Type u} [LinearOrder P] (r : PenRule) (bars : List (MergedBar P)) (tie : PenTiePolicy)
example :
    let allPivots := scanLocalFractals bars
    let edge := fun a b => decide (ValidPenPair r bars a b)
    let init := ((allPivots.foldl (penPivots.stepPivots edge) []).head?.map (fun c => (c.first.1 :: c.first.2).reverse)).getD []
    let out := penPivots.saturatePivots tie edge allPivots (2 * allPivots.length ^ 2 + 1) init
    penPivots.penRepair tie edge allPivots none out = none := by exact Chan.Proofs.PenInvariantsBudget.r5_penPivots_budget_sufficient r bars tie
example (h :
    let allPivots := scanLocalFractals bars
    let edge := fun a b => decide (ValidPenPair r bars a b)
    let init := ((allPivots.foldl (penPivots.stepPivots edge) []).head?.map (fun c => (c.first.1 :: c.first.2).reverse)).getD []
    let out := penPivots.saturatePivots tie edge allPivots (2 * allPivots.length ^ 2 + 1) init
    penPivots.penRepair tie edge allPivots none out = none) :
    let allPivots := scanLocalFractals bars
    let edge : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r bars a b)
    penPivots.penRepair tie edge allPivots none (penPivots r bars tie) = none := by exact h
example :
    let allPivots := scanLocalFractals bars
    let edge := fun a b => decide (ValidPenPair r bars a b)
    let init := ((allPivots.foldl (penPivots.stepPivots edge) []).head?.map (fun c => (c.first.1 :: c.first.2).reverse)).getD []
    let out := penPivots.saturatePivots tie edge allPivots (2 * allPivots.length ^ 2 + 1) init
    penPivots.penRepair tie edge allPivots none out = none := by exact Chan.Proofs.PenInvariantsBudget.r5_saturatePivots_reaches_fixpoint r bars tie
example (h :
    let allPivots := scanLocalFractals bars
    let edge := fun a b => decide (ValidPenPair r bars a b)
    let init := ((allPivots.foldl (penPivots.stepPivots edge) []).head?.map (fun c => (c.first.1 :: c.first.2).reverse)).getD []
    let out := penPivots.saturatePivots tie edge allPivots (2 * allPivots.length ^ 2 + 1) init
    penPivots.penRepair tie edge allPivots none out = none) :
    let allPivots := scanLocalFractals bars
    let edge : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r bars a b)
    let init := ((allPivots.foldl (penPivots.stepPivots edge) []).head?.map
      (fun c => (c.first.1 :: c.first.2).reverse)).getD []
    let out := penPivots.saturatePivots tie edge allPivots (2 * allPivots.length ^ 2 + 1) init
    penPivots.penRepair tie edge allPivots none out = none := by exact h
end
open ChanTest.PenInvariantsWitnesses
def top8 := (scanLocalFractals (mkPointBars [0,8,0])).head (by decide)
def top9 := (scanLocalFractals (mkPointBars [0,9,0])).head (by decide)
def botF := (scanLocalFractals (mkPointBars [2,0,2])).head (by decide)
def fr (x : LocalFractal Nat) : PenPivotCluster Nat := ⟨(x, []), []⟩
example : penPivots.betterExtreme top9 top8 = true ∧ penPivots.betterExtreme top9 top9 = false ∧ penPivots.betterExtreme top9 top8 = true := by decide
example : penPivots.rewindPivots (fun _ _ => false) top9 [fr botF, fr top8] = none := by decide
example : (exSaw7.length,exSaw13.length,exClimb14.length,exClimb24.length) = (7,13,14,24) := by decide
example : Chan.Proofs.PenInvariantsPolarity.StackPolInv .top [fr botF, fr top8] := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro c hc m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> simp [fr] at hm <;> subst m <;> decide
example : (repairTrace oldPenRule exSaw7 .preferLater).map (List.map (List.map LocalFractal.center)) = some [[1],[3],[5]] := by decide
def fsG := scanLocalFractals r10GoodBars
def vTop := fsG[1]'(by decide)
def xBot := fsG[2]'(by decide)
def foreignTop := (scanLocalFractals (mkPointBars [0,0,0,0,0,0,0,99,0])).head (by decide)
example : ValidPenPair newPenRule r10GoodBars vTop xBot ∧ vTop.first < foreignTop.first ∧ foreignTop.first < xBot.first ∧ foreignTop.kind = vTop.kind ∧ penPivots.betterExtreme foreignTop vTop = true := by decide
example : ¬ ∃ m : Nat, 5 < m ∧ m ≤ 5 + 0 := by omega
