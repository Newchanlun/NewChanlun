import Lean
import Chan.Proofs.OrderIntervals
import Fm12Stmts
import ChanTest.OrderIntervalsWitnesses
import Fm12Witnesses
import Chan.Proofs.HistoryBasics
import Fm13Stmts
import Chan.Proofs.SymmetryBasics
import Fm14Frozen
import Chan.Proofs.CutChainBasics
import Fm15AFrozen
open Lean Meta
def verifyFrozen (actual expected : Name) (body : Bool) : MetaM Unit := do
  let a ← getConstInfo actual
  let b ← getConstInfo expected
  unless a.levelParams.length == b.levelParams.length do
    throwError "宇宙参数数不同 {actual}"
  let us := a.levelParams.map mkLevelParam
  let same (x y : Expr) := withTransparency .all <| isDefEq x (y.instantiateLevelParams b.levelParams us)
  unless ← same a.type b.type do throwError "类型不同 {actual}"
  if body then
    let some x := a.value? | throwError "没有入库定义体 {actual}"
    let some y := b.value? | throwError "没有冻结定义体 {expected}"
    unless ← same x y do throwError "定义体不同 {actual}"
  logInfo m!"核同 {actual}"


run_meta verifyFrozen `Chan.Proofs.OrderIntervals.contains_refl `Review2600.Chan.Proofs.OrderIntervals.contains_refl false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.contains_trans `Review2600.Chan.Proofs.OrderIntervals.contains_trans false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.contains_antisymm `Review2600.Chan.Proofs.OrderIntervals.contains_antisymm false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.strictUp_irrefl `Review2600.Chan.Proofs.OrderIntervals.strictUp_irrefl false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.strictUp_trans `Review2600.Chan.Proofs.OrderIntervals.strictUp_trans false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.contains_or_strict `Review2600.Chan.Proofs.OrderIntervals.contains_or_strict false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.strictUp_not_contains `Review2600.Chan.Proofs.OrderIntervals.strictUp_not_contains false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.ofNonemptyInterval_toNonemptyInterval `Review2600.Chan.Proofs.OrderIntervals.ofNonemptyInterval_toNonemptyInterval false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.toNonemptyInterval_ofNonemptyInterval `Review2600.Chan.Proofs.OrderIntervals.toNonemptyInterval_ofNonemptyInterval false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.overlaps_iff_exists_common `Review2600.Chan.Proofs.OrderIntervals.overlaps_iff_exists_common false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi `Review2600.Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.overlaps_refl `Review2600.Chan.Proofs.OrderIntervals.overlaps_refl false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.overlaps_comm `Review2600.Chan.Proofs.OrderIntervals.overlaps_comm false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.overlaps_of_contains `Review2600.Chan.Proofs.OrderIntervals.overlaps_of_contains false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.overlaps_of_touch `Review2600.Chan.Proofs.OrderIntervals.overlaps_of_touch false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.overlaps_iff_not_gap `Review2600.Chan.Proofs.OrderIntervals.overlaps_iff_not_gap false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.gapUp_not_gapDown `Review2600.Chan.Proofs.OrderIntervals.gapUp_not_gapDown false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.gapUp_imp_strictUp `Review2600.Chan.Proofs.OrderIntervals.gapUp_imp_strictUp false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.interInterval_mem_iff `Review2600.Chan.Proofs.OrderIntervals.interInterval_mem_iff false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.interInterval_contained `Review2600.Chan.Proofs.OrderIntervals.interInterval_contained false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.interInterval_greatest `Review2600.Chan.Proofs.OrderIntervals.interInterval_greatest false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.overlapsList_iff_exists_common `Review2600.Chan.Proofs.OrderIntervals.overlapsList_iff_exists_common false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.overlapsList_iff_forall_lo_le_hi `Review2600.Chan.Proofs.OrderIntervals.overlapsList_iff_forall_lo_le_hi false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.overlapsList_iff_pairwise_overlaps `Review2600.Chan.Proofs.OrderIntervals.overlapsList_iff_pairwise_overlaps false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.overlapsList_nil `Review2600.Chan.Proofs.OrderIntervals.overlapsList_nil false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.overlapsList_singleton `Review2600.Chan.Proofs.OrderIntervals.overlapsList_singleton false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.overlapsList_perm `Review2600.Chan.Proofs.OrderIntervals.overlapsList_perm false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.overlapsList_of_superset `Review2600.Chan.Proofs.OrderIntervals.overlapsList_of_superset false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.overlapsList?_iff_exists_common `Review2600.Chan.Proofs.OrderIntervals.overlapsList?_iff_exists_common false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.hullInterval_contains_head `Review2600.Chan.Proofs.OrderIntervals.hullInterval_contains_head false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.hullInterval_contains_mem `Review2600.Chan.Proofs.OrderIntervals.hullInterval_contains_mem false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.hullInterval_least `Review2600.Chan.Proofs.OrderIntervals.hullInterval_least false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.hullInterval_lo_attained `Review2600.Chan.Proofs.OrderIntervals.hullInterval_lo_attained false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.hullInterval_hi_attained `Review2600.Chan.Proofs.OrderIntervals.hullInterval_hi_attained false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.hullInterval_perm `Review2600.Chan.Proofs.OrderIntervals.hullInterval_perm false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.relPos_holds `Review2600.Chan.Proofs.OrderIntervals.relPos_holds false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.relPos_eq_of_holds `Review2600.Chan.Proofs.OrderIntervals.relPos_eq_of_holds false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.relPos_holds_iff `Review2600.Chan.Proofs.OrderIntervals.relPos_holds_iff false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.relPosSwap `Review2600.Chan.Proofs.OrderIntervals.relPosSwap true
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.relPos_swap `Review2600.Chan.Proofs.OrderIntervals.relPos_swap false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.relPos_self `Review2600.Chan.Proofs.OrderIntervals.relPos_self false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.relPos_separatedUp_iff `Review2600.Chan.Proofs.OrderIntervals.relPos_separatedUp_iff false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.relPos_expansionUp_iff `Review2600.Chan.Proofs.OrderIntervals.relPos_expansionUp_iff false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.relPos_coresOverlap_iff `Review2600.Chan.Proofs.OrderIntervals.relPos_coresOverlap_iff false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.relPos_expansion_imp_hulls_overlap `Review2600.Chan.Proofs.OrderIntervals.relPos_expansion_imp_hulls_overlap false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.relPos_of_mapBarEmb `Review2600.Chan.Proofs.OrderIntervals.relPos_of_mapBarEmb false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.relPos_of_dualBar `Review2600.Chan.Proofs.OrderIntervals.relPos_of_dualBar false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.mapBar_contains `Review2600.Chan.Proofs.OrderIntervals.mapBar_contains false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.mapBar_overlaps `Review2600.Chan.Proofs.OrderIntervals.mapBar_overlaps false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.mapBar_overlapsList `Review2600.Chan.Proofs.OrderIntervals.mapBar_overlapsList false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.mapBar_hullInterval `Review2600.Chan.Proofs.OrderIntervals.mapBar_hullInterval false
run_meta verifyFrozen `Chan.Proofs.OrderIntervals.mapBar_gap_reflect `Review2600.Chan.Proofs.OrderIntervals.mapBar_gap_reflect false
run_meta verifyFrozen `ChanTest.OrderIntervalsWitnesses.Price `Review2600.ChanTest.OrderIntervalsWitnesses.Price true
run_meta verifyFrozen `ChanTest.OrderIntervalsWitnesses.point `Review2600.ChanTest.OrderIntervalsWitnesses.point true
run_meta verifyFrozen `ChanTest.OrderIntervalsWitnesses.flat `Review2600.ChanTest.OrderIntervalsWitnesses.flat true
run_meta verifyFrozen `ChanTest.OrderIntervalsWitnesses.seg `Review2600.ChanTest.OrderIntervalsWitnesses.seg true
run_meta verifyFrozen `ChanTest.OrderIntervalsWitnesses.flat_loses_gapUp `Review2600.ChanTest.OrderIntervalsWitnesses.flat_loses_gapUp false
run_meta verifyFrozen `ChanTest.OrderIntervalsWitnesses.flat_loses_gapDown `Review2600.ChanTest.OrderIntervalsWitnesses.flat_loses_gapDown false
run_meta verifyFrozen `ChanTest.OrderIntervalsWitnesses.joined_three_no_common `Review2600.ChanTest.OrderIntervalsWitnesses.joined_three_no_common false
run_meta verifyFrozen `ChanTest.OrderIntervalsWitnesses.touch_single_price `Review2600.ChanTest.OrderIntervalsWitnesses.touch_single_price false
run_meta verifyFrozen `ChanTest.OrderIntervalsWitnesses.joined_three_single_price `Review2600.ChanTest.OrderIntervalsWitnesses.joined_three_single_price false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.confirmed_append `Review2600.Chan.Proofs.HistoryBasics.confirmed_append false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.confirmed_of_isPrefix `Review2600.Chan.Proofs.HistoryBasics.confirmed_of_isPrefix false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.confirmed_iff_forall_extension `Review2600.Chan.Proofs.HistoryBasics.confirmed_iff_forall_extension false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.confirmedOn_of_confirmed `Review2600.Chan.Proofs.HistoryBasics.confirmedOn_of_confirmed false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.confirmed_iff_forall_confirmedOn `Review2600.Chan.Proofs.HistoryBasics.confirmed_iff_forall_confirmedOn false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.pendingCandidates_mem `Review2600.Chan.Proofs.HistoryBasics.pendingCandidates_mem false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.pendingCandidates_witness `Review2600.Chan.Proofs.HistoryBasics.pendingCandidates_witness false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.finiteImage_values_perm `Review2600.Chan.Proofs.HistoryBasics.finiteImage_values_perm false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.confirmed_iff_values_eq_singleton `Review2600.Chan.Proofs.HistoryBasics.confirmed_iff_values_eq_singleton false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.sampleCandidatesOn_subset `Review2600.Chan.Proofs.HistoryBasics.sampleCandidatesOn_subset false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.sampleCandidatesOn_nodup `Review2600.Chan.Proofs.HistoryBasics.sampleCandidatesOn_nodup false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.revision_rewritten_eq_zero_iff `Review2600.Chan.Proofs.HistoryBasics.revision_rewritten_eq_zero_iff false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.revision_deepest_eq_none_iff `Review2600.Chan.Proofs.HistoryBasics.revision_deepest_eq_none_iff false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.revision_zero_of_confirmed `Review2600.Chan.Proofs.HistoryBasics.revision_zero_of_confirmed false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.revision_nil_tail `Review2600.Chan.Proofs.HistoryBasics.revision_nil_tail false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.revision_rewritten_le `Review2600.Chan.Proofs.HistoryBasics.revision_rewritten_le false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.revision_deepest_spec `Review2600.Chan.Proofs.HistoryBasics.revision_deepest_spec false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.revision_unbounded `Review2600.Chan.Proofs.HistoryBasics.revision_unbounded false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.delayedCausal_succ `Review2600.Chan.Proofs.HistoryBasics.delayedCausal_succ false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.delayedCausal_of_le `Review2600.Chan.Proofs.HistoryBasics.delayedCausal_of_le false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.delayedCausal_iff_confirmed `Review2600.Chan.Proofs.HistoryBasics.delayedCausal_iff_confirmed false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.delayedCausalOn_of_delayedCausal `Review2600.Chan.Proofs.HistoryBasics.delayedCausalOn_of_delayedCausal false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.not_delayedCausal_length `Review2600.Chan.Proofs.HistoryBasics.not_delayedCausal_length false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.limitStableTo_unique `Review2600.Chan.Proofs.HistoryBasics.limitStableTo_unique false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.limitStableTo_of_confirmed_prefix `Review2600.Chan.Proofs.HistoryBasics.limitStableTo_of_confirmed_prefix false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.limitStableTo_iff_stableBetween `Review2600.Chan.Proofs.HistoryBasics.limitStableTo_iff_stableBetween false
run_meta verifyFrozen `Chan.Proofs.HistoryBasics.limitStableTo_iff_spectrum_singleton `Review2600.Chan.Proofs.HistoryBasics.limitStableTo_iff_spectrum_singleton false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.embId `Review2600.Chan.Proofs.SymmetryBasics.embId true
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.embComp `Review2600.Chan.Proofs.SymmetryBasics.embComp true
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.embDual `Review2600.Chan.Proofs.SymmetryBasics.embDual true
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.embUndual `Review2600.Chan.Proofs.SymmetryBasics.embUndual true
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.embQuantizer `Review2600.Chan.Proofs.SymmetryBasics.embQuantizer true
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.SameOrderType `Review2600.Chan.Proofs.SymmetryBasics.SameOrderType true
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.dualBar_injective `Review2600.Chan.Proofs.SymmetryBasics.dualBar_injective false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.dualBar_dualBar `Review2600.Chan.Proofs.SymmetryBasics.dualBar_dualBar false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.dualBar_contains `Review2600.Chan.Proofs.SymmetryBasics.dualBar_contains false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.dualBar_gapUp `Review2600.Chan.Proofs.SymmetryBasics.dualBar_gapUp false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.dualBar_gapDown `Review2600.Chan.Proofs.SymmetryBasics.dualBar_gapDown false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.dualBar_strictUp `Review2600.Chan.Proofs.SymmetryBasics.dualBar_strictUp false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.dualBar_strictDown `Review2600.Chan.Proofs.SymmetryBasics.dualBar_strictDown false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.emb_injective `Review2600.Chan.Proofs.SymmetryBasics.emb_injective false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.emb_strictMono `Review2600.Chan.Proofs.SymmetryBasics.emb_strictMono false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.mapBarEmb_injective `Review2600.Chan.Proofs.SymmetryBasics.mapBarEmb_injective false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.mapBarEmb_id `Review2600.Chan.Proofs.SymmetryBasics.mapBarEmb_id false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.mapBarEmb_comp `Review2600.Chan.Proofs.SymmetryBasics.mapBarEmb_comp false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.mapBarEmb_dualBar `Review2600.Chan.Proofs.SymmetryBasics.mapBarEmb_dualBar false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.mapBarEmb_eq_mapBar `Review2600.Chan.Proofs.SymmetryBasics.mapBarEmb_eq_mapBar false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.mapBarEmb_contains `Review2600.Chan.Proofs.SymmetryBasics.mapBarEmb_contains false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.mapBarEmb_gapUp `Review2600.Chan.Proofs.SymmetryBasics.mapBarEmb_gapUp false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.mapBarEmb_gapDown `Review2600.Chan.Proofs.SymmetryBasics.mapBarEmb_gapDown false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.mapBarEmb_strictUp `Review2600.Chan.Proofs.SymmetryBasics.mapBarEmb_strictUp false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.mapBarEmb_strictDown `Review2600.Chan.Proofs.SymmetryBasics.mapBarEmb_strictDown false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.mapBarEmb_strictAbove `Review2600.Chan.Proofs.SymmetryBasics.mapBarEmb_strictAbove false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.mapBarEmb_strictBelow `Review2600.Chan.Proofs.SymmetryBasics.mapBarEmb_strictBelow false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.sameOrderType_refl `Review2600.Chan.Proofs.SymmetryBasics.sameOrderType_refl false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.sameOrderType_symm `Review2600.Chan.Proofs.SymmetryBasics.sameOrderType_symm false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.sameOrderType_trans `Review2600.Chan.Proofs.SymmetryBasics.sameOrderType_trans false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.sameOrderType_map_emb `Review2600.Chan.Proofs.SymmetryBasics.sameOrderType_map_emb false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.compress_sameOrderType `Review2600.Chan.Proofs.SymmetryBasics.compress_sameOrderType false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.sameOrderType_overlaps `Review2600.Chan.Proofs.SymmetryBasics.sameOrderType_overlaps false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.sameOrderType_overlapsList? `Review2600.Chan.Proofs.SymmetryBasics.sameOrderType_overlapsList? false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.BarImage `Review2600.Chan.Proofs.SymmetryBasics.BarImage true
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.HasBelow `Review2600.Chan.Proofs.SymmetryBasics.HasBelow true
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.common_bar_model `Review2600.Chan.Proofs.SymmetryBasics.common_bar_model false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.bar_natural_invariant `Review2600.Chan.Proofs.SymmetryBasics.bar_natural_invariant false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.small_model_reduction `Review2600.Chan.Proofs.SymmetryBasics.small_model_reduction false
run_meta verifyFrozen `Chan.Proofs.SymmetryBasics.nonnatural_witness `Review2600.Chan.Proofs.SymmetryBasics.nonnatural_witness false
run_meta verifyFrozen `Chan.Proofs.CutChainBasics.blocksOf `Review2600.Chan.Proofs.CutChainBasics.blocksOf true
run_meta verifyFrozen `Chan.Proofs.CutChainBasics.allBlocks `Review2600.Chan.Proofs.CutChainBasics.allBlocks true
run_meta verifyFrozen `Chan.Proofs.CutChainBasics.ThreeFold `Review2600.Chan.Proofs.CutChainBasics.ThreeFold true
run_meta verifyFrozen `Chan.Proofs.CutChainBasics.blocksOf_length `Review2600.Chan.Proofs.CutChainBasics.blocksOf_length false
run_meta verifyFrozen `Chan.Proofs.CutChainBasics.blocksOf_lt `Review2600.Chan.Proofs.CutChainBasics.blocksOf_lt false
run_meta verifyFrozen `Chan.Proofs.CutChainBasics.blocksOf_bounded `Review2600.Chan.Proofs.CutChainBasics.blocksOf_bounded false
run_meta verifyFrozen `Chan.Proofs.CutChainBasics.blocksOf_pairwise_disjoint `Review2600.Chan.Proofs.CutChainBasics.blocksOf_pairwise_disjoint false
run_meta verifyFrozen `Chan.Proofs.CutChainBasics.blocksOf_length_le `Review2600.Chan.Proofs.CutChainBasics.blocksOf_length_le false
run_meta verifyFrozen `Chan.Proofs.CutChainBasics.blocksOf_unique_cover `Review2600.Chan.Proofs.CutChainBasics.blocksOf_unique_cover false
run_meta verifyFrozen `Chan.Proofs.CutChainBasics.blocksOf_cover_iff `Review2600.Chan.Proofs.CutChainBasics.blocksOf_cover_iff false
run_meta verifyFrozen `Chan.Proofs.CutChainBasics.nested_trans `Review2600.Chan.Proofs.CutChainBasics.nested_trans false
run_meta verifyFrozen `Chan.Proofs.CutChainBasics.nestedCuts_laminar `Review2600.Chan.Proofs.CutChainBasics.nestedCuts_laminar false
run_meta verifyFrozen `Chan.Proofs.CutChainBasics.upper_block_union_of_lower `Review2600.Chan.Proofs.CutChainBasics.upper_block_union_of_lower false
run_meta verifyFrozen `Chan.Proofs.CutChainBasics.multiAddress_length `Review2600.Chan.Proofs.CutChainBasics.multiAddress_length false
run_meta verifyFrozen `Chan.Proofs.CutChainBasics.multiAddress_some_iff `Review2600.Chan.Proofs.CutChainBasics.multiAddress_some_iff false
run_meta verifyFrozen `Chan.Proofs.CutChainBasics.multiAddress_none_iff `Review2600.Chan.Proofs.CutChainBasics.multiAddress_none_iff false
run_meta verifyFrozen `Chan.Proofs.CutChainBasics.multiAddress_mono `Review2600.Chan.Proofs.CutChainBasics.multiAddress_mono false
run_meta verifyFrozen `Chan.Proofs.CutChainBasics.multiAddress_upper_some_imp_lower `Review2600.Chan.Proofs.CutChainBasics.multiAddress_upper_some_imp_lower false
run_meta verifyFrozen `Chan.Proofs.CutChainBasics.threeFold_blocks_mul_le `Review2600.Chan.Proofs.CutChainBasics.threeFold_blocks_mul_le false
run_meta verifyFrozen `Chan.Proofs.CutChainBasics.threeFold_blocks_pow_le `Review2600.Chan.Proofs.CutChainBasics.threeFold_blocks_pow_le false
run_meta verifyFrozen `Chan.Proofs.CutChainBasics.threeFold_depth_bound `Review2600.Chan.Proofs.CutChainBasics.threeFold_depth_bound false
