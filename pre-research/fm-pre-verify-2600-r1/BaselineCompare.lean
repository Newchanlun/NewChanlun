import Lean
import Chan
import Chan.Audit.Literal.DynamicsAndAudit
import Chan.Audit.Literal.MainlinePen
import Chan.Audit.Literal.OrderAndCenter
import Chan.Audit.Literal.PenAndSegment
import Chan.Audit.Literal.SignalsAndLevels
import Chan.Audit.Math.LiteralRefutations
import Chan.Audit.Math.MainlinePenRefutations
import Chan.Audit.Separation.CenterChoice
import Chan.Defs.Alt.Basic
import Chan.Defs.Alt.CutChain
import Chan.Defs.Alt.Zigzag
import Chan.Defs.Base.Fractal
import Chan.Defs.Base.Instance
import Chan.Defs.Base.Kline
import Chan.Defs.Base.Pen
import Chan.Defs.Base.Segment
import Chan.Defs.Center.Center
import Chan.Defs.Dynamics.Divergence
import Chan.Defs.Dynamics.ForceSpec
import Chan.Defs.Dynamics.Potential
import Chan.Defs.Dynamics.StructImpulse
import Chan.Defs.Level.Canonical
import Chan.Defs.Level.CarryNine
import Chan.Defs.Level.CleanSplit
import Chan.Defs.Level.NoCap
import Chan.Defs.Level.Rule
import Chan.Defs.Level.SameLevel
import Chan.Defs.Level.SameLevelSearchLead
import Chan.Defs.Level.Tower
import Chan.Defs.Level.TrendType
import Chan.Defs.Limits.Liveness
import Chan.Defs.Order.Bar
import Chan.Defs.Order.IntervalAlg
import Chan.Defs.Path.History
import Chan.Defs.Path.Symmetry
import Chan.Defs.Signal.Phase
import Chan.Defs.Signal.Points
import Chan.Hypotheses.Dynamics
import Chan.Proofs.CanonicalTowerBase
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.CanonicalTowerHistory
import Chan.Proofs.CleanSplitBase
import Chan.Proofs.CleanSplitLaws
import Chan.Proofs.CleanSplitRelations
import Chan.Proofs.CleanSplitUpper
import Chan.Proofs.DirectionReadersCoupling
import Chan.Proofs.DirectionReadersDefs
import Chan.Proofs.DirectionReadersReachability
import Chan.Proofs.DirectionReadersStructure
import Chan.Proofs.DivergenceCloseout
import Chan.Proofs.DivergenceLimitsBoundedTerm
import Chan.Proofs.DivergenceLimitsExtremeRef
import Chan.Proofs.DivergenceLimitsInternalBranch
import Chan.Proofs.DivergenceLimitsNestedRightEnd
import Chan.Proofs.DivergenceLimitsSmallToBig
import Chan.Proofs.DynamicsCrossing
import Chan.Proofs.Fm10bExpandBranch
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.PenBridge
import Chan.Proofs.PenInvariantsBase
import Chan.Proofs.PenInvariantsBudget
import Chan.Proofs.PenInvariantsDecomp
import Chan.Proofs.PenInvariantsDual
import Chan.Proofs.PenInvariantsOldDecomp
import Chan.Proofs.PenInvariantsPolarity
import Chan.Proofs.PenInvariantsState
import Chan.Proofs.PenInvariantsUniqueness
import Chan.Proofs.PenSublist
import Chan.Proofs.RealEndpoints
import Chan.Proofs.SameLevelSearchLead
import Chan.Proofs.ScanLoopTight
import Chan.Proofs.SegLandBase
import Chan.Proofs.SegLandMain
import Chan.Proofs.SegLandModel
import Chan.Proofs.SegLandPipeline
import Chan.Proofs.SegLandStability
import Chan.Proofs.TowerCloseout
import Chan.Proxy.Ema
import Chan.Proxy.MaArea
import Chan.Proxy.Macd
import Chan.Smoke
import ChanChallenge.BuildAnchor
import ChanDyn.Agents
import ChanDyn.BuildAnchor
import ChanDyn.Field
import ChanDyn.Thrust
import ChanDyn.Well
import ChanExplore
import ChanExplore.Bench
import ChanExplore.BuildAnchor
import ChanExplore.Examples
import ChanExplore.PenBudgetExhaustive
import ChanExplore.Search
import ChanTest.CleanSplitWitnesses
import ChanTest.Closeout2320Regressions
import ChanTest.Closeout2320Witnesses
import ChanTest.Closeout2321Regressions
import ChanTest.Closeout2322Regressions
import ChanTest.Closeout2322Witnesses
import ChanTest.DynamicsCrossingWitnesses
import ChanTest.Fm10bChoiceCases
import ChanTest.Fm10bChoiceSignal
import ChanTest.Fm10bParity
import ChanTest.Fm10bPerfect
import ChanTest.Fm10dBaseRegressions
import ChanTest.Fm10dBaseRegressionsB
import ChanTest.Fm2500RealEndpoints
import ChanTest.Fm2555BridgeFramesWitnesses
import ChanTest.Fm2555CasesWitnesses
import ChanTest.Fm2555CouplingWitnesses
import ChanTest.Fm2555JoinedFrameWitnesses
import ChanTest.Fm2555MatrixAndExtraWitnesses
import ChanTest.Fm2555OscReachabilityWitnesses
import ChanTest.Fm2555StructureWitnesses
import ChanTest.Fm2555TrendReachabilityWitnesses
import ChanTest.Fm2556ExtremeRefWitnesses
import ChanTest.Fm2556InternalBranchWitnesses
import ChanTest.Fm2556NestedAndLimitsWitnesses
import ChanTest.Fm2556Replay2479Witnesses
import ChanTest.Fm2556SmallToBigWitnesses
import ChanTest.PenBridge
import ChanTest.PenInvariantsWitnesses
import ChanTest.Probe
import ChanTest.SameLevelSearchLeadWitnesses
import ChanTest.SegLandCases
import ChanTest.SegLandWitnesses
import Chan.Proofs.OrderIntervals
import ChanTest.OrderIntervalsWitnesses
import Chan.Proofs.HistoryBasics
import Chan.Proofs.SymmetryBasics
import Chan.Proofs.CutChainBasics
open Lean Meta
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def addedNames : List Name := [`Chan.Proofs.OrderIntervals.contains_refl,
`Chan.Proofs.OrderIntervals.contains_trans,
`Chan.Proofs.OrderIntervals.contains_antisymm,
`Chan.Proofs.OrderIntervals.strictUp_irrefl,
`Chan.Proofs.OrderIntervals.strictUp_trans,
`Chan.Proofs.OrderIntervals.contains_or_strict,
`Chan.Proofs.OrderIntervals.strictUp_not_contains,
`Chan.Proofs.OrderIntervals.ofNonemptyInterval_toNonemptyInterval,
`Chan.Proofs.OrderIntervals.toNonemptyInterval_ofNonemptyInterval,
`Chan.Proofs.OrderIntervals.overlaps_iff_exists_common,
`Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi,
`Chan.Proofs.OrderIntervals.overlaps_refl,
`Chan.Proofs.OrderIntervals.overlaps_comm,
`Chan.Proofs.OrderIntervals.overlaps_of_contains,
`Chan.Proofs.OrderIntervals.overlaps_of_touch,
`Chan.Proofs.OrderIntervals.overlaps_iff_not_gap,
`Chan.Proofs.OrderIntervals.gapUp_not_gapDown,
`Chan.Proofs.OrderIntervals.gapUp_imp_strictUp,
`Chan.Proofs.OrderIntervals.interInterval_mem_iff,
`Chan.Proofs.OrderIntervals.interInterval_contained,
`Chan.Proofs.OrderIntervals.interInterval_greatest,
`Chan.Proofs.OrderIntervals.overlapsList_iff_exists_common,
`Chan.Proofs.OrderIntervals.overlapsList_iff_forall_lo_le_hi,
`Chan.Proofs.OrderIntervals.overlapsList_iff_pairwise_overlaps,
`Chan.Proofs.OrderIntervals.overlapsList_nil,
`Chan.Proofs.OrderIntervals.overlapsList_singleton,
`Chan.Proofs.OrderIntervals.overlapsList_perm,
`Chan.Proofs.OrderIntervals.overlapsList_of_superset,
`Chan.Proofs.OrderIntervals.overlapsList?_iff_exists_common,
`Chan.Proofs.OrderIntervals.hullInterval_contains_head,
`Chan.Proofs.OrderIntervals.hullInterval_contains_mem,
`Chan.Proofs.OrderIntervals.hullInterval_least,
`Chan.Proofs.OrderIntervals.hullInterval_lo_attained,
`Chan.Proofs.OrderIntervals.hullInterval_hi_attained,
`Chan.Proofs.OrderIntervals.hullInterval_perm,
`Chan.Proofs.OrderIntervals.relPos_holds,
`Chan.Proofs.OrderIntervals.relPos_eq_of_holds,
`Chan.Proofs.OrderIntervals.relPos_holds_iff,
`Chan.Proofs.OrderIntervals.relPos_swap,
`Chan.Proofs.OrderIntervals.relPos_self,
`Chan.Proofs.OrderIntervals.relPos_separatedUp_iff,
`Chan.Proofs.OrderIntervals.relPos_expansionUp_iff,
`Chan.Proofs.OrderIntervals.relPos_coresOverlap_iff,
`Chan.Proofs.OrderIntervals.relPos_expansion_imp_hulls_overlap,
`Chan.Proofs.OrderIntervals.relPos_of_mapBarEmb,
`Chan.Proofs.OrderIntervals.relPos_of_dualBar,
`Chan.Proofs.OrderIntervals.mapBar_contains,
`Chan.Proofs.OrderIntervals.mapBar_overlaps,
`Chan.Proofs.OrderIntervals.mapBar_overlapsList,
`Chan.Proofs.OrderIntervals.mapBar_hullInterval,
`Chan.Proofs.OrderIntervals.mapBar_gap_reflect,
`ChanTest.OrderIntervalsWitnesses.flat_loses_gapUp,
`ChanTest.OrderIntervalsWitnesses.flat_loses_gapDown,
`ChanTest.OrderIntervalsWitnesses.joined_three_no_common,
`ChanTest.OrderIntervalsWitnesses.touch_single_price,
`ChanTest.OrderIntervalsWitnesses.joined_three_single_price,
`Chan.Proofs.HistoryBasics.confirmed_append,
`Chan.Proofs.HistoryBasics.confirmed_of_isPrefix,
`Chan.Proofs.HistoryBasics.confirmed_iff_forall_extension,
`Chan.Proofs.HistoryBasics.confirmedOn_of_confirmed,
`Chan.Proofs.HistoryBasics.confirmed_iff_forall_confirmedOn,
`Chan.Proofs.HistoryBasics.pendingCandidates_mem,
`Chan.Proofs.HistoryBasics.pendingCandidates_witness,
`Chan.Proofs.HistoryBasics.finiteImage_values_perm,
`Chan.Proofs.HistoryBasics.confirmed_iff_values_eq_singleton,
`Chan.Proofs.HistoryBasics.sampleCandidatesOn_subset,
`Chan.Proofs.HistoryBasics.sampleCandidatesOn_nodup,
`Chan.Proofs.HistoryBasics.revision_rewritten_eq_zero_iff,
`Chan.Proofs.HistoryBasics.revision_deepest_eq_none_iff,
`Chan.Proofs.HistoryBasics.revision_zero_of_confirmed,
`Chan.Proofs.HistoryBasics.revision_nil_tail,
`Chan.Proofs.HistoryBasics.revision_rewritten_le,
`Chan.Proofs.HistoryBasics.revision_deepest_spec,
`Chan.Proofs.HistoryBasics.revision_unbounded,
`Chan.Proofs.HistoryBasics.delayedCausal_succ,
`Chan.Proofs.HistoryBasics.delayedCausal_of_le,
`Chan.Proofs.HistoryBasics.delayedCausal_iff_confirmed,
`Chan.Proofs.HistoryBasics.delayedCausalOn_of_delayedCausal,
`Chan.Proofs.HistoryBasics.not_delayedCausal_length,
`Chan.Proofs.HistoryBasics.limitStableTo_unique,
`Chan.Proofs.HistoryBasics.limitStableTo_of_confirmed_prefix,
`Chan.Proofs.HistoryBasics.limitStableTo_iff_stableBetween,
`Chan.Proofs.HistoryBasics.limitStableTo_iff_spectrum_singleton,
`Chan.Proofs.SymmetryBasics.dualBar_injective,
`Chan.Proofs.SymmetryBasics.dualBar_dualBar,
`Chan.Proofs.SymmetryBasics.dualBar_contains,
`Chan.Proofs.SymmetryBasics.dualBar_gapUp,
`Chan.Proofs.SymmetryBasics.dualBar_gapDown,
`Chan.Proofs.SymmetryBasics.dualBar_strictUp,
`Chan.Proofs.SymmetryBasics.dualBar_strictDown,
`Chan.Proofs.SymmetryBasics.emb_injective,
`Chan.Proofs.SymmetryBasics.emb_strictMono,
`Chan.Proofs.SymmetryBasics.mapBarEmb_injective,
`Chan.Proofs.SymmetryBasics.mapBarEmb_id,
`Chan.Proofs.SymmetryBasics.mapBarEmb_comp,
`Chan.Proofs.SymmetryBasics.mapBarEmb_dualBar,
`Chan.Proofs.SymmetryBasics.mapBarEmb_eq_mapBar,
`Chan.Proofs.SymmetryBasics.mapBarEmb_contains,
`Chan.Proofs.SymmetryBasics.mapBarEmb_gapUp,
`Chan.Proofs.SymmetryBasics.mapBarEmb_gapDown,
`Chan.Proofs.SymmetryBasics.mapBarEmb_strictUp,
`Chan.Proofs.SymmetryBasics.mapBarEmb_strictDown,
`Chan.Proofs.SymmetryBasics.mapBarEmb_strictAbove,
`Chan.Proofs.SymmetryBasics.mapBarEmb_strictBelow,
`Chan.Proofs.SymmetryBasics.sameOrderType_refl,
`Chan.Proofs.SymmetryBasics.sameOrderType_symm,
`Chan.Proofs.SymmetryBasics.sameOrderType_trans,
`Chan.Proofs.SymmetryBasics.sameOrderType_map_emb,
`Chan.Proofs.SymmetryBasics.compress_sameOrderType,
`Chan.Proofs.SymmetryBasics.sameOrderType_overlaps,
`Chan.Proofs.SymmetryBasics.sameOrderType_overlapsList?,
`Chan.Proofs.SymmetryBasics.common_bar_model,
`Chan.Proofs.SymmetryBasics.bar_natural_invariant,
`Chan.Proofs.SymmetryBasics.small_model_reduction,
`Chan.Proofs.SymmetryBasics.nonnatural_witness,
`Chan.Proofs.CutChainBasics.blocksOf_length,
`Chan.Proofs.CutChainBasics.blocksOf_lt,
`Chan.Proofs.CutChainBasics.blocksOf_bounded,
`Chan.Proofs.CutChainBasics.blocksOf_pairwise_disjoint,
`Chan.Proofs.CutChainBasics.blocksOf_length_le,
`Chan.Proofs.CutChainBasics.blocksOf_unique_cover,
`Chan.Proofs.CutChainBasics.blocksOf_cover_iff,
`Chan.Proofs.CutChainBasics.nested_trans,
`Chan.Proofs.CutChainBasics.nestedCuts_laminar,
`Chan.Proofs.CutChainBasics.upper_block_union_of_lower,
`Chan.Proofs.CutChainBasics.multiAddress_length,
`Chan.Proofs.CutChainBasics.multiAddress_some_iff,
`Chan.Proofs.CutChainBasics.multiAddress_none_iff,
`Chan.Proofs.CutChainBasics.multiAddress_mono,
`Chan.Proofs.CutChainBasics.multiAddress_upper_some_imp_lower,
`Chan.Proofs.CutChainBasics.threeFold_blocks_mul_le,
`Chan.Proofs.CutChainBasics.threeFold_blocks_pow_le,
`Chan.Proofs.CutChainBasics.threeFold_depth_bound]
def baseMods : List Name := [`Chan, `Chan.Audit.Literal.DynamicsAndAudit, `Chan.Audit.Literal.MainlinePen, `Chan.Audit.Literal.OrderAndCenter, `Chan.Audit.Literal.PenAndSegment, `Chan.Audit.Literal.SignalsAndLevels, `Chan.Audit.Math.LiteralRefutations, `Chan.Audit.Math.MainlinePenRefutations, `Chan.Audit.Separation.CenterChoice, `Chan.Defs.Alt.Basic, `Chan.Defs.Alt.CutChain, `Chan.Defs.Alt.Zigzag, `Chan.Defs.Base.Fractal, `Chan.Defs.Base.Instance, `Chan.Defs.Base.Kline, `Chan.Defs.Base.Pen, `Chan.Defs.Base.Segment, `Chan.Defs.Center.Center, `Chan.Defs.Dynamics.Divergence, `Chan.Defs.Dynamics.ForceSpec, `Chan.Defs.Dynamics.Potential, `Chan.Defs.Dynamics.StructImpulse, `Chan.Defs.Level.Canonical, `Chan.Defs.Level.CarryNine, `Chan.Defs.Level.CleanSplit, `Chan.Defs.Level.NoCap, `Chan.Defs.Level.Rule, `Chan.Defs.Level.SameLevel, `Chan.Defs.Level.SameLevelSearchLead, `Chan.Defs.Level.Tower, `Chan.Defs.Level.TrendType, `Chan.Defs.Limits.Liveness, `Chan.Defs.Order.Bar, `Chan.Defs.Order.IntervalAlg, `Chan.Defs.Path.History, `Chan.Defs.Path.Symmetry, `Chan.Defs.Signal.Phase, `Chan.Defs.Signal.Points, `Chan.Hypotheses.Dynamics, `Chan.Proofs.CanonicalTowerBase, `Chan.Proofs.CanonicalTowerExistence, `Chan.Proofs.CanonicalTowerHistory, `Chan.Proofs.CleanSplitBase, `Chan.Proofs.CleanSplitLaws, `Chan.Proofs.CleanSplitRelations, `Chan.Proofs.CleanSplitUpper, `Chan.Proofs.DirectionReadersCoupling, `Chan.Proofs.DirectionReadersDefs, `Chan.Proofs.DirectionReadersReachability, `Chan.Proofs.DirectionReadersStructure, `Chan.Proofs.DivergenceCloseout, `Chan.Proofs.DivergenceLimitsBoundedTerm, `Chan.Proofs.DivergenceLimitsExtremeRef, `Chan.Proofs.DivergenceLimitsInternalBranch, `Chan.Proofs.DivergenceLimitsNestedRightEnd, `Chan.Proofs.DivergenceLimitsSmallToBig, `Chan.Proofs.DynamicsCrossing, `Chan.Proofs.Fm10bExpandBranch, `Chan.Proofs.InterfaceLaws, `Chan.Proofs.PenBridge, `Chan.Proofs.PenInvariantsBase, `Chan.Proofs.PenInvariantsBudget, `Chan.Proofs.PenInvariantsDecomp, `Chan.Proofs.PenInvariantsDual, `Chan.Proofs.PenInvariantsOldDecomp, `Chan.Proofs.PenInvariantsPolarity, `Chan.Proofs.PenInvariantsState, `Chan.Proofs.PenInvariantsUniqueness, `Chan.Proofs.PenSublist, `Chan.Proofs.RealEndpoints, `Chan.Proofs.SameLevelSearchLead, `Chan.Proofs.ScanLoopTight, `Chan.Proofs.SegLandBase, `Chan.Proofs.SegLandMain, `Chan.Proofs.SegLandModel, `Chan.Proofs.SegLandPipeline, `Chan.Proofs.SegLandStability, `Chan.Proofs.TowerCloseout, `Chan.Proxy.Ema, `Chan.Proxy.MaArea, `Chan.Proxy.Macd, `Chan.Smoke, `ChanChallenge.BuildAnchor, `ChanDyn.Agents, `ChanDyn.BuildAnchor, `ChanDyn.Field, `ChanDyn.Thrust, `ChanDyn.Well, `ChanExplore, `ChanExplore.Bench, `ChanExplore.BuildAnchor, `ChanExplore.Examples, `ChanExplore.PenBudgetExhaustive, `ChanExplore.Search, `ChanTest.CleanSplitWitnesses, `ChanTest.Closeout2320Regressions, `ChanTest.Closeout2320Witnesses, `ChanTest.Closeout2321Regressions, `ChanTest.Closeout2322Regressions, `ChanTest.Closeout2322Witnesses, `ChanTest.DynamicsCrossingWitnesses, `ChanTest.Fm10bChoiceCases, `ChanTest.Fm10bChoiceSignal, `ChanTest.Fm10bParity, `ChanTest.Fm10bPerfect, `ChanTest.Fm10dBaseRegressions, `ChanTest.Fm10dBaseRegressionsB, `ChanTest.Fm2500RealEndpoints, `ChanTest.Fm2555BridgeFramesWitnesses, `ChanTest.Fm2555CasesWitnesses, `ChanTest.Fm2555CouplingWitnesses, `ChanTest.Fm2555JoinedFrameWitnesses, `ChanTest.Fm2555MatrixAndExtraWitnesses, `ChanTest.Fm2555OscReachabilityWitnesses, `ChanTest.Fm2555StructureWitnesses, `ChanTest.Fm2555TrendReachabilityWitnesses, `ChanTest.Fm2556ExtremeRefWitnesses, `ChanTest.Fm2556InternalBranchWitnesses, `ChanTest.Fm2556NestedAndLimitsWitnesses, `ChanTest.Fm2556Replay2479Witnesses, `ChanTest.Fm2556SmallToBigWitnesses, `ChanTest.PenBridge, `ChanTest.PenInvariantsWitnesses, `ChanTest.Probe, `ChanTest.SameLevelSearchLeadWitnesses, `ChanTest.SegLandCases, `ChanTest.SegLandWitnesses]

run_meta do
  let e ← getEnv
  let mut olds : Array ConstantInfo := #[]
  for (n, v) in e.constants.toList do
    if isPrivateName n || n.isInternal then continue
    let some idx := e.getModuleIdxFor? n | continue
    if !(baseMods.contains e.header.moduleNames[idx]!) then continue
    if let .thmInfo _ := v then olds := olds.push v
  logInfo m!"基线模块 {baseMods.length} 公开定理常量 {olds.size} 候选 {addedNames.length}"
  for n in addedNames do
    let a ← getConstInfo n
    for b in olds do
      if a.levelParams.length != b.levelParams.length then continue
      let ok ← withoutModifyingState do
        let us ← b.levelParams.mapM fun _ => mkFreshLevelMVar
        withTransparency .all <| isDefEq a.type (b.type.instantiateLevelParams b.levelParams us)
      if ok then logInfo m!"同型 {n} : {b.name}"
  logInfo "比对结束"

#check Chan.Proofs.InterfaceLaws.emb_lt_iff
#check Chan.Proofs.InterfaceLaws.mapBarEmb_overlaps
#check Chan.Proofs.InterfaceLaws.mapBarEmb_hullInterval
#check Chan.Proofs.InterfaceLaws.mapBarEmb_overlapsList
#check Chan.Proofs.InterfaceLaws.relPos_mapEmb
#check Chan.Proofs.SegLand.hullInterval_extrema
#check Chan.Defs.Order.RelPos.Holds
