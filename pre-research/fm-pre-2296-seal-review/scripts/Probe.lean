module
import Lean
import all Chan.Audit.Literal.DynamicsAndAudit
import all Chan.Audit.Literal.MainlinePen
import all Chan.Audit.Literal.OrderAndCenter
import all Chan.Audit.Literal.PenAndSegment
import all Chan.Audit.Literal.SignalsAndLevels
import all Chan.Audit.Math.LiteralRefutations
import all Chan.Audit.Math.MainlinePenRefutations
import all Chan.Audit.Separation.CenterChoice
import all Chan.Defs.Alt.Basic
import all Chan.Defs.Alt.CutChain
import all Chan.Defs.Alt.Zigzag
import all Chan.Defs.Base.Fractal
import all Chan.Defs.Base.Instance
import all Chan.Defs.Base.Kline
import all Chan.Defs.Base.Pen
import all Chan.Defs.Base.Segment
import all Chan.Defs.Center.Center
import all Chan.Defs.Dynamics.Divergence
import all Chan.Defs.Dynamics.ForceSpec
import all Chan.Defs.Dynamics.Potential
import all Chan.Defs.Dynamics.StructImpulse
import all Chan.Defs.Level.Canonical
import all Chan.Defs.Level.CarryNine
import all Chan.Defs.Level.CleanSplit
import all Chan.Defs.Level.NoCap
import all Chan.Defs.Level.Rule
import all Chan.Defs.Level.SameLevel
import all Chan.Defs.Level.SameLevelSearchLead
import all Chan.Defs.Level.Tower
import all Chan.Defs.Level.TrendType
import all Chan.Defs.Limits.Liveness
import all Chan.Defs.Order.Bar
import all Chan.Defs.Order.IntervalAlg
import all Chan.Defs.Path.History
import all Chan.Defs.Path.Symmetry
import all Chan.Defs.Signal.Phase
import all Chan.Defs.Signal.Points
import all Chan.Hypotheses.Dynamics
import all Chan.Proofs.CanonicalTowerBase
import all Chan.Proofs.CanonicalTowerExistence
import all Chan.Proofs.CanonicalTowerHistory
import all Chan.Proofs.CleanSplitBase
import all Chan.Proofs.CleanSplitLaws
import all Chan.Proofs.CleanSplitRelations
import all Chan.Proofs.CleanSplitUpper
import all Chan.Proofs.DirectionReadersCoupling
import all Chan.Proofs.DirectionReadersDefs
import all Chan.Proofs.DirectionReadersReachability
import all Chan.Proofs.DirectionReadersStructure
import all Chan.Proofs.DivergenceCloseout
import all Chan.Proofs.DivergenceLimitsBoundedTerm
import all Chan.Proofs.DivergenceLimitsExtremeRef
import all Chan.Proofs.DivergenceLimitsInternalBranch
import all Chan.Proofs.DivergenceLimitsNestedRightEnd
import all Chan.Proofs.DivergenceLimitsSmallToBig
import all Chan.Proofs.DynamicsCrossing
import all Chan.Proofs.Fm10bExpandBranch
import all Chan.Proofs.InterfaceLaws
import all Chan.Proofs.PenBridge
import all Chan.Proofs.PenInvariantsBase
import all Chan.Proofs.PenInvariantsBudget
import all Chan.Proofs.PenInvariantsDecomp
import all Chan.Proofs.PenInvariantsDual
import all Chan.Proofs.PenInvariantsOldDecomp
import all Chan.Proofs.PenInvariantsPolarity
import all Chan.Proofs.PenInvariantsState
import all Chan.Proofs.PenInvariantsUniqueness
import all Chan.Proofs.PenSublist
import all Chan.Proofs.RealEndpoints
import all Chan.Proofs.SameLevelSearchLead
import all Chan.Proofs.ScanLoopTight
import all Chan.Proofs.SegLandBase
import all Chan.Proofs.SegLandMain
import all Chan.Proofs.SegLandModel
import all Chan.Proofs.SegLandPipeline
import all Chan.Proofs.SegLandStability
import all Chan.Proofs.TowerCloseout
import all Chan.Proxy.Ema
import all Chan.Proxy.MaArea
import all Chan.Proxy.Macd
import all Chan.Smoke
import all ChanChallenge.BuildAnchor
import all ChanDyn.Agents
import all ChanDyn.BuildAnchor
import all ChanDyn.Field
import all ChanDyn.Thrust
import all ChanDyn.Well
import all ChanExplore.Bench
import all ChanExplore.BuildAnchor
import all ChanExplore.Examples
import all ChanExplore.PenBudgetExhaustive
import all ChanExplore.Search
import all ChanTest.CleanSplitWitnesses
import all ChanTest.Closeout2320Regressions
import all ChanTest.Closeout2320Witnesses
import all ChanTest.Closeout2321Regressions
import all ChanTest.Closeout2322Regressions
import all ChanTest.Closeout2322Witnesses
import all ChanTest.DynamicsCrossingWitnesses
import all ChanTest.Fm10bChoiceCases
import all ChanTest.Fm10bChoiceSignal
import all ChanTest.Fm10bParity
import all ChanTest.Fm10bPerfect
import all ChanTest.Fm10dBaseRegressions
import all ChanTest.Fm10dBaseRegressionsB
import all ChanTest.Fm2500RealEndpoints
import all ChanTest.Fm2555BridgeFramesWitnesses
import all ChanTest.Fm2555CasesWitnesses
import all ChanTest.Fm2555CouplingWitnesses
import all ChanTest.Fm2555JoinedFrameWitnesses
import all ChanTest.Fm2555MatrixAndExtraWitnesses
import all ChanTest.Fm2555OscReachabilityWitnesses
import all ChanTest.Fm2555StructureWitnesses
import all ChanTest.Fm2555TrendReachabilityWitnesses
import all ChanTest.Fm2556ExtremeRefWitnesses
import all ChanTest.Fm2556InternalBranchWitnesses
import all ChanTest.Fm2556NestedAndLimitsWitnesses
import all ChanTest.Fm2556Replay2479Witnesses
import all ChanTest.Fm2556SmallToBigWitnesses
import all ChanTest.PenBridge
import all ChanTest.PenInvariantsWitnesses
import all ChanTest.Probe
import all ChanTest.SameLevelSearchLeadWitnesses
import all ChanTest.SegLandCases
import all ChanTest.SegLandWitnesses
open Lean Meta Elab Command
set_option maxHeartbeats 250000000 in
run_cmd liftTermElabM do
  let names := #["Chan.Audit.Literal.b7_penDecompUniqueLiteral", "Chan.Audit.Literal.b7_penOnlineStateAlwaysSomeLiteral", "Chan.Defs.Alt.Seg.entry", "Chan.Defs.Alt.Seg.entryInside", "Chan.Defs.Alt.Seg.exit", "Chan.Defs.Alt.Seg.exitInside", "Chan.Defs.Alt.Seg.mapEmb._proof_1", "Chan.Defs.Alt.Seg.mapEmb._proof_2", "Chan.Defs.Alt.Seg.mk.congr_simp", "Chan.Defs.Alt.Seg.ofBounds", "Chan.Defs.Alt.Seg.priceDir?", "Chan.Defs.Alt.dualSeg._proof_1", "Chan.Defs.Alt.dualSeg._proof_2", "Chan.Defs.Alt.instDecidableEqSeg.decEq._proof_2", "Chan.Defs.Alt.instDecidableEqSeg.decEq._proof_6", "Chan.Defs.Alt.instDecidableEqSeg.decEq._proof_7", "Chan.Defs.Base.Segment.toSeg._proof_1", "Chan.Defs.Base.Segment.toSeg._proof_2", "Chan.Defs.Base.Segment.toSeg._proof_3", "Chan.Defs.Base.alternateRanges._proof_2", "Chan.Defs.Base.alternateRanges._proof_3", "Chan.Defs.Base.alternateRanges._proof_8", "Chan.Defs.Base.alternateRanges_ends_inside", "Chan.Defs.Base.atTimeMain", "Chan.Defs.Base.atTimeMain.match_1", "Chan.Defs.Base.atTimeMain.match_3", "Chan.Defs.Base.atTimeMain.match_5", "Chan.Defs.Base.atTimeMain.match_7", "Chan.Defs.Base.editConfirmOnce", "Chan.Defs.Base.editConfirmOnce._f", "Chan.Defs.Base.editConfirmOnce._sunfold", "Chan.Defs.Base.editConfirmOnce._unsafe_rec", "Chan.Defs.Base.editConfirmOnce.match_1", "Chan.Defs.Base.editConfirmOnce.match_3", "Chan.Defs.Base.editConfirmOnce.match_5", "Chan.Defs.Base.editConfirmOnce.match_7", "Chan.Defs.Base.markFirstAbsorb", "Chan.Defs.Base.markFirstAbsorb._f", "Chan.Defs.Base.markFirstAbsorb._sunfold", "Chan.Defs.Base.markFirstAbsorb._unsafe_rec", "Chan.Defs.Base.nextSegment.match_5", "Chan.Defs.Base.observeBreakMain", "Chan.Defs.Base.observeBreakMain._f", "Chan.Defs.Base.observeBreakMain._sunfold", "Chan.Defs.Base.observeBreakMain._unsafe_rec", "Chan.Defs.Base.parseSegments._proof_1", "Chan.Defs.Base.parseSegments._proof_2", "Chan.Defs.Base.parseSegments.go", "Chan.Defs.Base.parseSegments.go._f", "Chan.Defs.Base.parseSegments.go._sunfold", "Chan.Defs.Base.parseSegments.go._unsafe_rec", "Chan.Defs.Base.parseSegments.go.match_1", "Chan.Defs.Base.segmentTrace.walkMain", "Chan.Defs.Base.segmentTrace.walkMain._f", "Chan.Defs.Base.segmentTrace.walkMain._sunfold", "Chan.Defs.Base.segmentTrace.walkMain._unsafe_rec", "Chan.Defs.Base.segmentTrace.walkMain.match_1", "Chan.Defs.Base.segmentTrace.walkMain.match_3", "Chan.Defs.Base.segment_ends_inside", "Chan.Defs.Base.splicePen?", "Chan.Defs.Base.splicePen?._proof_1", "Chan.Defs.Base.splicePen?._proof_2", "Chan.Defs.Level.BlockRule.coarsen._proof_1", "Chan.Defs.Level.BlockRule.coarsen._proof_2", "Chan.Defs.Level.BlockRule.coarsen._proof_3", "Chan.Defs.Level.CleanSplitState", "Chan.Defs.Level.CleanSplitState._sizeOf_1", "Chan.Defs.Level.CleanSplitState._sizeOf_inst", "Chan.Defs.Level.CleanSplitState.casesOn", "Chan.Defs.Level.CleanSplitState.ctorElim", "Chan.Defs.Level.CleanSplitState.ctorElimType", "Chan.Defs.Level.CleanSplitState.ctorIdx", "Chan.Defs.Level.CleanSplitState.ctorIdx._impl", "Chan.Defs.Level.CleanSplitState.fresh", "Chan.Defs.Level.CleanSplitState.fresh.elim", "Chan.Defs.Level.CleanSplitState.fresh.sizeOf_spec", "Chan.Defs.Level.CleanSplitState.invalid", "Chan.Defs.Level.CleanSplitState.invalid.elim", "Chan.Defs.Level.CleanSplitState.invalid.sizeOf_spec", "Chan.Defs.Level.CleanSplitState.last", "Chan.Defs.Level.CleanSplitState.last.elim", "Chan.Defs.Level.CleanSplitState.last.inj", "Chan.Defs.Level.CleanSplitState.last.injEq", "Chan.Defs.Level.CleanSplitState.last.noConfusion", "Chan.Defs.Level.CleanSplitState.last.sizeOf_spec", "Chan.Defs.Level.CleanSplitState.mid", "Chan.Defs.Level.CleanSplitState.mid.elim", "Chan.Defs.Level.CleanSplitState.mid.inj", "Chan.Defs.Level.CleanSplitState.mid.injEq", "Chan.Defs.Level.CleanSplitState.mid.noConfusion", "Chan.Defs.Level.CleanSplitState.mid.sizeOf_spec", "Chan.Defs.Level.CleanSplitState.noConfusion", "Chan.Defs.Level.CleanSplitState.noConfusionType", "Chan.Defs.Level.CleanSplitState.rec", "Chan.Defs.Level.CleanSplitState.recOn", "Chan.Defs.Level.cleanNineAt", "Chan.Defs.Level.cleanSplitClass", "Chan.Defs.Level.cleanSplitClass._sparseCasesOn_1", "Chan.Defs.Level.cleanSplitClass.match_1", "Chan.Defs.Level.cleanSplitConfirmed", "Chan.Defs.Level.cleanSplitRule", "Chan.Defs.Level.cleanSplitScore", "Chan.Defs.Level.cleanSplitScore.match_1", "Chan.Defs.Level.coarsen_ends_inside", "Chan.Defs.Level.evalCleanSplitState", "Chan.Defs.Level.instDecidableEqCleanSplitState", "Chan.Defs.Level.instDecidableEqCleanSplitState.decEq", "Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_1", "Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_10", "Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_11", "Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_12", "Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_13", "Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_14", "Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_15", "Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_16", "Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_17", "Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_2", "Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_3", "Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_4", "Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_5", "Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_6", "Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_7", "Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_8", "Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_9", "Chan.Defs.Level.instDecidableEqCleanSplitState.decEq.match_1", "Chan.Defs.Level.isCleanNineUpgradeAt", "Chan.Defs.Level.sameLevelSearchLeadRule", "Chan.Defs.Level.sameLevelSearchLeadRule.match_1", "Chan.Defs.Level.stepCleanSplitState", "Chan.Defs.Level.stepCleanSplitState.match_1", "Chan.Defs.Level.stepCleanSplitState.match_3", "Chan.Defs.Level.walkCleanSplitState", "Chan.Defs.Level.walkCleanSplitState._f", "Chan.Defs.Level.walkCleanSplitState._sunfold", "Chan.Defs.Level.walkCleanSplitState._unsafe_rec", "Chan.Defs.Level.walkCleanSplitState.match_1", "Chan.Defs.Signal.DirectedEndpoints.bound", "Chan.Defs.Signal.DirectedEndpoints.fromSeg", "Chan.Defs.Signal.DirectedEndpoints.fromSeg._proof_1", "Chan.Defs.Signal.DirectedEndpoints.fromSeg._proof_2", "Chan.Hypotheses.DivReturnsToCenterHyp", "_private.Chan.Defs.Base.Segment.0.Chan.Defs.Base.segment_ends_inside._simp_1_1", "_private.Chan.Defs.Level.Rule.0.Chan.Defs.Level.coarsen_ends_inside._simp_1_1", "Chan.Defs.Alt.Seg._sizeOf_1", "Chan.Defs.Alt.Seg.casesOn", "Chan.Defs.Alt.Seg.mapEmb", "Chan.Defs.Alt.Seg.mk", "Chan.Defs.Alt.Seg.mk._flat_ctor", "Chan.Defs.Alt.Seg.mk.inj", "Chan.Defs.Alt.Seg.mk.injEq", "Chan.Defs.Alt.Seg.mk.noConfusion", "Chan.Defs.Alt.Seg.mk.sizeOf_spec", "Chan.Defs.Alt.Seg.noConfusion", "Chan.Defs.Alt.Seg.noConfusionType", "Chan.Defs.Alt.Seg.rec", "Chan.Defs.Alt.Seg.recOn", "Chan.Defs.Alt.dualSeg", "Chan.Defs.Alt.dualSeg.eq_1", "Chan.Defs.Alt.instDecidableEqSeg.decEq", "Chan.Defs.Alt.instDecidableEqSeg.decEq._proof_1", "Chan.Defs.Alt.instDecidableEqSeg.decEq._proof_3", "Chan.Defs.Alt.instDecidableEqSeg.decEq._proof_4", "Chan.Defs.Alt.instDecidableEqSeg.decEq._proof_5", "Chan.Defs.Alt.instDecidableEqSeg.decEq.match_1", "Chan.Defs.Base.Segment.toSeg", "Chan.Defs.Base.alternateRanges._f", "Chan.Defs.Base.alternateRanges._proof_6", "Chan.Defs.Base.alternateRanges._sunfold", "Chan.Defs.Base.alternateRanges._unsafe_rec", "Chan.Defs.Base.nextSegment", "Chan.Defs.Base.nextSegment.match_1", "Chan.Defs.Base.nextSegment.match_3", "Chan.Defs.Base.parseSegments", "Chan.Defs.Base.segmentBreak", "Chan.Defs.Base.segmentTrace", "Chan.Defs.Dynamics.DivGeometry.consolWindowPair", "Chan.Defs.Dynamics.DivGeometry.leaveAt", "Chan.Defs.Level.BlockRule.coarsen", "Chan.Defs.Level.IsLocalCanonical", "Chan.Defs.Limits.CanonicalUniqueSpec", "Chan.Defs.Signal.DirectedEndpoints._sizeOf_1", "Chan.Defs.Signal.DirectedEndpoints.casesOn", "Chan.Defs.Signal.DirectedEndpoints.directed", "Chan.Defs.Signal.DirectedEndpoints.match_1", "Chan.Defs.Signal.DirectedEndpoints.mk", "Chan.Defs.Signal.DirectedEndpoints.mk._flat_ctor", "Chan.Defs.Signal.DirectedEndpoints.mk.inj", "Chan.Defs.Signal.DirectedEndpoints.mk.injEq", "Chan.Defs.Signal.DirectedEndpoints.mk.noConfusion", "Chan.Defs.Signal.DirectedEndpoints.mk.sizeOf_spec", "Chan.Defs.Signal.DirectedEndpoints.noConfusion", "Chan.Defs.Signal.DirectedEndpoints.noConfusionType", "Chan.Defs.Signal.DirectedEndpoints.rec", "Chan.Defs.Signal.DirectedEndpoints.recOn"]

  let env ← getEnv
  let mut found := 0
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx]!
    unless ["Chan","ChanTest","ChanChallenge","ChanExplore","ChanDyn"].contains m.getRoot.toString do continue
    if names.contains n.toString then
      found := found + 1
      let typ ← ppExpr ci.type
      IO.println s!"TYPE\t{n}\t{m}\t{(toString typ).replace "\n" " "}"
    let ts := ci.type.foldConsts (#[] : Array Name) fun k a => a.push k
    let mut ds := ts
    if let .defnInfo v := ci then ds := v.value.foldConsts ds fun k a => a.push k
    if let .inductInfo v := ci then ds := ds ++ v.ctors.toArray
    for k in ds.toList.eraseDups do
      if names.contains k.toString then
        IO.println s!"REF\t{k}\t{n}\t{m}\t{ts.contains k}\t{ci.isTheorem}"
  IO.println s!"命中 {found}"
