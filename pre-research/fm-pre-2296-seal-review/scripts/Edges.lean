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

set_option maxHeartbeats 300000000 in
run_cmd liftTermElabM do
  let env ← getEnv
  let project := fun n => Id.run do
    let some idx := env.getModuleIdxFor? n | return false
    let m := env.header.moduleNames[idx]!
    return ["Chan","ChanChallenge","ChanTest","ChanExplore","ChanDyn"].contains m.getRoot.toString
  for (n, ci) in env.constants.toList do
    unless project n do continue
    let mut ks := ci.type.foldConsts (#[] : Array Name) fun k a => a.push k
    if let .defnInfo v := ci then ks := v.value.foldConsts ks fun k a => a.push k
    if let .inductInfo v := ci then ks := ks ++ v.ctors.toArray
    for k in ks.toList.eraseDups do
      if project k then IO.println s!"{n}\t{k}"
