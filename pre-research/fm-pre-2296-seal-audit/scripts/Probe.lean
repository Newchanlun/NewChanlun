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
import all Chan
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
import all ChanExplore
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
set_option maxHeartbeats 150000000 in
run_cmd liftTermElabM do
  let env ← getEnv
  let mut tcount := 0
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx]!
    if !(["Chan", "ChanChallenge", "ChanTest", "ChanDyn", "ChanExplore"].contains m.getRoot.toString) then continue
    let tn := ci.type.foldConsts (#[] : Array Name) fun k a => a.push k
    let mut kn := tn
    if let .defnInfo i := ci then kn := i.value.foldConsts kn fun k a => a.push k
    if let .opaqueInfo i := ci then kn := i.value.foldConsts kn fun k a => a.push k
    if let .inductInfo i := ci then kn := kn ++ i.ctors.toArray
    for root in [`Chan.Defs.Alt.Seg,`Chan.Defs.Signal.Decomposition] do
      if root.isPrefixOf n || kn.any (root.isPrefixOf ·) then
        IO.println s!"REF\t{root}\t{n}\t{m}\t{tn.any (root.isPrefixOf ·)}"
    if !ci.isTheorem then continue
    for k in tn do
      if [`Chan.Defs.Signal.firstPoint, `Chan.Defs.Signal.firstExit, `Chan.Defs.Signal.thirdGeometry,
          `Chan.Defs.Signal.secondStrength?, `Chan.Defs.Signal.isSecondBuy, `Chan.Defs.Signal.isSecondSell,
          `Chan.Defs.Dynamics.DivJudgeMirrorEquiv, `Chan.Defs.Dynamics.DivJudgeIndepOfIndex,
          `Chan.Defs.Dynamics.DivJudgeCausal, `Chan.Defs.Dynamics.NestedDivChain,
          `Chan.Defs.Dynamics.DivGeometry.confirmedCase?, `Chan.Defs.Limits.BoundedTerminationSpec,
          `Chan.Defs.Dynamics.MakesNewExtreme, `Chan.Defs.Level.IsLocalCanonical,
          `Chan.Defs.Signal.oscillationPoint, `Chan.Defs.Level.earlyTimingPullback].contains k then
        IO.println s!"USE\t{k}\t{n}\t{m}"

    tcount := tcount + 1
    forallTelescope ci.type fun xs goal => do
      for x in xs do
        let xt ← inferType x
        if xt.consumeMData == goal.consumeMData then IO.println s!"SAME\t{m}\t{n}"
      if goal.isAppOfArity ``ExistsUnique 2 then IO.println s!"EXUN\t{m}\t{n}"
  IO.println s!"定理环境条目\t{tcount}"
