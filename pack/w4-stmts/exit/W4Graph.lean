import Lean
import Chan.Proofs.AltBasics
import Chan.Proofs.BaseInstanceBasics
import Chan.Proofs.CanonicalTowerBase
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.CanonicalTowerHistory
import Chan.Proofs.CarryNineBasics
import Chan.Proofs.CenterBasics
import Chan.Proofs.CenterBasicsDual
import Chan.Proofs.CleanSplitBase
import Chan.Proofs.CleanSplitLaws
import Chan.Proofs.CleanSplitRelations
import Chan.Proofs.CleanSplitUpper
import Chan.Proofs.CutChainBasics
import Chan.Proofs.DirectionReadersCoupling
import Chan.Proofs.DirectionReadersDefs
import Chan.Proofs.DirectionReadersReachability
import Chan.Proofs.DirectionReadersStructure
import Chan.Proofs.DivergenceBasics
import Chan.Proofs.DivergenceCloseout
import Chan.Proofs.DivergenceLimitsBoundedTerm
import Chan.Proofs.DivergenceLimitsExtremeRef
import Chan.Proofs.DivergenceLimitsInternalBranch
import Chan.Proofs.DivergenceLimitsNestedRightEnd
import Chan.Proofs.DivergenceLimitsSmallToBig
import Chan.Proofs.DynamicsCrossing
import Chan.Proofs.Fm10bExpandBranch
import Chan.Proofs.ForceSpecBasics
import Chan.Proofs.FractalBasics
import Chan.Proofs.HistoryBasics
import Chan.Proofs.HypothesesBasics
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.KlineBasics
import Chan.Proofs.KlineBasicsDelay
import Chan.Proofs.KlineBasicsSettled
import Chan.Proofs.LevelTowerBasics
import Chan.Proofs.LivenessBasics
import Chan.Proofs.OrderIntervals
import Chan.Proofs.PenBasics
import Chan.Proofs.PenBridge
import Chan.Proofs.PenInvariantsBase
import Chan.Proofs.PenInvariantsBudget
import Chan.Proofs.PenInvariantsDecomp
import Chan.Proofs.PenInvariantsDual
import Chan.Proofs.PenInvariantsOldDecomp
import Chan.Proofs.PenInvariantsPolarity
import Chan.Proofs.PenInvariantsState
import Chan.Proofs.PenInvariantsUniqueness
import Chan.Proofs.PenStateMachine
import Chan.Proofs.PenSublist
import Chan.Proofs.ProxyKernel
import Chan.Proofs.ProxyKernelMacd
import Chan.Proofs.RealEndpoints
import Chan.Proofs.RhythmBasics
import Chan.Proofs.RhythmBlindDraft
import Chan.Proofs.RhythmTimelineBasics
import Chan.Proofs.SameLevelNoCapBasics
import Chan.Proofs.SameLevelSearchLead
import Chan.Proofs.ScanLoopTight
import Chan.Proofs.SecondPointCandidatesAgreement
import Chan.Proofs.SecondPointCandidatesCausality
import Chan.Proofs.SecondPointCandidatesDefs
import Chan.Proofs.SecondPointCandidatesMirror
import Chan.Proofs.SecondPointCandidatesRules
import Chan.Proofs.SegLandBase
import Chan.Proofs.SegLandMain
import Chan.Proofs.SegLandModel
import Chan.Proofs.SegLandPipeline
import Chan.Proofs.SegLandStability
import Chan.Proofs.SegmentBasics
import Chan.Proofs.SegmentBasicsMain
import Chan.Proofs.SignalBasics
import Chan.Proofs.SmallModelSegs
import Chan.Proofs.StructImpulseBasics
import Chan.Proofs.SymmetryBasics
import Chan.Proofs.TowerCloseout
import Chan.Proofs.TrendTypeBasics

open Lean Elab Command

def w4IsProof (n : Name) : Bool :=
  let s := n.toString
  s.startsWith "Chan.Proofs." || s.startsWith "_private.Chan.Proofs."

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut lines : Array String := #[]
  for (n, ci) in env.constants.toList do
    if w4IsProof n then
      match ci with
      | .thmInfo t =>
        let used := t.value.getUsedConstants.filter w4IsProof
        let mod := (env.getModuleIdxFor? n).map (fun i => (env.header.moduleNames[i.toNat]!).toString) |>.getD "?"
        lines := lines.push (n.toString ++ "\t" ++ mod ++ "\t" ++ String.intercalate "," (used.toList.map Name.toString))
      | .defnInfo d =>
        let used := d.value.getUsedConstants.filter w4IsProof
        let mod := (env.getModuleIdxFor? n).map (fun i => (env.header.moduleNames[i.toNat]!).toString) |>.getD "?"
        lines := lines.push ("D:" ++ n.toString ++ "\t" ++ mod ++ "\t" ++ String.intercalate "," (used.toList.map Name.toString))
      | _ => pure ()
  IO.FS.writeFile "/home/workspace/fm/tmp-work/w4/tmp/w4graph-final.tsv" (String.intercalate "\n" lines.toList)
  logInfo m!"wrote {lines.size}"
