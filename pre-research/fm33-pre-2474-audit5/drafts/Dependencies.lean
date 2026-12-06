module
meta import Lean
import Lean
import all Chan.Audit.Literal.DynamicsAndAudit
import all Chan.Audit.Literal.OrderAndCenter
import all Chan.Audit.Literal.PenAndSegment
import all Chan.Audit.Literal.SignalsAndLevels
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
import all Chan.Defs.Level.NoCap
import all Chan.Defs.Level.Rule
import all Chan.Defs.Level.SameLevel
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
import all Chan.Proofs.Fm10bExpandBranch
import all Chan.Proofs.InterfaceLaws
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
import all ChanExplore.Search
import all ChanTest.Fm10bChoiceCases
import all ChanTest.Fm10bChoiceSignal
import all ChanTest.Fm10bParity
import all ChanTest.Fm10bPerfect
import all ChanTest.Probe
import all Chan
import all ChanExplore
open Lean

meta def runDepReport : MetaM Unit := do
  let mods : List Name := [`Chan.Audit.Literal.DynamicsAndAudit, `Chan.Audit.Literal.OrderAndCenter, `Chan.Audit.Literal.PenAndSegment, `Chan.Audit.Literal.SignalsAndLevels, `Chan.Audit.Separation.CenterChoice, `Chan.Defs.Alt.Basic, `Chan.Defs.Alt.CutChain, `Chan.Defs.Alt.Zigzag, `Chan.Defs.Base.Fractal, `Chan.Defs.Base.Instance, `Chan.Defs.Base.Kline, `Chan.Defs.Base.Pen, `Chan.Defs.Base.Segment, `Chan.Defs.Center.Center, `Chan.Defs.Dynamics.Divergence, `Chan.Defs.Dynamics.ForceSpec, `Chan.Defs.Dynamics.Potential, `Chan.Defs.Dynamics.StructImpulse, `Chan.Defs.Level.Canonical, `Chan.Defs.Level.CarryNine, `Chan.Defs.Level.NoCap, `Chan.Defs.Level.Rule, `Chan.Defs.Level.SameLevel, `Chan.Defs.Level.Tower, `Chan.Defs.Level.TrendType, `Chan.Defs.Limits.Liveness, `Chan.Defs.Order.Bar, `Chan.Defs.Order.IntervalAlg, `Chan.Defs.Path.History, `Chan.Defs.Path.Symmetry, `Chan.Defs.Signal.Phase, `Chan.Defs.Signal.Points, `Chan.Hypotheses.Dynamics, `Chan.Proofs.CanonicalTowerBase, `Chan.Proofs.CanonicalTowerExistence, `Chan.Proofs.CanonicalTowerHistory, `Chan.Proofs.Fm10bExpandBranch, `Chan.Proofs.InterfaceLaws, `Chan.Proxy.Ema, `Chan.Proxy.MaArea, `Chan.Proxy.Macd, `Chan.Smoke, `ChanChallenge.BuildAnchor, `ChanDyn.Agents, `ChanDyn.BuildAnchor, `ChanDyn.Field, `ChanDyn.Thrust, `ChanDyn.Well, `ChanExplore.Bench, `ChanExplore.BuildAnchor, `ChanExplore.Examples, `ChanExplore.Search, `ChanTest.Fm10bChoiceCases, `ChanTest.Fm10bChoiceSignal, `ChanTest.Fm10bParity, `ChanTest.Fm10bPerfect, `ChanTest.Probe, `Chan, `ChanExplore]
  let watched : List Name := [`Chan.Defs.Base.segmentTrace,`Chan.Defs.Base.observeBreak,`Chan.Defs.Base.nextSegment,`Chan.Defs.Base.parseSegments]
  let env ← getEnv
  let mut decls : Array (Name × Name × ConstantInfo × Array Name) := #[]
  for m in mods do
    let some idx := env.getModuleIdx? m | throwError "module not found"
    for n in env.header.moduleData[idx.toNat]!.constNames do
      let some info := env.find? n | continue
      let val := (info.value? true).map (·.getUsedConstants) |>.getD #[]
      decls := decls.push (m,n,info, info.type.getUsedConstants ++ val)
  let mut seen : NameSet := {}
  for w in watched do seen := seen.insert w
  let mut changed := true
  while changed do
    changed := false
    for (_,n,_,cs) in decls do
      if !seen.contains n && cs.any seen.contains then
        seen := seen.insert n
        changed := true
  for (m,n,info,_) in decls do
    if seen.contains n then
      IO.println s!"{m} {if info matches .thmInfo _ then "定理" else "声明"} {n}"
#eval runDepReport
