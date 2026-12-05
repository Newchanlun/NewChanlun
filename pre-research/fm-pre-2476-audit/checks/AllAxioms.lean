import Chan
import Chan.Audit.Literal.DynamicsAndAudit
import Chan.Audit.Literal.OrderAndCenter
import Chan.Audit.Literal.PenAndSegment
import Chan.Audit.Literal.SignalsAndLevels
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
import Chan.Defs.Level.NoCap
import Chan.Defs.Level.Rule
import Chan.Defs.Level.SameLevel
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
import ChanExplore.BuildAnchor
import ChanExplore.CommonLaws
import ChanExplore.DropNine
import ChanExplore.ExpandUpper
import ChanExplore.Greedy
import ChanExplore.LevelRelations
import ChanExplore.Nine
import ChanExplore.NineK6
import ChanExplore.Oracle
import ChanExplore.ParityAlt
import ChanExplore.Regroup
import ChanExplore.RegroupLaws
import ChanExplore.Rules
import ChanExplore.SplitNine
import ChanExplore.SplitNineLaws
import ChanExplore.TopZero
import ChanExplore.Trichotomy
import ChanExplore.Witnesses
import ChanTest.Probe
import Lean
open Lean
run_elab do
  let env ← getEnv
  let ms := [`Chan,`Chan.Audit.Literal.DynamicsAndAudit,`Chan.Audit.Literal.OrderAndCenter,`Chan.Audit.Literal.PenAndSegment,`Chan.Audit.Literal.SignalsAndLevels,`Chan.Defs.Alt.Basic,`Chan.Defs.Alt.CutChain,`Chan.Defs.Alt.Zigzag,`Chan.Defs.Base.Fractal,`Chan.Defs.Base.Instance,`Chan.Defs.Base.Kline,`Chan.Defs.Base.Pen,`Chan.Defs.Base.Segment,`Chan.Defs.Center.Center,`Chan.Defs.Dynamics.Divergence,`Chan.Defs.Dynamics.ForceSpec,`Chan.Defs.Dynamics.Potential,`Chan.Defs.Dynamics.StructImpulse,`Chan.Defs.Level.Canonical,`Chan.Defs.Level.CarryNine,`Chan.Defs.Level.NoCap,`Chan.Defs.Level.Rule,`Chan.Defs.Level.SameLevel,`Chan.Defs.Level.Tower,`Chan.Defs.Level.TrendType,`Chan.Defs.Limits.Liveness,`Chan.Defs.Order.Bar,`Chan.Defs.Order.IntervalAlg,`Chan.Defs.Path.History,`Chan.Defs.Path.Symmetry,`Chan.Defs.Signal.Phase,`Chan.Defs.Signal.Points,`Chan.Hypotheses.Dynamics,`Chan.Proxy.Ema,`Chan.Proxy.MaArea,`Chan.Proxy.Macd,`Chan.Smoke,`ChanChallenge.BuildAnchor,`ChanDyn.Agents,`ChanDyn.BuildAnchor,`ChanDyn.Field,`ChanDyn.Thrust,`ChanDyn.Well,`ChanExplore,`ChanExplore.BuildAnchor,`ChanExplore.CommonLaws,`ChanExplore.DropNine,`ChanExplore.ExpandUpper,`ChanExplore.Greedy,`ChanExplore.LevelRelations,`ChanExplore.Nine,`ChanExplore.NineK6,`ChanExplore.Oracle,`ChanExplore.ParityAlt,`ChanExplore.Regroup,`ChanExplore.RegroupLaws,`ChanExplore.Rules,`ChanExplore.SplitNine,`ChanExplore.SplitNineLaws,`ChanExplore.TopZero,`ChanExplore.Trichotomy,`ChanExplore.Witnesses,`ChanTest.Probe]
  for (n, ci) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    let m := env.allImportedModuleNames[i.toNat]!
    unless ms.contains m do continue
    if ci matches .thmInfo _ then
      let axs ← collectAxioms n
      logInfo m!"公理 {m} {n} {axs}"
