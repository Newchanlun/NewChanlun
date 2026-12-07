import Chan.Defs.Path.History
import Chan.Defs.Level.Canonical
import Chan.Defs.Dynamics.Potential
import Chan.Defs.Dynamics.ForceSpec
import Chan.Defs.Dynamics.Divergence
import Chan.Defs.Signal.Phase
import Chan.Audit.Literal.DynamicsAndAudit

-- Auto-generated #check driver for all fully qualified names in added/modified text
#check @Chan.Audit.Literal.b20_everyValidNestChainHasAllSameLevelDivProposal
#check @Chan.Audit.Literal.b20_existsAllDivNestChainForTurn
#check @Chan.Audit.Literal.b20_validMultiLevelNestChain
#check @Chan.Defs.Dynamics.ConsolDiv
#check @Chan.Defs.Dynamics.ConsolDivEntry
#check @Chan.Defs.Dynamics.ConsolDivRepeat
#check @Chan.Defs.Dynamics.DivConfirmed
#check @Chan.Defs.Dynamics.DivCrossedCore
#check @Chan.Defs.Dynamics.DivGeometry.checkedChain
#check @Chan.Defs.Dynamics.DivGeometry.confirmedBy
#check @Chan.Defs.Dynamics.DivGeometry.confirmedCase?
#check @Chan.Defs.Dynamics.DivGeometry.observedSpan
#check @Chan.Defs.Dynamics.DivGeometry.passes
#check @Chan.Defs.Dynamics.DivGeometry.trendWindow?
#check @Chan.Defs.Dynamics.DivGeometry.trendWindowOfDecomp?
#check @Chan.Defs.Dynamics.DivJudgeCausal
#check @Chan.Defs.Dynamics.DivJudgeIndepOfIndex
#check @Chan.Defs.Dynamics.DivJudgeMirrorEquiv
#check @Chan.Defs.Dynamics.DivOnline
#check @Chan.Defs.Dynamics.DivSegment
#check @Chan.Defs.Dynamics.DivTouchedCore
#check @Chan.Defs.Dynamics.ForceCompareMode
#check @Chan.Defs.Dynamics.ForceCompareMode.nonStrict
#check @Chan.Defs.Dynamics.ForceCompareMode.strict
#check @Chan.Defs.Dynamics.ForceWindow.ofDecomp?
#check @Chan.Defs.Dynamics.NestedDivChain
#check @Chan.Defs.Dynamics.SmallDivTriggersBigTurn
#check @Chan.Defs.Dynamics.SpanWithin
#check @Chan.Defs.Dynamics.StrictNestedDivChain
#check @Chan.Defs.Dynamics.TrendDiv
#check @Chan.Defs.Dynamics.TurnWithoutSameLevelDiv
#check @Chan.Defs.Dynamics.divJudge
#check @Chan.Defs.Dynamics.forceWeaker
#check @Chan.Defs.Dynamics.trendEndClassify
#check @Chan.Defs.Level.GlobalPref
#check @Chan.Defs.Level.GlobalPrefLaws
#check @Chan.Defs.Level.IsGlobalCanonicalBy
#check @Chan.Defs.Path.RevisionCount.measure
#check @Chan.Defs.Signal.Decomposition

-- Short names, fields, and parameter projections mentioned in added/modified text
open Chan.Defs Chan.Defs.Path Chan.Defs.Level Chan.Defs.Dynamics Chan.Defs.Signal Chan.Defs.Alt
#check @Option.none
#check fun (r : RevisionCount) => r.rewritten
#check fun (r : RevisionCount) => r.deepest
#check fun (pref : GlobalPref) => pref
#check fun (mode : ForceCompareMode) => mode
#check fun (s : Span) (h : List ℚ) => s.last < h.length
#check fun (u v : Span) => SpanWithin v u ∧ u ≠ v
