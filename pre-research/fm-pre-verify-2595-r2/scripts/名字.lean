import Chan.Defs.Path.History
import Chan.Defs.Level.Canonical
import Chan.Defs.Dynamics.Divergence
import Chan.Proxy.Macd
import Chan.Audit.Literal.DynamicsAndAudit
#check @Chan.Audit.Literal.b20_everyValidNestChainHasAllSameLevelDivProposal
#check @Chan.Audit.Literal.b20_existsAllDivNestChainForTurn
#check @Chan.Audit.Literal.b20_validMultiLevelNestChain
#check @Chan.Defs.Dynamics.DivGeometry.checkedChain
#check @Chan.Defs.Dynamics.DivGeometry.observedSpan
#check @Chan.Defs.Dynamics.DivGeometry.trendWindow?
#check @Chan.Defs.Dynamics.DivGeometry.trendWindowOfDecomp?
#check @Chan.Defs.Dynamics.DivSegment
#check @Chan.Defs.Dynamics.ForceCompareMode
#check @Chan.Defs.Dynamics.ForceCompareMode.nonStrict
#check @Chan.Defs.Dynamics.ForceCompareMode.strict
#check @Chan.Defs.Dynamics.ForceWindow.ofDecomp?
#check @Chan.Defs.Dynamics.NestedDivChain
#check @Chan.Defs.Dynamics.SpanWithin
#check @Chan.Defs.Dynamics.StrictNestedDivChain
#check @Chan.Defs.Dynamics.TrendDiv
#check @Chan.Defs.Dynamics.divJudge
#check @Chan.Defs.Dynamics.forceWeaker
#check @Chan.Defs.Level.GlobalPrefLaws
#check @Chan.Defs.Level.IsGlobalCanonicalBy
#check @Chan.Defs.Path.RevisionCount.measure
#check @Chan.Proxy.negSum
#check @Chan.Proxy.posSum
open Chan.Defs Chan.Defs.Level Chan.Defs.Alt
universe u
variable (onBase : {A : Type u} → [LinearOrder A] → AltSeq A → GlobalPref)
#check Chan.Defs.Level.GlobalPrefLaws onBase
