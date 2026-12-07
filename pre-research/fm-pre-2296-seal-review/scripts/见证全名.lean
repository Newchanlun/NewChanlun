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

#check @Chan.Audit.Math.MainlinePenRefutations.exW8c_penOnlineState_some
#check @Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral
#check @Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral_by_f6
#check @Chan.Audit.Math.MainlinePenRefutations.refute_b7_penOnlineStateAlwaysSomeLiteral
#check @Chan.Proofs.CanonicalTower.History.empty_localCanonical_carry_bC
#check @Chan.Proofs.CanonicalTower.History.legacy_missing_carry_default
#check @Chan.Proofs.CanonicalTower.History.sameCuts_legacy_and_localCanonical
#check @Chan.Proofs.CanonicalTower.canonicalUniqueSpec_carry_param
#check @Chan.Proofs.CanonicalTower.canonicalUniqueSpec_vacuous_on_badRule
#check @Chan.Proofs.CanonicalTower.silentRule_canonicalUniqueSpec
#check @Chan.Proofs.CleanSplit.cleanSplit_eq_carry_of_not_cleanNine
#check @Chan.Proofs.CleanSplit.cleanSplit_eq_carry_tower_iff
#check @Chan.Proofs.CleanSplit.cleanSplit_interfaceLaws
#check @Chan.Proofs.DirectionReadersReachability.noCap_firstPoint_false
#check @Chan.Proofs.DirectionReadersReachability.sameLevel0_firstPoint_false
#check @Chan.Proofs.DirectionReadersReachability.sameLevelSearchLead0_firstPoint_false
#check @Chan.Proofs.DirectionReadersReachability.sameLevelSearchLead1_firstPoint_false
#check @Chan.Proofs.DivergenceLimitsInternalBranch.consolWindowPair_zStart_entry_none
#check @Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback
#check @Chan.Proofs.DynamicsCrossing.divReturnsToCenterHyp_of_exists_exhaustion_pullback
#check @Chan.Proofs.RealEndpoints.canSeedCenter_eq_of_sameDirRange
#check @Chan.Proofs.RealEndpoints.coarsen_first_endpoints
#check @Chan.Proofs.RealEndpoints.priceDir?_dualSeg
#check @Chan.Proofs.RealEndpoints.priceDir?_eq_none_iff
#check @Chan.Proofs.RealEndpoints.priceDir?_mapEmb
#check @Chan.Proofs.RealEndpoints.tower_valid_canonical_eq_of_sameDirRange
#check @Chan.Proofs.SameLevelSearchLead.sameLevelSearchLead_zero_interfaceLaws
#check @Chan.Proofs.SameLevelSearchLead.sameLevelSearchLead_zero_nonempty_iff
#check @Chan.Proofs.SameLevelSearchLead.sameLevel_eq_searchLead_zero_iff
#check @Chan.Proofs.SegLand.parseSegments_eq_nonmainRef_of_ne_main
#check @Chan.Proofs.SegLand.parseSegments_main_eq_map_toSeg
#check @Chan.Proofs.SegLand.parseSegments_preserves_fields
#check @Chan.Proofs.SegLand.segmentTrace_main_confirmed_stable_append
#check @Chan.Proofs.SegLand.segmentTrace_main_eq_modelSegmentTrace
#check @ChanTest.CleanSplitWitnesses.witness_interface_gate7
#check @ChanTest.CleanSplitWitnesses.witness_interface_nonfresh
#check @ChanTest.CleanSplitWitnesses.witness_nonclean_last_fail9
#check @ChanTest.CleanSplitWitnesses.witness_shortest_l1_diff13
#check @ChanTest.DynamicsCrossingWitnesses.wit_active_agreement
#check @ChanTest.DynamicsCrossingWitnesses.wit_crossed_without_budget
#check @ChanTest.DynamicsCrossingWitnesses.wit_trend_refutes_divReturnsToCenterHyp
#check @ChanTest.Fm2500RealEndpoints.wit_BTC_realEndpoints_canonical_and_divFrame
#check @ChanTest.Fm2500RealEndpoints.wit_flat_realEndpoints_divFrame
#check @ChanTest.SameLevelSearchLeadWitnesses.witness_empty_no_seed3
#check @ChanTest.SameLevelSearchLeadWitnesses.witness_nonempty_two_blocks6
