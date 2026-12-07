import Chan.Defs.Alt.Basic
import Chan.Defs.Base.Segment
import Chan.Defs.Center.Center
import Chan.Defs.Level.Rule
import Chan.Defs.Level.Tower
import Chan.Defs.Level.Canonical
import Chan.Defs.Level.CarryNine
import Chan.Defs.Level.CleanSplit
import Chan.Defs.Limits.Liveness
import Chan.Defs.Signal.Phase
import Chan.Defs.Signal.Points
import Chan.Defs.Dynamics.Divergence
import Chan.Proofs.TowerCloseout
import Chan.Proofs.CanonicalTowerBase
import Chan.Proofs.CleanSplitRelations
import Chan.Proofs.DirectionReadersStructure
import Chan.Proofs.DivergenceLimitsExtremeRef
import Chan.Proofs.DivergenceLimitsInternalBranch
import ChanTest.Closeout2320Regressions
import ChanTest.CleanSplitWitnesses
import ChanTest.Fm2556ExtremeRefWitnesses
import ChanTest.Fm2556InternalBranchWitnesses
#check @Chan.Defs.Alt.Seg
#check @Chan.Defs.Alt.Seg.mapEmb
#check @Chan.Defs.Alt.Seg.mk
#check @Chan.Defs.Alt.Seg.ofBounds
#check @Chan.Defs.Alt.dualSeg
#check @Chan.Defs.Base.Segment.toSeg
#check @Chan.Defs.Base.alternateRanges
#check @Chan.Defs.Base.parseSegments
#check @Chan.Defs.Center.firstShapeIndex?
#check @Chan.Defs.Center.thirdAt
#check @Chan.Defs.Center.thirdShapeAt
#check @Chan.Defs.Dynamics.ConsolDiv
#check @Chan.Defs.Dynamics.DivGeometry.confirmedCase?
#check @Chan.Defs.Dynamics.TrendEndCase.internalReversal
#check @Chan.Defs.Dynamics.trendEndClassify
#check @Chan.Defs.Level.BlockRule.coarsen
#check @Chan.Defs.Level.GlobalPref
#check @Chan.Defs.Level.GlobalPrefLaws
#check @Chan.Defs.Level.IsCanonical
#check @Chan.Defs.Level.IsGlobalCanonical
#check @Chan.Defs.Level.IsGlobalCanonicalBy
#check @Chan.Defs.Level.IsLocalCanonical
#check @Chan.Defs.Level.LevelTower.closingDir?
#check @Chan.Defs.Level.LocalCanonicalDecomp
#check @Chan.Defs.Level.Stage.ascend
#check @Chan.Defs.Level.blockExtWithin
#check @Chan.Defs.Level.carryNineRule
#check @Chan.Defs.Level.cleanNineAt
#check @Chan.Defs.Level.cleanSplitRule
#check @Chan.Defs.Level.earlyTimingPullback
#check @Chan.Defs.Limits.CanonicalUniqueSpec
#check @Chan.Defs.Signal.BreakoutRetest
#check @Chan.Defs.Signal.Decomposition
#check @Chan.Defs.Signal.Decomposition.closingDir?
#check @Chan.Defs.Signal.Decomposition.ofTowerStage?
#check @Chan.Defs.Signal.firstExit
#check @Chan.Defs.Signal.firstPoint
#check @Chan.Defs.Signal.thirdGeometry
#check @Chan.Proofs.CanonicalTower.run_of_localCanonical
#check @Chan.Proofs.CanonicalTower.sameCuts_of_localCanonical
#check @Chan.Proofs.CleanSplit.cleanSplit_eq_carry_of_not_cleanNine
#check @Chan.Proofs.CleanSplit.cleanSplit_eq_carry_tower_iff
#check @Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd
#check @Chan.Proofs.DirectionReadersStructure.tower_seam_alternates
#check @Chan.Proofs.DivergenceLimitsExtremeRef.window_exit_implies_firstExit_of_extreme_at_end
#check @Chan.Proofs.DivergenceLimitsInternalBranch.InternalScopeMode
#check @Chan.Proofs.DivergenceLimitsInternalBranch.InternalScopeMode.prevStop
#check @Chan.Proofs.DivergenceLimitsInternalBranch.confirmedCaseWith
#check @Chan.Proofs.TowerCloseout.carryNine_beforeCap_unconfirmed
#check @Chan.Proofs.TowerCloseout.carryNine_ordinary_unconfirmed
#check @Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq
#check @ChanTest.CleanSplitWitnesses.witness_nonclean_last_fail9
#check @ChanTest.CleanSplitWitnesses.witness_over_nine_restart
#check @ChanTest.CleanSplitWitnesses.witness_shortest_l0_diff9
#check @ChanTest.CleanSplitWitnesses.witness_shortest_l1_diff13
#check @ChanTest.Closeout2320Regressions.w11d_gap_pullback_upgrades
#check @ChanTest.Closeout2320Regressions.w16_breakout_retest_switches
#check @ChanTest.Fm2556ExtremeRefWitnesses.wit_all_four_not_implies_firstExit_endpoint
#check @ChanTest.Fm2556InternalBranchWitnesses.confirmedWholeEntry
#check @ChanTest.Fm2556InternalBranchWitnesses.wit_b4_internal_vs_b1235_reverseThird
open Chan.Defs.Signal Chan.Defs.Alt
#check @Seg.mk
#check @Chan.Defs.Base.parseSegments
#check fun (d : Decomposition Int) => d.closingDir?
#check BreakoutRetest (P := Int) (allowGapLeave := true) (useExitEndpoint := false)
open Chan.Proofs.DivergenceLimitsInternalBranch in
#check (InternalScopeMode.prevStop : InternalScopeMode)

open Chan.Defs.Center in
#check @firstShapeIndex?
open Chan.Defs.Center in
#check @thirdAt
open Chan.Defs.Center in
#check @thirdShapeAt
open Chan.Defs.Dynamics.DivGeometry in
#check @confirmedCase?
open Chan.Proofs.CanonicalTower in
#check @run_of_localCanonical
open Chan.Proofs.CanonicalTower in
#check @sameCuts_of_localCanonical
open Chan.Proofs.DivergenceLimitsInternalBranch in
#check @confirmedCaseWith
#check fun (z : Chan.Defs.Center Int) => z.start
open Chan.Defs.Base in
#check @parseSegments
open Chan.Defs.Base in
#check @alternateRanges
open Chan.Defs.Base in
#check @Segment.toSeg
open Chan.Defs.Dynamics in
#check @ConsolDiv
open Chan.Defs.Dynamics in
#check @trendEndClassify
open ChanTest.Fm2556InternalBranchWitnesses in
#check @wit_b4_internal_vs_b1235_reverseThird
