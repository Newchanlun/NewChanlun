import Chan.Audit.Math.MainlinePenRefutations
import Chan.Audit.Math.LiteralRefutations
import ChanTest.Fm10dBaseRegressions
import ChanTest.Fm10dBaseRegressionsB
import ChanTest.Closeout2321Regressions
open Chan.Defs.Base Chan.Audit.Math.MainlinePenRefutations

example : ¬ (scanLocalFractals exW7c).IsChain (ValidPenPair oldPenRule exW7c) := by decide
example : ¬ (scanLocalFractals exF6).IsChain (ValidPenPair oldPenRule exF6) := by decide
example : let fs := scanLocalFractals exW7c
          fs[0]'(by decide) ≠ fs[1]'(by decide) ∧
          ¬ ValidPenPair oldPenRule exW7c (fs[0]'(by decide)) (fs[1]'(by decide)) := by decide
example : let fs := scanLocalFractals exF6
          ¬ ValidPenPair oldPenRule exF6 (fs[2]'(by decide)) (fs[3]'(by decide)) := by decide
open Chan.Audit.Literal Chan.Audit.Math.LiteralRefutations
#check b36K1
#check b36K2
#check b36K3
#check b36ConfirmBarsLong
#check b36FollowUpLong
#check b36_closedPostStandFailureTraceBool
#check refute_b36_standAboveEdgeEnsuresPenBeforeFailureLiteral
#check b38TraceSameLevelDistinct
#check b38_validSameLevelDecompChain
#check refute_b38_centerTheorem2ExhaustiveSameLevelDecompLiteral

example : (scanLocalFractals exW8c).map (fun f => (f.center, f.extreme)) = [(1,12),(2,1)] ∧
    (penPivots oldPenRule exW8c .preferEarlier).map (fun f => (f.kind, f.center, f.extreme)) = [(.top,1,12)] := by decide
#check @some
#check @none
