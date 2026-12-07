import Chan.Proofs.PenStateMachine
import ChanTest.PenStateMachineWitnesses
import Chan.Defs.Signal.RhythmTimeline
import ChanTest.RhythmWitnesses

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open Chan.Proofs.PenStateMachine
private def bar (p i : Nat) : MergedBar Nat := MergedBar.singleton ⟨p,p,by rfl⟩ i
private def bs : List (MergedBar Nat) := [bar 2 0, bar 1 1, bar 2 2]
private def lastBar := bar 3 3
private def upExt : PenOnlineState := ⟨.up, .extending⟩
example : IsInclusionFree (bs ++ [lastBar]) ∧
    penOnlineState oldPenRule bs .preferEarlier = some upExt ∧
    penOnlineState oldPenRule (bs ++ [lastBar]) .preferEarlier = some upExt ∧
    oneEvent091 oldPenRule .preferEarlier bs lastBar upExt = true ∧
    allowed091 upExt upExt = true := by decide +kernel

open Chan.Defs.Signal ChanTest.RhythmWitnesses
example : firstPointAt buyDone j .up 8 = true ∧ buyDone.steps.length = 14 ∧
    rhythmAnchor? .latestPoint buyDone j 15 = none ∧
    rhythmAnchor? .latestActive buyDone j 15 = none ∧
    rhythmTimeline? .latestPoint buyDone j 15 = none ∧
    rhythmTimeline? .latestActive buyDone j 15 = none := by decide +kernel
