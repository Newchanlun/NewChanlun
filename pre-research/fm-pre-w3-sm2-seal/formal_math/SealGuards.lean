import ChanTest.RhythmWitnesses
import Chan.Defs.Signal.RhythmTimeline
open Chan.Defs.Signal ChanTest.RhythmWitnesses
example : rhythmAnchor? buyDone j 7 = none ∧ rhythmTimeline? buyDone j 7 = none ∧
    rhythmAnchor? buyDone j 8 = some 8 ∧ rhythmTimeline? buyDone j 8 = some .bottom ∧
    rhythmTimeline? buyDone j 14 = some .middle ∧ rhythmTimeline? sellDone j 8 = some .top ∧
    rhythmAnchor? buyDone j 15 = none ∧ rhythmTimeline? buyDone j 15 = none ∧
    rhythmTimeline? buyDone (fun _ _ _ _ => false) 8 = none := by decide +kernel

