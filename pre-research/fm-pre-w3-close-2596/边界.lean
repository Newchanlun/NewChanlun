import Chan.Proofs.RhythmTimelineBasics
import ChanTest.RhythmTimelineWitnesses
open Chan.Defs.Signal ChanTest.RhythmWitnesses ChanTest.RhythmTimelineWitnesses
example : rhythmTimeline? .latestPoint extended j 18 = some .bottom ∧
    rhythmAt? extended j 18 = none := by decide +kernel
example : rhythmAnchor? .latestPoint extended j 25 = none ∧
    rhythmAnchor? .latestActive extended j 25 = none := by decide +kernel
example : Chan.Proofs.RhythmTimelineBasics.NoOverlap extended j 0 := by
  intro o o' s s' hoo hzero
  omega
example : rhythmAnchor? .latestPoint extended j 0 = none ∧
    rhythmAnchor? .latestActive extended j 0 = none ∧
    rhythmTimeline? .latestPoint extended j 0 = none := by decide +kernel
