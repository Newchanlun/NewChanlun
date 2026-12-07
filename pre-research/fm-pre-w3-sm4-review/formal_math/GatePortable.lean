import ChanTest.RhythmTimelineWitnesses
open Chan.Defs.Signal ChanTest.RhythmWitnesses ChanTest.RhythmTimelineWitnesses
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

example :
    firstPointAt extended j .down 19 = true ∧
    (extended.reorigin? 8).any (fun e => inConstruction e j .up 19) = true ∧
    rhythmAnchor? (.active fun _ _ _ => some 8) extended j 19 = some 19 := by
  decide +kernel

example :
    rhythmAnchor? .latestPoint extended j 24 = some 19 ∧
    outcome 19 .down 24 = some .failed ∧ outcome 8 .up 24 = some .forming := by
  decide +kernel

example :
    firstPointAt buyDone j .up 8 = true ∧
    rhythmTimeline? .latestPoint buyDone j 7 = none ∧
    rhythmTimeline? .latestPoint buyDone j 15 = none := by
  decide +kernel
