module
public import Short
open Chan.Defs.Signal Chan.Defs.Alt ChanTest.RhythmTimelineWitnesses ChanTest.RhythmWitnesses AuditPolicy
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
example : [RhythmPolicy.latestPoint,.latestActive].all (fun p =>
    (rhythmTimeline? p buyDone j 7 == none) &&
    (rhythmTimeline? p buyDone j 8 == some .bottom) &&
    (rhythmTimeline? p buyDone j 14 == some .middle) &&
    (rhythmTimeline? p sellDone j 8 == some .top) &&
    (rhythmAnchor? p buyDone j 7 == none) && (rhythmAnchor? p buyDone j 8 == some 8) &&
    (rhythmAnchor? p buyDone j 15 == none) && (rhythmTimeline? p buyDone j 15 == none)) = true := by decide +kernel
example : rhythmAnchor? .latestActive extended j 23 = some 19 ∧
    rhythmAnchor? .latestActive extended j 24 = some 8 ∧
    rhythmTimeline? .latestActive extended j 23 = some .top ∧
    rhythmTimeline? .latestActive extended j 24 = some .bottom := by decide +kernel
example : [RhythmPolicy.latestPoint,.latestActive].all (fun p =>
    rhythmTimeline? p Short.W17.path j 17 != readP .unionOldCenter Short.W17.path j 17) = true ∧
    [RhythmPolicy.latestPoint,.latestActive].all (fun p =>
    rhythmTimeline? p Short.W29.path j 29 != readP .unionLatest Short.W29.path j 29) = true := by decide +kernel
