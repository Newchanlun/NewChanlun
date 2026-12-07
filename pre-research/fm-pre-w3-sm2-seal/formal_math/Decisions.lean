import SealWitnesses
import PolicyCausal
open Chan.Defs.Signal Chan.Defs.Alt ChanTest.RhythmWitnesses ChanTest.RhythmTimelineWitnesses AuditPolicy
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
example : ((cross false).reorigin? 8).any (fun e => inConstruction e j .up 19) = true ∧
    ((cross false).reorigin? 19).any (fun e => inConstruction e j .down 19) = true := by decide +kernel
example : ([18,19,20,23,24].map (fun c => [rhythmTimeline? extended j c,readP .earliest extended j c,
    readP .unionLatest extended j c,readP .unionOldCenter extended j c])) =
    [[some .bottom,some .bottom,some .bottom,some .bottom],[some .top,some .bottom,some .top,some .top],
     [some .top,some .bottom,some .top,some .bottom],[some .top,some .bottom,some .top,some .top],
     [some .middle,some .bottom,some .bottom,some .bottom]] := by decide +kernel
example : ([Pol.earliest,.unionLatest,.unionOldCenter].map (fun p => (choose p extended j 24).map Prod.fst)) =
    [some 8,some 8,some 8] ∧ firstPointAt extended j .up 24 = false ∧ firstPointAt extended j .down 24 = false :=
  by decide +kernel

example : (List.range 5).all (fun i => !firstPointAt extended j .up (20+i) &&
    !firstPointAt extended j .down (20+i)) = true := by decide +kernel
