import Search
import DomainProof
open Chan.Defs.Signal Chan.Defs.Alt Chan.Proofs.RhythmTimelineBasics
open ChanTest.RhythmWitnesses ChanTest.RhythmTimelineWitnesses AuditPolicy
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
example : FaithfulAt extended j 25 none ∧ ¬ FaithfulAt extended j 25 (some .middle) := by
  unfold FaithfulAt
  decide +kernel
example : FaithfulAt extended j 19 none ∧ FaithfulAt extended j 19 (some .middle) := by
  unfold FaithfulAt
  decide +kernel
example : outcome 19 .down 23 = some .forming ∧
    rhythmTimeline? extended j 23 = some .top ∧ rhythmTimeline? extended j 24 = some .middle ∧
    (choose .earliest extended j 19).map Prod.fst = some 8 ∧
    (choose .unionLatest extended j 24).map Prod.fst = some 8 := by decide +kernel
#eval Sweep.data.map (fun d => (events d j d.steps.length).map (fun p => (p.1,p.2 == .up)))

