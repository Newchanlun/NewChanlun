import ChanTest.Closeout2320Regressions
#check ChanTest.Closeout2320Regressions.w1_revision_count
#check ChanTest.Closeout2320Regressions.w2_sample_candidates
#check ChanTest.Closeout2320Regressions.w2_exact_image_contains_two
#check Chan.Defs.Path.FiniteImage.exactImage
#check Chan.Defs.Path.FiniteImage.unique
#check Chan.Defs.Path.TailSpectrum.confined
#check List.nodup_dedup
#check List.length_filter_le
open Chan.Defs.Path
example {A B : Type} [DecidableEq B] (legal : History A → Bool)
    (f : History A → B) (h : History A) (samples : List (History A)) :
    (sampleCandidatesOn legal f h samples).Nodup := List.nodup_dedup _
example {A B K : Type} [DecidableEq B] (h tail : History A) (ks : List K)
    (d : ks.Nodup) (level : K → Nat) (r : History A → K → Option B) :
    (RevisionCount.measure h tail ks d level r).rewritten ≤ ks.length := List.length_filter_le ..
