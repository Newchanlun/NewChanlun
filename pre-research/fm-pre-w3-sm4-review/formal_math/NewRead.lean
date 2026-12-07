module
public import More
@[expose] public section
namespace T
open Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Signal.Collide Chan.Proofs.RhythmBasics Chan.Proofs.RhythmTimelineBasics
variable {P : Type _} [LinearOrder P]
variable (d : Decomposition P) (j : StrengthJudge P) (f : Fn P)
theorem mid (c : Nat) :
    rhythmTimeline? (.active f) d j c = some .middle ↔
    (rhythmAnchor? .latestPoint d j c).isSome = true ∧ constructionActive d j .up c = false ∧ constructionActive d j .down c = false := by
  have hh := has d j (.active f) c
  have hn := noneAcross d j (.active f) c
  change rhythmAnchor? (.active f) d j c = none ↔ rhythmAnchor? .latestPoint d j c = none at hn
  constructor
  · intro hr
    have notlive (s : Dir) : constructionActive d j s c = false := by
      cases h : constructionActive d j s c with
      | false => rfl
      | true =>
        obtain ⟨t,_,ht⟩ := endLive _ _ f _ _ h
        rw [hr] at ht; cases t <;> contradiction
    refine ⟨?_,notlive _,notlive _⟩
    cases h : rhythmAnchor? .latestPoint d j c with
    | none => rw [hn.mpr h, hr] at hh; contradiction
    | some _ => rfl
  · rintro ⟨hl,hu,hd⟩
    cases hr : rhythmTimeline? (.active f) d j c with
    | none =>
      have hna : rhythmAnchor? (.active f) d j c = none := by
        cases ha : rhythmAnchor? (.active f) d j c <;> simp_all
      rw [hn.mp hna] at hl; contradiction
    | some r =>
      cases r
      · have := supported d j (.active f) .up c hr; simp_all
      · rfl
      · have := supported d j (.active f) .down c hr; simp_all
theorem faithful (c : Nat) : FaithfulAt d j c (rhythmTimeline? (.active f) d j c) := by
  refine ⟨?_,?_,fun hu hd hl => (mid _ _ f _).mpr ⟨hl,hu,hd⟩,?_⟩
  · intro hu hd
    obtain ⟨s,hs,h⟩ := endLive _ _ f _ _ hu
    cases s <;> simp_all
  · intro hd hu
    obtain ⟨s,hs,h⟩ := endLive _ _ f _ _ hd
    cases s <;> simp_all
  · intro hn; simp [rhythmTimeline?,(noneAcross d j (.active f) c).mpr hn]
theorem unique (c : Nat) (h : ¬ (constructionActive d j .up c = true ∧ constructionActive d j .down c = true))
    {r} (hr : FaithfulAt d j c r) : r = rhythmTimeline? (.active f) d j c := by
  obtain ⟨a,b,e,hf⟩ := hr
  obtain ⟨a',b',e',f'⟩ := faithful d j f c
  cases hu : constructionActive d j .up c <;> cases hd : constructionActive d j .down c <;>
    cases ha : rhythmAnchor? .latestPoint d j c <;> simp_all
end T
