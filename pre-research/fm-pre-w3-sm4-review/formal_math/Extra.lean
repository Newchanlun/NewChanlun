module
public import Verified
@[expose] public section
namespace Extra
open Chan.Defs.Signal Chan.Defs.Alt Chan.Proofs.RhythmTimelineBasics
variable {P : Type _} [LinearOrder P]
theorem fallback (d : Decomposition P) (j : StrengthJudge P) (c : Nat) (f : T.Fn P)
    (bad : ∀ o, f (T.zero d) j c = some o → c < o ∨ originActive d j o c = false) :
    rhythmAnchor? (.active f) d j c = rhythmAnchor? .latestActive d j c := by
  by_cases hc : c ≤ d.steps.length
  · by_cases h : R.hit d j c
    · rcases h with h | h
      all_goals exact (T.self d j _ _ _ h).trans (T.self d j _ _ _ h).symm
    · change rhythmAnchor? (.active f) d j c = rhythmAnchor? (.active _) d j c
      rw [T.form _ _ _ _ hc h,T.form _ _ _ _ hc h]
      cases R.live d j c with
      | none => rfl
      | some a =>
        cases v : f (T.zero d) j c with
        | none => rfl
        | some k =>
          have hk := bad k v
          rcases hk with h | h
          · simp [Nat.not_le.mpr h]
          · simp [h]
  · simp [rhythmAnchor?,show d.steps.length < c by omega]
theorem range_iff (d : Decomposition P) (j : StrengthJudge P) (r : Nat → Option Rhythm) :
    (∃ f : T.Fn P, ∀ c, rhythmTimeline? (.active f) d j c = r c) ↔
      (∀ c, FaithfulAt d j c (r c)) ∧
      (∀ c, firstPointAt d j .up c = true → r c = some .bottom) ∧
      (∀ c, firstPointAt d j .down c = true → r c = some .top) ∧
      (∀ c, constructionActive d j .up c = true → constructionActive d j .down c = true →
        r c = some .bottom ∨ r c = some .top) := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨fun c => h c ▸ faithful_active f d j c,
      fun c hc => h c ▸ rhythmTimeline?_at_firstBuy (.active f) d j c hc,
      fun c hc => h c ▸ rhythmTimeline?_at_firstSell (.active f) d j c hc,
      fun c hu hd => h c ▸ active_bottom_or_top_of_both_active f d j c hu hd⟩
  · rintro ⟨hf,hb,ht,hd⟩; exact active_representation d j r hf hb ht hd
end Extra
