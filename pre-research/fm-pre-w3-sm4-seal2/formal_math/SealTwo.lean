module
public import Extra
public section
namespace Chan.Proofs.RhythmTimelineBasics
open Chan.Defs.Alt Chan.Defs.Signal Chan.Proofs.RhythmBasics
universe u
variable {P : Type u} [LinearOrder P]

theorem rhythmAnchor?_active_fallback (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) {e : Decomposition P}
    (he : d.reorigin? 0 = some e)
    (bad : ∀ o, choose e judge cut = some o → cut < o ∨ originActive d judge o cut = false) :
    rhythmAnchor? (.active choose) d judge cut = rhythmAnchor? .latestActive d judge cut := by
  have h0 : d.reorigin? 0 = some (T.zero d) := by
    simp [Decomposition.reorigin?, T.zero, Collide.reset]
  have eq : T.zero d = e := Option.some.inj (h0.symm.trans he)
  exact Extra.fallback d judge cut choose (eq ▸ bad)

theorem active_representation_iff (d : Decomposition P) (judge : StrengthJudge P)
    (r : Nat → Option Rhythm) :
    (∃ choose : Decomposition P → StrengthJudge P → Nat → Option Nat,
        ∀ cut, rhythmTimeline? (.active choose) d judge cut = r cut) ↔
      (∀ cut, FaithfulAt d judge cut (r cut)) ∧
      (∀ k, firstPointAt d judge .up k = true → r k = some .bottom) ∧
      (∀ k, firstPointAt d judge .down k = true → r k = some .top) ∧
      (∀ cut, constructionActive d judge .up cut = true →
        constructionActive d judge .down cut = true →
        r cut = some .bottom ∨ r cut = some .top) := by
  exact Extra.range_iff d judge r

#print axioms rhythmAnchor?_active_fallback
#print axioms active_representation_iff

end Chan.Proofs.RhythmTimelineBasics
