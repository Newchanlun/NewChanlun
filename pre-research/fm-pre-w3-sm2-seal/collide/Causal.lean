module
public import Properties
@[expose] public section
namespace Chan.Defs.Signal.Collide
open Chan.Defs.Alt
universe u
variable {P : Type u} [LinearOrder P]

theorem fixed_geometry (a b : Decomposition P) (j v : StrengthJudge P)
    (t : a.steps = b.steps) (z : a.ledger.centers = b.ledger.centers)
    (n : a.depth = b.depth) (p : ∀ i, a.prices? i = b.prices? i)
    (o : a.origin = b.origin)
    (f : ∀ s, firstPoint a j s a.origin = firstPoint b v s b.origin) (c : Nat) :
    rhythmAt? a j c = rhythmAt? b v c := by
  have recent (i k : Nat) : a.recent i k = b.recent i k := by simp only [Decomposition.recent, z]
  have phase (k : Nat) : phaseAt a k = phaseAt b k := by simp only [phaseAt, t, recent, o]
  have geom (s : Dir) (k : Nat) : thirdGeometry a s k = thirdGeometry b s k := by
    simp only [thirdGeometry, recent, o, p, t]
    all_goals split <;> first | rfl | (split <;> simp_all)
  have third (s : Dir) (k : Nat) : thirdPoint a s k = thirdPoint b s k := by
    simp only [thirdPoint, geom, phase]
  have outcomes (s : Dir) : constructionOutcome? a j s c = constructionOutcome? b v s c := by
    unfold constructionOutcome?
    rw [f]
    simp only [t, n, o, z, recent, isThirdBuy, isThirdSell, isPseudoThirdBuy, isPseudoThirdSell, third]
  simp only [rhythmAt?, outcomes]

theorem event_prefix (a b : Decomposition P) (j v : StrengthJudge P)
    (t : a.steps = b.steps) (z : a.ledger.centers = b.ledger.centers)
    (n : a.depth = b.depth) (p : ∀ i, a.prices? i = b.prices? i) (c : Nat)
    (h : ∀ k ≤ c, ∀ s, F.firstPointAt a j s k = F.firstPointAt b v s k) :
    F.rhythmTimeline? a j c = F.rhythmTimeline? b v c := by
  have ha : F.rhythmAnchor? a j c = F.rhythmAnchor? b v c := by
    unfold F.rhythmAnchor?
    rw [t]
    split
    · rfl
    · apply find_prefix
      intro k hk
      simp only [List.mem_reverse, List.mem_range] at hk
      simp only [h k (by omega)]
  cases hb : F.rhythmAnchor? b v c with
  | none => simp [F.rhythmTimeline?, ha, hb]
  | some o =>
    obtain ⟨ho,hc,_⟩ := anchor_bounds _ _ _ _ hb
    have eb : o ≤ b.steps.length := by omega
    have ea : o ≤ a.steps.length := t ▸ eb
    rw [fixed_read _ _ _ _ (ha.trans hb), fixed_read _ _ _ _ hb]
    simp only [F.Decomposition.reorigin?, dite_eq_left ea, dite_eq_left eb, Option.bind_some]
    apply fixed_geometry (reset a o ea) (reset b o eb) j v t z n p rfl
    intro s
    simpa [F.firstPointAt, F.Decomposition.reorigin?, ea, eb] using h o ho s

end Chan.Defs.Signal.Collide
