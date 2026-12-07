import INV_P123

namespace Audit2560
open Chan.Defs.Base
private theorem incident {A : Type*} {E : A → A → Prop} {x a b : A} {xs : List A}
    (edges : (a :: b :: xs).IsChain E) (hx : x ∈ a :: b :: xs) :
    ∃ y ∈ a :: b :: xs, E x y ∨ E y x := by
  induction xs generalizing a b with
  | nil =>
    rcases List.mem_cons.mp hx with h | h
    · subst x; exact ⟨b, by simp, .inl edges.rel⟩
    · have e : x = b := by simpa using h
      subst x; exact ⟨a, by simp, .inr edges.rel⟩
  | cons c cs ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst x; exact ⟨b, by simp, .inl edges.rel⟩
    · obtain ⟨y, hy, hxy⟩ := ih edges.tail h
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

theorem isolatedExtrema {P : Type*} [LinearOrder P] (r : PenRule)
    (bs : List (MergedBar P)) (tie : PenTiePolicy) {f : LocalFractal P} {fs : List (LocalFractal P)}
    (hscan : scanLocalFractals bs = f :: fs)
    (isolated : ∀ c ∈ scanLocalFractals bs, c.kind = f.kind →
      (∀ y ∈ scanLocalFractals bs, y.kind = f.kind →
        if f.kind = .top then y.extreme ≤ c.extreme else c.extreme ≤ y.extreme) →
      ∀ y ∈ scanLocalFractals bs, ¬(ValidPenPair r bs c y ∨ ValidPenPair r bs y c)) :
    (penPivots r bs tie).length = 1 ∧ parsePens r bs tie = [] := by
  obtain ⟨c, hc, hk, he⟩ := Fm2560.inv_p3_penPivots_has_global_extreme r bs tie hscan
  have hs := (Fm2560.penPivots_sublist r bs tie).subset
  have chain := Chan.Proofs.PenBridge.penPivots_isChain_validPenPair r bs tie
  have iso := isolated c (hs hc) hk he
  cases h : penPivots r bs tie with
  | nil => simp [h] at hc
  | cons a xs =>
    cases xs with
    | nil => simp [parsePens, h, connectPivots]
    | cons b ys =>
      rw [h] at chain hc hs
      obtain ⟨y, hy, edge⟩ := incident chain hc
      exact False.elim (iso y (hs hy) edge)
#print axioms isolatedExtrema
end Audit2560
