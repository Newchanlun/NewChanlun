import INV_P123
open Chan.Defs.Base Chan.Proofs.PenBridge
namespace R1Review
private theorem incident {α : Type*} {r : α → α → Prop} {a b c : α} {l : List α}
    (chain : (a :: b :: l).IsChain r) (mem : c ∈ a :: b :: l) :
    ∃ y ∈ a :: b :: l, r c y ∨ r y c := by
  induction l generalizing a b with
  | nil =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨b, by simp, Or.inl chain.rel⟩
    · exact ⟨a, by simp, Or.inr chain.rel⟩
  | cons d l ih =>
    rcases List.mem_cons.mp mem with rfl | ht
    · exact ⟨b, by simp, Or.inl chain.rel⟩
    · obtain ⟨y, hy, h⟩ := ih chain.tail ht
      exact ⟨y, List.mem_cons_of_mem _ hy, h⟩
theorem no_pen_if_extreme_has_no_edge {P : Type*} [LinearOrder P]
    (r : PenRule) (bs : List (MergedBar P)) (tie : PenTiePolicy)
    {f : LocalFractal P} {fs : List (LocalFractal P)} (scan : scanLocalFractals bs = f :: fs)
    (h : ∀ c ∈ scanLocalFractals bs, c.kind = f.kind →
      (∀ y ∈ scanLocalFractals bs, y.kind = f.kind →
        if f.kind = .top then y.extreme ≤ c.extreme else c.extreme ≤ y.extreme) →
      ∀ y ∈ scanLocalFractals bs, ¬ValidPenPair r bs c y ∧ ¬ValidPenPair r bs y c) :
    parsePens r bs tie = [] := by
  obtain ⟨c, hc, hk, hg⟩ := Fm2560.inv_p3_penPivots_has_global_extreme r bs tie scan
  have ch := penPivots_isChain_validPenPair r bs tie
  have sub := (Fm2560.penPivots_sublist r bs tie).subset
  unfold parsePens
  cases eq : penPivots r bs tie with
  | nil => rfl
  | cons a l =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [eq] at hc ch sub
      obtain ⟨y, hm, hy⟩ := incident ch hc
      exact False.elim (hy.elim (h c (sub hc) hk hg y (sub hm)).1 (h c (sub hc) hk hg y (sub hm)).2)
#print axioms no_pen_if_extreme_has_no_edge
end R1Review
