module
public import Fm14Stmts
@[expose] public section
namespace Fm14Review
open Chan.Defs.Order Chan.Defs.Path Chan.Proofs.SymmetryBasics
universe u
variable {P : Type u} [LinearOrder P]

private abbrev rank (l : List P) (a : P) := l.countP (fun p => decide (p < a))

private theorem rankMono (l : List P) {a b : P} (h : a ≤ b) : rank l a ≤ rank l b :=
  List.countP_mono_left fun _ _ hp => decide_eq_true (lt_of_lt_of_le (of_decide_eq_true hp) h)

private theorem rankLt {l : List P} {a b : P} (hab : a < b) (ha : a ∈ l) :
    rank l a < rank l b := by
  induction l with
  | nil => simp at ha
  | cons p l ih =>
    rcases List.mem_cons.mp ha with h | h
    · subst p
      have hm := rankMono l hab.le
      simpa [rank,List.countP_cons,hab] using Nat.lt_succ_of_le hm
    · have hh := ih h
      by_cases h1 : p < a
      · have h2 := h1.trans hab
        simpa [rank,List.countP_cons,h1,h2] using hh
      · by_cases h2 : p < b
        · simpa [rank,List.countP_cons,h1,h2] using Nat.lt_succ_of_lt hh
        · simpa [rank,List.countP_cons,h1,h2] using hh

private theorem rankIff {l : List P} (a b : P) (hb : b ∈ l) :
    rank l a ≤ rank l b ↔ a ≤ b := by
  refine ⟨fun h => le_of_not_gt fun hlt => (not_lt_of_ge h) (rankLt hlt hb), rankMono l⟩

theorem compress_sameOrderType (bars : List (Bar P)) :
    SameOrderType bars (SmallModel.compress bars).cells := by
  refine ⟨(SmallModel.compress bars).length_eq.symm, ?_⟩
  intro i j a b c d ha hb hc hd
  simp only [SmallModel.compress, List.getElem?_map,ha,Option.map_some,Option.some.injEq] at hc
  simp only [SmallModel.compress, List.getElem?_map,hb,Option.map_some,Option.some.injEq] at hd
  subst c
  subst d
  let ends := (bars.map Bar.lo ++ bars.map Bar.hi).dedup
  have hmem : b ∈ bars := List.mem_of_getElem? hb
  have lo : b.lo ∈ ends := List.mem_dedup.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨b,hmem,rfl⟩))
  have hi : b.hi ∈ ends := List.mem_dedup.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨b,hmem,rfl⟩))
  exact ⟨(rankIff _ _ lo).symm,(rankIff _ _ hi).symm,
    (rankIff _ _ lo).symm,(rankIff _ _ hi).symm⟩

#print axioms Fm14Review.compress_sameOrderType
end Fm14Review

