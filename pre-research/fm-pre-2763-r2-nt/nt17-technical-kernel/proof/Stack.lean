module
public import Reference
@[expose] public section
namespace Technical.Kernel
open Chan.Defs Chan.Defs.Base
abbrev Fk := LocalFractal ℚ
def anchorOf (e : Fk → Fk → Bool) (xs : List Fk) : List Fk :=
  let stk := xs.foldl (penPivots.stepPivots e) []
  (stk.head?.map (fun c => (c.first.1 :: c.first.2).reverse)).getD []
private theorem stack_tail (e : Fk → Fk → Bool) (a : Fk) (xs : List Fk)
    (prefixRev : List Fk) (tail : List (PenPivotCluster ℚ))
    (h : (a::xs).IsChain (fun x y => y.kind ≠ x.kind ∧ e x y = true)) :
    let stk := xs.foldl (penPivots.stepPivots e) (⟨(a, prefixRev),[]⟩ :: tail)
    (stk.head?.map (fun c => (c.first.1 :: c.first.2).reverse)).getD [] =
      prefixRev.reverse ++ a :: xs := by
  induction xs generalizing a prefixRev tail with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨⟨hk,he⟩,hs⟩ := List.isChain_cons_cons.mp h
    simp only [List.foldl_cons]
    have step : penPivots.stepPivots e (⟨(a,prefixRev),[]⟩ :: tail) b =
        ⟨(b,a::prefixRev),[]⟩ :: ⟨(a,prefixRev),[]⟩ :: tail := by
      simp [penPivots.stepPivots,penPivots.equalExtreme,hk,penPivots.linkPivot,he]
    rw [step,ih b (a::prefixRev) _ hs]
    simp
theorem anchor_complete (e : Fk → Fk → Bool) (xs : List Fk)
    (h : xs.IsChain (fun x y => y.kind ≠ x.kind ∧ e x y = true)) :
    anchorOf e xs = xs := by
  cases xs with
  | nil => rfl
  | cons a xs => exact stack_tail e a xs [] [] h
end Technical.Kernel
