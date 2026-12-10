import TypedGlue
namespace R2.Atomize
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.TrendTypeBasics R2.TypedGlue
variable {P : Type _} [LinearOrder P] {xs : List (Seg P)}

/-- 在原输入上确实首尾相接的盘整链；空链只占零长区间。 -/
def Cover (a b : Nat) : List (Finished xs) → Prop
  | [] => a = b
  | f::fs => f.first = a ∧ classifyTrend f = some .consolidation ∧ Cover f.stop b fs

theorem cover_append {a c b : Nat} {p q : List (Finished xs)} (l : Cover a c p) (r : Cover c b q) :
    Cover a b (p ++ q) := by
  induction p generalizing a with
  | nil => exact (show a = c from l) ▸ r
  | cons x ps ih => exact ⟨l.1,l.2.1,ih l.2.2⟩

theorem cover_fields {a b : Nat} {bs : List (Finished xs)} (h : Cover a b bs) (ne : bs ≠ []) :
    bs.head?.map Finished.first = some a ∧ bs.getLast?.map Finished.stop = some b ∧
    bs.IsChain (fun x y => x.stop = y.first) ∧ ∀ x ∈ bs, classifyTrend x = some .consolidation := by
  induction bs generalizing a with
  | nil => contradiction
  | cons x cs ih =>
    obtain ⟨hx,hk,hr⟩ := h
    cases cs with
    | nil =>
      change x.stop = b at hr
      exact ⟨by simpa using hx,by simpa using hr,by simp,by simpa using hk⟩
    | cons y ys =>
      obtain ⟨hh,hl,chain,typed⟩ := ih hr (by simp)
      have hxy : y.first = x.stop := by simpa using hh
      refine ⟨by simpa using hx,?_,List.isChain_cons_cons.mpr ⟨hxy.symm,chain⟩,?_⟩
      · simpa using hl
      · intro f hf; rcases List.mem_cons.mp hf with rfl|tail
        · exact hk
        · exact typed f tail

/-- 固定一本含枢账，输出每个原枢各占一块；内部补切恰在非末枢的 stop。 -/
abbrev Pieces (a b : Nat) (cs : List (Center P)) (parts : List (Finished xs)) :=
  Cover a b parts ∧ parts.map Finished.centers = cs.map (fun z => [z]) ∧
  parts.map Finished.stop = cs.dropLast.map Center.stop ++ [b]

theorem split_book (f : Finished xs) (nonempty : f.centers ≠ []) :
    ∃ ps : List (Finished xs), Pieces f.first f.stop f.centers ps := by
  have build (zs : List (Center P)) (b : Finished xs) (e : b.centers = zs) (hn : zs ≠ []) :
      ∃ ps : List (Finished xs), Pieces b.first b.stop zs ps := by
    induction zs generalizing b with
    | nil => contradiction
    | cons z zs ih =>
      cases zs with
      | nil =>
        have hc : classifyTrend b = some .consolidation :=
          (classifyTrend_eq_consolidation_iff b).2 (by simp [IsConsolidation,e])
        exact ⟨[b],⟨rfl,hc,rfl⟩,by simp [e],rfl⟩
      | cons w ws =>
        have order := b.ordered
        rw [e,List.pairwise_cons] at order
        have iz := b.inside z (by simp [e]); have iw := b.inside w (by simp [e])
        have dz : z.start+3 ≤ z.stop := by simp [Center.stop,Center.cover]
        have dw : w.start+3 ≤ w.stop := by simp [Center.stop,Center.cover]
        have zw := order.1 w List.mem_cons_self
        have lo : b.first < z.stop := by have := iz.1; omega
        have hi : z.stop < b.stop := by have := iw.2.1; omega
        obtain ⟨l,r,⟨hl,ht,hz⟩,⟨hr,he,hw⟩⟩ := (exact_split b z.stop [z] (w::ws) e).2
          ⟨lo,hi,by simp,order.1⟩
        obtain ⟨tail,hc,hm,hstop⟩ := ih r hw (by simp)
        have lk := (classifyTrend_eq_consolidation_iff l).2 (by simp [IsConsolidation,hz])
        refine ⟨l::tail,⟨hl,lk,?_⟩,?_,?_⟩
        · simpa only [ht,← he,← hr] using hc
        · simp [hz,hm]
        · simp only [List.map_cons,List.dropLast_cons_cons,List.cons_append,ht,hstop,he]
  exact build _ f rfl nonempty
end R2.Atomize
