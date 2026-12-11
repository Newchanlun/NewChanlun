import Tree
set_option linter.unusedSectionVars false
namespace Regroup
open Regroup.Tree
variable {I K : Type} [DecidableEq I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (m : Market I K)
def edge (mode : Mode) (P C : Finset I) := cmp mode (m.rate P) (m.rate C)
def path (mode : Mode) {S : Finset I} (t : Tree S) (i : I) := route (edge m mode) i t
def rivals (mode : Mode) (S : Finset I) (i : I) := ∀ j∈S, j≠i → cmp mode (m.gross j) (m.rate S)

theorem cmpLe (mode : Mode) {x y : K} (h : cmp mode x y) : x≤y := by cases mode; exacts [le_of_lt h,h]
theorem cmpRight (mode : Mode) {x y z : K} (h : cmp mode x y) (hy : y≤z) : cmp mode x z := by
  cases mode; exacts [lt_of_lt_of_le h hy,le_trans h hy]

/-- A fixed tree is checked against the combined siblings *at each edge* of its unique route. -/
theorem fixed (mode : Mode) {S : Finset I} (t : Tree S) (i : I) :
    path m mode t i ↔ route (fun P C => cmp mode (m.rate (P \ C)) (m.rate P)) i t := by
  induction t with
  | leaf => rfl
  | node p kids ih =>
    constructor
    · rintro ⟨B,hB,hi,e,next⟩
      exact ⟨B,hB,hi,(m.edges mode (p.alive hB) (p.proper hB)).mp e,(ih B hB).mp next⟩
    · rintro ⟨B,hB,hi,e,next⟩
      exact ⟨B,hB,hi,(m.edges mode (p.alive hB) (p.proper hB)).mpr e,(ih B hB).mpr next⟩

theorem robustOf (mode : Mode) {S : Finset I} (t : Tree S) {i : I} (hi : i∈S) (h : rivals m mode S i) :
    path m mode t i := by
  induction t with
  | leaf j => exact Finset.mem_singleton.mp hi
  | @node S p kids ih =>
    obtain ⟨B,hB,ib⟩ := p.cover hi
    have sub := p.proper hB
    have live : (S \ B).Nonempty := Finset.sdiff_nonempty.mpr sub.not_ge
    have off (j) (hj : j∈S \ B) := h j (Finset.mem_sdiff.mp hj).1 (fun e => (Finset.mem_sdiff.mp hj).2 (e ▸ ib))
    have gain := (m.edges mode (p.alive hB) sub).mpr (m.below mode live _ off)
    exact ⟨B,hB,ib,gain,ih B hB ib (fun j hj ne => cmpRight mode (h j (sub.le hj) ne) (cmpLe mode gain))⟩

/-- The first edge of the binary root isolates competitor j, not the named target. -/
theorem peelNecessary (mode : Mode) {S : Finset I} {i j : I} (hi : i∈S) (hj : j∈S) (ne : i≠j)
    (h : path m mode (peelTree hi hj ne) i) : cmp mode (m.gross j) (m.rate S) := by
  obtain ⟨B,hB,ib,gain,_⟩ := h
  change B∈ ({S.erase j,{j}} : Finset (Finset I)) at hB
  simp only [Finset.mem_insert,Finset.mem_singleton] at hB
  rcases hB with rfl | rfl
  · have e := (m.edges mode ⟨i,Finset.mem_erase.mpr ⟨ne,hi⟩⟩ (Finset.erase_ssubset hj)).mp gain
    rwa [Finset.sdiff_erase_self hj,m.leaf] at e
  · exact (ne (Finset.mem_singleton.mp ib)).elim

theorem allIff (mode : Mode) {S : Finset I} {i : I} (hi : i∈S) :
    (∀ t : Tree S, path m mode t i) ↔ rivals m mode S i := by
  refine ⟨?_,fun h t => robustOf m mode t hi h⟩
  intro all j hj ne
  exact peelNecessary m mode hi hj ne.symm (all _)

theorem counterTree (mode : Mode) {S : Finset I} {i j : I} (hi : i∈S) (hj : j∈S) (ne : i≠j)
    (bad : ¬cmp mode (m.gross j) (m.rate S)) : ¬path m mode (peelTree hi hj ne) i :=
  fun r => bad (peelNecessary m mode hi hj ne r)

theorem endpoint (mode : Mode) {S : Finset I} (t : Tree S) {i : I} (h : path m mode t i) :
    S={i} ∨ cmp mode (m.rate S) (m.gross i) := by
  induction t with
  | leaf j => exact Or.inl ((show i=j from h) ▸ rfl)
  | node p kids ih =>
    obtain ⟨B,hB,_,test,more⟩ := h
    right
    obtain eq | past := ih B hB more
    · change cmp mode _ (m.rate B) at test
      rwa [eq,m.leaf] at test
    · exact trans mode test past

theorem existsIff (mode : Mode) {S : Finset I} {i : I} (hi : i∈S) :
    (∃ t : Tree S, path m mode t i) ↔ S={i} ∨ cmp mode (m.rate S) (m.gross i) := by
  refine ⟨fun ⟨t,h⟩ => endpoint m mode t h,?_⟩
  intro h
  rcases (show S.Nonempty from ⟨i,hi⟩).exists_eq_singleton_or_nontrivial with ⟨j,rfl⟩|hs
  · obtain rfl := Finset.mem_singleton.mp hi; exact ⟨.leaf i,rfl⟩
  · have e := h.resolve_left (Split.properOne hs hi).ne.symm
    exact ⟨star hs,(starRoute _ hs hi).mpr (by unfold edge; rwa [m.leaf])⟩
end Regroup
