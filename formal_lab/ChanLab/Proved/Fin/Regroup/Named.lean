module

public import ChanLab.Proved.Fin.Regroup.Tree

/-! 先定名字：指定树、存在一种编制、每种编制，以及限真二叉的各自判据。 -/

@[expose] public section

namespace ChanLab.Fin.Regroup
open ChanLab.Fin.Regroup.Tree
variable {I K : Type} [DecidableEq I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (m : Market I K)
def edge (mode : Mode) (P C : Finset I) := cmp mode (m.rate P) (m.rate C)
def path (mode : Mode) {S : Finset I} (t : Tree S) (i : I) := route (edge m mode) i t
def rivals (mode : Mode) (S : Finset I) (i : I) := ∀ j∈S, j≠i → cmp mode (m.gross j) (m.rate S)

omit [Field K] [IsStrictOrderedRing K] in
theorem cmpLe (mode : Mode) {x y : K} (h : cmp mode x y) : x≤y := by cases mode; exacts [le_of_lt h,h]
omit [Field K] [IsStrictOrderedRing K] in
theorem cmpRight (mode : Mode) {x y z : K} (h : cmp mode x y) (hy : y≤z) : cmp mode x z := by
  cases mode; exacts [lt_of_lt_of_le h hy,le_trans h hy]

/-- 给定编制：逐边比较的是该步全部兄弟的合计，不是每个兄弟分别比较。 -/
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

/-- 反例根分叉单列竞争股 j，而非预先点名的目标股。 -/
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

omit [DecidableEq I] [IsStrictOrderedRing K] in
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

omit [IsStrictOrderedRing K] in
theorem existsIff (mode : Mode) {S : Finset I} {i : I} (hi : i∈S) :
    (∃ t : Tree S, path m mode t i) ↔ S={i} ∨ cmp mode (m.rate S) (m.gross i) := by
  refine ⟨fun ⟨t,h⟩ => endpoint m mode t h,?_⟩
  intro h
  rcases (show S.Nonempty from ⟨i,hi⟩).exists_eq_singleton_or_nontrivial with ⟨j,rfl⟩|hs
  · obtain rfl := Finset.mem_singleton.mp hi; exact ⟨.leaf i,rfl⟩
  · have e := h.resolve_left (Split.properOne hs hi).ne.symm
    exact ⟨star hs,(starRoute _ hs hi).mpr (by unfold edge; rwa [m.leaf])⟩
end ChanLab.Fin.Regroup

namespace ChanLab.Fin.Regroup
open ChanLab.Fin.Regroup.Tree
variable {I K : Type} [DecidableEq I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (m : Market I K)
omit [IsStrictOrderedRing K] in
theorem neverIff (mode : Mode) {S : Finset I} {i : I} (hi : i∈S) :
    (∀ t : Tree S, ¬path m mode t i) ↔ S≠{i} ∧ ¬cmp mode (m.rate S) (m.gross i) := by
  rw [←not_exists,existsIff m mode hi,not_or]
theorem sensitiveIff (mode : Mode) {S : Finset I} {i : I} (hi : i∈S) :
    ((∃ t : Tree S, path m mode t i) ∧ ∃ t : Tree S, ¬path m mode t i) ↔
      (S={i} ∨ cmp mode (m.rate S) (m.gross i)) ∧
        ∃ j∈S, j≠i ∧ ¬cmp mode (m.gross j) (m.rate S) := by
  classical
  rw [existsIff m mode hi,←not_forall,allIff m mode hi]
  simp only [rivals,not_forall,exists_prop]
end ChanLab.Fin.Regroup

namespace ChanLab.Fin.Regroup
open ChanLab.Fin.Regroup.Tree
variable {I : Type} [DecidableEq I]
def binary : {S : Finset I} → Tree S → Prop
  | _, .leaf _ => True
  | _, .node p kids => p.parts.card=2 ∧ ∀ B, ∀ h : B∈p.parts, binary (kids B h)
theorem peelTwo {S : Finset I} {i j : I} (hi : i∈S) (hj : j∈S) (ne : i≠j) :
    (Split.peel hi hj ne).parts.card=2 := by
  have h : S.erase j ≠ {j} := fun e => (Finset.notMem_erase j S) (e ▸ Finset.mem_singleton_self j)
  change ({S.erase j,{j}} : Finset (Finset I)).card=2
  simp [h]
theorem binaryFill {S : Finset I} (hs : S.Nonempty) : ∃ t : Tree S, binary t := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    rcases hs.exists_eq_singleton_or_nontrivial with ⟨i,rfl⟩ | big
    · exact ⟨.leaf i,True.intro⟩
    · obtain ⟨i,hi,j,hj,ne⟩ := big
      let p := Split.peel hi hj ne
      have smaller (B) (hB : B∈p.parts) : ∃ t : Tree B, binary t :=
        ih B.card (hn ▸ Finset.card_lt_card (p.proper hB)) (p.alive hB) rfl
      classical
      exact ⟨.node p (fun B hB => (smaller B hB).choose),peelTwo hi hj ne,
        fun B hB => (smaller B hB).choose_spec⟩
noncomputable def binaryPeel {S : Finset I} {i j : I} (hi : i∈S) (hj : j∈S) (ne : i≠j) : Tree S :=
  let p := Split.peel hi hj ne
  .node p (fun _ hB => (binaryFill (p.alive hB)).choose)
theorem isBinaryPeel {S : Finset I} {i j : I} (hi : i∈S) (hj : j∈S) (ne : i≠j) :
    binary (binaryPeel hi hj ne) := ⟨peelTwo hi hj ne,fun _ hB => (binaryFill ((Split.peel hi hj ne).alive hB)).choose_spec⟩

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (m : Market I K)
theorem binaryAll (mode : Mode) {S : Finset I} {i : I} (hi : i∈S) :
    (∀ t : Tree S, binary t → path m mode t i) ↔ rivals m mode S i := by
  refine ⟨?_,fun h t _ => robustOf m mode t hi h⟩
  intro all j hj ne
  obtain ⟨B,hB,ib,gain,_⟩ := all (binaryPeel hi hj ne.symm) (isBinaryPeel hi hj ne.symm)
  change B∈ ({S.erase j,{j}} : Finset (Finset I)) at hB
  simp only [Finset.mem_insert,Finset.mem_singleton] at hB
  rcases hB with rfl | rfl
  · have e := (m.edges mode ⟨i,Finset.mem_erase.mpr ⟨ne.symm,hi⟩⟩ (Finset.erase_ssubset hj)).mp gain
    rwa [Finset.sdiff_erase_self hj,m.leaf] at e
  · exact (ne (Finset.mem_singleton.mp ib).symm).elim
omit [IsStrictOrderedRing K] in
theorem binaryExists (mode : Mode) {S : Finset I} {i : I} (hi : i∈S) :
    (∃ t : Tree S, binary t ∧ path m mode t i) ↔ S={i} ∨ cmp mode (m.rate S) (m.gross i) := by
  refine ⟨fun ⟨t,_,h⟩ => endpoint m mode t h,?_⟩
  intro h
  rcases (show S.Nonempty from ⟨i,hi⟩).exists_eq_singleton_or_nontrivial with ⟨j,rfl⟩|hs
  · obtain rfl := Finset.mem_singleton.mp hi; exact ⟨.leaf i,True.intro,rfl⟩
  · obtain ⟨j,hj,ne⟩ := hs.exists_ne i
    have e := h.resolve_left (Split.properOne hs hi).ne.symm
    exact ⟨binaryPeel hj hi ne,isBinaryPeel hj hi ne,{i},by simp [Split.peel],Finset.mem_singleton_self _,
      (by unfold edge; rwa [m.leaf]),singleRoute _ _ rfl⟩
end ChanLab.Fin.Regroup
