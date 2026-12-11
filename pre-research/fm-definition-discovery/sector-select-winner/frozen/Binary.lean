import Stability
set_option linter.unusedSectionVars false
namespace Regroup
open Regroup.Tree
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
end Regroup
