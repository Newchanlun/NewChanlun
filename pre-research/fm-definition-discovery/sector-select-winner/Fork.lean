import Stop
set_option linter.unusedSectionVars false
namespace Pick
open Regroup
variable {I : Type} [DecidableEq I]
theorem apartNe {A B : Finset I} (a : A.Nonempty) (d : Disjoint A B) : A≠B := by
  rintro rfl; obtain ⟨i,hi⟩ := a; exact Finset.disjoint_left.mp d hi hi
def split2 {S A B : Finset I} (a : A.Nonempty) (b : B.Nonempty) (d : Disjoint A B) (u : A∪B=S) : Split S where
  inhabited := u ▸ a.mono Finset.subset_union_left
  parts := {A,B}
  alive h := by simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl <;> assumption
  proper h := by
    subst S; simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · obtain ⟨j,hj⟩ := b
      exact (Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr
        ⟨j,Finset.mem_union_right _ hj,fun jA => Finset.disjoint_left.mp d jA hj⟩
    · obtain ⟨i,hi⟩ := a
      exact (Finset.ssubset_iff_of_subset Finset.subset_union_right).mpr
        ⟨i,Finset.mem_union_left _ hi,Finset.disjoint_left.mp d hi⟩
  apart x y ne := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at x y
    rcases x with rfl|rfl <;> rcases y with rfl|rfl <;> first | exact (ne rfl).elim | exact d | exact d.symm
  cover {i} hi := by
    rw [←u,Finset.mem_union] at hi; rcases hi with hi|hi
    exacts [⟨A,by simp,hi⟩,⟨B,by simp,hi⟩]
def fork {S A B : Finset I} (a : A.Nonempty) (b : B.Nonempty) (d : Disjoint A B)
    (u : A∪B=S) (ta : Regroup.Tree A) (tb : Regroup.Tree B) : Regroup.Tree S :=
  .node (split2 a b d u) fun C hC =>
    if h : C=A then h ▸ ta else
      have hb : C=B := ((Finset.mem_insert.mp hC).resolve_left h |> Finset.mem_singleton.mp)
      hb ▸ tb
theorem binaryFork {S A B : Finset I} (a : A.Nonempty) (b : B.Nonempty) (d : Disjoint A B)
    (u : A∪B=S) (ta : Regroup.Tree A) (tb : Regroup.Tree B) (ha : binary ta) (hb : binary tb) :
    binary (fork a b d u ta tb) := by
  have n := apartNe a d
  refine ⟨by change ({A,B} : Finset (Finset I)).card=2; simp [n],?_⟩
  intro C hc
  change C∈({A,B}:Finset (Finset I)) at hc
  simp only [Finset.mem_insert,Finset.mem_singleton] at hc
  rcases hc with rfl|rfl
  · simpa only [dite_true] using ha
  · simpa only [dite_eq_right n.symm] using hb

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (m : Market I K)
theorem liveFork (mode : Mode) {S A B : Finset I} (a : A.Nonempty) (b : B.Nonempty) (d : Disjoint A B)
    (u : A∪B=S) (ta : Regroup.Tree A) (tb : Regroup.Tree B) :
    live m mode (fork a b d u ta tb) ↔
      (edge m mode S A ∧ live m mode ta) ∨ (edge m mode S B ∧ live m mode tb) := by
  unfold fork; rw [nodeLive]; have n := apartNe a d
  constructor
  · rintro ⟨C,hc,e,h⟩
    have v : C=A ∨ C=B := by simpa only [split2,Finset.mem_insert,Finset.mem_singleton] using hc
    rcases v with rfl|rfl
    · exact Or.inl ⟨e,by simpa using h⟩
    · exact Or.inr ⟨e,by simpa only [dite_eq_right n.symm] using h⟩
  · rintro (⟨e,h⟩|⟨e,h⟩)
    · exact ⟨A,by simp [split2],e,by simpa using h⟩
    · exact ⟨B,by simp [split2],e,by simpa only [dite_eq_right n.symm] using h⟩
theorem merged {A B : Finset I} (a : A.Nonempty) (b : B.Nonempty) (d : Disjoint A B) (e : m.rate A=m.rate B) :
    m.rate (A∪B)=m.rate A := by
  have z : m.excess (A∪B) (m.rate A)=0 := by
    rw [Market.excess,Finset.sum_union d]
    change m.excess A (m.rate A) + m.excess B (m.rate A)=0
    rw [m.exSelf a,e,m.exSelf b,add_zero]
  rw [m.exRate (a.mono Finset.subset_union_left)] at z
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (m.massPos (a.mono Finset.subset_union_left)).ne')
end Pick
