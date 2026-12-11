import Fork
set_option linter.unusedSectionVars false
namespace Pick
open Regroup
variable {I K : Type} [DecidableEq I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
abbrev Fill (I : Type) [DecidableEq I] := ∀ C : Finset I, C.Nonempty → Regroup.Tree C
variable (m : Market I K)
-- At most two prescribed partitions; arbitrary legal subtrees can fill the free slots.
def plant {S A B : Finset I} (ok : packet m S A B) (fill : Fill I) : Regroup.Tree S :=
  let a := ok.1; let b := ok.2.1; let d := ok.2.2.2.2.1
  let sub := Finset.union_subset ok.2.2.1 ok.2.2.2.1
  let inner := fork a b d rfl (fill A a) (fill B b)
  if eq : A∪B=S then eq ▸ inner else
    let rest := Finset.sdiff_nonempty.mpr ((Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩).not_ge)
    fork (a.mono Finset.subset_union_left) rest Finset.disjoint_sdiff (Finset.union_sdiff_of_subset sub)
      inner (fill _ rest)

theorem deadPlant {S A B : Finset I} (ok : packet m S A B) (fill : Fill I) :
    ¬live m .strict (plant m ok fill) := by
  obtain ⟨a,b,sa,sb,d,e,r⟩ := ok
  have sub := Finset.union_subset sa sb
  have pr := merged m a b d e
  have inside : ¬ live m .strict (fork a b d rfl (fill A a) (fill B b)) := by
    rw [liveFork]; change ¬((m.rate (A∪B)<m.rate A ∧ _) ∨ (m.rate (A∪B)<m.rate B ∧ _))
    simp [pr,e]
  unfold plant
  split
  · rename_i eq; subst S; exact inside
  · rename_i ne
    have rc := (m.edges .weak (a.mono Finset.subset_union_left) (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)).mp (pr ▸ r)
    rw [liveFork]; rintro (⟨_,bad⟩|⟨bad,_⟩)
    · exact inside bad
    · exact (not_lt_of_ge rc) bad

theorem binPlant {S A B : Finset I} (ok : packet m S A B) (fill : Fill I)
    (bf : ∀ C h, binary (fill C h)) : binary (plant m ok fill) := by
  unfold plant; split
  · rename_i eq; subst S; apply binaryFork <;> apply bf
  · apply binaryFork
    · apply binaryFork <;> apply bf
    · apply bf

theorem badIff (S : Finset I) : (∃ t : Regroup.Tree S, ¬live m .strict t) ↔ obstruction m S := by
  refine ⟨fun ⟨t,d⟩ => necessity m t d,?_⟩
  rintro ⟨A,B,o⟩; exact ⟨plant m o (fun _ h => Regroup.Tree.flat h),deadPlant m o _⟩
theorem uniformIff (S : Finset I) : (∀ t : Regroup.Tree S, live m .strict t) ↔ ¬obstruction m S := by
  classical
  rw [←badIff,not_exists]; simp only [not_not]
theorem badBinaryIff (S : Finset I) :
    (∃ t : Regroup.Tree S, binary t ∧ ¬live m .strict t) ↔ obstruction m S := by
  refine ⟨fun ⟨t,_,d⟩ => necessity m t d,?_⟩
  rintro ⟨A,B,o⟩
  let f : Fill I := fun _ h => (binaryFill h).choose
  exact ⟨plant m o f,binPlant m o f (fun _ h => (binaryFill h).choose_spec),deadPlant m o f⟩
end Pick
