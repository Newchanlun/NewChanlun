import Fork
set_option linter.unusedSectionVars false
namespace Pick
open Regroup
variable {I K : Type} [DecidableEq I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (m : Market I K)
theorem equalRest {S A : Finset I} (a : A.Nonempty) (sub : A⊂S) (eq : m.rate A=m.rate S) :
    m.rate (S \ A)=m.rate S := by
  have d : (S \ A).Nonempty := Finset.sdiff_nonempty.mpr sub.not_ge
  have z := m.exSplit sub.le (m.rate S)
  rw [m.exSelf (a.mono sub.le),←eq,m.exSelf a,add_zero,m.exRate d] at z
  exact (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (m.massPos d).ne')).trans eq

theorem oneRoot {S A : Finset I} (a : A.Nonempty) (sub : A⊂S) (eq : m.rate A=m.rate S)
    (ta : Regroup.Tree A) (tb : Regroup.Tree (S \ A)) :
    ¬live m .strict (fork a (Finset.sdiff_nonempty.mpr sub.not_ge) Finset.disjoint_sdiff
      (Finset.union_sdiff_of_subset sub.le) ta tb) := by
  rw [liveFork]; change ¬((m.rate S<m.rate A ∧ _) ∨ (m.rate S<m.rate (S \ A) ∧ _))
  simp [eq,equalRest m a sub eq]
end Pick
