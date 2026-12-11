import Criterion
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
set_option linter.unusedSectionVars false
namespace Regroup.Cases
open Regroup.Tree
def all3 : Finset (Fin 3) := Finset.univ
def table (v : Fin 3 → ℚ) (hv : ∀ i, 0<v i) : Market (Fin 3) ℚ :=
  ⟨fun _ => 1, fun _ => 1, v,fun _ => by decide,fun _ => by decide,hv⟩
def mixed := table ![6,5,1] (by intro i; fin_cases i <;> decide +kernel)
def strong := table ![6,3,3] (by intro i; fin_cases i <;> decide +kernel)
def tied := table ![5,3,1] (by intro i; fin_cases i <;> decide +kernel)
def k0 : Fin 3 := 0
def k1 : Fin 3 := 1
theorem mixedRates : mixed.rate all3=4 ∧ mixed.gross k0=6 ∧ mixed.gross k1=5 ∧
    mixed.rate (all3.erase k1)=7/2 := by decide +kernel
theorem strongRates : strong.rate all3=4 ∧ strong.gross k0=6 := by decide +kernel
theorem competing :
    path mixed .strict (star (S:=all3) (by decide +kernel)) k0 ∧
    ¬path mixed .weak (peelTree (S:=all3) (i:=k0) (j:=k1) (by decide) (by decide) (by decide)) k0 := by
  refine ⟨(starRoute _ _ (Finset.mem_univ k0)).mpr ?_,counterTree mixed .weak _ _ _ ?_⟩
  · unfold edge; rw [mixed.leaf]; exact (by decide +kernel : mixed.rate all3<mixed.gross k0)
  · exact (by decide +kernel : ¬mixed.gross k1 ≤ mixed.rate all3)
theorem universallyStrong (t : Tree all3) : path strong .strict t k0 := by
  apply robustOf strong .strict t (Finset.mem_univ k0)
  intro j _ ne; fin_cases j <;> first | exact (ne rfl).elim | (unfold cmp; decide +kernel)
theorem weakButNotStrict :
    (∀ t : Tree all3, path tied .weak t k0) ∧
    ¬path tied .strict (peelTree (S:=all3) (i:=k0) (j:=k1) (by decide) (by decide) (by decide)) k0 := by
  refine ⟨fun t => robustOf tied .weak t (Finset.mem_univ k0) ?_,counterTree tied .strict _ _ _ ?_⟩
  · intro j _ ne; fin_cases j <;> first | exact (ne rfl).elim | (unfold cmp; decide +kernel)
  · exact (by decide +kernel : ¬tied.gross k1 < tied.rate all3)
theorem one (t : Tree ({k1} : Finset (Fin 3))) : path tied .strict t k1 :=
  singleRoute _ _ rfl

-- Same four gross returns, same nominal holdings, same root prices (7,21),
-- but different starting masses. A fixed intermediate group needs those masses.
def g4 : Fin 4 → ℚ := ![5,1,4,2]
def prices (p : Fin 4 → ℚ) (h : ∀i,0<p i) : Market (Fin 4) ℚ :=
  ⟨fun _ => 1,p,fun i => p i*g4 i,fun _ => by decide,h,fun i => mul_pos (h i)
    (by fin_cases i <;> decide +kernel)⟩
def u := prices ![2,1,1,3] (by intro i; fin_cases i <;> decide +kernel)
def v := prices ![1,2,3,1] (by intro i; fin_cases i <;> decide +kernel)
def all4 : Finset (Fin 4) := Finset.univ
def ab : Finset (Fin 4) := {0,1}
theorem fixedContrast : (∀ i, u.gross i = v.gross i) ∧ u.mass all4=7 ∧ v.mass all4=7 ∧
    u.value all4=21 ∧ v.value all4=21 ∧ u.rate all4=3 ∧ v.rate all4=3 ∧
    u.rate ab=11/3 ∧ v.rate ab=7/3 ∧ u.gross 0=5 ∧ v.gross 0=5 := by decide +kernel
end Regroup.Cases
