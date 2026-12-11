import Stamps
import WholeContract
namespace R2.Whole
def checkPath (E : Nat→Nat→Bool) (n : Nat) : Nat→List Nat→Bool
| i,[]=>i==n
| i,j::ps=>decide (i<j) && E i j && checkPath E n j ps
theorem check_iff (E n i ps) : checkPath E n i ps=true ↔ Route E n i ps := by
  induction ps generalizing i with
  | nil=>simp only [checkPath,beq_iff_eq];constructor
         · rintro rfl;exact .done
         · intro p;cases p;rfl
  | cons j rs ih=>
    simp only [checkPath,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩;exact .step a b c
    · intro p;cases p with | step a b c=>exact ⟨⟨a,b⟩,c⟩
namespace Cases
def leg (x : Nat) := let ms:=marks nine 0 (family x)
    fun i j=>(bookOracle (family x) ms none i j).isSome
theorem four_paths :
    [[3],[1,3],[2,3],[1,2,3]].all (checkPath (leg 16) 3 0)=true := by decide +kernel
theorem no_whole_parent : ¬∃ ps,Legal (family 17) (marks nine 0 (family 17)) none 3 0 ps := by
  rintro ⟨ps,p⟩;exact no_rebooked_path ⟨ps,(equivalence _ _ _ _ _ _).2 p⟩

/-- 只看一跳可达会选错；图层的小型回归，不声称这张任意图来自某条行情。 -/
def misleading (i j : Nat) := decide ((i,j)∈[(0,1),(0,2),(1,3)])
example : misleading 0 2=true ∧ solve misleading 3=some [1,3] := by decide +kernel

theorem old_interior_not_persistent :
  ¬ ((obs (dd.take 11) .any).map Prod.fst).getD [] <+: ((obs dd .any).map Prod.fst).getD [] := by
  have a : obs (dd.take 11) .any=some ([0,11],[2]) := congrArg Observed.refit doubled.1
  have b : obs dd .any=some ([0,21],[2]) := congrArg Observed.refit doubled.2.1
  rw [a,b];decide
#print axioms no_whole_parent
#print axioms four_paths
#print axioms old_interior_not_persistent
end Cases
end R2.Whole
