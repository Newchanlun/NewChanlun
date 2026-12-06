import Mathlib.Tactic.IntervalCases
import Dual2493.PartB3ShapeAndNucleation
import Chan.Audit.Separation.CenterChoice
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Dual2493.PartB3B4
namespace AuditParity
def xs : List (Seg Nat) := [⟨.down,⟨0,1,by decide⟩,⟨0,1,by decide⟩,1,0,by decide,by decide,by decide⟩,
⟨.up,⟨0,1,by decide⟩,⟨1,2,by decide⟩,0,1,by decide,by decide,by decide⟩,
⟨.down,⟨1,1,by decide⟩,⟨2,3,by decide⟩,1,1,by decide,by decide,by decide⟩,
⟨.up,⟨1,2,by decide⟩,⟨3,4,by decide⟩,1,2,by decide,by decide,by decide⟩,
⟨.down,⟨2,2,by decide⟩,⟨4,5,by decide⟩,2,2,by decide,by decide,by decide⟩,
⟨.up,⟨2,3,by decide⟩,⟨5,6,by decide⟩,2,3,by decide,by decide,by decide⟩,
⟨.down,⟨2,3,by decide⟩,⟨6,7,by decide⟩,3,2,by decide,by decide,by decide⟩]
def cut : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 5
  | 4 => 6
  | _ => 7
def top : Fin 5 → Seg Nat
  | 0 => ⟨.down,⟨0,1,by decide⟩,⟨0,1,by decide⟩,1,0,by decide,by decide,by decide⟩
  | 1 => ⟨.up,⟨0,1,by decide⟩,⟨1,2,by decide⟩,0,1,by decide,by decide,by decide⟩
  | 2 => ⟨.up,⟨1,2,by decide⟩,⟨2,5,by decide⟩,1,2,by decide,by decide,by decide⟩
  | 3 => ⟨.up,⟨2,3,by decide⟩,⟨5,6,by decide⟩,2,3,by decide,by decide,by decide⟩
  | 4 => ⟨.down,⟨2,3,by decide⟩,⟨6,7,by decide⟩,3,2,by decide,by decide,by decide⟩
def row : CutRowDual xs 5 where
  cut := cut
  anchored := rfl
  strict i hi := by interval_cases i <;> decide
  bounded i hi := by interval_cases i <;> decide
  upper := top
  coarsened := by decide +kernel
def z : Center Nat := (Center.window? row.items 0 3).get (by decide +kernel)
theorem all_premises :
    Alternating xs ∧ Joined xs ∧ OddNonfinalDual row ∧ HullAtEndsDual row := by
  constructor
  · intro n a b ha hb
    have := (List.getElem?_eq_some_iff.mp hb).1
    have hn : n < 6 := by change n+1 < 7 at this; omega
    interval_cases n <;> simp [xs] at ha hb <;> subst_vars <;> decide
  constructor
  · intro n a b ha hb
    have := (List.getElem?_eq_some_iff.mp hb).1
    have hn : n < 6 := by change n+1 < 7 at this; omega
    interval_cases n <;> simp [xs] at ha hb <;> subst_vars <;> decide
  constructor
  · intro i hi
    have hi4 : i < 4 := by omega
    interval_cases i <;> decide
  · unfold HullAtEndsDual; decide +kernel

theorem O5_conclusion_false : ¬ Alternating row.items := by
  intro h
  exact h (n := 1) (a := top 1) (b := top 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem O5B3_conclusion_false :
    Chan.Audit.Separation.CenterChoice.fixedFirstPairThirdControl z .up row.items 3 = false ∧
    z.thirdAt .up row.items 3 = true := by decide +kernel
#print axioms all_premises
#print axioms O5_conclusion_false
#print axioms O5B3_conclusion_false
end AuditParity
