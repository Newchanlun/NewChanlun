import Criterion
set_option linter.unusedSectionVars false
namespace Regroup
open Regroup.Tree
variable {I K : Type} [DecidableEq I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (m : Market I K)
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
end Regroup
