import Chan.Proofs.CutChainBasics
import Chan.Proofs.HistoryBasics
import Chan.Proofs.SymmetryBasics
open Chan.Defs.Alt Chan.Proofs.CutChainBasics
namespace Verify2600
def row : CutChain 1 := ⟨[0,1], by decide, by decide, by decide⟩
def tower : NestedCuts 1 := ⟨[row], by decide⟩
local instance {n} (c : NestedCuts n) : Decidable (ThreeFold c) := by unfold ThreeFold; infer_instance
example : ThreeFold tower ∧ blocksOf row ≠ [] ∧
    ¬ ((blocksOf row).length ≤ 1 / 3^(0+1)) ∧ ¬ (3^(0+1) ≤ 1) := by decide
def lower : CutChain 3 := ⟨[0,1,2,3], by decide, by decide, by decide⟩
def upper : CutChain 3 := ⟨[0,3], by decide, by decide, by decide⟩
def pair : NestedCuts 3 := ⟨[lower,upper], by decide⟩
example : ThreeFold pair ∧ (blocksOf lower).length = 3 ∧ (blocksOf upper).length = 1 := by decide
open Chan.Defs.Path Chan.Proofs.HistoryBasics
example (h t : History Unit) (keys : List Nat) (hn : keys.Nodup) :
    (RevisionCount.measure h t keys hn id
      (fun x k => if k < x.length then some x.length else none)).rewritten ≤ keys.length :=
  revision_rewritten_le h t keys hn id _
example : (if (1:Nat) < [()].length then some [()].length else none) = none := by decide
open Chan.Defs.Order Chan.Proofs.SymmetryBasics
def one : Bar (Fin 1) := ⟨0,0,by decide⟩
example : (∀ xs ys : List (Bar (Fin 1)), xs.length = 0 → SameOrderType xs ys →
    (xs.length = 0 ↔ True)) ∧ SameOrderType [one] [one] ∧ ¬ ([one].length = 0 ↔ True) := by
  exact ⟨fun _ _ h _ => ⟨fun _ => trivial, fun _ => h⟩, sameOrderType_refl _, by decide⟩
end Verify2600

