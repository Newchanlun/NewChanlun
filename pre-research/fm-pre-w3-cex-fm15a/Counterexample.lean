import Fm15AStmts
open Chan.Defs.Alt Chan.Proofs.CutChainBasics

private def row : CutChain 1 := ⟨[0, 1], by decide, by decide, by decide⟩
private def t : NestedCuts 1 := ⟨[row], by decide⟩
local instance : Decidable (ThreeFold t) := by unfold ThreeFold; infer_instance

example : ThreeFold t ∧ t.rows[0]? = some row ∧ blocksOf row ≠ [] ∧
    (blocksOf row).length * 3^0 ≤ 1 ∧ 3^0 ≤ 1 ∧
    ¬ (∀ b ∈ blocksOf row, b.1 + 3 ≤ b.2) ∧
    ¬ ((blocksOf row).length ≤ 1 / 3^1) ∧ ¬ (3^1 ≤ 1) := by decide
