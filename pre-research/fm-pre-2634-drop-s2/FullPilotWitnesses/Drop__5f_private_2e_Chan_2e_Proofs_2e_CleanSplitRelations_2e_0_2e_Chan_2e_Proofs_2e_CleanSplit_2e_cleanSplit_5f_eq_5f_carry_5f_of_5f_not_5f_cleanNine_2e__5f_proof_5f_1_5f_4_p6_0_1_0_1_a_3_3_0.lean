import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.CleanSplitRelations


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- _private.Chan.Proofs.CleanSplitRelations.0.Chan.Proofs.CleanSplit.cleanSplit_eq_carry_of_not_cleanNine._proof_1_4，删除绑定 6 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1, 0, 1]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg3 : Nat := 3
  let smArg4 : Nat := 3
  let smArg5 : Nat := 0
  ¬ (smArg3 ≤ smArg5) ∧ (¬smArg4 < smArg5 + 3) ∧ (smArg4 ≤ smArg3) ∧ ¬ (False) := by decide +kernel
