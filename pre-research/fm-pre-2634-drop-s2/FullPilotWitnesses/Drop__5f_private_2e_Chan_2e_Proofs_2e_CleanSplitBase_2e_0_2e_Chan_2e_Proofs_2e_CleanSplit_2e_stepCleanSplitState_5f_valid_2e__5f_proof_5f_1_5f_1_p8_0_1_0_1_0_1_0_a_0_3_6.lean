import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.CleanSplitBase


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- _private.Chan.Proofs.CleanSplitBase.0.Chan.Proofs.CleanSplit.stepCleanSplitState_valid._proof_1_1，删除绑定 8 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1, 0, 1, 0, 1, 0]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg3 : Nat := 0
  let smArg4 : Nat := 3
  let smArg5 : Nat := 6
  (smArg5 = smArg3 + 6) ∧ (smArg4 = smArg3 + 3) ∧ ¬ (¬smArg5 = smArg4 + 3) ∧ ¬ (False) := by decide +kernel
