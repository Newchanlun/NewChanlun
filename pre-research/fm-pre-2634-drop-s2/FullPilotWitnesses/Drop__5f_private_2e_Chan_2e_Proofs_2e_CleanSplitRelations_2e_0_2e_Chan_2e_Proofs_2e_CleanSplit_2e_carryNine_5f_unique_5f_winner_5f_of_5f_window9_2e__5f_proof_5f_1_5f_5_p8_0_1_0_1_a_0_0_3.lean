import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.CleanSplitRelations


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- _private.Chan.Proofs.CleanSplitRelations.0.Chan.Proofs.CleanSplit.carryNine_unique_winner_of_window9._proof_1_5，删除绑定 8 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1, 0, 1]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg3 : Nat := 0
  let smArg4 : Nat := 0
  let smArg5 : Nat := 3
  (smArg5 ≤ smZ.toAltSeq.items.length ∧ smArg4 + 3 ≤ smArg5) ∧ (¬smArg4 + 9 ≤ smArg5) ∧ ¬ (¬smArg5 < smArg4 + 9) ∧ ¬ (False) := by decide +kernel
