import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- _private.Chan.Proofs.CanonicalTowerExistence.0.Chan.Proofs.CanonicalTower.carry_det_param._proof_1_5，删除绑定 7 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg3 : Nat := 0
  let smArg4 : Nat := 0
  let smArg5 : Nat := 0
  let smArg6 : Nat := 0
  ¬ ((smArg6, 2).2 ≤ 1) ∧ ¬ (False) := by decide +kernel
