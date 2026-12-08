import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.CanonicalTowerBase


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- _private.Chan.Proofs.CanonicalTowerBase.0.Chan.Proofs.CanonicalTower.coarsen_exists._proof_1_1，删除绑定 5 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg3 : Nat := 0
  let smArg4 : Nat := 0
  ¬ (smArg3 < smArg4) ∧ (smArg4 ≤ smZ.toAltSeq.items.length) ∧ (smArg4 - smArg3 = 0 ∨ smZ.toAltSeq.items.length - smArg3 = 0) ∧ ¬ (False) := by decide +kernel
