import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.AltBasics


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- _private.Chan.Proofs.AltBasics.0.Chan.Proofs.AltBasics.zigzag_adjacent_eq._proof_1_1，删除绑定 5 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1, 0]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg3 : Nat := 0
  (smArg3 + 1 < (↑smZ : Chan.Defs.Alt.AltSeq ℕ).items.length) ∧ ¬ (¬smArg3 < (↑smZ : Chan.Defs.Alt.AltSeq ℕ).items.length - 1) ∧ ¬ (False) := by decide +kernel
