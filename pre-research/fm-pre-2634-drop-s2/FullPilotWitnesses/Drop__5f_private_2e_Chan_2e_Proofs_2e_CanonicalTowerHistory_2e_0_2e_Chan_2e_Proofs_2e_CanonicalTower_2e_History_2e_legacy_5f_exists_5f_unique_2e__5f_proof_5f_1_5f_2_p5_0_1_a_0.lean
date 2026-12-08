import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.CanonicalTowerHistory


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- _private.Chan.Proofs.CanonicalTowerHistory.0.Chan.Proofs.CanonicalTower.History.legacy_exists_unique._proof_1_2，删除绑定 5 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg3 : Nat := 0
  (smArg3 < smZ.toAltSeq.items.length + 1) ∧ ¬ (¬smArg3 ≤ smZ.toAltSeq.items.length) ∧ ¬ (False) := by decide +kernel
