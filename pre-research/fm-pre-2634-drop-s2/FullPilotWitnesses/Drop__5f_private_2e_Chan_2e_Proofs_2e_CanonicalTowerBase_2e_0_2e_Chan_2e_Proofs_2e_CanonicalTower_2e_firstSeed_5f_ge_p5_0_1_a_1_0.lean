import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.CanonicalTowerBase


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- _private.Chan.Proofs.CanonicalTowerBase.0.Chan.Proofs.CanonicalTower.firstSeed_ge，删除绑定 5 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg3 : Nat := 1
  let smArg4 : Nat := 0
  ¬ (Chan.Defs.Level.firstSeedFrom smZ.toAltSeq.items smArg3 = Option.some smArg4) ∧ ¬ (smArg3 ≤ smArg4) := by decide +kernel
