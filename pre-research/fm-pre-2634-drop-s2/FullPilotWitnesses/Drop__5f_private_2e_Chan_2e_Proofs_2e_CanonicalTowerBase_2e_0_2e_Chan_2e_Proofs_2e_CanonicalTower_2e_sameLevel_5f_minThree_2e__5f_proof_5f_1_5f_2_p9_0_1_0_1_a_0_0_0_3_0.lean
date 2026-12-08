import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.CanonicalTowerBase


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- _private.Chan.Proofs.CanonicalTowerBase.0.Chan.Proofs.CanonicalTower.sameLevel_minThree._proof_1_2，删除绑定 9 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1, 0, 1]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg0 : Nat := 0
  let smArg3 : Nat := 0
  let smArg5 : Nat := 0
  let smArg6 : Nat := 3
  let smArg7 : Nat := 0
  (((smArg3 = smArg0 ∧ smArg6 = smArg5 + 3) ∧
    (Chan.Defs.Center.window? smZ.toAltSeq.items smArg5 smArg6).isSome = Bool.true) ∧
  0 = smArg7) ∧ ¬ (¬smArg5 + 3 ≤ smArg6) ∧ ¬ (False) := by decide +kernel
