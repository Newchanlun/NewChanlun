import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.CanonicalTowerBase


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- _private.Chan.Proofs.CanonicalTowerBase.0.Chan.Proofs.CanonicalTower.sameLevel_zero_minThree._proof_1_2，删除绑定 8 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1, 0, 1]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg2 : Nat := 0
  let smArg4 : Nat := 0
  let smArg5 : Nat := 3
  let smArg6 : Nat := 0
  (((smArg2 = 0 ∧ smArg5 = smArg4 + 3) ∧
    (Chan.Defs.Center.window? smZ.toAltSeq.items smArg4 smArg5).isSome = Bool.true) ∧
  0 = smArg6) ∧ ¬ (¬smArg4 + 3 ≤ smArg5) ∧ ¬ (False) := by decide +kernel
