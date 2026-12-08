import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.CanonicalTowerBase


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- Chan.Proofs.CanonicalTower.win_fields，删除绑定 6 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1, 0, 1]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg3 : Nat := 0
  let smArg4 : Nat := 0
  let smArg5 := (Chan.Defs.Center.window? smZ.toAltSeq.items 0 3).get (by decide)
  ¬ (Chan.Defs.Center.window? smZ.toAltSeq.items smArg3 smArg4 = Option.some smArg5) ∧ ¬ (smZ.toAltSeq.items.extract smArg3 smArg4 = smArg5.cover ∧
  smArg3 + 3 ≤ smArg4 ∧ smArg4 ≤ smZ.toAltSeq.items.length) := by decide +kernel
