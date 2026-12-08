import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.CanonicalTowerBase


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- Chan.Proofs.CanonicalTower.before_longer，删除绑定 11 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1, 0, 3, 2]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg3 : Nat := 0
  let smArg4 : Nat := 3
  let smArg5 : Nat := 3
  let smArg6 := (Chan.Defs.Center.window? smZ.toAltSeq.items 0 3).get (by decide)
  let smArg7 := (Chan.Defs.Center.window? smZ.toAltSeq.items 0 3).get (by decide)
  let smArg8 := smZ.toAltSeq.items[3]'(by decide)
  (Chan.Defs.Center.window? smZ.toAltSeq.items smArg3 smArg4 = Option.some smArg6) ∧ (Chan.Defs.Center.window? smZ.toAltSeq.items smArg3 smArg5 = Option.some smArg7) ∧ ¬ (smArg4 < smArg5) ∧ (smZ.toAltSeq.items[smArg4]? = Option.some smArg8) ∧ ¬ (smArg6.extendsWith smArg8) := by decide +kernel
