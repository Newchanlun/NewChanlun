import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.AltBasics


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- Chan.Proofs.AltBasics.zigzag_adjacent_overlaps，删除绑定 6 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [1, 0, 3, 2]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg3 : Nat := 1
  let smArg4 := smZ.toAltSeq.items[0]'(by decide)
  let smArg5 := smZ.toAltSeq.items[2]'(by decide)
  ¬ ((↑smZ : Chan.Defs.Alt.AltSeq ℕ).items[smArg3]? = Option.some smArg4) ∧ ((↑smZ : Chan.Defs.Alt.AltSeq ℕ).items[smArg3 + 1]? = Option.some smArg5) ∧ ¬ (Chan.Defs.Order.overlaps smArg4.range smArg5.range) := by decide +kernel
