import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.AltBasics


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- Chan.Proofs.AltBasics.zigzag_triple_overlaps_iff_down，删除绑定 8 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [2, 3, 0, 1, 0]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg3 : Nat := 1
  let smArg4 := smZ.toAltSeq.items[1]'(by decide)
  let smArg5 := smZ.toAltSeq.items[0]'(by decide)
  let smArg6 := smZ.toAltSeq.items[3]'(by decide)
  ((↑smZ : Chan.Defs.Alt.AltSeq ℕ).items[smArg3]? = Option.some smArg4) ∧ ¬ ((↑smZ : Chan.Defs.Alt.AltSeq ℕ).items[smArg3 + 1]? = Option.some smArg5) ∧ ((↑smZ : Chan.Defs.Alt.AltSeq ℕ).items[smArg3 + 2]? = Option.some smArg6) ∧ (smArg4.dir = Chan.Defs.Alt.Dir.down) ∧ ¬ (Chan.Defs.Order.overlapsList smArg4.range [smArg5.range, smArg6.range] ↔
  smArg6.range.lo ≤ smArg4.range.hi) := by decide +kernel
