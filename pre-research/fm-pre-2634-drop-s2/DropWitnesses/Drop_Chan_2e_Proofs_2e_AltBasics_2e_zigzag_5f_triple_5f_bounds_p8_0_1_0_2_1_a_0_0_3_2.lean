import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.AltBasics


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- Chan.Proofs.AltBasics.zigzag_triple_bounds，删除绑定 8 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1, 0, 2, 1]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg3 : Nat := 0
  let smArg4 := smZ.toAltSeq.items[0]'(by decide)
  let smArg5 := smZ.toAltSeq.items[3]'(by decide)
  let smArg6 := smZ.toAltSeq.items[2]'(by decide)
  ((↑smZ : Chan.Defs.Alt.AltSeq ℕ).items[smArg3]? = Option.some smArg4) ∧ ¬ ((↑smZ : Chan.Defs.Alt.AltSeq ℕ).items[smArg3 + 1]? = Option.some smArg5) ∧ ((↑smZ : Chan.Defs.Alt.AltSeq ℕ).items[smArg3 + 2]? = Option.some smArg6) ∧ ¬ (Max.max (Max.max smArg4.range.lo smArg5.range.lo) smArg6.range.lo =
    Max.max smArg4.range.lo smArg6.range.lo ∧
  Min.min (Min.min smArg4.range.hi smArg5.range.hi) smArg6.range.hi =
    Min.min smArg4.range.hi smArg6.range.hi) := by decide +kernel
