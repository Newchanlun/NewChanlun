import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.AltBasics


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- Chan.Proofs.AltBasics.altSeq_adjacent_dir，删除绑定 6 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1, 0]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg3 : Nat := 0
  let smArg4 := smZ.toAltSeq.items[1]'(by decide)
  let smArg5 := smZ.toAltSeq.items[1]'(by decide)
  ¬ (smZ.toAltSeq.items[smArg3]? = Option.some smArg4) ∧ (smZ.toAltSeq.items[smArg3 + 1]? = Option.some smArg5) ∧ ¬ (smArg5.dir = smArg4.dir.flip) := by decide +kernel
