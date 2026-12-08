import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.AltBasics


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- Chan.Proofs.AltBasics.altSeq_dir_eq_iff_parity，删除绑定 7 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg3 : Nat := 1
  let smArg4 : Nat := 0
  let smArg5 := smZ.toAltSeq.items[0]'(by decide)
  let smArg6 := smZ.toAltSeq.items[0]'(by decide)
  ¬ (smZ.toAltSeq.items[smArg3]? = Option.some smArg5) ∧ (smZ.toAltSeq.items[smArg4]? = Option.some smArg6) ∧ ¬ (smArg5.dir = smArg6.dir ↔ smArg3 % 2 = smArg4 % 2) := by decide +kernel
