import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.CleanSplitBase


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- Chan.Proofs.CleanSplit.cleanNineAt_imp_seeds，删除绑定 4 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg3 : Nat := 0
  ¬ (Chan.Defs.Level.cleanNineAt smZ.toAltSeq.items smArg3 = Bool.true) ∧ ¬ (Chan.Defs.Center.CanSeedCenter smZ.toAltSeq.items smArg3 = Bool.true ∧
  Chan.Defs.Center.CanSeedCenter smZ.toAltSeq.items (smArg3 + 3) = Bool.true ∧
    Chan.Defs.Center.CanSeedCenter smZ.toAltSeq.items (smArg3 + 6) = Bool.true) := by decide +kernel
