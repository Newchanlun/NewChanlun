import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.CleanSplitRelations


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- Chan.Proofs.CleanSplit.earlyTimingPullback_false_of_window9，删除绑定 5 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 3, 2, 3, 0, 1, 0, 1]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg3 : Nat := 0
  let smArg4 : Nat := 7
  ¬ ((Chan.Defs.Center.window? smZ.toAltSeq.items smArg3 (smArg3 + 9)).isSome = Bool.true) ∧ (smArg4 < smArg3 + 9) ∧ ¬ (Chan.Defs.Level.earlyTimingPullback smZ.toAltSeq.items smArg3 smArg4 = Bool.false) := by decide +kernel
