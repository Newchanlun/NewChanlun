import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.CleanSplitLaws


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- _private.Chan.Proofs.CleanSplitLaws.0.Chan.Proofs.CleanSplit.window9_none_of_earlyTimingPullback._proof_1_5，删除绑定 9 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1, 0, 1, 0]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg3 : Nat := 0
  let smArg4 : Nat := 4
  let smArg5 : Nat := 0
  let smArg6 := (Chan.Defs.Center.window? smZ.toAltSeq.items 0 3).get (by decide)
  (smArg6.stop < (List.take smArg4 smZ.toAltSeq.items).length) ∧ ((List.take smArg4 smZ.toAltSeq.items).length ≤ smZ.toAltSeq.items.length) ∧ ¬ (¬smArg6.stop < smZ.toAltSeq.items.length) ∧ ¬ (False) := by decide +kernel
