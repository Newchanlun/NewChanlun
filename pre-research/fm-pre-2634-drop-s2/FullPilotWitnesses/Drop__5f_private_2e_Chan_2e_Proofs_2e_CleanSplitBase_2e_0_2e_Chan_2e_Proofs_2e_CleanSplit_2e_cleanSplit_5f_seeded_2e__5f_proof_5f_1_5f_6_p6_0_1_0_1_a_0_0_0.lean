import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.CleanSplitBase


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- _private.Chan.Proofs.CleanSplitBase.0.Chan.Proofs.CleanSplit.cleanSplit_seeded._proof_1_6，删除绑定 6 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1, 0, 1]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg3 : Nat := 0
  let smArg4 : Nat := 0
  let smArg5 : Nat := 0
  ¬ (¬smArg4 < smArg5 + 3) ∧ (smArg3 ≤ smArg5 ∧
  (Chan.Defs.Center.window? smZ.toAltSeq.items smArg5 (smArg5 + 3)).isSome = Bool.true ∧
    ∀ (m : ℕ),
      smArg3 ≤ m →
        m < smArg5 → (Chan.Defs.Center.window? smZ.toAltSeq.items m (m + 3)).isSome = Bool.false) ∧ (¬smArg5 - smArg3 < smArg4 - smArg3 - 2) ∧ ¬ (False) := by decide +kernel
