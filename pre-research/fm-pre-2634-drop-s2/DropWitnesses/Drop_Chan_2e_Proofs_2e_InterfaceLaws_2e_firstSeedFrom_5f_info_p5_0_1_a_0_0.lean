import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.InterfaceLaws


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- Chan.Proofs.InterfaceLaws.firstSeedFrom_info，删除绑定 5 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg3 : Nat := 0
  let smArg4 : Nat := 0
  ¬ (Chan.Defs.Level.firstSeedFrom smZ.toAltSeq.items smArg3 = Option.some smArg4) ∧ ¬ (smArg3 ≤ smArg4 ∧
  (Chan.Defs.Center.window? smZ.toAltSeq.items smArg4 (smArg4 + 3)).isSome = Bool.true ∧
    ∀ (m : ℕ),
      smArg3 ≤ m →
        m < smArg4 → (Chan.Defs.Center.window? smZ.toAltSeq.items m (m + 3)).isSome = Bool.false) := by decide +kernel
