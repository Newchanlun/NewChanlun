import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.DirectionReadersReachability


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- Chan.Proofs.DirectionReadersReachability.searchLead_zigzag_len4_price_eq_close._proof_2，删除绑定 4 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg3 : Nat := 0
  ¬ (smArg3 + 4 ≤ (↑smZ : Chan.Defs.Alt.AltSeq ℕ).items.length) ∧ ¬ (smArg3 + 3 < (↑smZ : Chan.Defs.Alt.AltSeq ℕ).items.length) := by decide +kernel
