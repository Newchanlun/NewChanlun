import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.SameLevelSearchLead


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- Chan.Proofs.SameLevelSearchLead.sameLevelTailAux._proof_2，删除绑定 4 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg3 : Nat := 1
  ¬ ((Chan.Defs.Center.window? smZ.toAltSeq.items smArg3 (smArg3 + 3)).isSome = Bool.true) ∧ ¬ (smZ.toAltSeq.items.length - (smArg3 + 3) < smZ.toAltSeq.items.length - smArg3) := by decide +kernel
