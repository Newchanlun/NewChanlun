import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.InterfaceLaws


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- Chan.Proofs.InterfaceLaws.departureIndex?_down_at_stop，删除绑定 5 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1, 0, 1]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg2 := (Chan.Defs.Center.window? smZ.toAltSeq.items 0 3).get (by decide)
  let smArg4 : Nat := 0
  ¬ (smArg2.departureIndex? Chan.Defs.Alt.Dir.down smZ.toAltSeq.items = Option.some smArg4) ∧ ¬ (∃ s, smZ.toAltSeq.items[smArg2.stop]? = Option.some s ∧ s.range.hi < smArg2.core.lo) := by decide +kernel
