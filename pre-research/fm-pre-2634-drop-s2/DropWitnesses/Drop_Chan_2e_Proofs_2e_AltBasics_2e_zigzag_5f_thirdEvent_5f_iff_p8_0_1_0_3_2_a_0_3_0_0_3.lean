import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.AltBasics


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- Chan.Proofs.AltBasics.zigzag_thirdEvent_iff，删除绑定 8 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1, 0, 3, 2]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg3 := (Chan.Defs.Center.window? smZ.toAltSeq.items 0 3).get (by decide)
  let smArg4 : Nat := 0
  let smArg5 := smZ.toAltSeq.items[0]'(by decide)
  let smArg6 := smZ.toAltSeq.items[3]'(by decide)
  (smZ.toAltSeq.items[smArg4]? = Option.some smArg5) ∧ ¬ (smZ.toAltSeq.items[smArg4 + 1]? = Option.some smArg6) ∧ ¬ ((smArg3.thirdBuyEvent smArg5 smArg6 ↔
    smArg6.dir = Chan.Defs.Alt.Dir.down ∧ smArg3.core.hi < smArg6.zigEnd) ∧
  (smArg3.thirdSellEvent smArg5 smArg6 ↔
    smArg6.dir = Chan.Defs.Alt.Dir.up ∧ smArg6.zigEnd < smArg3.core.lo)) := by decide +kernel
