import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.RealEndpoints


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- Chan.Proofs.RealEndpoints.coarsen_first_endpoints，删除绑定 6 的必要性见证。 -/
theorem dropWitness :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg3 : Nat := 0
  let smArg4 : Nat := 0
  let smArg5 := smZ.toAltSeq.items[0]'(by decide)
  ¬ (Chan.Defs.Level.BlockRule.coarsen smZ.toAltSeq.items smArg3 smArg4
    Chan.Defs.Level.CoarseDirPolicy.firstSegment =
  Option.some smArg5) ∧ ¬ (∃ (hi : smArg3 < smZ.toAltSeq.items.length) (hj1 : smArg4 - 1 < smZ.toAltSeq.items.length),
  smArg3 < smArg4 ∧
    smArg4 ≤ smZ.toAltSeq.items.length ∧
      smArg5.entry = smZ.toAltSeq.items[smArg3].entry ∧
        smArg5.exit = smZ.toAltSeq.items[smArg4 - 1].exit ∧
          smArg5.dir = Chan.Defs.Level.CoarseDirPolicy.firstSegment.dirOf smZ.toAltSeq.items[smArg3]) := by decide +kernel
