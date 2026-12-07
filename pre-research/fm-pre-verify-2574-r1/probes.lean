import ChanTest.Fm2556InternalBranchWitnesses
import Chan.Proofs.DivergenceLimitsNestedRightEnd
open Chan.Defs Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry
open ChanTest.Fm2556InternalBranchWitnesses
open Chan.Proofs.DivergenceLimitsNestedRightEnd
private def closedFrame : DivFrame ruleW 0 P25.hEntryPre :=
  { P25.ePreFrame with opened := none, boundary := by intro j h; cases h }
example : P25.ePrev.stop + 3 = P25.eZ.start ∧
    closedFrame.stage.ledger.centers = [P25.ePrev,P25.eZ] ∧
    (consolWindowPair closedFrame P25.ePrev.stop .up).1 = none := by decide +kernel
example : rightEndCheck .lastAtNow [0] [] = false ∧
    rightEndCheck .allAtNow [0] [] = true ∧
    rightEndCheck .pairwiseAligned [0] [] = true := by decide
