import ChanTest.Fm2555BridgeFramesWitnesses
open ChanTest.Fm2555BridgeFramesWitnesses.P33
private def lastCenter := dec_t.ledger.centers.getLast (by decide)
example : judge dec_t lastCenter 3 8 = true ∧
    judge dec_t lastCenter 4 8 = true ∧
    judge dec_t lastCenter 3 dec_t.steps.length = false := by decide +kernel
