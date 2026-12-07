import ChanTest.PenTransitionCounterexamples
import ChanTest.RhythmWitnesses
import Chan.Proofs.RhythmBlindDraft
import Chan.Proofs.RhythmBasics
open Chan.Defs Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Signal
open ChanTest.PenTransitionCounterexamples
example : mkBars false [(1,0)] = klineNormalize ⟨.up⟩ ([⟨1,1,by decide⟩] : List (Chan.Defs.Order.Bar Nat)) := by decide
open ChanTest.RhythmWitnesses
set_option maxRecDepth 16384
example : rhythmAt? buyDone j 14 = some .middle ∧ rhythmAt? buyDone j 15 = none := by decide +kernel
example : constructionOutcome? buyDone j .up 7 = none ∧ constructionOutcome? buyDone j .up 8 = some .forming := by decide +kernel
example : (Chan.Proofs.RhythmBlindDraft.Decomposition.inducedCenter? buyDone).isSome ∧ buyDone.recent 8 11 = none := by decide +kernel
#check Chan.Proofs.RhythmBlindDraft.inducedThird
#check Chan.Proofs.RhythmBlindDraft.outcomeEq
#check Chan.Proofs.RhythmBlindDraft.insideEq
#check Chan.Proofs.RhythmBlindDraft.rhythmEq

