module

import all Chan.Proofs.PenStateMachine
import all Chan.Proofs.PenInvariantsDual
import all Chan.Proofs.PenInvariantsUniqueness
import Chan.Proofs.OrderIntervals
import Chan.Proofs.SymmetryBasics
import Chan.Proofs.PenBridge

#check Chan.Proofs.PenStateMachine.normalized_free
#check Chan.Proofs.PenStateMachine.normalized_provenance
#check Chan.Proofs.PenStateMachine.normTurn
#check Chan.Proofs.PenStateMachine.normFreeOfAlign
#check Chan.Proofs.PenStateMachine.normPersist
#check Chan.Proofs.PenStateMachine.tail_locality_normalized
#check Chan.Proofs.PenInvariantsDual.klineNormalize_dual
#check Chan.Proofs.PenInvariantsDual.isInclusionFree_dualMergedBar_iff
#check Chan.Proofs.PenInvariantsDual.hasInclusion_dualBar_iff
#check Chan.Proofs.PenInvariantsDual.mergePair_dual
#check Chan.Proofs.PenInvariantsDual.klineNormalize_loop_dual
#check Chan.Proofs.PenBridge.parsePens_klineNormalize_isChain_links
#check Chan.Proofs.PenInvariantsUniqueness.strictUp_or_strictDown_of_not_hasInclusion
#check Chan.Proofs.OrderIntervals.contains_or_strict
#check Chan.Proofs.OrderIntervals.strictUp_not_contains
#check Chan.Proofs.SymmetryBasics.mapBarEmb_contains
