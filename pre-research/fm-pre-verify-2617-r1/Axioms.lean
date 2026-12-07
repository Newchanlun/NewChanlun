import Lean
import Chan.Proofs.AltBasics
import Chan.Proofs.PenStateMachine
import Chan.Proofs.RhythmBasics
import Chan.Proofs.RhythmBlindDraft
import Chan.Proofs.SmallModelSegs
import ChanTest.PenStateMachineWitnesses
import ChanTest.PenTransitionCounterexamples
import ChanTest.RhythmWitnesses
open Lean Meta Elab Command
#print axioms Chan.Proofs.AltBasics.dir_flip_ne
#print axioms Chan.Proofs.AltBasics.dir_ne_iff_eq_flip
#print axioms Chan.Proofs.AltBasics.span_join_comm
#print axioms Chan.Proofs.AltBasics.span_join_self
#print axioms Chan.Proofs.AltBasics.span_join_covers
#print axioms Chan.Proofs.AltBasics.dualSeg_dualSeg
#print axioms Chan.Proofs.AltBasics.dualSeg_priceDir?
#print axioms Chan.Proofs.AltBasics.seg_mapEmb_priceDir?
#print axioms Chan.Proofs.AltBasics.seg_mapEmb_id
#print axioms Chan.Proofs.AltBasics.seg_mapEmb_comp
#print axioms Chan.Proofs.AltBasics.seg_mapEmb_dualSeg
#print axioms Chan.Proofs.AltBasics.dualSeg_zigStart
#print axioms Chan.Proofs.AltBasics.dualSeg_zigEnd
#print axioms Chan.Proofs.AltBasics.seg_mapEmb_zigStart
#print axioms Chan.Proofs.AltBasics.seg_mapEmb_zigEnd
#print axioms Chan.Proofs.AltBasics.altSeq_ext
#print axioms Chan.Proofs.AltBasics.dualAltSeq_length
#print axioms Chan.Proofs.AltBasics.altSeq_mapEmb_length
#print axioms Chan.Proofs.AltBasics.dualAltSeq_dualAltSeq
#print axioms Chan.Proofs.AltBasics.altSeq_mapEmb_dualAltSeq
#print axioms Chan.Proofs.AltBasics.altSeq_adjacent_dir
#print axioms Chan.Proofs.AltBasics.altSeq_dir_eq_iff_parity
#print axioms Chan.Proofs.AltBasics.withSource_dir
#print axioms Chan.Proofs.AltBasics.withSource_range
#print axioms Chan.Proofs.AltBasics.withSource_priceDir?
#print axioms Chan.Proofs.AltBasics.withSource_zig
#print axioms Chan.Proofs.AltBasics.withSource_alternating
#print axioms Chan.Proofs.AltBasics.withSource_joined
#print axioms Chan.Proofs.AltBasics.zigStart_mem_range
#print axioms Chan.Proofs.AltBasics.zigEnd_mem_range
#print axioms Chan.Proofs.AltBasics.zigzag_adjacent_overlaps
#print axioms Chan.Proofs.AltBasics.zigzag_triple_bounds
#print axioms Chan.Proofs.AltBasics.zigzag_triple_overlaps_iff
#print axioms Chan.Proofs.AltBasics.zigzag_triple_overlaps_iff_up
#print axioms Chan.Proofs.AltBasics.zigzag_triple_overlaps_iff_down
#print axioms Chan.Proofs.AltBasics.nonzigzag_endpoint_criterion_fails
#print axioms Chan.Proofs.AltBasics.zigzag_canSeed_iff
#print axioms Chan.Proofs.AltBasics.zigzag_thirdEvent_iff
#print axioms Chan.Proofs.AltBasics.reindex_source_chronology_and_shape
#print axioms Chan.Proofs.PenStateMachine.code_injective
#print axioms Chan.Proofs.PenStateMachine.code_mem
#print axioms Chan.Proofs.PenStateMachine.code_surjective_on
#print axioms Chan.Proofs.PenStateMachine.state_cases
#print axioms Chan.Proofs.PenStateMachine.state_reachable
#print axioms Chan.Proofs.PenStateMachine.state_persists
#print axioms Chan.Proofs.PenStateMachine.transition_allowed091
#print axioms Chan.Proofs.PenStateMachine.transition_from_up_extending
#print axioms Chan.Proofs.PenStateMachine.transition_from_down_extending
#print axioms Chan.Proofs.PenStateMachine.transition_realized
#print axioms Chan.Proofs.PenStateMachine.transition_from_up_forming_normalized
#print axioms Chan.Proofs.PenStateMachine.transition_from_down_forming_normalized
#print axioms Chan.Proofs.PenStateMachine.transition_from_up_extending_not_down_forming_normalized
#print axioms Chan.Proofs.PenStateMachine.transition_from_down_extending_not_up_forming_normalized
#print axioms Chan.Proofs.RhythmBasics.constructionOutcome?_eq_none_iff
#print axioms Chan.Proofs.RhythmBasics.constructionOutcome?_origin
#print axioms Chan.Proofs.RhythmBasics.constructionOutcome?_settled
#print axioms Chan.Proofs.RhythmBasics.inConstruction_iff
#print axioms Chan.Proofs.RhythmBasics.inConstruction_of_le
#print axioms Chan.Proofs.RhythmBasics.completed_imp_third
#print axioms Chan.Proofs.RhythmBasics.failed_imp_third
#print axioms Chan.Proofs.RhythmBasics.constructionOutcome?_sides_exclusive
#print axioms Chan.Proofs.RhythmBasics.rhythmAt?_eq_bottom_iff
#print axioms Chan.Proofs.RhythmBasics.rhythmAt?_eq_top_iff
#print axioms Chan.Proofs.RhythmBasics.rhythmAt?_eq_middle_iff
#print axioms Chan.Proofs.RhythmBasics.rhythmAt?_eq_none_iff
#print axioms Chan.Proofs.RhythmBasics.rhythmAt?_origin_bottom_iff
#print axioms Chan.Proofs.RhythmBasics.rhythmAt?_origin_top_iff
#print axioms Chan.Proofs.RhythmBasics.rhythmAt?_isSome_of_le
#print axioms Chan.Proofs.RhythmBasics.rhythm_step
#print axioms Chan.Proofs.RhythmBasics.rhythm_middle_absorbing
#print axioms Chan.Proofs.RhythmBlindDraft.outLeft
#print axioms Chan.Proofs.RhythmBlindDraft.outRight
#print axioms Chan.Proofs.RhythmBlindDraft.rhLeft
#print axioms Chan.Proofs.RhythmBlindDraft.rhRight
#print axioms Chan.Proofs.RhythmBlindDraft.outcomeEq
#print axioms Chan.Proofs.RhythmBlindDraft.insideEq
#print axioms Chan.Proofs.RhythmBlindDraft.rhythmEq
#print axioms Chan.Proofs.SmallModelSegs.common_seg_model
#print axioms Chan.Proofs.SmallModelSegs.seg_model_exists
#print axioms Chan.Proofs.SmallModelSegs.seg_model_reduction
#print axioms ChanTest.PenStateMachineWitnesses.up_extending_to_down_extending
#print axioms ChanTest.PenStateMachineWitnesses.down_extending_to_up_extending
#print axioms ChanTest.PenStateMachineWitnesses.up_extending_to_down_extending_without_break
#print axioms ChanTest.PenTransitionCounterexamples.disproof_transition_from_up_forming
#print axioms ChanTest.PenTransitionCounterexamples.disproof_transition_from_down_forming
#print axioms ChanTest.PenTransitionCounterexamples.disproof_transition_from_up_extending_not_down_forming
#print axioms ChanTest.PenTransitionCounterexamples.disproof_transition_from_down_extending_not_up_forming
#print axioms ChanTest.PenTransitionCounterexamples.tick_up_extending_cex
#print axioms ChanTest.PenTransitionCounterexamples.tick_down_extending_cex
#print axioms ChanTest.RhythmWitnesses.handBoundaries
#print axioms ChanTest.RhythmWitnesses.fixedOrigin
#print axioms ChanTest.RhythmWitnesses.guards
#print axioms ChanTest.RhythmWitnesses.strictTouch
#check Chan.Proofs.DirectionReadersStructure.dir_flip_flip
#check Chan.Proofs.RealEndpoints.priceDir?_dualSeg
#check Chan.Proofs.RealEndpoints.priceDir?_mapEmb
#check Chan.Proofs.AltBasics.seg_mapEmb_priceDir?
