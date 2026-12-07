import Chan.Defs.Signal.RhythmTimeline
import Chan.Defs.Signal.Rhythm
import Chan.Defs.Base.Pen
import Chan.Defs.Base.Kline
import Chan.Proofs.PenStateMachine
import ChanTest.PenStateMachineWitnesses
import ChanTest.PenTransitionCounterexamples

-- B-27 (7 declarations)
#check @Chan.Defs.Signal.RhythmPolicy
#check @Chan.Defs.Signal.RhythmPolicy.latestActive
#check @Chan.Defs.Signal.Decomposition.reorigin?
#check @Chan.Defs.Signal.firstPointAt
#check @Chan.Defs.Signal.rhythmAnchor?
#check @Chan.Defs.Signal.rhythmTimeline?
#check @Chan.Defs.Signal.rhythmAt?

-- B-7 (18 declarations)
#check @Chan.Defs.Base.penOnlineState
#check @ChanTest.PenStateMachineWitnesses.up_extending_to_down_extending
#check @ChanTest.PenStateMachineWitnesses.down_extending_to_up_extending
#check @ChanTest.PenStateMachineWitnesses.up_extending_to_down_extending_without_break
#check @Chan.Proofs.PenStateMachine.oneEvent091
#check @Chan.Proofs.PenStateMachine.transition_allowed091
#check @Chan.Proofs.PenStateMachine.transition_realized
#check @ChanTest.PenTransitionCounterexamples.disproof_transition_from_up_forming
#check @ChanTest.PenTransitionCounterexamples.disproof_transition_from_down_forming
#check @ChanTest.PenTransitionCounterexamples.disproof_transition_from_up_extending_not_down_forming
#check @ChanTest.PenTransitionCounterexamples.disproof_transition_from_down_extending_not_up_forming
#check @Chan.Defs.Base.klineNormalize
#check @Chan.Proofs.PenStateMachine.transition_from_up_forming_normalized
#check @Chan.Proofs.PenStateMachine.transition_from_down_forming_normalized
#check @Chan.Proofs.PenStateMachine.transition_from_up_extending_not_down_forming_normalized
#check @Chan.Proofs.PenStateMachine.transition_from_down_extending_not_up_forming_normalized
#check @ChanTest.PenTransitionCounterexamples.tick_up_extending_cex
#check @ChanTest.PenTransitionCounterexamples.tick_down_extending_cex
