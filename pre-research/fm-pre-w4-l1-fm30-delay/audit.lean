import Chan.Proofs.KlineBasicsDelay
import ChanTest.KlineBasicsDelayWitnesses

open Chan.Proofs.KlineBasics ChanTest.KlineBasicsWitnesses

#print axioms fm30DelayOwnerAt_causal_zero
#print axioms fm30DelayRangeAt_unbounded
#print axioms fm30DelaySpanAt_unbounded
#print axioms fm30DelayOutputCount_unbounded

#print axioms fm30Delay_range_rewrite_witness
#print axioms fm30Delay_span_rewrite_witness
#print axioms fm30Delay_count_growth_witness
#print axioms fm30Delay_owner_zero_witness

#check @fm30DelayOwnerAt
#check @fm30DelayRangeAt
#check @fm30DelaySpanAt
#check @fm30DelayOutputCount
#check @fm30DelayOwnerAt_causal_zero
#check @fm30DelayRangeAt_unbounded
#check @fm30DelaySpanAt_unbounded
#check @fm30DelayOutputCount_unbounded
