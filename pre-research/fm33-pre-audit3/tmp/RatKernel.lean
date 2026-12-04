import ChanTest.AbsorbEval
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
#check (show (FM33.Absorb.Eval.pensOf ([9,5,8,4,12,5,9,7,11,4,6,1] : List ℚ)).length = 11 from by decide +kernel)
