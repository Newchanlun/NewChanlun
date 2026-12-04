import ChanTest.AbsorbEval
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
#check (show (1 : ℚ) < 2 from by decide)
#check (show advances .up (1 : ℚ) 2 = true from by decide)
#check (show (FM33.Absorb.Eval.pensOf ([9,5,8,4,12,5,9,7,11,4,6,1] : List ℚ)).length = 11 from by decide)
