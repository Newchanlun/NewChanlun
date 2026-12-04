import ChanTest.AbsorbEval
import ChanTest.AbsorbRegression
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order FM33 FM33.Absorb
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000
def rationalProbe : Bool := Id.run do
  let vs : List ℚ := [9,5,8,4,12,5,9,7,11,4,6,1]
  let ps := FM33.Absorb.Eval.pensOf vs
  let f::xs := ps.drop 3 | return false
  let t := f.start.pivot.extreme
  let nt := fun (ys : List (Pen ℚ)) => ys.all fun p => decide (p.dir = .down) || decide (p.start.pivot.extreme ≠ t)
  let some c := reduce .down f xs | return false
  return decide (ps.length = 11) && decide (fracIdx .down t f.stop.pivot.extreme 1 xs = some 4) &&
    decide (c.extra = 2) && nt (xs.take 4) && !nt xs &&
    decide (mainIdx .down t c.head.stop.pivot.extreme 1 (xs.drop c.extra) = some 2) &&
    (c.apply xs)[2]?.isSome && decide ((c.apply xs)[2]? = (f::xs)[4]?)
private theorem checkFacts : rationalProbe = true := by decide +kernel
#check checkFacts
#print axioms checkFacts
