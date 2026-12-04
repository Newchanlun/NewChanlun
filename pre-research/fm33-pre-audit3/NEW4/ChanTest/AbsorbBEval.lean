import ChanExplore.AbsorbB
import ChanTest.AbsorbEval

namespace FM33.Absorb.B.Eval
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order FM33.Absorb.Eval

#eval inputs.forM fun (name,vs) => do
  let ps := pensOf vs
  let rows := (traceB ps 0).map fun (r : Row ℚ) =>
    (r.seg.firstPen,r.endVertex,r.confirmIdx,3+r.seg.more.length)
  IO.println s!"{name} raw={(rawBars vs).length} pens={ps.length} exact={decide (penData ps = expectedPens .down vs)} rows={repr rows}"

end FM33.Absorb.B.Eval
