import ChanTest.Step4Witnesses
open Chan.Defs.Base Chan.Defs.Alt FM33.Table2474 FM33.ComboGate FM33.Combo FM33.Step4.Witnesses
namespace FM33.Audit4
def morePens := pensOfRat (toRatList (vv13 ++ [-1,7,0,10]))
def confirmedEnds (rs : List (FM33.Absorb.Row ℚ)) :=
  (FM33.Absorb.confirmedRows rs).map (fun r => (r.seg.firstPen,r.endVertex))
theorem laterSecond :
  penSummaryRat morePens = expectedSummaryRat .up (toRatList (vv13 ++ [-1,7,0,10])) ∧
  ([12,13,14,15,16,17].map (fun k => confirmedEnds (traceB81 (morePens.take k) 0))) =
    [[(0,3)],[(0,3),(3,6)],[(0,3),(3,6)],[(0,3),(3,6)],[(0,3),(3,6)],[(0,3),(3,6)]] ∧
  ([12,13,14,15,16,17].map (fun k => confirmedEnds (traceGateNext (morePens.take k) 0))) =
    [[(0,3)],[(0,3)],[(0,3)],[(0,3)],[(0,3)],[(0,3),(3,14)]] ∧
  ((FM33.Absorb.confirmedRows (traceB81 ps13 0)).map (fun r => (r.endVertex,r.confirmIdx))) =
    [(3,some 4),(6,some 2)] := by
  decide +kernel
#print axioms laterSecond
end FM33.Audit4
