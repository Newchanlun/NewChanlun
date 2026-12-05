import ChanTest.Reconcile7179Witnesses
import ChanExplore.ComboHull
open Chan.Defs.Base Chan.Defs.Alt FM33.ComboHull FM33.Table2474
def vv : List Int := [0,10,2,16,8,16,4,12,0,2,1,10,6,14,5,10,3]
def probe (ps : List (Pen ℚ)) :=
  (traceHull ps 0).map fun h =>
    (h.origStart,h.origEnd,h.row.seg.endedBy.isSome,(segmentOfPens h.origStart h.row.seg.endedBy h.origPens).isSome,
      (h.origPens.take 3).map (fun p => (p.range.lo,p.range.hi)))
#eval probe (pensOfRat (toRatList vv))

#eval (FM33.Combo.traceB81 (pensOfRat (toRatList vv)) 0).map (fun r => (r.seg.firstPen,r.endVertex,r.confirmIdx, (r.seg.a :: r.seg.b :: r.seg.c :: r.seg.more).map (fun p => (p.start.pivot.extreme,p.stop.pivot.extreme))))
#eval (pensOfRat (toRatList vv)).map (fun p => (p.start.pivot.extreme,p.stop.pivot.extreme))

def fieldCheck (ps : List (Pen ℚ)) : Bool := Id.run do
  let some h := (traceHull ps 0)[2]? | return false
  let raw := (h.origPens.take 3).map (fun p => (p.range.lo,p.range.hi))
  let red := (h.row.seg.a :: h.row.seg.b :: h.row.seg.c :: h.row.seg.more).map (fun p => (p.range.lo,p.range.hi))
  return h.origStart == 6 && h.origEnd == 13 && h.row.seg.endedBy == some .noGap &&
    h.origPens.length == 7 && raw == [(4,12),(0,12),(0,2)] && red == [(4,12),(6,12),(6,14)] &&
    (segmentOfPens h.origStart h.row.seg.endedBy h.origPens).isNone &&
    (h.toSeg?.map fun s => (s.range.lo,s.range.hi)) == some (0,14)
theorem rawThreeDisjointConfirmed :
    let ps := pensOfRat (toRatList vv)
    penSummaryRat ps = expectedSummaryRat .up (toRatList vv) ∧
    ps.IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ∧ fieldCheck ps = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
#print axioms rawThreeDisjointConfirmed
