import ChanTest.Step4Witnesses
import ChanTest.ClosedFixtures
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open FM33.Table2474 FM33.Combo.Variants FM33.Step4
namespace FM33.Audit4
def randomCases : List (List Int) :=
  [[6,3,8,0,3,0,6,4,8,7,8,4,6,0,4,2,6,1],
   [9,5,12,2,8,2,9,4,15,10,15,5,8,1,11,1,16,9,12]]
def onlyCommon (ps : List (Pen Int)) : Bool :=
  let xs := rawSlice ps 6 13
  match xs with
  | a::b::c::rs =>
    xs.length == 7 && !decide (overlapsList a.range [b.range,c.range]) &&
    decide (xs.IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot)) &&
    advances a.dir a.start.pivot.extreme ((c::rs).getLast (by simp)).stop.pivot.extreme
  | _ => false
theorem two_seed_batches :
  (randomCases.all fun vs =>
    let ps := FM33.Eval.fromDir .down vs
    let bad : SegRow := (6,13,some .noGap)
    onlyCommon ps && !decide (RawSegValid ps bad) &&
    [runC4 ps 0,runC7 ps 0,projRows (traceD1 ps 0),projRows (traceD2 ps 0)].all
      (fun rs => decide (bad ∈ rs))) = true := by decide +kernel
#print axioms two_seed_batches
end FM33.Audit4
