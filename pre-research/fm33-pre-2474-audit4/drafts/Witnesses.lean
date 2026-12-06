import ChanTest.ClosedFixtures
import ChanTest.Step4Table26
import ChanExplore.ComboVariants
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open FM33.Table2474 FM33.Table2474.Lesson79 FM33.ComboGate FM33.Combo.Variants
open FM33.ComboHull FM33.Step4.Table26
namespace FM33.Audit4
def vs : List Int := [2,4,3,5,1,4,0,3,0,2,1,5]
def ps := pensOfInt vs
theorem fork11 :
    penSummaryInt ps = expectedSummaryInt .up vs ∧
    runGateNext ps 0 = [(0,3,some .noGap),(3,10,none)] ∧
    runC7 ps 0 = [(0,3,some .noGap),(3,10,none)] ∧
    projRows (traceD3 ps 0) = [(0,3,some .noGap),(3,8,some .noGap),(8,11,none)] := by
  decide +kernel
theorem fork11_unscaled :
    let v := toRatList vs
    let p := pensOfRat v
    let e := FM33.Eval.fromDir .up vs
    penSummaryRat p = expectedSummaryRat .up v ∧
    runGateNext p 0 = [(0,3,some .noGap),(3,10,none)] ∧
    runC7 p 0 = runGateNext p 0 ∧
    projRows (traceD3 p 0) = [(0,3,some .noGap),(3,8,some .noGap),(8,11,none)] ∧
    runGateNext e 0 = runGateNext p 0 ∧ projRows (traceD3 e 0) = projRows (traceD3 p 0) := by
  decide +kernel
#print axioms fork11_unscaled
def inspect2 (p : List (Pen ℚ)) (t : List (FM33.Absorb.Row ℚ)) :=
  t[1]?.bind (inspectRow p)
def four : List (List (Pen ℚ) × (ℚ × ℚ × ℚ)) := [(q79_upper,(4,11,12)),(q79_lower_mod,(2,9,10)),
  (q79_upper_nt1,(4,11,12)),(q79_upper_nt2,(8,22,24))] 
def checkFour : Bool := four.all fun (p,(lo,hi,ah)) =>
  let ex : Option SegExtremaInfo := some ⟨3,8,.up,some .noGap,lo,hi,lo,ah,lo,hi,true,false⟩
  let rr := traceD3 p 0
  let gg := traceGateNext p 0
  decide (inspect2 p rr = ex) && decide (inspect2 p gg = ex) &&
    let expect := some (lo,ah)
    decide (((traceGateNextHull p 0)[1]?.bind HullRow.standardize?) = expect) &&
    decide (((rr.map (attachHull p))[1]?.bind HullRow.standardize?) = expect)
theorem four_highs : checkFour = true := by decide +kernel
#print axioms fork11
#print axioms four_highs
end FM33.Audit4
