import ChanTest.Step4Witnesses
open Chan.Defs.Base Chan.Defs.Alt FM33.Table2474 FM33.Combo.Variants FM33.Step4
namespace FM33.Audit4
def small16 : List ℚ := [0,4,1,5,4,5,2,4,0,1,0,4,3,5,2,4,1]
def fourRuns (p : List (Pen ℚ)) :=
  [runC4 p 0,runC7 p 0,projRows (traceD1 p 0),projRows (traceD2 p 0)]
def violates (p : List (Pen ℚ)) (r : SegRow) : Bool :=
  !decide (RawSegValid p r) && (fourRuns p).all (fun rs => decide (r ∈ rs))
theorem within_six_prices :
    let p := pensOfRat small16
    let q := pensOfRat (small16.take 14)
    penSummaryRat p = expectedSummaryRat .up small16 ∧
    penSummaryRat q = expectedSummaryRat .up (small16.take 14) ∧
    violates p (6,13,some .noGap) = true ∧ violates q (6,13,none) = true ∧
    (q.drop 6 |>.take 3 |>.map (fun x => (x.range.lo,x.range.hi))) = [(2,4),(0,4),(0,1)] := by
  decide +kernel
#print axioms within_six_prices
theorem small_valid_inputs :
    (pensOfRat small16).IsChain FM33.links ∧ (pensOfRat (small16.take 14)).IsChain FM33.links ∧
    (∀ d, FM33.geometry d (pensOfRat small16)) ∧ (∀ d, FM33.geometry d (pensOfRat (small16.take 14))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold FM33.links; decide +kernel
  · unfold FM33.links; decide +kernel
  · intro d; cases d <;> unfold FM33.geometry FM33.fits <;> decide +kernel
  · intro d; cases d <;> unfold FM33.geometry FM33.fits <;> decide +kernel
#print axioms small_valid_inputs
end FM33.Audit4
