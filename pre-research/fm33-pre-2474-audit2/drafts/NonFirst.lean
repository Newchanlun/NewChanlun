import ChanTest.ComboExtremaWitness
namespace Audit.NonFirst
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open FM33.Table2474 FM33.Absorb FM33.Combo FM33.Combo.ExtremaWitness
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def a := [0,2,1,4,2,3,1,5,0,2,1,3] |> List.map Int.ofNat
def b := [4,2,3,1,5,2,3,2,4,1,2,0] |> List.map Int.ofNat
def cuts (xs : List Int) := confirmedRows (traceB81 (pensOfInt xs) 0)

theorem start11 :
    penSummaryInt (pensOfInt a) = expectedSummaryInt .up a ∧
    projRows (cuts a) = [(0,3,some .noGap),(3,8,some .noGap)] ∧
    ∃ r ∈ (cuts a).drop 1, ¬ segStartIsExtreme (pensOfInt a) r ∧ segEndIsExtreme (pensOfInt a) r := by decide +kernel

theorem end11 :
    penSummaryInt (pensOfInt b) = expectedSummaryInt .down b ∧
    projRows (cuts b) = [(0,3,some .noGap),(3,8,some .noGap)] ∧
    ∃ r ∈ (cuts b).drop 1, segStartIsExtreme (pensOfInt b) r ∧ ¬ segEndIsExtreme (pensOfInt b) r := by decide +kernel
#print axioms start11
#print axioms end11
end Audit.NonFirst
