import ChanTest.Step4Table26
import ChanExplore.ComboVariants
open Chan.Defs.Base Chan.Defs.Alt FM33.Table2474 FM33.ComboGate FM33.Combo.Variants
namespace FM33.Audit4
def chain10 := pensOfInt [0,1,0,3,1,2,0,1,0,1,0]
theorem not_a_partition_difference : 
   runGateNext chain10 0 = [(0,3,some .noGap),(3,10,none)] ∧
   projRows (traceD3 chain10 0) = runGateNext chain10 0 ∧
   (traceGateNext chain10 0).map (fun r => 3+r.seg.more.length) = [3,3] ∧
   (traceD3 chain10 0).map (fun r => 3+r.seg.more.length) = [3,5] := by
   decide +kernel
#print axioms not_a_partition_difference
end FM33.Audit4
