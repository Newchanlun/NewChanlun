import NestChosen
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Tower
open R2.Whole R2.WholeDeep R2.CanonDeep R2.StreamDepth
namespace R2.Nested
set_option maxRecDepth 65000
set_option maxHeartbeats 8000000
local instance : DecidableEq (Stage ℚ) := fun a b=>
 decidable_of_iff (a.items=b.items ∧ a.raw=b.raw) (by cases a;cases b;simp)
theorem actualRiseAgain : R2.Whole.marks rule 1 upper.items=[0,10,21] ∧
 (netBank upper.items [0,10,21]).map signs =
 some [(0,10,some .uptrend),(10,21,some .uptrend)] ∧
 reports 1 upper=some ([2],[(0,21,some .uptrend)]) ∧ rise 1 upper=some top := by
 refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

/-- 将首层真实选择重新喂给同一选择器；源坐标记录每一个确实发生的内嵌二并一。 -/
theorem nested : (rise 0 bottom).bind (rise 1)=some top ∧
  result 0 bottom=some (evens 0 21,chosen) ∧
  (∀ i:Fin 21, ((selected i).first,(selected i).stop,classifyTrend (selected i))=
      (21*i.val,21*(i.val+1),some (flag i))) ∧
  reports 1 upper=some ([2],[(0,21,some .uptrend)]) := by
 rw [actualRise];exact ⟨actualRiseAgain.2.2.2,bottomResult,oneBook,actualRiseAgain.2.2.1⟩
#print axioms actualRise
#print axioms actualRiseAgain
#print axioms nested
end R2.Nested
