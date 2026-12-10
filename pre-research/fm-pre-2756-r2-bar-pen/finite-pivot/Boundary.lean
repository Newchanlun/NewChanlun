import Finite
import Bridge
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Path Chan.Exec
namespace R2.FinitePivot
def zero : Bar (Fin 2):=⟨0,0,le_rfl⟩
def one : Bar (Fin 2):=⟨1,1,le_rfl⟩
def whole : Bar (Fin 2):=⟨0,1,by decide⟩
/-- 相同当前读数、相同后缀却得到不同结果：只存一个输出位不足。 -/
theorem directionMatters (pol:InitIncludePolicy) (p:PenExecParams):
 (pivotView 2 pol p [zero,one]).isEmpty=true ∧ (pivotView 2 pol p [one,zero]).isEmpty=true ∧
 (pivotView 2 pol p ([zero,one]++[zero])).isEmpty=false ∧
 (pivotView 2 pol p ([one,zero]++[zero])).isEmpty=true:=by
 simp only [←readEq];rcases pol with ⟨d⟩;cases d <;> decide +kernel
/-- 包含初向不是可删参数；价格格只需两档。 -/
theorem initialMatters (p:PenExecParams):
 (pivotView 2 ⟨.up⟩ p [zero,whole,one,zero]).isEmpty=true ∧
 (pivotView 2 ⟨.down⟩ p [zero,whole,one,zero]).isEmpty=false:=by
 simp only [←readEq];decide +kernel
theorem onePivotNoPen (pol:InitIncludePolicy):
 let h:List (Bar (Fin 2)):=[zero,one,zero]
 (pivotView 2 pol ⟨oldPenRule,.preferEarlier⟩ h).isEmpty=false ∧
 (parsePens oldPenRule (klineNormalize pol h) .preferEarlier).isEmpty=true:=by
 rcases pol with ⟨d⟩;cases d <;> decide +kernel
/-- 上一期抹掉所有笔与段的同一根 K 线，笔端是否为空这一位却前后均为假。 -/
theorem sameBitAcrossWipe (m:Nat) (pol:InitIncludePolicy) (tie:PenTiePolicy):
 let h:=collapseBarsS 1 m
 (pivotView 19 pol ⟨oldPenRule,tie⟩ h.dropLast).isEmpty=false ∧
 (pivotView 19 pol ⟨oldPenRule,tie⟩ h).isEmpty=false:=by
 dsimp only
 have right:=(pivotDepthExact m pol tie).2
 constructor
 · rw [boundBars]
   change ((penPivots oldPenRule (klineNormalize pol (R2.Wipe.actualBars m).dropLast) tie).map _).isEmpty=false
   rw [R2.Wipe.priorPivots]
   obtain ⟨t,e⟩:=R2.Wipe.firstT 3 m;rw [e];rfl
 · change (pivotView (gridSize 1) pol ⟨oldPenRule,tie⟩ (collapseBarsS 1 m)).isEmpty=false
   rw [right];rfl
#print axioms directionMatters
#print axioms initialMatters
#print axioms sameBitAcrossWipe
end R2.FinitePivot
