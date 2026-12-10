import Bridge
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Center Chan.Defs.Signal Chan.Defs.Dynamics
open Chan.Defs.Limits Chan.Hypotheses ChanDyn Chan.Audit.Separation.Fm82ThirdPoints
namespace Q6
/-- 同一过去：核内最后一点 20，初次上穿于 21，在 23 完成比较。 -/
theorem departure : m.center.lo ≤ m.position 20 ∧ m.position 20≤m.center.hi ∧
 m.center.hi<m.position 21 ∧ m.center.hi<m.position 22 ∧ m.center.hi<m.position 23 ∧
 m.thrust 21= -5/4 ∧ m.thrust 22=23/4 := by decide +kernel
theorem neverFromExit (D:Nat): ¬BoundedCrossingReturn m 21 D := by
 rintro ⟨k,hk⟩
 rcases hk with hh|hh
 · exact (show m.center.lo≤m.position 21 by decide +kernel).not_gt hh.1
 · have hh': m.center.hi<m.position (21+k.val+1) := by
     by_cases eq:k.val=0
     · rw [eq];decide +kernel
     · rw [show 21+k.val+1=23+(k.val-1) by omega]
       exact outside _
   exact hh'.not_ge hh.2
/-- 仅将前八段的涨幅减半；同一势的前窗变为 1/5，后窗仍是 1/3，比较结果反向。 -/
def control:List ℚ := ((Q1Canonical.pattern.take 9).map (fun x=>4+x/2))++h.drop 9
theorem controlBound :
 (window? (legs control) 17 21).map (·.core)=some zone ∧
 ((legs control)[8]?.map Seg.dir)=some .up ∧ ((legs control)[22]?.map Seg.dir)=some .up ∧
 evalForce spec control .up .earlier=some (1/5) ∧ evalForce spec control .up .later=some (1/3) ∧
 forceWeaker .strict spec control .up=false := by decide +kernel
theorem counterexample :
 d.recent 0 d.steps.length=some relevant ∧ win.anchor=some (⟨17,21,by decide⟩,m.center) ∧
 evalForce spec (prefixOf m.position 24) .up .earlier=some (2/5) ∧
 evalForce spec (prefixOf m.position 24) .up .later=some (1/3) ∧
 forceWeaker .strict spec (prefixOf m.position 24) .up=true ∧ m.center.hi<m.position 23 ∧
 (∀x,(x<m.center.lo → 0<m.restoring x) ∧ (m.center.hi<x → m.restoring x<0)) ∧
 (∀D,BudgetBound m 23 D 0 0) ∧ ExhaustionHyp (residual m) .up 23 (21/4) ∧
 (∀D,¬BoundedCrossingReturn m 23 D) :=
 ⟨by decide +kernel,by decide +kernel,by rw [prefixBound.1];decide +kernel,
  by rw [prefixBound.1];decide +kernel,by rw [prefixBound.1];decide +kernel,
  by decide +kernel,pointwise,zeroBudget,exhaustion,never⟩
#print axioms observed
#print axioms controlBound
#print axioms counterexample
#print axioms neverFromExit
#print axioms linear
#print axioms noUniform
#print axioms arbitraryClose
#print axioms residualEq
#print axioms sufficient
end Q6
