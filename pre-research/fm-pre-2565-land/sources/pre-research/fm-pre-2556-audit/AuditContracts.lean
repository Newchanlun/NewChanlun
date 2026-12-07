import Part4BoundedTerm
import Part5SmallToBig

namespace Audit2556
open Chan.Defs Chan.Defs.Order Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Limits
open Chan.Proofs.RealEndpoints Research2556.Part4 Research2556.Part5
open Chan.Defs.Path
/-- 在每层都可登记同一个待完成对象，首个底层样本到达后完成。 -/
def clockOne : StageReader ℚ ruleL := fun k h =>
  geometricClock k (List.replicate (if h.isEmpty then 0 else 3^k) 0)
theorem unboundedDepthUniform :
    (∀ k, (clockOne k []).val.steps = []) ∧
    BoundedTerminationUniform ruleL clockOne (fun _ => True) 1
      (fun (_ : Unit) d => d.steps = []) completeNonEmpty (fun _ _ => False) := by
  constructor
  · intro k
    simp [clockOne, geometricClock]
    rfl
  · intro x _ n k id _
    refine ⟨n+1, Nat.lt_succ_self _, le_rfl, Or.inl ?_⟩
    have he : (prefixOf x (n+1)).isEmpty = false := by simp [prefixOf]
    simp [completeNonEmpty, clockOne, he, geometricClock]
    intro hab; cases hab

def alignedBig : DivFrame ruleS 1 hS where
  stage := bigDecompNow
  atRule := rfl
  atDepth := rfl
  observed := by intro i; change Fin 8 at i; fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; cases hj
def alignedAnalysis : DivAnalysis ruleS := fun k h =>
  if hk : k = 1 then
    if hh : h = hS then some (hk ▸ hh ▸ alignedBig) else analyseS k h
  else analyseS k h

theorem sameFrameRetrospective :
    (alignedAnalysis 1 hS).map DivFrame.stage = some bigDecompNow ∧
    (let F := fun wire tail => firstPointWith wire ruleS alignedAnalysis bigDecompNow
       (divJudge recipeS .strict hS) .up 8 0 1 0 12 hS tail smallSpecS .strict
     F .unwired tailS = false ∧ F .wireSmallDiv [] = false ∧ F .wireSmallDiv tailS = true ∧
       F .wireTurnNoSameDiv [] = false ∧ F .wireTurnNoSameDiv tailS = true) := by
  constructor
  · rfl
  · decide +kernel
#print axioms unboundedDepthUniform
#print axioms sameFrameRetrospective
end Audit2556
