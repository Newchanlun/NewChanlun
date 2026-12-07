import R5_Budget

namespace Audit2560
open Chan.Defs.Base
universe u
theorem closeout42 {P : Type u} [LinearOrder P] (r : PenRule)
    (bars : List (MergedBar P)) (tie : PenTiePolicy) :
    let allPivots := scanLocalFractals bars
    let edge := fun a b => decide (ValidPenPair r bars a b)
    let init := ((allPivots.foldl (penPivots.stepPivots edge) []).head?.map (fun c => (c.first.1 :: c.first.2).reverse)).getD []
    let out := penPivots.saturatePivots tie edge allPivots (2 * allPivots.length ^ 2 + 1) init
    penPivots.penRepair tie edge allPivots none out = none := by
  exact Fm2560.r5_saturatePivots_reaches_fixpoint r bars tie

example {P : Type u} [LinearOrder P] (r : PenRule) (bars : List (MergedBar P)) (tie : PenTiePolicy) :
    let allPivots := scanLocalFractals bars
    let edge := fun a b => decide (ValidPenPair r bars a b)
    let init := ((allPivots.foldl (penPivots.stepPivots edge) []).head?.map (fun c => (c.first.1 :: c.first.2).reverse)).getD []
    let out := penPivots.saturatePivots tie edge allPivots (2 * allPivots.length ^ 2 + 1) init
    penPivots.penRepair tie edge allPivots none out = none := Fm2560.r5_penPivots_budget_sufficient r bars tie
#print axioms closeout42
end Audit2560
