import StepAudit
namespace AuditSteps
open Chan.Defs.Base
open Fm2560Witness (exClimb14 exClimb24)
theorem climb14Increases : rankChange oldPenRule exClimb14 0 = some ([4], [2,6], 2,3) := by decide
theorem climb24Increases : rankChange sixBarPenRule exClimb24 8 = some ([6,13,18], [3,8,13,18], 3,4) := by decide
#print axioms climb14Increases
#print axioms climb24Increases

/-- 同一根列改取早，前扩不变，但旧端点的等值替身确实损失一秩。 -/
def firstEarlier : Option (List Nat × List Nat × Bool × Nat × Nat × Nat × Nat) :=
  let bs := exClimb14
  let r := oldPenRule
  let V := scanLocalFractals bs
  let t := PenTiePolicy.preferEarlier
  let before := anchor r bs
  (do
    let after ← penPivots.penRepair t (edge r bs) V none before
    let a ← before.head?
    let b ← after[1]?
    return (before.map LocalFractal.center, after.map LocalFractal.center,
      penPivots.equalExtreme a b, Fm2560.pivotRank t V a, Fm2560.pivotRank t V b,
      Fm2560.chainPotential t V before, Fm2560.chainPotential t V after))
theorem climb14EarlierDrops : firstEarlier = some ([4], [2,6], true, 6,5, 17,32) := by rfl
#print axioms climb14EarlierDrops
end AuditSteps
