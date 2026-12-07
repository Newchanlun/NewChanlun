import TU12_R10_Uniqueness

namespace Fm2560Witness

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base

def mkFixedWidth (seq : List Int) : List (MergedBar Int) :=
  seq.zipIdx.map fun (s, i) =>
    MergedBar.singleton ⟨s, s + 3, by omega⟩ i

def repairStepsToFixpoint (r : PenRule) (bars : List (MergedBar Int))
    (tie : PenTiePolicy) : Nat × Nat × Option Nat × Bool :=
  let fs := scanLocalFractals bars
  let edge : LocalFractal Int → LocalFractal Int → Bool := fun a b => decide (ValidPenPair r bars a b)
  let stack := fs.foldl (penPivots.stepPivots edge) []
  let init := (stack.head?.map fun c => (c.first.1 :: c.first.2).reverse).getD []
  let budget := 2 * fs.length ^ 2 + 1
  let rec go : Nat → List (LocalFractal Int) → Option Nat
    | 0, xs => if (penPivots.penRepair tie edge fs none xs).isNone then some 0 else none
    | fuel + 1, xs =>
      match penPivots.penRepair tie edge fs none xs with
      | none => some 0
      | some ys => (go fuel ys).map (· + 1)
  (fs.length, budget, go budget init,
    (penPivots.penRepair tie edge fs none (penPivots r bars tie)).isNone)

/-- L=7 锯齿等值波（n=5，预算 51）：实际修补 2 步到达不动点。 -/
def exSaw7 : List (MergedBar Int) := mkFixedWidth [0, 1, 0, 1, 0, 1, 0]

theorem witness_saw7_steps :
    repairStepsToFixpoint oldPenRule exSaw7 .preferLater = (5, 51, some 2, true) := by
  decide

/-- L=13 锯齿等值波（n=11，预算 243）：实际修补 5 步到达不动点。 -/
def exSaw13 : List (MergedBar Int) := mkFixedWidth [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]

theorem witness_saw13_steps :
    repairStepsToFixpoint (disjointFractalPenRule newPenRule) exSaw13 .preferLater =
      (11, 243, some 5, true) := by
  decide

/-- L=14 爬山样本（n=11，预算 243）：首步触发等值替身前扩（旧端点降秩），随后 5 步替换，共 6 步到达不动点。 -/
def exClimb14 : List (MergedBar Int) := mkFixedWidth [0, 1, 0, 1, 2, 0, 2, 0, 2, 1, 2, 1, 2, 1]

theorem witness_climb14_steps :
    repairStepsToFixpoint oldPenRule exClimb14 .preferLater = (11, 243, some 6, true) := by
  decide

/-- L=24 爬山样本（n=21，预算 883）：经 8 步替换、第 9 步触发等值替身前扩降秩、再经 5 步替换，共 14 步到达不动点。 -/
def exClimb24 : List (MergedBar Int) :=
  mkFixedWidth [2, 3, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 1, 4, 2, 4, 2, 4, 2]

theorem witness_climb24_steps :
    repairStepsToFixpoint sixBarPenRule exClimb24 .preferLater = (21, 883, some 14, true) := by
  decide

#print axioms witness_saw7_steps
#print axioms witness_saw13_steps
#print axioms witness_climb14_steps
#print axioms witness_climb24_steps

end Fm2560Witness
