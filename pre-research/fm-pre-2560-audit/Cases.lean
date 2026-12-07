import INV2_Dual
namespace Audit2560
open Chan.Defs.Base

def points (xs : List Nat) : List (MergedBar Nat) :=
  xs.zipIdx.map fun (p,i) => MergedBar.singleton ⟨p,p,le_rfl⟩ i
def good := points [2,0,2,4,6,8,6,4,2,0,2,4,6,8,6]
def bad := points [100,0,2,4,6,8,6,4,2,0,2,4,6,8,6]
def onRule := disjointFractalPenRule newPenRule
def row (bs : List (MergedBar Nat)) (r : PenRule) :=
  let V := scanLocalFractals bs
  (V.map LocalFractal.center, decide (IsInclusionFree bs), decide (V.IsChain (ValidPenPair r bs)),
   decide (ValidPenDecomp r bs V), decide (penPivots r bs .preferEarlier = V),
   decide (penPivots r bs .preferLater = V))
theorem switchPair : newPenRule.requireDisjointFractal = false ∧ onRule.requireDisjointFractal = true := by decide
theorem offGood : row good newPenRule = ([1,5,9,13], true,true,true,true,true) := by decide
theorem onGood : row good onRule = ([1,5,9,13], true,true,true,true,true) := by decide
theorem offBad : row bad newPenRule = ([1,5,9,13], true,true,true,true,true) := by decide
theorem onBad : row bad onRule = ([1,5,9,13], true,false,false,false,false) := by decide
def orig := scanLocalFractals (points [2,9,3])
def flipRows := orig.map fun x =>
  let y := Fm2560.dualLocalFractal x
  (x.kind == .top, y.kind == .bottom, x.center, y.center, x.extreme, OrderDual.ofDual y.extreme)
theorem topToBottom : flipRows = [(true,true,1,1,9,9)] := by decide
#eval flipRows
#eval [row good newPenRule, row good onRule, row bad newPenRule, row bad onRule]
end Audit2560
