import Canon
import Mathlib.Tactic.FinCases
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Signal Chan.Defs.Order
open Chan.Defs.Dynamics Chan.Proofs.CanonicalTower
namespace Q1Canonical
def xs (a:Bool):=(base a).items
def marks (a:Bool) : List Nat := if a then [0,8,17,21,30] else [0,8,17,31]
def z (a:Bool)(i j:Nat)(ok:(window? (xs a) i j).isSome) := (window? (xs a) i j).get ok
def zs (a:Bool) : List (Nat × Nat × List (Center ℚ)) :=
 let head:List (Nat × Nat × List (Center ℚ)) :=
  [(0,8,[z a 0 5 (by cases a <;> decide +kernel),z a 5 8 (by cases a <;> decide +kernel)]),
   (8,17,[z a 8 17 (by cases a <;> decide +kernel)])]
 let l:=z a 17 21 (by cases a <;> decide +kernel)
 let m:=z a 22 30 (by cases a <;> decide +kernel)
 head++(if a then [(17,21,[l]),(21,30,[m])] else [(17,31,[l,m])])
def num (a:Bool):Nat:=if a then 4 else 3
def row (a:Bool)(i:Fin (num a)) : Nat × Nat × List (Center ℚ) :=
 (zs a)[i.val]'(by cases a <;> exact i.isLt)
def entry (a:Bool)(i:Fin (num a)): Finished (xs a) where
 first:=(row a i).1
 stop:=(row a i).2.1
 centers:=(row a i).2.2
 bounded:=by cases a <;> fin_cases i <;> decide +kernel
 inside:=by cases a <;> fin_cases i <;> decide +kernel
 ordered:=by cases a <;> fin_cases i <;> decide +kernel
 accounted:=by cases a <;> fin_cases i <;> decide +kernel
def book (a:Bool):StageLedger r 0 (xs a) (marks a) where
 validMarks:=by cases a <;> decide +kernel
 price:=fun i=>DirectedEndpoints.fromSeg _
 legal:=by cases a <;> decide +kernel
 completed:=List.ofFn (entry a)
 aligned:=by cases a <;> decide +kernel
 centers:=(zs a).flatMap (fun v=>v.2.2)
 chronological:=by cases a <;> decide +kernel
 actual:=by cases a <;> decide +kernel
 respectsCuts:=by cases a <;> decide +kernel
 accounts:=by cases a <;> decide +kernel
 origin:=0
 originBounded:=by cases a <;> decide +kernel
def certify (a:Bool)(ss:List (Seg ℚ))(m:List Nat): Option (StageLedger r 0 ss m) :=
 if es:ss=xs a then if em:m=marks a then some (es ▸ em ▸ book a) else none else none
def view (a:Bool) : Decomposition ℚ :=
 (Decomposition.ofTowerStage? (tower a) 0 (certify a)).get (by cases a <;> decide +kernel)
theorem boundWindow (a:Bool):
 Decomposition.ofTowerStage? (tower a) 0 (certify a)=some (view a) ∧
 (view a).marks=marks a ∧ ForceWindow.ofDecomp? (view a) 8 22 none=some w := by
 refine ⟨(Option.some_get _).symm,?_,windowFromSteps a _ ?_⟩ <;> cases a <;> decide +kernel
end Q1Canonical
