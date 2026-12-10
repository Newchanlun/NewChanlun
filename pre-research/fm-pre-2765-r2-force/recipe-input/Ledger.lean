import Fixture
import Mathlib.Tactic.FinCases
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order Chan.Defs.Signal
open Chan.Proofs.CanonicalTower
namespace Q1
def z (i j:Nat) (h:(window? xs i j).isSome) := (window? xs i j).get h
def blocksZ (a:Bool) : List (Nat × Nat × List (Center ℚ)) :=
 let one:=z 0 9 (by decide +kernel)
 let two:=z 9 14 (by decide +kernel)
 if a then [(0,9,[one]),(9,14,[two]),(14,23,[z 14 23 (by decide +kernel)])]
 else [(0,9,[one]),(9,18,[two,z 14 18 (by decide +kernel)]),(18,23,[z 18 23 (by decide +kernel)])]
def entry (a:Bool) (i:Fin 3) : Finished xs where
 first:=((blocksZ a)[i.val]'(by cases a <;> exact i.isLt)).1
 stop:=((blocksZ a)[i.val]'(by cases a <;> exact i.isLt)).2.1
 centers:=((blocksZ a)[i.val]'(by cases a <;> exact i.isLt)).2.2
 bounded:=by cases a <;> fin_cases i <;> decide +kernel
 inside:=by cases a <;> fin_cases i <;> decide +kernel
 ordered:=by cases a <;> fin_cases i <;> decide +kernel
 accounted:=by cases a <;> fin_cases i <;> decide +kernel
def book (a:Bool) : StageLedger r 0 xs (marks a) where
 validMarks:=by cases a <;> decide +kernel
 price:=fun i=>DirectedEndpoints.fromSeg xs[i.val]
 legal:=by cases a <;> decide +kernel
 completed:=List.ofFn (entry a)
 aligned:=by cases a <;> decide +kernel
 centers:=(blocksZ a).flatMap (fun v=>v.2.2)
 chronological:=by cases a <;> decide +kernel
 actual:=by cases a <;> decide +kernel
 respectsCuts:=by cases a <;> decide +kernel
 accounts:=by cases a <;> decide +kernel
 origin:=0
 originBounded:=by decide +kernel
def certify (a:Bool) (ss:List (Seg ℚ)) (m:List Nat) : Option (StageLedger r 0 ss m) :=
 if es:ss=xs then if em:m=marks a then some (es ▸ em ▸ book a) else none else none
def view (a:Bool) : Decomposition ℚ :=
 (Decomposition.ofTowerStage? (tw a) 0 (certify a)).get (by cases a <;> decide +kernel)
def coarsened (d:Decomposition ℚ) : List (Seg ℚ) :=
 (d.marks.zip d.marks.tail).filterMap fun ij=>BlockRule.coarsen d.steps ij.1 ij.2 .firstSegment
theorem actual (a:Bool) :
 Decomposition.ofTowerStage? (tw a) 0 (certify a)=some (view a) ∧
 (view a).steps=xs ∧ (view a).marks=marks a ∧
 ((tw a).stages?.map fun v=>v.2.items)=some (coarsened (view a)) := by
 constructor
 · exact (Option.some_get _).symm
 · cases a <;> decide +kernel
end Q1
