import Chan.Defs.Base.Instance
open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base

namespace Exhaustive
def alphabet : List (Bar Int) :=
  [(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)].map fun (a,b) => ⟨a,max a b,le_max_left _ _⟩
def words : Nat → List (List (Bar Int))
  | 0 => [[]]
  | n+1 => (words n).flatMap fun w => alphabet.map (· :: w)
def runs (bars : List (MergedBar Int)) (r : PenRule) (t : PenTiePolicy) : Nat × Bool :=
  let fs := scanLocalFractals bars
  let edge := fun a b => decide (ValidPenPair r bars a b)
  let s := fs.foldl (penPivots.stepPivots edge) []
  let init := (s.head?.map fun c => (c.first.1 :: c.first.2).reverse).getD []
  let budget := 2*fs.length^2+1
  let rec walk : Nat → List (LocalFractal Int) → Nat
    | 0, _ => 0
    | n+1, xs => match penPivots.penRepair t edge fs none xs with
      | none => 0
      | some ys => walk n ys + 1
  (walk budget init, (penPivots.penRepair t edge fs none (penPivots r bars t)).isNone)
def report : IO Unit := do
  for n in [:7] do
    let mut count := 0
    let mut fails := 0
    let mut most := 0
    let mut changed := 0
    let mut freeCount := 0
    let mut freeMax := 0
    let mut freeChanged := 0
    for w in words n do
      let bs := w.zipIdx.map fun (b,i) => MergedBar.singleton b i
      let free := (bs.zip bs.tail).all fun (a,b) => !decide (hasInclusion a.range b.range)
      for r in [oldPenRule,newPenRule,sixBarPenRule,disjointFractalPenRule newPenRule] do
        for t in [PenTiePolicy.preferEarlier,.preferLater] do
          let (k,ok) := runs bs r t
          count := count+1
          if !ok then fails := fails+1
          if k>0 then changed := changed+1
          most := max most k
          if free then
            freeCount := freeCount + 1
            freeMax := max freeMax k
            if k>0 then freeChanged := freeChanged+1
    IO.println s!"{n} {count} {fails} {most} {changed} {freeCount} {freeMax} {freeChanged}"
end Exhaustive
def main := Exhaustive.report
