import ChanTest.Step4Witnesses
import ChanTest.ClosedFixtures
open Chan.Defs.Base Chan.Defs.Alt FM33.Table2474 FM33.Combo.Variants FM33.ComboGate FM33.Step4
namespace FM33.Audit4
def v := FM33.Step4.Witnesses.vv16
def points : List Int := [0,1,2,3,4,5,6,8,10,12,14,16]
def inspect (xs : List Int) := Id.run do
  if !(xs.zip xs.tail).all (fun (a,b) => a != b) then return false
  let ps := FM33.Eval.fromDir .up xs
  if !FM33.Eval.loyal xs ps then return false
  let r : SegRow := (6,13,some .noGap)
  return decide (¬ RawSegValid ps r) &&
    [runC4 ps 0,runC7 ps 0,projRows (traceD1 ps 0),projRows (traceD2 ps 0)].all
      (fun rs => decide (r ∈ rs))
def run : IO Unit := do
  for rank in [2:13] do
    let mut tested := 0
    let mut hit := 0
    let mut witness : List Int := []
    for mask in [:2048] do
      let ts := ((points.take 11).zipIdx.filter fun (_,j) => mask.testBit j).map Prod.fst
      if ts.length+1 == rank then
        let xs := v.map fun x => Int.ofNat (ts.countP fun t => t<x)
        tested := tested+1
        if inspect xs then
          if hit==0 then witness:=xs
          hit:=hit+1
    IO.println s!"{rank} {tested} {hit} {witness}"
end FM33.Audit4
def main := FM33.Audit4.run
