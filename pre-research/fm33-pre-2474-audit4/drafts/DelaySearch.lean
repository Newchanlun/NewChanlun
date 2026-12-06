import ChanTest.Step4Witnesses
import ChanTest.ClosedFixtures
open Chan.Defs.Alt Chan.Defs.Base FM33.Step4.Witnesses FM33.ComboGate FM33.Table2474
namespace FM33.Audit4
def search (left : Nat) (v : List Int) (up : Bool) : Option (List Int) :=
  match left with
  | 0 =>
    let ps := FM33.Eval.fromDir .up v
    if (FM33.Absorb.confirmedRows (traceGateNext ps 0)).length ≥ 2 then some v else none
  | n+1 => ([-1,0,3,5,7,10,13,15,17] : List Int).findSome? fun x =>
    let last := v.getLast!
    if (if up then x > last else x < last) then search n (v++[x]) (!up) else none
def probe : IO Unit := do
  for j in [1:7] do
    if let some v := search j vv13 false then
      let p := FM33.Eval.fromDir .up v
      IO.println s!"{v}"
      for k in [13:p.length+1] do
        let xs := p.take k
        IO.println s!"{k} C7={(runC7 xs 0).map (fun r => (r.1,r.2.1,r.2.2.isSome))} Next={(runGateNext xs 0).map (fun r => (r.1,r.2.1,r.2.2.isSome))}"
      return
end FM33.Audit4
def main : IO Unit := FM33.Audit4.probe
