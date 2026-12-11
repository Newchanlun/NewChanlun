import Layer
open TO43 Chan.Exec R2.TopCase Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Signal
def trace (n : Nat) : IO Unit := do
  let st := Engine.run (tape.take n)
  let tr := segmentTrace (cfg rC).seg (st.read (cfg rC).pen) (cfg rC).start
  let b := Policies.baseOf st
  let some l := Readout.atBase b 0 | throw (IO.userError "missing lower ledger")
  let some u := Readout.atBase b 1 | throw (IO.userError "missing upper ledger")
  let cnt := (tr.takeWhile (fun x => x.endedBy.isSome)).length
  if let some x := u.steps[7]? then
    let some w := l.marks[8]? | throw (IO.userError "missing projection")
    IO.println s!"n={n} uNetUp={decide (x.entry<x.exit)} substop={w} rawEnd={x.source.last+1} terminatedPrefix={cnt} base={b.items.length} high65closed={decide (65≤cnt)} uBottomClosed={decide (w≤cnt)}"
  else IO.println s!"n={n} no U; terminatedPrefix={cnt} base={b.items.length} high65closed={decide (65≤cnt)}"
def main : IO Unit := do
  for n in [1196,1855,1856,1864,1868,1952] ++ List.range' 2008 29 do trace n
