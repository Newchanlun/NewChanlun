import Layer
def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "expected lo hi")
  let some lo := a.toNat? | throw (IO.userError "lo")
  let some hi := b.toNat? | throw (IO.userError "hi")
  unless 1196 ≤ lo && lo ≤ hi && hi ≤ 2461 do throw (IO.userError "range")
  Readout.scan lo hi
