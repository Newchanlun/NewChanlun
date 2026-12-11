import Tagged
import Readout
open WeightCells
def main (args : List String) : IO Unit := do
  let [ns,ds] := args | throw (IO.userError "expected numerator denominator")
  let some n := ns.toNat? | throw (IO.userError ns)
  let some d := ds.toNat? | throw (IO.userError ds)
  unless 0 < n && n < d do throw (IO.userError "expected interior weight")
  let w : ℚ := (n:ℚ)/d
  let logged := observedPair (parseGeneric ((tape w).zipIdx.map (fun (v,i) => tag v i)))
  unless logged == official w do throw (IO.userError s!"tagged/official disagreement at {w}")
  IO.println s!"{w}\t{logged}"
