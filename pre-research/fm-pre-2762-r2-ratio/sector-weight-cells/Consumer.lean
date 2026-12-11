import Readout
open ChanLab.Fin.Xidx WeightCells
def main (args : List String) : IO Unit := do
  if args == ["raw"] then
    for ((p,q),t) in ((P .a).zip (Q .a)).zipIdx do IO.println s!"{t}\t{p}\t{q}"
    return
  let [mode,file] := args | throw (IO.userError "raw | cells <n d TSV> | details <n d TSV>")
  for ln in (← IO.FS.readFile file).splitOn "\n" do
    if ln.isEmpty then continue
    let [n,d] := ln.splitOn "\t" | throw (IO.userError s!"bad row {ln}")
    let some a := n.toNat? | throw (IO.userError n)
    let some b := d.toNat? | throw (IO.userError d)
    unless 0 < a && a < b do throw (IO.userError "expected interior weight")
    let w : ℚ := (a:ℚ) / b
    let out ← if mode == "details" then pure (detailed w) else if mode == "cells" then pure (official w)
      else throw (IO.userError "unknown mode")
    IO.println s!"{w}\t{out}"
