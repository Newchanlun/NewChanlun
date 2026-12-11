import ChanLabTools.TernaryIO

open Lean Chan.Defs.Base

def main (args : List String) : IO Unit := do
  let tie := if args.head? == some "--late" then PenTiePolicy.preferLater else .preferEarlier
  let args := if tie == .preferLater then args.drop 1 else args
  let [path] := args | throw (IO.userError "用法：Read.lean [--late] 原始区间窗.json")
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let bars ← IO.ofExcept (TernaryIO.input json)
  IO.println (TernaryIO.report tie bars).compress
