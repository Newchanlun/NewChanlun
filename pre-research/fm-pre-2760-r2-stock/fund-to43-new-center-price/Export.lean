import Extend
open TO43 NewExit
def main : IO Unit := do
  IO.println "n,original_bid_on_same_clock,extension_OHLC_and_bid,allocated_qty"
  for (b,i) in suffix.zipIdx do
    let n := fork+i+1
    let some good := tape[n-1]? | throw (IO.userError "原表无对应拍")
    IO.println s!"{n},{good.lo},{b.lo},1"
