import Extend
open TO43 Policies NewExit Chan.Defs Chan.Defs.Signal
def brief (d : Decomposition Int) : IO Unit := do
  IO.println s!"深度={d.depth}, marks={d.marks}"
  for z in d.ledger.centers do
    IO.println s!"[{z.start},{z.stop}) 核=[{z.core.lo},{z.core.hi}] DD={z.zZone.hull.lo} GG={z.zZone.hull.hi}"
    for s in z.cover do
      IO.println s!"  原始索引 [{s.source.first},{s.source.last}] 段域 [{s.range.lo},{s.range.hi}]"
def main (args : List String) : IO Unit := do
  let some route := args.head? | throw (IO.userError "指定 good 或 lower")
  let xs := if route == "lower" then lower else tape
  for arg in args.drop 1 do
    let some n := arg.toNat? | throw (IO.userError "输入拍号")
    unless 1 ≤ n && n ≤ xs.length do throw (IO.userError "越界")
    let h := xs.take n
    let some d := fromBars h | throw (IO.userError "无读数")
    IO.println s!"{route} 第{n}拍 报{h.getLast?.map (·.lo)}"
    brief d
