import Policies
open Policies TO43 Chan.Defs Chan.Defs.Level Chan.Defs.Signal
def describe (d : Decomposition Int) (e : Entry) : IO Unit := do
  let r := read e d
  IO.println s!"  marks={d.marks} 原买={r.oldBuy} 后枢={r.next} 一二三={r.first}/{r.second}/{r.third} C5a={r.c5pos}/{r.c5upper}"
  for z in d.ledger.centers do
    IO.println s!"  枢 [{z.start},{z.stop}) 核 [{z.core.lo},{z.core.hi}] GG={z.zZone.hull.hi} DD={z.zZone.hull.lo}"
  for b in d.ledger.completed do
    IO.println s!"  完成块 [{b.first},{b.stop}) 枢数={b.centers.length}"
def main (args : List String) : IO Unit := do
  let some e := entryAt tape 1196 | throw (IO.userError "原买单缺失")
  for arg in args do
    let some n := arg.toNat? | throw (IO.userError "输入 1 基拍号")
    unless 0 < n && n ≤ tape.length do throw (IO.userError "拍号越界")
    let h := tape.take n
    let some d := fromBars h | throw (IO.userError "层读数缺失")
    IO.println s!"拍{n} 报价={h.getLast?.map (·.lo)}"
    describe d e
