import PointPath
open PointPath TO43 Policies SepClock Chan.Defs.Signal

/-- 原机逐拍推进；无条件窗口空用 needs_formed 排除，有窗时重读 pair?。 -/
def scan (e : Entry) (after last : Nat) : IO Unit := do
  let mut start := after
  let mut ordinary := 0
  while start < last do
    let count := min 40 (last-start)
    let rows := chunk PointPath.stem e start count
    unless rows.size == count do throw (IO.userError "漏拍")
    for (r,j) in rows.toList.zipIdx do
      unless r.n == start+j+1 && r.bits.available do throw (IO.userError "缺帧")
      if r.bits.next.isSome then
        ordinary := ordinary+1
        let some d := fromBars (PointPath.stem.take r.n) | throw (IO.userError "无分解")
        if let some (_,z) := pair? e d then
          throw (IO.userError s!"提前许可：{r.n}，报价 {r.bar.lo}，窗 [{z.start},{z.stop})")
    IO.println s!"{start+1}..{start+count}: 无真分离许可；至此有无条件后窗的拍数={ordinary}"
    (←IO.getStdout).flush
    start := start+count

def main (args : List String) : IO Unit := do
  let some e := entryAt PointPath.stem 1196 | throw (IO.userError "无买")
  scan e (if args.contains "--full" then 1196 else 1603) PointPath.stem.length
