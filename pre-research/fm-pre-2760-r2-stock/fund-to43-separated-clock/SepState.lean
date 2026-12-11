import SepClock
open SepClock TO43 Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order
def main : IO Unit := do
  for (n,h,lo,hi,u) in ([ (1951,tape.take 1951,26470,26470,true),
       (1981,stem,26470,26470,true),(1982,market upperBar,19249,19249,false),
       (1982,market lowerBar,18751,19000,false) ] : List (Nat × H × Int × Int × Bool)) do
    let k := (Engine.run h).fractal.kline
    let some b := k.pending | throw (IO.userError "没有末根")
    let some q := h.getLast? | throw (IO.userError "缺原K")
    unless k.count == n && (k.dir == .up) == u && b.range.lo == lo && b.range.hi == hi do
      throw (IO.userError "包含处理不符")
    IO.println s!"{n} 拍：原K [{q.lo},{q.hi}]，末根 [{lo},{hi}]，方向{if u then "上" else "下"}，已落定合并K数 {k.doneRev.length}。"
