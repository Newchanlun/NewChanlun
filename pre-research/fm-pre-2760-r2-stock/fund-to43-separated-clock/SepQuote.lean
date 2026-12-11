import SepClock
open SepClock TO43 Policies Chan.Defs.Order

def main (args : List String) : IO Unit := do
  if args == ["--csv"] then
    IO.println "n,low,high,route"
    for (b,i) in ((tape.drop 1938).take 14).zipIdx do
      IO.println s!"{1939+i},{b.lo},{b.hi},original"
    for (b,i) in (stem.drop 1938).zipIdx do
      IO.println s!"{1939+i},{b.lo},{b.hi},common"
    for (s,b) in [("up",upperBar),("down",lowerBar)] do IO.println s!"1982,{b.lo},{b.hi},{s}"
    return
  let [a,b] := args | throw (IO.userError "用法：SepQuote.lean <低/公布买价> <高> 或 --csv")
  let some p := a.toInt? | throw (IO.userError "低价需为整数")
  let some q := b.toInt? | throw (IO.userError "高价需为整数")
  unless 0 < p do throw (IO.userError "买价须为正")
  if h : p ≤ q then
    let history := market ⟨p,q,h⟩
    let some e := entryAt history 1196 | throw (IO.userError "无实买")
    let some d := fromBars history | throw (IO.userError "无本层分解")
    let unconditional := (Policies.read e d).next
    match pair? e d with
    | none => IO.println s!"拍 {history.length}，无条件首窗={unconditional}，几何许可未触发，无卖账。"
    | some (o,z) =>
      let some s := release e (some ⟨e.pos.name,.formed⟩) history | throw (IO.userError "无原许可交割")
      IO.println s!"拍 {history.length}，无条件首窗={unconditional}，首个合格窗=[{z.start},{z.stop})，新 DD={z.zZone.hull.lo}，旧 GG={o.zZone.hull.hi}；卖 {s.state.returned} @ {s.signed.quote.px}；末现金 {s.state.book.cash}，余股 {s.state.book.shares}。"
  else throw (IO.userError "高价不能低于买价")
