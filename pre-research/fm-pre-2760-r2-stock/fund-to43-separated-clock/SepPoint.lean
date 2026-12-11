import SepClock
open TO43 Policies SepClock
def main : IO Unit := do
  let some e := entryAt tape 1196 | throw (IO.userError "无买")
  let some orig := fromBars (tape.take 1952) | throw (IO.userError "无对照")
  let some ref := pair? e orig | throw (IO.userError "对照未分离")
  for p in ([19000,18751] : List Int) do
    let xs := tape.take 1951 ++ [pt p]
    let some d := fromBars xs | throw (IO.userError "无分解")
    let some oz := pair? e d | throw (IO.userError "无资格")
    let some m := release e (some ⟨e.pos.name,.formed⟩) xs | throw (IO.userError "无成交")
    let skip := !NewExit.noLeap 19000 22152 (xs.drop 1196)
    unless oz == ref && xs.all (fun b => b.lo == b.hi) && xs.length == 1952 &&
      m.signed.quote.px == p && m.state.book.shares == 0 && m.state.returned == 1 &&
      skip == (p < 19000) do throw (IO.userError "对照身份、价格或跳穿不符")
    IO.println s!"全单点；1951 拍相同，第 1952 拍首次真分离且原两完整枢相等，实卖 1 @ {p}；跨 GG 跳价={skip}。"
