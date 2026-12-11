import SepClock
open SepClock TO43 Policies Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order Chan.Defs.Signal ChanLab.Fin.FundPriceExit FundFills

def must (ok : Bool) (err : String) : IO Unit := unless ok do throw (IO.userError err)

def authenticated (e : Entry) (h : H) : IO (Center Int × Center Int) := do
  let some d := fromBars h | throw (IO.userError "本拍无默认分解")
  let some (o,z) := pair? e d | throw (IO.userError "本拍无真实 separatedUp 在册")
  must (o.start == 0 && o.stop == 4 && o.zZone.hull.hi == e.sig.gg && o.zZone.hull.hi == 19000 &&
    z.start == 5 && z.stop == 8 && o.stop ≤ z.start && z.zZone.hull.lo == 20000 &&
    z.zZone.hull.hi == 33000 && z.core.lo == 26000 && z.core.hi == 30000 &&
    d.depth == 1 && (Policies.read e d).next == some (5,8) &&
    Center.window? d.steps z.start z.stop == some z && Center.window? d.steps o.start o.stop == some o &&
    z.zSegs.length == 2) "窗口或身份不符"
  return (o,z)

def checkSale (label : String) (e : Entry) (h : H) (want : Int) (ref : Center Int × Center Int) : IO Unit := do
  let some actualEntry := entryAt h 1196 | throw (IO.userError "没有本路实买")
  must (actualEntry.pos == e.pos && actualEntry.sig == e.sig && actualEntry.n == e.n) "跨账"
  let pair ← authenticated actualEntry h
  must (pair == ref) "整个前后枢（包括所有源段）不相等"
  let some a := release actualEntry (some ⟨actualEntry.pos.name,.formed⟩) h | throw (IO.userError "具名许可未实际成交")
  let b := a.state.book
  must (a.signed.quote.px == want && a.signed.quote.depth == 1 && a.signed.qty == 1 &&
    a.signed.account == b && a.state.returned == 1 && a.state.live.isNone && b.shares == 0 &&
    b.received == want && b.fees == 0 && b.cash == (37848:ℚ)+want &&
    (h.getLast?.map (·.lo)) == some want) "销售资金或股数不符"
  IO.println s!"{label}：首次在册拍 {h.length}；与原带两个完整 Center 相等；当拍全卖 {a.state.returned} @ {want}，毛回款 {b.received}，末现金 {b.cash}，余股 {b.shares}，有符号毛亏 {actualEntry.pos.purchase.account.bought-b.received}。"

def main (args : List String) : IO Unit := do
  let some e := entryAt tape 1196 | throw (IO.userError "买入缺失")
  must (e.pos.name == TO43.name && e.n == 1196 && e.sig.level == 1 && e.sig.gg == 19000 &&
    e.pos.purchase.quote.px == 22152 && e.pos.purchase.qty == 1 && e.pos.purchase.account.cash == 37848) "买入不符"
  IO.println s!"{e.pos.name}：本金 60000，拍 {e.n}，买 1 @ {e.pos.purchase.quote.px}，现金 {e.pos.purchase.account.cash}，冻结 GG={e.sig.gg}。"
  if args.contains "--full" then
    let rows := chunk tape e e.n (1951-e.n)
    must (rows.size == 755 && rows.toList.zipIdx.all (fun (r,j) => r.n == 1197+j && r.bits.available && r.bits.next.isNone)) "共同过去已有窗口"
    IO.println "1197..1951：逐拍无无条件新枢，因而也无符合几何条件的新枢。"
  else IO.println "1197..1951：复用 c4632507/70bae169 已审逐拍排除；--full 可重算共同过去。"
  let rows := chunk stem e 1951 30
  must (rows.size == 30 && rows.toList.zipIdx.all (fun (r,j) =>
    r.n == 1952+j && r.bits.available && r.bits.oldListed && r.bits.next.isNone &&
    r.bar.hi == 26470 && r.bar.lo == 26470-249*((j+1:Nat):Int))) "桥上已有窗口或源拍不符"
  IO.println "1952..1981：30 拍原枢在册，无无条件新枢；末两拍可成交价 19249、19000；每拍一股，未越过 GG。"
  let ref ← authenticated e (tape.take 1952)
  let z := ref.2
  for s in z.cover do
    let src := (tape.drop s.source.first).take (s.source.last+1-s.source.first)
    let values := src.map (·.lo)
    must (src.length == s.source.last+1-s.source.first && src.all (fun b =>
      b.lo == b.hi && s.range.lo ≤ b.lo && b.lo ≤ s.range.hi) &&
      values.min? == some s.range.lo && values.max? == some s.range.hi && s.source.last < 1939)
      "源域不符"
    let role := if z.zSegs.contains s then "Z" else "非Z"
    IO.println s!"{role} 源拍 {s.source.first+1}..{s.source.last+1}，原K极值 [{s.range.lo},{s.range.hi}]，末源报价 {values.getLast?}。"
  checkSale "原带对照" e (tape.take 1952) 26386 ref
  checkSale "上支" e (market upperBar) 19249 ref
  checkSale "下支" e (market lowerBar) 18751 ref
  let risk := priceDesk e (market lowerBar)
  let executed := risk.sales.rows.filter (fun m => 0 < m.qty)
  let s := settle unitVenue {NewExit.stateFor e with live := some ⟨.sell,e.pos.purchase.account.shares,e.sig.gg⟩}
    e.sig.gg 1
  must (risk.position == e.pos && risk.touch == some 784 && executed.map (fun m => (m.quote.px,m.qty)) == [(19000,1)] &&
    s.book == risk.sales.book && s.returned == 1 && s.book.shares == 0 && s.book.cash == 56848 &&
    s.book.fees == 0 && realized? risk == some 3152) "首触价单无全量交割"
  IO.println "两支共同首触拍 1981：独立授权价单实卖 1 @ 19000，末现金 56848，余股 0，毛亏 3152。"
