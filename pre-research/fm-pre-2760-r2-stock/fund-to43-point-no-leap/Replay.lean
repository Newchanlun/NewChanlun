import PointPath
open PointPath TO43 Policies SepClock Chan.Defs Chan.Defs.Order Chan.Defs.Center Chan.Defs.Signal
open ChanLab.Fin.FundPriceExit FundFills

def check (truth : Bool) (msg : String) : IO Unit :=
  unless truth do throw (IO.userError msg)

def entryOld (e : Entry) (h : H) : IO (Center Int) := do
  let some d := fromBars (h.take e.n) | throw (IO.userError "缺原三买分解")
  let some o := d.recent d.origin e.sig.cut | throw (IO.userError "缺买枢")
  check (isThirdBuy d e.sig.cut && X46.key o == e.sig.key && e.sig.cut == 5 &&
    o.start == 0 && o.stop == 4 && o.zZone.hull.hi == e.sig.gg) "买枢全键或正式三买不符"
  return o

def saleOn (h : H) (q : Int) (original : Entry) : IO (Center Int × Center Int) := do
  let some e := entryAt h 1196 | throw (IO.userError "缺实买")
  check (e.pos == original.pos && e.sig == original.sig && e.n == 1196 && e.pos.name == TO43.name &&
    e.sig.gg == 19000 && e.sig.level == 1 && e.pos.purchase.qty == 1 &&
    e.pos.purchase.quote.px == 22152 && e.pos.purchase.account.cash == 37848 &&
    e.pos.purchase.account.shares == 1 && e.pos.purchase.account.received == 0) "入场账不符"
  let bought ← entryOld e h
  let some d := fromBars h | throw (IO.userError "缺分解")
  let some (o,z) := pair? e d | throw (IO.userError "无具名合格后枢")
  check (d.depth == 1 && d.origin == 0 && o == bought &&
    Center.window? d.steps o.start o.stop == some o && Center.window? d.steps z.start z.stop == some z &&
    d.ledger.centers.filter (qualifies o) == [z] &&
    (Policies.read e d).next == some (5,8) && z.start == 5 && z.stop == 8 &&
    relPos o.zZone z.zZone == .separatedUp && z.core.lo == 28000 && z.core.hi == 33000 &&
    z.zZone.hull.lo == 20000 && z.zZone.hull.hi == 33000 &&
    z.cover.map (fun s => s.dir == .up) == [true,false,false] && z.zSegs == [z.a]) "源枢、相对位置或段向不符"
  for (s,w) in z.cover.zip ([(1267,1519,20000,33000),(1519,1687,28000,42000),
      (1687,2006,18750,46000)] : List (Nat × Nat × Int × Int)) do
    let span := (h.drop s.source.first).take (s.source.last+1-s.source.first)
    let quotes := span.map (·.lo)
    check (s.source.first+1 == w.1 && s.source.last+1 == w.2.1 &&
      span.length == w.2.1+1-w.1 && span.all (fun b => 0 < b.lo && b.lo == b.hi) &&
      quotes.min? == some w.2.2.1 && quotes.max? == some w.2.2.2 &&
      s.range.lo == w.2.2.1 && s.range.hi == w.2.2.2) "源拍极值不符"
  let some m := release e (some ⟨e.pos.name,.formed⟩) h | throw (IO.userError "原订单未成")
  let b := m.state.book
  check (h.length == 2007 && (h.getLast?.map (·.lo)) == some q &&
    m.signed.quote == Frame.quote ⟨h.length,pt q,{}⟩ && m.signed.quote.depth == 1 &&
    m.signed.qty == 1 && m.signed.account == b && m.state.returned == 1 && m.state.live.isNone &&
    b.fees == 0 && b.shares == 0 && b.received == q && b.cash == (37848:ℚ)+q) "交割不符"
  IO.println s!"{e.pos.name} 2007 拍，唯一后枢 [{z.start},{z.stop})，核 [{z.core.lo},{z.core.hi}]，DD/GG={z.zZone.hull.lo}/{z.zZone.hull.hi}；实卖 {m.signed.qty} @ {q}，毛回款 {b.received}，现金 {b.cash}，余股 {b.shares}，毛亏 {e.pos.purchase.account.bought-b.received}。"
  return (o,z)

def main : IO Unit := do
  let some e := entryAt tape 1196 | throw (IO.userError "原买缺失")
  IO.println s!"原买 {e.pos.name} 第 {e.n} 拍 {e.pos.purchase.qty} @ {e.pos.purchase.quote.px}，现金 {e.pos.purchase.account.cash}，GG={e.sig.gg}。"
  for n in [2005,2006] do
    let h := PointPath.stem.take n
    let some d := fromBars h | throw (IO.userError "缺当拍分解")
    let bits := Policies.read e d
    let some s := d.steps[7]? | throw (IO.userError "缺第三候选源段")
    check (bits.oldListed && bits.next.isNone && (pair? e d).isNone && s.source.last+1 == 1931 &&
      s.range.lo == 35880 && (release e (some ⟨e.pos.name,.formed⟩) h).isNone) "触价或底拍已有资格"
    IO.println s!"{n} 拍 {h.getLast?.map (·.lo)}，旧枢在册，候选第三段末源拍 {s.source.last+1}，下沿 {s.range.lo}，无后窗。"
  let low ← saleOn (path 18751) 18751 e
  let high ← saleOn (path 19249) 19249 e
  check (low == high) "两支并非同一对完整 Center"
  for s in low.2.cover do
    IO.println s!"{if low.2.zSegs.contains s then "Z" else "非Z"} 原拍 {s.source.first+1}..{s.source.last+1} 原点价域 [{s.range.lo},{s.range.hi}]"
  let risk := priceDesk e (path 18751)
  let fills := risk.sales.rows.filter (fun m => 0 < m.qty)
  let pay := settle unitVenue {NewExit.stateFor e with live := some ⟨.sell,1,e.sig.gg⟩} e.sig.gg 1
  check (risk.position == e.pos && risk.touch == some 808 && fills.map (fun m =>
    (m.qty,m.quote.px,m.quote.depth)) == [(1,19000,1)] && pay.book == risk.sales.book &&
    pay.returned == 1 && pay.book.shares == 0 && pay.book.received == 19000 &&
    pay.book.fees == 0 && pay.book.cash == 56848 && realized? risk == some 3152) "首触价单交割不符"
  IO.println "同一买账另行授权的首触价单：第 2005 拍卖 1 @ 19000，余股 0、回款 19000、现金 56848、毛亏 3152。"
  let h := path 18749
  let some d := fromBars h | throw (IO.userError "反控缺分解")
  check ((Policies.read e d).oldListed && (pair? e d).isNone &&
    (release e (some ⟨e.pos.name,.formed⟩) h).isNone) "反控不符"
  IO.println "反控 2007 拍继续降至 18749，旧枢仍在册，无合格后枢、无结构成交。"
