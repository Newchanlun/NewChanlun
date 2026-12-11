import BranchProof
open NewExit Policies TO43 Chan.Defs Chan.Defs.Order Chan.Defs.Signal ChanLab.Fin.FundPriceExit FundFills

def ck (b : Bool) (msg : String) : IO Unit := unless b do throw (IO.userError msg)

def geometry (d : Decomposition Int) (e : Entry) (i j : Nat) : IO Unit := do
  let some old := d.ledger.centers.find? (fun z => X46.key z == e.sig.key) | throw (IO.userError "旧枢不在本前缀")
  let some u := d.ledger.centers.find? (fun z => z.start == i && z.stop == j) | throw (IO.userError "新枢不在本前缀")
  ck (old.zZone.hull.hi == e.sig.gg && old.stop ≤ u.start) "窗口身份不符"
  IO.println s!"  原账 marks={d.marks}，旧枢 [{old.start},{old.stop}) 冻结 GG={e.sig.gg}；新枢 [{i},{j}) 核=[{u.core.lo},{u.core.hi}]，DD={u.zZone.hull.lo}、GG={u.zZone.hull.hi}，覆盖源末={u.cover.getLast?.map (·.source.last)}（零基）。"

def runOne (tag : String) (xs : H) (e : Entry) (last firstN touchN : Nat) (expected : Int) : IO Unit := do
  let rows := chunk xs e fork (last-fork)
  ck (rows.size == last-fork && rows.toList.zipIdx.all (fun (r,i) =>
    r.n == fork+i+1 && xs[r.n-1]?.map (·.lo) == some r.bar.lo && r.bits.available)) "时钟/报价/同层分解不符"
  let some (f,m) := earliest e ⟨e.pos.name,.formed⟩ rows | throw (IO.userError "没有实际新枢许可")
  ck (f.n == firstN && f.bar.lo == expected && f.bits.oldListed && f.bits.oldBuy) "首次实际读数不符"
  ck (rows.toList.all (fun r => r.n ≥ f.n || (!r.bits.next.isSome && !(allows .either r.bits)))) "有更早许可"
  let some loc := f.bits.next | throw (IO.userError "无新枢")
  let some st := settleAt e (some ⟨e.pos.name,.formed⟩) f | throw (IO.userError "没有实际提交订单")
  let sold := st.state.book
  let p := e.pos.purchase.quote.px
  let g : ℚ := e.sig.gg
  ck (st.signed == m && sold == m.account && sold.shares == 0 && sold.qtySold == 1 &&
    sold.received == f.bar.lo && sold.fees == 0 && st.state.returned == 1 && st.state.live.isNone &&
    sold.cash == capital-p+sold.received) "原 settle 没有同价卖清"
  ck ((settleAt e none f).isNone && (settleAt e (some ⟨"乙",.formed⟩) f).isNone) "权限未封闭"
  let some (both,bm) := earliest e ⟨e.pos.name,.either⟩ rows | throw (IO.userError "并集未成交")
  ck (both.n == f.n && bm == m && f.bits.first.isNone && f.bits.second.isNone && f.bits.third.isNone)
    "同路并集有区别"
  let some d := fromBars (xs.take f.n) | throw (IO.userError "原 K 入口无层")
  let via := Policies.read e d
  ck (via == f.bits) "快速与直接原接口读数不等"
  let qts := (xs.drop e.n).map (fun b => (⟨(b.lo:ℚ),1⟩:Quote))
  let stop := execute unitVenue e.pos (some ⟨"sim:冻结GG价单/v1",e.pos.name,g,g⟩) qts
  let some j := stop.touch | throw (IO.userError "价单未触")
  let some t := xs[e.n+j]? | throw (IO.userError "时标超界")
  let priced := settle unitVenue {stateFor e with live := some ⟨.sell,e.pos.purchase.account.shares,g⟩} (t.lo:ℚ) 1
  let actual := stop.sales.rows.filter (fun h => 0 < h.qty)
  ck (e.n+j+1 == touchN && t.lo == e.sig.gg && priced.book == stop.sales.book &&
    priced.live.isNone && priced.returned == 1 && priced.book.received == g && priced.book.shares == 0 &&
    actual.map (fun h => (h.quote.px,h.qty)) == [(g,1)] && realized? stop == some (p-g)) "首触未按GG整仓实际成交"
  IO.println s!"{tag}：首个新枢/并集拍={f.n}，当拍原 settle 实卖 {st.state.returned} 股 @{f.bar.lo}，毛回款={sold.received}，现金={sold.cash}，余股={sold.shares}，有符号毛亏={p-sold.received}，界={p-g}。"
  geometry d e loc.1 loc.2
  IO.println s!"  GG 首触={e.n+j+1}，前拍={xs[e.n+j-1]?.map (·.lo)}，点K={t.lo}，价单原 settle 回款={priced.book.received}，余股={priced.book.shares}，现金={priced.book.cash}。"

def main (args : List String) : IO Unit := do
  let some e := entryAt tape 1196 | throw (IO.userError "原带无实买")
  let some b := entryAt lower 1196 | throw (IO.userError "另一延拓无实买")
  ck (e.sig == b.sig && e.n == b.n && e.pos == b.pos && e.n == 1196 && e.sig.gg == 19000 &&
    e.pos.name == TO43.name && e.pos.purchase.qty == 1 && e.pos.purchase.quote.px == 22152 &&
    e.pos.purchase.account.cash == 37848) "两单不是同一入场账"
  IO.println s!"共用前{fork}拍；同一买账 {e.pos.name} 第{e.n}拍 1@{e.pos.purchase.quote.px}，现金={e.pos.purchase.account.cash}，原枢=[{e.sig.key.a},{e.sig.key.b})。"
  if args.contains "--full" then
    let prior := chunk tape e e.n (fork-e.n)
    ck (prior.size == fork-e.n && prior.toList.all (fun f => f.bits.available && !(allows .either f.bits)))
      "共同前缀已有许可"
    IO.println "共同前缀实买后无新枢或任一正式卖点，已从头扫描。"
  else
    IO.println "共同前缀 1197..1938 无新枢及正式卖点：复用 c4632507 逐拍回执；same_prefix 保证两延拓沿用同一观察。"
  runOne "原带" tape e 1952 1952 2203 26386
  runOne "下降延拓" lower b 2030 2030 1964 14110
