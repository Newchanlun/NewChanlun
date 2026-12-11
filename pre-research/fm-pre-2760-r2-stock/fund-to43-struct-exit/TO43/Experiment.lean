import TO43.Deal
namespace TO43
open ChanLab.Fin.FundPriceExit

structure Comparison where
  entry : Entry
  trigger : Frame
  prevPx : Int
  triggerOld : Bool
  exitFrame : Frame
  exit : Sale
  price : Receipt
  afterBuyBeforeExit : Nat
  posPoints : Bool
  maxBidAskSpread : Nat := 0

/-- 两个互斥的反事实账户：拷贝的是同一笔真实开仓账和同一路报价。
结构账户只认具名许可的正式三卖；对照账户委托先行固定为「在买入冻结的 GG 触价限卖」。 -/
def compare (xs : H) (authorization : Option StructPermit) : Option Comparison := Id.run do
  let mut state : EngineState := {}
  let mut entry : Option Entry := none
  let mut quotes : Array Quote := #[]
  let mut firstHit : Option (Frame × Int × Bool) := none
  let mut prev : Int := 0
  let mut posPoints := true
  for b in xs do
    let (s,f) := advance state b
    state := s
    posPoints := posPoints && decide (0 < b.lo ∧ b.lo = b.hi)
    match entry with
    | none => entry := buy? f
    | some e =>
      quotes := quotes.push f.quote
      if firstHit.isNone && 0 < b.lo && b.lo ≤ e.sig.gg then
        firstHit := some (f,prev,f.read.listed.contains e.sig.key)
      if let some sale := structural? authorization e f then
        if let some (hit,pr,old) := firstHit then
          let pricePermit : Permit := ⟨"sim:冻结GG价单/v1",e.pos.name,e.sig.gg,e.sig.gg⟩
          let risk := execute unitVenue e.pos (some pricePermit) quotes.toList
          return some ⟨e,hit,pr,old,f,sale,risk,quotes.size-1,posPoints,0⟩
        else return none
    prev := b.lo
  return none

def validCounter (v : Comparison) : Bool :=
  let e := v.entry
  let g : ℚ := e.sig.gg
  let p := e.pos.purchase.quote.px
  let q := v.exit.trade
  let x := q.quote.px
  let actualSales := v.price.sales.rows.filter (fun m => 0 < m.qty)
  v.posPoints && (e.n < v.trigger.n && v.trigger.n < v.exit.n) &&
    (e.sig.level == 1 && v.exit.sig.level == 1) && (0 < g && g < p && 0 < x && x < g) &&
    (e.pos.name == name && v.exit.permission.owner == name && v.price.position == e.pos) &&
    (e.pos.purchase.qty == 1 && e.pos.purchase.account.shares == 1 &&
      e.pos.purchase.account.bought == p && e.pos.purchase.account.cash == capital-p) &&
    (v.trigger.bar.lo == e.sig.gg && e.sig.gg < v.prevPx && v.trigger.read.sellKey.isNone) &&
    (v.price.touch == some (v.trigger.n-e.n-1)) &&
    (actualSales.map (fun m => (m.quote.px,m.qty)) == [(g,1)]) &&
    (v.price.sales.book.shares == 0 && v.price.sales.book.received == g && v.price.sales.book.fees == 0) &&
    (realized? v.price == some (p-g) && v.price.sales.book.cash == capital-p+g) &&
    (q.qty == 1 && q.quote == v.exitFrame.quote && v.exit.n == v.exitFrame.n &&
      q.account.shares == 0 && q.account.received == x && q.account.fees == 0 &&
      q.account.cash == capital-p+x && structLoss e v.exit == some (p-x) && p-g < p-x) &&
    (v.triggerOld && v.exitFrame.read.listed.contains e.sig.key) &&
    (v.exitFrame.read.sellKey == some v.exit.sig) &&
    (structural? none e v.exitFrame).isNone &&
    (structural? (some {structPermit with owner := "乙"}) e v.exitFrame).isNone

end TO43
