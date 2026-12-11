import Identity
namespace Switch
open Joint FundFills
-- 旧配对债已结、每重一股；本拍 prepare 已在原证券发出按现价卖一股的真实委托。
structure Offer (r : Permit) (p : Quotes) (v : Lane) : Prop where
  name : v.now.name=r.src
  job : v.now.job=.sellOld r
  pending : v.pending=some r
  first : v.now.state.first=.sell
  opened : v.now.state.opened=0
  shares : v.now.state.book.shares=1
  funds : 0≤v.now.state.book.cash
  live : v.now.state.live=some ⟨.sell,1,p r.src⟩

def nextTickets (q : Nat) (p n : Quotes) (d : Liquidity) (x : Pair Lane) : Pair Lane :=
  ⟨prepare q n (execute p d x.fast),prepare q n (execute p (consume p d x.fast) x.slow)⟩
def fullTrace (q : Nat) (p n : Quotes) (d e : Liquidity) (x : Pair Lane) :=
  counts p d x.fast x.slow=(1,1) ∧
  let y:=nextTickets q p n d x
  counts n e y.fast y.slow=(1,1)

private theorem nextBuy (q : Nat) (r : Permit) (p n : Quotes) (d : Liquidity) (v : Lane)
    (h : Offer r p v) (ne : r.src≠r.dst) (time : r.seen<q) (done' : hit p d v=1) :
    let u:=prepare q n (execute p d v)
    u.now.name=r.dst ∧ u.now.state.live=some ⟨.buy,1,n r.dst⟩ ∧
       u.now.state.book.cash=v.now.state.book.cash+p r.src := by
  let x:=execute p d v
  have ff : fill venue v.now.state.book ⟨.sell,1,p r.src⟩ (p r.src) (d r.src .sell)=1 := by
    simpa only [hit,h.live,h.name] using done'
  have pp : x.now.state.book=post venue v.now.state.book .sell (p r.src) 1 ∧
      x.now.state.live=none ∧ x.now.state.opened=1 := by
    simp [x,execute,available,settle,h.live,h.name,ff,h.first,h.opened]
  have clean : canSweep x.now=true := by
    simp [canSweep,pp.1,pp.2.1,pp.2.2,post,h.shares]
  have nm : x.now.name=r.src := h.name
  have nx : x.now.job=.sellOld r := h.job
  have ticketId : x.pending=some r := h.pending
  have good : ¬(r.src≠x.now.name ∨ r.dst=r.src ∨ q≤r.seen) := by grind
  change (prepare q n x).now.name=r.dst ∧ (prepare q n x).now.state.live=some ⟨.buy,1,n r.dst⟩ ∧
    (prepare q n x).now.state.book.cash=v.now.state.book.cash+p r.src
  simp [prepare,ticketId,good,nx,clean,ticket,command,beginRound,pp.1,fresh,post,cashMove,charge,venue]

-- 任意正有理源/目标价、非负的分账现金、任意自然数两侧深度。只用实际成交后的账开第二腿。
theorem window_iff (q : Nat) (r : Permit) (p n : Quotes) (d e : Liquidity) (x : Pair Lane)
    (hf : Offer r p x.fast) (hl : Offer r p x.slow) (ne : r.src≠r.dst) (time : r.seen<q)
    (hp : 0<p r.src) (hn : 0<n r.dst) :
    fullTrace q p n d e x ↔
    2≤d r.src .sell ∧ 2≤e r.dst .buy ∧
    n r.dst≤x.fast.now.state.book.cash+p r.src ∧ n r.dst≤x.slow.now.state.book.cash+p r.src := by
  have first : counts p d x.fast x.slow=(1,1) ↔ 2≤d r.src .sell := by
    rw [fills_iff p d x.fast x.slow _ _ _ _ hf.live hl.live,hf.name,hl.name,
        sell_iff _ _ _ hp hf.funds,sell_iff _ _ _ hp hl.funds,hf.shares,hl.shares]
    simp;omega
  have second (sold : counts p d x.fast x.slow=(1,1)) :
      let y:=nextTickets q p n d x
      counts n e y.fast y.slow=(1,1) ↔
       n r.dst≤x.fast.now.state.book.cash+p r.src ∧ n r.dst≤x.slow.now.state.book.cash+p r.src ∧ 2≤e r.dst .buy := by
    have a:=nextBuy q r p n d _ hf ne time (congrArg Prod.fst sold)
    have b:=nextBuy q r p n (consume p d x.fast) _ hl ne time (congrArg Prod.snd sold)
    let y:=nextTickets q p n d x
    have test:=acquire_iff n e y.fast y.slow r.dst _ _ a.1 b.1 hn a.2.1 b.2.1
    change _ ↔ n r.dst≤_ ∧ n r.dst≤y.fast.now.state.book.cash ∧ n r.dst≤_ ∧ n r.dst≤y.slow.now.state.book.cash ∧ _ at test
    exact test.trans (by simp [y,nextTickets,a.2.2,b.2.2])
  constructor
  · rintro ⟨s,b⟩
    exact ⟨first.mp s,((second s).mp b).2.2,((second s).mp b).1,((second s).mp b).2.1⟩
  · rintro ⟨d0,d1,f,l⟩
    exact ⟨first.mpr d0,(second (first.mpr d0)).mpr ⟨f,l,d1⟩⟩
#print axioms window_iff
end Switch
