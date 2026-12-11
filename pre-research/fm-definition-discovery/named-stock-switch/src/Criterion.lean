import Rotate
open FundFills Joint
namespace Switch
def counts (p : Quotes) (d : Liquidity) (f l : Lane) :=
  (hit p d f,hit p (consume p d f) l)
private theorem one (p : Quotes) (d : Liquidity) (v : Lane) (s : Side) (limit : ℚ)
    (live : v.now.state.live=some ⟨s,1,limit⟩) :
    hit p d v=1 ↔ 1≤d v.now.name s ∧ legal venue v.now.state.book ⟨s,1,limit⟩ (p v.now.name) 1 := by
  unfold hit;rw [live];exact full_iff .. 

-- 公共一拍无须所有人用同股。在另一只股、或同股另一侧，各自只占一个单位。
theorem fills_iff (p : Quotes) (d : Liquidity) (f l : Lane) (sf sl : Side) (lf ll : ℚ)
    (fl : f.now.state.live=some ⟨sf,1,lf⟩) (llive : l.now.state.live=some ⟨sl,1,ll⟩) :
    counts p d f l=(1,1) ↔
      legal venue f.now.state.book ⟨sf,1,lf⟩ (p f.now.name) 1 ∧
      legal venue l.now.state.book ⟨sl,1,ll⟩ (p l.now.name) 1 ∧
      1≤d f.now.name sf ∧ (1+(if l.now.name=f.now.name ∧ sl=sf then 1 else 0))≤d l.now.name sl := by
  change (hit p d f,hit p (consume p d f) l)=(1,1) ↔ _
  rw [Prod.mk.injEq]
  have remaining (hf : hit p d f=1) : (consume p d f) l.now.name sl =
      d l.now.name sl - (if l.now.name=f.now.name ∧ sl=sf then 1 else 0) := by
    simp only [consume,fl,hf];by_cases same : l.now.name=f.now.name ∧ sl=sf <;> simp [same]
  constructor
  · rintro ⟨hf,hl⟩
    have a:=(one p d f sf lf fl).mp hf
    have b:=(one p _ l sl ll llive).mp hl
    rw [remaining hf] at b
    exact ⟨a.2,b.2,a.1,by split <;> split at b <;> omega⟩
  · rintro ⟨a,b,df,dl⟩
    have hf:hit p d f=1:=(one p d f sf lf fl).mpr ⟨df,a⟩
    refine ⟨hf,(one p _ l sl ll llive).mpr ⟨?_,b⟩⟩
    rw [remaining hf];split <;> split at dl <;> omega

theorem buy_iff (b : Book) (p limit : ℚ) (hp : 0<p) :
    legal venue b ⟨.buy,1,limit⟩ p 1 ↔ p≤limit ∧ p≤b.cash := by
  simp [legal,venue,lot,crosses,charge,cashMove,hp]
theorem sell_iff (b : Book) (p limit : ℚ) (hp : 0<p) (cash : 0≤b.cash) :
    legal venue b ⟨.sell,1,limit⟩ p 1 ↔ limit≤p ∧ 1≤b.shares := by
  have h:0≤b.cash+p:=by linarith
  simp [legal,venue,lot,crosses,charge,cashMove,hp,h]

-- 同处新名字、均已由真实旧账移资且实挂一股；此时能否完成换股的精确判据。
theorem acquire_iff (p : Quotes) (d : Liquidity) (f l : Lane) (s : Stock) (lf ll : ℚ)
    (fnm : f.now.name=s) (lnm : l.now.name=s) (hp : 0<p s)
    (fl : f.now.state.live=some ⟨.buy,1,lf⟩) (llive : l.now.state.live=some ⟨.buy,1,ll⟩) :
    counts p d f l=(1,1) ↔
    p s≤lf ∧ p s≤f.now.state.book.cash ∧ p s≤ll ∧ p s≤l.now.state.book.cash ∧ 2≤d s .buy := by
  rw [fills_iff p d f l _ _ _ _ fl llive,fnm,lnm,buy_iff _ _ _ hp,buy_iff _ _ _ hp]
  simp;grind
-- 单证券任一 fill 不改变其他股票的股数；只有现在这本账上的数量可用于同侧交割。
def inv (v : Lane) (s : Stock) := if v.now.name=s then v.now.state.book.shares else 0
theorem otherStock (p : Quotes) (d : Liquidity) (v : Lane) (s : Stock) (ne : v.now.name≠s) :
    inv (execute p d v) s=inv v s := by simp [inv,execute,ne]

-- 发现/登记新路线与结算原订单可交换：登记不动原票、现金、库存和市场扣量。
theorem queueCommutes (q : Nat) (r : Option Permit) (p : Quotes) (d : Liquidity) (v : Lane) :
    execute p d (accept q r v)=accept q r (execute p d v) ∧
    consume p d (accept q r v)=consume p d v := by
  cases r with
  | none=>simp [accept,execute]
  | some a=>
    cases h:v.pending with
    | some b=>simp [accept,execute,h]
    | none=>
      by_cases ok : a.seen=q ∧ a.src=v.now.name ∧ a.src≠a.dst
      · have ne:v.now.name≠a.dst:=ok.2.1 ▸ ok.2.2
        simp [accept,execute,h,ok,ne];rfl
      · simp [accept,execute,h,ok]
#print axioms queueCommutes
#print axioms fills_iff
#print axioms acquire_iff
end Switch
