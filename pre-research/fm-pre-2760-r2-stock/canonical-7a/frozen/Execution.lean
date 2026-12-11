import Geometry
import FundFills
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Center Chan.Defs.Signal
open FundFills
namespace Fund7a
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 4096

/-- 双向均为每片整百股；佣金 max(5,3/10000 × 成交额)，仅卖方另缴千分之一。 -/
def venue : Venue where
  buyLot := 100
  sellLot := 100
  buyLot_pos := by decide
  sellLot_pos := by decide
  fee s x := max 5 (3*x/10000) + if s = .sell then x/1000 else 0
  fee_nonneg := by intro s x hx; apply add_nonneg ((by decide : (0:ℚ) ≤ 5).trans (le_max_left ..))
                   split
                   · exact div_nonneg hx (by decide)
                   · exact le_rfl

/-- 每个公开报价配相同外生可分配量，不往 signal 字段塞任何结构信息。 -/
def ticks (ps : List ℚ) := ps.map (fun p => (⟨p,0,100⟩ : FundFills.Tick))
def inHand (t : Tape) (p : ℚ) := t.seen.reverse.map FundFills.Tick.price ++ [p]

def saleOK (d : Decomposition ℚ) (c : Nat) (p : ℚ) : Bool :=
  isOscillationSell d c && (centerAt d c).any (fun z => decide (z.core.hi < p)) &&
    (d.prices? (c-1)).any (fun ab => ab.2 == p)
def backOK (s b : Decomposition ℚ) (i j : Nat) (p : ℚ) : Bool :=
  isThirdBuy b j && ((b.prices? (j-1)).any fun ab => ab.2 == p) &&
    match centerAt s i, centerAt b j with
    | some a, some z => seedID a == seedID z
    | _, _ => false

/-- 时间用报价笔数，不用亏损、未来将否闭合或后验选枢来选观察点。
    仅有当前报价 p 和已见历史；下单时尚不知道本笔可分配量。 -/
def policy (depth sellTime buyTime qty : Nat) : Policy := fun t p _ =>
  let n := t.seen.length + 1
  let ps := inHand t p
  if n = sellTime then
    if (read depth ps).any (fun d => saleOK d d.steps.length p) then .start qty p else .wait
  else if n = buyTime then
    match read depth (ps.take sellTime), read depth ps with
    | some s, some b =>
      if backOK s b s.steps.length b.steps.length p then .reverse p else .wait
    | _, _ => .wait
  else .wait

/-- 先用独立的现货建仓单实际匹配，再以已有实股做第一相短差。该本金建仓不是欠还腿。 -/
def initial (v : Venue) (P : ℚ) (h : List FundFills.Tick) : Tape :=
  let o : Order := ⟨.buy,100,10⟩
  match h.getLast? with
  | none => ⟨beginRound (fresh P) .sell,[]⟩
  | some x =>
    let q := fill v (fresh P) o x.price x.depth
    ⟨beginRound (post v (fresh P) .buy x.price q) .sell, h.reverse⟩

def seed := initial venue 2000 (ticks (pre 21))
def π := policy 1 48 75 100
def after (n : Nat) := run venue π seed ((ticks (pre n)).drop 21)
structure Balance where
  time : Nat
  cash : ℚ
  shares : Nat
  (cost buyAmt sellAmt fees : ℚ)
  (opened returned : Nat)
  pending : Option Nat
  deriving DecidableEq, Repr
def row (t : Tape) : Balance := ⟨t.seen.length,t.state.book.cash,t.state.book.shares,cf t.state.book,
  t.state.book.bought,t.state.book.received,t.state.book.fees,t.state.opened,t.state.returned,
  t.state.live.map Order.left⟩

theorem decisions :
    π (after 47) (56/5) 0 = .start 100 (56/5) ∧
    π (after 74) (58/5) 0 = .reverse (58/5) ∧
    inHand (after 47) (56/5) = pre 48 ∧ inHand (after 74) (58/5) = pre 75 := by decide +kernel

theorem balances :
    row seed = ⟨21,995,100,1005,1000,0,5,0,0,none⟩ ∧
    row (after 48) = ⟨48,210888/100,0,-10888/100,1000,1120,1112/100,100,0,none⟩ ∧
    row (after 75) = ⟨75,94388/100,100,105612/100,2160,1120,1612/100,100,100,none⟩ ∧
    row (after 83) = ⟨83,94388/100,100,105612/100,2160,1120,1612/100,100,100,none⟩ := by decide +kernel

/-- 唯一一笔实卖及同量实补；不是通过在终账只取 N 差额来猜测成交。 -/
theorem fills :
    (after 47).state = seed.state ∧ (after 74).state = (after 48).state ∧
    (after 83).state = (after 75).state ∧
    closed (after 75).state ∧ (after 75).state.book.shares = seed.state.book.shares ∧
    cf (after 75).state.book - cf seed.state.book = 5112/100 ∧
    (after 75).state.book.principal = 2000 := by unfold closed; decide +kernel
end Fund7a
