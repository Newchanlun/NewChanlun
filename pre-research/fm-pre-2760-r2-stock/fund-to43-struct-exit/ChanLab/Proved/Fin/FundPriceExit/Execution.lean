module

public import ChanLab.Proved.Fin.StockVoices.Allocation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 已给定的单重、开仓委托和可选的具名风险委托。报价先触发，分给本重的股数只供撮合用。
从首次触发起，原限价不变、每拍只卖余股，故没有第二次授权或卖超的机会。 -/
@[expose] public section
namespace ChanLab.Fin.FundPriceExit
open FundFills
open ChanLab.Fin.StockVoices (Desk)

structure Quote where
  px : ℚ
  depth : Nat
  deriving Repr, DecidableEq

structure Match where
  quote : Quote
  qty : Nat
  account : Book
  deriving Repr, DecidableEq

/-- 单一具名重只占一张桌；depth 是分到本单的股数，不是 OHLC、挂单量或全市场成交量。 -/
def atQuote (v : Venue) (b : Book) (o : Order) (t : Quote) : Match :=
  let d : Desk Unit := ⟨v, fun _ => b, fun _ => o, fun _ => t.px⟩
  let q := d.hit () t.depth
  ⟨t, q, d.after () q⟩

structure Position where
  name : String
  purchase : Match
  deriving Repr, DecidableEq

/-- 已授权的建仓单从零股、专属本金出发；本拍未买部分不再挂。N 由返回账读取。 -/
def enter (v : Venue) (name : String) (capital : ℚ) (wanted : Nat)
    (buyLimit : ℚ) (ask : Quote) : Position :=
  ⟨name, atQuote v (fresh capital) ⟨.buy, wanted, buyLimit⟩ ask⟩

structure Permit where
  ref : String
  owner : String
  trigger : ℚ
  sellLimit : ℚ
  deriving Repr, DecidableEq

structure Sales where
  book : Book
  rows : List Match
  deriving Repr, DecidableEq

def sale (v : Venue) (b : Book) (limit : ℚ) (t : Quote) : Match :=
  atQuote v b ⟨.sell, b.shares, limit⟩ t

/-- rows 包括激活后的零实成片；只有 qty>0 的行才是成交。成交价为该片 px。 -/
def sweep (v : Venue) (limit : ℚ) (b : Book) : List Quote → Sales
  | [] => ⟨b, []⟩
  | t :: ts =>
    let m := sale v b limit t
    let r := sweep v limit m.account ts
    ⟨r.book, m :: r.rows⟩

/-- 原 settle 原样连续吃报价：下单后不再重发，也不在余股未清时撤换限价。 -/
def settleTape (v : Venue) (s : State) (ts : List Quote) : State :=
  ts.foldl (fun a x => settle v a x.px x.depth) s

def pending (s : State) (l : ℚ) : Prop :=
  s.live = some ⟨.sell,s.book.shares,l⟩ ∨ s.live = none ∧ s.book.shares = 0

/-- 原卖单只挂一次。任取激活后的报价前缀，逐拍原 settle 的末账等于分片流水的末账。 -/
theorem same_live_order (v : Venue) (s : State) (l : ℚ) (ts : List Quote) (h : pending s l) :
    (settleTape v s ts).book = (sweep v l s.book ts).book := by
  have settle_next (v : Venue) (s : State) (l : ℚ) (x : Quote) (h : pending s l) :
      let a := settle v s x.px x.depth
      a.book = (sale v s.book l x).account ∧ pending a l := by
    rcases h with live | ⟨done_,zero⟩
    · let o : Order := ⟨.sell,s.book.shares,l⟩
      let q := fill v s.book o x.px x.depth
      refine ⟨ChanLab.Fin.StockVoices.settle_book
          (⟨v, fun _ => s.book, fun _ => o, fun _ => x.px⟩ : Desk Unit) () s rfl live x.depth, ?_⟩
      unfold pending
      simp only [settle,live]
      by_cases full : q = s.book.shares
      · right
        change (if q = s.book.shares then none else _) = none ∧ s.book.shares-q = 0
        simp [full]
      · left
        change (if q = s.book.shares then none else some _) = some _
        simp [full,post]
    · have qle : (sale v s.book l x).qty ≤ s.book.shares := le_trans (fill_le ..) (min_le_left s.book.shares _)
      have q0 : (sale v s.book l x).qty = 0 := by omega
      simp only [settle,done_]
      refine ⟨?_,Or.inr ⟨done_,zero⟩⟩
      change s.book = post v s.book .sell x.px (sale v s.book l x).qty
      rw [q0,post_zero]
  induction ts generalizing s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hb,hl⟩ := settle_next v s l x h
    change (settleTape v (settle v s x.px x.depth) xs).book =
      (sweep v l (sale v s.book l x).account xs).book
    rw [ih _ hl,hb]

/-- 只读价格、按先后截取首个有效触价及其后缀；首触时点是跳过的拍数，零基。 -/
def suffix (g : ℚ) (ts : List Quote) :=
  ts.dropWhile (fun t => !(decide (0 < t.px ∧ t.px ≤ g)))

theorem suffix_at_first (g : ℚ) (prior : List Quote) (t : Quote) (ts : List Quote)
    (before : ∀ x ∈ prior, ¬ (0 < x.px ∧ x.px ≤ g)) (hit : 0 < t.px ∧ t.px ≤ g) :
    suffix g (prior ++ t :: ts) = t :: ts := by
  induction prior with
  | nil => simp [suffix,hit]
  | cons x xs ih =>
    have hx := before x (by simp)
    change List.dropWhile _ (x :: (xs ++ t :: ts)) = t :: ts
    rw [List.dropWhile_cons]
    simp only [hx,decide_false,Bool.not_false,ite_true]
    exact ih (fun y hy => before y (List.mem_cons_of_mem _ hy))

structure Receipt where
  position : Position
  used : Option Permit
  touch : Option Nat
  sales : Sales
  deriving Repr, DecidableEq

/-- 同名且已有许可才读取其触发价。无授权、错名、未触、零实成、余股可分别核账。 -/
def execute (v : Venue) (pos : Position) (perm : Option Permit) (ts : List Quote) : Receipt :=
  let b := pos.purchase.account
  match perm with
  | none => ⟨pos, none, none, b, []⟩
  | some a =>
    if a.owner ≠ pos.name then ⟨pos, none, none, b, []⟩ else
    let tail := suffix a.trigger ts
    ⟨pos, some a, if tail.isEmpty then none else some (ts.length - tail.length),
      sweep v a.sellLimit b tail⟩

/-- 在首触拍只挂一张卖单。回执保留原许可和首触时标；此后任一前缀的末账
等于原 settle 连续执行这张单的末账。首触可以零成交。 -/
theorem receipt_at_first (v : Venue) (pos : Position) (a : Permit)
    (prior : List Quote) (hit : Quote) (after : List Quote) (owner : a.owner = pos.name)
    (earlier : ∀ x ∈ prior, ¬ (0 < x.px ∧ x.px ≤ a.trigger))
    (touch : 0 < hit.px ∧ hit.px ≤ a.trigger) :
    let r := execute v pos (some a) (prior ++ hit :: after)
    let b := pos.purchase.account
    let original : State := {book := b, first := .buy, live := some ⟨.sell,b.shares,a.sellLimit⟩}
    r.used = some a ∧ r.touch = some prior.length ∧
      r.sales.book = (settleTape v original (hit :: after)).book := by
  dsimp only
  simp only [execute, owner, ne_eq, not_true_eq_false, ite_false, suffix_at_first _ _ _ _ earlier touch,
    List.isEmpty_cons, Bool.false_eq_true, List.length_append, Nat.add_sub_cancel, true_and]
  let original : State := {
    book := pos.purchase.account, first := .buy, live := some ⟨.sell,pos.purchase.account.shares,a.sellLimit⟩ }
  exact (same_live_order v original a.sellLimit (hit :: after) (Or.inl rfl)).symm

def qty : List Match → Nat
  | [] => 0
  | m :: ms => m.qty + qty ms
def gross : List Match → ℚ
  | [] => 0
  | m :: ms => m.qty * m.quote.px + gross ms
def charges (v : Venue) : List Match → ℚ
  | [] => 0
  | m :: ms => charge v .sell m.quote.px m.qty + charges v ms

/-- 按原账增量核正股股数、卖款、净现金和累计费用。 -/
structure Posted (v : Venue) (b : Book) (r : Sales) : Prop where
  shares : r.book.shares + qty r.rows = b.shares
  sold : r.book.qtySold = b.qtySold + qty r.rows
  proceeds : r.book.received = b.received + gross r.rows
  fees : r.book.fees = b.fees + charges v r.rows
  cash : r.book.cash = b.cash + gross r.rows - charges v r.rows

theorem sweep_posted (v : Venue) (l : ℚ) (b : Book) (ts : List Quote) :
    Posted v b (sweep v l b ts) := by
  induction ts generalizing b with
  | nil => constructor <;> simp [sweep, qty, gross, charges]
  | cons t ts ih =>
    let o : Order := ⟨.sell, b.shares, l⟩
    let q := fill v b o t.px t.depth
    let b' := post v b .sell t.px q
    obtain ⟨hn, hs, hr, hf, hc⟩ := ih b'
    have hq : q ≤ b.shares := le_trans (fill_le ..) (min_le_left o.left _)
    change (sweep v l b' ts).book.shares + qty (sweep v l b' ts).rows = b.shares - q at hn
    change (sweep v l b' ts).book.qtySold = b.qtySold + q + qty (sweep v l b' ts).rows at hs
    change (sweep v l b' ts).book.received = b.received + q*t.px + gross (sweep v l b' ts).rows at hr
    change (sweep v l b' ts).book.fees = b.fees + charge v .sell t.px q + charges v (sweep v l b' ts).rows at hf
    change (sweep v l b' ts).book.cash = b.cash + (q*t.px - charge v .sell t.px q) +
      gross (sweep v l b' ts).rows - charges v (sweep v l b' ts).rows at hc
    constructor
    · change (sweep v l b' ts).book.shares + (q + qty (sweep v l b' ts).rows) = _; omega
    · change (sweep v l b' ts).book.qtySold = b.qtySold + (q + qty (sweep v l b' ts).rows); omega
    · change (sweep v l b' ts).book.received = b.received + (q*t.px + gross (sweep v l b' ts).rows); linarith
    · change (sweep v l b' ts).book.fees = b.fees + (charge v .sell t.px q + charges v (sweep v l b' ts).rows); linarith
    · change (sweep v l b' ts).book.cash = b.cash + (q*t.px + gross (sweep v l b' ts).rows) -
        (charge v .sell t.px q + charges v (sweep v l b' ts).rows); linarith

theorem execute_posted (v : Venue) (pos : Position) (perm : Option Permit) (ts : List Quote) :
    Posted v pos.purchase.account (execute v pos perm ts).sales := by
  cases perm with
  | none => exact sweep_posted v 0 _ []
  | some a =>
    by_cases h : a.owner = pos.name
    · simpa [execute,h] using sweep_posted v a.sellLimit pos.purchase.account (suffix a.trigger ts)
    · simpa [execute,h,sweep] using sweep_posted v 0 pos.purchase.account []

theorem buy_fields (v : Venue) (name : String) (P : ℚ) (n : Nat) (l : ℚ) (t : Quote) :
    let m := (enter v name P n l t).purchase
    m.account.shares = m.qty ∧ m.account.bought = m.qty*t.px ∧ m.account.received = 0 ∧
    m.account.cash = P - m.qty*t.px - charge v .buy t.px m.qty := by
  dsimp [enter, atQuote, Desk.hit, Desk.after, Desk.side, fresh, post, cashMove]
  constructor <;> simp; ring

/-- 未清仓时不返回整重已实现毛损失；零买同样不是一笔已平仓交易。 -/
def realized? (r : Receipt) : Option ℚ :=
  if r.position.purchase.account.shares > 0 ∧ r.sales.book.shares = 0 then
    some (r.position.purchase.account.bought -
      (r.sales.book.received - r.position.purchase.account.received))
  else none

/-- 成交价、分给本重的量、实成股数、过账后余股、过账后现金。
零量行仅供核查报价和拒绝，不能当作一笔卖出。 -/
def lines (r : Receipt) : List (ℚ × Nat × Nat × Nat × ℚ) :=
  r.sales.rows.map fun m => (m.quote.px,m.quote.depth,m.qty,m.account.shares,m.account.cash)
structure Summary where
  owner : String
  permit : Option String
  touch : Option Nat
  boughtShares : Nat
  buyAmount : ℚ
  cashAfterBuy : ℚ
  soldShares : Nat
  left : Nat
  sellAmount : ℚ
  allFees : ℚ
  cash : ℚ
  realizedLoss : Option ℚ
  deriving Repr, DecidableEq

def summary (r : Receipt) : Summary :=
  ⟨r.position.name,r.used.map Permit.ref,r.touch,r.position.purchase.qty,
   r.position.purchase.account.bought,r.position.purchase.account.cash,r.sales.book.qtySold,
   r.sales.book.shares,r.sales.book.received,r.sales.book.fees,r.sales.book.cash,realized? r⟩

end ChanLab.Fin.FundPriceExit
