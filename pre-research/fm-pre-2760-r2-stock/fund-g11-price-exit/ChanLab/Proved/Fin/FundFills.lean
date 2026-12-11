module

public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # 单重正股：用本账现金与现股撮合一片
取自 [#2760 单重实成原件](https://github.com/Newchanlun/NewChanlun/blob/a15fa645518a2841d6d283756f8a522cc4cfcd91/pre-research/fm-pre-2760-r2-stock/real-fills/FundFills.lean)。
保留 `FundFills` 原名：`Book` 是专属账，`fill` 取本片实成股数，`post` 以该股数过账，
`settle` 在原状态上结算在场委托。股数为自然数，价格为元/股；零量不收费，正量按本片毛额收费。 -/

@[expose] public section

namespace FundFills

inductive Side | buy | sell deriving DecidableEq, Repr

/-- 已结算现金与可交付股份；累积买卖金额、费用、成交股数均可独立核对。 -/
structure Book where
  (principal cash withdrawn bought received fees : ℚ)
  (shares qtyBought qtySold : Nat)
  deriving DecidableEq, Repr

def fresh (p : ℚ) : Book := ⟨p,p,0,0,0,0,0,0,0⟩
def cf (b : Book) : ℚ := b.bought - b.received + b.fees

/-- 金额为有理数；每个实成单片单独计费（可含最低佣金）。 -/
structure Venue where
  (buyLot sellLot : Nat)
  buyLot_pos : 0 < buyLot
  sellLot_pos : 0 < sellLot
  fee : Side → ℚ → ℚ
  fee_nonneg : ∀ s x, 0 ≤ x → 0 ≤ fee s x

def lot (v : Venue) : Side → Nat | .buy => v.buyLot | .sell => v.sellLot

def charge (v : Venue) (s : Side) (p : ℚ) (q : Nat) : ℚ :=
  if q = 0 then 0 else v.fee s (q*p)

def cashMove (v : Venue) (s : Side) (p : ℚ) (q : Nat) : ℚ :=
  (match s with | .buy => -(q*p) | .sell => q*p) - charge v s p q

structure Order where
  side : Side
  left : Nat
  limit : ℚ
  deriving DecidableEq, Repr

def crosses (o : Order) (p : ℚ) : Prop :=
  match o.side with | .buy => p ≤ o.limit | .sell => o.limit ≤ p

instance (o : Order) (p : ℚ) : Decidable (crosses o p) := by unfold crosses; split <;> infer_instance

/-- 当次匹配在委托余额与已分配量之内，取本账可实成的最大合法数量；
无正解时零成交，包含费用大于卖款且本账无法贴费的情形。 -/
def legal (v : Venue) (b : Book) (o : Order) (p : ℚ) (q : Nat) : Prop :=
  q = 0 ∨ (0 < p ∧ crosses o p ∧ lot v o.side ∣ q ∧
    (o.side = .sell → q ≤ b.shares) ∧ 0 ≤ b.cash + cashMove v o.side p q)

instance (v : Venue) (b : Book) (o : Order) (p : ℚ) (q : Nat) : Decidable (legal v b o p q) := by
  unfold legal; infer_instance

def fill (v : Venue) (b : Book) (o : Order) (p : ℚ) (depth : Nat) : Nat :=
  Nat.findGreatest (legal v b o p) (min o.left depth)

theorem fill_legal (v b o p depth) : legal v b o p (fill v b o p depth) :=
  Nat.findGreatest_spec (Nat.zero_le _) (Or.inl rfl : legal v b o p 0)

theorem fill_le (v b o p depth) : fill v b o p depth ≤ min o.left depth :=
  Nat.findGreatest_le _

theorem full_iff (v b o p depth) :
    fill v b o p depth = o.left ↔ o.left ≤ depth ∧ legal v b o p o.left := by
  constructor
  · intro h
    have hq := fill_le v b o p depth
    have hl := fill_legal v b o p depth
    rw [h] at hq hl
    exact ⟨le_trans hq (min_le_right ..), hl⟩
  · rintro ⟨hd,hl⟩
    simpa [fill,min_eq_left hd] using (Nat.findGreatest_eq hl)

def post (v : Venue) (b : Book) (s : Side) (p : ℚ) (q : Nat) : Book :=
  let c := b.cash + cashMove v s p q
  let f := b.fees + charge v s p q
  match s with
  | .buy => {b with cash := c, fees := f, bought := b.bought + q*p,
                     shares := b.shares+q, qtyBought := b.qtyBought+q}
  | .sell => {b with cash := c, fees := f, received := b.received + q*p,
                      shares := b.shares-q, qtySold := b.qtySold+q}

@[simp] theorem post_zero (v b s p) : post v b s p 0 = b := by
  cases s <;> simp [post,cashMove,charge]

theorem post_cash (v b s p q) : (post v b s p q).cash = b.cash + cashMove v s p q := by
  cases s <;> rfl

theorem post_cf (v b s p q) : cf (post v b s p q) = cf b - cashMove v s p q := by
  cases s <;> simp [cf,post,cashMove] <;> ring

def Valid (b : Book) : Prop :=
  0 ≤ b.cash ∧ b.cash + cf b + b.withdrawn = b.principal ∧ b.shares + b.qtySold = b.qtyBought

theorem fresh_valid {p : ℚ} (hp : 0 ≤ p) : Valid (fresh p) := by
  simpa [Valid,fresh,cf]

theorem post_valid {v b o p q} (hb : Valid b) (hq : legal v b o p q) :
    Valid (post v b o.side p q) := by
  rcases hq with rfl | ⟨_,_,_,hs,hc⟩
  · simpa using hb
  rcases hb with ⟨_,he,hn⟩
  refine ⟨(post_cash ..).symm ▸ hc, ?_, ?_⟩
  · rw [post_cf,post_cash]
    cases h : o.side <;> simp [post] <;> linarith
  · cases h : o.side <;> simp only [post]
    · omega
    · have := hs h; omega

/-- 每次 start 只建一张开仓单；reverse 只对实际欠腿股数下单。撤单不销账。 -/
structure State where
  book : Book
  first : Side
  begun : Bool := false
  opened : Nat := 0
  returned : Nat := 0
  live : Option Order := none
  deriving DecidableEq, Repr

def settle (v : Venue) (a : State) (p : ℚ) (depth : Nat) : State :=
  match a.live with
  | none => a
  | some o =>
    let q := fill v a.book o p depth
    {a with book := post v a.book o.side p q,
            opened := if o.side = a.first then a.opened+q else a.opened,
            returned := if o.side = a.first then a.returned else a.returned+q,
            live := if q = o.left then none else some {o with left := o.left-q}}

end FundFills
