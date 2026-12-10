import ChanLab.Proved.Fin.Expiry.Renewal
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! 现货股票，单一标的/币种，实际持股为自然数、金额为有理数。
复用既有 Book 的现金定义与静态守恒式。不给任何委托补造成交，也不借用旧约/新约张数。 -/
namespace StockExposure
open scoped BigOperators
open ChanLab.Fin.ExpiryRenewal

/-- 以买入本金的时点为基准，末账面财富加此前净提取，减初始本金。 -/
def cumulative (n : Nat) (s cash withdrawn principal : ℚ) : ℚ :=
  cash + n*s + withdrawn - principal

/-- 同一盈亏的市值-含费净投入写法；不是可用现金。 -/
def pnl (n : Nat) (s cf : ℚ) : ℚ := n*s - cf

theorem cash_to_mark (n : Nat) (s cash cf withdrawn principal : ℚ)
    (h : cash + cf + withdrawn = principal) :
    cumulative n s cash withdrawn principal = pnl n s cf := by
  unfold cumulative pnl; linarith

/-- 从已审现金账取六个金额字段；n 是外部实股数，不是 Book 的任何期权张数。 -/
theorem book_projection (n : Nat) (s : ℚ) (b : Book) (h : b.balanced) :
    cumulative n s b.cash b.withdrawn b.principal =
      pnl n s (b.bought - b.received + b.fees) :=
  cash_to_mark n s b.cash b.netCost b.withdrawn b.principal h

theorem pure_move (n : Nat) (s t cf : ℚ) :
    pnl n t cf - pnl n s cf = n*(t-s) := by unfold pnl; ring

theorem insensitive_iff_no_shares (n : Nat) (cf : ℚ) :
    (∀ s t : ℚ, 0 ≤ s → 0 ≤ t → pnl n s cf = pnl n t cf) ↔ n = 0 := by
  constructor
  · intro h
    have h' := h 1 0 (by decide) (by decide)
    simpa [pnl] using h'
  · rintro rfl; simp [pnl]

theorem at_zero (n : Nat) (cf : ℚ) : pnl n 0 cf = -cf := by simp [pnl]

/-- 价格不低于零，现有持仓的最大账面回撤额是其当前全部市值；在零价取到。 -/
theorem drawdown_floor (n : Nat) (s t cf : ℚ) (ht : 0 ≤ t) :
    pnl n s cf - pnl n t cf ≤ n*s ∧ pnl n s cf - pnl n 0 cf = n*s := by
  constructor
  · have hn : (0:ℚ) ≤ n := Nat.cast_nonneg _
    have h := mul_nonneg hn ht
    unfold pnl; linarith
  · unfold pnl; ring

theorem nonnegative_at_all_marks_iff (n : Nat) (cf : ℚ) :
    (∀ s : ℚ, 0 ≤ s → 0 ≤ pnl n s cf) ↔ cf ≤ 0 := by
  constructor
  · intro h; have hh := h 0 (by decide); simpa [pnl] using hh
  · intro h s hs
    exact sub_nonneg.mpr (le_trans h (mul_nonneg (Nat.cast_nonneg _) hs))

theorem recovered_iff (cash cf withdrawn principal : ℚ)
    (h : cash + cf + withdrawn = principal) :
    cf ≤ 0 ↔ principal ≤ cash + withdrawn := by constructor <;> intro _ <;> linarith

theorem withdrawn_floor (cash cf withdrawn principal : ℚ)
    (h : cash + cf + withdrawn = principal) (hc : 0 ≤ cash) (hw : principal ≤ withdrawn) :
    cf ≤ 0 := by linarith

/-- 同一份股票、现金或现金流原子都有且仅有一个 owner；owner 不要求每重有货。
同一账户共享的现金也可不拆，直接用下方 pooled_cash 计一次。 -/
theorem partition_once {J K : Type*} [Fintype J] [Fintype K] [DecidableEq J]
    (owner : K → J) (value : K → ℚ) :
    (∑ j : J, ∑ k : K, if owner k = j then value k else 0) = ∑ k : K, value k := by
  rw [Finset.sum_comm]; simp

theorem aggregate {J : Type*} [Fintype J] (n : J → Nat) (cf : J → ℚ) (s : ℚ) :
    (∑ j : J, pnl (n j) s (cf j)) = (∑ j : J, (n j : ℚ))*s - ∑ j : J, cf j := by
  simp [pnl, Finset.sum_sub_distrib, Finset.sum_mul]

theorem pooled_cash {J : Type*} [Fintype J] (n : J → Nat) (cf : J → ℚ)
    (s cash withdrawn principal : ℚ) (h : cash + (∑ j : J, cf j) + withdrawn = principal) :
    (∑ j : J, pnl (n j) s (cf j)) =
      cash + (∑ j : J, (n j : ℚ))*s + withdrawn - principal := by
  rw [aggregate]; linarith

theorem aggregate_move {J : Type*} [Fintype J] (n : J → Nat) (cf : J → ℚ) (s t : ℚ) :
    (∑ j : J, pnl (n j) t (cf j)) - (∑ j : J, pnl (n j) s (cf j)) =
      (∑ j : J, (n j : ℚ))*(t-s) := by rw [aggregate, aggregate]; ring

theorem aggregate_at_zero {J : Type*} [Fintype J] (n : J → Nat) (cf : J → ℚ) :
    (∑ j : J, pnl (n j) 0 (cf j)) = -(∑ j : J, cf j) := by
  rw [aggregate]; simp

/-- 仅收录成交单：买正卖负，实收/实付的单价和本笔费用；不收委托和预计价格。 -/
structure Fill where
  qty : Int
  px : ℚ
  fee : ℚ
  qty_ne : qty ≠ 0
  px_nonneg : 0 ≤ px
  fee_nonneg : 0 ≤ fee

def Fill.outlay (x : Fill) : ℚ := (x.qty : ℚ)*x.px + x.fee
def Fill.endGain (x : Fill) (s : ℚ) : ℚ := (x.qty : ℚ)*(s - x.px) - x.fee

/-- 从区间实际成交汇总到终点：初仓承受全段涨跌，期间各笔只承受成交价到末价，
扣自己的实付费。双向多笔、部分成交分别入列；没有成交的委托没有项。 -/
theorem with_fills {K : Type*} [Fintype K] (xs : K → Fill)
    (n₀ n₁ : Nat) (s t c₀ c₁ : ℚ)
    (hq : (n₁ : ℚ) = (n₀ : ℚ) + ∑ k : K, ((xs k).qty : ℚ))
    (hc : c₁ = c₀ + ∑ k : K, (xs k).outlay) :
    pnl n₁ t c₁ - pnl n₀ s c₀ =
      n₀*(t-s) + ∑ k : K, (xs k).endGain t := by
  have h : ∀ k, (xs k).endGain t = ((xs k).qty : ℚ)*t - (xs k).outlay := by
    intro k; unfold Fill.endGain Fill.outlay; ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  unfold pnl; rw [hq, hc]; ring

/- 回执实例：付 102 买入，净收 102 卖出，真实提走 102。两个 price 是成交价；
下文的 3 与 0 只是重估值，绝不虚构卖出。 -/
def buy : Fill := ⟨10, 10, 2, by decide, by decide, by decide⟩
def sell : Fill := ⟨-5, 21, 3, by decide, by decide, by decide⟩

example :
    let p : ℚ := 102
    let cash1 := p - buy.outlay
    let cash2 := cash1 - sell.outlay
    let w : ℚ := 102
    let cash3 := cash2 - w
    let cf := buy.outlay + sell.outlay
    buy.qty + sell.qty = 5 ∧
    cash1 = 0 ∧ cash2 = 102 ∧ cf = 0 ∧ cash3 = 0 ∧
    cash3 + cf + w = p ∧
    cumulative 5 21 cash3 w p = 105 ∧ cumulative 5 3 cash3 w p = 15 ∧
    cumulative 5 3 cash3 w p - cumulative 5 21 cash3 w p = -90 ∧
    cumulative 5 0 cash3 w p = 0 ∧ ¬ (3:ℚ) ≤ cash3 := by decide +kernel

end StockExposure

#print axioms StockExposure.book_projection
#print axioms StockExposure.pure_move
#print axioms StockExposure.insensitive_iff_no_shares
#print axioms StockExposure.nonnegative_at_all_marks_iff
#print axioms StockExposure.drawdown_floor
#print axioms StockExposure.recovered_iff
#print axioms StockExposure.withdrawn_floor
#print axioms StockExposure.aggregate_at_zero
#print axioms StockExposure.pooled_cash
#print axioms StockExposure.partition_once
#print axioms StockExposure.aggregate_move
#print axioms StockExposure.with_fills
