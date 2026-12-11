module

public import ChanLab.Proved.Fin.Portfolio.JointLoss
public import ChanLab.Proved.Fin.FundFills
public import ChanLab.Proved.Fin.Prefix.Execution
public import Mathlib.Data.Finset.Max

/-! # TO4-4/5：同一重的实付、实际退出和损失
`A`、`V`、`L` 都以整重同币金额计。损失有符号（负数为盈利）。
场景调用方把两账绑在同一标的、同一可行路径及比较时刻；不把独立边际作联合支持。
-/
namespace ChanLab.Fin.OptionExit
@[expose] public section

/-- 既有组合损失在单重、单情景上的直接读数。 -/
def paidLoss (A V : ℚ) : ℚ :=
  ChanLab.Fin.Portfolio.loss {()} (fun _ => A) (fun _ (_ : Unit) => V) ()

@[simp] theorem paidLoss_eq (A V : ℚ) : paidLoss A V = A - V := by
  simp [paidLoss, ChanLab.Fin.Portfolio.loss]

/-- 有这一次的实际净回款时，只需比较它和当次的回本差额。 -/
theorem actual_iff (A V L : ℚ) : paidLoss A V < L ↔ A - L < V := by
  rw [paidLoss_eq]; constructor <;> intro h <;> linarith

theorem actual_le_iff (A V L : ℚ) : paidLoss A V ≤ L ↔ A - L ≤ V := by
  rw [paidLoss_eq]; constructor <;> intro h <;> linarith

/-- 固定正股退出损失；量词包含零，不预设给定市场内有零回款路径。 -/
theorem allNet_iff (A L : ℚ) : (∀ V : ℚ, 0 ≤ V → paidLoss A V < L) ↔ A < L := by
  constructor
  · intro h; simpa using h 0 le_rfl
  · intro h V hV; rw [paidLoss_eq]; linarith

theorem allNet_le_iff (A L : ℚ) : (∀ V : ℚ, 0 ≤ V → paidLoss A V ≤ L) ↔ A ≤ L := by
  constructor
  · intro h; simpa using h 0 le_rfl
  · intro h V hV; rw [paidLoss_eq]; linarith

/-- A=L 时零回款打平，严格少亏恰好要求正回款。 -/
theorem equalBoundary (L V : ℚ) : paidLoss L 0 = L ∧ (paidLoss L V < L ↔ 0 < V) := by
  simp

/-- 有限非空联合支持：只需一项最小值，保留每条路径上的配对。 -/
def pairedThreshold {Ω : Type*} (s : Finset Ω) (hs : s.Nonempty) (V L : Ω → ℚ) : ℚ :=
  (s.image fun ω => L ω + V ω).min' (hs.image _)

theorem paired_iff {Ω : Type*} (s : Finset Ω) (hs : s.Nonempty) (A : ℚ) (V L : Ω → ℚ) :
    (∀ ω ∈ s, paidLoss A (V ω) < L ω) ↔ A < pairedThreshold s hs V L := by
  unfold pairedThreshold
  rw [Finset.lt_min'_iff]
  constructor
  · intro h y hy
    obtain ⟨ω,hω,rfl⟩ := Finset.mem_image.mp hy
    have e := (actual_iff ..).mp (h ω hω)
    linarith
  · intro h ω hω
    have hy : L ω + V ω ∈ s.image (fun t => L t + V t) := Finset.mem_image_of_mem _ hω
    have e := @h (L ω + V ω) hy
    rw [paidLoss_eq]; linarith

/-- 不多亏保留边界等号；仍在同一条路径上合计两账。 -/
theorem paired_le_iff {Ω : Type*} (s : Finset Ω) (hs : s.Nonempty) (A : ℚ) (V L : Ω → ℚ) :
    (∀ w ∈ s, paidLoss A (V w) ≤ L w) ↔ A ≤ pairedThreshold s hs V L := by
  unfold pairedThreshold
  rw [Finset.le_min'_iff]
  simp only [paidLoss_eq]
  constructor
  · intro h y hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    linarith [h w hw]
  · intro h w hw
    have h' := h (L w+V w) (Finset.mem_image_of_mem (fun x => L x+V x) hw)
    linarith

/-- 现金交收看涨持至到期，正股同日以参考价 S 足量退出。用整重金额显式分配两边费用；
U 是实成张数乘股/张。可对连续价格直接筛出严格少亏的区间，不假设 Delta 恒定。 -/
theorem expiryRegions (A U K Q p S stockFees expiryFee : ℚ) (hu : 0 ≤ U) :
    paidLoss A (U * ChanLab.Signal.AmericanCRR.callIntrinsic K S - expiryFee) <
        Q*(p-S) + stockFees ↔
      Q*S < Q*p + stockFees - A - expiryFee ∨
      A + expiryFee + U*K - Q*p - stockFees < (U-Q)*S := by
  rw [paidLoss_eq]
  unfold ChanLab.Signal.AmericanCRR.callIntrinsic
  by_cases h : S ≤ K
  · rw [max_eq_right (sub_nonpos.mpr h),mul_zero]
    have hu' := mul_le_mul_of_nonneg_left h hu
    constructor
    · intro h₀; left; linarith
    · rintro (h₀|h₀) <;> linarith
  · have hk := le_of_not_ge h
    rw [max_eq_left (sub_nonneg.mpr hk)]
    have hu' := mul_le_mul_of_nonneg_left hk hu
    constructor
    · intro h₀; right; linarith
    · rintro (h₀|h₀) <;> linarith

namespace OptionClose
open ChanLab.Fin.Prefix ChanLab.Fin.ExpiryRenewal

/-- 买后不动仓，退出可为实际卖出或强制到期。两者的原执行入口各自判定。 -/
inductive ExitLeg where
  | sale (f : Fill)
  | expiry (r : Roll)
def ExitLeg.action : ExitLeg → Action | .sale f => .sell f | .expiry r => .expiry r
def ExitLeg.flat (e : ExitLeg) (s : Seat) : Prop :=
  match e with | .sale f => f.qty = s.b.oldN | .expiry _ => True
def ExitLeg.net (e : ExitLeg) (s : Seat) : ℚ :=
  match e with | .sale f => f.gross-f.fee | .expiry r => proceeds r.t r.x s.b-r.x.fee

/-- 从同一合约的空仓实买到完整实退。读取原账 netCost 的增量，适用于任意初始累计账。
成交不足、错约/错到期或仅剩余仓位的情形不满足此回执。 -/
theorem actualReceipt (s : Seat) (f : Fill) (e : ExitLeg)
    (h₀ : s.b.oldN = 0) (hb : (Action.buy f).filled s)
    (he : e.action.filled ((Action.buy f).execute s).2)
    (hf : e.flat ((Action.buy f).execute s).2) :
    let held := ((Action.buy f).execute s).2
    let out := (e.action.execute held).2
    held.b.oldN = f.qty ∧ out.b.oldN = 0 ∧
      out.b.netCost - s.b.netCost = paidLoss (f.gross+f.fee) (e.net held) := by
  dsimp only
  have b := (execute_receipt _ _).2 hb
  have x := (execute_receipt _ _).2 he
  rw [x,b]
  rw [b] at hf
  cases e with
  | sale g =>
    change g.qty = s.b.oldN + f.qty at hf
    simp [ExitLeg.action,ExitLeg.net,Action.trial,Book.netCost,hf,h₀]
    ring
  | expiry r =>
    simp [ExitLeg.action,ExitLeg.net,Action.trial,Roll.middle,posted,Book.netCost,h₀]
    ring

end OptionClose

namespace Stock
open FundFills

/-- 单重一买一卖的实际单片。买单会受现金、手数、深度约束；卖单只报已有股份。
两边限价在此作为参数，不用成交价倒推出卖出信号。 -/
def buy (v : Venue) (principal limit price : ℚ) (n depth : Nat) : Book :=
  let b := fresh principal
  post v b .buy price (fill v b ⟨.buy,n,limit⟩ price depth)

def sell (v : Venue) (b : Book) (limit price : ℚ) (depth : Nat) : Book :=
  post v b .sell price (fill v b ⟨.sell,b.shares,limit⟩ price depth)

/-- 仅当正数 n 股确已买入并全部售出，才给这一完整比较的损失。 -/
def closedLoss (n : Nat) (b : Book) : Option ℚ :=
  if 0 < n ∧ b.qtyBought = n ∧ b.qtySold = n ∧ b.shares = 0 then some (cf b) else none

/-- 原股全量两片的含费损失；不能用残仓的 cf 当作已平损失。 -/
theorem bothFull (v : Venue) (P p X buyLimit sellLimit : ℚ) (n d₀ d₁ : Nat) (hn : 0 < n)
    (hbuy : fill v (fresh P) ⟨.buy,n,buyLimit⟩ p d₀ = n)
    (hsell : fill v (buy v P buyLimit p n d₀) ⟨.sell,n,sellLimit⟩ X d₁ = n) :
    closedLoss n (sell v (buy v P buyLimit p n d₀) sellLimit X d₁) =
      some (n*(p-X) + charge v .buy p n + charge v .sell X n) := by
  have hs : (buy v P buyLimit p n d₀).shares = n := by
    rw [buy,hbuy]; exact Nat.zero_add n
  rw [sell,hs,hsell,buy,hbuy]
  simp [closedLoss,post,fresh,cf,hn]; ring

end Stock

open ChanLab.Fin.Prefix FundFills

/-- 同一标的、路径及时刻由调用方配对。两次正股实成与期权买入、平仓回执齐全时，
从头寸净成本的实际增量比较股账含费损失；途中没有其它现金流。 -/
theorem compareClosed_iff (s : Seat) (f : Fill) (e : OptionClose.ExitLeg)
    (v : Venue) (P p X buyLimit sellLimit : ℚ) (n d₀ d₁ : Nat)
    (hz : s.b.oldN = 0) (hb : (Action.buy f).filled s)
    (he : e.action.filled ((Action.buy f).execute s).2) (hf : e.flat ((Action.buy f).execute s).2)
    (hn : 0 < n) (hi : fill v (fresh P) ⟨.buy,n,buyLimit⟩ p d₀ = n)
    (ho : fill v (Stock.buy v P buyLimit p n d₀) ⟨.sell,n,sellLimit⟩ X d₁ = n) :
    let held := ((Action.buy f).execute s).2
    let out := (e.action.execute held).2
    let L := n*(p-X) + charge v .buy p n + charge v .sell X n
    Stock.closedLoss n (Stock.sell v (Stock.buy v P buyLimit p n d₀) sellLimit X d₁) = some L ∧
      (out.b.netCost - s.b.netCost < L ↔ (f.gross + f.fee) - L < e.net held) := by
  dsimp only
  refine ⟨Stock.bothFull v P p X buyLimit sellLimit n d₀ d₁ hn hi ho, ?_⟩
  rw [(OptionClose.actualReceipt s f e hz hb he hf).2.2, actual_iff]

end
end ChanLab.Fin.OptionExit
