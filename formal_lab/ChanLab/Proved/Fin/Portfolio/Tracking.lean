module

public import ChanLab.Proved.Signal.AmericanCRR
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# OF2：多重看涨替代持股，钱差在哪里？

同一情景、同一比较时段，逐重使用实际数量及两端可比价格；其间持仓不变，
无换约、调仓或其他现金流。每重只记一次，金额用同一币种。张数乘合约乘数
才是可与股数比较的量。这里研究首尾损益，不从结构信号推定成交。
-/

namespace ChanLab.Fin.Portfolio

open ChanLab.Signal.AmericanCRR
open scoped BigOperators

@[expose] public section

/-- 股价、行权价、期权报价均为元/股；乘数为股/张。两种费用分别是整个时段
该重期权、对照正股的总费用（元），不再乘张数或股数。 -/
structure TrackingLeg where
  contracts : Nat
  multiplier : ℚ
  shares : ℚ
  strike : ℚ
  spotIn : ℚ
  spotOut : ℚ
  premiumIn : ℚ
  premiumOut : ℚ
  optionFees : ℚ
  stockFees : ℚ

namespace TrackingLeg

def units (l : TrackingLeg) : ℚ := l.contracts * l.multiplier

def stockPnL (l : TrackingLeg) : ℚ :=
  l.shares * (l.spotOut - l.spotIn) - l.stockFees

def optionPnL (l : TrackingLeg) : ℚ :=
  l.units * (l.premiumOut - l.premiumIn) - l.optionFees

def intrinsicGap (l : TrackingLeg) : ℚ :=
  l.units * (callIntrinsic l.strike l.spotOut - callIntrinsic l.strike l.spotIn) -
    l.shares * (l.spotOut - l.spotIn)

/-- 每股时间价值取报价减内在价值；下式给出整重的变动金额。 -/
def timeValueChange (l : TrackingLeg) : ℚ :=
  l.units * ((l.premiumOut - callIntrinsic l.strike l.spotOut) -
    (l.premiumIn - callIntrinsic l.strike l.spotIn))

def feeGap (l : TrackingLeg) : ℚ := l.optionFees - l.stockFees

end TrackingLeg

/-- 两级各配一股、一张、乘数一，费用为零。两张看涨同标的、末时到期；
第一重入场已实值，第二重由价外转为实值。 -/
def twoLevelLeg : Bool → TrackingLeg
  | false => ⟨1, 1, 1, 90, 100, 110, 12, callIntrinsic 90 110, 0, 0⟩
  | true  => ⟨1, 1, 1, 105, 100, 110, 2, callIntrinsic 105 110, 0, 0⟩

end

public section

variable {J : Type*}

/-- N：给定两端账面量，期权减正股的净损益差逐重分为内在差、时间价值变动和费用差。 -/
theorem multiDifference (js : Finset J) (legs : J → TrackingLeg) :
    (∑ j ∈ js, (legs j).optionPnL) - (∑ j ∈ js, (legs j).stockPnL) =
    (∑ j ∈ js, (legs j).intrinsicGap) + (∑ j ∈ js, (legs j).timeValueChange) -
      (∑ j ∈ js, (legs j).feeGap) := by
  have each (l : TrackingLeg) : l.optionPnL - l.stockPnL =
      l.intrinsicGap + l.timeValueChange - l.feeGap := by
    unfold TrackingLeg.optionPnL TrackingLeg.stockPnL TrackingLeg.intrinsicGap
      TrackingLeg.timeValueChange TrackingLeg.feeGap
    ring
  simpa [Finset.sum_sub_distrib, Finset.sum_add_distrib] using
    Finset.sum_congr (s₁ := js) rfl (fun j _ => each (legs j))

/-- M（看涨内在价值）：逐重正量匹配且各自严格上涨时，某一重少跟的涨幅
不能由别重补回。等价只涉及内在部分，未消去时间价值或费用。 -/
theorem multiIntrinsicTracks (js : Finset J) (legs : J → TrackingLeg)
    (qty : ∀ j ∈ js, 0 < (legs j).units ∧ (legs j).shares = (legs j).units)
    (rise : ∀ j ∈ js, (legs j).spotIn < (legs j).spotOut) :
    (∑ j ∈ js, (legs j).intrinsicGap) = 0 ↔
      ∀ j ∈ js, (legs j).strike ≤ (legs j).spotIn := by
  have intrinsicRise (k a b : ℚ) (hab : a < b) :
      callIntrinsic k b - callIntrinsic k a ≤ b - a ∧
        (callIntrinsic k b - callIntrinsic k a = b - a ↔ k ≤ a) := by
    unfold callIntrinsic
    by_cases ha : k ≤ a
    · rw [max_eq_left (by linarith : 0 ≤ b - k), max_eq_left (by linarith : 0 ≤ a - k)]
      constructor <;> simp [ha]
    · rw [max_eq_right (by linarith : a - k ≤ 0)]
      by_cases hb : k ≤ b
      · rw [max_eq_left (by linarith : 0 ≤ b - k)]
        constructor <;> simp [ha] <;> linarith
      · rw [max_eq_right (by linarith : b - k ≤ 0)]
        constructor <;> simp [ha] <;> linarith
  have each (j) (hj : j ∈ js) : (legs j).intrinsicGap ≤ 0 ∧
      ((legs j).intrinsicGap = 0 ↔ (legs j).strike ≤ (legs j).spotIn) := by
    obtain ⟨hle, heq⟩ := intrinsicRise _ _ _ (rise j hj)
    unfold TrackingLeg.intrinsicGap
    rw [(qty j hj).2, sub_nonpos, sub_eq_zero]
    exact ⟨mul_le_mul_of_nonneg_left hle (qty j hj).1.le,
      (mul_right_inj' (ne_of_gt (qty j hj).1)).trans heq⟩
  rw [Finset.sum_eq_zero_iff_of_nonpos (fun j hj => (each j hj).1)]
  exact forall₂_congr fun j hj => (each j hj).2

/-- M（两级到期见证）：正股赚 20，期权赚 11；差额 −9 中内在少跟 5、时间价值少 4。 -/
theorem twoLevelTracking :
    (∑ j : Bool, (twoLevelLeg j).stockPnL) = 20 ∧
    (∑ j : Bool, (twoLevelLeg j).optionPnL) = 11 ∧
    (∑ j : Bool, (twoLevelLeg j).intrinsicGap) = -5 ∧
    (∑ j : Bool, (twoLevelLeg j).timeValueChange) = -4 := by
  decide +kernel

end
end ChanLab.Fin.Portfolio
