module

public import ChanLab.Proved.Signal.AmericanCRR
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators

/-!
# OF4：逐腿都能归零，是否能同时归零？

情景是整条可行行情。入场支出是实成张数 × 乘数 × 入价加买费，净回款扣除
不可避免的退出费用，均为同币种的整重金额。纯期权多头买持期间没有其他现金流。
非负前提施加在净回款上：花 2 买入、到期毛收 0 仍须交费 1，实际亏 3。
-/

namespace ChanLab.Fin.Portfolio

open ChanLab.Signal.AmericanCRR
open scoped BigOperators

@[expose] public section

variable {J Ω : Type*}

/-- 正数表示亏损。所有腿共享情景 ω，但可从这条行情读取不同日期的价格。 -/
def loss (js : Finset J) (entry : J → ℚ) (net : J → Ω → ℚ) (ω : Ω) : ℚ :=
  (∑ j ∈ js, entry j) - ∑ j ∈ js, net j ω

/-- 同标的、同日同结算价的看涨；没有额外退出费。units 是张数乘股/张。 -/
def callReceipt (units strike : J → ℚ) (spot : Ω → ℚ) (j : J) (ω : Ω) : ℚ :=
  units j * callIntrinsic (strike j) (spot ω)

/-- 行权价 10，两个到期日的可行价格对恰为 (9,13)、(13,9)，每腿一单位。 -/
def twoDateReceipt (j ω : Bool) : ℚ := callIntrinsic 10 (if j = ω then 9 else 13)

/-- 一腿入场花 2，终价 10 + q，行权价 10。可行情景在定理中限定 q > 0。 -/
def nearStrikeLoss (q : ℚ) : ℚ :=
  loss {()} (fun _ => 2) (fun _ s => callIntrinsic 10 s) (10 + q)

end

public section

variable {J Ω : Type*}

/-- N：同一情景各腿净回款非负时，入场总支出是亏损上界；等号刻画逐腿净回款为零。 -/
theorem lossBound (js : Finset J) (entry : J → ℚ) (net : J → Ω → ℚ) (ω : Ω)
    (hn : ∀ j ∈ js, 0 ≤ net j ω) :
    loss js entry net ω ≤ (∑ j ∈ js, entry j) ∧
      (loss js entry net ω = (∑ j ∈ js, entry j) ↔ ∀ j ∈ js, net j ω = 0) := by
  unfold loss
  exact ⟨sub_le_self _ (Finset.sum_nonneg hn), sub_eq_self.trans (Finset.sum_eq_zero_iff_of_nonneg hn)⟩

/-- N：要能亏掉全部入场款，必须存在同一个可行情景；不能逐腿各挑一个情景。 -/
theorem attainable (js : Finset J) (entry : J → ℚ) (net : J → Ω → ℚ)
    (hn : ∀ ω j, j ∈ js → 0 ≤ net j ω) :
    (∃ ω, loss js entry net ω = ∑ j ∈ js, entry j) ↔
      ∃ ω, ∀ j ∈ js, net j ω = 0 :=
  exists_congr fun ω => (lossBound js entry net ω (hn ω)).2

/-- M（同日看涨）：非空有限组的每腿都能归零就足够；取最低行权价那一腿归零的行情。 -/
theorem callsSynchronized (js : Finset J) (hne : js.Nonempty)
    (units strike entry : J → ℚ) (spot : Ω → ℚ) (hu : ∀ j ∈ js, 0 < units j) :
    (∃ ω, loss js entry (callReceipt units strike spot) ω = ∑ j ∈ js, entry j) ↔
      ∀ j ∈ js, ∃ ω, callReceipt units strike spot j ω = 0 := by
  have zeroAt (j ω) (hj : j ∈ js) :
      callReceipt units strike spot j ω = 0 ↔ spot ω ≤ strike j := by
    simp [callReceipt, callIntrinsic, ne_of_gt (hu j hj)]
  rw [attainable js entry (callReceipt units strike spot)
    (fun ω j hj => mul_nonneg (hu j hj).le (le_max_right _ _))]
  constructor
  · rintro ⟨ω, hω⟩ j hj
    exact ⟨ω, hω j hj⟩
  · intro each
    obtain ⟨j, hj, hmin⟩ := js.exists_min_image strike hne
    obtain ⟨ω, hω⟩ := each j hj
    have hp := (zeroAt j ω hj).mp hω
    exact ⟨ω, fun i hi => (zeroAt i ω hi).mpr (hp.trans (hmin i hi))⟩

/-- M（异日两行情）：花 4，两腿分别可归零，但任一行情都只亏 1。 -/
theorem twoExpiries :
    (∑ _ : Bool, (2 : ℚ)) = 4 ∧ (∀ j : Bool, ∃ ω, twoDateReceipt j ω = 0) ∧
    (∀ ω : Bool, loss Finset.univ (fun _ => 2) twoDateReceipt ω = 1) := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro j
    exact ⟨j, by simp [twoDateReceipt, callIntrinsic]; norm_num⟩
  · intro ω
    cases ω <;> decide +kernel

/-- M（严格高于行权价的有理终价）：每条行情都亏不到 2，但任一更小的界都可突破。 -/
theorem sharpButNotMaximum :
    (∀ q : ℚ, 0 < q → nearStrikeLoss q < 2) ∧
    ∀ ε : ℚ, 0 < ε → ∃ q : ℚ, 0 < q ∧ 2 - ε < nearStrikeLoss q := by
  constructor
  · intro q hq
    simp [nearStrikeLoss, loss, callIntrinsic, max_eq_left hq.le, hq]
  · intro ε hε
    refine ⟨ε / 2, by positivity, ?_⟩
    have h : 0 ≤ ε / 2 := by positivity
    simp [nearStrikeLoss, loss, callIntrinsic, max_eq_left h]
    linarith

end
end ChanLab.Fin.Portfolio
