module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# 美式期权 CRR 二叉树定价模型与全部基础性质（#2634 猜想第三批壬）

本模块在有理数价格载体 `ℚ` 上形式化美式期权与欧式期权的 Cox-Ross-Rubinstein（CRR）二叉树模型，
作为期权 K 线一致性研究的具体实例层，并为下游研究（如比价 `C / S`、价值度、合成正股与平价不等式）
提供可直接引用的性质库。

主要结论（全部经内核证明，无未决项）：
1. 风险中性概率 `p = (R - d) / (u - d) ∈ (0, 1)` 且 `p * u + (1 - p) * d = R`；
2. 单调性：美式/欧式看涨对 `S` 单调不减，看跌对 `S` 单调不增；
   严格单调的精确条件：看涨在 `K < u^n * S₂` 上严格递增，看跌在 `d^n * S₁ < K` 上严格递减；
3. 差分 Delta 界：看涨割线差分与树上单步对冲 Delta 均落入 `[0, 1]`，看跌均落入 `[-1, 0]`；
4. 凸性与差分 Gamma 非负：美式/欧式看涨与看跌对 `S` 均凸，三点割线斜率单调不减且二阶中心差非负（`Γ ≥ 0`）；
5. 价值界：`max (S - K) 0 ≤ C ≤ S`（`S ≥ 0`），`max (K - S) 0 ≤ P ≤ K`（`R ≥ 1, S ≥ 0`）；
6. 无股息（`R ≥ 1`）时美式看涨恒等于欧式看涨，不提前行权；
7. 正利率（`R > 1`）时美式看跌存在非空提前行权区 `0 < S ≤ K * (1 - 1 / R)`，区内 `P = K - S`；
8. 欧式平价等式 `C_E - P_E = S - K / R^n` 与美式平价不等式 `S - K ≤ C_A - P_A ≤ S - K / R^n`（`R ≥ 1, S ≥ 0`）；
9. 剩余步数增加时美式价值单调不减（时间价值非负）；
10. 有效杠杆：看涨期权的单步对冲杠杆 `Ω = Δ_node * S / C ≥ 1`（`R ≥ 1, C > 0`），
    以及任意割线差分杠杆 `secantDelta * S₁ / C(S₁) ≥ 1`（`0 < S₁ < S₂, C(S₁) > 0`）。
-/

namespace ChanLab.Signal.AmericanCRR

@[expose] public section

/-- CRR 二叉树有理数参数：每步上涨因子 `u`、下跌因子 `d`、无风险单步增长 `R`、行权价 `K`。
无套利条件 `0 < d < R < u` 与正行权价 `0 < K`。 -/
structure CRRParams where
  u : ℚ
  d : ℚ
  R : ℚ
  K : ℚ
  hd_pos : 0 < d
  hd_lt_R : d < R
  hR_lt_u : R < u
  hK_pos : 0 < K

/-- 风险中性上涨概率 `p = (R - d) / (u - d)`。 -/
def CRRParams.p (P : CRRParams) : ℚ := (P.R - P.d) / (P.u - P.d)

/-- 风险中性下跌概率 `q = 1 - p = (u - R) / (u - d)`。 -/
def CRRParams.q (P : CRRParams) : ℚ := (P.u - P.R) / (P.u - P.d)

/-- 看涨期权内在价值 `max (S - K) 0`。 -/
def callIntrinsic (K S : ℚ) : ℚ := max (S - K) 0

/-- 看跌期权内在价值 `max (K - S) 0`。 -/
def putIntrinsic (K S : ℚ) : ℚ := max (K - S) 0

/-- 一般 payoff 的欧式 CRR 二叉树定价（按剩余步数 `n` 倒推）。 -/
def crrEuro (P : CRRParams) (payoff : ℚ → ℚ) : Nat → ℚ → ℚ
  | 0, S => payoff S
  | n + 1, S =>
    (P.p * crrEuro P payoff n (P.u * S) + P.q * crrEuro P payoff n (P.d * S)) / P.R

/-- 一般 payoff 的美式 CRR 二叉树定价（每节点取立即行权与继续持有贴现期望的较大者）。 -/
def crrAmer (P : CRRParams) (payoff : ℚ → ℚ) : Nat → ℚ → ℚ
  | 0, S => payoff S
  | n + 1, S =>
    max (payoff S)
      ((P.p * crrAmer P payoff n (P.u * S) + P.q * crrAmer P payoff n (P.d * S)) / P.R)

/-- 欧式看涨期权 CRR 价格。 -/
def euroCall (P : CRRParams) (n : Nat) (S : ℚ) : ℚ :=
  crrEuro P (callIntrinsic P.K) n S

/-- 欧式看跌期权 CRR 价格。 -/
def euroPut (P : CRRParams) (n : Nat) (S : ℚ) : ℚ :=
  crrEuro P (putIntrinsic P.K) n S

/-- 美式看涨期权 CRR 价格。 -/
def amerCall (P : CRRParams) (n : Nat) (S : ℚ) : ℚ :=
  crrAmer P (callIntrinsic P.K) n S

/-- 美式看跌期权 CRR 价格。 -/
def amerPut (P : CRRParams) (n : Nat) (S : ℚ) : ℚ :=
  crrAmer P (putIntrinsic P.K) n S

/-- 任意两价位 `S₁, S₂` 间的割线差分斜率（离散 Delta）。 -/
def secantDelta (f : ℚ → ℚ) (S₁ S₂ : ℚ) : ℚ :=
  (f S₂ - f S₁) / (S₂ - S₁)

/-- 二叉树单步对冲比率 `Δ = (V(uS) - V(dS)) / ((u - d) * S)`。 -/
def nodeDelta (Vnext : ℚ → ℚ) (P : CRRParams) (S : ℚ) : ℚ :=
  (Vnext (P.u * S) - Vnext (P.d * S)) / ((P.u - P.d) * S)

/-- 美式看涨在剩余 `n + 1` 步处的有效杠杆 `Ω = Δ_node * S / C`。 -/
def amerCallLeverage (P : CRRParams) (n : Nat) (S : ℚ) : ℚ :=
  nodeDelta (amerCall P n) P S * S / amerCall P (n + 1) S

/-- 美式看跌提前行权区谓词：正价、实值且期权价值恰好等于立即行权价值 `K - S`。 -/
def earlyExercisePut (P : CRRParams) (n : Nat) (S : ℚ) : Prop :=
  0 < S ∧ S < P.K ∧ amerPut P n S = P.K - S

/-- 有理数函数凸性谓词。 -/
def IsConvexQ (f : ℚ → ℚ) : Prop :=
  ∀ t : ℚ, 0 ≤ t → t ≤ 1 → ∀ S₁ S₂ : ℚ,
    f (t * S₁ + (1 - t) * S₂) ≤ t * f S₁ + (1 - t) * f S₂

end

public section

/-! ## 一、无套利参数与风险中性测度恒等式 -/

theorem CRRParams.hR_pos (P : CRRParams) : 0 < P.R :=
  lt_trans P.hd_pos P.hd_lt_R

theorem CRRParams.hu_pos (P : CRRParams) : 0 < P.u :=
  lt_trans P.hR_pos P.hR_lt_u

theorem CRRParams.hd_lt_u (P : CRRParams) : P.d < P.u :=
  lt_trans P.hd_lt_R P.hR_lt_u

theorem CRRParams.u_sub_d_pos (P : CRRParams) : 0 < P.u - P.d :=
  sub_pos.mpr P.hd_lt_u

theorem CRRParams.p_pos (P : CRRParams) : 0 < P.p :=
  div_pos (sub_pos.mpr P.hd_lt_R) P.u_sub_d_pos

theorem CRRParams.q_pos (P : CRRParams) : 0 < P.q :=
  div_pos (sub_pos.mpr P.hR_lt_u) P.u_sub_d_pos

theorem CRRParams.p_add_q (P : CRRParams) : P.p + P.q = 1 := by
  unfold CRRParams.p CRRParams.q
  have hne : P.u - P.d ≠ 0 := ne_of_gt P.u_sub_d_pos
  field_simp [hne]
  ring

theorem CRRParams.p_lt_one (P : CRRParams) : P.p < 1 := by
  have h1 := P.p_add_q
  have h2 := P.q_pos
  linarith

theorem CRRParams.q_lt_one (P : CRRParams) : P.q < 1 := by
  have h1 := P.p_add_q
  have h2 := P.p_pos
  linarith

theorem CRRParams.p_mul_u_add_q_mul_d (P : CRRParams) : P.p * P.u + P.q * P.d = P.R := by
  unfold CRRParams.p CRRParams.q
  have hne : P.u - P.d ≠ 0 := ne_of_gt P.u_sub_d_pos
  field_simp [hne]
  ring

/-! ## 二、通用单调性、欧式美式比较与到期退化 -/

theorem amerCall_zero_steps_eq_intrinsic (P : CRRParams) (S : ℚ) :
    amerCall P 0 S = max (S - P.K) 0 := rfl

theorem amerPut_zero_steps_eq_intrinsic (P : CRRParams) (S : ℚ) :
    amerPut P 0 S = max (P.K - S) 0 := rfl

theorem crrEuro_le_crrAmer (P : CRRParams) (payoff : ℚ → ℚ) :
    ∀ n S, crrEuro P payoff n S ≤ crrAmer P payoff n S
  | 0, _ => le_rfl
  | n + 1, S => by
    unfold crrEuro crrAmer
    refine le_trans ?_ (le_max_right _ _)
    have hp := le_of_lt P.p_pos
    have hq := le_of_lt P.q_pos
    have hR := P.hR_pos
    have hu := crrEuro_le_crrAmer P payoff n (P.u * S)
    have hd := crrEuro_le_crrAmer P payoff n (P.d * S)
    exact div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hu hp) (mul_le_mul_of_nonneg_left hd hq))
      (le_of_lt hR)

theorem crrEuro_mono (P : CRRParams) (payoff : ℚ → ℚ)
    (hmono : Monotone payoff) : ∀ n, Monotone (crrEuro P payoff n)
  | 0 => hmono
  | n + 1 => by
    intro S₁ S₂ hle
    unfold crrEuro
    have ih := crrEuro_mono P payoff hmono n
    have hu := ih (mul_le_mul_of_nonneg_left hle (le_of_lt P.hu_pos))
    have hd := ih (mul_le_mul_of_nonneg_left hle (le_of_lt P.hd_pos))
    exact div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hu (le_of_lt P.p_pos))
        (mul_le_mul_of_nonneg_left hd (le_of_lt P.q_pos)))
      (le_of_lt P.hR_pos)

theorem crrAmer_mono (P : CRRParams) (payoff : ℚ → ℚ)
    (hmono : Monotone payoff) : ∀ n, Monotone (crrAmer P payoff n)
  | 0 => hmono
  | n + 1 => by
    intro S₁ S₂ hle
    unfold crrAmer
    have ih := crrAmer_mono P payoff hmono n
    have hu := ih (mul_le_mul_of_nonneg_left hle (le_of_lt P.hu_pos))
    have hd := ih (mul_le_mul_of_nonneg_left hle (le_of_lt P.hd_pos))
    exact max_le_max (hmono hle)
      (div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left hu (le_of_lt P.p_pos))
          (mul_le_mul_of_nonneg_left hd (le_of_lt P.q_pos)))
        (le_of_lt P.hR_pos))

theorem crrEuro_anti (P : CRRParams) (payoff : ℚ → ℚ)
    (hanti : Antitone payoff) : ∀ n, Antitone (crrEuro P payoff n)
  | 0 => hanti
  | n + 1 => by
    intro S₁ S₂ hle
    unfold crrEuro
    have ih := crrEuro_anti P payoff hanti n
    have hu := ih (mul_le_mul_of_nonneg_left hle (le_of_lt P.hu_pos))
    have hd := ih (mul_le_mul_of_nonneg_left hle (le_of_lt P.hd_pos))
    exact div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hu (le_of_lt P.p_pos))
        (mul_le_mul_of_nonneg_left hd (le_of_lt P.q_pos)))
      (le_of_lt P.hR_pos)

theorem crrAmer_anti (P : CRRParams) (payoff : ℚ → ℚ)
    (hanti : Antitone payoff) : ∀ n, Antitone (crrAmer P payoff n)
  | 0 => hanti
  | n + 1 => by
    intro S₁ S₂ hle
    unfold crrAmer
    have ih := crrAmer_anti P payoff hanti n
    have hu := ih (mul_le_mul_of_nonneg_left hle (le_of_lt P.hu_pos))
    have hd := ih (mul_le_mul_of_nonneg_left hle (le_of_lt P.hd_pos))
    exact max_le_max (hanti hle)
      (div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left hu (le_of_lt P.p_pos))
          (mul_le_mul_of_nonneg_left hd (le_of_lt P.q_pos)))
        (le_of_lt P.hR_pos))

theorem callIntrinsic_mono (K : ℚ) : Monotone (callIntrinsic K) := by
  intro a b h
  exact max_le_max (sub_le_sub_right h K) le_rfl

theorem putIntrinsic_anti (K : ℚ) : Antitone (putIntrinsic K) := by
  intro a b h
  exact max_le_max (sub_le_sub_left h K) le_rfl

/-- 美式看涨对正股价 `S` 单调不减。 -/
theorem amerCall_mono (P : CRRParams) (n : Nat) : Monotone (amerCall P n) :=
  crrAmer_mono P (callIntrinsic P.K) (callIntrinsic_mono P.K) n

/-- 欧式看涨对正股价 `S` 单调不减。 -/
theorem euroCall_mono (P : CRRParams) (n : Nat) : Monotone (euroCall P n) :=
  crrEuro_mono P (callIntrinsic P.K) (callIntrinsic_mono P.K) n

/-- 美式看跌对正股价 `S` 单调不增。 -/
theorem amerPut_anti (P : CRRParams) (n : Nat) : Antitone (amerPut P n) :=
  crrAmer_anti P (putIntrinsic P.K) (putIntrinsic_anti P.K) n

/-- 欧式看跌对正股价 `S` 单调不增。 -/
theorem euroPut_anti (P : CRRParams) (n : Nat) : Antitone (euroPut P n) :=
  crrEuro_anti P (putIntrinsic P.K) (putIntrinsic_anti P.K) n

/-! ## 三、严格单调的精确条件（K1 与 K2 实例前提） -/

/-- 美式看涨严格递增条件：若 `S₁ < S₂` 且从较高价 `S₂` 经 `n` 步全涨可达实值区（`K < u^n * S₂`），
则 `amerCall P n S₁ < amerCall P n S₂`。 -/
theorem amerCall_strictMono_of_reachable (P : CRRParams) :
    ∀ (n : Nat) {S₁ S₂ : ℚ}, S₁ < S₂ → P.K < P.u ^ n * S₂ →
      amerCall P n S₁ < amerCall P n S₂
  | 0, S₁, S₂, hlt, hreach => by
    simp only [pow_zero, one_mul] at hreach
    unfold amerCall crrAmer callIntrinsic
    exact max_lt (sub_lt_sub_right hlt P.K) (sub_pos.mpr hreach) |> fun h =>
      lt_of_lt_of_le h (le_max_left _ _)
  | n + 1, S₁, S₂, hlt, hreach => by
    unfold amerCall crrAmer
    have hreach' : P.K < P.u ^ n * (P.u * S₂) := by
      simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hreach
    have hu_lt : amerCall P n (P.u * S₁) < amerCall P n (P.u * S₂) :=
      amerCall_strictMono_of_reachable P n (mul_lt_mul_of_pos_left hlt P.hu_pos) hreach'
    have hd_le : amerCall P n (P.d * S₁) ≤ amerCall P n (P.d * S₂) :=
      amerCall_mono P n (mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt P.hd_pos))
    have hcont_lt :
        (P.p * amerCall P n (P.u * S₁) + P.q * amerCall P n (P.d * S₁)) / P.R <
        (P.p * amerCall P n (P.u * S₂) + P.q * amerCall P n (P.d * S₂)) / P.R :=
      div_lt_div_of_pos_right
        (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu_lt P.p_pos)
          (mul_le_mul_of_nonneg_left hd_le (le_of_lt P.q_pos)))
        P.hR_pos
    have hcont2_pos : 0 < (P.p * amerCall P n (P.u * S₂) + P.q * amerCall P n (P.d * S₂)) / P.R := by
      have h0_le : 0 ≤ amerCall P n (P.u * S₁) := by
        cases n with
        | zero => exact le_max_right _ _
        | succ m => exact le_trans (le_max_right _ _) (le_max_left _ _)
      have hd_nonneg : 0 ≤ amerCall P n (P.d * S₂) := by
        cases n with
        | zero => exact le_max_right _ _
        | succ m => exact le_trans (le_max_right _ _) (le_max_left _ _)
      have hu2_pos : 0 < amerCall P n (P.u * S₂) := lt_of_le_of_lt h0_le hu_lt
      exact div_pos (add_pos_of_pos_of_nonneg (mul_pos P.p_pos hu2_pos)
        (mul_nonneg (le_of_lt P.q_pos) hd_nonneg)) P.hR_pos
    apply max_lt
    · unfold callIntrinsic
      apply max_lt
      · exact lt_of_lt_of_le (sub_lt_sub_right hlt P.K) (le_trans (le_max_left _ _) (le_max_left _ _))
      · exact lt_of_lt_of_le hcont2_pos (le_max_right _ _)
    · exact lt_of_lt_of_le hcont_lt (le_max_right _ _)

/-- 美式看跌严格递减条件：若 `S₁ < S₂` 且从较低价 `S₁` 经 `n` 步全跌可达实值区（`d^n * S₁ < K`），
则 `amerPut P n S₂ < amerPut P n S₁`。 -/
theorem amerPut_strictAnti_of_reachable (P : CRRParams) :
    ∀ (n : Nat) {S₁ S₂ : ℚ}, S₁ < S₂ → P.d ^ n * S₁ < P.K →
      amerPut P n S₂ < amerPut P n S₁
  | 0, S₁, S₂, hlt, hreach => by
    simp only [pow_zero, one_mul] at hreach
    unfold amerPut crrAmer putIntrinsic
    exact max_lt (sub_lt_sub_left hlt P.K) (sub_pos.mpr hreach) |> fun h =>
      lt_of_lt_of_le h (le_max_left _ _)
  | n + 1, S₁, S₂, hlt, hreach => by
    unfold amerPut crrAmer
    have hreach' : P.d ^ n * (P.d * S₁) < P.K := by
      simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hreach
    have hd_lt : amerPut P n (P.d * S₂) < amerPut P n (P.d * S₁) :=
      amerPut_strictAnti_of_reachable P n (mul_lt_mul_of_pos_left hlt P.hd_pos) hreach'
    have hu_le : amerPut P n (P.u * S₂) ≤ amerPut P n (P.u * S₁) :=
      amerPut_anti P n (mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt P.hu_pos))
    have hcont_lt :
        (P.p * amerPut P n (P.u * S₂) + P.q * amerPut P n (P.d * S₂)) / P.R <
        (P.p * amerPut P n (P.u * S₁) + P.q * amerPut P n (P.d * S₁)) / P.R :=
      div_lt_div_of_pos_right
        (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hu_le (le_of_lt P.p_pos))
          (mul_lt_mul_of_pos_left hd_lt P.q_pos))
        P.hR_pos
    have hcont1_pos : 0 < (P.p * amerPut P n (P.u * S₁) + P.q * amerPut P n (P.d * S₁)) / P.R := by
      have h0_le : 0 ≤ amerPut P n (P.d * S₂) := by
        cases n with
        | zero => exact le_max_right _ _
        | succ m => exact le_trans (le_max_right _ _) (le_max_left _ _)
      have hu_nonneg : 0 ≤ amerPut P n (P.u * S₁) := by
        cases n with
        | zero => exact le_max_right _ _
        | succ m => exact le_trans (le_max_right _ _) (le_max_left _ _)
      have hd1_pos : 0 < amerPut P n (P.d * S₁) := lt_of_le_of_lt h0_le hd_lt
      exact div_pos (add_pos_of_nonneg_of_pos
        (mul_nonneg (le_of_lt P.p_pos) hu_nonneg) (mul_pos P.q_pos hd1_pos)) P.hR_pos
    apply max_lt
    · unfold putIntrinsic
      apply max_lt
      · exact lt_of_lt_of_le (sub_lt_sub_left hlt P.K) (le_trans (le_max_left _ _) (le_max_left _ _))
      · exact lt_of_lt_of_le hcont1_pos (le_max_right _ _)
    · exact lt_of_lt_of_le hcont_lt (le_max_right _ _)

/-! ## 四、差分 Delta 界（看涨 `[0, 1]`、看跌 `[-1, 0]`） -/

/-- 美式看涨 1-Lipschitz 与单调性：`0 ≤ C(S₂) - C(S₁) ≤ S₂ - S₁`。 -/
theorem amerCall_lipschitz (P : CRRParams) :
    ∀ (n : Nat) {S₁ S₂ : ℚ}, S₁ ≤ S₂ →
      0 ≤ amerCall P n S₂ - amerCall P n S₁ ∧ amerCall P n S₂ - amerCall P n S₁ ≤ S₂ - S₁
  | 0, S₁, S₂, hle => by
    unfold amerCall crrAmer callIntrinsic
    constructor
    · exact sub_nonneg.mpr (max_le_max (sub_le_sub_right hle P.K) le_rfl)
    · have h1 : max (S₂ - P.K) 0 ≤ max (S₁ - P.K) 0 + (S₂ - S₁) := by
        apply max_le
        · have : S₁ - P.K ≤ max (S₁ - P.K) 0 := le_max_left _ _
          linarith
        · have : (0 : ℚ) ≤ max (S₁ - P.K) 0 := le_max_right _ _
          linarith
      linarith
  | n + 1, S₁, S₂, hle => by
    constructor
    · exact sub_nonneg.mpr (amerCall_mono P (n + 1) hle)
    · have ihu := (amerCall_lipschitz P n (mul_le_mul_of_nonneg_left hle (le_of_lt P.hu_pos))).2
      have ihd := (amerCall_lipschitz P n (mul_le_mul_of_nonneg_left hle (le_of_lt P.hd_pos))).2
      have hcont :
          (P.p * amerCall P n (P.u * S₂) + P.q * amerCall P n (P.d * S₂)) / P.R -
          (P.p * amerCall P n (P.u * S₁) + P.q * amerCall P n (P.d * S₁)) / P.R ≤ S₂ - S₁ := by
        have hnum :
            (P.p * amerCall P n (P.u * S₂) + P.q * amerCall P n (P.d * S₂)) -
            (P.p * amerCall P n (P.u * S₁) + P.q * amerCall P n (P.d * S₁)) ≤ P.R * (S₂ - S₁) := by
          have h1 : P.p * (amerCall P n (P.u * S₂) - amerCall P n (P.u * S₁)) ≤
              P.p * (P.u * S₂ - P.u * S₁) := mul_le_mul_of_nonneg_left ihu (le_of_lt P.p_pos)
          have h2 : P.q * (amerCall P n (P.d * S₂) - amerCall P n (P.d * S₁)) ≤
              P.q * (P.d * S₂ - P.d * S₁) := mul_le_mul_of_nonneg_left ihd (le_of_lt P.q_pos)
          have hR := P.p_mul_u_add_q_mul_d
          nlinarith
        rw [← sub_div, div_le_iff₀ P.hR_pos]
        linarith
      have hintr : callIntrinsic P.K S₂ - callIntrinsic P.K S₁ ≤ S₂ - S₁ :=
        (amerCall_lipschitz P 0 hle).2
      have hmax :
          max (callIntrinsic P.K S₂) ((P.p * amerCall P n (P.u * S₂) + P.q * amerCall P n (P.d * S₂)) / P.R) ≤
          max (callIntrinsic P.K S₁) ((P.p * amerCall P n (P.u * S₁) + P.q * amerCall P n (P.d * S₁)) / P.R) +
            (S₂ - S₁) := by
        apply max_le
        · have h1 : callIntrinsic P.K S₂ ≤ callIntrinsic P.K S₁ + (S₂ - S₁) := by linarith
          exact le_trans h1 (add_le_add (le_max_left _ _) le_rfl)
        · have h2 : (P.p * amerCall P n (P.u * S₂) + P.q * amerCall P n (P.d * S₂)) / P.R ≤
              (P.p * amerCall P n (P.u * S₁) + P.q * amerCall P n (P.d * S₁)) / P.R + (S₂ - S₁) := by linarith
          exact le_trans h2 (add_le_add (le_max_right _ _) le_rfl)
      change max (callIntrinsic P.K S₂)
          ((P.p * amerCall P n (P.u * S₂) + P.q * amerCall P n (P.d * S₂)) / P.R) -
        max (callIntrinsic P.K S₁)
          ((P.p * amerCall P n (P.u * S₁) + P.q * amerCall P n (P.d * S₁)) / P.R) ≤ S₂ - S₁
      linarith

/-- 美式看涨任意两点割线差分 Delta 落入 `[0, 1]`。 -/
theorem amerCall_secantDelta_mem (P : CRRParams) (n : Nat) {S₁ S₂ : ℚ} (hlt : S₁ < S₂) :
    0 ≤ secantDelta (amerCall P n) S₁ S₂ ∧ secantDelta (amerCall P n) S₁ S₂ ≤ 1 := by
  unfold secantDelta
  have hd := sub_pos.mpr hlt
  have ⟨h0, h1⟩ := amerCall_lipschitz P n (le_of_lt hlt)
  exact ⟨div_nonneg h0 (le_of_lt hd), (div_le_one hd).mpr h1⟩

/-- 美式看涨树上单步对冲 Delta 落入 `[0, 1]`。 -/
theorem amerCall_nodeDelta_mem (P : CRRParams) (n : Nat) {S : ℚ} (hS : 0 < S) :
    0 ≤ nodeDelta (amerCall P n) P S ∧ nodeDelta (amerCall P n) P S ≤ 1 := by
  have hlt : P.d * S < P.u * S := mul_lt_mul_of_pos_right P.hd_lt_u hS
  have heq : nodeDelta (amerCall P n) P S = secantDelta (amerCall P n) (P.d * S) (P.u * S) := by
    unfold nodeDelta secantDelta
    ring_nf
  rw [heq]
  exact amerCall_secantDelta_mem P n hlt

/-- 美式看跌 1-Lipschitz 与单调不增：`-(S₂ - S₁) ≤ P(S₂) - P(S₁) ≤ 0`。 -/
theorem amerPut_lipschitz (P : CRRParams) :
    ∀ (n : Nat) {S₁ S₂ : ℚ}, S₁ ≤ S₂ →
      -(S₂ - S₁) ≤ amerPut P n S₂ - amerPut P n S₁ ∧ amerPut P n S₂ - amerPut P n S₁ ≤ 0
  | 0, S₁, S₂, hle => by
    unfold amerPut crrAmer putIntrinsic
    constructor
    · have h1 : max (P.K - S₁) 0 ≤ max (P.K - S₂) 0 + (S₂ - S₁) := by
        apply max_le
        · have : P.K - S₂ ≤ max (P.K - S₂) 0 := le_max_left _ _
          linarith
        · have : (0 : ℚ) ≤ max (P.K - S₂) 0 := le_max_right _ _
          linarith
      linarith
    · exact sub_nonpos.mpr (max_le_max (sub_le_sub_left hle P.K) le_rfl)
  | n + 1, S₁, S₂, hle => by
    constructor
    · have ihu := (amerPut_lipschitz P n (mul_le_mul_of_nonneg_left hle (le_of_lt P.hu_pos))).1
      have ihd := (amerPut_lipschitz P n (mul_le_mul_of_nonneg_left hle (le_of_lt P.hd_pos))).1
      have hcont :
          -(S₂ - S₁) ≤
          (P.p * amerPut P n (P.u * S₂) + P.q * amerPut P n (P.d * S₂)) / P.R -
          (P.p * amerPut P n (P.u * S₁) + P.q * amerPut P n (P.d * S₁)) / P.R := by
        have hnum :
            -(P.R * (S₂ - S₁)) ≤
            (P.p * amerPut P n (P.u * S₂) + P.q * amerPut P n (P.d * S₂)) -
            (P.p * amerPut P n (P.u * S₁) + P.q * amerPut P n (P.d * S₁)) := by
          have h1 : P.p * -(P.u * S₂ - P.u * S₁) ≤
              P.p * (amerPut P n (P.u * S₂) - amerPut P n (P.u * S₁)) :=
            mul_le_mul_of_nonneg_left ihu (le_of_lt P.p_pos)
          have h2 : P.q * -(P.d * S₂ - P.d * S₁) ≤
              P.q * (amerPut P n (P.d * S₂) - amerPut P n (P.d * S₁)) :=
            mul_le_mul_of_nonneg_left ihd (le_of_lt P.q_pos)
          have hR := P.p_mul_u_add_q_mul_d
          nlinarith
        rw [← sub_div, le_div_iff₀ P.hR_pos]
        linarith
      have hintr : -(S₂ - S₁) ≤ putIntrinsic P.K S₂ - putIntrinsic P.K S₁ :=
        (amerPut_lipschitz P 0 hle).1
      have hmax :
          max (putIntrinsic P.K S₁) ((P.p * amerPut P n (P.u * S₁) + P.q * amerPut P n (P.d * S₁)) / P.R) ≤
          max (putIntrinsic P.K S₂) ((P.p * amerPut P n (P.u * S₂) + P.q * amerPut P n (P.d * S₂)) / P.R) +
            (S₂ - S₁) := by
        apply max_le
        · have h1 : putIntrinsic P.K S₁ ≤ putIntrinsic P.K S₂ + (S₂ - S₁) := by linarith
          exact le_trans h1 (add_le_add (le_max_left _ _) le_rfl)
        · have h2 : (P.p * amerPut P n (P.u * S₁) + P.q * amerPut P n (P.d * S₁)) / P.R ≤
              (P.p * amerPut P n (P.u * S₂) + P.q * amerPut P n (P.d * S₂)) / P.R + (S₂ - S₁) := by linarith
          exact le_trans h2 (add_le_add (le_max_right _ _) le_rfl)
      change -(S₂ - S₁) ≤
        max (putIntrinsic P.K S₂)
          ((P.p * amerPut P n (P.u * S₂) + P.q * amerPut P n (P.d * S₂)) / P.R) -
        max (putIntrinsic P.K S₁)
          ((P.p * amerPut P n (P.u * S₁) + P.q * amerPut P n (P.d * S₁)) / P.R)
      linarith
    · exact sub_nonpos.mpr (amerPut_anti P (n + 1) hle)

/-- 美式看跌任意两点割线差分 Delta 落入 `[-1, 0]`。 -/
theorem amerPut_secantDelta_mem (P : CRRParams) (n : Nat) {S₁ S₂ : ℚ} (hlt : S₁ < S₂) :
    -1 ≤ secantDelta (amerPut P n) S₁ S₂ ∧ secantDelta (amerPut P n) S₁ S₂ ≤ 0 := by
  unfold secantDelta
  have hd := sub_pos.mpr hlt
  have ⟨hneg, h0⟩ := amerPut_lipschitz P n (le_of_lt hlt)
  constructor
  · rw [le_div_iff₀ hd]; linarith
  · exact div_nonpos_of_nonpos_of_nonneg h0 (le_of_lt hd)

/-- 美式看跌树上单步对冲 Delta 落入 `[-1, 0]`。 -/
theorem amerPut_nodeDelta_mem (P : CRRParams) (n : Nat) {S : ℚ} (hS : 0 < S) :
    -1 ≤ nodeDelta (amerPut P n) P S ∧ nodeDelta (amerPut P n) P S ≤ 0 := by
  have hlt : P.d * S < P.u * S := mul_lt_mul_of_pos_right P.hd_lt_u hS
  have heq : nodeDelta (amerPut P n) P S = secantDelta (amerPut P n) (P.d * S) (P.u * S) := by
    unfold nodeDelta secantDelta
    ring_nf
  rw [heq]
  exact amerPut_secantDelta_mem P n hlt

/-! ## 五、对 `S` 的凸性与差分形式 `Γ ≥ 0` -/

theorem callIntrinsic_convex (K : ℚ) : IsConvexQ (callIntrinsic K) := by
  intro t ht0 ht1 S₁ S₂
  unfold callIntrinsic
  apply max_le
  · have h1 : S₁ - K ≤ max (S₁ - K) 0 := le_max_left _ _
    have h2 : S₂ - K ≤ max (S₂ - K) 0 := le_max_left _ _
    have h1' : t * (S₁ - K) ≤ t * max (S₁ - K) 0 := mul_le_mul_of_nonneg_left h1 ht0
    have h2' : (1 - t) * (S₂ - K) ≤ (1 - t) * max (S₂ - K) 0 :=
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ht1)
    linarith
  · exact add_nonneg (mul_nonneg ht0 (le_max_right _ _))
      (mul_nonneg (sub_nonneg.mpr ht1) (le_max_right _ _))

theorem putIntrinsic_convex (K : ℚ) : IsConvexQ (putIntrinsic K) := by
  intro t ht0 ht1 S₁ S₂
  unfold putIntrinsic
  apply max_le
  · have h1 : K - S₁ ≤ max (K - S₁) 0 := le_max_left _ _
    have h2 : K - S₂ ≤ max (K - S₂) 0 := le_max_left _ _
    have h1' : t * (K - S₁) ≤ t * max (K - S₁) 0 := mul_le_mul_of_nonneg_left h1 ht0
    have h2' : (1 - t) * (K - S₂) ≤ (1 - t) * max (K - S₂) 0 :=
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ht1)
    linarith
  · exact add_nonneg (mul_nonneg ht0 (le_max_right _ _))
      (mul_nonneg (sub_nonneg.mpr ht1) (le_max_right _ _))

theorem crrEuro_convex (P : CRRParams) (payoff : ℚ → ℚ) (hc : IsConvexQ payoff) :
    ∀ n, IsConvexQ (crrEuro P payoff n)
  | 0 => hc
  | n + 1 => by
    intro t ht0 ht1 S₁ S₂
    have ih := crrEuro_convex P payoff hc n t ht0 ht1
    have hu : crrEuro P payoff n (P.u * (t * S₁ + (1 - t) * S₂)) ≤
        t * crrEuro P payoff n (P.u * S₁) + (1 - t) * crrEuro P payoff n (P.u * S₂) := by
      have heq : P.u * (t * S₁ + (1 - t) * S₂) = t * (P.u * S₁) + (1 - t) * (P.u * S₂) := by ring
      rw [heq]; exact ih (P.u * S₁) (P.u * S₂)
    have hd : crrEuro P payoff n (P.d * (t * S₁ + (1 - t) * S₂)) ≤
        t * crrEuro P payoff n (P.d * S₁) + (1 - t) * crrEuro P payoff n (P.d * S₂) := by
      have heq : P.d * (t * S₁ + (1 - t) * S₂) = t * (P.d * S₁) + (1 - t) * (P.d * S₂) := by ring
      rw [heq]; exact ih (P.d * S₁) (P.d * S₂)
    unfold crrEuro
    have hRne : P.R ≠ 0 := ne_of_gt P.hR_pos
    have hnum :
        P.p * crrEuro P payoff n (P.u * (t * S₁ + (1 - t) * S₂)) +
        P.q * crrEuro P payoff n (P.d * (t * S₁ + (1 - t) * S₂)) ≤
        t * (P.p * crrEuro P payoff n (P.u * S₁) + P.q * crrEuro P payoff n (P.d * S₁)) +
        (1 - t) * (P.p * crrEuro P payoff n (P.u * S₂) + P.q * crrEuro P payoff n (P.d * S₂)) := by
      have hp := mul_le_mul_of_nonneg_left hu (le_of_lt P.p_pos)
      have hq := mul_le_mul_of_nonneg_left hd (le_of_lt P.q_pos)
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt P.hR_pos)
    calc _ ≤ _ := hdiv
      _ = t * ((P.p * crrEuro P payoff n (P.u * S₁) + P.q * crrEuro P payoff n (P.d * S₁)) / P.R) +
          (1 - t) * ((P.p * crrEuro P payoff n (P.u * S₂) + P.q * crrEuro P payoff n (P.d * S₂)) / P.R) := by
          field_simp [hRne]

theorem crrAmer_convex (P : CRRParams) (payoff : ℚ → ℚ) (hc : IsConvexQ payoff) :
    ∀ n, IsConvexQ (crrAmer P payoff n)
  | 0 => hc
  | n + 1 => by
    intro t ht0 ht1 S₁ S₂
    have ih := crrAmer_convex P payoff hc n t ht0 ht1
    have hu : crrAmer P payoff n (P.u * (t * S₁ + (1 - t) * S₂)) ≤
        t * crrAmer P payoff n (P.u * S₁) + (1 - t) * crrAmer P payoff n (P.u * S₂) := by
      have heq : P.u * (t * S₁ + (1 - t) * S₂) = t * (P.u * S₁) + (1 - t) * (P.u * S₂) := by ring
      rw [heq]; exact ih (P.u * S₁) (P.u * S₂)
    have hd : crrAmer P payoff n (P.d * (t * S₁ + (1 - t) * S₂)) ≤
        t * crrAmer P payoff n (P.d * S₁) + (1 - t) * crrAmer P payoff n (P.d * S₂) := by
      have heq : P.d * (t * S₁ + (1 - t) * S₂) = t * (P.d * S₁) + (1 - t) * (P.d * S₂) := by ring
      rw [heq]; exact ih (P.d * S₁) (P.d * S₂)
    unfold crrAmer
    apply max_le
    · exact le_trans (hc t ht0 ht1 S₁ S₂)
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht0)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht1)))
    · have hRne : P.R ≠ 0 := ne_of_gt P.hR_pos
      have hnum :
          P.p * crrAmer P payoff n (P.u * (t * S₁ + (1 - t) * S₂)) +
          P.q * crrAmer P payoff n (P.d * (t * S₁ + (1 - t) * S₂)) ≤
          t * (P.p * crrAmer P payoff n (P.u * S₁) + P.q * crrAmer P payoff n (P.d * S₁)) +
          (1 - t) * (P.p * crrAmer P payoff n (P.u * S₂) + P.q * crrAmer P payoff n (P.d * S₂)) := by
        have hp := mul_le_mul_of_nonneg_left hu (le_of_lt P.p_pos)
        have hq := mul_le_mul_of_nonneg_left hd (le_of_lt P.q_pos)
        linarith
      have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt P.hR_pos)
      have hrewrite :
          (t * (P.p * crrAmer P payoff n (P.u * S₁) + P.q * crrAmer P payoff n (P.d * S₁)) +
            (1 - t) * (P.p * crrAmer P payoff n (P.u * S₂) + P.q * crrAmer P payoff n (P.d * S₂))) / P.R =
          t * ((P.p * crrAmer P payoff n (P.u * S₁) + P.q * crrAmer P payoff n (P.d * S₁)) / P.R) +
          (1 - t) * ((P.p * crrAmer P payoff n (P.u * S₂) + P.q * crrAmer P payoff n (P.d * S₂)) / P.R) := by
        field_simp [hRne]
      rw [hrewrite] at hdiv
      exact le_trans hdiv
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr ht1)))

/-- 美式看涨关于 `S` 为凸函数。 -/
theorem amerCall_convex (P : CRRParams) (n : Nat) : IsConvexQ (amerCall P n) :=
  crrAmer_convex P (callIntrinsic P.K) (callIntrinsic_convex P.K) n

/-- 美式看跌关于 `S` 为凸函数。 -/
theorem amerPut_convex (P : CRRParams) (n : Nat) : IsConvexQ (amerPut P n) :=
  crrAmer_convex P (putIntrinsic P.K) (putIntrinsic_convex P.K) n

/-- 凸函数三点割线斜率单调不减（差分形式 `Γ ≥ 0`）。 -/
theorem convex_secantDelta_mono {f : ℚ → ℚ} (hc : IsConvexQ f) {S₁ S₂ S₃ : ℚ}
    (h12 : S₁ < S₂) (h23 : S₂ < S₃) :
    secantDelta f S₁ S₂ ≤ secantDelta f S₂ S₃ := by
  have h13 : 0 < S₃ - S₁ := by linarith
  let t : ℚ := (S₃ - S₂) / (S₃ - S₁)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt h13)
  have ht1 : t ≤ 1 := (div_le_one h13).mpr (by linarith)
  have hcomb : t * S₁ + (1 - t) * S₃ = S₂ := by
    have hne : S₃ - S₁ ≠ 0 := ne_of_gt h13
    dsimp [t]
    field_simp [hne]
    ring
  have hle := hc t ht0 ht1 S₁ S₃
  rw [hcomb] at hle
  unfold secantDelta
  have h12p : 0 < S₂ - S₁ := sub_pos.mpr h12
  have h23p : 0 < S₃ - S₂ := sub_pos.mpr h23
  rw [div_le_div_iff₀ h12p h23p]
  have hne : S₃ - S₁ ≠ 0 := ne_of_gt h13
  have h1mt : 1 - t = (S₂ - S₁) / (S₃ - S₁) := by
    dsimp [t]; field_simp [hne]; ring
  rw [h1mt] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt h13)
  have hL : (t * f S₁ + (S₂ - S₁) / (S₃ - S₁) * f S₃) * (S₃ - S₁) =
      (S₃ - S₂) * f S₁ + (S₂ - S₁) * f S₃ := by
    dsimp [t]; field_simp [hne]
  rw [hL] at hmul
  nlinarith

/-- 凸函数等距二阶中心差非负（`f(S + h) - 2 f(S) + f(S - h) ≥ 0`）。 -/
theorem convex_secondDiff_nonneg {f : ℚ → ℚ} (hc : IsConvexQ f) (S h : ℚ) :
    0 ≤ f (S + h) - 2 * f S + f (S - h) := by
  have hmid := hc (1 / 2) (by norm_num) (by norm_num) (S + h) (S - h)
  have heq : (1 / 2 : ℚ) * (S + h) + (1 - 1 / 2) * (S - h) = S := by ring
  rw [heq] at hmid
  linarith

/-- 美式看涨差分 Gamma 非负（割线斜率单调不减）。 -/
theorem amerCall_secantDelta_mono (P : CRRParams) (n : Nat) {S₁ S₂ S₃ : ℚ}
    (h12 : S₁ < S₂) (h23 : S₂ < S₃) :
    secantDelta (amerCall P n) S₁ S₂ ≤ secantDelta (amerCall P n) S₂ S₃ :=
  convex_secantDelta_mono (amerCall_convex P n) h12 h23

/-- 美式看跌差分 Gamma 非负（割线斜率单调不减）。 -/
theorem amerPut_secantDelta_mono (P : CRRParams) (n : Nat) {S₁ S₂ S₃ : ℚ}
    (h12 : S₁ < S₂) (h23 : S₂ < S₃) :
    secantDelta (amerPut P n) S₁ S₂ ≤ secantDelta (amerPut P n) S₂ S₃ :=
  convex_secantDelta_mono (amerPut_convex P n) h12 h23

/-- 美式看涨二阶中心差非负（`Γ_diff ≥ 0`）。 -/
theorem amerCall_secondDiff_nonneg (P : CRRParams) (n : Nat) (S h : ℚ) :
    0 ≤ amerCall P n (S + h) - 2 * amerCall P n S + amerCall P n (S - h) :=
  convex_secondDiff_nonneg (amerCall_convex P n) S h

/-- 美式看跌二阶中心差非负（`Γ_diff ≥ 0`）。 -/
theorem amerPut_secondDiff_nonneg (P : CRRParams) (n : Nat) (S h : ℚ) :
    0 ≤ amerPut P n (S + h) - 2 * amerPut P n S + amerPut P n (S - h) :=
  convex_secondDiff_nonneg (amerPut_convex P n) S h

/-! ## 六、价值界（`max(S - K, 0) ≤ C ≤ S`、`max(K - S, 0) ≤ P ≤ K`） -/

theorem crrAmer_ge_payoff (P : CRRParams) (payoff : ℚ → ℚ) :
    ∀ n S, payoff S ≤ crrAmer P payoff n S
  | 0, _ => le_rfl
  | _ + 1, _ => le_max_left _ _

theorem amerCall_ge_intrinsic (P : CRRParams) (n : Nat) (S : ℚ) :
    max (S - P.K) 0 ≤ amerCall P n S :=
  crrAmer_ge_payoff P (callIntrinsic P.K) n S

theorem amerCall_le_spot (P : CRRParams) :
    ∀ (n : Nat) {S : ℚ}, 0 ≤ S → amerCall P n S ≤ S
  | 0, S, hS => by
    unfold amerCall crrAmer callIntrinsic
    exact max_le (by linarith [P.hK_pos]) hS
  | n + 1, S, hS => by
    unfold amerCall crrAmer
    apply max_le
    · unfold callIntrinsic; exact max_le (by linarith [P.hK_pos]) hS
    · have hu := amerCall_le_spot P n (mul_nonneg (le_of_lt P.hu_pos) hS)
      have hd := amerCall_le_spot P n (mul_nonneg (le_of_lt P.hd_pos) hS)
      have hnum : P.p * amerCall P n (P.u * S) + P.q * amerCall P n (P.d * S) ≤ P.R * S := by
        have h1 := mul_le_mul_of_nonneg_left hu (le_of_lt P.p_pos)
        have h2 := mul_le_mul_of_nonneg_left hd (le_of_lt P.q_pos)
        have hR := P.p_mul_u_add_q_mul_d
        nlinarith
      change (P.p * amerCall P n (P.u * S) + P.q * amerCall P n (P.d * S)) / P.R ≤ S
      rw [div_le_iff₀ P.hR_pos]
      linarith

/-- 美式看涨价值界：`0 ≤ S` 时 `max (S - K) 0 ≤ amerCall P n S ≤ S`。 -/
theorem amerCall_bounds (P : CRRParams) (n : Nat) {S : ℚ} (hS : 0 ≤ S) :
    max (S - P.K) 0 ≤ amerCall P n S ∧ amerCall P n S ≤ S :=
  ⟨amerCall_ge_intrinsic P n S, amerCall_le_spot P n hS⟩

theorem amerPut_ge_intrinsic (P : CRRParams) (n : Nat) (S : ℚ) :
    max (P.K - S) 0 ≤ amerPut P n S :=
  crrAmer_ge_payoff P (putIntrinsic P.K) n S

theorem amerPut_le_strike (P : CRRParams) (hR : 1 ≤ P.R) :
    ∀ (n : Nat) {S : ℚ}, 0 ≤ S → amerPut P n S ≤ P.K
  | 0, S, hS => by
    unfold amerPut crrAmer putIntrinsic
    exact max_le (by linarith) (le_of_lt P.hK_pos)
  | n + 1, S, hS => by
    unfold amerPut crrAmer
    apply max_le
    · unfold putIntrinsic; exact max_le (by linarith) (le_of_lt P.hK_pos)
    · have hu := amerPut_le_strike P hR n (mul_nonneg (le_of_lt P.hu_pos) hS)
      have hd := amerPut_le_strike P hR n (mul_nonneg (le_of_lt P.hd_pos) hS)
      have hnum : P.p * amerPut P n (P.u * S) + P.q * amerPut P n (P.d * S) ≤ P.K := by
        have h1 := mul_le_mul_of_nonneg_left hu (le_of_lt P.p_pos)
        have h2 := mul_le_mul_of_nonneg_left hd (le_of_lt P.q_pos)
        calc P.p * amerPut P n (P.u * S) + P.q * amerPut P n (P.d * S)
            ≤ P.p * P.K + P.q * P.K := add_le_add h1 h2
          _ = (P.p + P.q) * P.K := by ring
          _ = P.K := by rw [P.p_add_q, one_mul]
      change (P.p * amerPut P n (P.u * S) + P.q * amerPut P n (P.d * S)) / P.R ≤ P.K
      rw [div_le_iff₀ P.hR_pos]
      have hKR : P.K ≤ P.K * P.R := by nlinarith [P.hK_pos]
      linarith

/-- 美式看跌价值界：`1 ≤ R` 且 `0 ≤ S` 时 `max (K - S) 0 ≤ amerPut P n S ≤ K`。 -/
theorem amerPut_bounds (P : CRRParams) (hR : 1 ≤ P.R) (n : Nat) {S : ℚ} (hS : 0 ≤ S) :
    max (P.K - S) 0 ≤ amerPut P n S ∧ amerPut P n S ≤ P.K :=
  ⟨amerPut_ge_intrinsic P n S, amerPut_le_strike P hR n hS⟩

/-! ## 七、无股息美式看涨等于欧式看涨（不提前行权） -/

theorem euroCall_nonneg (P : CRRParams) : ∀ n S, 0 ≤ euroCall P n S
  | 0, _ => le_max_right _ _
  | n + 1, S => by
    unfold euroCall crrEuro
    exact div_nonneg (add_nonneg (mul_nonneg (le_of_lt P.p_pos) (euroCall_nonneg P n _))
      (mul_nonneg (le_of_lt P.q_pos) (euroCall_nonneg P n _))) (le_of_lt P.hR_pos)

theorem euroCall_ge_discounted (P : CRRParams) :
    ∀ n S, S - P.K / P.R ^ n ≤ euroCall P n S
  | 0, S => by
    simp only [pow_zero, div_one]
    exact le_max_left _ _
  | n + 1, S => by
    unfold euroCall crrEuro
    have hu := euroCall_ge_discounted P n (P.u * S)
    have hd := euroCall_ge_discounted P n (P.d * S)
    have h1 := mul_le_mul_of_nonneg_left hu (le_of_lt P.p_pos)
    have h2 := mul_le_mul_of_nonneg_left hd (le_of_lt P.q_pos)
    have hpq := P.p_add_q
    have hRu := P.p_mul_u_add_q_mul_d
    have hnum : P.R * S - P.K / P.R ^ n ≤
        P.p * euroCall P n (P.u * S) + P.q * euroCall P n (P.d * S) := by
      calc P.R * S - P.K / P.R ^ n
          = (P.p * P.u + P.q * P.d) * S - (P.p + P.q) * (P.K / P.R ^ n) := by rw [hRu, hpq, one_mul]
        _ = P.p * (P.u * S - P.K / P.R ^ n) + P.q * (P.d * S - P.K / P.R ^ n) := by ring
        _ ≤ P.p * euroCall P n (P.u * S) + P.q * euroCall P n (P.d * S) := add_le_add h1 h2
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt P.hR_pos)
    have hRne : P.R ≠ 0 := ne_of_gt P.hR_pos
    have hEq : (P.R * S - P.K / P.R ^ n) / P.R = S - P.K / P.R ^ (n + 1) := by
      rw [pow_succ]
      field_simp [hRne]
    rwa [hEq] at hdiv

/-- 无股息（`1 ≤ R`）时，欧式看涨价格不低于立即行权内在价值。 -/
theorem euroCall_ge_intrinsic (P : CRRParams) (hR : 1 ≤ P.R) (n : Nat) (S : ℚ) :
    callIntrinsic P.K S ≤ euroCall P n S := by
  unfold callIntrinsic
  apply max_le
  · have hpow : (1 : ℚ) ≤ P.R ^ n := one_le_pow₀ hR
    have hdiv : P.K / P.R ^ n ≤ P.K :=
      div_le_self (le_of_lt P.hK_pos) hpow
    linarith [euroCall_ge_discounted P n S]
  · exact euroCall_nonneg P n S

/-- **无股息美式看涨不提前行权定理**：`1 ≤ R` 时，对任意步数 `n` 与价格 `S`，
美式看涨价值恒等于欧式看涨价值。 -/
theorem amerCall_eq_euroCall (P : CRRParams) (hR : 1 ≤ P.R) :
    ∀ n S, amerCall P n S = euroCall P n S
  | 0, _ => rfl
  | n + 1, S => by
    unfold amerCall crrAmer
    have ihu := amerCall_eq_euroCall P hR n (P.u * S)
    have ihd := amerCall_eq_euroCall P hR n (P.d * S)
    change max (callIntrinsic P.K S) ((P.p * amerCall P n (P.u * S) + P.q * amerCall P n (P.d * S)) / P.R) = _
    rw [ihu, ihd]
    have hcont : (P.p * euroCall P n (P.u * S) + P.q * euroCall P n (P.d * S)) / P.R =
        euroCall P (n + 1) S := rfl
    rw [hcont]
    exact max_eq_right (euroCall_ge_intrinsic P hR (n + 1) S)

/-! ## 八、美式看跌提前行权区存在性及区内等式 `P = K - S` -/

/-- **美式看跌提前行权区显式等式**：正利率 `1 < R` 时，对任意剩余步数 `n + 1 ≥ 1`，
只要 `0 < S ≤ K * (1 - 1 / R)`，美式看跌立即行权价值不低于续持价值，
从而 `amerPut P (n + 1) S = K - S`。 -/
theorem amerPut_earlyExercise_eq (P : CRRParams) (hR : 1 < P.R) (n : Nat) {S : ℚ}
    (hS_pos : 0 < S) (hS_le : S ≤ P.K * (1 - 1 / P.R)) :
    amerPut P (n + 1) S = P.K - S := by
  have hR1 : 1 ≤ P.R := le_of_lt hR
  have hu : amerPut P n (P.u * S) ≤ P.K :=
    amerPut_le_strike P hR1 n (le_of_lt (mul_pos P.hu_pos hS_pos))
  have hd : amerPut P n (P.d * S) ≤ P.K :=
    amerPut_le_strike P hR1 n (le_of_lt (mul_pos P.hd_pos hS_pos))
  have hcont_le :
      (P.p * amerPut P n (P.u * S) + P.q * amerPut P n (P.d * S)) / P.R ≤ P.K / P.R := by
    apply div_le_div_of_nonneg_right _ (le_of_lt P.hR_pos)
    have h1 := mul_le_mul_of_nonneg_left hu (le_of_lt P.p_pos)
    have h2 := mul_le_mul_of_nonneg_left hd (le_of_lt P.q_pos)
    calc P.p * amerPut P n (P.u * S) + P.q * amerPut P n (P.d * S)
        ≤ P.p * P.K + P.q * P.K := add_le_add h1 h2
      _ = (P.p + P.q) * P.K := by ring
      _ = P.K := by rw [P.p_add_q, one_mul]
  have hKS_ge : P.K / P.R ≤ P.K - S := by
    have : P.K * (1 - 1 / P.R) = P.K - P.K / P.R := by ring
    linarith
  have hKS_pos : 0 < P.K - S := lt_of_lt_of_le (div_pos P.hK_pos P.hR_pos) hKS_ge
  unfold amerPut crrAmer
  have hintr : putIntrinsic P.K S = P.K - S := max_eq_left (le_of_lt hKS_pos)
  rw [hintr]
  exact max_eq_left (le_trans hcont_le hKS_ge)

/-- **美式看跌提前行权区存在定理**：当 `1 < R` 时，存在正阈值 `S* = K * (1 - 1 / R) > 0`，
使得对一切步数 `n + 1 ≥ 1` 与一切 `S ∈ (0, S*]`，均落入美式看跌提前行权区且 `P = K - S`。 -/
theorem amerPut_earlyExercise_exists (P : CRRParams) (hR : 1 < P.R) (n : Nat) :
    ∃ S_star : ℚ, 0 < S_star ∧ ∀ S : ℚ, 0 < S → S ≤ S_star → earlyExercisePut P (n + 1) S := by
  refine ⟨P.K * (1 - 1 / P.R), ?_, ?_⟩
  · have h1 : 1 / P.R < 1 := (div_lt_one P.hR_pos).mpr hR
    exact mul_pos P.hK_pos (sub_pos.mpr h1)
  · intro S hS_pos hS_le
    have hinv_pos : 0 < P.K / P.R := div_pos P.hK_pos P.hR_pos
    have hltK : S < P.K := by
      have : P.K * (1 - 1 / P.R) = P.K - P.K / P.R := by ring
      linarith
    exact ⟨hS_pos, hltK, amerPut_earlyExercise_eq P hR n hS_pos hS_le⟩

/-! ## 九、欧式看跌看涨平价与美式平价不等式 -/

/-- 欧式看跌看涨平价等式：`euroCall P n S - euroPut P n S = S - K / R^n`。 -/
theorem euro_putCallParity (P : CRRParams) :
    ∀ n S, euroCall P n S - euroPut P n S = S - P.K / P.R ^ n
  | 0, S => by
    simp only [pow_zero, div_one]
    unfold euroCall euroPut crrEuro callIntrinsic putIntrinsic
    by_cases h : P.K ≤ S
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
    · have hlt : S < P.K := lt_of_not_ge h
      rw [max_eq_right (sub_nonpos.mpr (le_of_lt hlt)), max_eq_left (sub_nonneg.mpr (le_of_lt hlt))]; ring
  | n + 1, S => by
    unfold euroCall euroPut crrEuro
    have ihu := euro_putCallParity P n (P.u * S)
    have ihd := euro_putCallParity P n (P.d * S)
    have hRne : P.R ≠ 0 := ne_of_gt P.hR_pos
    have hpq := P.p_add_q
    have hRu := P.p_mul_u_add_q_mul_d
    change (P.p * euroCall P n (P.u * S) + P.q * euroCall P n (P.d * S)) / P.R -
        (P.p * euroPut P n (P.u * S) + P.q * euroPut P n (P.d * S)) / P.R = S - P.K / P.R ^ (n + 1)
    have hnum :
        (P.p * euroCall P n (P.u * S) + P.q * euroCall P n (P.d * S)) -
        (P.p * euroPut P n (P.u * S) + P.q * euroPut P n (P.d * S)) =
        P.R * S - P.K / P.R ^ n := by
      have hcomb :
          (P.p * euroCall P n (P.u * S) + P.q * euroCall P n (P.d * S)) -
          (P.p * euroPut P n (P.u * S) + P.q * euroPut P n (P.d * S)) =
          P.p * (euroCall P n (P.u * S) - euroPut P n (P.u * S)) +
          P.q * (euroCall P n (P.d * S) - euroPut P n (P.d * S)) := by ring
      rw [hcomb, ihu, ihd]
      calc P.p * (P.u * S - P.K / P.R ^ n) + P.q * (P.d * S - P.K / P.R ^ n)
          = (P.p * P.u + P.q * P.d) * S - (P.p + P.q) * (P.K / P.R ^ n) := by ring
        _ = P.R * S - P.K / P.R ^ n := by rw [hRu, hpq, one_mul]
    rw [← sub_div, hnum, pow_succ]
    field_simp [hRne]

private theorem amerPut_le_euroCall_sub_add (P : CRRParams) (hR : 1 ≤ P.R) :
    ∀ n S, amerPut P n S ≤ euroCall P n S - S + P.K
  | 0, S => by
    unfold amerPut euroCall crrAmer crrEuro callIntrinsic putIntrinsic
    by_cases h : P.K ≤ S
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring_nf; exact le_rfl
    · have hlt : S < P.K := lt_of_not_ge h
      rw [max_eq_left (sub_nonneg.mpr (le_of_lt hlt)), max_eq_right (sub_nonpos.mpr (le_of_lt hlt))]; ring_nf; exact le_rfl
  | n + 1, S => by
    unfold amerPut crrAmer
    apply max_le
    · unfold putIntrinsic
      apply max_le
      · linarith [euroCall_nonneg P (n + 1) S]
      · have hge := euroCall_ge_intrinsic P hR (n + 1) S
        have h1 : S - P.K ≤ euroCall P (n + 1) S := le_trans (le_max_left _ _) hge
        linarith
    · have ihu := amerPut_le_euroCall_sub_add P hR n (P.u * S)
      have ihd := amerPut_le_euroCall_sub_add P hR n (P.d * S)
      have h1 := mul_le_mul_of_nonneg_left ihu (le_of_lt P.p_pos)
      have h2 := mul_le_mul_of_nonneg_left ihd (le_of_lt P.q_pos)
      have hpq := P.p_add_q
      have hRu := P.p_mul_u_add_q_mul_d
      have hnum :
          P.p * amerPut P n (P.u * S) + P.q * amerPut P n (P.d * S) ≤
          (P.p * euroCall P n (P.u * S) + P.q * euroCall P n (P.d * S)) - P.R * S + P.K := by
        calc P.p * amerPut P n (P.u * S) + P.q * amerPut P n (P.d * S)
            ≤ P.p * (euroCall P n (P.u * S) - P.u * S + P.K) +
              P.q * (euroCall P n (P.d * S) - P.d * S + P.K) := add_le_add h1 h2
          _ = (P.p * euroCall P n (P.u * S) + P.q * euroCall P n (P.d * S)) -
              (P.p * P.u + P.q * P.d) * S + (P.p + P.q) * P.K := by ring
          _ = (P.p * euroCall P n (P.u * S) + P.q * euroCall P n (P.d * S)) - P.R * S + P.K := by
              rw [hRu, hpq, one_mul]
      have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt P.hR_pos)
      have hRne : P.R ≠ 0 := ne_of_gt P.hR_pos
      have hKR : P.K / P.R ≤ P.K := div_le_self (le_of_lt P.hK_pos) hR
      have hrew :
          ((P.p * euroCall P n (P.u * S) + P.q * euroCall P n (P.d * S)) - P.R * S + P.K) / P.R =
          euroCall P (n + 1) S - S + P.K / P.R := by
        change ((P.p * euroCall P n (P.u * S) + P.q * euroCall P n (P.d * S)) - P.R * S + P.K) / P.R =
          (P.p * euroCall P n (P.u * S) + P.q * euroCall P n (P.d * S)) / P.R - S + P.K / P.R
        field_simp [hRne]
      rw [hrew] at hdiv
      change (P.p * amerPut P n (P.u * S) + P.q * amerPut P n (P.d * S)) / P.R ≤
        euroCall P (n + 1) S - S + P.K
      linarith

/-- **美式看跌看涨平价不等式**：`1 ≤ R` 时，对任意剩余步数 `n` 与价格 `S`，
`S - K ≤ amerCall P n S - amerPut P n S ≤ S - K / R^n`。 -/
theorem amer_putCallParity_bounds (P : CRRParams) (hR : 1 ≤ P.R) (n : Nat) (S : ℚ) :
    S - P.K ≤ amerCall P n S - amerPut P n S ∧
      amerCall P n S - amerPut P n S ≤ S - P.K / P.R ^ n := by
  rw [amerCall_eq_euroCall P hR n S]
  constructor
  · linarith [amerPut_le_euroCall_sub_add P hR n S]
  · have hpe : euroPut P n S ≤ amerPut P n S := crrEuro_le_crrAmer P (putIntrinsic P.K) n S
    linarith [euro_putCallParity P n S]

/-! ## 十、剩余步数单调性（时间价值非负） -/

/-- 一般 payoff 下，剩余步数加一时美式期权价值单调不减。 -/
theorem crrAmer_step_mono (P : CRRParams) (payoff : ℚ → ℚ) :
    ∀ n S, crrAmer P payoff n S ≤ crrAmer P payoff (n + 1) S
  | 0, S => le_max_left _ _
  | n + 1, S => by
    unfold crrAmer
    apply max_le_max le_rfl
    have hu := crrAmer_step_mono P payoff n (P.u * S)
    have hd := crrAmer_step_mono P payoff n (P.d * S)
    exact div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hu (le_of_lt P.p_pos))
        (mul_le_mul_of_nonneg_left hd (le_of_lt P.q_pos)))
      (le_of_lt P.hR_pos)

/-- 一般 payoff 下，剩余步数越多美式期权价值越高（`m ≤ n → V_m(S) ≤ V_n(S)`）。 -/
theorem crrAmer_step_mono_le (P : CRRParams) (payoff : ℚ → ℚ) {m n : Nat}
    (hmn : m ≤ n) (S : ℚ) :
    crrAmer P payoff m S ≤ crrAmer P payoff n S := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (crrAmer_step_mono P payoff _ S)

/-- 剩余步数增加时，美式看涨价值不减。 -/
theorem amerCall_step_mono (P : CRRParams) {m n : Nat} (hmn : m ≤ n) (S : ℚ) :
    amerCall P m S ≤ amerCall P n S :=
  crrAmer_step_mono_le P (callIntrinsic P.K) hmn S

/-- 剩余步数增加时，美式看跌价值不减。 -/
theorem amerPut_step_mono (P : CRRParams) {m n : Nat} (hmn : m ≤ n) (S : ℚ) :
    amerPut P m S ≤ amerPut P n S :=
  crrAmer_step_mono_le P (putIntrinsic P.K) hmn S

/-- 美式看涨时间价值非负：`0 ≤ amerCall P n S - max (S - K) 0`。 -/
theorem amerCall_timeValue_nonneg (P : CRRParams) (n : Nat) (S : ℚ) :
    0 ≤ amerCall P n S - callIntrinsic P.K S :=
  sub_nonneg.mpr (amerCall_ge_intrinsic P n S)

/-- 美式看跌时间价值非负：`0 ≤ amerPut P n S - max (K - S) 0`。 -/
theorem amerPut_timeValue_nonneg (P : CRRParams) (n : Nat) (S : ℚ) :
    0 ≤ amerPut P n S - putIntrinsic P.K S :=
  sub_nonneg.mpr (amerPut_ge_intrinsic P n S)

/-! ## 十一、有效杠杆 `Ω = Δ * S / C ≥ 1`（美式看涨） -/

theorem amerCall_at_zero (P : CRRParams) : ∀ n, amerCall P n 0 = 0
  | 0 => by
    unfold amerCall crrAmer callIntrinsic
    exact max_eq_right (by linarith [P.hK_pos])
  | n + 1 => by
    unfold amerCall crrAmer
    have ih := amerCall_at_zero P n
    change max (callIntrinsic P.K 0)
      ((P.p * amerCall P n (P.u * 0) + P.q * amerCall P n (P.d * 0)) / P.R) = 0
    simp only [mul_zero, ih, mul_zero, add_zero, zero_div]
    unfold callIntrinsic
    have h0 : max ((0 : ℚ) - P.K) 0 = 0 := max_eq_right (by linarith [P.hK_pos])
    rw [h0, max_self]

/-- 凸函数且 `f(0) = 0` 时，`S ↦ f(S) / S` 在 `S > 0` 上单调不减，即 `S₂ * f(S₁) ≤ S₁ * f(S₂)`。 -/
theorem convex_zero_ray_mono {f : ℚ → ℚ} (hc : IsConvexQ f) (h0 : f 0 = 0)
    {S₁ S₂ : ℚ} (hS₁ : 0 < S₁) (hle : S₁ ≤ S₂) :
    S₂ * f S₁ ≤ S₁ * f S₂ := by
  have hS₂ : 0 < S₂ := lt_of_lt_of_le hS₁ hle
  let t : ℚ := S₁ / S₂
  have ht0 : 0 ≤ t := div_nonneg (le_of_lt hS₁) (le_of_lt hS₂)
  have ht1 : t ≤ 1 := (div_le_one hS₂).mpr hle
  have hcomb : t * S₂ + (1 - t) * 0 = S₁ := by
    have hne : S₂ ≠ 0 := ne_of_gt hS₂
    dsimp [t]; field_simp [hne]; ring
  have hle' := hc t ht0 ht1 S₂ 0
  rw [hcomb, h0, mul_zero, add_zero] at hle'
  have hmul := mul_le_mul_of_nonneg_left hle' (le_of_lt hS₂)
  have hne : S₂ ≠ 0 := ne_of_gt hS₂
  have hR : S₂ * (t * f S₂) = S₁ * f S₂ := by dsimp [t]; field_simp [hne]
  rwa [hR] at hmul

/-- **美式看涨单步对冲有效杠杆 `Ω ≥ 1`**：当 `1 ≤ R`、`0 < S` 且 `0 < amerCall P (n + 1) S` 时，
复制组合含非正现金头寸（借钱买股），故 `1 ≤ amerCallLeverage P n S`。 -/
theorem amerCall_nodeLeverage_ge_one (P : CRRParams) (hR : 1 ≤ P.R) (n : Nat) {S : ℚ}
    (hS : 0 < S) (hC_pos : 0 < amerCall P (n + 1) S) :
    1 ≤ amerCallLeverage P n S := by
  unfold amerCallLeverage
  rw [one_le_div hC_pos]
  have hEq : amerCall P (n + 1) S =
      (P.p * amerCall P n (P.u * S) + P.q * amerCall P n (P.d * S)) / P.R := by
    rw [amerCall_eq_euroCall P hR (n + 1) S]
    change (P.p * euroCall P n (P.u * S) + P.q * euroCall P n (P.d * S)) / P.R = _
    rw [← amerCall_eq_euroCall P hR n (P.u * S), ← amerCall_eq_euroCall P hR n (P.d * S)]
  rw [hEq]
  have hray : (P.u * S) * amerCall P n (P.d * S) ≤ (P.d * S) * amerCall P n (P.u * S) :=
    convex_zero_ray_mono (amerCall_convex P n) (amerCall_at_zero P n)
      (mul_pos P.hd_pos hS) (mul_le_mul_of_nonneg_right (le_of_lt P.hd_lt_u) (le_of_lt hS))
  have hray' : P.u * amerCall P n (P.d * S) ≤ P.d * amerCall P n (P.u * S) := by
    nlinarith
  have hneS : S ≠ 0 := ne_of_gt hS
  have hneUD : P.u - P.d ≠ 0 := ne_of_gt P.u_sub_d_pos
  have hneR : P.R ≠ 0 := ne_of_gt P.hR_pos
  have hDeltaS : nodeDelta (amerCall P n) P S * S =
      (amerCall P n (P.u * S) - amerCall P n (P.d * S)) / (P.u - P.d) := by
    unfold nodeDelta
    field_simp [hneS, hneUD]
  rw [hDeltaS]
  have hdiff :
      (amerCall P n (P.u * S) - amerCall P n (P.d * S)) / (P.u - P.d) -
      (P.p * amerCall P n (P.u * S) + P.q * amerCall P n (P.d * S)) / P.R =
      (P.d * amerCall P n (P.u * S) - P.u * amerCall P n (P.d * S)) / (P.R * (P.u - P.d)) := by
    unfold CRRParams.p CRRParams.q
    field_simp [hneUD, hneR]
    ring
  have hnonneg :
      0 ≤ (P.d * amerCall P n (P.u * S) - P.u * amerCall P n (P.d * S)) / (P.R * (P.u - P.d)) :=
    div_nonneg (sub_nonneg.mpr hray') (mul_nonneg (le_of_lt P.hR_pos) (le_of_lt P.u_sub_d_pos))
  linarith

/-- **美式看涨任意割线差分有效杠杆 `Ω ≥ 1`**：对任意 `0 < S₁ < S₂`，只要 `0 < amerCall P n S₁`，
即有 `1 ≤ secantDelta (amerCall P n) S₁ S₂ * S₁ / amerCall P n S₁`。 -/
theorem amerCall_secantLeverage_ge_one (P : CRRParams) (n : Nat) {S₁ S₂ : ℚ}
    (hS₁ : 0 < S₁) (hlt : S₁ < S₂) (hC_pos : 0 < amerCall P n S₁) :
    1 ≤ secantDelta (amerCall P n) S₁ S₂ * S₁ / amerCall P n S₁ := by
  rw [one_le_div hC_pos]
  have hray := convex_zero_ray_mono (amerCall_convex P n) (amerCall_at_zero P n) hS₁ (le_of_lt hlt)
  unfold secantDelta
  have hd : 0 < S₂ - S₁ := sub_pos.mpr hlt
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  nlinarith

end

end ChanLab.Signal.AmericanCRR
