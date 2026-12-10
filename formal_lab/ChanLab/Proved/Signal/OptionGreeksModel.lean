module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import ChanLab.Proved.Signal.OrderInvariance
public import ChanLab.Proved.Signal.AmericanCRR
public import ChanLab.Proved.Tower.StructuralStopLoss
import Chan.Proofs.SymmetryBasics

/-!
# 期权 K 线与正股 K 线结构一致性：模型无关希腊值层、K3 截断与美式 CRR 对接（#2634 猜想第三批壬）

本模块分两层建立期权 K 线与正股 K 线在缠论全链路（K 线包含 → 分型 → 笔 → 线段 → 规范级别塔 →
认证器阶段与纯序买卖点 → K5 下单原始 K 线下标）上的一致与对偶定理：

1. **模型无关希腊值层（`ℝ` + 拉格朗日中值定理）**：
   - 把看涨定价面 `C(S, τ, σ)` 抽象为满足偏导 `Δ = ∂C/∂S ∈ [δLo, δHi] ⊂ (0, 1)`、`Γ > 0`
     （`Δ` 对 `S` 严格递增）、`|∂C/∂τ| ≤ θHi`、`|∂C/∂σ| ≤ vHi` 的一般定价面 `CallGreeksSurface`；
     对称地抽象看跌定价面 `PutGreeksSurface`（`Δ ∈ [δLo, δHi] ⊂ (-1, 0)`、`Γ > 0`、
     `|∂P/∂τ| ≤ θHi`、`|∂P/∂σ| ≤ vHi`）。
   - **K1（`k1_greeks_call_fixed_invariance`）**：固定剩余期限 `τ` 与隐含波动率 `σ` 时，
     `C(·, τ, σ)` 严格递增，两张图从 K 线到切点、阶段、纯序买卖点与 K5 落单下标完全一致。
   - **K2（`k2_greeks_put_fixed_mirror`）**：固定 `τ, σ` 时，`P(·, τ, σ)` 严格递减（高低互换），
     翻转初始包含方向后，全层切点与 K5 落单下标相同，买卖点严格镜像对偶。
   - **K4（`greeks_mvt_pair_strict` 与 `k4_greeks_mvt_kline_invariance`）**：跨时刻与跨隐含波动率时，
     用三段拉格朗日中值定理证明充分条件：对每一对严格有序的比较端点，若
     `δLo * (S₂ - S₁) > θHi * |τ₂ - τ₁| + vHi * |σ₂ - σ₁|`（且相等端点像仍相等），
     则两张图端点序型相同（`SameOrderType`），从而全层切点、买卖点与 K5 下单位置完全一致。

2. **K3 到期内在价值截断正面定理与第三批庚 R1 连接**：
   - `k3_intrinsic_kline_invariance`：在所有 K 线低点满足 `K ≤ b.lo`（特别含严格大于 `K`）的区间上，
     看涨内在价值 `max (S - K) 0` 逐根等于严格保序平移 `S ↦ S - K`，全链路结构一致。
   - `k3_structural_stop_guard_window_invariance`：连接第三批庚 R1（`structural_stop_up_head`）：
     若默认九段规则下 `K ≤ zMax.zZone.hull.hi`（`GG`）且保护窗口内所有段低点严格高于 `GG`，
     则不仅首块切点冻结在 `j`，而且保护窗口 `ys.drop j` 内内在价值段列与正股段列的切点行与
     深度 0 分解信号完全一致。

3. **美式 CRR 二叉树实例层对接（引用 `ChanLab.Signal.AmericanCRR`）**：
   - `k1_amerCall_crr_fixed_step_invariance`：固定剩余步数 `n`，在可达实值条件 `K < u^n * b.lo`
     下，美式 CRR 看涨 K 线与正股 K 线全链路结构与 K5 下单位置完全一致。
   - `k2_amerPut_crr_fixed_step_mirror` 与 `k2_amerPut_crr_earlyExercise_exact_mirror`：
     固定步数 `n`，在 `d^n * b.hi < K`（特别在 `R > 1` 提前行权区 `0 < S ≤ K * (1 - 1 / R)`
     内 `P = K - S`）上，美式 CRR 看跌 K 线与正股 K 线全链路严格对偶。
   - `k3_amerCall_crr_expiry_invariance`：到期步数 `n = 0` 时退化为内在价值截断。
-/

namespace ChanLab.Signal.OptionGreeks

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Base
open Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.InterfaceLaws Chan.Proofs.SymmetryBasics Chan.Proofs.SignalBasics
open ChanLab.Base ChanLab.Tower ChanLab.Signal ChanLab.Signal.AmericanCRR

@[expose] public section

/-! ## 一、模型无关希腊值定价面抽象 -/

/-- 模型无关的看涨期权定价面 `C(S, τ, σ)`：
在给定凸矩形区域（全正实轴或任意实数域，此处在 `ℝ³` 上给出全局平滑形式，实际只需在
比较点包络矩形上成立）上具备关于 `S, τ, σ` 的偏导数 `Δ, Θ, Vega`，满足：
- `0 < δLo ≤ Δ ≤ δHi < 1`；
- `Γ > 0`（对固定 `τ, σ`，`Δ` 关于 `S` 严格递增，等价于严格凸）；
- `|Θ| ≤ θHi`（`0 ≤ θHi`）；
- `|Vega| ≤ vHi`（`0 ≤ vHi`）。 -/
structure CallGreeksSurface where
  price : ℝ → ℝ → ℝ → ℝ
  delta : ℝ → ℝ → ℝ → ℝ
  theta : ℝ → ℝ → ℝ → ℝ
  vega : ℝ → ℝ → ℝ → ℝ
  δLo : ℝ
  δHi : ℝ
  θHi : ℝ
  vHi : ℝ
  hδLo_pos : 0 < δLo
  hδHi_lt_one : δHi < 1
  hθHi_nonneg : 0 ≤ θHi
  hvHi_nonneg : 0 ≤ vHi
  hasDerivS : ∀ S τ σ, HasDerivAt (fun x => price x τ σ) (delta S τ σ) S
  hasDerivTau : ∀ S τ σ, HasDerivAt (fun t => price S t σ) (theta S τ σ) τ
  hasDerivSigma : ∀ S τ σ, HasDerivAt (fun v => price S τ v) (vega S τ σ) σ
  delta_bounds : ∀ S τ σ, δLo ≤ delta S τ σ ∧ delta S τ σ ≤ δHi
  gamma_pos : ∀ τ σ, StrictMono (fun S => delta S τ σ)
  theta_bound : ∀ S τ σ, |theta S τ σ| ≤ θHi
  vega_bound : ∀ S τ σ, |vega S τ σ| ≤ vHi

/-- 模型无关的看跌期权定价面 `P(S, τ, σ)`：
具备关于 `S, τ, σ` 的偏导数 `Δ, Θ, Vega`，满足 `-1 < δLo ≤ Δ ≤ δHi < 0`、`Γ > 0`、
`|Θ| ≤ θHi`、`|Vega| ≤ vHi`。 -/
structure PutGreeksSurface where
  price : ℝ → ℝ → ℝ → ℝ
  delta : ℝ → ℝ → ℝ → ℝ
  theta : ℝ → ℝ → ℝ → ℝ
  vega : ℝ → ℝ → ℝ → ℝ
  δLo : ℝ
  δHi : ℝ
  θHi : ℝ
  vHi : ℝ
  hδLo_gt_neg_one : -1 < δLo
  hδHi_neg : δHi < 0
  hθHi_nonneg : 0 ≤ θHi
  hvHi_nonneg : 0 ≤ vHi
  hasDerivS : ∀ S τ σ, HasDerivAt (fun x => price x τ σ) (delta S τ σ) S
  hasDerivTau : ∀ S τ σ, HasDerivAt (fun t => price S t σ) (theta S τ σ) τ
  hasDerivSigma : ∀ S τ σ, HasDerivAt (fun v => price S τ v) (vega S τ σ) σ
  delta_bounds : ∀ S τ σ, δLo ≤ delta S τ σ ∧ delta S τ σ ≤ δHi
  gamma_pos : ∀ τ σ, StrictMono (fun S => delta S τ σ)
  theta_bound : ∀ S τ σ, |theta S τ σ| ≤ θHi
  vega_bound : ∀ S τ σ, |vega S τ σ| ≤ vHi

/-- 单个正股 K 线与期权 K 线的逐根状态（该 K 线的剩余期限 `τ` 与隐含波动率 `σ`）。 -/
structure BarState where
  τ : ℝ
  σ : ℝ

/-- 按 `CallGreeksSurface` 对一根正股 K 线在状态 `(τ, σ)` 下构造期权 K 线（高低价同状态映射）。 -/
noncomputable def mapCallBarAt (M : CallGreeksSurface) (st : BarState) (b : Bar ℝ) : Bar ℝ :=
  ⟨M.price b.lo st.τ st.σ, M.price b.hi st.τ st.σ, by
    by_cases h : b.lo = b.hi
    · rw [h]
    · have hlt : b.lo < b.hi := lt_of_le_of_ne b.ordered h
      have hcont : ContinuousOn (fun x => M.price x st.τ st.σ) (Set.Icc b.lo b.hi) :=
        fun x _ => (M.hasDerivS x st.τ st.σ).continuousAt.continuousWithinAt
      have hdiff : ∀ x ∈ Set.Ioo b.lo b.hi, HasDerivAt (fun x => M.price x st.τ st.σ) (M.delta x st.τ st.σ) x :=
        fun x _ => M.hasDerivS x st.τ st.σ
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun x => M.price x st.τ st.σ)
        (fun x => M.delta x st.τ st.σ) hlt hcont hdiff
      have hδ : 0 < M.delta c st.τ st.σ := lt_of_lt_of_le M.hδLo_pos (M.delta_bounds c st.τ st.σ).1
      have hdiff_pos : 0 < b.hi - b.lo := sub_pos.mpr hlt
      have hmul : (M.price b.hi st.τ st.σ - M.price b.lo st.τ st.σ) =
          M.delta c st.τ st.σ * (b.hi - b.lo) := by
        rw [hc, div_mul_cancel₀ _ (ne_of_gt hdiff_pos)]
      nlinarith⟩

/-- 按 `PutGreeksSurface` 对一根正股 K 线在固定状态 `(τ, σ)` 下构造看跌期权 K 线（高低互换）。 -/
noncomputable def mapPutBarAt (M : PutGreeksSurface) (st : BarState) (b : Bar ℝ) : Bar ℝ :=
  ⟨M.price b.hi st.τ st.σ, M.price b.lo st.τ st.σ, by
    by_cases h : b.lo = b.hi
    · rw [h]
    · have hlt : b.lo < b.hi := lt_of_le_of_ne b.ordered h
      have hcont : ContinuousOn (fun x => M.price x st.τ st.σ) (Set.Icc b.lo b.hi) :=
        fun x _ => (M.hasDerivS x st.τ st.σ).continuousAt.continuousWithinAt
      have hdiff : ∀ x ∈ Set.Ioo b.lo b.hi, HasDerivAt (fun x => M.price x st.τ st.σ) (M.delta x st.τ st.σ) x :=
        fun x _ => M.hasDerivS x st.τ st.σ
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun x => M.price x st.τ st.σ)
        (fun x => M.delta x st.τ st.σ) hlt hcont hdiff
      have hδ : M.delta c st.τ st.σ < 0 := lt_of_le_of_lt (M.delta_bounds c st.τ st.σ).2 M.hδHi_neg
      have hdiff_pos : 0 < b.hi - b.lo := sub_pos.mpr hlt
      have hmul : (M.price b.hi st.τ st.σ - M.price b.lo st.τ st.σ) =
          M.delta c st.τ st.σ * (b.hi - b.lo) := by
        rw [hc, div_mul_cancel₀ _ (ne_of_gt hdiff_pos)]
      nlinarith⟩

/-- 看涨内在价值 `max (S - K) 0` 作用在 K 线上。 -/
def callIntrinsicBar {R : Type _} [Ring R] [LinearOrder R] [IsOrderedAddMonoid R]
    (K : R) (b : Bar R) : Bar R :=
  ⟨max (b.lo - K) 0, max (b.hi - K) 0,
    max_le_max_right 0 (sub_le_sub_right b.ordered K)⟩

/-- 看涨内在价值 `max (S - K) 0` 作用在段上。 -/
def callIntrinsicSeg {R : Type _} [Ring R] [LinearOrder R] [IsOrderedAddMonoid R]
    (K : R) (s : Seg R) : Seg R :=
  ⟨s.dir, callIntrinsicBar K s.range, s.source,
    max (s.entry - K) 0, max (s.exit - K) 0,
    ⟨max_le_max_right 0 (sub_le_sub_right s.entryInside.1 K),
     max_le_max_right 0 (sub_le_sub_right s.entryInside.2 K)⟩,
    ⟨max_le_max_right 0 (sub_le_sub_right s.exitInside.1 K),
     max_le_max_right 0 (sub_le_sub_right s.exitInside.2 K)⟩⟩

/-- 美式 CRR 看涨 K 线映射（固定剩余步数 `n`）。 -/
def amerCallBar (P : CRRParams) (n : Nat) (b : Bar ℚ) : Bar ℚ :=
  ⟨amerCall P n b.lo, amerCall P n b.hi, amerCall_mono P n b.ordered⟩

/-- 美式 CRR 看跌 K 线映射（固定剩余步数 `n`，高低互换）。 -/
def amerPutBar (P : CRRParams) (n : Nat) (b : Bar ℚ) : Bar ℚ :=
  ⟨amerPut P n b.hi, amerPut P n b.lo, amerPut_anti P n b.ordered⟩

end

public section

/-! ## 二、模型无关希腊值层的中值定理与 K1 / K2 / K4 主定理 -/

private theorem mvt_abs_bound {f f' : ℝ → ℝ} {M a b : ℝ}
    (hderiv : ∀ x, HasDerivAt f (f' x) x) (hbd : ∀ x, |f' x| ≤ M) :
    |f b - f a| ≤ M * |b - a| := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hcont : ContinuousOn f (Set.Icc a b) :=
      fun x _ => (hderiv x).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont (fun x _ => hderiv x)
    have hsub : 0 < b - a := sub_pos.mpr hlt
    have heq : f b - f a = f' c * (b - a) := by
      rw [hc, div_mul_cancel₀ _ (ne_of_gt hsub)]
    rw [heq, abs_mul, abs_of_pos hsub]
    exact mul_le_mul_of_nonneg_right (hbd c) (le_of_lt hsub)
  · simp
  · have hcont : ContinuousOn f (Set.Icc b a) :=
      fun x _ => (hderiv x).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f f' hgt hcont (fun x _ => hderiv x)
    have hsub : 0 < a - b := sub_pos.mpr hgt
    have heq : f a - f b = f' c * (a - b) := by
      rw [hc, div_mul_cancel₀ _ (ne_of_gt hsub)]
    rw [abs_sub_comm, heq, abs_mul, abs_sub_comm b a, abs_of_pos hsub]
    exact mul_le_mul_of_nonneg_right (hbd c) (le_of_lt hsub)

/-- 模型无关看涨定价面在固定 `τ, σ` 下满足 `Δ` 下界差分不等式：
`S₁ ≤ S₂ → δLo * (S₂ - S₁) ≤ C(S₂, τ, σ) - C(S₁, τ, σ)`。 -/
theorem greeks_call_diff_ge (M : CallGreeksSurface) (τ σ : ℝ) {S₁ S₂ : ℝ} (h : S₁ ≤ S₂) :
    M.δLo * (S₂ - S₁) ≤ M.price S₂ τ σ - M.price S₁ τ σ := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun x => M.price x τ σ) (Set.Icc S₁ S₂) :=
      fun x _ => (M.hasDerivS x τ σ).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun x => M.price x τ σ)
      (fun x => M.delta x τ σ) hlt hcont (fun x _ => M.hasDerivS x τ σ)
    have hsub : 0 < S₂ - S₁ := sub_pos.mpr hlt
    have heq : M.price S₂ τ σ - M.price S₁ τ σ = M.delta c τ σ * (S₂ - S₁) := by
      rw [hc, div_mul_cancel₀ _ (ne_of_gt hsub)]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (M.delta_bounds c τ σ).1 (le_of_lt hsub)

/-- 模型无关看涨定价面在固定 `τ, σ` 下对 `S` 严格递增。 -/
theorem greeks_call_strictMono_fixed (M : CallGreeksSurface) (τ σ : ℝ) :
    StrictMono (fun S => M.price S τ σ) := by
  intro S₁ S₂ hlt
  have hdiff := greeks_call_diff_ge M τ σ (le_of_lt hlt)
  have hpos : 0 < M.δLo * (S₂ - S₁) := mul_pos M.hδLo_pos (sub_pos.mpr hlt)
  linarith

/-- 模型无关看跌定价面在固定 `τ, σ` 下满足 `Δ` 上界差分不等式：
`S₁ ≤ S₂ → (-δHi) * (S₂ - S₁) ≤ P(S₁, τ, σ) - P(S₂, τ, σ)`。 -/
theorem greeks_put_diff_ge (M : PutGreeksSurface) (τ σ : ℝ) {S₁ S₂ : ℝ} (h : S₁ ≤ S₂) :
    (-M.δHi) * (S₂ - S₁) ≤ M.price S₁ τ σ - M.price S₂ τ σ := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun x => M.price x τ σ) (Set.Icc S₁ S₂) :=
      fun x _ => (M.hasDerivS x τ σ).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun x => M.price x τ σ)
      (fun x => M.delta x τ σ) hlt hcont (fun x _ => M.hasDerivS x τ σ)
    have hsub : 0 < S₂ - S₁ := sub_pos.mpr hlt
    have heq : M.price S₂ τ σ - M.price S₁ τ σ = M.delta c τ σ * (S₂ - S₁) := by
      rw [hc, div_mul_cancel₀ _ (ne_of_gt hsub)]
    have hbd := (M.delta_bounds c τ σ).2
    nlinarith

/-- 模型无关看跌定价面在固定 `τ, σ` 下对 `S` 严格递减。 -/
theorem greeks_put_strictAnti_fixed (M : PutGreeksSurface) (τ σ : ℝ) :
    StrictAnti (fun S => M.price S τ σ) := by
  intro S₁ S₂ hlt
  have hdiff := greeks_put_diff_ge M τ σ (le_of_lt hlt)
  have hpos : 0 < (-M.δHi) * (S₂ - S₁) := mul_pos (neg_pos.mpr M.hδHi_neg) (sub_pos.mpr hlt)
  linarith

/-- **K4 核心中值定理不等式（看涨版）**：
对任意两点 `(S₁, τ₁, σ₁)` 与 `(S₂, τ₂, σ₂)`，若 `S₁ < S₂` 且正股价差乘以 `Δ` 下界
严格大于 `|Θ|` 上界乘时间差加上 `Vega` 上界乘隐含波动率之差，即
`M.δLo * (S₂ - S₁) > M.θHi * |τ₂ - τ₁| + M.vHi * |σ₂ - σ₁|`，
则 `M.price S₁ τ₁ σ₁ < M.price S₂ τ₂ σ₂`（该比较对次序不被时间和波动率漂移翻转）。 -/
theorem greeks_mvt_pair_strict (M : CallGreeksSurface)
    {S₁ S₂ τ₁ τ₂ σ₁ σ₂ : ℝ} (hS : S₁ < S₂)
    (hdom : M.θHi * |τ₂ - τ₁| + M.vHi * |σ₂ - σ₁| < M.δLo * (S₂ - S₁)) :
    M.price S₁ τ₁ σ₁ < M.price S₂ τ₂ σ₂ := by
  have h1 : M.δLo * (S₂ - S₁) ≤ M.price S₂ τ₂ σ₂ - M.price S₁ τ₂ σ₂ :=
    greeks_call_diff_ge M τ₂ σ₂ (le_of_lt hS)
  have h2 : |M.price S₁ τ₂ σ₂ - M.price S₁ τ₁ σ₂| ≤ M.θHi * |τ₂ - τ₁| :=
    mvt_abs_bound (fun t => M.hasDerivTau S₁ t σ₂) (fun t => M.theta_bound S₁ t σ₂)
  have h3 : |M.price S₁ τ₁ σ₂ - M.price S₁ τ₁ σ₁| ≤ M.vHi * |σ₂ - σ₁| :=
    mvt_abs_bound (fun v => M.hasDerivSigma S₁ τ₁ v) (fun v => M.vega_bound S₁ τ₁ v)
  have h2' := (abs_le.mp h2).1
  have h3' := (abs_le.mp h3).1
  linarith

/-- **K4 核心中值定理不等式（看跌版）**：
若 `S₁ < S₂` 且 `M.θHi * |τ₂ - τ₁| + M.vHi * |σ₂ - σ₁| < (-M.δHi) * (S₂ - S₁)`，
则 `M.price S₂ τ₂ σ₂ < M.price S₁ τ₁ σ₁`。 -/
theorem put_greeks_mvt_pair_strict (M : PutGreeksSurface)
    {S₁ S₂ τ₁ τ₂ σ₁ σ₂ : ℝ} (hS : S₁ < S₂)
    (hdom : M.θHi * |τ₂ - τ₁| + M.vHi * |σ₂ - σ₁| < (-M.δHi) * (S₂ - S₁)) :
    M.price S₂ τ₂ σ₂ < M.price S₁ τ₁ σ₁ := by
  have h1 : (-M.δHi) * (S₂ - S₁) ≤ M.price S₁ τ₂ σ₂ - M.price S₂ τ₂ σ₂ :=
    greeks_put_diff_ge M τ₂ σ₂ (le_of_lt hS)
  have h2 : |M.price S₁ τ₂ σ₂ - M.price S₁ τ₁ σ₂| ≤ M.θHi * |τ₂ - τ₁| :=
    mvt_abs_bound (fun t => M.hasDerivTau S₁ t σ₂) (fun t => M.theta_bound S₁ t σ₂)
  have h3 : |M.price S₁ τ₁ σ₂ - M.price S₁ τ₁ σ₁| ≤ M.vHi * |σ₂ - σ₁| :=
    mvt_abs_bound (fun v => M.hasDerivSigma S₁ τ₁ v) (fun v => M.vega_bound S₁ τ₁ v)
  have h2' := (abs_le.mp h2).2
  have h3' := (abs_le.mp h3).2
  linarith

/-- 辅助引理：若每对有序端点在 `M` 下不翻转且相等端点像相等，则 `SameOrderType` 成立。 -/
theorem greeks_mvt_sameOrderType (M : CallGreeksSurface)
    (xs : List (Bar ℝ)) (sts : List BarState) (hlen : sts.length = xs.length)
    (hstrict : ∀ (i j : Nat) (x x' : Bar ℝ) (si sj : BarState),
      xs[i]? = some x → xs[j]? = some x' → sts[i]? = some si → sts[j]? = some sj →
      ∀ (p : ℝ), (p = x.lo ∨ p = x.hi) → ∀ (q : ℝ), (q = x'.lo ∨ q = x'.hi) →
      (p < q → M.θHi * |sj.τ - si.τ| + M.vHi * |sj.σ - si.σ| < M.δLo * (q - p)) ∧
      (p = q → M.price p si.τ si.σ = M.price q sj.τ sj.σ)) :
    SameOrderType xs ((sts.zip xs).map (fun p => mapCallBarAt M p.1 p.2)) := by
  have hlen_y : ((sts.zip xs).map (fun p => mapCallBarAt M p.1 p.2)).length = xs.length := by
    simp [List.length_zip, hlen]
  refine ⟨hlen_y.symm, ?_⟩
  intro i j x x' y y' hxi hxj hyi hyj
  have hi_lt : i < xs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hxi; cases hxi
  have hj_lt : j < xs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hxj; cases hxj
  have hsi_lt : i < sts.length := by omega
  have hsj_lt : j < sts.length := by omega
  set si := sts[i]'hsi_lt
  set sj := sts[j]'hsj_lt
  have hsi : sts[i]? = some si := List.getElem?_eq_getElem hsi_lt
  have hsj : sts[j]? = some sj := List.getElem?_eq_getElem hsj_lt
  have hyi_eq : y = mapCallBarAt M si x := by
    have hzi_lt : i < (sts.zip xs).length := by simp [List.length_zip, hlen, hi_lt]
    have hx_eq : x = xs[i]'hi_lt := (Option.some.inj (hxi.symm.trans (List.getElem?_eq_getElem hi_lt)))
    have hzip : (sts.zip xs)[i]? = some (si, x) := by
      rw [List.getElem?_eq_getElem hzi_lt, List.getElem_zip, hx_eq]
    rw [List.getElem?_map, hzip] at hyi
    exact (Option.some.inj hyi).symm
  have hyj_eq : y' = mapCallBarAt M sj x' := by
    have hzj_lt : j < (sts.zip xs).length := by simp [List.length_zip, hlen, hj_lt]
    have hx'_eq : x' = xs[j]'hj_lt := (Option.some.inj (hxj.symm.trans (List.getElem?_eq_getElem hj_lt)))
    have hzip : (sts.zip xs)[j]? = some (sj, x') := by
      rw [List.getElem?_eq_getElem hzj_lt, List.getElem_zip, hx'_eq]
    rw [List.getElem?_map, hzip] at hyj
    exact (Option.some.inj hyj).symm
  have hpair : ∀ (p q : ℝ), (p = x.lo ∨ p = x.hi) → (q = x'.lo ∨ q = x'.hi) →
      (p ≤ q ↔ M.price p si.τ si.σ ≤ M.price q sj.τ sj.σ) := by
    intro p q hp hq
    have hfg := hstrict i j x x' si sj hxi hxj hsi hsj p hp q hq
    have hgf := hstrict j i x' x sj si hxj hxi hsj hsi q hq p hp
    constructor
    · intro hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact le_of_eq (hfg.2 heq)
      · exact le_of_lt (greeks_mvt_pair_strict M hlt (hfg.1 hlt))
    · intro hle
      by_contra hnot
      have hgt : q < p := lt_of_not_ge hnot
      have hlt' : M.price q sj.τ sj.σ < M.price p si.τ si.σ :=
        greeks_mvt_pair_strict M hgt (hgf.1 hgt)
      linarith
  subst hyi_eq; subst hyj_eq
  exact ⟨hpair x.lo x'.lo (Or.inl rfl) (Or.inl rfl),
         hpair x.lo x'.hi (Or.inl rfl) (Or.inr rfl),
         hpair x.hi x'.lo (Or.inr rfl) (Or.inl rfl),
         hpair x.hi x'.hi (Or.inr rfl) (Or.inr rfl)⟩

/-- **K1 模型无关主定理（固定 `τ, σ` 的看涨定价面 → 全链路结构与 K5 下单位置完全一致）**：
在任意满足 `CallGreeksSurface` 的定价模型下，同一时刻（固定 `τ`）且固定隐含波动率 `σ` 时，
看涨期权 K 线与正股 K 线经 `segmentBase` 与任意满足 `InterfaceLaws` 的块规则所得规范塔切点、
任意深度阶段、全部纯序买卖点以及 K5 落单原始 K 线下标完全一致。 -/
theorem k1_greeks_call_fixed_invariance (M : CallGreeksSurface) (τ σ : ℝ)
    (policy : InitIncludePolicy) (pr : PenRule) (start : Nat) (cfg : SegRuleConfig)
    (pol : CenterPolicy) {r : BlockRule.{0}} (hlaws : InterfaceLaws r)
    (dir : CoarseDirPolicy) (depth origin : Nat) (xs : List (Bar ℝ)) :
    let f : OrderEmb ℝ ℝ := OrderEmb.strict (fun S => M.price S τ σ) (greeks_call_strictMono_fixed M τ σ)
    let baseS := ((segmentBase policy pr start cfg).build xs).seq
    let baseC := ((segmentBase policy pr start cfg).build (xs.map (mapCallBarAt M ⟨τ, σ⟩))).seq
    canonicalCuts r dir baseC = canonicalCuts r dir baseS ∧
    match decompAtDepth? pol r dir depth origin baseS,
          decompAtDepth? pol r dir depth origin baseC with
    | none, none => True
    | some d, some d' =>
        IsEmbDecomp f d d' ∧
        ∀ cut,
          phaseAt d' cut = phaseAt d cut ∧
          isThirdBuy d' cut = isThirdBuy d cut ∧
          isThirdSell d' cut = isThirdSell d cut ∧
          isPseudoThirdBuy d' cut = isPseudoThirdBuy d cut ∧
          isPseudoThirdSell d' cut = isPseudoThirdSell d cut ∧
          isOscillationBuy d' cut = isOscillationBuy d cut ∧
          isOscillationSell d' cut = isOscillationSell d cut ∧
          isConfirmedOscillationBuy d' cut = isConfirmedOscillationBuy d cut ∧
          isConfirmedOscillationSell d' cut = isConfirmedOscillationSell d cut ∧
          orderBarLast? d' cut = orderBarLast? d cut
    | _, _ => False := by
  dsimp only
  let f : OrderEmb ℝ ℝ := OrderEmb.strict (fun S => M.price S τ σ) (greeks_call_strictMono_fixed M τ σ)
  have hbars : xs.map (mapCallBarAt M ⟨τ, σ⟩) = xs.map (mapBarEmb f) := by
    apply List.map_congr_left
    intro b _
    exact Chan.Proofs.InterfaceLaws.bar_ext rfl rfl
  rw [hbars]
  have hres := kline_orderEmb_full_invariance f policy pr start cfg pol hlaws dir depth origin xs
  dsimp only at hres
  refine ⟨hres.1, ?_⟩
  have h2 := hres.2
  cases hA : decompAtDepth? pol r dir depth origin (((segmentBase policy pr start cfg).build xs).seq) <;>
  cases hB : decompAtDepth? pol r dir depth origin (((segmentBase policy pr start cfg).build (xs.map (mapBarEmb f))).seq) <;>
  rw [hA, hB] at h2 <;> exact h2

/-- **K2 模型无关主定理（固定 `τ, σ` 的看跌定价面 → 全链路严格镜像对偶与 K5 同下标）**：
在任意满足 `PutGreeksSurface` 的定价模型下，同一时刻且固定隐含波动率时，看跌期权 K 线
（高低互换）在翻转初始包含方向后与正股 K 线切点表与 K5 落单下标相同，买卖点严格对偶。 -/
theorem k2_greeks_put_fixed_mirror (M : PutGreeksSurface) (τ σ : ℝ)
    (policy : InitIncludePolicy) (pr : PenRule) (start : Nat) (cfg : SegRuleConfig)
    (pol : CenterPolicy) {r : BlockRule.{0}} (hlaws : InterfaceLaws r)
    (dir : CoarseDirPolicy) (depth origin : Nat) (xs : List (Bar ℝ)) :
    let baseS := ((segmentBase policy pr start cfg).build xs).seq
    let baseP := ((segmentBase ⟨policy.initial.flip⟩ pr start cfg).build
      (xs.map (mapPutBarAt M ⟨τ, σ⟩))).seq
    canonicalCuts r dir baseP = canonicalCuts r dir baseS ∧
    match decompAtDepth? pol r dir depth origin baseS,
          decompAtDepth? pol r dir depth origin baseP with
    | none, none => True
    | some d, some d' =>
        ∀ cut,
          phaseAt d' cut = phaseAt d cut ∧
          isThirdBuy d' cut = isThirdSell d cut ∧
          isThirdSell d' cut = isThirdBuy d cut ∧
          isPseudoThirdBuy d' cut = isPseudoThirdSell d cut ∧
          isPseudoThirdSell d' cut = isPseudoThirdBuy d cut ∧
          isOscillationBuy d' cut = isOscillationSell d cut ∧
          isOscillationSell d' cut = isOscillationBuy d cut ∧
          isConfirmedOscillationBuy d' cut = isConfirmedOscillationSell d cut ∧
          isConfirmedOscillationSell d' cut = isConfirmedOscillationBuy d cut ∧
          orderBarLast? d' cut = orderBarLast? d cut
    | _, _ => False := by
  dsimp only
  have hmono : StrictMono (fun x : OrderDual ℝ => M.price (OrderDual.ofDual x) τ σ) := by
    intro a b hab
    exact greeks_put_strictAnti_fixed M τ σ (OrderDual.ofDual_lt_ofDual.mpr hab)
  let g : OrderEmb (OrderDual ℝ) ℝ := OrderEmb.strict _ hmono
  have hbars : xs.map (mapPutBarAt M ⟨τ, σ⟩) = xs.map (fun b => mapBarEmb g (dualBar b)) := by
    apply List.map_congr_left
    intro b _
    exact Chan.Proofs.InterfaceLaws.bar_ext rfl rfl
  rw [hbars]
  have hres := kline_strictAnti_full_mirror g policy pr start cfg pol hlaws dir depth origin xs
  dsimp only at hres
  refine ⟨hres.1, ?_⟩
  have h2 := hres.2
  cases hA : decompAtDepth? pol r dir depth origin (((segmentBase policy pr start cfg).build xs).seq) <;>
  cases hB : decompAtDepth? pol r dir depth origin (((segmentBase ⟨policy.initial.flip⟩ pr start cfg).build (xs.map (fun b => mapBarEmb g (dualBar b)))).seq) <;>
  rw [hA, hB] at h2 <;> exact h2

/-- **K4 + K5 模型无关充分条件主定理（跨时刻与跨隐含波动率的拉格朗日中值定理充分条件）**：
给定正股 K 线列 `xs` 及每根 K 线对应的 `(τ_i, σ_i)` 状态列 `sts`：若任意一对参与比较的严格有序端点
均满足正股价差 × `Δ` 下界 > `|Θ|` 上界 × 时间差 + `Vega` 上界 × 波动率差，且相等端点像仍相等，
则期权 K 线图与正股 K 线图在 K 线包含、分型、笔、线段、全层切点、阶段、全部纯序买卖点以及
K5 落单原始 K 线下标上完全一致。 -/
theorem k4_greeks_mvt_kline_invariance (M : CallGreeksSurface)
    (policy : InitIncludePolicy) (pr : PenRule) (start : Nat) (cfg : SegRuleConfig)
    (pol : CenterPolicy) {r : BlockRule.{0}} (hlaws : InterfaceLaws r)
    (dir : CoarseDirPolicy) (depth origin : Nat)
    (xs : List (Bar ℝ)) (sts : List BarState) (hlen : sts.length = xs.length)
    (hstrict : ∀ (i j : Nat) (x x' : Bar ℝ) (si sj : BarState),
      xs[i]? = some x → xs[j]? = some x' → sts[i]? = some si → sts[j]? = some sj →
      ∀ (p : ℝ), (p = x.lo ∨ p = x.hi) → ∀ (q : ℝ), (q = x'.lo ∨ q = x'.hi) →
      (p < q → M.θHi * |sj.τ - si.τ| + M.vHi * |sj.σ - si.σ| < M.δLo * (q - p)) ∧
      (p = q → M.price p si.τ si.σ = M.price q sj.τ sj.σ)) :
    let ys := (sts.zip xs).map (fun p => mapCallBarAt M p.1 p.2)
    let baseS := ((segmentBase policy pr start cfg).build xs).seq
    let baseC := ((segmentBase policy pr start cfg).build ys).seq
    canonicalCuts r dir baseC = canonicalCuts r dir baseS ∧
    match decompAtDepth? pol r dir depth origin baseS,
          decompAtDepth? pol r dir depth origin baseC with
    | none, none => True
    | some dS, some dC =>
        ∀ cut,
          phaseAt dC cut = phaseAt dS cut ∧
          isThirdBuy dC cut = isThirdBuy dS cut ∧
          isThirdSell dC cut = isThirdSell dS cut ∧
          isPseudoThirdBuy dC cut = isPseudoThirdBuy dS cut ∧
          isPseudoThirdSell dC cut = isPseudoThirdSell dS cut ∧
          isOscillationBuy dC cut = isOscillationBuy dS cut ∧
          isOscillationSell dC cut = isOscillationSell dS cut ∧
          isConfirmedOscillationBuy dC cut = isConfirmedOscillationBuy dS cut ∧
          isConfirmedOscillationSell dC cut = isConfirmedOscillationSell dS cut ∧
          orderBarLast? dC cut = orderBarLast? dS cut
    | _, _ => False := by
  have hres := kline_sameOrderType_full_invariance policy pr start cfg pol hlaws dir depth origin
    (greeks_mvt_sameOrderType M xs sts hlen hstrict)
  dsimp only at hres ⊢
  refine ⟨hres.1, ?_⟩
  have h2 := hres.2
  cases hA : decompAtDepth? pol r dir depth origin (((segmentBase policy pr start cfg).build xs).seq) <;>
  cases hB : decompAtDepth? pol r dir depth origin (((segmentBase policy pr start cfg).build ((sts.zip xs).map (fun p => mapCallBarAt M p.1 p.2))).seq) <;>
  rw [hA, hB] at h2 <;> exact h2

/-! ## 三、K3 到期内在价值截断正面定理与第三批庚 R1 连接 -/

/-- 平移嵌入 `S ↦ S - K`（严格保序）。 -/
def subShiftEmb {R : Type _} [Ring R] [LinearOrder R] [IsOrderedAddMonoid R] (K : R) : OrderEmb R R :=
  ⟨fun S => S - K, fun _ _ => sub_le_sub_iff_right K⟩

/-- **K3 K 线层正面主定理**：
只要区间内每根正股 K 线低点满足 `K ≤ b.lo`（特别包含全程严格高于 `K`），
看涨内在价值 `max (S - K) 0` 逐根等于严格保序平移 `S ↦ S - K`，
从而从 K 线包含、分型、笔、线段、规范塔全层切点、阶段、纯序买卖点到 K5 落单下标完全一致。 -/
theorem k3_intrinsic_kline_invariance {R : Type _} [Ring R] [LinearOrder R] [IsOrderedAddMonoid R]
    (K : R) (policy : InitIncludePolicy) (pr : PenRule) (start : Nat) (cfg : SegRuleConfig)
    (pol : CenterPolicy) {r : BlockRule} (hlaws : InterfaceLaws r)
    (dir : CoarseDirPolicy) (depth origin : Nat) (xs : List (Bar R))
    (habove : ∀ b ∈ xs, K ≤ b.lo) :
    let baseS := ((segmentBase policy pr start cfg).build xs).seq
    let baseC := ((segmentBase policy pr start cfg).build (xs.map (callIntrinsicBar K))).seq
    canonicalCuts r dir baseC = canonicalCuts r dir baseS ∧
    match decompAtDepth? pol r dir depth origin baseS,
          decompAtDepth? pol r dir depth origin baseC with
    | none, none => True
    | some d, some d' =>
        IsEmbDecomp (subShiftEmb K) d d' ∧
        ∀ cut,
          phaseAt d' cut = phaseAt d cut ∧
          isThirdBuy d' cut = isThirdBuy d cut ∧
          isThirdSell d' cut = isThirdSell d cut ∧
          isPseudoThirdBuy d' cut = isPseudoThirdBuy d cut ∧
          isPseudoThirdSell d' cut = isPseudoThirdSell d cut ∧
          isOscillationBuy d' cut = isOscillationBuy d cut ∧
          isOscillationSell d' cut = isOscillationSell d cut ∧
          isConfirmedOscillationBuy d' cut = isConfirmedOscillationBuy d cut ∧
          isConfirmedOscillationSell d' cut = isConfirmedOscillationSell d cut ∧
          orderBarLast? d' cut = orderBarLast? d cut
    | _, _ => False := by
  dsimp only
  have heq : xs.map (callIntrinsicBar K) = xs.map (mapBarEmb (subShiftEmb K)) := by
    apply List.map_congr_left
    intro b hb
    have hlo : 0 ≤ b.lo - K := sub_nonneg.mpr (habove b hb)
    have hhi : 0 ≤ b.hi - K := sub_nonneg.mpr (le_trans (habove b hb) b.ordered)
    exact Chan.Proofs.InterfaceLaws.bar_ext
      (by simp [callIntrinsicBar, mapBarEmb, subShiftEmb, max_eq_left hlo])
      (by simp [callIntrinsicBar, mapBarEmb, subShiftEmb, max_eq_left hhi])
  rw [heq]
  have hres := kline_orderEmb_full_invariance (subShiftEmb K) policy pr start cfg pol hlaws dir depth origin xs
  dsimp only at hres
  refine ⟨hres.1, ?_⟩
  have h2 := hres.2
  cases hA : decompAtDepth? pol r dir depth origin (((segmentBase policy pr start cfg).build xs).seq) <;>
  cases hB : decompAtDepth? pol r dir depth origin (((segmentBase policy pr start cfg).build (xs.map (mapBarEmb (subShiftEmb K)))).seq) <;>
  rw [hA, hB] at h2 <;> exact h2

/-- **K3 段列层正面定理**：若段列每段低点均满足 `K ≤ s.range.lo`，则看涨内在价值截断不改变
规范行 `walkRow`、已确认行 `confirmedRow` 及深度 0 分解下的阶段与全部纯序买卖点。 -/
theorem k3_intrinsic_seg_invariance {R : Type _} [Ring R] [LinearOrder R] [IsOrderedAddMonoid R]
    (K : R) (pol : CenterPolicy) {r : BlockRule} (hlaws : InterfaceLaws r)
    (k origin : Nat) (xs : List (Seg R)) (habove : ∀ s ∈ xs, K ≤ s.range.lo) :
    let ys := xs.map (callIntrinsicSeg K)
    walkRow r k ys [] 0 = walkRow r k xs [] 0 ∧
    confirmedRow r k ys = confirmedRow r k xs ∧
    match decompAtDepth0? pol r origin xs, decompAtDepth0? pol r origin ys with
    | none, none => True
    | some d, some d' =>
        IsEmbDecomp (subShiftEmb K) d d' ∧
        ∀ cut,
          phaseAt d' cut = phaseAt d cut ∧
          isPseudoThirdBuy d' cut = isPseudoThirdBuy d cut ∧
          isPseudoThirdSell d' cut = isPseudoThirdSell d cut ∧
          isOscillationBuy d' cut = isOscillationBuy d cut ∧
          isOscillationSell d' cut = isOscillationSell d cut ∧
          orderBarLast? d' cut = orderBarLast? d cut
    | _, _ => False := by
  dsimp only
  have heq : xs.map (callIntrinsicSeg K) = xs.map (Seg.mapEmb (subShiftEmb K)) := by
    apply List.map_congr_left
    intro s hs
    have hlo : 0 ≤ s.range.lo - K := sub_nonneg.mpr (habove s hs)
    have hhi : 0 ≤ s.range.hi - K := sub_nonneg.mpr (le_trans (habove s hs) s.range.ordered)
    have hen : 0 ≤ s.entry - K := sub_nonneg.mpr (le_trans (habove s hs) s.entryInside.1)
    have hex : 0 ≤ s.exit - K := sub_nonneg.mpr (le_trans (habove s hs) s.exitInside.1)
    cases s
    simp only [callIntrinsicSeg, callIntrinsicBar, Seg.mapEmb, mapBarEmb, subShiftEmb,
      max_eq_left hlo, max_eq_left hhi, max_eq_left hen, max_eq_left hex]
  rw [heq]
  refine ⟨walkRow_mapEmb hlaws k (subShiftEmb K) xs [] 0,
    confirmedRow_mapEmb hlaws k (subShiftEmb K) xs, ?_⟩
  have hd := decompAtDepth0?_mapEmb pol hlaws (subShiftEmb K) origin xs
  cases h1 : decompAtDepth0? pol r origin xs with
  | none =>
    cases h2 : decompAtDepth0? pol r origin (xs.map (Seg.mapEmb (subShiftEmb K))) with
    | none => trivial
    | some _ => rw [h1, h2] at hd; cases hd
  | some d =>
    cases h2 : decompAtDepth0? pol r origin (xs.map (Seg.mapEmb (subShiftEmb K))) with
    | none => rw [h1, h2] at hd; cases hd
    | some d' =>
      rw [h1, h2] at hd
      exact ⟨hd, fun cut => ⟨phaseAt_mapEmb hd cut, isPseudoThirdBuy_mapEmb hd cut,
        isPseudoThirdSell_mapEmb hd cut, oscillationPoint_mapEmb hd .up cut,
        oscillationPoint_mapEmb hd .down cut, orderBarLast?_mapEmb hd cut⟩⟩

/-- **K3 × 第三批庚 R1 连接主定理（保护窗口内 `K ≤ GG` 时内在价值图与正股图完全一致）**：
在默认九段规则 `R := carryNineRule CarryNineParams.default` 下，设前缀延长 `xs <+: ys`
在 `(k, past, i)` 处的首块为 `j`、`firstSeedFrom xs i = some seed`、`Center.window? xs seed j = some zMax`。
若行权价满足 `K ≤ zMax.zZone.hull.hi`（`K ≤ GG`），且延长后的保护窗口 `ys.drop j` 满足结构保护
（所有 `t ≥ j` 的段低点严格高于 `GG`），则：
1. 由第三批庚 R1（`structural_stop_up_head`），延长后首块切点仍冻结在 `j`；
2. 在保护窗口 `ys.drop j` 内，每一段低点都严格高于 `K`，从而看涨内在价值图与正股图在保护窗口内的
   规范行切点、已确认行、深度 0 分解的阶段、类三买卖、震荡买卖与 K5 落单下标完全一致。 -/
theorem k3_structural_stop_guard_window_invariance
    {P : Type _} [Ring P] [LinearOrder P] [IsOrderedAddMonoid P]
    {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {k i seed j : Nat} {past : List Nat} {zMax : Center P} (K : P)
    (pol : CenterPolicy) (origin : Nat)
    (hx : (walkRow (carryNineRule CarryNineParams.default) k xs past i).head? = some j)
    (hseed : firstSeedFrom xs i = some seed)
    (hw : Center.window? xs seed j = some zMax)
    (hK_le_GG : K ≤ zMax.zZone.hull.hi)
    (hguard : ∀ t, j ≤ t → ∀ s, ys[t]? = some s → zMax.zZone.hull.hi < s.range.lo) :
    (walkRow (carryNineRule CarryNineParams.default) k ys past i).head? = some j ∧
    let win := ys.drop j
    let optWin := win.map (callIntrinsicSeg K)
    walkRow (carryNineRule CarryNineParams.default) k optWin [] 0 =
      walkRow (carryNineRule CarryNineParams.default) k win [] 0 ∧
    confirmedRow (carryNineRule CarryNineParams.default) k optWin =
      confirmedRow (carryNineRule CarryNineParams.default) k win ∧
    match decompAtDepth0? pol (carryNineRule CarryNineParams.default) origin win,
          decompAtDepth0? pol (carryNineRule CarryNineParams.default) origin optWin with
    | none, none => True
    | some d, some d' =>
        IsEmbDecomp (subShiftEmb K) d d' ∧
        ∀ cut,
          phaseAt d' cut = phaseAt d cut ∧
          isPseudoThirdBuy d' cut = isPseudoThirdBuy d cut ∧
          isPseudoThirdSell d' cut = isPseudoThirdSell d cut ∧
          isOscillationBuy d' cut = isOscillationBuy d cut ∧
          isOscillationSell d' cut = isOscillationSell d cut ∧
          orderBarLast? d' cut = orderBarLast? d cut
    | _, _ => False := by
  refine ⟨structural_stop_up_head hpre hx hseed hw hguard, ?_⟩
  have habove : ∀ s ∈ ys.drop j, K ≤ s.range.lo := by
    intro s hs
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hs
    have hlt : j + m < ys.length := by
      rw [List.length_drop] at hm; omega
    have hget : ys[j + m]? = some ((ys.drop j)[m]'hm) := by
      rw [List.getElem?_eq_getElem hlt, List.getElem_drop]
    exact le_of_lt (lt_of_le_of_lt hK_le_GG (hguard (j + m) (Nat.le_add_right j m) _ hget))
  exact k3_intrinsic_seg_invariance K pol carryNine_default_interfaceLaws k origin (ys.drop j) habove

/-! ## 四、美式 CRR 二叉树实例层对接 K1 / K2 / K3 / K5 -/

/-- **K1 美式 CRR 实例主定理（同一剩余步数 `n`，可达实值区 `K < u^n * S` → 全链路一致）**：
给定无套利美式 CRR 参数 `P` 与固定剩余步数 `n`（同一时刻、固定隐含波动率），若所有正股 K 线的低点满足
`P.K < P.u ^ n * b.lo`（即可达实值区，特别地包含 `P.K < b.lo` 的全部实值与平值区间），
则美式 CRR 看涨 K 线与正股 K 线满足 `SameOrderType`，进而在 K 线包含、分型、笔、线段、规范塔全层切点、
任意深度阶段、全部纯序买卖点以及 K5 落单原始 K 线下标上完全一致。 -/
theorem k1_amerCall_crr_fixed_step_invariance (P : CRRParams) (n : Nat)
    (policy : InitIncludePolicy) (pr : PenRule) (start : Nat) (cfg : SegRuleConfig)
    (pol : CenterPolicy) {r : BlockRule.{0}} (hlaws : InterfaceLaws r)
    (dir : CoarseDirPolicy) (depth origin : Nat) (xs : List (Bar ℚ))
    (hreach : ∀ b ∈ xs, P.K < P.u ^ n * b.lo) :
    let baseS := ((segmentBase policy pr start cfg).build xs).seq
    let baseC := ((segmentBase policy pr start cfg).build (xs.map (amerCallBar P n))).seq
    canonicalCuts r dir baseC = canonicalCuts r dir baseS ∧
    match decompAtDepth? pol r dir depth origin baseS,
          decompAtDepth? pol r dir depth origin baseC with
    | none, none => True
    | some dS, some dC =>
        ∀ cut,
          phaseAt dC cut = phaseAt dS cut ∧
          isThirdBuy dC cut = isThirdBuy dS cut ∧
          isThirdSell dC cut = isThirdSell dS cut ∧
          isPseudoThirdBuy dC cut = isPseudoThirdBuy dS cut ∧
          isPseudoThirdSell dC cut = isPseudoThirdSell dS cut ∧
          isOscillationBuy dC cut = isOscillationBuy dS cut ∧
          isOscillationSell dC cut = isOscillationSell dS cut ∧
          isConfirmedOscillationBuy dC cut = isConfirmedOscillationBuy dS cut ∧
          isConfirmedOscillationSell dC cut = isConfirmedOscillationSell dS cut ∧
          orderBarLast? dC cut = orderBarLast? dS cut
    | _, _ => False := by
  have hsot : SameOrderType xs (xs.map (amerCallBar P n)) := by
    refine ⟨by simp, ?_⟩
    intro i j x x' y y' hxi hxj hyi hyj
    rw [List.getElem?_map, hxi] at hyi
    rw [List.getElem?_map, hxj] at hyj
    have hy1 : y = amerCallBar P n x := (Option.some.inj hyi).symm
    have hy2 : y' = amerCallBar P n x' := (Option.some.inj hyj).symm
    subst hy1; subst hy2
    have hmem1 : x ∈ xs := List.mem_of_getElem? hxi
    have hmem2 : x' ∈ xs := List.mem_of_getElem? hxj
    have hu_pos : 0 < P.u ^ n := pow_pos (lt_trans P.hd_pos (lt_trans P.hd_lt_R P.hR_lt_u)) n
    have h1_lo : P.K < P.u ^ n * x.lo := hreach x hmem1
    have h1_hi : P.K < P.u ^ n * x.hi := lt_of_lt_of_le h1_lo (mul_le_mul_of_nonneg_left x.ordered (le_of_lt hu_pos))
    have h2_lo : P.K < P.u ^ n * x'.lo := hreach x' hmem2
    have h2_hi : P.K < P.u ^ n * x'.hi := lt_of_lt_of_le h2_lo (mul_le_mul_of_nonneg_left x'.ordered (le_of_lt hu_pos))
    have hiff : ∀ a b : ℚ, P.K < P.u ^ n * a → P.K < P.u ^ n * b →
        (a ≤ b ↔ amerCall P n a ≤ amerCall P n b) := by
      intro a b ha hb
      constructor
      · exact fun h => amerCall_mono P n h
      · intro hle
        by_contra hnot
        have hlt := lt_of_not_ge hnot
        have hstr := amerCall_strictMono_of_reachable P n hlt ha
        linarith
    exact ⟨hiff x.lo x'.lo h1_lo h2_lo, hiff x.lo x'.hi h1_lo h2_hi,
           hiff x.hi x'.lo h1_hi h2_lo, hiff x.hi x'.hi h1_hi h2_hi⟩
  have hres := kline_sameOrderType_full_invariance policy pr start cfg pol hlaws dir depth origin hsot
  dsimp only at hres ⊢
  refine ⟨hres.1, ?_⟩
  have h2 := hres.2
  cases hA : decompAtDepth? pol r dir depth origin (((segmentBase policy pr start cfg).build xs).seq) <;>
  cases hB : decompAtDepth? pol r dir depth origin (((segmentBase policy pr start cfg).build (xs.map (amerCallBar P n))).seq) <;>
  rw [hA, hB] at h2 <;> exact h2

/-- **K2 美式 CRR 实例主定理（同一剩余步数 `n`，可达区 `d^n * S < K` → 全链路严格镜像对偶）**：
固定剩余步数 `n`，若所有正股 K 线高点满足 `P.d ^ n * b.hi < P.K`，则美式 CRR 看跌 K 线（高低互换）
与正股的 `dualBar` 序列满足 `SameOrderType`，从而在翻转初始包含方向后，全层切点与 K5 落单下标相同，
买卖点严格对偶。 -/
theorem k2_amerPut_crr_fixed_step_mirror (P : CRRParams) (n : Nat)
    (policy : InitIncludePolicy) (pr : PenRule) (start : Nat) (cfg : SegRuleConfig)
    (pol : CenterPolicy) {r : BlockRule.{0}} (hlaws : InterfaceLaws r)
    (dir : CoarseDirPolicy) (depth origin : Nat) (xs : List (Bar ℚ))
    (hreach : ∀ b ∈ xs, P.d ^ n * b.hi < P.K) :
    let baseS := ((segmentBase policy pr start cfg).build xs).seq
    let baseP := ((segmentBase ⟨policy.initial.flip⟩ pr start cfg).build
      (xs.map (amerPutBar P n))).seq
    canonicalCuts r dir baseP = canonicalCuts r dir baseS ∧
    match decompAtDepth? pol r dir depth origin baseS,
          decompAtDepth? pol r dir depth origin baseP with
    | none, none => True
    | some dS, some dP =>
        ∀ cut,
          phaseAt dP cut = phaseAt dS cut ∧
          isThirdBuy dP cut = isThirdSell dS cut ∧
          isThirdSell dP cut = isThirdBuy dS cut ∧
          isPseudoThirdBuy dP cut = isPseudoThirdSell dS cut ∧
          isPseudoThirdSell dP cut = isPseudoThirdBuy dS cut ∧
          isOscillationBuy dP cut = isOscillationSell dS cut ∧
          isOscillationSell dP cut = isOscillationBuy dS cut ∧
          isConfirmedOscillationBuy dP cut = isConfirmedOscillationSell dS cut ∧
          isConfirmedOscillationSell dP cut = isConfirmedOscillationBuy dS cut ∧
          orderBarLast? dP cut = orderBarLast? dS cut
    | _, _ => False := by
  have hsot : SameOrderType (xs.map dualBar) (xs.map (amerPutBar P n)) := by
    refine ⟨by simp, ?_⟩
    intro i j x x' y y' hxi hxj hyi hyj
    rw [List.getElem?_map] at hxi hxj hyi hyj
    cases hx1 : xs[i]? with
    | none => simp [hx1] at hxi
    | some b1 =>
      cases hx2 : xs[j]? with
      | none => simp [hx2] at hxj
      | some b2 =>
        rw [hx1] at hxi hyi; rw [hx2] at hxj hyj
        have hx1' : x = dualBar b1 := (Option.some.inj hxi).symm
        have hx2' : x' = dualBar b2 := (Option.some.inj hxj).symm
        have hy1' : y = amerPutBar P n b1 := (Option.some.inj hyi).symm
        have hy2' : y' = amerPutBar P n b2 := (Option.some.inj hyj).symm
        subst hx1'; subst hx2'; subst hy1'; subst hy2'
        have hd_pos : 0 < P.d ^ n := pow_pos P.hd_pos n
        have h1_hi : P.d ^ n * b1.hi < P.K := hreach b1 (List.mem_of_getElem? hx1)
        have h1_lo : P.d ^ n * b1.lo < P.K := lt_of_le_of_lt (mul_le_mul_of_nonneg_left b1.ordered (le_of_lt hd_pos)) h1_hi
        have h2_hi : P.d ^ n * b2.hi < P.K := hreach b2 (List.mem_of_getElem? hx2)
        have h2_lo : P.d ^ n * b2.lo < P.K := lt_of_le_of_lt (mul_le_mul_of_nonneg_left b2.ordered (le_of_lt hd_pos)) h2_hi
        have hiff : ∀ a b : ℚ, P.d ^ n * a < P.K → P.d ^ n * b < P.K →
            (OrderDual.toDual a ≤ OrderDual.toDual b ↔ amerPut P n a ≤ amerPut P n b) := by
          intro a b ha hb
          rw [OrderDual.toDual_le_toDual]
          constructor
          · exact fun h => amerPut_anti P n h
          · intro hle
            by_contra hnot
            have hlt := lt_of_not_ge hnot
            have hstr := amerPut_strictAnti_of_reachable P n hlt ha
            linarith
        exact ⟨hiff b1.hi b2.hi h1_hi h2_hi, hiff b1.hi b2.lo h1_hi h2_lo,
               hiff b1.lo b2.hi h1_lo h2_hi, hiff b1.lo b2.lo h1_lo h2_lo⟩
  dsimp only
  have h1 := kline_sameOrderType_full_invariance ⟨policy.initial.flip⟩ pr start cfg pol hlaws dir depth origin hsot
  dsimp only at h1
  rw [segmentBase_dual policy pr start cfg xs] at h1
  set baseS := ((segmentBase policy pr start cfg).build xs).seq
  set baseP := ((segmentBase ⟨policy.initial.flip⟩ pr start cfg).build (xs.map (amerPutBar P n))).seq
  refine ⟨h1.1.trans (canonicalCuts_dual hlaws dir baseS), ?_⟩
  have hdu := decompAtDepth?_dual pol hlaws dir depth origin baseS
  have hs := h1.2
  cases hdS : decompAtDepth? pol r dir depth origin baseS with
  | none =>
    cases hdD : decompAtDepth? pol r dir depth origin (dualAltSeq baseS) with
    | none =>
      cases hdP : decompAtDepth? pol r dir depth origin baseP with
      | none => trivial
      | some _ => rw [hdD, hdP] at hs; cases hs
    | some _ => rw [hdS, hdD] at hdu; cases hdu
  | some dS =>
    cases hdD : decompAtDepth? pol r dir depth origin (dualAltSeq baseS) with
    | none => rw [hdS, hdD] at hdu; cases hdu
    | some dMid =>
      cases hdP : decompAtDepth? pol r dir depth origin baseP with
      | none => rw [hdD, hdP] at hs; cases hs
      | some dP =>
        rw [hdS, hdD] at hdu
        rw [hdD, hdP] at hs
        intro cut
        have hsc := hs cut
        have ht := isThirdBuy_mirror hdu cut
        have hpt := isPseudoThirdBuy_mirror hdu cut
        have hc1 := isConfirmedOscillation_mirror hdu cut
        exact ⟨hsc.1.trans (phaseAt_dual hdu cut),
          hsc.2.1.trans ht.2,
          hsc.2.2.1.trans ht.1,
          hsc.2.2.2.1.trans hpt.2,
          hsc.2.2.2.2.1.trans hpt.1,
          hsc.2.2.2.2.2.1.trans (oscillationPoint_dual hdu .down cut),
          hsc.2.2.2.2.2.2.1.trans (oscillationPoint_dual hdu .up cut),
          hsc.2.2.2.2.2.2.2.1.trans hc1.2,
          hsc.2.2.2.2.2.2.2.2.1.trans hc1.1,
          hsc.2.2.2.2.2.2.2.2.2.trans (orderBarLast?_dual hdu cut)⟩

/-- **K2 美式 CRR 提前行权区精确对偶推论**：
当 `1 < P.R` 且所有正股 K 线落在提前行权区 `0 < b.lo` 且 `b.hi ≤ P.K * (1 - 1 / P.R)` 内时，
美式看跌价格逐点等于 `P.K - S`（与步数 `n` 无关），从而美式看跌 K 线与正股 K 线全链路严格对偶
（即使在跨时刻、不同剩余步数下，只要全程留在提前行权区内仍精确成立）。 -/
theorem k2_amerPut_crr_earlyExercise_exact_mirror (P : CRRParams) (hR : 1 < P.R)
    (policy : InitIncludePolicy) (pr : PenRule) (start : Nat) (cfg : SegRuleConfig)
    (pol : CenterPolicy) {r : BlockRule.{0}} (hlaws : InterfaceLaws r)
    (dir : CoarseDirPolicy) (depth origin : Nat)
    (xs : List (Bar ℚ)) (steps : List Nat) (hlen : steps.length = xs.length)
    (hearly : ∀ b ∈ xs, 0 < b.lo ∧ b.hi ≤ P.K * (1 - 1 / P.R)) :
    let ys := (steps.zip xs).map (fun p => amerPutBar P p.1 p.2)
    let baseS := ((segmentBase policy pr start cfg).build xs).seq
    let baseP := ((segmentBase ⟨policy.initial.flip⟩ pr start cfg).build ys).seq
    canonicalCuts r dir baseP = canonicalCuts r dir baseS ∧
    match decompAtDepth? pol r dir depth origin baseS,
          decompAtDepth? pol r dir depth origin baseP with
    | none, none => True
    | some dS, some dP =>
        ∀ cut,
          phaseAt dP cut = phaseAt dS cut ∧
          isThirdBuy dP cut = isThirdSell dS cut ∧
          isThirdSell dP cut = isThirdBuy dS cut ∧
          isPseudoThirdBuy dP cut = isPseudoThirdSell dS cut ∧
          isPseudoThirdSell dP cut = isPseudoThirdBuy dS cut ∧
          isOscillationBuy dP cut = isOscillationSell dS cut ∧
          isOscillationSell dP cut = isOscillationBuy dS cut ∧
          isConfirmedOscillationBuy dP cut = isConfirmedOscillationSell dS cut ∧
          isConfirmedOscillationSell dP cut = isConfirmedOscillationBuy dS cut ∧
          orderBarLast? dP cut = orderBarLast? dS cut
    | _, _ => False := by
  dsimp only
  let g : OrderEmb (OrderDual ℚ) ℚ :=
    ⟨fun x => P.K - OrderDual.ofDual x, fun a b => by
      simp only [sub_le_sub_iff_left]
      exact Iff.rfl⟩
  have heq : (steps.zip xs).map (fun p => amerPutBar P p.1 p.2) =
      xs.map (fun b => mapBarEmb g (dualBar b)) := by
    apply List.ext_getElem
    · simp [List.length_zip, hlen]
    · intro i hi1 hi2
      have hi_s : i < steps.length := by simp [List.length_zip, hlen] at hi1; omega
      have hi_x : i < xs.length := by simp [List.length_zip, hlen] at hi1; omega
      simp only [List.getElem_map, List.getElem_zip]
      have hmem : xs[i]'hi_x ∈ xs := List.getElem_mem hi_x
      have hbd := hearly (xs[i]'hi_x) hmem
      have hlo_pos : 0 < (xs[i]'hi_x).lo := hbd.1
      have hhi_pos : 0 < (xs[i]'hi_x).hi := lt_of_lt_of_le hbd.1 (xs[i]'hi_x).ordered
      have hhi_le : (xs[i]'hi_x).hi ≤ P.K * (1 - 1 / P.R) := hbd.2
      have hlo_le : (xs[i]'hi_x).lo ≤ P.K * (1 - 1 / P.R) := le_trans (xs[i]'hi_x).ordered hbd.2
      have hK_ge : ∀ S : ℚ, 0 < S → S ≤ P.K * (1 - 1 / P.R) → S ≤ P.K := by
        intro S _ hle
        have h1 : 1 - 1 / P.R ≤ 1 := by
          have : 0 ≤ 1 / P.R := by positivity
          linarith
        have h2 : P.K * (1 - 1 / P.R) ≤ P.K * 1 :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt P.hK_pos)
        linarith
      have hput_eq : ∀ (n : Nat) (S : ℚ), 0 < S → S ≤ P.K * (1 - 1 / P.R) →
          amerPut P n S = P.K - S := by
        intro n S hpos hle
        cases n with
        | zero =>
          simp only [amerPut, crrAmer, putIntrinsic]
          exact max_eq_left (sub_nonneg.mpr (hK_ge S hpos hle))
        | succ m =>
          exact amerPut_earlyExercise_eq P hR m hpos hle
      exact Chan.Proofs.InterfaceLaws.bar_ext
        (by
          simp only [amerPutBar, mapBarEmb, dualBar, g, OrderDual.ofDual_toDual]
          exact hput_eq (steps[i]'hi_s) (xs[i]'hi_x).hi hhi_pos hhi_le)
        (by
          simp only [amerPutBar, mapBarEmb, dualBar, g, OrderDual.ofDual_toDual]
          exact hput_eq (steps[i]'hi_s) (xs[i]'hi_x).lo hlo_pos hlo_le)
  rw [heq]
  have hres := kline_strictAnti_full_mirror g policy pr start cfg pol hlaws dir depth origin xs
  dsimp only at hres
  refine ⟨hres.1, ?_⟩
  have h2 := hres.2
  cases hA : decompAtDepth? pol r dir depth origin (((segmentBase policy pr start cfg).build xs).seq) <;>
  cases hB : decompAtDepth? pol r dir depth origin (((segmentBase ⟨policy.initial.flip⟩ pr start cfg).build (xs.map (fun b => mapBarEmb g (dualBar b)))).seq) <;>
  rw [hA, hB] at h2 <;> exact h2

/-- **K3 美式 CRR 到期退化推论（`n = 0`）**：
剩余步数 `n = 0` 时，美式 CRR 看涨 K 线逐根等于看涨内在价值截断 `callIntrinsicBar P.K`；
从而当所有正股 K 线低点 `P.K ≤ b.lo` 时，两张图全链路一致。 -/
theorem k3_amerCall_crr_expiry_invariance (P : CRRParams)
    (policy : InitIncludePolicy) (pr : PenRule) (start : Nat) (cfg : SegRuleConfig)
    (pol : CenterPolicy) {r : BlockRule.{0}} (hlaws : InterfaceLaws r)
    (dir : CoarseDirPolicy) (depth origin : Nat) (xs : List (Bar ℚ))
    (habove : ∀ b ∈ xs, P.K ≤ b.lo) :
    let baseS := ((segmentBase policy pr start cfg).build xs).seq
    let baseC := ((segmentBase policy pr start cfg).build (xs.map (amerCallBar P 0))).seq
    canonicalCuts r dir baseC = canonicalCuts r dir baseS ∧
    match decompAtDepth? pol r dir depth origin baseS,
          decompAtDepth? pol r dir depth origin baseC with
    | none, none => True
    | some d, some d' =>
        IsEmbDecomp (subShiftEmb P.K) d d' ∧
        ∀ cut,
          phaseAt d' cut = phaseAt d cut ∧
          isThirdBuy d' cut = isThirdBuy d cut ∧
          isThirdSell d' cut = isThirdSell d cut ∧
          isPseudoThirdBuy d' cut = isPseudoThirdBuy d cut ∧
          isPseudoThirdSell d' cut = isPseudoThirdSell d cut ∧
          isOscillationBuy d' cut = isOscillationBuy d cut ∧
          isOscillationSell d' cut = isOscillationSell d cut ∧
          isConfirmedOscillationBuy d' cut = isConfirmedOscillationBuy d cut ∧
          isConfirmedOscillationSell d' cut = isConfirmedOscillationSell d cut ∧
          orderBarLast? d' cut = orderBarLast? d cut
    | _, _ => False := by
  dsimp only
  have heq : xs.map (amerCallBar P 0) = xs.map (callIntrinsicBar P.K) := by
    apply List.map_congr_left
    intro b _
    exact Chan.Proofs.InterfaceLaws.bar_ext
      (amerCall_zero_steps_eq_intrinsic P b.lo)
      (amerCall_zero_steps_eq_intrinsic P b.hi)
  rw [heq]
  have hres := k3_intrinsic_kline_invariance P.K policy pr start cfg pol hlaws dir depth origin xs habove
  dsimp only at hres
  refine ⟨hres.1, ?_⟩
  have h2 := hres.2
  cases hA : decompAtDepth? pol r dir depth origin (((segmentBase policy pr start cfg).build xs).seq) <;>
  cases hB : decompAtDepth? pol r dir depth origin (((segmentBase policy pr start cfg).build (xs.map (callIntrinsicBar P.K))).seq) <;>
  rw [hA, hB] at h2 <;> exact h2

end

end ChanLab.Signal.OptionGreeks
