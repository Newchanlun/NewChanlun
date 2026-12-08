module

public import Chan.Proxy.Ema
public import Chan.Proxy.Macd
public import Chan.Proxy.MaArea
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Chan.Proofs.ProxyKernel

open Chan.Proxy

/-! ## 辅助定义 -/

/-- 周期 `N` 的指数均线的滞后系数 `(N - 1) / 2`。 -/
def lag (N : ℕ+) : ℚ := ((N.val : ℚ) - 1) / 2

/-- 标准 DIF 的价格核在滞后 `j` 处的系数。 -/
def difKernel (j : ℕ) : ℚ :=
  (1 - ZeroAxisBoundData.q12) * ZeroAxisBoundData.q12 ^ j -
    (1 - ZeroAxisBoundData.q26) * ZeroAxisBoundData.q26 ^ j

/-- 细周期上的两条价格路径：只在时刻 2 不同，奇数时刻（粗周期的收盘采样点）处处相同。 -/
def fineA : ℕ → ℚ := fun _ => 0

/-- 见 `fineA`。 -/
def fineB : ℕ → ℚ := fun t => if t = 2 then 1 else 0

/-! ## 一、指数均线：残差等于系数乘增量 -/

theorem ofPeriod_alpha (N : ℕ+) (seed : EmaSeed) :
    (EmaParams.ofPeriod N seed).alpha = 2 / ((N.val : ℚ) + 1) := by sorry

theorem one_sub_ofPeriod_alpha (N : ℕ+) (seed : EmaSeed) :
    1 - (EmaParams.ofPeriod N seed).alpha = emaDecay N := by sorry

theorem ema_residual_succ (p : EmaParams) (price : ℕ → ℚ) (t : ℕ) :
    p.alpha * (price (t + 1) - emaSeq p price (t + 1)) =
      (1 - p.alpha) * (emaSeq p price (t + 1) - emaSeq p price t) := by sorry

theorem ema_residual_succ_period (N : ℕ+) (seed : EmaSeed) (price : ℕ → ℚ) (t : ℕ) :
    price (t + 1) - emaSeq (EmaParams.ofPeriod N seed) price (t + 1) =
      lag N * (emaSeq (EmaParams.ofPeriod N seed) price (t + 1) -
        emaSeq (EmaParams.ofPeriod N seed) price t) := by sorry

theorem ema_residual_zero_firstValue (p : EmaParams) (price : ℕ → ℚ)
    (h : p.seed = .firstValue) : price 0 - emaSeq p price 0 = 0 := by sorry

theorem ema_residual_zero_priorState (p : EmaParams) (price : ℕ → ℚ) (pre : ℚ)
    (h : p.seed = .priorState pre) :
    p.alpha * (price 0 - emaSeq p price 0) = (1 - p.alpha) * (emaSeq p price 0 - pre) := by sorry

theorem emaSeq_kernel (p : EmaParams) (price : ℕ → ℚ) (t : ℕ) :
    emaSeq p price t = (1 - p.alpha) ^ t * p.init (price 0) +
      p.alpha * ∑ i ∈ Finset.range t, (1 - p.alpha) ^ i * price (t - i) := by sorry

theorem emaSeq_mem_band (p : EmaParams) (price : ℕ → ℚ) (t : ℕ) (lo hi : ℚ)
    (h0 : lo ≤ p.init (price 0) ∧ p.init (price 0) ≤ hi)
    (h : ∀ k, 1 ≤ k → k ≤ t → lo ≤ price k ∧ price k ≤ hi) :
    lo ≤ emaSeq p price t ∧ emaSeq p price t ≤ hi := by sorry

theorem emaSeq_const (p : EmaParams) (c : ℚ) (t : ℕ) (h : p.seed = .firstValue) :
    emaSeq p (fun _ => c) t = c := by sorry

theorem emaSeq_add_const (p : EmaParams) (price : ℕ → ℚ) (c : ℚ) (t : ℕ)
    (h : p.seed = .firstValue) :
    emaSeq p (fun k => price k + c) t = emaSeq p price t + c := by sorry

theorem emaSeq_mul_const (p : EmaParams) (price : ℕ → ℚ) (c : ℚ) (t : ℕ)
    (h : p.seed = .firstValue) :
    emaSeq p (fun k => c * price k) t = c * emaSeq p price t := by sorry

theorem emaSeq_linear_firstValue (p : EmaParams) (a v : ℚ) (t : ℕ) (h : p.seed = .firstValue) :
    p.alpha * emaSeq p (fun k : ℕ => a + v * (k : ℚ)) t =
      p.alpha * (a + v * (t : ℚ)) - v * (1 - p.alpha) * (1 - (1 - p.alpha) ^ t) := by sorry

theorem emaSeq_linear_steady (p : EmaParams) (a v : ℚ) (t : ℕ)
    (h : p.seed = .priorState (a - v / p.alpha)) :
    p.alpha * emaSeq p (fun k : ℕ => a + v * (k : ℚ)) t =
      p.alpha * (a + v * (t : ℚ)) - v * (1 - p.alpha) := by sorry

/-! ## 二、柱和与变差 -/

theorem posSum_nonneg (bars : ℕ → ℚ) (s e : ℕ) : 0 ≤ posSum bars s e := by sorry

theorem negSum_nonneg (bars : ℕ → ℚ) (s e : ℕ) : 0 ≤ negSum bars s e := by sorry

theorem posSum_sub_negSum (bars : ℕ → ℚ) (s e : ℕ) :
    posSum bars s e - negSum bars s e = signedSum bars s e := by sorry

theorem posSum_add_negSum (bars : ℕ → ℚ) (s e : ℕ) :
    posSum bars s e + negSum bars s e = absSum bars s e := by sorry

theorem signedSum_append (bars : ℕ → ℚ) (s m e : ℕ) (hs : s ≤ m + 1) (he : m ≤ e) :
    signedSum bars s m + signedSum bars (m + 1) e = signedSum bars s e := by sorry

theorem posVar_nonneg (x : ℕ → ℚ) (s e : ℕ) : 0 ≤ posVar x s e := by sorry

theorem negVar_nonneg (x : ℕ → ℚ) (s e : ℕ) : 0 ≤ negVar x s e := by sorry

theorem posVar_append (x : ℕ → ℚ) (s m e : ℕ) (hs : s ≤ m) (he : m ≤ e) :
    posVar x s m + posVar x m e = posVar x s e := by sorry

theorem posVar_sub_negVar (x : ℕ → ℚ) (s e : ℕ) :
    posVar x s e - negVar x s e = endpointDiff x s e := by sorry

theorem abs_endpointDiff_le_totalVar (x : ℕ → ℚ) (s e : ℕ) :
    |endpointDiff x s e| ≤ totalVar x s e := by sorry

theorem endpointDiff_le_posVar (x : ℕ → ℚ) (s e : ℕ) : endpointDiff x s e ≤ posVar x s e := by
  sorry

theorem posVar_eq_endpointDiff_of_monotone (x : ℕ → ℚ) (s e : ℕ)
    (h : ∀ t, s ≤ t → t < e → x t ≤ x (t + 1)) :
    posVar x s e = endpointDiff x s e ∧ negVar x s e = 0 := by sorry

theorem posVar_eq_posSum_diff (x : ℕ → ℚ) (s e : ℕ) :
    posVar x s e = posSum (fun t => x t - x (t - 1)) (s + 1) e := by sorry

theorem negVar_eq_negSum_diff (x : ℕ → ℚ) (s e : ℕ) :
    negVar x s e = negSum (fun t => x t - x (t - 1)) (s + 1) e := by sorry

theorem totalVar_eq_absSum_diff (x : ℕ → ℚ) (s e : ℕ) :
    totalVar x s e = absSum (fun t => x t - x (t - 1)) (s + 1) e := by sorry

theorem endpointDiff_eq_signedSum_diff (x : ℕ → ℚ) (s e : ℕ) :
    endpointDiff x s e = signedSum (fun t => x t - x (t - 1)) (s + 1) e := by sorry

/-! ## 三、MACD：柱高等于系数乘 DEA 的增量 -/

theorem macdSeq_dif (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) :
    (macdSeq p price t).dif =
      emaSeq (EmaParams.ofPeriod p.fast p.fastSeed) price t -
        emaSeq (EmaParams.ofPeriod p.slow p.slowSeed) price t := by sorry

theorem macdSeq_dea (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) :
    (macdSeq p price t).dea =
      emaSeq (EmaParams.ofPeriod p.signal p.sigSeed) (fun k => (macdSeq p price k).dif) t := by
  sorry

theorem macdSeq_hist (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) :
    (macdSeq p price t).hist = 2 * ((macdSeq p price t).dif - (macdSeq p price t).dea) := by sorry

theorem macdSeq_dif_succ (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) :
    (macdSeq p price (t + 1)).dif =
      lag p.slow * (emaSeq (EmaParams.ofPeriod p.slow p.slowSeed) price (t + 1) -
          emaSeq (EmaParams.ofPeriod p.slow p.slowSeed) price t) -
        lag p.fast * (emaSeq (EmaParams.ofPeriod p.fast p.fastSeed) price (t + 1) -
          emaSeq (EmaParams.ofPeriod p.fast p.fastSeed) price t) := by sorry

theorem macdSeq_hist_succ (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) :
    (macdSeq p price (t + 1)).hist =
      ((p.signal.val : ℚ) - 1) * ((macdSeq p price (t + 1)).dea - (macdSeq p price t).dea) := by
  sorry

theorem macdSeq_hist_zero_firstValue (p : MacdParams) (price : ℕ → ℚ)
    (h : p.sigSeed = .firstValue) : (macdSeq p price 0).hist = 0 := by sorry

theorem macdSeq_hist_pos_iff (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) (h : 1 < p.signal) :
    0 < (macdSeq p price (t + 1)).hist ↔
      (macdSeq p price t).dea < (macdSeq p price (t + 1)).dea := by sorry

theorem macdSeq_hist_neg_iff (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) (h : 1 < p.signal) :
    (macdSeq p price (t + 1)).hist < 0 ↔
      (macdSeq p price (t + 1)).dea < (macdSeq p price t).dea := by sorry

theorem macdSeq_hist_eq_zero_of_signal_one (p : MacdParams) (price : ℕ → ℚ) (t : ℕ)
    (h : p.signal = 1) : (macdSeq p price (t + 1)).hist = 0 := by sorry

theorem macd_posSum_eq (p : MacdParams) (price : ℕ → ℚ) (s e : ℕ) :
    posSum (fun t => (macdSeq p price t).hist) (s + 1) e =
      ((p.signal.val : ℚ) - 1) * posVar (fun t => (macdSeq p price t).dea) s e := by sorry

theorem macd_negSum_eq (p : MacdParams) (price : ℕ → ℚ) (s e : ℕ) :
    negSum (fun t => (macdSeq p price t).hist) (s + 1) e =
      ((p.signal.val : ℚ) - 1) * negVar (fun t => (macdSeq p price t).dea) s e := by sorry

theorem macd_absSum_eq (p : MacdParams) (price : ℕ → ℚ) (s e : ℕ) :
    absSum (fun t => (macdSeq p price t).hist) (s + 1) e =
      ((p.signal.val : ℚ) - 1) * totalVar (fun t => (macdSeq p price t).dea) s e := by sorry

theorem macd_signedSum_eq (p : MacdParams) (price : ℕ → ℚ) (s e : ℕ) :
    signedSum (fun t => (macdSeq p price t).hist) (s + 1) e =
      ((p.signal.val : ℚ) - 1) * endpointDiff (fun t => (macdSeq p price t).dea) s e := by sorry

/-! ## 四、匀速与匀加速路径上的定态读数 -/

theorem macd_dif_linear_steady (fast slow signal : ℕ+) (h : fast < slow) (sig : EmaSeed)
    (v : ℚ) (t : ℕ) :
    (macdSeq ⟨fast, slow, signal, h, .priorState (-v - v * lag fast),
        .priorState (-v - v * lag slow), sig⟩ (fun k : ℕ => v * (k : ℚ)) t).dif =
      v * (lag slow - lag fast) := by sorry

theorem macd_hist_quadratic_steady (fast slow signal : ℕ+) (h : fast < slow) (c : ℚ) (t : ℕ) :
    let st : ℕ+ → ℚ := fun N => c + 2 * c * lag N + c * lag N * (1 + 2 * lag N)
    let g : ℚ := 2 * c * (lag slow - lag fast)
    (macdSeq ⟨fast, slow, signal, h, .priorState (st fast), .priorState (st slow),
        .priorState (st fast - st slow - lag signal * g)⟩ (fun k : ℕ => c * (k : ℚ) ^ 2) t).hist =
      ((signal.val : ℚ) - 1) * ((slow.val : ℚ) - (fast.val : ℚ)) * c := by sorry

theorem macd_standard_gain :
    2 * lag 9 * (lag 26 - lag 12) = 56 ∧ lag 9 * (lag 26 - lag 12) = 28 ∧
      lag 26 - lag 12 = 7 := by sorry

/-! ## 五、零轴回拉界 -/

theorem difKernel_nonneg_of_lt_nine (j : ℕ) (h : j < 9) : 0 ≤ difKernel j := by sorry

theorem difKernel_nonpos_of_nine_le (j : ℕ) (h : 9 ≤ j) : difKernel j ≤ 0 := by sorry

theorem coefA_eq_kernel_sum :
    ZeroAxisBoundData.coefA = ∑ j ∈ Finset.range 9, difKernel j := by sorry

theorem coefA_pos : 0 < ZeroAxisBoundData.coefA := by sorry

theorem delta_nonneg (d : ZeroAxisBoundData) : 0 ≤ d.delta := by sorry

theorem seedWithinDelta_firstValue_delta (d : ZeroAxisBoundData) :
    d.SeedWithinDelta .firstValue d.delta := by sorry

theorem delta_le_of_seedWithinDelta (d : ZeroAxisBoundData) (δ : ℚ)
    (h : d.SeedWithinDelta .firstValue δ) : d.delta ≤ δ := by sorry

theorem bound_mono (d : ZeroAxisBoundData) (δ δ' : ℚ) (h : δ ≤ δ') : d.bound δ ≤ d.bound δ' := by
  sorry

theorem abs_dif_le_bound (d : ZeroAxisBoundData) (seed : EmaSeed) (δ : ℚ)
    (h : d.SeedWithinDelta seed δ) : |d.dif seed| ≤ d.bound δ := by sorry

theorem difWithinSeedBound_iff (d : ZeroAxisBoundData) (seed : EmaSeed) (δ : ℚ) :
    d.difWithinSeedBound seed δ ↔ d.SeedWithinDelta seed δ := by sorry

theorem difWithinBound_holds (d : ZeroAxisBoundData) : d.difWithinBound := by sorry

/-! ## 六、均线面积 -/

theorem maSignedArea_eq_signedSum (fast slow : ℕ → ℚ) (s e : ℕ) :
    maSignedArea fast slow s e = signedSum (fun t => fast t - slow t) s e := by sorry

theorem maPosArea_sub_maNegArea (fast slow : ℕ → ℚ) (s e : ℕ) :
    maPosArea fast slow s e - maNegArea fast slow s e = maSignedArea fast slow s e := by sorry

theorem maAvgForce_nonneg (fast slow : ℕ → ℚ) (s e : ℕ) (h : s ≤ e) :
    0 ≤ maAvgForce fast slow s e h := by sorry

theorem abs_maSignedAvgForce_le_maAvgForce (fast slow : ℕ → ℚ) (s e : ℕ) (h : s ≤ e) :
    |maSignedAvgForce fast slow s e h| ≤ maAvgForce fast slow s e h := by sorry

/-! ## 七、细周期上调参数读不出粗周期的图 -/

theorem fine_paths_agree_on_coarse_samples : ∀ t : ℕ, fineA (2 * t + 1) = fineB (2 * t + 1) := by
  sorry

theorem fine_ema_separates (p : EmaParams) (h : p.alpha < 1) :
    emaSeq p fineA 3 ≠ emaSeq p fineB 3 := by sorry

end Chan.Proofs.ProxyKernel
