module

public import Aesop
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


-- 1 ofPeriod_alpha
example (N : ℕ+) (seed : EmaSeed) :
    (EmaParams.ofPeriod N seed).alpha = 2 / ((N.val : ℚ) + 1) := by
  omega

-- 2 one_sub_ofPeriod_alpha
example (N : ℕ+) (seed : EmaSeed) :
    1 - (EmaParams.ofPeriod N seed).alpha = emaDecay N := by
  omega

-- 3 ema_residual_succ
example (p : EmaParams) (price : ℕ → ℚ) (t : ℕ) :
    p.alpha * (price (t + 1) - emaSeq p price (t + 1)) =
      (1 - p.alpha) * (emaSeq p price (t + 1) - emaSeq p price t) := by
  omega

-- 4 ema_residual_succ_period
example (N : ℕ+) (seed : EmaSeed) (price : ℕ → ℚ) (t : ℕ) :
    price (t + 1) - emaSeq (EmaParams.ofPeriod N seed) price (t + 1) =
      lag N * (emaSeq (EmaParams.ofPeriod N seed) price (t + 1) -
        emaSeq (EmaParams.ofPeriod N seed) price t) := by
  omega

-- 5 ema_residual_zero_firstValue
example (p : EmaParams) (price : ℕ → ℚ)
    (h : p.seed = .firstValue) : price 0 - emaSeq p price 0 = 0 := by
  omega

-- 6 ema_residual_zero_priorState
example (p : EmaParams) (price : ℕ → ℚ) (pre : ℚ)
    (h : p.seed = .priorState pre) :
    p.alpha * (price 0 - emaSeq p price 0) = (1 - p.alpha) * (emaSeq p price 0 - pre) := by
  omega

-- 7 emaSeq_kernel
example (p : EmaParams) (price : ℕ → ℚ) (t : ℕ) :
    emaSeq p price t = (1 - p.alpha) ^ t * p.init (price 0) +
      p.alpha * ∑ i ∈ Finset.range t, (1 - p.alpha) ^ i * price (t - i) := by
  omega

-- 8 emaSeq_mem_band
example (p : EmaParams) (price : ℕ → ℚ) (t : ℕ) (lo hi : ℚ)
    (h0 : lo ≤ p.init (price 0) ∧ p.init (price 0) ≤ hi)
    (h : ∀ k, 1 ≤ k → k ≤ t → lo ≤ price k ∧ price k ≤ hi) :
    lo ≤ emaSeq p price t ∧ emaSeq p price t ≤ hi := by
  omega

-- 9 emaSeq_const
example (p : EmaParams) (c : ℚ) (t : ℕ) (h : p.seed = .firstValue) :
    emaSeq p (fun _ => c) t = c := by
  omega

-- 10 emaSeq_add_const
example (p : EmaParams) (price : ℕ → ℚ) (c : ℚ) (t : ℕ)
    (h : p.seed = .firstValue) :
    emaSeq p (fun k => price k + c) t = emaSeq p price t + c := by
  omega

-- 11 emaSeq_mul_const
example (p : EmaParams) (price : ℕ → ℚ) (c : ℚ) (t : ℕ)
    (h : p.seed = .firstValue) :
    emaSeq p (fun k => c * price k) t = c * emaSeq p price t := by
  omega

-- 12 emaSeq_linear_firstValue
example (p : EmaParams) (a v : ℚ) (t : ℕ) (h : p.seed = .firstValue) :
    p.alpha * emaSeq p (fun k : ℕ => a + v * (k : ℚ)) t =
      p.alpha * (a + v * (t : ℚ)) - v * (1 - p.alpha) * (1 - (1 - p.alpha) ^ t) := by
  omega

-- 13 emaSeq_linear_steady
example (p : EmaParams) (a v : ℚ) (t : ℕ)
    (h : p.seed = .priorState (a - v / p.alpha)) :
    p.alpha * emaSeq p (fun k : ℕ => a + v * (k : ℚ)) t =
      p.alpha * (a + v * (t : ℚ)) - v * (1 - p.alpha) := by
  omega

-- 14 posSum_nonneg
example (bars : ℕ → ℚ) (s e : ℕ) : 0 ≤ posSum bars s e := by
  omega

-- 15 negSum_nonneg
example (bars : ℕ → ℚ) (s e : ℕ) : 0 ≤ negSum bars s e := by
  omega

-- 16 posSum_sub_negSum
example (bars : ℕ → ℚ) (s e : ℕ) :
    posSum bars s e - negSum bars s e = signedSum bars s e := by
  omega

-- 17 posSum_add_negSum
example (bars : ℕ → ℚ) (s e : ℕ) :
    posSum bars s e + negSum bars s e = absSum bars s e := by
  omega

-- 18 signedSum_append
example (bars : ℕ → ℚ) (s m e : ℕ) (hs : s ≤ m + 1) (he : m ≤ e) :
    signedSum bars s m + signedSum bars (m + 1) e = signedSum bars s e := by
  omega

-- 19 posVar_nonneg
example (x : ℕ → ℚ) (s e : ℕ) : 0 ≤ posVar x s e := by
  omega

-- 20 negVar_nonneg
example (x : ℕ → ℚ) (s e : ℕ) : 0 ≤ negVar x s e := by
  omega

-- 21 posVar_append
example (x : ℕ → ℚ) (s m e : ℕ) (hs : s ≤ m) (he : m ≤ e) :
    posVar x s m + posVar x m e = posVar x s e := by
  omega

-- 22 posVar_sub_negVar
example (x : ℕ → ℚ) (s e : ℕ) :
    posVar x s e - negVar x s e = endpointDiff x s e := by
  omega

-- 23 abs_endpointDiff_le_totalVar
example (x : ℕ → ℚ) (s e : ℕ) :
    |endpointDiff x s e| ≤ totalVar x s e := by
  omega

-- 24 endpointDiff_le_posVar
example (x : ℕ → ℚ) (s e : ℕ) : endpointDiff x s e ≤ posVar x s e := by
  omega

-- 25 posVar_eq_endpointDiff_of_monotone
example (x : ℕ → ℚ) (s e : ℕ)
    (h : ∀ t, s ≤ t → t < e → x t ≤ x (t + 1)) :
    posVar x s e = endpointDiff x s e ∧ negVar x s e = 0 := by
  omega

-- 26 posVar_eq_posSum_diff
example (x : ℕ → ℚ) (s e : ℕ) :
    posVar x s e = posSum (fun t => x t - x (t - 1)) (s + 1) e := by
  omega

-- 27 negVar_eq_negSum_diff
example (x : ℕ → ℚ) (s e : ℕ) :
    negVar x s e = negSum (fun t => x t - x (t - 1)) (s + 1) e := by
  omega

-- 28 totalVar_eq_absSum_diff
example (x : ℕ → ℚ) (s e : ℕ) :
    totalVar x s e = absSum (fun t => x t - x (t - 1)) (s + 1) e := by
  omega

-- 29 endpointDiff_eq_signedSum_diff
example (x : ℕ → ℚ) (s e : ℕ) :
    endpointDiff x s e = signedSum (fun t => x t - x (t - 1)) (s + 1) e := by
  omega

-- 30 macdSeq_dif
example (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) :
    (macdSeq p price t).dif =
      emaSeq (EmaParams.ofPeriod p.fast p.fastSeed) price t -
        emaSeq (EmaParams.ofPeriod p.slow p.slowSeed) price t := by
  omega

-- 31 macdSeq_dea
example (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) :
    (macdSeq p price t).dea =
      emaSeq (EmaParams.ofPeriod p.signal p.sigSeed) (fun k => (macdSeq p price k).dif) t := by
  omega

-- 32 macdSeq_hist
example (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) :
    (macdSeq p price t).hist = 2 * ((macdSeq p price t).dif - (macdSeq p price t).dea) := by
  omega

-- 33 macdSeq_dif_succ
example (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) :
    (macdSeq p price (t + 1)).dif =
      lag p.slow * (emaSeq (EmaParams.ofPeriod p.slow p.slowSeed) price (t + 1) -
          emaSeq (EmaParams.ofPeriod p.slow p.slowSeed) price t) -
        lag p.fast * (emaSeq (EmaParams.ofPeriod p.fast p.fastSeed) price (t + 1) -
          emaSeq (EmaParams.ofPeriod p.fast p.fastSeed) price t) := by
  omega

-- 34 macdSeq_hist_succ
example (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) :
    (macdSeq p price (t + 1)).hist =
      ((p.signal.val : ℚ) - 1) * ((macdSeq p price (t + 1)).dea - (macdSeq p price t).dea) := by
  omega

-- 35 macdSeq_hist_zero_firstValue
example (p : MacdParams) (price : ℕ → ℚ)
    (h : p.sigSeed = .firstValue) : (macdSeq p price 0).hist = 0 := by
  omega

-- 36 macdSeq_hist_pos_iff
example (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) (h : 1 < p.signal) :
    0 < (macdSeq p price (t + 1)).hist ↔
      (macdSeq p price t).dea < (macdSeq p price (t + 1)).dea := by
  omega

-- 37 macdSeq_hist_neg_iff
example (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) (h : 1 < p.signal) :
    (macdSeq p price (t + 1)).hist < 0 ↔
      (macdSeq p price (t + 1)).dea < (macdSeq p price t).dea := by
  omega

-- 38 macdSeq_hist_eq_zero_of_signal_one
example (p : MacdParams) (price : ℕ → ℚ) (t : ℕ)
    (h : p.signal = 1) : (macdSeq p price (t + 1)).hist = 0 := by
  omega

-- 39 macd_posSum_eq
example (p : MacdParams) (price : ℕ → ℚ) (s e : ℕ) :
    posSum (fun t => (macdSeq p price t).hist) (s + 1) e =
      ((p.signal.val : ℚ) - 1) * posVar (fun t => (macdSeq p price t).dea) s e := by
  omega

-- 40 macd_negSum_eq
example (p : MacdParams) (price : ℕ → ℚ) (s e : ℕ) :
    negSum (fun t => (macdSeq p price t).hist) (s + 1) e =
      ((p.signal.val : ℚ) - 1) * negVar (fun t => (macdSeq p price t).dea) s e := by
  omega

-- 41 macd_absSum_eq
example (p : MacdParams) (price : ℕ → ℚ) (s e : ℕ) :
    absSum (fun t => (macdSeq p price t).hist) (s + 1) e =
      ((p.signal.val : ℚ) - 1) * totalVar (fun t => (macdSeq p price t).dea) s e := by
  omega

-- 42 macd_signedSum_eq
example (p : MacdParams) (price : ℕ → ℚ) (s e : ℕ) :
    signedSum (fun t => (macdSeq p price t).hist) (s + 1) e =
      ((p.signal.val : ℚ) - 1) * endpointDiff (fun t => (macdSeq p price t).dea) s e := by
  omega

-- 43 macd_dif_linear_steady
example (fast slow signal : ℕ+) (h : fast < slow) (sig : EmaSeed)
    (v : ℚ) (t : ℕ) :
    (macdSeq ⟨fast, slow, signal, h, .priorState (-v - v * lag fast),
        .priorState (-v - v * lag slow), sig⟩ (fun k : ℕ => v * (k : ℚ)) t).dif =
      v * (lag slow - lag fast) := by
  omega

-- 44 macd_hist_quadratic_steady
example (fast slow signal : ℕ+) (h : fast < slow) (c : ℚ) (t : ℕ) :
    let st : ℕ+ → ℚ := fun N => c + 2 * c * lag N + c * lag N * (1 + 2 * lag N)
    let g : ℚ := 2 * c * (lag slow - lag fast)
    (macdSeq ⟨fast, slow, signal, h, .priorState (st fast), .priorState (st slow),
        .priorState (st fast - st slow - lag signal * g)⟩ (fun k : ℕ => c * (k : ℚ) ^ 2) t).hist =
      ((signal.val : ℚ) - 1) * ((slow.val : ℚ) - (fast.val : ℚ)) * c := by
  omega

-- 45 macd_standard_gain
example :
    2 * lag 9 * (lag 26 - lag 12) = 56 ∧ lag 9 * (lag 26 - lag 12) = 28 ∧
      lag 26 - lag 12 = 7 := by
  omega

-- 46 difKernel_nonneg_of_lt_nine
example (j : ℕ) (h : j < 9) : 0 ≤ difKernel j := by
  omega

-- 47 difKernel_nonpos_of_nine_le
example (j : ℕ) (h : 9 ≤ j) : difKernel j ≤ 0 := by
  omega

-- 48 coefA_eq_kernel_sum
example :
    ZeroAxisBoundData.coefA = ∑ j ∈ Finset.range 9, difKernel j := by
  omega

-- 49 coefA_pos
example : 0 < ZeroAxisBoundData.coefA := by
  omega

-- 50 delta_nonneg
example (d : ZeroAxisBoundData) : 0 ≤ d.delta := by
  omega

-- 51 seedWithinDelta_firstValue_delta
example (d : ZeroAxisBoundData) :
    d.SeedWithinDelta .firstValue d.delta := by
  omega

-- 52 delta_le_of_seedWithinDelta
example (d : ZeroAxisBoundData) (δ : ℚ)
    (h : d.SeedWithinDelta .firstValue δ) : d.delta ≤ δ := by
  omega

-- 53 bound_mono
example (d : ZeroAxisBoundData) (δ δ' : ℚ) (h : δ ≤ δ') : d.bound δ ≤ d.bound δ' := by
  omega

-- 54 abs_dif_le_bound
example (d : ZeroAxisBoundData) (seed : EmaSeed) (δ : ℚ)
    (h : d.SeedWithinDelta seed δ) : |d.dif seed| ≤ d.bound δ := by
  omega

-- 55 difWithinSeedBound_iff
example (d : ZeroAxisBoundData) (seed : EmaSeed) (δ : ℚ) :
    d.difWithinSeedBound seed δ ↔ d.SeedWithinDelta seed δ := by
  omega

-- 56 difWithinBound_holds
example (d : ZeroAxisBoundData) : d.difWithinBound := by
  omega

-- 57 maSignedArea_eq_signedSum
example (fast slow : ℕ → ℚ) (s e : ℕ) :
    maSignedArea fast slow s e = signedSum (fun t => fast t - slow t) s e := by
  omega

-- 58 maPosArea_sub_maNegArea
example (fast slow : ℕ → ℚ) (s e : ℕ) :
    maPosArea fast slow s e - maNegArea fast slow s e = maSignedArea fast slow s e := by
  omega

-- 59 maAvgForce_nonneg
example (fast slow : ℕ → ℚ) (s e : ℕ) (h : s ≤ e) :
    0 ≤ maAvgForce fast slow s e h := by
  omega

-- 60 abs_maSignedAvgForce_le_maAvgForce
example (fast slow : ℕ → ℚ) (s e : ℕ) (h : s ≤ e) :
    |maSignedAvgForce fast slow s e h| ≤ maAvgForce fast slow s e h := by
  omega

-- 61 fine_paths_agree_on_coarse_samples
example : ∀ t : ℕ, fineA (2 * t + 1) = fineB (2 * t + 1) := by
  omega

-- 62 fine_ema_separates
example (p : EmaParams) (h : p.alpha < 1) :
    emaSeq p fineA 3 ≠ emaSeq p fineB 3 := by
  omega

end Chan.Proofs.ProxyKernel
