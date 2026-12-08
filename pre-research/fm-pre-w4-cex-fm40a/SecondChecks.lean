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


def px : ℕ → ℚ := fun t => ([-2, 1, -3, 2, 2, -1] : List ℚ).getD t (-1)
def py : ℕ → ℚ := fun t => ([3, -2, 1, 0, -1, 1] : List ℚ).getD t 0
def pp : EmaParams := EmaParams.ofPeriod 2 .firstValue
def mp : MacdParams := ⟨2, 5, 2, by decide, .priorState (-8), .atZero 13, .firstValue⟩
def zp : ZeroAxisBoundData :=
  ⟨fun k => if k = 0 then -13 else 2, 1, 9, by decide, 2, 0, by decide, by intro i hi; simp⟩
def zq : ZeroAxisBoundData :=
  ⟨fun _ => 2, 0, 9, by decide, 2, 0, by decide, by intro i hi; simp⟩
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

-- 1 ofPeriod_alpha
example : (EmaParams.ofPeriod (3 : ℕ+) EmaSeed.firstValue).alpha = 2 / (((3 : ℕ+).val : ℚ) + 1) := by decide +kernel

-- 2 one_sub_ofPeriod_alpha
example : 1 - (EmaParams.ofPeriod (3 : ℕ+) EmaSeed.firstValue).alpha = emaDecay (3 : ℕ+) := by decide +kernel

-- 3 ema_residual_succ
example : pp.alpha * (px ((2 : ℕ) + 1) - emaSeq pp px ((2 : ℕ) + 1)) =
      (1 - pp.alpha) * (emaSeq pp px ((2 : ℕ) + 1) - emaSeq pp px (2 : ℕ)) := by decide +kernel

-- 4 ema_residual_succ_period
example : px ((2 : ℕ) + 1) - emaSeq (EmaParams.ofPeriod (3 : ℕ+) EmaSeed.firstValue) px ((2 : ℕ) + 1) =
      lag (3 : ℕ+) * (emaSeq (EmaParams.ofPeriod (3 : ℕ+) EmaSeed.firstValue) px ((2 : ℕ) + 1) -
        emaSeq (EmaParams.ofPeriod (3 : ℕ+) EmaSeed.firstValue) px (2 : ℕ)) := by decide +kernel

-- 5 ema_residual_zero_firstValue
example : px 0 - emaSeq pp px 0 = 0 := by decide +kernel

-- 6 ema_residual_zero_priorState
example : (EmaParams.ofPeriod 3 (.priorState 7)).alpha * (px 0 - emaSeq (EmaParams.ofPeriod 3 (.priorState 7)) px 0) = (1 - (EmaParams.ofPeriod 3 (.priorState 7)).alpha) * (emaSeq (EmaParams.ofPeriod 3 (.priorState 7)) px 0 - (7 : ℚ)) := by decide +kernel

-- 7 emaSeq_kernel
example : emaSeq pp px (2 : ℕ) = (1 - pp.alpha) ^ (2 : ℕ) * pp.init (px 0) +
      pp.alpha * ∑ i ∈ Finset.range (2 : ℕ), (1 - pp.alpha) ^ i * px ((2 : ℕ) - i) := by decide +kernel

-- 8 emaSeq_mem_band
example : (-4 : ℚ) ≤ emaSeq pp px (2 : ℕ) ∧ emaSeq pp px (2 : ℕ) ≤ (4 : ℚ) := by decide +kernel

-- 9 emaSeq_const
example : emaSeq pp (fun _ => (2 : ℚ)) (2 : ℕ) = (2 : ℚ) := by decide +kernel

-- 10 emaSeq_add_const
example : emaSeq pp (fun k => px k + (2 : ℚ)) (2 : ℕ) = emaSeq pp px (2 : ℕ) + (2 : ℚ) := by decide +kernel

-- 11 emaSeq_mul_const
example : emaSeq pp (fun k => (2 : ℚ) * px k) (2 : ℕ) = (2 : ℚ) * emaSeq pp px (2 : ℕ) := by decide +kernel

-- 12 emaSeq_linear_firstValue
example : pp.alpha * emaSeq pp (fun k : ℕ => (1 : ℚ) + (2 : ℚ) * (k : ℚ)) (2 : ℕ) =
      pp.alpha * ((1 : ℚ) + (2 : ℚ) * ((2 : ℕ) : ℚ)) - (2 : ℚ) * (1 - pp.alpha) * (1 - (1 - pp.alpha) ^ (2 : ℕ)) := by decide +kernel

-- 13 emaSeq_linear_steady
example : (EmaParams.ofPeriod 3 (.priorState (-3))).alpha * emaSeq (EmaParams.ofPeriod 3 (.priorState (-3))) (fun k : ℕ => (1 : ℚ) + (2 : ℚ) * (k : ℚ)) (2 : ℕ) =
      (EmaParams.ofPeriod 3 (.priorState (-3))).alpha * ((1 : ℚ) + (2 : ℚ) * ((2 : ℕ) : ℚ)) - (2 : ℚ) * (1 - (EmaParams.ofPeriod 3 (.priorState (-3))).alpha) := by decide +kernel

-- 14 posSum_nonneg
example : 0 ≤ posSum px (0 : ℕ) (4 : ℕ) := by decide +kernel

-- 15 negSum_nonneg
example : 0 ≤ negSum px (0 : ℕ) (4 : ℕ) := by decide +kernel

-- 16 posSum_sub_negSum
example : posSum px (0 : ℕ) (4 : ℕ) - negSum px (0 : ℕ) (4 : ℕ) = signedSum px (0 : ℕ) (4 : ℕ) := by decide +kernel

-- 17 posSum_add_negSum
example : posSum px (0 : ℕ) (4 : ℕ) + negSum px (0 : ℕ) (4 : ℕ) = absSum px (0 : ℕ) (4 : ℕ) := by decide +kernel

-- 18 signedSum_append
example : signedSum px (0 : ℕ) (2 : ℕ) + signedSum px ((2 : ℕ) + 1) (4 : ℕ) = signedSum px (0 : ℕ) (4 : ℕ) := by decide +kernel

-- 19 posVar_nonneg
example : 0 ≤ posVar px (0 : ℕ) (4 : ℕ) := by decide +kernel

-- 20 negVar_nonneg
example : 0 ≤ negVar px (0 : ℕ) (4 : ℕ) := by decide +kernel

-- 21 posVar_append
example : posVar px (0 : ℕ) (2 : ℕ) + posVar px (2 : ℕ) (4 : ℕ) = posVar px (0 : ℕ) (4 : ℕ) := by decide +kernel

-- 22 posVar_sub_negVar
example : posVar px (0 : ℕ) (4 : ℕ) - negVar px (0 : ℕ) (4 : ℕ) = endpointDiff px (0 : ℕ) (4 : ℕ) := by decide +kernel

-- 23 abs_endpointDiff_le_totalVar
example : |endpointDiff px (0 : ℕ) (4 : ℕ)| ≤ totalVar px (0 : ℕ) (4 : ℕ) := by decide +kernel

-- 24 endpointDiff_le_posVar
example : endpointDiff px (0 : ℕ) (4 : ℕ) ≤ posVar px (0 : ℕ) (4 : ℕ) := by decide +kernel

-- 25 posVar_eq_endpointDiff_of_monotone
example : posVar (fun k : ℕ => (k : ℚ)^2) (0 : ℕ) (4 : ℕ) = endpointDiff (fun k : ℕ => (k : ℚ)^2) (0 : ℕ) (4 : ℕ) ∧ negVar (fun k : ℕ => (k : ℚ)^2) (0 : ℕ) (4 : ℕ) = 0 := by decide +kernel

-- 26 posVar_eq_posSum_diff
example : posVar px (0 : ℕ) (4 : ℕ) = posSum (fun t => px t - px (t - 1)) ((0 : ℕ) + 1) (4 : ℕ) := by decide +kernel

-- 27 negVar_eq_negSum_diff
example : negVar px (0 : ℕ) (4 : ℕ) = negSum (fun t => px t - px (t - 1)) ((0 : ℕ) + 1) (4 : ℕ) := by decide +kernel

-- 28 totalVar_eq_absSum_diff
example : totalVar px (0 : ℕ) (4 : ℕ) = absSum (fun t => px t - px (t - 1)) ((0 : ℕ) + 1) (4 : ℕ) := by decide +kernel

-- 29 endpointDiff_eq_signedSum_diff
example : endpointDiff px (0 : ℕ) (4 : ℕ) = signedSum (fun t => px t - px (t - 1)) ((0 : ℕ) + 1) (4 : ℕ) := by decide +kernel

-- 30 macdSeq_dif
example : (macdSeq mp px (2 : ℕ)).dif =
      emaSeq (EmaParams.ofPeriod mp.fast mp.fastSeed) px (2 : ℕ) -
        emaSeq (EmaParams.ofPeriod mp.slow mp.slowSeed) px (2 : ℕ) := by decide +kernel

-- 31 macdSeq_dea
example : (macdSeq mp px (2 : ℕ)).dea =
      emaSeq (EmaParams.ofPeriod mp.signal mp.sigSeed) (fun k => (macdSeq mp px k).dif) (2 : ℕ) := by decide +kernel

-- 32 macdSeq_hist
example : (macdSeq mp px (2 : ℕ)).hist = 2 * ((macdSeq mp px (2 : ℕ)).dif - (macdSeq mp px (2 : ℕ)).dea) := by decide +kernel

-- 33 macdSeq_dif_succ
example : (macdSeq mp px ((2 : ℕ) + 1)).dif =
      lag mp.slow * (emaSeq (EmaParams.ofPeriod mp.slow mp.slowSeed) px ((2 : ℕ) + 1) -
          emaSeq (EmaParams.ofPeriod mp.slow mp.slowSeed) px (2 : ℕ)) -
        lag mp.fast * (emaSeq (EmaParams.ofPeriod mp.fast mp.fastSeed) px ((2 : ℕ) + 1) -
          emaSeq (EmaParams.ofPeriod mp.fast mp.fastSeed) px (2 : ℕ)) := by decide +kernel

-- 34 macdSeq_hist_succ
example : (macdSeq mp px ((2 : ℕ) + 1)).hist =
      ((mp.signal.val : ℚ) - 1) * ((macdSeq mp px ((2 : ℕ) + 1)).dea - (macdSeq mp px (2 : ℕ)).dea) := by decide +kernel

-- 35 macdSeq_hist_zero_firstValue
example : (macdSeq mp px 0).hist = 0 := by decide +kernel

-- 36 macdSeq_hist_pos_iff
example : 0 < (macdSeq mp px ((2 : ℕ) + 1)).hist ↔
      (macdSeq mp px (2 : ℕ)).dea < (macdSeq mp px ((2 : ℕ) + 1)).dea := by decide +kernel

-- 37 macdSeq_hist_neg_iff
example : (macdSeq mp px ((2 : ℕ) + 1)).hist < 0 ↔
      (macdSeq mp px ((2 : ℕ) + 1)).dea < (macdSeq mp px (2 : ℕ)).dea := by decide +kernel

-- 38 macdSeq_hist_eq_zero_of_signal_one
example : (macdSeq ({ mp with signal := 1 } : MacdParams) px ((2 : ℕ) + 1)).hist = 0 := by decide +kernel

-- 39 macd_posSum_eq
example : posSum (fun t => (macdSeq mp px t).hist) ((0 : ℕ) + 1) (4 : ℕ) =
      ((mp.signal.val : ℚ) - 1) * posVar (fun t => (macdSeq mp px t).dea) (0 : ℕ) (4 : ℕ) := by decide +kernel

-- 40 macd_negSum_eq
example : negSum (fun t => (macdSeq mp px t).hist) ((0 : ℕ) + 1) (4 : ℕ) =
      ((mp.signal.val : ℚ) - 1) * negVar (fun t => (macdSeq mp px t).dea) (0 : ℕ) (4 : ℕ) := by decide +kernel

-- 41 macd_absSum_eq
example : absSum (fun t => (macdSeq mp px t).hist) ((0 : ℕ) + 1) (4 : ℕ) =
      ((mp.signal.val : ℚ) - 1) * totalVar (fun t => (macdSeq mp px t).dea) (0 : ℕ) (4 : ℕ) := by decide +kernel

-- 42 macd_signedSum_eq
example : signedSum (fun t => (macdSeq mp px t).hist) ((0 : ℕ) + 1) (4 : ℕ) =
      ((mp.signal.val : ℚ) - 1) * endpointDiff (fun t => (macdSeq mp px t).dea) (0 : ℕ) (4 : ℕ) := by decide +kernel

-- 43 macd_dif_linear_steady
example : (macdSeq ⟨(1 : ℕ+), (3 : ℕ+), (3 : ℕ+), (by decide), .priorState (-(2 : ℚ) - (2 : ℚ) * lag (1 : ℕ+)),
        .priorState (-(2 : ℚ) - (2 : ℚ) * lag (3 : ℕ+)), (EmaSeed.atZero 7)⟩ (fun k : ℕ => (2 : ℚ) * (k : ℚ)) (2 : ℕ)).dif =
      (2 : ℚ) * (lag (3 : ℕ+) - lag (1 : ℕ+)) := by decide +kernel

-- 44 macd_hist_quadratic_steady
example : let st : ℕ+ → ℚ := fun N => (2 : ℚ) + 2 * (2 : ℚ) * lag N + (2 : ℚ) * lag N * (1 + 2 * lag N)
    let g : ℚ := 2 * (2 : ℚ) * (lag (3 : ℕ+) - lag (1 : ℕ+))
    (macdSeq ⟨(1 : ℕ+), (3 : ℕ+), (3 : ℕ+), (by decide), .priorState (st (1 : ℕ+)), .priorState (st (3 : ℕ+)),
        .priorState (st (1 : ℕ+) - st (3 : ℕ+) - lag (3 : ℕ+) * g)⟩ (fun k : ℕ => (2 : ℚ) * (k : ℚ) ^ 2) (2 : ℕ)).hist =
      (((3 : ℕ+).val : ℚ) - 1) * (((3 : ℕ+).val : ℚ) - ((1 : ℕ+).val : ℚ)) * (2 : ℚ) := by decide +kernel

-- 45 macd_standard_gain
example : 2 * lag 9 * (lag 26 - lag 12) = 56 ∧ lag 9 * (lag 26 - lag 12) = 28 ∧
      lag 26 - lag 12 = 7 := by decide +kernel

-- 46 difKernel_nonneg_of_lt_nine
example : 0 ≤ difKernel (8 : ℕ) := by decide +kernel

-- 47 difKernel_nonpos_of_nine_le
example : difKernel (9 : ℕ) ≤ 0 := by decide +kernel

-- 48 coefA_eq_kernel_sum
example : ZeroAxisBoundData.coefA = ∑ j ∈ Finset.range 9, difKernel j := by decide +kernel

-- 49 coefA_pos
example : 0 < ZeroAxisBoundData.coefA := by decide +kernel

-- 50 delta_nonneg
example : 0 ≤ zp.delta := by decide +kernel

-- 51 seedWithinDelta_firstValue_delta
example : zp.SeedWithinDelta .firstValue zp.delta := by decide +kernel

-- 52 delta_le_of_seedWithinDelta
example : zp.delta ≤ (17 : ℚ) := by decide +kernel

-- 53 bound_mono
example : zp.bound (17 : ℚ) ≤ zp.bound (18 : ℚ) := by decide +kernel

-- 54 abs_dif_le_bound
example : |zp.dif (EmaSeed.atZero 12)| ≤ zp.bound (17 : ℚ) := by decide +kernel

-- 55 difWithinSeedBound_iff
example : zp.difWithinSeedBound (EmaSeed.atZero 12) (17 : ℚ) ↔ zp.SeedWithinDelta (EmaSeed.atZero 12) (17 : ℚ) := by decide +kernel

-- 56 difWithinBound_holds
example : zp.difWithinBound := by decide +kernel

-- 57 maSignedArea_eq_signedSum
example : maSignedArea px py (0 : ℕ) (4 : ℕ) = signedSum (fun t => px t - py t) (0 : ℕ) (4 : ℕ) := by decide +kernel

-- 58 maPosArea_sub_maNegArea
example : maPosArea px py (0 : ℕ) (4 : ℕ) - maNegArea px py (0 : ℕ) (4 : ℕ) = maSignedArea px py (0 : ℕ) (4 : ℕ) := by decide +kernel

-- 59 maAvgForce_nonneg
example : 0 ≤ maAvgForce px py (0 : ℕ) (4 : ℕ) (by decide) := by decide +kernel

-- 60 abs_maSignedAvgForce_le_maAvgForce
example : |maSignedAvgForce px py (0 : ℕ) (4 : ℕ) (by decide)| ≤ maAvgForce px py (0 : ℕ) (4 : ℕ) (by decide) := by decide +kernel

-- 61 fine_paths_agree_on_coarse_samples
example : fineA (2 * (2 : ℕ) + 1) = fineB (2 * (2 : ℕ) + 1) := by decide +kernel

-- 62 fine_ema_separates
example : emaSeq pp fineA 3 ≠ emaSeq pp fineB 3 := by decide +kernel

example : ¬ zq.SeedWithinDelta (.atZero 100) 100 := by decide +kernel
example : zq.SeedWithinDelta .firstValue 0 ∧ zq.dif .firstValue = 0 := by decide +kernel
example : zp.SeedWithinDelta (.atZero 12) 17 := by decide +kernel
example : zp.SeedWithinDelta (.priorState 12) 17 := by decide +kernel

end Chan.Proofs.ProxyKernel
