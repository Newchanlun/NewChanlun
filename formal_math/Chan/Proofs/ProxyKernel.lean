module

public import Chan.Proxy.Ema
public import Chan.Proxy.Macd
public import Chan.Proxy.MaArea
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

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

end Chan.Proofs.ProxyKernel

end

public section

namespace Chan.Proofs.ProxyKernel

open Chan.Proxy

private theorem period_add_one_ne_zero (N : ℕ+) : ((N.val : ℚ) + 1) ≠ 0 := by
  have hn : (0 : ℚ) < (N.val : ℚ) := by exact_mod_cast N.pos
  linarith

private theorem max_sub_max_neg (x : ℚ) : max x 0 - max (-x) 0 = x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring

private theorem max_add_max_neg (x : ℚ) : max x 0 + max (-x) 0 = |x| := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]
    ring
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]
    ring

private theorem mul_max_zero_of_nonneg {c x : ℚ} (hc : 0 ≤ c) :
    max (c * x) 0 = c * max x 0 := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, mul_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc hx)]
  · rw [max_eq_left hx, max_eq_left (mul_nonneg hc hx)]

/-! ## 一、指数均线：残差等于系数乘增量 -/

theorem ofPeriod_alpha (N : ℕ+) (seed : EmaSeed) :
    (EmaParams.ofPeriod N seed).alpha = 2 / ((N.val : ℚ) + 1) := by
  rfl

theorem one_sub_ofPeriod_alpha (N : ℕ+) (seed : EmaSeed) :
    1 - (EmaParams.ofPeriod N seed).alpha = emaDecay N := by
  rw [ofPeriod_alpha, emaDecay]
  have hd : ((N.val : ℚ) + 1) ≠ 0 := period_add_one_ne_zero N
  field_simp [hd]
  ring

theorem ema_residual_succ (p : EmaParams) (price : ℕ → ℚ) (t : ℕ) :
    p.alpha * (price (t + 1) - emaSeq p price (t + 1)) =
      (1 - p.alpha) * (emaSeq p price (t + 1) - emaSeq p price t) := by
  simp only [emaSeq]
  ring

theorem ema_residual_succ_period (N : ℕ+) (seed : EmaSeed) (price : ℕ → ℚ) (t : ℕ) :
    price (t + 1) - emaSeq (EmaParams.ofPeriod N seed) price (t + 1) =
      lag N * (emaSeq (EmaParams.ofPeriod N seed) price (t + 1) -
        emaSeq (EmaParams.ofPeriod N seed) price t) := by
  have h := ema_residual_succ (EmaParams.ofPeriod N seed) price t
  rw [ofPeriod_alpha] at h
  have hd : ((N.val : ℚ) + 1) ≠ 0 := period_add_one_ne_zero N
  rw [lag]
  field_simp [hd] at h ⊢
  linarith

theorem ema_residual_zero_firstValue (p : EmaParams) (price : ℕ → ℚ)
    (h : p.seed = .firstValue) : price 0 - emaSeq p price 0 = 0 := by
  simp [emaSeq, EmaParams.init, h]

theorem ema_residual_zero_priorState (p : EmaParams) (price : ℕ → ℚ) (pre : ℚ)
    (h : p.seed = .priorState pre) :
    p.alpha * (price 0 - emaSeq p price 0) = (1 - p.alpha) * (emaSeq p price 0 - pre) := by
  simp only [emaSeq, EmaParams.init, h]
  ring

theorem emaSeq_kernel (p : EmaParams) (price : ℕ → ℚ) (t : ℕ) :
    emaSeq p price t = (1 - p.alpha) ^ t * p.init (price 0) +
      p.alpha * ∑ i ∈ Finset.range t, (1 - p.alpha) ^ i * price (t - i) := by
  induction t with
  | zero => simp [emaSeq]
  | succ t ih =>
    rw [emaSeq, ih, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    have hsum : (1 - p.alpha) * (p.alpha * ∑ i ∈ Finset.range t, (1 - p.alpha) ^ i * price (t - i)) =
        p.alpha * ∑ i ∈ Finset.range t, (1 - p.alpha) ^ (i + 1) * price (t - i) := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    linarith [hsum, show (1 - p.alpha) * ((1 - p.alpha) ^ t * p.init (price 0)) =
      (1 - p.alpha) ^ (t + 1) * p.init (price 0) by ring]

theorem emaSeq_mem_band (p : EmaParams) (price : ℕ → ℚ) (t : ℕ) (lo hi : ℚ)
    (h0 : lo ≤ p.init (price 0) ∧ p.init (price 0) ≤ hi)
    (h : ∀ k, 1 ≤ k → k ≤ t → lo ≤ price k ∧ price k ≤ hi) :
    lo ≤ emaSeq p price t ∧ emaSeq p price t ≤ hi := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    have hprev := ih (fun k hk1 hkt => h k hk1 (Nat.le_succ_of_le hkt))
    have hcur := h (t + 1) (Nat.succ_le_succ (Nat.zero_le t)) le_rfl
    have hpos := p.alpha_pos
    have hle := p.alpha_le_one
    rw [emaSeq]
    constructor <;> nlinarith

theorem emaSeq_const (p : EmaParams) (c : ℚ) (t : ℕ) (h : p.seed = .firstValue) :
    emaSeq p (fun _ => c) t = c := by
  induction t with
  | zero => simp [emaSeq, EmaParams.init, h]
  | succ t ih =>
    rw [emaSeq, ih]
    ring

theorem emaSeq_add_const (p : EmaParams) (price : ℕ → ℚ) (c : ℚ) (t : ℕ)
    (h : p.seed = .firstValue) :
    emaSeq p (fun k => price k + c) t = emaSeq p price t + c := by
  induction t with
  | zero => simp [emaSeq, EmaParams.init, h]
  | succ t ih =>
    rw [emaSeq, emaSeq, ih]
    ring

theorem emaSeq_mul_const (p : EmaParams) (price : ℕ → ℚ) (c : ℚ) (t : ℕ)
    (h : p.seed = .firstValue) :
    emaSeq p (fun k => c * price k) t = c * emaSeq p price t := by
  induction t with
  | zero => simp [emaSeq, EmaParams.init, h]
  | succ t ih =>
    rw [emaSeq, emaSeq, ih]
    ring

theorem emaSeq_linear_firstValue (p : EmaParams) (a v : ℚ) (t : ℕ) (h : p.seed = .firstValue) :
    p.alpha * emaSeq p (fun k : ℕ => a + v * (k : ℚ)) t =
      p.alpha * (a + v * (t : ℚ)) - v * (1 - p.alpha) * (1 - (1 - p.alpha) ^ t) := by
  induction t with
  | zero => simp [emaSeq, EmaParams.init, h]
  | succ t ih =>
    rw [emaSeq]
    have hstep : p.alpha * ((1 - p.alpha) * emaSeq p (fun k : ℕ => a + v * (k : ℚ)) t +
        p.alpha * (a + v * ((t + 1 : ℕ) : ℚ))) =
        (1 - p.alpha) * (p.alpha * emaSeq p (fun k : ℕ => a + v * (k : ℚ)) t) +
        p.alpha * p.alpha * (a + v * ((t + 1 : ℕ) : ℚ)) := by ring
    rw [hstep, ih]
    push_cast
    ring

theorem emaSeq_linear_steady (p : EmaParams) (a v : ℚ) (t : ℕ)
    (h : p.seed = .priorState (a - v / p.alpha)) :
    p.alpha * emaSeq p (fun k : ℕ => a + v * (k : ℚ)) t =
      p.alpha * (a + v * (t : ℚ)) - v * (1 - p.alpha) := by
  induction t with
  | zero =>
    have hα : p.alpha ≠ 0 := ne_of_gt p.alpha_pos
    simp only [emaSeq, EmaParams.init, h, Nat.cast_zero, mul_zero, add_zero]
    field_simp [hα]
    ring
  | succ t ih =>
    rw [emaSeq]
    have hstep : p.alpha * ((1 - p.alpha) * emaSeq p (fun k : ℕ => a + v * (k : ℚ)) t +
        p.alpha * (a + v * ((t + 1 : ℕ) : ℚ))) =
        (1 - p.alpha) * (p.alpha * emaSeq p (fun k : ℕ => a + v * (k : ℚ)) t) +
        p.alpha * p.alpha * (a + v * ((t + 1 : ℕ) : ℚ)) := by ring
    rw [hstep, ih]
    push_cast
    ring

/-! ## 二、柱和与变差 -/

theorem posSum_nonneg (bars : ℕ → ℚ) (s e : ℕ) : 0 ≤ posSum bars s e := by
  unfold posSum signedSum
  exact Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem negSum_nonneg (bars : ℕ → ℚ) (s e : ℕ) : 0 ≤ negSum bars s e := by
  unfold negSum signedSum
  exact Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem posSum_sub_negSum (bars : ℕ → ℚ) (s e : ℕ) :
    posSum bars s e - negSum bars s e = signedSum bars s e := by
  unfold posSum negSum signedSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact max_sub_max_neg (bars (s + i))

theorem posSum_add_negSum (bars : ℕ → ℚ) (s e : ℕ) :
    posSum bars s e + negSum bars s e = absSum bars s e := by
  unfold posSum negSum absSum signedSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact max_add_max_neg (bars (s + i))

theorem signedSum_append (bars : ℕ → ℚ) (s m e : ℕ) (hs : s ≤ m + 1) (he : m ≤ e) :
    signedSum bars s m + signedSum bars (m + 1) e = signedSum bars s e := by
  unfold signedSum
  have hlen : e + 1 - s = (m + 1 - s) + (e + 1 - (m + 1)) := by omega
  rw [hlen, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  omega

theorem posVar_nonneg (x : ℕ → ℚ) (s e : ℕ) : 0 ≤ posVar x s e := by
  unfold posVar
  exact Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem negVar_nonneg (x : ℕ → ℚ) (s e : ℕ) : 0 ≤ negVar x s e := by
  exact posVar_nonneg (fun t => -x t) s e

theorem posVar_append (x : ℕ → ℚ) (s m e : ℕ) (hs : s ≤ m) (he : m ≤ e) :
    posVar x s m + posVar x m e = posVar x s e := by
  unfold posVar
  have hlen : e - s = (m - s) + (e - m) := by omega
  rw [hlen, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h1 : s + (m - s + i) = m + i := by omega
  rw [h1]

private theorem sum_range_diff_telescope (x : ℕ → ℚ) (s k : ℕ) :
    (∑ i ∈ Finset.range k, (x (s + i + 1) - x (s + i))) = x (s + k) - x s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h : s + (k + 1) = s + k + 1 := by omega
    rw [h]
    ring

theorem posVar_sub_negVar (x : ℕ → ℚ) (s e : ℕ) :
    posVar x s e - negVar x s e = endpointDiff x s e := by
  unfold negVar posVar endpointDiff
  dsimp only
  rw [← Finset.sum_sub_distrib]
  have hrew : (∑ i ∈ Finset.range (e - s),
      (max (x (s + i + 1) - x (s + i)) 0 - max (-x (s + i + 1) - -x (s + i)) 0)) =
      ∑ i ∈ Finset.range (e - s), (x (s + i + 1) - x (s + i)) := by
    apply Finset.sum_congr rfl
    intro i _
    have hneg : -x (s + i + 1) - -x (s + i) = -(x (s + i + 1) - x (s + i)) := by ring
    rw [hneg, max_sub_max_neg]
  rw [hrew, sum_range_diff_telescope]
  split_ifs with h
  · have hse : s + (e - s) = e := by omega
    rw [hse]
  · have hzero : e - s = 0 := by omega
    rw [hzero, Nat.add_zero, sub_self]

theorem abs_endpointDiff_le_totalVar (x : ℕ → ℚ) (s e : ℕ) :
    |endpointDiff x s e| ≤ totalVar x s e := by
  have hsub := posVar_sub_negVar x s e
  have hp := posVar_nonneg x s e
  have hn := negVar_nonneg x s e
  rw [totalVar, abs_le]
  constructor <;> linarith

theorem endpointDiff_le_posVar (x : ℕ → ℚ) (s e : ℕ) : endpointDiff x s e ≤ posVar x s e := by
  have hsub := posVar_sub_negVar x s e
  have hn := negVar_nonneg x s e
  linarith

theorem posVar_eq_endpointDiff_of_monotone (x : ℕ → ℚ) (s e : ℕ)
    (h : ∀ t, s ≤ t → t < e → x t ≤ x (t + 1)) :
    posVar x s e = endpointDiff x s e ∧ negVar x s e = 0 := by
  have hneg : negVar x s e = 0 := by
    unfold negVar posVar
    apply Finset.sum_eq_zero
    intro i hi
    have hi' : i < e - s := Finset.mem_range.mp hi
    have hle := h (s + i) (Nat.le_add_right s i) (by omega)
    exact max_eq_right (by linarith)
  refine ⟨?_, hneg⟩
  have hsub := posVar_sub_negVar x s e
  linarith

theorem posVar_eq_posSum_diff (x : ℕ → ℚ) (s e : ℕ) :
    posVar x s e = posSum (fun t => x t - x (t - 1)) (s + 1) e := by
  unfold posVar posSum signedSum
  have hlen : e - s = e + 1 - (s + 1) := by omega
  rw [hlen]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  have h1 : s + i + 1 = s + 1 + i := by omega
  have h2 : s + 1 + i - 1 = s + i := by omega
  rw [h1, h2]

theorem negVar_eq_negSum_diff (x : ℕ → ℚ) (s e : ℕ) :
    negVar x s e = negSum (fun t => x t - x (t - 1)) (s + 1) e := by
  unfold negVar posVar negSum signedSum
  have hlen : e - s = e + 1 - (s + 1) := by omega
  rw [hlen]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  have h1 : s + i + 1 = s + 1 + i := by omega
  have h2 : s + 1 + i - 1 = s + i := by omega
  rw [h1, h2]
  congr 1
  ring

theorem totalVar_eq_absSum_diff (x : ℕ → ℚ) (s e : ℕ) :
    totalVar x s e = absSum (fun t => x t - x (t - 1)) (s + 1) e := by
  rw [totalVar, posVar_eq_posSum_diff, negVar_eq_negSum_diff, posSum_add_negSum]

theorem endpointDiff_eq_signedSum_diff (x : ℕ → ℚ) (s e : ℕ) :
    endpointDiff x s e = signedSum (fun t => x t - x (t - 1)) (s + 1) e := by
  rw [← posVar_sub_negVar, posVar_eq_posSum_diff, negVar_eq_negSum_diff, posSum_sub_negSum]

/-! ## 三、MACD：柱高等于系数乘 DEA 的增量 -/

private theorem macdSeq_rec_eq (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) :
    let pf := EmaParams.ofPeriod p.fast p.fastSeed
    let ps := EmaParams.ofPeriod p.slow p.slowSeed
    let pd := EmaParams.ofPeriod p.signal p.sigSeed
    let update (params : EmaParams) (old new : ℚ) :=
      (1 - params.alpha) * old + params.alpha * new
    let f0 := pf.init (price 0)
    let s0 := ps.init (price 0)
    let step (k : ℕ) (state : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
      let fast := update pf state.1 (price (k + 1))
      let slow := update ps state.2.1 (price (k + 1))
      (fast, slow, update pd state.2.2 (fast - slow))
    Nat.rec (f0, s0, pd.init (f0 - s0)) step t =
      (emaSeq pf price t, emaSeq ps price t,
        emaSeq pd (fun k => emaSeq pf price k - emaSeq ps price k) t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (let pf := EmaParams.ofPeriod p.fast p.fastSeed
      let ps := EmaParams.ofPeriod p.slow p.slowSeed
      let pd := EmaParams.ofPeriod p.signal p.sigSeed
      let update (params : EmaParams) (old new : ℚ) :=
        (1 - params.alpha) * old + params.alpha * new
      let f0 := pf.init (price 0)
      let s0 := ps.init (price 0)
      let step (k : ℕ) (state : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
        let fast := update pf state.1 (price (k + 1))
        let slow := update ps state.2.1 (price (k + 1))
        (fast, slow, update pd state.2.2 (fast - slow))
      step t (Nat.rec (f0, s0, pd.init (f0 - s0)) step t)) = _
    dsimp only
    rw [ih]
    rfl

theorem macdSeq_dif (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) :
    (macdSeq p price t).dif =
      emaSeq (EmaParams.ofPeriod p.fast p.fastSeed) price t -
        emaSeq (EmaParams.ofPeriod p.slow p.slowSeed) price t := by
  unfold macdSeq
  dsimp only
  rw [macdSeq_rec_eq]

theorem macdSeq_dea (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) :
    (macdSeq p price t).dea =
      emaSeq (EmaParams.ofPeriod p.signal p.sigSeed) (fun k => (macdSeq p price k).dif) t := by
  have hdif : (fun k => (macdSeq p price k).dif) =
      (fun k => emaSeq (EmaParams.ofPeriod p.fast p.fastSeed) price k -
        emaSeq (EmaParams.ofPeriod p.slow p.slowSeed) price k) :=
    funext (macdSeq_dif p price)
  rw [hdif]
  unfold macdSeq
  dsimp only
  rw [macdSeq_rec_eq]

theorem macdSeq_hist (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) :
    (macdSeq p price t).hist = 2 * ((macdSeq p price t).dif - (macdSeq p price t).dea) := by
  rfl

theorem macdSeq_dif_succ (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) :
    (macdSeq p price (t + 1)).dif =
      lag p.slow * (emaSeq (EmaParams.ofPeriod p.slow p.slowSeed) price (t + 1) -
          emaSeq (EmaParams.ofPeriod p.slow p.slowSeed) price t) -
        lag p.fast * (emaSeq (EmaParams.ofPeriod p.fast p.fastSeed) price (t + 1) -
          emaSeq (EmaParams.ofPeriod p.fast p.fastSeed) price t) := by
  have hf := ema_residual_succ_period p.fast p.fastSeed price t
  have hs := ema_residual_succ_period p.slow p.slowSeed price t
  rw [macdSeq_dif]
  linarith

theorem macdSeq_hist_succ (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) :
    (macdSeq p price (t + 1)).hist =
      ((p.signal.val : ℚ) - 1) * ((macdSeq p price (t + 1)).dea - (macdSeq p price t).dea) := by
  rw [macdSeq_hist, macdSeq_dea, macdSeq_dea]
  have hr := ema_residual_succ_period p.signal p.sigSeed (fun k => (macdSeq p price k).dif) t
  rw [hr, lag]
  ring

theorem macdSeq_hist_zero_firstValue (p : MacdParams) (price : ℕ → ℚ)
    (h : p.sigSeed = .firstValue) : (macdSeq p price 0).hist = 0 := by
  rw [macdSeq_hist, macdSeq_dea]
  have hz := ema_residual_zero_firstValue (EmaParams.ofPeriod p.signal p.sigSeed)
    (fun k => (macdSeq p price k).dif) h
  linarith

theorem macdSeq_hist_pos_iff (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) (h : 1 < p.signal) :
    0 < (macdSeq p price (t + 1)).hist ↔
      (macdSeq p price t).dea < (macdSeq p price (t + 1)).dea := by
  rw [macdSeq_hist_succ]
  have hs : (0 : ℚ) < (p.signal.val : ℚ) - 1 := by
    have h1 : (1 : ℚ) < (p.signal.val : ℚ) := by exact_mod_cast h
    linarith
  constructor <;> intro h' <;> nlinarith

theorem macdSeq_hist_neg_iff (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) (h : 1 < p.signal) :
    (macdSeq p price (t + 1)).hist < 0 ↔
      (macdSeq p price (t + 1)).dea < (macdSeq p price t).dea := by
  rw [macdSeq_hist_succ]
  have hs : (0 : ℚ) < (p.signal.val : ℚ) - 1 := by
    have h1 : (1 : ℚ) < (p.signal.val : ℚ) := by exact_mod_cast h
    linarith
  constructor <;> intro h' <;> nlinarith

theorem macdSeq_hist_eq_zero_of_signal_one (p : MacdParams) (price : ℕ → ℚ) (t : ℕ)
    (h : p.signal = 1) : (macdSeq p price (t + 1)).hist = 0 := by
  rw [macdSeq_hist_succ, h]
  norm_num

theorem macd_posSum_eq (p : MacdParams) (price : ℕ → ℚ) (s e : ℕ) :
    posSum (fun t => (macdSeq p price t).hist) (s + 1) e =
      ((p.signal.val : ℚ) - 1) * posVar (fun t => (macdSeq p price t).dea) s e := by
  have hs : (0 : ℚ) ≤ (p.signal.val : ℚ) - 1 := by
    have h1 : (1 : ℚ) ≤ (p.signal.val : ℚ) := by exact_mod_cast p.signal.pos
    linarith
  unfold posSum signedSum posVar
  rw [Finset.mul_sum]
  have hlen : e + 1 - (s + 1) = e - s := by omega
  rw [hlen]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  have hidx : s + 1 + i = (s + i) + 1 := by omega
  rw [hidx, macdSeq_hist_succ, mul_max_zero_of_nonneg hs]

theorem macd_negSum_eq (p : MacdParams) (price : ℕ → ℚ) (s e : ℕ) :
    negSum (fun t => (macdSeq p price t).hist) (s + 1) e =
      ((p.signal.val : ℚ) - 1) * negVar (fun t => (macdSeq p price t).dea) s e := by
  have hs : (0 : ℚ) ≤ (p.signal.val : ℚ) - 1 := by
    have h1 : (1 : ℚ) ≤ (p.signal.val : ℚ) := by exact_mod_cast p.signal.pos
    linarith
  unfold negSum signedSum negVar posVar
  rw [Finset.mul_sum]
  have hlen : e + 1 - (s + 1) = e - s := by omega
  rw [hlen]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  have hidx : s + 1 + i = (s + i) + 1 := by omega
  rw [hidx, macdSeq_hist_succ]
  have hneg : -(((p.signal.val : ℚ) - 1) *
      ((macdSeq p price (s + i + 1)).dea - (macdSeq p price (s + i)).dea)) =
      ((p.signal.val : ℚ) - 1) *
        (-(macdSeq p price (s + i + 1)).dea - -(macdSeq p price (s + i)).dea) := by ring
  rw [hneg, mul_max_zero_of_nonneg hs]

theorem macd_absSum_eq (p : MacdParams) (price : ℕ → ℚ) (s e : ℕ) :
    absSum (fun t => (macdSeq p price t).hist) (s + 1) e =
      ((p.signal.val : ℚ) - 1) * totalVar (fun t => (macdSeq p price t).dea) s e := by
  rw [← posSum_add_negSum, macd_posSum_eq, macd_negSum_eq, totalVar]
  ring

theorem macd_signedSum_eq (p : MacdParams) (price : ℕ → ℚ) (s e : ℕ) :
    signedSum (fun t => (macdSeq p price t).hist) (s + 1) e =
      ((p.signal.val : ℚ) - 1) * endpointDiff (fun t => (macdSeq p price t).dea) s e := by
  rw [← posSum_sub_negSum, macd_posSum_eq, macd_negSum_eq, ← mul_sub, posVar_sub_negVar]

/-! ## 四、匀速与匀加速路径上的定态读数 -/

private theorem ofPeriod_seed (N : ℕ+) (seed : EmaSeed) :
    (EmaParams.ofPeriod N seed).seed = seed :=
  rfl

private theorem emaSeq_ofPeriod_linear_steady (N : ℕ+) (v : ℚ) (t : ℕ) :
    emaSeq (EmaParams.ofPeriod N (.priorState (-v - v * lag N))) (fun k : ℕ => v * (k : ℚ)) t =
      v * (t : ℚ) - v * lag N := by
  have hd : ((N.val : ℚ) + 1) ≠ 0 := period_add_one_ne_zero N
  induction t with
  | zero =>
    simp only [emaSeq, EmaParams.init, ofPeriod_seed, ofPeriod_alpha, lag, Nat.cast_zero, mul_zero,
      zero_sub]
    field_simp [hd]
    ring
  | succ t ih =>
    rw [emaSeq, ih, ofPeriod_alpha, lag]
    push_cast
    field_simp [hd]
    ring

private theorem emaSeq_ofPeriod_affine_steady (N : ℕ+) (a v : ℚ) (t : ℕ) :
    emaSeq (EmaParams.ofPeriod N (.priorState (a - v - v * lag N)))
        (fun k : ℕ => a + v * (k : ℚ)) t =
      a + v * (t : ℚ) - v * lag N := by
  have hd : ((N.val : ℚ) + 1) ≠ 0 := period_add_one_ne_zero N
  induction t with
  | zero =>
    simp only [emaSeq, EmaParams.init, ofPeriod_seed, ofPeriod_alpha, lag, Nat.cast_zero, mul_zero,
      add_zero]
    field_simp [hd]
    ring
  | succ t ih =>
    rw [emaSeq, ih, ofPeriod_alpha, lag]
    push_cast
    field_simp [hd]
    ring

private theorem emaSeq_ofPeriod_quadratic_steady (N : ℕ+) (c : ℚ) (t : ℕ) :
    emaSeq (EmaParams.ofPeriod N (.priorState (c + 2 * c * lag N + c * lag N * (1 + 2 * lag N))))
        (fun k : ℕ => c * (k : ℚ) ^ 2) t =
      c * ((t : ℚ) ^ 2 - 2 * lag N * (t : ℚ) + lag N * (1 + 2 * lag N)) := by
  have hd : ((N.val : ℚ) + 1) ≠ 0 := period_add_one_ne_zero N
  induction t with
  | zero =>
    simp only [emaSeq, EmaParams.init, ofPeriod_seed, ofPeriod_alpha, lag, Nat.cast_zero]
    field_simp [hd]
    ring
  | succ t ih =>
    rw [emaSeq, ih, ofPeriod_alpha, lag]
    push_cast
    field_simp [hd]
    ring

theorem macd_dif_linear_steady (fast slow signal : ℕ+) (h : fast < slow) (sig : EmaSeed)
    (v : ℚ) (t : ℕ) :
    (macdSeq ⟨fast, slow, signal, h, .priorState (-v - v * lag fast),
        .priorState (-v - v * lag slow), sig⟩ (fun k : ℕ => v * (k : ℚ)) t).dif =
      v * (lag slow - lag fast) := by
  rw [macdSeq_dif, emaSeq_ofPeriod_linear_steady, emaSeq_ofPeriod_linear_steady]
  ring

theorem macd_hist_quadratic_steady (fast slow signal : ℕ+) (h : fast < slow) (c : ℚ) (t : ℕ) :
    let st : ℕ+ → ℚ := fun N => c + 2 * c * lag N + c * lag N * (1 + 2 * lag N)
    let g : ℚ := 2 * c * (lag slow - lag fast)
    (macdSeq ⟨fast, slow, signal, h, .priorState (st fast), .priorState (st slow),
        .priorState (st fast - st slow - lag signal * g)⟩ (fun k : ℕ => c * (k : ℚ) ^ 2) t).hist =
      ((signal.val : ℚ) - 1) * ((slow.val : ℚ) - (fast.val : ℚ)) * c := by
  dsimp only
  set st : ℕ+ → ℚ := fun N => c + 2 * c * lag N + c * lag N * (1 + 2 * lag N)
  set g : ℚ := 2 * c * (lag slow - lag fast)
  set a : ℚ := c * (lag fast * (1 + 2 * lag fast) - lag slow * (1 + 2 * lag slow))
  set p : MacdParams := ⟨fast, slow, signal, h, .priorState (st fast), .priorState (st slow),
    .priorState (st fast - st slow - lag signal * g)⟩
  have hdif : ∀ k, (macdSeq p (fun m : ℕ => c * (m : ℚ) ^ 2) k).dif = a + g * (k : ℚ) := by
    intro k
    rw [macdSeq_dif]
    dsimp only [p, st]
    rw [emaSeq_ofPeriod_quadratic_steady, emaSeq_ofPeriod_quadratic_steady]
    dsimp only [a, g]
    ring
  have hseed : st fast - st slow - lag signal * g = a - g - g * lag signal := by
    dsimp only [st, a, g]
    ring
  have hdea : (macdSeq p (fun m : ℕ => c * (m : ℚ) ^ 2) t).dea =
      a + g * (t : ℚ) - g * lag signal := by
    rw [macdSeq_dea]
    have hfun : (fun k => (macdSeq p (fun m : ℕ => c * (m : ℚ) ^ 2) k).dif) =
        (fun k : ℕ => a + g * (k : ℚ)) := funext hdif
    rw [hfun]
    dsimp only [p]
    rw [hseed]
    exact emaSeq_ofPeriod_affine_steady signal a g t
  rw [macdSeq_hist, hdif t, hdea]
  dsimp only [g, lag]
  ring

theorem macd_standard_gain :
    2 * lag 9 * (lag 26 - lag 12) = 56 ∧ lag 9 * (lag 26 - lag 12) = 28 ∧
      lag 26 - lag 12 = 7 := by
  norm_num [lag]

/-! ## 五、零轴回拉界 -/

private theorem q12_pow_le_q26_pow (n : ℕ) :
    ZeroAxisBoundData.q12 ^ n ≤ ZeroAxisBoundData.q26 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hq12_nonneg : (0 : ℚ) ≤ ZeroAxisBoundData.q12 := by norm_num [ZeroAxisBoundData.q12]
    have hq_le : ZeroAxisBoundData.q12 ≤ ZeroAxisBoundData.q26 := by
      norm_num [ZeroAxisBoundData.q12, ZeroAxisBoundData.q26]
    have hpow_nonneg : (0 : ℚ) ≤ ZeroAxisBoundData.q12 ^ n := pow_nonneg hq12_nonneg n
    rw [pow_succ, pow_succ]
    nlinarith

private theorem sum_geom_step (q : ℚ) (m : ℕ) :
    (1 - q) * ∑ j ∈ Finset.range m, q ^ j = 1 - q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private theorem sum_difKernel (m : ℕ) :
    ∑ j ∈ Finset.range m, difKernel j =
      ZeroAxisBoundData.q26 ^ m - ZeroAxisBoundData.q12 ^ m := by
  unfold difKernel
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_geom_step, sum_geom_step]
  ring

private theorem foldl_max_ge_init {α : Type*} (f : α → ℚ) (l : List α) (init : ℚ) :
    init ≤ l.foldl (fun acc a => max acc (f a)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left _ _) (ih _)

private theorem foldl_max_ge_mem {α : Type*} (f : α → ℚ) (l : List α) (init : ℚ)
    {a : α} (ha : a ∈ l) :
    f a ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact le_trans (le_max_right _ _) (foldl_max_ge_init f xs _)
    · exact ih _ hmem

private theorem foldl_max_le {α : Type*} (f : α → ℚ) (l : List α) (init B : ℚ)
    (hi : init ≤ B) (hf : ∀ a ∈ l, f a ≤ B) :
    l.foldl (fun acc x => max acc (f x)) init ≤ B := by
  induction l generalizing init with
  | nil => exact hi
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact max_le hi (hf x List.mem_cons_self)
    · intro a ha
      exact hf a (List.mem_cons_of_mem x ha)

theorem difKernel_nonneg_of_lt_nine (j : ℕ) (h : j < 9) : 0 ≤ difKernel j := by
  interval_cases j <;> norm_num [difKernel, ZeroAxisBoundData.q12, ZeroAxisBoundData.q26]

theorem difKernel_nonpos_of_nine_le (j : ℕ) (h : 9 ≤ j) : difKernel j ≤ 0 := by
  induction j, h using Nat.le_induction with
  | base =>
    norm_num [difKernel, ZeroAxisBoundData.q12, ZeroAxisBoundData.q26]
  | succ k hk ih =>
    unfold difKernel at ih ⊢
    have hq12_nonneg : (0 : ℚ) ≤ ZeroAxisBoundData.q12 := by norm_num [ZeroAxisBoundData.q12]
    have hq12_le_q26 : ZeroAxisBoundData.q12 ≤ ZeroAxisBoundData.q26 := by
      norm_num [ZeroAxisBoundData.q12, ZeroAxisBoundData.q26]
    have hq26_nonneg : (0 : ℚ) ≤ ZeroAxisBoundData.q26 := by norm_num [ZeroAxisBoundData.q26]
    have hterm_nonneg : (0 : ℚ) ≤ (1 - ZeroAxisBoundData.q12) * ZeroAxisBoundData.q12 ^ k := by
      have h1 : (0 : ℚ) ≤ 1 - ZeroAxisBoundData.q12 := by norm_num [ZeroAxisBoundData.q12]
      exact mul_nonneg h1 (pow_nonneg hq12_nonneg k)
    rw [pow_succ, pow_succ]
    nlinarith

theorem coefA_eq_kernel_sum :
    ZeroAxisBoundData.coefA = ∑ j ∈ Finset.range 9, difKernel j := by
  rw [sum_difKernel, ZeroAxisBoundData.coefA]

theorem coefA_pos : 0 < ZeroAxisBoundData.coefA := by
  norm_num [ZeroAxisBoundData.coefA, ZeroAxisBoundData.q12, ZeroAxisBoundData.q26]

theorem delta_nonneg (d : ZeroAxisBoundData) : 0 ≤ d.delta := by
  unfold ZeroAxisBoundData.delta
  exact foldl_max_ge_init
    (fun t => max (d.lower - d.price t) (d.price t - (d.lower + d.R)))
    (List.range d.oldCount) 0

theorem seedWithinDelta_firstValue_delta (d : ZeroAxisBoundData) :
    d.SeedWithinDelta .firstValue d.delta := by
  refine ⟨delta_nonneg d, ?_, trivial⟩
  intro i
  have hmem : i.val ∈ List.range d.oldCount := List.mem_range.mpr i.isLt
  have hle : max (d.lower - d.price i.val) (d.price i.val - (d.lower + d.R)) ≤ d.delta := by
    unfold ZeroAxisBoundData.delta
    exact foldl_max_ge_mem
      (fun t => max (d.lower - d.price t) (d.price t - (d.lower + d.R)))
      (List.range d.oldCount) 0 hmem
  have h1 : d.lower - d.price i.val ≤ d.delta := le_trans (le_max_left _ _) hle
  have h2 : d.price i.val - (d.lower + d.R) ≤ d.delta := le_trans (le_max_right _ _) hle
  constructor <;> linarith

theorem delta_le_of_seedWithinDelta (d : ZeroAxisBoundData) (δ : ℚ)
    (h : d.SeedWithinDelta .firstValue δ) : d.delta ≤ δ := by
  rcases h with ⟨hδ, hold, _⟩
  unfold ZeroAxisBoundData.delta
  apply foldl_max_le _ _ 0 δ hδ
  intro t ht
  have hlt : t < d.oldCount := List.mem_range.mp ht
  have hbounds := hold ⟨t, hlt⟩
  dsimp only at hbounds
  exact max_le (by linarith) (by linarith)

theorem bound_mono (d : ZeroAxisBoundData) (δ δ' : ℚ) (h : δ ≤ δ') : d.bound δ ≤ d.bound δ' := by
  unfold ZeroAxisBoundData.bound
  have hpow : ZeroAxisBoundData.q12 ^ d.n ≤ ZeroAxisBoundData.q26 ^ d.n := q12_pow_le_q26_pow d.n
  nlinarith

private theorem abs_kernel_combo_le_bound {n m : ℕ} (h9 : 9 ≤ n) (hnm : n ≤ m)
    {lower R δ u : ℚ} {y : ℕ → ℚ}
    (hrecent : ∀ i < n, lower ≤ y i ∧ y i ≤ lower + R)
    (hold : ∀ i, n ≤ i → i < m → lower - δ ≤ y i ∧ y i ≤ lower + R + δ)
    (hu : lower - δ ≤ u ∧ u ≤ lower + R + δ) :
    |(ZeroAxisBoundData.q12 ^ m - ZeroAxisBoundData.q26 ^ m) * u +
        ∑ i ∈ Finset.range m, difKernel i * y i| ≤
      ZeroAxisBoundData.coefA * R + (ZeroAxisBoundData.q26 ^ n - ZeroAxisBoundData.q12 ^ n) * δ := by
  set z : ℕ → ℚ := fun i => y i - lower
  set w : ℚ := u - lower
  have hshift :
      (ZeroAxisBoundData.q12 ^ m - ZeroAxisBoundData.q26 ^ m) * u +
          ∑ i ∈ Finset.range m, difKernel i * y i =
        (ZeroAxisBoundData.q12 ^ m - ZeroAxisBoundData.q26 ^ m) * w +
          ∑ i ∈ Finset.range m, difKernel i * z i := by
    have hsum_const : ∑ i ∈ Finset.range m, difKernel i * lower =
        (ZeroAxisBoundData.q26 ^ m - ZeroAxisBoundData.q12 ^ m) * lower := by
      rw [← Finset.sum_mul, sum_difKernel]
    have hsplit : ∑ i ∈ Finset.range m, difKernel i * y i =
        (∑ i ∈ Finset.range m, difKernel i * z i) + ∑ i ∈ Finset.range m, difKernel i * lower := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [z]
      ring
    rw [hsplit, hsum_const]
    dsimp only [w]
    ring
  rw [hshift]
  have hm_eq : m = n + (m - n) := by omega
  have hn_eq : n = 9 + (n - 9) := by omega
  have hsum_split :
      ∑ i ∈ Finset.range m, difKernel i * z i =
        (∑ i ∈ Finset.range 9, difKernel i * z i) +
          (∑ i ∈ Finset.range (n - 9), difKernel (9 + i) * z (9 + i)) +
          (∑ i ∈ Finset.range (m - n), difKernel (n + i) * z (n + i)) := by
    have hsplit1 : ∑ i ∈ Finset.range m, difKernel i * z i =
        (∑ i ∈ Finset.range n, difKernel i * z i) +
          ∑ i ∈ Finset.range (m - n), difKernel (n + i) * z (n + i) := by
      conv_lhs => rw [hm_eq, Finset.sum_range_add]
    have hsplit2 : ∑ i ∈ Finset.range n, difKernel i * z i =
        (∑ i ∈ Finset.range 9, difKernel i * z i) +
          ∑ i ∈ Finset.range (n - 9), difKernel (9 + i) * z (9 + i) := by
      conv_lhs => rw [hn_eq, Finset.sum_range_add]
    rw [hsplit1, hsplit2]
  have hk_mid :
      ∑ i ∈ Finset.range (n - 9), difKernel (9 + i) =
        (ZeroAxisBoundData.q26 ^ n - ZeroAxisBoundData.q12 ^ n) - ZeroAxisBoundData.coefA := by
    have htot := sum_difKernel n
    conv_lhs at htot => rw [hn_eq, Finset.sum_range_add]
    rw [← coefA_eq_kernel_sum] at htot
    linarith
  have hk_tail :
      ∑ i ∈ Finset.range (m - n), difKernel (n + i) =
        (ZeroAxisBoundData.q26 ^ m - ZeroAxisBoundData.q12 ^ m) -
          (ZeroAxisBoundData.q26 ^ n - ZeroAxisBoundData.q12 ^ n) := by
    have htot := sum_difKernel m
    conv_lhs at htot => rw [hm_eq, Finset.sum_range_add]
    rw [sum_difKernel n] at htot
    linarith
  have hS1_lo : 0 ≤ ∑ i ∈ Finset.range 9, difKernel i * z i := by
    apply Finset.sum_nonneg
    intro i hi
    have hi9 : i < 9 := Finset.mem_range.mp hi
    have hk : 0 ≤ difKernel i := difKernel_nonneg_of_lt_nine i hi9
    have hz : 0 ≤ z i := by
      have := hrecent i (by omega)
      dsimp only [z]
      linarith
    exact mul_nonneg hk hz
  have hS1_hi : ∑ i ∈ Finset.range 9, difKernel i * z i ≤ ZeroAxisBoundData.coefA * R := by
    rw [coefA_eq_kernel_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hi9 : i < 9 := Finset.mem_range.mp hi
    have hk : 0 ≤ difKernel i := difKernel_nonneg_of_lt_nine i hi9
    have hz : z i ≤ R := by
      have := hrecent i (by omega)
      dsimp only [z]
      linarith
    exact mul_le_mul_of_nonneg_left hz hk
  have hS2_hi : ∑ i ∈ Finset.range (n - 9), difKernel (9 + i) * z (9 + i) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    have hi' : i < n - 9 := Finset.mem_range.mp hi
    have hk : difKernel (9 + i) ≤ 0 := difKernel_nonpos_of_nine_le (9 + i) (by omega)
    have hz : 0 ≤ z (9 + i) := by
      have := hrecent (9 + i) (by omega)
      dsimp only [z]
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg hk hz
  have hS2_lo :
      ((ZeroAxisBoundData.q26 ^ n - ZeroAxisBoundData.q12 ^ n) - ZeroAxisBoundData.coefA) * R ≤
        ∑ i ∈ Finset.range (n - 9), difKernel (9 + i) * z (9 + i) := by
    rw [← hk_mid, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i < n - 9 := Finset.mem_range.mp hi
    have hk : difKernel (9 + i) ≤ 0 := difKernel_nonpos_of_nine_le (9 + i) (by omega)
    have hz : z (9 + i) ≤ R := by
      have := hrecent (9 + i) (by omega)
      dsimp only [z]
      linarith
    exact mul_le_mul_of_nonpos_left hz hk
  have hS3_hi :
      ∑ i ∈ Finset.range (m - n), difKernel (n + i) * z (n + i) ≤
        ((ZeroAxisBoundData.q26 ^ m - ZeroAxisBoundData.q12 ^ m) -
          (ZeroAxisBoundData.q26 ^ n - ZeroAxisBoundData.q12 ^ n)) * (-δ) := by
    rw [← hk_tail, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i < m - n := Finset.mem_range.mp hi
    have hk : difKernel (n + i) ≤ 0 := difKernel_nonpos_of_nine_le (n + i) (by omega)
    have hz : -δ ≤ z (n + i) := by
      have := hold (n + i) (by omega) (by omega)
      dsimp only [z]
      linarith
    exact mul_le_mul_of_nonpos_left hz hk
  have hS3_lo :
      ((ZeroAxisBoundData.q26 ^ m - ZeroAxisBoundData.q12 ^ m) -
          (ZeroAxisBoundData.q26 ^ n - ZeroAxisBoundData.q12 ^ n)) * (R + δ) ≤
        ∑ i ∈ Finset.range (m - n), difKernel (n + i) * z (n + i) := by
    rw [← hk_tail, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i < m - n := Finset.mem_range.mp hi
    have hk : difKernel (n + i) ≤ 0 := difKernel_nonpos_of_nine_le (n + i) (by omega)
    have hz : z (n + i) ≤ R + δ := by
      have := hold (n + i) (by omega) (by omega)
      dsimp only [z]
      linarith
    exact mul_le_mul_of_nonpos_left hz hk
  have hq_nonpos : ZeroAxisBoundData.q12 ^ m - ZeroAxisBoundData.q26 ^ m ≤ 0 := by
    have := q12_pow_le_q26_pow m
    linarith
  have hw_lo : -δ ≤ w := by
    dsimp only [w]
    linarith
  have hw_hi : w ≤ R + δ := by
    dsimp only [w]
    linarith
  have htail_hi :
      (ZeroAxisBoundData.q12 ^ m - ZeroAxisBoundData.q26 ^ m) * w ≤
        (ZeroAxisBoundData.q12 ^ m - ZeroAxisBoundData.q26 ^ m) * (-δ) :=
    mul_le_mul_of_nonpos_left hw_lo hq_nonpos
  have htail_lo :
      (ZeroAxisBoundData.q12 ^ m - ZeroAxisBoundData.q26 ^ m) * (R + δ) ≤
        (ZeroAxisBoundData.q12 ^ m - ZeroAxisBoundData.q26 ^ m) * w :=
    mul_le_mul_of_nonpos_left hw_hi hq_nonpos
  rw [hsum_split, abs_le]
  constructor <;> linarith

private theorem emaSeq_kernel_priorState (p : EmaParams) (price : ℕ → ℚ) (pre : ℚ)
    (h : p.seed = .priorState pre) (t : ℕ) :
    emaSeq p price t = (1 - p.alpha) ^ (t + 1) * pre +
      p.alpha * ∑ i ∈ Finset.range (t + 1), (1 - p.alpha) ^ i * price (t - i) := by
  rw [emaSeq_kernel, Finset.sum_range_succ, Nat.sub_self]
  simp only [EmaParams.init, h]
  ring

private theorem emaSeq_kernel_firstValue (p : EmaParams) (price : ℕ → ℚ)
    (h : p.seed = .firstValue) (t : ℕ) :
    emaSeq p price t = (1 - p.alpha) ^ (t + 1) * price 0 +
      p.alpha * ∑ i ∈ Finset.range (t + 1), (1 - p.alpha) ^ i * price (t - i) := by
  rw [emaSeq_kernel, Finset.sum_range_succ, Nat.sub_self]
  simp only [EmaParams.init, h]
  ring

theorem abs_dif_le_bound (d : ZeroAxisBoundData) (seed : EmaSeed) (δ : ℚ)
    (h : d.SeedWithinDelta seed δ) : |d.dif seed| ≤ d.bound δ := by
  rcases h with ⟨hδ, hold, hseed⟩
  unfold ZeroAxisBoundData.dif ZeroAxisBoundData.bound
  dsimp only
  set t := d.oldCount + d.n - 1
  set pf : EmaParams := ⟨1 - ZeroAxisBoundData.q12,
    by norm_num [ZeroAxisBoundData.q12], by norm_num [ZeroAxisBoundData.q12], seed⟩
  set ps : EmaParams := ⟨1 - ZeroAxisBoundData.q26,
    by norm_num [ZeroAxisBoundData.q26], by norm_num [ZeroAxisBoundData.q26], seed⟩
  have h1f : 1 - pf.alpha = ZeroAxisBoundData.q12 := by
    dsimp only [pf]
    ring
  have h1s : 1 - ps.alpha = ZeroAxisBoundData.q26 := by
    dsimp only [ps]
    ring
  have hrecent_y : ∀ i < d.n, d.lower ≤ d.price (t - i) ∧ d.price (t - i) ≤ d.lower + d.R := by
    intro i hi
    have ht_eq : t - i = d.oldCount + (d.n - 1 - i) := by
      have := d.nine_le
      omega
    rw [ht_eq]
    exact d.recent_mem (d.n - 1 - i) (by have := d.nine_le; omega)
  cases seed with
  | firstValue =>
    have hf := emaSeq_kernel_firstValue pf d.price rfl t
    have hs := emaSeq_kernel_firstValue ps d.price rfl t
    rw [h1f] at hf
    rw [h1s] at hs
    have hdif_eq : emaSeq pf d.price t - emaSeq ps d.price t =
        (ZeroAxisBoundData.q12 ^ (t + 1) - ZeroAxisBoundData.q26 ^ (t + 1)) * d.price 0 +
          ∑ i ∈ Finset.range (t + 1), difKernel i * d.price (t - i) := by
      rw [hf, hs]
      have hsub :
          pf.alpha * (∑ i ∈ Finset.range (t + 1), ZeroAxisBoundData.q12 ^ i * d.price (t - i)) -
            ps.alpha * (∑ i ∈ Finset.range (t + 1), ZeroAxisBoundData.q26 ^ i * d.price (t - i)) =
          ∑ i ∈ Finset.range (t + 1), difKernel i * d.price (t - i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [pf, ps, difKernel]
        ring
      linarith
    rw [hdif_eq]
    have hm : d.n ≤ t + 1 := by
      have := d.nine_le
      omega
    have hold_y : ∀ i, d.n ≤ i → i < t + 1 →
        d.lower - δ ≤ d.price (t - i) ∧ d.price (t - i) ≤ d.lower + d.R + δ := by
      intro i hi1 hi2
      have hlt : t - i < d.oldCount := by
        have := d.nine_le
        omega
      exact hold ⟨t - i, hlt⟩
    have hu : d.lower - δ ≤ d.price 0 ∧ d.price 0 ≤ d.lower + d.R + δ := by
      by_cases hpos : 0 < d.oldCount
      · exact hold ⟨0, hpos⟩
      · have hzero : d.oldCount = 0 := by omega
        have hrec0 := d.recent_mem 0 (by have := d.nine_le; omega)
        rw [hzero, Nat.zero_add] at hrec0
        constructor <;> linarith
    exact abs_kernel_combo_le_bound d.nine_le hm hrecent_y hold_y hu
  | atZero v =>
    rcases hseed with ⟨hpos, hv⟩
    have hf := emaSeq_kernel pf d.price t
    have hs := emaSeq_kernel ps d.price t
    rw [h1f] at hf
    rw [h1s] at hs
    have hinitf : pf.init (d.price 0) = v := rfl
    have hinits : ps.init (d.price 0) = v := rfl
    rw [hinitf] at hf
    rw [hinits] at hs
    have hdif_eq : emaSeq pf d.price t - emaSeq ps d.price t =
        (ZeroAxisBoundData.q12 ^ t - ZeroAxisBoundData.q26 ^ t) * v +
          ∑ i ∈ Finset.range t, difKernel i * d.price (t - i) := by
      rw [hf, hs]
      have hsub :
          pf.alpha * (∑ i ∈ Finset.range t, ZeroAxisBoundData.q12 ^ i * d.price (t - i)) -
            ps.alpha * (∑ i ∈ Finset.range t, ZeroAxisBoundData.q26 ^ i * d.price (t - i)) =
          ∑ i ∈ Finset.range t, difKernel i * d.price (t - i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [pf, ps, difKernel]
        ring
      linarith
    rw [hdif_eq]
    have hm : d.n ≤ t := by
      have := d.nine_le
      omega
    have hold_y : ∀ i, d.n ≤ i → i < t →
        d.lower - δ ≤ d.price (t - i) ∧ d.price (t - i) ≤ d.lower + d.R + δ := by
      intro i hi1 hi2
      have hlt : t - i < d.oldCount := by
        have := d.nine_le
        omega
      exact hold ⟨t - i, hlt⟩
    exact abs_kernel_combo_le_bound d.nine_le hm hrecent_y hold_y hv
  | priorState pre =>
    have hf := emaSeq_kernel_priorState pf d.price pre rfl t
    have hs := emaSeq_kernel_priorState ps d.price pre rfl t
    rw [h1f] at hf
    rw [h1s] at hs
    have hdif_eq : emaSeq pf d.price t - emaSeq ps d.price t =
        (ZeroAxisBoundData.q12 ^ (t + 1) - ZeroAxisBoundData.q26 ^ (t + 1)) * pre +
          ∑ i ∈ Finset.range (t + 1), difKernel i * d.price (t - i) := by
      rw [hf, hs]
      have hsub :
          pf.alpha * (∑ i ∈ Finset.range (t + 1), ZeroAxisBoundData.q12 ^ i * d.price (t - i)) -
            ps.alpha * (∑ i ∈ Finset.range (t + 1), ZeroAxisBoundData.q26 ^ i * d.price (t - i)) =
          ∑ i ∈ Finset.range (t + 1), difKernel i * d.price (t - i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [pf, ps, difKernel]
        ring
      linarith
    rw [hdif_eq]
    have hm : d.n ≤ t + 1 := by
      have := d.nine_le
      omega
    have hold_y : ∀ i, d.n ≤ i → i < t + 1 →
        d.lower - δ ≤ d.price (t - i) ∧ d.price (t - i) ≤ d.lower + d.R + δ := by
      intro i hi1 hi2
      have hlt : t - i < d.oldCount := by
        have := d.nine_le
        omega
      exact hold ⟨t - i, hlt⟩
    exact abs_kernel_combo_le_bound d.nine_le hm hrecent_y hold_y hseed

theorem difWithinSeedBound_iff (d : ZeroAxisBoundData) (seed : EmaSeed) (δ : ℚ) :
    d.difWithinSeedBound seed δ ↔ d.SeedWithinDelta seed δ :=
  ⟨fun h => h.1, fun h => ⟨h, abs_dif_le_bound d seed δ h⟩⟩

theorem difWithinBound_holds (d : ZeroAxisBoundData) : d.difWithinBound :=
  abs_dif_le_bound d .firstValue d.delta (seedWithinDelta_firstValue_delta d)

/-! ## 六、均线面积 -/

theorem maSignedArea_eq_signedSum (fast slow : ℕ → ℚ) (s e : ℕ) :
    maSignedArea fast slow s e = signedSum (fun t => fast t - slow t) s e := by
  rfl

theorem maPosArea_sub_maNegArea (fast slow : ℕ → ℚ) (s e : ℕ) :
    maPosArea fast slow s e - maNegArea fast slow s e = maSignedArea fast slow s e := by
  unfold maNegArea maPosArea maSignedArea
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hneg : slow (s + i) - fast (s + i) = -(fast (s + i) - slow (s + i)) := by ring
  rw [hneg, max_sub_max_neg]

theorem maAvgForce_nonneg (fast slow : ℕ → ℚ) (s e : ℕ) (h : s ≤ e) :
    0 ≤ maAvgForce fast slow s e h := by
  unfold maAvgForce
  apply div_nonneg
  · have hp : 0 ≤ maPosArea fast slow s e := by
      unfold maPosArea
      exact Finset.sum_nonneg fun _ _ => le_max_right _ _
    have hn : 0 ≤ maNegArea fast slow s e := by
      unfold maNegArea maPosArea
      exact Finset.sum_nonneg fun _ _ => le_max_right _ _
    linarith
  · exact Nat.cast_nonneg _

theorem abs_maSignedAvgForce_le_maAvgForce (fast slow : ℕ → ℚ) (s e : ℕ) (h : s ≤ e) :
    |maSignedAvgForce fast slow s e h| ≤ maAvgForce fast slow s e h := by
  unfold maSignedAvgForce maAvgForce
  have hden_nonneg : (0 : ℚ) ≤ ((e + 1 - s : ℕ) : ℚ) := Nat.cast_nonneg _
  have hsub := maPosArea_sub_maNegArea fast slow s e
  have hp : 0 ≤ maPosArea fast slow s e := by
    unfold maPosArea
    exact Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hn : 0 ≤ maNegArea fast slow s e := by
    unfold maNegArea maPosArea
    exact Finset.sum_nonneg fun _ _ => le_max_right _ _
  rw [abs_le]
  constructor
  · rw [← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) hden_nonneg
  · exact div_le_div_of_nonneg_right (by linarith) hden_nonneg

/-! ## 七、两条路径的粗收盘采样相同；当 α < 1 时，细周期 EMA 在时刻 3 不同 -/

theorem fine_paths_agree_on_coarse_samples : ∀ t : ℕ, fineA (2 * t + 1) = fineB (2 * t + 1) := by
  intro t
  unfold fineA fineB
  have hne : 2 * t + 1 ≠ 2 := by omega
  simp [hne]

theorem fine_ema_separates (p : EmaParams) (h : p.alpha < 1) :
    emaSeq p fineA 3 ≠ emaSeq p fineB 3 := by
  have hdiff : emaSeq p fineB 3 - emaSeq p fineA 3 = (1 - p.alpha) * p.alpha := by
    simp only [emaSeq, fineA, fineB]
    norm_num
    ring
  have hpos : 0 < (1 - p.alpha) * p.alpha := mul_pos (by linarith) p.alpha_pos
  intro heq
  linarith

end Chan.Proofs.ProxyKernel

end
