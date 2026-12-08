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

/-! ## 七、细周期上调参数读不出粗周期的图 -/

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
