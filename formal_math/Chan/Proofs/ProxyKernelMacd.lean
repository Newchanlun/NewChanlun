module

public import Chan.Proofs.ProxyKernel
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace Chan.Proofs.ProxyKernel

open Chan.Proxy

/-- 红向保持符号，绿向反转符号。 -/
def orientMacdColor (red : Bool) (x : ℚ) : ℚ :=
  if red then x else -x

/-- 输入 `x` 是按红绿方向换号后的数值。接平柱时要求 `0 ≤ x`；平柱切组时要求 `0 < x`。 -/
def macdColorStep (joinFlat : Bool) (x : ℚ) : Prop :=
  if joinFlat then 0 ≤ x else 0 < x

/-- 倍柱组取 `[s+1,e]`，要求 `s < e`。窗内各柱须通过指定的平柱规则，且至少一柱严格同色。若 `s > 0`，时刻 `s` 的柱须不通过。无论 `s` 是否为 0，时刻 `e+1` 的柱都须不通过。组首最早可在时刻 1。 -/
def IsMaximalMacdColorRun (joinFlat red : Bool) (p : MacdParams)
    (price : ℕ → ℚ) (s e : ℕ) : Prop :=
  let h := fun t => orientMacdColor red (macdSeq p price t).hist
  s < e ∧
    (∀ k, s ≤ k → k < e → macdColorStep joinFlat (h (k + 1))) ∧
    (∃ k, s ≤ k ∧ k < e ∧ 0 < h (k + 1)) ∧
    (s = 0 ∨ ¬ macdColorStep joinFlat (h s)) ∧
    ¬ macdColorStep joinFlat (h (e + 1))

/-- DEA 腿取点窗 `[s,e]`，要求 `s < e`。按方向换号后，切平时窗内严格递增，接平时窗内非递减，两者都要求末值大于首值；左端在时刻 0 或不能再向左延长，右端不能再向右延长。 -/
def IsMaximalMacdDeaLeg (joinFlat red : Bool) (p : MacdParams)
    (price : ℕ → ℚ) (s e : ℕ) : Prop :=
  let d := fun t => orientMacdColor red (macdSeq p price t).dea
  s < e ∧
    (∀ i j, s ≤ i → i < j → j ≤ e → macdColorStep joinFlat (d j - d i)) ∧
    d s < d e ∧
    (s = 0 ∨ ¬ macdColorStep joinFlat (d s - d (s - 1))) ∧
    ¬ macdColorStep joinFlat (d (e + 1) - d e)

/-- 从时刻 0 的零状态起，自时刻 1 输入 `r^t`，旧状态权重为 `q`，当前输入权重为 `1-q`。本式接受任意有理数 `q`、`r`。 -/
def macdExpResponse (q r : ℚ) (t : ℕ) : ℚ :=
  (1 - q) * (Finset.range t).sum (fun j => q ^ j * r ^ (t - j))

/-- 快、慢、信号三条几何列的卷积乘 `2*q信*(q慢-q快)`，得到倍柱的二阶差分核。 -/
def macdSecondDiffKernel (p : MacdParams) (n : ℕ) : ℚ :=
  let qf := emaDecay p.fast
  let qs := emaDecay p.slow
  let qg := emaDecay p.signal
  2 * qg * (qs - qf) * (Finset.range (n + 1)).sum (fun i =>
    (Finset.range (n + 1 - i)).sum (fun j => qf ^ i * qs ^ j * qg ^ (n - i - j)))

/-- 时刻 0 不读取后续价格：按各线的周期和播种方式求快、慢线初值，再以两者之差求信号线初值。从时刻 1 起，以首价和首步价差确定仿射基线。用初态减去各自的仿射稳态值，再按衰减和信号线响应计算边界倍柱。 -/
def macdSeedBoundary (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) : ℚ :=
  let qf := emaDecay p.fast
  let qs := emaDecay p.slow
  let qg := emaDecay p.signal
  let x0 := price 0
  let v := price (min t 1) - x0
  let f0 := (EmaParams.ofPeriod p.fast p.fastSeed).init x0
  let s0 := (EmaParams.ofPeriod p.slow p.slowSeed).init x0
  let g0 := (EmaParams.ofPeriod p.signal p.sigSeed).init (f0 - s0)
  let af := f0 - x0 + lag p.fast * v
  let aslow := s0 - x0 + lag p.slow * v
  let ag := g0 - (lag p.slow - lag p.fast) * v
  2 * (af * (qf ^ t - macdExpResponse qg qf t) -
    aslow * (qs ^ t - macdExpResponse qg qs t) - ag * qg ^ t)

end Chan.Proofs.ProxyKernel

end

public section

namespace Chan.Proofs.ProxyKernel

open Chan.Proxy

private theorem orientMacdColor_hist_succ (p : MacdParams) (price : ℕ → ℚ)
    (red : Bool) (k : ℕ) :
    orientMacdColor red (macdSeq p price (k + 1)).hist =
      ((p.signal.val : ℚ) - 1) *
        (orientMacdColor red (macdSeq p price (k + 1)).dea -
          orientMacdColor red (macdSeq p price k).dea) := by
  cases red
  · simp [orientMacdColor, macdSeq_hist_succ]
    ring
  · simp [orientMacdColor, macdSeq_hist_succ]

private theorem signal_sub_one_pos (p : MacdParams) (hSignal : 1 < p.signal) :
    (0 : ℚ) < (p.signal.val : ℚ) - 1 := by
  have h1 : (1 : ℚ) < (p.signal.val : ℚ) := by exact_mod_cast hSignal
  linarith

private theorem macdColorStep_hist_iff_dea_diff (joinFlat red : Bool) (p : MacdParams)
    (price : ℕ → ℚ) (k : ℕ) (hSignal : 1 < p.signal) :
    macdColorStep joinFlat (orientMacdColor red (macdSeq p price (k + 1)).hist) ↔
      macdColorStep joinFlat
        (orientMacdColor red (macdSeq p price (k + 1)).dea -
          orientMacdColor red (macdSeq p price k).dea) := by
  have hc := signal_sub_one_pos p hSignal
  rw [orientMacdColor_hist_succ]
  cases joinFlat <;> simp [macdColorStep] <;> constructor <;> intro h <;> nlinarith

private theorem strict_step_to_pair (d : ℕ → ℚ) {s e : ℕ}
    (hstep : ∀ k, s ≤ k → k < e → 0 < d (k + 1) - d k) :
    ∀ i j, s ≤ i → i < j → j ≤ e → 0 < d j - d i := by
  intro i j hi hij hje
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hEq : i = j
    · subst hEq
      exact hstep i hi (by omega)
    · have h1 : 0 < d j - d i := ih (by omega) (by omega)
      have h2 : 0 < d (j + 1) - d j := hstep j (by omega) (by omega)
      linarith

private theorem weak_step_to_pair (d : ℕ → ℚ) {s e : ℕ}
    (hstep : ∀ k, s ≤ k → k < e → 0 ≤ d (k + 1) - d k) :
    ∀ i j, s ≤ i → i < j → j ≤ e → 0 ≤ d j - d i := by
  intro i j hi hij hje
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hEq : i = j
    · subst hEq
      exact hstep i hi (by omega)
    · have h1 : 0 ≤ d j - d i := ih (by omega) (by omega)
      have h2 : 0 ≤ d (j + 1) - d j := hstep j (by omega) (by omega)
      linarith

private theorem exists_pos_step_iff_lt (d : ℕ → ℚ) {s e : ℕ}
    (hstep : ∀ k, s ≤ k → k < e → 0 ≤ d (k + 1) - d k) (hse : s ≤ e) :
    (∃ k, s ≤ k ∧ k < e ∧ 0 < d (k + 1) - d k) ↔ d s < d e := by
  induction e with
  | zero =>
    have hs0 : s = 0 := by omega
    subst hs0
    constructor
    · rintro ⟨k, _, hk, _⟩; omega
    · intro h; linarith
  | succ m ih =>
    by_cases hEq : s = m + 1
    · subst hEq
      constructor
      · rintro ⟨k, hk1, hk2, _⟩; omega
      · intro h; linarith
    · have hsm_le : s ≤ m := by omega
      have hstep' : ∀ k, s ≤ k → k < m → 0 ≤ d (k + 1) - d k :=
        fun k h1 h2 => hstep k h1 (by omega)
      have ihm := ih hstep' hsm_le
      have hm : 0 ≤ d (m + 1) - d m := hstep m hsm_le (by omega)
      have hsm : 0 ≤ d m - d s := by
        by_cases hEq' : s = m
        · subst hEq'; linarith
        · exact weak_step_to_pair d hstep' s m le_rfl (by omega) le_rfl
      constructor
      · rintro ⟨k, hk1, hk2, hpos⟩
        by_cases hkm : k = m
        · subst hkm; linarith
        · have hlt : d s < d m := ihm.1 ⟨k, hk1, by omega, hpos⟩
          linarith
      · intro hlt
        rcases lt_or_eq_of_le hm with hpos | heq
        · exact ⟨m, hsm_le, by omega, hpos⟩
        · have hlt' : d s < d m := by linarith
          obtain ⟨k, hk1, hk2, hpos⟩ := ihm.2 hlt'
          exact ⟨k, hk1, by omega, hpos⟩

private theorem left_boundary_iff (joinFlat red : Bool) (p : MacdParams)
    (price : ℕ → ℚ) (s : ℕ) (hSignal : 1 < p.signal) :
    (s = 0 ∨ ¬ macdColorStep joinFlat (orientMacdColor red (macdSeq p price s).hist)) ↔
      (s = 0 ∨ ¬ macdColorStep joinFlat
        (orientMacdColor red (macdSeq p price s).dea -
          orientMacdColor red (macdSeq p price (s - 1)).dea)) := by
  cases s with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, false_or, Nat.add_sub_cancel]
    exact not_congr (macdColorStep_hist_iff_dea_diff joinFlat red p price m hSignal)

/-- 当 `1 < p.signal` 时，在平柱切组口径下，极大同色倍柱组 `[s+1,e]` 当且仅当对应的 DEA 点窗 `[s,e]` 沿该颜色方向严格单调且为极大腿。 -/
theorem maximalMacdColorRun_iff_strictDeaLeg (p : MacdParams)
    (price : ℕ → ℚ) (red : Bool) (s e : ℕ) (hSignal : 1 < p.signal) :
    IsMaximalMacdColorRun false red p price s e ↔
      IsMaximalMacdDeaLeg false red p price s e := by
  unfold IsMaximalMacdColorRun IsMaximalMacdDeaLeg
  dsimp only
  let d : ℕ → ℚ := fun t => orientMacdColor red (macdSeq p price t).dea
  have hleft := left_boundary_iff false red p price s hSignal
  have hright := not_congr (macdColorStep_hist_iff_dea_diff false red p price e hSignal)
  constructor
  · rintro ⟨hse, hall, _, hl, hr⟩
    have hstep : ∀ k, s ≤ k → k < e → 0 < d (k + 1) - d k := by
      intro k hk1 hk2
      have hk := (macdColorStep_hist_iff_dea_diff false red p price k hSignal).1 (hall k hk1 hk2)
      simpa only [macdColorStep, Bool.false_eq_true, ↓reduceIte] using hk
    have hpair := strict_step_to_pair d hstep
    refine ⟨hse, ?_, ?_, hleft.1 hl, hright.1 hr⟩
    · intro i j hi hij hje
      simpa only [macdColorStep, Bool.false_eq_true, ↓reduceIte] using hpair i j hi hij hje
    · have hse' := hpair s e le_rfl hse le_rfl
      linarith
  · rintro ⟨hse, hpair, _, hl, hr⟩
    have hall : ∀ k, s ≤ k → k < e →
        macdColorStep false (orientMacdColor red (macdSeq p price (k + 1)).hist) := by
      intro k hk1 hk2
      exact (macdColorStep_hist_iff_dea_diff false red p price k hSignal).2
        (hpair k (k + 1) hk1 (by omega) (by omega))
    have hfirst : 0 < orientMacdColor red (macdSeq p price (s + 1)).hist := by
      simpa only [macdColorStep, Bool.false_eq_true, ↓reduceIte] using hall s le_rfl hse
    exact ⟨hse, hall, ⟨s, le_rfl, hse, hfirst⟩, hleft.2 hl, hright.2 hr⟩

/-- 当 `1 < p.signal` 时，在平柱不切组口径下，极大同色倍柱组 `[s+1,e]` 当且仅当对应的 DEA 点窗 `[s,e]` 沿该颜色方向单调、允许持平、末值严格前进且为极大腿。 -/
theorem maximalMacdColorRun_iff_weakDeaLeg (p : MacdParams)
    (price : ℕ → ℚ) (red : Bool) (s e : ℕ) (hSignal : 1 < p.signal) :
    IsMaximalMacdColorRun true red p price s e ↔
      IsMaximalMacdDeaLeg true red p price s e := by
  unfold IsMaximalMacdColorRun IsMaximalMacdDeaLeg
  dsimp only
  let d : ℕ → ℚ := fun t => orientMacdColor red (macdSeq p price t).dea
  have hleft := left_boundary_iff true red p price s hSignal
  have hright := not_congr (macdColorStep_hist_iff_dea_diff true red p price e hSignal)
  constructor
  · rintro ⟨hse, hall, hex, hl, hr⟩
    have hstep : ∀ k, s ≤ k → k < e → 0 ≤ d (k + 1) - d k := by
      intro k hk1 hk2
      have hk := (macdColorStep_hist_iff_dea_diff true red p price k hSignal).1 (hall k hk1 hk2)
      simpa only [macdColorStep, ↓reduceIte] using hk
    have hpair := weak_step_to_pair d hstep
    have hlt : d s < d e := by
      apply (exists_pos_step_iff_lt d hstep (le_of_lt hse)).1
      obtain ⟨k, hk1, hk2, hpos⟩ := hex
      have hpos' : macdColorStep false (orientMacdColor red (macdSeq p price (k + 1)).hist) := by
        simpa only [macdColorStep, Bool.false_eq_true, ↓reduceIte] using hpos
      have hdea := (macdColorStep_hist_iff_dea_diff false red p price k hSignal).1 hpos'
      exact ⟨k, hk1, hk2, by simpa only [macdColorStep, Bool.false_eq_true, ↓reduceIte] using hdea⟩
    refine ⟨hse, ?_, hlt, hleft.1 hl, hright.1 hr⟩
    intro i j hi hij hje
    simpa only [macdColorStep, ↓reduceIte] using hpair i j hi hij hje
  · rintro ⟨hse, hpair, hlt, hl, hr⟩
    have hstep : ∀ k, s ≤ k → k < e → 0 ≤ d (k + 1) - d k := by
      intro k hk1 hk2
      have hk := hpair k (k + 1) hk1 (by omega) (by omega)
      simpa only [macdColorStep, ↓reduceIte] using hk
    have hall : ∀ k, s ≤ k → k < e →
        macdColorStep true (orientMacdColor red (macdSeq p price (k + 1)).hist) := by
      intro k hk1 hk2
      apply (macdColorStep_hist_iff_dea_diff true red p price k hSignal).2
      simpa only [macdColorStep, ↓reduceIte] using hstep k hk1 hk2
    have hex : ∃ k, s ≤ k ∧ k < e ∧
        0 < orientMacdColor red (macdSeq p price (k + 1)).hist := by
      obtain ⟨k, hk1, hk2, hpos⟩ := (exists_pos_step_iff_lt d hstep (le_of_lt hse)).2 hlt
      have hpos' : macdColorStep false (d (k + 1) - d k) := by
        simpa only [macdColorStep, Bool.false_eq_true, ↓reduceIte] using hpos
      have hhist := (macdColorStep_hist_iff_dea_diff false red p price k hSignal).2 hpos'
      exact ⟨k, hk1, hk2, by simpa only [macdColorStep, Bool.false_eq_true, ↓reduceIte] using hhist⟩
    exact ⟨hse, hall, hex, hleft.2 hl, hright.2 hr⟩

private theorem one_sub_emaDecay_mul_lag (N : ℕ+) :
    (1 - emaDecay N) * lag N = emaDecay N := by
  have hn : (0 : ℚ) < (N.val : ℚ) := by exact_mod_cast N.pos
  have hd : ((N.val : ℚ) + 1) ≠ 0 := by linarith
  unfold emaDecay lag
  field_simp [hd]
  ring

private def emaRec (q y0 : ℚ) (u : ℕ → ℚ) : ℕ → ℚ
  | 0 => y0
  | t + 1 => q * emaRec q y0 u t + (1 - q) * u (t + 1)

private theorem emaSeq_ofPeriod_eq_emaRec (N : ℕ+) (seed : EmaSeed) (u : ℕ → ℚ) (t : ℕ) :
    emaSeq (EmaParams.ofPeriod N seed) u t =
      emaRec (emaDecay N) ((EmaParams.ofPeriod N seed).init (u 0)) u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [emaSeq, emaRec, ih]
    have hq := one_sub_ofPeriod_alpha N seed
    have ha : (EmaParams.ofPeriod N seed).alpha = 1 - emaDecay N := by linarith
    rw [hq, ha]

private theorem emaRec_add (q y1 y2 : ℚ) (u1 u2 : ℕ → ℚ) (t : ℕ) :
    emaRec q (y1 + y2) (fun k => u1 k + u2 k) t = emaRec q y1 u1 t + emaRec q y2 u2 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [emaRec, emaRec, emaRec, ih]
    ring

private theorem emaRec_smul (q c y0 : ℚ) (u : ℕ → ℚ) (t : ℕ) :
    emaRec q (c * y0) (fun k => c * u k) t = c * emaRec q y0 u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [emaRec, emaRec, ih]
    ring

private theorem emaRec_const (q y0 c : ℚ) (t : ℕ) :
    emaRec q y0 (fun _ => c) t = c + (y0 - c) * q ^ t := by
  induction t with
  | zero => simp [emaRec]
  | succ t ih =>
    rw [emaRec, ih]
    ring

private theorem emaRec_pow (q r : ℚ) (t : ℕ) :
    emaRec q 0 (fun k => r ^ k) t = macdExpResponse q r t := by
  induction t with
  | zero => simp [emaRec, macdExpResponse]
  | succ t ih =>
    rw [emaRec, ih, macdExpResponse, macdExpResponse, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    have hsum :
        q * ((1 - q) * (Finset.range t).sum (fun j => q ^ j * r ^ (t - j))) =
          (1 - q) * (Finset.range t).sum (fun j => q ^ (j + 1) * r ^ (t - j)) := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    linarith [hsum]

private theorem emaRec_affine (N : ℕ+) (y0 x0 v : ℚ) (t : ℕ) :
    emaRec (emaDecay N) y0 (fun k => x0 + v * (k : ℚ)) t =
      (x0 + v * (t : ℚ) - lag N * v) + (y0 - x0 + lag N * v) * emaDecay N ^ t := by
  induction t with
  | zero => simp [emaRec]
  | succ t ih =>
    rw [emaRec, ih]
    have hL := one_sub_emaDecay_mul_lag N
    push_cast
    have hdiff :
        emaDecay N * (x0 + v * (t : ℚ) - lag N * v + (y0 - x0 + lag N * v) * emaDecay N ^ t) +
            (1 - emaDecay N) * (x0 + v * ((t : ℚ) + 1)) -
          (x0 + v * ((t : ℚ) + 1) - lag N * v + (y0 - x0 + lag N * v) * emaDecay N ^ (t + 1)) =
        v * ((1 - emaDecay N) * lag N - emaDecay N) := by ring
    rw [hL, sub_self, mul_zero] at hdiff
    linarith

private theorem emaRec_signal_combo (q g0 C af aslow qf qs : ℚ) (t : ℕ) :
    emaRec q g0 (fun k => C + af * qf ^ k - aslow * qs ^ k) t =
      C + (g0 - C) * q ^ t + af * macdExpResponse q qf t - aslow * macdExpResponse q qs t := by
  have h1 :
      (fun k => C + af * qf ^ k - aslow * qs ^ k) =
        fun k => (C + af * qf ^ k) + (-aslow) * qs ^ k := by
    funext k; ring
  rw [h1]
  have h2 := emaRec_add q g0 0 (fun k => C + af * qf ^ k) (fun k => (-aslow) * qs ^ k) t
  have h3 := emaRec_add q g0 0 (fun _ => C) (fun k => af * qf ^ k) t
  have h4 := emaRec_smul q af 0 (fun k => qf ^ k) t
  have h5 := emaRec_smul q (-aslow) 0 (fun k => qs ^ k) t
  simp only [add_zero, mul_zero] at h2 h3 h4 h5
  rw [h2, h3, emaRec_const, h4, h5, emaRec_pow, emaRec_pow]
  ring

private def ker2 (a b : ℚ) (n : ℕ) : ℚ :=
  (Finset.range (n + 1)).sum (fun i => a ^ i * b ^ (n - i))

private def ker3 (a b c : ℚ) (n : ℕ) : ℚ :=
  (Finset.range (n + 1)).sum (fun i =>
    (Finset.range (n + 1 - i)).sum (fun j => a ^ i * b ^ j * c ^ (n - i - j)))

private theorem ker2_zero (a b : ℚ) : ker2 a b 0 = 1 := by
  simp [ker2]

private theorem ker2_succ (a b : ℚ) (n : ℕ) :
    ker2 a b (n + 1) = b * ker2 a b n + a ^ (n + 1) := by
  unfold ker2
  rw [Finset.sum_range_succ, Finset.mul_sum]
  simp only [Nat.sub_self, pow_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hilt : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : n + 1 - i = (n - i) + 1 := by omega
  rw [hsub]
  ring

private theorem ker3_zero (a b c : ℚ) : ker3 a b c 0 = 1 := by
  simp [ker3]

private theorem ker3_succ (a b c : ℚ) (n : ℕ) :
    ker3 a b c (n + 1) = c * ker3 a b c n + ker2 a b (n + 1) := by
  unfold ker3 ker2
  rw [Finset.sum_range_succ, Finset.sum_range_succ (n := n + 1)]
  have hlast : (Finset.range (n + 1 + 1 - (n + 1))).sum
      (fun j => a ^ (n + 1) * b ^ j * c ^ (n + 1 - (n + 1) - j)) = a ^ (n + 1) * b ^ 0 := by
    have h1 : n + 1 + 1 - (n + 1) = 1 := by omega
    rw [h1]
    simp
  rw [hlast]
  have hmain :
      (Finset.range (n + 1)).sum (fun i =>
        (Finset.range (n + 1 + 1 - i)).sum (fun j => a ^ i * b ^ j * c ^ (n + 1 - i - j))) =
      c * (Finset.range (n + 1)).sum (fun i =>
        (Finset.range (n + 1 - i)).sum (fun j => a ^ i * b ^ j * c ^ (n - i - j))) +
      (Finset.range (n + 1)).sum (fun i => a ^ i * b ^ (n + 1 - i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hlen : n + 1 + 1 - i = (n + 1 - i) + 1 := by omega
    rw [hlen, Finset.sum_range_succ, Finset.mul_sum]
    have htail : a ^ i * b ^ (n + 1 - i) * c ^ (n + 1 - i - (n + 1 - i)) =
        a ^ i * b ^ (n + 1 - i) := by
      simp
    rw [htail]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j < n + 1 - i := Finset.mem_range.mp hj
    have hsub : n + 1 - i - j = (n - i - j) + 1 := by omega
    rw [hsub]
    ring
  rw [hmain]
  simp only [Nat.sub_self, pow_zero, mul_one]
  ring

private def conv2 (K D : ℕ → ℚ) (t : ℕ) : ℚ :=
  (Finset.range (t - 1)).sum (fun j => K j * D (t - 2 - j))

private theorem conv2_zero (K D : ℕ → ℚ) : conv2 K D 0 = 0 := by
  simp [conv2]

private theorem conv2_one (K D : ℕ → ℚ) : conv2 K D 1 = 0 := by
  simp [conv2]

private theorem conv2_pow_succ_succ (q : ℚ) (D : ℕ → ℚ) (t : ℕ) :
    conv2 (fun j => q ^ j) D (t + 2) = q * conv2 (fun j => q ^ j) D (t + 1) + D t := by
  unfold conv2
  have h1 : t + 2 - 1 = t + 1 := by omega
  have h2 : t + 2 - 2 = t := by omega
  have h3 : t + 1 - 1 = t := by omega
  have h4 : t + 1 - 2 = t - 1 := by omega
  rw [h1, h2, h3, h4, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hsub : t - (j + 1) = t - 1 - j := by omega
  rw [hsub]
  ring

private theorem conv2_step (q : ℚ) (K K' D : ℕ → ℚ)
    (h0 : K 0 = K' 0) (hstep : ∀ n, K (n + 1) = q * K n + K' (n + 1)) (t : ℕ) :
    conv2 K D (t + 1) = q * conv2 K D t + conv2 K' D (t + 1) := by
  cases t with
  | zero => simp [conv2]
  | succ m =>
    unfold conv2
    have h1 : m + 1 + 1 - 1 = m + 1 := by omega
    have h2 : m + 1 + 1 - 2 = m := by omega
    have h3 : m + 1 - 1 = m := by omega
    have h4 : m + 1 - 2 = m - 1 := by omega
    rw [h1, h2, h3, h4, Finset.sum_range_succ' (n := m), Finset.sum_range_succ' (n := m)]
    simp only [Nat.sub_zero, h0]
    have hsum :
        (Finset.range m).sum (fun j => K (j + 1) * D (m - (j + 1))) =
          q * (Finset.range m).sum (fun j => K j * D (m - 1 - j)) +
            (Finset.range m).sum (fun j => K' (j + 1) * D (m - (j + 1))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hsub : m - (j + 1) = m - 1 - j := by omega
      rw [hstep j, hsub]
      ring
    rw [hsum]
    ring

private theorem macd_zeroInit_residual (qf qs qg : ℚ) (u : ℕ → ℚ)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) (t : ℕ) :
    let F := emaRec qf 0 u
    let S := emaRec qs 0 u
    let dif := fun k => F k - S k
    let dea := emaRec qg 0 dif
    let D := fun k => u (k + 2) - 2 * u (k + 1) + u k
    dif t - dea t = qg * (qs - qf) * conv2 (ker3 qf qs qg) D t := by
  intro F S dif dea D
  let Ef := fun k => u k - F k
  let Es := fun k => u k - S k
  let Eg := fun k => dif k - dea k
  let A := conv2 (fun j => qf ^ j) D
  let B := conv2 (ker2 qf qs) D
  let C := conv2 (ker3 qf qs qg) D
  have hF0 : F 0 = 0 := rfl
  have hF1 : F 1 = 0 := by simp [F, emaRec, hu1]
  have hS0 : S 0 = 0 := rfl
  have hS1 : S 1 = 0 := by simp [S, emaRec, hu1]
  have hdif0 : dif 0 = 0 := by simp [dif, hF0, hS0]
  have hdif1 : dif 1 = 0 := by simp [dif, hF1, hS1]
  have hdea0 : dea 0 = 0 := rfl
  have hEf0 : Ef 0 = 0 := by simp [Ef, hu0, hF0]
  have hEf1 : Ef 1 = 0 := by simp [Ef, hu1, hF1]
  have hEf_succ : ∀ k, Ef (k + 1) = qf * Ef k + qf * (u (k + 1) - u k) := by
    intro k; simp only [Ef, F, emaRec]; ring
  have hEs_succ : ∀ k, Es (k + 1) = qs * Es k + qs * (u (k + 1) - u k) := by
    intro k; simp only [Es, S, emaRec]; ring
  have hEg_succ : ∀ k, Eg (k + 1) = qg * Eg k + qg * (dif (k + 1) - dif k) := by
    intro k; simp only [Eg, dea, emaRec]; ring
  have hA_step : ∀ r, A (r + 2) = qf * A (r + 1) + D r :=
    conv2_pow_succ_succ qf D
  have hB_step : ∀ k, B (k + 1) = qs * B k + A (k + 1) :=
    conv2_step qs (ker2 qf qs) (fun j => qf ^ j) D (by simp [ker2_zero]) (ker2_succ qf qs)
  have hC_step : ∀ k, C (k + 1) = qg * C k + B (k + 1) :=
    conv2_step qg (ker3 qf qs qg) (ker2 qf qs) D
      (by simp [ker3_zero, ker2_zero]) (ker3_succ qf qs qg)
  have hW : ∀ k, (match k with | 0 => 0 | m + 1 => Ef (m + 1) - Ef m) = qf * A k := by
    intro k
    induction k with
    | zero => simp [A, conv2_zero]
    | succ m ih =>
      cases m with
      | zero => simp [hEf0, hEf1, A, conv2_one]
      | succ r =>
        dsimp only at ih ⊢
        have h1 := hEf_succ (r + 1)
        have h2 := hEf_succ r
        have hA' := hA_step r
        calc
          Ef (r + 1 + 1) - Ef (r + 1)
              = qf * (Ef (r + 1) - Ef r) + qf * D r := by
                rw [h1, h2]
                simp only [D]
                ring
          _ = qf * (qf * A (r + 1)) + qf * D r := by rw [ih]
          _ = qf * A (r + 1 + 1) := by rw [hA']; ring
  have hdif_rel : ∀ k, dif (k + 1) - qs * dif k = (qs - qf) * (Ef k + (u (k + 1) - u k)) := by
    intro k
    have hdif_eq : ∀ n, dif n = Es n - Ef n := by intro n; simp only [dif, Es, Ef]; ring
    rw [hdif_eq (k + 1), hdif_eq k, hEs_succ k, hEf_succ k]
    ring
  have hZ : ∀ k, (match k with | 0 => 0 | m + 1 => dif (m + 1) - dif m) = (qs - qf) * B k := by
    intro k
    induction k with
    | zero => simp [B, conv2_zero]
    | succ m ih =>
      cases m with
      | zero => simp [hdif0, hdif1, B, conv2_one]
      | succ r =>
        dsimp only at ih ⊢
        have h1 := hdif_rel (r + 1)
        have h2 := hdif_rel r
        have hW' := hW (r + 1)
        dsimp only at hW'
        have hA' := hA_step r
        have hB' := hB_step (r + 1)
        have hD : D r = u (r + 2) - 2 * u (r + 1) + u r := rfl
        calc
          dif (r + 2) - dif (r + 1)
              = qs * (dif (r + 1) - dif r) +
                  (qs - qf) * ((Ef (r + 1) - Ef r) + (u (r + 2) - 2 * u (r + 1) + u r)) := by
                linarith [h1, h2]
          _ = qs * ((qs - qf) * B (r + 1)) + (qs - qf) * (qf * A (r + 1) + D r) := by
                rw [ih, hW', hD]
          _ = (qs - qf) * (qs * B (r + 1) + A (r + 2)) := by
                rw [hA']; ring
          _ = (qs - qf) * B (r + 2) := by
                rw [hB']
  have hEg : ∀ k, Eg k = qg * (qs - qf) * C k := by
    intro k
    induction k with
    | zero => simp [Eg, hdif0, hdea0, C, conv2_zero]
    | succ m ih =>
      have hZ' := hZ (m + 1)
      dsimp only at hZ'
      rw [hEg_succ m, ih, hZ', hC_step m]
      ring
  exact hEg t

private theorem macdSeedBoundary_eq_constSlope (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) :
    let qf := emaDecay p.fast
    let qs := emaDecay p.slow
    let qg := emaDecay p.signal
    let x0 := price 0
    let v := price 1 - x0
    let f0 := (EmaParams.ofPeriod p.fast p.fastSeed).init x0
    let s0 := (EmaParams.ofPeriod p.slow p.slowSeed).init x0
    let g0 := (EmaParams.ofPeriod p.signal p.sigSeed).init (f0 - s0)
    let af := f0 - x0 + lag p.fast * v
    let aslow := s0 - x0 + lag p.slow * v
    let ag := g0 - (lag p.slow - lag p.fast) * v
    macdSeedBoundary p price t =
      2 * (af * (qf ^ t - macdExpResponse qg qf t) -
        aslow * (qs ^ t - macdExpResponse qg qs t) - ag * qg ^ t) := by
  cases t with
  | zero =>
    simp only [macdSeedBoundary, macdExpResponse, Nat.zero_min, pow_zero, Finset.range_zero,
      Finset.sum_empty, mul_zero, sub_zero, mul_one, sub_self]
    ring
  | succ m =>
    have hmin : min (m + 1) 1 = 1 := Nat.min_eq_right (Nat.succ_le_succ (Nat.zero_le m))
    simp only [macdSeedBoundary, hmin]

/-- 任意播种的倍柱是二阶差分的有限卷积加播种边界；卷积从价格时刻二开始。 -/
theorem macdSeq_hist_eq_secondDiffKernel_add_boundary (p : MacdParams)
    (price : ℕ → ℚ) (t : ℕ) :
    (macdSeq p price t).hist =
      (Finset.range (t - 1)).sum (fun j => macdSecondDiffKernel p j *
        (price (t - j) - 2 * price (t - j - 1) + price (t - j - 2))) +
      macdSeedBoundary p price t := by
  let qf := emaDecay p.fast
  let qs := emaDecay p.slow
  let qg := emaDecay p.signal
  let x0 := price 0
  let v := price 1 - x0
  let lin : ℕ → ℚ := fun k => x0 + v * (k : ℚ)
  let u : ℕ → ℚ := fun k => price k - lin k
  let f0 := (EmaParams.ofPeriod p.fast p.fastSeed).init x0
  let s0 := (EmaParams.ofPeriod p.slow p.slowSeed).init x0
  let g0 := (EmaParams.ofPeriod p.signal p.sigSeed).init (f0 - s0)
  let af := f0 - x0 + lag p.fast * v
  let aslow := s0 - x0 + lag p.slow * v
  let ag := g0 - (lag p.slow - lag p.fast) * v
  have hprice : price = fun k => lin k + u k := by funext k; simp only [u]; ring
  have hu0 : u 0 = 0 := by simp [u, lin, x0]
  have hu1 : u 1 = 0 := by simp [u, lin, x0, v]
  have hfast : ∀ k, emaSeq (EmaParams.ofPeriod p.fast p.fastSeed) price k =
      emaRec qf f0 lin k + emaRec qf 0 u k := by
    intro k
    rw [emaSeq_ofPeriod_eq_emaRec]
    change emaRec qf f0 price k = emaRec qf f0 lin k + emaRec qf 0 u k
    rw [hprice]
    have hadd := emaRec_add qf f0 0 lin u k
    simpa only [add_zero] using hadd
  have hslow : ∀ k, emaSeq (EmaParams.ofPeriod p.slow p.slowSeed) price k =
      emaRec qs s0 lin k + emaRec qs 0 u k := by
    intro k
    rw [emaSeq_ofPeriod_eq_emaRec]
    change emaRec qs s0 price k = emaRec qs s0 lin k + emaRec qs 0 u k
    rw [hprice]
    have hadd := emaRec_add qs s0 0 lin u k
    simpa only [add_zero] using hadd
  let dif_lin := fun k => emaRec qf f0 lin k - emaRec qs s0 lin k
  let dif_u := fun k => emaRec qf 0 u k - emaRec qs 0 u k
  have hdif_split : (fun k => (macdSeq p price k).dif) = fun k => dif_lin k + dif_u k := by
    funext k
    rw [macdSeq_dif, hfast k, hslow k]
    simp only [dif_lin, dif_u]
    ring
  have hdif0_eq : (macdSeq p price 0).dif = f0 - s0 := by
    rw [macdSeq_dif, emaSeq, emaSeq]
  have hdea_split : (macdSeq p price t).dea = emaRec qg g0 dif_lin t + emaRec qg 0 dif_u t := by
    rw [macdSeq_dea, emaSeq_ofPeriod_eq_emaRec, hdif0_eq, hdif_split]
    have hadd := emaRec_add qg g0 0 dif_lin dif_u t
    simpa only [add_zero] using hadd
  have hdif_lin_eq : dif_lin = fun k => (lag p.slow - lag p.fast) * v + af * qf ^ k - aslow * qs ^ k := by
    funext k
    simp only [dif_lin, lin]
    rw [emaRec_affine p.fast f0 x0 v k, emaRec_affine p.slow s0 x0 v k]
    simp only [qf, qs, af, aslow]
    ring
  have hlin_hist : 2 * (dif_lin t - emaRec qg g0 dif_lin t) = macdSeedBoundary p price t := by
    rw [macdSeedBoundary_eq_constSlope, hdif_lin_eq, emaRec_signal_combo]
    ring
  have hres := macd_zeroInit_residual qf qs qg u hu0 hu1 t
  dsimp only at hres
  have hconv_eq :
      2 * (qg * (qs - qf) * conv2 (ker3 qf qs qg) (fun k => u (k + 2) - 2 * u (k + 1) + u k) t) =
        (Finset.range (t - 1)).sum (fun j => macdSecondDiffKernel p j *
          (price (t - j) - 2 * price (t - j - 1) + price (t - j - 2))) := by
    have hmul :
        2 * (qg * (qs - qf) * conv2 (ker3 qf qs qg) (fun k => u (k + 2) - 2 * u (k + 1) + u k) t) =
          (2 * qg * (qs - qf)) * conv2 (ker3 qf qs qg) (fun k => u (k + 2) - 2 * u (k + 1) + u k) t := by
      ring
    rw [hmul]
    unfold conv2 macdSecondDiffKernel ker3
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j < t - 1 := Finset.mem_range.mp hj
    have hidx0 : t - 2 - j + 2 = t - j := by omega
    have hidx1 : t - 2 - j + 1 = t - j - 1 := by omega
    have hidx2 : t - 2 - j = t - j - 2 := by omega
    have hD2 : u (t - 2 - j + 2) - 2 * u (t - 2 - j + 1) + u (t - 2 - j) =
        price (t - j) - 2 * price (t - j - 1) + price (t - j - 2) := by
      rw [hidx0, hidx1, hidx2]
      simp only [u, lin]
      have hcast : ((t - 2 - j + 2 : ℕ) : ℚ) - 2 * ((t - 2 - j + 1 : ℕ) : ℚ) + ((t - 2 - j : ℕ) : ℚ) = 0 := by
        push_cast
        ring
      rw [hidx0, hidx1, hidx2] at hcast
      have hdiff :
          (price (t - j) - (x0 + v * ↑(t - j)) - 2 * (price (t - j - 1) - (x0 + v * ↑(t - j - 1))) +
              (price (t - j - 2) - (x0 + v * ↑(t - j - 2)))) -
            (price (t - j) - 2 * price (t - j - 1) + price (t - j - 2)) =
          -v * (((t - j : ℕ) : ℚ) - 2 * ((t - j - 1 : ℕ) : ℚ) + ((t - j - 2 : ℕ) : ℚ)) := by
        ring
      rw [hcast, mul_zero] at hdiff
      linarith
    dsimp only
    rw [hD2]
    dsimp only [qf, qs, qg]
    ring
  rw [macdSeq_hist, congrFun hdif_split t, hdea_split]
  have hsplit : 2 * (dif_lin t + dif_u t - (emaRec qg g0 dif_lin t + emaRec qg 0 dif_u t)) =
      2 * (dif_u t - emaRec qg 0 dif_u t) + 2 * (dif_lin t - emaRec qg g0 dif_lin t) := by ring
  rw [hsplit, hlin_hist]
  have hres' : dif_u t - emaRec qg 0 dif_u t =
      qg * (qs - qf) * conv2 (ker3 qf qs qg) (fun k => u (k + 2) - 2 * u (k + 1) + u k) t := hres
  rw [hres', hconv_eq]

private theorem ker2_mul_sub (a b : ℚ) (n : ℕ) :
    (a - b) * ker2 a b n = a ^ (n + 1) - b ^ (n + 1) := by
  induction n with
  | zero => simp [ker2_zero]
  | succ n ih =>
    rw [ker2_succ]
    calc
      (a - b) * (b * ker2 a b n + a ^ (n + 1))
          = b * ((a - b) * ker2 a b n) + (a - b) * a ^ (n + 1) := by ring
      _ = b * (a ^ (n + 1) - b ^ (n + 1)) + (a - b) * a ^ (n + 1) := by rw [ih]
      _ = a ^ (n + 2) - b ^ (n + 2) := by ring

private theorem ker3_partial_frac (a b c : ℚ)
    (hab : a - b ≠ 0) (hac : a - c ≠ 0) (hbc : b - c ≠ 0) (n : ℕ) :
    ker3 a b c n =
      a ^ (n + 2) / ((a - b) * (a - c)) +
        b ^ (n + 2) / ((b - a) * (b - c)) +
        c ^ (n + 2) / ((c - a) * (c - b)) := by
  have hba : b - a ≠ 0 := by intro h; exact hab (by linarith)
  have hca : c - a ≠ 0 := by intro h; exact hac (by linarith)
  have hcb : c - b ≠ 0 := by intro h; exact hbc (by linarith)
  induction n with
  | zero =>
    rw [ker3_zero]
    field_simp [hab, hac, hbc, hba, hca, hcb]
    ring
  | succ n ih =>
    rw [ker3_succ, ih]
    have h2 : ker2 a b (n + 1) = (a ^ (n + 2) - b ^ (n + 2)) / (a - b) := by
      rw [eq_div_iff hab]
      linarith [ker2_mul_sub a b (n + 1)]
    rw [h2]
    field_simp [hab, hac, hbc, hba, hca, hcb]
    ring

/-- 标准周期的倍柱二阶差分核总质量为 56，与三条均线的播种无关。 -/
theorem macdSecondDiffKernel_hasSum_standard (fastSeed slowSeed sigSeed : EmaSeed) :
    HasSum (fun n : ℕ =>
      (macdSecondDiffKernel ⟨12, 26, 9, by decide, fastSeed, slowSeed, sigSeed⟩ n : ℝ))
      (56 : ℝ) := by
  let p : MacdParams := ⟨12, 26, 9, by decide, fastSeed, slowSeed, sigSeed⟩
  have hqf : emaDecay p.fast = 11 / 13 := by norm_num [p, emaDecay]
  have hqs : emaDecay p.slow = 25 / 27 := by norm_num [p, emaDecay]
  have hqg : emaDecay p.signal = 4 / 5 := by norm_num [p, emaDecay]
  have hker : ∀ n : ℕ, (macdSecondDiffKernel p n : ℝ) =
      ((-968 / 39 : ℝ) * (11 / 13 : ℝ) ^ n + (5000 / 459 : ℝ) * (25 / 27 : ℝ) ^ n) +
        (3584 / 255 : ℝ) * (4 / 5 : ℝ) ^ n := by
    intro n
    have hq : macdSecondDiffKernel p n =
        ((-968 / 39 : ℚ) * (11 / 13 : ℚ) ^ n + (5000 / 459 : ℚ) * (25 / 27 : ℚ) ^ n) +
          (3584 / 255 : ℚ) * (4 / 5 : ℚ) ^ n := by
      change 2 * emaDecay p.signal * (emaDecay p.slow - emaDecay p.fast) *
          ker3 (emaDecay p.fast) (emaDecay p.slow) (emaDecay p.signal) n = _
      rw [hqf, hqs, hqg, ker3_partial_frac (11 / 13) (25 / 27) (4 / 5)
        (by norm_num) (by norm_num) (by norm_num) n]
      ring
    rw [hq]
    push_cast
    ring
  have hf : HasSum (fun n : ℕ => (-968 / 39 : ℝ) * (11 / 13 : ℝ) ^ n)
      ((-968 / 39 : ℝ) * (1 - (11 / 13 : ℝ))⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (-968 / 39 : ℝ)
  have hs : HasSum (fun n : ℕ => (5000 / 459 : ℝ) * (25 / 27 : ℝ) ^ n)
      ((5000 / 459 : ℝ) * (1 - (25 / 27 : ℝ))⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (5000 / 459 : ℝ)
  have hg : HasSum (fun n : ℕ => (3584 / 255 : ℝ) * (4 / 5 : ℝ) ^ n)
      ((3584 / 255 : ℝ) * (1 - (4 / 5 : ℝ))⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (3584 / 255 : ℝ)
  have hsum := (hf.add hs).add hg
  have hval : ((-968 / 39 : ℝ) * (1 - (11 / 13 : ℝ))⁻¹ +
      (5000 / 459 : ℝ) * (1 - (25 / 27 : ℝ))⁻¹) +
      (3584 / 255 : ℝ) * (1 - (4 / 5 : ℝ))⁻¹ = (56 : ℝ) := by
    norm_num
  rw [hval] at hsum
  simpa only [← hker] using hsum

/-- 三线首值播种时，仿射价格的 DIF、DEA 和倍柱分别由几何暂态式给出。 -/
theorem macdSeq_linear_firstValue_transient (fast slow signal : ℕ+) (hOrder : fast < slow)
    (a v : ℚ) (t : ℕ) :
    let x := macdSeq (MacdParams.firstValue fast slow signal hOrder)
      (fun k : ℕ => a + v * (k : ℚ)) t
    let qf := emaDecay fast
    let qs := emaDecay slow
    let qg := emaDecay signal
    let lf := lag fast
    let ls := lag slow
    let dif := v * (ls * (1 - qs ^ t) - lf * (1 - qf ^ t))
    let dea := v * ((ls - lf) * (1 - qg ^ t) -
      ls * macdExpResponse qg qs t + lf * macdExpResponse qg qf t)
    x.dif = dif ∧ x.dea = dea ∧ x.hist = 2 * (dif - dea) := by
  let p := MacdParams.firstValue fast slow signal hOrder
  let price : ℕ → ℚ := fun k => a + v * (k : ℚ)
  have hdif_all : ∀ k : ℕ, (macdSeq p price k).dif =
      v * (lag slow * (1 - emaDecay slow ^ k) - lag fast * (1 - emaDecay fast ^ k)) := by
    intro k
    rw [macdSeq_dif, emaSeq_ofPeriod_eq_emaRec, emaSeq_ofPeriod_eq_emaRec]
    have hf0 : (EmaParams.ofPeriod p.fast p.fastSeed).init (price 0) = a := by
      simp [p, MacdParams.firstValue, EmaParams.ofPeriod, EmaParams.init, price]
    have hs0 : (EmaParams.ofPeriod p.slow p.slowSeed).init (price 0) = a := by
      simp [p, MacdParams.firstValue, EmaParams.ofPeriod, EmaParams.init, price]
    rw [hf0, hs0]
    change emaRec (emaDecay fast) a price k - emaRec (emaDecay slow) a price k = _
    rw [emaRec_affine fast a a v k, emaRec_affine slow a a v k]
    ring
  have hdea : (macdSeq p price t).dea =
      v * ((lag slow - lag fast) * (1 - emaDecay signal ^ t) -
        lag slow * macdExpResponse (emaDecay signal) (emaDecay slow) t +
        lag fast * macdExpResponse (emaDecay signal) (emaDecay fast) t) := by
    rw [macdSeq_dea, emaSeq_ofPeriod_eq_emaRec]
    have hg0 : (EmaParams.ofPeriod p.signal p.sigSeed).init ((macdSeq p price 0).dif) = 0 := by
      rw [hdif_all 0]
      simp [p, MacdParams.firstValue, EmaParams.ofPeriod, EmaParams.init]
    rw [hg0]
    have hfun : (fun k => (macdSeq p price k).dif) =
        fun k => v * (lag slow - lag fast) + (v * lag fast) * emaDecay fast ^ k -
          (v * lag slow) * emaDecay slow ^ k := by
      funext k
      rw [hdif_all k]
      ring
    rw [hfun]
    change emaRec (emaDecay signal) 0 _ t = _
    rw [emaRec_signal_combo]
    ring
  refine ⟨hdif_all t, hdea, ?_⟩
  rw [macdSeq_hist, hdif_all t, hdea]

end Chan.Proofs.ProxyKernel
