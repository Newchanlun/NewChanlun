module

public import Chan.Proofs.ProxyKernel
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace Chan.Proofs.ProxyKernel

open Chan.Proxy

/-- 红向保持符号，绿向反转符号。 -/
def orientMacdColor (red : Bool) (x : ℚ) : ℚ :=
  if red then x else -x

/-- 接平柱时允许零，否则只允许严格同色。 -/
def macdColorStep (joinFlat : Bool) (x : ℚ) : Prop :=
  if joinFlat then 0 ≤ x else 0 < x

/-- 倍柱组为 `[s+1,e]`，包含真同色柱且左右不能延长；最早只取时刻一的柱。 -/
def IsMaximalMacdColorRun (joinFlat red : Bool) (p : MacdParams)
    (price : ℕ → ℚ) (s e : ℕ) : Prop :=
  let h := fun t => orientMacdColor red (macdSeq p price t).hist
  s < e ∧
    (∀ k, s ≤ k → k < e → macdColorStep joinFlat (h (k + 1))) ∧
    (∃ k, s ≤ k ∧ k < e ∧ 0 < h (k + 1)) ∧
    (s = 0 ∨ ¬ macdColorStep joinFlat (h s)) ∧
    ¬ macdColorStep joinFlat (h (e + 1))

/-- DEA 点窗为 `[s,e]`，按方向两两单调、端点严格有进展且左右不能延长。 -/
def IsMaximalMacdDeaLeg (joinFlat red : Bool) (p : MacdParams)
    (price : ℕ → ℚ) (s e : ℕ) : Prop :=
  let d := fun t => orientMacdColor red (macdSeq p price t).dea
  s < e ∧
    (∀ i j, s ≤ i → i < j → j ≤ e → macdColorStep joinFlat (d j - d i)) ∧
    d s < d e ∧
    (s = 0 ∨ ¬ macdColorStep joinFlat (d s - d (s - 1))) ∧
    ¬ macdColorStep joinFlat (d (e + 1) - d e)

/-- 信号周期大于一时，平柱切组的极大同色柱组恰好对应严格单调的 DEA 腿。 -/
theorem maximalMacdColorRun_iff_strictDeaLeg (p : MacdParams)
    (price : ℕ → ℚ) (red : Bool) (s e : ℕ) (hSignal : 1 < p.signal) :
    IsMaximalMacdColorRun false red p price s e ↔
      IsMaximalMacdDeaLeg false red p price s e := by
  sorry

/-- 信号周期大于一时，平柱不切组的极大同色柱组恰好对应允许持平但整体有进展的 DEA 腿。 -/
theorem maximalMacdColorRun_iff_weakDeaLeg (p : MacdParams)
    (price : ℕ → ℚ) (red : Bool) (s e : ℕ) (hSignal : 1 < p.signal) :
    IsMaximalMacdColorRun true red p price s e ↔
      IsMaximalMacdDeaLeg true red p price s e := by
  sorry

/-- 从零状态起，时刻一开始以衰减率 `q` 平滑输入 `r^t` 的有限几何式。 -/
def macdExpResponse (q r : ℚ) (t : ℕ) : ℚ :=
  (1 - q) * (Finset.range t).sum (fun j => q ^ j * r ^ (t - j))

/-- 快、慢、信号三条几何列的卷积乘 `2*q信*(q慢-q快)`，得到倍柱的二阶差分核。 -/
def macdSecondDiffKernel (p : MacdParams) (n : ℕ) : ℚ :=
  let qf := emaDecay p.fast
  let qs := emaDecay p.slow
  let qg := emaDecay p.signal
  2 * qg * (qs - qf) * (Finset.range (n + 1)).sum (fun i =>
    (Finset.range (n + 1 - i)).sum (fun j => qf ^ i * qs ^ j * qg ^ (n - i - j)))

/-- 从价格首段的仿射定态扣出三条均线的初态偏差，再按各自衰减及信号响应算边界倍柱。 -/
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

/-- 任意播种的倍柱是二阶差分的有限卷积加播种边界；卷积从价格时刻二开始。 -/
theorem macdSeq_hist_eq_secondDiffKernel_add_boundary (p : MacdParams)
    (price : ℕ → ℚ) (t : ℕ) :
    (macdSeq p price t).hist =
      (Finset.range (t - 1)).sum (fun j => macdSecondDiffKernel p j *
        (price (t - j) - 2 * price (t - j - 1) + price (t - j - 2))) +
      macdSeedBoundary p price t := by
  sorry

/-- 标准周期的倍柱二阶差分核总质量为 56，与三条均线的播种无关。 -/
theorem macdSecondDiffKernel_hasSum_standard (fastSeed slowSeed sigSeed : EmaSeed) :
    HasSum (fun n : ℕ =>
      (macdSecondDiffKernel ⟨12, 26, 9, by decide, fastSeed, slowSeed, sigSeed⟩ n : ℝ))
      (56 : ℝ) := by
  sorry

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
  sorry

end Chan.Proofs.ProxyKernel
