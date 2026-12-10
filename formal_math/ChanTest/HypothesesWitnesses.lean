module

public import Chan.Hypotheses.Dynamics
public import Chan.Proxy.Macd
public import Chan.Proofs.DynamicsCrossing
public import Chan.Proofs.DivergenceLimitsBoundedTerm
public import ChanTest.DynamicsCrossingWitnesses
public import ChanTest.Fm2556NestedAndLimitsWitnesses
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # 命名假设与条件定理的见证

本文件收录以下判例，输入多为手给：`Chan/Hypotheses/Dynamics.lean` 命名假设的满足与违反见证（其中 `NonIdenticalTrading` 只有满足见证）与 `DynamicsHypBundle` 的联合满足见证；条件定理逐个去假设与去背驰前提的反例；`Chan.Proofs.HypothesesBasics` 中二次截止窗口的紧度见证，以及越沿不落核、缺外向初速、非对称柱列三个反例；该文件中四条等变或求和定理、`core_hit_in_window_of_step_le_width` 与三条对抗延拓定理的前提可满足实例；惯性常数闭式与去惯性反例。 -/

@[expose] public section

namespace ChanTest.HypothesesWitnesses

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Limits
open Chan.Defs.Order Chan.Defs.Path Chan.Defs.Signal Chan.Defs.Dynamics
open Chan.Hypotheses Chan.Proofs.DynamicsCrossing Chan.Proofs.DivergenceLimitsBoundedTerm
open ChanTest.DynamicsCrossingWitnesses ChanTest.Fm2556NestedAndLimitsWitnesses

/-! ## 一、命名假设满足与违反见证及 `DynamicsHypBundle` 联合见证 -/

/-- 手给异步两参与者市场：参与者为 `{⟨0⟩, ⟨1⟩}`，开盘价 `10`，时刻 `0` 仅参与者 `0` 以价 `10`、量 `1` 买入（`.up`），
时刻 `1` 仅参与者 `1` 以价 `11`、量 `1` 买入（`.up`），其余时刻成交列表为空 `[]`。 -/
def asyncTwoPartyMarket : TaggedMarket where
  participants := {⟨0⟩, ⟨1⟩}
  tape := fun t =>
    if t = 0 then [⟨⟨0⟩, .up, 10, 1⟩]
    else if t = 1 then [⟨⟨1⟩, .up, 11, 1⟩]
    else []
  registered := by
    intro t e he
    by_cases h0 : t = 0
    · simp only [h0, ↓reduceIte, List.mem_singleton] at he
      subst he
      simp
    · by_cases h1 : t = 1
      · subst h1
        simp only [one_ne_zero, ↓reduceIte, List.mem_singleton] at he
        subst he
        simp
      · simp [h0, h1] at he
  openingPrice := 10

/-- 满足见证：手给异步两参与者市场 `asyncTwoPartyMarket` 满足 `NonIdenticalTrading`。 -/
theorem wit_nonIdenticalTrading_sat : NonIdenticalTrading asyncTwoPartyMarket := by
  refine ⟨0, 1, ⟨⟨0⟩, .up, 10, 1⟩, by simp [asyncTwoPartyMarket],
    ⟨⟨1⟩, .up, 11, 1⟩, by simp [asyncTwoPartyMarket], by decide, ?_⟩
  intro other hmem hpart
  simp only [asyncTwoPartyMarket, ↓reduceIte, List.mem_singleton] at hmem
  subst hmem
  simp at hpart

/-- 手给二次增长价格路径 `t ↦ t^2`。 -/
def quadPath (t : ℕ) : ℚ := (t : ℚ) ^ 2

/-- 手给三次增长价格路径 `t ↦ t^3`。 -/
def cubicPath (t : ℕ) : ℚ := (t : ℚ) ^ 3

/-- 违反见证：手给路径 `quadPath` 违反 `InertiaHyp quadPath 1`（二阶差分恒为 `2`）；
手给路径 `cubicPath` 对任意 `cap : ℚ` 均违反 `InertiaHyp cubicPath cap`（从 `t` 起的二阶差分为 `6 * t + 6`）。 -/
theorem wit_inertiaHyp_violated :
    ¬ InertiaHyp quadPath 1 ∧ ∀ cap : ℚ, ¬ InertiaHyp cubicPath cap := by
  constructor
  · intro h
    have h0 := h.2 0
    simp only [quadPath] at h0
    norm_num at h0
  · intro cap h
    obtain ⟨n, hn⟩ := exists_nat_gt cap
    have hstep := h.2 n
    have hdiff :
        (cubicPath (n + 2) - cubicPath (n + 1)) - (cubicPath (n + 1) - cubicPath n) =
          6 * (n : ℚ) + 6 := by
      simp only [cubicPath, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      ring
    rw [hdiff] at hstep
    have hpos : (0 : ℚ) ≤ 6 * (n : ℚ) + 6 := by positivity
    rw [abs_of_nonneg hpos] at hstep
    have hn_nonneg : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    linarith

/-- 违反见证与奇长满足见证：手给四个列表 `[]`、`[1, 2]`、`[-1]`、`[2, 1, 2]`（依次不满足非空、对称、非负、
左半不减四个合取项）均不满足 `SymUnimodalBarGroupHyp`；
手给奇长列表 `[1, 2, 1]` 满足 `SymUnimodalBarGroupHyp` 且 `2 * halfPeakArea [1, 2, 1] = 4`。 -/
theorem wit_symUnimodalBarGroupHyp_violated_and_odd_sat :
    ¬ SymUnimodalBarGroupHyp [] ∧
    ¬ SymUnimodalBarGroupHyp [1, 2] ∧
    ¬ SymUnimodalBarGroupHyp [-1] ∧
    ¬ SymUnimodalBarGroupHyp [2, 1, 2] ∧
    SymUnimodalBarGroupHyp [1, 2, 1] ∧
    2 * halfPeakArea [1, 2, 1] = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide +kernel⟩
  · intro h; exact h.1 rfl
  · intro h; exact (by decide : ([1, 2] : List ℚ) ≠ [2, 1]) h.2.1
  · intro h
    have hneg := h.2.2.1 (-1) (by simp)
    norm_num at hneg
  · intro h
    have hchain := h.2.2.2
    simp only [List.length_cons, List.length_nil] at hchain
    norm_num at hchain
  · refine ⟨by decide, by decide, ?_, by decide⟩
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> norm_num

/-- 违反见证：对固定手给的恒零估值函数 `fun _ => 0`，
手给市场 `asyncTwoPartyMarket` 不满足 `EfficientPriceMarket`（因时刻 `0` 成交价 `10 ≠ 0`）；
本反例仅针对所选恒零估值成立，不否定存在其他估值函数使该市场满足 `EfficientPriceMarket`。 -/
theorem wit_efficientPriceMarket_violated :
    ¬ EfficientPriceMarket asyncTwoPartyMarket (fun _ => 0) := by
  intro heff
  have h0 := heff 0
  simp only [tradePrice, asyncTwoPartyMarket, ↓reduceIte, List.getLast?_singleton,
    Option.map_some, Option.getD_some] at h0
  norm_num at h0

/-- 违反见证：在手给核 `[0, 1]` 与手给零回复场 `fun _ => 0` 上，对任意参数 `κ slack : ℚ` 均不满足 `LinearPullbackHyp`。 -/
theorem wit_linearPullbackHyp_violated_all_params (κ slack : ℚ) :
    ¬ LinearPullbackHyp ⟨0, 1, by decide⟩ (fun _ => 0) κ slack := by
  intro h
  rcases h with ⟨hκ, hslack, hbound⟩
  let p : ℚ := 1 + (slack + 1) / κ
  have hgt : (1 : ℚ) < p := by
    have hpos : (0 : ℚ) < (slack + 1) / κ := div_pos (by linarith) hκ
    linarith
  have hle := (hbound p).2 hgt
  have hcalc : κ * (p - 1) = slack + 1 := by
    dsimp [p]
    have hne : κ ≠ 0 := ne_of_gt hκ
    field_simp [hne]
    ring
  change (0 : ℚ) ≤ -(κ * (p - 1)) + slack at hle
  rw [hcalc] at hle
  linarith

/-- 五项动力学假设打包结构 `DynamicsHypBundle` 的联合满足见证：在 `ChanTest.DynamicsCrossingWitnesses.consolActiveAgreement` 与手给奇长对称单峰列表 `[1, 2, 1]` 上，
`DynamicsHypBundle` 成立。 -/
theorem wit_dynamicsHypBundle_sat :
    DynamicsHypBundle consolActiveAgreement [1, 2, 1] := by
  have hw := wit_active_agreement
  exact ⟨hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.1,
    wit_symUnimodalBarGroupHyp_violated_and_odd_sat.2.2.2.2.1⟩

/-! ## 二、条件定理逐个去假设与去背驰前提的反例 -/

/-- 去 `ExhaustionHyp` 反例（对应 `Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback` 与 `divReturnsToCenterHyp_of_exists_exhaustion_pullback`）：在 `ChanTest.DynamicsCrossingWitnesses.consolNoBudget` 上，
`ConsolDivEntry`、`DivOnline` 在手给前缀 `obsC` 与规格 `specC` 上均为 `true`，且 `LivenessHyp`、`InertiaHyp`、
`PullbackHyp`、`LinearPullbackHyp`（`κ = 1, slack = 0`）与 `SymUnimodalBarGroupHyp [1, 2, 1]` 成立，
而对任意预算 `b : ℚ` 均违反 `ExhaustionHyp`，
且对一切 `t > consolNoBudget.onset`（即 `t > 8`）均不满足 `consolNoBudget.price t ≤ consolNoBudget.anchor.hi`（即 `≤ 5`）。 -/
theorem wit_drop_exhaustion_counterexample :
    ConsolDivEntry baseRule analyseC 0 3 obsC .up specC .strict = true ∧
    DivOnline baseRule analyseC 0 3 obsC .up specC .strict = true ∧
    LivenessHyp consolNoBudget.rule consolNoBudget.readStage consolNoBudget.depth
      consolNoBudget.livenessBound consolNoBudget.price ∧
    InertiaHyp consolNoBudget.price consolNoBudget.accelerationCap ∧
    PullbackHyp consolNoBudget.anchor consolNoBudget.restore consolNoBudget.minRestoringForce ∧
    LinearPullbackHyp consolNoBudget.anchor consolNoBudget.restore 1 0 ∧
    SymUnimodalBarGroupHyp [1, 2, 1] ∧
    (∀ b : ℚ, ¬ ExhaustionHyp consolNoBudget.residual consolNoBudget.side
      consolNoBudget.onset b) ∧
    (¬ ∃ t : ℕ, consolNoBudget.onset < t ∧ consolNoBudget.price t ≤ consolNoBudget.anchor.hi) := by
  have hw := wit_consol_refutes_divReturnsToCenterHyp
  have hno_cross :
      ¬ ∃ t : ℕ, consolNoBudget.onset < t ∧ consolNoBudget.price t ≤ consolNoBudget.anchor.hi := by
    intro hc
    exact hw.2.2.2.2.2.2.2.2 (fun _ _ => hc)
  have hno_exh :
      ∀ b : ℚ, ¬ ExhaustionHyp consolNoBudget.residual consolNoBudget.side
        consolNoBudget.onset b := by
    intro b hb
    exact hno_cross (crossing_of_exhaustion_pullback_budget consolNoBudget b hb hw.2.2.2.2.1)
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
    wit_symUnimodalBarGroupHyp_violated_and_odd_sat.2.2.2.2.1, hno_exh, hno_cross⟩

/-- 去 `PullbackHyp` 零场反例（对应 `Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback_raw`）：在手给锚核 `[3, 5]`、
手给零回复场 `fun _ => 0` 与手给匀速路径 `t ↦ 6 + t` 上，满足 `InertiaHyp price 0` 与方向 `.up`、起点 `0`、
预算 `0` 的 `ExhaustionHyp`，对任意 `strength : ℚ` 均违反 `PullbackHyp`，
且对一切 `0 < t` 不满足 `price t ≤ 5`（永不越沿）。 -/
theorem wit_drop_pullback_zero_field :
    let anchor : Bar ℚ := ⟨3, 5, by decide⟩
    let price : InfPath ℚ := fun t => 6 + (t : ℚ)
    let restore : ℚ → ℚ := fun _ => 0
    InertiaHyp price 0 ∧
    ExhaustionHyp
      (fun t => (price (t + 2) - price (t + 1)) - (price (t + 1) - price t) - restore (price (t + 1)))
      .up 0 0 ∧
    (∀ strength : ℚ, ¬ PullbackHyp anchor restore strength) ∧
    (¬ ∃ t : ℕ, 0 < t ∧ price t ≤ anchor.hi) := by
  dsimp only
  refine ⟨⟨le_rfl, ?_⟩, ⟨le_rfl, ?_⟩, ?_, ?_⟩
  · intro t
    have h0 :
        ((6 + ((t + 2 : ℕ) : ℚ)) - (6 + ((t + 1 : ℕ) : ℚ))) -
          ((6 + ((t + 1 : ℕ) : ℚ)) - (6 + (t : ℚ))) = 0 := by
      push_cast; ring
    rw [h0]; simp
  · intro n
    simp only [Nat.zero_add, sub_zero]
    simp
    norm_num
  · intro strength hp
    have h6 := (hp.2 6).2 (by decide)
    linarith [hp.1]
  · rintro ⟨t, _, hle⟩
    have ht : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg t
    change 6 + (t : ℚ) ≤ 5 at hle
    linarith

/-- 手给输入 `marketC 6 (fun _ => 2) 1`：沿用 `ChanTest.DynamicsCrossingWitnesses.marketC` 在 `low = 6`、
预算 `1` 下的前缀、读层器、锚核与路径，回复场取常值 `2`。 -/
def noPullMarket : DynamicsInputs := marketC 6 (fun _ => 2) 1

private theorem noPullMarket_residual (i : ℕ) :
    noPullMarket.residual (8 + i) =
      if i = 0 then 1 else if i % 2 = 0 then 0 else -4 := by
  change (priceC 6 (8 + i + 2) - priceC 6 (8 + i + 1)) -
    (priceC 6 (8 + i + 1) - priceC 6 (8 + i)) - 2 = _
  by_cases hz : i = 0
  · subst hz
    norm_num [priceC, obsC]
  · simp only [hz, ↓reduceIte]
    by_cases he : i % 2 = 0
    · simp only [priceC, show ¬ 8 + i + 2 ≤ 8 by omega, show ¬ 8 + i + 1 ≤ 8 by omega,
        show ¬ 8 + i ≤ 8 by omega, show (8 + i + 2) % 2 = 0 by omega,
        show (8 + i + 1) % 2 ≠ 0 by omega, show (8 + i) % 2 = 0 by omega,
        ↓reduceIte, he]
      norm_num
    · simp only [priceC, show ¬ 8 + i + 2 ≤ 8 by omega, show ¬ 8 + i + 1 ≤ 8 by omega,
        show ¬ 8 + i ≤ 8 by omega, show (8 + i + 2) % 2 ≠ 0 by omega,
        show (8 + i + 1) % 2 = 0 by omega, show (8 + i) % 2 ≠ 0 by omega,
        ↓reduceIte, he]
      norm_num

/-- 去 `PullbackHyp` 反模型（对应 `Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback` 与 `divReturnsToCenterHyp_of_exists_exhaustion_pullback`）：在手给输入 `noPullMarket` 上，
`ConsolDivEntry`、`DivOnline` 在 `obsC` 与 `specC` 上均为 `true`，且 `LivenessHyp`、`InertiaHyp`、
`ExhaustionHyp`（预算 `noPullMarket.thrustBudget = 1`）与 `SymUnimodalBarGroupHyp [1, 2, 1]` 成立，
而对任意 `strength : ℚ` 均违反 `PullbackHyp`，
对一切 `t > noPullMarket.onset` 不满足 `noPullMarket.price t ≤ noPullMarket.anchor.hi`，
且 `¬ DivReturnsToCenterHyp noPullMarket signalC`。 -/
theorem wit_drop_pullback_full_model :
    ConsolDivEntry baseRule analyseC 0 3 obsC .up specC .strict = true ∧
    DivOnline baseRule analyseC 0 3 obsC .up specC .strict = true ∧
    LivenessHyp noPullMarket.rule noPullMarket.readStage noPullMarket.depth
      noPullMarket.livenessBound noPullMarket.price ∧
    InertiaHyp noPullMarket.price noPullMarket.accelerationCap ∧
    ExhaustionHyp noPullMarket.residual noPullMarket.side noPullMarket.onset
      noPullMarket.thrustBudget ∧
    SymUnimodalBarGroupHyp [1, 2, 1] ∧
    (∀ strength : ℚ, ¬ PullbackHyp noPullMarket.anchor noPullMarket.restore strength) ∧
    (¬ ∃ t : ℕ, noPullMarket.onset < t ∧ noPullMarket.price t ≤ noPullMarket.anchor.hi) ∧
    ¬ DivReturnsToCenterHyp noPullMarket signalC := by
  have hw := wit_consol_refutes_divReturnsToCenterHyp
  have hexh : ExhaustionHyp noPullMarket.residual .up 8 1 := by
    refine ⟨by decide, fun n => ?_⟩
    have hterm : ∀ i : ℕ, max (0 : ℚ) (noPullMarket.residual (8 + i)) = if i = 0 then 1 else 0 := by
      intro i
      rw [noPullMarket_residual i]
      by_cases hz : i = 0
      · simp [hz]
      · by_cases he : i % 2 = 0 <;> simp [hz, he]
    change (Finset.range n).sum (fun i => max (0 : ℚ) (noPullMarket.residual (8 + i))) ≤ 1
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_range]
    split <;> norm_num
  have hnopull : ∀ strength : ℚ, ¬ PullbackHyp noPullMarket.anchor noPullMarket.restore strength := by
    intro strength hp
    have h6 := (hp.2 6).2 (by decide)
    change (2 : ℚ) ≤ -strength at h6
    linarith [hp.1]
  have hnocross : ¬ ∃ t : ℕ, noPullMarket.onset < t ∧ noPullMarket.price t ≤ noPullMarket.anchor.hi := by
    rintro ⟨t, ht, hle⟩
    change 8 < t at ht
    change priceC 6 t ≤ 5 at hle
    simp only [priceC, show ¬ t ≤ 8 by omega, ↓reduceIte] at hle
    split at hle <;> norm_num at hle
  have hnotdiv : ¬ DivReturnsToCenterHyp noPullMarket signalC := by
    intro hdiv
    exact hnocross (hdiv hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.1)
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hexh,
    wit_symUnimodalBarGroupHyp_violated_and_odd_sat.2.2.2.2.1, hnopull, hnocross, hnotdiv⟩

/-- 手给几何衰减价格路径 `t ↦ (1 / 2)^t`。 -/
def halfPowPath (t : ℕ) : ℚ := (1 / 2 : ℚ) ^ t

private theorem halfPow_sum_le (n : ℕ) :
    (Finset.range n).sum (fun i => (3 / 4 : ℚ) * (1 / 2 : ℚ) ^ i) ≤ 3 / 2 := by
  have hclosed : ∀ k : ℕ,
      (Finset.range k).sum (fun i => (3 / 4 : ℚ) * (1 / 2 : ℚ) ^ i) =
        3 / 2 - (3 / 2 : ℚ) * (1 / 2 : ℚ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hclosed n]
  have hpos : (0 : ℚ) ≤ (3 / 2 : ℚ) * (1 / 2 : ℚ) ^ n := by positivity
  linarith

/-- `LinearPullbackHyp` 替代 `PullbackHyp` 推不出越沿的反例：在手给核 `[-1, 0]`、
手给回复场 `p ↦ -p` 与手给路径 `halfPowPath`（`t ↦ (1/2)^t`）上，`LinearPullbackHyp`（`κ = 1, slack = 0`）、
`InertiaHyp`（`cap = 1/4`）与方向 `.up`、起点 `0`、预算 `3/2` 的 `ExhaustionHyp` 同时成立，
而不存在 `0 < t` 使 `halfPowPath t ≤ 0`（永不越沿）。 -/
theorem wit_linear_pullback_insufficient_for_crossing :
    let anchor : Bar ℚ := ⟨-1, 0, by decide⟩
    let restore : ℚ → ℚ := fun p => -p
    LinearPullbackHyp anchor restore 1 0 ∧
    InertiaHyp halfPowPath (1 / 4) ∧
    ExhaustionHyp
      (fun t => (halfPowPath (t + 2) - halfPowPath (t + 1)) -
        (halfPowPath (t + 1) - halfPowPath t) - restore (halfPowPath (t + 1)))
      .up 0 (3 / 2) ∧
    (¬ ∃ t : ℕ, 0 < t ∧ halfPowPath t ≤ anchor.hi) := by
  dsimp only
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, ?_⟩
  · intro p
    constructor
    · intro h; change p < -1 at h; linarith
    · intro h; change 0 < p at h; linarith
  · intro t
    have hd :
        (halfPowPath (t + 2) - halfPowPath (t + 1)) - (halfPowPath (t + 1) - halfPowPath t) =
          (1 / 4 : ℚ) * (1 / 2 : ℚ) ^ t := by
      simp only [halfPowPath, pow_succ]
      ring
    rw [hd]
    have hnonneg : (0 : ℚ) ≤ (1 / 4 : ℚ) * (1 / 2 : ℚ) ^ t := by positivity
    rw [abs_of_nonneg hnonneg]
    have hpow : (1 / 2 : ℚ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · intro n
    have hr : ∀ i : ℕ,
        max (0 : ℚ)
          ((halfPowPath (0 + i + 2) - halfPowPath (0 + i + 1)) -
            (halfPowPath (0 + i + 1) - halfPowPath (0 + i)) - (-halfPowPath (0 + i + 1))) =
          (3 / 4 : ℚ) * (1 / 2 : ℚ) ^ i := by
      intro i
      have heq :
          (halfPowPath (0 + i + 2) - halfPowPath (0 + i + 1)) -
            (halfPowPath (0 + i + 1) - halfPowPath (0 + i)) - (-halfPowPath (0 + i + 1)) =
            (3 / 4 : ℚ) * (1 / 2 : ℚ) ^ i := by
        simp only [Nat.zero_add, halfPowPath, pow_succ]
        ring
      rw [heq]
      exact max_eq_right (by positivity)
    change (Finset.range n).sum _ ≤ 3 / 2
    simp_rw [hr]
    exact halfPow_sum_le n
  · rintro ⟨t, _, hle⟩
    change (1 / 2 : ℚ) ^ t ≤ 0 at hle
    have hpos : (0 : ℚ) < (1 / 2 : ℚ) ^ t := by positivity
    linarith

/-- 手给向下背驰判据（忽略传入的方向参数）：要求 `d.steps = (readerC 0 h).val.steps` 且 `DivOnline baseRule analyseC 0 3 h .down specC .strict = true`。 -/
def downOnlySignalC : DivPred := fun h d _ =>
  d.steps = (readerC 0 h).val.steps ∧ DivOnline baseRule analyseC 0 3 h .down specC .strict = true

/-- 背驰判据 `divNow` 对 `DivReturnsToCenterHyp` 真值的分离见证：在 `ChanTest.DynamicsCrossingWitnesses.consolNoBudget` 上，
取手给判据 `downOnlySignalC` 时 `DivReturnsToCenterHyp consolNoBudget downOnlySignalC` 真空成立（因该判据在 `obsC` 上为假，
蕴含前件不成立，并非发生越沿），
而换为恒真判据 `fun _ _ _ => True` 时 `¬ DivReturnsToCenterHyp consolNoBudget (fun _ _ _ => True)` 成立。 -/
theorem wit_drop_divNow_separates_divReturnsToCenterHyp :
    DivReturnsToCenterHyp consolNoBudget downOnlySignalC ∧
    ¬ DivReturnsToCenterHyp consolNoBudget (fun _ _ _ => True) := by
  have hw := wit_consol_refutes_divReturnsToCenterHyp
  have hpre : prefixOf consolNoBudget.price 9 = obsC := by
    simp [consolNoBudget, marketC, prefixOf, priceC, obsC]
  constructor
  · intro hdiv _
    exfalso
    have hf : DivOnline baseRule analyseC 0 3 (prefixOf consolNoBudget.price 9) .down specC .strict = true :=
      hdiv.2
    rw [hpre] at hf
    exact (by decide +kernel :
      DivOnline baseRule analyseC 0 3 obsC .down specC .strict = false) ▸ hf |> Bool.false_ne_true
  · intro htrue
    have hnocross : ¬ ∃ t : ℕ, consolNoBudget.onset < t ∧ consolNoBudget.price t ≤ consolNoBudget.anchor.hi :=
      wit_drop_exhaustion_counterexample.2.2.2.2.2.2.2.2
    exact hnocross (htrue trivial hw.2.2.2.2.2.2.2.1)

/-- 手给读层器：对任意层深 `k` 与任意历史均返回空段表分解 `ChanTest.Fm2556NestedAndLimitsWitnesses.emptyDecomp k`。 -/
def emptyAllReader : StageReader ℚ ruleL := fun k _ => emptyDecomp k

/-- 去 `LivenessHyp` 反例（对应 `Chan.Proofs.DivergenceLimitsBoundedTerm.liveness_accumulates_K_disjoint_steps` 与 `t3_of_liveness_and_cap_bridge`）：在第 `0` 层、
规则 `ruleL`、手给恒零路径 `x := fun _ => 0` 与手给读层器 `emptyAllReader` 上，
`StepsMonotone` 与取 `pending = True, complete = False, promoted = False` 的 `CarryCapBridge`（`K = 1`，
真空成立）均成立，而对任意 `L : ℕ` 违反 `LivenessHyp`，对任意前缀长度 `m` 不满足 `HasDisjointStepsFrom ... 0 1`，
且在 `live := (· = x)` 下对任意 `bound : ℕ` 违反 `BoundedTerminationAtDepth`。 -/
theorem wit_boundedTerm_drop_liveness :
    let x : InfPath ℚ := fun _ => 0
    StepsMonotone ruleL emptyAllReader 0 x ∧
    CarryCapBridge ruleL emptyAllReader 0 1
      (fun (_ : Unit) _ => True) (fun _ _ => False) (fun _ _ => False) ∧
    (∀ L : ℕ, ¬ LivenessHyp ruleL emptyAllReader 0 L x) ∧
    (∀ m : ℕ, ¬ HasDisjointStepsFrom (emptyAllReader 0 (prefixOf x m)).val.steps 0 1) ∧
    (∀ bound : ℕ, ¬ BoundedTerminationAtDepth ruleL emptyAllReader 0 (fun p => p = x) bound
      (fun (_ : Unit) _ => True) (fun _ _ => False) (fun _ _ => False)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ s hs
    simp [emptyAllReader, emptyDecomp] at hs
  · intro _ _ m _ _ _ hdisj
    rcases hdisj with ⟨s, hs, _, _⟩
    simp [emptyAllReader, emptyDecomp] at hs
  · intro L hlive
    obtain ⟨_, _, s, hs, _, _, _, _⟩ := hlive 0 .up
    simp [emptyAllReader, emptyDecomp] at hs
  · intro m hdisj
    rcases hdisj with ⟨s, hs, _, _⟩
    simp [emptyAllReader, emptyDecomp] at hs
  · intro bound hbt
    obtain ⟨_, _, _, hres⟩ := hbt (fun _ => 0) rfl 0 () trivial
    rcases hres with hf | ⟨_, _, hf⟩ <;> exact hf

/-- 手给单段合法分解，仅包含唯一一段 `altSegAt idx`。 -/
def singleAltStage0 (idx : ℕ) : { d : Decomposition ℚ // d.rule = ruleL ∧ d.depth = 0 } :=
  ⟨{
    depth := 0
    rule := ruleL
    steps := [altSegAt idx]
    closingDir? := fun i => [altSegAt idx][i]?.map Seg.dir
    closingAtBase := fun _ _ => rfl
    marks := [0]
    ledger := {
      validMarks := by simp
      price := fun i => DirectedEndpoints.fromSeg ([altSegAt idx][i.val])
      legal := by simp
      completed := []
      aligned := rfl
      centers := []
      chronological := by simp
      actual := by simp
      respectsCuts := by simp
      accounts := by simp
      origin := 0
      originBounded := Nat.zero_le _
    }
  }, rfl, rfl⟩

/-- 手给非单调读层器：第 `0` 层对长度 `≥ 2` 的前缀返回单段分解 `singleAltStage0 (h.length - 2)`，
对长度 `< 2` 的前缀返回空段表 `emptyDecomp 0`；第 `k + 1` 层恒返回 `emptyDecomp (k + 1)`。 -/
def latestOnlyReader : StageReader ℚ ruleL := fun k h =>
  match k with
  | 0 => if h.length < 2 then emptyDecomp 0 else singleAltStage0 (h.length - 2)
  | k + 1 => emptyDecomp (k + 1)

private theorem hasDisjoint_two_false_of_len_le_one {xs : List (Seg ℚ)}
    (hlen : xs.length ≤ 1) (n : ℕ) : ¬ HasDisjointStepsFrom xs n 2 := by
  rintro ⟨s₁, hs₁, _, s₂, hs₂, hgap, _⟩
  cases xs with
  | nil => simp at hs₁
  | cons seg rest =>
    cases rest with
    | nil =>
      have hord := s₁.source.ordered
      simp only [List.mem_singleton] at hs₁ hs₂
      subst hs₁; subst hs₂
      omega
    | cons _ _ =>
      simp at hlen

/-- 去 `StepsMonotone` 反例（对应 `Chan.Proofs.DivergenceLimitsBoundedTerm.liveness_accumulates_K_disjoint_steps` 与 `t3_of_liveness_and_cap_bridge`）：在第 `0` 层、
规则 `ruleL`、`altPath` 与手给读层器 `latestOnlyReader` 上，
`LivenessHyp`（界 `2`）与取 `pending = True, complete = False, promoted = False` 的 `CarryCapBridge`（`K = 2`，
真空成立）均成立，但违反 `StepsMonotone`，对任意前缀长度 `m` 不满足 `HasDisjointStepsFrom ... 0 2`，
且在 `live := (· = altPath)` 下对任意 `bound : ℕ` 违反 `BoundedTerminationAtDepth`。 -/
theorem wit_boundedTerm_drop_stepsMonotone :
    LivenessHyp ruleL latestOnlyReader 0 2 altPath ∧
    CarryCapBridge ruleL latestOnlyReader 0 2
      (fun (_ : Unit) _ => True) (fun _ _ => False) (fun _ _ => False) ∧
    ¬ StepsMonotone ruleL latestOnlyReader 0 altPath ∧
    (∀ m : ℕ, ¬ HasDisjointStepsFrom (latestOnlyReader 0 (prefixOf altPath m)).val.steps 0 2) ∧
    (∀ bound : ℕ, ¬ BoundedTerminationAtDepth ruleL latestOnlyReader 0 (fun p => p = altPath) bound
      (fun (_ : Unit) _ => True) (fun _ _ => False) (fun _ _ => False)) := by
  have hlen_le : ∀ (h : History ℚ), (latestOnlyReader 0 h).val.steps.length ≤ 1 := by
    intro h
    unfold latestOnlyReader
    split <;> simp [emptyDecomp, singleAltStage0]
  have hlive : LivenessHyp ruleL latestOnlyReader 0 2 altPath := by
    intro since side
    cases side with
    | up =>
      by_cases he : since % 2 = 0
      · refine ⟨since + 1, by omega, altSegAt since, ?_, ?_, ?_, ?_, ?_⟩
        · have hlen : (prefixOf altPath (since + 1 + 1)).length = since + 2 := by simp [prefixOf]
          simp [latestOnlyReader, hlen, singleAltStage0]
        · simp [altSegAt, he, Seg.ofBounds]
        · simp [altSegAt, he, Seg.ofBounds]
        · simp [altSegAt, he, Seg.ofBounds]
        · simp [altSegAt, he, Seg.ofBounds, altPath, show (since + 1) % 2 = 1 by omega]
      · refine ⟨since + 2, by omega, altSegAt (since + 1), ?_, ?_, ?_, ?_, ?_⟩
        · have hlen : (prefixOf altPath (since + 2 + 1)).length = since + 3 := by simp [prefixOf]
          have hnot : ¬ since + 3 < 2 := by omega
          simp [latestOnlyReader, hlen, hnot, singleAltStage0]
        · have h1 : (since + 1) % 2 = 0 := by omega
          simp [altSegAt, h1, Seg.ofBounds]
        · have h1 : (since + 1) % 2 = 0 := by omega
          simp [altSegAt, h1, Seg.ofBounds]
        · have h1 : (since + 1) % 2 = 0 := by omega
          simp [altSegAt, h1, Seg.ofBounds]
        · have h1 : (since + 1) % 2 = 0 := by omega
          have h2 : (since + 2) % 2 = 1 := by omega
          simp [altSegAt, h1, Seg.ofBounds, altPath, h2]
    | down =>
      by_cases he : since % 2 = 1
      · refine ⟨since + 1, by omega, altSegAt since, ?_, ?_, ?_, ?_, ?_⟩
        · have hlen : (prefixOf altPath (since + 1 + 1)).length = since + 2 := by simp [prefixOf]
          simp [latestOnlyReader, hlen, singleAltStage0]
        · have h0 : since % 2 ≠ 0 := by omega
          simp [altSegAt, h0, Seg.ofBounds]
        · have h0 : since % 2 ≠ 0 := by omega
          simp [altSegAt, h0, Seg.ofBounds]
        · have h0 : since % 2 ≠ 0 := by omega
          simp [altSegAt, h0, Seg.ofBounds]
        · have h0 : since % 2 ≠ 0 := by omega
          have h2 : (since + 1) % 2 = 0 := by omega
          simp [altSegAt, h0, Seg.ofBounds, altPath, h2]
      · refine ⟨since + 2, by omega, altSegAt (since + 1), ?_, ?_, ?_, ?_, ?_⟩
        · have hlen : (prefixOf altPath (since + 2 + 1)).length = since + 3 := by simp [prefixOf]
          have hnot : ¬ since + 3 < 2 := by omega
          simp [latestOnlyReader, hlen, hnot, singleAltStage0]
        · have h1 : (since + 1) % 2 ≠ 0 := by omega
          simp [altSegAt, h1, Seg.ofBounds]
        · have h1 : (since + 1) % 2 ≠ 0 := by omega
          simp [altSegAt, h1, Seg.ofBounds]
        · have h1 : (since + 1) % 2 ≠ 0 := by omega
          simp [altSegAt, h1, Seg.ofBounds]
        · have h1 : (since + 1) % 2 ≠ 0 := by omega
          have h2 : (since + 2) % 2 = 0 := by omega
          simp [altSegAt, h1, Seg.ofBounds, altPath, h2]
  refine ⟨hlive, ?_, ?_, ?_, ?_⟩
  · intro x n m _ _ _ hdisj
    exact False.elim (hasDisjoint_two_false_of_len_le_one (hlen_le (prefixOf x m)) n hdisj)
  · intro hmono
    have hmem2 : altSegAt 0 ∈ (latestOnlyReader 0 (prefixOf altPath 2)).val.steps := by
      simp [latestOnlyReader, prefixOf, singleAltStage0]
    have hmem3 := hmono 2 3 (by decide) (altSegAt 0) hmem2
    simp only [latestOnlyReader, prefixOf, List.length_ofFn, show ¬ 3 < 2 by decide,
      ↓reduceIte, singleAltStage0, List.mem_singleton] at hmem3
    have hfirst := congrArg (fun s : Seg ℚ => s.source.first) hmem3
    simp [altSegAt, Seg.ofBounds] at hfirst
  · intro m
    exact hasDisjoint_two_false_of_len_le_one (hlen_le (prefixOf altPath m)) 0
  · intro bound hbt
    obtain ⟨_, _, _, hres⟩ := hbt altPath rfl 0 () trivial
    rcases hres with hf | ⟨_, _, hf⟩ <;> exact hf

/-- 去 `CarryCapBridge` 反例（对应 `Chan.Proofs.DivergenceLimitsBoundedTerm.t3_of_liveness_and_cap_bridge`）：在第 `0` 层、
规则 `ruleL`、`altPath` 与 `layer0OnlyReader` 上，`LivenessHyp`（界 `2`）与 `StepsMonotone` 均成立，
而取 `pending = True, complete = False, promoted = False` 时，对 `K = 1` 违反 `CarryCapBridge`，
且在 `live := (· = altPath)` 下对任意 `bound : ℕ` 违反 `BoundedTerminationAtDepth`。 -/
theorem wit_boundedTerm_drop_carryCapBridge :
    LivenessHyp ruleL layer0OnlyReader 0 2 altPath ∧
    StepsMonotone ruleL layer0OnlyReader 0 altPath ∧
    ¬ CarryCapBridge ruleL layer0OnlyReader 0 1
      (fun (_ : Unit) _ => True) (fun _ _ => False) (fun _ _ => False) ∧
    (∀ bound : ℕ, ¬ BoundedTerminationAtDepth ruleL layer0OnlyReader 0 (fun p => p = altPath) bound
      (fun (_ : Unit) _ => True) (fun _ _ => False) (fun _ _ => False)) := by
  have hmono : StepsMonotone ruleL layer0OnlyReader 0 altPath := by
    intro t₁ t₂ hle s hs
    simp only [layer0OnlyReader, altStage0, altSteps, prefixOf, List.length_ofFn,
      List.mem_map, List.mem_range] at hs ⊢
    rcases hs with ⟨i, hi, rfl⟩
    exact ⟨i, by omega, rfl⟩
  refine ⟨altPath_live_at_layer0, hmono, ?_, ?_⟩
  · intro hcap
    have hdisj : HasDisjointStepsFrom (layer0OnlyReader 0 (prefixOf altPath 2)).val.steps 0 1 := by
      refine ⟨altSegAt 0, ?_, by simp [altSegAt, Seg.ofBounds], trivial⟩
      simp only [layer0OnlyReader, altStage0, altSteps, prefixOf, List.length_ofFn,
        List.mem_map, List.mem_range]
      exact ⟨0, by decide, rfl⟩
    rcases hcap altPath 0 2 () (by decide) trivial hdisj with hf | ⟨_, _, hf⟩ <;> exact hf
  · intro bound hbt
    obtain ⟨_, _, _, hres⟩ := hbt altPath rfl 0 () trivial
    rcases hres with hf | ⟨_, _, hf⟩ <;> exact hf

/-! ## 三、二次界紧度、越沿不落核、缺外向初速与非对称柱列反例 -/

/-- 手给抛物线价格路径 `t ↦ t - t * (t - 1) / 2`：前五项为 `0, 1, 1, 0, -2`（二阶差分恒为 `-1`）。 -/
def tightParabola (t : ℕ) : ℚ :=
  (t : ℚ) - (t : ℚ) * ((t : ℚ) - 1) / 2

/-- 二次截止时刻紧度见证：在手给核 `[-1, 0]`、手给分段常值回复场（`p < -1` 取 `1`、`0 < p` 取 `-1`、核内取 `0`）、方向 `.up`、`onset = 0`、
预算 `0` 与强度 `1` 下，手给路径 `tightParabola` 满足 `ExhaustionHyp` 与 `PullbackHyp`，
且在 `M = 2` 处满足二次截止不等式（`≤ 0`），同时 `0 < tightParabola 1`、
`0 < tightParabola 2` 且 `tightParabola 3 = 0`（在窗口右端点 `t = 0 + 1 + 2 = 3` 首次触及核沿 `0`）。 -/
theorem wit_quadratic_window_tight :
    let anchor : Bar ℚ := ⟨-1, 0, by decide⟩
    let restore : ℚ → ℚ := fun p => if p < -1 then 1 else if 0 < p then -1 else 0
    ExhaustionHyp
      (fun t => (tightParabola (t + 2) - tightParabola (t + 1)) -
        (tightParabola (t + 1) - tightParabola t) - restore (tightParabola (t + 1)))
      .up 0 0 ∧
    PullbackHyp anchor restore 1 ∧
    ((tightParabola 1 - anchor.hi) + (2 : ℚ) * ((tightParabola 1 - tightParabola 0) + 0) -
      1 * ((2 * (2 + 1) : ℕ) : ℚ) / 2 ≤ 0) ∧
    (0 < tightParabola 1 ∧ 0 < tightParabola 2 ∧ tightParabola 3 = 0) := by
  dsimp only
  refine ⟨⟨le_rfl, ?_⟩, ⟨by decide, ?_⟩, ?_, ?_⟩
  · intro n
    have hnonpos : ∀ i : ℕ,
        max (0 : ℚ)
          ((tightParabola (0 + i + 2) - tightParabola (0 + i + 1)) -
            (tightParabola (0 + i + 1) - tightParabola (0 + i)) -
            (if tightParabola (0 + i + 1) < -1 then (1 : ℚ)
              else if 0 < tightParabola (0 + i + 1) then -1 else 0)) = 0 := by
      intro i
      have hd2 :
          (tightParabola (0 + i + 2) - tightParabola (0 + i + 1)) -
            (tightParabola (0 + i + 1) - tightParabola (0 + i)) = -1 := by
        simp only [Nat.zero_add, tightParabola, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
        ring
      rw [hd2]
      split_ifs <;> norm_num
    change (Finset.range n).sum _ ≤ 0
    simp_rw [hnonpos]
    simp
  · intro p
    constructor
    · intro hp; change p < -1 at hp; simp [hp]
    · intro hp
      change 0 < p at hp
      have hnot : ¬ p < -1 := by linarith
      simp [hnot, hp]
  · simp only [tightParabola]; norm_num
  · simp only [tightParabola]; norm_num

/-- `Chan.Hypotheses` 接口上的越沿不落核见证：在 `ChanTest.DynamicsCrossingWitnesses.consolActiveAgreement` 与手给柱列 `[1, 2, 1]` 上，
`DynamicsHypBundle` 成立，离开时刻 `onset = 8` 价格严格高于核上沿 `5`，时刻 `t = 9` 满足 `price 9 ≤ 5`（越沿），
而对一切 `t > 8` 价格均不落入闭核 `[3, 5]`（表明去掉单步步长不超过核宽条件后，越沿与 `DynamicsHypBundle` 推不出落核）。 -/
theorem wit_hypotheses_cross_without_core_hit :
    DynamicsHypBundle consolActiveAgreement [1, 2, 1] ∧
    consolActiveAgreement.anchor.hi < consolActiveAgreement.price consolActiveAgreement.onset ∧
    consolActiveAgreement.price 9 ≤ consolActiveAgreement.anchor.hi ∧
    (∀ t : ℕ, consolActiveAgreement.onset < t →
      ¬ (consolActiveAgreement.anchor.lo ≤ consolActiveAgreement.price t ∧
        consolActiveAgreement.price t ≤ consolActiveAgreement.anchor.hi)) := by
  refine ⟨wit_dynamicsHypBundle_sat,
    by simp [consolActiveAgreement, marketC, priceC, obsC, anchorC]; norm_num,
    by simp [consolActiveAgreement, marketC, priceC, anchorC], ?_⟩
  intro t ht ⟨hlo, hhi⟩
  change 8 < t at ht
  change (3 : ℚ) ≤ priceC 1 t at hlo
  change priceC 1 t ≤ 5 at hhi
  simp only [priceC, show ¬ t ≤ 8 by omega, ↓reduceIte] at hlo hhi
  split at hlo
  · rename_i he
    simp only [he, ↓reduceIte] at hhi
    norm_num at hhi
  · norm_num at hlo

/-- 固定惯性帽对抗延拓缺末步速度不朝核内条件的反例：对手给前缀 `[2, 1]`（对应 `onset = 1`、末步速度 `-1 < 0`），
任何满足 `prefixOf x 2 = [2, 1]` 且满足 `InertiaHyp x 0` 的无限路径 `x` 在 `t = 2` 必有 `x 2 ≤ 0`（对上沿为 `0` 的锚核在 `t = 2` 越沿）。 -/
theorem wit_fixed_inertia_needs_outward_velocity :
    ∀ x : InfPath ℚ,
      prefixOf x 2 = [2, 1] →
      InertiaHyp x 0 →
      x 2 ≤ 0 := by
  intro x hpre hiner
  have hx0 : x 0 = 2 := by
    have h0 := congrArg (fun l : List ℚ => l[0]?) hpre
    simpa [prefixOf] using h0
  have hx1 : x 1 = 1 := by
    have h1 := congrArg (fun l : List ℚ => l[1]?) hpre
    simpa [prefixOf] using h1
  have hstep := hiner.2 0
  rw [hx0, hx1] at hstep
  have hzero : (x 2 - 1) - (1 - 2) = 0 := abs_nonpos_iff.mp hstep
  linarith

/-- 对称柱列求和恒等式去掉对称性前提的反例：手给非对称列表 `[0, 1]` 满足 `([0, 1] : List ℚ).sum ≠ 2 * halfPeakArea [0, 1]`。 -/
theorem wit_halfPeakArea_nonsym_counterexample :
    ([0, 1] : List ℚ).sum ≠ 2 * halfPeakArea [0, 1] := by
  decide +kernel

/-! ## 四、带前提定理的前提可满足性实例 -/

/-- 手给两参与者带标签市场：参与者为 `{⟨0⟩, ⟨1⟩}`，开盘价 `0`，时刻 `0` 仅参与者 `0` 以价 `0`、量 `1` 买入（`.up`），
时刻 `t ≥ 1` 仅参与者 `1` 以价 `t`、量 `1` 买入（`.up`）。 -/
def natLineMarket : TaggedMarket where
  participants := {⟨0⟩, ⟨1⟩}
  tape := fun t =>
    if t = 0 then [⟨⟨0⟩, .up, (0 : ℚ), 1⟩]
    else [⟨⟨1⟩, .up, (t : ℚ), 1⟩]
  registered := by
    intro t e he
    by_cases h0 : t = 0
    · simp only [h0, ↓reduceIte, List.mem_singleton] at he; subst he; simp
    · simp only [h0, ↓reduceIte, List.mem_singleton] at he; subst he; simp
  openingPrice := 0

/-- 本文件手给估值函数：取前缀 `pre` 末时刻成交列表中的最后一笔成交价；若 `pre` 为空或末时刻无成交，则返回 `0`（不向前追溯更早时刻）。 -/
def lastTradeValLocal (pre : List (List OrderEvent)) : ℚ :=
  ((pre.getLast?.bind List.getLast?).map OrderEvent.price).getD 0

/-- 手给换价后区间 `a = 2, b = 3` 作用在 `anchorC = [3, 5]` 上得到 `[9, 13]`。 -/
def scaledAnchorC : Bar ℚ := ⟨9, 13, by decide⟩

/-- 手给中枢 `Center ℚ`：起点下标 `0`，由三段 `mkEdge 0 9 13`、`mkEdge 1 13 9`、`mkEdge 2 9 13` 构成且无延伸段，
核为 `[9, 13]`。 -/
def scaledCenterC : Center ℚ :=
  ⟨0, mkEdge 0 9 13, mkEdge 1 13 9, mkEdge 2 9 13, [], by decide, by simp⟩

/-- 手给第 `0` 层 `baseRule` 分解：含三段 `[mkEdge 0 9 13, mkEdge 1 13 9, mkEdge 2 9 13]`、
单一中枢 `scaledCenterC`（核 `[9, 13]`）与空已完成块表。 -/
def scaledSingleCenterStage : Decomposition ℚ where
  depth := 0
  rule := baseRule
  steps := [mkEdge 0 9 13, mkEdge 1 13 9, mkEdge 2 9 13]
  marks := [0]
  ledger := {
    validMarks := by decide
    price := fun _ => Chan.Proofs.RealEndpoints.segDirectedEndpoints _
    legal := by simp
    completed := []
    aligned := rfl
    centers := [scaledCenterC]
    chronological := by decide
    actual := by
      intro z hz
      obtain rfl := List.mem_singleton.mp hz
      exact ⟨by decide, rfl⟩
    respectsCuts := by
      intro z hz j hj
      obtain rfl := List.mem_singleton.mp hz
      obtain rfl := List.mem_singleton.mp hj
      decide
    accounts := by simp
    origin := 0
    originBounded := Nat.zero_le _ }
  closingDir? := fun i => [mkEdge 0 9 13, mkEdge 1 13 9, mkEdge 2 9 13][i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl

/-- 手给常值读层器：第 `0` 层对任意历史恒返回 `scaledSingleCenterStage`，其余层 `k ≠ 0` 恒返回空段表占位分解 `plainDecomp k []`。 -/
def scaledReaderC : StageReader ℚ baseRule := fun k _ =>
  if hk : k = 0 then ⟨scaledSingleCenterStage, rfl, hk.symm⟩
  else ⟨plainDecomp k [], rfl, rfl⟩

/-- 手给 `DynamicsInputs` 实例：在 `ChanTest.DynamicsCrossingWitnesses.consolActiveAgreement` 基础上仅将 `readStage` 换为 `scaledReaderC`、
`price` 换为 `t ↦ 2 * price t + 3`、`anchor` 换为 `scaledAnchorC`，其余字段不变。 -/
def scaledActiveAgreement : DynamicsInputs :=
  { consolActiveAgreement with
    readStage := scaledReaderC
    price := fun t => 2 * consolActiveAgreement.price t + 3
    anchor := scaledAnchorC }

/-- 前提可满足性实例（第一部分）：在手给市场 `natLineMarket` 上见证轨迹 `t ↦ t` 在本文件手给估值 `lastTradeValLocal` 下同时满足 `EfficientPriceMarket` 与 `NonIdenticalTrading`，
并对照证出固定恒零估值 `fun _ => 0` 无法实现该轨迹；
同时在 `a = 2, b = 3` 与手给输入上给出 `Chan.Proofs.HypothesesBasics` 中 `livenessHyp_posAffine_iff`、
`sum_eq_two_mul_halfPeakArea_of_reverse`、
`divReturnsToCenterHyp_posAffine_iff` 与 `efficientPriceMarket_posAffine_iff` 的前提可满足性见证。 -/
theorem wit_stmts_premises_part1 :
    (∀ t : ℕ, tradePrice natLineMarket t = (t : ℚ)) ∧
    EfficientPriceMarket natLineMarket lastTradeValLocal ∧
    NonIdenticalTrading natLineMarket ∧
    (¬ ∃ m : TaggedMarket, tradePrice m = (fun t : ℕ => (t : ℚ)) ∧
      EfficientPriceMarket m (fun _ => 0)) ∧
    ((0 : ℚ) < 2) ∧
    (∀ (t : ℕ) (src : Span) (d : Dir),
      (∃ s ∈ (layer0OnlyReader 0 (prefixOf (fun i => 2 * altPath i + 3) (t + 1))).val.steps,
        s.source = src ∧ s.dir = d) ↔
      (∃ s ∈ (layer0OnlyReader 0 (prefixOf altPath (t + 1))).val.steps,
        s.source = src ∧ s.dir = d)) ∧
    (([1, 2, 1] : List ℚ) = ([1, 2, 1] : List ℚ).reverse) ∧
    (scaledActiveAgreement.price = (fun t => 2 * consolActiveAgreement.price t + 3) ∧
      scaledActiveAgreement.onset = consolActiveAgreement.onset ∧
      scaledActiveAgreement.side = consolActiveAgreement.side ∧
      scaledActiveAgreement.anchor.lo = 2 * consolActiveAgreement.anchor.lo + 3 ∧
      scaledActiveAgreement.anchor.hi = 2 * consolActiveAgreement.anchor.hi + 3 ∧
      (True ↔ signalC (prefixOf consolActiveAgreement.price 9)
        (consolActiveAgreement.readStage 0 (prefixOf consolActiveAgreement.price 9)).val .up) ∧
      ((∃ z, (scaledActiveAgreement.readStage 0 (prefixOf scaledActiveAgreement.price 9)).val.recent 0
          (scaledActiveAgreement.readStage 0 (prefixOf scaledActiveAgreement.price 9)).val.steps.length = some z ∧
          z.core = scaledActiveAgreement.anchor) ↔
        (∃ z, (consolActiveAgreement.readStage 0 (prefixOf consolActiveAgreement.price 9)).val.recent 0
          (consolActiveAgreement.readStage 0 (prefixOf consolActiveAgreement.price 9)).val.steps.length = some z ∧
          z.core = consolActiveAgreement.anchor))) ∧
    (∀ t : ℕ, (fun _ : List (List OrderEvent) => (25 : ℚ))
        (prefixOf (fun k => (asyncTwoPartyMarket.tape k).map
          (fun e => { e with price := 2 * e.price + 3 })) (t + 1)) =
      2 * (fun _ : List (List OrderEvent) => (11 : ℚ))
        (prefixOf asyncTwoPartyMarket.tape (t + 1)) + 3) := by
  have hw := wit_active_agreement
  have htp : ∀ t : ℕ, tradePrice natLineMarket t = (t : ℚ) := by
    intro t
    cases t with
    | zero => simp [tradePrice, natLineMarket]
    | succ k => simp [tradePrice, natLineMarket]
  refine ⟨htp, ?_, ?_, ?_, by decide, ?_, by decide, ?_, ?_⟩
  · intro t
    rw [htp t]
    unfold lastTradeValLocal
    have hlast : (prefixOf natLineMarket.tape (t + 1)).getLast? = some (natLineMarket.tape t) := by
      rw [List.getLast?_eq_getElem?]
      have hlen : (prefixOf natLineMarket.tape (t + 1)).length = t + 1 := by simp [prefixOf]
      rw [hlen, Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega)]
      simp only [prefixOf, List.getElem_ofFn]
    rw [hlast]
    cases t with
    | zero => simp [natLineMarket]
    | succ k => simp [natLineMarket]
  · refine ⟨0, 1, ⟨⟨0⟩, .up, 0, 1⟩, by simp [natLineMarket],
      ⟨⟨1⟩, .up, 1, 1⟩, by simp [natLineMarket], by decide, ?_⟩
    intro other hmem hpart
    simp only [natLineMarket, ↓reduceIte, List.mem_singleton] at hmem
    subst hmem
    simp at hpart
  · rintro ⟨m, htr, heff⟩
    have h1 := heff 1
    have htp1 : tradePrice m 1 = 1 := congrFun htr 1
    rw [htp1] at h1
    norm_num at h1
  · intro t src d
    simp [layer0OnlyReader, altStage0, altSteps, prefixOf]
  · refine ⟨rfl, rfl, rfl,
      by simp [scaledActiveAgreement, scaledAnchorC, consolActiveAgreement, marketC, anchorC]; norm_num,
      by simp [scaledActiveAgreement, scaledAnchorC, consolActiveAgreement, marketC, anchorC]; norm_num,
      ⟨fun _ => hw.2.2.2.2.2.2.1, fun _ => trivial⟩,
      ⟨fun _ => hw.2.2.2.2.2.2.2.1, fun _ => ?_⟩⟩
    refine ⟨scaledCenterC, ?_, rfl⟩
    change (scaledReaderC 0 (prefixOf scaledActiveAgreement.price 9)).val.recent 0
      (scaledReaderC 0 (prefixOf scaledActiveAgreement.price 9)).val.steps.length = some scaledCenterC
    simp only [scaledReaderC, ↓reduceDIte]
    decide +kernel
  · intro _
    norm_num

/-- 手给满足步长不超过核宽条件的有限步落核路径：`6, 6, 5, 5, ...`（核 `[3, 5]` 核宽 `2`）。 -/
def gentleReturnPath (t : ℕ) : ℚ :=
  if t ≤ 1 then 6 else 5

/-- 手给满足固定惯性帽外向初速条件的轨迹：`6, 7, 8, ...`（二阶差分恒为 `0`）。 -/
def outwardLinePath (t : ℕ) : ℚ := 6 + (t : ℚ)

/-- 前提可满足性实例（第二部分）：在手给路径 `gentleReturnPath`、手给前缀 `[6, 7]`、
`ChanTest.DynamicsCrossingWitnesses.consolActiveAgreement` 与手给路径 `outwardLinePath` 上，
依次给出 `Chan.Proofs.HypothesesBasics` 中 `core_hit_in_window_of_step_le_width`（`onset = 0, bound = 2`）、
`adversarial_extension_avoids_crossing`（`onset = 1`）、
`adversarial_extension_refutes_divReturnsToCenterHyp` 与 `adversarial_extension_fixed_inertia`（`onset = 1, cap = 0`）的前提可满足性见证。 -/
theorem wit_stmts_premises_part2 :
    (anchorC.hi < gentleReturnPath 0 ∧
      (∃ t : ℕ, 0 < t ∧ t ≤ 2 ∧ gentleReturnPath t ≤ anchorC.hi) ∧
      (∀ k : ℕ, 0 ≤ k → k < 2 → |gentleReturnPath (k + 1) - gentleReturnPath k| ≤ anchorC.hi - anchorC.lo)) ∧
    (([6, 7] : History ℚ).length = 1 + 1) ∧
    (signalC (prefixOf consolActiveAgreement.price 9)
        (consolActiveAgreement.readStage 0 (prefixOf consolActiveAgreement.price 9)).val .up ∧
      (∃ z, (consolActiveAgreement.readStage 0 (prefixOf consolActiveAgreement.price 9)).val.recent 0
        (consolActiveAgreement.readStage 0 (prefixOf consolActiveAgreement.price 9)).val.steps.length = some z ∧
        z.core = consolActiveAgreement.anchor)) ∧
    (1 ≤ 1 ∧ (0 : ℚ) ≤ 0 ∧
      (∀ t : ℕ, t + 2 ≤ 1 →
        |(outwardLinePath (t + 2) - outwardLinePath (t + 1)) -
          (outwardLinePath (t + 1) - outwardLinePath t)| ≤ 0) ∧
      anchorC.hi < outwardLinePath 1 ∧ 0 ≤ outwardLinePath 1 - outwardLinePath 0) := by
  have hw := wit_active_agreement
  refine ⟨⟨by decide, ⟨2, by decide, le_rfl, by decide⟩, ?_⟩, by decide,
    ⟨hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1⟩,
    ⟨le_rfl, le_rfl, ?_, ?_, ?_⟩⟩
  · intro k _ hk
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;> simp [gentleReturnPath, anchorC] <;> norm_num
  · intro t ht; omega
  · simp [outwardLinePath, anchorC]; norm_num
  · simp [outwardLinePath]

/-! ## 五、惯性假设下标准参数 `(12, 26, 9)` 首值播种 MACD 的常数闭式与去惯性反例 -/

open Chan.Proxy

/-- 标准参数 `(12, 26, 9)`、三线首值播种的 MACD 参数 `MacdParams.firstValue 12 26 9`。 -/
def stdMacdLocal : MacdParams := MacdParams.firstValue 12 26 9 (by decide)

/-- 有理数闭式等式：取 `q26 = 25/27`、`q12 = 11/13`、`q9 = 4/5` 时，
有 `q26 / (1 - q26)^2 - q12 / (1 - q12)^2 = 133`、
`q26 / (1 - q26) - q12 / (1 - q12) = 7` 以及 `133 + (q9 / (1 - q9)) * 7 = 161`（不涉及无穷级数求和本身）。 -/
theorem wit_inertia_constants_closed_form :
    (25 / 27 : ℚ) / (1 - 25 / 27) ^ 2 - (11 / 13) / (1 - 11 / 13) ^ 2 = 133 ∧
    (25 / 27 : ℚ) / (1 - 25 / 27) - (11 / 13) / (1 - 11 / 13) = 7 ∧
    (133 : ℚ) + (4 / 5) / (1 - 4 / 5) * 7 = 161 := by
  norm_num

/-- 手给价格路径：下标 `0` 至 `8` 依次取 `[0, 2000, 4001, 6003, 5995, 5987, 5979, 5971, 5963]`（前 4 点逐笔加速上冲，
随后 5 步每步跌 `8`），下标 `≥ 9` 越界时均取 `5963`。 -/
def caseFPath : InfPath ℚ := fun i =>
  [0, 2000, 4001, 6003, 5995, 5987, 5979, 5971, 5963].getD i 5963

/-- 去掉惯性假设的反例（取 `a = 1` 作为 `InertiaHyp` 的 `cap`，
参数为标准 `(12, 26, 9)` 首值播种 `stdMacdLocal`）：手给路径 `caseFPath` 对 `i < 2` 满足二阶差分绝对值不超过 `1`，
但满足 `¬ InertiaHyp caseFPath 1`（除 `i = 2` 处二阶差分为 `-2010` 外，`i = 7` 处跌势走平也有二阶差分 `8`，并非仅一处违例）；
在 `t = 3` 处满足 `caseFPath 4 ≤ caseFPath 3`、`133 * 1 < dif`、
`161 * 1 < dea` 且对一切 `u ≤ 3` 有 `0 ≤ hist`（对第三条界而言，本见证在 `t = 3` 仅能取 `s = t = 3`，
结论是在空区间 `3 < u ≤ 3` 上失效）。 -/
theorem wit_inertia_bounds_fail_without_inertia :
    (∀ i : ℕ, i < 2 →
      |(caseFPath (i + 2) - caseFPath (i + 1)) - (caseFPath (i + 1) - caseFPath i)| ≤ 1) ∧
    ¬ InertiaHyp caseFPath 1 ∧
    caseFPath 4 ≤ caseFPath 3 ∧
    133 * 1 < (macdSeq stdMacdLocal caseFPath 3).dif ∧
    161 * 1 < (macdSeq stdMacdLocal caseFPath 3).dea ∧
    (∀ u : ℕ, u ≤ 3 → 0 ≤ (macdSeq stdMacdLocal caseFPath u).hist) := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
  intro h
  have h2 := h.2 2
  revert h2
  decide +kernel

end ChanTest.HypothesesWitnesses
