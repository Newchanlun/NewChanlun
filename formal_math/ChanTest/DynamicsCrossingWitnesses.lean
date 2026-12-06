module

public import Chan.Proofs.DynamicsCrossing
public import Chan.Proofs.RealEndpoints
public import Chan.Defs.Dynamics.Divergence
public import Chan.Defs.Level.SameLevel
public import Chan.Defs.Level.NoCap
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# B-17（`Chan.Hypotheses.DivReturnsToCenterHyp`）反模型与见证模块（#2484）

本模块不导入研究命名空间。端点证书采用
`Chan.Proofs.RealEndpoints.segDirectedEndpoints`；非空真见证调用充分条件定理
`Chan.Proofs.DynamicsCrossing.divReturnsToCenterHyp_of_exists_exhaustion_pullback`。
以下四条公开见证定理针对经验假设 `Chan.Hypotheses.DivReturnsToCenterHyp`：

1. 盘整背驰反模型（`ChanTest.DynamicsCrossingWitnesses.wit_consol_refutes_divReturnsToCenterHyp`）：
   主干函数 `Chan.Defs.Dynamics.ConsolDivEntry`、`Chan.Defs.Dynamics.DivOnline` 在所给前缀上为真，
   最近枢配准、`Chan.Hypotheses.LivenessHyp`、`Chan.Hypotheses.InertiaHyp`、
   `Chan.Hypotheses.PullbackHyp`、`Chan.Hypotheses.LinearPullbackHyp`（参数 `κ = 1`、`slack = 0`）
   同时成立，而 `¬ Chan.Hypotheses.DivReturnsToCenterHyp` 对所用背驰判据成立。
2. 两中枢趋势背驰反模型（`ChanTest.DynamicsCrossingWitnesses.wit_trend_refutes_divReturnsToCenterHyp`）：
   主干函数 `Chan.Defs.Dynamics.TrendDiv`、`Chan.Defs.Dynamics.DivOnline` 在所给前缀上为真，
   最近枢配准、`Chan.Hypotheses.LivenessHyp`、`Chan.Hypotheses.InertiaHyp`、
   `Chan.Hypotheses.PullbackHyp`、`Chan.Hypotheses.LinearPullbackHyp`（参数 `κ = 1`、`slack = 0`）
   同时成立，而 `¬ Chan.Hypotheses.DivReturnsToCenterHyp` 对所用背驰判据成立。
3. 非空真见证（`ChanTest.DynamicsCrossingWitnesses.wit_active_agreement`）：
   主干盘整背驰判据、最近枢配准、`Chan.Hypotheses.LivenessHyp`、`Chan.Hypotheses.InertiaHyp`、
   `Chan.Hypotheses.PullbackHyp`、`Chan.Hypotheses.ExhaustionHyp` 与
   `Chan.Hypotheses.DivReturnsToCenterHyp` 同时为真，且在具体时刻 `t = 9` 越过离开侧核沿。
4. 已越沿而无有限预算见证（`ChanTest.DynamicsCrossingWitnesses.wit_crossed_without_budget`）：
   主干盘整背驰判据、最近枢配准、`Chan.Hypotheses.LivenessHyp`、`Chan.Hypotheses.InertiaHyp`、
   `Chan.Hypotheses.PullbackHyp`、`Chan.Hypotheses.LinearPullbackHyp`（参数 `κ = 1`、`slack = 0`）
   与 `Chan.Hypotheses.DivReturnsToCenterHyp` 同时为真（且在具体时刻 `t = 9` 越过离开侧核沿），
   而对任意有理数预算均不满足 `Chan.Hypotheses.ExhaustionHyp`。

说明：本模块的读层器（`ChanTest.DynamicsCrossingWitnesses.readerC`、
`ChanTest.DynamicsCrossingWitnesses.readerT`）与分析器（`ChanTest.DynamicsCrossingWitnesses.analyseC`、
`ChanTest.DynamicsCrossingWitnesses.analyseT`）是为给定前缀构造的；力度规格也显式选定了比较窗与锚核。
所构造的两个反模型反驳的是「主干接口上的普遍蕴含」，不是行情上的失败率。
-/

@[expose] public section

namespace ChanTest.DynamicsCrossingWitnesses

open Chan.Defs Chan.Defs.Alt Chan.Defs.Limits Chan.Defs.Order Chan.Defs.Signal
open Chan.Defs.Level Chan.Defs.Dynamics Chan.Hypotheses
open Chan.Proofs.DynamicsCrossing Chan.Proofs.RealEndpoints

/-- 背驰判据谓词缩写，与 `Chan.Hypotheses.DivReturnsToCenterHyp` 的参数类型一致。 -/
abbrev DivPred := Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop

/-- 见证构造所用的第 0 层同级别无上限块规则。 -/
abbrev baseRule : BlockRule.{0} := sameLevelRule 0 noCapRule

/-- 由下标 `i` 与起止有理价 `a`、`b` 经 `Chan.Defs.Alt.Seg.ofBounds` 构造单步段。 -/
def mkEdge (i : ℕ) (a b : ℚ) : Seg ℚ :=
  Seg.ofBounds (if a ≤ b then .up else .down)
    ⟨min a b, max a b, (min_le_left ..).trans (le_max_left ..)⟩
    ⟨i, i + 1, Nat.le_succ i⟩
    a b
    ⟨min_le_left .., le_max_left ..⟩
    ⟨min_le_right .., le_max_right ..⟩

/-- 从历史 `h` 的第 `i` 与 `i + 1` 项构造单步段。 -/
def rawSeg (h : List ℚ) (i : ℕ) : Seg ℚ :=
  mkEdge i (h[i]?.getD 0) (h[i + 1]?.getD 0)

/-- 截取历史 `h` 从下标 `j` 起至 `h.length - 2`（不含）的相邻单步段列表。 -/
def observedFrom (h : List ℚ) (j : ℕ) : List (Seg ℚ) :=
  (List.range (h.length - 2 - j)).map (fun k => rawSeg h (j + k))

private theorem mem_observedFrom (h : List ℚ) {j i : ℕ} (hj : j ≤ i) (ht : i + 2 < h.length) :
    rawSeg h i ∈ observedFrom h j := by
  apply List.mem_map.mpr
  exact ⟨i - j, List.mem_range.mpr (by omega), by congr 1; omega⟩

/-- 构造无完成块、无登记中枢的占位分解，端点证书复用 `Chan.Proofs.RealEndpoints.segDirectedEndpoints`。 -/
def plainDecomp (k : ℕ) (xs : List (Seg ℚ)) : Decomposition ℚ where
  depth := k
  rule := baseRule
  steps := xs
  marks := [0]
  ledger := ⟨by simp, fun _ => segDirectedEndpoints _, by simp, [], rfl, [], by simp, by simp,
    by simp, by simp, 0, Nat.zero_le _⟩
  closingDir? := fun i => xs[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl

section ConsolModels

/-- 盘整背驰系列见证共用的 9 点前缀历史。 -/
def obsC : List ℚ := [5, 2, 4, 1, 7, 2, 5, 3, 8]

/-- 盘整背驰系列见证的固定 7 段前缀段表与后续观测段拼接。 -/
def bookC (tail : List (Seg ℚ)) : List (Seg ℚ) :=
  mkEdge 0 5 2 :: mkEdge 1 2 4 :: mkEdge 2 4 1 :: mkEdge 3 1 7 :: mkEdge 4 7 2 ::
    mkEdge 5 2 5 :: mkEdge 6 5 3 :: tail

/-- `ChanTest.DynamicsCrossingWitnesses.bookC` 中位于已完成首块内的前中枢。 -/
def oldZC : Center ℚ :=
  ⟨0, mkEdge 0 5 2, mkEdge 1 2 4, mkEdge 2 4 1, [], by decide, by simp⟩

/-- `ChanTest.DynamicsCrossingWitnesses.bookC` 中新走势段的最近中枢，核为 `[3, 5]`。 -/
def newZC : Center ℚ :=
  ⟨4, mkEdge 4 7 2, mkEdge 5 2 5, mkEdge 6 5 3, [], by decide, by simp⟩

/-- 盘整背驰系列见证的锚定中枢核 `[3, 5]`。 -/
def anchorC : Bar ℚ := ⟨3, 5, by decide⟩

/-- `ChanTest.DynamicsCrossingWitnesses.bookC` 上下标 `[0, 3)` 的已完成块证书。 -/
def firstBlockC (tail : List (Seg ℚ)) : Finished (bookC tail) where
  first := 0
  stop := 3
  bounded := by simp [bookC]
  centers := [oldZC]
  inside := by
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨by decide, by decide, rfl⟩
  ordered := by simp
  accounted := by
    intro i _ _ _ _
    have hi : i = 0 := by omega
    rw [hi]
    decide

/-- 盘整背驰系列见证在第 0 层且前缀匹配 `ChanTest.DynamicsCrossingWitnesses.obsC` 时的分解。 -/
def stageC (tail : List (Seg ℚ)) : Decomposition ℚ where
  depth := 0
  rule := baseRule
  steps := bookC tail
  marks := [0, 3]
  ledger := {
    validMarks := by simp [bookC]
    price := fun _ => segDirectedEndpoints _
    legal := by
      intro p hp
      simp at hp
      subst p
      change ((sameLevelRule 0 noCapRule).rank 0 (bookC tail) [] 0 3).isSome = true
      have hn : ¬ 3 > (bookC tail).length := by simp [bookC]
      simp [sameLevelRule, Center.window?, hn]
      rfl
    completed := [firstBlockC tail]
    aligned := rfl
    centers := [oldZC, newZC]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨by simp [Center.stop, Center.cover, oldZC, bookC], rfl⟩
      · exact ⟨by simp [Center.stop, Center.cover, newZC, bookC], rfl⟩
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
    accounts := by intro b hb; obtain rfl := List.mem_singleton.mp hb; rfl
    origin := 3
    originBounded := by simp [bookC] }
  closingDir? := fun i => (bookC tail)[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl

/-- 为给定前缀 `ChanTest.DynamicsCrossingWitnesses.obsC` 构造的读层器。 -/
def readerC : StageReader ℚ baseRule := fun k h =>
  if hk : k = 0 ∧ h.take 9 = obsC then
    ⟨stageC (observedFrom h 7), rfl, hk.1.symm⟩
  else ⟨plainDecomp k (observedFrom h 0), rfl, rfl⟩

private theorem mem_observedC (h : List ℚ) (i : ℕ) (hi : 7 ≤ i) (ht : i + 2 < h.length) :
    rawSeg h i ∈ (readerC 0 h).val.steps := by
  unfold readerC
  split
  · change rawSeg h i ∈ bookC (observedFrom h 7)
    simp only [bookC, List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_observedFrom h hi ht)))))))
  · exact mem_observedFrom h (Nat.zero_le _) ht

/-- 绑定 `ChanTest.DynamicsCrossingWitnesses.obsC` 的第 0 层背驰观测帧。 -/
def frameC : DivFrame baseRule 0 obsC where
  stage := stageC []
  atRule := rfl
  atDepth := rfl
  observed := by intro i; change Fin 7 at i; fin_cases i <;> decide
  chronological := by decide
  opened := some 7
  boundary := by intro j hj; obtain rfl := Option.some.inj hj; exact ⟨by decide, Or.inl rfl⟩

/-- 为给定前缀 `ChanTest.DynamicsCrossingWitnesses.obsC` 构造的分析器。 -/
def analyseC : DivAnalysis baseRule := fun k h =>
  if e : k = 0 ∧ h = obsC then some (e.1 ▸ e.2 ▸ frameC) else none

/-- 盘整背驰比较规格：以第 3 至 4 步为入枢段、第 7 至 8 步为离开段，锚定核 `ChanTest.DynamicsCrossingWitnesses.anchorC`。 -/
def specC : ForceSpec :=
  ⟨⟨⟨3, 4, by decide⟩, ⟨7, 8, by decide⟩, some (⟨4, 7, by decide⟩, anchorC), by decide⟩,
   ⟨fun _ p => p⟩, .endpointDiff, .interiorOnly⟩

/-- 读主干函数 `Chan.Defs.Dynamics.DivOnline` 求值结果的盘整背驰判据谓词。 -/
def signalC : DivPred := fun h d side =>
  d.steps = (readerC 0 h).val.steps ∧ DivOnline baseRule analyseC 0 3 h side specC .strict = true

/-- 参数化价格路径：前 9 步取 `ChanTest.DynamicsCrossingWitnesses.obsC`，此后在 `7` 与 `low` 间交替。 -/
def priceC (low : ℚ) (t : ℕ) : ℚ :=
  if t ≤ 8 then obsC[t]?.getD 1 else if t % 2 = 0 then 7 else low

/-- 针对 `[3, 5]` 的强线性内向回复场，满足 `κ = 1`、`slack = 0` 的线性回复与一致正回复。 -/
def strongLinearInwardC (p : ℚ) : ℚ :=
  if p < 3 then (3 - p) + 12 else if 5 < p then -(p - 5) - 12 else 0

/-- 针对 `[3, 5]` 的常值强内向回复场（核外强度 `12`）。 -/
def inwardC (p : ℚ) : ℚ := if p < 3 then 12 else if 5 < p then -12 else 0

/-- 针对 `[3, 5]` 的非对称线性内向回复场：核下 `(3 - p) + 1`、核上 `-(p - 5) - 12`。 -/
def asymInwardC (p : ℚ) : ℚ :=
  if p < 3 then (3 - p) + 1 else if 5 < p then -(p - 5) - 12 else 0

/-- 构造盘整背驰系列见证的 `Chan.Hypotheses.DynamicsInputs` 实例。 -/
def marketC (low : ℚ) (field : ℚ → ℚ) (budget : ℚ := 1) : DynamicsInputs :=
  ⟨baseRule, readerC, 0, priceC low, 8, .up, anchorC, field, 14, budget, 1, 13⟩

/-- 见证 1（盘整背驰反模型）所用输入：离开后在 `6` 与 `7` 间振荡，始终位于核上沿 `5` 之上。 -/
abbrev consolNoBudget : DynamicsInputs := marketC 6 strongLinearInwardC 1

/-- 见证 3（非空真见证）所用输入：`t = 9` 回落到 `1 ≤ 5` 且满足预算 `1` 的推力衰竭。 -/
abbrev consolActiveAgreement : DynamicsInputs := marketC 1 inwardC 1

/-- 见证 4（已越沿而无有限预算见证）所用输入：`t = 9` 回落到 `1 ≤ 5`，但从 `t = 8` 起残余正部每步至少为 `1`。 -/
abbrev consolCrossedNoBudget : DynamicsInputs := marketC 1 asymInwardC 1

private theorem consol_signal_and_reg (low : ℚ) (r : ℚ → ℚ) (B : ℚ) :
    let s := marketC low r B
    let h := prefixOf s.price (s.onset + 1)
    let d := (s.readStage s.depth h).val
    signalC h d s.side ∧ (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = s.anchor) := by
  have h : prefixOf (priceC low) 9 = obsC := by
    simp [prefixOf, priceC, obsC]
  constructor
  · refine ⟨rfl, ?_⟩
    change DivOnline baseRule analyseC 0 3 (prefixOf (priceC low) 9) .up specC .strict = true
    rw [h]
    decide +kernel
  · refine ⟨newZC, ?_, rfl⟩
    change (readerC 0 (prefixOf (priceC low) 9)).val.recent 0
      (readerC 0 (prefixOf (priceC low) 9)).val.steps.length = some newZC
    rw [h]
    decide +kernel

private theorem marketC_live (low : ℚ) (r : ℚ → ℚ) (B : ℚ) (hlt : low < 7) :
    LivenessHyp (marketC low r B).rule (marketC low r B).readStage (marketC low r B).depth
      (marketC low r B).livenessBound (marketC low r B).price := by
  intro since side
  let j := 2 * (since / 2) + 10
  let t := j + 3
  have hj0 : j % 2 = 0 := by dsimp [j]; omega
  have htime : t ≤ since + 13 := by dsimp [t, j]; omega
  have hj1 : (j + 1) % 2 ≠ 0 := by omega
  have hj2 : (j + 2) % 2 = 0 := by omega
  have p₀ : priceC low j = 7 := by simp [priceC, show ¬ j ≤ 8 by omega, hj0]
  have p₁ : priceC low (j + 1) = low := by simp [priceC, show ¬ j + 1 ≤ 8 by omega, hj1]
  have p₂ : priceC low (j + 2) = 7 := by simp [priceC, show ¬ j + 2 ≤ 8 by omega, hj2]
  let h := prefixOf (priceC low) (t + 1)
  have mem (i : ℕ) (h₀ : 7 ≤ i) (h₁ : i + 2 ≤ t) :
      mkEdge i (priceC low i) (priceC low (i + 1)) ∈ (readerC 0 h).val.steps := by
    have len : h.length = t + 1 := List.length_ofFn
    have hm := mem_observedC h i h₀ (by omega)
    have get (k : ℕ) (hk : k < t + 1) : h[k]?.getD 0 = priceC low k := by
      rw [List.getElem?_eq_getElem (show k < h.length by omega), Option.getD_some]
      exact List.getElem_ofFn _
    simpa only [rawSeg, get i (by omega), get (i + 1) (by omega)] using hm
  cases side with
  | up =>
    refine ⟨t, htime, mkEdge (j + 1) (priceC low (j + 1)) (priceC low (j + 2)),
      mem _ (by omega) (by dsimp [t]; omega), ?_, Nat.le_of_lt (Nat.lt_succ_self _), ?_, ?_⟩
    · change since ≤ j + 1; dsimp [j]; omega
    · simp [mkEdge, Seg.ofBounds, p₁, p₂, hlt.le]
    · change priceC low (j + 1) < priceC low (j + 2); simpa only [p₁, p₂] using hlt
  | down =>
    refine ⟨t, htime, mkEdge j (priceC low j) (priceC low (j + 1)),
      mem _ (by omega) (by dsimp [t]; omega), ?_, ?_, ?_, ?_⟩
    · change since ≤ j; dsimp [j]; omega
    · change j + 1 ≤ j + 3; omega
    · simp [mkEdge, Seg.ofBounds, p₀, p₁, not_le.mpr hlt]
    · change priceC low (j + 1) < priceC low j; simpa only [p₀, p₁] using hlt

private theorem marketC_inertia (low : ℚ) (r : ℚ → ℚ) (B : ℚ) (h₁ : 1 ≤ low) (h₇ : low ≤ 7) :
    InertiaHyp (marketC low r B).price (marketC low r B).accelerationCap := by
  have bounds (t : ℕ) : 1 ≤ priceC low t ∧ priceC low t ≤ 8 := by
    by_cases ht : t ≤ 8
    · interval_cases t <;> norm_num [priceC, obsC]
    · simp only [priceC, ite_eq_right ht]
      split <;> first | decide | exact ⟨h₁, h₇.trans (by decide)⟩
  refine ⟨show (0 : ℚ) ≤ 14 by decide, ?_⟩
  intro t
  change |(priceC low (t + 2) - priceC low (t + 1)) - (priceC low (t + 1) - priceC low t)| ≤ 14
  rw [abs_le]
  obtain ⟨a, b⟩ := bounds t
  obtain ⟨d, e⟩ := bounds (t + 1)
  obtain ⟨f, g⟩ := bounds (t + 2)
  constructor <;> linarith

private theorem period_residualC (low : ℚ) (r : ℚ → ℚ) (B : ℚ) (i : ℕ) :
    (marketC low r B).residual (8 + i) =
      (if i % 2 = 0 then 2 * (7 - low) - r low else 2 * (low - 7) - r 7) +
      (if i = 0 then 1 else 0) := by
  change (priceC low (8 + i + 2) - priceC low (8 + i + 1)) -
    (priceC low (8 + i + 1) - priceC low (8 + i)) - r (priceC low (8 + i + 1)) = _
  by_cases hz : i = 0
  · subst i; norm_num [priceC, obsC]; ring
  rw [ite_eq_right hz, add_zero]
  by_cases h : i % 2 = 0
  · simp [priceC, show ¬ 8 + i + 2 ≤ 8 by omega, show ¬ 8 + i + 1 ≤ 8 by omega,
      show ¬ 8 + i ≤ 8 by omega, show (8 + i + 2) % 2 = 0 by omega,
      show (8 + i + 1) % 2 ≠ 0 by omega, show (8 + i) % 2 = 0 by omega, h]; ring
  · simp [priceC, show ¬ 8 + i + 2 ≤ 8 by omega, show ¬ 8 + i + 1 ≤ 8 by omega,
      show ¬ 8 + i ≤ 8 by omega, show (8 + i + 1) % 2 = 0 by omega,
      show (8 + i) % 2 ≠ 0 by omega, h]; ring

private theorem consol_stays_above (r : ℚ → ℚ) (B : ℚ) :
    ¬ ∃ t, (marketC 6 r B).onset < t ∧ (marketC 6 r B).price t ≤ (marketC 6 r B).anchor.hi := by
  rintro ⟨t, ht, hx⟩
  change 8 < t at ht
  change priceC 6 t ≤ 5 at hx
  simp only [priceC, ite_eq_right (show ¬ t ≤ 8 by omega)] at hx
  split at hx <;> norm_num at hx

/-- 见证 1（盘整背驰反模型，无自由变量的具体模型定理）。
在具体输入 `ChanTest.DynamicsCrossingWitnesses.consolNoBudget` 上，
主干函数 `Chan.Defs.Dynamics.ConsolDivEntry` 与 `Chan.Defs.Dynamics.DivOnline`
在前缀 `ChanTest.DynamicsCrossingWitnesses.obsC` 上均求值为 `true`，
同时满足 `Chan.Hypotheses.LivenessHyp`、`Chan.Hypotheses.InertiaHyp`、
`Chan.Hypotheses.PullbackHyp`、`Chan.Hypotheses.LinearPullbackHyp`（参数 `κ = 1`、`slack = 0`）、
`ChanTest.DynamicsCrossingWitnesses.signalC` 以及最近枢配准，
而 `¬ Chan.Hypotheses.DivReturnsToCenterHyp consolNoBudget signalC` 成立。
该反模型反驳的是「主干接口上的普遍蕴含」，不是行情上的失败率。 -/
theorem wit_consol_refutes_divReturnsToCenterHyp :
    ConsolDivEntry baseRule analyseC 0 3 obsC .up specC .strict = true ∧
    DivOnline baseRule analyseC 0 3 obsC .up specC .strict = true ∧
    LivenessHyp consolNoBudget.rule consolNoBudget.readStage consolNoBudget.depth
      consolNoBudget.livenessBound consolNoBudget.price ∧
    InertiaHyp consolNoBudget.price consolNoBudget.accelerationCap ∧
    PullbackHyp consolNoBudget.anchor consolNoBudget.restore consolNoBudget.minRestoringForce ∧
    LinearPullbackHyp consolNoBudget.anchor consolNoBudget.restore 1 0 ∧
    signalC (prefixOf consolNoBudget.price 9)
      (consolNoBudget.readStage 0 (prefixOf consolNoBudget.price 9)).val .up ∧
    (∃ z, (consolNoBudget.readStage 0 (prefixOf consolNoBudget.price 9)).val.recent 0
      (consolNoBudget.readStage 0 (prefixOf consolNoBudget.price 9)).val.steps.length = some z ∧
      z.core = consolNoBudget.anchor) ∧
    ¬ DivReturnsToCenterHyp consolNoBudget signalC := by
  have hsr := consol_signal_and_reg 6 strongLinearInwardC 1
  have hpull : PullbackHyp anchorC strongLinearInwardC 1 ∧
      LinearPullbackHyp anchorC strongLinearInwardC 1 0 := by
    refine ⟨⟨by decide, ?_⟩, ⟨by decide, by decide, ?_⟩⟩
    · intro p
      unfold strongLinearInwardC anchorC
      constructor
      · intro h; simp [h]; linarith
      · intro h; simp [h, show ¬ p < 3 by linarith]; linarith
    · intro p
      unfold strongLinearInwardC anchorC
      constructor
      · intro h; simp [h]
      · intro h; simp [h, show ¬ p < 3 by linarith]
  exact ⟨by decide +kernel, by decide +kernel, marketC_live 6 strongLinearInwardC 1 (by decide),
    marketC_inertia 6 strongLinearInwardC 1 (by decide) (by decide),
    hpull.1, hpull.2, hsr.1, hsr.2,
    fun hb => consol_stays_above strongLinearInwardC 1 (hb hsr.1 hsr.2)⟩

/-- 见证 3（非空真见证，无自由变量的具体模型定理）。
在具体输入 `ChanTest.DynamicsCrossingWitnesses.consolActiveAgreement` 上，
主干函数 `Chan.Defs.Dynamics.ConsolDivEntry`、`Chan.Defs.Dynamics.DivOnline` 在前缀
`ChanTest.DynamicsCrossingWitnesses.obsC` 上为 `true`，
同时满足 `Chan.Hypotheses.LivenessHyp`、`Chan.Hypotheses.InertiaHyp`、
`Chan.Hypotheses.PullbackHyp`、`Chan.Hypotheses.ExhaustionHyp`、
`ChanTest.DynamicsCrossingWitnesses.signalC`、最近枢配准与
`Chan.Hypotheses.DivReturnsToCenterHyp consolActiveAgreement signalC`，
并在具体时刻 `t = 9` 满足 `consolActiveAgreement.onset < 9` 与
`consolActiveAgreement.price 9 ≤ consolActiveAgreement.anchor.hi`。
该见证说明 `Chan.Hypotheses.DivReturnsToCenterHyp` 存在前件与后件同时成立的非空真实例。 -/
theorem wit_active_agreement :
    ConsolDivEntry baseRule analyseC 0 3 obsC .up specC .strict = true ∧
    DivOnline baseRule analyseC 0 3 obsC .up specC .strict = true ∧
    LivenessHyp consolActiveAgreement.rule consolActiveAgreement.readStage
      consolActiveAgreement.depth consolActiveAgreement.livenessBound consolActiveAgreement.price ∧
    InertiaHyp consolActiveAgreement.price consolActiveAgreement.accelerationCap ∧
    PullbackHyp consolActiveAgreement.anchor consolActiveAgreement.restore
      consolActiveAgreement.minRestoringForce ∧
    ExhaustionHyp consolActiveAgreement.residual consolActiveAgreement.side
      consolActiveAgreement.onset consolActiveAgreement.thrustBudget ∧
    signalC (prefixOf consolActiveAgreement.price 9)
      (consolActiveAgreement.readStage 0 (prefixOf consolActiveAgreement.price 9)).val .up ∧
    (∃ z, (consolActiveAgreement.readStage 0 (prefixOf consolActiveAgreement.price 9)).val.recent 0
      (consolActiveAgreement.readStage 0 (prefixOf consolActiveAgreement.price 9)).val.steps.length = some z ∧
      z.core = consolActiveAgreement.anchor) ∧
    DivReturnsToCenterHyp consolActiveAgreement signalC ∧
    consolActiveAgreement.onset < 9 ∧
    consolActiveAgreement.price 9 ≤ consolActiveAgreement.anchor.hi := by
  have hsr := consol_signal_and_reg 1 inwardC 1
  have hp : PullbackHyp anchorC inwardC 1 := by
    refine ⟨by decide, fun x => ⟨?_, ?_⟩⟩
    · change x < 3 → 1 ≤ inwardC x
      intro h; simp [inwardC, h]
    · change 5 < x → inwardC x ≤ -1
      intro h; simp [inwardC, h, show ¬ x < 3 by linarith]
  have he : ExhaustionHyp consolActiveAgreement.residual .up 8 1 := by
    refine ⟨by decide, fun n => ?_⟩
    have term (i : ℕ) : max (0 : ℚ) (consolActiveAgreement.residual (8 + i)) =
        if i = 0 then 1 else 0 := by
      rw [period_residualC]
      split <;> split <;> norm_num [inwardC]
    change (Finset.range n).sum (fun i => max (0 : ℚ) (consolActiveAgreement.residual (8 + i))) ≤ 1
    simp_rw [term]
    simp only [Finset.sum_ite_eq', Finset.mem_range]
    split <;> norm_num
  exact ⟨by decide +kernel, by decide +kernel, marketC_live 1 inwardC 1 (by decide),
    marketC_inertia 1 inwardC 1 (by decide) (by decide), hp, he, hsr.1, hsr.2,
    divReturnsToCenterHyp_of_exists_exhaustion_pullback consolActiveAgreement signalC ⟨1, he⟩ hp,
    by decide, by change (1 : Rat) ≤ 5; decide⟩

/-- 见证 4（已越沿而无有限预算见证，全称量化预算 `∀ b : Rat`）。
在具体输入 `ChanTest.DynamicsCrossingWitnesses.consolCrossedNoBudget` 上，
主干函数 `Chan.Defs.Dynamics.ConsolDivEntry`、`Chan.Defs.Dynamics.DivOnline` 在前缀
`ChanTest.DynamicsCrossingWitnesses.obsC` 上为 `true`，
同时满足 `Chan.Hypotheses.LivenessHyp`、`Chan.Hypotheses.InertiaHyp`、
`Chan.Hypotheses.PullbackHyp`、`Chan.Hypotheses.LinearPullbackHyp`（参数 `κ = 1`、`slack = 0`）、
`ChanTest.DynamicsCrossingWitnesses.signalC`、最近枢配准与
`Chan.Hypotheses.DivReturnsToCenterHyp consolCrossedNoBudget signalC`
（在具体时刻 `t = 9` 满足 `consolCrossedNoBudget.onset < 9` 且价为 `1 ≤ 5`），
而对任意有理数 `b : Rat` 均有 `¬ Chan.Hypotheses.ExhaustionHyp`。
该见证说明存在有限推力预算不是 `Chan.Hypotheses.DivReturnsToCenterHyp` 的必要条件。 -/
theorem wit_crossed_without_budget :
    ConsolDivEntry baseRule analyseC 0 3 obsC .up specC .strict = true ∧
    DivOnline baseRule analyseC 0 3 obsC .up specC .strict = true ∧
    LivenessHyp consolCrossedNoBudget.rule consolCrossedNoBudget.readStage
      consolCrossedNoBudget.depth consolCrossedNoBudget.livenessBound consolCrossedNoBudget.price ∧
    InertiaHyp consolCrossedNoBudget.price consolCrossedNoBudget.accelerationCap ∧
    PullbackHyp consolCrossedNoBudget.anchor consolCrossedNoBudget.restore
      consolCrossedNoBudget.minRestoringForce ∧
    LinearPullbackHyp consolCrossedNoBudget.anchor consolCrossedNoBudget.restore 1 0 ∧
    signalC (prefixOf consolCrossedNoBudget.price 9)
      (consolCrossedNoBudget.readStage 0 (prefixOf consolCrossedNoBudget.price 9)).val .up ∧
    (∃ z, (consolCrossedNoBudget.readStage 0 (prefixOf consolCrossedNoBudget.price 9)).val.recent 0
      (consolCrossedNoBudget.readStage 0 (prefixOf consolCrossedNoBudget.price 9)).val.steps.length = some z ∧
      z.core = consolCrossedNoBudget.anchor) ∧
    DivReturnsToCenterHyp consolCrossedNoBudget signalC ∧
    consolCrossedNoBudget.onset < 9 ∧
    consolCrossedNoBudget.price 9 ≤ consolCrossedNoBudget.anchor.hi ∧
    (∀ b : Rat, ¬ ExhaustionHyp consolCrossedNoBudget.residual
      consolCrossedNoBudget.side consolCrossedNoBudget.onset b) := by
  have hsr := consol_signal_and_reg 1 asymInwardC 1
  have hp : PullbackHyp anchorC asymInwardC 1 ∧ LinearPullbackHyp anchorC asymInwardC 1 0 := by
    refine ⟨⟨by decide, fun x => ⟨?_, ?_⟩⟩, ⟨by decide, by decide, fun x => ⟨?_, ?_⟩⟩⟩
    all_goals unfold asymInwardC anchorC; dsimp; intro hh
    all_goals split_ifs <;> linarith
  have hno (b : Rat) : ¬ ExhaustionHyp consolCrossedNoBudget.residual .up 8 b := by
    intro hb
    obtain ⟨n, hn⟩ := exists_nat_gt b
    have low (j : ℕ) : (1 : Rat) ≤ max 0 (consolCrossedNoBudget.residual (8 + j)) := by
      rw [period_residualC]
      split <;> split <;> norm_num [asymInwardC]
    have hs := Finset.sum_le_sum (s := Finset.range n) (fun j _ => low j)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hs
    exact hn.not_ge (hs.trans (hb.2 n))
  exact ⟨by decide +kernel, by decide +kernel, marketC_live 1 asymInwardC 1 (by decide),
    marketC_inertia 1 asymInwardC 1 (by decide) (by decide), hp.1, hp.2, hsr.1, hsr.2,
    fun _ _ => ⟨9, by decide, by change (1 : Rat) ≤ 5; decide⟩,
    by decide, by change (1 : Rat) ≤ 5; decide, hno⟩

end ConsolModels

section TrendModel

/-- 两中枢趋势背驰反模型所用的 9 点前缀历史。 -/
def obsT : List ℚ := [1, 4, 2, 3, 8, 5, 7, 6, 10]

/-- 两中枢趋势背驰反模型的固定 7 段前缀段表与后续观测段拼接。 -/
def bookT (tail : List (Seg ℚ)) : List (Seg ℚ) :=
  mkEdge 0 1 4 :: mkEdge 1 4 2 :: mkEdge 2 2 3 :: mkEdge 3 3 8 :: mkEdge 4 8 5 ::
    mkEdge 5 5 7 :: mkEdge 6 7 6 :: tail

/-- `ChanTest.DynamicsCrossingWitnesses.bookT` 中的第一中枢。 -/
def oldZT : Center ℚ :=
  ⟨0, mkEdge 0 1 4, mkEdge 1 4 2, mkEdge 2 2 3, [], by decide, by simp⟩

/-- `ChanTest.DynamicsCrossingWitnesses.bookT` 中的第二中枢，核为 `[6, 7]`，外缘严格高于第一中枢。 -/
def newZT : Center ℚ :=
  ⟨4, mkEdge 4 8 5, mkEdge 5 5 7, mkEdge 6 7 6, [], by decide, by simp⟩

/-- 两中枢趋势背驰反模型的锚定中枢核 `[6, 7]`。 -/
def anchorT : Bar ℚ := ⟨6, 7, by decide⟩

/-- 两中枢趋势背驰反模型在第 0 层且前缀匹配 `ChanTest.DynamicsCrossingWitnesses.obsT` 时的分解。 -/
def stageT (tail : List (Seg ℚ)) : Decomposition ℚ where
  depth := 0
  rule := baseRule
  steps := bookT tail
  marks := [0]
  ledger := {
    validMarks := by simp [bookT]
    price := fun _ => segDirectedEndpoints _
    legal := by simp
    completed := []
    aligned := rfl
    centers := [oldZT, newZT]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨by simp [Center.stop, Center.cover, oldZT, bookT], rfl⟩
      · exact ⟨by simp [Center.stop, Center.cover, newZT, bookT], rfl⟩
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl <;> subst j <;> decide
    accounts := by simp
    origin := 0
    originBounded := Nat.zero_le _ }
  closingDir? := fun i => (bookT tail)[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl

/-- 为给定前缀 `ChanTest.DynamicsCrossingWitnesses.obsT` 构造的读层器。 -/
def readerT : StageReader ℚ baseRule := fun k h =>
  if hk : k = 0 ∧ h.take 9 = obsT then
    ⟨stageT (observedFrom h 7), rfl, hk.1.symm⟩
  else ⟨plainDecomp k (observedFrom h 0), rfl, rfl⟩

private theorem mem_observedT (h : List ℚ) (i : ℕ) (hi : 7 ≤ i) (ht : i + 2 < h.length) :
    rawSeg h i ∈ (readerT 0 h).val.steps := by
  unfold readerT
  split
  · change rawSeg h i ∈ bookT (observedFrom h 7)
    simp only [bookT, List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_observedFrom h hi ht)))))))
  · exact mem_observedFrom h (Nat.zero_le _) ht

/-- 绑定 `ChanTest.DynamicsCrossingWitnesses.obsT` 的第 0 层背驰观测帧。 -/
def frameT : DivFrame baseRule 0 obsT where
  stage := stageT []
  atRule := rfl
  atDepth := rfl
  observed := by intro i; change Fin 7 at i; fin_cases i <;> decide
  chronological := by decide
  opened := some 7
  boundary := by intro j hj; obtain rfl := Option.some.inj hj; exact ⟨by decide, Or.inl rfl⟩

/-- 为给定前缀 `ChanTest.DynamicsCrossingWitnesses.obsT` 构造的分析器。 -/
def analyseT : DivAnalysis baseRule := fun k h =>
  if e : k = 0 ∧ h = obsT then some (e.1 ▸ e.2 ▸ frameT) else none

/-- 两中枢趋势背驰比较规格：以第 3 至 4 步为连接段 `b`、第 7 至 8 步为离开段 `c`，锚定核 `ChanTest.DynamicsCrossingWitnesses.anchorT`。 -/
def specT : ForceSpec :=
  ⟨⟨⟨3, 4, by decide⟩, ⟨7, 8, by decide⟩, some (⟨4, 7, by decide⟩, anchorT), by decide⟩,
   ⟨fun _ p => p⟩, .endpointDiff, .interiorOnly⟩

/-- 读主干函数 `Chan.Defs.Dynamics.TrendDiv` 求值结果的趋势背驰判据谓词。 -/
def signalT : DivPred := fun h d side =>
  d.steps = (readerT 0 h).val.steps ∧ TrendDiv baseRule analyseT 0 0 h side specT .strict = true

/-- 两中枢趋势背驰反模型价格路径：前 9 步取 `ChanTest.DynamicsCrossingWitnesses.obsT`，此后在 `9` 与 `8` 间交替，始终高于核上沿 `7`。 -/
def priceT (t : ℕ) : ℚ :=
  if t ≤ 8 then obsT[t]?.getD 1 else if t % 2 = 0 then 9 else 8

/-- 针对 `[6, 7]` 的强线性内向回复场，满足 `κ = 1`、`slack = 0` 的线性回复与一致正回复。 -/
def strongLinearInwardT (p : ℚ) : ℚ :=
  if p < 6 then (6 - p) + 12 else if 7 < p then -(p - 7) - 12 else 0

/-- 见证 2（两中枢趋势背驰反模型）所用 `Chan.Hypotheses.DynamicsInputs` 实例。 -/
def trendNoBudget : DynamicsInputs :=
  ⟨baseRule, readerT, 0, priceT, 8, .up, anchorT, strongLinearInwardT, 18, 1, 1, 13⟩

/-- 见证 2（两中枢趋势背驰反模型，无自由变量的具体模型定理）。
在具体输入 `ChanTest.DynamicsCrossingWitnesses.trendNoBudget` 上，
主干函数 `Chan.Defs.Dynamics.TrendDiv` 与 `Chan.Defs.Dynamics.DivOnline`
在前缀 `ChanTest.DynamicsCrossingWitnesses.obsT` 上均求值为 `true`，
同时满足 `Chan.Hypotheses.LivenessHyp`、`Chan.Hypotheses.InertiaHyp`、
`Chan.Hypotheses.PullbackHyp`、`Chan.Hypotheses.LinearPullbackHyp`（参数 `κ = 1`、`slack = 0`）、
`ChanTest.DynamicsCrossingWitnesses.signalT` 以及最近枢配准，
而 `¬ Chan.Hypotheses.DivReturnsToCenterHyp trendNoBudget signalT` 成立。
该反模型反驳的是「主干接口上的普遍蕴含」，不是行情上的失败率。 -/
theorem wit_trend_refutes_divReturnsToCenterHyp :
    TrendDiv baseRule analyseT 0 0 obsT .up specT .strict = true ∧
    DivOnline baseRule analyseT 0 0 obsT .up specT .strict = true ∧
    LivenessHyp trendNoBudget.rule trendNoBudget.readStage trendNoBudget.depth
      trendNoBudget.livenessBound trendNoBudget.price ∧
    InertiaHyp trendNoBudget.price trendNoBudget.accelerationCap ∧
    PullbackHyp trendNoBudget.anchor trendNoBudget.restore trendNoBudget.minRestoringForce ∧
    LinearPullbackHyp trendNoBudget.anchor trendNoBudget.restore 1 0 ∧
    signalT (prefixOf trendNoBudget.price 9)
      (trendNoBudget.readStage 0 (prefixOf trendNoBudget.price 9)).val .up ∧
    (∃ z, (trendNoBudget.readStage 0 (prefixOf trendNoBudget.price 9)).val.recent 0
      (trendNoBudget.readStage 0 (prefixOf trendNoBudget.price 9)).val.steps.length = some z ∧
      z.core = trendNoBudget.anchor) ∧
    ¬ DivReturnsToCenterHyp trendNoBudget signalT := by
  have hpre : prefixOf priceT 9 = obsT := by
    simp [prefixOf, priceT, obsT]
  have hsig : signalT (prefixOf trendNoBudget.price 9)
      (trendNoBudget.readStage 0 (prefixOf trendNoBudget.price 9)).val .up := by
    refine ⟨rfl, ?_⟩
    change TrendDiv baseRule analyseT 0 0 (prefixOf priceT 9) .up specT .strict = true
    rw [hpre]
    decide +kernel
  have hreg : ∃ z, (trendNoBudget.readStage 0 (prefixOf trendNoBudget.price 9)).val.recent 0
      (trendNoBudget.readStage 0 (prefixOf trendNoBudget.price 9)).val.steps.length = some z ∧
      z.core = trendNoBudget.anchor := by
    refine ⟨newZT, ?_, rfl⟩
    change (readerT 0 (prefixOf priceT 9)).val.recent 0
      (readerT 0 (prefixOf priceT 9)).val.steps.length = some newZT
    rw [hpre]
    decide +kernel
  have hlive : LivenessHyp trendNoBudget.rule trendNoBudget.readStage trendNoBudget.depth
      trendNoBudget.livenessBound trendNoBudget.price := by
    intro since side
    let j := 2 * (since / 2) + 10
    let t := j + 3
    have hj0 : j % 2 = 0 := by dsimp [j]; omega
    have htime : t ≤ since + 13 := by dsimp [t, j]; omega
    have hj1 : (j + 1) % 2 ≠ 0 := by omega
    have hj2 : (j + 2) % 2 = 0 := by omega
    have p₀ : priceT j = 9 := by simp [priceT, show ¬ j ≤ 8 by omega, hj0]
    have p₁ : priceT (j + 1) = 8 := by simp [priceT, show ¬ j + 1 ≤ 8 by omega, hj1]
    have p₂ : priceT (j + 2) = 9 := by simp [priceT, show ¬ j + 2 ≤ 8 by omega, hj2]
    let h := prefixOf priceT (t + 1)
    have mem (i : ℕ) (h₀ : 7 ≤ i) (h₁ : i + 2 ≤ t) :
        mkEdge i (priceT i) (priceT (i + 1)) ∈ (readerT 0 h).val.steps := by
      have len : h.length = t + 1 := List.length_ofFn
      have hm := mem_observedT h i h₀ (by omega)
      have get (k : ℕ) (hk : k < t + 1) : h[k]?.getD 0 = priceT k := by
        rw [List.getElem?_eq_getElem (show k < h.length by omega), Option.getD_some]
        exact List.getElem_ofFn _
      simpa only [rawSeg, get i (by omega), get (i + 1) (by omega)] using hm
    cases side with
    | up =>
      refine ⟨t, htime, mkEdge (j + 1) (priceT (j + 1)) (priceT (j + 2)),
        mem _ (by omega) (by dsimp [t]; omega), ?_, Nat.le_of_lt (Nat.lt_succ_self _), ?_, ?_⟩
      · change since ≤ j + 1; dsimp [j]; omega
      · simp [mkEdge, Seg.ofBounds, p₁, p₂]; decide
      · change priceT (j + 1) < priceT (j + 2); rw [p₁, p₂]; decide
    | down =>
      refine ⟨t, htime, mkEdge j (priceT j) (priceT (j + 1)),
        mem _ (by omega) (by dsimp [t]; omega), ?_, ?_, ?_, ?_⟩
      · change since ≤ j; dsimp [j]; omega
      · change j + 1 ≤ j + 3; omega
      · simp [mkEdge, Seg.ofBounds, p₀, p₁]; decide
      · change priceT (j + 1) < priceT j; rw [p₀, p₁]; decide
  have hiner : InertiaHyp trendNoBudget.price trendNoBudget.accelerationCap := by
    have bounds (t : ℕ) : 1 ≤ priceT t ∧ priceT t ≤ 10 := by
      by_cases ht : t ≤ 8
      · interval_cases t <;> norm_num [priceT, obsT]
      · simp only [priceT, ite_eq_right ht]
        split <;> decide
    refine ⟨show (0 : ℚ) ≤ 18 by decide, ?_⟩
    intro t
    change |(priceT (t + 2) - priceT (t + 1)) - (priceT (t + 1) - priceT t)| ≤ 18
    rw [abs_le]
    obtain ⟨a, b⟩ := bounds t
    obtain ⟨d, e⟩ := bounds (t + 1)
    obtain ⟨f, g⟩ := bounds (t + 2)
    constructor <;> linarith
  have hpull : PullbackHyp anchorT strongLinearInwardT 1 ∧
      LinearPullbackHyp anchorT strongLinearInwardT 1 0 := by
    refine ⟨⟨by decide, ?_⟩, ⟨by decide, by decide, ?_⟩⟩
    · intro p
      unfold strongLinearInwardT anchorT
      constructor
      · intro h; simp [h]; linarith
      · intro h; simp [h, show ¬ p < 6 by linarith]; linarith
    · intro p
      unfold strongLinearInwardT anchorT
      constructor
      · intro h; simp [h]
      · intro h; simp [h, show ¬ p < 6 by linarith]
  have hstay : ¬ ∃ t, trendNoBudget.onset < t ∧ trendNoBudget.price t ≤ trendNoBudget.anchor.hi := by
    rintro ⟨t, ht, hx⟩
    change 8 < t at ht
    change priceT t ≤ 7 at hx
    simp only [priceT, ite_eq_right (show ¬ t ≤ 8 by omega)] at hx
    split at hx <;> norm_num at hx
  exact ⟨by decide +kernel, by decide +kernel, hlive, hiner, hpull.1, hpull.2,
    hsig, hreg, fun hb => hstay (hb hsig hreg)⟩

end TrendModel

end ChanTest.DynamicsCrossingWitnesses
