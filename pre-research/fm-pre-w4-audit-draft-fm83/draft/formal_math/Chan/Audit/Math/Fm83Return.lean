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
# FM-83 回拉经验假设的趋势反模型

从主干测试 #2541 的趋势模型重述。局部段表和分析器根据此前缀构造，
它们不保证等于某个规范塔。保留已有测试，审计侧不导入该测试模块。
-/

@[expose] public section

namespace Chan.Audit.Math.Fm83Return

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

/-- 两中枢趋势背驰反模型所用的 9 点前缀历史。 -/
def obsT : List ℚ := [1, 4, 2, 3, 8, 5, 7, 6, 10]

/-- 两中枢趋势背驰反模型的固定 7 段前缀段表与后续观测段拼接。 -/
def bookT (tail : List (Seg ℚ)) : List (Seg ℚ) :=
  mkEdge 0 1 4 :: mkEdge 1 4 2 :: mkEdge 2 2 3 :: mkEdge 3 3 8 :: mkEdge 4 8 5 ::
    mkEdge 5 5 7 :: mkEdge 6 7 6 :: tail

/-- `bookT` 中的第一中枢。 -/
def oldZT : Center ℚ :=
  ⟨0, mkEdge 0 1 4, mkEdge 1 4 2, mkEdge 2 2 3, [], by decide, by simp⟩

/-- `bookT` 中的第二中枢，核为 `[6, 7]`，外缘严格高于第一中枢。 -/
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
theorem b17_trendNeedNotReturn :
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

end Chan.Audit.Math.Fm83Return
