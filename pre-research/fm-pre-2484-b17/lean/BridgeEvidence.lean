module

public import Chan.Proofs.DynamicsCrossing
public import Chan.Defs.Dynamics.Divergence
public import Chan.Defs.Level.SameLevel
public import Chan.Defs.Level.NoCap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# B-17 桥接假设候选、反模型与逻辑独立性证据

本模块为票 `#2484` 提供面向主干 `6b25a7e9c4` 的全部内核证据：
1. 三种桥接假设候选陈述（B1 固定预算、B2 存在有限预算、B3 叠加活性/惯性/一致正回复后的存在有限预算），
   及各自与 `Chan.Proofs.DynamicsCrossing` 组合推出越沿的定理。
2. 两个非退化反模型见证（盘整背驰 `consolNoBudget` 满足 `ConsolDivEntry = true`；
   两中枢趋势背驰 `trendNoBudget` 满足 `TrendDiv = true`），二者均同时满足
   `LivenessHyp`、`InertiaHyp`、`PullbackHyp`、`LinearPullbackHyp`、`divNow` 与最近枢配准，
   却对任意有限预算 `B` 违反 `ExhaustionHyp` 且永不越沿，证明 B1、B2、B3 均不可由现有定义推出。
3. 严格蕴含链 `ExhaustionHyp ⊋ B1 ⊋ B2 ⊋ B3` 的全部正向蕴含与反向分离定理，
   以及桥接假设与 `LivenessHyp`、`InertiaHyp`、`PullbackHyp`、`LinearPullbackHyp` 的两两独立性证明。
-/

@[expose] public section

namespace ChanResearch.B17Bridge

open Chan.Defs Chan.Defs.Alt Chan.Defs.Limits Chan.Defs.Order Chan.Defs.Signal
open Chan.Defs.Level Chan.Defs.Dynamics Chan.Hypotheses Chan.Proofs.DynamicsCrossing

abbrev DivPred := Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop

/-! ## 一、桥接假设三种候选陈述与组合定理 -/

/-- 候选 B1（固定预算版）：在给定 `s : DynamicsInputs` 与背驰判据 `divNow` 下，
若当下背驰成立且最近枢配准到 `s.anchor`，则残余推力在预先给定的预算 `s.thrustBudget` 下衰竭。 -/
def DivImpliesExhaustionHyp (s : DynamicsInputs) (divNow : DivPred) : Prop :=
  let h := prefixOf s.price (s.onset + 1)
  let d := (s.readStage s.depth h).val
  divNow h d s.side →
    (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = s.anchor) →
    ExhaustionHyp s.residual s.side s.onset s.thrustBudget

/-- 候选 B2（存在有限预算版）：在给定 `s : DynamicsInputs` 与背驰判据 `divNow` 下，
若当下背驰成立且最近枢配准到 `s.anchor`，则存在某个非负有限预算使残余推力衰竭成立。 -/
def DivImpliesFiniteExhaustionHyp (s : DynamicsInputs) (divNow : DivPred) : Prop :=
  let h := prefixOf s.price (s.onset + 1)
  let d := (s.readStage s.depth h).val
  divNow h d s.side →
    (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = s.anchor) →
    ∃ budget : Rat, ExhaustionHyp s.residual s.side s.onset budget

/-- 候选 B3（带活性、惯性与一致正回复的条件桥接版）：在叠加现行其余三项动力学前提的条件下，
若当下背驰成立且最近枢配准到 `s.anchor`，则存在某个有限预算使残余推力衰竭成立。 -/
def DivImpliesExhaustionUnderDynHyp (s : DynamicsInputs) (divNow : DivPred) : Prop :=
  let h := prefixOf s.price (s.onset + 1)
  let d := (s.readStage s.depth h).val
  LivenessHyp s.rule s.readStage s.depth s.livenessBound s.price →
  InertiaHyp s.price s.accelerationCap →
  PullbackHyp s.anchor s.restore s.minRestoringForce →
  divNow h d s.side →
    (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = s.anchor) →
    ∃ budget : Rat, ExhaustionHyp s.residual s.side s.onset budget

theorem exhaustion_implies_B1 (s : DynamicsInputs) (divNow : DivPred)
    (he : ExhaustionHyp s.residual s.side s.onset s.thrustBudget) :
    DivImpliesExhaustionHyp s divNow :=
  fun _ _ => he

theorem B1_implies_B2 (s : DynamicsInputs) (divNow : DivPred)
    (hb : DivImpliesExhaustionHyp s divNow) :
    DivImpliesFiniteExhaustionHyp s divNow :=
  fun hdiv hreg => ⟨s.thrustBudget, hb hdiv hreg⟩

theorem B2_implies_B3 (s : DynamicsInputs) (divNow : DivPred)
    (hb : DivImpliesFiniteExhaustionHyp s divNow) :
    DivImpliesExhaustionUnderDynHyp s divNow :=
  fun _ _ _ hdiv hreg => hb hdiv hreg

/-- 由候选 B1、一致正回复、当下背驰与最近枢配准，经越沿定理推出越沿。 -/
theorem crossing_of_B1 (s : DynamicsInputs) (divNow : DivPred)
    (hbridge : DivImpliesExhaustionHyp s divNow)
    (hp : PullbackHyp s.anchor s.restore s.minRestoringForce)
    (hdiv : divNow (prefixOf s.price (s.onset + 1))
      (s.readStage s.depth (prefixOf s.price (s.onset + 1))).val s.side)
    (hreg : ∃ z, (s.readStage s.depth (prefixOf s.price (s.onset + 1))).val.recent 0
      (s.readStage s.depth (prefixOf s.price (s.onset + 1))).val.steps.length = some z ∧
      z.core = s.anchor) :
    ∃ t, s.onset < t ∧
      match s.side with
      | .up => s.price t ≤ s.anchor.hi
      | .down => s.anchor.lo ≤ s.price t :=
  crossing_of_exhaustion_pullback s (hbridge hdiv hreg) hp

/-- 由候选 B2、一致正回复、当下背驰与最近枢配准，经越沿定理推出越沿。 -/
theorem crossing_of_B2 (s : DynamicsInputs) (divNow : DivPred)
    (hbridge : DivImpliesFiniteExhaustionHyp s divNow)
    (hp : PullbackHyp s.anchor s.restore s.minRestoringForce)
    (hdiv : divNow (prefixOf s.price (s.onset + 1))
      (s.readStage s.depth (prefixOf s.price (s.onset + 1))).val s.side)
    (hreg : ∃ z, (s.readStage s.depth (prefixOf s.price (s.onset + 1))).val.recent 0
      (s.readStage s.depth (prefixOf s.price (s.onset + 1))).val.steps.length = some z ∧
      z.core = s.anchor) :
    ∃ t, s.onset < t ∧
      match s.side with
      | .up => s.price t ≤ s.anchor.hi
      | .down => s.anchor.lo ≤ s.price t := by
  obtain ⟨budget, he⟩ := hbridge hdiv hreg
  exact crossing_of_exhaustion_pullback_budget s budget he hp

/-- 由候选 B3、活性、惯性、一致正回复、当下背驰与最近枢配准，经越沿定理推出越沿。 -/
theorem crossing_of_B3 (s : DynamicsInputs) (divNow : DivPred)
    (hbridge : DivImpliesExhaustionUnderDynHyp s divNow)
    (hl : LivenessHyp s.rule s.readStage s.depth s.livenessBound s.price)
    (hi : InertiaHyp s.price s.accelerationCap)
    (hp : PullbackHyp s.anchor s.restore s.minRestoringForce)
    (hdiv : divNow (prefixOf s.price (s.onset + 1))
      (s.readStage s.depth (prefixOf s.price (s.onset + 1))).val s.side)
    (hreg : ∃ z, (s.readStage s.depth (prefixOf s.price (s.onset + 1))).val.recent 0
      (s.readStage s.depth (prefixOf s.price (s.onset + 1))).val.steps.length = some z ∧
      z.core = s.anchor) :
    ∃ t, s.onset < t ∧
      match s.side with
      | .up => s.price t ≤ s.anchor.hi
      | .down => s.anchor.lo ≤ s.price t := by
  obtain ⟨budget, he⟩ := hbridge hl hi hp hdiv hreg
  exact crossing_of_exhaustion_pullback_budget s budget he hp

/-! ## 二、公共基础构造（适配 `6b25a7e9c4` 的 `Seg` 与 `DirectedEndpoints`） -/

abbrev baseRule : BlockRule.{0} := sameLevelRule 0 noCapRule

def mkEdge (i : ℕ) (a b : ℚ) : Seg ℚ :=
  Seg.ofBounds (if a ≤ b then .up else .down)
    ⟨min a b, max a b, (min_le_left ..).trans (le_max_left ..)⟩
    ⟨i, i + 1, Nat.le_succ i⟩
    a b
    ⟨min_le_left .., le_max_left ..⟩
    ⟨min_le_right .., le_max_right ..⟩

def mkEndpoints (s : Seg ℚ) : Endpoints s where
  entry := s.entry
  exit := s.exit
  entryInside := s.entryInside
  exitInside := s.exitInside
  bound := ⟨rfl, rfl⟩
  directed := by
    unfold Seg.priceDir?
    split_ifs with h1 h2
    · exact le_of_lt h1
    · exact le_of_lt h2
    · exact le_antisymm (not_lt.mp h2) (not_lt.mp h1)

def rawSeg (h : List ℚ) (i : ℕ) : Seg ℚ :=
  mkEdge i (h[i]?.getD 0) (h[i + 1]?.getD 0)

def observedFrom (h : List ℚ) (j : ℕ) : List (Seg ℚ) :=
  (List.range (h.length - 2 - j)).map (fun k => rawSeg h (j + k))

def plainDecomp (k : ℕ) (xs : List (Seg ℚ)) : Decomposition ℚ where
  depth := k
  rule := baseRule
  steps := xs
  marks := [0]
  ledger := ⟨by simp, fun _ => mkEndpoints _, by simp, [], rfl, [], by simp, by simp,
    by simp, by simp, 0, Nat.zero_le _⟩
  closingDir? := fun i => xs[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl

/-! ## 三、反模型 M1：严格在线盘整背驰（`ConsolDivEntry = true`）下推力衰竭不成立 -/

def obsC : List ℚ := [5, 2, 4, 1, 7, 2, 5, 3, 8]

def bookC (tail : List (Seg ℚ)) : List (Seg ℚ) :=
  mkEdge 0 5 2 :: mkEdge 1 2 4 :: mkEdge 2 4 1 :: mkEdge 3 1 7 :: mkEdge 4 7 2 ::
    mkEdge 5 2 5 :: mkEdge 6 5 3 :: tail

def oldZC : Center ℚ :=
  ⟨0, mkEdge 0 5 2, mkEdge 1 2 4, mkEdge 2 4 1, [], by decide, by simp⟩

def newZC : Center ℚ :=
  ⟨4, mkEdge 4 7 2, mkEdge 5 2 5, mkEdge 6 5 3, [], by decide, by simp⟩

def anchorC : Bar ℚ := ⟨3, 5, by decide⟩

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
    intro i _ _ h _
    have hi : i = 0 := by omega
    rw [hi]
    decide

def stageC (tail : List (Seg ℚ)) : Decomposition ℚ where
  depth := 0
  rule := baseRule
  steps := bookC tail
  marks := [0, 3]
  ledger := {
    validMarks := by simp [bookC]
    price := fun _ => mkEndpoints _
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

def readerC : StageReader ℚ baseRule := fun k h =>
  if hk : k = 0 ∧ h.take 9 = obsC then
    ⟨stageC (observedFrom h 7), rfl, hk.1.symm⟩
  else ⟨plainDecomp k (observedFrom h 0), rfl, rfl⟩

theorem mem_observedC (h : List ℚ) (i : ℕ) (hi : 7 ≤ i) (ht : i + 2 < h.length) :
    rawSeg h i ∈ (readerC 0 h).val.steps := by
  have hm (j : ℕ) (hj : j ≤ i) : rawSeg h i ∈ observedFrom h j := by
    apply List.mem_map.mpr
    exact ⟨i - j, List.mem_range.mpr (by omega), by congr 1; omega⟩
  unfold readerC
  split
  · change rawSeg h i ∈ bookC (observedFrom h 7)
    simp only [bookC, List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hm 7 hi)))))))
  · exact hm 0 (Nat.zero_le _)

def frameC : DivFrame baseRule 0 obsC where
  stage := stageC []
  atRule := rfl
  atDepth := rfl
  observed := by intro i; change Fin 7 at i; fin_cases i <;> decide
  chronological := by decide
  opened := some 7
  boundary := by intro j hj; obtain rfl := Option.some.inj hj; exact ⟨by decide, Or.inl rfl⟩

def analyseC : DivAnalysis baseRule := fun k h =>
  if e : k = 0 ∧ h = obsC then some (e.1 ▸ e.2 ▸ frameC) else none

def specC : ForceSpec :=
  ⟨⟨⟨3, 4, by decide⟩, ⟨7, 8, by decide⟩, some (⟨4, 7, by decide⟩, anchorC), by decide⟩,
   ⟨fun _ p => p⟩, .endpointDiff, .interiorOnly⟩

def signalC : DivPred := fun h d side =>
  d.steps = (readerC 0 h).val.steps ∧ DivOnline baseRule analyseC 0 3 h side specC .strict = true

def priceC (low : ℚ) (t : ℕ) : ℚ :=
  if t ≤ 8 then obsC[t]?.getD 1 else if t % 2 = 0 then 7 else low

/-- 同时满足一致正回复（强度 12）与线性回复（`κ = 1, slack = 0`）的内向回复场。 -/
def strongLinearInwardC (p : ℚ) : ℚ :=
  if p < 3 then (3 - p) + 12 else if 5 < p then -(p - 5) - 12 else 0

def inwardC (p : ℚ) : ℚ := if p < 3 then 12 else if 5 < p then -12 else 0
def wrongC (p : ℚ) : ℚ := if p = 6 then 2 else if p = 7 then -2 else inwardC p

def marketC (low : ℚ) (field : ℚ → ℚ) (budget : ℚ := 1) : DynamicsInputs :=
  ⟨baseRule, readerC, 0, priceC low, 8, .up, anchorC, field, 14, budget, 1, 13⟩

abbrev consolNoBudget : DynamicsInputs := marketC 6 strongLinearInwardC 1
abbrev consolJumpingZeroBudget : DynamicsInputs := marketC 1 inwardC 0
abbrev consolNoPull : DynamicsInputs := marketC 6 wrongC 1

theorem consol_event_online :
    ConsolDivEntry baseRule analyseC 0 3 obsC .up specC .strict = true := by decide +kernel

theorem consol_signal_and_reg (low : ℚ) (r : ℚ → ℚ) (B : ℚ) :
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

theorem marketC_live (low : ℚ) (r : ℚ → ℚ) (B : ℚ) (hlt : low < 7) :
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

theorem marketC_inertia (low : ℚ) (r : ℚ → ℚ) (B : ℚ) (h₁ : 1 ≤ low) (h₇ : low ≤ 7) :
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

theorem strongLinearInwardC_pull :
    PullbackHyp anchorC strongLinearInwardC 1 ∧ LinearPullbackHyp anchorC strongLinearInwardC 1 0 := by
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

theorem period_residualC (low : ℚ) (r : ℚ → ℚ) (B : ℚ) (i : ℕ) :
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

theorem consolNoBudget_no_finite_budget (B : ℚ) :
    ¬ ExhaustionHyp consolNoBudget.residual .up 8 B := by
  intro he
  obtain ⟨n, hn⟩ := exists_nat_gt B
  have lower (i : ℕ) : (1 : ℚ) ≤ max 0 (consolNoBudget.residual (8 + i)) := by
    rw [period_residualC]
    split <;> split <;> norm_num [strongLinearInwardC]
  have hsum := Finset.sum_le_sum (s := Finset.range n) (fun i _ => lower i)
  have hB := he.2 n
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  exact hn.not_ge (hsum.trans hB)

theorem consol_stays_above (r : ℚ → ℚ) (B : ℚ) :
    ¬ ∃ t, (marketC 6 r B).onset < t ∧ (marketC 6 r B).price t ≤ (marketC 6 r B).anchor.hi := by
  rintro ⟨t, ht, hx⟩
  change 8 < t at ht
  change priceC 6 t ≤ 5 at hx
  simp only [priceC, ite_eq_right (show ¬ t ≤ 8 by omega)] at hx
  split at hx <;> norm_num at hx

/-- 反模型 M1 核心定理：在严格在线盘整背驰、最近枢配准、活性、惯性、一致正回复与线性回复全部成立的模型
`consolNoBudget` 上，候选 B1、B2、B3 全部为假，且任何有限推力预算都不成立、价格永不越沿。 -/
theorem countermodel_consol_refutes_all_bridges :
    LivenessHyp consolNoBudget.rule consolNoBudget.readStage consolNoBudget.depth
      consolNoBudget.livenessBound consolNoBudget.price ∧
    InertiaHyp consolNoBudget.price consolNoBudget.accelerationCap ∧
    PullbackHyp consolNoBudget.anchor consolNoBudget.restore consolNoBudget.minRestoringForce ∧
    LinearPullbackHyp consolNoBudget.anchor consolNoBudget.restore 1 0 ∧
    signalC (prefixOf consolNoBudget.price 9) (consolNoBudget.readStage 0 (prefixOf consolNoBudget.price 9)).val .up ∧
    (∃ z, (consolNoBudget.readStage 0 (prefixOf consolNoBudget.price 9)).val.recent 0
      (consolNoBudget.readStage 0 (prefixOf consolNoBudget.price 9)).val.steps.length = some z ∧
      z.core = consolNoBudget.anchor) ∧
    (∀ B : ℚ, ¬ ExhaustionHyp consolNoBudget.residual .up 8 B) ∧
    (¬ ∃ t, consolNoBudget.onset < t ∧ consolNoBudget.price t ≤ consolNoBudget.anchor.hi) ∧
    ¬ DivImpliesExhaustionHyp consolNoBudget signalC ∧
    ¬ DivImpliesFiniteExhaustionHyp consolNoBudget signalC ∧
    ¬ DivImpliesExhaustionUnderDynHyp consolNoBudget signalC := by
  have hsr := consol_signal_and_reg 6 strongLinearInwardC 1
  have hlive := marketC_live 6 strongLinearInwardC 1 (by decide)
  have hiner := marketC_inertia 6 strongLinearInwardC 1 (by decide) (by decide)
  have hpull := strongLinearInwardC_pull
  refine ⟨hlive, hiner, hpull.1, hpull.2, hsr.1, hsr.2, consolNoBudget_no_finite_budget,
    consol_stays_above strongLinearInwardC 1, ?_, ?_, ?_⟩
  · intro hb; exact consolNoBudget_no_finite_budget 1 (hb hsr.1 hsr.2)
  · intro hb; obtain ⟨B, hB⟩ := hb hsr.1 hsr.2; exact consolNoBudget_no_finite_budget B hB
  · intro hb; obtain ⟨B, hB⟩ := hb hlive hiner hpull.1 hsr.1 hsr.2
    exact consolNoBudget_no_finite_budget B hB

/-! ## 四、反模型 M2：严格在线两中枢趋势背驰（`TrendDiv = true`）下推力衰竭不成立 -/

def obsT : List ℚ := [1, 4, 2, 3, 8, 5, 7, 6, 10]

def bookT (tail : List (Seg ℚ)) : List (Seg ℚ) :=
  mkEdge 0 1 4 :: mkEdge 1 4 2 :: mkEdge 2 2 3 :: mkEdge 3 3 8 :: mkEdge 4 8 5 ::
    mkEdge 5 5 7 :: mkEdge 6 7 6 :: tail

def oldZT : Center ℚ :=
  ⟨0, mkEdge 0 1 4, mkEdge 1 4 2, mkEdge 2 2 3, [], by decide, by simp⟩

def newZT : Center ℚ :=
  ⟨4, mkEdge 4 8 5, mkEdge 5 5 7, mkEdge 6 7 6, [], by decide, by simp⟩

def anchorT : Bar ℚ := ⟨6, 7, by decide⟩

def stageT (tail : List (Seg ℚ)) : Decomposition ℚ where
  depth := 0
  rule := baseRule
  steps := bookT tail
  marks := [0]
  ledger := {
    validMarks := by simp [bookT]
    price := fun _ => mkEndpoints _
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

def readerT : StageReader ℚ baseRule := fun k h =>
  if hk : k = 0 ∧ h.take 9 = obsT then
    ⟨stageT (observedFrom h 7), rfl, hk.1.symm⟩
  else ⟨plainDecomp k (observedFrom h 0), rfl, rfl⟩

theorem mem_observedT (h : List ℚ) (i : ℕ) (hi : 7 ≤ i) (ht : i + 2 < h.length) :
    rawSeg h i ∈ (readerT 0 h).val.steps := by
  have hm (j : ℕ) (hj : j ≤ i) : rawSeg h i ∈ observedFrom h j := by
    apply List.mem_map.mpr
    exact ⟨i - j, List.mem_range.mpr (by omega), by congr 1; omega⟩
  unfold readerT
  split
  · change rawSeg h i ∈ bookT (observedFrom h 7)
    simp only [bookT, List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hm 7 hi)))))))
  · exact hm 0 (Nat.zero_le _)

def frameT : DivFrame baseRule 0 obsT where
  stage := stageT []
  atRule := rfl
  atDepth := rfl
  observed := by intro i; change Fin 7 at i; fin_cases i <;> decide
  chronological := by decide
  opened := some 7
  boundary := by intro j hj; obtain rfl := Option.some.inj hj; exact ⟨by decide, Or.inl rfl⟩

def analyseT : DivAnalysis baseRule := fun k h =>
  if e : k = 0 ∧ h = obsT then some (e.1 ▸ e.2 ▸ frameT) else none

def specT : ForceSpec :=
  ⟨⟨⟨3, 4, by decide⟩, ⟨7, 8, by decide⟩, some (⟨4, 7, by decide⟩, anchorT), by decide⟩,
   ⟨fun _ p => p⟩, .endpointDiff, .interiorOnly⟩

def signalT : DivPred := fun h d side =>
  d.steps = (readerT 0 h).val.steps ∧ TrendDiv baseRule analyseT 0 0 h side specT .strict = true

def priceT (t : ℕ) : ℚ :=
  if t ≤ 8 then obsT[t]?.getD 1 else if t % 2 = 0 then 9 else 8

def strongLinearInwardT (p : ℚ) : ℚ :=
  if p < 6 then (6 - p) + 12 else if 7 < p then -(p - 7) - 12 else 0

def trendNoBudget : DynamicsInputs :=
  ⟨baseRule, readerT, 0, priceT, 8, .up, anchorT, strongLinearInwardT, 18, 1, 1, 13⟩

theorem trend_event_data :
    oldZT.core.lo = 2 ∧ oldZT.core.hi = 3 ∧
    newZT.core.lo = 6 ∧ newZT.core.hi = 7 ∧
    evalForce specT obsT .up .earlier = some 5 ∧
    evalForce specT obsT .up .later = some 4 ∧
    TrendDiv baseRule analyseT 0 0 obsT .up specT .strict = true ∧
    DivOnline baseRule analyseT 0 0 obsT .up specT .strict = true := by
  decide +kernel

theorem trend_signal_and_reg :
    let h := prefixOf trendNoBudget.price 9
    let d := (trendNoBudget.readStage 0 h).val
    signalT h d .up ∧ (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = trendNoBudget.anchor) := by
  have h : prefixOf priceT 9 = obsT := by
    simp [prefixOf, priceT, obsT]
  constructor
  · refine ⟨rfl, ?_⟩
    change TrendDiv baseRule analyseT 0 0 (prefixOf priceT 9) .up specT .strict = true
    rw [h]
    decide +kernel
  · refine ⟨newZT, ?_, rfl⟩
    change (readerT 0 (prefixOf priceT 9)).val.recent 0
      (readerT 0 (prefixOf priceT 9)).val.steps.length = some newZT
    rw [h]
    decide +kernel

theorem trendNoBudget_live :
    LivenessHyp trendNoBudget.rule trendNoBudget.readStage trendNoBudget.depth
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

theorem trendNoBudget_inertia :
    InertiaHyp trendNoBudget.price trendNoBudget.accelerationCap := by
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

theorem strongLinearInwardT_pull :
    PullbackHyp anchorT strongLinearInwardT 1 ∧ LinearPullbackHyp anchorT strongLinearInwardT 1 0 := by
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

theorem trendNoBudget_residual (i : ℕ) :
    trendNoBudget.residual (8 + i) =
      (if i % 2 = 0 then 2 - strongLinearInwardT 8 else -2 - strongLinearInwardT 9) +
      (if i = 0 then 1 else 0) := by
  change (priceT (8 + i + 2) - priceT (8 + i + 1)) -
    (priceT (8 + i + 1) - priceT (8 + i)) - strongLinearInwardT (priceT (8 + i + 1)) = _
  by_cases hz : i = 0
  · subst i; norm_num [priceT, obsT]; ring
  rw [ite_eq_right hz, add_zero]
  by_cases h : i % 2 = 0
  · simp [priceT, show ¬ 8 + i + 2 ≤ 8 by omega, show ¬ 8 + i + 1 ≤ 8 by omega,
      show ¬ 8 + i ≤ 8 by omega, show (8 + i + 2) % 2 = 0 by omega,
      show (8 + i + 1) % 2 ≠ 0 by omega, show (8 + i) % 2 = 0 by omega, h]; ring
  · simp [priceT, show ¬ 8 + i + 2 ≤ 8 by omega, show ¬ 8 + i + 1 ≤ 8 by omega,
      show ¬ 8 + i ≤ 8 by omega, show (8 + i + 1) % 2 = 0 by omega,
      show (8 + i) % 2 ≠ 0 by omega, h]; ring

theorem trendNoBudget_no_finite_budget (B : ℚ) :
    ¬ ExhaustionHyp trendNoBudget.residual .up 8 B := by
  intro he
  obtain ⟨n, hn⟩ := exists_nat_gt B
  have lower (i : ℕ) : (1 : ℚ) ≤ max 0 (trendNoBudget.residual (8 + i)) := by
    rw [trendNoBudget_residual]
    split <;> split <;> norm_num [strongLinearInwardT]
  have hsum := Finset.sum_le_sum (s := Finset.range n) (fun i _ => lower i)
  have hB := he.2 n
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  exact hn.not_ge (hsum.trans hB)

theorem trendNoBudget_stays_above :
    ¬ ∃ t, trendNoBudget.onset < t ∧ trendNoBudget.price t ≤ trendNoBudget.anchor.hi := by
  rintro ⟨t, ht, hx⟩
  change 8 < t at ht
  change priceT t ≤ 7 at hx
  simp only [priceT, ite_eq_right (show ¬ t ≤ 8 by omega)] at hx
  split at hx <;> norm_num at hx

/-- 反模型 M2 核心定理：即使把 `divNow` 收紧为主干真实的两中枢严格趋势背驰 `TrendDiv = true`，
且同时满足最近枢配准、活性、惯性、一致正回复与线性回复，候选 B1、B2、B3 仍全部为假，
对任意有限预算均不满足推力衰竭且永不越沿。 -/
theorem countermodel_trend_refutes_all_bridges :
    LivenessHyp trendNoBudget.rule trendNoBudget.readStage trendNoBudget.depth
      trendNoBudget.livenessBound trendNoBudget.price ∧
    InertiaHyp trendNoBudget.price trendNoBudget.accelerationCap ∧
    PullbackHyp trendNoBudget.anchor trendNoBudget.restore trendNoBudget.minRestoringForce ∧
    LinearPullbackHyp trendNoBudget.anchor trendNoBudget.restore 1 0 ∧
    signalT (prefixOf trendNoBudget.price 9) (trendNoBudget.readStage 0 (prefixOf trendNoBudget.price 9)).val .up ∧
    (∃ z, (trendNoBudget.readStage 0 (prefixOf trendNoBudget.price 9)).val.recent 0
      (trendNoBudget.readStage 0 (prefixOf trendNoBudget.price 9)).val.steps.length = some z ∧
      z.core = trendNoBudget.anchor) ∧
    (∀ B : ℚ, ¬ ExhaustionHyp trendNoBudget.residual .up 8 B) ∧
    (¬ ∃ t, trendNoBudget.onset < t ∧ trendNoBudget.price t ≤ trendNoBudget.anchor.hi) ∧
    ¬ DivImpliesExhaustionHyp trendNoBudget signalT ∧
    ¬ DivImpliesFiniteExhaustionHyp trendNoBudget signalT ∧
    ¬ DivImpliesExhaustionUnderDynHyp trendNoBudget signalT := by
  have hsr := trend_signal_and_reg
  have hlive := trendNoBudget_live
  have hiner := trendNoBudget_inertia
  have hpull := strongLinearInwardT_pull
  refine ⟨hlive, hiner, hpull.1, hpull.2, hsr.1, hsr.2, trendNoBudget_no_finite_budget,
    trendNoBudget_stays_above, ?_, ?_, ?_⟩
  · intro hb; exact trendNoBudget_no_finite_budget 1 (hb hsr.1 hsr.2)
  · intro hb; obtain ⟨B, hB⟩ := hb hsr.1 hsr.2; exact trendNoBudget_no_finite_budget B hB
  · intro hb; obtain ⟨B, hB⟩ := hb hlive hiner hpull.1 hsr.1 hsr.2
    exact trendNoBudget_no_finite_budget B hB

/-! ## 五、与既有动力学假设的严格分离与互不蕴含定理 -/

/-- 分离 1：B1（因而 B2、B3）不蕴含无条件 `ExhaustionHyp`（当 `divNow` 不成立时桥接假设成立，但任何有限推力预算都不成立）。 -/
theorem B1_not_implies_exhaustion :
    DivImpliesExhaustionHyp consolNoBudget (fun _ _ _ => False) ∧
    ∀ B : ℚ, ¬ ExhaustionHyp consolNoBudget.residual .up 8 B :=
  ⟨fun h _ => False.elim h, consolNoBudget_no_finite_budget⟩

theorem matched_budgetC (low : ℚ) (r : ℚ → ℚ) (B : ℚ)
    (h₁ : r low = 2 * (7 - low)) (h₂ : r 7 = 2 * (low - 7)) :
    ExhaustionHyp (marketC low r B).residual .up 8 1 := by
  refine ⟨show (0 : ℚ) ≤ 1 by decide, ?_⟩
  intro n
  have term (i : ℕ) : max (0 : ℚ) ((marketC low r B).residual (8 + i)) = if i = 0 then 1 else 0 := by
    rw [period_residualC, h₁, h₂]
    split <;> split <;> simp
  change (Finset.range n).sum (fun i => max (0 : ℚ) ((marketC low r B).residual (8 + i))) ≤ 1
  simp_rw [term]
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  split <;> norm_num

/-- 分离 2：B2 严格弱于 B1。在 `consolJumpingZeroBudget` 上实际推力总和为 1（存在有限预算 `B = 1`），
但 `s.thrustBudget = 0`，故 B2 成立而 B1 不成立。 -/
theorem B2_not_implies_B1 :
    DivImpliesFiniteExhaustionHyp consolJumpingZeroBudget signalC ∧
    ¬ DivImpliesExhaustionHyp consolJumpingZeroBudget signalC := by
  have he1 : ExhaustionHyp consolJumpingZeroBudget.residual .up 8 1 :=
    matched_budgetC 1 inwardC 0 (by decide +kernel) (by decide +kernel)
  have hsr := consol_signal_and_reg 1 inwardC 0
  refine ⟨fun _ _ => ⟨1, he1⟩, ?_⟩
  intro hb
  have h0 := (hb hsr.1 hsr.2).2 1
  have hr0 : consolJumpingZeroBudget.residual 8 = 1 := by
    rw [show (8 : ℕ) = 8 + 0 by rfl, period_residualC]
    norm_num [inwardC]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.add_zero] at h0
  change max (0 : ℚ) (consolJumpingZeroBudget.residual 8) ≤ 0 at h0
  rw [hr0] at h0
  norm_num at h0

/-- 分离 3：B3 严格弱于 B2。取回复场恒零且自时刻 8 起等加速路径 `priceAccel`，
此时 `PullbackHyp` 不成立故 B3 空真成立，但 `divNow` 与配准成立而对任何有限预算推力衰竭均不成立，故 B2 为假。 -/
def priceAccel (t : ℕ) : ℚ :=
  if t ≤ 8 then obsC[t]?.getD 1 else 8 + ((t - 8 : ℕ) : ℚ) * ((t - 8 : ℕ) : ℚ)

def accelNoPullModel : DynamicsInputs :=
  ⟨baseRule, readerC, 0, priceAccel, 8, .up, anchorC, fun _ => 0, 14, 1, 1, 13⟩

theorem B3_not_implies_B2 :
    DivImpliesExhaustionUnderDynHyp accelNoPullModel signalC ∧
    ¬ DivImpliesFiniteExhaustionHyp accelNoPullModel signalC := by
  have hpre : prefixOf priceAccel 9 = obsC := by
    simp [prefixOf, priceAccel, obsC]
  have hdiv : signalC (prefixOf accelNoPullModel.price 9)
      (accelNoPullModel.readStage 0 (prefixOf accelNoPullModel.price 9)).val .up := by
    refine ⟨rfl, ?_⟩
    change DivOnline baseRule analyseC 0 3 (prefixOf priceAccel 9) .up specC .strict = true
    rw [hpre]
    decide +kernel
  have hreg : ∃ z, (accelNoPullModel.readStage 0 (prefixOf accelNoPullModel.price 9)).val.recent 0
      (accelNoPullModel.readStage 0 (prefixOf accelNoPullModel.price 9)).val.steps.length = some z ∧
      z.core = accelNoPullModel.anchor := by
    refine ⟨newZC, ?_, rfl⟩
    change (readerC 0 (prefixOf priceAccel 9)).val.recent 0
      (readerC 0 (prefixOf priceAccel 9)).val.steps.length = some newZC
    rw [hpre]
    decide +kernel
  have hnoPull : ¬ PullbackHyp accelNoPullModel.anchor accelNoPullModel.restore
      accelNoPullModel.minRestoringForce := by
    intro hp
    have h6 := (hp.2 6).2 (by decide)
    change (0 : ℚ) ≤ -1 at h6
    norm_num at h6
  refine ⟨fun _ _ hp _ _ => False.elim (hnoPull hp), ?_⟩
  intro hb
  obtain ⟨B, hB⟩ := hb hdiv hreg
  obtain ⟨n, hn⟩ := exists_nat_gt B
  have hlow (i : ℕ) : (2 : ℚ) ≤ max 0 (accelNoPullModel.residual (8 + i)) := by
    have hres : accelNoPullModel.residual (8 + i) = if i = 0 then 2 else 2 := by
      change (priceAccel (8 + i + 2) - priceAccel (8 + i + 1)) -
        (priceAccel (8 + i + 1) - priceAccel (8 + i)) - 0 = _
      by_cases hz : i = 0
      · subst i; norm_num [priceAccel, obsC]
      · simp only [priceAccel, show ¬ 8 + i + 2 ≤ 8 by omega, show ¬ 8 + i + 1 ≤ 8 by omega,
          show ¬ 8 + i ≤ 8 by omega, ite_false, show 8 + i + 2 - 8 = i + 2 by omega,
          show 8 + i + 1 - 8 = i + 1 by omega, show 8 + i - 8 = i by omega, hz]
        push_cast
        ring
    rw [hres]
    split <;> norm_num
  have hsum := Finset.sum_le_sum (s := Finset.range n) (fun i _ => hlow i)
  have hBn : (Finset.range n).sum (fun i => max (0 : ℚ) (accelNoPullModel.residual (8 + i))) ≤ B :=
    hB.2 n
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hle : (n : ℚ) ≤ (n : ℚ) * 2 := by
    have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    linarith
  linarith

/-- 分离 4：B1（因而 B2、B3）不蕴含 `LivenessHyp`、`InertiaHyp`、`PullbackHyp` 或 `LinearPullbackHyp`。
构造满足无条件 `ExhaustionHyp`（残余恒零）的常值或平方路径模型即可逐项见证。 -/
def constZeroModel : DynamicsInputs :=
  ⟨baseRule, readerC, 0, fun _ => 0, 0, .up, anchorC, fun _ => 0, 0, 0, 1, 0⟩

def quadZeroRestModel : DynamicsInputs :=
  ⟨baseRule, readerC, 0, fun t => -((t : ℚ) * (t : ℚ) * (t : ℚ)), 0, .up, anchorC, fun _ => 0, 1, 0, 1, 0⟩

theorem B1_not_implies_liveness_pullback_linear :
    DivImpliesExhaustionHyp constZeroModel (fun _ _ _ => True) ∧
    ¬ LivenessHyp constZeroModel.rule constZeroModel.readStage constZeroModel.depth
        constZeroModel.livenessBound constZeroModel.price ∧
    ¬ PullbackHyp constZeroModel.anchor constZeroModel.restore constZeroModel.minRestoringForce ∧
    ¬ LinearPullbackHyp constZeroModel.anchor constZeroModel.restore 1 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _
    refine ⟨le_rfl, fun n => ?_⟩
    have h0 (i : ℕ) : max (0 : ℚ) (constZeroModel.residual (0 + i)) = 0 := by
      simp [DynamicsInputs.residual, constZeroModel]
    change (Finset.range n).sum (fun i => max (0 : ℚ) (constZeroModel.residual (0 + i))) ≤ 0
    simp_rw [h0]
    simp
  · intro hlive
    obtain ⟨_, _, _, _, _, _, _, hlt⟩ := hlive 0 .up
    change (0 : ℚ) < 0 at hlt
    exact lt_irrefl _ hlt
  · intro hp
    have h6 := (hp.2 6).2 (by decide)
    change (0 : ℚ) ≤ -1 at h6
    norm_num at h6
  · intro hlin
    have h6 := (hlin.2.2 6).2 (by decide)
    change (0 : ℚ) ≤ -(1 * (6 - 5)) + 0 at h6
    norm_num at h6

theorem B1_not_implies_inertia :
    DivImpliesExhaustionHyp quadZeroRestModel (fun _ _ _ => True) ∧
    ¬ InertiaHyp quadZeroRestModel.price quadZeroRestModel.accelerationCap := by
  refine ⟨?_, ?_⟩
  · intro _ _
    refine ⟨le_rfl, fun n => ?_⟩
    have h0 (i : ℕ) : max (0 : ℚ) (quadZeroRestModel.residual (0 + i)) = 0 := by
      have hres : quadZeroRestModel.residual (0 + i) = -(6 * (i : ℚ) + 6) := by
        simp only [Nat.zero_add, DynamicsInputs.residual, quadZeroRestModel]
        push_cast
        ring
      rw [hres]
      have hi : (0 : ℚ) ≤ i := Nat.cast_nonneg i
      exact max_eq_left (by linarith)
    change (Finset.range n).sum (fun i => max (0 : ℚ) (quadZeroRestModel.residual (0 + i))) ≤ 0
    simp_rw [h0]
    simp
  · intro hi
    have h0 := hi.2 0
    simp only [quadZeroRestModel] at h0
    norm_num at h0

end ChanResearch.B17Bridge
