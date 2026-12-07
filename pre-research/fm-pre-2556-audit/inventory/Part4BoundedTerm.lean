import Chan.Defs.Limits.Liveness
import Chan.Hypotheses.Dynamics
import Chan.Defs.Level.CarryNine
import Chan.Proofs.RealEndpoints
import Mathlib.Tactic

namespace Research2556.Part4

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Limits Chan.Hypotheses

/-! ## 第 4 处：有界终结的跨层界与「指定层有界活性 + 九段封顶 ⇒ 有界终结」 -/

universe u

/-- T1（跨层常数界，主干现行）：与 `Chan.Defs.Limits.BoundedTerminationSpec` 同体。 -/
def BoundedTerminationUniform {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (readStage : StageReader P rule)
    (live : InfPath P → Prop) (bound : Nat)
    (pending complete promoted : Id → Decomposition P → Prop) : Prop :=
  BoundedTerminationSpec rule readStage live bound pending complete promoted

/-- T2（按层给界）：界是层深的函数 `boundFn : Nat → Nat`。 -/
def BoundedTerminationPerLayer {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (readStage : StageReader P rule)
    (live : InfPath P → Prop) (boundFn : Nat → Nat)
    (pending complete promoted : Id → Decomposition P → Prop) : Prop :=
  ∀ x, live x → ∀ n depth id, pending id (readStage depth (prefixOf x n)).val →
    ∃ m, n < m ∧ m ≤ n + boundFn depth ∧
      (complete id (readStage depth (prefixOf x m)).val ∨
       ∃ higher, depth < higher ∧ promoted id (readStage higher (prefixOf x m)).val)

/-- T3（只对指定层陈述）：将 `depth` 提至规格外层，与 `LivenessHyp` 同形。 -/
def BoundedTerminationAtDepth {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (readStage : StageReader P rule)
    (depth : Nat) (live : InfPath P → Prop) (bound : Nat)
    (pending complete promoted : Id → Decomposition P → Prop) : Prop :=
  ∀ x, live x → ∀ n id, pending id (readStage depth (prefixOf x n)).val →
    ∃ m, n < m ∧ m ≤ n + bound ∧
      (complete id (readStage depth (prefixOf x m)).val ∨
       ∃ higher, depth < higher ∧ promoted id (readStage higher (prefixOf x m)).val)

/-- T1 与主干 `BoundedTerminationSpec` 逐定义相等。 -/
theorem t1_eq_main {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (readStage : StageReader P rule)
    (live : InfPath P → Prop) (bound : Nat)
    (pending complete promoted : Id → Decomposition P → Prop) :
    BoundedTerminationUniform rule readStage live bound pending complete promoted =
    BoundedTerminationSpec rule readStage live bound pending complete promoted :=
  rfl

/-! ### T1、T2、T3 之间的全称蕴含与一致域定理 -/

/-- T1 无条件蕴含 T2（常函数 `fun _ => bound`）。 -/
theorem t1_implies_t2 {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (readStage : StageReader P rule)
    (live : InfPath P → Prop) (bound : Nat)
    (pending complete promoted : Id → Decomposition P → Prop) :
    BoundedTerminationUniform rule readStage live bound pending complete promoted →
    BoundedTerminationPerLayer rule readStage live (fun _ => bound) pending complete promoted :=
  fun h x hx n depth id hp => h x hx n depth id hp

/-- T2 全称等价于对每一层 `depth` 成立 `T3 depth (boundFn depth)`。 -/
theorem t2_iff_forall_t3 {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (readStage : StageReader P rule)
    (live : InfPath P → Prop) (boundFn : Nat → Nat)
    (pending complete promoted : Id → Decomposition P → Prop) :
    BoundedTerminationPerLayer rule readStage live boundFn pending complete promoted ↔
    ∀ depth, BoundedTerminationAtDepth rule readStage depth live (boundFn depth)
      pending complete promoted := by
  constructor
  · intro h depth x hx n id hp
    exact h x hx n depth id hp
  · intro h x hx n depth id hp
    exact h depth x hx n id hp

/-- T1 全称等价于对每一层 `depth` 成立同一常数界 `bound` 的 T3。 -/
theorem t1_iff_forall_t3_const {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (readStage : StageReader P rule)
    (live : InfPath P → Prop) (bound : Nat)
    (pending complete promoted : Id → Decomposition P → Prop) :
    BoundedTerminationUniform rule readStage live bound pending complete promoted ↔
    ∀ depth, BoundedTerminationAtDepth rule readStage depth live bound
      pending complete promoted := by
  constructor
  · intro h depth x hx n id hp
    exact h x hx n depth id hp
  · intro h x hx n depth id hp
    exact h depth x hx n id hp

/-- 单层一致域定理：若 `pending` 将对象限定在单一层深 `d₀`（`dep.depth = d₀`），
则 T1（常数界 `bound`）、T2（任意满足 `boundFn d₀ = bound` 的按层界）与 T3（指定层 `d₀`）三者全称等价。 -/
theorem t1_t2_t3_equiv_on_single_depth {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (readStage : StageReader P rule)
    (d₀ bound : Nat) (boundFn : Nat → Nat) (hbf : boundFn d₀ = bound)
    (live : InfPath P → Prop)
    (pending complete promoted : Id → Decomposition P → Prop)
    (hpin : ∀ id d, pending id d → d.depth = d₀) :
    (BoundedTerminationUniform rule readStage live bound pending complete promoted ↔
      BoundedTerminationAtDepth rule readStage d₀ live bound pending complete promoted) ∧
    (BoundedTerminationPerLayer rule readStage live boundFn pending complete promoted ↔
      BoundedTerminationAtDepth rule readStage d₀ live bound pending complete promoted) := by
  constructor
  · constructor
    · intro h x hx n id hp
      exact h x hx n d₀ id hp
    · intro h x hx n depth id hp
      have hdep : depth = d₀ := by
        have h1 := hpin id (readStage depth (prefixOf x n)).val hp
        have h2 := (readStage depth (prefixOf x n)).property.2
        omega
      subst hdep
      exact h x hx n id hp
  · constructor
    · intro h x hx n id hp
      rw [← hbf]
      exact h x hx n d₀ id hp
    · intro h x hx n depth id hp
      have hdep : depth = d₀ := by
        have h1 := hpin id (readStage depth (prefixOf x n)).val hp
        have h2 := (readStage depth (prefixOf x n)).property.2
        omega
      subst hdep
      rw [hbf]
      exact h x hx n id hp

/-- 有限层上界一致域：若 `pending` 只对 `depth ≤ K` 成立，则 T2（任意 `boundFn`）可推出 T1（取有限上界 `maxBound`）。 -/
def maxUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | k + 1 => max (maxUpTo f k) (f (k + 1))

private theorem le_maxUpTo (f : Nat → Nat) : ∀ K d, d ≤ K → f d ≤ maxUpTo f K := by
  intro K
  induction K with
  | zero =>
    intro d hd
    have : d = 0 := by omega
    subst this; exact le_refl _
  | succ k ih =>
    intro d hd
    by_cases heq : d = k + 1
    · subst heq; exact le_max_right _ _
    · exact le_trans (ih d (by omega)) (le_max_left _ _)

theorem t2_implies_t1_of_bounded_depth {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (readStage : StageReader P rule)
    (K : Nat) (boundFn : Nat → Nat) (live : InfPath P → Prop)
    (pending complete promoted : Id → Decomposition P → Prop)
    (hcap : ∀ id d, pending id d → d.depth ≤ K) :
    BoundedTerminationPerLayer rule readStage live boundFn pending complete promoted →
    BoundedTerminationUniform rule readStage live (maxUpTo boundFn K) pending complete promoted := by
  intro h x hx n depth id hp
  have hle : depth ≤ K := by
    have h1 := hcap id (readStage depth (prefixOf x n)).val hp
    have h2 := (readStage depth (prefixOf x n)).property.2
    omega
  obtain ⟨m, hnm, hmb, hres⟩ := h x hx n depth id hp
  exact ⟨m, hnm, le_trans hmb (Nat.add_le_add_left (le_maxUpTo boundFn K depth hle) n), hres⟩

/-! ### 分离见证 1：几何 `3^k` 步数递增分离 T1 与 T2/T3 -/

def ruleL : BlockRule.{0} where
  rank := fun _ _ _ _ _ => none
  confirmed := fun _ _ _ _ _ => false

private def mkTrivialSeg (k : Nat) : Seg ℚ :=
  Seg.ofBounds .up ⟨0, 1, by decide⟩ ⟨k, k + 1, by omega⟩ 0 1 (by decide) (by decide)

private def emptyDecomp (depth : Nat) : {d : Decomposition ℚ // d.rule = ruleL ∧ d.depth = depth} :=
  ⟨{
    depth := depth
    rule := ruleL
    steps := []
    marks := [0]
    closingDir? := fun _ => none
    closingAtBase := fun _ _ => rfl
    ledger := {
      validMarks := by decide
      price := fun i => Fin.elim0 i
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

private def oneSegDecomp (depth : Nat) : {d : Decomposition ℚ // d.rule = ruleL ∧ d.depth = depth} :=
  ⟨{
    depth := depth
    rule := ruleL
    steps := [mkTrivialSeg 0]
    marks := [0]
    closingDir? := fun i => [mkTrivialSeg 0][i]?.map Seg.dir
    closingAtBase := fun _ _ => rfl
    ledger := {
      validMarks := by decide
      price := fun i => DirectedEndpoints.fromSeg [mkTrivialSeg 0][i.val]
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

/-- 几何分层读取器：第 `k` 层需要 `3^k` 个观测点才产出非空段表（模拟每升一级至少 3 段低一级段的倍率）。 -/
def geometricClock : StageReader ℚ ruleL := fun k h =>
  if 3 ^ k ≤ h.length then oneSegDecomp k else emptyDecomp k

def completeNonEmpty (_ : Unit) (d : Decomposition ℚ) : Prop := d.steps ≠ []

private theorem geometricClock_complete_iff (x : InfPath ℚ) (k m : Nat) :
    completeNonEmpty () (geometricClock k (prefixOf x m)).val ↔ 3 ^ k ≤ m := by
  unfold completeNonEmpty geometricClock
  have hlen : (prefixOf x m).length = m := by simp [prefixOf]
  rw [hlen]
  by_cases h : 3 ^ k ≤ m
  · simp [h, oneSegDecomp]
  · simp [h, emptyDecomp]

private theorem lt_pow_three (k : Nat) : k < 3 ^ k := by
  induction k with
  | zero => decide
  | succ n ih =>
    have h1 : 3 ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
    omega

/-- 分离见证 1（T2 与逐层 T3 成立，T1 对任意常数界 B 均不成立）：对应缠论 `3^k` 递归时间尺度。 -/
theorem wit_geometric_t2_true_t1_false :
    BoundedTerminationPerLayer ruleL geometricClock (fun _ => True) (fun k => 3 ^ k)
      (fun (_ : Unit) _ => True) completeNonEmpty (fun _ _ => False) ∧
    (∀ k, BoundedTerminationAtDepth ruleL geometricClock k (fun _ => True) (3 ^ k)
      (fun (_ : Unit) _ => True) completeNonEmpty (fun _ _ => False)) ∧
    (∀ B : Nat, ¬ BoundedTerminationUniform ruleL geometricClock (fun _ => True) B
      (fun (_ : Unit) _ => True) completeNonEmpty (fun _ _ => False)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x _ n k _ _
    refine ⟨n + 3 ^ k, ?_, le_refl _, Or.inl ?_⟩
    · have : 0 < 3 ^ k := Nat.pow_pos (by decide)
      omega
    · rw [geometricClock_complete_iff]
      omega
  · intro k x _ n _ _
    refine ⟨n + 3 ^ k, ?_, le_refl _, Or.inl ?_⟩
    · have : 0 < 3 ^ k := Nat.pow_pos (by decide)
      omega
    · rw [geometricClock_complete_iff]
      omega
  · intro B hU
    obtain ⟨m, _, hmle, hres⟩ := hU (fun _ => 0) trivial 0 B () trivial
    rcases hres with hcomp | ⟨_, _, hf⟩
    · rw [geometricClock_complete_iff] at hcomp
      have hlt : B < 3 ^ B := lt_pow_three B
      omega
    · exact hf

/-! ### 分离见证 2：单层活性（层 0）推出 T3，但不能推出任何 `boundFn` 下的 T2 -/

/-- 交替折线路径 `0, 1, 0, 1, ...`。 -/
def altPath : InfPath ℚ := fun t => if t % 2 = 0 then 0 else 1

private def altSegAt (i : Nat) : Seg ℚ :=
  if i % 2 = 0 then
    Seg.ofBounds .up ⟨0, 1, by decide⟩ ⟨i, i + 1, by omega⟩ 0 1 (by decide) (by decide)
  else
    Seg.ofBounds .down ⟨0, 1, by decide⟩ ⟨i, i + 1, by omega⟩ 1 0 (by decide) (by decide)

private def altSteps (len : Nat) : List (Seg ℚ) :=
  (List.range (len - 1)).map altSegAt

private def altStage0 (h : List ℚ) : {d : Decomposition ℚ // d.rule = ruleL ∧ d.depth = 0} :=
  ⟨{
    depth := 0
    rule := ruleL
    steps := altSteps h.length
    marks := [0]
    closingDir? := fun i => (altSteps h.length)[i]?.map Seg.dir
    closingAtBase := fun _ _ => rfl
    ledger := {
      validMarks := by simp [altSteps]
      price := fun i => DirectedEndpoints.fromSeg (altSteps h.length)[i.val]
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

/-- 仅层 0 持续产段、层 `≥ 1` 恒为空的读取器。 -/
def layer0OnlyReader : StageReader ℚ ruleL := fun k h =>
  match k with
  | 0 => altStage0 h
  | k + 1 => emptyDecomp (k + 1)

theorem altPath_live_at_layer0 :
    LivenessHyp ruleL layer0OnlyReader 0 2 altPath := by
  intro since side
  cases side with
  | up =>
    by_cases he : since % 2 = 0
    · refine ⟨since + 1, by omega, altSegAt since, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [layer0OnlyReader, altStage0, altSteps, prefixOf, List.length_ofFn, Nat.add_sub_cancel]
        exact List.mem_map.mpr ⟨since, List.mem_range.mpr (by omega), rfl⟩
      · simp [altSegAt, he, Seg.ofBounds]
      · simp [altSegAt, he, Seg.ofBounds]
      · simp [altSegAt, he, Seg.ofBounds]
      · simp [altSegAt, he, Seg.ofBounds, altPath, show (since + 1) % 2 = 1 by omega]
    · refine ⟨since + 2, by omega, altSegAt (since + 1), ?_, ?_, ?_, ?_, ?_⟩
      · simp only [layer0OnlyReader, altStage0, altSteps, prefixOf, List.length_ofFn, Nat.add_sub_cancel]
        exact List.mem_map.mpr ⟨since + 1, List.mem_range.mpr (by omega), rfl⟩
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
      · simp only [layer0OnlyReader, altStage0, altSteps, prefixOf, List.length_ofFn, Nat.add_sub_cancel]
        exact List.mem_map.mpr ⟨since, List.mem_range.mpr (by omega), rfl⟩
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
      · simp only [layer0OnlyReader, altStage0, altSteps, prefixOf, List.length_ofFn, Nat.add_sub_cancel]
        exact List.mem_map.mpr ⟨since + 1, List.mem_range.mpr (by omega), rfl⟩
      · have h1 : (since + 1) % 2 ≠ 0 := by omega
        simp [altSegAt, h1, Seg.ofBounds]
      · have h1 : (since + 1) % 2 ≠ 0 := by omega
        simp [altSegAt, h1, Seg.ofBounds]
      · have h1 : (since + 1) % 2 ≠ 0 := by omega
        simp [altSegAt, h1, Seg.ofBounds]
      · have h1 : (since + 1) % 2 ≠ 0 := by omega
        have h2 : (since + 2) % 2 = 0 := by omega
        simp [altSegAt, h1, Seg.ofBounds, altPath, h2]

/-- 分离见证 2（分离 T3 与 T2）：给定单层活性 `LivenessHyp ... 0 2`，
T3 在层 0 以界 2 成立，但对任意 `boundFn : Nat → Nat`，T2 均不成立（层 1 无活性，永不成段）。 -/
theorem wit_single_layer_liveness_t3_true_t2_false :
    BoundedTerminationAtDepth ruleL layer0OnlyReader 0
      (LivenessHyp ruleL layer0OnlyReader 0 2) 2
      (fun (_ : Unit) _ => True) completeNonEmpty (fun _ _ => False) ∧
    (∀ boundFn : Nat → Nat,
      ¬ BoundedTerminationPerLayer ruleL layer0OnlyReader
        (LivenessHyp ruleL layer0OnlyReader 0 2) boundFn
        (fun (_ : Unit) _ => True) completeNonEmpty (fun _ _ => False)) := by
  constructor
  · intro x _ n _ _
    refine ⟨n + 2, by omega, le_refl _, Or.inl ?_⟩
    simp [completeNonEmpty, layer0OnlyReader, altStage0, altSteps, prefixOf]
  · intro boundFn hT2
    obtain ⟨m, _, _, hres⟩ := hT2 altPath altPath_live_at_layer0 0 1 () trivial
    rcases hres with hcomp | ⟨_, _, hf⟩
    · simp [completeNonEmpty, layer0OnlyReader, emptyDecomp] at hcomp
    · exact hf

/-! ### 核心定理：指定层有界活性 + 单调保段 + 九段封顶桥接 ⇒ T3（以及逐层活性族 ⇒ T2） -/

/-- 接口桥接 1（前缀单调保段）：历史延拓时，先前在 `d₀` 层已出现的已完成段仍保留在后续前缀的段表中。 -/
def StepsMonotone (rule : BlockRule.{0}) (readStage : StageReader ℚ rule) (d₀ : Nat) (x : InfPath ℚ) : Prop :=
  ∀ t₁ t₂, t₁ ≤ t₂ → ∀ s ∈ (readStage d₀ (prefixOf x t₁)).val.steps,
    s ∈ (readStage d₀ (prefixOf x t₂)).val.steps

/-- 累计出现至少 `k` 个两两严格不交（`last < next.first`）且起点不早于 `n` 的已完成段。 -/
def HasDisjointStepsFrom (xs : List (Seg ℚ)) (n : Nat) : Nat → Prop
  | 0 => True
  | k + 1 => ∃ s ∈ xs, n ≤ s.source.first ∧ HasDisjointStepsFrom xs (s.source.last + 1) k

private theorem hasDisjointStepsFrom_mono_xs {xs ys : List (Seg ℚ)}
    (hsub : ∀ s ∈ xs, s ∈ ys) {n k : Nat} :
    HasDisjointStepsFrom xs n k → HasDisjointStepsFrom ys n k := by
  induction k generalizing n with
  | zero => intro _; trivial
  | succ k ih =>
    rintro ⟨s, hs, hle, hrest⟩
    exact ⟨s, hsub s hs, hle, ih hrest⟩

/-- 核心引理：在指定层 `d₀` 的有界活性（界 `L`）与单调保段下，
从任意时刻 `n` 起，在时刻 `m ≤ n + K * (L + 1)` 时，必然已累积至少 `K` 个两两严格不交、起点 `≥ n` 的已完成段！ -/
theorem liveness_accumulates_K_disjoint_steps
    (rule : BlockRule.{0}) (readStage : StageReader ℚ rule)
    (d₀ L : Nat) (x : InfPath ℚ)
    (hlive : LivenessHyp rule readStage d₀ L x)
    (hmono : StepsMonotone rule readStage d₀ x) :
    ∀ K n, ∃ m, n ≤ m ∧ m ≤ n + K * (L + 1) ∧
      HasDisjointStepsFrom (readStage d₀ (prefixOf x m)).val.steps n K := by
  intro K
  induction K with
  | zero =>
    intro n
    exact ⟨n, le_refl _, by simp, trivial⟩
  | succ k ih =>
    intro n
    obtain ⟨t, htle, s, hs_mem, hsf, hsl, _, _⟩ := hlive n .up
    have hord := s.source.ordered
    obtain ⟨m, hm1, hm2, hrest⟩ := ih (t + 1)
    refine ⟨m, by omega, ?_, ?_⟩
    · have : (k + 1) * (L + 1) = (L + 1) + k * (L + 1) := by ring
      omega
    · refine ⟨s, hmono (t + 1) m hm1 s hs_mem, hsf, ?_⟩
      -- hrest 的起点是 t + 1 ≥ s.source.last + 1，需单调放宽起点
      have hstart_mono : ∀ {a b j : Nat} {ys : List (Seg ℚ)},
          a ≤ b → HasDisjointStepsFrom ys b j → HasDisjointStepsFrom ys a j := by
        intro a b j ys hab hj
        cases j with
        | zero => trivial
        | succ j' =>
          rcases hj with ⟨s', hs', hle', hr'⟩
          exact ⟨s', hs', le_trans hab hle', hr'⟩
      exact hstart_mono (by omega) hrest

/-- 接口桥接 2（九段封顶桥接）：对未完成对象 `pending id`，一旦在 `d₀` 层新累积至少 `K` 个（对无前导搜九段封顶取 `K = 9`，
含进入段取 `K = 10`）起点 `≥ n` 的严格不交已完成段，则该对象必在 `d₀` 层完成或升级到严格更高层。 -/
def CarryCapBridge {Id : Type*} (rule : BlockRule.{0}) (readStage : StageReader ℚ rule)
    (d₀ K : Nat) (pending complete promoted : Id → Decomposition ℚ → Prop) : Prop :=
  ∀ x n m id, n < m →
    pending id (readStage d₀ (prefixOf x n)).val →
    HasDisjointStepsFrom (readStage d₀ (prefixOf x m)).val.steps n K →
    complete id (readStage d₀ (prefixOf x m)).val ∨
      ∃ higher, d₀ < higher ∧ promoted id (readStage higher (prefixOf x m)).val

/-- 主定理（T3 规格下的肯定证明）：
指定层有界活性（界 `L`） + 前缀单调保段 + `K` 段封顶桥接（`K ≥ 1`）
推出指定层 `d₀` 的有界终结 T3，显式步数界为 `K * (L + 1)`（九段封顶即 `9 * (L + 1)`）！ -/
theorem t3_of_liveness_and_cap_bridge {Id : Type*}
    (rule : BlockRule.{0}) (readStage : StageReader ℚ rule)
    (d₀ L K : Nat) (hK : 1 ≤ K)
    (pending complete promoted : Id → Decomposition ℚ → Prop)
    (hcap : CarryCapBridge rule readStage d₀ K pending complete promoted) :
    BoundedTerminationAtDepth rule readStage d₀
      (fun x => LivenessHyp rule readStage d₀ L x ∧ StepsMonotone rule readStage d₀ x)
      (K * (L + 1)) pending complete promoted := by
  intro x ⟨hlive, hmono⟩ n id hp
  obtain ⟨m, hnm, hmle, hdisj⟩ := liveness_accumulates_K_disjoint_steps rule readStage d₀ L x hlive hmono K n
  -- 因 K ≥ 1，必有至少一段 s 满足 n ≤ s.source.first，且 t + 1 > n；这里直接用 m' = max m (n + 1)
  have hm_lt : n < max m (n + 1) := by omega
  have hm'_le : max m (n + 1) ≤ n + K * (L + 1) := by
    have : 1 ≤ K * (L + 1) := Nat.mul_pos (by omega) (Nat.succ_pos L)
    omega
  have hdisj' : HasDisjointStepsFrom (readStage d₀ (prefixOf x (max m (n + 1)))).val.steps n K :=
    hasDisjointStepsFrom_mono_xs (fun s hs => hmono m (max m (n + 1)) (le_max_left _ _) s hs) hdisj
  exact ⟨max m (n + 1), hm_lt, hm'_le, hcap x n (max m (n + 1)) id hm_lt hp hdisj'⟩

/-- 推论（T2 规格下的肯定证明）：若前提升级为逐层活性族 `∀ d, LivenessHyp ... d (L d) x ∧ StepsMonotone ... d x`
与逐层封顶桥接（界 `K d ≥ 1`），则推出 T2（按层界 `fun d => K d * (L d + 1)`）。 -/
theorem t2_of_all_layer_liveness_and_cap_bridge {Id : Type*}
    (rule : BlockRule.{0}) (readStage : StageReader ℚ rule)
    (L K : Nat → Nat) (hK : ∀ d, 1 ≤ K d)
    (pending complete promoted : Id → Decomposition ℚ → Prop)
    (hcap : ∀ d, CarryCapBridge rule readStage d (K d) pending complete promoted) :
    BoundedTerminationPerLayer rule readStage
      (fun x => ∀ d, LivenessHyp rule readStage d (L d) x ∧ StepsMonotone rule readStage d x)
      (fun d => K d * (L d + 1)) pending complete promoted := by
  rw [t2_iff_forall_t3]
  intro d x hall n id hp
  exact t3_of_liveness_and_cap_bridge rule readStage d (L d) (K d) (hK d)
    pending complete promoted (hcap d) x (hall d) n id hp

/-! ### 几何卡点实证：跳空允许时 `LivenessHyp` 不保证三段成核，而共端交替 4 段必成核 -/

/-- 跳空阶梯段列：偶段 `[10*i, 10*i + 2]`（升），奇段 `[10*i + 1, 10*i + 2]`（降），
每走一对净升 10；任意连续三段均无公共交（`CanSeedCenter = false`）。 -/
def gapSeg (i : Nat) : Seg ℚ :=
  let base : ℚ := (i / 2 : Nat) * 10
  if i % 2 = 0 then
    Seg.ofBounds .up ⟨base, base + 2, by linarith⟩ ⟨i, i + 1, by omega⟩ base (base + 2)
      (by constructor <;> linarith) (by constructor <;> linarith)
  else
    Seg.ofBounds .down ⟨base + 1, base + 2, by linarith⟩ ⟨i, i + 1, by omega⟩ (base + 2) (base + 1)
      (by constructor <;> linarith) (by constructor <;> linarith)

/-- 卡点 B 反例（跳空阶梯）：任意长的跳空阶梯段列（兼有持续上升与下降段）中，
任意位置 `i` 都不满足 `Center.CanSeedCenter`，因此 `CarryNine.firstSeedFrom = none`，九段封顶永不触发！ -/
theorem wit_gap_ladder_never_seeds (N i : Nat) :
    Center.CanSeedCenter ((List.range N).map gapSeg) i = false := by
  unfold Center.CanSeedCenter
  by_cases hi : i + 2 < N
  · have h0 : ((List.range N).map gapSeg)[i]? = some (gapSeg i) := by
      simp [show i < N by omega]
    have h1 : ((List.range N).map gapSeg)[i + 1]? = some (gapSeg (i + 1)) := by
      simp [show i + 1 < N by omega]
    have h2 : ((List.range N).map gapSeg)[i + 2]? = some (gapSeg (i + 2)) := by
      simp [hi]
    rw [h0, h1, h2]
    apply decide_eq_false
    rw [not_le]
    simp only [Center.seedBounds]
    by_cases he : i % 2 = 0
    · have he1 : (i + 1) % 2 ≠ 0 := by omega
      have he2 : (i + 2) % 2 = 0 := by omega
      have hd1 : (i + 1) / 2 = i / 2 := by omega
      have hd2 : (i + 2) / 2 = i / 2 + 1 := by omega
      simp only [gapSeg, he, he1, he2, hd1, hd2, ↓reduceIte, Seg.ofBounds, Nat.cast_add, Nat.cast_one]
      have hlo : ((i / 2 : Nat) : ℚ) * 10 + 10 ≤
          max (max (((i / 2 : Nat) : ℚ) * 10) (((i / 2 : Nat) : ℚ) * 10 + 1))
            ((((i / 2 : Nat) : ℚ) + 1) * 10) := by
        calc ((i / 2 : Nat) : ℚ) * 10 + 10 = (((i / 2 : Nat) : ℚ) + 1) * 10 := by ring
          _ ≤ _ := le_max_right _ _
      have hhi : min (min (((i / 2 : Nat) : ℚ) * 10 + 2) (((i / 2 : Nat) : ℚ) * 10 + 2))
            ((((i / 2 : Nat) : ℚ) + 1) * 10 + 2) ≤ ((i / 2 : Nat) : ℚ) * 10 + 2 :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    · have he1 : (i + 1) % 2 = 0 := by omega
      have he2 : (i + 2) % 2 ≠ 0 := by omega
      have hd1 : (i + 1) / 2 = i / 2 + 1 := by omega
      have hd2 : (i + 2) / 2 = i / 2 + 1 := by omega
      simp only [gapSeg, he, he1, he2, hd1, hd2, ↓reduceIte, Seg.ofBounds, Nat.cast_add, Nat.cast_one]
      have hlo : ((i / 2 : Nat) : ℚ) * 10 + 10 ≤
          max (max (((i / 2 : Nat) : ℚ) * 10 + 1) ((((i / 2 : Nat) : ℚ) + 1) * 10))
            ((((i / 2 : Nat) : ℚ) + 1) * 10 + 1) := by
        calc ((i / 2 : Nat) : ℚ) * 10 + 10 ≤ (((i / 2 : Nat) : ℚ) + 1) * 10 + 1 := by linarith
          _ ≤ _ := le_max_right _ _
      have hhi : min (min (((i / 2 : Nat) : ℚ) * 10 + 2) ((((i / 2 : Nat) : ℚ) + 1) * 10 + 2))
            ((((i / 2 : Nat) : ℚ) + 1) * 10 + 2) ≤ ((i / 2 : Nat) : ℚ) * 10 + 2 :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
  · have h2 : ((List.range N).map gapSeg)[i + 2]? = none := by
      rw [List.getElem?_eq_none]
      simp; omega
    rw [h2]
    cases ((List.range N).map gapSeg)[i]? <;> cases ((List.range N).map gapSeg)[i + 1]? <;> rfl

/-- 正面几何定理（无跳空共端折线 4 段必成核）：
对任意 4 个共端交替折线段（端点 `p₀, p₁, p₂, p₃, p₄` 交替升降，`s₀=[p₀,p₁]`、`s₁=[p₂,p₁]`、`s₂=[p₂,p₃]`、`s₃=[p₄,p₃]`），
`(s₀, s₁, s₂)` 与 `(s₁, s₂, s₃)` 两者至少有一组构成合法三段成核！
说明在无跳空共端交替前提下，`CarryNine` 的前导搜索至多偏移 1 段即必成核。 -/
theorem joined_alt_four_must_seed (p₀ p₁ p₂ p₃ p₄ : ℚ)
    (h01 : p₀ < p₁) (h21 : p₂ < p₁) (h23 : p₂ < p₃) (h43 : p₄ < p₃) :
    (max (max p₀ p₂) p₂ ≤ min (min p₁ p₁) p₃) ∨
    (max (max p₂ p₂) p₄ ≤ min (min p₁ p₃) p₃) := by
  by_cases h03 : p₀ ≤ p₃
  · left
    simp only [max_le_iff, le_min_iff]
    repeat (first | constructor | linarith)
  · right
    simp only [max_le_iff, le_min_iff]
    repeat (first | constructor | linarith)

#print axioms t1_eq_main
#print axioms t1_implies_t2
#print axioms t2_iff_forall_t3
#print axioms t1_iff_forall_t3_const
#print axioms t1_t2_t3_equiv_on_single_depth
#print axioms t2_implies_t1_of_bounded_depth
#print axioms wit_geometric_t2_true_t1_false
#print axioms altPath_live_at_layer0
#print axioms wit_single_layer_liveness_t3_true_t2_false
#print axioms liveness_accumulates_K_disjoint_steps
#print axioms t3_of_liveness_and_cap_bridge
#print axioms t2_of_all_layer_liveness_and_cap_bridge
#print axioms wit_gap_ladder_never_seeds
#print axioms joined_alt_four_must_seed

end Research2556.Part4
