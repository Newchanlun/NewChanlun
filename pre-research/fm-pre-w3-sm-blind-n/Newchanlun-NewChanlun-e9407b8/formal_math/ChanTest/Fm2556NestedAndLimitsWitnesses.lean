module

public import Chan.Defs.Dynamics.Divergence
public import Chan.Defs.Limits.Liveness
public import Chan.Hypotheses.Dynamics
public import Chan.Defs.Level.CarryNine
public import Chan.Proofs.RealEndpoints
public import Chan.Proofs.DivergenceLimitsNestedRightEnd
public import Chan.Proofs.DivergenceLimitsBoundedTerm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# #2556 第 3 处与第 4 处：区间套右端点与有界终结规格见证模块

本模块收录研究稿 `Part3NestedRightEnd.lean` 的 2 条区间套见证、
`Part4BoundedTerm.lean` 的 4 条有界终结与跳空阶梯见证/引理，
以及独审补证 `AuditContracts.lean` 中的无界活跃层深统一界见证 `unboundedDepthUniform`。

## 口径说明（以 #2556 结论为准）

1. 第 3 处（区间套右端点）：主干现行 `Chan.Defs.Dynamics.NestedDivChain` 与
   `Chan.Defs.Dynamics.StrictNestedDivChain` 不改；`wit_n1_true_n23_false_early_end`
   见证两者不蕴含钉在当下；`case_061_32_pinned_chain_all_true` 是两层同尾收缩示意
   `[(1, [4, 6]), (0, [5, 6])]`，没有逐一映射第 61 课 65、69、71、71 内部四重背驰段与 72 点，
   未证明下层自身背驰，不称为该课实例的复算。
2. 第 4 处（有界终结跨层界）：三种规格（T1、T2、T3）并列，主干现行
   `Chan.Defs.Limits.BoundedTerminationSpec` 不改。`wit_geometric_t2_true_t1_false`
   给出满足按层界 `3^k` 而不满足任何跨层常数界 T1 的规格读数器；`unboundedDepthUniform`
   给出相反方向的规格读数器（每个自然数层深均有待决对象，而统一常数界 1 的 T1 成立）。
   两者均为规格见证，不是实盘行情或由九段规则导出的层级下界。
3. `wit_gap_ladder_never_seeds` 仅证任意有限跳空阶梯的每个位置不能成核（`CanSeedCenter = false`），
   未在该定理中构造满足真实路径端价的活性读数器，亦不写九段封顶永不触发。
-/

@[expose] public section

namespace ChanTest.Fm2556NestedAndLimitsWitnesses

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry
open Chan.Defs.Limits Chan.Defs.Path Chan.Hypotheses
open Chan.Proofs.RealEndpoints
open Chan.Proofs.DivergenceLimitsNestedRightEnd
open Chan.Proofs.DivergenceLimitsBoundedTerm

/-! ### 第 3 处：区间套右端点分歧见证与两层同尾收缩示意 -/

/-- 区间套见证用块规则（无切点规则）。 -/
def ruleN : BlockRule.{0} where
  rank := fun _ _ _ _ _ => none
  confirmed := fun _ _ _ _ _ => false

/-- 构造有理数段 `Chan.Defs.Alt.Seg ℚ` 的局部辅助函数。 -/
def mkSeg3 (d : Dir) (lo hi en ex : ℚ) (f l : Nat)
    (hle : lo ≤ hi) (hfl : f ≤ l) (hen : lo ≤ en ∧ en ≤ hi) (hex : lo ≤ ex ∧ ex ≤ hi) : Seg ℚ :=
  Seg.ofBounds d ⟨lo, hi, hle⟩ ⟨f, l, hfl⟩ en ex hen hex

/-- 7 点显式历史（当下坐标为 6）。 -/
def hNest : List ℚ := [0, 10, 6, 9, 7, 10, 11]

/-- 段 0：`0 -> 10`。 -/
def nS0 : Seg ℚ := mkSeg3 .up   0  10 0  10 0 1 (by decide) (by decide) (by decide) (by decide)
/-- 段 1：`10 -> 6`。 -/
def nS1 : Seg ℚ := mkSeg3 .down 6  10 10 6  1 2 (by decide) (by decide) (by decide) (by decide)
/-- 段 2：`6 -> 9`。 -/
def nS2 : Seg ℚ := mkSeg3 .up   6  9  6  9  2 3 (by decide) (by decide) (by decide) (by decide)
/-- 段 3：`9 -> 7`。 -/
def nS3 : Seg ℚ := mkSeg3 .down 7  9  9  7  3 4 (by decide) (by decide) (by decide) (by decide)
/-- 段 4：`7 -> 10`。 -/
def nS4 : Seg ℚ := mkSeg3 .up   7  10 7  10 4 5 (by decide) (by decide) (by decide) (by decide)

/-- 层 1 中枢。 -/
def nZ1 : Center ℚ := ⟨1, nS1, nS2, nS3, [], by decide, by simp⟩

/-- 层 1 分解。 -/
def nDecomp1 : Decomposition ℚ where
  depth := 1
  rule := ruleN
  steps := [nS0, nS1, nS2, nS3]
  marks := [0]
  closingDir? := fun i => [nS0, nS1, nS2, nS3][i]?.map Seg.dir
  closingAtBase := fun h => by cases h
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg [nS0, nS1, nS2, nS3][i.val]
    legal := by simp
    completed := []
    aligned := rfl
    centers := [nZ1]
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
    originBounded := Nat.zero_le _
  }

/-- 层 1 合法帧（待定跨度起于 4，覆盖 `[4, 6]`）。 -/
def nFrame1 : DivFrame ruleN 1 hNest where
  stage := nDecomp1
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 4 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 4
  boundary := by
    intro j hj
    obtain rfl := Option.some.inj hj
    exact ⟨by decide, Or.inl rfl⟩

/-- 层 0 分解（含已完成段 `[4, 5]`）。 -/
def nDecomp0 : Decomposition ℚ where
  depth := 0
  rule := ruleN
  steps := [nS0, nS1, nS2, nS3, nS4]
  marks := [0]
  closingDir? := fun i => [nS0, nS1, nS2, nS3, nS4][i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg [nS0, nS1, nS2, nS3, nS4][i.val]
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

/-- 层 0 合法帧（待定跨度起于 5，覆盖 `[5, 6]`）。 -/
def nFrame0 : DivFrame ruleN 0 hNest where
  stage := nDecomp0
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 5 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 5
  boundary := by
    intro j hj
    obtain rfl := Option.some.inj hj
    exact ⟨by decide, Or.inl rfl⟩

/-- 双层区间套分析器。 -/
def analyseNest : DivAnalysis ruleN := fun k h =>
  if hk1 : k = 1 ∧ h = hNest then some (hk1.1 ▸ hk1.2 ▸ nFrame1)
  else if hk0 : k = 0 ∧ h = hNest then some (hk0.1 ▸ hk0.2 ▸ nFrame0)
  else none

/-- 顶层背驰比较窗规格（前段 `[0, 1]`，后段 `[4, 6]`）。 -/
def specNest : ForceSpec :=
  ⟨⟨⟨0, 1, by decide⟩, ⟨4, 6, by decide⟩, none, by decide⟩,
   ⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩

/-- 下层右端早于当下 6 的链 `[(1, [4, 6]), (0, [4, 5])]`。 -/
def chainEarlyEnd : List (Nat × Span) := [(1, ⟨4, 6, by decide⟩), (0, ⟨4, 5, by decide⟩)]

/-- 两层右端同为当下 6 且左端严格递增的链 `[(1, [4, 6]), (0, [5, 6])]`。 -/
def chainPinnedNow : List (Nat × Span) := [(1, ⟨4, 6, by decide⟩), (0, ⟨5, 6, by decide⟩)]

/-- 分歧见证（N1 与 N2/N3a/N3b 分离）：
在链 `[(1, [4, 6]), (0, [4, 5])]` 上，下层末坐标 5 早于当下 6；
主干现行两谓词（N1，`.unconstrained`）均为真，而钉在当下的三种等价写法（N2/N3a/N3b）均为假。 -/
theorem wit_n1_true_n23_false_early_end :
    nestedDivChainWith .unconstrained   ruleN analyseNest 0 hNest .up specNest .strict chainEarlyEnd = true  ∧
    nestedDivChainWith .lastAtNow       ruleN analyseNest 0 hNest .up specNest .strict chainEarlyEnd = false ∧
    nestedDivChainWith .allAtNow        ruleN analyseNest 0 hNest .up specNest .strict chainEarlyEnd = false ∧
    nestedDivChainWith .pairwiseAligned ruleN analyseNest 0 hNest .up specNest .strict chainEarlyEnd = false ∧
    strictNestedDivChainWith .unconstrained   ruleN analyseNest 0 hNest .up specNest .strict chainEarlyEnd = true  ∧
    strictNestedDivChainWith .allAtNow        ruleN analyseNest 0 hNest .up specNest .strict chainEarlyEnd = false := by
  decide +kernel

/-- 两层同尾收缩示意见证：`[(1, [4, 6]), (0, [5, 6])]` 在普通与严格两档下对四种策略均为真。
说明：本例为两层同尾收缩示意，未映射第 61 课 65、69、71、71 内部四重背驰段与 72 点，
亦未证明下层自身背驰，不作为该课实例的复算。 -/
theorem case_061_32_pinned_chain_all_true :
    nestedDivChainWith .unconstrained   ruleN analyseNest 0 hNest .up specNest .strict chainPinnedNow = true ∧
    nestedDivChainWith .lastAtNow       ruleN analyseNest 0 hNest .up specNest .strict chainPinnedNow = true ∧
    nestedDivChainWith .allAtNow        ruleN analyseNest 0 hNest .up specNest .strict chainPinnedNow = true ∧
    nestedDivChainWith .pairwiseAligned ruleN analyseNest 0 hNest .up specNest .strict chainPinnedNow = true ∧
    strictNestedDivChainWith .unconstrained   ruleN analyseNest 0 hNest .up specNest .strict chainPinnedNow = true ∧
    strictNestedDivChainWith .allAtNow        ruleN analyseNest 0 hNest .up specNest .strict chainPinnedNow = true := by
  decide +kernel

/-! ### 第 4 处：有界终结三种规格的双向读数器见证与跳空阶梯反例 -/

/-- 有界终结见证用无切点块规则。 -/
def ruleL : BlockRule.{0} where
  rank := fun _ _ _ _ _ => none
  confirmed := fun _ _ _ _ _ => false

/-- 构造单步占位段（供规格模型读数器使用）。 -/
def mkTrivialSeg (k : Nat) : Seg ℚ :=
  Seg.ofBounds .up ⟨0, 1, by decide⟩ ⟨k, k + 1, by omega⟩ 0 1 (by decide) (by decide)

/-- 空段表分解（供规格模型读数器使用）。 -/
def emptyDecomp (depth : Nat) : {d : Decomposition ℚ // d.rule = ruleL ∧ d.depth = depth} :=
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

/-- 单段分解（供规格模型读数器使用）。 -/
def oneSegDecomp (depth : Nat) : {d : Decomposition ℚ // d.rule = ruleL ∧ d.depth = depth} :=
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

/-- 规格模型读数器：第 `k` 层在前缀长度达到 `3^k` 时返回非空段表，否则返回空段表。 -/
def geometricClock : StageReader ℚ ruleL := fun k h =>
  if 3 ^ k ≤ h.length then oneSegDecomp k else emptyDecomp k

/-- 完成谓词：段表非空。 -/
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

/-- 规格分离见证 1（T2 与逐层 T3 成立，T1 对任意常数界 `B` 不成立）：
在读数器 `geometricClock` 上，按层界 `fun k => 3 ^ k` 的 T2 与逐层 T3 成立，
而任何跨层常数界 `B` 的 T1 均不成立。此为抽象读数器规格见证，并非由九段规则导出，不构成对 T1 的否定。 -/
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

/-- 交替折线路径 `0, 1, 0, 1, ...`。 -/
def altPath : InfPath ℚ := fun t => if t % 2 = 0 then 0 else 1

/-- 交替折线第 `i` 步对应的单步段。 -/
def altSegAt (i : Nat) : Seg ℚ :=
  if i % 2 = 0 then
    Seg.ofBounds .up ⟨0, 1, by decide⟩ ⟨i, i + 1, by omega⟩ 0 1 (by decide) (by decide)
  else
    Seg.ofBounds .down ⟨0, 1, by decide⟩ ⟨i, i + 1, by omega⟩ 1 0 (by decide) (by decide)

/-- 长度为 `len` 的前缀在层 0 产出的交替段表。 -/
def altSteps (len : Nat) : List (Seg ℚ) :=
  (List.range (len - 1)).map altSegAt

/-- 层 0 交替段分解。 -/
def altStage0 (h : List ℚ) : {d : Decomposition ℚ // d.rule = ruleL ∧ d.depth = 0} :=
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

/-- 仅层 0 产段、层 `≥ 1` 恒返回空段表的读取器。 -/
def layer0OnlyReader : StageReader ℚ ruleL := fun k h =>
  match k with
  | 0 => altStage0 h
  | k + 1 => emptyDecomp (k + 1)

/-- 辅助引理：`altPath` 在 `layer0OnlyReader` 的第 0 层满足界为 2 的 `Chan.Hypotheses.LivenessHyp`。 -/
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

/-- 规格分离见证 2（分离 T3 与 T2）：在 `layer0OnlyReader` 上，单层活性
`LivenessHyp ruleL layer0OnlyReader 0 2` 使层 0 的 T3（界 2）成立，
但对任意 `boundFn : Nat → Nat`，T2 均不成立（层 1 恒为空段表）。 -/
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

/-- 独审补证用读数器（来源 `AuditContracts.lean`）：空前缀时各层段表均为空（均有待决对象），
任一非空前缀时各层均返回非空段表。 -/
def clockOne : StageReader ℚ ruleL := fun k h =>
  geometricClock k (List.replicate (if h.isEmpty then 0 else 3 ^ k) 0)

/-- 独审补证（无界活跃层深而统一界成立，来源 `AuditContracts.lean`）：
在 `clockOne` 上，每个自然数层深 `k` 在空前缀都有待决对象，而统一常数界 `1` 的 T1
（`Chan.Proofs.DivergenceLimitsBoundedTerm.BoundedTerminationUniform`）成立。
与 `wit_geometric_t2_true_t1_false` 构成双向规格见证，说明有限活跃层深不是 T1 的必要条件。 -/
theorem unboundedDepthUniform :
    (∀ k, (clockOne k []).val.steps = []) ∧
    BoundedTerminationUniform ruleL clockOne (fun _ => True) 1
      (fun (_ : Unit) d => d.steps = []) completeNonEmpty (fun _ _ => False) := by
  constructor
  · intro k
    simp [clockOne, geometricClock, emptyDecomp]
  · intro x _ n k id _
    refine ⟨n + 1, Nat.lt_succ_self _, le_rfl, Or.inl ?_⟩
    have he : (prefixOf x (n + 1)).isEmpty = false := by simp [prefixOf]
    simp [completeNonEmpty, clockOne, he, geometricClock, oneSegDecomp]

/-- 跳空阶梯段构造：偶段 `[10 * (i / 2), 10 * (i / 2) + 2]`（升），
奇段 `[10 * (i / 2) + 1, 10 * (i / 2) + 2]`（降）。 -/
def gapSeg (i : Nat) : Seg ℚ :=
  let base : ℚ := (i / 2 : Nat) * 10
  if i % 2 = 0 then
    Seg.ofBounds .up ⟨base, base + 2, by linarith⟩ ⟨i, i + 1, by omega⟩ base (base + 2)
      (by constructor <;> linarith) (by constructor <;> linarith)
  else
    Seg.ofBounds .down ⟨base + 1, base + 2, by linarith⟩ ⟨i, i + 1, by omega⟩ (base + 2) (base + 1)
      (by constructor <;> linarith) (by constructor <;> linarith)

/-- 跳空阶梯不成核见证：对任意有限长度 `N` 与任意位置 `i`，跳空阶梯段列在该位置不满足
`Chan.Defs.Center.CanSeedCenter`。
注意：本定理仅证有限阶梯各位置不能成核，未在定理中构造满足真实路径端价的活性读数器，
亦不断言九段封顶永不触发。 -/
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
        calc ((i / 2 : Nat) : ℚ) * 10 + 10 = (((i / 2 : Nat) : ℚ) + 1) * 10 := by linarith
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

end ChanTest.Fm2556NestedAndLimitsWitnesses
