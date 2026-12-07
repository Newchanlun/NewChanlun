module

public import Chan.Defs.Dynamics.Divergence
public import Chan.Proofs.RealEndpoints
public import Chan.Proofs.DivergenceLimitsSmallToBig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# #2556 第 5 处：小转大接线分歧与非因果见证模块

本模块收录研究稿 `Part5SmallToBig.lean` 的两层分歧见证 `wit_s1_vs_s2_and_noncausal`，
以及独审补证 `AuditContracts.lean` 中把分析器当下帧对齐为同一八段分解后的重验见证
`sameFrameRetrospective`。

## 口径说明（以 #2556 结论为准）

1. 在所比较的三种方案（S1 不接、S2a 接 `Chan.Defs.Dynamics.SmallDivTriggersBigTurn`、
   S2b 接 `Chan.Defs.Dynamics.TurnWithoutSameLevelDiv`）里，后两种在同一当下前缀 `hS` 上
   随未来后缀 `tail` 从 `false` 翻为 `true` 并在无本级背驰的小转大上判真，
   与博文 `053:28` 正文（「没有该级别的第一类买卖点」）不合；不接（S1）与之相合，维持主干现行
   `Chan.Defs.Signal.firstPoint`。
2. `SmallDivTriggersBigTurn` 与 `TurnWithoutSameLevelDiv` 读取延拓是其作为事后描述的本义，
   问题在于将其经布尔或接成原切点的在线一类点。
3. 本模块未举出 `secondStrength?` 实际改变返回值的见证；无本级一类点时二类点的入口设计留给 #2296。
-/

@[expose] public section

namespace ChanTest.Fm2556SmallToBigWitnesses

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry
open Chan.Proofs.RealEndpoints
open Chan.Proofs.DivergenceLimitsSmallToBig

/-- 见证构造用块规则（`rank` 常给 `some 0`，`confirmed` 常给 `true`）。 -/
def ruleS : BlockRule.{0} where
  rank := fun _ _ _ _ _ => some 0
  confirmed := fun _ _ _ _ _ => true

/-- 构造有理数段 `Chan.Defs.Alt.Seg ℚ` 的局部辅助函数。 -/
def mkSeg5 (d : Dir) (lo hi en ex : ℚ) (f l : Nat)
    (hle : lo ≤ hi) (hfl : f ≤ l) (hen : lo ≤ en ∧ en ≤ hi) (hex : lo ≤ ex ∧ ex ≤ hi) : Seg ℚ :=
  Seg.ofBounds d ⟨lo, hi, hle⟩ ⟨f, l, hfl⟩ en ex hen hex

/-- 共享原始行情前缀（长度 13，索引 `0..12`）：大级下跌连接段幅 5、离开段幅 9（无本级背驰）；
次级（层 0）在 `[7, 8]`（幅 7）与 `[11, 12]`（幅 3）上构成盘整底背驰。 -/
def hS : List ℚ := [22, 20, 21, 20, 15, 13, 14, 13, 6, 8, 5, 7, 4]

/-- 未来后缀（长度 5，索引 `13..17`）：确认小级底背驰与向上第三类买点，并在大级形成后继盘整块。 -/
def tailS : List ℚ := [10, 8, 12, 9, 11]

/-- 延拓后完整价格序列。 -/
def hSExt : List ℚ := hS ++ tailS

/-- 层 1 段 0。 -/
def bS0 : Seg ℚ := mkSeg5 .down 20 22 22 20 0 1 (by decide) (by decide) (by decide) (by decide)
/-- 层 1 段 1。 -/
def bS1 : Seg ℚ := mkSeg5 .up   20 21 20 21 1 2 (by decide) (by decide) (by decide) (by decide)
/-- 层 1 段 2。 -/
def bS2 : Seg ℚ := mkSeg5 .down 20 21 21 20 2 3 (by decide) (by decide) (by decide) (by decide)
/-- 层 1 段 3（连接段 `b`，幅 5）。 -/
def bS3 : Seg ℚ := mkSeg5 .down 15 20 20 15 3 4 (by decide) (by decide) (by decide) (by decide)
/-- 层 1 段 4。 -/
def bS4 : Seg ℚ := mkSeg5 .down 13 15 15 13 4 5 (by decide) (by decide) (by decide) (by decide)
/-- 层 1 段 5。 -/
def bS5 : Seg ℚ := mkSeg5 .up   13 14 13 14 5 6 (by decide) (by decide) (by decide) (by decide)
/-- 层 1 段 6。 -/
def bS6 : Seg ℚ := mkSeg5 .down 13 14 14 13 6 7 (by decide) (by decide) (by decide) (by decide)
/-- 层 1 段 7（离开段 `c`，幅 9）。 -/
def bS7 : Seg ℚ := mkSeg5 .down 4  13 13 4  7 12 (by decide) (by decide) (by decide) (by decide)
/-- 层 1 段 8（延拓反抽）。 -/
def bS8 : Seg ℚ := mkSeg5 .up   4  10 4  10 12 13 (by decide) (by decide) (by decide) (by decide)
/-- 层 1 段 9。 -/
def bS9 : Seg ℚ := mkSeg5 .down 8  10 10 8  13 14 (by decide) (by decide) (by decide) (by decide)
/-- 层 1 段 10。 -/
def bS10 : Seg ℚ := mkSeg5 .up  8  12 8  12 14 15 (by decide) (by decide) (by decide) (by decide)
/-- 层 1 段 11。 -/
def bS11 : Seg ℚ := mkSeg5 .down 9 12 12 9  15 16 (by decide) (by decide) (by decide) (by decide)
/-- 层 1 段 12。 -/
def bS12 : Seg ℚ := mkSeg5 .up   9 11 9  11 16 17 (by decide) (by decide) (by decide) (by decide)

/-- 层 1 前枢 `bigZ1`，核 `[20, 21]`。 -/
def bigZ1 : Center ℚ := ⟨0, bS0, bS1, bS2, [], by decide, by simp⟩
/-- 层 1 末枢 `bigZ2`，核 `[13, 14]`。 -/
def bigZ2 : Center ℚ := ⟨4, bS4, bS5, bS6, [], by decide, by simp⟩
/-- 层 1 后继盘整中枢 `bigZ3`，核为 `[8, 10]`。 -/
def bigZ3 : Center ℚ := ⟨8, bS8, bS9, bS10, [bS11, bS12], by decide, by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> decide⟩

/-- 层 1 已切出八段的当下段表。 -/
def bigStepsNow : List (Seg ℚ) := [bS0, bS1, bS2, bS3, bS4, bS5, bS6, bS7]

/-- 层 1 当下完成块证书。 -/
def bigFin1Now : Finished bigStepsNow where
  first := 0
  stop := 8
  bounded := by decide
  centers := [bigZ1, bigZ2]
  inside := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> decide
  ordered := by decide
  accounted := by
    intro i _ _ hi seed
    change i + 3 ≤ 8 at hi
    have hh : i ≤ 5 := by omega
    interval_cases i <;> revert seed <;> decide +kernel

/-- 层 1 在当下 `hS` 已切出八段的分解（供 `firstPoint` 求值）。 -/
def bigDecompNow : Decomposition ℚ where
  depth := 1
  rule := ruleS
  steps := bigStepsNow
  marks := [0, 8]
  closingDir? := fun i => bigStepsNow[i]?.map Seg.dir
  closingAtBase := fun h => by cases h
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg bigStepsNow[i.val]
    legal := by intro _ _; rfl
    completed := [bigFin1Now]
    aligned := rfl
    centers := [bigZ1, bigZ2]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> decide
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
    accounts := by
      intro b hb
      obtain rfl := List.mem_singleton.mp hb
      rfl
    origin := 8
    originBounded := by decide
  }

/-- 层 1 在 `hS` 的七段待开段表。 -/
def bigStepsOnline : List (Seg ℚ) := [bS0, bS1, bS2, bS3, bS4, bS5, bS6]

/-- 层 1 在 `hS` 的七段待开分解。 -/
def bigStageOnline : Decomposition ℚ where
  depth := 1
  rule := ruleS
  steps := bigStepsOnline
  marks := [0]
  closingDir? := fun i => bigStepsOnline[i]?.map Seg.dir
  closingAtBase := fun h => by cases h
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg bigStepsOnline[i.val]
    legal := by simp
    completed := []
    aligned := rfl
    centers := [bigZ1, bigZ2]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> decide
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl <;> rcases hj with rfl <;> decide
    accounts := by simp
    origin := 0
    originBounded := by decide
  }

/-- 层 1 在 `hS` 的七段待开合法帧。 -/
def bigFrameNow : DivFrame ruleS 1 hS where
  stage := bigStageOnline
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 7 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 7
  boundary := by
    intro j hj
    obtain rfl := Option.some.inj hj
    exact ⟨by decide, Or.inl (by decide)⟩

/-- 层 1 在 `hSExt` 的完整延拓段表。 -/
def bigStepsExt : List (Seg ℚ) := [bS0, bS1, bS2, bS3, bS4, bS5, bS6, bS7, bS8, bS9, bS10, bS11, bS12]

/-- 层 1 延拓完成块 1（下跌趋势 `[0, 8]`）。 -/
def bigFin1Ext : Finished bigStepsExt where
  first := 0
  stop := 8
  bounded := by decide
  centers := [bigZ1, bigZ2]
  inside := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> decide
  ordered := by decide
  accounted := by
    intro i _ _ hi seed
    change i + 3 ≤ 8 at hi
    have hh : i ≤ 5 := by omega
    interval_cases i <;> revert seed <;> decide +kernel

/-- 层 1 延拓完成块 2（盘整 `[8, 13]`）。 -/
def bigFin2Ext : Finished bigStepsExt where
  first := 8
  stop := 13
  bounded := by decide
  centers := [bigZ3]
  inside := by
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    decide
  ordered := by decide
  accounted := by
    intro i _ hlo hi seed
    change 8 ≤ i at hlo
    change i + 3 ≤ 13 at hi
    have hh : i = 8 ∨ i = 9 ∨ i = 10 := by omega
    rcases hh with rfl | rfl | rfl <;> revert seed <;> decide +kernel

/-- 层 1 延拓分解。 -/
def bigStageExt : Decomposition ℚ where
  depth := 1
  rule := ruleS
  steps := bigStepsExt
  marks := [0, 8, 13]
  closingDir? := fun i => bigStepsExt[i]?.map Seg.dir
  closingAtBase := fun h => by cases h
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg bigStepsExt[i.val]
    legal := by intro _ _; rfl
    completed := [bigFin1Ext, bigFin2Ext]
    aligned := rfl
    centers := [bigZ1, bigZ2, bigZ3]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl <;> decide
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> decide
    accounts := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> decide
    origin := 8
    originBounded := by decide
  }

/-- 层 1 延拓合法帧。 -/
def bigFrameExt : DivFrame ruleS 1 hSExt where
  stage := bigStageExt
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 13 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; cases hj

/-- 层 0 段 0。 -/
def lS0 : Seg ℚ := mkSeg5 .down 6  13 13 6  7 8 (by decide) (by decide) (by decide) (by decide)
/-- 层 0 段 1。 -/
def lS1 : Seg ℚ := mkSeg5 .up   6  8  6  8  8 9 (by decide) (by decide) (by decide) (by decide)
/-- 层 0 段 2。 -/
def lS2 : Seg ℚ := mkSeg5 .down 5  8  8  5  9 10 (by decide) (by decide) (by decide) (by decide)
/-- 层 0 段 3。 -/
def lS3 : Seg ℚ := mkSeg5 .up   5  7  5  7  10 11 (by decide) (by decide) (by decide) (by decide)
/-- 层 0 段 4。 -/
def lS4 : Seg ℚ := mkSeg5 .down 4  7  7  4  11 12 (by decide) (by decide) (by decide) (by decide)
/-- 层 0 段 5。 -/
def lS5 : Seg ℚ := mkSeg5 .up   4  10 4  10 12 13 (by decide) (by decide) (by decide) (by decide)
/-- 层 0 段 6。 -/
def lS6 : Seg ℚ := mkSeg5 .down 8  10 10 8  13 14 (by decide) (by decide) (by decide) (by decide)

/-- 层 0 前缀中枢。 -/
def subZNow : Center ℚ := ⟨1, lS1, lS2, lS3, [], by decide, by simp⟩
/-- 层 0 延拓中枢。 -/
def subZExt : Center ℚ := ⟨1, lS1, lS2, lS3, [lS4, lS5], by decide, by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> decide⟩

/-- 层 0 前缀段表。 -/
def subStepsNow : List (Seg ℚ) := [lS0, lS1, lS2, lS3]

/-- 层 0 前缀分解。 -/
def subStageNow : Decomposition ℚ where
  depth := 0
  rule := ruleS
  steps := subStepsNow
  marks := [0]
  closingDir? := fun i => subStepsNow[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg subStepsNow[i.val]
    legal := by simp
    completed := []
    aligned := rfl
    centers := [subZNow]
    chronological := by decide
    actual := by
      intro z hz
      obtain rfl := List.mem_singleton.mp hz
      decide
    respectsCuts := by
      intro z hz j hj
      obtain rfl := List.mem_singleton.mp hz
      obtain rfl := List.mem_singleton.mp hj
      decide
    accounts := by simp
    origin := 0
    originBounded := by decide
  }

/-- 层 0 前缀合法帧。 -/
def subFrameNow : DivFrame ruleS 0 hS where
  stage := subStageNow
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 4 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 11
  boundary := by
    intro j hj
    obtain rfl := Option.some.inj hj
    exact ⟨by decide, Or.inl (by decide)⟩

/-- 层 0 延拓段表。 -/
def subStepsExt : List (Seg ℚ) := [lS0, lS1, lS2, lS3, lS4, lS5, lS6]

/-- 层 0 延拓分解。 -/
def subStageExt : Decomposition ℚ where
  depth := 0
  rule := ruleS
  steps := subStepsExt
  marks := [0]
  closingDir? := fun i => subStepsExt[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg subStepsExt[i.val]
    legal := by simp
    completed := []
    aligned := rfl
    centers := [subZExt]
    chronological := by decide
    actual := by
      intro z hz
      obtain rfl := List.mem_singleton.mp hz
      decide
    respectsCuts := by
      intro z hz j hj
      obtain rfl := List.mem_singleton.mp hz
      obtain rfl := List.mem_singleton.mp hj
      decide
    accounts := by simp
    origin := 0
    originBounded := by decide
  }

/-- 层 0 延拓合法帧。 -/
def subFrameExt : DivFrame ruleS 0 hSExt where
  stage := subStageExt
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 7 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; cases hj

/-- 双层分析器（层 1 在 `hS` 返回七段待开帧 `bigFrameNow`）。 -/
def analyseS : DivAnalysis ruleS := fun k h =>
  if hk1 : k = 1 then
    if h1 : h = hS then some (hk1 ▸ h1 ▸ bigFrameNow)
    else if h2 : h = hSExt then some (hk1 ▸ h2 ▸ bigFrameExt)
    else none
  else if hk0 : k = 0 then
    if h1 : h = hS then some (hk0 ▸ h1 ▸ subFrameNow)
    else if h2 : h = hSExt then some (hk0 ▸ h2 ▸ subFrameExt)
    else none
  else none

/-- 严格端点差力度配方。 -/
def recipeS : ForceRecipe := ⟨⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩

/-- 小级盘整底背驰比较窗规格（`[7, 8]` 幅 7 对比 `[11, 12]` 幅 3）。 -/
def smallSpecS : ForceSpec :=
  ⟨⟨⟨7, 8, by decide⟩, ⟨11, 12, by decide⟩, none, by decide⟩,
   ⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩

/-- 第 5 处两层分歧与非因果见证：
在同一当下前缀 `hS` 与八段分解 `bigDecompNow` 上，本级无背驰（`divJudge = false`），
S1（`.unwired`）对空尾与 `tailS` 均为 `false`；
而 S2a（`.wireSmallDiv`）与 S2b（`.wireTurnNoSameDiv`）空尾为 `false`、追加 `tailS` 后翻为 `true`，
与博文 `053:28` 正文（「没有该级别的第一类买卖点」）不合。 -/
theorem wit_s1_vs_s2_and_noncausal :
    let j := divJudge recipeS .strict hS
    j bigDecompNow bigZ2 3 7 = false ∧
    firstPointWith .unwired ruleS analyseS bigDecompNow j .up 8 0 1 0 12 hS [] smallSpecS .strict = false ∧
    firstPointWith .unwired ruleS analyseS bigDecompNow j .up 8 0 1 0 12 hS tailS smallSpecS .strict = false ∧
    firstPointWith .wireSmallDiv ruleS analyseS bigDecompNow j .up 8 0 1 0 12 hS [] smallSpecS .strict = false ∧
    firstPointWith .wireTurnNoSameDiv ruleS analyseS bigDecompNow j .up 8 0 1 0 12 hS [] smallSpecS .strict = false ∧
    firstPointWith .wireSmallDiv ruleS analyseS bigDecompNow j .up 8 0 1 0 12 hS tailS smallSpecS .strict = true ∧
    firstPointWith .wireTurnNoSameDiv ruleS analyseS bigDecompNow j .up 8 0 1 0 12 hS tailS smallSpecS .strict = true := by
  decide +kernel

/-! ### 独审补证：对齐同一当下帧后的小转大接线翻转验证 -/

/-- 将 `bigDecompNow` 包装为 `hS` 上的层 1 合法 `DivFrame`（来源 `AuditContracts.lean`）。 -/
def alignedBig : DivFrame ruleS 1 hS where
  stage := bigDecompNow
  atRule := rfl
  atDepth := rfl
  observed := by intro i; change Fin 8 at i; fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; cases hj

/-- 将分析器层 1 在 `hS` 的帧对齐为 `alignedBig`（与 `firstPoint` 共享同一八段分解）。 -/
def alignedAnalysis : DivAnalysis ruleS := fun k h =>
  if hk : k = 1 then
    if hh : h = hS then some (hk ▸ hh ▸ alignedBig) else analyseS k h
  else analyseS k h

/-- 独审补证（对齐同一当下帧后小转大接线仍随后缀翻转，来源 `AuditContracts.lean`）：
确认 `(alignedAnalysis 1 hS).map DivFrame.stage = some bigDecompNow` 后，
在同一当下前缀 `hS` 上，S1 对 `tailS` 仍为 `false`，而 S2a、S2b 从空尾 `false` 随 `tailS` 翻为 `true`。 -/
theorem sameFrameRetrospective :
    (alignedAnalysis 1 hS).map DivFrame.stage = some bigDecompNow ∧
    (let F := fun wire tail => firstPointWith wire ruleS alignedAnalysis bigDecompNow
       (divJudge recipeS .strict hS) .up 8 0 1 0 12 hS tail smallSpecS .strict
     F .unwired tailS = false ∧ F .wireSmallDiv [] = false ∧ F .wireSmallDiv tailS = true ∧
       F .wireTurnNoSameDiv [] = false ∧ F .wireTurnNoSameDiv tailS = true) := by
  constructor
  · rfl
  · decide +kernel

end ChanTest.Fm2556SmallToBigWitnesses
