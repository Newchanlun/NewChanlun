import Chan.Defs.Dynamics.Divergence
import Chan.Proofs.RealEndpoints
import Mathlib.Tactic

namespace Research2556.Part5

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry

/-! ## 第 5 处：小转大的接线（K-7） -/

/-- 一类买卖点是否接入小转大路径的三种候选规格。 -/
inductive SmallToBigWire where
  | unwired           -- S1: 不接（主干现行 `Points.firstPoint`）
  | wireSmallDiv      -- S2a: 接 `SmallDivTriggersBigTurn`（并列放行）
  | wireTurnNoSameDiv -- S2b: 接 `TurnWithoutSameLevelDiv`（并列放行）
  deriving DecidableEq

/-- 参数化一类点谓词：S1 与主干 `firstPoint` 逐定义相等；
S2a / S2b 在本级 `firstPoint` 不成立时，经小转大谓词放行（需传入大/小级别分解器与未来后缀 `tail`）。 -/
def firstPointWith (wire : SmallToBigWire)
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ)
    (side : Dir) (cut : Nat)
    (small big since turn : Nat) (h tail : List ℚ)
    (spec : ForceSpec) (mode : ForceCompareMode) : Bool :=
  match wire with
  | .unwired =>
    firstPoint d judge side cut
  | .wireSmallDiv =>
    firstPoint d judge side cut ||
      SmallDivTriggersBigTurn rule analyse small big since turn h tail side.flip spec mode
  | .wireTurnNoSameDiv =>
    firstPoint d judge side cut ||
      TurnWithoutSameLevelDiv rule analyse big since h tail side.flip spec mode

/-- S1 与主干 `Points.firstPoint` 逐定义相等。 -/
theorem firstPointWith_unwired_eq (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ)
    (side : Dir) (cut small big since turn : Nat) (h tail : List ℚ)
    (spec : ForceSpec) (mode : ForceCompareMode) :
    firstPointWith .unwired rule analyse d judge side cut small big since turn h tail spec mode =
    firstPoint d judge side cut :=
  rfl

/-! ### 全称蕴含、纯当下退化与前缀因果性定理 -/

/-- S1 无条件蕴含 S2a。 -/
theorem s1_implies_s2a (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ)
    (side : Dir) (cut small big since turn : Nat) (h tail : List ℚ)
    (spec : ForceSpec) (mode : ForceCompareMode) :
    firstPointWith .unwired rule analyse d judge side cut small big since turn h tail spec mode = true →
    firstPointWith .wireSmallDiv rule analyse d judge side cut small big since turn h tail spec mode = true := by
  intro h1
  simp [firstPointWith] at h1 ⊢
  exact Or.inl h1

/-- S1 无条件蕴含 S2b。 -/
theorem s1_implies_s2b (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ)
    (side : Dir) (cut small big since turn : Nat) (h tail : List ℚ)
    (spec : ForceSpec) (mode : ForceCompareMode) :
    firstPointWith .unwired rule analyse d judge side cut small big since turn h tail spec mode = true →
    firstPointWith .wireTurnNoSameDiv rule analyse d judge side cut small big since turn h tail spec mode = true := by
  intro h1
  simp [firstPointWith] at h1 ⊢
  exact Or.inl h1

/-- 核心全称定理（纯当下退化）：当未来后缀为空（`tail = []`，不偷看未来）时，
`SmallDivTriggersBigTurn` 恒为 `false`。 -/
theorem smallDivTriggersBigTurn_empty_tail_false (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (small big since turn : Nat) (h : List ℚ)
    (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode) :
    SmallDivTriggersBigTurn rule analyse small big since turn h [] side spec mode = false := by
  unfold SmallDivTriggersBigTurn
  simp

/-- 推论（一致域 1）：在纯当下（`tail = []`）上，S2a（接 `SmallDivTriggersBigTurn`）与 S1（不接）全称相等。
即 S2a 不可能在不依赖未来行情的前提下增加任何一类买卖点。 -/
theorem s1_eq_s2a_on_empty_tail (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ)
    (side : Dir) (cut small big since turn : Nat) (h : List ℚ)
    (spec : ForceSpec) (mode : ForceCompareMode) :
    firstPointWith .wireSmallDiv rule analyse d judge side cut small big since turn h [] spec mode =
    firstPointWith .unwired rule analyse d judge side cut small big since turn h [] spec mode := by
  simp [firstPointWith, smallDivTriggersBigTurn_empty_tail_false]

/-- 一致域 2：当小转大谓词不成立时，接线版与不接版逐点相等。 -/
theorem s1_eq_s2_when_no_smallToBig (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ)
    (side : Dir) (cut small big since turn : Nat) (h tail : List ℚ)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (hno1 : SmallDivTriggersBigTurn rule analyse small big since turn h tail side.flip spec mode = false)
    (hno2 : TurnWithoutSameLevelDiv rule analyse big since h tail side.flip spec mode = false) :
    firstPointWith .wireSmallDiv rule analyse d judge side cut small big since turn h tail spec mode =
      firstPointWith .unwired rule analyse d judge side cut small big since turn h tail spec mode ∧
    firstPointWith .wireTurnNoSameDiv rule analyse d judge side cut small big since turn h tail spec mode =
      firstPointWith .unwired rule analyse d judge side cut small big since turn h tail spec mode := by
  simp [firstPointWith, hno1, hno2]

/-- 前缀因果性（S1 成立）：配合主干 `divJudge` 时，S1 只依赖截至 `d.steps[cut - 1]` 终点的价格前缀，
完全不依赖任意未来后缀 `tail₁`、`tail₂`。 -/
theorem s1_with_divJudge_causal (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (recipe : ForceRecipe) (mode : ForceCompareMode)
    (d : Decomposition ℚ) (side : Dir) (cut small big since turn : Nat)
    (h₁ h₂ tail₁ tail₂ : List ℚ) (spec : ForceSpec) (cSeg : Seg ℚ)
    (hc : d.steps[cut - 1]? = some cSeg)
    (hpre : h₁.take (cSeg.source.last + 1) = h₂.take (cSeg.source.last + 1)) :
    firstPointWith .unwired rule analyse d (divJudge recipe mode h₁) side cut small big since turn h₁ tail₁ spec mode =
    firstPointWith .unwired rule analyse d (divJudge recipe mode h₂) side cut small big since turn h₂ tail₂ spec mode := by
  simp only [firstPointWith]
  unfold firstPoint
  have hjudge : ∀ z i, divJudge recipe mode h₁ d z i (cut - 1) = divJudge recipe mode h₂ d z i (cut - 1) := by
    intro z i
    unfold divJudge
    rw [hc]
    simp only [Id.run, pure, hpre]
  simp only [hjudge]

/-! ### 完整两层分歧见证（同时分离 S1 与 S2a/S2b，并反驳 S2a/S2b 的前缀因果性） -/

def ruleS : BlockRule.{0} where
  rank := fun _ _ _ _ _ => some 0
  confirmed := fun _ _ _ _ _ => true

def mkSeg5 (d : Dir) (lo hi en ex : ℚ) (f l : Nat)
    (hle : lo ≤ hi) (hfl : f ≤ l) (hen : lo ≤ en ∧ en ≤ hi) (hex : lo ≤ ex ∧ ex ≤ hi) : Seg ℚ :=
  Seg.ofBounds d ⟨lo, hi, hle⟩ ⟨f, l, hfl⟩ en ex hen hex

-- 共享原始行情前缀 h（长度 13，索引 0..12，当下 turn = 12）：
-- 0..3: [22,20,21,20] 大级别枢 1 核 [20,21]
-- 3..4: [20,15] 大级别连接段 b，下跌幅度 5
-- 4..7: [15,13,14,13] 大级别枢 2 核 [13,14]（gapDown：15 < 20）
-- 7..12: [13,6,8,5,7,4] 大级别离开段 c，下跌幅度 9 > 5（本级绝不背驰！）
--        同跨度在次级别（层 0）：[7,8] 13->6（幅度 7），中枢 zSub=[8..11] 核 [6,7]，待定段 [11,12] 7->4（幅度 3 < 7，底背驰！）
def hS : List ℚ := [22, 20, 21, 20, 15, 13, 14, 13, 6, 8, 5, 7, 4]
-- 未来后缀 tail（长度 5，索引 13..17）：[10, 8, 12, 9, 11]
-- 索引 12->13: 4->10（确认小级别底背驰：10 ≥ 6 越沿回核，不创新低）
-- 索引 13->14: 10->8（次级中枢 zSub 核 [6,7] 的向上第三类买点回试！）
-- 索引 14..17: 8->12->9->11（大级别形成反抽后 1 中枢盘整完成块，证实大级别转折！）
def tailS : List ℚ := [10, 8, 12, 9, 11]
def hSExt : List ℚ := hS ++ tailS

-- 层 1（大级别）段定义
def bS0 : Seg ℚ := mkSeg5 .down 20 22 22 20 0 1 (by decide) (by decide) (by decide) (by decide)
def bS1 : Seg ℚ := mkSeg5 .up   20 21 20 21 1 2 (by decide) (by decide) (by decide) (by decide)
def bS2 : Seg ℚ := mkSeg5 .down 20 21 21 20 2 3 (by decide) (by decide) (by decide) (by decide)
def bS3 : Seg ℚ := mkSeg5 .down 15 20 20 15 3 4 (by decide) (by decide) (by decide) (by decide)
def bS4 : Seg ℚ := mkSeg5 .down 13 15 15 13 4 5 (by decide) (by decide) (by decide) (by decide)
def bS5 : Seg ℚ := mkSeg5 .up   13 14 13 14 5 6 (by decide) (by decide) (by decide) (by decide)
def bS6 : Seg ℚ := mkSeg5 .down 13 14 14 13 6 7 (by decide) (by decide) (by decide) (by decide)
def bS7 : Seg ℚ := mkSeg5 .down 4  13 13 4  7 12 (by decide) (by decide) (by decide) (by decide)
-- 延拓后大级别异类后继（3 段组成盘整中枢，核 [9, 10]）
def bS8 : Seg ℚ := mkSeg5 .up   4  10 4  10 12 13 (by decide) (by decide) (by decide) (by decide)
def bS9 : Seg ℚ := mkSeg5 .down 8  10 10 8  13 14 (by decide) (by decide) (by decide) (by decide)
def bS10 : Seg ℚ := mkSeg5 .up  8  12 8  12 14 15 (by decide) (by decide) (by decide) (by decide)
def bS11 : Seg ℚ := mkSeg5 .down 9 12 12 9  15 16 (by decide) (by decide) (by decide) (by decide)
def bS12 : Seg ℚ := mkSeg5 .up   9 11 9  11 16 17 (by decide) (by decide) (by decide) (by decide)

def bigZ1 : Center ℚ := ⟨0, bS0, bS1, bS2, [], by decide, by simp⟩
def bigZ2 : Center ℚ := ⟨4, bS4, bS5, bS6, [], by decide, by simp⟩
def bigZ3 : Center ℚ := ⟨8, bS8, bS9, bS10, [bS11, bS12], by decide, by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> decide⟩

-- 层 1 在当下 hS（已到切点 8，供 firstPoint 求值；同时用于 TurnWithoutSameLevelDiv 的 f）
def bigStepsNow : List (Seg ℚ) := [bS0, bS1, bS2, bS3, bS4, bS5, bS6, bS7]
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

-- 层 1 在 hS 的在线帧（尚未切出 bS7，opened = some 7，使 trendWindow? 可观察到 b=[3,4], c=[7,12] 且不背驰）
def bigStepsOnline : List (Seg ℚ) := [bS0, bS1, bS2, bS3, bS4, bS5, bS6]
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

-- 层 1 在 hSExt（完整两块：下跌趋势 [0,8] + 盘整 [8,13]）
def bigStepsExt : List (Seg ℚ) := [bS0, bS1, bS2, bS3, bS4, bS5, bS6, bS7, bS8, bS9, bS10, bS11, bS12]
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

-- 层 0（小级别 / 次级别）段定义
def lS0 : Seg ℚ := mkSeg5 .down 6  13 13 6  7 8 (by decide) (by decide) (by decide) (by decide)
def lS1 : Seg ℚ := mkSeg5 .up   6  8  6  8  8 9 (by decide) (by decide) (by decide) (by decide)
def lS2 : Seg ℚ := mkSeg5 .down 5  8  8  5  9 10 (by decide) (by decide) (by decide) (by decide)
def lS3 : Seg ℚ := mkSeg5 .up   5  7  5  7  10 11 (by decide) (by decide) (by decide) (by decide)
def lS4 : Seg ℚ := mkSeg5 .down 4  7  7  4  11 12 (by decide) (by decide) (by decide) (by decide)
def lS5 : Seg ℚ := mkSeg5 .up   4  10 4  10 12 13 (by decide) (by decide) (by decide) (by decide)
def lS6 : Seg ℚ := mkSeg5 .down 8  10 10 8  13 14 (by decide) (by decide) (by decide) (by decide)

def subZNow : Center ℚ := ⟨1, lS1, lS2, lS3, [], by decide, by simp⟩
def subZExt : Center ℚ := ⟨1, lS1, lS2, lS3, [lS4, lS5], by decide, by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> decide⟩

def subStepsNow : List (Seg ℚ) := [lS0, lS1, lS2, lS3]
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

def subStepsExt : List (Seg ℚ) := [lS0, lS1, lS2, lS3, lS4, lS5, lS6]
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

def recipeS : ForceRecipe := ⟨⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩
-- 小级别盘整底背驰比较窗：a_small=[7,8]（幅度 7），c_small=[11,12]（幅度 3）
def smallSpecS : ForceSpec :=
  ⟨⟨⟨7, 8, by decide⟩, ⟨11, 12, by decide⟩, none, by decide⟩,
   ⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩

/-- 综合核心见证（[053:28] / [043:34] / [044:24]-[044:30] 数字化）：
1. 大级别（层 1）下跌趋势在切点 8 处无本级背驰（b 幅度 5 < c 幅度 9），`divJudge` 与 S1（主干 `isFirstBuy`）均判 `false`（符合 [053:28]「没有该级别的第一类买卖点」）。
2. 在未来后缀 `tailS` 到来后，小级别（层 0）确认底背驰且最后次级中枢出现向上第三类买点，大级别转入盘整：
   `SmallDivTriggersBigTurn = true`、`TurnWithoutSameLevelDiv = true`，导致 S2a 与 S2b 均翻为 `true`（与 [053:28] 冲突）。
3. 同一当下前缀 `hS` 与同一分解 `bigDecompNow` 上，对比 `tail = []` 与 `tail = tailS`：
   S1 保持 `false`（严格前缀因果），而 S2a、S2b 从 `false` 翻为 `true`，直接证否 S2a 与 S2b 的前缀因果性！ -/
theorem wit_s1_vs_s2_and_noncausal :
    let j := divJudge recipeS .strict hS
    -- 1. 本级无背驰，S1 = false（不论未来是否给定 tailS）
    j bigDecompNow bigZ2 3 7 = false ∧
    firstPointWith .unwired ruleS analyseS bigDecompNow j .up 8 0 1 0 12 hS [] smallSpecS .strict = false ∧
    firstPointWith .unwired ruleS analyseS bigDecompNow j .up 8 0 1 0 12 hS tailS smallSpecS .strict = false ∧
    -- 2. 未来为 [] 时，S2a 与 S2b 皆为 false
    firstPointWith .wireSmallDiv ruleS analyseS bigDecompNow j .up 8 0 1 0 12 hS [] smallSpecS .strict = false ∧
    firstPointWith .wireTurnNoSameDiv ruleS analyseS bigDecompNow j .up 8 0 1 0 12 hS [] smallSpecS .strict = false ∧
    -- 3. 未来为 tailS 时，S2a 与 S2b 均翻为 true（分离 S1 与 S2，且证否 S2 的前缀因果性）
    firstPointWith .wireSmallDiv ruleS analyseS bigDecompNow j .up 8 0 1 0 12 hS tailS smallSpecS .strict = true ∧
    firstPointWith .wireTurnNoSameDiv ruleS analyseS bigDecompNow j .up 8 0 1 0 12 hS tailS smallSpecS .strict = true := by
  decide +kernel

#print axioms firstPointWith_unwired_eq
#print axioms s1_implies_s2a
#print axioms s1_implies_s2b
#print axioms smallDivTriggersBigTurn_empty_tail_false
#print axioms s1_eq_s2a_on_empty_tail
#print axioms s1_eq_s2_when_no_smallToBig
#print axioms s1_with_divJudge_causal
#print axioms wit_s1_vs_s2_and_noncausal

end Research2556.Part5
