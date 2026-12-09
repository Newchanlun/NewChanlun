module

public import Chan.Defs.Dynamics.Divergence
public import Chan.Defs.Dynamics.StructImpulse
public import Chan.Defs.Limits.Liveness
public import Chan.Defs.Level.NoCap
public import Chan.Proofs.DivergenceLimitsExtremeRef
public import Chan.Proofs.ForceSpecBasics
public import Chan.Audit.Separation.Fm82ThirdPoints
public import Chan.Audit.Separation.Fm83Turn
public import ChanTest.SignalWitnesses

/-! # 背驰与区间套见证、反例与账本夹具

本文件收录 FM-41 对应的具体见证、边界反例、前提可满足实例与补充夹具，涵盖：
1. 卖侧（上涨趋势背驰）的 `DivFrame` 夹具、同前缀双延拓 `DivConfirmed` 分离见证与情形一终结见证（对应第 2、5、6、8a、11 项）；
2. 原始价格序列不等于段端点、正变差与速度斜率类力度均不退化的多点 `DivFrame` 夹具及跨级别区间套双层夹具（对应第 8d、11 项）；
3. 趋势终结三标签均不成立的非平凡不穷尽见证（对应第 6 项）；
4. `trendSide` 与 `classifyTrend` 在作用域未对齐时的两类反例见证（对应第 7 项）；
5. 无独立离开段排除一类点、以及一类点成立但不自动推出情形一的边界见证（对应第 8a 项）；
6. 小转大次级三类点非充分性见证，以及自由 `DivAnalysis` 下小级背驰加转折不自动蕴含次级三类点的见证（对应第 8c 项）；
7. 创新极值与力度减弱独立的全部四种布尔组合见证（对应第 8e 项）；
8. 下跌两枢在线趋势底背驰后未回拉第二中枢、在下方形成第三下跌中枢并续跌触发二次在线底背驰的判例见证（对应第 9a、9e 项）；
9. 创新极值四参照集读法补齐真值向量 `1101` 的分离见证（对应第 10 项）；
10. 目标陈述文件各带前提定理的前提可满足见证。

所有证明体均在内核中闭合，无未完证明或禁用构造。 -/

@[expose] public section

namespace ChanTest.DivergenceWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry Chan.Defs.Limits
open Chan.Proofs.DivergenceLimitsExtremeRef Chan.Proofs.ForceSpecBasics
open Chan.Audit.Separation.Fm82ThirdPoints
open ChanTest.SignalWitnesses

/-- 辅助构造：在规则 `rule` 下按精确价格序列匹配返回单个 `DivFrame`。 -/
def singleFrameAnalysis {rule : BlockRule.{0}} (depth : Nat) (h₀ : List ℚ)
    (f : DivFrame rule depth h₀) : DivAnalysis rule :=
  fun k h =>
    if hk : k = depth then
      if hh : h = h₀ then some (hk ▸ hh ▸ f) else none
    else none

/-- 辅助构造：在规则 `rule` 下按两个不同价格序列返回对应 `DivFrame`。 -/
def pairFrameAnalysis {rule : BlockRule.{0}} (depth : Nat)
    (h₁ : List ℚ) (f₁ : DivFrame rule depth h₁)
    (h₂ : List ℚ) (f₂ : DivFrame rule depth h₂) : DivAnalysis rule :=
  fun k h =>
    if hk : k = depth then
      if hh₁ : h = h₁ then some (hk ▸ hh₁ ▸ f₁)
      else if hh₂ : h = h₂ then some (hk ▸ hh₂ ▸ f₂)
      else none
    else none

/-- 辅助构造：在同一历史前缀上按两个不同层深返回对应 `DivFrame`。 -/
def twoDepthAnalysis {rule : BlockRule.{0}} (h₀ : List ℚ)
    (d₁ : Nat) (f₁ : DivFrame rule d₁ h₀)
    (d₂ : Nat) (f₂ : DivFrame rule d₂ h₀) : DivAnalysis rule :=
  fun k h =>
    if hh : h = h₀ then
      if hk₁ : k = d₁ then some (hk₁ ▸ hh ▸ f₁)
      else if hk₂ : k = d₂ then some (hk₂ ▸ hh ▸ f₂)
      else none
    else none

/-- 辅助构造：构造跨多格的原始有理数价格段。 -/
def mkMultiSeg (d : Dir) (i j : Nat) (hij : i ≤ j) (lo hi : ℚ) (hlh : lo ≤ hi)
    (en ex : ℚ) (hen : lo ≤ en ∧ en ≤ hi) (hex : lo ≤ ex ∧ ex ≤ hi) : Seg ℚ :=
  Seg.ofBounds d ⟨lo, hi, hlh⟩ ⟨i, j, hij⟩ en ex hen hex

/-- 通用手给规则：任意合法非空窗口 `[i, j)` 均返回级别 0 且已确认。 -/
def fm41AnyBlockRule : BlockRule.{0} where
  rank _ xs _ i j := if decide (i < j ∧ j ≤ xs.length) then some 0 else none
  confirmed _ xs _ i j := decide (i < j ∧ j ≤ xs.length)

/-! ### 一、卖侧（上涨趋势背驰）夹具、同前缀双延拓与情形一见证（第 2、5、6、8a、11 项） -/

/-- 卖侧（上涨趋势背驰）前缀价格序列（9 点）：段 0 至 2 成核 `[2, 4]`（外缘 `[1, 5]`），段 3 连接段 `2 → 12`（幅度 10），
段 4 至 6 成核 `[10, 12]`（外缘 `[9, 13]`），开放离开段 `[7, 8]` 为 `10 → 16`（幅度 6，创新高 16 且越过核上沿 12）。 -/
def sellTrendH : List ℚ := [4, 1, 5, 2, 12, 9, 13, 10, 16]
def sellTrendSteps : List (Seg ℚ) := legs [4, 1, 5, 2, 12, 9, 13, 10]
def sellTrendC1 : Center ℚ := (Center.window? sellTrendSteps 0 3).get (by decide +kernel)
def sellTrendC2 : Center ℚ := (Center.window? sellTrendSteps 4 7).get (by decide +kernel)

def sellTrendStage : Decomposition ℚ :=
  openStage sellTrendSteps 1 0 (by decide +kernel) [sellTrendC1, sellTrendC2]
    (by decide +kernel) (by decide +kernel)

/-- 卖侧（上涨趋势背驰）`DivFrame` 夹具（深度 1、规则 `noCapRule`、`opened := some 7`）。 -/
def sellTrendDivFrame : DivFrame noCapRule 1 sellTrendH where
  stage := sellTrendStage
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
    | ⟨4, _⟩ => decide +revert
    | ⟨5, _⟩ => decide +revert
    | ⟨6, _⟩ => decide +revert
  chronological := by decide +kernel
  opened := some 7
  boundary := by
    intro j hj
    simp only [Option.some.injEq] at hj
    subst j
    exact ⟨by decide, Or.inl (by decide +kernel)⟩

def sellTrendWin : ForceWindow :=
  ⟨⟨3, 4, by decide⟩, ⟨7, 8, by decide⟩, none, by decide⟩

def sellTrendSpec : ForceSpec :=
  ⟨sellTrendWin, pricePotential, .endpointDiff, .interiorOnly⟩

def sellTrendAnalysis : DivAnalysis noCapRule :=
  singleFrameAnalysis 1 sellTrendH sellTrendDivFrame

/-- 第 2 项具体见证（卖侧上涨趋势场景）：在同一前缀 `sellTrendH` 上在线背驰为真；
延拓 `[12]` 使落核确认 `DivTouchedCore` 与越沿确认 `DivConfirmed` 均为真；
延拓 `[17, 12]`（先刷新高点）与 `[14]`（未回核沿）均使 `DivConfirmed` 为假。
同时核验固定 `since = 0` 上 `TrendDiv = true` 而 `ConsolDiv = false`（满足第 5 项前提）。 -/
theorem wit_divConfirmed_not_prefix_determined :
    sellTrendC1.core.lo = 2 ∧ sellTrendC1.core.hi = 4 ∧
    sellTrendC2.core.lo = 10 ∧ sellTrendC2.core.hi = 12 ∧
    (trendWindow? sellTrendDivFrame 0 .up).isSome = true ∧
    TrendDiv noCapRule sellTrendAnalysis 1 0 sellTrendH .up sellTrendSpec .strict = true ∧
    ConsolDiv noCapRule sellTrendAnalysis 1 0 sellTrendH .up sellTrendSpec .strict = false ∧
    DivOnline noCapRule sellTrendAnalysis 1 0 sellTrendH .up sellTrendSpec .strict = true ∧
    DivTouchedCore noCapRule sellTrendAnalysis 1 0 sellTrendH [12] .up sellTrendSpec .strict = true ∧
    DivConfirmed noCapRule sellTrendAnalysis 1 0 sellTrendH [12] .up sellTrendSpec .strict = true ∧
    DivConfirmed noCapRule sellTrendAnalysis 1 0 sellTrendH [17, 12] .up sellTrendSpec .strict = false ∧
    DivConfirmed noCapRule sellTrendAnalysis 1 0 sellTrendH [14] .up sellTrendSpec .strict = false := by
  decide +kernel

/-- 卖侧上涨趋势加上回拉尾段 `[12]` 后的延拓价格列与完成块帧（用于情形一终结与一卖对齐核验）。 -/
def sellTrendExtH : List ℚ := sellTrendH ++ [12]
def sellTrendExtSteps : List (Seg ℚ) := legs sellTrendExtH
def sellTrendExtC1 : Center ℚ := (Center.window? sellTrendExtSteps 0 3).get (by decide +kernel)
def sellTrendExtC2 : Center ℚ := (Center.window? sellTrendExtSteps 4 7).get (by decide +kernel)

def sellTrendExtFinished : Finished sellTrendExtSteps where
  first := 0
  stop := 8
  bounded := by decide +kernel
  centers := [sellTrendExtC1, sellTrendExtC2]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel

def sellTrendExtStage : Decomposition ℚ where
  depth := 1
  rule := fm41AnyBlockRule
  steps := sellTrendExtSteps
  marks := [0, 8]
  ledger :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg sellTrendExtSteps[i.val]
      legal := by decide +kernel
      completed := [sellTrendExtFinished]
      aligned := rfl
      centers := [sellTrendExtC1, sellTrendExtC2]
      chronological := sellTrendExtFinished.ordered
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by
        intro b hb
        have he := List.mem_singleton.mp hb
        subst b
        decide +kernel
      origin := 8
      originBounded := by decide +kernel }
  closingDir? := fun i => sellTrendExtSteps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h

def sellTrendPreStageAny : Decomposition ℚ where
  depth := 1
  rule := fm41AnyBlockRule
  steps := sellTrendSteps
  marks := [0]
  ledger :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg sellTrendSteps[i.val]
      legal := by decide +kernel
      completed := []
      aligned := rfl
      centers := [sellTrendC1, sellTrendC2]
      chronological := by decide +kernel
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by simp
      origin := 0
      originBounded := by decide +kernel }
  closingDir? := fun i => sellTrendSteps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h

def sellTrendPreFrameAny : DivFrame fm41AnyBlockRule 1 sellTrendH where
  stage := sellTrendPreStageAny
  atRule := rfl
  atDepth := rfl
  observed := sellTrendDivFrame.observed
  chronological := sellTrendDivFrame.chronological
  opened := some 7
  boundary := sellTrendDivFrame.boundary

def sellTrendExtFrameAny : DivFrame fm41AnyBlockRule 1 sellTrendExtH where
  stage := sellTrendExtStage
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
    | ⟨4, _⟩ => decide +revert
    | ⟨5, _⟩ => decide +revert
    | ⟨6, _⟩ => decide +revert
    | ⟨7, _⟩ => decide +revert
    | ⟨8, _⟩ => decide +revert
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; simp at hj

def sellTrendPairAnalysis : DivAnalysis fm41AnyBlockRule :=
  pairFrameAnalysis 1 sellTrendH sellTrendPreFrameAny sellTrendExtH sellTrendExtFrameAny

/-- 卖侧情形一终结与一卖同位见证，同时满足 `confirmedCase_divergentExit_has_independent_exit`
与 `trendEndClassify_disjoint` 的全部前提。 -/
theorem wit_sellTrend_divergentExit_and_firstSell :
    confirmedCase? fm41AnyBlockRule sellTrendPairAnalysis 1 0 sellTrendH [12] .up sellTrendSpec .strict =
      some .divergentExit ∧
    trendEndClassify fm41AnyBlockRule sellTrendPairAnalysis 1 0 sellTrendH [12] .up sellTrendSpec .strict
      .divergentExit = true ∧
    trendEndClassify fm41AnyBlockRule sellTrendPairAnalysis 1 0 sellTrendH [12] .up sellTrendSpec .strict
      .internalReversal = false ∧
    trendEndClassify fm41AnyBlockRule sellTrendPairAnalysis 1 0 sellTrendH [12] .up sellTrendSpec .strict
      .reverseThird = false ∧
    sellTrendExtC2.stop < sellTrendExtFinished.stop ∧
    isFirstSell sellTrendExtStage (divJudge ⟨pricePotential, .endpointDiff, .interiorOnly⟩ .strict sellTrendExtH) 8 =
      true := by
  decide +kernel

/-! ### 二、非退化多点原始价格 `DivFrame` 与跨级别区间套夹具（第 8d、11 项） -/

/-- 21 点多格原始价格序列：每段跨 2 至 4 格，内部含折返采样点，段端点不等于全部原始价格采样。
段 0 至 2（下标 0 至 6）成核 `[2, 4]`（外缘 `[1, 5]`）；段 3（下标 6 至 10：`2, 7, 5, 10, 14`）为连接段 `b`；
段 4 至 6（下标 10 至 16）成核 `[12, 14]`（外缘 `[11, 16]`）；
开放离开段 `c`（下标 16 至 20：`12, 15, 13, 17, 18`）创新高 18 且力度弱于 `b`。 -/
def multiBarH : List ℚ :=
  [4, 3, 1, 2, 5, 4, 2, 7, 5, 10, 14, 13, 11, 13, 16, 14, 12, 15, 13, 17, 18]

def multiBarSteps : List (Seg ℚ) :=
  [ mkMultiSeg .down 0  2  (by decide) 1  4  (by decide) 4  1  (by decide) (by decide)
  , mkMultiSeg .up   2  4  (by decide) 1  5  (by decide) 1  5  (by decide) (by decide)
  , mkMultiSeg .down 4  6  (by decide) 2  5  (by decide) 5  2  (by decide) (by decide)
  , mkMultiSeg .up   6  10 (by decide) 2  14 (by decide) 2  14 (by decide) (by decide)
  , mkMultiSeg .down 10 12 (by decide) 11 14 (by decide) 14 11 (by decide) (by decide)
  , mkMultiSeg .up   12 14 (by decide) 11 16 (by decide) 11 16 (by decide) (by decide)
  , mkMultiSeg .down 14 16 (by decide) 12 16 (by decide) 16 12 (by decide) (by decide) ]

def multiBarC1 : Center ℚ := (Center.window? multiBarSteps 0 3).get (by decide +kernel)
def multiBarC2 : Center ℚ := (Center.window? multiBarSteps 4 7).get (by decide +kernel)

def multiBarStage : Decomposition ℚ :=
  openStage multiBarSteps 1 0 (by decide +kernel) [multiBarC1, multiBarC2]
    (by decide +kernel) (by decide +kernel)

/-- 非退化多点原始价格序列 `DivFrame` 夹具（深度 1、`opened := some 16`）。 -/
def multiBarDivFrame : DivFrame noCapRule 1 multiBarH where
  stage := multiBarStage
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
    | ⟨4, _⟩ => decide +revert
    | ⟨5, _⟩ => decide +revert
    | ⟨6, _⟩ => decide +revert
  chronological := by decide +kernel
  opened := some 16
  boundary := by
    intro j hj
    simp only [Option.some.injEq] at hj
    subst j
    exact ⟨by decide, Or.inl (by decide +kernel)⟩

def multiBarWin : ForceWindow :=
  ⟨⟨6, 10, by decide⟩, ⟨16, 20, by decide⟩, none, by decide⟩

def multiBarSpecEp : ForceSpec :=
  ⟨multiBarWin, pricePotential, .endpointDiff, .interiorOnly⟩

def multiBarSpecPv : ForceSpec :=
  ⟨multiBarWin, pricePotential, .posVar, .interiorOnly⟩

def multiBarSpecSpd : ForceSpec :=
  ⟨multiBarWin, unitSpeedPotential, .posVar, .interiorOnly⟩

/-- 用于测斜率的完成离开段 `c`（下标 16 至 20，由 12 到 18，历时 4 格，斜率 `3 / 2`）。 -/
def multiBarSegC : Seg ℚ :=
  mkMultiSeg .up 16 20 (by decide) 12 18 (by decide) 12 18 (by decide) (by decide)

def multiBarSegB : Seg ℚ :=
  mkMultiSeg .up 6 10 (by decide) 2 14 (by decide) 2 14 (by decide) (by decide)

/-- 在 `multiBarH` 上的底层（深度 0）细粒度分解帧：包含真子跨度 `[18, 20]`（位于顶层背驰段 `[16, 20]` 内部且右端钉在当下 20）。 -/
def multiBarLowSteps : List (Seg ℚ) :=
  [ mkMultiSeg .up   16 17 (by decide) 12 15 (by decide) 12 15 (by decide) (by decide)
  , mkMultiSeg .down 17 18 (by decide) 13 15 (by decide) 15 13 (by decide) (by decide)
  , mkMultiSeg .up   18 20 (by decide) 13 18 (by decide) 13 18 (by decide) (by decide) ]

def multiBarLowStage : Decomposition ℚ :=
  openStage multiBarLowSteps 0 0 (by decide +kernel) [] (by simp) (by simp)

def multiBarLowFrame : DivFrame noCapRule 0 multiBarH where
  stage := multiBarLowStage
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; simp at hj

/-- 跨级别双层分析器：深度 1 为 `multiBarDivFrame`，深度 0 为 `multiBarLowFrame`。 -/
def multiBarNestAnalysis : DivAnalysis noCapRule :=
  twoDepthAnalysis multiBarH 1 multiBarDivFrame 0 multiBarLowFrame

/-- 非退化多点夹具与跨级别区间套夹具见证：
端点差与正变差读数互不退化（`(12, 6)` 对 `(14, 8)`），单位速度正变差 `(14, 11)` 与段斜率 `(3, 3 / 2)` 均非退化，
三种配方均使 `TrendDiv` 为真；且深度 1 与深度 0 构成满足 `StrictNestedDivChain` 与 `NestedDivChain` 的双层区间套链。 -/
theorem wit_fixture_multibar_nondegenerate_and_nested :
    evalForce multiBarSpecEp multiBarH .up .earlier = some 12 ∧
    evalForce multiBarSpecEp multiBarH .up .later = some 6 ∧
    evalForce multiBarSpecPv multiBarH .up .earlier = some 14 ∧
    evalForce multiBarSpecPv multiBarH .up .later = some 8 ∧
    evalForce multiBarSpecSpd multiBarH .up .earlier = some 14 ∧
    evalForce multiBarSpecSpd multiBarH .up .later = some 11 ∧
    segSlope multiBarSegB (DirectedEndpoints.fromSeg multiBarSegB) (by decide) = 3 ∧
    segSlope multiBarSegC (DirectedEndpoints.fromSeg multiBarSegC) (by decide) = 3 / 2 ∧
    TrendDiv noCapRule multiBarNestAnalysis 1 0 multiBarH .up multiBarSpecEp .strict = true ∧
    TrendDiv noCapRule multiBarNestAnalysis 1 0 multiBarH .up multiBarSpecPv .strict = true ∧
    TrendDiv noCapRule multiBarNestAnalysis 1 0 multiBarH .up multiBarSpecSpd .strict = true ∧
    DivSegment noCapRule multiBarNestAnalysis 1 0 multiBarH .up multiBarSpecPv .strict ⟨16, 20, by decide⟩ = true ∧
    NestedDivChain noCapRule multiBarNestAnalysis 0 multiBarH .up multiBarSpecPv .strict
      [(1, ⟨16, 20, by decide⟩), (0, ⟨18, 20, by decide⟩)] = true ∧
    StrictNestedDivChain noCapRule multiBarNestAnalysis 0 multiBarH .up multiBarSpecPv .strict
      [(1, ⟨16, 20, by decide⟩), (0, ⟨18, 20, by decide⟩)] = true := by
  decide +kernel

/-! ### 三、趋势终结三标签不穷尽见证（第 6 项）与无独立 c 段一类点边界见证（第 8a 项） -/

/-- 非背驰上涨趋势接盘整完成块的价格序列（12 点）：
段 0 至 2 成核 `[2, 4]`；段 3 连接段 `2 → 10`（幅度 8）；段 4 至 6 成核 `[8, 10]`；
段 7 离开段 `8 → 19`（幅度 11 > 8，不背驰）；随后段 8 至 10（`19 → 13 → 16 → 14`）构成新盘整块（核 `[14, 16]`，位于 C2 之上故无向下三类点）。 -/
def nonExhPreH : List ℚ := [4, 1, 5, 2, 10, 7, 11, 8, 19]
def nonExhTail : List ℚ := [13, 16, 14]
def nonExhFullH : List ℚ := nonExhPreH ++ nonExhTail
def nonExhPreSteps : List (Seg ℚ) := legs [4, 1, 5, 2, 10, 7, 11, 8]
def nonExhFullSteps : List (Seg ℚ) := legs nonExhFullH
def nonExhC1 : Center ℚ := (Center.window? nonExhPreSteps 0 3).get (by decide +kernel)
def nonExhC2 : Center ℚ := (Center.window? nonExhPreSteps 4 7).get (by decide +kernel)
def nonExhFullC1 : Center ℚ := (Center.window? nonExhFullSteps 0 3).get (by decide +kernel)
def nonExhFullC2 : Center ℚ := (Center.window? nonExhFullSteps 4 7).get (by decide +kernel)
def nonExhFullC3 : Center ℚ := (Center.window? nonExhFullSteps 8 11).get (by decide +kernel)

def nonExhFinA : Finished nonExhFullSteps where
  first := 0
  stop := 8
  bounded := by decide +kernel
  centers := [nonExhFullC1, nonExhFullC2]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel

def nonExhFinB : Finished nonExhFullSteps where
  first := 8
  stop := 11
  bounded := by decide +kernel
  centers := [nonExhFullC3]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel

def nonExhPreStage : Decomposition ℚ where
  depth := 1
  rule := fm41AnyBlockRule
  steps := nonExhPreSteps
  marks := [0]
  ledger :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg nonExhPreSteps[i.val]
      legal := by decide +kernel
      completed := []
      aligned := rfl
      centers := [nonExhC1, nonExhC2]
      chronological := by decide +kernel
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by simp
      origin := 0
      originBounded := by decide +kernel }
  closingDir? := fun i => nonExhPreSteps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h

def nonExhFullStage : Decomposition ℚ where
  depth := 1
  rule := fm41AnyBlockRule
  steps := nonExhFullSteps
  marks := [0, 8, 11]
  ledger :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg nonExhFullSteps[i.val]
      legal := by decide +kernel
      completed := [nonExhFinA, nonExhFinB]
      aligned := rfl
      centers := [nonExhFullC1, nonExhFullC2, nonExhFullC3]
      chronological := by decide +kernel
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · decide +kernel
        · have he := List.mem_singleton.mp hb; subst b; decide +kernel
      origin := 8
      originBounded := by decide +kernel }
  closingDir? := fun i => nonExhFullSteps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h

def nonExhPreFrame : DivFrame fm41AnyBlockRule 1 nonExhPreH where
  stage := nonExhPreStage
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
    | ⟨4, _⟩ => decide +revert
    | ⟨5, _⟩ => decide +revert
    | ⟨6, _⟩ => decide +revert
  chronological := by decide +kernel
  opened := some 7
  boundary := by
    intro j hj
    simp only [Option.some.injEq] at hj
    subst j
    exact ⟨by decide, Or.inl (by decide +kernel)⟩

def nonExhFullFrame : DivFrame fm41AnyBlockRule 1 nonExhFullH where
  stage := nonExhFullStage
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
    | ⟨4, _⟩ => decide +revert
    | ⟨5, _⟩ => decide +revert
    | ⟨6, _⟩ => decide +revert
    | ⟨7, _⟩ => decide +revert
    | ⟨8, _⟩ => decide +revert
    | ⟨9, _⟩ => decide +revert
    | ⟨10, _⟩ => decide +revert
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; simp at hj

def nonExhAnalysis : DivAnalysis fm41AnyBlockRule :=
  pairFrameAnalysis 1 nonExhPreH nonExhPreFrame nonExhFullH nonExhFullFrame

def nonExhSpec : ForceSpec :=
  ⟨⟨⟨3, 4, by decide⟩, ⟨7, 8, by decide⟩, none, by decide⟩, pricePotential, .endpointDiff, .interiorOnly⟩

/-- 第 6 项不穷尽见证（并满足第 8b 项 `oldTrend?` 前提）：延拓后已形成相邻上涨完成块与盘整完成块、
`oldTrend?` 在转折点 8 非空，但 `trendEndClassify` 对三个终结标签均返回 `false`（`confirmedCase? = none`）。 -/
theorem wit_trendEndClassify_nonexhaustive :
    classifyTrend nonExhFinA = some .uptrend ∧
    classifyTrend nonExhFinB = some .consolidation ∧
    nonExhFinA.stop = nonExhFinB.first ∧
    oldTrend? nonExhFullStage .up 8 = some ⟨0, 8, by decide⟩ ∧
    confirmedCase? fm41AnyBlockRule nonExhAnalysis 1 0 nonExhPreH nonExhTail .up nonExhSpec .strict = none ∧
    trendEndClassify fm41AnyBlockRule nonExhAnalysis 1 0 nonExhPreH nonExhTail .up nonExhSpec .strict
      .divergentExit = false ∧
    trendEndClassify fm41AnyBlockRule nonExhAnalysis 1 0 nonExhPreH nonExhTail .up nonExhSpec .strict
      .internalReversal = false ∧
    trendEndClassify fm41AnyBlockRule nonExhAnalysis 1 0 nonExhPreH nonExhTail .up nonExhSpec .strict
      .reverseThird = false := by
  decide +kernel

/-- 无独立离开段 `c` 的两枢上涨完成块（`stop = sellTrendC2.stop = 7`）。 -/
def noExitFin : Finished sellTrendSteps where
  first := 0
  stop := 7
  bounded := by decide +kernel
  centers := [sellTrendC1, sellTrendC2]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel

def noExitStage : Decomposition ℚ where
  depth := 1
  rule := fm41AnyBlockRule
  steps := sellTrendSteps
  marks := [0, 7]
  ledger :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg sellTrendSteps[i.val]
      legal := by decide +kernel
      completed := [noExitFin]
      aligned := rfl
      centers := [sellTrendC1, sellTrendC2]
      chronological := noExitFin.ordered
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by
        intro b hb
        have he := List.mem_singleton.mp hb; subst b; decide +kernel
      origin := 7
      originBounded := by decide +kernel }
  closingDir? := fun i => sellTrendSteps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h

/-- 第 8a 项边界见证（手给输入）：在无独立离开段（`noExitFin.stop = sellTrendC2.stop = 7`）的上涨趋势完成块上，
即使使用常真力度判定 `constTrueJudge`，`isFirstSell noExitStage constTrueJudge 7` 仍为 `false`。 -/
theorem wit_firstPoint_and_confirmedCase_boundaries :
    classifyTrend noExitFin = some .uptrend ∧
    noExitFin.centers.getLast? = some sellTrendC2 ∧
    noExitFin.stop ≤ sellTrendC2.stop ∧
    isFirstSell noExitStage constTrueJudge 7 = false := by
  decide +kernel

/-! ### 四、`trendSide` 与 `classifyTrend` 对齐失败的反例见证（第 7 项） -/

/-- 单枢完成块（段 0 至 3 覆盖 `sellTrendC1`），用于构造「块为盘整但同作用域账本含两枢」的不对齐反例。 -/
def singleCenterFin : Finished sellTrendSteps where
  first := 0
  stop := 4
  bounded := by decide +kernel
  centers := [sellTrendC1]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel

/-- 第 7 项对齐条件不成立时的两类反例：
1. `noExitStage` 在 `marks = [0, 7]` 下，当查询长度 `n = 9` 时（末段下标 6 的 `source.last = 7`，满足 `7 + 1 < 9`），
   `sameScope noExitStage 0 9 = []` 被切点清空，此时 `classifyTrend noExitFin = some .uptrend` 而 `trendSide .up (sameScope noExitStage 0 9) = false`；
2. `sellTrendStage` 在无切点作用域下含两枢 `[sellTrendC1, sellTrendC2]`，而子块 `singleCenterFin` 仅含单枢，
   此时 `classifyTrend singleCenterFin = some .consolidation` 而 `trendSide .up (sameScope sellTrendStage 0 9) = true`；
3. 对齐成立时（`sameScope sellTrendStage 0 9 = noExitFin.centers`）二者同输出为 `true`。 -/
theorem wit_trendSide_classifyTrend_alignment_and_counterexamples :
    classifyTrend noExitFin = some .uptrend ∧
    sameScope noExitStage 0 9 = [] ∧
    trendSide .up (sameScope noExitStage 0 9) = false ∧
    classifyTrend singleCenterFin = some .consolidation ∧
    sameScope sellTrendStage 0 9 = [sellTrendC1, sellTrendC2] ∧
    trendSide .up (sameScope sellTrendStage 0 9) = true ∧
    sameScope sellTrendStage 0 9 = noExitFin.centers ∧
    trendSide .up (sameScope sellTrendStage 0 9) = decide (classifyTrend noExitFin = some (trendKind .up)) := by
  decide +kernel

/-! ### 五、小转大非充分性与自由 `DivAnalysis` 强版分离见证（第 8c 项） -/

/-- 把卖侧背驰帧放到深度 0（仅改层深字段）以充当小级别背驰帧。 -/
def sellTrendPreStage0 : Decomposition ℚ where
  depth := 0
  rule := fm41AnyBlockRule
  steps := sellTrendSteps
  marks := [0]
  ledger :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg sellTrendSteps[i.val]
      legal := by decide +kernel
      completed := []
      aligned := rfl
      centers := [sellTrendC1, sellTrendC2]
      chronological := by decide +kernel
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by simp
      origin := 0
      originBounded := by decide +kernel }
  closingDir? := fun i => sellTrendSteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl

def sellTrendPreFrame0 : DivFrame fm41AnyBlockRule 0 sellTrendH where
  stage := sellTrendPreStage0
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
    | ⟨4, _⟩ => decide +revert
    | ⟨5, _⟩ => decide +revert
    | ⟨6, _⟩ => decide +revert
  chronological := by decide +kernel
  opened := some 7
  boundary := by
    intro j hj
    simp only [Option.some.injEq] at hj
    subst j
    exact ⟨by decide, Or.inl (by decide +kernel)⟩

/-- 复用 `sellTrendH` 配延拓 `[12, 16, 14]`：长度 12，前 9 点在线背驰并在第 1 步延拓 `[12]` 获 `DivConfirmed`。 -/
def smallTurnTail : List ℚ := [12, 16, 14]
def smallTurnFullH : List ℚ := sellTrendH ++ smallTurnTail
def smallTurnFullSteps : List (Seg ℚ) := legs smallTurnFullH
def smallTurnC1 : Center ℚ := (Center.window? smallTurnFullSteps 0 3).get (by decide +kernel)
def smallTurnC2 : Center ℚ := (Center.window? smallTurnFullSteps 4 7).get (by decide +kernel)
def smallTurnC3 : Center ℚ := (Center.window? smallTurnFullSteps 8 11).get (by decide +kernel)

def smallTurnFinA : Finished smallTurnFullSteps where
  first := 0
  stop := 8
  bounded := by decide +kernel
  centers := [smallTurnC1, smallTurnC2]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel

def smallTurnFinB : Finished smallTurnFullSteps where
  first := 8
  stop := 11
  bounded := by decide +kernel
  centers := [smallTurnC3]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel

def smallTurnBigStage : Decomposition ℚ where
  depth := 1
  rule := fm41AnyBlockRule
  steps := smallTurnFullSteps
  marks := [0, 8, 11]
  ledger :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg smallTurnFullSteps[i.val]
      legal := by decide +kernel
      completed := [smallTurnFinA, smallTurnFinB]
      aligned := rfl
      centers := [smallTurnC1, smallTurnC2, smallTurnC3]
      chronological := by decide +kernel
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · decide +kernel
        · have he := List.mem_singleton.mp hb; subst b; decide +kernel
      origin := 8
      originBounded := by decide +kernel }
  closingDir? := fun i => smallTurnFullSteps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h

def smallTurnBigFrame : DivFrame fm41AnyBlockRule 1 smallTurnFullH where
  stage := smallTurnBigStage
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
    | ⟨4, _⟩ => decide +revert
    | ⟨5, _⟩ => decide +revert
    | ⟨6, _⟩ => decide +revert
    | ⟨7, _⟩ => decide +revert
    | ⟨8, _⟩ => decide +revert
    | ⟨9, _⟩ => decide +revert
    | ⟨10, _⟩ => decide +revert
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; simp at hj

def smallTurnSubNoCenterStage : Decomposition ℚ where
  depth := 0
  rule := fm41AnyBlockRule
  steps := smallTurnFullSteps
  marks := [0]
  ledger :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg smallTurnFullSteps[i.val]
      legal := by decide +kernel
      completed := []
      aligned := rfl
      centers := []
      chronological := by simp
      actual := by simp
      respectsCuts := by simp
      accounts := by simp
      origin := 0
      originBounded := by decide +kernel }
  closingDir? := fun i => smallTurnFullSteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl

def smallTurnSubNoCenterFrame : DivFrame fm41AnyBlockRule 0 smallTurnFullH where
  stage := smallTurnSubNoCenterStage
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
    | ⟨4, _⟩ => decide +revert
    | ⟨5, _⟩ => decide +revert
    | ⟨6, _⟩ => decide +revert
    | ⟨7, _⟩ => decide +revert
    | ⟨8, _⟩ => decide +revert
    | ⟨9, _⟩ => decide +revert
    | ⟨10, _⟩ => decide +revert
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; simp at hj

def smallTurnNoSubThirdAnalysis : DivAnalysis fm41AnyBlockRule :=
  fun k h =>
    if hk0 : k = 0 then
      if hh1 : h = sellTrendH then some (hk0 ▸ hh1 ▸ sellTrendPreFrame0)
      else if hh2 : h = smallTurnFullH then some (hk0 ▸ hh2 ▸ smallTurnSubNoCenterFrame)
      else none
    else if hk1 : k = 1 then
      if hh2 : h = smallTurnFullH then some (hk1 ▸ hh2 ▸ smallTurnBigFrame)
      else none
    else none

/-- 在 `Fm83Turn.analyseW3` 的大级延拓帧位置去掉大级转折（返回 `none`），保持小级确认背驰与次级反向三类点不变，
用于见证次级反向三类点加小级背驰不是大级转折的充分条件。 -/
def noBigTurnW3Analysis : DivAnalysis Chan.Audit.Separation.Fm83Turn.anySeededRule :=
  fun k h =>
    if k = 1 then none
    else Chan.Audit.Separation.Fm83Turn.analyseW3 k h

/-- 第 8c 项自由 `DivAnalysis` 强版分离见证、非充分性见证与前提可满足见证：
1. 在 `smallTurnNoSubThirdAnalysis` 上，深度 0 出现 `DivConfirmed = true` 且深度 1 出现 `oldTrend? = some [0, 8]`，
   但次级延拓帧无满足条件的反向三类点，`SmallDivTriggersBigTurn = false`；
2. 在 `noBigTurnW3Analysis` 上，小级 `DivConfirmed = true` 且次级最后中枢出现反向三类点（同 `analyseW3`），
   但大级无转折认证，`SmallDivTriggersBigTurn = false`；
3. 复用基线 `Chan.Audit.Separation.Fm83Turn.analyseW3` 确认 `SmallDivTriggersBigTurn = true` 的前提可满足实例。 -/
theorem wit_smallToBig_separation_and_premise :
    DivConfirmed fm41AnyBlockRule smallTurnNoSubThirdAnalysis 0 0 sellTrendH (smallTurnTail.take 1)
      .up sellTrendSpec .strict = true ∧
    oldTrend? smallTurnBigFrame.stage .up 8 = some ⟨0, 8, by decide⟩ ∧
    subBreak smallTurnSubNoCenterFrame.stage ⟨0, 8, by decide⟩ 8 .down true = false ∧
    SmallDivTriggersBigTurn fm41AnyBlockRule smallTurnNoSubThirdAnalysis 0 1 0 8 sellTrendH smallTurnTail
      .up sellTrendSpec .strict = false ∧
    (List.range Chan.Audit.Separation.Fm83Turn.tailW3.length).any (fun n =>
      DivConfirmed Chan.Audit.Separation.Fm83Turn.anySeededRule noBigTurnW3Analysis 0 0
        Chan.Audit.Separation.Fm83Turn.hW3 (Chan.Audit.Separation.Fm83Turn.tailW3.take (n + 1))
        .up Chan.Audit.Separation.Fm83Turn.specW1 .strict) = true ∧
    SmallDivTriggersBigTurn Chan.Audit.Separation.Fm83Turn.anySeededRule noBigTurnW3Analysis 0 1 0 13
      Chan.Audit.Separation.Fm83Turn.hW3 Chan.Audit.Separation.Fm83Turn.tailW3
      .up Chan.Audit.Separation.Fm83Turn.specW1 .strict = false ∧
    SmallDivTriggersBigTurn Chan.Audit.Separation.Fm83Turn.anySeededRule
      Chan.Audit.Separation.Fm83Turn.analyseW3 0 1 0 13
      Chan.Audit.Separation.Fm83Turn.hW3 Chan.Audit.Separation.Fm83Turn.tailW3
      .up Chan.Audit.Separation.Fm83Turn.specW1 .strict = true := by
  decide +kernel

/-! ### 六、创新极值与力度减弱独立的四种组合见证（第 8e 项） -/

def indepWin : ForceWindow :=
  ⟨⟨0, 1, by decide⟩, ⟨2, 3, by decide⟩, none, by decide⟩

def indepSpec : ForceSpec :=
  ⟨indepWin, pricePotential, .endpointDiff, .interiorOnly⟩

def indepHTT : List ℚ := [0, 10, 8, 12]
def indepHTF : List ℚ := [0, 5, 4, 12]
def indepHFT : List ℚ := [0, 10, 5, 9]
def indepHFF : List ℚ := [0, 10, -2, 10]

/-- 第 8e 项见证：在同一比较窗 `[0, 1]` 与 `[2, 3]` 及同一端点差力度配置 `indepSpec` 上，
`(MakesNewExtreme, forceWeaker)` 的全部四种布尔组合 `(T, T)`、`(T, F)`、`(F, T)`、`(F, F)` 均各有具体价格序列实现，
且严格档与非严格档的结果一致。 -/
theorem wit_extreme_force_four_combinations :
    (MakesNewExtreme indepHTT .up indepWin.earlier indepWin.later = true ∧
     forceWeaker .strict indepSpec indepHTT .up = true ∧
     forceWeaker .nonStrict indepSpec indepHTT .up = true) ∧
    (MakesNewExtreme indepHTF .up indepWin.earlier indepWin.later = true ∧
     forceWeaker .strict indepSpec indepHTF .up = false ∧
     forceWeaker .nonStrict indepSpec indepHTF .up = false) ∧
    (MakesNewExtreme indepHFT .up indepWin.earlier indepWin.later = false ∧
     forceWeaker .strict indepSpec indepHFT .up = true ∧
     forceWeaker .nonStrict indepSpec indepHFT .up = true) ∧
    (MakesNewExtreme indepHFF .up indepWin.earlier indepWin.later = false ∧
     forceWeaker .strict indepSpec indepHFF .up = false ∧
     forceWeaker .nonStrict indepSpec indepHFF .up = false) := by
  decide +kernel

/-! ### 七、背了又背与两枢底背驰不回拉而形成第三下跌中枢判例（第 9a、9e 项） -/

/-- 下跌两枢在线底背驰前缀 `backH1`（9 点）：
段 0 至 2 成核 `[26, 28]`（外缘 `[25, 29]`）；段 3 连接段 `28 → 18`（幅度 10）；
段 4 至 6 成核 `[18, 20]`（外缘 `[17, 21]`，与第一枢严格下移分离）；
开放离开段 `[7, 8]` 为 `20 → 14`（幅度 6 < 10，创新低 14 且低于第二枢核下沿 18）。 -/
def backH1 : List ℚ := [26, 29, 25, 28, 18, 21, 17, 20, 14]

/-- 延拓尾段 `backTail = [16, 13, 15, 11]`：全程最高点 16 < 18（第二枢核下沿），
从未回拉第二枢，反而在下方形成第三下跌中枢（核 `[14, 15]`、外缘 `[13, 16]`，与第二枢外缘 `[17, 21]` 严格分离），
并在开放段 `[11, 12]`（`15 → 11`，幅度 4 < 6）上再次触发在线趋势底背驰。 -/
def backTail : List ℚ := [16, 13, 15, 11]
def backH2 : List ℚ := backH1 ++ backTail

def backSteps1 : List (Seg ℚ) := legs [26, 29, 25, 28, 18, 21, 17, 20]
def backSteps2 : List (Seg ℚ) := legs [26, 29, 25, 28, 18, 21, 17, 20, 14, 16, 13, 15]

def back1C1 : Center ℚ := (Center.window? backSteps1 0 3).get (by decide +kernel)
def back1C2 : Center ℚ := (Center.window? backSteps1 4 7).get (by decide +kernel)
def back2C1 : Center ℚ := (Center.window? backSteps2 0 3).get (by decide +kernel)
def back2C2 : Center ℚ := (Center.window? backSteps2 4 7).get (by decide +kernel)
def back2C3 : Center ℚ := (Center.window? backSteps2 8 11).get (by decide +kernel)

def backStage1 : Decomposition ℚ :=
  openStage backSteps1 1 0 (by decide +kernel) [back1C1, back1C2]
    (by decide +kernel) (by decide +kernel)

def backStage2 : Decomposition ℚ :=
  openStage backSteps2 1 0 (by decide +kernel) [back2C1, back2C2, back2C3]
    (by decide +kernel) (by decide +kernel)

def backFrame1 : DivFrame noCapRule 1 backH1 where
  stage := backStage1
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
    | ⟨4, _⟩ => decide +revert
    | ⟨5, _⟩ => decide +revert
    | ⟨6, _⟩ => decide +revert
  chronological := by decide +kernel
  opened := some 7
  boundary := by
    intro j hj
    simp only [Option.some.injEq] at hj
    subst j
    exact ⟨by decide, Or.inl (by decide +kernel)⟩

def backFrame2 : DivFrame noCapRule 1 backH2 where
  stage := backStage2
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
    | ⟨4, _⟩ => decide +revert
    | ⟨5, _⟩ => decide +revert
    | ⟨6, _⟩ => decide +revert
    | ⟨7, _⟩ => decide +revert
    | ⟨8, _⟩ => decide +revert
    | ⟨9, _⟩ => decide +revert
    | ⟨10, _⟩ => decide +revert
  chronological := by decide +kernel
  opened := some 11
  boundary := by
    intro j hj
    simp only [Option.some.injEq] at hj
    subst j
    exact ⟨by decide, Or.inl (by decide +kernel)⟩

def backAnalysis : DivAnalysis noCapRule :=
  pairFrameAnalysis 1 backH1 backFrame1 backH2 backFrame2

def backSpec1 : ForceSpec :=
  ⟨⟨⟨3, 4, by decide⟩, ⟨7, 8, by decide⟩, none, by decide⟩, pricePotential, .endpointDiff, .interiorOnly⟩

def backSpec2 : ForceSpec :=
  ⟨⟨⟨7, 8, by decide⟩, ⟨11, 12, by decide⟩, none, by decide⟩, pricePotential, .endpointDiff, .interiorOnly⟩

/-- 第 9a、9e 项判例见证：同一条下跌路径在两枢前缀 `backH1` 上触发在线趋势底背驰，
延拓 `backTail` 未回拉第二中枢核下沿 18（`DivConfirmed = false`），反而在下方走出严格下移的第三下跌中枢，
并在延拓前缀 `backH2` 上再次触发在线趋势底背驰（背了又背）。 -/
theorem wit_double_divergence_and_third_center_case :
    back1C2.core.lo = 18 ∧ back2C3.core.lo = 14 ∧ back2C3.core.hi = 15 ∧
    trendSide .down [back1C1, back1C2] = true ∧
    TrendDiv noCapRule backAnalysis 1 0 backH1 .down backSpec1 .strict = true ∧
    DivOnline noCapRule backAnalysis 1 0 backH1 .down backSpec1 .strict = true ∧
    backTail.all (fun p => decide (p < back1C2.core.lo)) = true ∧
    DivConfirmed noCapRule backAnalysis 1 0 backH1 backTail .down backSpec1 .strict = false ∧
    trendSide .down [back2C1, back2C2, back2C3] = true ∧
    TrendDiv noCapRule backAnalysis 1 0 backH2 .down backSpec2 .strict = true ∧
    DivOnline noCapRule backAnalysis 1 0 backH2 .down backSpec2 .strict = true := by
  decide +kernel

/-! ### 八、创新极值参照集四读法补齐真值向量 `1101`（第 10 项） -/

/-- 与 `ChanTest.Fm2556ExtremeRefWitnesses` 互补的真值向量 `1101` 价格序列与窗口：
锚覆盖 `[0, 3]` 早于走势起点 `trendStart = 2` 且含高点 25，使 C1、C2、C4 为真而 C3 为假。 -/
def extRef1101H : List ℚ := [18, 25, 18, 22, 19, 24]
def extRef1101W : ForceWindow :=
  ⟨⟨2, 3, by decide⟩, ⟨4, 5, by decide⟩, some (⟨0, 3, by decide⟩, ⟨18, 20, by decide⟩), by decide⟩

/-- 第 10 项补缺见证（真值向量 `1101`，分离 `C4 = true` 与 `C3 = false`）：窗口 `extRef1101W` 是手给的抽象窗，
锚覆盖早于前比较段起点。由分解生成的趋势窗上锚覆盖落在两比较段之间，`c2_imp_c3_of_cover_within` 给出 C2 蕴含 C3，
这一向量在那里不可达。 -/
theorem wit_extremeRef_1101_c4_true_c3_false :
    makesNewExtremeWith .earlierOnly     2 extRef1101H .up extRef1101W = true ∧
    makesNewExtremeWith .betweenSegments 2 extRef1101H .up extRef1101W = true ∧
    makesNewExtremeWith .earlierAndCover 2 extRef1101H .up extRef1101W = false ∧
    makesNewExtremeWith .sinceTrendStart 2 extRef1101H .up extRef1101W = true := by
  decide +kernel

/-! ### 九、第 1 项与各带前提目标陈述的前提可满足见证 -/

/-- 两条在下标 8 及之前逐项相同、下标 9 不同的无限路径（用于第 1 项前提满足验证）。 -/
def pathA (t : Nat) : ℚ := sellTrendH.getD t 0
def pathB (t : Nat) : ℚ := (sellTrendH ++ [99]).getD t 0

/-- 卖侧趋势完成帧 `sellTrendExtStage` 逐点取负构造的镜像分解（用于验证 `DivJudgeMirrorEquiv` 内层前提可满足）。 -/
def mirrorExtH : List ℚ := sellTrendExtH.map Neg.neg
def mirrorExtSteps : List (Seg ℚ) := legs mirrorExtH
def mirrorExtC1 : Center ℚ := (Center.window? mirrorExtSteps 0 3).get (by decide +kernel)
def mirrorExtC2 : Center ℚ := (Center.window? mirrorExtSteps 4 7).get (by decide +kernel)

def mirrorExtFinished : Finished mirrorExtSteps where
  first := 0
  stop := 8
  bounded := by decide +kernel
  centers := [mirrorExtC1, mirrorExtC2]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel

def mirrorExtStage : Decomposition ℚ where
  depth := 1
  rule := fm41AnyBlockRule
  steps := mirrorExtSteps
  marks := [0, 8]
  ledger :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg mirrorExtSteps[i.val]
      legal := by decide +kernel
      completed := [mirrorExtFinished]
      aligned := rfl
      centers := [mirrorExtC1, mirrorExtC2]
      chronological := mirrorExtFinished.ordered
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by
        intro b hb
        have he := List.mem_singleton.mp hb; subst b; decide +kernel
      origin := 8
      originBounded := by decide +kernel }
  closingDir? := fun i => mirrorExtSteps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h

/-- 验证 `Fm41Stmts.lean` 第 1 项各带前提陈述的前提可满足性（含 `evalForce_causal`、`forceWeaker_causal`、
`passes_causal`、`divJudge_causal`、`divJudge_mirrorEquiv` 与 `divOnline_prefix_determined`），
并通过公开定理沿用 FM-25 夹具 `fixtureDivFrameConsol` 与 `fixtureDivFrameTrend`。 -/
theorem wit_prefix_and_mirror_premises_satisfiable :
    (sellTrendH ++ [12]).take (sellTrendSpec.window.later.last + 1) =
      (sellTrendH ++ [99, 100]).take (sellTrendSpec.window.later.last + 1) ∧
    evalForce sellTrendSpec (sellTrendH ++ [12]) .up .later = some 6 ∧
    evalForce sellTrendSpec (sellTrendH ++ [99, 100]) .up .later = some 6 ∧
    forceWeaker .strict sellTrendSpec (sellTrendH ++ [12]) .up = true ∧
    forceWeaker .strict sellTrendSpec (sellTrendH ++ [99, 100]) .up = true ∧
    passes .strict sellTrendSpec (sellTrendH ++ [12]) .up sellTrendWin = true ∧
    passes .strict sellTrendSpec (sellTrendH ++ [99, 100]) .up sellTrendWin = true ∧
    prefixOf pathA 9 = prefixOf pathB 9 ∧
    DivOnline noCapRule sellTrendAnalysis 1 0 (prefixOf pathA 9) .up sellTrendSpec .strict = true ∧
    mirrorExtSteps.map (fun s => (s.source, s.dir)) =
      sellTrendExtSteps.map (fun s => (s.source, s.dir.flip)) ∧
    (List.range 10).all (fun k =>
      mirrorExtStage.closingDir? k == (sellTrendExtStage.closingDir? k).map Dir.flip) = true ∧
    mirrorExtStage.ledger.centers.map (fun p => (p.start, p.stop)) =
      sellTrendExtStage.ledger.centers.map (fun p => (p.start, p.stop)) ∧
    mirrorExtC2.start = sellTrendExtC2.start ∧
    mirrorExtC2.stop = sellTrendExtC2.stop ∧
    mirrorExtC2.core.lo = -sellTrendExtC2.core.hi ∧
    mirrorExtC2.core.hi = -sellTrendExtC2.core.lo ∧
    divJudge ⟨pricePotential, .endpointDiff, .interiorOnly⟩ .strict mirrorExtH mirrorExtStage mirrorExtC2 3 7 = true ∧
    divJudge ⟨pricePotential, .endpointDiff, .interiorOnly⟩ .strict sellTrendExtH sellTrendExtStage sellTrendExtC2 3 7 = true ∧
    (consolWindowPair fixtureDivFrameConsol 0 .down).2 = none ∧
    isFirstBuy fixtureDivFrameTrend.stage
      (divJudge Chan.Audit.Separation.Fm82SecondBuy.amplitude .strict strongestPrices) 8 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fixture_divframe_consol_ok.2.2.1, fixture_divframe_trend_ok.2.2⟩ <;>
    decide +kernel

end ChanTest.DivergenceWitnesses
end

section SameHistoryWitnessCheck
namespace ChanTest.DivergenceWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry Chan.Defs.Limits
open Chan.Proofs.DivergenceLimitsExtremeRef Chan.Proofs.ForceSpecBasics
open Chan.Audit.Separation.Fm82ThirdPoints
open ChanTest.SignalWitnesses

/-- 同一历史扩展尾段：`[12, 17]` 先回拉核上沿 12，随即刷新离开段高点 16 至 17。 -/
def sellTrendBreakTail : List ℚ := [12, 17]
def sellTrendBreakH : List ℚ := sellTrendH ++ sellTrendBreakTail
def sellTrendBreakSteps : List (Seg ℚ) := legs sellTrendBreakH
def sellTrendBreakC1 : Center ℚ := (Center.window? sellTrendBreakSteps 0 3).get (by decide +kernel)
def sellTrendBreakC2 : Center ℚ := (Center.window? sellTrendBreakSteps 4 7).get (by decide +kernel)

def sellTrendBreakFinished : Finished sellTrendBreakSteps where
  first := 0
  stop := 8
  bounded := by decide +kernel
  centers := [sellTrendBreakC1, sellTrendBreakC2]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel

def sellTrendBreakStage : Decomposition ℚ where
  depth := 1
  rule := fm41AnyBlockRule
  steps := sellTrendBreakSteps
  marks := [0, 8]
  ledger :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg sellTrendBreakSteps[i.val]
      legal := by decide +kernel
      completed := [sellTrendBreakFinished]
      aligned := rfl
      centers := [sellTrendBreakC1, sellTrendBreakC2]
      chronological := sellTrendBreakFinished.ordered
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by
        intro b hb
        have he := List.mem_singleton.mp hb
        subst b
        decide +kernel
      origin := 8
      originBounded := by decide +kernel }
  closingDir? := fun i => sellTrendBreakSteps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h

def sellTrendBreakFrame : DivFrame fm41AnyBlockRule 1 sellTrendBreakH where
  stage := sellTrendBreakStage
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
    | ⟨4, _⟩ => decide +revert
    | ⟨5, _⟩ => decide +revert
    | ⟨6, _⟩ => decide +revert
    | ⟨7, _⟩ => decide +revert
    | ⟨8, _⟩ => decide +revert
    | ⟨9, _⟩ => decide +revert
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; simp at hj

def sellTrendBreakAnalysis : DivAnalysis fm41AnyBlockRule :=
  pairFrameAnalysis 1 sellTrendH sellTrendPreFrameAny sellTrendBreakH sellTrendBreakFrame

/-- 同历史边界见证（手给输入，不入本次合稿）：在同一完整历史 `sellTrendH ++ [12, 17]`、
同一延拓帧 `sellTrendBreakFrame` 与同一端点差配方 `sellTrendSpec` 上，
切点 8 的 `isFirstSell` 为 `true`（前缀 `sellTrendH` 的 `TrendDiv` 亦为 `true`），
但因尾段刷新高点 17 破坏 `DivConfirmed`，`confirmedCase?` 为 `none`（不是情形一）。 -/
theorem wit_sameHistory_firstSell_not_divergentExit :
    (sellTrendBreakAnalysis 1 (sellTrendH ++ sellTrendBreakTail)).map (fun f =>
      isFirstSell f.stage
        (divJudge ⟨pricePotential, .endpointDiff, .interiorOnly⟩ .strict (sellTrendH ++ sellTrendBreakTail)) 8) =
      some true ∧
    TrendDiv fm41AnyBlockRule sellTrendBreakAnalysis 1 0 sellTrendH .up sellTrendSpec .strict = true ∧
    DivConfirmed fm41AnyBlockRule sellTrendBreakAnalysis 1 0 sellTrendH sellTrendBreakTail .up sellTrendSpec .strict =
      false ∧
    confirmedCase? fm41AnyBlockRule sellTrendBreakAnalysis 1 0 sellTrendH sellTrendBreakTail .up sellTrendSpec .strict =
      none := by
  decide +kernel

#print axioms wit_sameHistory_firstSell_not_divergentExit

end ChanTest.DivergenceWitnesses
end SameHistoryWitnessCheck
