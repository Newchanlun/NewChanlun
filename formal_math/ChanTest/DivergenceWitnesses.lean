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

/-! # 背驰与区间套的见证

本文件收录 `Chan.Proofs.DivergenceBasics` 各主题在具体输入上的见证、反例与前提可满足实例，另收创新极值与力度减弱的四种布尔组合、创新极值参照集四读法真值向量 `1101` 与下跌两枢在线底背驰后出第三中枢并再背驰的手给见证，以及背驰夹具，输入多为手给。 -/

@[expose] public section

namespace ChanTest.DivergenceWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry Chan.Defs.Limits
open Chan.Proofs.DivergenceLimitsExtremeRef Chan.Proofs.ForceSpecBasics
open Chan.Audit.Separation.Fm82ThirdPoints
open ChanTest.SignalWitnesses

/-- 手给分析器辅助构造：在规则 `rule` 下，仅当查询层深 `k = depth` 且价格序列 `h = h₀` 时返回 `some f`（经类型传递），其余输入均返回 `none`。 -/
def singleFrameAnalysis {rule : BlockRule.{0}} (depth : Nat) (h₀ : List ℚ)
    (f : DivFrame rule depth h₀) : DivAnalysis rule :=
  fun k h =>
    if hk : k = depth then
      if hh : h = h₀ then some (hk ▸ hh ▸ f) else none
    else none

/-- 手给分析器辅助构造：在规则 `rule` 下，仅当 `k = depth` 时依次匹配 `h = h₁`（返回 `some f₁`）与 `h = h₂`（返回 `some f₂`，
若 `h₁ = h₂` 则优先返回 `f₁`），其余输入均返回 `none`。 -/
def pairFrameAnalysis {rule : BlockRule.{0}} (depth : Nat)
    (h₁ : List ℚ) (f₁ : DivFrame rule depth h₁)
    (h₂ : List ℚ) (f₂ : DivFrame rule depth h₂) : DivAnalysis rule :=
  fun k h =>
    if hk : k = depth then
      if hh₁ : h = h₁ then some (hk ▸ hh₁ ▸ f₁)
      else if hh₂ : h = h₂ then some (hk ▸ hh₂ ▸ f₂)
      else none
    else none

/-- 手给分析器辅助构造：仅当价格序列 `h = h₀` 时依次匹配层深 `k = d₁`（返回 `some f₁`）与 `k = d₂`（返回 `some f₂`，
若 `d₁ = d₂` 则优先返回 `f₁`），其余输入均返回 `none`。 -/
def twoDepthAnalysis {rule : BlockRule.{0}} (h₀ : List ℚ)
    (d₁ : Nat) (f₁ : DivFrame rule d₁ h₀)
    (d₂ : Nat) (f₂ : DivFrame rule d₂ h₀) : DivAnalysis rule :=
  fun k h =>
    if hh : h = h₀ then
      if hk₁ : k = d₁ then some (hk₁ ▸ hh ▸ f₁)
      else if hk₂ : k = d₂ then some (hk₂ ▸ hh ▸ f₂)
      else none
    else none

/-- 手给段辅助构造：经 `Seg.ofBounds` 按给定的方向 `d`、闭来源跨度 `[i, j]`（`i ≤ j`）、价格包络 `[lo, hi]` 与出入口端价 `en`、
`ex` 构造 `Seg ℚ`。 -/
def mkMultiSeg (d : Dir) (i j : Nat) (hij : i ≤ j) (lo hi : ℚ) (hlh : lo ≤ hi)
    (en ex : ℚ) (hen : lo ≤ en ∧ en ≤ hi) (hex : lo ≤ ex ∧ ex ≤ hi) : Seg ℚ :=
  Seg.ofBounds d ⟨lo, hi, hlh⟩ ⟨i, j, hij⟩ en ex hen hex

/-- 手给块规则：当且仅当 `i < j ∧ j ≤ xs.length` 时 `rank` 返回 `some 0`、`confirmed` 返回 `true`；
否则 `rank` 返回 `none`、`confirmed` 返回 `false`。 -/
def fm41AnyBlockRule : BlockRule.{0} where
  rank _ xs _ i j := if decide (i < j ∧ j ≤ xs.length) then some 0 else none
  confirmed _ xs _ i j := decide (i < j ∧ j ≤ xs.length)

/-! ### 一、手给卖侧上涨趋势夹具、同前缀双延拓与情形一见证 -/

/-- 手给 9 点价格序列 `[4, 1, 5, 2, 12, 9, 13, 10, 16]`（零基下标 0 至 8）：前 8 点经 `legs` 生成的零基段 0 至 2 成核 `[2, 4]`（外缘 `[1, 5]`）、
段 3 为 `2 → 12`（端点差 10）、段 4 至 6 成核 `[10, 12]`（外缘 `[9, 13]`），末两采样（零基下标 7 至 8）为 `10 → 16`（端点差 6，
高点 16 高于 12）。 -/
def sellTrendH : List ℚ := [4, 1, 5, 2, 12, 9, 13, 10, 16]
def sellTrendSteps : List (Seg ℚ) := legs [4, 1, 5, 2, 12, 9, 13, 10]
def sellTrendC1 : Center ℚ := (Center.window? sellTrendSteps 0 3).get (by decide +kernel)
def sellTrendC2 : Center ℚ := (Center.window? sellTrendSteps 4 7).get (by decide +kernel)

def sellTrendStage : Decomposition ℚ :=
  openStage sellTrendSteps 1 0 (by decide +kernel) [sellTrendC1, sellTrendC2]
    (by decide +kernel) (by decide +kernel)

/-- 手给 `DivFrame` 夹具（规则 `noCapRule`、深度 1、价格列 `sellTrendH`、`opened := some 7`，
底层分解 `sellTrendStage` 由 `openStage` 手工构造）。 -/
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

/-- 手给输入见证（手给价格前缀 `sellTrendH`、手给单帧分析器 `sellTrendAnalysis`、手给端点差配置 `sellTrendSpec`，规则 `noCapRule`、
深度 1、`since = 0`、方向 `.up`、严格档 `.strict`）：两手给中枢核为 `[2, 4]` 与 `[10, 12]`，`trendWindow?` 为 `some`，
`TrendDiv = true`、`ConsolDiv = false`、`DivOnline = true`；
同一前缀接尾段 `[12]` 时 `DivTouchedCore` 与 `DivConfirmed` 均为 `true`，
接 `[17, 12]` 或 `[14]` 时 `DivConfirmed` 均为 `false`。 -/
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

/-- 手给 10 点延拓价格序列 `sellTrendH ++ [12]`（供下方手给延拓分解 `sellTrendExtStage` 与帧 `sellTrendExtFrameAny` 使用）。 -/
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

/-- 手给输入见证（规则 `fm41AnyBlockRule`、手给双帧分析器 `sellTrendPairAnalysis`、深度 1、`since = 0`、手给前缀 `sellTrendH`、
尾段 `[12]`、方向 `.up`、手给配置 `sellTrendSpec`、
严格档 `.strict`）：`confirmedCase?` 返回 `some .divergentExit`，
`trendEndClassify` 对 `.divergentExit` 为 `true` 且对 `.internalReversal` 与 `.reverseThird` 均为 `false`，
手给完成块满足 `sellTrendExtC2.stop < sellTrendExtFinished.stop`，
且手给延拓分解 `sellTrendExtStage` 在切点 8 处配端点差严格档 `divJudge` 满足 `isFirstSell = true`。 -/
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

/-! ### 二、手给多点价格 `DivFrame` 与双层区间套夹具 -/

/-- 手给 21 点价格序列（零基下标 0 至 20）：下方手给段表 `multiBarSteps` 按此序列逐段手写（定义体不引用本序列，二者一致由帧 `multiBarDivFrame` 的 `observed` 字段核验），
其中零基段 0 至 2（下标 0 至 6）成核 `[2, 4]`（外缘 `[1, 5]`），段 3（下标 6 至 10，采样 `2, 7, 5, 10, 14`）为前比较段，
段 4 至 6（下标 10 至 16）成核 `[12, 14]`（外缘 `[11, 16]`），开放段（下标 16 至 20，
采样 `12, 15, 13, 17, 18`）在下方三组手给力度配置下读数均严格小于前段。 -/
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

/-- 手给 `DivFrame` 夹具（规则 `noCapRule`、深度 1、价格列 `multiBarH`、`opened := some 16`，
底层分解 `multiBarStage` 由 `openStage` 手工构造）。 -/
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

/-- 手给向上段 `Seg ℚ`（零基跨度 `[16, 20]`，端价由 12 至 18，历时 4 格，`segSlope` 读数为 `3 / 2`）。 -/
def multiBarSegC : Seg ℚ :=
  mkMultiSeg .up 16 20 (by decide) 12 18 (by decide) 12 18 (by decide) (by decide)

def multiBarSegB : Seg ℚ :=
  mkMultiSeg .up 6 10 (by decide) 2 14 (by decide) 2 14 (by decide) (by decide)

/-- 手给 3 段底层段表 `List (Seg ℚ)`（零基跨度依次为 `[16, 17]`、`[17, 18]`、`[18, 20]`，
供下方手给深度 0 帧 `multiBarLowFrame` 在 `multiBarH` 上构造真子跨度 `[18, 20]`）。 -/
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

/-- 手给双层分析器（规则 `noCapRule`）：仅在价格列为 `multiBarH` 时于深度 1 返回 `some multiBarDivFrame`、
于深度 0 返回 `some multiBarLowFrame`，其余输入返回 `none`。 -/
def multiBarNestAnalysis : DivAnalysis noCapRule :=
  twoDepthAnalysis multiBarH 1 multiBarDivFrame 0 multiBarLowFrame

/-- 手给多点夹具与双层区间套见证（手给价格列 `multiBarH`、手给双层分析器 `multiBarNestAnalysis`、规则 `noCapRule`、方向 `.up`、
严格档 `.strict`）：`evalForce` 在端点差 `multiBarSpecEp` 上读得 `(some 12, some 6)`、
在价格正变差 `multiBarSpecPv` 上读得 `(some 14, some 8)`、
在单位速度正变差 `multiBarSpecSpd` 上读得 `(some 14, some 11)`，
手给段 `multiBarSegB` 与 `multiBarSegC` 的 `segSlope` 为 `3` 与 `3 / 2`；三组配置在深度 1、
`since = 0` 上均使 `TrendDiv = true`，
且 `multiBarSpecPv` 在链 `[(1, [16, 20]), (0, [18, 20])]` 上使 `DivSegment`（深度 1 跨度 `[16, 20]`）、
`NestedDivChain` 与 `StrictNestedDivChain` 均为 `true`。 -/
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

/-! ### 三、趋势终结三标签不穷尽与一类点边界手给见证 -/

/-- 手给 9 点前缀价格序列 `[4, 1, 5, 2, 10, 7, 11, 8, 19]`（零基下标 0 至 8）：前 8 点经 `legs` 生成的零基段 0 至 2 成核 `[2, 4]`、
段 3 为 `2 → 10`（端点差 8）、段 4 至 6 成核 `[8, 10]`，末两采样（零基下标 7 至 8）为 `8 → 19`（端点差 11）；
接手给尾段 `nonExhTail = [13, 16, 14]` 构成 12 点序列 `nonExhFullH`，其中零基段 8 至 10 成核 `[14, 16]`。 -/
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

/-- 手给输入不穷尽见证（规则 `fm41AnyBlockRule`、手给双帧分析器 `nonExhAnalysis`、手给前缀 `nonExhPreH` 与尾段 `nonExhTail`、
手给配置 `nonExhSpec`，深度 1、`since = 0`、方向 `.up`、
严格档 `.strict`）：手给延拓分解 `nonExhFullStage` 中相邻完成块 `nonExhFinA` 与 `nonExhFinB` 分别由 `classifyTrend` 判为 `some .uptrend` 与 `some .consolidation` 且 `nonExhFinA.stop = nonExhFinB.first`，
`oldTrend? nonExhFullStage .up 8 = some [0, 8]`，
而 `confirmedCase? = none` 且 `trendEndClassify` 对三个 `TrendEndCase` 标签均返回 `false`。 -/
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

/-- 手给两枢上涨完成块 `Finished sellTrendSteps`（`first = 0`、`stop = sellTrendC2.stop = 7`，末枢之后无独立离开段）。 -/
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

/-- 手给输入边界见证（手给完成块 `noExitFin` 与分解 `noExitStage`、
手给常真力度判定 `constTrueJudge`）：`classifyTrend noExitFin = some .uptrend`、
末枢为 `sellTrendC2` 且 `noExitFin.stop ≤ sellTrendC2.stop`（二者皆为 7，无独立离开段），
在切点 7 处 `isFirstSell noExitStage constTrueJudge 7 = false`；本条仅核验 `isFirstSell` 边界，
不含 `confirmedCase?` 断言（同历史一卖与 `confirmedCase?` 边界见下方 `wit_sameHistory_firstSell_not_divergentExit`）。 -/
theorem wit_firstPoint_and_confirmedCase_boundaries :
    classifyTrend noExitFin = some .uptrend ∧
    noExitFin.centers.getLast? = some sellTrendC2 ∧
    noExitFin.stop ≤ sellTrendC2.stop ∧
    isFirstSell noExitStage constTrueJudge 7 = false := by
  decide +kernel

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

/-- 手给输入同历史边界见证（规则 `fm41AnyBlockRule`、手给双帧分析器 `sellTrendBreakAnalysis`、
手给前缀 `sellTrendH` 与尾段 `sellTrendBreakTail = [12, 17]`、深度 1、`since = 0`、方向 `.up`、
严格档 `.strict`）：在延拓帧上以与 `sellTrendSpec` 同一端点差配方的 `divJudge` 判得切点 8 处 `isFirstSell`（经 `Option.map`）为 `some true`，
前缀上 `TrendDiv = true`，但尾段含高于前高 16 的 17 使 `DivConfirmed = false` 且 `confirmedCase? = none`。 -/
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

/-! ### 四、`trendSide` 与 `classifyTrend` 对齐及未对齐手给反例 -/

/-- 手给单枢完成块 `Finished sellTrendSteps`（`first = 0`、`stop = 4`，覆盖零基段 0 至 3，中枢表为 `[sellTrendC1]`），
用于构造块为盘整而同作用域账本含两枢的未对齐反例。 -/
def singleCenterFin : Finished sellTrendSteps where
  first := 0
  stop := 4
  bounded := by decide +kernel
  centers := [sellTrendC1]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel

/-- 手给输入对齐与未对齐反例见证（手给分解 `noExitStage`、`sellTrendStage` 与手给完成块 `noExitFin`、
`singleCenterFin`）：在 `noExitStage`（切点 `[0, 7]`）上取 `since = 0`、`n = 9`，
因零基段 6 的 `source.last = 7` 满足 `7 + 1 < 9`，
`sameScope noExitStage 0 9 = []` 且 `trendSide .up [] = false`，
而 `classifyTrend noExitFin = some .uptrend`；
在 `sellTrendStage`（切点 `[0]`）上 `sameScope sellTrendStage 0 9 = [sellTrendC1, sellTrendC2]` 且 `trendSide .up` 为 `true`，
而单枢完成块 `singleCenterFin` 的 `classifyTrend = some .consolidation`；
当 `sameScope sellTrendStage 0 9 = noExitFin.centers` 时，
`trendSide .up (sameScope sellTrendStage 0 9) = decide (classifyTrend noExitFin = some (trendKind .up))`（二者皆为 `true`）。 -/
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

/-! ### 五、小转大条件分离与前提可满足手给见证 -/

/-- 手给深度 0 分解 `Decomposition ℚ`（规则 `fm41AnyBlockRule`、段表 `sellTrendSteps`、切点 `[0]`、
两枢 `[sellTrendC1, sellTrendC2]`），供下方手给深度 0 帧 `sellTrendPreFrame0` 使用。 -/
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

/-- 手给 3 点延拓尾段 `[12, 16, 14]`：接在手给 9 点前缀 `sellTrendH` 后构成 12 点序列 `smallTurnFullH`，
其首元素前缀 `smallTurnTail.take 1 = [12]` 供下方手给小转大分离见证使用。 -/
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

/-- 手给分析器（规则 `Chan.Audit.Separation.Fm83Turn.anySeededRule`）：当层深 `k = 1` 时恒返回 `none`，
其余层深直接返回 `Chan.Audit.Separation.Fm83Turn.analyseW3 k h`。 -/
def noBigTurnW3Analysis : DivAnalysis Chan.Audit.Separation.Fm83Turn.anySeededRule :=
  fun k h =>
    if k = 1 then none
    else Chan.Audit.Separation.Fm83Turn.analyseW3 k h

/-- 手给输入小转大分离与前提可满足见证：其一，在手给分析器 `smallTurnNoSubThirdAnalysis`（规则 `fm41AnyBlockRule`、
手给前缀 `sellTrendH`、尾段 `smallTurnTail`、配置 `sellTrendSpec`，方向 `.up`、严格档 `.strict`）上，
深度 0 对 `smallTurnTail.take 1` 满足 `DivConfirmed = true` 且深度 1 的 `oldTrend? smallTurnBigFrame.stage .up 8 = some [0, 8]`，
但深度 0 延拓帧 `smallTurnSubNoCenterFrame` 上 `subBreak ... [0, 8] 8 .down true = false` 且 `SmallDivTriggersBigTurn`（`small = 0, big = 1, since = 0, turn = 8`）为 `false`；
其二，在手给分析器 `noBigTurnW3Analysis`（对深度 1 返回 `none`、
其余层深沿用 `Chan.Audit.Separation.Fm83Turn.analyseW3`）上，深度 0 存在前缀延拓满足 `DivConfirmed = true`，
但 `SmallDivTriggersBigTurn`（`small = 0, big = 1, since = 0, turn = 13`）为 `false`；
其三，同一输入换用 `Chan.Audit.Separation.Fm83Turn.analyseW3` 时 `SmallDivTriggersBigTurn = true`。 -/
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

/-! ### 六、创新极值与力度减弱四种布尔组合手给见证 -/

def indepWin : ForceWindow :=
  ⟨⟨0, 1, by decide⟩, ⟨2, 3, by decide⟩, none, by decide⟩

def indepSpec : ForceSpec :=
  ⟨indepWin, pricePotential, .endpointDiff, .interiorOnly⟩

def indepHTT : List ℚ := [0, 10, 8, 12]
def indepHTF : List ℚ := [0, 5, 4, 12]
def indepHFT : List ℚ := [0, 10, 5, 9]
def indepHFF : List ℚ := [0, 10, -2, 10]

/-- 手给输入见证（手给窗口 `indepWin` 含零基跨度 `[0, 1]` 与 `[2, 3]`、手给端点差配置 `indepSpec`、
方向 `.up`）：四条手给价格序列 `indepHTT`、`indepHTF`、`indepHFT`、
`indepHFF` 依次使 `(MakesNewExtreme, forceWeaker)` 取遍 `(true, true)`、`(true, false)`、
`(false, true)`、`(false, false)`，且 `.strict` 与 `.nonStrict` 两档结果一致。 -/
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

/-! ### 七、下跌两枢在线底背驰后未确认并继以第三下跌中枢与二次底背驰的手给见证 -/

/-- 手给 9 点下跌前缀价格序列 `[26, 29, 25, 28, 18, 21, 17, 20, 14]`（零基下标 0 至 8）：前 8 点经 `legs` 生成的零基段 0 至 2 成核 `[26, 28]`（外缘 `[25, 29]`）、
段 3 为 `28 → 18`（向下端点差 10）、段 4 至 6 成核 `[18, 20]`（外缘 `[17, 21]`），
末两采样（零基下标 7 至 8）为 `20 → 14`（向下端点差 6，低于 18）。 -/
def backH1 : List ℚ := [26, 29, 25, 28, 18, 21, 17, 20, 14]

/-- 手给 4 点延拓尾段 `[16, 13, 15, 11]`：所有样本均严格小于 18（`back1C2.core.lo`）；拼在 `backH1` 后构成 13 点序列 `backH2`，
供下方手给帧 `backFrame2` 构造核 `[14, 15]`（外缘 `[13, 16]`）的第三中枢 `back2C3` 与零基开放跨度 `[11, 12]`（`15 → 11`，
向下端点差 4）。 -/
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

/-- 手给输入见证（规则 `noCapRule`、手给双帧分析器 `backAnalysis`、手给前缀 `backH1` 与尾段 `backTail`、
手给配置 `backSpec1` 与 `backSpec2`，深度 1、`since = 0`、方向 `.down`、
严格档 `.strict`）：`back1C2.core.lo = 18`、`back2C3.core = [14, 15]`，
前缀两枢满足 `trendSide .down = true` 且 `TrendDiv` 与 `DivOnline` 均为 `true`；
`backTail` 全部样本小于 18 且 `DivConfirmed = false`；延拓序列 `backH2` 上三枢满足 `trendSide .down = true`，
且配 `backSpec2` 时 `TrendDiv` 与 `DivOnline` 再次均为 `true`。 -/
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

/-! ### 八、创新极值参照集四读法真值向量 `1101` 手给见证 -/

/-- 手给 6 点价格序列 `[18, 25, 18, 22, 19, 24]`（零基下标 0 至 5）：配下方手给抽象窗口 `extRef1101W`（锚覆盖 `[0, 3]` 含高点 25、
前段 `[2, 3]`、后段 `[4, 5]`）与 `trendStart = 2`，用于见证真值向量 `1101`。 -/
def extRef1101H : List ℚ := [18, 25, 18, 22, 19, 24]
def extRef1101W : ForceWindow :=
  ⟨⟨2, 3, by decide⟩, ⟨4, 5, by decide⟩, some (⟨0, 3, by decide⟩, ⟨18, 20, by decide⟩), by decide⟩

/-- 手给输入分离见证（手给价格列 `extRef1101H`、手给抽象窗口 `extRef1101W`、`trendStart = 2`、
方向 `.up`）：`makesNewExtremeWith` 在 `.earlierOnly`（C1）、`.betweenSegments`（C2）、
`.earlierAndCover`（C3）、`.sinceTrendStart`（C4）上依次返回 `true`、`true`、`false`、`true`（真值向量 `1101`）；
`extRef1101W` 的锚覆盖 `[0, 3]` 早于前比较段起点 2，在锚覆盖落于 `[w.earlier.first, w.later.first]` 的窗口上，
由 `c2_imp_c3_of_cover_within` 有 C2 蕴含 C3，该向量不可达。 -/
theorem wit_extremeRef_1101_c4_true_c3_false :
    makesNewExtremeWith .earlierOnly     2 extRef1101H .up extRef1101W = true ∧
    makesNewExtremeWith .betweenSegments 2 extRef1101H .up extRef1101W = true ∧
    makesNewExtremeWith .earlierAndCover 2 extRef1101H .up extRef1101W = false ∧
    makesNewExtremeWith .sinceTrendStart 2 extRef1101H .up extRef1101W = true := by
  decide +kernel

/-! ### 九、前缀因果与镜像规格的前提可满足手给见证 -/

/-- 手给无限路径 `Nat → ℚ`：取手给前缀 `sellTrendH` 在零基下标 `t` 处的值，越界（`t ≥ 9`）时返回 `0`；
与下方手给路径 `pathB` 在下标 0 至 8 逐项相同、在下标 9 不同（`0` 对 `99`）。 -/
def pathA (t : Nat) : ℚ := sellTrendH.getD t 0
def pathB (t : Nat) : ℚ := (sellTrendH ++ [99]).getD t 0

/-- 手给镜像价格序列 `sellTrendExtH.map Neg.neg`（供下方手给镜像分解 `mirrorExtStage` 与 `DivJudgeMirrorEquiv` 前提核验使用）。 -/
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

/-- 手给输入前提与读数核验见证：在手给价格列 `sellTrendH ++ [12]` 与 `sellTrendH ++ [99, 100]` 及手给配置 `sellTrendSpec` 上满足 `evalForce_causal`、
`forceWeaker_causal` 与 `passes_causal` 的前缀相等前提，且 `evalForce ... .up .later = some 6`、
`forceWeaker = true`、`passes = true`；
手给路径 `pathA` 与 `pathB` 满足 `prefixOf pathA 9 = prefixOf pathB 9` 且 `DivOnline = true`；
手给镜像分解 `mirrorExtStage` 与 `sellTrendExtStage` 满足段跨度与起笔方向镜像、`List.range 10` 上 `closingDir?` 镜像、
中枢起止一致、`mirrorExtC2` 核取负换沿，且两侧在 `(3, 7)` 处 `divJudge = true`；
另核验 `ChanTest.SignalWitnesses` 手给夹具 `fixtureDivFrameConsol` 的 `(consolWindowPair ... 0 .down).2 = none` 与 `fixtureDivFrameTrend` 在切点 8 的 `isFirstBuy = true`。 -/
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
