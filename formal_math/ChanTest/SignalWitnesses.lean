module

public import Chan.Defs.Signal.RhythmTimeline
public import Chan.Defs.Dynamics.Divergence
public import Chan.Defs.Level.NoCap
public import Chan.Proofs.DirectionReadersStructure
public import Chan.Audit.Cases.Fm82BottomThirdSell

/-! # 买卖点谓词族的见证、反例与账本夹具

本文件收录 `Chan.Proofs.SignalBasics` 各主题在具体输入上的见证与反例，以及可供背驰读数沿用的账本夹具，输入多为手给。 -/

public section

namespace ChanTest.SignalWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry
open Chan.Proofs.DirectionReadersStructure
open Chan.Audit.Separation.Fm82ThirdPoints
open Chan.Audit.Separation.Fm82SecondBuy
open Chan.Audit.Cases.Fm82BottomThirdSell

/-- 对有理数价格分解 `d`、力度判定 `j` 与切点 `cut`，检查 `isFirstBuy`、`isFirstSell`、`isSecondBuy`、`isSecondSell`、
`isThirdBuy`、`isThirdSell`、`isPseudoThirdBuy`、`isPseudoThirdSell`、`isOscillationBuy`、
`isOscillationSell` 这十个谓词是否至少有一个为 `true`（不含确认版震荡点）。 -/
def anySignalAt (d : Decomposition ℚ) (j : StrengthJudge ℚ) (cut : Nat) : Bool :=
  isFirstBuy d j cut || isFirstSell d j cut ||
  isSecondBuy d j cut || isSecondSell d j cut ||
  isThirdBuy d cut || isThirdSell d cut ||
  isPseudoThirdBuy d cut || isPseudoThirdSell d cut ||
  isOscillationBuy d cut || isOscillationSell d cut

/-- 有理数价格上的手工常真力度判定，对任意输入参数恒返回 `true`。 -/
def constTrueJudge : StrengthJudge ℚ := fun _ _ _ _ => true

/-! ### 一、阶段非单调推进反例（震荡、离开再回到震荡） -/

/-- 手工给定的 7 点价格序列 `[0, 1, 0, 3, 2, 3, 0]`（经 `legs` 生成 6 个严格交替的共端段）。 -/
def phaseReturnPrices : List ℚ := [0, 1, 0, 3, 2, 3, 0]
def phaseReturnSteps : List (Seg ℚ) := legs phaseReturnPrices
def phaseReturnCenter : Center ℚ := (Center.window? phaseReturnSteps 0 3).get (by decide +kernel)
def phaseReturnStage : Decomposition ℚ := oneStage phaseReturnSteps phaseReturnCenter 1 (by decide +kernel)

/-- 在手工构造的无完成块分解 `phaseReturnStage`（深度 1、观察起点 0、手给中枢覆盖段 0 至 2 且核为 `[0, 1]`）上，
切点 0 至 2 阶段为 `some .transition`，切点 3 为 `some .oscillation`，切点 4 与 5 为 `some .departure`，
切点 6 退回 `some .oscillation`，切点 7 越界为 `none`。 -/
theorem phase_non_monotone_osc_dep_osc :
    phaseReturnCenter.core.lo = 0 ∧ phaseReturnCenter.core.hi = 1 ∧
    phaseAt phaseReturnStage 0 = some .transition ∧
    phaseAt phaseReturnStage 1 = some .transition ∧
    phaseAt phaseReturnStage 2 = some .transition ∧
    phaseAt phaseReturnStage 3 = some .oscillation ∧
    phaseAt phaseReturnStage 4 = some .departure ∧
    phaseAt phaseReturnStage 5 = some .departure ∧
    phaseAt phaseReturnStage 6 = some .oscillation ∧
    phaseAt phaseReturnStage 7 = none := by
  decide +kernel

/-! ### 二、二类买点最强档与旧枢正式三买双视角重合及原末枢不重合见证 -/

/-- 手工给定的 11 点价格序列：在 `bottomPrices` 后拼接 `[23, 20]`，使末两段分别反弹至 23、
回试至 20（高于 `strongestLastCenter` 核上沿 19）。 -/
def strongestPrices : List ℚ := bottomPrices ++ [23, 20]
def strongestSteps : List (Seg ℚ) := legs strongestPrices
def strongestFirstCenter : Center ℚ := (Center.window? strongestSteps 0 3).get (by decide +kernel)
def strongestLastCenter : Center ℚ := (Center.window? strongestSteps 4 7).get (by decide +kernel)

def strongestFinished : Finished strongestSteps where
  first := 0
  stop := 8
  bounded := by decide +kernel
  centers := [strongestFirstCenter, strongestLastCenter]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel

/-- 手工构造的新趋势视角分解（非规范塔提取）：深度 1、规则 `sampleRule`、段表 `strongestSteps`、切点表 `[0, 8]`、
完成块 `strongestFinished`（记入 `[0, 3)` 与 `[4, 7)` 两枢）、观察起点 8，收笔方向手给为各段起笔方向 `Seg.dir`。 -/
def strongestNewView : Decomposition ℚ where
  depth := 1
  rule := sampleRule
  steps := strongestSteps
  marks := [0, 8]
  ledger :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg strongestSteps[i.val]
      legal := by decide +kernel
      completed := [strongestFinished]
      aligned := rfl
      centers := [strongestFirstCenter, strongestLastCenter]
      chronological := strongestFinished.ordered
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by
        intro b hb
        have he := List.mem_singleton.mp hb
        subst b
        decide +kernel
      origin := 8
      originBounded := by decide +kernel }
  closingDir? := fun i => strongestSteps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h

def strongestJudge : StrengthJudge ℚ := divJudge amplitude .strict strongestPrices

/-- 手工从 `strongestSteps` 窗口 `[4, 9)` 构造的延伸中枢（`Center ℚ`）：以段 4 至 6 成核 `[18, 19]`，段 7 与段 8 均与核重叠，
止点为 9。 -/
def strongestOldCenter : Center ℚ := (Center.window? strongestSteps 4 9).get (by decide +kernel)
def strongestOldView : Decomposition ℚ := oneStage strongestSteps strongestOldCenter 1 (by decide +kernel)
def strongestNewOrigin0 : Decomposition ℚ := (strongestNewView.reorigin? 0).get (by decide +kernel)

/-- 在手工构造的同段表双视角分解 `strongestNewView` 与 `strongestOldView` 及手给端点差力度 `strongestJudge` 上：新视角在切点 8 满足 `isFirstBuy`、
切点 10 满足 `secondStrength? = some .strongest` 与 `isSecondBuy`，
其 `recent 0 8` 为 `strongestLastCenter`（`start = 4`、`stop = 7`，满足 `4 + 3 ≤ 8` 与 `7 < 8`），
但该枢在下标 8 的向上 `thirdAt` 为 `false`，
且 `strongestNewView` 与换观察起点 0 的 `strongestNewOrigin0` 在切点 10 的向上 `thirdPoint` 均为 `false`；
旧枢延伸视角 `strongestOldView` 保留同一核，在下标 8 满足向上 `thirdAt` 并在切点 10 满足正式第三类买点 `isThirdBuy`。 -/
theorem strongest_dual_view_third_buy_coincide :
    strongestNewView.steps = strongestOldView.steps ∧
    isFirstBuy strongestNewView strongestJudge 8 = true ∧
    secondStrength? strongestNewView strongestJudge .up 10 = some .strongest ∧
    isSecondBuy strongestNewView strongestJudge 10 = true ∧
    strongestNewView.recent 0 8 = some strongestLastCenter ∧
    strongestLastCenter.start = 4 ∧
    strongestLastCenter.stop = 7 ∧
    strongestLastCenter.start + 3 ≤ 8 ∧
    strongestLastCenter.stop < 8 ∧
    strongestLastCenter.thirdAt .up strongestSteps 8 = false ∧
    thirdPoint strongestNewView .up 10 = false ∧
    thirdPoint strongestNewOrigin0 .up 10 = false ∧
    strongestOldCenter.core = strongestLastCenter.core ∧
    strongestOldCenter.thirdAt .up strongestSteps 8 = true ∧
    isThirdBuy strongestOldView 10 = true := by
  decide +kernel

/-! ### 三、结构完备性读法反例与读法敏感性见证 -/

/-- 手工给定的 5 点价格序列 `[10, 15, 11, 16, 13]`（经 `legs` 生成 4 段；若以段 0 至 3 建枢则核为 `[11, 15]`，末段向下收在 13）。 -/
def consolCompletePrices : List ℚ := [10, 15, 11, 16, 13]
def consolCompleteSteps : List (Seg ℚ) := legs consolCompletePrices
def consolCompleteCenter : Center ℚ := (Center.window? consolCompleteSteps 0 4).get (by decide +kernel)

def consolCompleteRule : BlockRule.{0} where
  rank _ xs _ i j := if decide (i = 0 ∧ j = 4 ∧ j ≤ xs.length) then some 0 else none
  confirmed _ xs _ i j := decide (i = 0 ∧ j = 4 ∧ j ≤ xs.length)

def consolCompleteFinished : Finished consolCompleteSteps where
  first := 0
  stop := 4
  bounded := by decide +kernel
  centers := [consolCompleteCenter]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel

def consolCompleteStage : Decomposition ℚ where
  depth := 1
  rule := consolCompleteRule
  steps := consolCompleteSteps
  marks := [0, 4]
  ledger :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg consolCompleteSteps[i.val]
      legal := by decide +kernel
      completed := [consolCompleteFinished]
      aligned := rfl
      centers := [consolCompleteCenter]
      chronological := consolCompleteFinished.ordered
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by
        intro b hb
        have he := List.mem_singleton.mp hb
        subst b
        decide +kernel
      origin := 0
      originBounded := by decide +kernel }
  closingDir? := fun i => consolCompleteSteps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h

/-- 在手工构造的固定账本分解 `consolCompleteStage`（深度 1、自定义规则 `consolCompleteRule`、切点 `[0, 4]`、
手给单枢覆盖段 0 至 3）与 `constTrueJudge` 上，完成块 `consolCompleteFinished` 分类为 `some .consolidation`（起点 0、
终点 4），且对 `List.range 5` 中的每个观察起点 `o`（0 至 4），`reorigin? o` 所得分解在切点 0 与 4 处的 `anySignalAt`（十个谓词，
不含确认震荡点）均为 `false`；本见证固定该账本与力度判定，换同段表另一账本时终点 4 可有信号（见 `consolidation_end_signal_in_alt_ledger`）。 -/
theorem completeness_structural_consolidation_counterexample :
    classifyTrend consolCompleteFinished = some .consolidation ∧
    consolCompleteFinished.first = 0 ∧
    consolCompleteFinished.stop = 4 ∧
    (List.range 5).all (fun o =>
      match consolCompleteStage.reorigin? o with
      | some d => !anySignalAt d constTrueJudge 0 && !anySignalAt d constTrueJudge 4
      | none => false) = true := by
  decide +kernel

/-- 手工给定的 9 点价格序列 `[10, 14, 11, 15, 19, 17, 21, 18, 28]`（经 `legs` 生成 8 段，段 2 与段 3 同向上故非严格交替；
下标 3 连接段端点差 4，下标 7 离开段端点差 10）。 -/
def nonDivTrendPrices : List ℚ := [10, 14, 11, 15, 19, 17, 21, 18, 28]
def nonDivTrendSteps : List (Seg ℚ) := legs nonDivTrendPrices
def nonDivTrendC1 : Center ℚ := (Center.window? nonDivTrendSteps 0 3).get (by decide +kernel)
def nonDivTrendC2 : Center ℚ := (Center.window? nonDivTrendSteps 4 7).get (by decide +kernel)

def nonDivTrendFinished : Finished nonDivTrendSteps where
  first := 0
  stop := 8
  bounded := by decide +kernel
  centers := [nonDivTrendC1, nonDivTrendC2]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel

def nonDivTrendStage : Decomposition ℚ where
  depth := 1
  rule := sampleRule
  steps := nonDivTrendSteps
  marks := [0, 8]
  ledger :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg nonDivTrendSteps[i.val]
      legal := by decide +kernel
      completed := [nonDivTrendFinished]
      aligned := rfl
      centers := [nonDivTrendC1, nonDivTrendC2]
      chronological := nonDivTrendFinished.ordered
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by
        intro b hb
        have he := List.mem_singleton.mp hb
        subst b
        decide +kernel
      origin := 8
      originBounded := by decide +kernel }
  closingDir? := fun i => nonDivTrendSteps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h

def nonDivTrendJudge : StrengthJudge ℚ := divJudge amplitude .strict nonDivTrendPrices

/-- 将手工构造分解 `nonDivTrendStage` 经 `reorigin? 0` 把观察起点由 8 改为 0 得到的分解。 -/
def nonDivTrendStage0 : Decomposition ℚ := (nonDivTrendStage.reorigin? 0).get (by decide +kernel)

/-- 在手工构造分解 `nonDivTrendStage`（深度 1、规则 `sampleRule`、切点 `[0, 8]`、
观察起点 8）及手给端点差力度 `nonDivTrendJudge` 上，完成块 `nonDivTrendFinished` 分类为 `some .uptrend` 且止点为 8，
`nonDivTrendJudge` 对中枢 `nonDivTrendC2` 及段下标 3 与 7 返回 `false`，切点 8 处 `anySignalAt` 为 `false`；
但改用 `constTrueJudge` 时同一切点满足 `isFirstSell`，
且换观察起点 0 的 `nonDivTrendStage0` 在同一切点满足不依赖力度判定的在线震荡卖点 `isOscillationSell`。
因此该实例在切点 8 无信号依赖于观察起点与力度判定的取法（力度判定改用 `constTrueJudge`，或观察起点改为 0，都在切点 8 读出信号），
不构成 `StructuralCompletenessR1` 或 `StructuralCompletenessR2` 的反例。 -/
theorem nondiv_trend_end_reading_sensitive :
    classifyTrend nonDivTrendFinished = some .uptrend ∧
    nonDivTrendFinished.stop = 8 ∧
    nonDivTrendJudge nonDivTrendStage nonDivTrendC2 3 7 = false ∧
    anySignalAt nonDivTrendStage nonDivTrendJudge 8 = false ∧
    isFirstSell nonDivTrendStage constTrueJudge 8 = true ∧
    isOscillationSell nonDivTrendStage0 8 = true := by
  decide +kernel

/-- 手工从 `consolCompleteSteps` 窗口 `[1, 4)`（零基段 1 至 3）构造的另一中枢（`Center ℚ`），核为 `[13, 15]`。 -/
def consolAltCenter : Center ℚ := (Center.window? consolCompleteSteps 1 4).get (by decide +kernel)

def consolAltFinished : Finished consolCompleteSteps where
  first := 0
  stop := 4
  bounded := by decide +kernel
  centers := [consolAltCenter]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel

def consolAltStage : Decomposition ℚ where
  depth := 1
  rule := consolCompleteRule
  steps := consolCompleteSteps
  marks := [0, 4]
  ledger :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg consolCompleteSteps[i.val]
      legal := by decide +kernel
      completed := [consolAltFinished]
      aligned := rfl
      centers := [consolAltCenter]
      chronological := consolAltFinished.ordered
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by
        intro b hb
        have he := List.mem_singleton.mp hb
        subst b
        decide +kernel
      origin := 0
      originBounded := by decide +kernel }
  closingDir? := fun i => consolCompleteSteps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h

/-- 手工构造分解 `consolAltStage` 与 `consolCompleteStage` 同段表、同规则、同深度、同切点表（`[0, 4]`），
其完成块 `consolAltFinished` 改记段 1 至 3 构成的单枢 `consolAltCenter`（核 `[13, 15]`）且仍分类为 `some .consolidation`，
在切点 4 处在线震荡买点 `isOscillationBuy` 为 `true`；
由此表明 `consolCompleteStage` 在切点 4 无信号依赖于固定账本，不构成 `StructuralCompletenessR2` 反例。 -/
theorem consolidation_end_signal_in_alt_ledger :
    consolAltStage.steps = consolCompleteStage.steps ∧
    consolAltStage.rule = consolCompleteStage.rule ∧
    consolAltStage.depth = consolCompleteStage.depth ∧
    consolAltStage.marks = consolCompleteStage.marks ∧
    classifyTrend consolAltFinished = some .consolidation ∧
    consolAltCenter.core.lo = 13 ∧ consolAltCenter.core.hi = 15 ∧
    isOscillationBuy consolAltStage 4 = true := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  decide +kernel

/-! ### 四、同段表多分解正式三卖对立与十段最小长度见证 -/

/-- 手工给定的 8 点价格序列 `[12, 16, 12, 15, 8, 13, 6, 9]`（经 `legs` 生成 7 段，用于构造同段表、深度 1、观察起点 0、无完成块的多套开放账本）。 -/
def oppThirdSellPrices : List ℚ := [12, 16, 12, 15, 8, 13, 6, 9]
def oppThirdSellSteps : List (Seg ℚ) := legs oppThirdSellPrices
def oppThirdSellZ1 : Center ℚ := (Center.window? oppThirdSellSteps 0 6).get (by decide +kernel)
def oppThirdSellZ2 : Center ℚ := (Center.window? oppThirdSellSteps 3 6).get (by decide +kernel)
def oppThirdSellD1 : Decomposition ℚ := oneStage oppThirdSellSteps oppThirdSellZ1 1 (by decide +kernel)
def oppThirdSellD2 : Decomposition ℚ := oneStage oppThirdSellSteps oppThirdSellZ2 1 (by decide +kernel)

/-- 手工经 `openStage` 构造的两份同段表、深度 1、观察起点 0 的无完成块分解 `oppThirdSellD1` 与 `oppThirdSellD2`（切点表均为 `[0]`，
仅名义上同填 `noCapRule`，块规则不参与 `legal` 校验）：前者单枢 `oppThirdSellZ1` 核为 `[12, 15]`，
后者只记中枢 `oppThirdSellZ2`（核 `[8, 13]`，漏记可成核的段 0 至 2）；在切点 7 处，
正式第三类卖点 `isThirdSell` 分别为 `true` 与 `false`，
阶段 `phaseAt` 分别为 `some .departure` 与 `some .oscillation`（同时记入 `[0, 3)` 与 `[3, 6)` 的版本见 `same_rule_two_decomps_opposite_thirdSell_full`）。 -/
theorem same_rule_two_decomps_opposite_thirdSell :
    oppThirdSellD1.steps = oppThirdSellD2.steps ∧
    oppThirdSellD1.depth = 1 ∧ oppThirdSellD2.depth = 1 ∧
    oppThirdSellD1.origin = 0 ∧ oppThirdSellD2.origin = 0 ∧
    oppThirdSellZ1.core.lo = 12 ∧ oppThirdSellZ1.core.hi = 15 ∧
    oppThirdSellZ2.core.lo = 8 ∧ oppThirdSellZ2.core.hi = 13 ∧
    isThirdSell oppThirdSellD1 7 = true ∧
    isThirdSell oppThirdSellD2 7 = false ∧
    phaseAt oppThirdSellD1 7 = some .departure ∧
    phaseAt oppThirdSellD2 7 = some .oscillation := by
  decide +kernel

/-- 手工从 `oppThirdSellSteps` 窗口 `[0, 3)`（零基段 0 至 2）构造的中枢（`Center ℚ`），
与 `oppThirdSellZ2` 一并构成 `oppThirdSellD2Full` 的中枢表。 -/
def oppThirdSellZ0 : Center ℚ := (Center.window? oppThirdSellSteps 0 3).get (by decide +kernel)
def oppThirdSellD2Full : Decomposition ℚ :=
  openStage oppThirdSellSteps 1 0 (by decide) [oppThirdSellZ0, oppThirdSellZ2]
    (by decide +kernel) (by decide +kernel)

/-- 手工经 `openStage` 构造的两份同段表、深度 1、观察起点 0、
切点表 `[0]` 的无完成块分解 `oppThirdSellD1` 与 `oppThirdSellD2Full`（仅名义上同填 `noCapRule`，
块规则不参与 `legal` 校验）：与 `oppThirdSellD2` 相比，
`oppThirdSellD2Full` 同时记入 `[0, 3)`（`CanSeedCenter oppThirdSellSteps 0 = true`）与 `[3, 6)` 两枢；
在切点 7 处，正式第三类卖点 `isThirdSell` 在前者为 `true`、在后者为 `false`，且后者阶段 `phaseAt` 为 `some .oscillation`。 -/
theorem same_rule_two_decomps_opposite_thirdSell_full :
    oppThirdSellD1.steps = oppThirdSellD2Full.steps ∧
    oppThirdSellD1.depth = 1 ∧ oppThirdSellD2Full.depth = 1 ∧
    oppThirdSellD1.origin = 0 ∧ oppThirdSellD2Full.origin = 0 ∧
    oppThirdSellD1.marks = [0] ∧ oppThirdSellD2Full.marks = [0] ∧
    CanSeedCenter oppThirdSellSteps 0 = true ∧
    isThirdSell oppThirdSellD1 7 = true ∧
    isThirdSell oppThirdSellD2Full 7 = false ∧
    phaseAt oppThirdSellD2Full 7 = some .oscillation := by
  decide +kernel

/-- 在 `Fm82BottomThirdSell` 手工构造的同段表双视角分解 `oldView`（无完成块、规则 `noCapRule`）与 `newView`（含完成块、
规则 `sampleRule`）上，切点 9 处正式第三类卖点 `isThirdSell` 在 `oldView` 为 `true`、在 `newView` 为 `false`。 -/
theorem fm82_bottom_views_opposite_thirdSell_at_9 :
    oldView.steps = newView.steps ∧
    isThirdSell oldView 9 = true ∧
    isThirdSell newView 9 = false := by
  decide +kernel

/-- 在 `Fm82SecondBuy` 手工构造的分解 `turnStage .lowerRetest` 与手给端点差力度 `judge .lowerRetest` 上：段表长度为 10，
切点 10 处 `completedPairPrices?` 为 `some (14, 17, 13)`，买侧 `secondStrength?` 为 `some .weak`，
且 `¬ ((14 : ℚ) ≤ 13)`（即回试末价 13 低于一买末价 14）。 -/
theorem v4_vs_v1_min_length_ten :
    (turnStage .lowerRetest).steps.length = 10 ∧
    completedPairPrices? (turnStage .lowerRetest) (judge .lowerRetest) 10 = some (14, 17, 13) ∧
    secondStrength? (turnStage .lowerRetest) (judge .lowerRetest) .up 10 = some .weak ∧
    ¬ ((14 : ℚ) ≤ 13) := by
  decide +kernel

/-! ### 五、卖侧一二类点、三类与类三类点及单层镜像分解前提满足实例 -/

/-- 手工将 `strongestPrices` 逐点取负得到的 11 点价格序列（经 `legs` 生成 10 段，用于构造卖侧顶背驰与二卖最强档实例）。 -/
def sellStrongestPrices : List ℚ := strongestPrices.map Neg.neg
def sellStrongestSteps : List (Seg ℚ) := legs sellStrongestPrices
def sellFirstCenter : Center ℚ := (Center.window? sellStrongestSteps 0 3).get (by decide +kernel)
def sellLastCenter : Center ℚ := (Center.window? sellStrongestSteps 4 7).get (by decide +kernel)

def sellFinished : Finished sellStrongestSteps where
  first := 0
  stop := 8
  bounded := by decide +kernel
  centers := [sellFirstCenter, sellLastCenter]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel

def sellStrongestView : Decomposition ℚ where
  depth := 1
  rule := sampleRule
  steps := sellStrongestSteps
  marks := [0, 8]
  ledger :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg sellStrongestSteps[i.val]
      legal := by decide +kernel
      completed := [sellFinished]
      aligned := rfl
      centers := [sellFirstCenter, sellLastCenter]
      chronological := sellFinished.ordered
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by
        intro b hb
        have he := List.mem_singleton.mp hb
        subst b
        decide +kernel
      origin := 8
      originBounded := by decide +kernel }
  closingDir? := fun i => sellStrongestSteps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h

def sellStrongestJudge : StrengthJudge ℚ := divJudge amplitude .strict sellStrongestPrices

/-- 手工构造分解 `sellStrongestView`（深度 1、规则 `sampleRule`、切点 `[0, 8]`、
观察起点 8）与手给端点差力度 `sellStrongestJudge` 的卖侧见证：切点 8 满足 `isFirstSell`，
切点 10 满足卖侧 `secondStrength? = some .strongest` 与 `isSecondSell`，
且 `recent 0 8 = some sellLastCenter` 满足 `sellLastCenter.start + 3 ≤ 8` 与 `sellLastCenter.stop < 8`。 -/
theorem premise_witness_first_and_second_sell :
    isFirstSell sellStrongestView sellStrongestJudge 8 = true ∧
    secondStrength? sellStrongestView sellStrongestJudge .down 10 = some .strongest ∧
    isSecondSell sellStrongestView sellStrongestJudge 10 = true ∧
    sellStrongestView.recent 0 8 = some sellLastCenter ∧
    sellLastCenter.start + 3 ≤ 8 ∧
    sellLastCenter.stop < 8 := by
  decide +kernel

/-- 手工经 `oneStage` 构造的深度 0 无完成块分解（段表 `strongestSteps`、单枢 `strongestOldCenter`、规则 `noCapRule`、
观察起点 0），用于 `premise_witness_third_and_pseudo_both_sides` 的类第三类买点实例。 -/
def thirdBuyBaseStage : Decomposition ℚ := oneStage strongestSteps strongestOldCenter 0 (by decide +kernel)
def thirdSellBaseStage : Decomposition ℚ := oneStage oppThirdSellSteps oppThirdSellZ1 0 (by decide +kernel)

theorem premise_witness_third_and_pseudo_both_sides :
    isThirdBuy strongestOldView 10 = true ∧
    isPseudoThirdBuy thirdBuyBaseStage 10 = true ∧
    isThirdSell oppThirdSellD1 7 = true ∧
    isPseudoThirdSell thirdSellBaseStage 7 = true ∧
    thirdPoint strongestOldView .up 10 = true ∧
    thirdPoint oppThirdSellD1 .down 7 = true := by
  decide +kernel

/-- 将手工段表 `strongestSteps` 逐段经 `dualSeg` 映射到 `OrderDual ℚ` 得到的对偶段表，供下方 `dualOldView` 构造单层镜像分解使用。 -/
def dualOldSteps : List (Seg (OrderDual ℚ)) := strongestSteps.map dualSeg
def dualOldCenter : Center (OrderDual ℚ) := strongestOldCenter.dual

def dualOldView : Decomposition (OrderDual ℚ) where
  depth := 1
  rule := noCapRule
  steps := dualOldSteps
  marks := [0]
  ledger :=
    { validMarks := by simp
      price := fun i => DirectedEndpoints.fromSeg dualOldSteps[i.val]
      legal := by simp
      completed := []
      aligned := rfl
      centers := [dualOldCenter]
      chronological := by simp
      actual := by
        intro z hz
        simp only [List.mem_singleton] at hz
        subst z
        refine ⟨?_, ?_⟩
        · change strongestOldCenter.stop ≤ (strongestSteps.map dualSeg).length
          rw [List.length_map]
          decide +kernel
        · change (strongestSteps.map dualSeg).extract strongestOldCenter.start strongestOldCenter.stop =
            strongestOldCenter.cover.map dualSeg
          have hact : strongestSteps.extract strongestOldCenter.start strongestOldCenter.stop =
              strongestOldCenter.cover := by decide +kernel
          rw [← hact]
          simp [List.extract]
      respectsCuts := by
        intro z hz j hj
        simp only [List.mem_singleton] at hz hj
        subst z; subst j
        exact Or.inl (Nat.zero_le _)
      accounts := by simp
      origin := 0
      originBounded := Nat.zero_le _ }
  closingDir? := fun i => (strongestOldView.closingDir? i).map Dir.flip
  closingAtBase := fun h => by cases h

/-- 手工构造的单层成对镜像分解 `strongestOldView` 与 `dualOldView` 满足 `IsDualDecomp`，并配合手工常假力度判定满足镜像回调等式。 -/
theorem premise_witness_dual_decomp_mirror :
    IsDualDecomp strongestOldView dualOldView ∧
    (∀ (z : Center ℚ) (i k : Nat),
      (fun _ _ _ _ => false : StrengthJudge (OrderDual ℚ)) dualOldView z.dual i k =
      (fun _ _ _ _ => false : StrengthJudge ℚ) strongestOldView z i k) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, fun _ _ _ => rfl⟩

/-! ### 六、手工账本夹具与 `DivFrame` 示例 -/

/-- 夹具 1 价格序列（手工给定 3 点序列 `[10, 12, 11]`）：经 `legs` 生成 2 个严格交替段，不足三段成枢；
下方手工分解 `fixtureTransitionOnly` 经 `openStage` 手给深度 1、观察起点 0、切点表 `[0]`、空完成块、空中心表、
规则 `noCapRule` 与起笔作收笔方向（非规范塔提取），在切点 0 至 2 均为 `some .transition`。 -/
def fixtureTransitionPrices : List ℚ := [10, 12, 11]
def fixtureTransitionSteps : List (Seg ℚ) := legs fixtureTransitionPrices
def fixtureTransitionOnly : Decomposition ℚ :=
  openStage fixtureTransitionSteps 1 0 (by decide) [] (by simp) (by simp)

theorem fixture_transition_only_ok :
    CanSeedCenter fixtureTransitionSteps 0 = false ∧
    phaseAt fixtureTransitionOnly 0 = some .transition ∧
    phaseAt fixtureTransitionOnly 1 = some .transition ∧
    phaseAt fixtureTransitionOnly 2 = some .transition := by
  decide +kernel

/-- 夹具 2 价格序列（手工给定 7 点序列 `[10, 16, 12, 18, 11, 17, 13]`）：经 `legs` 生成 6 段；
下方手工分解 `fixtureOscillationBoth` 经 `oneStage` 手给深度 1、观察起点 0、切点表 `[0]`、无完成块、规则 `noCapRule`、
覆盖 `[0, 6)` 的单枢（核 `[12, 16]`）与起笔作收笔方向（非规范塔提取），
在切点 4 满足 `isOscillationBuy` 与 `isConfirmedOscillationBuy`，
在切点 5 满足 `isOscillationSell` 与 `isConfirmedOscillationSell`。 -/
def fixtureOscPrices : List ℚ := [10, 16, 12, 18, 11, 17, 13]
def fixtureOscSteps : List (Seg ℚ) := legs fixtureOscPrices
def fixtureOscCenter : Center ℚ := (Center.window? fixtureOscSteps 0 6).get (by decide +kernel)
def fixtureOscillationBoth : Decomposition ℚ :=
  oneStage fixtureOscSteps fixtureOscCenter 1 (by decide +kernel)

theorem fixture_oscillation_both_ok :
    fixtureOscCenter.core.lo = 12 ∧ fixtureOscCenter.core.hi = 16 ∧
    phaseAt fixtureOscillationBoth 4 = some .oscillation ∧
    isOscillationBuy fixtureOscillationBoth 4 = true ∧
    isConfirmedOscillationBuy fixtureOscillationBoth 4 = true ∧
    phaseAt fixtureOscillationBoth 5 = some .oscillation ∧
    isOscillationSell fixtureOscillationBoth 5 = true ∧
    isConfirmedOscillationSell fixtureOscillationBoth 5 = true := by
  decide +kernel

/-- 夹具 3 见证：在三组手工构造分解与手给端点差力度（`strongestNewView` 配 `strongestJudge`、
`turnStage .higherRetest` 配 `judge .higherRetest`、
`turnStage .lowerRetest` 配 `judge .lowerRetest`，均为深度 1、规则 `sampleRule`、切点 `[0, 8]`、
观察起点 8 且非规范塔提取）上，切点 10 处买侧 `secondStrength?` 分别返回 `some .strongest`、
`some .intermediate` 与 `some .weak`。 -/
theorem fixture_second_strength_three_tiers_ok :
    secondStrength? strongestNewView strongestJudge .up 10 = some .strongest ∧
    secondStrength? (turnStage .higherRetest) (judge .higherRetest) .up 10 = some .intermediate ∧
    secondStrength? (turnStage .lowerRetest) (judge .lowerRetest) .up 10 = some .weak := by
  decide +kernel

/-- 夹具 4（手工趋势背驰 `DivFrame` 封装）：手给底层分解 `stage := strongestNewView`（深度 1、规则 `sampleRule`、切点 `[0, 8]`、
观察起点 8、非规范塔提取）、原始价格序列 `strongestPrices` 与 `opened := none`（无开放尾段），并附上 `observed`、
`chronological` 与 `boundary` 证据。 -/
def fixtureDivFrameTrend : DivFrame sampleRule 1 strongestPrices where
  stage := strongestNewView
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

theorem fixture_divframe_trend_ok :
    let leave := (strongestSteps[7]?).get (by decide +kernel)
    (trendWindowOfDecomp? fixtureDivFrameTrend.stage strongestFirstCenter strongestLastCenter leave.source).isSome = true ∧
    divJudge amplitude .strict strongestPrices fixtureDivFrameTrend.stage strongestLastCenter 3 7 = true ∧
    isFirstBuy fixtureDivFrameTrend.stage (divJudge amplitude .strict strongestPrices) 8 = true := by
  decide +kernel

/-- 夹具 5 价格序列（手工给定 6 点序列 `[20, 10, 14, 11, 15, 7]`）：前 5 点经 `legs` 生成 4 个已完成段（零基段 0 为 20 至 10、幅度 10，
段 `[1, 4)` 即零基段 1 至 3 成核 `[11, 14]`），下方 `fixtureConsolDivStage` 经 `oneStage` 手给深度 1、观察起点 0、
切点表 `[0]`、无完成块、规则 `noCapRule` 与起笔作收笔方向（非规范塔提取），
`fixtureDivFrameConsol` 在其上手给 `opened := some 4`（对应末段 15 至 7、幅度 8）封装为 `DivFrame`。 -/
def fixtureConsolDivPrices : List ℚ := [20, 10, 14, 11, 15, 7]
def fixtureConsolDivSteps : List (Seg ℚ) := legs [20, 10, 14, 11, 15]
def fixtureConsolDivCenter : Center ℚ := (Center.window? fixtureConsolDivSteps 1 4).get (by decide +kernel)
def fixtureConsolDivStage : Decomposition ℚ :=
  oneStage fixtureConsolDivSteps fixtureConsolDivCenter 1 (by decide +kernel)

def fixtureDivFrameConsol : DivFrame noCapRule 1 fixtureConsolDivPrices where
  stage := fixtureConsolDivStage
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
  chronological := by decide +kernel
  opened := some 4
  boundary := by
    intro j hj
    simp only [Option.some.injEq] at hj
    subst j
    refine ⟨by decide, ?_⟩
    change (match fixtureConsolDivSteps.getLast? with
      | none => 4 = 0
      | some s => s.source.last = 4 ∨ s.source.last + 1 = 4)
    have hlast : fixtureConsolDivSteps.getLast? = some (leg 3 11 15) := by decide +kernel
    rw [hlast]
    exact Or.inl rfl

theorem fixture_divframe_consol_ok :
    fixtureConsolDivCenter.core.lo = 11 ∧ fixtureConsolDivCenter.core.hi = 14 ∧
    (consolWindowPair fixtureDivFrameConsol 0 .down).2 = none ∧
    (consolWindowPair fixtureDivFrameConsol 0 .down).1.any (fun w =>
      decide (evalForce (amplitude.atWindow w) fixtureConsolDivPrices .down .earlier = some 10) &&
      decide (evalForce (amplitude.atWindow w) fixtureConsolDivPrices .down .later = some 8) &&
      DivGeometry.passes .strict (amplitude.atWindow w) fixtureConsolDivPrices .down w) = true := by
  decide +kernel

/-- 在手工构造分解 `strongestNewView`、`sellStrongestView` 与手给力度 `strongestJudge`、
`sellStrongestJudge` 上的实例：`strongestNewView` 的 `recent 0 3` 与 `recent 0 7` 依次为 `strongestFirstCenter` 与 `strongestLastCenter` 且满足 `stop ≤ start`，
`prices? 7 = some (19, 14)`；切点 8 处买侧 `constructionOutcome?` 为 `some .forming`、
`rhythmAt?` 为 `some .bottom`，卖侧 `constructionOutcome?` 为 `some .forming`、
`rhythmAt?` 为 `some .top`。 -/
theorem premise_witness_recent_and_rhythm :
    strongestNewView.recent 0 3 = some strongestFirstCenter ∧
    strongestNewView.recent 0 7 = some strongestLastCenter ∧
    strongestFirstCenter.stop ≤ strongestLastCenter.start ∧
    strongestNewView.prices? 7 = some (19, 14) ∧
    constructionOutcome? strongestNewView strongestJudge .up 8 = some .forming ∧
    rhythmAt? strongestNewView strongestJudge 8 = some .bottom ∧
    constructionOutcome? sellStrongestView sellStrongestJudge .down 8 = some .forming ∧
    rhythmAt? sellStrongestView sellStrongestJudge 8 = some .top := by
  decide +kernel

end ChanTest.SignalWitnesses
