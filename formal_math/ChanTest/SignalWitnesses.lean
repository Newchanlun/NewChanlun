module

public import Chan.Defs.Signal.RhythmTimeline
public import Chan.Defs.Dynamics.Divergence
public import Chan.Defs.Level.NoCap
public import Chan.Proofs.DirectionReadersStructure
public import Chan.Audit.Cases.Fm82BottomThirdSell

/-!
# FM-25 买卖点谓词族见证、反例与账本夹具（#2708）

本文件以可计算实例给出以下全部经内核核验（零未证占位）的见证与夹具：
1. 阶段单向推进为假的反例（震荡到离开再回到震荡）；
2. 二买最强档与旧枢正式三买在同段表双视角下的重合见证，以及同分解原末枢不重合见证；
3. 完备性结构版的反例（盘整完成块与非背驰趋势完成块）；
4. 同规则同深度同起点下两种合法分解在同切点第三类卖点结论相反的见证，以及 B-14 双视角显式对立补证；
5. B-10 理论最小段数 10 段界线与实算端价分离复核；
6. `Fm25Stmts.lean` 各类带前提陈述（含卖侧、类三类、确认震荡与 `IsDualDecomp` 成对镜像）的满足实例；
7. 覆盖各阶段形状且可对接 `Chan.Defs.Dynamics.DivFrame` 的账本夹具族，供 FM-41 共用。
-/

public section

namespace ChanTest.SignalWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry
open Chan.Proofs.DirectionReadersStructure
open Chan.Audit.Separation.Fm82ThirdPoints
open Chan.Audit.Separation.Fm82SecondBuy
open Chan.Audit.Cases.Fm82BottomThirdSell

/-- 汇总检查切点 `cut` 处主干十个买卖点谓词是否至少有一个为真。 -/
def anySignalAt (d : Decomposition ℚ) (j : StrengthJudge ℚ) (cut : Nat) : Bool :=
  isFirstBuy d j cut || isFirstSell d j cut ||
  isSecondBuy d j cut || isSecondSell d j cut ||
  isThirdBuy d cut || isThirdSell d cut ||
  isPseudoThirdBuy d cut || isPseudoThirdSell d cut ||
  isOscillationBuy d cut || isOscillationSell d cut

/-- 常真力度判定，用于证明即便放宽力度条件，结构仍不触发任何一类或二类信号。 -/
def constTrueJudge : StrengthJudge ℚ := fun _ _ _ _ => true

/-! ### 一、项 9：阶段单向推进为假（震荡 -> 离开 -> 震荡） -/

/-- 阶段回跳价格序列 `[0, 1, 0, 3, 2, 3, 0]`，生成 6 个严格交替的共端段。 -/
def phaseReturnPrices : List ℚ := [0, 1, 0, 3, 2, 3, 0]
def phaseReturnSteps : List (Seg ℚ) := legs phaseReturnPrices
def phaseReturnCenter : Center ℚ := (Center.window? phaseReturnSteps 0 3).get (by decide +kernel)
def phaseReturnStage : Decomposition ℚ := oneStage phaseReturnSteps phaseReturnCenter 1 (by decide +kernel)

/-- 项 9 反例：在 `phaseReturnStage` 上，切点 0 至 2 为中阴，切点 3 为震荡，
切点 4 与 5 为离开，切点 6 因末段 `[0, 3]` 重新与核 `[0, 1]` 重叠而退回震荡。 -/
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

/-! ### 二、项 4 与项 5：二买最强档与旧枢正式三买双视角重合、同枢不重合 -/

/-- 在底背驰 8 段后追加反弹至 23、回试至 20（严格高于旧末枢核上沿 19）。 -/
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

/-- 新趋势视角分解：切点 8 结清下跌趋势并设为新观察起点。 -/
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

/-- 同一段表的旧枢延伸视角：段 7 与段 8 均与核 `[18, 19]` 重叠，旧枢延伸至切点 9。 -/
def strongestOldCenter : Center ℚ := (Center.window? strongestSteps 4 9).get (by decide +kernel)
def strongestOldView : Decomposition ℚ := oneStage strongestSteps strongestOldCenter 1 (by decide +kernel)
def strongestNewOrigin0 : Decomposition ℚ := (strongestNewView.reorigin? 0).get (by decide +kernel)

/-- 项 4 与项 5 见证：切点 10 在新视角下为真实力度二买最强档，先导枢起点 4、止点 7，
离开段下标 8 满足 `4 + 3 ≤ 8` 且 `7 < 8`，且原末枢上 `thirdAt` 及换起点后的 `thirdPoint` 均为假；
同一段表的旧枢延伸视角在切点 10 报正式第三类买点。 -/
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

/-! ### 三、项 7：完备性结构版反例 -/

/-- 4 段单枢盘整，末段向下收在核 `[11, 15]` 内部 13。 -/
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

/-- 项 7 反例一（盘整完成块）：`consolCompleteFinished` 分类为盘整，起点 0 与终点 4
在全部合法观察起点 `0..4` 与常真力度下均不满足主干十个买卖点谓词中的任何一个。 -/
theorem completeness_structural_consolidation_counterexample :
    classifyTrend consolCompleteFinished = some .consolidation ∧
    consolCompleteFinished.first = 0 ∧
    consolCompleteFinished.stop = 4 ∧
    (List.range 5).all (fun o =>
      match consolCompleteStage.reorigin? o with
      | some d => !anySignalAt d constTrueJudge 0 && !anySignalAt d constTrueJudge 4
      | none => false) = true := by
  decide +kernel

/-- 8 段非背驰上涨趋势，前连接段幅度 4，末离开段幅度 10。 -/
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

/-- 非背驰上涨趋势块换观察起点 0 的同段表同账本分解。 -/
def nonDivTrendStage0 : Decomposition ℚ := (nonDivTrendStage.reorigin? 0).get (by decide +kernel)

/-- 项 7 读法敏感性（替换原 `completeness_structural_nondiv_trend_counterexample`）：
非背驰上涨趋势完成块的终点 8，在观察起点 8 与真实端点差力度下十谓词全假；
但力度判定取常真（结构版只看结构，不看力度）时同一切点是一卖，
同一账本换观察起点 0 时即使不看力度同一切点也是震荡卖点。
故该块只在「固定观察起点 8 且固定真实力度」的读法下无信号，不构成结构版完备性的反例。 -/
theorem nondiv_trend_end_reading_sensitive :
    classifyTrend nonDivTrendFinished = some .uptrend ∧
    nonDivTrendFinished.stop = 8 ∧
    nonDivTrendJudge nonDivTrendStage nonDivTrendC2 3 7 = false ∧
    anySignalAt nonDivTrendStage nonDivTrendJudge 8 = false ∧
    isFirstSell nonDivTrendStage constTrueJudge 8 = true ∧
    isOscillationSell nonDivTrendStage0 8 = true := by
  decide +kernel

/-- 同一盘整段表的另一账本：中枢取段 1 至 3（核 `[13, 15]`），完成块跨度仍为 `[0, 4)`。 -/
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

/-- 项 7 读法敏感性（追加）：反例一的盘整块终点 4 只在「固定账本」读法下无信号。
同段表、同规则、同深度、同块跨度 `[0, 4)` 的另一合法账本（中枢取段 1 至 3，仍分类为盘整）
在终点 4 报震荡买点。 -/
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

/-! ### 四、项 10：同规则双分解三卖结论相反、底部双视角补证与 B-10 最小段数 -/

/-- 7 段折线，支持同一规则 `noCapRule`、同一深度 1 与同一观察起点 0 下的两套合法中枢账本。 -/
def oppThirdSellPrices : List ℚ := [12, 16, 12, 15, 8, 13, 6, 9]
def oppThirdSellSteps : List (Seg ℚ) := legs oppThirdSellPrices
def oppThirdSellZ1 : Center ℚ := (Center.window? oppThirdSellSteps 0 6).get (by decide +kernel)
def oppThirdSellZ2 : Center ℚ := (Center.window? oppThirdSellSteps 3 6).get (by decide +kernel)
def oppThirdSellD1 : Decomposition ℚ := oneStage oppThirdSellSteps oppThirdSellZ1 1 (by decide +kernel)
def oppThirdSellD2 : Decomposition ℚ := oneStage oppThirdSellSteps oppThirdSellZ2 1 (by decide +kernel)

/-- 项 10a 见证：同段表、同深度 1、同观察起点 0 的两份 `StageLedger` 合法分解，
在切点 7 上分别报正式三卖为真与为假。两份都经 `openStage` 构造，切点表为 `[0]`、无完成块，
块规则 `noCapRule` 不参与合法性判定；第二份只记中枢 `[3, 6)`，漏记可成核的段 0 至 2，
不漏记的加强版见 `same_rule_two_decomps_opposite_thirdSell_full`。 -/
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

/-- 第二账本的完整版：同时记入段 0 至 2 成的中枢，使段表上全部可成核三段都被中枢覆盖。 -/
def oppThirdSellZ0 : Center ℚ := (Center.window? oppThirdSellSteps 0 3).get (by decide +kernel)
def oppThirdSellD2Full : Decomposition ℚ :=
  openStage oppThirdSellSteps 1 0 (by decide) [oppThirdSellZ0, oppThirdSellZ2]
    (by decide +kernel) (by decide +kernel)

/-- 项 10a 见证加强版（替换原 `same_rule_two_decomps_opposite_thirdSell`）：原第二账本只记中枢 `[3, 6)`，
漏掉可成核的段 0 至 2；本版第二账本同时记 `[0, 3)` 与 `[3, 6)`。两份分解同段表、同深度 1、同观察起点 0，
都无完成块（切点表 `[0]`，故块规则不参与合法性判定），在切点 7 上正式三卖一真一假。 -/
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

/-- 项 10a / 10c 补证：在 `Fm82BottomThirdSell` 的同一段表上显式断言切点 9 双视角三卖相反。 -/
theorem fm82_bottom_views_opposite_thirdSell_at_9 :
    oldView.steps = newView.steps ∧
    isThirdSell oldView 9 = true ∧
    isThirdSell newView 9 = false := by
  decide +kernel

/-- 项 10b 补证：验证 `Fm82SecondBuy.v4WeakButV1Rejects` 恰好采用理论最小段数 10，
并在实算三价 `(14, 17, 13)` 下满足版本四弱二买且不满足版本一不破低价格门。 -/
theorem v4_vs_v1_min_length_ten :
    (turnStage .lowerRetest).steps.length = 10 ∧
    completedPairPrices? (turnStage .lowerRetest) (judge .lowerRetest) 10 = some (14, 17, 13) ∧
    secondStrength? (turnStage .lowerRetest) (judge .lowerRetest) .up 10 = some .weak ∧
    ¬ ((14 : ℚ) ≤ 13) := by
  decide +kernel

/-! ### 五、卖侧、类三类、确认震荡与 `IsDualDecomp` 前提满足实例 -/

/-- 10 段顶背驰上涨趋势完成加二卖最强档（`strongestPrices` 整体取负构造卖侧实例）。 -/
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

/-- 满足卖侧一卖与二卖最强档陈述全部前提的实例。 -/
theorem premise_witness_first_and_second_sell :
    isFirstSell sellStrongestView sellStrongestJudge 8 = true ∧
    secondStrength? sellStrongestView sellStrongestJudge .down 10 = some .strongest ∧
    isSecondSell sellStrongestView sellStrongestJudge 10 = true ∧
    sellStrongestView.recent 0 8 = some sellLastCenter ∧
    sellLastCenter.start + 3 ≤ 8 ∧
    sellLastCenter.stop < 8 := by
  decide +kernel

/-- 深度 1 与深度 0 的向上、向下三类点与类三类点前提满足实例。 -/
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

/-- 成对镜像分解实例：将 `strongestOldView` 经 `dualSeg` 与 `Center.dual` 映射到 `OrderDual ℚ`。 -/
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

/-- 满足 `IsDualDecomp` 与对应力度回调条件的具体实例，覆盖镜像类陈述的全部前提。 -/
theorem premise_witness_dual_decomp_mirror :
    IsDualDecomp strongestOldView dualOldView ∧
    (∀ (z : Center ℚ) (i k : Nat),
      (fun _ _ _ _ => false : StrengthJudge (OrderDual ℚ)) dualOldView z.dual i k =
      (fun _ _ _ _ => false : StrengthJudge ℚ) strongestOldView z i k) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, fun _ _ _ => rfl⟩

/-! ### 六、项 12：账本夹具族（覆盖各阶段形状，供 FM-41 共用） -/

/-- 夹具 1（中阴无枢）：2 段严格交替折线 `[10, 12, 11]` 不足三段，不能成枢，全程处于中阴。 -/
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

/-- 夹具 2（单枢震荡含买侧与卖侧在线及确认震荡点）：
核 `[12, 16]`，切点 4 跌至 11 触核下沿后反弹（在线与确认震荡买），
切点 5 升至 17 触核上沿后回落（在线与确认震荡卖）。 -/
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

/-- 夹具 3（二类买点三档全覆盖）：分别在 `strongestNewView`、`turnStage .higherRetest`、
`turnStage .lowerRetest` 切点 10 处取到 `.strongest`、`.intermediate`、`.weak`。 -/
theorem fixture_second_strength_three_tiers_ok :
    secondStrength? strongestNewView strongestJudge .up 10 = some .strongest ∧
    secondStrength? (turnStage .higherRetest) (judge .higherRetest) .up 10 = some .intermediate ∧
    secondStrength? (turnStage .lowerRetest) (judge .lowerRetest) .up 10 = some .weak := by
  decide +kernel

/-- 夹具 4（FM-41 趋势背驰帧）：将底背驰趋势完成账本封装为 `DivFrame`，
绑定原始价格序列 `strongestPrices` 并核验 `observed`、`chronological` 与 `trendWindowOfDecomp?`。 -/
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

/-- 夹具 5（FM-41 盘整背驰帧）：价格序列 `[20, 10, 14, 11, 15, 7]`，
已完成段表含前 4 段（入枢段 20 到 10 幅度 10，中枢 `[11, 14]` 在下标 `1..4`），
末段 15 到 7（幅度 8，创出新低 7）记为开放尾段 `opened = some 4`，
封装为 `DivFrame` 供 `consolWindowPair` 构造入枢盘整背驰比较窗。 -/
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

/-- 补充前提满足实例：覆盖 `recent_mono`（双枢单调推进）、`prices?_eq_some_spec`、
`constructionOutcome?` 与 `rhythmAt?`（买侧底构造与卖侧顶构造）。 -/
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
