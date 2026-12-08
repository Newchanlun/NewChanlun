module

public import Chan.Audit.Separation.Fm82SecondBuy
public import Chan.Audit.Literal.SignalsAndLevels

/-!
# FM-82：B-14 底部三卖之后回落但不破底

旧视角保留同一核并把离开段计作末覆盖段；新视角把离开段留给已完成趋势的末段。
两者在同一段表读数，显式区分旧枢的卖点与本级转折后的买点。
-/

@[expose] public section

namespace Chan.Audit.Cases.Fm82BottomThirdSell

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Audit.Literal
open Chan.Audit.Separation.Fm82ThirdPoints
open Chan.Audit.Separation.Fm82SecondBuy

def oldCenter : Center ℚ := (Center.window? (steps .higherRetest) 4 8).get (by decide +kernel)
def oldView := oneStage (steps .higherRetest) oldCenter 1 (by decide +kernel)
def newView := turnStage .higherRetest

/-- B-14 附录第 6 条：旧核 [18, 19] 未变。切点 8 为实际力度一买，
切点 9 在旧视角报正式三卖，切点 10 在新视角报次强二买。
紧邻的下一段从 17 回落到 15，整段最低 15 大于底价 14。 -/
theorem thirdSellThenNonBreakingSecondBuy :
    oldView.steps = newView.steps ∧
    oldCenter.core = (lastCenter .higherRetest).core ∧
    oldCenter.core.lo = 18 ∧ oldCenter.core.hi = 19 ∧
    isFirstBuy newView (judge .higherRetest) 8 = true ∧
    oldCenter.thirdAt .down oldView.steps 7 = true ∧
    thirdGeometry oldView .down 9 = true ∧
    isThirdSell oldView 9 = true ∧
    secondStrength? newView (judge .higherRetest) .up 10 = some .intermediate ∧
    isSecondBuy newView (judge .higherRetest) 10 = true ∧
    newView.prices? 7 = some (19, 14) ∧
    newView.prices? 9 = some (17, 15) ∧
    (newView.steps[9]?.map (fun s => s.range.lo)) = some 15 ∧
    TrendFormingProspect oldView.steps [oldCenter] .down 10 = false := by
  decide +kernel

/-- 字面层的整数桥接仅取同一判例中的已知整价格；背驰值来自已完成趋势的一买。 -/
def computedScenario : BottomThirdSellScenario :=
  let leave := (newView.steps[7]?).get (by decide)
  let rebound := (newView.steps[8]?).get (by decide)
  let retest := (newView.steps[9]?).get (by decide)
  ⟨oldCenter.core.lo.floor, oldCenter.core.hi.floor, leave.range.lo.floor,
    isFirstBuy newView (judge .higherRetest) 8, rebound.range.hi.floor, retest.range.lo.floor⟩

/-- B-14：桥接的五个价格原本就是整数，取整不改变任何价格。 -/
theorem integerProjectionExact :
    let leave := (newView.steps[7]?).get (by decide)
    let rebound := (newView.steps[8]?).get (by decide)
    let retest := (newView.steps[9]?).get (by decide)
    oldCenter.core.lo = 18 ∧ oldCenter.core.hi = 19 ∧ leave.range.lo = 14 ∧
    rebound.range.hi = 17 ∧ retest.range.lo = 15 := by
  decide +kernel

/-- B-14：同一样本投影到既有字面载体后，纯结构三卖和不破前低的回落成立，
紧随一段破底不成立。 -/
theorem computedScenarioSeparates :
    b14_pureStructuralThirdSellLiteral computedScenario ∧
    b14_nextLegFormsNonBreakingSecondBuy computedScenario ∧
    ¬ b14_nextLegBreaksPriorLow computedScenario := by
  decide +kernel

/-- B-14：以实算情景满足既有字面层的存在陈述。 -/
theorem literalSeparationFromHistory : b14_bottomThirdSellSeparatesFromTrendBreak :=
  ⟨computedScenario, computedScenarioSeparates⟩

end Chan.Audit.Cases.Fm82BottomThirdSell

