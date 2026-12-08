module

public import Chan.Audit.Separation.Fm82ThirdPoints

/-!
# FM-82：B-11 第 54 课的四段卖点反事实

两条折线只保留反事实及正文触边例所需的价格次序，不是原图价格复算。
W19a 与 W19b 保留在测试道；此处另算正文条件与正式结构门的差别。
-/

@[expose] public section

namespace Chan.Audit.Cases.Fm82Lesson54

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Signal
open Chan.Audit.Separation.Fm82ThirdPoints

def counterSteps : List (Seg Nat) := legs [19, 12, 16, 6, 10]
def counterCenter := (Center.window? counterSteps 0 3).get (by decide)
def counterStage := oneStage counterSteps counterCenter 1 (by decide)
def counterBase := oneStage counterSteps counterCenter 0 (by decide)

def touchSteps : List (Seg Nat) := legs [19, 12, 16, 6, 12]
def touchCenter := (Center.window? touchSteps 0 3).get (by decide)
def touchStage := oneStage touchSteps touchCenter 1 (by decide)

/-- B-11 附录第 1 条：令反弹末价 10 低于 d1 的 12。四段上纯形态为真，
但第三段离开位置不过时序门；结构事件、正式三卖及类三卖均为假。 -/
theorem counterfactualFourLegSell :
    counterCenter.core.lo = 12 ∧ counterCenter.core.hi = 16 ∧
    counterStage.prices? 3 = some (6, 10) ∧
    counterCenter.thirdShapeAt .down counterSteps 2 = true ∧
    counterCenter.firstShapeIndex? .down counterSteps = some 2 ∧
    counterCenter.thirdAt .down counterSteps 2 = false ∧
    isThirdSell counterStage 4 = false ∧
    isPseudoThirdSell counterBase 4 = false := by
  decide +kernel

/-- B-11 附录第 1 条的触边对照：仅将反弹末价改为 12，纯形态已为假，
末段触核且切点 4 仍是震荡。 -/
theorem equalBoundaryStillOscillates :
    touchStage.prices? 3 = some (6, 12) ∧
    touchCenter.thirdShapeAt .down touchSteps 2 = false ∧
    touchCenter.thirdAt .down touchSteps 2 = false ∧
    phaseAt touchStage 4 = some .oscillation := by
  decide +kernel

end Chan.Audit.Cases.Fm82Lesson54

