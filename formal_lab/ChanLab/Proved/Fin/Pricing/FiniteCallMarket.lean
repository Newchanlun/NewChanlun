module

public import ChanLab.Proved.Fin.Pricing.FiniteCallMarket.Market
public import ChanLab.Proved.Fin.Pricing.GreeksTwoRows

/-! # 标准到期支付的条件期望也能使第二行分歧

`treeReads` 将同一个有限无套利市场的股票和看涨条件均值送入实际规范塔与确认塔；
首行同为 0 至 81 每 9 段一切，第二行分别为 [0,72] 与 [0,81]。
`match82` 将正概率指定路径的 82 笔价格逐点接回严格凸曲面，
`replayLeastMargin` 只使用该路径上的 Greeks 界。来源：已审 CallTree.Replay
及其非作者消费件 Independent.match82 / towersAndBand。
-/

open ChanLab.Fin.GreeksTwoRows
namespace ChanLab.Fin.FiniteCallMarket

@[expose] public section
noncomputable section

set_option maxRecDepth 10000

open Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower

/-- 股票输入也取同一分布下终值的条件均值，不直接填入行情表。 -/
def stockAlong (t : Time) : ℝ := historyMean t none (stock 81)

theorem recoveredStock : stockAlong = stockR := by
  funext t
  exact (pricesFromLaw t none).1

/-- 看涨输入只用终端股票的标准支付与路径前缀的价格历史求值。 -/
def pricedAlong (t : Time) : ℝ := historyMean t none (fun w => payoff (stock 81 w))

theorem recovered : pricedAlong = actual := funext (fun t => (pricesFromLaw t none).2)

theorem match82 (t : Time) :
    stockAlong t = stockR t ∧ pricedAlong t = surface.price (stockR t) (state t).τ (state t).σ := by
  rw [recoveredStock, recovered]
  exact ⟨rfl, rfl⟩

/-- 两列都从条件期望构段，来源区间沿用 P0a 的底层顶点坐标。 -/
def readStock : AltSeq ℝ := ⟨segsOfPts (List.ofFn stockAlong), by
  rw [recoveredStock]; exact stockBase.alternating⟩

def readCall : AltSeq ℝ := ⟨segsOfPts (List.ofFn pricedAlong), by
  rw [recovered]; exact optionBase.alternating⟩

theorem replayCertificate : Margin surface state stockAlong 20 ∧
    Tie surface state stockAlong 20 ∧ VAgree 20 stockAlong pricedAlong := by
  rw [recoveredStock, recovered]
  exact ⟨margin, ties, band20⟩

/-- 以原曲面偏导界计算的裕量，仅在条件期望复现的指定行情上取最小值 9/10。 -/
theorem replayLeastMargin :
    let gap := fun i j : Time => surface.δLo * (stockAlong j-stockAlong i) -
      (surface.θHi * |(state j).τ-(state i).τ| + surface.vHi * |(state j).σ-(state i).σ|)
    (∀ i j : Time, near 20 i j → stockAlong i < stockAlong j → (9:ℝ)/10 ≤ gap i j) ∧
      near 20 (0 : Time) 2 ∧ stockAlong 0 < stockAlong 2 ∧ gap 0 2 = (9:ℝ)/10 := by
  rw [recoveredStock]
  exact leastMargin

/-- 从两串条件均值读取已审的两行结果；不重复运算或另造读取器。 -/
theorem treeReads :
    (canonicalCuts (carryNineRule CarryNineParams.default) .firstSegment readStock).take 2 = [firstRow,[0,72]] ∧
    (canonicalCuts (carryNineRule CarryNineParams.default) .firstSegment readCall).take 2 = [firstRow,[0,81]] ∧
    (confirmedCuts (carryNineRule CarryNineParams.default) .firstSegment readStock).take 2 = [firstRow,[0,72]] ∧
    (confirmedCuts (carryNineRule CarryNineParams.default) .firstSegment readCall).take 2 = [firstRow,[0,81]] := by
  have ext' {a b : AltSeq ℝ} (h : a.items = b.items) : a = b := by cases a; cases b; congr
  have hs : readStock = stockBase := ext' (congrArg original recoveredStock)
  have hc : readCall = optionBase := ext' (congrArg original recovered)
  rw [hs, hc]
  exact realResults

end
end
end ChanLab.Fin.FiniteCallMarket
