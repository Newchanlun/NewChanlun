module

import ChanLab.Refuted.Fin.OptionExit
open ChanLab.Signal.AmericanCRR ChanLab.Fin.Prefix ChanLab.Fin.OptionExit ChanLab.Fin.OptionExit.Paths ChanLab.Fin.OptionExit.TwoLoss

/-! # R2 集成消费：在同一先跌前缀上配平两种方案的初始股当量。 -/
namespace ChanLabTools.OptionExitMatched
/-- 同一树的两种买持方案，均从 17600 元开始；外部正价、零费与足额容量给定。 -/
def optIn := (Action.buy ⟨seriesOf t,1600,q,0,decide (0 < (seriesOf t).maturity ∧ 1600 ≤ (1600:Nat))⟩).execute
  (initialFor (seriesOf t) 17600)
def stkIn := Stock.buy venue 17600 16 16 1100 1100
def out (up : Bool) := (Action.expiry (fixingFor t 2 (spot up) 0)).execute optIn.2
def stockOut (up : Bool) := Stock.sell venue stkIn 0 (spot up) 1100
def stockLoss (up : Bool) := FundFills.cf (stockOut up)
def callLoss (up : Bool) := (out up).2.b.netCost
set_option maxRecDepth 20000
theorem deltaAtEntry :
    nodeDelta (amerCall tree 1) tree 16 = 11/16 ∧ optIn.1 = true ∧
    optIn.2.b.oldN = 1600 ∧ optIn.2.b.bought = 5200 ∧
    stkIn.qtyBought = 1100 ∧
    (optIn.2.b.oldN:ℚ) * (seriesOf t).mult * nodeDelta (amerCall tree 1) tree 16 = (stkIn.qtyBought:ℚ) := by
  decide +kernel
theorem receipts (up : Bool) :
    Stock.closedLoss 1100 (stockOut up) = some (stockLoss up) ∧
    (out up).1 = true ∧ (out up).2.b.oldN = 0 ∧
    (out up).2.b.fees = 0 ∧
    (stockLoss up, callLoss up) = (if up then (1100,3600) else (7700,5200)) := by
  cases up <;> decide +kernel
theorem comparison :
    max (callLoss false) (callLoss true) < max (stockLoss false) (stockLoss true) ∧
    ¬ (∀ up, callLoss up < stockLoss up) := by decide +kernel

/-- 同额本金、无费、无残仓；两条分支共用同一买后账。 -/
example (up : Bool) :
    stkIn.principal = 17600 ∧ optIn.2.b.principal = 17600 ∧
    stkIn.cash = 0 ∧ optIn.2.b.cash = 12400 ∧ (stockOut up).fees = 0 ∧
    (stockOut up).shares = 0 ∧ (out up).2.b.newN = 0 ∧
    17600 - (stockOut up).cash = stockLoss up ∧ 17600 - (out up).2.b.cash = callLoss up := by
  cases up <;> decide +kernel

end ChanLabTools.OptionExitMatched
