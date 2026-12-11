module
public import ChanLab.Proved.Fin.OptionExit.Paths

/-! # 同时真实亏损的两支：各自最坏数仍不能替代逐路径比较
两支都先跌；再跌至 9 或反弹至 15，同一买持、不设费用，均在到期时实退。
-/
namespace ChanLab.Fin.OptionExit.TwoLoss
open ChanLab.Signal.AmericanCRR ChanLab.Fin.Prefix ChanLab.Fin.OptionExit.Paths
@[expose] public section

def tree : CRRParams := ⟨5/4,3/4,1,14,by decide +kernel,by decide +kernel,by decide +kernel,by decide⟩
def t := termOf tree
def q := amerCall tree 2 16
def held := (entryFor (seriesOf t) q 200 200).execute (initialFor (seriesOf t) 1600)
def s0 := Stock.buy venue 1600 16 16 100 100
def spot (up : Bool) := (if up then tree.u else tree.d)*(tree.d*16)
def sb (up : Bool) := Stock.sell venue s0 0 (spot up) 100
def ob (up : Bool) := (Action.expiry (fixingFor t 2 (spot up) 0)).execute held.2
def sl (up : Bool) := FundFills.cf (sb up)
def ol (up : Bool) := (ob up).2.b.netCost

end
public section
set_option maxRecDepth 10000

theorem boughtAndClosed (up : Bool) :
    q = 13/4 ∧ held.1 = true ∧ held.2.b.oldN = 200 ∧ held.2.b.bought = 650 ∧
    held.2.b.cash = 950 ∧ s0.qtyBought = 100 ∧ s0.cash = 0 ∧
    Stock.closedLoss 100 (sb up) = some (sl up) ∧
    (ob up).1 = true ∧ (ob up).2.b.oldN = 0 ∧ (ob up).2.b.fees = 0 ∧
    0 < sl up ∧ 0 < ol up := by cases up <;> decide +kernel

/-- 同一棵树、相同到期、两重都亏钱：最坏 650<700，反弹支却 450>100。 -/
theorem crossed :
    spot false = 9 ∧ spot true = 15 ∧
    (sl false,ol false) = (700,650) ∧ (sl true,ol true) = (100,450) ∧
    max (ol false) (ol true) < max (sl false) (sl true) ∧
    ¬ (∀ up, ol up < sl up) := by
  decide +kernel

end
end ChanLab.Fin.OptionExit.TwoLoss
