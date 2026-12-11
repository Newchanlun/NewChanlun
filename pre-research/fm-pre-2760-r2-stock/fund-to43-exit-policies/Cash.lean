import PriceWindows
import TO43.QuoteFacts
namespace Policies
open TO43 ChanLab.Fin.FundPriceExit
structure CashCheck where
  qty : Nat
  received : ℚ
  left : Nat
  cash : ℚ
  loss : ℚ
  deriving DecidableEq
/-- 同一实买接原报价指定拍；本入口仅复核时标给定后的成交金额。
首次资格由 Run 的每拍扫描判定。 -/
def cashAt (n : Nat) : Option CashCheck := do
  let e ← recordedPurchase
  let q ← atBar n
  let m := sale unitVenue e.purchase.account 0 q
  return ⟨m.qty,m.account.received,m.account.shares,m.account.cash,e.purchase.account.bought-m.account.received⟩
set_option maxRecDepth 80000
set_option maxHeartbeats 4000000
theorem early_cash : cashAt 1952 = some ⟨1,26386,0,64234,-4234⟩ := by decide +kernel
theorem touch_cash : cashAt 2203 = some ⟨1,19000,0,56848,3152⟩ := by decide +kernel
theorem union_cash : cashAt 2461 = some ⟨1,10310,0,48158,11842⟩ := by decide +kernel
end Policies
