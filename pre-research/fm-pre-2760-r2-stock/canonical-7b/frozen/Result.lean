import Ruling
import Visibility
open FundFills
namespace Fund7b
theorem liveNoEarlier : ∀ n, 76 ≤ n → n < 134 → cutsFor 1 (pre n) = [] := noEarlier

/-- 发生于同一认证分解规则、同一行情、同一回补后首个正式三卖。 -/
theorem refute_SharesDominateAtSellPointR : ¬ SharesDominateAtSellPointR := refuteOfScan liveNoEarlier
theorem samePublicTape : trace prices = market := commonTape liveNoEarlier
theorem feeCase : ActualPair feeVenue (termsFor .standard) (trace prices) 48 75 134 24 15 9 700 600 800 := by
  rw [samePublicTape]; exact realPairStandard
theorem fee_exit_diff : (runSpot .standard .reinvest (trace prices)).book.cash -
    (runSpot .standard .keepCash (trace prices)).book.cash = -12018/10 := by
  rw [samePublicTape]; decide +kernel
set_option maxRecDepth 100000 in
theorem quoteLag : sellSignal (pre 47) = some 24 ∧ rebuySignal (pre 74) = some 15 := by decide +kernel
#print axioms Fund7b.quoteLag
#print axioms Fund7b.refute_SharesDominateAtSellPointR
#print axioms Fund7b.samePublicTape
#print axioms Fund7b.feeCase
#print axioms Fund7b.fee_exit_diff
end Fund7b
