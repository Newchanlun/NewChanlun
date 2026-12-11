import BranchProof
namespace NewExit
open TO43 Policies ChanLab.Fin.FundPriceExit FundFills
structure Payment where
  px : ℚ
  returned : Nat
  cash : ℚ
  received : ℚ
  left : Nat
  loss : ℚ
  deriving DecidableEq
/-- 复核结构时钟确定后的实际交割；只读原入场 Book 和指定拍可成交的 Quote。 -/
def payment (xs : H) (n : Nat) (floor : ℚ) : Option Payment := do
  guard (0<n)
  let p ← recordedPurchase
  let b ← xs[n-1]?
  let s : State :=
    {book := p.purchase.account, first := .buy, begun := true, opened := p.purchase.qty,
     live := some ⟨.sell,p.purchase.account.shares,floor⟩}
  let z := settle unitVenue s (b.lo:ℚ) 1
  return ⟨b.lo,z.returned,z.book.cash,z.book.received,z.book.shares,p.purchase.account.bought-z.book.received⟩
set_option maxHeartbeats 4000000
set_option maxRecDepth 80000
theorem two_structure_payments :
    payment tape 1952 0 = some ⟨26386,1,64234,26386,0,-4234⟩ ∧
    payment lower 2030 0 = some ⟨14110,1,51958,14110,0,8042⟩ := by decide +kernel
theorem two_price_payments :
    payment tape 2203 19000 = some ⟨19000,1,56848,19000,0,3152⟩ ∧
    payment lower 1964 19000 = some ⟨19000,1,56848,19000,0,3152⟩ := by decide +kernel
theorem both_first_touches :
    ((tape.drop 1196).findIdx? (fun b => decide (0 < b.lo ∧ b.lo ≤ 19000))) = some 1006 ∧
    ((lower.drop 1196).findIdx? (fun b => decide (0 < b.lo ∧ b.lo ≤ 19000))) = some 767 := by decide +kernel
end NewExit
