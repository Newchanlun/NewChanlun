import Finite
import Mathlib.SetTheory.Cardinal.Finite
namespace R2.FinitePivot
/-- 把每个合法区间编码成两档价格所得的统一宽松上界；不声称状态极小。 -/
theorem stateSlots (n:Nat):Nat.card (State (Fin n)) ≤ 2+3*n^2:=by
 have h:=Nat.card_le_card_of_injective (code (P:=Fin n)) codeInj
 rw [Nat.card_sum,Nat.card_sum,Nat.card_sum] at h
 simp at h
 rw [pow_two];omega
#print axioms stateSlots
end R2.FinitePivot
