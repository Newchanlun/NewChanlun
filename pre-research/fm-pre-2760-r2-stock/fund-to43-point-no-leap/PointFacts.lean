import PointPath
import QuoteCash
namespace PointPath
open TO43 Chan.Defs.Order

/-- 从严格高于 g 的价开始，不跳穿意味着首个不高于 g 的实报恰等于 g。 -/
theorem first_touch_eq {g p : Int} {xs : H} {b : Bar Int}
    (above : g < p) (nj : NewExit.noLeap g p xs = true)
    (hit : xs.find? (fun v => decide (v.lo ≤ g)) = some b) : b.lo = g := by
  induction xs generalizing p with
  | nil => simp at hit
  | cons a as ih =>
    have h := Bool.and_eq_true_iff.mp nj
    have step := of_decide_eq_true h.1
    by_cases le : a.lo ≤ g
    · have eq : a = b := by simpa [List.find?, le] using hit
      subst b
      omega
    · apply ih (p := a.lo) (by omega) h.2
      simpa [List.find?, le] using hit

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
/-- 这几张给定时标的成交账是数值核算；许可和首次时标另由原机取证。 -/
theorem prescribed_payments :
    NewExit.payment stem 2005 19000 = some ⟨19000,1,56848,19000,0,3152⟩ ∧
    NewExit.payment (path 18751) 2007 0 = some ⟨18751,1,56599,18751,0,3401⟩ ∧
    NewExit.payment (path 19249) 2007 0 = some ⟨19249,1,57097,19249,0,2903⟩ := by decide +kernel
end PointPath
#print axioms PointPath.first_touch_eq
#print axioms PointPath.same_stem
#print axioms PointPath.common_input
#print axioms PointPath.stem_data
#print axioms PointPath.data
#print axioms PointPath.prescribed_payments
#print axioms SepClock.needs_formed
#print axioms SepClock.pair_source
#print axioms NewExit.same_book
