import Extend
import Bounds
import NewCenter
import TO43.QuoteFacts
namespace NewExit
open Policies TO43 Chan.Defs Chan.Defs.Order Chan.Defs.Signal ChanLab.Fin.FundPriceExit FundFills
theorem same_prefix (n : Nat) (h : n ≤ fork) : lower.take n = tape.take n := by
  have len : common.length = fork := by decide +kernel
  unfold lower
  rw [List.take_append_of_le_length (len ▸ h)]
  simp [common, List.take_take, Nat.min_eq_left h]

/-- 原读数与买账只依赖当前可见数据；过去相同时，改后市不能改先前的资格。 -/
theorem same_signal (n : Nat) (h : n ≤ fork) (e : Entry) :
    ((fromBars (lower.take n)).map (Policies.read e)) =
    ((fromBars (tape.take n)).map (Policies.read e)) := by rw [same_prefix n h]

def stateFor (e : Entry) : State :=
  {book := e.pos.purchase.account, first := .buy, begun := true, opened := e.pos.purchase.qty,
   live := some ⟨.sell,e.pos.purchase.account.shares,0⟩}
structure Released where
  signed : Match
  state : State

/-- 只有原研究的具名许可和当拍原始行产生真实订单，才把同一单、同一股、
同一报价交给 FundFills.settle。两种读法核的是一笔，不把卖款加两次。 -/
def settleAt (e : Entry) (a : Option Policies.Permit) (r : Row) : Option Released := do
  let signed ← Policies.order e a r
  return ⟨signed,settle unitVenue (stateFor e) (r.bar.lo:ℚ) 1⟩

theorem same_book {e : Entry} {r : Row} {a : Option Policies.Permit} {v : Released}
    (h : settleAt e a r = some v) :
    ∃ p, a = some p ∧ p.owner = e.pos.name ∧ e.n < r.n ∧ allows p.rule r.bits ∧
      v.state.book = v.signed.account := by
  cases ho : Policies.order e a r with
  | none => simp [settleAt,ho] at h
  | some m =>
    unfold settleAt at h; simp only [ho, pure] at h
    cases h
    obtain ⟨p,ap,own,late,why,hm⟩ := order_source ho
    refine ⟨p,ap,own,late,why,?_⟩
    rw [hm]
    exact ChanLab.Fin.StockVoices.settle_book
      (⟨unitVenue,fun _ => e.pos.purchase.account,fun _ => ⟨.sell,e.pos.purchase.account.shares,0⟩,
        fun _ => (r.bar.lo:ℚ)⟩ : ChanLab.Fin.StockVoices.Desk Unit)
      () (stateFor e) rfl rfl 1

def noLeap (g prev : Int) : H → Bool
  | [] => true
  | b::bs => decide (¬ (g < prev ∧ b.lo < g)) && noLeap g b.lo bs
def smallSteps (prev : Int) : H → Bool
  | [] => true
  | b::bs => decide (0 < b.lo ∧ b.lo = b.hi ∧ (b.lo-prev).natAbs ≤ 378) && smallSteps b.lo bs
set_option maxRecDepth 80000
set_option maxHeartbeats 4000000
theorem fork_quote : (common.getLast?.map (·.lo)) = some 25240 := by decide +kernel
theorem bounded_steps : smallSteps 25240 suffix = true := by decide +kernel
theorem neither_skips : noLeap 19000 22152 (lower.drop 1196) = true ∧
    noLeap 19000 22152 (tape.drop 1196) = true := by decide +kernel
end NewExit
