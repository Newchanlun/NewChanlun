import FeedbackClock
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level ChanLab.Signal
open R2.CanonDeep R2.StreamDepth R2.UniversalStream
namespace R2.Feedback

theorem lastTime (N w : Nat) : (times N w).getLastD 0 = N*w := by
  cases N with
  | zero => change 0=0*w;simp
  | succ n => simp [timeSnoc]

/-- 固定行情上，从本层最新发布端点到当前已封底段尾（含所有较低层尚未上送的段），余数精确。 -/
theorem unpromoted (p : CenterPolicy) (k n : Nat) :
    (base n).items.length - (published p k (base n)).getLastD 0 = (n-2) % width k := by
  rw [temporalCount,everyTick,lastTime,Nat.mul_comm]
  have e := Nat.mod_add_div (n-2) (width k)
  omega
#print axioms unpromoted
end R2.Feedback
