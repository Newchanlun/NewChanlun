import ReversalTower
namespace Reversal
open Chan.Defs Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal ChanLab.Tower ChanLab.Signal
set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- 只消费报价时标 i 及以前的数据；输出已封摆数与深度 1 确认行（映回底层）。 -/
def atTime (i : Nat) : Nat × Option (List Nat) :=
  let b := RawCover.closedBase (tape.take (i+1)) (clockOK.prefix (List.take_prefix _ _))
  (b.items.length,(confirmedCuts R dir b)[1]?)

theorem clockRead : atTime 71 = (70,none) ∧ atTime 72 = (71,some [0,71]) ∧
    atTime 141 = (140,some [0,71]) ∧ atTime 142 = (141,some [0,71,141]) := by decide +kernel
#eval ([71,72,141,142] : List Nat).map fun i => (i,atTime i)
#print axioms clockRead
end Reversal
