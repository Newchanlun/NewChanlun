module
import FiniteBase
open Chan.Defs.Order
namespace Chan.Proofs.OrderIntervals
@[expose] def relPosSwap : RelPos → RelPos
  | .separatedUp => .separatedDown
  | .separatedDown => .separatedUp
  | .expansionUp => .expansionDown
  | .expansionDown => .expansionUp
  | .coresOverlap => .coresOverlap

example : FM12.swap = relPosSwap := by rfl
end Chan.Proofs.OrderIntervals
