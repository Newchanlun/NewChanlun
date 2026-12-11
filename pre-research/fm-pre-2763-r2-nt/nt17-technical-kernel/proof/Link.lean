module
public import Stack
public import Endpoints
@[expose] public section
namespace Technical.Kernel
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base
/-- 沿用 penPivots 的全部候选、连边、在线栈及原修补预算。 -/
theorem pivots_of_complete (bs : List (MergedBar ℚ)) (xs : List Fk)
    (hs : scanLocalFractals bs = xs)
    (ha : anchorOf (fun a b => decide (ValidPenPair oldPenRule bs a b)) xs = xs)
    (hr : penPivots.penRepair .preferEarlier (fun a b => decide (ValidPenPair oldPenRule bs a b)) xs none xs = none) :
    penPivots oldPenRule bs .preferEarlier = xs := by
  unfold penPivots
  rw [hs]
  change penPivots.saturatePivots .preferEarlier _ xs (2 * xs.length ^ 2 + 1)
    (anchorOf (fun a b => decide (ValidPenPair oldPenRule bs a b)) xs) = xs
  rw [ha,penPivots.saturatePivots,hr]

theorem parse_connect (bs : List (MergedBar ℚ)) :
    parsePens oldPenRule bs = connect (penPivots oldPenRule bs .preferEarlier) := by
  unfold parsePens
  cases penPivots oldPenRule bs .preferEarlier <;> rfl

theorem alt_ext {a b : AltSeq ℚ} (h : a.items = b.items) : a = b := by
  cases a; cases b
  exact (AltSeq.mk.injEq ..).mpr h

end Technical.Kernel
