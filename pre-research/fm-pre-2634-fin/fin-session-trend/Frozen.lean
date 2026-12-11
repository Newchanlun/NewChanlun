module
public import Evidence
import Mathlib.Tactic
namespace SessionResult
open NewClockTree Chan.Defs.Dynamics
@[expose] public section

/-- 原逐拍分型时钟。不是从固定的所指窗口查 false，而是检查一切可见登记枢。 -/
def smallFrozen (h : List ℚ) := (FinClockFrame.frame? h).all fun f =>
  decide (f.stage.ledger.centers.length ≤ 1)
def boundedTape (row : List ℚ) := (List.range 19).all fun i => smallFrozen (row.take (i+1))
def checkBook (m : Time) := (List.finRange 19).all fun w => boundedTape (tape width m w)
set_option maxHeartbeats 1600000 in
theorem nearBook : checkBook 17=true := by decide +kernel
set_option maxHeartbeats 1600000 in
theorem farBook : checkBook 18=true := by decide +kernel

theorem allRaw (m : Time) (hm : m=17 ∨ m=18) (w : Leaf) (t : Time) :
    smallFrozen ((tape width m w).take (t.val+1))=true := by
  have k : checkBook m=true := by rcases hm with rfl|rfl; exact nearBook; exact farBook
  have leaf := List.all_eq_true.mp k w (List.mem_finRange _)
  exact List.all_eq_true.mp leaf t.val (List.mem_range.mpr t.isLt)

end
end SessionResult
