import ChanExplore.AbsorbB
import ChanTest.ClosedFixtures

namespace FM33.Absorb.B.Witness
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def lower := FM33.Eval.fromDir .down [11,3,6,2,10,3,7,5,9,6,8,1]

def nextPens (ps : List (Pen Int)) : List (Pen Int) := Id.run do
  let some w := winner 0 0 ps | return []
  return (reduceB w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size+1))).1

def edges (ps : List (Pen Int)) :=
  ps.map fun p => (p.start.pivot.first / 4,p.stop.pivot.first / 4)

def endpoint : Option (Nat × Nat × Option Nat × Dir × Option Int × Nat × Int) := do
  let r ← (traceB lower 0)[1]?
  let inner ← lower[7]?
  return (r.seg.firstPen,r.endVertex,r.confirmIdx,r.seg.a.dir,(r.seg.c::r.seg.more).getLast?.map
    (fun (p : Pen Int) => p.stop.pivot.extreme),inner.stop.pivot.first / 4,inner.stop.pivot.extreme)

theorem B4 : endpoint = some (3,10,none,Dir.up,some 8,8,9) ∧ (8 : Int) < 9 := by exact ⟨rfl,by decide⟩
theorem lower_edges : edges (nextPens lower) = [(3,6),(6,7),(7,10),(10,11)] := by decide
theorem retraction :
    edges (nextPens (lower.take 9)) = [(3,6),(6,7),(7,8),(8,9)] ∧
    edges (nextPens (lower.take 10)) = [(3,6),(6,7),(7,10)] ∧
    ¬ nextPens (lower.take 9) <+: nextPens (lower.take 10) := by decide
def tiedPath := FM33.Eval.fromDir .down [11,3,6,2,10,2,9,2,8,3,11,4,10]
/-- 旧并列见证中的并列笔被首笔包含，新并入规则下均被首笔吸收，约化长度降为 4→3（不再破坏 L1 的 ≤4 界）。 -/
theorem tiedPath_old_absorbed :
    (nextPens (tiedPath.take 11)).length = 4 ∧ (nextPens tiedPath).length = 3 ∧
    ¬ nextPens (tiedPath.take 11) <+: nextPens tiedPath := by decide

/-- 新并入规则下并列笔越过 L（不被包含）仍使 L1 的 ≤4 界失效（8→7）。 -/
def tiedPathOut := FM33.Eval.fromDir .down [11,3,6,2,10,2,11,2,12,3,13,4,12]
theorem tied_L1_fails :
    (nextPens (tiedPathOut.take 11)).length = 8 ∧ (nextPens tiedPathOut).length = 7 ∧
    ¬ nextPens (tiedPathOut.take 11) <+: nextPens tiedPathOut := by decide

/-- 尽管 L1 在 `tiedPathOut` 上失效（8→7），旧约化笔列仍无第二段赢家（`winner = none`），与 B3′ 定理吻合。 -/
theorem tied_L1_fails_no_second_winner :
    winner 0 0 (nextPens (tiedPathOut.take 11)) = none ∧
    confirmedRows (traceB (tiedPathOut.take 11) 0) <+: confirmedRows (traceB tiedPathOut 0) := by decide
end FM33.Absorb.B.Witness
