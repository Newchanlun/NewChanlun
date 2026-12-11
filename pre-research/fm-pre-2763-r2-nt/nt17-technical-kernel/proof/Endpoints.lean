module
public import Trace
@[expose] public section
namespace Technical.Kernel
open Chan.Defs Chan.Defs.Base Chan.Defs.Alt
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def connect : List (LocalFractal ℚ) → List (Pen ℚ)
  | [] => []
  | a :: xs => connectPivots ⟨a, none, by simp⟩ xs

theorem connect_eq : connect fs = ps0 := by decide +kernel

/-- 保留 parseSegments.go 的方向交替和 Technical.closed 的连续终止谓词；两者都从正式函数读取。 -/
def closedItems (t : List (Segment ℚ)) : List (Seg ℚ) :=
  let items := match t.map Segment.toSeg with
    | [] => []
    | s :: ss => (parseSegments.go s.dir (s :: ss)).1.items
  items.take ((t.takeWhile (·.endedBy.isSome)).length)

theorem closed_items (q : List ℚ) :
    (closed q).items = closedItems (segmentTrace .main (pens q) 0) := by
  change List.take (((segmentTrace .main (pens q) 0).takeWhile (·.endedBy.isSome)).length)
    (parseSegments .main (pens q) 0).items = _
  unfold parseSegments closedItems
  cases (segmentTrace .main (pens q) 0).map Segment.toSeg <;> rfl

theorem projected : closedItems gs0 = base.items := by decide +kernel
end Technical.Kernel
