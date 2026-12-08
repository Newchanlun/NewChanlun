module

public import Chan.Audit.Math.SegmentBoundaryRefutation

/-!
# B-9：主线段输出和标准化视图（#2627）
-/

@[expose] public section

namespace Chan.Audit.Cases.SegmentStandardizationCase

open Chan.Defs.Base Chan.Defs.Alt
open Chan.Audit.Math.SegmentBoundaryRefutation (risingChainPens)

/-- 点价行情经主干老笔规则生成八笔；第六笔到达缩放价 44 时，第一段已可确认。 -/
def pens := risingChainPens 0 [15, 10, 16, 12, 14, 11, 20, 6]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- B-9：这组主线输出由一条已确认上段和一条开放下段组成。真实端价在 64 相接；
分别取极值后连接价变为 64 与 80。这里只断言这两段及其视图，不另作字面破坏前提的否证。 -/
theorem mainline_actual_joint_not_standardized_joint :
    ((segmentTrace .main (pens.take 6) 0).head?.map (·.endedBy)) = some (some .noGap) ∧
    ((segmentTrace .main pens 0).map (fun s => (s.firstPen, s.penSpan.last, s.endedBy))) =
      [(0, 2, some .noGap), (3, 7, none)] ∧
    (parseSegments .main pens 0).items.map (fun s => (s.dir, s.entry, s.exit)) =
      [(.up, 0, 64), (.down, 64, 24)] ∧
    (segmentTrace .main pens 0).map standardizeSegment = [(0, 64), (80, 24)] := by
  decide +kernel

end Chan.Audit.Cases.SegmentStandardizationCase
