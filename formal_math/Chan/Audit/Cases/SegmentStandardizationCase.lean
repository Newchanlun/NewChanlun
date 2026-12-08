module

public import Chan.Audit.Math.SegmentBoundaryRefutation

/-!
# B-9：主线段输出和标准化视图（#2627）
-/

@[expose] public section

namespace Chan.Audit.Cases.SegmentStandardizationCase

open Chan.Defs.Base Chan.Defs.Alt
open Chan.Audit.Math.SegmentBoundaryRefutation (risingChainPens)

/-- 完整点价行情经主干老笔规则生成八笔。取已识别的前六笔时，第一段已确认；在原始行情刚到 44 的那根 K 线上，只识别出五笔，下一根到 53 后才识别出第六笔并确认第一段。 -/
def pens := risingChainPens 0 [15, 10, 16, 12, 14, 11, 20, 6]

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
