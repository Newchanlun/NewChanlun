import ChanTest.Table2474Input

namespace FM33.Table2474.Lesson79

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order FM33.Table2474

-- 第 79 课上图（079:58, 079:60 V1, 079:62 V2）
theorem cell_79_upper_c1  : runC1  q79_upper 0 = [(0, 11, none)] := by decide +kernel
theorem cell_79_upper_c2  : runC2  q79_upper 0 = [(0, 3, some .noGap), (3, 10, none)] := by decide +kernel
theorem cell_79_upper_c3  : runC3  q79_upper 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel
theorem cell_79_upper_c4  : runC4  q79_upper 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel
theorem cell_79_upper_c5  : runC5  q79_upper 0 = [(0, 11, none)] := by decide +kernel
theorem cell_79_upper_c6  : runC6  q79_upper 0 = [(0, 11, none)] := by decide +kernel
theorem cell_79_upper_c7  : runC7  q79_upper 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel
theorem cell_79_upper_c8  : runC8  q79_upper 0 = [(0, 11, none)] := by decide +kernel
theorem cell_79_upper_c8b : runC8b q79_upper 0 = [(0, 11, none)] := by decide +kernel

-- 第 79 课下图（079:58, 079:60 V1, 079:64 前半 V3）
theorem cell_79_lower_c1  : runC1  q79_lower 0 = [(0, 11, none)] := by decide +kernel
theorem cell_79_lower_c2  : runC2  q79_lower 0 = [(0, 3, some .noGap), (3, 10, none)] := by decide +kernel
theorem cell_79_lower_c3  : runC3  q79_lower 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel
theorem cell_79_lower_c4  : runC4  q79_lower 0 = [(0, 3, some .noGap), (3, 10, none)] := by decide +kernel
theorem cell_79_lower_c5  : runC5  q79_lower 0 = [(0, 11, none)] := by decide +kernel
theorem cell_79_lower_c6  : runC6  q79_lower 0 = [(0, 11, none)] := by decide +kernel
theorem cell_79_lower_c7  : runC7  q79_lower 0 = [(0, 3, some .noGap), (3, 10, none)] := by decide +kernel
theorem cell_79_lower_c8  : runC8  q79_lower 0 = [(0, 11, none)] := by decide +kernel
theorem cell_79_lower_c8b : runC8b q79_lower 0 = [(0, 11, none)] := by decide +kernel

-- 第 79 课下图改（079:64 后半 V4）
theorem cell_79_lower_mod_c1  : runC1  q79_lower_mod 0 = [(0, 11, none)] := by decide +kernel
theorem cell_79_lower_mod_c2  : runC2  q79_lower_mod 0 = [(0, 3, some .noGap), (3, 10, none)] := by decide +kernel
theorem cell_79_lower_mod_c3  : runC3  q79_lower_mod 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel
theorem cell_79_lower_mod_c4  : runC4  q79_lower_mod 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel
theorem cell_79_lower_mod_c5  : runC5  q79_lower_mod 0 = [(0, 11, none)] := by decide +kernel
theorem cell_79_lower_mod_c6  : runC6  q79_lower_mod 0 = [(0, 11, none)] := by decide +kernel
theorem cell_79_lower_mod_c7  : runC7  q79_lower_mod 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel
theorem cell_79_lower_mod_c8  : runC8  q79_lower_mod 0 = [(0, 11, none)] := by decide +kernel
theorem cell_79_lower_mod_c8b : runC8b q79_lower_mod 0 = [(0, 11, none)] := by decide +kernel

-- 第 79 课上图去并列甲（079:60 V1, 079:62 V2）
theorem cell_79_upper_nt1_c1  : runC1  q79_upper_nt1 0 = [(0, 11, none)] := by decide +kernel
theorem cell_79_upper_nt1_c2  : runC2  q79_upper_nt1 0 = [(0, 3, some .noGap), (3, 10, none)] := by decide +kernel
theorem cell_79_upper_nt1_c3  : runC3  q79_upper_nt1 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel
theorem cell_79_upper_nt1_c4  : runC4  q79_upper_nt1 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel
theorem cell_79_upper_nt1_c5  : runC5  q79_upper_nt1 0 = [(0, 11, none)] := by decide +kernel
theorem cell_79_upper_nt1_c6  : runC6  q79_upper_nt1 0 = [(0, 11, none)] := by decide +kernel
theorem cell_79_upper_nt1_c7  : runC7  q79_upper_nt1 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel
theorem cell_79_upper_nt1_c8  : runC8  q79_upper_nt1 0 = [(0, 11, none)] := by decide +kernel
theorem cell_79_upper_nt1_c8b : runC8b q79_upper_nt1 0 = [(0, 11, none)] := by decide +kernel

-- 第 79 课上图去并列乙（079:60 V1, 079:62 V2）
theorem cell_79_upper_nt2_c1  : runC1  q79_upper_nt2 0 = [(0, 11, none)] := by decide +kernel
theorem cell_79_upper_nt2_c2  : runC2  q79_upper_nt2 0 = [(0, 3, some .noGap), (3, 10, none)] := by decide +kernel
theorem cell_79_upper_nt2_c3  : runC3  q79_upper_nt2 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel
theorem cell_79_upper_nt2_c4  : runC4  q79_upper_nt2 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel
theorem cell_79_upper_nt2_c5  : runC5  q79_upper_nt2 0 = [(0, 11, none)] := by decide +kernel
theorem cell_79_upper_nt2_c6  : runC6  q79_upper_nt2 0 = [(0, 11, none)] := by decide +kernel
theorem cell_79_upper_nt2_c7  : runC7  q79_upper_nt2 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel
theorem cell_79_upper_nt2_c8  : runC8  q79_upper_nt2 0 = [(0, 11, none)] := by decide +kernel
theorem cell_79_upper_nt2_c8b : runC8b q79_upper_nt2 0 = [(0, 11, none)] := by decide +kernel

-- 附带核对 C.1（078:58）：第 79 课下图上 M4b 与组合候选各段端点与段内实际高低点核对
structure SegExtremaInfo where
  startVertex : Nat
  endVertex : Nat
  dir : Dir
  endedBy : Option SegTermKind
  startPrice : ℚ
  endPrice : ℚ
  actualMin : ℚ
  actualMax : ℚ
  reducedHullLo : ℚ
  reducedHullHi : ℚ
  startIsActualExt : Bool
  endIsActualExt : Bool
  deriving DecidableEq

def inspectRow (origPens : List (Pen ℚ)) (r : FM33.Absorb.Row ℚ) : Option SegExtremaInfo :=
  let covered := (origPens.drop r.seg.firstPen).take (r.endVertex - r.seg.firstPen)
  match covered with
  | [] => none
  | p0 :: ps =>
    let hull := hullInterval p0.range (ps.map Pen.range)
    let sp := r.seg.a.start.pivot.extreme
    let ep := ((r.seg.c :: r.seg.more).getLast (by simp)).stop.pivot.extreme
    let rh := r.seg.toSeg.range
    let startOk := if r.seg.a.dir = .up then decide (sp = hull.lo) else decide (sp = hull.hi)
    let endOk   := if r.seg.a.dir = .up then decide (ep = hull.hi) else decide (ep = hull.lo)
    some ⟨r.seg.firstPen, r.endVertex, r.seg.a.dir, r.seg.endedBy,
      sp, ep, hull.lo, hull.hi, rh.lo, rh.hi, startOk, endOk⟩

def inspectTrace (origPens : List (Pen ℚ)) (rows : List (FM33.Absorb.Row ℚ)) :
    List (Option SegExtremaInfo) :=
  rows.map (inspectRow origPens)

def expectedLower79Extrema : List (Option SegExtremaInfo) :=
  [some ⟨0, 3, .down, some .noGap, 11, 2, 2, 11, 2, 11, true, true⟩,
   some ⟨3, 10, .up, none, 2, 8, 2, 10, 2, 8, true, false⟩]

theorem check_078_58_m4b_lower79 :
    inspectTrace q79_lower (FM33.Absorb.B.traceB q79_lower 0) = expectedLower79Extrema := by
  decide +kernel

theorem check_078_58_combo_lower79 :
    inspectTrace q79_lower (FM33.Combo.traceB81 q79_lower 0) = expectedLower79Extrema := by
  decide +kernel

end FM33.Table2474.Lesson79
