import ChanExplore.ComboHull
import ChanTest.Table2474Input

namespace FM33.Table2474.ComboHullCases

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open FM33.Table2474 FM33.ComboHull

/-- 已确认段摘要：端点坐标、方向、终结类型、两端价格、约化区间、实际区间，
以及起点/终点是否达到该方向对应侧的实际极值。 -/
structure ConfirmedHullSummary where
  origStart : Nat
  origEnd : Nat
  dir : Dir
  endedBy : SegTermKind
  startPrice : ℚ
  endPrice : ℚ
  reducedLo : ℚ
  reducedHi : ℚ
  actualLo : ℚ
  actualHi : ℚ
  startIsActualExt : Bool
  endIsActualExt : Bool
  deriving DecidableEq

/-- 开放或已确认的任意 `HullRow` 摘要（用于补充核验开放尾段）。 -/
structure AnyHullSummary where
  origStart : Nat
  origEnd : Nat
  dir : Dir
  endedBy : Option SegTermKind
  startPrice : ℚ
  endPrice : ℚ
  reducedLo : ℚ
  reducedHi : ℚ
  actualLo : ℚ
  actualHi : ℚ
  startIsActualExt : Bool
  endIsActualExt : Bool
  deriving DecidableEq

/-- 从 `ComboHull.HullRow` 提取完整区间对比摘要（通过 `HullRow.toSeg?` 读取实际区间）。 -/
def summarizeHullRow (h : HullRow ℚ) : Option AnyHullSummary :=
  h.toSeg?.map fun actualSeg =>
    let d := h.row.seg.a.dir
    let sp := h.row.seg.a.start.pivot.extreme
    let ep := ((h.row.seg.c :: h.row.seg.more).getLast (by simp)).stop.pivot.extreme
    let red := h.row.seg.toSeg.range
    let act := actualSeg.range
    let startOk := if d = .up then decide (sp = act.lo) else decide (sp = act.hi)
    let endOk := if d = .up then decide (ep = act.hi) else decide (ep = act.lo)
    ⟨h.origStart, h.origEnd, d, h.row.seg.endedBy,
      sp, ep, red.lo, red.hi, act.lo, act.hi, startOk, endOk⟩

/-- 仅抽取全部已确认段（`endedBy.isSome`）的 `Option ConfirmedHullSummary` 列表。
保留 `Option` 确保若 `toSeg?` 意外为 `none` 不会被静默跳过。 -/
def confirmedHullSummaries (pens : List (Pen ℚ)) : List (Option ConfirmedHullSummary) :=
  (traceHull pens 0).filterMap fun h =>
    match h.row.seg.endedBy with
    | none => none
    | some k =>
      some (h.toSeg?.map fun actualSeg =>
        let d := h.row.seg.a.dir
        let sp := h.row.seg.a.start.pivot.extreme
        let ep := ((h.row.seg.c :: h.row.seg.more).getLast (by simp)).stop.pivot.extreme
        let red := h.row.seg.toSeg.range
        let act := actualSeg.range
        let startOk := if d = .up then decide (sp = act.lo) else decide (sp = act.hi)
        let endOk := if d = .up then decide (ep = act.hi) else decide (ep = act.lo)
        ⟨h.origStart, h.origEnd, d, k,
          sp, ep, red.lo, red.hi, act.lo, act.hi, startOk, endOk⟩)

def allHullSummaries (pens : List (Pen ℚ)) : List (Option AnyHullSummary) :=
  (traceHull pens 0).map summarizeHullRow

-- 第 79 课五组判例
theorem hull_confirmed_79_upper :
    confirmedHullSummaries q79_upper =
      [some ⟨0, 3, .down, .noGap, 9, 4, 4, 9, 4, 9, true, true⟩,
       some ⟨3, 8, .up,   .noGap, 4, 11, 4, 11, 4, 12, true, false⟩] := by decide +kernel

theorem hull_confirmed_79_lower :
    confirmedHullSummaries q79_lower =
      [some ⟨0, 3, .down, .noGap, 11, 2, 2, 11, 2, 11, true, true⟩] := by decide +kernel

theorem hull_all_79_lower :
    allHullSummaries q79_lower =
      [some ⟨0, 3, .down, some .noGap, 11, 2, 2, 11, 2, 11, true, true⟩,
       some ⟨3, 10, .up,  none,        2, 8, 2, 8,  2, 10, true, false⟩] := by decide +kernel

theorem hull_confirmed_79_lower_mod :
    confirmedHullSummaries q79_lower_mod =
      [some ⟨0, 3, .down, .noGap, 11, 2, 2, 11, 2, 11, true, true⟩,
       some ⟨3, 8, .up,   .noGap, 2, 9, 2, 9, 2, 10, true, false⟩] := by decide +kernel

theorem hull_confirmed_79_upper_nt1 :
    confirmedHullSummaries q79_upper_nt1 =
      [some ⟨0, 3, .down, .noGap, 9, 4, 4, 9, 4, 9, true, true⟩,
       some ⟨3, 8, .up,   .noGap, 4, 11, 4, 11, 4, 12, true, false⟩] := by decide +kernel

theorem hull_confirmed_79_upper_nt2 :
    confirmedHullSummaries q79_upper_nt2 =
      [some ⟨0, 3, .down, .noGap, 18, 8, 8, 18, 8, 18, true, true⟩,
       some ⟨3, 8, .up,   .noGap, 8, 22, 8, 22, 8, 24, true, false⟩] := by decide +kernel

-- 第 81 课图 1 九组判例
theorem hull_confirmed_81_1a : confirmedHullSummaries q81_1a = [] := by decide +kernel
theorem hull_confirmed_81_1b : confirmedHullSummaries q81_1b = [] := by decide +kernel
theorem hull_confirmed_81_1c : confirmedHullSummaries q81_1c = [] := by decide +kernel
theorem hull_confirmed_81_1d : confirmedHullSummaries q81_1d = [] := by decide +kernel
theorem hull_confirmed_81_1e : confirmedHullSummaries q81_1e = [] := by decide +kernel
theorem hull_confirmed_81_1f : confirmedHullSummaries q81_1f = [] := by decide +kernel

theorem hull_confirmed_81_1g :
    confirmedHullSummaries q81_1g =
      [some ⟨0, 3, .up,   .secondFractal, 0, 9, 0, 9, 0, 9, true, true⟩,
       some ⟨3, 6, .down, .noGap,         9, 5, 5, 9, 5, 9, true, true⟩] := by decide +kernel

theorem hull_confirmed_81_1h :
    confirmedHullSummaries q81_1h =
      [some ⟨0, 3, .up,   .secondFractal, 0, 9, 0, 9, 0, 9, true, true⟩,
       some ⟨3, 6, .down, .noGap,         9, 5, 5, 9, 5, 9, true, true⟩] := by decide +kernel

theorem hull_confirmed_81_1i :
    confirmedHullSummaries q81_1i =
      [some ⟨0, 3, .up,   .secondFractal, 0, 10, 0, 10, 0, 10, true, true⟩,
       some ⟨3, 6, .down, .noGap,         10, 5, 5, 10, 5, 10, true, true⟩] := by decide +kernel

-- 第 81 课图 2 九组判例
theorem hull_confirmed_81_2a : confirmedHullSummaries q81_2a = [] := by decide +kernel
theorem hull_confirmed_81_2b : confirmedHullSummaries q81_2b = [] := by decide +kernel
theorem hull_confirmed_81_2c : confirmedHullSummaries q81_2c = [] := by decide +kernel
theorem hull_confirmed_81_2d : confirmedHullSummaries q81_2d = [] := by decide +kernel
theorem hull_confirmed_81_2e : confirmedHullSummaries q81_2e = [] := by decide +kernel
theorem hull_confirmed_81_2f : confirmedHullSummaries q81_2f = [] := by decide +kernel

theorem hull_confirmed_81_2g :
    confirmedHullSummaries q81_2g =
      [some ⟨0, 3, .up,   .secondFractal, 0, 8, 0, 8, 0, 8, true, true⟩,
       some ⟨3, 6, .down, .noGap,         8, 3, 3, 8, 3, 8, true, true⟩] := by decide +kernel

theorem hull_confirmed_81_2h :
    confirmedHullSummaries q81_2h =
      [some ⟨0, 3, .up,   .secondFractal, 0, 8, 0, 8, 0, 8, true, true⟩,
       some ⟨3, 6, .down, .noGap,         8, 3, 3, 8, 3, 8, true, true⟩] := by decide +kernel

theorem hull_confirmed_81_2i :
    confirmedHullSummaries q81_2i =
      [some ⟨0, 3, .up,   .secondFractal, 0, 9, 0, 9, 0, 9, true, true⟩,
       some ⟨3, 6, .down, .noGap,         9, 3, 3, 9, 3, 9, true, true⟩] := by decide +kernel

-- 第 78 课与第 67 课三组判例
theorem hull_confirmed_78_52 : confirmedHullSummaries q78_52 = [] := by decide +kernel

theorem hull_confirmed_67_28_up :
    confirmedHullSummaries q67_28_up =
      [some ⟨0, 3, .up, .noGap, 2, 9, 2, 9, 2, 9, true, true⟩] := by decide +kernel

theorem hull_confirmed_67_28_down :
    confirmedHullSummaries q67_28_down =
      [some ⟨0, 3, .down, .noGap, 8, 1, 1, 8, 1, 8, true, true⟩] := by decide +kernel

/-- 26 组判例已确认段汇总列表。 -/
def all26ConfirmedHulls : List (Option ConfirmedHullSummary) :=
  [q79_upper, q79_lower, q79_lower_mod, q79_upper_nt1, q79_upper_nt2,
   q81_1a, q81_1b, q81_1c, q81_1d, q81_1e, q81_1f, q81_1g, q81_1h, q81_1i,
   q81_2a, q81_2b, q81_2c, q81_2d, q81_2e, q81_2f, q81_2g, q81_2h, q81_2i,
   q78_52, q67_28_up, q67_28_down].flatMap confirmedHullSummaries

/-- 26 组判例汇总定理（复用 26 条内核定理）：
总已确认段数 = 23；约化区间与实际区间不等的段数 = 4；
起点非实际极值的段数 = 0；终点非实际极值的段数 = 4。 -/
theorem hull_confirmed_all26_counts :
    let xs := all26ConfirmedHulls
    xs.length = 23 ∧
    (xs.countP fun o => match o with
      | some s => decide (s.reducedLo ≠ s.actualLo ∨ s.reducedHi ≠ s.actualHi)
      | none => true) = 4 ∧
    (xs.countP fun o => match o with
      | some s => !s.startIsActualExt
      | none => true) = 0 ∧
    (xs.countP fun o => match o with
      | some s => !s.endIsActualExt
      | none => true) = 4 := by
  unfold all26ConfirmedHulls
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [hull_confirmed_79_upper, hull_confirmed_79_lower, hull_confirmed_79_lower_mod,
      hull_confirmed_79_upper_nt1, hull_confirmed_79_upper_nt2,
      hull_confirmed_81_1a, hull_confirmed_81_1b, hull_confirmed_81_1c,
      hull_confirmed_81_1d, hull_confirmed_81_1e, hull_confirmed_81_1f,
      hull_confirmed_81_1g, hull_confirmed_81_1h, hull_confirmed_81_1i,
      hull_confirmed_81_2a, hull_confirmed_81_2b, hull_confirmed_81_2c,
      hull_confirmed_81_2d, hull_confirmed_81_2e, hull_confirmed_81_2f,
      hull_confirmed_81_2g, hull_confirmed_81_2h, hull_confirmed_81_2i,
      hull_confirmed_78_52, hull_confirmed_67_28_up, hull_confirmed_67_28_down]
  decide +kernel

end FM33.Table2474.ComboHullCases
