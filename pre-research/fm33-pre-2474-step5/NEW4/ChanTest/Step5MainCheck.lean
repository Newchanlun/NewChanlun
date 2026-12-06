import ChanExplore.SegMinMain
import ChanTest.Step5Table26
import ChanTest.Step4Witnesses

namespace FM33.Step5.MainCheck

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33.Table2474
open FM33.Table2474.Lesson79 FM33.Table2474.Lesson81Fig1 FM33.Table2474.Lesson81Fig2 FM33.Table2474.Core
open FM33.SegMin (runSegMin)
open FM33.SegMin.Main (segMinTrace segMinParseSegments)
open FM33.Step4.Witnesses (ps16)

/-!
# 交付 D：`segMinTrace` 接入主干 `Segment` 的内核实测核验

1. 第 79 课四组发生 3→8 内部高点收缩的受检有理数 K 线输入上，`segMinTrace` 输出的普通主干
   `Segment` 通过原生 `Segment.toSeg.range` 直接恢复实际最高价 12、10、12、24，且 `penSpan`
   精确覆盖 5 根原始笔 `[3, 7]`（无须外挂 `HullRow` 包装）；
2. 全部 26 组受检有理数判例上，`projSegs (segMinTrace q 0) = runSegMin q 0` 逐格成立；
3. 在第四步 16 笔审计反例 `ps16` 上，`segMinTrace ps16 0` 与 `runSegMin ps16 0` 一致，且所有输出段均为合法主干 `Segment`。
-/

/-- 第 79 课四条 3→8 第二段：`segMinTrace` 直接通过主干 `Segment.toSeg` 恢复原始最高价 12、10、12、24，
且 `penSpan` 精确为 `[3, 7]`、`firstPen = 3`、`more.length = 2`（共 5 根原始笔）。 -/
theorem segMinTrace_lesson79_four_highs :
    (match (segMinTrace q79_upper 0)[1]? with
      | some s => s.firstPen = 3 ∧ s.more.length = 2 ∧ s.penSpan.first = 3 ∧ s.penSpan.last = 7 ∧
                  s.endedBy = some .noGap ∧ s.toSeg.range.lo = 4 ∧ s.toSeg.range.hi = 12
      | none => False) ∧
    (match (segMinTrace q79_lower_mod 0)[1]? with
      | some s => s.firstPen = 3 ∧ s.more.length = 2 ∧ s.penSpan.first = 3 ∧ s.penSpan.last = 7 ∧
                  s.endedBy = some .noGap ∧ s.toSeg.range.lo = 2 ∧ s.toSeg.range.hi = 10
      | none => False) ∧
    (match (segMinTrace q79_upper_nt1 0)[1]? with
      | some s => s.firstPen = 3 ∧ s.more.length = 2 ∧ s.penSpan.first = 3 ∧ s.penSpan.last = 7 ∧
                  s.endedBy = some .noGap ∧ s.toSeg.range.lo = 4 ∧ s.toSeg.range.hi = 12
      | none => False) ∧
    (match (segMinTrace q79_upper_nt2 0)[1]? with
      | some s => s.firstPen = 3 ∧ s.more.length = 2 ∧ s.penSpan.first = 3 ∧ s.penSpan.last = 7 ∧
                  s.endedBy = some .noGap ∧ s.toSeg.range.lo = 8 ∧ s.toSeg.range.hi = 24
      | none => False) := by
  repeat (first | apply And.intro | decide +kernel)

/-- `segMinParseSegments` 向 M4 塔上层递送的 `AltSeq ℚ` 在第 79 课四图上同步保真实际最高价。 -/
theorem segMinParseSegments_lesson79_four_highs :
    ((segMinParseSegments q79_upper 0).items[1]?.map (fun s => (s.dir, s.range.lo, s.range.hi)) = some (.up, 4, 12)) ∧
    ((segMinParseSegments q79_lower_mod 0).items[1]?.map (fun s => (s.dir, s.range.lo, s.range.hi)) = some (.up, 2, 10)) ∧
    ((segMinParseSegments q79_upper_nt1 0).items[1]?.map (fun s => (s.dir, s.range.lo, s.range.hi)) = some (.up, 4, 12)) ∧
    ((segMinParseSegments q79_upper_nt2 0).items[1]?.map (fun s => (s.dir, s.range.lo, s.range.hi)) = some (.up, 8, 24)) := by
  repeat (first | apply And.intro | decide +kernel)

/-- 26 组全表：`segMinTrace` 输出主干 `Segment` 列的切点与终结类型逐格等于 `runSegMin`。 -/
theorem segMinTrace_26_eq_runSegMin :
    projSegs (segMinTrace q79_upper 0) = runSegMin q79_upper 0 ∧
    projSegs (segMinTrace q79_lower 0) = runSegMin q79_lower 0 ∧
    projSegs (segMinTrace q79_lower_mod 0) = runSegMin q79_lower_mod 0 ∧
    projSegs (segMinTrace q79_upper_nt1 0) = runSegMin q79_upper_nt1 0 ∧
    projSegs (segMinTrace q79_upper_nt2 0) = runSegMin q79_upper_nt2 0 ∧
    projSegs (segMinTrace q81_1a 0) = runSegMin q81_1a 0 ∧
    projSegs (segMinTrace q81_1b 0) = runSegMin q81_1b 0 ∧
    projSegs (segMinTrace q81_1c 0) = runSegMin q81_1c 0 ∧
    projSegs (segMinTrace q81_1d 0) = runSegMin q81_1d 0 ∧
    projSegs (segMinTrace q81_1e 0) = runSegMin q81_1e 0 ∧
    projSegs (segMinTrace q81_1f 0) = runSegMin q81_1f 0 ∧
    projSegs (segMinTrace q81_1g 0) = runSegMin q81_1g 0 ∧
    projSegs (segMinTrace q81_1h 0) = runSegMin q81_1h 0 ∧
    projSegs (segMinTrace q81_1i 0) = runSegMin q81_1i 0 ∧
    projSegs (segMinTrace q81_2a 0) = runSegMin q81_2a 0 ∧
    projSegs (segMinTrace q81_2b 0) = runSegMin q81_2b 0 ∧
    projSegs (segMinTrace q81_2c 0) = runSegMin q81_2c 0 ∧
    projSegs (segMinTrace q81_2d 0) = runSegMin q81_2d 0 ∧
    projSegs (segMinTrace q81_2e 0) = runSegMin q81_2e 0 ∧
    projSegs (segMinTrace q81_2f 0) = runSegMin q81_2f 0 ∧
    projSegs (segMinTrace q81_2g 0) = runSegMin q81_2g 0 ∧
    projSegs (segMinTrace q81_2h 0) = runSegMin q81_2h 0 ∧
    projSegs (segMinTrace q81_2i 0) = runSegMin q81_2i 0 ∧
    projSegs (segMinTrace q78_52 0) = runSegMin q78_52 0 ∧
    projSegs (segMinTrace q67_28_up 0) = runSegMin q67_28_up 0 ∧
    projSegs (segMinTrace q67_28_down 0) = runSegMin q67_28_down 0 := by
  repeat (first | apply And.intro | decide +kernel)

/-- 在第四步 16 笔审计反例 `ps16` 上，`segMinTrace` 与 `runSegMin` 逐段一致（因为恢复起价并列后第 5 笔即在切点 3 确认，不再跳过并列产生连续双拼缺陷）。 -/
theorem segMinTrace_ps16_check :
    projSegs (segMinTrace ps16 0) = runSegMin ps16 0 ∧
    runSegMin ps16 0 = [(0, 3, some .noGap), (3, 10, some .noGap), (10, 15, none)] := by
  repeat (first | apply And.intro | decide +kernel)

end FM33.Step5.MainCheck
