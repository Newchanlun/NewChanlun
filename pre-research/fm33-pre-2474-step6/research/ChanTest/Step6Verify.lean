import ChanExplore.SegLandPatchEquiv
import ChanExplore.SegLandRelations
import ChanTest.Step5CompareA

namespace FM33.Step6.Verify

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33 (links)
open FM33.Table2474 FM33.Table2474.Fields
open FM33.Table2474.Lesson79 FM33.Table2474.Lesson81Fig1 FM33.Table2474.Lesson81Fig2 FM33.Table2474.Core
open FM33.Step4 (RawSegValid)
open FM33.Step4.Table26 (scoreR2_drawn4 scoreR2_textMod5 scoreR2_rest17)
open FM33.Step5.Table26 (runD3)
open FM33.SegMin (runSegMin)
open FM33.SegLand (runSegLand runSegLandStrict runSegLandSweep)
open FM33.SegLand.Main (segLandTrace segLandParseSegments)

/-!
# 第六步内核验证：26 组判例、第 79 课四组实际高点、A/B/C 全部最短受检 K 线见证

全部见证均经主干 `klineNormalize ⟨.up⟩` 与 `parsePens oldPenRule` 在未缩放有理数 `ℚ` 上解析得到真实笔列，
并通过 Lean 内核 `decide +kernel` 逐一验证。
-/

/-! ## 一、26 组判例逐格内核验证与九个有原文依据格单列 -/

/-- 九个有原文依据的格（实画四图 79 上、79 下、81-1a、81-2a 与正文明确讨论五改图 79 下改、81-1d、81-2d、81-1g、81-2g）。 -/
theorem segLand_nine_sourced_cells :
    projSegs (segLandTrace q79_upper     0) = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    projSegs (segLandTrace q79_lower     0) = [(0, 3, some .noGap), (3, 10, none)] ∧
    projSegs (segLandTrace q79_lower_mod 0) = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    projSegs (segLandTrace q81_1a 0) = [(0, 9, none)] ∧
    projSegs (segLandTrace q81_2a 0) = [(0, 9, none)] ∧
    projSegs (segLandTrace q81_1d 0) = [(0, 9, none)] ∧
    projSegs (segLandTrace q81_2d 0) = [(0, 9, none)] ∧
    projSegs (segLandTrace q81_1g 0) = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] ∧
    projSegs (segLandTrace q81_2g 0) = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by
  repeat (first | apply And.intro | decide +kernel)

/-- 全部 26 组判例逐格与 D3（及 C7）逐格相等（直接验 `segLandTrace` 接入主干 `Segment` 出口）。 -/
theorem segLand_all26_eq_d3 :
    projSegs (segLandTrace q79_upper     0) = runD3 q79_upper     0 ∧
    projSegs (segLandTrace q79_lower     0) = runD3 q79_lower     0 ∧
    projSegs (segLandTrace q79_lower_mod 0) = runD3 q79_lower_mod 0 ∧
    projSegs (segLandTrace q79_upper_nt1 0) = runD3 q79_upper_nt1 0 ∧
    projSegs (segLandTrace q79_upper_nt2 0) = runD3 q79_upper_nt2 0 ∧
    projSegs (segLandTrace q81_1a 0) = runD3 q81_1a 0 ∧ projSegs (segLandTrace q81_1b 0) = runD3 q81_1b 0 ∧ projSegs (segLandTrace q81_1c 0) = runD3 q81_1c 0 ∧
    projSegs (segLandTrace q81_1d 0) = runD3 q81_1d 0 ∧ projSegs (segLandTrace q81_1e 0) = runD3 q81_1e 0 ∧ projSegs (segLandTrace q81_1f 0) = runD3 q81_1f 0 ∧
    projSegs (segLandTrace q81_1g 0) = runD3 q81_1g 0 ∧ projSegs (segLandTrace q81_1h 0) = runD3 q81_1h 0 ∧ projSegs (segLandTrace q81_1i 0) = runD3 q81_1i 0 ∧
    projSegs (segLandTrace q81_2a 0) = runD3 q81_2a 0 ∧ projSegs (segLandTrace q81_2b 0) = runD3 q81_2b 0 ∧ projSegs (segLandTrace q81_2c 0) = runD3 q81_2c 0 ∧
    projSegs (segLandTrace q81_2d 0) = runD3 q81_2d 0 ∧ projSegs (segLandTrace q81_2e 0) = runD3 q81_2e 0 ∧ projSegs (segLandTrace q81_2f 0) = runD3 q81_2f 0 ∧
    projSegs (segLandTrace q81_2g 0) = runD3 q81_2g 0 ∧ projSegs (segLandTrace q81_2h 0) = runD3 q81_2h 0 ∧ projSegs (segLandTrace q81_2i 0) = runD3 q81_2i 0 ∧
    projSegs (segLandTrace q78_52 0) = runD3 q78_52 0 ∧ projSegs (segLandTrace q67_28_up 0) = runD3 q67_28_up 0 ∧
    projSegs (segLandTrace q67_28_down 0) = runD3 q67_28_down 0 := by
  repeat (first | apply And.intro | decide +kernel)

set_option maxHeartbeats 800000 in
/-- 26 组三类得分内核定理：定稿 `SegLand` 满分 4/4、5/5、17/17、26/26。 -/
theorem score_r2_segLand :
    scoreR2_drawn4 (fun ps => projSegs (segLandTrace ps 0)) = 4 ∧
    scoreR2_textMod5 (fun ps => projSegs (segLandTrace ps 0)) = 5 ∧
    scoreR2_rest17 (fun ps => projSegs (segLandTrace ps 0)) = 17 ∧
    scoreAll26GradeAB (fun ps => projSegs (segLandTrace ps 0)) = 26 := by
  repeat (first | apply And.intro | decide +kernel)

set_option maxHeartbeats 800000 in
/-- B.3 严格包含备选 26 组三类得分内核定理：满分 4/4、5/5、17/17、26/26。 -/
theorem score_r2_segLandStrict :
    scoreR2_drawn4 (runSegLandStrict · 0) = 4 ∧
    scoreR2_textMod5 (runSegLandStrict · 0) = 5 ∧
    scoreR2_rest17 (runSegLandStrict · 0) = 17 ∧
    scoreAll26GradeAB (runSegLandStrict · 0) = 26 := by
  repeat (first | apply And.intro | decide +kernel)

set_option maxHeartbeats 800000 in
/-- B.3 递归包含备选 26 组三类得分内核定理：满分 4/4、5/5、17/17、26/26。 -/
theorem score_r2_segLandSweep :
    scoreR2_drawn4 (runSegLandSweep · 0) = 4 ∧
    scoreR2_textMod5 (runSegLandSweep · 0) = 5 ∧
    scoreR2_rest17 (runSegLandSweep · 0) = 17 ∧
    scoreAll26GradeAB (runSegLandSweep · 0) = 26 := by
  repeat (first | apply And.intro | decide +kernel)

/-- 第 79 课四组实际高点保真内核定理（第二段 `toSeg.range` 与 `parseSegments` 出口均保留真实高点 12、10、12、24）。 -/
theorem segLand_lesson79_actual_highs :
    ((segLandTrace q79_upper 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (4, 12)) ∧
    ((segLandParseSegments q79_upper 0).items[1]?.map (fun s => (s.range.lo, s.range.hi)) = some (4, 12)) ∧
    ((segLandTrace q79_lower 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (2, 10)) ∧
    ((segLandParseSegments q79_lower 0).items[1]?.map (fun s => (s.range.lo, s.range.hi)) = some (2, 10)) ∧
    ((segLandTrace q79_lower_mod 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (2, 10)) ∧
    ((segLandTrace q79_upper_nt1 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (4, 12)) ∧
    ((segLandTrace q79_upper_nt2 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (8, 24)) ∧
    ((segLandParseSegments q79_upper_nt2 0).items[1]?.map (fun s => (s.range.lo, s.range.hi)) = some (8, 24)) := by
  repeat (first | apply And.intro | decide +kernel)

/-! ## 二、A 项、B 项、C 项全部最短受检 K 线见证（`ℚ` 上经 `pensOfRat` 解析） -/

private theorem isChain_links_of_follows {ps : List (Pen ℚ)}
    (h : ps.IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot)) : ps.IsChain links :=
  h.imp fun {_ _} hxy => hxy.2

/-- A.2 见证 1（6 笔并列破 `base`，`SegLand = SegMin = Main ≠ D3`）：`UP [0, 1, 0, 2, 1, 2, 0]`。 -/
def vA_tie6 : List Int := [0, 1, 0, 2, 1, 2, 0]
def pA_tie6 : List (Pen ℚ) := pensOfRat (toRatList vA_tie6)

theorem witness_A_tie6 :
    pA_tie6.length = 6 ∧
    penSummaryRat pA_tie6 = expectedSummaryRat .up (toRatList vA_tie6) ∧
    pA_tie6.IsChain links ∧
    projSegs (segLandTrace pA_tie6 0) = [(0, 3, some .noGap), (3, 6, none)] ∧
    runSegMin pA_tie6 0 = [(0, 3, some .noGap), (3, 6, none)] ∧
    runC1 pA_tie6 0 = [(0, 3, some .noGap), (3, 6, none)] ∧
    runD3 pA_tie6 0 = [(0, 5, none)] :=
  ⟨by decide +kernel, by decide +kernel, isChain_links_of_follows (by decide +kernel),
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- A.2 见证 2（8 笔并列落入 `(base, L)` 间隙，`SegLand = Main ≠ SegMin` 最短见证）：
`UP [0, 1, 0, 2, 0, 2, 1, 2, 0]`。 -/
def vA_gap8 : List Int := [0, 1, 0, 2, 0, 2, 1, 2, 0]
def pA_gap8 : List (Pen ℚ) := pensOfRat (toRatList vA_gap8)

theorem witness_A_gap8 :
    pA_gap8.length = 8 ∧
    penSummaryRat pA_gap8 = expectedSummaryRat .up (toRatList vA_gap8) ∧
    pA_gap8.IsChain links ∧
    projSegs (segLandTrace pA_gap8 0) = [(0, 7, none)] ∧
    runC1 pA_gap8 0 = [(0, 7, none)] ∧
    runSegMin pA_gap8 0 = [(0, 3, some .noGap), (3, 8, none)] :=
  ⟨by decide +kernel, by decide +kernel, isChain_links_of_follows (by decide +kernel),
   by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- B.3 见证 1（9 笔端点相等闭包含，`SegLand ≠ SegLandStrict` 最短见证，兼 `onlyCBndEq` 最短单因见证）：
`UP [0, 1, 0, 2, 1, 2, 0, 1, 0, 2]`。 -/
def vB_strict9 : List Int := [0, 1, 0, 2, 1, 2, 0, 1, 0, 2]
def pB_strict9 : List (Pen ℚ) := pensOfRat (toRatList vB_strict9)

theorem witness_B_strict9 :
    pB_strict9.length = 9 ∧
    penSummaryRat pB_strict9 = expectedSummaryRat .up (toRatList vB_strict9) ∧
    pB_strict9.IsChain links ∧
    projSegs (segLandTrace pB_strict9 0) = [(0, 3, some .noGap), (3, 8, none)] ∧
    runSegLandStrict pB_strict9 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 9, none)] ∧
    runC1 pB_strict9 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 9, none)] :=
  ⟨by decide +kernel, by decide +kernel, isChain_links_of_follows (by decide +kernel),
   by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- B.3 见证 2（11 笔连续二次包含，`SegLand ≠ SegLandSweep` 最短见证）：
`UP [0, 1, 0, 2, 1, 2, 0, 1, 0, 1, 0, 2]`。 -/
def vB_sweep11 : List Int := [0, 1, 0, 2, 1, 2, 0, 1, 0, 1, 0, 2]
def pB_sweep11 : List (Pen ℚ) := pensOfRat (toRatList vB_sweep11)

theorem witness_B_sweep11 :
    pB_sweep11.length = 11 ∧
    penSummaryRat pB_sweep11 = expectedSummaryRat .up (toRatList vB_sweep11) ∧
    pB_sweep11.IsChain links ∧
    projSegs (segLandTrace pB_sweep11 0) = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    runSegLandSweep pB_sweep11 0 = [(0, 3, some .noGap), (3, 10, none)] :=
  ⟨by decide +kernel, by decide +kernel, isChain_links_of_follows (by decide +kernel),
   by decide +kernel, by decide +kernel⟩

/-- B.3 见证 3（15 笔原始切片失效反例：`SegLandSweep` 递归确认笔并入破坏 `RawValidAll`，
其开放尾段 `(8, 15, none)` 在原笔列上不满足 `RawSegValid`，而 `SegLand` 一次封顶全部原始切片有效）：
`DOWN [4, 3, 4, 1, 5, 2, 4, 1, 5, 3, 8, 7, 8, 3, 4, 1]`。 -/
def vB_sweepBad15 : List Int := [4, 3, 4, 1, 5, 2, 4, 1, 5, 3, 8, 7, 8, 3, 4, 1]
def pB_sweepBad15 : List (Pen ℚ) := pensOfRat (toRatList vB_sweepBad15)

theorem witness_B_sweepBad15 :
    pB_sweepBad15.length = 15 ∧
    penSummaryRat pB_sweepBad15 = expectedSummaryRat .down (toRatList vB_sweepBad15) ∧
    pB_sweepBad15.IsChain links ∧
    runSegLandSweep pB_sweepBad15 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 15, none)] ∧
    ¬ RawSegValid pB_sweepBad15 (8, 15, none) ∧
    (∀ r ∈ runSegLand pB_sweepBad15 0, RawSegValid pB_sweepBad15 r) :=
  ⟨by decide +kernel, by decide +kernel, isChain_links_of_follows (by decide +kernel),
   by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- C.3 成因 1a（`onlyFScan`，非并列首笔包含合并后破 `L` 不破 `base`）最短 8 笔见证：
`UP [0, 1, 0, 3, 0, 2, 1, 2, 0]`。 -/
def vC_fScan8 : List Int := [0, 1, 0, 3, 0, 2, 1, 2, 0]
def pC_fScan8 : List (Pen ℚ) := pensOfRat (toRatList vC_fScan8)

theorem witness_C_onlyFScan8 :
    pC_fScan8.length = 8 ∧
    penSummaryRat pC_fScan8 = expectedSummaryRat .up (toRatList vC_fScan8) ∧
    pC_fScan8.IsChain links ∧
    projSegs (segLandTrace pC_fScan8 0) = [(0, 3, some .noGap), (3, 8, none)] ∧
    runC1 pC_fScan8 0 = [(0, 7, none)] :=
  ⟨by decide +kernel, by decide +kernel, isChain_links_of_follows (by decide +kernel),
   by decide +kernel, by decide +kernel⟩

/-- C.3 成因 1b（`onlyFAbsorb`，纯首笔并入改变后段）13 笔见证：
`UP [4, 5, 3, 8, 3, 7, 5, 7, 4, 6, 0, 3, 0, 5]`。 -/
def vC_fAbsorb13 : List Int := [4, 5, 3, 8, 3, 7, 5, 7, 4, 6, 0, 3, 0, 5]
def pC_fAbsorb13 : List (Pen ℚ) := pensOfRat (toRatList vC_fAbsorb13)

theorem witness_C_onlyFAbsorb13 :
    pC_fAbsorb13.length = 13 ∧
    penSummaryRat pC_fAbsorb13 = expectedSummaryRat .up (toRatList vC_fAbsorb13) ∧
    pC_fAbsorb13.IsChain links ∧
    projSegs (segLandTrace pC_fAbsorb13 0) = [(0, 3, some .noGap), (3, 12, none)] ∧
    runC1 pC_fAbsorb13 0 = [(0, 3, some .noGap), (3, 10, some .noGap), (10, 13, none)] :=
  ⟨by decide +kernel, by decide +kernel, isChain_links_of_follows (by decide +kernel),
   by decide +kernel, by decide +kernel⟩

/-- C.3 成因 2a（`onlyCStrict`，确认笔双端严格包含并入）最短 9 笔见证：
`UP [0, 1, 0, 3, 1, 3, 0, 2, 1, 3]`。 -/
def vC_cStrict9 : List Int := [0, 1, 0, 3, 1, 3, 0, 2, 1, 3]
def pC_cStrict9 : List (Pen ℚ) := pensOfRat (toRatList vC_cStrict9)

theorem witness_C_onlyCStrict9 :
    pC_cStrict9.length = 9 ∧
    penSummaryRat pC_cStrict9 = expectedSummaryRat .up (toRatList vC_cStrict9) ∧
    pC_cStrict9.IsChain links ∧
    projSegs (segLandTrace pC_cStrict9 0) = [(0, 3, some .noGap), (3, 8, none)] ∧
    runSegLandStrict pC_cStrict9 0 = [(0, 3, some .noGap), (3, 8, none)] ∧
    runC1 pC_cStrict9 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 9, none)] :=
  ⟨by decide +kernel, by decide +kernel, isChain_links_of_follows (by decide +kernel),
   by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- C.3 成因 3（`onlyS`，第二种同笔顺序）最短 9 笔见证：
`UP [0, 1, 0, 3, 2, 3, 0, 2, 1, 4]`。 -/
def vC_sOrder9 : List Int := [0, 1, 0, 3, 2, 3, 0, 2, 1, 4]
def pC_sOrder9 : List (Pen ℚ) := pensOfRat (toRatList vC_sOrder9)

theorem witness_C_onlyS9 :
    pC_sOrder9.length = 9 ∧
    penSummaryRat pC_sOrder9 = expectedSummaryRat .up (toRatList vC_sOrder9) ∧
    pC_sOrder9.IsChain links ∧
    projSegs (segLandTrace pC_sOrder9 0) = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] ∧
    runC1 pC_sOrder9 0 = [(0, 9, none)] :=
  ⟨by decide +kernel, by decide +kernel, isChain_links_of_follows (by decide +kernel),
   by decide +kernel, by decide +kernel⟩

/-- C.3 成因 4（`onlyT`，按确认时刻选候选）12 笔见证：
`DOWN [8, 1, 2, 0, 6, 4, 5, 0, 4, 0, 5, 0, 8]`。 -/
def vC_tTime12 : List Int := [8, 1, 2, 0, 6, 4, 5, 0, 4, 0, 5, 0, 8]
def pC_tTime12 : List (Pen ℚ) := pensOfRat (toRatList vC_tTime12)

theorem witness_C_onlyT12 :
    pC_tTime12.length = 12 ∧
    penSummaryRat pC_tTime12 = expectedSummaryRat .down (toRatList vC_tTime12) ∧
    pC_tTime12.IsChain links ∧
    projSegs (segLandTrace pC_tTime12 0) = [(0, 7, some .noGap), (7, 12, none)] ∧
    runC1 pC_tTime12 0 = [(0, 3, some .noGap), (3, 12, none)] :=
  ⟨by decide +kernel, by decide +kernel, isChain_links_of_follows (by decide +kernel),
   by decide +kernel, by decide +kernel⟩

/-- C.3 多因共同作用（`multi`，首笔并入与确认笔并入同时触发）最短 11 笔见证：
`UP [0, 1, 0, 3, 1, 3, 2, 3, 0, 1, 0, 2]`。 -/
def vC_multi11 : List Int := [0, 1, 0, 3, 1, 3, 2, 3, 0, 1, 0, 2]
def pC_multi11 : List (Pen ℚ) := pensOfRat (toRatList vC_multi11)

theorem witness_C_multi11 :
    pC_multi11.length = 11 ∧
    penSummaryRat pC_multi11 = expectedSummaryRat .up (toRatList vC_multi11) ∧
    pC_multi11.IsChain links ∧
    projSegs (segLandTrace pC_multi11 0) = [(0, 3, some .noGap), (3, 10, none)] ∧
    runC1 pC_multi11 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] :=
  ⟨by decide +kernel, by decide +kernel, isChain_links_of_follows (by decide +kernel),
   by decide +kernel, by decide +kernel⟩

end FM33.Step6.Verify
