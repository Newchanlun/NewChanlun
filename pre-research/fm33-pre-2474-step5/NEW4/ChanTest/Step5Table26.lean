import ChanExplore.SegMin
import ChanTest.Step4Table26

namespace FM33.Step5.Table26

open Chan.Defs.Base FM33.Table2474 FM33.Table2474.Fields
open FM33.Table2474.Lesson79 FM33.Table2474.Lesson81Fig1 FM33.Table2474.Lesson81Fig2 FM33.Table2474.Core
open FM33.Step4.Table26 (scoreR2_drawn4 scoreR2_textMod5 scoreR2_rest17 score_r2_c7)
open FM33.Combo.Variants (traceD3)
open FM33.Step5
open FM33.SegMin

def runD3 (pens : List (Pen ℚ)) (start : Nat := 0) : List SegRow :=
  projRows (traceD3 pens start)

/-!
# B 项与 C 项：26 组全表逐格内核求值与 R2 三类得分定理

全部 26 组输入均采用未缩放有理数 `q*`（经受检 `klineNormalize ⟨.up⟩` 与 `parsePens oldPenRule` 解析）。
逐格核验 `D3`、`V2`、`V4`、`V10`、`V12a`（即 `SegMin`）、`V12b`、`V13`、`V17` 及附加对照 `V12aSweep` 的精确输出，
并按独审 R2 三类口径（实画四图 / 正文明确讨论五个改图情形 / 其余派生 17 项）证成内核得分定理。
-/

-- 零、D3 26 格全等于 C7（作为本步基准参照）
theorem d3_26_eq_c7 :
    runD3 q79_upper 0 = runC7 q79_upper 0 ∧
    runD3 q79_lower 0 = runC7 q79_lower 0 ∧
    runD3 q79_lower_mod 0 = runC7 q79_lower_mod 0 ∧
    runD3 q79_upper_nt1 0 = runC7 q79_upper_nt1 0 ∧
    runD3 q79_upper_nt2 0 = runC7 q79_upper_nt2 0 ∧
    runD3 q81_1a 0 = runC7 q81_1a 0 ∧ runD3 q81_1b 0 = runC7 q81_1b 0 ∧ runD3 q81_1c 0 = runC7 q81_1c 0 ∧
    runD3 q81_1d 0 = runC7 q81_1d 0 ∧ runD3 q81_1e 0 = runC7 q81_1e 0 ∧ runD3 q81_1f 0 = runC7 q81_1f 0 ∧
    runD3 q81_1g 0 = runC7 q81_1g 0 ∧ runD3 q81_1h 0 = runC7 q81_1h 0 ∧ runD3 q81_1i 0 = runC7 q81_1i 0 ∧
    runD3 q81_2a 0 = runC7 q81_2a 0 ∧ runD3 q81_2b 0 = runC7 q81_2b 0 ∧ runD3 q81_2c 0 = runC7 q81_2c 0 ∧
    runD3 q81_2d 0 = runC7 q81_2d 0 ∧ runD3 q81_2e 0 = runC7 q81_2e 0 ∧ runD3 q81_2f 0 = runC7 q81_2f 0 ∧
    runD3 q81_2g 0 = runC7 q81_2g 0 ∧ runD3 q81_2h 0 = runC7 q81_2h 0 ∧ runD3 q81_2i 0 = runC7 q81_2i 0 ∧
    runD3 q78_52 0 = runC7 q78_52 0 ∧ runD3 q67_28_up 0 = runC7 q67_28_up 0 ∧
    runD3 q67_28_down 0 = runC7 q67_28_down 0 := by repeat (first | apply And.intro | decide +kernel)

-- 一、SegMin（V12a）：26 格全部与 D3（及 C7）一致，三类满分 4/4, 5/5, 17/17, 26/26
theorem segMin_79_upper     : runSegMin q79_upper     0 = runD3 q79_upper     0 := by decide +kernel
theorem segMin_79_lower     : runSegMin q79_lower     0 = runD3 q79_lower     0 := by decide +kernel
theorem segMin_79_lower_mod : runSegMin q79_lower_mod 0 = runD3 q79_lower_mod 0 := by decide +kernel
theorem segMin_79_upper_nt1 : runSegMin q79_upper_nt1 0 = runD3 q79_upper_nt1 0 := by decide +kernel
theorem segMin_79_upper_nt2 : runSegMin q79_upper_nt2 0 = runD3 q79_upper_nt2 0 := by decide +kernel
theorem segMin_81_1a : runSegMin q81_1a 0 = runD3 q81_1a 0 := by decide +kernel
theorem segMin_81_1b : runSegMin q81_1b 0 = runD3 q81_1b 0 := by decide +kernel
theorem segMin_81_1c : runSegMin q81_1c 0 = runD3 q81_1c 0 := by decide +kernel
theorem segMin_81_1d : runSegMin q81_1d 0 = runD3 q81_1d 0 := by decide +kernel
theorem segMin_81_1e : runSegMin q81_1e 0 = runD3 q81_1e 0 := by decide +kernel
theorem segMin_81_1f : runSegMin q81_1f 0 = runD3 q81_1f 0 := by decide +kernel
theorem segMin_81_1g : runSegMin q81_1g 0 = runD3 q81_1g 0 := by decide +kernel
theorem segMin_81_1h : runSegMin q81_1h 0 = runD3 q81_1h 0 := by decide +kernel
theorem segMin_81_1i : runSegMin q81_1i 0 = runD3 q81_1i 0 := by decide +kernel
theorem segMin_81_2a : runSegMin q81_2a 0 = runD3 q81_2a 0 := by decide +kernel
theorem segMin_81_2b : runSegMin q81_2b 0 = runD3 q81_2b 0 := by decide +kernel
theorem segMin_81_2c : runSegMin q81_2c 0 = runD3 q81_2c 0 := by decide +kernel
theorem segMin_81_2d : runSegMin q81_2d 0 = runD3 q81_2d 0 := by decide +kernel
theorem segMin_81_2e : runSegMin q81_2e 0 = runD3 q81_2e 0 := by decide +kernel
theorem segMin_81_2f : runSegMin q81_2f 0 = runD3 q81_2f 0 := by decide +kernel
theorem segMin_81_2g : runSegMin q81_2g 0 = runD3 q81_2g 0 := by decide +kernel
theorem segMin_81_2h : runSegMin q81_2h 0 = runD3 q81_2h 0 := by decide +kernel
theorem segMin_81_2i : runSegMin q81_2i 0 = runD3 q81_2i 0 := by decide +kernel
theorem segMin_78_52      : runSegMin q78_52      0 = runD3 q78_52      0 := by decide +kernel
theorem segMin_67_28_up   : runSegMin q67_28_up   0 = runD3 q67_28_up   0 := by decide +kernel
theorem segMin_67_28_down : runSegMin q67_28_down 0 = runD3 q67_28_down 0 := by decide +kernel

theorem score_r2_segMin :
    scoreR2_drawn4 (runSegMin · 0) = 4 ∧
    scoreR2_textMod5 (runSegMin · 0) = 5 ∧
    scoreR2_rest17 (runSegMin · 0) = 17 ∧
    scoreAll26GradeAB (runSegMin · 0) = 26 := by decide +kernel

-- 二、V12b（起价并列须破原始 base）：26 格全部与 D3 一致，三类满分
theorem v12b_26_eq_d3 :
    runV12b q79_upper 0 = runD3 q79_upper 0 ∧
    runV12b q79_lower 0 = runD3 q79_lower 0 ∧
    runV12b q79_lower_mod 0 = runD3 q79_lower_mod 0 ∧
    runV12b q79_upper_nt1 0 = runD3 q79_upper_nt1 0 ∧
    runV12b q79_upper_nt2 0 = runD3 q79_upper_nt2 0 ∧
    runV12b q81_1a 0 = runD3 q81_1a 0 ∧ runV12b q81_1b 0 = runD3 q81_1b 0 ∧ runV12b q81_1c 0 = runD3 q81_1c 0 ∧
    runV12b q81_1d 0 = runD3 q81_1d 0 ∧ runV12b q81_1e 0 = runD3 q81_1e 0 ∧ runV12b q81_1f 0 = runD3 q81_1f 0 ∧
    runV12b q81_1g 0 = runD3 q81_1g 0 ∧ runV12b q81_1h 0 = runD3 q81_1h 0 ∧ runV12b q81_1i 0 = runD3 q81_1i 0 ∧
    runV12b q81_2a 0 = runD3 q81_2a 0 ∧ runV12b q81_2b 0 = runD3 q81_2b 0 ∧ runV12b q81_2c 0 = runD3 q81_2c 0 ∧
    runV12b q81_2d 0 = runD3 q81_2d 0 ∧ runV12b q81_2e 0 = runD3 q81_2e 0 ∧ runV12b q81_2f 0 = runD3 q81_2f 0 ∧
    runV12b q81_2g 0 = runD3 q81_2g 0 ∧ runV12b q81_2h 0 = runD3 q81_2h 0 ∧ runV12b q81_2i 0 = runD3 q81_2i 0 ∧
    runV12b q78_52 0 = runD3 q78_52 0 ∧ runV12b q67_28_up 0 = runD3 q67_28_up 0 ∧
    runV12b q67_28_down 0 = runD3 q67_28_down 0 := by repeat (first | apply And.intro | decide +kernel)

theorem score_r2_v12b :
    scoreR2_drawn4 (runV12b · 0) = 4 ∧
    scoreR2_textMod5 (runV12b · 0) = 5 ∧
    scoreR2_rest17 (runV12b · 0) = 17 ∧
    scoreAll26GradeAB (runV12b · 0) = 26 := by decide +kernel

-- 三、V17（按切点位置选候选）：26 格全部与 D3 一致，三类满分（但在延拓稳定上失败）
theorem v17_26_eq_d3 :
    runV17 q79_upper 0 = runD3 q79_upper 0 ∧
    runV17 q79_lower 0 = runD3 q79_lower 0 ∧
    runV17 q79_lower_mod 0 = runD3 q79_lower_mod 0 ∧
    runV17 q79_upper_nt1 0 = runD3 q79_upper_nt1 0 ∧
    runV17 q79_upper_nt2 0 = runD3 q79_upper_nt2 0 ∧
    runV17 q81_1a 0 = runD3 q81_1a 0 ∧ runV17 q81_1b 0 = runD3 q81_1b 0 ∧ runV17 q81_1c 0 = runD3 q81_1c 0 ∧
    runV17 q81_1d 0 = runD3 q81_1d 0 ∧ runV17 q81_1e 0 = runD3 q81_1e 0 ∧ runV17 q81_1f 0 = runD3 q81_1f 0 ∧
    runV17 q81_1g 0 = runD3 q81_1g 0 ∧ runV17 q81_1h 0 = runD3 q81_1h 0 ∧ runV17 q81_1i 0 = runD3 q81_1i 0 ∧
    runV17 q81_2a 0 = runD3 q81_2a 0 ∧ runV17 q81_2b 0 = runD3 q81_2b 0 ∧ runV17 q81_2c 0 = runD3 q81_2c 0 ∧
    runV17 q81_2d 0 = runD3 q81_2d 0 ∧ runV17 q81_2e 0 = runD3 q81_2e 0 ∧ runV17 q81_2f 0 = runD3 q81_2f 0 ∧
    runV17 q81_2g 0 = runD3 q81_2g 0 ∧ runV17 q81_2h 0 = runD3 q81_2h 0 ∧ runV17 q81_2i 0 = runD3 q81_2i 0 ∧
    runV17 q78_52 0 = runD3 q78_52 0 ∧ runV17 q67_28_up 0 = runD3 q67_28_up 0 ∧
    runV17 q67_28_down 0 = runD3 q67_28_down 0 := by repeat (first | apply And.intro | decide +kernel)

theorem score_r2_v17 :
    scoreR2_drawn4 (runV17 · 0) = 4 ∧
    scoreR2_textMod5 (runV17 · 0) = 5 ∧
    scoreR2_rest17 (runV17 · 0) = 17 ∧
    scoreAll26GradeAB (runV17 · 0) = 26 := by decide +kernel

-- 四、V2（恢复破原始 base）：仅第 79 课五组与 D3 不同（全得一段开放），其余 21 格同 D3
theorem v2_diffs_and_eq :
    runV2 q79_upper 0 = [(0, 11, none)] ∧
    runV2 q79_lower 0 = [(0, 11, none)] ∧
    runV2 q79_lower_mod 0 = [(0, 11, none)] ∧
    runV2 q79_upper_nt1 0 = [(0, 11, none)] ∧
    runV2 q79_upper_nt2 0 = [(0, 11, none)] ∧
    runV2 q81_1a 0 = runD3 q81_1a 0 ∧ runV2 q81_1b 0 = runD3 q81_1b 0 ∧ runV2 q81_1c 0 = runD3 q81_1c 0 ∧
    runV2 q81_1d 0 = runD3 q81_1d 0 ∧ runV2 q81_1e 0 = runD3 q81_1e 0 ∧ runV2 q81_1f 0 = runD3 q81_1f 0 ∧
    runV2 q81_1g 0 = runD3 q81_1g 0 ∧ runV2 q81_1h 0 = runD3 q81_1h 0 ∧ runV2 q81_1i 0 = runD3 q81_1i 0 ∧
    runV2 q81_2a 0 = runD3 q81_2a 0 ∧ runV2 q81_2b 0 = runD3 q81_2b 0 ∧ runV2 q81_2c 0 = runD3 q81_2c 0 ∧
    runV2 q81_2d 0 = runD3 q81_2d 0 ∧ runV2 q81_2e 0 = runD3 q81_2e 0 ∧ runV2 q81_2f 0 = runD3 q81_2f 0 ∧
    runV2 q81_2g 0 = runD3 q81_2g 0 ∧ runV2 q81_2h 0 = runD3 q81_2h 0 ∧ runV2 q81_2i 0 = runD3 q81_2i 0 ∧
    runV2 q78_52 0 = runD3 q78_52 0 ∧ runV2 q67_28_up 0 = runD3 q67_28_up 0 ∧
    runV2 q67_28_down 0 = runD3 q67_28_down 0 := by repeat (first | apply And.intro | decide +kernel)

theorem score_r2_v2 :
    scoreR2_drawn4 (runV2 · 0) = 2 ∧
    scoreR2_textMod5 (runV2 · 0) = 4 ∧
    scoreR2_rest17 (runV2 · 0) = 15 ∧
    scoreAll26GradeAB (runV2 · 0) = 21 := by decide +kernel

-- 五、V4（恢复第二种先查创新极值）：仅 81-1g 与 81-2g 与 D3 不同（得一段开放），其余 24 格同 D3
theorem v4_diffs_and_eq :
    runV4 q81_1g 0 = [(0, 9, none)] ∧
    runV4 q81_2g 0 = [(0, 9, none)] ∧
    runV4 q79_upper 0 = runD3 q79_upper 0 ∧
    runV4 q79_lower 0 = runD3 q79_lower 0 ∧
    runV4 q79_lower_mod 0 = runD3 q79_lower_mod 0 ∧
    runV4 q79_upper_nt1 0 = runD3 q79_upper_nt1 0 ∧
    runV4 q79_upper_nt2 0 = runD3 q79_upper_nt2 0 ∧
    runV4 q81_1a 0 = runD3 q81_1a 0 ∧ runV4 q81_1b 0 = runD3 q81_1b 0 ∧ runV4 q81_1c 0 = runD3 q81_1c 0 ∧
    runV4 q81_1d 0 = runD3 q81_1d 0 ∧ runV4 q81_1e 0 = runD3 q81_1e 0 ∧ runV4 q81_1f 0 = runD3 q81_1f 0 ∧
    runV4 q81_1h 0 = runD3 q81_1h 0 ∧ runV4 q81_1i 0 = runD3 q81_1i 0 ∧
    runV4 q81_2a 0 = runD3 q81_2a 0 ∧ runV4 q81_2b 0 = runD3 q81_2b 0 ∧ runV4 q81_2c 0 = runD3 q81_2c 0 ∧
    runV4 q81_2d 0 = runD3 q81_2d 0 ∧ runV4 q81_2e 0 = runD3 q81_2e 0 ∧ runV4 q81_2f 0 = runD3 q81_2f 0 ∧
    runV4 q81_2h 0 = runD3 q81_2h 0 ∧ runV4 q81_2i 0 = runD3 q81_2i 0 ∧
    runV4 q78_52 0 = runD3 q78_52 0 ∧ runV4 q67_28_up 0 = runD3 q67_28_up 0 ∧
    runV4 q67_28_down 0 = runD3 q67_28_down 0 := by repeat (first | apply And.intro | decide +kernel)

theorem score_r2_v4 :
    scoreR2_drawn4 (runV4 · 0) = 4 ∧
    scoreR2_textMod5 (runV4 · 0) = 3 ∧
    scoreR2_rest17 (runV4 · 0) = 17 ∧
    scoreAll26GradeAB (runV4 · 0) = 24 := by decide +kernel

-- 六、V10（取消首笔并入）：79 上、79 下改、79 上甲、79 上乙四格不同（得两段未完成），其余 22 格同 D3
theorem v10_diffs_and_eq :
    runV10 q79_upper 0 = [(0, 3, some .noGap), (3, 10, none)] ∧
    runV10 q79_lower_mod 0 = [(0, 3, some .noGap), (3, 10, none)] ∧
    runV10 q79_upper_nt1 0 = [(0, 3, some .noGap), (3, 10, none)] ∧
    runV10 q79_upper_nt2 0 = [(0, 3, some .noGap), (3, 10, none)] ∧
    runV10 q79_lower 0 = runD3 q79_lower 0 ∧
    runV10 q81_1a 0 = runD3 q81_1a 0 ∧ runV10 q81_1b 0 = runD3 q81_1b 0 ∧ runV10 q81_1c 0 = runD3 q81_1c 0 ∧
    runV10 q81_1d 0 = runD3 q81_1d 0 ∧ runV10 q81_1e 0 = runD3 q81_1e 0 ∧ runV10 q81_1f 0 = runD3 q81_1f 0 ∧
    runV10 q81_1g 0 = runD3 q81_1g 0 ∧ runV10 q81_1h 0 = runD3 q81_1h 0 ∧ runV10 q81_1i 0 = runD3 q81_1i 0 ∧
    runV10 q81_2a 0 = runD3 q81_2a 0 ∧ runV10 q81_2b 0 = runD3 q81_2b 0 ∧ runV10 q81_2c 0 = runD3 q81_2c 0 ∧
    runV10 q81_2d 0 = runD3 q81_2d 0 ∧ runV10 q81_2e 0 = runD3 q81_2e 0 ∧ runV10 q81_2f 0 = runD3 q81_2f 0 ∧
    runV10 q81_2g 0 = runD3 q81_2g 0 ∧ runV10 q81_2h 0 = runD3 q81_2h 0 ∧ runV10 q81_2i 0 = runD3 q81_2i 0 ∧
    runV10 q78_52 0 = runD3 q78_52 0 ∧ runV10 q67_28_up 0 = runD3 q67_28_up 0 ∧
    runV10 q67_28_down 0 = runD3 q67_28_down 0 := by repeat (first | apply And.intro | decide +kernel)

theorem score_r2_v10 :
    scoreR2_drawn4 (runV10 · 0) = 3 ∧
    scoreR2_textMod5 (runV10 · 0) = 4 ∧
    scoreR2_rest17 (runV10 · 0) = 15 ∧
    scoreAll26GradeAB (runV10 · 0) = 22 := by decide +kernel

-- 七、V13（取消确认笔并入）：仅 79 下图不同（误切为三段），其余 25 格同 D3
theorem v13_diffs_and_eq :
    runV13 q79_lower 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    runV13 q79_upper 0 = runD3 q79_upper 0 ∧
    runV13 q79_lower_mod 0 = runD3 q79_lower_mod 0 ∧
    runV13 q79_upper_nt1 0 = runD3 q79_upper_nt1 0 ∧
    runV13 q79_upper_nt2 0 = runD3 q79_upper_nt2 0 ∧
    runV13 q81_1a 0 = runD3 q81_1a 0 ∧ runV13 q81_1b 0 = runD3 q81_1b 0 ∧ runV13 q81_1c 0 = runD3 q81_1c 0 ∧
    runV13 q81_1d 0 = runD3 q81_1d 0 ∧ runV13 q81_1e 0 = runD3 q81_1e 0 ∧ runV13 q81_1f 0 = runD3 q81_1f 0 ∧
    runV13 q81_1g 0 = runD3 q81_1g 0 ∧ runV13 q81_1h 0 = runD3 q81_1h 0 ∧ runV13 q81_1i 0 = runD3 q81_1i 0 ∧
    runV13 q81_2a 0 = runD3 q81_2a 0 ∧ runV13 q81_2b 0 = runD3 q81_2b 0 ∧ runV13 q81_2c 0 = runD3 q81_2c 0 ∧
    runV13 q81_2d 0 = runD3 q81_2d 0 ∧ runV13 q81_2e 0 = runD3 q81_2e 0 ∧ runV13 q81_2f 0 = runD3 q81_2f 0 ∧
    runV13 q81_2g 0 = runD3 q81_2g 0 ∧ runV13 q81_2h 0 = runD3 q81_2h 0 ∧ runV13 q81_2i 0 = runD3 q81_2i 0 ∧
    runV13 q78_52 0 = runD3 q78_52 0 ∧ runV13 q67_28_up 0 = runD3 q67_28_up 0 ∧
    runV13 q67_28_down 0 = runD3 q67_28_down 0 := by repeat (first | apply And.intro | decide +kernel)

theorem score_r2_v13 :
    scoreR2_drawn4 (runV13 · 0) = 3 ∧
    scoreR2_textMod5 (runV13 · 0) = 5 ∧
    scoreR2_rest17 (runV13 · 0) = 17 ∧
    scoreAll26GradeAB (runV13 · 0) = 25 := by decide +kernel

-- 八、附加对照：V12aSweep（递归确认笔并入）与 V14Strict（严格包含确认笔）26 格全等于 D3
theorem v12aSweep_26_eq_d3 :
    runV12aSweep q79_upper 0 = runD3 q79_upper 0 ∧
    runV12aSweep q79_lower 0 = runD3 q79_lower 0 ∧
    runV12aSweep q79_lower_mod 0 = runD3 q79_lower_mod 0 ∧
    runV12aSweep q79_upper_nt1 0 = runD3 q79_upper_nt1 0 ∧
    runV12aSweep q79_upper_nt2 0 = runD3 q79_upper_nt2 0 ∧
    runV12aSweep q81_1a 0 = runD3 q81_1a 0 ∧ runV12aSweep q81_1b 0 = runD3 q81_1b 0 ∧ runV12aSweep q81_1c 0 = runD3 q81_1c 0 ∧
    runV12aSweep q81_1d 0 = runD3 q81_1d 0 ∧ runV12aSweep q81_1e 0 = runD3 q81_1e 0 ∧ runV12aSweep q81_1f 0 = runD3 q81_1f 0 ∧
    runV12aSweep q81_1g 0 = runD3 q81_1g 0 ∧ runV12aSweep q81_1h 0 = runD3 q81_1h 0 ∧ runV12aSweep q81_1i 0 = runD3 q81_1i 0 ∧
    runV12aSweep q81_2a 0 = runD3 q81_2a 0 ∧ runV12aSweep q81_2b 0 = runD3 q81_2b 0 ∧ runV12aSweep q81_2c 0 = runD3 q81_2c 0 ∧
    runV12aSweep q81_2d 0 = runD3 q81_2d 0 ∧ runV12aSweep q81_2e 0 = runD3 q81_2e 0 ∧ runV12aSweep q81_2f 0 = runD3 q81_2f 0 ∧
    runV12aSweep q81_2g 0 = runD3 q81_2g 0 ∧ runV12aSweep q81_2h 0 = runD3 q81_2h 0 ∧ runV12aSweep q81_2i 0 = runD3 q81_2i 0 ∧
    runV12aSweep q78_52 0 = runD3 q78_52 0 ∧ runV12aSweep q67_28_up 0 = runD3 q67_28_up 0 ∧
    runV12aSweep q67_28_down 0 = runD3 q67_28_down 0 := by repeat (first | apply And.intro | decide +kernel)

theorem v14Strict_26_eq_d3 :
    runV14Strict q79_upper 0 = runD3 q79_upper 0 ∧
    runV14Strict q79_lower 0 = runD3 q79_lower 0 ∧
    runV14Strict q79_lower_mod 0 = runD3 q79_lower_mod 0 ∧
    runV14Strict q79_upper_nt1 0 = runD3 q79_upper_nt1 0 ∧
    runV14Strict q79_upper_nt2 0 = runD3 q79_upper_nt2 0 ∧
    runV14Strict q81_1a 0 = runD3 q81_1a 0 ∧ runV14Strict q81_1b 0 = runD3 q81_1b 0 ∧ runV14Strict q81_1c 0 = runD3 q81_1c 0 ∧
    runV14Strict q81_1d 0 = runD3 q81_1d 0 ∧ runV14Strict q81_1e 0 = runD3 q81_1e 0 ∧ runV14Strict q81_1f 0 = runD3 q81_1f 0 ∧
    runV14Strict q81_1g 0 = runD3 q81_1g 0 ∧ runV14Strict q81_1h 0 = runD3 q81_1h 0 ∧ runV14Strict q81_1i 0 = runD3 q81_1i 0 ∧
    runV14Strict q81_2a 0 = runD3 q81_2a 0 ∧ runV14Strict q81_2b 0 = runD3 q81_2b 0 ∧ runV14Strict q81_2c 0 = runD3 q81_2c 0 ∧
    runV14Strict q81_2d 0 = runD3 q81_2d 0 ∧ runV14Strict q81_2e 0 = runD3 q81_2e 0 ∧ runV14Strict q81_2f 0 = runD3 q81_2f 0 ∧
    runV14Strict q81_2g 0 = runD3 q81_2g 0 ∧ runV14Strict q81_2h 0 = runD3 q81_2h 0 ∧ runV14Strict q81_2i 0 = runD3 q81_2i 0 ∧
    runV14Strict q78_52 0 = runD3 q78_52 0 ∧ runV14Strict q67_28_up 0 = runD3 q67_28_up 0 ∧
    runV14Strict q67_28_down 0 = runD3 q67_28_down 0 := by repeat (first | apply And.intro | decide +kernel)

end FM33.Step5.Table26
