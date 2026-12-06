import ChanTest.Table2474Lesson79
import ChanTest.Table2474Lesson81Fig1
import ChanTest.Table2474Lesson81Fig2
import ChanTest.Table2474Core

namespace FM33.Table2474.Fields

open Chan.Defs.Base FM33.Table2474
open FM33.Table2474.Lesson79
open FM33.Table2474.Lesson81Fig1
open FM33.Table2474.Lesson81Fig2
open FM33.Table2474.Core

/-- 输出总段数（含开放尾段）。 -/
def segCount (rs : List SegRow) : Nat := rs.length

/-- 已确认段数（`endedBy.isSome`）。 -/
def confirmedCount (rs : List SegRow) : Nat :=
  (rs.filter fun r => r.2.2.isSome).length

/-- 开放尾段数（`endedBy.isNone`）。 -/
def openTailCount (rs : List SegRow) : Nat :=
  (rs.filter fun r => r.2.2.isNone).length

/-- 第一界位置：仅当第一段已确认时返回其终点顶点下标。 -/
def firstBoundary (rs : List SegRow) : Option Nat :=
  match rs with
  | (_, e, some _) :: _ => some e
  | _ => none

/-- 首个破坏类型：仅当第一段已确认时返回其终结类型。 -/
def firstBreakKind (rs : List SegRow) : Option SegTermKind :=
  match rs with
  | (_, _, k) :: _ => k
  | _ => none

/-- 第二界位置：仅当第二段已确认时返回其终点顶点下标。 -/
def secondBoundary (rs : List SegRow) : Option Nat :=
  match rs with
  | _ :: (_, e, some _) :: _ => some e
  | _ => none

/-- 次段破坏类型：仅当第二段已确认时返回其终结类型。 -/
def secondBreakKind (rs : List SegRow) : Option SegTermKind :=
  match rs with
  | _ :: (_, _, k) :: _ => k
  | _ => none

/-- 第二段终点顶点（无论是否确认），用于检验 `079:64`「可以认为线段二延伸到了 10」。 -/
def secondEndVertex (rs : List SegRow) : Option Nat :=
  match rs with
  | _ :: (_, e, _) :: _ => some e
  | _ => none

/-- 精确表达「零条已确认段加一条开放尾段」（按审计第三节口径）。 -/
def isZeroConfirmedOneOpen (rs : List SegRow) : Bool :=
  decide (confirmedCount rs = 0 ∧ openTailCount rs = 1 ∧ segCount rs = 1)

/-- 精确表达 `079:64`「两段且第二段未完成」（一条已确认段加一条开放第二段）。 -/
def isTwoSegSecondOpen (rs : List SegRow) : Bool :=
  decide (confirmedCount rs = 1 ∧ openTailCount rs = 1 ∧ segCount rs = 2)

-- 各原图判例的甲级字段检查谓词（仅含原文直接断言的字段）

def gradeA_79_upper (rs : List SegRow) : Bool :=
  decide (segCount rs = 3 ∧ firstBoundary rs = some 3 ∧ firstBreakKind rs = some .noGap ∧
    secondBoundary rs = some 8 ∧ secondBreakKind rs = some .noGap)

def gradeA_79_lower (rs : List SegRow) : Bool :=
  isTwoSegSecondOpen rs &&
  decide (firstBoundary rs = some 3 ∧ firstBreakKind rs = some .noGap)

def gradeA_79_lower_mod (rs : List SegRow) : Bool :=
  decide (segCount rs = 3 ∧ firstBoundary rs = some 3 ∧ firstBreakKind rs = some .noGap)

def gradeA_oneSegOpen (rs : List SegRow) : Bool :=
  isZeroConfirmedOneOpen rs

def gradeA_81_5gt7 (rs : List SegRow) : Bool :=
  decide (segCount rs = 3 ∧ firstBoundary rs = some 3 ∧ firstBreakKind rs = some .secondFractal)

def gradeA_67_28 (rs : List SegRow) : Bool :=
  decide (confirmedCount rs ≥ 1 ∧ firstBoundary rs = some 3 ∧ firstBreakKind rs = some .noGap)

-- 加上乙级字段（由原文加给定笔列推出）的检查谓词

def gradeAB_79_upper (rs : List SegRow) : Bool :=
  gradeA_79_upper rs

def gradeAB_79_lower (rs : List SegRow) : Bool :=
  gradeA_79_lower rs && decide (secondEndVertex rs = some 10)

def gradeAB_79_lower_mod (rs : List SegRow) : Bool :=
  gradeA_79_lower_mod rs &&
  decide (secondBoundary rs = some 8 ∧ secondBreakKind rs = some .noGap)

def gradeAB_81_5gt7 (rs : List SegRow) : Bool :=
  gradeA_81_5gt7 rs &&
  decide (secondBoundary rs = some 6 ∧ secondBreakKind rs = some .noGap)

def gradeAB_67_28 (rs : List SegRow) : Bool :=
  gradeA_67_28 rs && decide (segCount rs = 2)

/-- 12 组原图输入（仅甲级字段）按格相合总数（满分为 12）。 -/
def scoreOrigGradeA (run : List (Pen ℚ) → List SegRow) : Nat :=
  (gradeA_79_upper (run q79_upper)).toNat +
  (gradeA_79_lower (run q79_lower)).toNat +
  (gradeA_79_lower_mod (run q79_lower_mod)).toNat +
  (gradeA_oneSegOpen (run q81_1a)).toNat +
  (gradeA_oneSegOpen (run q81_1d)).toNat +
  (gradeA_81_5gt7 (run q81_1g)).toNat +
  (gradeA_oneSegOpen (run q81_2a)).toNat +
  (gradeA_oneSegOpen (run q81_2d)).toNat +
  (gradeA_81_5gt7 (run q81_2g)).toNat +
  (gradeA_oneSegOpen (run q78_52)).toNat +
  (gradeA_67_28 (run q67_28_up)).toNat +
  (gradeA_67_28 (run q67_28_down)).toNat

/-- 12 组原图输入（甲级加乙级字段）按格相合总数（满分为 12）。 -/
def scoreOrigGradeAB (run : List (Pen ℚ) → List SegRow) : Nat :=
  (gradeAB_79_upper (run q79_upper)).toNat +
  (gradeAB_79_lower (run q79_lower)).toNat +
  (gradeAB_79_lower_mod (run q79_lower_mod)).toNat +
  (gradeA_oneSegOpen (run q81_1a)).toNat +
  (gradeA_oneSegOpen (run q81_1d)).toNat +
  (gradeAB_81_5gt7 (run q81_1g)).toNat +
  (gradeA_oneSegOpen (run q81_2a)).toNat +
  (gradeA_oneSegOpen (run q81_2d)).toNat +
  (gradeAB_81_5gt7 (run q81_2g)).toNat +
  (gradeA_oneSegOpen (run q78_52)).toNat +
  (gradeAB_67_28 (run q67_28_up)).toNat +
  (gradeAB_67_28 (run q67_28_down)).toNat

/-- 14 组派生输入（2 组第 79 课去并列、12 组第 81 课末笔变体）按格相合总数（满分为 14）。 -/
def scoreDerivedGradeAB (run : List (Pen ℚ) → List SegRow) : Nat :=
  (gradeAB_79_upper (run q79_upper_nt1)).toNat +
  (gradeAB_79_upper (run q79_upper_nt2)).toNat +
  (gradeA_oneSegOpen (run q81_1b)).toNat +
  (gradeA_oneSegOpen (run q81_1c)).toNat +
  (gradeA_oneSegOpen (run q81_1e)).toNat +
  (gradeA_oneSegOpen (run q81_1f)).toNat +
  (gradeAB_81_5gt7 (run q81_1h)).toNat +
  (gradeAB_81_5gt7 (run q81_1i)).toNat +
  (gradeA_oneSegOpen (run q81_2b)).toNat +
  (gradeA_oneSegOpen (run q81_2c)).toNat +
  (gradeA_oneSegOpen (run q81_2e)).toNat +
  (gradeA_oneSegOpen (run q81_2f)).toNat +
  (gradeAB_81_5gt7 (run q81_2h)).toNat +
  (gradeAB_81_5gt7 (run q81_2i)).toNat

/-- 全部 26 组输入（甲级加乙级字段）按格相合总数（满分为 26）。 -/
def scoreAll26GradeAB (run : List (Pen ℚ) → List SegRow) : Nat :=
  scoreOrigGradeAB run + scoreDerivedGradeAB run

/-- 12 组原图输入上共 28 个不重复甲级原子字段的逐项通过计数（满分为 28）。 -/
def scoreOrigAtomicGradeA (run : List (Pen ℚ) → List SegRow) : Nat :=
  let u79 := run q79_upper
  let l79 := run q79_lower
  let m79 := run q79_lower_mod
  let g1 := run q81_1g
  let g2 := run q81_2g
  let u67 := run q67_28_up
  let d67 := run q67_28_down
  -- 79-上图（5）
  (decide (segCount u79 = 3)).toNat +
  (decide (firstBoundary u79 = some 3)).toNat +
  (decide (firstBreakKind u79 = some .noGap)).toNat +
  (decide (secondBoundary u79 = some 8)).toNat +
  (decide (secondBreakKind u79 = some .noGap)).toNat +
  -- 79-下图（3）
  (isTwoSegSecondOpen l79).toNat +
  (decide (firstBoundary l79 = some 3)).toNat +
  (decide (firstBreakKind l79 = some .noGap)).toNat +
  -- 79-下图改（3）
  (decide (segCount m79 = 3)).toNat +
  (decide (firstBoundary m79 = some 3)).toNat +
  (decide (firstBreakKind m79 = some .noGap)).toNat +
  -- 81-1a, 1d, 2a, 2d, 078:52（各 1，共 5）
  (isZeroConfirmedOneOpen (run q81_1a)).toNat +
  (isZeroConfirmedOneOpen (run q81_1d)).toNat +
  (isZeroConfirmedOneOpen (run q81_2a)).toNat +
  (isZeroConfirmedOneOpen (run q81_2d)).toNat +
  (isZeroConfirmedOneOpen (run q78_52)).toNat +
  -- 81-1g（3）
  (decide (segCount g1 = 3)).toNat +
  (decide (firstBoundary g1 = some 3)).toNat +
  (decide (firstBreakKind g1 = some .secondFractal)).toNat +
  -- 81-2g（3）
  (decide (segCount g2 = 3)).toNat +
  (decide (firstBoundary g2 = some 3)).toNat +
  (decide (firstBreakKind g2 = some .secondFractal)).toNat +
  -- 067:28-上（3）
  (decide (confirmedCount u67 ≥ 1)).toNat +
  (decide (firstBoundary u67 = some 3)).toNat +
  (decide (firstBreakKind u67 = some .noGap)).toNat +
  -- 067:28-下（3）
  (decide (confirmedCount d67 ≥ 1)).toNat +
  (decide (firstBoundary d67 = some 3)).toNat +
  (decide (firstBreakKind d67 = some .noGap)).toNat

-- 以下全部定理均直接引用第一步已认证的 234 条内核定理，经 `rw` 与归约立证

/-- 审计第三节措辞核正：候选 1、5、6、8、8b 在第 79 课全部五组输入上均为零条已确认段加一条开放尾段。 -/
theorem lesson79_zero_confirmed_one_open :
    isZeroConfirmedOneOpen (runC1  q79_upper 0) = true ∧
    isZeroConfirmedOneOpen (runC5  q79_upper 0) = true ∧
    isZeroConfirmedOneOpen (runC6  q79_upper 0) = true ∧
    isZeroConfirmedOneOpen (runC8  q79_upper 0) = true ∧
    isZeroConfirmedOneOpen (runC8b q79_upper 0) = true ∧
    isZeroConfirmedOneOpen (runC8  q79_lower 0) = true ∧
    isZeroConfirmedOneOpen (runC8b q79_lower 0) = true ∧
    isZeroConfirmedOneOpen (runC8  q79_lower_mod 0) = true ∧
    isZeroConfirmedOneOpen (runC8b q79_lower_mod 0) = true ∧
    isZeroConfirmedOneOpen (runC8  q79_upper_nt1 0) = true ∧
    isZeroConfirmedOneOpen (runC8b q79_upper_nt1 0) = true ∧
    isZeroConfirmedOneOpen (runC8  q79_upper_nt2 0) = true ∧
    isZeroConfirmedOneOpen (runC8b q79_upper_nt2 0) = true := by
  rw [cell_79_upper_c1, cell_79_upper_c5, cell_79_upper_c6, cell_79_upper_c8, cell_79_upper_c8b,
      cell_79_lower_c8, cell_79_lower_c8b, cell_79_lower_mod_c8, cell_79_lower_mod_c8b,
      cell_79_upper_nt1_c8, cell_79_upper_nt1_c8b, cell_79_upper_nt2_c8, cell_79_upper_nt2_c8b]
  decide

/-- 补齐首个破坏类型字段核对：第 81 课 `5 > 7` 原图（1g, 2g）及变体（2h, 2i）上，
候选 6、7、8b 的首个破坏类型为第二种（`.secondFractal`），而候选 8 在图二 2g/2h/2i 上
虽段数与第一界均合，但首个破坏类型错判为第一种（`.noGap`）。 -/
theorem lesson81_first_break_kind_check :
    firstBreakKind (runC6  q81_1g 0) = some .secondFractal ∧
    firstBreakKind (runC7  q81_1g 0) = some .secondFractal ∧
    firstBreakKind (runC8  q81_1g 0) = some .secondFractal ∧
    firstBreakKind (runC8b q81_1g 0) = some .secondFractal ∧
    firstBreakKind (runC6  q81_2g 0) = some .secondFractal ∧
    firstBreakKind (runC7  q81_2g 0) = some .secondFractal ∧
    firstBreakKind (runC8b q81_2g 0) = some .secondFractal ∧
    (segCount (runC8 q81_2g 0) = 3 ∧ firstBoundary (runC8 q81_2g 0) = some 3 ∧
      firstBreakKind (runC8 q81_2g 0) = some .noGap) ∧
    (segCount (runC8 q81_2h 0) = 3 ∧ firstBoundary (runC8 q81_2h 0) = some 3 ∧
      firstBreakKind (runC8 q81_2h 0) = some .noGap) ∧
    (segCount (runC8 q81_2i 0) = 3 ∧ firstBoundary (runC8 q81_2i 0) = some 3 ∧
      firstBreakKind (runC8 q81_2i 0) = some .noGap) := by
  rw [cell_81_1g_c6, cell_81_1g_c7, cell_81_1g_c8, cell_81_1g_c8b,
      cell_81_2g_c6, cell_81_2g_c7, cell_81_2g_c8, cell_81_2g_c8b,
      cell_81_2h_c8, cell_81_2i_c8]
  decide

-- 12 组原图输入：仅计甲级字段（按格计、按 28 个原子字段计）与原图甲+乙级字段的得分定理

theorem score_orig_c1 :
    scoreOrigGradeA (runC1 · 0) = 7 ∧
    scoreOrigAtomicGradeA (runC1 · 0) = 11 ∧
    scoreOrigGradeAB (runC1 · 0) = 7 := by
  unfold scoreOrigGradeA scoreOrigAtomicGradeA scoreOrigGradeAB; dsimp only
  rw [cell_79_upper_c1, cell_79_lower_c1, cell_79_lower_mod_c1,
      cell_81_1a_c1, cell_81_1d_c1, cell_81_1g_c1,
      cell_81_2a_c1, cell_81_2d_c1, cell_81_2g_c1,
      cell_78_52_c1, cell_67_28_up_c1, cell_67_28_down_c1]
  decide

theorem score_orig_c2 :
    scoreOrigGradeA (runC2 · 0) = 8 ∧
    scoreOrigAtomicGradeA (runC2 · 0) = 18 ∧
    scoreOrigGradeAB (runC2 · 0) = 8 := by
  unfold scoreOrigGradeA scoreOrigAtomicGradeA scoreOrigGradeAB; dsimp only
  rw [cell_79_upper_c2, cell_79_lower_c2, cell_79_lower_mod_c2,
      cell_81_1a_c2, cell_81_1d_c2, cell_81_1g_c2,
      cell_81_2a_c2, cell_81_2d_c2, cell_81_2g_c2,
      cell_78_52_c2, cell_67_28_up_c2, cell_67_28_down_c2]
  decide

theorem score_orig_c3 :
    scoreOrigGradeA (runC3 · 0) = 9 ∧
    scoreOrigAtomicGradeA (runC3 · 0) = 21 ∧
    scoreOrigGradeAB (runC3 · 0) = 9 := by
  unfold scoreOrigGradeA scoreOrigAtomicGradeA scoreOrigGradeAB; dsimp only
  rw [cell_79_upper_c3, cell_79_lower_c3, cell_79_lower_mod_c3,
      cell_81_1a_c3, cell_81_1d_c3, cell_81_1g_c3,
      cell_81_2a_c3, cell_81_2d_c3, cell_81_2g_c3,
      cell_78_52_c3, cell_67_28_up_c3, cell_67_28_down_c3]
  decide

theorem score_orig_c4 :
    scoreOrigGradeA (runC4 · 0) = 10 ∧
    scoreOrigAtomicGradeA (runC4 · 0) = 22 ∧
    scoreOrigGradeAB (runC4 · 0) = 10 := by
  unfold scoreOrigGradeA scoreOrigAtomicGradeA scoreOrigGradeAB; dsimp only
  rw [cell_79_upper_c4, cell_79_lower_c4, cell_79_lower_mod_c4,
      cell_81_1a_c4, cell_81_1d_c4, cell_81_1g_c4,
      cell_81_2a_c4, cell_81_2d_c4, cell_81_2g_c4,
      cell_78_52_c4, cell_67_28_up_c4, cell_67_28_down_c4]
  decide

theorem score_orig_c5 :
    scoreOrigGradeA (runC5 · 0) = 7 ∧
    scoreOrigAtomicGradeA (runC5 · 0) = 11 ∧
    scoreOrigGradeAB (runC5 · 0) = 7 := by
  unfold scoreOrigGradeA scoreOrigAtomicGradeA scoreOrigGradeAB; dsimp only
  rw [cell_79_upper_c5, cell_79_lower_c5, cell_79_lower_mod_c5,
      cell_81_1a_c5, cell_81_1d_c5, cell_81_1g_c5,
      cell_81_2a_c5, cell_81_2d_c5, cell_81_2g_c5,
      cell_78_52_c5, cell_67_28_up_c5, cell_67_28_down_c5]
  decide

theorem score_orig_c6 :
    scoreOrigGradeA (runC6 · 0) = 9 ∧
    scoreOrigAtomicGradeA (runC6 · 0) = 17 ∧
    scoreOrigGradeAB (runC6 · 0) = 9 := by
  unfold scoreOrigGradeA scoreOrigAtomicGradeA scoreOrigGradeAB; dsimp only
  rw [cell_79_upper_c6, cell_79_lower_c6, cell_79_lower_mod_c6,
      cell_81_1a_c6, cell_81_1d_c6, cell_81_1g_c6,
      cell_81_2a_c6, cell_81_2d_c6, cell_81_2g_c6,
      cell_78_52_c6, cell_67_28_up_c6, cell_67_28_down_c6]
  decide

theorem score_orig_c7 :
    scoreOrigGradeA (runC7 · 0) = 12 ∧
    scoreOrigAtomicGradeA (runC7 · 0) = 28 ∧
    scoreOrigGradeAB (runC7 · 0) = 12 := by
  unfold scoreOrigGradeA scoreOrigAtomicGradeA scoreOrigGradeAB; dsimp only
  rw [cell_79_upper_c7, cell_79_lower_c7, cell_79_lower_mod_c7,
      cell_81_1a_c7, cell_81_1d_c7, cell_81_1g_c7,
      cell_81_2a_c7, cell_81_2d_c7, cell_81_2g_c7,
      cell_78_52_c7, cell_67_28_up_c7, cell_67_28_down_c7]
  decide

theorem score_orig_c8 :
    scoreOrigGradeA (runC8 · 0) = 6 ∧
    scoreOrigAtomicGradeA (runC8 · 0) = 14 ∧
    scoreOrigGradeAB (runC8 · 0) = 6 := by
  unfold scoreOrigGradeA scoreOrigAtomicGradeA scoreOrigGradeAB; dsimp only
  rw [cell_79_upper_c8, cell_79_lower_c8, cell_79_lower_mod_c8,
      cell_81_1a_c8, cell_81_1d_c8, cell_81_1g_c8,
      cell_81_2a_c8, cell_81_2d_c8, cell_81_2g_c8,
      cell_78_52_c8, cell_67_28_up_c8, cell_67_28_down_c8]
  decide

theorem score_orig_c8b :
    scoreOrigGradeA (runC8b · 0) = 9 ∧
    scoreOrigAtomicGradeA (runC8b · 0) = 17 ∧
    scoreOrigGradeAB (runC8b · 0) = 9 := by
  unfold scoreOrigGradeA scoreOrigAtomicGradeA scoreOrigGradeAB; dsimp only
  rw [cell_79_upper_c8b, cell_79_lower_c8b, cell_79_lower_mod_c8b,
      cell_81_1a_c8b, cell_81_1d_c8b, cell_81_1g_c8b,
      cell_81_2a_c8b, cell_81_2d_c8b, cell_81_2g_c8b,
      cell_78_52_c8b, cell_67_28_up_c8b, cell_67_28_down_c8b]
  decide

-- 加上 14 组派生输入后的全部 26 组得分定理（甲+乙级字段）

theorem score_all26_c1 :
    scoreDerivedGradeAB (runC1 · 0) = 12 ∧ scoreAll26GradeAB (runC1 · 0) = 19 := by
  unfold scoreAll26GradeAB scoreDerivedGradeAB; dsimp only
  rw [score_orig_c1.2.2,
      cell_79_upper_nt1_c1, cell_79_upper_nt2_c1,
      cell_81_1b_c1, cell_81_1c_c1, cell_81_1e_c1, cell_81_1f_c1, cell_81_1h_c1, cell_81_1i_c1,
      cell_81_2b_c1, cell_81_2c_c1, cell_81_2e_c1, cell_81_2f_c1, cell_81_2h_c1, cell_81_2i_c1]
  decide

theorem score_all26_c2 :
    scoreDerivedGradeAB (runC2 · 0) = 12 ∧ scoreAll26GradeAB (runC2 · 0) = 20 := by
  unfold scoreAll26GradeAB scoreDerivedGradeAB; dsimp only
  rw [score_orig_c2.2.2,
      cell_79_upper_nt1_c2, cell_79_upper_nt2_c2,
      cell_81_1b_c2, cell_81_1c_c2, cell_81_1e_c2, cell_81_1f_c2, cell_81_1h_c2, cell_81_1i_c2,
      cell_81_2b_c2, cell_81_2c_c2, cell_81_2e_c2, cell_81_2f_c2, cell_81_2h_c2, cell_81_2i_c2]
  decide

theorem score_all26_c3 :
    scoreDerivedGradeAB (runC3 · 0) = 14 ∧ scoreAll26GradeAB (runC3 · 0) = 23 := by
  unfold scoreAll26GradeAB scoreDerivedGradeAB; dsimp only
  rw [score_orig_c3.2.2,
      cell_79_upper_nt1_c3, cell_79_upper_nt2_c3,
      cell_81_1b_c3, cell_81_1c_c3, cell_81_1e_c3, cell_81_1f_c3, cell_81_1h_c3, cell_81_1i_c3,
      cell_81_2b_c3, cell_81_2c_c3, cell_81_2e_c3, cell_81_2f_c3, cell_81_2h_c3, cell_81_2i_c3]
  decide

theorem score_all26_c4 :
    scoreDerivedGradeAB (runC4 · 0) = 14 ∧ scoreAll26GradeAB (runC4 · 0) = 24 := by
  unfold scoreAll26GradeAB scoreDerivedGradeAB; dsimp only
  rw [score_orig_c4.2.2,
      cell_79_upper_nt1_c4, cell_79_upper_nt2_c4,
      cell_81_1b_c4, cell_81_1c_c4, cell_81_1e_c4, cell_81_1f_c4, cell_81_1h_c4, cell_81_1i_c4,
      cell_81_2b_c4, cell_81_2c_c4, cell_81_2e_c4, cell_81_2f_c4, cell_81_2h_c4, cell_81_2i_c4]
  decide

theorem score_all26_c5 :
    scoreDerivedGradeAB (runC5 · 0) = 12 ∧ scoreAll26GradeAB (runC5 · 0) = 19 := by
  unfold scoreAll26GradeAB scoreDerivedGradeAB; dsimp only
  rw [score_orig_c5.2.2,
      cell_79_upper_nt1_c5, cell_79_upper_nt2_c5,
      cell_81_1b_c5, cell_81_1c_c5, cell_81_1e_c5, cell_81_1f_c5, cell_81_1h_c5, cell_81_1i_c5,
      cell_81_2b_c5, cell_81_2c_c5, cell_81_2e_c5, cell_81_2f_c5, cell_81_2h_c5, cell_81_2i_c5]
  decide

theorem score_all26_c6 :
    scoreDerivedGradeAB (runC6 · 0) = 12 ∧ scoreAll26GradeAB (runC6 · 0) = 21 := by
  unfold scoreAll26GradeAB scoreDerivedGradeAB; dsimp only
  rw [score_orig_c6.2.2,
      cell_79_upper_nt1_c6, cell_79_upper_nt2_c6,
      cell_81_1b_c6, cell_81_1c_c6, cell_81_1e_c6, cell_81_1f_c6, cell_81_1h_c6, cell_81_1i_c6,
      cell_81_2b_c6, cell_81_2c_c6, cell_81_2e_c6, cell_81_2f_c6, cell_81_2h_c6, cell_81_2i_c6]
  decide

theorem score_all26_c7 :
    scoreDerivedGradeAB (runC7 · 0) = 14 ∧ scoreAll26GradeAB (runC7 · 0) = 26 := by
  unfold scoreAll26GradeAB scoreDerivedGradeAB; dsimp only
  rw [score_orig_c7.2.2,
      cell_79_upper_nt1_c7, cell_79_upper_nt2_c7,
      cell_81_1b_c7, cell_81_1c_c7, cell_81_1e_c7, cell_81_1f_c7, cell_81_1h_c7, cell_81_1i_c7,
      cell_81_2b_c7, cell_81_2c_c7, cell_81_2e_c7, cell_81_2f_c7, cell_81_2h_c7, cell_81_2i_c7]
  decide

theorem score_all26_c8 :
    scoreDerivedGradeAB (runC8 · 0) = 6 ∧ scoreAll26GradeAB (runC8 · 0) = 12 := by
  unfold scoreAll26GradeAB scoreDerivedGradeAB; dsimp only
  rw [score_orig_c8.2.2,
      cell_79_upper_nt1_c8, cell_79_upper_nt2_c8,
      cell_81_1b_c8, cell_81_1c_c8, cell_81_1e_c8, cell_81_1f_c8, cell_81_1h_c8, cell_81_1i_c8,
      cell_81_2b_c8, cell_81_2c_c8, cell_81_2e_c8, cell_81_2f_c8, cell_81_2h_c8, cell_81_2i_c8]
  decide

theorem score_all26_c8b :
    scoreDerivedGradeAB (runC8b · 0) = 12 ∧ scoreAll26GradeAB (runC8b · 0) = 21 := by
  unfold scoreAll26GradeAB scoreDerivedGradeAB; dsimp only
  rw [score_orig_c8b.2.2,
      cell_79_upper_nt1_c8b, cell_79_upper_nt2_c8b,
      cell_81_1b_c8b, cell_81_1c_c8b, cell_81_1e_c8b, cell_81_1f_c8b, cell_81_1h_c8b, cell_81_1i_c8b,
      cell_81_2b_c8b, cell_81_2c_c8b, cell_81_2e_c8b, cell_81_2f_c8b, cell_81_2h_c8b, cell_81_2i_c8b]
  decide

end FM33.Table2474.Fields
