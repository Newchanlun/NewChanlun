import ChanExplore.ComboGate
import ChanTest.Table2474Fields

namespace FM33.Step4.Table26

open Chan.Defs.Base FM33.Table2474 FM33.Table2474.Fields
open FM33.Table2474.Lesson79 FM33.Table2474.Lesson81Fig1 FM33.Table2474.Lesson81Fig2 FM33.Table2474.Core
open FM33.ComboGate (runGateNext runGateBoth runGateCur)
open FM33.Step4 (rawSlice)

/-!
# B.1 26 组全表逐格内核求值与 R2 三类口径得分定理

全部 26 组输入均采用未缩放有理数 `q*`（经受检 `klineNormalize ⟨.up⟩` 与 `parsePens oldPenRule` 解析）。
逐格证明 `ComboGateNext`、`ComboGateBoth` 与 `ComboGateCur` 的精确输出均与组合候选 7 逐格一致，
并按独审 R2 口径分三类（实画四图 / 正文明确讨论五个改图情形 / 其余派生输入）给出内核得分定理。
-/

-- 一、第 79 课五组输入
theorem gateNext_79_upper     : runGateNext q79_upper     0 = runC7 q79_upper     0 := by decide +kernel
theorem gateNext_79_lower     : runGateNext q79_lower     0 = runC7 q79_lower     0 := by decide +kernel
theorem gateNext_79_lower_mod : runGateNext q79_lower_mod 0 = runC7 q79_lower_mod 0 := by decide +kernel
theorem gateNext_79_upper_nt1 : runGateNext q79_upper_nt1 0 = runC7 q79_upper_nt1 0 := by decide +kernel
theorem gateNext_79_upper_nt2 : runGateNext q79_upper_nt2 0 = runC7 q79_upper_nt2 0 := by decide +kernel

theorem gateBoth_79_upper     : runGateBoth q79_upper     0 = runC7 q79_upper     0 := by decide +kernel
theorem gateBoth_79_lower     : runGateBoth q79_lower     0 = runC7 q79_lower     0 := by decide +kernel
theorem gateBoth_79_lower_mod : runGateBoth q79_lower_mod 0 = runC7 q79_lower_mod 0 := by decide +kernel
theorem gateBoth_79_upper_nt1 : runGateBoth q79_upper_nt1 0 = runC7 q79_upper_nt1 0 := by decide +kernel
theorem gateBoth_79_upper_nt2 : runGateBoth q79_upper_nt2 0 = runC7 q79_upper_nt2 0 := by decide +kernel

theorem gateCur_79_upper      : runGateCur  q79_upper     0 = runC7 q79_upper     0 := by decide +kernel
theorem gateCur_79_lower      : runGateCur  q79_lower     0 = runC7 q79_lower     0 := by decide +kernel
theorem gateCur_79_lower_mod  : runGateCur  q79_lower_mod 0 = runC7 q79_lower_mod 0 := by decide +kernel
theorem gateCur_79_upper_nt1  : runGateCur  q79_upper_nt1 0 = runC7 q79_upper_nt1 0 := by decide +kernel
theorem gateCur_79_upper_nt2  : runGateCur  q79_upper_nt2 0 = runC7 q79_upper_nt2 0 := by decide +kernel

-- 二、第 81 课图一九组输入
theorem gateNext_81_1a : runGateNext q81_1a 0 = runC7 q81_1a 0 := by decide +kernel
theorem gateNext_81_1b : runGateNext q81_1b 0 = runC7 q81_1b 0 := by decide +kernel
theorem gateNext_81_1c : runGateNext q81_1c 0 = runC7 q81_1c 0 := by decide +kernel
theorem gateNext_81_1d : runGateNext q81_1d 0 = runC7 q81_1d 0 := by decide +kernel
theorem gateNext_81_1e : runGateNext q81_1e 0 = runC7 q81_1e 0 := by decide +kernel
theorem gateNext_81_1f : runGateNext q81_1f 0 = runC7 q81_1f 0 := by decide +kernel
theorem gateNext_81_1g : runGateNext q81_1g 0 = runC7 q81_1g 0 := by decide +kernel
theorem gateNext_81_1h : runGateNext q81_1h 0 = runC7 q81_1h 0 := by decide +kernel
theorem gateNext_81_1i : runGateNext q81_1i 0 = runC7 q81_1i 0 := by decide +kernel

theorem gateBoth_81_1a : runGateBoth q81_1a 0 = runC7 q81_1a 0 := by decide +kernel
theorem gateBoth_81_1b : runGateBoth q81_1b 0 = runC7 q81_1b 0 := by decide +kernel
theorem gateBoth_81_1c : runGateBoth q81_1c 0 = runC7 q81_1c 0 := by decide +kernel
theorem gateBoth_81_1d : runGateBoth q81_1d 0 = runC7 q81_1d 0 := by decide +kernel
theorem gateBoth_81_1e : runGateBoth q81_1e 0 = runC7 q81_1e 0 := by decide +kernel
theorem gateBoth_81_1f : runGateBoth q81_1f 0 = runC7 q81_1f 0 := by decide +kernel
theorem gateBoth_81_1g : runGateBoth q81_1g 0 = runC7 q81_1g 0 := by decide +kernel
theorem gateBoth_81_1h : runGateBoth q81_1h 0 = runC7 q81_1h 0 := by decide +kernel
theorem gateBoth_81_1i : runGateBoth q81_1i 0 = runC7 q81_1i 0 := by decide +kernel

theorem gateCur_81_1a  : runGateCur  q81_1a 0 = runC7 q81_1a 0 := by decide +kernel
theorem gateCur_81_1b  : runGateCur  q81_1b 0 = runC7 q81_1b 0 := by decide +kernel
theorem gateCur_81_1c  : runGateCur  q81_1c 0 = runC7 q81_1c 0 := by decide +kernel
theorem gateCur_81_1d  : runGateCur  q81_1d 0 = runC7 q81_1d 0 := by decide +kernel
theorem gateCur_81_1e  : runGateCur  q81_1e 0 = runC7 q81_1e 0 := by decide +kernel
theorem gateCur_81_1f  : runGateCur  q81_1f 0 = runC7 q81_1f 0 := by decide +kernel
theorem gateCur_81_1g  : runGateCur  q81_1g 0 = runC7 q81_1g 0 := by decide +kernel
theorem gateCur_81_1h  : runGateCur  q81_1h 0 = runC7 q81_1h 0 := by decide +kernel
theorem gateCur_81_1i  : runGateCur  q81_1i 0 = runC7 q81_1i 0 := by decide +kernel

-- 三、第 81 课图二九组输入
theorem gateNext_81_2a : runGateNext q81_2a 0 = runC7 q81_2a 0 := by decide +kernel
theorem gateNext_81_2b : runGateNext q81_2b 0 = runC7 q81_2b 0 := by decide +kernel
theorem gateNext_81_2c : runGateNext q81_2c 0 = runC7 q81_2c 0 := by decide +kernel
theorem gateNext_81_2d : runGateNext q81_2d 0 = runC7 q81_2d 0 := by decide +kernel
theorem gateNext_81_2e : runGateNext q81_2e 0 = runC7 q81_2e 0 := by decide +kernel
theorem gateNext_81_2f : runGateNext q81_2f 0 = runC7 q81_2f 0 := by decide +kernel
theorem gateNext_81_2g : runGateNext q81_2g 0 = runC7 q81_2g 0 := by decide +kernel
theorem gateNext_81_2h : runGateNext q81_2h 0 = runC7 q81_2h 0 := by decide +kernel
theorem gateNext_81_2i : runGateNext q81_2i 0 = runC7 q81_2i 0 := by decide +kernel

theorem gateBoth_81_2a : runGateBoth q81_2a 0 = runC7 q81_2a 0 := by decide +kernel
theorem gateBoth_81_2b : runGateBoth q81_2b 0 = runC7 q81_2b 0 := by decide +kernel
theorem gateBoth_81_2c : runGateBoth q81_2c 0 = runC7 q81_2c 0 := by decide +kernel
theorem gateBoth_81_2d : runGateBoth q81_2d 0 = runC7 q81_2d 0 := by decide +kernel
theorem gateBoth_81_2e : runGateBoth q81_2e 0 = runC7 q81_2e 0 := by decide +kernel
theorem gateBoth_81_2f : runGateBoth q81_2f 0 = runC7 q81_2f 0 := by decide +kernel
theorem gateBoth_81_2g : runGateBoth q81_2g 0 = runC7 q81_2g 0 := by decide +kernel
theorem gateBoth_81_2h : runGateBoth q81_2h 0 = runC7 q81_2h 0 := by decide +kernel
theorem gateBoth_81_2i : runGateBoth q81_2i 0 = runC7 q81_2i 0 := by decide +kernel

theorem gateCur_81_2a  : runGateCur  q81_2a 0 = runC7 q81_2a 0 := by decide +kernel
theorem gateCur_81_2b  : runGateCur  q81_2b 0 = runC7 q81_2b 0 := by decide +kernel
theorem gateCur_81_2c  : runGateCur  q81_2c 0 = runC7 q81_2c 0 := by decide +kernel
theorem gateCur_81_2d  : runGateCur  q81_2d 0 = runC7 q81_2d 0 := by decide +kernel
theorem gateCur_81_2e  : runGateCur  q81_2e 0 = runC7 q81_2e 0 := by decide +kernel
theorem gateCur_81_2f  : runGateCur  q81_2f 0 = runC7 q81_2f 0 := by decide +kernel
theorem gateCur_81_2g  : runGateCur  q81_2g 0 = runC7 q81_2g 0 := by decide +kernel
theorem gateCur_81_2h  : runGateCur  q81_2h 0 = runC7 q81_2h 0 := by decide +kernel
theorem gateCur_81_2i  : runGateCur  q81_2i 0 = runC7 q81_2i 0 := by decide +kernel

-- 四、三组规则构造例（078:52、067:28 上下）
theorem gateNext_78_52      : runGateNext q78_52      0 = runC7 q78_52      0 := by decide +kernel
theorem gateNext_67_28_up   : runGateNext q67_28_up   0 = runC7 q67_28_up   0 := by decide +kernel
theorem gateNext_67_28_down : runGateNext q67_28_down 0 = runC7 q67_28_down 0 := by decide +kernel

theorem gateBoth_78_52      : runGateBoth q78_52      0 = runC7 q78_52      0 := by decide +kernel
theorem gateBoth_67_28_up   : runGateBoth q67_28_up   0 = runC7 q67_28_up   0 := by decide +kernel
theorem gateBoth_67_28_down : runGateBoth q67_28_down 0 = runC7 q67_28_down 0 := by decide +kernel

theorem gateCur_78_52       : runGateCur  q78_52      0 = runC7 q78_52      0 := by decide +kernel
theorem gateCur_67_28_up    : runGateCur  q67_28_up   0 = runC7 q67_28_up   0 := by decide +kernel
theorem gateCur_67_28_down  : runGateCur  q67_28_down 0 = runC7 q67_28_down 0 := by decide +kernel

/-! ## 五、按独审 R2 三类口径的精确得分函数与定理 -/

/-- R2 第一类：实际画出的四幅图（79 上、79 下、81 图一等高、81 图二等高，满分 4）。 -/
def scoreR2_drawn4 (run : List (Pen ℚ) → List SegRow) : Nat :=
  let u79 := run q79_upper
  let l79 := run q79_lower
  (decide (segCount u79 = 3 ∧ firstBreakKind u79 = some .noGap ∧ secondBreakKind u79 = some .noGap)).toNat +
  (decide (segCount l79 ≥ 2 ∧ confirmedCount l79 = 1 ∧ secondBreakKind l79 = none ∧
    firstBreakKind l79 = some .noGap)).toNat +
  (decide (segCount (run q81_1a) = 1)).toNat +
  (decide (segCount (run q81_2a) = 1)).toNat

/-- R2 第二类：正文明确讨论的五个改图情形（079:64「如果9跌破7」、第 81 课两图「5<7」「5>7」，满分 5）。 -/
def scoreR2_textMod5 (run : List (Pen ℚ) → List SegRow) : Nat :=
  (decide (segCount (run q79_lower_mod) = 3)).toNat +
  (decide (segCount (run q81_1d) = 1)).toNat +
  (decide (segCount (run q81_1g) = 3 ∧ firstBreakKind (run q81_1g) = some .secondFractal)).toNat +
  (decide (segCount (run q81_2d) = 1)).toNat +
  (decide (segCount (run q81_2g) = 3 ∧ firstBreakKind (run q81_2g) = some .secondFractal)).toNat

/-- R2 第三类：其余派生输入（3 组规则构造例加 14 组去并列与末笔变体，共 17 项，满分 17）。 -/
def scoreR2_rest17 (run : List (Pen ℚ) → List SegRow) : Nat :=
  (gradeA_oneSegOpen (run q78_52)).toNat +
  (gradeAB_67_28 (run q67_28_up)).toNat +
  (gradeAB_67_28 (run q67_28_down)).toNat +
  scoreDerivedGradeAB run

theorem score_r2_c7 :
    scoreR2_drawn4 (runC7 · 0) = 4 ∧
    scoreR2_textMod5 (runC7 · 0) = 5 ∧
    scoreR2_rest17 (runC7 · 0) = 17 ∧
    scoreAll26GradeAB (runC7 · 0) = 26 := by
  refine ⟨?_, ?_, ?_, score_all26_c7.2⟩
  · unfold scoreR2_drawn4; dsimp only
    simp only [cell_79_upper_c7, cell_79_lower_c7, cell_81_1a_c7, cell_81_2a_c7]; decide
  · unfold scoreR2_textMod5; dsimp only
    simp only [cell_79_lower_mod_c7, cell_81_1d_c7, cell_81_1g_c7, cell_81_2d_c7, cell_81_2g_c7]; decide
  · unfold scoreR2_rest17; dsimp only
    simp only [score_all26_c7.1, cell_78_52_c7, cell_67_28_up_c7, cell_67_28_down_c7]; decide

theorem score_r2_gateNext :
    scoreR2_drawn4 (runGateNext · 0) = 4 ∧
    scoreR2_textMod5 (runGateNext · 0) = 5 ∧
    scoreR2_rest17 (runGateNext · 0) = 17 ∧
    scoreAll26GradeAB (runGateNext · 0) = 26 := by
  have h1 : scoreR2_drawn4 (runGateNext · 0) = scoreR2_drawn4 (runC7 · 0) := by
    unfold scoreR2_drawn4; dsimp only
    simp only [gateNext_79_upper, gateNext_79_lower, gateNext_81_1a, gateNext_81_2a]
  have h2 : scoreR2_textMod5 (runGateNext · 0) = scoreR2_textMod5 (runC7 · 0) := by
    unfold scoreR2_textMod5; dsimp only
    simp only [gateNext_79_lower_mod, gateNext_81_1d, gateNext_81_1g, gateNext_81_2d, gateNext_81_2g]
  have h3 : scoreDerivedGradeAB (runGateNext · 0) = scoreDerivedGradeAB (runC7 · 0) := by
    unfold scoreDerivedGradeAB; dsimp only
    simp only [gateNext_79_upper_nt1, gateNext_79_upper_nt2,
        gateNext_81_1b, gateNext_81_1c, gateNext_81_1e, gateNext_81_1f, gateNext_81_1h, gateNext_81_1i,
        gateNext_81_2b, gateNext_81_2c, gateNext_81_2e, gateNext_81_2f, gateNext_81_2h, gateNext_81_2i]
  have h4 : scoreOrigGradeAB (runGateNext · 0) = scoreOrigGradeAB (runC7 · 0) := by
    unfold scoreOrigGradeAB; dsimp only
    simp only [gateNext_79_upper, gateNext_79_lower, gateNext_79_lower_mod,
        gateNext_81_1a, gateNext_81_1d, gateNext_81_1g,
        gateNext_81_2a, gateNext_81_2d, gateNext_81_2g,
        gateNext_78_52, gateNext_67_28_up, gateNext_67_28_down]
  have h5 : scoreR2_rest17 (runGateNext · 0) = scoreR2_rest17 (runC7 · 0) := by
    unfold scoreR2_rest17; dsimp only
    simp only [gateNext_78_52, gateNext_67_28_up, gateNext_67_28_down, h3]
  have h6 : scoreAll26GradeAB (runGateNext · 0) = scoreAll26GradeAB (runC7 · 0) := by
    unfold scoreAll26GradeAB; rw [h4, h3]
  rw [h1, h2, h5, h6]
  exact score_r2_c7

theorem score_r2_gateBoth :
    scoreR2_drawn4 (runGateBoth · 0) = 4 ∧
    scoreR2_textMod5 (runGateBoth · 0) = 5 ∧
    scoreR2_rest17 (runGateBoth · 0) = 17 ∧
    scoreAll26GradeAB (runGateBoth · 0) = 26 := by
  have h1 : scoreR2_drawn4 (runGateBoth · 0) = scoreR2_drawn4 (runC7 · 0) := by
    unfold scoreR2_drawn4; dsimp only
    simp only [gateBoth_79_upper, gateBoth_79_lower, gateBoth_81_1a, gateBoth_81_2a]
  have h2 : scoreR2_textMod5 (runGateBoth · 0) = scoreR2_textMod5 (runC7 · 0) := by
    unfold scoreR2_textMod5; dsimp only
    simp only [gateBoth_79_lower_mod, gateBoth_81_1d, gateBoth_81_1g, gateBoth_81_2d, gateBoth_81_2g]
  have h3 : scoreDerivedGradeAB (runGateBoth · 0) = scoreDerivedGradeAB (runC7 · 0) := by
    unfold scoreDerivedGradeAB; dsimp only
    simp only [gateBoth_79_upper_nt1, gateBoth_79_upper_nt2,
        gateBoth_81_1b, gateBoth_81_1c, gateBoth_81_1e, gateBoth_81_1f, gateBoth_81_1h, gateBoth_81_1i,
        gateBoth_81_2b, gateBoth_81_2c, gateBoth_81_2e, gateBoth_81_2f, gateBoth_81_2h, gateBoth_81_2i]
  have h4 : scoreOrigGradeAB (runGateBoth · 0) = scoreOrigGradeAB (runC7 · 0) := by
    unfold scoreOrigGradeAB; dsimp only
    simp only [gateBoth_79_upper, gateBoth_79_lower, gateBoth_79_lower_mod,
        gateBoth_81_1a, gateBoth_81_1d, gateBoth_81_1g,
        gateBoth_81_2a, gateBoth_81_2d, gateBoth_81_2g,
        gateBoth_78_52, gateBoth_67_28_up, gateBoth_67_28_down]
  have h5 : scoreR2_rest17 (runGateBoth · 0) = scoreR2_rest17 (runC7 · 0) := by
    unfold scoreR2_rest17; dsimp only
    simp only [gateBoth_78_52, gateBoth_67_28_up, gateBoth_67_28_down, h3]
  have h6 : scoreAll26GradeAB (runGateBoth · 0) = scoreAll26GradeAB (runC7 · 0) := by
    unfold scoreAll26GradeAB; rw [h4, h3]
  rw [h1, h2, h5, h6]
  exact score_r2_c7

theorem score_r2_gateCur :
    scoreR2_drawn4 (runGateCur · 0) = 4 ∧
    scoreR2_textMod5 (runGateCur · 0) = 5 ∧
    scoreR2_rest17 (runGateCur · 0) = 17 ∧
    scoreAll26GradeAB (runGateCur · 0) = 26 := by
  have h1 : scoreR2_drawn4 (runGateCur · 0) = scoreR2_drawn4 (runC7 · 0) := by
    unfold scoreR2_drawn4; dsimp only
    simp only [gateCur_79_upper, gateCur_79_lower, gateCur_81_1a, gateCur_81_2a]
  have h2 : scoreR2_textMod5 (runGateCur · 0) = scoreR2_textMod5 (runC7 · 0) := by
    unfold scoreR2_textMod5; dsimp only
    simp only [gateCur_79_lower_mod, gateCur_81_1d, gateCur_81_1g, gateCur_81_2d, gateCur_81_2g]
  have h3 : scoreDerivedGradeAB (runGateCur · 0) = scoreDerivedGradeAB (runC7 · 0) := by
    unfold scoreDerivedGradeAB; dsimp only
    simp only [gateCur_79_upper_nt1, gateCur_79_upper_nt2,
        gateCur_81_1b, gateCur_81_1c, gateCur_81_1e, gateCur_81_1f, gateCur_81_1h, gateCur_81_1i,
        gateCur_81_2b, gateCur_81_2c, gateCur_81_2e, gateCur_81_2f, gateCur_81_2h, gateCur_81_2i]
  have h4 : scoreOrigGradeAB (runGateCur · 0) = scoreOrigGradeAB (runC7 · 0) := by
    unfold scoreOrigGradeAB; dsimp only
    simp only [gateCur_79_upper, gateCur_79_lower, gateCur_79_lower_mod,
        gateCur_81_1a, gateCur_81_1d, gateCur_81_1g,
        gateCur_81_2a, gateCur_81_2d, gateCur_81_2g,
        gateCur_78_52, gateCur_67_28_up, gateCur_67_28_down]
  have h5 : scoreR2_rest17 (runGateCur · 0) = scoreR2_rest17 (runC7 · 0) := by
    unfold scoreR2_rest17; dsimp only
    simp only [gateCur_78_52, gateCur_67_28_up, gateCur_67_28_down, h3]
  have h6 : scoreAll26GradeAB (runGateCur · 0) = scoreAll26GradeAB (runC7 · 0) := by
    unfold scoreAll26GradeAB; rw [h4, h3]
  rw [h1, h2, h5, h6]
  exact score_r2_c7

/-! ## 六、D 项内核核验：第 79 课两幅图及改图各段原始前三笔均有公共交且全部通过 `segmentOfPens` -/

def allSegsRawValid (ps : List (Pen ℚ)) (rs : List SegRow) : Bool :=
  rs.all fun (s, e, k) =>
    decide (s < e ∧ e ≤ ps.length) &&
      (segmentOfPens s k (rawSlice ps s e)).isSome

theorem lesson79_all_segs_rawValid :
    allSegsRawValid q79_upper (runC7 q79_upper 0) = true ∧
    allSegsRawValid q79_lower (runC7 q79_lower 0) = true ∧
    allSegsRawValid q79_lower_mod (runC7 q79_lower_mod 0) = true := by
  decide +kernel

end FM33.Step4.Table26
