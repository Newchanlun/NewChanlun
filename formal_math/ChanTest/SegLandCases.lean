module

public import Chan.Proofs.SegLandPipeline
public import Mathlib.Algebra.Order.Ring.Rat

/-!
# 线段主配置 26 组判例内核回归测试（#2517）

本模块在主干 `Chan.Defs.Base.segmentTrace .main` 与 `Chan.Defs.Base.parseSegments .main` 上，
对 `#2474` 第六步独审 R4 核过的 26 组判例期望表逐格做 Lean 内核求值（`decide +kernel`）。
各组输入均在未缩放有理数 `ℚ` 上构造点 K 线，并经主干 `klineNormalize ⟨.up⟩` 与 `parsePens oldPenRule` 解析成笔列。

26 组按证据来源分开标注：
1. 有原文依据的九格（`sourcedNineCases`）：实画四图（`79_upper`、`79_lower`、`81_1a`、`81_2a`）与
   正文讨论改图五格（`79_lower_mod`、`81_1d`、`81_2d`、`81_1g`、`81_2g`）；
2. 派生回归十七格（`derivedSeventeenCases`）：`79_upper_nt1`、`79_upper_nt2`、第 81 课其余十二个变式格、
   `78_52`、`67_28_up` 与 `67_28_down`。这十七格属于派生回归，不作为原文实图判例。

本模块另以内核求值核验第 79 课五格第二段经 `Segment.toSeg` 与 `parseSegments .main` 所得的实际高低点。
-/

@[expose] public section

namespace ChanTest.SegLandCases

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open Chan.Proofs.SegLand

/-- 由有理数折线顶点按四等分插值并加首尾翼构造点 K 线序列。 -/
def rawBarsRat (vertices : List ℚ) : List (Bar ℚ) :=
  let edges := vertices.zip vertices.tail
  match edges.head?, edges.getLast? with
  | some (a, b), some (y, z) =>
    let pt (q : ℚ) : Bar ℚ := ⟨q, q, le_rfl⟩
    [pt ((a + b) / 2)] ++
    edges.flatMap (fun (u, v) =>
      [pt u, pt ((3 * u + v) / 4), pt ((u + v) / 2), pt ((u + 3 * v) / 4)]) ++
    [pt z, pt ((y + z) / 2)]
  | _, _ => []

/-- 经主干 `klineNormalize ⟨.up⟩` 与 `parsePens oldPenRule` 从有理数顶点列解析笔表。 -/
def pensOfRat (vertices : List ℚ) : List (Pen ℚ) :=
  parsePens oldPenRule (klineNormalize ⟨.up⟩ (rawBarsRat vertices))

/-- 将整数顶点表转为有理数顶点表。 -/
def toRatList (xs : List Int) : List ℚ :=
  xs.map fun x => (x : ℚ)

/-- 取主干 `segmentTrace .main ps 0` 的切点与终结方式三元组摘要。 -/
def mainCuts (ps : List (Pen ℚ)) : List SegRow :=
  projSegs (segmentTrace .main ps 0)

/-! ## 一、26 组折线顶点表 -/

-- 第 79 课五格（实画两图：79_upper、79_lower；正文讨论改图：79_lower_mod；派生两格：79_upper_nt1、79_upper_nt2）
def v79_upper     : List Int := [9, 5, 8, 4, 12, 5, 9, 7, 11, 4, 6, 1]
def v79_lower     : List Int := [11, 3, 6, 2, 10, 3, 7, 5, 9, 6, 8, 1]
def v79_lower_mod : List Int := [11, 3, 6, 2, 10, 3, 7, 5, 9, 4, 8, 1]
def v79_upper_nt1 : List Int := [9, 5, 8, 4, 12, 6, 9, 7, 11, 3, 6, 1]
def v79_upper_nt2 : List Int := [18, 10, 16, 8, 24, 11, 18, 14, 22, 9, 12, 2]

-- 第 81 课图一九格（实画：81_1a；正文讨论改图：81_1d、81_1g；派生六格：b、c、e、f、h、i）
def v81_1a : List Int := [0, 3, 1, 9, 6, 8, 5, 8, 6, 10]
def v81_1b : List Int := [0, 3, 1, 9, 6, 8, 5, 8, 6, 9]
def v81_1c : List Int := [0, 3, 1, 10, 6, 8, 5, 8, 6, 9]
def v81_1d : List Int := [0, 3, 1, 9, 6, 7, 5, 8, 6, 10]
def v81_1e : List Int := [0, 3, 1, 9, 6, 7, 5, 8, 6, 9]
def v81_1f : List Int := [0, 3, 1, 10, 6, 7, 5, 8, 6, 9]
def v81_1g : List Int := [0, 3, 1, 9, 6, 8, 5, 7, 6, 10]
def v81_1h : List Int := [0, 3, 1, 9, 6, 8, 5, 7, 6, 9]
def v81_1i : List Int := [0, 3, 1, 10, 6, 8, 5, 7, 6, 9]

-- 第 81 课图二九格（实画：81_2a；正文讨论改图：81_2d、81_2g；派生六格：b、c、e、f、h、i）
def v81_2a : List Int := [0, 3, 1, 8, 5, 7, 3, 7, 5, 9]
def v81_2b : List Int := [0, 3, 1, 8, 5, 7, 3, 7, 5, 8]
def v81_2c : List Int := [0, 3, 1, 9, 5, 7, 3, 7, 5, 8]
def v81_2d : List Int := [0, 3, 1, 8, 5, 6, 3, 7, 5, 9]
def v81_2e : List Int := [0, 3, 1, 8, 5, 6, 3, 7, 5, 8]
def v81_2f : List Int := [0, 3, 1, 9, 5, 6, 3, 7, 5, 8]
def v81_2g : List Int := [0, 3, 1, 8, 5, 7, 3, 6, 5, 9]
def v81_2h : List Int := [0, 3, 1, 8, 5, 7, 3, 6, 5, 8]
def v81_2i : List Int := [0, 3, 1, 9, 5, 7, 3, 6, 5, 8]

-- 第 78 课与第 67 课三组派生回归格
def v78_52      : List Int := [0, 2, 1, 7, 5, 6, 3, 7, 5, 8]
def v67_28_up   : List Int := [2, 7, 5, 9, 6, 8, 1]
def v67_28_down : List Int := [8, 3, 5, 1, 4, 2, 9]

/-! ## 二、有原文依据的九格与派生回归十七格分开建表 -/

/-- 有原文依据的九格表（实画四图 + 正文讨论改图五格），期望值取自 `#2474` 第六步独审 R4 表。 -/
def sourcedNineCases : List (String × List Int × List SegRow) :=
  [("79_upper",     v79_upper,     [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]),
   ("79_lower",     v79_lower,     [(0, 3, some .noGap), (3, 10, none)]),
   ("79_lower_mod", v79_lower_mod, [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]),
   ("81_1a",        v81_1a,        [(0, 9, none)]),
   ("81_1d",        v81_1d,        [(0, 9, none)]),
   ("81_1g",        v81_1g,        [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]),
   ("81_2a",        v81_2a,        [(0, 9, none)]),
   ("81_2d",        v81_2d,        [(0, 9, none)]),
   ("81_2g",        v81_2g,        [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)])]

/-- 派生回归十七格表，期望值取自 `#2474` 第六步独审 R4 表（不作为原文实图判例）。 -/
def derivedSeventeenCases : List (String × List Int × List SegRow) :=
  [("79_upper_nt1", v79_upper_nt1, [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]),
   ("79_upper_nt2", v79_upper_nt2, [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]),
   ("81_1b",        v81_1b,        [(0, 9, none)]),
   ("81_1c",        v81_1c,        [(0, 9, none)]),
   ("81_1e",        v81_1e,        [(0, 9, none)]),
   ("81_1f",        v81_1f,        [(0, 9, none)]),
   ("81_1h",        v81_1h,        [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]),
   ("81_1i",        v81_1i,        [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]),
   ("81_2b",        v81_2b,        [(0, 9, none)]),
   ("81_2c",        v81_2c,        [(0, 9, none)]),
   ("81_2e",        v81_2e,        [(0, 9, none)]),
   ("81_2f",        v81_2f,        [(0, 9, none)]),
   ("81_2h",        v81_2h,        [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]),
   ("81_2i",        v81_2i,        [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]),
   ("78_52",        v78_52,        [(0, 9, none)]),
   ("67_28_up",     v67_28_up,     [(0, 3, some .noGap), (3, 6, none)]),
   ("67_28_down",   v67_28_down,   [(0, 3, some .noGap), (3, 6, none)])]

/-! ## 三、内核求值定理（`decide +kernel`） -/

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
/-- 有原文依据的九格在主干 `segmentTrace .main` 上逐格与 `#2474` 第六步独审 R4 期望表相等。 -/
theorem segland_main_nine_sourced_cells :
    sourcedNineCases.length = 9 ∧
    mainCuts (pensOfRat (toRatList v79_upper))     = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    mainCuts (pensOfRat (toRatList v79_lower))     = [(0, 3, some .noGap), (3, 10, none)] ∧
    mainCuts (pensOfRat (toRatList v79_lower_mod)) = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    mainCuts (pensOfRat (toRatList v81_1a))        = [(0, 9, none)] ∧
    mainCuts (pensOfRat (toRatList v81_1d))        = [(0, 9, none)] ∧
    mainCuts (pensOfRat (toRatList v81_1g))        = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] ∧
    mainCuts (pensOfRat (toRatList v81_2a))        = [(0, 9, none)] ∧
    mainCuts (pensOfRat (toRatList v81_2d))        = [(0, 9, none)] ∧
    mainCuts (pensOfRat (toRatList v81_2g))        = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by
  repeat (first | apply And.intro | decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
/-- 派生回归十七格在主干 `segmentTrace .main` 上逐格与 `#2474` 第六步独审 R4 期望表相等。 -/
theorem segland_main_seventeen_derived_cells :
    derivedSeventeenCases.length = 17 ∧
    (derivedSeventeenCases.all fun (_, vs, expected) => mainCuts (pensOfRat (toRatList vs)) == expected) = true := by
  exact ⟨rfl, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
/-- 26 组判例（9 个有原文依据格与 17 个派生回归格）在主干 `segmentTrace .main` 上逐格匹配 `#2474` 第六步独审 R4 期望表。 -/
theorem segland_main_all26_cases :
    (sourcedNineCases ++ derivedSeventeenCases).length = 26 ∧
    ((sourcedNineCases ++ derivedSeventeenCases).all fun (_, vs, expected) =>
      mainCuts (pensOfRat (toRatList vs)) == expected) = true := by
  exact ⟨rfl, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
/-- 第 79 课五格第二段在主干 `segmentTrace .main` 的 `Segment.toSeg` 与 `parseSegments .main` 出口上
均保持原笔切片的实际高低点（`(4, 12)`、`(2, 10)`、`(2, 10)`、`(4, 12)`、`(8, 24)`）。 -/
theorem segland_main_lesson79_actual_highs :
    ((segmentTrace .main (pensOfRat (toRatList v79_upper)) 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (4, 12)) ∧
    ((parseSegments .main (pensOfRat (toRatList v79_upper)) 0).items[1]?.map (fun s => (s.range.lo, s.range.hi)) = some (4, 12)) ∧
    ((segmentTrace .main (pensOfRat (toRatList v79_lower)) 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (2, 10)) ∧
    ((parseSegments .main (pensOfRat (toRatList v79_lower)) 0).items[1]?.map (fun s => (s.range.lo, s.range.hi)) = some (2, 10)) ∧
    ((segmentTrace .main (pensOfRat (toRatList v79_lower_mod)) 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (2, 10)) ∧
    ((parseSegments .main (pensOfRat (toRatList v79_lower_mod)) 0).items[1]?.map (fun s => (s.range.lo, s.range.hi)) = some (2, 10)) ∧
    ((segmentTrace .main (pensOfRat (toRatList v79_upper_nt1)) 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (4, 12)) ∧
    ((parseSegments .main (pensOfRat (toRatList v79_upper_nt1)) 0).items[1]?.map (fun s => (s.range.lo, s.range.hi)) = some (4, 12)) ∧
    ((segmentTrace .main (pensOfRat (toRatList v79_upper_nt2)) 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (8, 24)) ∧
    ((parseSegments .main (pensOfRat (toRatList v79_upper_nt2)) 0).items[1]?.map (fun s => (s.range.lo, s.range.hi)) = some (8, 24)) := by
  repeat (first | apply And.intro | decide +kernel)

end ChanTest.SegLandCases
