import Mathlib.Algebra.Order.Ring.Rat
import Chan.Defs.Base.Instance


namespace FM33.Table2474

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order

/-- 与 `AbsorbEval.rawBars` 同构的整数点 K 线生成（全体价格同乘 4 消去 /4、/2 分母，严格保序），
经受检 `klineNormalize ⟨.up⟩` 与 `parsePens oldPenRule` 解析成真实笔列，可在 Lean 内核高速归约。 -/
def rawBarsInt (vertices : List Int) : List (Bar Int) :=
  let edges := vertices.zip vertices.tail
  match edges.head?, edges.getLast? with
  | some (a, b), some (y, z) =>
    let pt (x : Int) : Bar Int := ⟨x, x, le_rfl⟩
    [pt (2 * a + 2 * b)] ++
    edges.flatMap (fun (u, v) =>
      [pt (4 * u), pt (3 * u + v), pt (2 * u + 2 * v), pt (u + 3 * v)]) ++
    [pt (4 * z), pt (2 * y + 2 * z)]
  | _, _ => []

def pensOfInt (vertices : List Int) : List (Pen Int) :=
  parsePens oldPenRule (klineNormalize ⟨.up⟩ (rawBarsInt vertices))

def penSummaryInt (ps : List (Pen Int)) : List (Dir × Int × Int) :=
  ps.map fun p => (p.dir, p.start.pivot.extreme, p.stop.pivot.extreme)

def expectedSummaryInt (first : Dir) (vertices : List Int) : List (Dir × Int × Int) :=
  (vertices.zip vertices.tail).zipIdx.map fun ((a, b), i) =>
    (if i % 2 = 0 then first else first.flip, 4 * a, 4 * b)

/-- 有理数原版点 K 线生成（与 `AbsorbEval.rawBars`、`Lesson81Input` 逐字同构，供 `ℚ` 对照复核）。 -/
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

def pensOfRat (vertices : List ℚ) : List (Pen ℚ) :=
  parsePens oldPenRule (klineNormalize ⟨.up⟩ (rawBarsRat vertices))

def penSummaryRat (ps : List (Pen ℚ)) : List (Dir × ℚ × ℚ) :=
  ps.map fun p => (p.dir, p.start.pivot.extreme, p.stop.pivot.extreme)

def expectedSummaryRat (first : Dir) (vertices : List ℚ) : List (Dir × ℚ × ℚ) :=
  (vertices.zip vertices.tail).zipIdx.map fun ((a, b), i) =>
    (if i % 2 = 0 then first else first.flip, a, b)

def toRatList (xs : List Int) : List ℚ := xs.map fun x => (x : ℚ)

-- 第 79 课五组输入（沿用 `fm33-pre-absorb-c/NEW4/ChanTest/AbsorbEval.lean:31-36`）
def v79_upper      : List Int := [9, 5, 8, 4, 12, 5, 9, 7, 11, 4, 6, 1]
def v79_lower      : List Int := [11, 3, 6, 2, 10, 3, 7, 5, 9, 6, 8, 1]
def v79_lower_mod  : List Int := [11, 3, 6, 2, 10, 3, 7, 5, 9, 4, 8, 1]
def v79_upper_nt1  : List Int := [9, 5, 8, 4, 12, 6, 9, 7, 11, 3, 6, 1]
def v79_upper_nt2  : List Int := [18, 10, 16, 8, 24, 11, 18, 14, 22, 9, 12, 2]

-- 第 81 课 18 组输入（沿用 `fm33-pre-081-check/NEW4/ChanTest/Lesson81Input.lean:11-29`）
def v81_1a : List Int := [0, 3, 1, 9, 6, 8, 5, 8, 6, 10]
def v81_1b : List Int := [0, 3, 1, 9, 6, 8, 5, 8, 6, 9]
def v81_1c : List Int := [0, 3, 1, 10, 6, 8, 5, 8, 6, 9]
def v81_1d : List Int := [0, 3, 1, 9, 6, 7, 5, 8, 6, 10]
def v81_1e : List Int := [0, 3, 1, 9, 6, 7, 5, 8, 6, 9]
def v81_1f : List Int := [0, 3, 1, 10, 6, 7, 5, 8, 6, 9]
def v81_1g : List Int := [0, 3, 1, 9, 6, 8, 5, 7, 6, 10]
def v81_1h : List Int := [0, 3, 1, 9, 6, 8, 5, 7, 6, 9]
def v81_1i : List Int := [0, 3, 1, 10, 6, 8, 5, 7, 6, 9]

def v81_2a : List Int := [0, 3, 1, 8, 5, 7, 3, 7, 5, 9]
def v81_2b : List Int := [0, 3, 1, 8, 5, 7, 3, 7, 5, 8]
def v81_2c : List Int := [0, 3, 1, 9, 5, 7, 3, 7, 5, 8]
def v81_2d : List Int := [0, 3, 1, 8, 5, 6, 3, 7, 5, 9]
def v81_2e : List Int := [0, 3, 1, 8, 5, 6, 3, 7, 5, 8]
def v81_2f : List Int := [0, 3, 1, 9, 5, 6, 3, 7, 5, 8]
def v81_2g : List Int := [0, 3, 1, 8, 5, 7, 3, 6, 5, 9]
def v81_2h : List Int := [0, 3, 1, 8, 5, 7, 3, 6, 5, 8]
def v81_2i : List Int := [0, 3, 1, 9, 5, 7, 3, 6, 5, 8]

-- 第 78 课 078:52 最小构造（沿用 `fm33-pre-081-check/NEW4/ChanTest/Lesson81Eval.lean:8`）
def v78_52 : List Int := [0, 2, 1, 7, 5, 6, 3, 7, 5, 8]

-- 第 67 课 067:28 第一种情况标准形（顶分型无缺口与底分型无缺口，无包含无并列）
-- 上行取第 79 课下图第二段局部标准形 `[2,7,5,9,6,8,1]`，下行取镜像 `[8,3,5,1,4,2,9]`。
def v67_28_up   : List Int := [2, 7, 5, 9, 6, 8, 1]
def v67_28_down : List Int := [8, 3, 5, 1, 4, 2, 9]

-- 全部 26 组真实笔列（经受检 klineNormalize ⟨.up⟩ + parsePens oldPenRule）
def p79_upper     : List (Pen Int) := pensOfInt v79_upper
def p79_lower     : List (Pen Int) := pensOfInt v79_lower
def p79_lower_mod : List (Pen Int) := pensOfInt v79_lower_mod
def p79_upper_nt1 : List (Pen Int) := pensOfInt v79_upper_nt1
def p79_upper_nt2 : List (Pen Int) := pensOfInt v79_upper_nt2

def p81_1a : List (Pen Int) := pensOfInt v81_1a
def p81_1b : List (Pen Int) := pensOfInt v81_1b
def p81_1c : List (Pen Int) := pensOfInt v81_1c
def p81_1d : List (Pen Int) := pensOfInt v81_1d
def p81_1e : List (Pen Int) := pensOfInt v81_1e
def p81_1f : List (Pen Int) := pensOfInt v81_1f
def p81_1g : List (Pen Int) := pensOfInt v81_1g
def p81_1h : List (Pen Int) := pensOfInt v81_1h
def p81_1i : List (Pen Int) := pensOfInt v81_1i

def p81_2a : List (Pen Int) := pensOfInt v81_2a
def p81_2b : List (Pen Int) := pensOfInt v81_2b
def p81_2c : List (Pen Int) := pensOfInt v81_2c
def p81_2d : List (Pen Int) := pensOfInt v81_2d
def p81_2e : List (Pen Int) := pensOfInt v81_2e
def p81_2f : List (Pen Int) := pensOfInt v81_2f
def p81_2g : List (Pen Int) := pensOfInt v81_2g
def p81_2h : List (Pen Int) := pensOfInt v81_2h
def p81_2i : List (Pen Int) := pensOfInt v81_2i

def p78_52      : List (Pen Int) := pensOfInt v78_52
def p67_28_up   : List (Pen Int) := pensOfInt v67_28_up
def p67_28_down : List (Pen Int) := pensOfInt v67_28_down

-- 全部 26 组未缩放有理数真实笔列（直接经受检 klineNormalize ⟨.up⟩ + parsePens oldPenRule）
def q79_upper     : List (Pen ℚ) := pensOfRat (toRatList v79_upper)
def q79_lower     : List (Pen ℚ) := pensOfRat (toRatList v79_lower)
def q79_lower_mod : List (Pen ℚ) := pensOfRat (toRatList v79_lower_mod)
def q79_upper_nt1 : List (Pen ℚ) := pensOfRat (toRatList v79_upper_nt1)
def q79_upper_nt2 : List (Pen ℚ) := pensOfRat (toRatList v79_upper_nt2)

def q81_1a : List (Pen ℚ) := pensOfRat (toRatList v81_1a)
def q81_1b : List (Pen ℚ) := pensOfRat (toRatList v81_1b)
def q81_1c : List (Pen ℚ) := pensOfRat (toRatList v81_1c)
def q81_1d : List (Pen ℚ) := pensOfRat (toRatList v81_1d)
def q81_1e : List (Pen ℚ) := pensOfRat (toRatList v81_1e)
def q81_1f : List (Pen ℚ) := pensOfRat (toRatList v81_1f)
def q81_1g : List (Pen ℚ) := pensOfRat (toRatList v81_1g)
def q81_1h : List (Pen ℚ) := pensOfRat (toRatList v81_1h)
def q81_1i : List (Pen ℚ) := pensOfRat (toRatList v81_1i)

def q81_2a : List (Pen ℚ) := pensOfRat (toRatList v81_2a)
def q81_2b : List (Pen ℚ) := pensOfRat (toRatList v81_2b)
def q81_2c : List (Pen ℚ) := pensOfRat (toRatList v81_2c)
def q81_2d : List (Pen ℚ) := pensOfRat (toRatList v81_2d)
def q81_2e : List (Pen ℚ) := pensOfRat (toRatList v81_2e)
def q81_2f : List (Pen ℚ) := pensOfRat (toRatList v81_2f)
def q81_2g : List (Pen ℚ) := pensOfRat (toRatList v81_2g)
def q81_2h : List (Pen ℚ) := pensOfRat (toRatList v81_2h)
def q81_2i : List (Pen ℚ) := pensOfRat (toRatList v81_2i)

def q78_52      : List (Pen ℚ) := pensOfRat (toRatList v78_52)
def q67_28_up   : List (Pen ℚ) := pensOfRat (toRatList v67_28_up)
def q67_28_down : List (Pen ℚ) := pensOfRat (toRatList v67_28_down)

/-- 全部 26 条判例元数据：`(编号, 首笔方向, 顶点表, 期望输出)`。 -/
abbrev SegRow := Nat × Nat × Option SegTermKind
def allCases : List (String × Dir × List Int × List SegRow) :=
  [("79-上图",         .down, v79_upper,     [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]),
   ("79-下图",         .down, v79_lower,     [(0, 3, some .noGap), (3, 10, none)]),
   ("79-下图改",       .down, v79_lower_mod, [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]),
   ("79-上图去并列甲", .down, v79_upper_nt1, [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]),
   ("79-上图去并列乙", .down, v79_upper_nt2, [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]),
   ("81-1a",           .up,   v81_1a,        [(0, 9, none)]),
   ("81-1b",           .up,   v81_1b,        [(0, 9, none)]),
   ("81-1c",           .up,   v81_1c,        [(0, 9, none)]),
   ("81-1d",           .up,   v81_1d,        [(0, 9, none)]),
   ("81-1e",           .up,   v81_1e,        [(0, 9, none)]),
   ("81-1f",           .up,   v81_1f,        [(0, 9, none)]),
   ("81-1g",           .up,   v81_1g,        [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]),
   ("81-1h",           .up,   v81_1h,        [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]),
   ("81-1i",           .up,   v81_1i,        [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]),
   ("81-2a",           .up,   v81_2a,        [(0, 9, none)]),
   ("81-2b",           .up,   v81_2b,        [(0, 9, none)]),
   ("81-2c",           .up,   v81_2c,        [(0, 9, none)]),
   ("81-2d",           .up,   v81_2d,        [(0, 9, none)]),
   ("81-2e",           .up,   v81_2e,        [(0, 9, none)]),
   ("81-2f",           .up,   v81_2f,        [(0, 9, none)]),
   ("81-2g",           .up,   v81_2g,        [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]),
   ("81-2h",           .up,   v81_2h,        [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]),
   ("81-2i",           .up,   v81_2i,        [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]),
   ("078:52",          .up,   v78_52,        [(0, 9, none)]),
   ("067:28-上",       .up,   v67_28_up,     [(0, 3, some .noGap), (3, 6, none)]),
   ("067:28-下",       .down, v67_28_down,   [(0, 3, some .noGap), (3, 6, none)])]


def cuts (ps : List (Pen ℚ)) := (segmentTrace .main ps 0).map fun s => (s.firstPen,s.firstPen+3+s.more.length,s.endedBy)
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
theorem patchedTable26 : allCases.length = 26 ∧
  (allCases.all fun (_,_,vs,expected) => cuts (pensOfRat (toRatList vs)) == expected) = true := by decide +kernel
set_option pp.universes true
#check @segmentTrace
#check @nextSegment
#check @atTimeSegMin
#check @parseSegments
#check @segmentBase
end FM33.Table2474
