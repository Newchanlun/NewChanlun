module

public import Chan.Defs.Base.Instance

/-!
# 票 #2321 分离路径主干回归与 R-9 内部栈核验（Refs #2557）

本模块收纳票 #2321 独审文件 `Regression.lean`（sha256 `21babe241bfb76ebb2cf1b2900527cf1d0fbcf01de13bdaf75cac2ff5a6ceec1`）
中对应 15 条历史分离定理的全部 16 条主干路径断言（`w1_ok` 至 `w16_ok`，含 `w3_empty`），
以及 `R9Tracking.lean` 中的 `R-9` 内部栈核验定理（`r9_internal_stack_tracking`）。

本模块记录主干现行定义在具体输入上的取值，以及各声明显式量化的性质。具体见证的结论限于列出的输入和条件。不搬入历史 `Fm10dSeparation.lean`。
-/

@[expose] public section

namespace ChanTest.Closeout2321Regressions

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- 将整数区间表转换为合法 `Bar Int` 列表。 -/
def mkBars (rows : List (Int × Int)) : List (Bar Int) :=
  rows.map fun (lo, hi) => ⟨lo, max lo hi, le_max_left _ _⟩

/-- 为每根 `Bar Int` 按位置编号包装为单根 `MergedBar Int`。 -/
def mkSingletonMerged (xs : List (Bar Int)) : List (MergedBar Int) :=
  xs.zipIdx.map fun (b, i) => MergedBar.singleton b i

/-- 对单根区间取序对偶。 -/
def dualBar {P : Type _} [LinearOrder P] (b : Bar P) : Bar (OrderDual P) :=
  ⟨OrderDual.toDual b.hi, OrderDual.toDual b.lo, b.ordered⟩

/-- 段的五元组投影 `(方向, 低点, 高点, 来源首, 来源末)`。 -/
def segView {P : Type _} [LinearOrder P] (s : Seg P) : Dir × P × P × Nat × Nat :=
  (s.dir, s.range.lo, s.range.hi, s.source.first, s.source.last)

/-- 笔的五元组投影 `(方向, 低点, 高点, 来源首, 来源末)`。 -/
def penView (p : Pen Int) : Dir × Int × Int × Nat × Nat :=
  (p.dir, p.range.lo, p.range.hi, p.source.first, p.source.last)

def w1 : List (Bar Int) := mkBars [(10, 20), (12, 18), (11, 19)]
def pointBar (x : Int) : Bar Int := ⟨x, x, le_refl _⟩
def equalTriple : Bar Int := (mkBars [(0, 10)])[0]'(by decide)
def w2b : List (Bar Int) := mkBars [(0, 5), (2, 10), (3, 8)]
def w3 : List (Bar Int) := mkBars [(2, 12), (0, 10), (3, 13), (1, 11)]
def w3Fractals : List (LocalFractal Int) := scanLocalFractals (mkSingletonMerged w3)
def w3f₁ : LocalFractal Int := w3Fractals[0]'(by decide)
def w3f₂ : LocalFractal Int := w3Fractals[1]'(by decide)
def w4 : List (Bar Int) := mkBars [(2, 5), (0, 3), (1, 6), (7, 10), (9, 13), (8, 12)]
def w5a : List (Bar Int) := mkBars [(12, 22), (10, 20), (11, 21), (4, 14), (8, 18), (14, 24), (12, 22)]
def w5aFractals : List (LocalFractal Int) := scanLocalFractals (mkSingletonMerged w5a)
def w5b : List (Bar Int) := mkBars [(12, 22), (10, 20), (12, 22), (11, 23), (8, 28), (10, 30), (8, 28)]

def scanBars {P : Type _} [LinearOrder P] (bs : List (Bar P)) : List (LocalFractal P) :=
  scanLocalFractals (bs.zipIdx.map fun (b, i) => MergedBar.singleton b i)

def w6a : List (Bar Int) := mkBars [(0, 5), (2, 10), (1, 8)]
def w6b : List (Bar Int) :=
  mkBars [(4, 6), (0, 2), (3, 5), (6, 8), (9, 11), (12, 14), (10, 12), (8, 10), (6, 8), (4, 6),
    (8, 10), (12, 14), (16, 18), (20, 22), (18, 20)]
def w6bFractals : List (LocalFractal Int) := scanLocalFractals (mkSingletonMerged w6b)

private local instance instDecidableSublist {α : Type _} [DecidableEq α] (xs ys : List α) :
    Decidable (xs.Sublist ys) :=
  decidable_of_iff (xs.isSublist ys) List.isSublist_iff_sublist

def w7a : List (Bar Int) :=
  mkBars [(2, 12), (0, 10), (1, 11), (2, 12), (1, 11), (0, 10), (1, 11), (2, 12), (3, 13), (4, 14), (3, 13)]
def w7b : List (Bar Int) :=
  mkBars [(18, 19), (19, 20), (16, 18), (14, 16), (12, 14), (10, 12), (15, 18), (23, 25), (20, 22),
    (17, 19), (14, 16), (12, 13), (14, 15)]
def w7c : List (Bar Int) :=
  mkBars [(2, 4), (0, 2), (8, 10), (13, 15), (11, 13), (9, 11), (7, 9), (5, 7), (9, 11), (12, 14),
    (15, 17), (18, 20), (16, 18)]
def w7cFractals : List (LocalFractal Int) := scanLocalFractals (mkSingletonMerged w7c)
def w8a : List (Bar Int) := mkBars [(0, 10), (2, 12)]
def w8b : List (Bar Int) := mkBars [(2, 12), (0, 10), (3, 13), (1, 11), (4, 14), (6, 16)]

def singletonSpan (i : Nat) : Span := ⟨i, i, Nat.le_refl _⟩

def w10Raw : List (Bar Int × Span) :=
  ((mkBars [(10, 20), (5, 15), (12, 14)]).zipIdx).map fun (r, i) => (r, singletonSpan (2 * i + 1))

def w10Std : List (FeatureElem Int) :=
  stdFeatureSeq .up (w10Raw.map fun (r, s) => ⟨r, s⟩)

def pivotCandles (start : Dir) (value : Int) : List (Bar Int) :=
  let wing := pointBar (if start = .up then value + 1 else value - 1)
  [wing, pointBar value, wing]

def syntheticPens (prices : List Int) : List (Pen Int) :=
  let fs := (prices.zipIdx).flatMap fun (x, i) =>
    let bs := (pivotCandles (if i % 2 = 0 then .up else .down) x).zipIdx (4 * i)
    scanFractalsFrom (4 * i) (bs.map fun (b, j) => MergedBar.singleton b j)
  match fs with
  | [] => []
  | f :: rest => connectPivots ⟨f, none, by simp⟩ rest

def w9 : List Int := [0, 10, 5, 20, 10, 18, 12]
def w11 : List Int := [10, 20, 0, 10]
def w12a : List Int := [10, 20, 5, 15, 2]
def w12b : List Int := [0, 15, 10, 30, 20, 30, 19, 25, 21, 28]
def w12c : List Int := [0, 20, 10, 15, 5, 14, 12, 18, 10, 13, 8]
def w13 : List (Bar Int) :=
  ([11, 10, 12, 14, 17, 20, 16, 12, 8, 5, 7, 9, 12, 15, 12, 9, 5, 2, 3] : List Int).map pointBar
def w14 : List (Bar Int) := mkBars [(10, 20), (12, 18), (11, 19), (12, 20), (11, 19), (12, 20)]
def w15 : List (Bar Int) := mkBars [(10, 20), (10, 25), (10, 18)]
def w16aa : List (Tick Int) := [⟨0, 10⟩, ⟨1, 10⟩, ⟨2, 15⟩]
def w16ab : List (Tick Int) := [⟨0, 10⟩, ⟨1, 15⟩, ⟨2, 15⟩, ⟨3, 12⟩]

def segsView (cfg : SegRuleConfig) (xs : List Int) : List (Dir × Int × Int × Nat × Nat) :=
  (parseSegments cfg (syntheticPens xs) 0).items.map segView

/-- 来源票 #2321，历史见证 W1（原历史定理 `sep_klineNormalize_pending`，独审原名 `w1_ok`）。
主干 `klineNormalize` 在初始向上与向下策略下对 `w1` 均输出 2 根合并 K 线。 -/
theorem w1_klineNormalize_lengths :
    (klineNormalize ⟨.up⟩ w1).length = 2 ∧ (klineNormalize ⟨.down⟩ w1).length = 2 := by
  decide

/-- 来源票 #2321，历史见证 W2（原历史定理 `sep_classifyTriple_domain_and_dual`，独审原名 `w2_ok`）。
主干 `classifyTriple` 对全等三根、其序对偶以及混合包含三根 `w2b` 均返回 `none`。 -/
theorem w2_classifyTriple_domain_and_dual :
    classifyTriple equalTriple equalTriple equalTriple = none ∧
    classifyTriple (dualBar equalTriple) (dualBar equalTriple) (dualBar equalTriple) = none ∧
    classifyTriple w2b[0] w2b[1] w2b[2] = none := by
  decide

/-- 来源票 #2321，历史见证 W3（原历史定理 `sep_retainedFractal_shared_bar`，独审原名 `w3_ok`）。
在 `w3` 扫出的前两个局部分型 `w3f₁`、`w3f₂` 上，异性且起点相隔至少 3 的合取不成立。 -/
theorem w3_shared_bar_not_separated :
    ¬ (w3f₁.kind ≠ w3f₂.kind ∧ w3f₁.first + 3 ≤ w3f₂.first) := by
  decide

/-- 来源票 #2321，历史见证 W3 空类型证伪（原历史定理 `sep_retainedFractal_shared_bar`，独审原名 `w3_empty`）。
不存在以 `w3f₁` 为前驱、以 `w3f₂` 为当前分型的 `RetainedFractal Int`。 -/
theorem w3_retainedFractal_empty :
    IsEmpty { r : RetainedFractal Int // r.pivot = w3f₂ ∧ r.previous = some w3f₁ } := by
  constructor
  rintro ⟨r, h, v⟩
  exact w3_shared_bar_not_separated (h ▸ r.separated w3f₁ (by simp [v]))

/-- 来源票 #2321，历史见证 W4（原历史定理 `sep_disjointFractalPenRule_default`，独审原名 `w4_ok`）。
在 `w4` 上，默认修饰 `disjointFractalPenRule`（修饰 `newPenRule`）输出 0 笔，
修饰 `⟨3, 0, false⟩` 时输出 1 笔。 -/
theorem w4_disjointFractalPenRule_default :
    (parsePens disjointFractalPenRule (mkSingletonMerged w4)).length = 0 ∧
    (parsePens (disjointFractalPenRule ⟨3, 0, false⟩) (mkSingletonMerged w4)).length = 1 := by
  decide

/-- 来源票 #2321，历史见证 W5a 与 W5b（原历史定理 `sep_validPenPair_envelope_and_dual`，独审原名 `w5_ok`）。
`W5a` 真实中途下破在 `ValidPenPair oldPenRule` 下为假；
`W5b` 空包络隔离实验的旧真值在融合时已变（早于 SegLand 改写），主干现行定义下原序与对偶均为假且仍保持对称，
此处断言现行取值。 -/
theorem w5_validPenPair_envelope_and_dual :
    ¬ ValidPenPair oldPenRule (mkSingletonMerged w5a) w5aFractals[0] w5aFractals[3] ∧
    ¬ ValidPenPair oldPenRule [] (scanBars w5b)[0] (scanBars w5b)[1] ∧
    ¬ ValidPenPair oldPenRule [] (scanBars (w5b.map dualBar))[0] (scanBars (w5b.map dualBar))[1] := by
  decide

/-- 来源票 #2321，历史见证 W6a 与 W6b（原历史定理 `sep_validPenDecomp_empty_and_skip`，独审原名 `w6_ok`）。
主干 `ValidPenDecomp oldPenRule`（现行 S⁺）拒绝 `w6a` 的空链与 `w6b` 跳过中间两点的链。 -/
theorem w6_validPenDecomp_empty_and_skip :
    ¬ ValidPenDecomp oldPenRule (mkSingletonMerged w6a) [] ∧
    ¬ ValidPenDecomp oldPenRule (mkSingletonMerged w6b) [w6bFractals[0], w6bFractals[3]] := by
  decide

/-- 来源票 #2321，历史见证 W7a（原历史定理 `sep_parsePens_tie_break`，独审原名 `w7a_ok`）。
在 `w7a` 上，`parsePens oldPenRule` 默认（`.preferEarlier`）取 `(.up, 0, 14, 1, 9)`，
`.preferLater` 取 `(.up, 0, 14, 5, 9)`。 -/
theorem w7a_parsePens_tie_break :
    (parsePens oldPenRule (mkSingletonMerged w7a)).map penView = [(.up, 0, 14, 1, 9)] ∧
    (parsePens oldPenRule (mkSingletonMerged w7a) .preferLater).map penView = [(.up, 0, 14, 5, 9)] := by
  decide

/-- 来源票 #2321，历史见证 W7b（原历史定理 `sep_parsePens_contradiction_backtrack`，独审原名 `w7b_ok`）。
在 `w7b` 上，主干 `parsePens oldPenRule` 回溯后取 `(.down, 12, 25, 7, 11)`。 -/
theorem w7b_parsePens_contradiction_backtrack :
    (parsePens oldPenRule (mkSingletonMerged w7b)).map penView = [(.down, 12, 25, 7, 11)] := by
  decide

/-- 来源票 #2321，历史见证 W7c（原历史定理 `sep_parsePens_nonunique_saturated`，独审原名 `w7c_ok`）。
在 `w7c` 上两条不同候选链均满足完整 `ValidPenDecomp oldPenRule`，默认策略实际输出 `[(.up, 0, 20, 1, 11)]`。 -/
theorem w7c_parsePens_nonunique_saturated :
    ValidPenDecomp oldPenRule (mkSingletonMerged w7c) [w7cFractals[0], w7cFractals[3]] ∧
    ValidPenDecomp oldPenRule (mkSingletonMerged w7c) [w7cFractals[1], w7cFractals[2], w7cFractals[3]] ∧
    (parsePens oldPenRule (mkSingletonMerged w7c)).map penView = [(.up, 0, 20, 1, 11)] :=
  ⟨by decide, by decide, by rfl⟩

/-- 来源票 #2321，历史见证 W8a 与 W8b（原历史定理 `sep_penOnlineState_empty_and_sticky`，独审原名 `w8_ok`）。
主干 `penOnlineState oldPenRule` 在 `w8a` 上返回 `none`，在 `w8b` 上返回 `some ⟨.up, .extending⟩`。 -/
theorem w8_penOnlineState_empty_and_sticky :
    penOnlineState oldPenRule (mkSingletonMerged w8a) = none ∧
    penOnlineState oldPenRule (mkSingletonMerged w8b) = some ⟨.up, .extending⟩ := by
  decide

/-- 来源票 #2321，历史见证 W10（原历史定理 `sep_stdFeatureSeq_cascade_inclusion`，独审原名 `w10_ok`）。
主干 `stdFeatureSeq .up` 对 `w10Raw` 级联消包含后仅余单元素，区间 `[12, 20]`、笔跨度 `[1, 5]`。 -/
theorem w10_stdFeatureSeq_cascade_inclusion :
    w10Std = [⟨(mkBars [(12, 20)])[0], ⟨1, 5, by decide⟩⟩] := by
  decide

/-- 来源票 #2321，历史见证 W9、W11、W12a/b/c（原历史定理 `sep_segment_forward_and_parse`，独审原名 `w9_11_12_ok`）。
锁定四种线段配置在 `w9`、`w12a`、`w12b`、`w12c` 上的五元组投影以及 `w11` 拒构段；
本断言仅检查五元组投影，不额外检查 `entry`/`exit` 字段。 -/
theorem w9_11_12_segment_forward_and_parse :
    segsView .main w9 = [(.up, 0, 20, 1, 21)] ∧
    segsView ⟨.anyThreePens, .eachTurningPoint⟩ w9 = [(.up, 0, 20, 1, 13), (.down, 10, 20, 13, 25)] ∧
    segsView ⟨.thirdPenBreaksFirst, .extremeVertex⟩ w12c = [(.up, 0, 20, 1, 37)] ∧
    (segmentOfPens 0 none (syntheticPens w11)).isSome = false ∧
    segsView .main w12a = [(.up, 5, 20, 1, 13)] ∧
    segsView .main w12b = [(.up, 0, 30, 1, 37)] ∧
    segsView .main w12c = [(.up, 0, 20, 1, 37)] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 来源票 #2321，历史见证 W13（原历史定理 `sep_segmentBase_end_to_end`，独审原名 `w13_ok`）。
原始点价序列 `w13` 经 `segmentBase ⟨.up⟩` 端到端构造得 `[(.up, 5, 20, 1, 13)]`。 -/
theorem w13_segmentBase_end_to_end :
    ((segmentBase (P := Int) ⟨.up⟩).build w13).seq.items.map segView = [(.up, 5, 20, 1, 13)] := by
  decide

/-- 来源票 #2321，历史见证 W14 与 W15（原历史定理 `sep_fractalDirect_and_klineOverlap`，独审原名 `w14_15_ok`）。
`fractalDirectBase` 在 `w14` 上初始向上/向下分别得 2 段与 1 段；
`klineOverlapBase` 在 `w15` 上两种初始方向均返回空段列。 -/
theorem w14_15_fractalDirect_and_klineOverlap :
    ((fractalDirectBase (P := Int) ⟨.up⟩).build w14).seq.items.length = 2 ∧
    ((fractalDirectBase (P := Int) ⟨.down⟩).build w14).seq.items.length = 1 ∧
    ((klineOverlapBase (P := Int) ⟨.up⟩).build w15).seq.items = [] ∧
    ((klineOverlapBase (P := Int) ⟨.down⟩).build w15).seq.items = [] := by
  decide

/-- 来源票 #2321，历史见证 W16a 与 W16b（原历史定理 `sep_tickBase_flat_span`，独审原名 `w16_ok`）。
主干 `tickBase` 在 `w16aa` 上得 `[(.up, 10, 15, 0, 2)]`，在 `w16ab` 上得 `[(.up, 10, 15, 0, 2), (.down, 12, 15, 2, 3)]`。 -/
theorem w16_tickBase_flat_span :
    ((tickBase (P := Int)).build ⟨w16aa, by decide⟩).seq.items.map segView = [(.up, 10, 15, 0, 2)] ∧
    ((tickBase (P := Int)).build ⟨w16ab, by decide⟩).seq.items.map segView =
      [(.up, 10, 15, 0, 2), (.down, 12, 15, 2, 3)] := by
  decide

section R9Tracking

/-- `R-9` 内部栈核验所用的 23 根等宽 K 线输入（来自 `R9Tracking.lean`）。 -/
def r9Bars : List (MergedBar Int) :=
  (([28, 16, 8, 24, 0, 16, 0, 8, 12, 20, 8, 4, 8, 4, 16, 4, 20, 0, 16, 20, 8, 16, 24] : List Int).zipIdx).map
    fun (v, i) => MergedBar.singleton ⟨v, v + 3, by omega⟩ i

def r9Rule : PenRule := disjointFractalPenRule ⟨3, 0, false⟩

def r9Fractals : List (LocalFractal Int) := scanLocalFractals r9Bars

def r9Stack (n : Nat) : List (PenPivotCluster Int) :=
  (r9Fractals.take n).foldl (penPivots.stepPivots fun a b => decide (ValidPenPair r9Rule r9Bars a b)) []

/-- 来源票 #2321，留待项 R-9 内部栈核验（`R9Tracking.lean`，独审原名 `R9Tracking.rejected`）。
在 23 根输入 `r9Bars` 上，第 12 号局部分型中心为 17，处理该分型前后在线栈不变（`r9Stack 13 = r9Stack 12`）；
栈内各簇的 `(first 中心, laterRev 中心表)` 为 `[(13, []), (9, []), (4, [6])]`（栈底簇 `first` 在 4、`laterRev` 含 6）；
对第 5 号（中心 9）与第 12 号（中心 17）分型，开启不相交开关的 `r9Rule` 拒绝成笔，关闭开关的 `⟨3, 0, false⟩` 允许成笔。 -/
theorem r9_internal_stack_tracking :
    r9Fractals[12].center = 17 ∧
    r9Stack 13 = r9Stack 12 ∧
    ((r9Stack 12).map fun c => (c.first.1.center, c.laterRev.map (·.1.center))) =
      [(13, []), (9, []), (4, [6])] ∧
    ¬ ValidPenPair r9Rule r9Bars r9Fractals[5] r9Fractals[12] ∧
    ValidPenPair ⟨3, 0, false⟩ r9Bars r9Fractals[5] r9Fractals[12] :=
  ⟨rfl, rfl, rfl, by decide, by decide⟩

end R9Tracking

end ChanTest.Closeout2321Regressions
