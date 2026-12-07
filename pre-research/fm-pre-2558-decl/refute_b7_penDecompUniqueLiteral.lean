module

public import Chan.Audit.Literal.PenAndSegment

/-!
# #2558 仓外否定证明：`Chan.Audit.Literal.b7_penDecompUniqueLiteral`（`077:40`）

本文件用于仓外验证 `Chan.Audit.Literal.b7_penDecompUniqueLiteral` 可被 #2321 裁定 R-7 的
`W7c`（首端不同）与 `F6`（同首端）在主干老笔规则 `Chan.Defs.Base.oldPenRule` 上证伪，
供后续 `audit` 角色 PR 入库参考。
-/

@[expose] public section

namespace Chan.Audit.Math.RefuteB7PenUnique

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Audit.Literal

/-- 由 `(lo, hi)` 列表构造合法原始 K 线列。 -/
def mkBars (rows : List (Int × Int)) : List (Bar Int) :=
  rows.map fun (lo, hi) => ⟨lo, max lo hi, le_max_left _ _⟩

/-- 由基准价序列构造宽度为 3 的原始 K 线列。 -/
def mkZRaw (ss : List Int) : List (Bar Int) :=
  ss.map fun s => ⟨s, s + 3, by omega⟩

/-- #2321 见证 `W7c` 的原始 13 根 K 线列。 -/
def rawW7c : List (Bar Int) :=
  mkBars [(2, 4), (0, 2), (8, 10), (13, 15), (11, 13), (9, 11), (7, 9),
          (5, 7), (9, 11), (12, 14), (15, 17), (18, 20), (16, 18)]

/-- #2321 见证 `W7c` 经主干包含处理后的 13 根合并 K 线列。 -/
def exW7c : List (MergedBar Int) :=
  klineNormalize ⟨.up⟩ rawW7c

/-- #2321 见证 `F6` 的原始 12 根 K 线列。 -/
def rawF6 : List (Bar Int) :=
  mkZRaw [1, 0, 1, 2, 3, 8, 7, 6, 5, 0, 16, 15]

/-- #2321 见证 `F6` 经主干包含处理后的 12 根合并 K 线列。 -/
def exF6 : List (MergedBar Int) :=
  klineNormalize ⟨.up⟩ rawF6

private theorem sublist_of_four_03 {α : Type _} (a b c d : α) :
    [a, d].Sublist [a, b, c, d] :=
  .cons_cons a (.cons b (.cons c (.cons_cons d .slnil)))

private theorem sublist_of_four_123 {α : Type _} (a b c d : α) :
    [b, c, d].Sublist [a, b, c, d] :=
  .cons a (.cons_cons b (.cons_cons c (.cons_cons d .slnil)))

private theorem sublist_of_four_012 {α : Type _} (a b c d : α) :
    [a, b, c].Sublist [a, b, c, d] :=
  .cons_cons a (.cons_cons b (.cons_cons c (.cons d .slnil)))

/-- `exW7c` 满足无包含前提 `IsInclusionFree`。 -/
theorem exW7c_inclusionFree : IsInclusionFree exW7c := by
  simp only [IsInclusionFree, exW7c, rawW7c, mkBars, klineNormalize, klineNormalize.loop,
    hasInclusion, Bar.contains, mergePair, MergedBar.singleton, Span.join, List.map]
  decide

/-- `exF6` 满足无包含前提 `IsInclusionFree`。 -/
theorem exF6_inclusionFree : IsInclusionFree exF6 := by
  simp only [IsInclusionFree, exF6, rawF6, mkZRaw, klineNormalize, klineNormalize.loop,
    hasInclusion, Bar.contains, mergePair, MergedBar.singleton, Span.join, List.map]
  decide

/-- `W7c` 上两条首端不同的候选链均满足 `ValidPenDecomp oldPenRule exW7c` 且不相等。 -/
theorem w7c_two_valid_pen_decomps :
    let fs := scanLocalFractals exW7c
    let c1 := [fs[0]'(by decide), fs[3]'(by decide)]
    let c2 := [fs[1]'(by decide), fs[2]'(by decide), fs[3]'(by decide)]
    c1 ≠ c2 ∧
    ValidPenDecomp oldPenRule exW7c c1 ∧
    ValidPenDecomp oldPenRule exW7c c2 := by
  dsimp only
  have hlen : (scanLocalFractals exW7c).length = 4 := by decide
  have hsub1 : [(scanLocalFractals exW7c)[0]'(by decide),
      (scanLocalFractals exW7c)[3]'(by decide)].Sublist (scanLocalFractals exW7c) := by
    rcases List.length_eq_four.mp hlen with ⟨a, b, c, d, hfs⟩
    simp only [hfs]
    exact sublist_of_four_03 a b c d
  have hsub2 : [(scanLocalFractals exW7c)[1]'(by decide),
      (scanLocalFractals exW7c)[2]'(by decide),
      (scanLocalFractals exW7c)[3]'(by decide)].Sublist (scanLocalFractals exW7c) := by
    rcases List.length_eq_four.mp hlen with ⟨a, b, c, d, hfs⟩
    simp only [hfs]
    exact sublist_of_four_123 a b c d
  refine ⟨by decide, ⟨hsub1, by decide, by decide, by decide, by decide⟩,
    ⟨hsub2, by decide, by decide, by decide, by decide⟩⟩

/-- `F6` 上两条同首端的候选链均满足 `ValidPenDecomp oldPenRule exF6` 且不相等。 -/
theorem f6_sameStart_two_valid_pen_decomps :
    let fs := scanLocalFractals exF6
    let d1 := [fs[0]'(by decide), fs[1]'(by decide), fs[2]'(by decide)]
    let d2 := [fs[0]'(by decide), fs[3]'(by decide)]
    d1 ≠ d2 ∧
    d1.head? = d2.head? ∧
    ValidPenDecomp oldPenRule exF6 d1 ∧
    ValidPenDecomp oldPenRule exF6 d2 := by
  dsimp only
  have hlen : (scanLocalFractals exF6).length = 4 := by decide
  have hsub1 : [(scanLocalFractals exF6)[0]'(by decide),
      (scanLocalFractals exF6)[1]'(by decide),
      (scanLocalFractals exF6)[2]'(by decide)].Sublist (scanLocalFractals exF6) := by
    rcases List.length_eq_four.mp hlen with ⟨a, b, c, d, hfs⟩
    simp only [hfs]
    exact sublist_of_four_012 a b c d
  have hsub2 : [(scanLocalFractals exF6)[0]'(by decide),
      (scanLocalFractals exF6)[3]'(by decide)].Sublist (scanLocalFractals exF6) := by
    rcases List.length_eq_four.mp hlen with ⟨a, b, c, d, hfs⟩
    simp only [hfs]
    exact sublist_of_four_03 a b c d
  refine ⟨by decide, rfl, ⟨hsub1, by decide, by decide, by decide, by decide⟩,
    ⟨hsub2, by decide, by decide, by decide, by decide⟩⟩

/-- 否定字面命题 `Chan.Audit.Literal.b7_penDecompUniqueLiteral`（台账组 B-7）。
见证数据为 #2321 裁定 R-7 的 13 根无包含合并 K 线列 `exW7c` 与主干老笔规则 `oldPenRule`，
两条不同候选链各自满足 `ValidPenDecomp oldPenRule exW7c`；同首端不唯一见证见
`f6_sameStart_two_valid_pen_decomps`。
适用范围：否定的是未附加相邻局部分型两两成笔前提的声明式全称命题；
不否定固定解析函数 `parsePens` 的确定性，也不否定带相邻分型两两成笔前提的条件唯一性。 -/
theorem refute_b7_penDecompUniqueLiteral :
    ¬ b7_penDecompUniqueLiteral := by
  intro h
  rcases w7c_two_valid_pen_decomps with ⟨hne, h1, h2⟩
  exact hne (h oldPenRule exW7c _ _ exW7c_inclusionFree h1 h2)

/-- 以同首端见证 `F6` 独立推出 `¬ b7_penDecompUniqueLiteral`。 -/
theorem refute_b7_penDecompUniqueLiteral_by_f6 :
    ¬ b7_penDecompUniqueLiteral := by
  intro h
  rcases f6_sameStart_two_valid_pen_decomps with ⟨hne, _, h1, h2⟩
  exact hne (h oldPenRule exF6 _ _ exF6_inclusionFree h1 h2)

end Chan.Audit.Math.RefuteB7PenUnique
