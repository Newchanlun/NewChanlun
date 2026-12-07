module

public import Chan.Audit.Literal.MainlinePen

/-!
# #2558 两条主干笔定义相关字面命题的否定证明（B-7）

本模块位于未受锁的 `Chan.Audit.Math` 审计道，为 `Chan.Audit.Literal.MainlinePen` 中的两条
B-7 字面命题（`Chan.Audit.Literal.b7_penDecompUniqueLiteral` 与
`Chan.Audit.Literal.b7_penOnlineStateAlwaysSomeLiteral`）提供具名构造见证与否定定理，
不触及受锁模块，也不得被受锁模块导入。

两条命题依赖主干笔定义模块 `Chan.Defs.Base.Pen`，而 `Chan.Audit.Math.LiteralRefutations`
所导入的字面模块均不依赖主线模块，因此二者分开放置，不使原有十一条否定增加主线依赖。

两条否定结论的适用范围限定如下：
1. `Chan.Audit.Literal.b7_penDecompUniqueLiteral`（`077:40`，引文见该命题文档串）：
   否定的是「在无包含合并 K 线列上、不附加相邻局部分型两两成笔等额外前提时，相对主干声明式合法笔分解谓词
   `Chan.Defs.Base.ValidPenDecomp` 至多存在一条合法笔分解」这一字面读法，而不是断言原文表述有误。
   本否定不否定固定解析函数 `Chan.Defs.Base.parsePens` 在给定规则与破平策略下的确定性，
   也不与 #2560 所证的带前提唯一性（无包含、相邻局部分型均能成笔）相矛盾，
   后者是另一条带前提的命题。
2. `Chan.Audit.Literal.b7_penOnlineStateAlwaysSomeLiteral`（`091:28`，引文见该命题文档串）：
   否定的是「非空无包含历史上任何当下都已落在某一笔中，即 `Chan.Defs.Base.penOnlineState`
   必返回 `some`」这一字面读法，而不是断言原文表述有误。在首个局部分型出现之前不存在保留分型，
   主干 `Chan.Defs.Base.penOnlineState` 显式返回 `none`。正向见证
   `Chan.Audit.Math.MainlinePenRefutations.exW8c_penOnlineState_some`
   给出另一份非空无包含历史：在同一规则和破平策略下，它已有保留分型，返回向上延伸状态。

由于审计道不得导入测试道，本模块内重新定义了 #2321 的四份见证数据（`W7c`、`F6`、`W8a`、`W8c`），
各定义文档串均写明其与主干 `ChanTest` 已有声明的对应关系。
-/

@[expose] public section

namespace Chan.Audit.Math.MainlinePenRefutations

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Audit.Literal

/-! ## 公共构造辅助 -/

/-- 由 `(lo, hi)` 列表构造合法原始 K 线列 `List (Chan.Defs.Order.Bar Int)`；
当每项满足 `lo ≤ hi` 时，区间即为 `[lo, hi]`。 -/
def mkBars (rows : List (Int × Int)) : List (Bar Int) :=
  rows.map fun (lo, hi) => ⟨lo, max lo hi, le_max_left _ _⟩

/-- 由基准价序列构造宽度为 `3` 的原始 K 线列 `List (Chan.Defs.Order.Bar Int)`，
每项为 `[s, s + 3]`。 -/
def mkZRaw (ss : List Int) : List (Bar Int) :=
  ss.map fun s => ⟨s, s + 3, by omega⟩

/-! ## B-7（`077:40`）：`Chan.Audit.Literal.b7_penDecompUniqueLiteral` 的否定 -/

/-- #2321 见证 `W7c` 的原始 13 根 K 线列。
与主干测试模块中的 `ChanTest.Fm10dBaseRegressions.w7c` 及
`ChanTest.Closeout2321Regressions.w7c` 是同一份原始 K 线数据。 -/
def rawW7c : List (Bar Int) :=
  mkBars [(2, 4), (0, 2), (8, 10), (13, 15), (11, 13), (9, 11), (7, 9),
          (5, 7), (9, 11), (12, 14), (15, 17), (18, 20), (16, 18)]

/-- #2321 见证 `W7c` 经主干包含处理 `Chan.Defs.Base.klineNormalize`（初始方向
`Chan.Defs.Alt.Dir.up`）后的 13 根无包含合并 K 线列。 -/
def exW7c : List (MergedBar Int) :=
  klineNormalize ⟨.up⟩ rawW7c

/-- #2321 见证 `F6` 的原始 12 根 K 线列（由 `Chan.Audit.Math.MainlinePenRefutations.mkZRaw`
生成，每根宽度为 `3`）。与主干测试模块中的 `ChanTest.Fm10dBaseRegressionsB.f6`
是同一份原始 K 线数据。 -/
def rawF6 : List (Bar Int) :=
  mkZRaw [1, 0, 1, 2, 3, 8, 7, 6, 5, 0, 16, 15]

/-- #2321 见证 `F6` 经主干包含处理 `Chan.Defs.Base.klineNormalize`（初始方向
`Chan.Defs.Alt.Dir.up`）后的 12 根无包含合并 K 线列。 -/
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

/-- `Chan.Audit.Math.MainlinePenRefutations.exW7c` 满足无包含前提
`Chan.Defs.Base.IsInclusionFree`。 -/
theorem exW7c_inclusionFree : IsInclusionFree exW7c := by
  simp only [IsInclusionFree, exW7c, rawW7c, mkBars, klineNormalize, klineNormalize.loop,
    hasInclusion, Bar.contains, mergePair, MergedBar.singleton, Span.join, List.map]
  decide

/-- `Chan.Audit.Math.MainlinePenRefutations.exF6` 满足无包含前提
`Chan.Defs.Base.IsInclusionFree`。 -/
theorem exF6_inclusionFree : IsInclusionFree exF6 := by
  simp only [IsInclusionFree, exF6, rawF6, mkZRaw, klineNormalize, klineNormalize.loop,
    hasInclusion, Bar.contains, mergePair, MergedBar.singleton, Span.join, List.map]
  decide

/-- `W7c`（`Chan.Audit.Math.MainlinePenRefutations.exW7c`）上经
`Chan.Defs.Base.scanLocalFractals` 扫出 4 个局部分型（中心下标依次为 `1, 3, 7, 11`），
首端不同的两条候选链（分别取下标 `[0, 3]` 与 `[1, 2, 3]`，对应中心 `[1, 11]` 与 `[3, 7, 11]`）
均满足 `Chan.Defs.Base.ValidPenDecomp Chan.Defs.Base.oldPenRule` 且不相等。 -/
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

/-- `F6`（`Chan.Audit.Math.MainlinePenRefutations.exF6`）上经
`Chan.Defs.Base.scanLocalFractals` 扫出 4 个局部分型（中心下标依次为 `1, 5, 9, 10`），
同首端的两条候选链（分别取下标 `[0, 1, 2]` 与 `[0, 3]`，对应中心 `[1, 5, 9]` 与 `[1, 10]`）
均满足 `Chan.Defs.Base.ValidPenDecomp Chan.Defs.Base.oldPenRule`、具有相同首端且不相等。 -/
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

/-- 否定字面命题 `Chan.Audit.Literal.b7_penDecompUniqueLiteral`（台账组 B-7，`077:40`，
引文见 `Chan.Audit.Literal.b7_penDecompUniqueLiteral` 文档串）。
见证数据为 #2321 裁定 R-7 的 13 根无包含合并 K 线列 `Chan.Audit.Math.MainlinePenRefutations.exW7c`
与主干老笔规则 `Chan.Defs.Base.oldPenRule`；该见证满足前提
`Chan.Defs.Base.IsInclusionFree`，且存在两条首端不同的候选链各自满足
`Chan.Defs.Base.ValidPenDecomp`（见
`Chan.Audit.Math.MainlinePenRefutations.w7c_two_valid_pen_decomps`）。
同首端不唯一的补充见证见 `Chan.Audit.Math.MainlinePenRefutations.f6_sameStart_two_valid_pen_decomps`
与 `Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral_by_f6`。
适用范围：否定的是相对主干 `Chan.Defs.Base.ValidPenDecomp` 的未附加额外前提字面读法，
不表示原文表述有误，不否定固定解析函数 `Chan.Defs.Base.parsePens` 的确定性，
也不与 #2560 所证的带前提唯一性（无包含且相邻局部分型均能成笔）相矛盾。 -/
theorem refute_b7_penDecompUniqueLiteral :
    ¬ Chan.Audit.Literal.b7_penDecompUniqueLiteral := by
  intro h
  rcases w7c_two_valid_pen_decomps with ⟨hne, h1, h2⟩
  exact hne (h oldPenRule exW7c _ _ exW7c_inclusionFree h1 h2)

/-- 以同首端见证 `F6`（`Chan.Audit.Math.MainlinePenRefutations.exF6`）独立推出
`¬ Chan.Audit.Literal.b7_penDecompUniqueLiteral`（台账组 B-7，`077:40`）。
该补充见证说明 `Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral`
的不唯一性不依赖「两条分解首端不同」这一情形，即使固定相同首端仍可存在两条不同的合法笔分解。
适用范围同 `Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral`。 -/
theorem refute_b7_penDecompUniqueLiteral_by_f6 :
    ¬ Chan.Audit.Literal.b7_penDecompUniqueLiteral := by
  intro h
  rcases f6_sameStart_two_valid_pen_decomps with ⟨hne, _, h1, h2⟩
  exact hne (h oldPenRule exF6 _ _ exF6_inclusionFree h1 h2)

/-! ## B-7（`091:28`）：`Chan.Audit.Literal.b7_penOnlineStateAlwaysSomeLiteral` 的否定 -/

/-- #2321 见证 `W8a` 的原始两根上升 K 线列 `[(0, 10), (2, 12)]`。
与主干测试模块中的 `ChanTest.Fm10dBaseRegressions.w8a` 及
`ChanTest.Closeout2321Regressions.w8a` 是同一份原始 K 线数据。 -/
def rawW8a : List (Bar Int) :=
  mkBars [(0, 10), (2, 12)]

/-- #2321 见证 `W8a` 经主干包含处理 `Chan.Defs.Base.klineNormalize`（初始方向
`Chan.Defs.Alt.Dir.up`）后的两根无包含上升合并 K 线列。 -/
def exW8a : List (MergedBar Int) :=
  klineNormalize ⟨.up⟩ rawW8a

/-- #2321 见证 `W8c` 的原始四根 K 线列 `[(0, 10), (2, 12), (1, 11), (3, 13)]`，
用于构造 `Chan.Defs.Base.penOnlineState` 返回 `some` 的正向见证。
与主干测试模块中的 `ChanTest.Fm10dBaseRegressionsB.w8c` 是同一份原始 K 线数据。 -/
def rawW8c : List (Bar Int) :=
  mkBars [(0, 10), (2, 12), (1, 11), (3, 13)]

/-- #2321 见证 `W8c` 经主干包含处理 `Chan.Defs.Base.klineNormalize`（初始方向
`Chan.Defs.Alt.Dir.up`）后的四根无包含合并 K 线列。 -/
def exW8c : List (MergedBar Int) :=
  klineNormalize ⟨.up⟩ rawW8c

/-- `Chan.Audit.Math.MainlinePenRefutations.exW8a` 满足无包含前提
`Chan.Defs.Base.IsInclusionFree`。 -/
theorem exW8a_inclusionFree : IsInclusionFree exW8a := by
  simp only [IsInclusionFree, exW8a, rawW8a, mkBars, klineNormalize, klineNormalize.loop,
    hasInclusion, Bar.contains, mergePair, MergedBar.singleton, Span.join, List.map]
  decide

/-- `Chan.Audit.Math.MainlinePenRefutations.exW8a` 非空（长度为 `2`）。 -/
theorem exW8a_nonempty : exW8a ≠ [] := by
  decide

/-- `Chan.Audit.Math.MainlinePenRefutations.exW8a` 在 `Chan.Defs.Base.oldPenRule` 与
`Chan.Defs.Base.PenTiePolicy.preferEarlier` 下尚未出现局部分型，
主干 `Chan.Defs.Base.penOnlineState` 显式返回 `none`。 -/
theorem exW8a_penOnlineState_none :
    penOnlineState oldPenRule exW8a .preferEarlier = none := by
  decide

/-- `Chan.Audit.Literal.b7_penOnlineStateAlwaysSomeLiteral` 的正向补充见证（台账组 B-7，`091:28`）：
四根无包含合并 K 线列 `Chan.Audit.Math.MainlinePenRefutations.exW8c` 满足该字面命题的全部前提
（`Chan.Defs.Base.IsInclusionFree` 且非空），且主干 `Chan.Defs.Base.penOnlineState` 在
`Chan.Defs.Base.oldPenRule` 与 `Chan.Defs.Base.PenTiePolicy.preferEarlier` 下返回
`some ⟨Chan.Defs.Alt.Dir.up, Chan.Defs.Base.PenPhase.extending⟩`。
用途：与 `Chan.Audit.Math.MainlinePenRefutations.exW8a_penOnlineState_none` 对照；同用老笔规则与取早策略，
W8a 无保留分型，返回无状态，W8c 已有保留分型，返回向上延伸状态。 -/
theorem exW8c_penOnlineState_some :
    IsInclusionFree exW8c ∧ exW8c ≠ [] ∧
    penOnlineState oldPenRule exW8c .preferEarlier = some ⟨.up, .extending⟩ := by
  refine ⟨?_, by decide, by decide⟩
  simp only [IsInclusionFree, exW8c, rawW8c, mkBars, klineNormalize, klineNormalize.loop,
    hasInclusion, Bar.contains, mergePair, MergedBar.singleton, Span.join, List.map]
  decide

/-- 否定字面命题 `Chan.Audit.Literal.b7_penOnlineStateAlwaysSomeLiteral`（台账组 B-7，`091:28`，
引文见 `Chan.Audit.Literal.b7_penOnlineStateAlwaysSomeLiteral` 文档串）。
见证数据为 #2321 裁定 R-7 的两根无包含上升合并 K 线列 `Chan.Audit.Math.MainlinePenRefutations.exW8a`
（原始区间 `[(0, 10), (2, 12)]`）。该见证满足前提 `Chan.Defs.Base.IsInclusionFree` 且非空，
但在首个局部分型出现之前不存在保留分型，主干 `Chan.Defs.Base.penOnlineState` 在
`Chan.Defs.Base.oldPenRule` 与 `Chan.Defs.Base.PenTiePolicy.preferEarlier` 下显式返回 `none`，
违反存在确定在线笔状态（`some`）的结论。
适用范围：否定的是「非空无包含历史上任何当下都已落在某一笔中」这一相对主干
`Chan.Defs.Base.penOnlineState` 的字面读法，不表示原文表述有误；首个局部分型出现之前主干显式返回无状态，
出现保留分型后的正向例见 `Chan.Audit.Math.MainlinePenRefutations.exW8c_penOnlineState_some`。 -/
theorem refute_b7_penOnlineStateAlwaysSomeLiteral :
    ¬ Chan.Audit.Literal.b7_penOnlineStateAlwaysSomeLiteral := by
  intro h
  rcases h oldPenRule exW8a .preferEarlier exW8a_inclusionFree exW8a_nonempty with ⟨s, hs⟩
  rw [exW8a_penOnlineState_none] at hs
  cases hs

end Chan.Audit.Math.MainlinePenRefutations
