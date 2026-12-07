module

public import Chan.Audit.Literal.OrderAndCenter
public import Chan.Audit.Literal.PenAndSegment
public import Chan.Audit.Literal.SignalsAndLevels

/-!
# #2558 七组十一个字面命题的否定证明

本模块位于未受锁的 `Chan.Audit.Math` 审计道，为 `formalization.yaml` 中七组
（B-2、B-3、B-9、B-23、B-36、B-38、B-42）对应的十一个 `Chan.Audit.Literal`
字面命题提供具名构造见证与否定定理，不触及受锁模块，也不得被受锁模块导入。

各组否定结论的适用范围限定如下：
1. B-2：三个字面命题分别刻画相连三段必有闭交、相连三段不能仅触边、同向上线段相邻向上笔必重合，
   是三件不同的事，各自的否定互不替代，且不否定附加加强价格条件（如 `b2_upTripleNoBreakPriorLow`）
   后的重合结论。
2. B-3：否定的是同一首次离开与回试位置上含等号字面第三类买卖点与触及即震荡的互斥断言，
   不涉及主线严格不触核口径下的第三类事件。
3. B-9：否定的是真实笔序列破坏载体与抽象段载体上经 `b9_standardizeSegLiteral` 独立标准化后的
   折线连通断言，不是主线 `.main` 分段会断链。
4. B-23：否定的是剥离活性前提后的无条件命题，不否定带活性前提后的高一级中枢结论。
5. B-36：否定的是本项目所选因果站稳标准（以首次跌破 `k2.lo` 截断观察窗口）下的闭合命题，
   不构成对原文各种「有效站稳」读法的反驳。
6. B-38：两个否定分别对应含等号字面破坏连续链与允许盘整衔接的同级别分解连续链，
   严格无缺口破坏的正向边界命题 `b38_centerTheorem2ExhaustiveStrictGaplessBoundary` 不在否定之列。
7. B-42：否定的是 `b42_penProofCase1Literal` 与 `b42_penProofCase2Literal` 构成互斥且穷尽划分的
   局部命题，不替同条其他勘误作证。
-/

@[expose] public section

namespace Chan.Audit.Math.LiteralRefutations

open Chan.Audit.Literal

/-! ## B-2：答疑相连三段与同向上线段相邻向上笔的三个字面命题 -/

/-- B-2 第一见证段 A：向上折线段 `10 -> 20`，区间 `[10, 20]`。 -/
def b2OverlapSegA : DirectedSeg :=
  { dir := .up, startPrice := 10, endPrice := 20, lo := 10, hi := 20 }

/-- B-2 第一见证段 B：向下折线段 `20 -> 0`，区间 `[0, 20]`。 -/
def b2OverlapSegB : DirectedSeg :=
  { dir := .down, startPrice := 20, endPrice := 0, lo := 0, hi := 20 }

/-- B-2 第一见证段 C：向上折线段 `0 -> 5`，区间 `[0, 5]`。 -/
def b2OverlapSegC : DirectedSeg :=
  { dir := .up, startPrice := 0, endPrice := 5, lo := 0, hi := 5 }

/-- 否定字面命题 `Chan.Audit.Literal.b2_reply019ConnectedThreeAlwaysOverlapLiteral`（台账组 B-2）。
见证数据为三段相连交替折线 `b2OverlapSegA = (up, 10 -> 20, [10, 20])`、
`b2OverlapSegB = (down, 20 -> 0, [0, 20])` 与 `b2OverlapSegC = (up, 0 -> 5, [0, 5])`。
该见证满足前提 `b2_connectedAltTriple`，但违反结论 `b2_tripleCommonOverlap`
（`max 10 0 0 = 10 > 5 = min 20 20 5`，首尾两段闭区间不相交）。
适用范围：该字面形式化在此见证上不成立；本定理针对「相连交替三段必有闭交」，
与 B-2 另外两个命题（不能仅触边、同段相邻向上笔必重合）是不同的事，各自否定互不替代。 -/
theorem refute_b2_reply019ConnectedThreeAlwaysOverlapLiteral :
    ¬ b2_reply019ConnectedThreeAlwaysOverlapLiteral := by
  intro h
  have hpre : b2_connectedAltTriple b2OverlapSegA b2OverlapSegB b2OverlapSegC := by decide
  have hconcl :
      b2_tripleCommonOverlap b2OverlapSegA.toRange b2OverlapSegB.toRange b2OverlapSegC.toRange :=
    h b2OverlapSegA b2OverlapSegB b2OverlapSegC hpre
  exact absurd hconcl (by decide)

/-- B-2 第二见证段 C：向上折线段 `0 -> 10`，区间 `[0, 10]`，与 `b2OverlapSegA` 仅在单点 `10` 相触。 -/
def b2StrictSegC : DirectedSeg :=
  { dir := .up, startPrice := 0, endPrice := 10, lo := 0, hi := 10 }

/-- 否定字面命题 `Chan.Audit.Literal.b2_reply019NoBoundaryOnlyOverlapLiteral`（台账组 B-2）。
见证数据为三段相连交替折线 `b2OverlapSegA = (up, 10 -> 20, [10, 20])`、
`b2OverlapSegB = (down, 20 -> 0, [0, 20])` 与 `b2StrictSegC = (up, 0 -> 10, [0, 10])`。
该见证满足前提 `b2_connectedAltTriple`（且三段闭交为单点 `[10, 10]`），
但违反严格正宽度交集结论 `b2_tripleStrictOverlap`（`10 < 10` 不成立）。
适用范围：该字面形式化在此见证上不成立；本定理针对「相连交替三段不能仅在边界单点重叠」，
与 B-2 另外两个命题（三段必有闭交、同段相邻向上笔必重合）是不同的事，各自否定互不替代。 -/
theorem refute_b2_reply019NoBoundaryOnlyOverlapLiteral :
    ¬ b2_reply019NoBoundaryOnlyOverlapLiteral := by
  intro h
  have hpre : b2_connectedAltTriple b2OverlapSegA b2OverlapSegB b2StrictSegC := by decide
  have hconcl :
      b2_tripleStrictOverlap b2OverlapSegA.toRange b2OverlapSegB.toRange b2StrictSegC.toRange :=
    h b2OverlapSegA b2OverlapSegB b2StrictSegC hpre
  exact absurd hconcl (by decide)

/-- B-2 第三见证笔序列：`0 -> 10 -> 4 -> 12 -> 1 -> 3 -> 2 -> 15`（共 7 笔，构成同一条未被破坏的向上线段）。 -/
def b2Lesson67Strokes : List PenStroke :=
  [ { startPrice := 0, endPrice := 10 }
  , { startPrice := 10, endPrice := 4 }
  , { startPrice := 4, endPrice := 12 }
  , { startPrice := 12, endPrice := 1 }
  , { startPrice := 1, endPrice := 3 }
  , { startPrice := 3, endPrice := 2 }
  , { startPrice := 2, endPrice := 15 }
  ]

/-- 否定字面命题 `Chan.Audit.Literal.b2_lesson67SameUpSegAlwaysOverlapsLiteral`（台账组 B-2）。
见证数据为 7 笔序列 `b2Lesson67Strokes`（`0 -> 10 -> 4 -> 12 -> 1 -> 3 -> 2 -> 15`），
取 `segLen = 7`、`k = 1`。
该见证满足前提 `b2_lesson67SameUpSegAdjacentPair b2Lesson67Strokes 7 1`
（合法交替向上线段、长度 7 之前未发生破坏截断，且索引 2 与 4 处存在相邻向上笔 `4 -> 12` 与 `1 -> 3`），
但违反结论（`max 4 1 = 4 ≤ 3 = min 12 3` 不成立，两向上笔闭区间严格分离）。
适用范围：该字面形式化在此见证上不成立；本定理针对「同向上线段相邻向上笔必重合」，
与 B-2 另外两个命题（三段必有闭交、不能仅触边）是不同的事，各自否定互不替代，
也不否定附加充分价格条件 `b2_upTripleNoBreakPriorLow` 后的重合结论。 -/
theorem refute_b2_lesson67SameUpSegAlwaysOverlapsLiteral :
    ¬ b2_lesson67SameUpSegAlwaysOverlapsLiteral := by
  intro h
  have hpre : b2_lesson67SameUpSegAdjacentPair b2Lesson67Strokes 7 1 := by decide
  have hconcl := h b2Lesson67Strokes 7 1 hpre
  dsimp [b2Lesson67Strokes, nthStrokeOpt, penStrokeLo, penStrokeHi, intMax, intMin] at hconcl
  exact absurd hconcl (by decide)

/-! ## B-3：含等号字面第三类买卖点与中枢震荡互斥性命题 -/

/-- B-3 见证中枢核：`[10, 20]`。 -/
def b3CoreZ : CenterCore :=
  { zd := 10, zg := 20 }

/-- B-3 见证段列：先向上离开 `15 -> 30`，随后首次向下回试 `30 -> 20` 恰触及 `ZG = 20`。 -/
def b3Segs : List DirectedSeg :=
  [ { dir := .up, startPrice := 15, endPrice := 30, lo := 15, hi := 30 }
  , { dir := .down, startPrice := 30, endPrice := 20, lo := 20, hi := 30 }
  ]

/-- 否定字面命题 `Chan.Audit.Literal.b3_literalThirdDisjointFromOscillation`（台账组 B-3）。
见证数据为中枢核 `b3CoreZ = [10, 20]`、段列 `b3Segs = [(up, 15 -> 30), (down, 30 -> 20)]` 与下标 `i = 0`。
该见证满足首次离开回试与含等号字面第三类买点前提 `b3_thirdBuyAtLiteral b3CoreZ b3Segs 0`
（离开段起于核内且终价 `30 > 20`，紧接回试段低点 `20 ≥ 20`），
同时该回试段满足 `b3_touchesCenterOscillation b3CoreZ { dir := .down, startPrice := 30, endPrice := 20, lo := 20, hi := 30 }`，
违反结论 `¬ b3_touchesCenterOscillation`。
适用范围：该字面形式化在此见证上不成立；本定理否定的是同一首次离开与回试位置上含等号字面第三类买卖点
与触及即震荡的互斥性，不涉及主线严格不触核定义下的第三类事件。 -/
theorem refute_b3_literalThirdDisjointFromOscillation :
    ¬ b3_literalThirdDisjointFromOscillation := by
  intro h
  have hstep := (h b3CoreZ b3Segs 0).1
  have hbuy : b3_thirdBuyAtLiteral b3CoreZ b3Segs 0 := by decide
  have hosc :
      b3_touchesCenterOscillation b3CoreZ
        { dir := .down, startPrice := 30, endPrice := 20, lo := 20, hi := 30 } := by
    decide
  exact hstep hbuy hosc

/-! ## B-9：两种标准化载体上的折线连通命题 -/

/-- B-9 笔序列载体见证前段（向上线段）：`0 -> 15 -> 10 -> 16`，高点为 `16`。 -/
def b9StrokesSeg1 : List PenStroke :=
  [ { startPrice := 0, endPrice := 15 }
  , { startPrice := 15, endPrice := 10 }
  , { startPrice := 10, endPrice := 16 }
  ]

/-- B-9 笔序列载体见证后段（向下线段）：`16 -> 8 -> 20 -> 6`，起点 `16` 低于段内高点 `20`。 -/
def b9StrokesSeg2 : List PenStroke :=
  [ { startPrice := 16, endPrice := 8 }
  , { startPrice := 8, endPrice := 20 }
  , { startPrice := 20, endPrice := 6 }
  ]

/-- 否定字面命题 `Chan.Audit.Literal.b9_standardizedStrokeSegsAlwaysConnectedLiteral`（台账组 B-9）。
见证数据为方向 `d1 = .up`、前上段笔序列 `b9StrokesSeg1`（`0 -> 15 -> 10 -> 16`）、
后下段笔序列 `b9StrokesSeg2`（`16 -> 8 -> 20 -> 6`）与空确认尾 `confirmTail = []`。
该见证满足前提 `b9_adjacentDestroyedSegPair .up b9StrokesSeg1 b9StrokesSeg2 []`
（两段各自合法且内部无提前破坏，且后段确认破坏前段），但经 `b9_standardizeSegLiteral`
独立标准化后，前段终点为 `16`、后段起点为 `20`，违反相等结论 `16 = 20`。
适用范围：该字面形式化在此见证上不成立；本定理否定的是真实笔序列破坏载体上独立标准化后的折线连通断言，
不表示主线 `.main` 分段会断链。 -/
theorem refute_b9_standardizedStrokeSegsAlwaysConnectedLiteral :
    ¬ b9_standardizedStrokeSegsAlwaysConnectedLiteral := by
  intro h
  have hpre : b9_adjacentDestroyedSegPair .up b9StrokesSeg1 b9StrokesSeg2 [] := by decide
  have hconcl := h .up b9StrokesSeg1 b9StrokesSeg2 [] hpre
  change (16 : Int) = 20 at hconcl
  exact absurd hconcl (by decide)

/-- B-9 抽象段载体见证前段：向上段 `0 -> 16`，区间 `[0, 16]`。 -/
def b9AbstractSeg1 : DirectedSeg :=
  { dir := .up, startPrice := 0, endPrice := 16, lo := 0, hi := 16 }

/-- B-9 抽象段载体见证后段：向下段 `16 -> 6`，区间 `[6, 20]`。 -/
def b9AbstractSeg2 : DirectedSeg :=
  { dir := .down, startPrice := 16, endPrice := 6, lo := 6, hi := 20 }

/-- 否定字面命题 `Chan.Audit.Literal.b9_standardizedAlwaysConnectedLiteral`（台账组 B-9）。
见证数据为抽象相邻段 `b9AbstractSeg1 = (up, 0 -> 16, [0, 16])` 与
`b9AbstractSeg2 = (down, 16 -> 6, [6, 20])`。
该见证满足前提 `b9_adjacentValidConnectedSegs b9AbstractSeg1 b9AbstractSeg2`
（两段各自合法、方向相反、原连接端同为 `16`），但经 `b9_standardizeSegLiteral`
独立标准化后，前段终点为 `16`、后段起点为 `20`，违反连通结论。
适用范围：该字面形式化在此见证上不成立；本定理否定的是抽象段载体上独立标准化后的折线连通断言，
与笔序列载体命题分开立证，且不表示主线 `.main` 分段会断链。 -/
theorem refute_b9_standardizedAlwaysConnectedLiteral :
    ¬ b9_standardizedAlwaysConnectedLiteral := by
  intro h
  have hpre : b9_adjacentValidConnectedSegs b9AbstractSeg1 b9AbstractSeg2 := by decide
  have hconcl := h b9AbstractSeg1 b9AbstractSeg2 hpre
  exact absurd hconcl (by decide)

/-! ## B-23：不带活性前提的无条件高一级中枢命题 -/

/-- B-23 见证已完成的同级别向上走势 `t1`：区间 `[0, 10]`。 -/
def b23T1 : CompletedWave :=
  { isUp := true, lo := 0, hi := 10 }

/-- B-23 见证第 `n` 个同级中枢的基准价位 `-10 * (n + 1)`，随 `n` 严格递增而向下阶梯平移。 -/
def b23Base (n : Nat) : Int :=
  -10 * Int.ofNat (n + 1)

/-- B-23 见证第 `n` 个同级回升型三段中枢：
三段为上 `[base - 5, base - 1]`、下 `[base - 4, base - 1]`、上 `[base - 4, base - 2]`，
波动区间 `[dd, gg] = [base - 5, base - 1]`，核区间 `[zd, zg] = [base - 4, base - 2]`。 -/
def b23CenterAt (n : Nat) : B23CenterWitness :=
  { s1 := { isUp := true, lo := b23Base n - 5, hi := b23Base n - 1 }
    s2 := { isUp := false, lo := b23Base n - 4, hi := b23Base n - 1 }
    s3 := { isUp := true, lo := b23Base n - 4, hi := b23Base n - 2 } }

/-- B-23 见证初始向下连接段：无缺口次级别向下走势 `[-15, 10]`，衔接 `t1` 顶部 `10` 与首中枢入口 `-15`。 -/
def b23BInit : B23Connector :=
  .subWave { isUp := false, lo := -15, hi := 10 }

/-- B-23 见证中枢间向下连接段：无缺口次级别向下走势 `[base (n + 1) - 5, base n - 2]`，
衔接第 `n` 枢出口与第 `n + 1` 枢入口。 -/
def b23LinkAt (n : Nat) : B23Connector :=
  .subWave { isUp := false, lo := b23Base (n + 1) - 5, hi := b23Base n - 2 }

/-- 否定字面命题 `Chan.Audit.Literal.b23_unconditionalHigherCenterWithoutLivenessLiteral`（台账组 B-23）。
见证数据为 `b23T1 = (up, [0, 10])`、无缺口初始连接 `b23BInit = subWave (down, [-15, 10])`、
阶梯下移的无穷同级中枢列 `b23CenterAt n`（`[dd, gg] = [-10(n+1) - 5, -10(n+1) - 1]`）
与无缺口连接列 `b23LinkAt n`。
该见证满足前提 `b23_validPostCompletedDownTrendTrace b23T1 b23BInit b23CenterAt b23LinkAt`
（`t1` 合法向上、每枢满足三段成枢与首尾衔接、每步由无缺口向下连接段衔接且入口与首段高点均低于前枢 `zd`），
但违反结论：首中枢 `gg = -11 < 0 = t1.lo` 不与 `t1` 相交，且任意相邻两枢满足
`(b23CenterAt (n + 1)).gg = b23Base n - 11 < b23Base n - 5 = (b23CenterAt n).dd`，不满足 `b23_hasOverlappingCenterPair`。
适用范围：该字面形式化在此见证上不成立；本定理否定的是不带活性前提的无条件命题，
不否定引入活性前提（后续反向趋势终结）后的高一级中枢结论。 -/
theorem refute_b23_unconditionalHigherCenterWithoutLivenessLiteral :
    ¬ b23_unconditionalHigherCenterWithoutLivenessLiteral := by
  intro h
  have hpre : b23_validPostCompletedDownTrendTrace b23T1 b23BInit b23CenterAt b23LinkAt := by
    refine ⟨rfl, by decide, by decide, by decide, ?_⟩
    intro n
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [b23_validUpCenterWitness, b23_validAltWaveSeqBool, b23_adjacentWavesConnect,
        b23_tripleOverlapsBool, waveMax3, waveMin3, b23CenterAt, b23Base]
    · simp [b23_validDownConnector, B23CenterWitness.exitPrice, B23CenterWitness.entryPrice,
        b23CenterAt, b23LinkAt, b23Base]
      omega
    · simp [B23CenterWitness.entryPrice, B23CenterWitness.zd, b23CenterAt, b23Base]
      omega
    · simp [B23CenterWitness.zd, b23CenterAt, b23Base]
      omega
  have hconcl := h b23T1 b23BInit b23CenterAt b23LinkAt hpre
  rcases hconcl with ⟨h0, _⟩ | ⟨n, hdd, _⟩
  · simp [b23T1, B23CenterWitness.gg, b23CenterAt, b23Base] at h0
  · simp [B23CenterWitness.dd, B23CenterWitness.gg, b23CenterAt, b23Base] at hdd
    omega

/-! ## B-36：项目所选因果站稳标准下破底前成笔命题 -/

/-- B-36 见证底分型第一根 K 线 `[10, 20]`。 -/
def b36K1 : KBar :=
  { lo := 10, hi := 20 }

/-- B-36 见证底分型中间 K 线 `[5, 15]`（底分型最低点为 `5`）。 -/
def b36K2 : KBar :=
  { lo := 5, hi := 15 }

/-- B-36 见证底分型第三根 K 线 `[8, 18]`（底分型上边沿为 `20`）。 -/
def b36K3 : KBar :=
  { lo := 8, hi := 18 }

/-- B-36 见证站稳确认段：`[{ lo := 21, hi := 30 }]`，满足项目站稳标准 `lo = 21 > 20`。 -/
def b36ConfirmBars : List KBar :=
  [{ lo := 21, hi := 30 }]

/-- B-36 见证后续破底段：`[{ lo := 0, hi := 25 }]`，首根即跌破底分型低点 `5`。 -/
def b36FollowUp : List KBar :=
  [{ lo := 0, hi := 25 }]

/-- 否定字面命题 `Chan.Audit.Literal.b36_standAboveEdgeEnsuresPenBeforeFailureLiteral`（台账组 B-36）。
见证数据为底分型 `(b36K1 = [10, 20], b36K2 = [5, 15], b36K3 = [8, 18])`、
确认段 `b36ConfirmBars = [[21, 30]]` 与后续破底段 `b36FollowUp = [[0, 25]]`。
该见证满足前提 `b36_closedPostStandFailureTraceBool b36K1 b36K2 b36K3 b36ConfirmBars b36FollowUp = true`
（三根构成无包含底分型且合并后前三根不变、确认段满足本项目站稳上边沿标准 `lo = 21 > 20` 且未破底、
后续段首次跌破 `k2.lo = 5`），但截断至首次破底后去掉前三根仅余两根 K 线 `[[21, 30], [0, 25]]`，
无法形成与原底分型不共用的顶分型，违反结论 `b6_containsTopFractal (...) = true`。
适用范围：该字面形式化在此见证上不成立；本定理否定的是本项目所选因果站稳标准下的闭合命题，
不构成对原文各种「有效站稳」读法的反驳。 -/
theorem refute_b36_standAboveEdgeEnsuresPenBeforeFailureLiteral :
    ¬ b36_standAboveEdgeEnsuresPenBeforeFailureLiteral := by
  intro h
  have hpre :
      b36_closedPostStandFailureTraceBool b36K1 b36K2 b36K3 b36ConfirmBars b36FollowUp = true := by
    decide
  have hconcl := h b36K1 b36K2 b36K3 b36ConfirmBars b36FollowUp hpre
  exact absurd hconcl (by decide)

/-! ## B-38：中枢中心定理二在两种连续链上的分类穷尽性命题 -/

/-- B-38 第一见证轨迹（含等号字面破坏连续链）：
前枢 `c1`（`dd = 10, zd = 10, zg = 20, gg = 20`）经向上离开段 `10 -> 30` 后，
由后枢首段 `30 -> 20` 触及 `c1.zg = 20` 完成含等号字面第三类买点破坏，
接 `20 -> 25 -> 18` 成后枢 `c2`（`dd = 18, zd = 20, zg = 25, gg = 30`）。 -/
def b38TraceLiteral : B38SequentialCentersTrace :=
  { c1Seg1 := { dir := .down, startPrice := 20, endPrice := 10, lo := 10, hi := 20 }
    c1Seg2 := { dir := .up, startPrice := 10, endPrice := 20, lo := 10, hi := 20 }
    c1Seg3 := { dir := .down, startPrice := 20, endPrice := 10, lo := 10, hi := 20 }
    c1 := { level := 1, startT := 0, endT := 3, dd := 10, zd := 10, zg := 20, gg := 20 }
    bridgeSegs :=
      [ { dir := .up, startPrice := 10, endPrice := 30, lo := 10, hi := 30 } ]
    c2Seg1 := { dir := .down, startPrice := 30, endPrice := 20, lo := 20, hi := 30 }
    c2Seg2 := { dir := .up, startPrice := 20, endPrice := 25, lo := 20, hi := 25 }
    c2Seg3 := { dir := .down, startPrice := 25, endPrice := 18, lo := 18, hi := 25 }
    c2 := { level := 1, startT := 4, endT := 7, dd := 18, zd := 20, zg := 25, gg := 30 } }

/-- 否定字面命题 `Chan.Audit.Literal.b38_centerTheorem2ExhaustiveLiteral`（台账组 B-38）。
见证数据为连续轨迹 `b38TraceLiteral`（前枢 `[dd, zd, zg, gg] = [10, 10, 20, 20]`，
离开段 `10 -> 30`，后枢三段 `30 -> 20 -> 25 -> 18` 得 `[18, 20, 25, 30]`）。
该见证满足前提 `b38_validLiteralDestructionChain b38TraceLiteral`
（连续无缺口链、四指标由同向 `Z` 段重算、满足含等号字面第三类买点破坏 `c2Seg1.lo = 20 ≥ 20 = c1.zg`），
但违反三分支析取结论：下跌分支 `30 < 10` 为假、上涨分支 `18 > 20` 为假、
高级别分支中 `25 < 10` 与 `20 > 20` 均为假（`c2.zd = c1.zg = 20` 落入分支空隙）。
适用范围：该字面形式化在此见证上不成立；本定理针对含等号字面破坏连续链，
严格无缺口破坏的正向边界命题 `b38_centerTheorem2ExhaustiveStrictGaplessBoundary` 不在否定之列。 -/
theorem refute_b38_centerTheorem2ExhaustiveLiteral :
    ¬ b38_centerTheorem2ExhaustiveLiteral := by
  intro h
  have hpre : b38_validLiteralDestructionChain b38TraceLiteral := by decide
  have hconcl := h b38TraceLiteral hpre
  exact absurd hconcl (by decide)

/-- B-38 第二见证轨迹（同级别分解连续链）：
前枢 `c1`（`10 -> 20 -> 10 -> 20`，`[10, 10, 20, 20]`）与后枢 `c2`（`20 -> 10 -> 20 -> 10`，`[10, 10, 20, 20]`）
在空衔接段 `bridgeSegs = []` 下六段直连。 -/
def b38TraceSameLevel : B38SequentialCentersTrace :=
  { c1Seg1 := { dir := .up, startPrice := 10, endPrice := 20, lo := 10, hi := 20 }
    c1Seg2 := { dir := .down, startPrice := 20, endPrice := 10, lo := 10, hi := 20 }
    c1Seg3 := { dir := .up, startPrice := 10, endPrice := 20, lo := 10, hi := 20 }
    c1 := { level := 1, startT := 0, endT := 3, dd := 10, zd := 10, zg := 20, gg := 20 }
    bridgeSegs := []
    c2Seg1 := { dir := .down, startPrice := 20, endPrice := 10, lo := 10, hi := 20 }
    c2Seg2 := { dir := .up, startPrice := 10, endPrice := 20, lo := 10, hi := 20 }
    c2Seg3 := { dir := .down, startPrice := 20, endPrice := 10, lo := 10, hi := 20 }
    c2 := { level := 1, startT := 3, endT := 6, dd := 10, zd := 10, zg := 20, gg := 20 } }

/-- 否定字面命题 `Chan.Audit.Literal.b38_centerTheorem2ExhaustiveSameLevelDecompLiteral`（台账组 B-38）。
见证数据为同级别分解六段直连轨迹 `b38TraceSameLevel`
（前后两中枢指标均为 `dd = 10, zd = 10, zg = 20, gg = 20`，`bridgeSegs = []`）。
该见证满足前提 `b38_validSameLevelDecompChain b38TraceSameLevel`
（连续无缺口链、四指标由同向 `Z` 段重算、衔接段无三段重叠），
但违反三分支析取结论：下跌分支 `20 < 10` 为假、上涨分支 `10 > 20` 为假、
高级别分支中 `20 < 10` 与 `10 > 20` 均为假（两中枢核心区间重合而不落入任一分支）。
适用范围：该字面形式化在此见证上不成立；本定理针对允许盘整衔接的同级别分解连续链，
严格无缺口破坏的正向边界命题 `b38_centerTheorem2ExhaustiveStrictGaplessBoundary` 不在否定之列。 -/
theorem refute_b38_centerTheorem2ExhaustiveSameLevelDecompLiteral :
    ¬ b38_centerTheorem2ExhaustiveSameLevelDecompLiteral := by
  intro h
  have hpre : b38_validSameLevelDecompChain b38TraceSameLevel := by decide
  have hconcl := h b38TraceSameLevel hpre
  exact absurd hconcl (by decide)

/-! ## B-42：笔证明分情形讨论的互斥且穷尽划分命题 -/

/-- 否定字面命题 `Chan.Audit.Literal.b42_penProofCasesPartitionLiteral`（台账组 B-42）。
见证数据为整数对 `(d1, d2) = (0, 1)`（该全称命题无附加前提，任意整数对均在定义域内）。
在 `(0, 1)` 处，情形一 `b42_penProofCase1Literal 0 1`（`0 > 1`）与情形二
`b42_penProofCase2Literal 0 1`（`0 ≥ 1`）均为假，违反穷尽性结论；
（注：在 `(1, 0)` 处两情形又同时为真，同样不满足互斥性。）
适用范围：该字面形式化在此见证上不成立；本定理仅否定这两个情形构成的互斥且穷尽划分命题，
不替 B-42 同条的其他勘误作证。 -/
theorem refute_b42_penProofCasesPartitionLiteral :
    ¬ b42_penProofCasesPartitionLiteral := by
  intro h
  have h01 := (h 0 1).1
  exact absurd h01 (by decide)

end Chan.Audit.Math.LiteralRefutations
