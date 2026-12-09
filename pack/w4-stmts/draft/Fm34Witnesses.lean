module

public import Chan.Defs.Base.Instance
public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Level.CarryNine
public import Chan.Proofs.CanonicalTowerHistory
public import Chan.Proxy.Macd

/-!
# M14 四种基底实例的反例、边界见证与跨基底级别分离（FM-34，#2709）

本文件给出 `#2709` 待证清单五项对应的具体内核见证（全部证明写完），
包括：`segmentBase` 不满足共端折线 `Zigzag` 的反例、未规范化 `priceRuns` 不满足共端折线的反例、
`klineOverlapBase` 相邻来源跨度重叠的反例、四种基底的空输出与非空交替见证、
四种基底各自套用局部规范塔与奇偶方向读数的具体实例、同源走势跨基底不同 `BaseLevel` 深度见证，
以及主干 `Chan.Proxy.macdSeq` 上的跨周期分离与 `sig = 1` 边界见证。
-/

@[expose] public section

namespace ChanTest.BaseInstanceWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Proxy
open Chan.Proofs.CanonicalTower Chan.Proofs.CanonicalTower.History

/-! ## 公共构造辅助 -/

/-- 将整数价格列表构造为单点区间 K 线列。 -/
def pointBars (ps : List Int) : List (Bar Int) :=
  ps.map fun p => ⟨p, p, le_rfl⟩

/-- 在两个整数价位之间线性插值生成 `steps` 根中间点价。 -/
def interpStep (a b : Int) (steps : Nat) : List Int :=
  if steps == 0 then []
  else (List.range steps).map fun i =>
    a + ((b - a) * (i + 1 : Int)) / (steps : Int)

/-- 由折点列表线性插值生成单点区间 K 线列。 -/
def zigPointBars (pts : List Int) (steps : Nat := 4) : List (Bar Int) :=
  match pts with
  | [] => []
  | p0 :: rest =>
    let rec go (cur : Int) : List Int → List Int
      | [] => []
      | nxt :: tl => interpStep cur nxt steps ++ go nxt tl
    pointBars (p0 :: go p0 rest)

/-- 将按组切分的成交价列表展平为严格增时的 `Tick Int` 列表。 -/
def ticksFromPackets (pkts : List (List Int)) : List (Tick Int) :=
  pkts.flatten.zipIdx.map fun (p, t) => ⟨t, p⟩

/-- 将每组成交价聚合成一根高低区间 K 线。 -/
def barsFromPackets (pkts : List (List Int)) : List (Bar Int) :=
  pkts.filterMap fun
    | [] => none
    | p :: ps => some (hullInterval ⟨p, p, le_rfl⟩ (ps.map fun q => ⟨q, q, le_rfl⟩))

/-- 默认九段进位规则简记。 -/
def fm34CarryDefault : BlockRule.{0} :=
  carryNineRule CarryNineParams.default

/-- 由给定基底与分解塔读出带标签的递归深度级别名。 -/
def levelOfTower {tag : BaseTag} {P : Type} [LinearOrder P]
    {r : BlockRule.{0}} {dir : CoarseDirPolicy}
    (b : BaseInterface tag P) (x : b.Input)
    (t : LevelTower r dir (b.build x).seq) : BaseLevel tag :=
  ⟨t.cuts.length⟩

/-- 粗周期收盘采样（第 `k * m + (k - 1)` 个细周期时刻）。 -/
def coarseCloseSample (k : Nat) (price : Nat → ℚ) : Nat → ℚ :=
  fun m => price (k * m + (k - 1))

/-- 恒零细周期价格路径。 -/
def zeroFinePath : Nat → ℚ := fun _ => 0

/-- 在首根粗周期的前 `k - 1` 个细周期取 `1`、其余取 `0` 的细周期价格路径。 -/
def leadPulseFinePath (k : Nat) : Nat → ℚ :=
  fun t => if t < k - 1 then 1 else 0

/-- 检验段列满足每段 `priceDir? = some dir`、相邻 `exit = entry`、以及是否满足相邻 `zigEnd = zigStart`。 -/
def checkStrictJoinedZig (xs : List (Seg Int)) : Bool × Bool × Bool :=
  (xs.all fun s => decide (s.priceDir? = some s.dir),
   (xs.zip xs.tail).all fun p => decide (p.1.exit = p.2.entry),
   (xs.zip xs.tail).all fun p => decide (p.1.zigEnd = p.2.zigStart))

/-! ## 第 1 项：反例、边界与四种基底非空交替见证 -/

/-- 用于构造 `segmentBase` 违反共端折线 `Zigzag` 的点价折线输入（73 根 K 线）。 -/
def segNotZigzagBars : List (Bar Int) :=
  zigPointBars [10, 0, 50, 20, 100, 40, 80, 30, 110, 20, 60, 10, 40, 0, 30, 10, 50, 20, 70] 4

/-- 反例（第 1 项）：在 `segNotZigzagBars` 上，全部四种 `SegRuleConfig` 配置下的 `segmentBase`
均产出 3 段且满足 `priceDir? = some dir` 与相邻 `exit = entry`，但首两段满足 `zigEnd = 100 ≠ 110 = zigStart`，
证明 `segmentBase` 输出不一般满足共端折线条件 `Zigzag`。 -/
theorem segmentBase_not_zigzag_all_configs :
    let cfgs : List SegRuleConfig :=
      [.main, ⟨.anyThreePens, .eachTurningPoint⟩,
       ⟨.thirdPenBreaksFirst, .extremeVertex⟩, ⟨.anyThreePens, .extremeVertex⟩]
    cfgs.all (fun cfg =>
      let xs := ((segmentBase (P := Int) ⟨.up⟩ oldPenRule 0 cfg).build segNotZigzagBars).seq.items
      decide (xs.length = 3) &&
      decide (checkStrictJoinedZig xs = (true, true, false))) = true := by
  decide +kernel

/-- 未经包含处理的 4 根宽 K 线输入，带原始跨度。 -/
def rawPriceRunsNoNormInput : List (Bar Int × Span) :=
  [(⟨0, 0, by decide⟩, ⟨0, 0, by decide⟩),
   (⟨1, 1, by decide⟩, ⟨1, 1, by decide⟩),
   (⟨0, 0, by decide⟩, ⟨2, 2, by decide⟩),
   (⟨0, 2, by decide⟩, ⟨3, 3, by decide⟩)]

/-- 反例（第 1 项）：若跳过 `klineNormalize` 直接把含包含关系的 4 根 K 线喂给 `priceRuns`，
输出两段的 `zigEnd = 1 ≠ 2 = zigStart`，违反共端折线条件；说明无包含前提对 `klineOverlapBase` 满足 `Zigzag` 不可省略。 -/
theorem raw_priceRuns_without_normalize_not_zigzag :
    let xs := (priceRuns rawPriceRunsNoNormInput).items
    xs.length = 2 ∧ checkStrictJoinedZig xs = (true, false, false) := by
  decide +kernel

/-- 使 `klineOverlapBase` 产生相邻来源跨度重叠的 4 根 K 线输入。 -/
def klineOverlapSpanOverlapBars : List (Bar Int) :=
  [⟨0, 0, by decide⟩, ⟨1, 1, by decide⟩, ⟨0, 1, by decide⟩, ⟨0, 0, by decide⟩]

/-- 反例（第 1 项）：`klineOverlapBase` 在 `klineOverlapSpanOverlapBars` 上产出 2 段，
满足 `Zigzag` 与 `exit = entry`，但前段 `source.last = 2` 严格大于后段 `source.first = 1`，
证明 `klineOverlapBase` 不满足 `tickBase` 的相邻来源跨度首尾相接性质。 -/
theorem klineOverlapBase_adjacent_spans_overlap :
    let xs := ((klineOverlapBase (P := Int) ⟨.up⟩).build klineOverlapSpanOverlapBars).seq.items
    xs.length = 2 ∧
    checkStrictJoinedZig xs = (true, true, true) ∧
    (xs.zip xs.tail).all (fun p => decide (p.1.source.last = 2 ∧ p.2.source.first = 1)) = true := by
  decide +kernel

/-- 边界见证（第 1、2 项）：在空输入或全等持平输入上，四种基底输出均为空列表（方向交替条件空真）。 -/
theorem fourBases_empty_on_flat_inputs :
    let flatBars := pointBars [5, 5, 5, 5]
    let flatTicks : (tickBase (P := Int)).Input :=
      ⟨[⟨0, 5⟩, ⟨1, 5⟩, ⟨2, 5⟩], by decide⟩
    ((segmentBase (P := Int) ⟨.up⟩).build []).seq.items = [] ∧
    ((segmentBase (P := Int) ⟨.up⟩).build flatBars).seq.items = [] ∧
    ((fractalDirectBase (P := Int) ⟨.up⟩).build []).seq.items = [] ∧
    ((fractalDirectBase (P := Int) ⟨.up⟩).build flatBars).seq.items = [] ∧
    ((klineOverlapBase (P := Int) ⟨.up⟩).build []).seq.items = [] ∧
    ((klineOverlapBase (P := Int) ⟨.up⟩).build flatBars).seq.items = [] ∧
    ((tickBase (P := Int)).build ⟨[], .nil⟩).seq.items = [] ∧
    ((tickBase (P := Int)).build flatTicks).seq.items = [] := by
  decide +kernel

/-- 41 根点价 K 线输入，使 `segmentBase` 产生 2 段交替线段。 -/
def segTwoSegBars : List (Bar Int) :=
  zigPointBars [10, 0, 60, 20, 100, 30, 120, 10, 40, -10, 20] 4

/-- 含拐点持平价位的 4 笔成交输入（时间戳严格递增，拐点重复成交价 `10`）。 -/
def tickFlatTurnInput : (tickBase (P := Int)).Input :=
  ⟨[⟨0, 0⟩, ⟨2, 10⟩, ⟨5, 10⟩, ⟨9, 4⟩], by decide⟩

/-- 正例见证（第 1 项，满足一般陈述前提）：四种基底在非空多段输入上各自满足对应强交替性质；
其中 `tickBase` 在含拐点持平且非连续时间戳的输入上仍满足相邻来源跨度 `last = first`。 -/
theorem fourBases_nonempty_alternating_witnesses :
    let segXs := ((segmentBase (P := Int) ⟨.up⟩).build segTwoSegBars).seq.items
    let fdXs := ((fractalDirectBase (P := Int) ⟨.up⟩).build (pointBars [0, 2, 0, 3, 1])).seq.items
    let koXs := ((klineOverlapBase (P := Int) ⟨.up⟩).build (pointBars [0, 2, 0, 3])).seq.items
    let tkXs := ((tickBase (P := Int)).build tickFlatTurnInput).seq.items
    segXs.length = 2 ∧
    checkStrictJoinedZig segXs = (true, true, true) ∧
    fdXs.length = 2 ∧
    checkStrictJoinedZig fdXs = (true, true, true) ∧
    koXs.length = 3 ∧
    checkStrictJoinedZig koXs = (true, true, true) ∧
    tkXs.length = 2 ∧
    checkStrictJoinedZig tkXs = (true, true, true) ∧
    (tkXs.zip tkXs.tail).all (fun p => decide (p.1.source.last = p.2.source.first)) = true := by
  decide +kernel

/-! ## 第 2、3、4 项：四种基底套用局部规范塔与同源跨基底级别名不同见证 -/

/-- 45 根点价 K 线输入（同一段走势的 K 线流）：`segmentBase` 得 1 段非空输出，
`fractalDirectBase` 得 9 段，`klineOverlapBase` 得 11 段。 -/
def sharedBarsFeed : List (Bar Int) :=
  zigPointBars [0, 20, 4, 20, 4, 20, 4, 20, 4, 20, 4, 20] 4

/-- `sharedBarsFeed` 上 `segmentBase` 的底层输出。 -/
def sharedBarsSegOut : BaseOutput .segments Int :=
  (segmentBase (P := Int) ⟨.up⟩).build sharedBarsFeed

/-- `sharedBarsFeed` 上 `fractalDirectBase` 的底层输出。 -/
def sharedBarsFdOut : BaseOutput .directFractals Int :=
  (fractalDirectBase (P := Int) ⟨.up⟩).build sharedBarsFeed

/-- `sharedBarsFeed` 上 `klineOverlapBase` 的底层输出。 -/
def sharedBarsKoOut : BaseOutput .klineOverlap Int :=
  (klineOverlapBase (P := Int) ⟨.up⟩).build sharedBarsFeed

/-- `sharedBarsFeed` 上 `segmentBase` 的 0 层局部规范塔。 -/
def sharedBarsSegTower : LevelTower fm34CarryDefault .firstSegment sharedBarsSegOut.seq :=
  emptyTower fm34CarryDefault .firstSegment sharedBarsSegOut.seq

/-- 由单行切点直接构造 1 层分解塔（适用于任意线序价格类型）。 -/
def mkOneRow {P : Type} [LinearOrder P] {r : BlockRule.{0}} {dir : CoarseDirPolicy}
    {base : AltSeq P} (row : CutChain base.items.length)
    (hAnchor : row.anchoredZero)
    (hReal : (realize dir (Stage.bottom base) [row.marks]).isSome = true) :
    LevelTower r dir base :=
  ⟨⟨[row], by simp⟩, fun c hc => by simp at hc; rw [hc]; exact hAnchor, hReal⟩

/-- `sharedBarsFeed` 上 `fractalDirectBase` 的 1 层局部规范塔（切点 `[0, 9]`）。 -/
def sharedBarsFdTower : LevelTower fm34CarryDefault .firstSegment sharedBarsFdOut.seq :=
  mkOneRow ⟨[0, 9], by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel)

/-- `sharedBarsFeed` 上 `klineOverlapBase` 的 1 层局部规范塔（切点 `[0, 9]`）。 -/
def sharedBarsKoTower : LevelTower fm34CarryDefault .firstSegment sharedBarsKoOut.seq :=
  mkOneRow ⟨[0, 9], by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel)

/-- 第 4 项见证一（非空对照，补足 `Fm84BasesAndRules.differentBasesDifferentDepth` 中 `segmentBase` 为空的缺口）：
同一串 45 根 K 线 `sharedBarsFeed` 在默认九段规则下，`segmentBase` 产出 1 段非空段列并得局部规范深度
`BaseLevel .segments = ⟨0⟩`，而 `fractalDirectBase`（9 段）与 `klineOverlapBase`（11 段）均得深度 `⟨1⟩`。 -/
theorem same_bars_nonempty_segment_vs_fractal_kline_levels :
    sharedBarsSegOut.seq.items.length = 1 ∧
    sharedBarsFdOut.seq.items.length = 9 ∧
    sharedBarsKoOut.seq.items.length = 11 ∧
    ValidDecomp sharedBarsSegTower = true ∧
    IsLocalCanonical sharedBarsSegTower = true ∧
    ValidDecomp sharedBarsFdTower = true ∧
    IsLocalCanonical sharedBarsFdTower = true ∧
    ValidDecomp sharedBarsKoTower = true ∧
    IsLocalCanonical sharedBarsKoTower = true ∧
    (levelOfTower (segmentBase (P := Int) ⟨.up⟩) sharedBarsFeed sharedBarsSegTower).depth = 0 ∧
    (levelOfTower (fractalDirectBase (P := Int) ⟨.up⟩) sharedBarsFeed sharedBarsFdTower).depth = 1 ∧
    (levelOfTower (klineOverlapBase (P := Int) ⟨.up⟩) sharedBarsFeed sharedBarsKoTower).depth = 1 := by
  decide +kernel

/-- 同源逐笔分组（10 组、每组 4 笔，共 40 笔成交），用于同时喂给逐笔基底与聚合 K 线基底。 -/
def sharedTickPackets : List (List Int) :=
  ([0, 10, 2, 10, 2, 10, 2, 10, 2, 10] : List Int).map fun p => [p, p + 1, p, p + 1]

/-- 同源 40 笔严格增时成交输入。 -/
def sharedTicksInput : (tickBase (P := Int)).Input :=
  ⟨ticksFromPackets sharedTickPackets, by decide⟩

/-- 同源 40 笔成交按 4 笔一根聚合得到的 10 根 K 线。 -/
def sharedAggBars : List (Bar Int) :=
  barsFromPackets sharedTickPackets

/-- `sharedAggBars` 上 `fractalDirectBase` 的输出（7 段）。 -/
def sharedAggFdOut : BaseOutput .directFractals Int :=
  (fractalDirectBase (P := Int) ⟨.up⟩).build sharedAggBars

/-- `sharedAggBars` 上 `klineOverlapBase` 的输出（9 段）。 -/
def sharedAggKoOut : BaseOutput .klineOverlap Int :=
  (klineOverlapBase (P := Int) ⟨.up⟩).build sharedAggBars

/-- `sharedTicksInput` 上 `tickBase` 的输出（29 段）。 -/
def sharedTicksOut : BaseOutput .ticks Int :=
  (tickBase (P := Int)).build sharedTicksInput

/-- `sharedAggBars` 上 `fractalDirectBase` 的 0 层局部规范塔。 -/
def sharedAggFdTower : LevelTower fm34CarryDefault .firstSegment sharedAggFdOut.seq :=
  emptyTower fm34CarryDefault .firstSegment sharedAggFdOut.seq

/-- `sharedAggBars` 上 `klineOverlapBase` 的 1 层局部规范塔（切点 `[0, 9]`）。 -/
def sharedAggKoTower : LevelTower fm34CarryDefault .firstSegment sharedAggKoOut.seq :=
  mkOneRow ⟨[0, 9], by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel)

/-- `sharedTicksInput` 上 `tickBase` 的 2 层局部规范塔（两行切点分别为 `[0,3,...,27]` 与 `[0,27]`）。 -/
def sharedTicksTower : LevelTower fm34CarryDefault .firstSegment sharedTicksOut.seq :=
  let r0 : CutChain sharedTicksOut.seq.items.length :=
    ⟨[0, 3, 6, 9, 12, 15, 18, 21, 24, 27], by decide +kernel, by decide +kernel, by decide +kernel⟩
  let r1 : CutChain sharedTicksOut.seq.items.length :=
    ⟨[0, 27], by decide +kernel, by decide +kernel, by decide +kernel⟩
  ⟨⟨[r0, r1], by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- 第 4 项见证二（同源逐笔到 K 线三基底三深度分离）：同一份 40 笔成交与按 4 笔聚合的 10 根 K 线，
在默认九段规则下，`fractalDirectBase`（7 段）、`klineOverlapBase`（9 段）与 `tickBase`（29 段）
均为非空输出且各自局部规范塔的 `BaseLevel` 深度分别为 0、1、2，两两不同。 -/
theorem same_ticks_three_bases_three_levels :
    sharedAggFdOut.seq.items.length = 7 ∧
    sharedAggKoOut.seq.items.length = 9 ∧
    sharedTicksOut.seq.items.length = 29 ∧
    ValidDecomp sharedAggFdTower = true ∧
    IsLocalCanonical sharedAggFdTower = true ∧
    ValidDecomp sharedAggKoTower = true ∧
    IsLocalCanonical sharedAggKoTower = true ∧
    ValidDecomp sharedTicksTower = true ∧
    IsLocalCanonical sharedTicksTower = true ∧
    (levelOfTower (fractalDirectBase (P := Int) ⟨.up⟩) sharedAggBars sharedAggFdTower).depth = 0 ∧
    (levelOfTower (klineOverlapBase (P := Int) ⟨.up⟩) sharedAggBars sharedAggKoTower).depth = 1 ∧
    (levelOfTower (tickBase (P := Int)) sharedTicksInput sharedTicksTower).depth = 2 := by
  decide +kernel

/-- 第 2 项前提满足见证：同一基底标签下 `BaseLevel.atMost` 满足自反、传递与反对称的具体数值实例。 -/
theorem baseLevel_atMost_witness :
    BaseLevel.atMost (tag := .ticks) ⟨0⟩ ⟨0⟩ = true ∧
    BaseLevel.atMost (tag := .ticks) ⟨0⟩ ⟨1⟩ = true ∧
    BaseLevel.atMost (tag := .ticks) ⟨1⟩ ⟨2⟩ = true ∧
    BaseLevel.atMost (tag := .ticks) ⟨0⟩ ⟨2⟩ = true ∧
    BaseLevel.atMost (tag := .ticks) ⟨2⟩ ⟨1⟩ = false := by
  decide

/-- 第 3 项四实例套用见证：对全部四种基底给出具体 `LevelTower` 与指数界 / 奇偶方向读数核验，
其中非零层深塔均满足 `3 ^ rows.length ≤ items.length`（满足 `baseInterface_three_pow_rows_le` 全部前提）。 -/
theorem fourBases_core_instantiation_witnesses :
    let seg2Out := (segmentBase (P := Int) ⟨.up⟩).build segTwoSegBars
    let seg2Tower := emptyTower fm34CarryDefault .firstSegment seg2Out.seq
    ValidDecomp seg2Tower = true ∧
    IsLocalCanonical seg2Tower = true ∧
    seg2Out.seq.items.length = 2 ∧
    (seg2Out.seq.items[0]?.map Seg.dir ≠ seg2Out.seq.items[1]?.map Seg.dir) ∧
    ValidDecomp sharedBarsFdTower = true ∧
    0 < sharedBarsFdTower.partition.rows.length ∧
    3 ^ sharedBarsFdTower.partition.rows.length ≤ sharedBarsFdOut.seq.items.length ∧
    ValidDecomp sharedBarsKoTower = true ∧
    0 < sharedBarsKoTower.partition.rows.length ∧
    3 ^ sharedBarsKoTower.partition.rows.length ≤ sharedBarsKoOut.seq.items.length ∧
    ValidDecomp sharedTicksTower = true ∧
    0 < sharedTicksTower.partition.rows.length ∧
    3 ^ sharedTicksTower.partition.rows.length ≤ sharedTicksOut.seq.items.length := by
  decide +kernel

/-! ## 第 5 项：主干 `Chan.Proxy.macdSeq` 跨周期分离与边界见证 -/

/-- 第 5 项见证一：在周期倍数 `k = 2` 与 `k = 5` 下，`zeroFinePath` 与 `leadPulseFinePath k`
在前 3 个粗周期收盘采样点逐点相等（均为 `0`），但主干 `macdSeq` 在 `(1, 2, 2)` 与 `(12, 26, 9)` 下
于首根粗周期收盘时刻 `k - 1` 的 `dif` 与 `hist` 均严格分离（零对严格负）。 -/
theorem proxy_macdSeq_leadPulse_separates_k2_k5 :
    let pSmall := MacdParams.firstValue 1 2 2 (by decide)
    let pStd := MacdParams.firstValue 12 26 9 (by decide)
    ([0, 1, 2].all fun m =>
      decide (coarseCloseSample 2 zeroFinePath m = coarseCloseSample 2 (leadPulseFinePath 2) m) &&
      decide (coarseCloseSample 5 zeroFinePath m = coarseCloseSample 5 (leadPulseFinePath 5) m)) = true ∧
    (macdSeq pSmall zeroFinePath 1).dif = 0 ∧
    (macdSeq pSmall (leadPulseFinePath 2) 1).dif = -1 / 3 ∧
    (macdSeq pSmall zeroFinePath 1).hist = 0 ∧
    (macdSeq pSmall (leadPulseFinePath 2) 1).hist = -2 / 9 ∧
    (macdSeq pStd zeroFinePath 1).dif = 0 ∧
    (macdSeq pStd (leadPulseFinePath 2) 1).dif = -28 / 351 ∧
    (macdSeq pStd zeroFinePath 1).hist = 0 ∧
    (macdSeq pStd (leadPulseFinePath 2) 1).hist = -224 / 1755 ∧
    (macdSeq pStd zeroFinePath 4).dif = 0 ∧
    (macdSeq pStd (leadPulseFinePath 5) 4).dif = -28 / 351 ∧
    (macdSeq pStd zeroFinePath 4).hist = 0 ∧
    (macdSeq pStd (leadPulseFinePath 5) 4).hist = -224 / 1755 := by
  decide +kernel

/-- 第 5 项边界见证二（证明 `1 < sig` 前提不可省略）：当 `sig = 1` 时，`leadPulseFinePath 2`
在首根粗收盘时刻 `1` 的 `dif = -1 / 3 < 0`，但信号线系数为 `1` 使 `dea = dif`，因而 `hist = 0`。 -/
theorem proxy_macdSeq_sig1_hist_zero_boundary :
    let pSig1 := MacdParams.firstValue 1 2 1 (by decide)
    (macdSeq pSig1 (leadPulseFinePath 2) 1).dif = -1 / 3 ∧
    (macdSeq pSig1 (leadPulseFinePath 2) 1).hist = 0 := by
  decide +kernel

/-- 时刻 2 单点脉冲细周期价格路径（用于与 `zeroFinePath` 对照 `macdSeq` 参数抵消现象）。 -/
def singleImpulseAt2 : Nat → ℚ := fun t => if t = 2 then 1 else 0

/-- 参数 `(2, 5, 2)` 的首值播种 MACD 配置。 -/
def macd25 : MacdParams := MacdParams.firstValue 2 5 2 (by decide)

/-- 第 5 项对比见证三：FM-40a 单均线分离所用的两路细价（时刻 2 单点脉冲对恒零）
在 `macdSeq (firstValue 2 5 2)` 于时刻 3 因 `α_f(1 - α_f) = α_s(1 - α_s) = 2/9` 发生抵消，
导致两路的 `dif` 均为 `0`（仅 `hist` 因前步 `dea` 记忆而得 `-4 / 27`），
说明全参数 `dif` 与 `hist` 统一分离须改用 `leadPulseFinePath`。 -/
theorem proxy_macdSeq_single_impulse_cancels_dif_at_2_5 :
    (macdSeq macd25 zeroFinePath 3).dif = 0 ∧
    (macdSeq macd25 singleImpulseAt2 3).dif = 0 ∧
    (macdSeq macd25 zeroFinePath 3).hist = 0 ∧
    (macdSeq macd25 singleImpulseAt2 3).hist = -4 / 27 := by
  decide +kernel

end ChanTest.BaseInstanceWitnesses
