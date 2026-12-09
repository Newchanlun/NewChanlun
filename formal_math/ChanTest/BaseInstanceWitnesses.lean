module

public import Chan.Defs.Base.Instance
public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Level.CarryNine
public import Chan.Proofs.CanonicalTowerHistory
public import Chan.Proxy.Macd

/-! # 四种基底实例的见证

本文件收录 `Chan.Proofs.BaseInstanceBasics` 各主题在具体输入上的见证、反例与边界实例，输入多为手给。 -/

@[expose] public section

namespace ChanTest.BaseInstanceWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Proxy
open Chan.Proofs.CanonicalTower Chan.Proofs.CanonicalTower.History

/-! ## 公共构造辅助 -/

/-- 将整数价格列表构造为单点区间 K 线列。 -/
def pointBars (ps : List Int) : List (Bar Int) :=
  ps.map fun p => ⟨p, p, le_rfl⟩

/-- 在整数 `a` 到 `b` 之间按整数除法线性插值生成长度为 `steps` 的价格表（不含起点 `a`、末项为 `b`；当 `steps = 0` 时返回空表）。 -/
def interpStep (a b : Int) (steps : Nat) : List Int :=
  if steps == 0 then []
  else (List.range steps).map fun i =>
    a + ((b - a) * (i + 1 : Int)) / (steps : Int)

/-- 由折点列表按 `interpStep`（默认 `steps := 4`）逐段线性插值并转为单点区间 K 线列；输入为空表时返回空表。 -/
def zigPointBars (pts : List Int) (steps : Nat := 4) : List (Bar Int) :=
  match pts with
  | [] => []
  | p0 :: rest =>
    let rec go (cur : Int) : List Int → List Int
      | [] => []
      | nxt :: tl => interpStep cur nxt steps ++ go nxt tl
    pointBars (p0 :: go p0 rest)

/-- 将按组切分的成交价列表展平，并按零基连续下标 `0, 1, ...` 赋予时间戳得到 `Tick Int` 列表（空输入返回空表）。 -/
def ticksFromPackets (pkts : List (List Int)) : List (Tick Int) :=
  pkts.flatten.zipIdx.map fun (p, t) => ⟨t, p⟩

/-- 将每组非空成交价聚合成一根取最小包络的高低区间 K 线；空分组会被 `filterMap` 丢弃。 -/
def barsFromPackets (pkts : List (List Int)) : List (Bar Int) :=
  pkts.filterMap fun
    | [] => none
    | p :: ps => some (hullInterval ⟨p, p, le_rfl⟩ (ps.map fun q => ⟨q, q, le_rfl⟩))

/-- 默认九段进位规则简记。 -/
def fm34CarryDefault : BlockRule.{0} :=
  carryNineRule CarryNineParams.default

/-- 本文件定义的级别名读数：对给定基底 `b`、输入 `x` 与任意分解塔 `t : LevelTower r dir (b.build x).seq`，
直接将塔的切点行数 `t.cuts.length` 包装为 `BaseLevel tag`（不自动校验 `ValidDecomp` 或 `IsLocalCanonical`）。 -/
def levelOfTower {tag : BaseTag} {P : Type} [LinearOrder P]
    {r : BlockRule.{0}} {dir : CoarseDirPolicy}
    (b : BaseInterface tag P) (x : b.Input)
    (t : LevelTower r dir (b.build x).seq) : BaseLevel tag :=
  ⟨t.cuts.length⟩

/-- 本文件定义的粗周期收盘采样读数：按周期倍数 `k` 对零基粗周期下标 `m` 取 `price (k * m + (k - 1))`（自然数减法，
当 `k = 0` 时恒返回 `price 0`）。 -/
def coarseCloseSample (k : Nat) (price : Nat → ℚ) : Nat → ℚ :=
  fun m => price (k * m + (k - 1))

/-- 手给的恒零细周期价格路径。 -/
def zeroFinePath : Nat → ℚ := fun _ => 0

/-- 手给的细周期价格路径：零基时刻 `t < k - 1` 时取 `1`，其余时刻取 `0`（自然数减法，当 `k ≤ 1` 时恒为 `0`）。 -/
def leadPulseFinePath (k : Nat) : Nat → ℚ :=
  fun t => if t < k - 1 then 1 else 0

/-- 返回三元布尔元组，依次检验段列是否满足每段 `priceDir? = some dir`、相邻 `exit = entry`、
相邻 `zigEnd = zigStart`（空表首分量为 `true`，长度小于 2 时后两分量均为 `true`）。 -/
def checkStrictJoinedZig (xs : List (Seg Int)) : Bool × Bool × Bool :=
  (xs.all fun s => decide (s.priceDir? = some s.dir),
   (xs.zip xs.tail).all fun p => decide (p.1.exit = p.2.entry),
   (xs.zip xs.tail).all fun p => decide (p.1.zigEnd = p.2.zigStart))

/-! ## 反例、边界与四种基底非空交替见证 -/

/-- 手给的 73 根单点区间 K 线输入（由 19 个折点按 `steps = 4` 插值生成），用于构造 `segmentBase` 违反共端折线 `Zigzag` 的反例。 -/
def segNotZigzagBars : List (Bar Int) :=
  zigPointBars [10, 0, 50, 20, 100, 40, 80, 30, 110, 20, 60, 10, 40, 0, 30, 10, 50, 20, 70] 4

/-- 反例：在手给输入 `segNotZigzagBars` 上，固定 `policy := ⟨.up⟩`、`r := oldPenRule`、`start := 0`，
全部四种 `SegRuleConfig` 配置下的 `segmentBase` 均产出 3 段且 `checkStrictJoinedZig = (true, true, false)`，
即满足每段 `priceDir? = some dir` 与相邻真实端价相接 `exit = entry`，但按包络极值取出的标准化端点不满足相邻 `zigEnd = zigStart`，
表明在该固定参数下不存在使 `segmentBase` 输出普遍满足 `Zigzag` 的 `SegRuleConfig`。 -/
theorem segmentBase_not_zigzag_all_configs :
    let cfgs : List SegRuleConfig :=
      [.main, ⟨.anyThreePens, .eachTurningPoint⟩,
       ⟨.thirdPenBreaksFirst, .extremeVertex⟩, ⟨.anyThreePens, .extremeVertex⟩]
    cfgs.all (fun cfg =>
      let xs := ((segmentBase (P := Int) ⟨.up⟩ oldPenRule 0 cfg).build segNotZigzagBars).seq.items
      decide (xs.length = 3) &&
      decide (checkStrictJoinedZig xs = (true, true, false))) = true := by
  decide +kernel

/-- 手给的 4 根带原始单点跨度的 K 线输入（前 3 根为单点区间，第 4 根 `[0, 2]` 包含第 3 根 `[0, 0]`，未经包含处理）。 -/
def rawPriceRunsNoNormInput : List (Bar Int × Span) :=
  [(⟨0, 0, by decide⟩, ⟨0, 0, by decide⟩),
   (⟨1, 1, by decide⟩, ⟨1, 1, by decide⟩),
   (⟨0, 0, by decide⟩, ⟨2, 2, by decide⟩),
   (⟨0, 2, by decide⟩, ⟨3, 3, by decide⟩)]

/-- 反例：将手给含包含关系的 4 根输入 `rawPriceRunsNoNormInput` 直接喂给 `priceRuns`（跳过 `klineNormalize`），
输出长度为 2 且 `checkStrictJoinedZig = (true, false, false)`，
即满足每段 `priceDir? = some dir` 但相邻 `exit = entry` 与 `zigEnd = zigStart` 均不成立，
表明裸 `priceRuns` 不普遍满足共端折线条件。 -/
theorem raw_priceRuns_without_normalize_not_zigzag :
    let xs := (priceRuns rawPriceRunsNoNormInput).items
    xs.length = 2 ∧ checkStrictJoinedZig xs = (true, false, false) := by
  decide +kernel

/-- 手给的 4 根 K 线输入，用于在 `klineOverlapBase` 上构造相邻来源跨度重叠的反例。 -/
def klineOverlapSpanOverlapBars : List (Bar Int) :=
  [⟨0, 0, by decide⟩, ⟨1, 1, by decide⟩, ⟨0, 1, by decide⟩, ⟨0, 0, by decide⟩]

/-- 反例：在手给输入 `klineOverlapSpanOverlapBars` 与 `policy := ⟨.up⟩` 下，
`klineOverlapBase` 产出 2 段且 `checkStrictJoinedZig = (true, true, true)`，
但相邻两段满足前段 `source.last = 2`、后段 `source.first = 1`，
表明该配置下 `klineOverlapBase` 不普遍满足相邻来源跨度首尾相接 `source.last = source.first`。 -/
theorem klineOverlapBase_adjacent_spans_overlap :
    let xs := ((klineOverlapBase (P := Int) ⟨.up⟩).build klineOverlapSpanOverlapBars).seq.items
    xs.length = 2 ∧
    checkStrictJoinedZig xs = (true, true, true) ∧
    (xs.zip xs.tail).all (fun p => decide (p.1.source.last = 2 ∧ p.2.source.first = 1)) = true := by
  decide +kernel

/-- 边界见证：在空输入与手给持平输入（4 根单点 K 线 `pointBars [5, 5, 5, 5]` 与 3 笔成交 `[(0, 5), (1, 5), (2, 5)]`）上，
取 `policy := ⟨.up⟩`（`segmentBase` 其余用默认参数）时，四种基底的输出段列 `seq.items` 均为空列表 `[]`。 -/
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

/-- 手给的 41 根单点区间 K 线输入（由 11 个折点按 `steps = 4` 插值生成），用于下文 `segmentBase` 见证。 -/
def segTwoSegBars : List (Bar Int) :=
  zigPointBars [10, 0, 60, 20, 100, 30, 120, 10, 40, -10, 20] 4

/-- 手给的 4 笔时间戳严格递增（`0, 2, 5, 9`）的成交输入，拐点处两笔成交价均为 `10`。 -/
def tickFlatTurnInput : (tickBase (P := Int)).Input :=
  ⟨[⟨0, 0⟩, ⟨2, 10⟩, ⟨5, 10⟩, ⟨9, 4⟩], by decide⟩

/-- 正例见证：在四个手给输入（`segTwoSegBars`、`pointBars [0, 2, 0, 3, 1]`、
`pointBars [0, 2, 0, 3]` 与 `tickFlatTurnInput`）及 `policy := ⟨.up⟩`（`segmentBase` 其余用默认参数）下，
四种基底分别产出 2、2、3、2 段，四者均满足 `checkStrictJoinedZig = (true, true, true)`，
且 `tickBase` 输出满足相邻来源跨度 `source.last = source.first`。 -/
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

/-! ## 同源跨基底局部规范塔深度、同标签级别序与具体分解塔见证 -/

/-- 手给的 45 根单点区间 K 线输入（由 12 个折点按 `steps = 4` 插值生成），用于同一 K 线流上比较三种 K 线基底的输出与局部规范塔深度。 -/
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

/-- 在 `sharedBarsSegOut.seq` 上手给的 0 层分解塔（`emptyTower`，规则取 `fm34CarryDefault`、方向策略取 `.firstSegment`；
其合法性与局部规范性由下文定理检验）。 -/
def sharedBarsSegTower : LevelTower fm34CarryDefault .firstSegment sharedBarsSegOut.seq :=
  emptyTower fm34CarryDefault .firstSegment sharedBarsSegOut.seq

/-- 由单行零点锚定切点 `row` 及其可还原证据构造 `Type 0` 线序价格类型上的 1 层 `LevelTower`（不校验 `ValidDecomp` 与 `IsLocalCanonical`）。 -/
def mkOneRow {P : Type} [LinearOrder P] {r : BlockRule.{0}} {dir : CoarseDirPolicy}
    {base : AltSeq P} (row : CutChain base.items.length)
    (hAnchor : row.anchoredZero)
    (hReal : (realize dir (Stage.bottom base) [row.marks]).isSome = true) :
    LevelTower r dir base :=
  ⟨⟨[row], by simp⟩, fun c hc => by simp at hc; rw [hc]; exact hAnchor, hReal⟩

/-- 在 `sharedBarsFdOut.seq` 上由手给切点 `[0, 9]` 构造的 1 层分解塔（规则取 `fm34CarryDefault`、方向策略取 `.firstSegment`；
其合法性与局部规范性由下文定理检验）。 -/
def sharedBarsFdTower : LevelTower fm34CarryDefault .firstSegment sharedBarsFdOut.seq :=
  mkOneRow ⟨[0, 9], by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel)

/-- 在 `sharedBarsKoOut.seq` 上由手给切点 `[0, 9]` 构造的 1 层分解塔（规则取 `fm34CarryDefault`、方向策略取 `.firstSegment`；
其合法性与局部规范性由下文定理检验）。 -/
def sharedBarsKoTower : LevelTower fm34CarryDefault .firstSegment sharedBarsKoOut.seq :=
  mkOneRow ⟨[0, 9], by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel)

/-- 同源 K 线跨基底深度见证：在手给的 45 根 K 线 `sharedBarsFeed` 上，取 `policy := ⟨.up⟩`（`segmentBase` 其余用默认参数）、
`fm34CarryDefault` 与 `.firstSegment`，`segmentBase`、
`fractalDirectBase` 与 `klineOverlapBase` 分别产出 1、9、11 段，
三座手给分解塔均通过 `ValidDecomp` 与 `IsLocalCanonical` 检验，且经本文件定义的 `levelOfTower` 读出的 `.depth` 分别为 0、1、1。 -/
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

/-- 手给的同源逐笔分组（10 组、每组 4 笔，共 40 笔成交），用于同时构造逐笔基底与聚合 K 线基底的输入。 -/
def sharedTickPackets : List (List Int) :=
  ([0, 10, 2, 10, 2, 10, 2, 10, 2, 10] : List Int).map fun p => [p, p + 1, p, p + 1]

/-- 同源 40 笔严格增时成交输入。 -/
def sharedTicksInput : (tickBase (P := Int)).Input :=
  ⟨ticksFromPackets sharedTickPackets, by decide⟩

/-- 同源 40 笔成交按 4 笔一根聚合得到的 10 根 K 线。 -/
def sharedAggBars : List (Bar Int) :=
  barsFromPackets sharedTickPackets

/-- 在 `sharedAggBars` 上取 `policy := ⟨.up⟩` 调用 `fractalDirectBase` 得到的输出（段数见下文定理）。 -/
def sharedAggFdOut : BaseOutput .directFractals Int :=
  (fractalDirectBase (P := Int) ⟨.up⟩).build sharedAggBars

/-- 在 `sharedAggBars` 上取 `policy := ⟨.up⟩` 调用 `klineOverlapBase` 得到的输出（段数见下文定理）。 -/
def sharedAggKoOut : BaseOutput .klineOverlap Int :=
  (klineOverlapBase (P := Int) ⟨.up⟩).build sharedAggBars

/-- 在 `sharedTicksInput` 上调用 `tickBase` 得到的输出（段数见下文定理）。 -/
def sharedTicksOut : BaseOutput .ticks Int :=
  (tickBase (P := Int)).build sharedTicksInput

/-- 在 `sharedAggFdOut.seq` 上手给的 0 层分解塔（`emptyTower`，规则取 `fm34CarryDefault`、方向策略取 `.firstSegment`；
其合法性与局部规范性由下文定理检验）。 -/
def sharedAggFdTower : LevelTower fm34CarryDefault .firstSegment sharedAggFdOut.seq :=
  emptyTower fm34CarryDefault .firstSegment sharedAggFdOut.seq

/-- 在 `sharedAggKoOut.seq` 上由手给切点 `[0, 9]` 构造的 1 层分解塔（规则取 `fm34CarryDefault`、方向策略取 `.firstSegment`；
其合法性与局部规范性由下文定理检验）。 -/
def sharedAggKoTower : LevelTower fm34CarryDefault .firstSegment sharedAggKoOut.seq :=
  mkOneRow ⟨[0, 9], by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel)

/-- 在 `sharedTicksOut.seq` 上由手给两行切点 `[0, 3, 6, 9, 12, 15, 18, 21, 24, 27]` 与 `[0, 27]` 构造的 2 层分解塔（规则取 `fm34CarryDefault`、
方向策略取 `.firstSegment`；其合法性与局部规范性由下文定理检验）。 -/
def sharedTicksTower : LevelTower fm34CarryDefault .firstSegment sharedTicksOut.seq :=
  let r0 : CutChain sharedTicksOut.seq.items.length :=
    ⟨[0, 3, 6, 9, 12, 15, 18, 21, 24, 27], by decide +kernel, by decide +kernel, by decide +kernel⟩
  let r1 : CutChain sharedTicksOut.seq.items.length :=
    ⟨[0, 27], by decide +kernel, by decide +kernel, by decide +kernel⟩
  ⟨⟨[r0, r1], by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- 同源逐笔与聚合 K 线三基底深度见证：由手给的 10 组共 40 笔成交 `sharedTickPackets` 派生的逐笔输入 `sharedTicksInput` 与 10 根聚合 K 线 `sharedAggBars`，
在 `policy := ⟨.up⟩`、`fm34CarryDefault` 与 `.firstSegment` 下，`fractalDirectBase`、
`klineOverlapBase` 与 `tickBase` 分别产出 7、9、29 段，三座手给分解塔均通过 `ValidDecomp` 与 `IsLocalCanonical` 检验，
且经本文件定义的 `levelOfTower` 读出的 `.depth` 分别为 0、1、2。 -/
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

/-- 同标签级别序数值实例：在基底标签 `.ticks` 下，`BaseLevel.atMost` 对 `(⟨0⟩, ⟨0⟩)`、`(⟨0⟩, ⟨1⟩)`、`(⟨1⟩, ⟨2⟩)`、
`(⟨0⟩, ⟨2⟩)` 返回 `true`，对 `(⟨2⟩, ⟨1⟩)` 返回 `false`。 -/
theorem baseLevel_atMost_witness :
    BaseLevel.atMost (tag := .ticks) ⟨0⟩ ⟨0⟩ = true ∧
    BaseLevel.atMost (tag := .ticks) ⟨0⟩ ⟨1⟩ = true ∧
    BaseLevel.atMost (tag := .ticks) ⟨1⟩ ⟨2⟩ = true ∧
    BaseLevel.atMost (tag := .ticks) ⟨0⟩ ⟨2⟩ = true ∧
    BaseLevel.atMost (tag := .ticks) ⟨2⟩ ⟨1⟩ = false := by
  decide

/-- 四种基底的具体分解塔数值见证（不直接调用局部规范塔唯一性定理）：对手给输入 `segTwoSegBars` 上 `segmentBase`（`policy := ⟨.up⟩` 与默认参数）的手给 0 层塔检验 `ValidDecomp`、
`IsLocalCanonical`、长度为 2 及零基下标 0 与 1 的方向不同；对 `fractalDirectBase`、
`klineOverlapBase` 与 `tickBase` 的三座手给非零层塔 `sharedBarsFdTower`、`sharedBarsKoTower`、
`sharedTicksTower` 分别检验 `ValidDecomp`、
`0 < partition.rows.length` 与 `3 ^ partition.rows.length ≤ seq.items.length`。 -/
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

/-! ## `Chan.Proxy.macdSeq` 跨周期分离与边界见证 -/

/-- 跨周期分离数值见证：对手给细周期路径 `zeroFinePath` 与 `leadPulseFinePath k`，
在 `k = 2` 与 `k = 5` 下按本文件 `coarseCloseSample` 读取零基前 3 个粗周期下标 `m ∈ {0, 1, 2}` 的值均相等；但在首值播种参数下，
`Chan.Proxy.macdSeq` 于 `k = 2` 零基时刻 `1` 取 `MacdParams.firstValue 1 2 2` 得两路 `(dif, hist)` 为 `(0, 0)` 与 `(-1 / 3, -2 / 9)`，
取 `MacdParams.firstValue 12 26 9` 于 `k = 2` 零基时刻 `1` 及 `k = 5` 零基时刻 `4` 均得两路 `(dif, hist)` 为 `(0, 0)` 与 `(-28 / 351, -224 / 1755)`。 -/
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

/-- 边界见证：对手给路径 `leadPulseFinePath 2` 与首值播种参数 `MacdParams.firstValue 1 2 1`，
在零基时刻 `1`（`k = 2` 时 `coarseCloseSample 2` 下首根粗周期收盘时刻），
`Chan.Proxy.macdSeq` 给出 `dif = -1 / 3` 而 `hist = 0`，表明若去掉 `1 < sig` 条件，
首值播种下在首根粗周期收盘时刻 `hist < 0` 不普遍成立。 -/
theorem proxy_macdSeq_sig1_hist_zero_boundary :
    let pSig1 := MacdParams.firstValue 1 2 1 (by decide)
    (macdSeq pSig1 (leadPulseFinePath 2) 1).dif = -1 / 3 ∧
    (macdSeq pSig1 (leadPulseFinePath 2) 1).hist = 0 := by
  decide +kernel

/-- 手给的细周期价格路径：仅在零基时刻 `2` 取 `1`，其余时刻取 `0`。 -/
def singleImpulseAt2 : Nat → ℚ := fun t => if t = 2 then 1 else 0

/-- 手给的参数 `(2, 5, 2)` 首值播种 `MacdParams` 配置。 -/
def macd25 : MacdParams := MacdParams.firstValue 2 5 2 (by decide)

/-- 对照见证：在手给首值播种参数 `macd25`（`MacdParams.firstValue 2 5 2`）下，
手给细周期路径 `zeroFinePath` 与 `singleImpulseAt2` 在零基时刻 `3` 的 `Chan.Proxy.macdSeq` 读数中两路 `dif` 均为 `0`，
而 `hist` 分别为 `0` 与 `-4 / 27`；这表明该对路径在零基时刻 `3` 不能对所有首值播种参数分离 `dif`。 -/
theorem proxy_macdSeq_single_impulse_cancels_dif_at_2_5 :
    (macdSeq macd25 zeroFinePath 3).dif = 0 ∧
    (macdSeq macd25 singleImpulseAt2 3).dif = 0 ∧
    (macdSeq macd25 zeroFinePath 3).hist = 0 ∧
    (macdSeq macd25 singleImpulseAt2 3).hist = -4 / 27 := by
  decide +kernel

end ChanTest.BaseInstanceWitnesses
