Refs #2570
Refs #2558

本 PR（角色 `decl`，基线提交 `9e658f8ed2a578e534bd7bb80ae3526a41069411`，头提交 `405150ee0945d1abb09605c6a32bf6f02a71e9d1`，稳定补丁哈希 `cbcd5140d20e7b01c60c5b8b48a2c75c7ffbda97`）完成两张票中仅修改文档串与台账的收尾：甲、#2570 第二部分（方向读取现状、耦合与未定点的文档串及台账登记）；乙、#2558 的 B-7 修订句收尾。本次不修改任何受锁声明的陈述或定义体，不修改 `formal_math/statement-lock.json`。

## 一、改动文件清单

1. `formal_math/Chan/Defs/Signal/Phase.lean`（`+12 / -1` 行，仅改 `Chan.Defs.Signal.Decomposition` 及字段 `Chan.Defs.Signal.Decomposition.closingDir?` 文档串）
2. `formal_math/Chan/Defs/Signal/Points.lean`（`+54 / -2` 行，仅改 `Chan.Defs.Signal.firstPoint`、`Chan.Defs.Signal.oscillationPoint`、`Chan.Defs.Signal.isConfirmedOscillationBuy`、`Chan.Defs.Signal.isConfirmedOscillationSell` 文档串）
3. `formal_math/Chan/Defs/Dynamics/Divergence.lean`（`+9 / -0` 行，仅改 `Chan.Defs.Dynamics.divJudge` 文档串）
4. `formal_math/formalization.yaml`（`+5 / -5` 行，5 条目的 `history_revision`：`B-1`、`B-4`、`B-7`、`B-13`、`B-19`，其余 41 条目及这 5 条目的其他字段零改动）
5. `formal_math/HISTORY.md`（`+5 / -5` 行，与上列 5 条目同步更新）

## 二、甲、#2570 第二部分：文档串改前改后原文

### 1. `formal_math/Chan/Defs/Signal/Phase.lean`：`Chan.Defs.Signal.Decomposition` 与 `Chan.Defs.Signal.Decomposition.closingDir?`

改前（基线第 58 至 67 行）：
```lean
/-- 规则、当前层段表、同坐标切点和认证账本。
收笔方向须显式提供；深度零的收笔方向与底层段方向一致。 -/
structure Decomposition (P : Type u) [LinearOrder P] where
  depth : Nat
  rule : BlockRule.{u}
  steps : List (Seg P)
  marks : List Nat
  ledger : StageLedger rule depth steps marks
  closingDir? : Nat → Option Dir
  closingAtBase : depth = 0 → ∀ i, closingDir? i = steps[i]?.map Seg.dir
```

改后（头提交第 58 至 78 行）：
```lean
/-- 规则、当前层段表、同坐标切点和认证账本。
收笔方向字段 `Chan.Defs.Signal.Decomposition.closingDir?` 须显式提供：仅在深度 0 时由
`Chan.Defs.Signal.Decomposition.closingAtBase` 强制等于起笔方向
`steps[i]?.map Chan.Defs.Alt.Seg.dir`，深度至少为 1 时直接构造可以任填（#2555 记作 `F2`）；
经 `Chan.Defs.Signal.Decomposition.ofTowerStage?` 从塔取出的分解，其收笔由塔决定
（见 `Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq`）。
声称塔上性质的定理须在前提中带上从塔取出分解的等式或所需衔接条件（注意衔接条件本身不约束没有后继的末段）；
是否收紧 `Chan.Defs.Signal.Decomposition.closingDir?` 字段留给 #2296 冻结时定。 -/
structure Decomposition (P : Type u) [LinearOrder P] where
  depth : Nat
  rule : BlockRule.{u}
  steps : List (Seg P)
  marks : List Nat
  ledger : StageLedger rule depth steps marks
  /-- 收笔方向读取函数：深度 0 时由 `Chan.Defs.Signal.Decomposition.closingAtBase` 强制等于起笔方向
  `steps[i]?.map Chan.Defs.Alt.Seg.dir`，深度至少为 1 时直接构造可以任填（#2555 `F2`）；
  经 `Chan.Defs.Signal.Decomposition.ofTowerStage?` 从塔取出时，收笔由塔决定
  （见 `Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq`）。
  声称塔上性质的定理须带从塔提取等式或衔接条件（衔接条件本身不约束没有后继的末段）；是否收紧本字段留给 #2296 冻结时定。 -/
  closingDir? : Nat → Option Dir
  closingAtBase : depth = 0 → ∀ i, closingDir? i = steps[i]?.map Seg.dir
```

### 2. `formal_math/Chan/Defs/Signal/Points.lean`：`Chan.Defs.Signal.firstPoint`

改前（基线第 59 至 62 行）：
```lean
/-- 转折必须是已完成反向趋势的结束切点；最后中枢之后确有 c 段，并由同向比较段检验背驰。
在 `cut = origin` 处阶段恒为中阴；此处真正的准入约束是结束于该切点的 `Finished` 认证。
[017:60] 因为某种类型的走势完成以后就会转化为其他类型的走势，对于下跌的走势来说，一旦完成，只能转化为上涨与盘整，因此，一旦能把握下跌走势转化的关节点买入，就在市场中占据了一个最有利的位置，而这个买点，就是前面反复强调的“第一类买点”；
[053:28] 第一类买卖点，就是该级别的背驰点，这足以应付最大多数的情况，但有一种情况是不可以的，就是前面反复强调的小级别转大级别的情况。 -/
```

改后（头提交第 59 至 71 行）：
```lean
/-- 转折必须是已完成反向趋势的结束切点；最后中枢之后确有 c 段，并由同向比较段检验背驰。
在 `cut = origin` 处阶段恒为中阴；此处真正的准入约束是结束于该切点的 `Finished` 认证。
方向读取现状（#2555、#2570）：离开段沿用 #2320 裁定四读收笔方向
`Chan.Defs.Signal.Decomposition.closingDir?`（#2555 未重开此项既有裁定）；
连接段的方向门在末两枢之间逐段读起笔方向 `Chan.Defs.Alt.Seg.dir`，而主干 `Chan.Defs.Dynamics.divJudge`
的力度比较使用两枢之间的整段连接窗、与传入的段下标无关（规格见 `Chan.Defs.Dynamics.DivJudgeIndepOfIndex`）。
连接段的两个未定点原文未定，并列登记（参数化候选与主干组合充分相等见
`Chan.Proofs.DirectionReadersDefs.firstPointWith`、`Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq`、
`Chan.Proofs.DirectionReadersDefs.firstPointNoConnDir`、`Chan.Proofs.DirectionReadersDefs.firstPoint_noConnDir`、
`Chan.Proofs.DirectionReadersDefs.c9`，其中主干组合相等定理给的是充分条件、不主张唯一性），
留给 #2296 冻结时定：方向条件加在逐段、整段连接窗还是不设；读起笔方向、收笔方向还是净价格方向（及相应合取组合）。
[017:60] 因为某种类型的走势完成以后就会转化为其他类型的走势，对于下跌的走势来说，一旦完成，只能转化为上涨与盘整，因此，一旦能把握下跌走势转化的关节点买入，就在市场中占据了一个最有利的位置，而这个买点，就是前面反复强调的“第一类买点”；
[053:28] 第一类买卖点，就是该级别的背驰点，这足以应付最大多数的情况，但有一种情况是不可以的，就是前面反复强调的小级别转大级别的情况。 -/
```

### 3. `formal_math/Chan/Defs/Dynamics/Divergence.lean`：`Chan.Defs.Dynamics.divJudge`

改前（基线第 205 至 212 行）：
```lean
/-- #2322 K-2/K-4/K-5/K-6：复用 M15 传入的分解及末枢，不再分解或复验一类点结构。
取离开段收笔方向 `d.closingDir? j`：深度 0 恒等于 `Seg.dir`，深度 ≥ 1 时偶数块的
收笔方向与起笔方向相反。与 M15 `firstPoint` 的收笔方向门一致：`isFirstBuy` 判底背驰。
`prev` 依赖 `d.ledger.centers` 的时间序；b 由两枢之间的全部连接段合成，`i` 不参与求值。
c 从末枢结束处的第一段起，到第 `j` 段终点（含）；价格只读截至该终点的前缀。
依据契约 S1–S5，不重复检查在线 `progresses` 守卫。
[033:26] 「对a+A+b+B+c，背驰的大概意思就是c段的力度比b的小了。」
-/
```

改后（头提交第 205 至 221 行）：
```lean
/-- #2322 K-2/K-4/K-5/K-6：复用 M15 传入的分解及末枢，不再分解或复验一类点结构。
取离开段收笔方向 `d.closingDir? j`：深度 0 恒等于 `Seg.dir`，深度 ≥ 1 时偶数块的
收笔方向与起笔方向相反。与 M15 `firstPoint` 的收笔方向门一致：`isFirstBuy` 判底背驰。
`prev` 依赖 `d.ledger.centers` 的时间序；b 由两枢之间的全部连接段合成，`i` 不参与求值。
c 从末枢结束处的第一段起，到第 `j` 段终点（含）；价格只读截至该终点的前缀。
依据契约 S1–S5，不重复检查在线 `progresses` 守卫。
方向读取现状（#2555、#2570）：本函数按 #2320 裁定四取离开段收笔方向 `Chan.Defs.Signal.Decomposition.closingDir?`
作为极性（#2555 未重开此项既有裁定），并以末两枢之间的整段连接窗构造比较段 `b`、与传入的连接段下标无关
（规格见 `Chan.Defs.Dynamics.DivJudgeIndepOfIndex`）；而在调用方 `Chan.Defs.Signal.firstPoint` 中，
连接段方向门是逐段读取连接段起笔方向 `Chan.Defs.Alt.Seg.dir`。
连接段的两个未定点原文未定，并列登记（见 `Chan.Proofs.DirectionReadersDefs.firstPointWith`、
`Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq`、`Chan.Proofs.DirectionReadersDefs.firstPointNoConnDir`、
`Chan.Proofs.DirectionReadersDefs.firstPoint_noConnDir`、`Chan.Proofs.DirectionReadersDefs.c9`，
其中主干组合相等定理给的是充分条件、不主张唯一性），留给 #2296 冻结时定：
方向条件加在逐段、整段连接窗还是不设；读起笔方向、收笔方向还是净价格方向（及相应合取组合）。
[033:26] 「对a+A+b+B+c，背驰的大概意思就是c段的力度比b的小了。」
-/
```

### 4. `formal_math/Chan/Defs/Signal/Points.lean`：`Chan.Defs.Signal.oscillationPoint`

改前（基线第 189 至 192 行）：
```lean
/-- 在线版：在触边段结束时即可判断；以最近中枢的阶段与实际终点为准。

[101:42] 注意，只有在这回升的中阴状态下才有第一、二类买点，中阴状态结束后，所有的中枢震荡只存在第三类买卖点以及中枢震荡的买卖点，就不存在第一、二类买卖点了。
-/
```

改后（头提交第 198 至 218 行）：
```lean
/-- 在线版：在触边段结束时即可判断；以最近中枢的阶段与实际终点为准。
方向读取现状与耦合（#2555、#2570）：本函数读取触边段起笔方向 `Chan.Defs.Alt.Seg.dir`
（对应参数化定义与主干组合充分相等见 `Chan.Proofs.DirectionReadersDefs.oscillationPointWith` 与
`Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq`，不主张唯一性）。
在正深度经 `Chan.Defs.Signal.Decomposition.ofTowerStage?` 由采用 `Chan.Defs.Level.CoarseDirPolicy.firstSegment` 的
`Chan.Defs.Level.LevelTower` 取出的分解上，若触边块对应底层段数为偶数（由
`Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd` 等价于起笔与收笔不同）且后面还有粗段
（`0 < cut` 且 `cut < d.steps.length`），则现行在线震荡买卖点为真时，即时后继段的起笔方向门必为假，
从而这一次现行确认版 `Chan.Defs.Signal.isConfirmedOscillationBuy` 或
`Chan.Defs.Signal.isConfirmedOscillationSell` 必为假（见
`Chan.Proofs.DirectionReadersCoupling.tower_even_next_open_eq` 与
`Chan.Proofs.DirectionReadersCoupling.oscillation_open_blocks_confirmation_on_even`；
反过来，触边段改读收笔且存在后继段时该门自动为真，见
`Chan.Proofs.DirectionReadersCoupling.oscillation_close_guarantees_confirmation`）。
以下三个未定点原文未定，并列登记（见 `Chan.Proofs.DirectionReadersDefs.oscillationPointWith`、
`Chan.Proofs.DirectionReadersDefs.confirmedOscBuyWith`、`Chan.Proofs.DirectionReadersDefs.confirmedOscSellWith`），
留给 #2296 冻结时定：在线版触边段读哪个方向量；确认版后继段读哪个方向量；
是否接受在线成立而确认版在偶数触边块上不可用。

[101:42] 注意，只有在这回升的中阴状态下才有第一、二类买点，中阴状态结束后，所有的中枢震荡只存在第三类买卖点以及中枢震荡的买卖点，就不存在第一、二类买卖点了。
-/
```

### 5. `formal_math/Chan/Defs/Signal/Points.lean`：`Chan.Defs.Signal.isConfirmedOscillationBuy` 与 `Chan.Defs.Signal.isConfirmedOscillationSell`

改前（基线第 212 至 218 行）：
```lean
/-- 后继反转段已完成的确认版；不要求前后端点相接。 -/
def isConfirmedOscillationBuy (d : Decomposition P) (cut : Nat) : Bool :=
  isOscillationBuy d cut && (d.steps[cut]?).any (fun s => s.dir == .up)

/-- 后继向下段完成后确认震荡卖点。 -/
def isConfirmedOscillationSell (d : Decomposition P) (cut : Nat) : Bool :=
  isOscillationSell d cut && (d.steps[cut]?).any (fun s => s.dir == .down)
```

改后（头提交第 238 至 270 行）：
```lean
/-- 后继反转段已完成的确认版；不要求前后端点相接。
本函数检查在线版 `Chan.Defs.Signal.isOscillationBuy` 与后继段 `cut` 的起笔方向 `Chan.Defs.Alt.Seg.dir` 为
`Chan.Defs.Alt.Dir.up`（对应参数化定义与主干组合充分相等见
`Chan.Proofs.DirectionReadersDefs.confirmedOscBuyWith` 与
`Chan.Proofs.DirectionReadersDefs.confirmedOscBuyWith_main_eq`，不主张唯一性）。
在正深度经 `Chan.Defs.Signal.Decomposition.ofTowerStage?` 由采用 `Chan.Defs.Level.CoarseDirPolicy.firstSegment` 的
`Chan.Defs.Level.LevelTower` 取出的分解上，若触边块对应底层段数为偶数且后面还有粗段
（`0 < cut` 且 `cut < d.steps.length`），则在线震荡买点为真时，这一次本确认版必为假（见
`Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd`、
`Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq`、
`Chan.Proofs.DirectionReadersCoupling.tower_even_next_open_eq` 与
`Chan.Proofs.DirectionReadersCoupling.oscillation_open_blocks_confirmation_on_even`）。
以下三个未定点原文未定，并列登记，留给 #2296 冻结时定：在线版触边段读哪个方向量；
确认版后继段读哪个方向量；是否接受在线成立而确认版在偶数触边块上不可用。 -/
def isConfirmedOscillationBuy (d : Decomposition P) (cut : Nat) : Bool :=
  isOscillationBuy d cut && (d.steps[cut]?).any (fun s => s.dir == .up)

/-- 后继向下段完成后确认震荡卖点。
本函数检查在线版 `Chan.Defs.Signal.isOscillationSell` 与后继段 `cut` 的起笔方向 `Chan.Defs.Alt.Seg.dir` 为
`Chan.Defs.Alt.Dir.down`（对应参数化定义与主干组合充分相等见
`Chan.Proofs.DirectionReadersDefs.confirmedOscSellWith` 与
`Chan.Proofs.DirectionReadersDefs.confirmedOscSellWith_main_eq`，不主张唯一性）。
在正深度经 `Chan.Defs.Signal.Decomposition.ofTowerStage?` 由采用 `Chan.Defs.Level.CoarseDirPolicy.firstSegment` 的
`Chan.Defs.Level.LevelTower` 取出的分解上，若触边块对应底层段数为偶数且后面还有粗段
（`0 < cut` 且 `cut < d.steps.length`），则在线震荡卖点为真时，这一次本确认版必为假（见
`Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd`、
`Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq`、
`Chan.Proofs.DirectionReadersCoupling.tower_even_next_open_eq` 与
`Chan.Proofs.DirectionReadersCoupling.oscillation_open_blocks_confirmation_on_even`）。
以下三个未定点原文未定，并列登记，留给 #2296 冻结时定：在线版触边段读哪个方向量；
确认版后继段读哪个方向量；是否接受在线成立而确认版在偶数触边块上不可用。 -/
def isConfirmedOscillationSell (d : Decomposition P) (cut : Nat) : Bool :=
  isOscillationSell d cut && (d.steps[cut]?).any (fun s => s.dir == .down)
```

## 三、甲、#2570 第二部分：台账逐条目改前改后原文（`B-1`、`B-4`、`B-13`、`B-19`）

#### B-1（`formal_math/formalization.yaml` 与 `formal_math/HISTORY.md`）

`HISTORY.md` 条目头改前：`- **B-1**（#2323，#2296、#2557 修订）`；改后：`- **B-1**（#2323，#2296、#2557、#2570 修订）`。

改前原有正文末尾不删不改，在末尾追加以下原文（`formalization.yaml` 与 `HISTORY.md` 同句）：
```text
依 #2555 结论与 #2570（PR #2576，合入提交 9e658f8ed2a578e534bd7bb80ae3526a41069411），补记四条与方向读取器无关的一类买卖点恒假定理，以及同级别起收恒等与四段前导折线定理（均在 Chan.Proofs.DirectionReadersReachability）：（1）对任意宇宙 Type u 的线性序价格、任意子规则、任意离开与连接读取器、任意持证分解（Chan.Defs.Signal.Decomposition，不限从塔取出，也不限规范塔）、任意力度判定、买卖侧与切点，在深度 1 下，Chan.Proofs.DirectionReadersReachability.sameLevel0_firstPoint_false（规则为 Chan.Defs.Level.sameLevelRule 0 配任意子规则，该层 rank 恒为 none，无完成块）、Chan.Proofs.DirectionReadersReachability.sameLevelSearchLead0_firstPoint_false（规则为 Chan.Defs.Level.sameLevelSearchLeadRule 0 配任意子规则，该层 rank 恒为 none，无完成块）与 Chan.Proofs.DirectionReadersReachability.sameLevelSearchLead1_firstPoint_false（规则为 Chan.Defs.Level.sameLevelSearchLeadRule 1 配任意子规则，每个合法完成块止于最早种子 s 处的 s + 3，最多含一个中枢）均证得 Chan.Proofs.DirectionReadersDefs.firstPointWith 恒为 false；（2）对宇宙 Type（Type 0）中的线性序价格、任意深度、任意离开与连接读取器、任意持证分解（不限从塔取出，也不限规范塔）、任意力度判定、买卖侧与切点，当规则为 Chan.Defs.Level.noCapRule 时，Chan.Proofs.DirectionReadersReachability.noCap_firstPoint_false 证得 Chan.Proofs.DirectionReadersDefs.firstPointWith 恒为 false（零枢分类为 none，单枢为 some Chan.Defs.Level.TrendKind.consolidation，至少两枢时完成块内首对中枢的教义外缘 Chan.Defs.Center.zZone 不严格分离而使 Chan.Defs.Level.classifyTrend 返回 none，不陈述任意非首中枢外缘相交）；上述四条结合 Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq（取主干读取器组合为充分条件，不主张唯一性）均推出主干 Chan.Defs.Signal.firstPoint 在各自范围内恒为 false，其对规则选型的含义留给 #2296 冻结时考量；（3）Chan.Proofs.DirectionReadersReachability.sameLevel0_open_eq_close 证得对任意宇宙 Type u 的线性序价格、任意子规则、任意合法塔（Chan.Defs.Level.ValidDecomp 为 true，规则为 Chan.Defs.Level.sameLevelRule 0 配该子规则，方向策略 Chan.Defs.Level.CoarseDirPolicy.firstSegment）经 Chan.Defs.Signal.Decomposition.ofTowerStage? 在深度 1 提取的分解，每一有效段上 Chan.Proofs.DirectionReadersDefs.readOpen 与 Chan.Proofs.DirectionReadersDefs.readClose 相等；（4）与 #2487 相关，Chan.Proofs.DirectionReadersReachability.searchLead_zigzag_len4_price_eq_close 证得对任意宇宙 Type u 的线性序价格与共端折线 Chan.Defs.Alt.Zigzag，在起点后至少余 4 段、前三段不成核（Chan.Defs.Center.CanSeedCenter 为 false）、各段端价等于折线端点且包络严格非退化的前提下，经 Chan.Defs.Level.BlockRule.coarsen 按 Chan.Defs.Level.CoarseDirPolicy.firstSegment 得到的 4 段前导粗化段，其净价方向 Chan.Defs.Alt.Seg.priceDir? 等于这四个输入段中末段的方向且等于其起笔方向 Chan.Defs.Alt.Seg.dir 的反向。
```

改前完整 `history_revision` 原文（`formalization.yaml`）：
```text
统一高一级中枢定义为三个连续本级别走势类型存在公共重叠，并在 #2296 冻结时保留三套独立 BlockRule 实例（carryNineRule、noCapRule、sameLevelRule；后续依 #2515 与 #2539 并列新增 cleanSplitRule 与 sameLevelSearchLeadRule），三条规则的闭合路径各自独立：carryNineRule 经 carryClass 与 carryScore 闭合，将九段封顶（单段脱核档下普通封顶块可记 some 0）与真正升级（nineAt 检验九段延伸且三段粗化三凸包共交，或未命中首核九段封顶分支时的途径二 earlyTimingPullback 经 departureIndex? / Center.thirdAt 定位离开并在块尾由 Chan.Defs.Level.expandsWith 按教义外缘 Center.zZone 判定前后枢波动区间重叠，同时校验 blockExtWithin：块内每个起点的连续延伸长度不超过界，限的是单个核的连续延伸而不是块的总长，合并前后枢的块总长可以达到或超过九段）分开，块尾早于首核九段封顶位置（j < seed + 9）且无途径二升级时按 timing 档以单段脱核（coreBroken，¬ z.extendsWith leave）或三段成核（seeded，j = seed + 3）闭合为普通块，不调用 firstBreakOrExpand?；noCapRule 经 completesUncapped 调用在线闭合扫描器 firstOnlineBreakOrExpand?（逐前缀调用 Chan.Defs.Level.firstBreakOrExpand?，传入 requireThird = false），由正式 Center.thirdAt 或 !requireThird 的扩展闭合分支（调用 hasExpansionAfter 与 Chan.Defs.Level.expandsWith，并同样要求 k ≤ z.stop 且 z.start + 3 ≤ k 以封死四段旁路与切点后移）确定切点；sameLevelRule 在目标层深 atDepth 以三段成核（j = i + 3 且 Center.window? 非空）直接闭合，其下委托调用方指定的 subRule，其上不再分解。按 #2296 语义裁定第 1 项保持架构不改（塔底 AltSeq、上层 List (Seg P) 不要求交替、级别规则为 BlockRule 参数、Chan/Defs/Base/Instance.lean 四基底不变），按语义裁定第 2 项正式第三类事件取 Center.thirdAt，固定首对对照读法 F1 移出 Chan/Defs 置审计层且不与 Center.thirdAt 互相兜底。#2296 冻结时未裁事项登记（下列三项均已结项）：（3）规范塔存在性需要什么前提（w2-2296-semantic.md:272 语义裁定未裁）：FM-规范塔存在性（#2475）已结论，落地在 #2486（详见 B-4、B-32；前导段读法已由 #2487 结论，见本条末）；（7）无上限规则在不保证交替或共端的上层段列上的三处（k = z.stop 时 firstSeedFrom xs (k + 1) 跳过以离开段起步的中枢；与默认规则途径二对离开位置回答不一致；hasExpansionAfter 未限同侧，锚 2296-expand-branch-proof/REPORT.md:100），经 FM-noCapRule 上层语义（#2477）结论：三处行为在规范塔粗化出的上层段列上可达；候选修法归并为七个，主干五项接口律、局部规范塔存在唯一与已确认块尾的前缀稳定都淘汰不了，按原文也不能无条件排除其中任何一个，默认保持现行的 noCapRule，其余六个登记为可选读法；（9）firstBreakOrExpand? 外层循环（CarryNine.lean:91）收紧到 [z.stop - 1, z.stop] 两个候选位置后与现行定义全域逐点相等，等价定理已由 #2480 的 PR #2501 移入 Chan/Proofs/ScanLoopTight.lean；定义体保持现行未改。依 #2476 与 #2515，在 Chan/Defs/Level/CleanSplit.lean 新增块规则实例 cleanSplitRule，与现行 carryNineRule 并列，不替换现行、不设默认：当重建状态为初始态、首核处九段同核窗口与 nineAt 成立，且按 3+3+3 分段的三组在主干闭区间口径下各自满足 Center.CanSeedCenter（即 cleanNineAt 成立）时，将这九段连同首核前导段依次切成三块，三块结束后沿用 RestartPolicy.afterNine 从 s + 9 重新起算；在初始态，若首核 s 处的九段同核窗口成立但有一组不成核，则沿用现行默认档，将 [i, s+9) 记成一块（与旧教义严格不等口径的差异登记于 #2476）；从 fresh 步进时，若已找到首核且其九段同核窗口不成立，只有首核已脱核才允许该步保持 fresh；从 last e3 走到 e3 则直接回到 fresh；在初始态且当前块首不触发三分两个前件下与现行默认档给出相同的 rank 与 confirmed（充分条件，Chan.Proofs.CleanSplit.cleanSplit_eq_carry_of_not_cleanNine），而在规则接口层面的某些非规范历史上存在 7 段反例（ChanTest.CleanSplitWitnesses.witness_interface_gate7）。现行规则把九段升级块记成上一层的一个单位，本规则在三组均成核时将其记成三个单位，两者并列保留；某组不成核时的另两种处置（等到每组成核的 regroupRule 与丢掉不成核子窗的 dropRule）登记为备选读法，其定理与见证在 #2476 的研究与独审目录；扩展触发的升级在上一层的表示无候选通过，维持现行记成一块；按定义构造（017:38）与按相邻两枢波动区间重叠（020:44）两种升级判据不等价（双向见证见 #2476）。依 #2487 与 #2539，在 Chan/Defs/Level/SameLevelSearchLead.lean 新增块规则实例 sameLevelSearchLeadRule，与现行 sameLevelRule 并列，不替换现行、不设默认：目标层从块首向右找最早的三段成核位置，以该核之末为块尾并立即确认，首核之前的段并入这一块；从块首起找不到核则不出块；目标层以下委托子规则，目标层以上不再分解。首三段不成核时前导段的处理，所核原文没有选出唯一读法（#2487）：现行不切与并入首块两种读法并列保留；把不成核的前导记成一个完成的走势块与 017:52 的含枢要求不合，不足三段时另与 017:58 的三段下界不合；前导作为不含中枢的连接单元、前导留在本次分解之外两种读法未被所核原文排除，但不能直接写成现行接口下的块规则或零锚的规范塔，登记为未落地的备选。并入首块的写法里取最早核、单一块尾这一种是结构与工程选择；本实例的下列结论已由 #2542 移入 Chan/Proofs/SameLevelSearchLead.lean（命名空间 Chan.Proofs.SameLevelSearchLead），见证在 ChanTest/SameLevelSearchLeadWitnesses.lean（命名空间 ChanTest.SameLevelSearchLeadWitnesses）：规则级确定性 sameLevelSearchLead_det、合法块至少三段 sameLevelSearchLead_minThree、五项接口律合取 sameLevelSearchLead_interfaceLaws，一般目标深度的版本各以子规则满足同一性质为充分条件，目标深度 0 的版本（sameLevelSearchLead_zero_det、sameLevelSearchLead_zero_minThree、sameLevelSearchLead_zero_interfaceLaws）不带子规则前提；规范塔存在且切点唯一（localCanonical_sameLevelSearchLead_unique，以子规则确定且满足三段下界为充分条件；目标深度 0 的 localCanonical_sameLevelSearchLead_zero_unique 不带前提）；目标深度 0 上规范塔非空当且仅当从位置 0 起找得到核（sameLevelSearchLead_zero_nonempty_iff）；目标深度 0、同一基底与方向策略下，与 sameLevelRule 的规范塔切点表相等当且仅当从 sameLevelRule 规范行停下的位置起再找不到核（sameLevel_eq_searchLead_zero_iff；停下的位置与规范行的对应见 sameLevel_zero_canonical_row_and_stop），段数不超过 3 时相等（sameLevel_eq_searchLead_zero_of_len_le_3），4 段的分歧见证为 witness_lead4_divergence；共端交替折线上，余量至少四段时当前位置或下一位置成核（zigzag_seed_or_next_seed），找到的首核在当前位置或下一位置（zigzag_firstSeedFrom_le_succ），去掉共端或去掉交替后的反例见 witness_zigzag_premise_counterexamples；并入 1 段前导且首块不是末块时上一层两段起笔同向的 7 段见证为 witness_odd_lead_nonfinal_upper_same_dir7。同族其他写法及其与本实例的比较、与 carryNineRule 入口参数的对照，出处仍是 #2487 的研究与独审目录。依 #2557 与 PR #2563，补充登记三项来自 #2320 的 (a) 类同一输入配置对照见证（均属现行定义回归，不作为双稿等价证明、分离路径最短性证明或原文矛盾）：ChanTest.Closeout2320Regressions.w11c_core_break_without_retest（#2320 见证 W11c）与 ChanTest.Closeout2320Regressions.w13_nocap_continuous_vs_unretested（#2320 见证 W13），在同一单段脱核无回试输入上对比默认档 Chan.Defs.Level.carryNineRule Chan.Defs.Level.CarryNineParams.default（rank 为 some 0）与 Chan.Defs.Level.noCapRule（rank 为 none）；ChanTest.Closeout2320Regressions.w12_same_level_depth_dispatch（#2320 见证 W12），在同一上层输入上对比两种 Chan.Defs.Level.sameLevelRule 配置（目标层设为 0 配 Chan.Defs.Level.noCapRule 返回 none，目标层设为 1 配三段成核档 Chan.Defs.Level.carryNineRule 返回 some 0；另在九段同区间输入上对第 0 层返回 some 2）。
```

改后完整 `history_revision` 原文（`formalization.yaml`）：
```text
统一高一级中枢定义为三个连续本级别走势类型存在公共重叠，并在 #2296 冻结时保留三套独立 BlockRule 实例（carryNineRule、noCapRule、sameLevelRule；后续依 #2515 与 #2539 并列新增 cleanSplitRule 与 sameLevelSearchLeadRule），三条规则的闭合路径各自独立：carryNineRule 经 carryClass 与 carryScore 闭合，将九段封顶（单段脱核档下普通封顶块可记 some 0）与真正升级（nineAt 检验九段延伸且三段粗化三凸包共交，或未命中首核九段封顶分支时的途径二 earlyTimingPullback 经 departureIndex? / Center.thirdAt 定位离开并在块尾由 Chan.Defs.Level.expandsWith 按教义外缘 Center.zZone 判定前后枢波动区间重叠，同时校验 blockExtWithin：块内每个起点的连续延伸长度不超过界，限的是单个核的连续延伸而不是块的总长，合并前后枢的块总长可以达到或超过九段）分开，块尾早于首核九段封顶位置（j < seed + 9）且无途径二升级时按 timing 档以单段脱核（coreBroken，¬ z.extendsWith leave）或三段成核（seeded，j = seed + 3）闭合为普通块，不调用 firstBreakOrExpand?；noCapRule 经 completesUncapped 调用在线闭合扫描器 firstOnlineBreakOrExpand?（逐前缀调用 Chan.Defs.Level.firstBreakOrExpand?，传入 requireThird = false），由正式 Center.thirdAt 或 !requireThird 的扩展闭合分支（调用 hasExpansionAfter 与 Chan.Defs.Level.expandsWith，并同样要求 k ≤ z.stop 且 z.start + 3 ≤ k 以封死四段旁路与切点后移）确定切点；sameLevelRule 在目标层深 atDepth 以三段成核（j = i + 3 且 Center.window? 非空）直接闭合，其下委托调用方指定的 subRule，其上不再分解。按 #2296 语义裁定第 1 项保持架构不改（塔底 AltSeq、上层 List (Seg P) 不要求交替、级别规则为 BlockRule 参数、Chan/Defs/Base/Instance.lean 四基底不变），按语义裁定第 2 项正式第三类事件取 Center.thirdAt，固定首对对照读法 F1 移出 Chan/Defs 置审计层且不与 Center.thirdAt 互相兜底。#2296 冻结时未裁事项登记（下列三项均已结项）：（3）规范塔存在性需要什么前提（w2-2296-semantic.md:272 语义裁定未裁）：FM-规范塔存在性（#2475）已结论，落地在 #2486（详见 B-4、B-32；前导段读法已由 #2487 结论，见本条末）；（7）无上限规则在不保证交替或共端的上层段列上的三处（k = z.stop 时 firstSeedFrom xs (k + 1) 跳过以离开段起步的中枢；与默认规则途径二对离开位置回答不一致；hasExpansionAfter 未限同侧，锚 2296-expand-branch-proof/REPORT.md:100），经 FM-noCapRule 上层语义（#2477）结论：三处行为在规范塔粗化出的上层段列上可达；候选修法归并为七个，主干五项接口律、局部规范塔存在唯一与已确认块尾的前缀稳定都淘汰不了，按原文也不能无条件排除其中任何一个，默认保持现行的 noCapRule，其余六个登记为可选读法；（9）firstBreakOrExpand? 外层循环（CarryNine.lean:91）收紧到 [z.stop - 1, z.stop] 两个候选位置后与现行定义全域逐点相等，等价定理已由 #2480 的 PR #2501 移入 Chan/Proofs/ScanLoopTight.lean；定义体保持现行未改。依 #2476 与 #2515，在 Chan/Defs/Level/CleanSplit.lean 新增块规则实例 cleanSplitRule，与现行 carryNineRule 并列，不替换现行、不设默认：当重建状态为初始态、首核处九段同核窗口与 nineAt 成立，且按 3+3+3 分段的三组在主干闭区间口径下各自满足 Center.CanSeedCenter（即 cleanNineAt 成立）时，将这九段连同首核前导段依次切成三块，三块结束后沿用 RestartPolicy.afterNine 从 s + 9 重新起算；在初始态，若首核 s 处的九段同核窗口成立但有一组不成核，则沿用现行默认档，将 [i, s+9) 记成一块（与旧教义严格不等口径的差异登记于 #2476）；从 fresh 步进时，若已找到首核且其九段同核窗口不成立，只有首核已脱核才允许该步保持 fresh；从 last e3 走到 e3 则直接回到 fresh；在初始态且当前块首不触发三分两个前件下与现行默认档给出相同的 rank 与 confirmed（充分条件，Chan.Proofs.CleanSplit.cleanSplit_eq_carry_of_not_cleanNine），而在规则接口层面的某些非规范历史上存在 7 段反例（ChanTest.CleanSplitWitnesses.witness_interface_gate7）。现行规则把九段升级块记成上一层的一个单位，本规则在三组均成核时将其记成三个单位，两者并列保留；某组不成核时的另两种处置（等到每组成核的 regroupRule 与丢掉不成核子窗的 dropRule）登记为备选读法，其定理与见证在 #2476 的研究与独审目录；扩展触发的升级在上一层的表示无候选通过，维持现行记成一块；按定义构造（017:38）与按相邻两枢波动区间重叠（020:44）两种升级判据不等价（双向见证见 #2476）。依 #2487 与 #2539，在 Chan/Defs/Level/SameLevelSearchLead.lean 新增块规则实例 sameLevelSearchLeadRule，与现行 sameLevelRule 并列，不替换现行、不设默认：目标层从块首向右找最早的三段成核位置，以该核之末为块尾并立即确认，首核之前的段并入这一块；从块首起找不到核则不出块；目标层以下委托子规则，目标层以上不再分解。首三段不成核时前导段的处理，所核原文没有选出唯一读法（#2487）：现行不切与并入首块两种读法并列保留；把不成核的前导记成一个完成的走势块与 017:52 的含枢要求不合，不足三段时另与 017:58 的三段下界不合；前导作为不含中枢的连接单元、前导留在本次分解之外两种读法未被所核原文排除，但不能直接写成现行接口下的块规则或零锚的规范塔，登记为未落地的备选。并入首块的写法里取最早核、单一块尾这一种是结构与工程选择；本实例的下列结论已由 #2542 移入 Chan/Proofs/SameLevelSearchLead.lean（命名空间 Chan.Proofs.SameLevelSearchLead），见证在 ChanTest/SameLevelSearchLeadWitnesses.lean（命名空间 ChanTest.SameLevelSearchLeadWitnesses）：规则级确定性 sameLevelSearchLead_det、合法块至少三段 sameLevelSearchLead_minThree、五项接口律合取 sameLevelSearchLead_interfaceLaws，一般目标深度的版本各以子规则满足同一性质为充分条件，目标深度 0 的版本（sameLevelSearchLead_zero_det、sameLevelSearchLead_zero_minThree、sameLevelSearchLead_zero_interfaceLaws）不带子规则前提；规范塔存在且切点唯一（localCanonical_sameLevelSearchLead_unique，以子规则确定且满足三段下界为充分条件；目标深度 0 的 localCanonical_sameLevelSearchLead_zero_unique 不带前提）；目标深度 0 上规范塔非空当且仅当从位置 0 起找得到核（sameLevelSearchLead_zero_nonempty_iff）；目标深度 0、同一基底与方向策略下，与 sameLevelRule 的规范塔切点表相等当且仅当从 sameLevelRule 规范行停下的位置起再找不到核（sameLevel_eq_searchLead_zero_iff；停下的位置与规范行的对应见 sameLevel_zero_canonical_row_and_stop），段数不超过 3 时相等（sameLevel_eq_searchLead_zero_of_len_le_3），4 段的分歧见证为 witness_lead4_divergence；共端交替折线上，余量至少四段时当前位置或下一位置成核（zigzag_seed_or_next_seed），找到的首核在当前位置或下一位置（zigzag_firstSeedFrom_le_succ），去掉共端或去掉交替后的反例见 witness_zigzag_premise_counterexamples；并入 1 段前导且首块不是末块时上一层两段起笔同向的 7 段见证为 witness_odd_lead_nonfinal_upper_same_dir7。同族其他写法及其与本实例的比较、与 carryNineRule 入口参数的对照，出处仍是 #2487 的研究与独审目录。依 #2557 与 PR #2563，补充登记三项来自 #2320 的 (a) 类同一输入配置对照见证（均属现行定义回归，不作为双稿等价证明、分离路径最短性证明或原文矛盾）：ChanTest.Closeout2320Regressions.w11c_core_break_without_retest（#2320 见证 W11c）与 ChanTest.Closeout2320Regressions.w13_nocap_continuous_vs_unretested（#2320 见证 W13），在同一单段脱核无回试输入上对比默认档 Chan.Defs.Level.carryNineRule Chan.Defs.Level.CarryNineParams.default（rank 为 some 0）与 Chan.Defs.Level.noCapRule（rank 为 none）；ChanTest.Closeout2320Regressions.w12_same_level_depth_dispatch（#2320 见证 W12），在同一上层输入上对比两种 Chan.Defs.Level.sameLevelRule 配置（目标层设为 0 配 Chan.Defs.Level.noCapRule 返回 none，目标层设为 1 配三段成核档 Chan.Defs.Level.carryNineRule 返回 some 0；另在九段同区间输入上对第 0 层返回 some 2）。依 #2555 结论与 #2570（PR #2576，合入提交 9e658f8ed2a578e534bd7bb80ae3526a41069411），补记四条与方向读取器无关的一类买卖点恒假定理，以及同级别起收恒等与四段前导折线定理（均在 Chan.Proofs.DirectionReadersReachability）：（1）对任意宇宙 Type u 的线性序价格、任意子规则、任意离开与连接读取器、任意持证分解（Chan.Defs.Signal.Decomposition，不限从塔取出，也不限规范塔）、任意力度判定、买卖侧与切点，在深度 1 下，Chan.Proofs.DirectionReadersReachability.sameLevel0_firstPoint_false（规则为 Chan.Defs.Level.sameLevelRule 0 配任意子规则，该层 rank 恒为 none，无完成块）、Chan.Proofs.DirectionReadersReachability.sameLevelSearchLead0_firstPoint_false（规则为 Chan.Defs.Level.sameLevelSearchLeadRule 0 配任意子规则，该层 rank 恒为 none，无完成块）与 Chan.Proofs.DirectionReadersReachability.sameLevelSearchLead1_firstPoint_false（规则为 Chan.Defs.Level.sameLevelSearchLeadRule 1 配任意子规则，每个合法完成块止于最早种子 s 处的 s + 3，最多含一个中枢）均证得 Chan.Proofs.DirectionReadersDefs.firstPointWith 恒为 false；（2）对宇宙 Type（Type 0）中的线性序价格、任意深度、任意离开与连接读取器、任意持证分解（不限从塔取出，也不限规范塔）、任意力度判定、买卖侧与切点，当规则为 Chan.Defs.Level.noCapRule 时，Chan.Proofs.DirectionReadersReachability.noCap_firstPoint_false 证得 Chan.Proofs.DirectionReadersDefs.firstPointWith 恒为 false（零枢分类为 none，单枢为 some Chan.Defs.Level.TrendKind.consolidation，至少两枢时完成块内首对中枢的教义外缘 Chan.Defs.Center.zZone 不严格分离而使 Chan.Defs.Level.classifyTrend 返回 none，不陈述任意非首中枢外缘相交）；上述四条结合 Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq（取主干读取器组合为充分条件，不主张唯一性）均推出主干 Chan.Defs.Signal.firstPoint 在各自范围内恒为 false，其对规则选型的含义留给 #2296 冻结时考量；（3）Chan.Proofs.DirectionReadersReachability.sameLevel0_open_eq_close 证得对任意宇宙 Type u 的线性序价格、任意子规则、任意合法塔（Chan.Defs.Level.ValidDecomp 为 true，规则为 Chan.Defs.Level.sameLevelRule 0 配该子规则，方向策略 Chan.Defs.Level.CoarseDirPolicy.firstSegment）经 Chan.Defs.Signal.Decomposition.ofTowerStage? 在深度 1 提取的分解，每一有效段上 Chan.Proofs.DirectionReadersDefs.readOpen 与 Chan.Proofs.DirectionReadersDefs.readClose 相等；（4）与 #2487 相关，Chan.Proofs.DirectionReadersReachability.searchLead_zigzag_len4_price_eq_close 证得对任意宇宙 Type u 的线性序价格与共端折线 Chan.Defs.Alt.Zigzag，在起点后至少余 4 段、前三段不成核（Chan.Defs.Center.CanSeedCenter 为 false）、各段端价等于折线端点且包络严格非退化的前提下，经 Chan.Defs.Level.BlockRule.coarsen 按 Chan.Defs.Level.CoarseDirPolicy.firstSegment 得到的 4 段前导粗化段，其净价方向 Chan.Defs.Alt.Seg.priceDir? 等于这四个输入段中末段的方向且等于其起笔方向 Chan.Defs.Alt.Seg.dir 的反向。
```

#### B-4（`formal_math/formalization.yaml` 与 `formal_math/HISTORY.md`）

`HISTORY.md` 条目头改前：`- **B-4**（#2323，#2296 修订）`；改后：`- **B-4**（#2323，#2296、#2570 修订）`。

改前原有正文末尾不删不改，在末尾追加以下原文（`formalization.yaml` 与 `HISTORY.md` 同句）：
```text
依 #2555 结论与 #2570（PR #2576，合入提交 9e658f8ed2a578e534bd7bb80ae3526a41069411），补记 F2 约定、衔接交替律与奇偶充要已证状态（回应 #2320 裁定一第 1.6 节）及方向读取结构定理：（1）F2 约定：Chan.Defs.Signal.Decomposition.closingDir? 仅在深度 0 时由 Chan.Defs.Signal.Decomposition.closingAtBase 强制等于起笔方向（见 Chan.Proofs.DirectionReadersStructure.depth0_close_eq_open），深度至少为 1 时直接构造可以任填（如 Chan.Proofs.RealEndpoints.frame_iff 反向构造与 ChanTest 若干辅助构造在任意深度将收笔填成起笔，相关定理未声称高层收笔与塔一致，不能用来认证高层信号用了塔的真实收笔）；经 Chan.Defs.Signal.Decomposition.ofTowerStage? 从 Chan.Defs.Level.LevelTower 提取的分解，其收笔由塔决定（见 Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq）。结构体不改，此后凡声称塔上性质的新定理须在前提中带上 Chan.Defs.Signal.Decomposition.ofTowerStage? 提取等式或所需衔接条件（注意衔接条件本身不约束没有后继的末段）；若日后将收笔下沉为段字段，粗化必须递归传递块内末子段的收笔而非末子段的起笔（在规范塔 ChanTest.Fm2555OscReachabilityWitnesses.tCN_sd_may_t 第二层两者不同的见证见 ChanTest.Fm2555MatrixAndExtraWitnesses.extra_f2Deep）；是否收紧该字段留给 #2296 冻结时定。（2）回应 #2320 裁定一第 1.6 节两条待证定理：其一，底层方向交替且经 Chan.Defs.Level.BlockRule.coarsen 按 Chan.Defs.Level.CoarseDirPolicy.firstSegment 生成切行时，粗段严格交替当且仅当每个非末块长为奇数，已由 ChanTest.Fm10bParity.O1 证出；其二，衔接交替律与起收奇偶充要已对任意宇宙 Type u 的线性序价格、任意块规则、任意交替基底与任意采用 Chan.Defs.Level.CoarseDirPolicy.firstSegment 的 Chan.Defs.Level.LevelTower（不要求规范塔，也不要求价格共端）在正深度经 Chan.Defs.Signal.Decomposition.ofTowerStage? 成功提取的分解证出：Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd 证得对每一有效段，起笔方向 Chan.Proofs.DirectionReadersDefs.readOpen 等于收笔方向 Chan.Proofs.DirectionReadersDefs.readClose 当且仅当对应切点行相邻两切点之差为奇数（奇数块上净价格方向仍可与起收不同，规范塔深度 1 分解见证见 ChanTest.Fm2555StructureWitnesses.odd3_zigzag_flat_price_ne_open 与 ChanTest.Fm2555StructureWitnesses.odd5_zigzag_lead_price_opp_open；另加净价与起笔同向前提则七个单段读取器相等，见 Chan.Proofs.DirectionReadersStructure.tower_all_seven_agree_on_odd_aligned），Chan.Proofs.DirectionReadersStructure.tower_seam_alternates 证得任意相邻两个有效上层段满足前段收笔等于后段起笔的反向，与块长奇偶无关。（3）其余方向读取一般性结构定理（均在 Chan.Proofs.DirectionReadersStructure）：深度 0 一致定理 Chan.Proofs.DirectionReadersStructure.depth0_openClose_eq_open 与 Chan.Proofs.DirectionReadersStructure.depth0_all_seven_agree_of_aligned（深度 0 平端净价反例见 ChanTest.Fm2555StructureWitnesses.depth0_flat_price_ne_open）；七读取器逐对一致域表 Chan.Proofs.DirectionReadersStructure.agreement_exactRow；成对镜像分解 Chan.Proofs.DirectionReadersStructure.IsDualDecomp 下七个单段读取器的镜像等变（Chan.Proofs.DirectionReadersStructure.readOpen_mirror、Chan.Proofs.DirectionReadersStructure.readClose_mirror、Chan.Proofs.DirectionReadersStructure.readPrice_mirror、Chan.Proofs.DirectionReadersStructure.readOpenClose_mirror、Chan.Proofs.DirectionReadersStructure.readOpenPrice_mirror、Chan.Proofs.DirectionReadersStructure.readClosePrice_mirror、Chan.Proofs.DirectionReadersStructure.readAllThree_mirror；平端偏多约定破坏镜像的反例见 ChanTest.Fm2555StructureWitnesses.readPriceBiasUp_not_mirrorEquiv，被排除的是平端偏多约定而非 C1 至 C9）；以及深度 1 且首行相邻切点间距至少为 3（Chan.Proofs.DirectionReadersStructure.RowMin）下的四个底层段数下界（Chan.Proofs.DirectionReadersStructure.min_base_len_block_three、Chan.Proofs.DirectionReadersStructure.min_base_len_open_ne_close_block、Chan.Proofs.DirectionReadersStructure.min_base_len_oscillation_nine、Chan.Proofs.DirectionReadersStructure.min_base_len_oscillation_open_ne_close；4 段块见证见 ChanTest.Fm2555StructureWitnesses.shortest4_all_three_distinct 与 ChanTest.Fm2555StructureWitnesses.shortest4_open_eq_price_ne_close）。
```

改前完整 `history_revision` 原文（`formalization.yaml`）：
```text
区分合法分解集合（ValidDecomp）与局部规范分解谓词 Chan.Defs.Level.IsLocalCanonical（无默认求解器，删去“默认取 can(w)”表述）：Signal/Points.lean 买卖点谓词显式接收调用方传入的 Decomposition，IsLocalCanonical 逐层经 Chan.Defs.Level.BlockRule.ends 与 Chan.Defs.Level.BlockRule.preferred 检验非顶层的唯一占优块尾与从末切点起的尾部穷尽，塔顶条款已按 #2475 结论（落地在 #2486）改为只查起点 0 不再成块；IsCanonical 与 LocalCanonicalDecomp 的含义随之放宽（塔顶尾部可含从非零起点能成块的段），而其语句锁条目不变。按 #2296 语义裁定第 3 项，在线确认仅由 BlockRule.confirmed 给出，与离线全局偏好 GlobalPref（IsGlobalCanonical / IsGlobalCanonicalBy）严格分离；离线偏好选出的分解不产生在线确认、不修订已确认切点，099:26「必须保证中枢的确立，在这前提下，可以根据结合律，使得连接中枢的走势保持最完美的形态」仅入 GlobalPref 作为本包保守选择。项（3）规范塔存在性需要什么前提（w2-2296-semantic.md:272 语义裁定未裁）经 FM-规范塔存在性（#2475）结论，落地在 #2486：旧条款（塔顶查全部起点）下，无上限规则、同级别规则与九段规则八组参数中的六组（含默认档）有无塔反例（仅 seeded 且开启前导搜索的两组对任意线序载体与有限交替段列有唯一旧塔）；新条款（塔顶只查起点 0）下，三条现行规则（任意九段参数、无上限规则、以九段或无上限为委托的任意目标深度同级别规则）在任意有限交替段列上存在唯一规范塔（不要求共端；无上限规则及其委托限 Type 0；同级别规则对一般子规则的提升须子规则满足确定性与三段下界；旧条款有塔时新旧塔切点相同）；新塔可以是空塔，规则侧前导段读法已由 #2487 结论（现行不切与并入首块并列，见 B-1）；上述规范塔存在唯一、五项接口律及旧条款对照的证明已由 #2486 的第二张 PR（#2490）移入 Chan/Proofs/。依 #2476 与 #2515，Chan/Defs/Level/CleanSplit.lean 新增块规则实例 cleanSplitRule 及其运行所需定义，只增加声明，不替换现行规则，CarryNineParams.default 默认参数与既有声明均不动，无默认求解器的口径不变。
```

改后完整 `history_revision` 原文（`formalization.yaml`）：
```text
区分合法分解集合（ValidDecomp）与局部规范分解谓词 Chan.Defs.Level.IsLocalCanonical（无默认求解器，删去“默认取 can(w)”表述）：Signal/Points.lean 买卖点谓词显式接收调用方传入的 Decomposition，IsLocalCanonical 逐层经 Chan.Defs.Level.BlockRule.ends 与 Chan.Defs.Level.BlockRule.preferred 检验非顶层的唯一占优块尾与从末切点起的尾部穷尽，塔顶条款已按 #2475 结论（落地在 #2486）改为只查起点 0 不再成块；IsCanonical 与 LocalCanonicalDecomp 的含义随之放宽（塔顶尾部可含从非零起点能成块的段），而其语句锁条目不变。按 #2296 语义裁定第 3 项，在线确认仅由 BlockRule.confirmed 给出，与离线全局偏好 GlobalPref（IsGlobalCanonical / IsGlobalCanonicalBy）严格分离；离线偏好选出的分解不产生在线确认、不修订已确认切点，099:26「必须保证中枢的确立，在这前提下，可以根据结合律，使得连接中枢的走势保持最完美的形态」仅入 GlobalPref 作为本包保守选择。项（3）规范塔存在性需要什么前提（w2-2296-semantic.md:272 语义裁定未裁）经 FM-规范塔存在性（#2475）结论，落地在 #2486：旧条款（塔顶查全部起点）下，无上限规则、同级别规则与九段规则八组参数中的六组（含默认档）有无塔反例（仅 seeded 且开启前导搜索的两组对任意线序载体与有限交替段列有唯一旧塔）；新条款（塔顶只查起点 0）下，三条现行规则（任意九段参数、无上限规则、以九段或无上限为委托的任意目标深度同级别规则）在任意有限交替段列上存在唯一规范塔（不要求共端；无上限规则及其委托限 Type 0；同级别规则对一般子规则的提升须子规则满足确定性与三段下界；旧条款有塔时新旧塔切点相同）；新塔可以是空塔，规则侧前导段读法已由 #2487 结论（现行不切与并入首块并列，见 B-1）；上述规范塔存在唯一、五项接口律及旧条款对照的证明已由 #2486 的第二张 PR（#2490）移入 Chan/Proofs/。依 #2476 与 #2515，Chan/Defs/Level/CleanSplit.lean 新增块规则实例 cleanSplitRule 及其运行所需定义，只增加声明，不替换现行规则，CarryNineParams.default 默认参数与既有声明均不动，无默认求解器的口径不变。依 #2555 结论与 #2570（PR #2576，合入提交 9e658f8ed2a578e534bd7bb80ae3526a41069411），补记 F2 约定、衔接交替律与奇偶充要已证状态（回应 #2320 裁定一第 1.6 节）及方向读取结构定理：（1）F2 约定：Chan.Defs.Signal.Decomposition.closingDir? 仅在深度 0 时由 Chan.Defs.Signal.Decomposition.closingAtBase 强制等于起笔方向（见 Chan.Proofs.DirectionReadersStructure.depth0_close_eq_open），深度至少为 1 时直接构造可以任填（如 Chan.Proofs.RealEndpoints.frame_iff 反向构造与 ChanTest 若干辅助构造在任意深度将收笔填成起笔，相关定理未声称高层收笔与塔一致，不能用来认证高层信号用了塔的真实收笔）；经 Chan.Defs.Signal.Decomposition.ofTowerStage? 从 Chan.Defs.Level.LevelTower 提取的分解，其收笔由塔决定（见 Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq）。结构体不改，此后凡声称塔上性质的新定理须在前提中带上 Chan.Defs.Signal.Decomposition.ofTowerStage? 提取等式或所需衔接条件（注意衔接条件本身不约束没有后继的末段）；若日后将收笔下沉为段字段，粗化必须递归传递块内末子段的收笔而非末子段的起笔（在规范塔 ChanTest.Fm2555OscReachabilityWitnesses.tCN_sd_may_t 第二层两者不同的见证见 ChanTest.Fm2555MatrixAndExtraWitnesses.extra_f2Deep）；是否收紧该字段留给 #2296 冻结时定。（2）回应 #2320 裁定一第 1.6 节两条待证定理：其一，底层方向交替且经 Chan.Defs.Level.BlockRule.coarsen 按 Chan.Defs.Level.CoarseDirPolicy.firstSegment 生成切行时，粗段严格交替当且仅当每个非末块长为奇数，已由 ChanTest.Fm10bParity.O1 证出；其二，衔接交替律与起收奇偶充要已对任意宇宙 Type u 的线性序价格、任意块规则、任意交替基底与任意采用 Chan.Defs.Level.CoarseDirPolicy.firstSegment 的 Chan.Defs.Level.LevelTower（不要求规范塔，也不要求价格共端）在正深度经 Chan.Defs.Signal.Decomposition.ofTowerStage? 成功提取的分解证出：Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd 证得对每一有效段，起笔方向 Chan.Proofs.DirectionReadersDefs.readOpen 等于收笔方向 Chan.Proofs.DirectionReadersDefs.readClose 当且仅当对应切点行相邻两切点之差为奇数（奇数块上净价格方向仍可与起收不同，规范塔深度 1 分解见证见 ChanTest.Fm2555StructureWitnesses.odd3_zigzag_flat_price_ne_open 与 ChanTest.Fm2555StructureWitnesses.odd5_zigzag_lead_price_opp_open；另加净价与起笔同向前提则七个单段读取器相等，见 Chan.Proofs.DirectionReadersStructure.tower_all_seven_agree_on_odd_aligned），Chan.Proofs.DirectionReadersStructure.tower_seam_alternates 证得任意相邻两个有效上层段满足前段收笔等于后段起笔的反向，与块长奇偶无关。（3）其余方向读取一般性结构定理（均在 Chan.Proofs.DirectionReadersStructure）：深度 0 一致定理 Chan.Proofs.DirectionReadersStructure.depth0_openClose_eq_open 与 Chan.Proofs.DirectionReadersStructure.depth0_all_seven_agree_of_aligned（深度 0 平端净价反例见 ChanTest.Fm2555StructureWitnesses.depth0_flat_price_ne_open）；七读取器逐对一致域表 Chan.Proofs.DirectionReadersStructure.agreement_exactRow；成对镜像分解 Chan.Proofs.DirectionReadersStructure.IsDualDecomp 下七个单段读取器的镜像等变（Chan.Proofs.DirectionReadersStructure.readOpen_mirror、Chan.Proofs.DirectionReadersStructure.readClose_mirror、Chan.Proofs.DirectionReadersStructure.readPrice_mirror、Chan.Proofs.DirectionReadersStructure.readOpenClose_mirror、Chan.Proofs.DirectionReadersStructure.readOpenPrice_mirror、Chan.Proofs.DirectionReadersStructure.readClosePrice_mirror、Chan.Proofs.DirectionReadersStructure.readAllThree_mirror；平端偏多约定破坏镜像的反例见 ChanTest.Fm2555StructureWitnesses.readPriceBiasUp_not_mirrorEquiv，被排除的是平端偏多约定而非 C1 至 C9）；以及深度 1 且首行相邻切点间距至少为 3（Chan.Proofs.DirectionReadersStructure.RowMin）下的四个底层段数下界（Chan.Proofs.DirectionReadersStructure.min_base_len_block_three、Chan.Proofs.DirectionReadersStructure.min_base_len_open_ne_close_block、Chan.Proofs.DirectionReadersStructure.min_base_len_oscillation_nine、Chan.Proofs.DirectionReadersStructure.min_base_len_oscillation_open_ne_close；4 段块见证见 ChanTest.Fm2555StructureWitnesses.shortest4_all_three_distinct 与 ChanTest.Fm2555StructureWitnesses.shortest4_open_eq_price_ne_close）。
```

#### B-13（`formal_math/formalization.yaml` 与 `formal_math/HISTORY.md`）

`HISTORY.md` 条目头改前：`- **B-13**（#2323，#2557 修订）`；改后：`- **B-13**（#2323，#2557、#2570 修订）`。

改前原有正文末尾不删不改，在末尾追加以下原文（`formalization.yaml` 与 `HISTORY.md` 同句）：
```text
依 #2555 结论与 #2570（PR #2576，合入提交 9e658f8ed2a578e534bd7bb80ae3526a41069411），补记触边段与确认版后继段的并列读法、耦合定理与逐规则可达性见证（主干 Chan.Defs.Signal.oscillationPoint、Chan.Defs.Signal.isConfirmedOscillationBuy、Chan.Defs.Signal.isConfirmedOscillationSell 均不改；C1 至 C7 原文未定，并列登记）：（1）未落地参数化定义与主干充分相等定理（在 Chan.Proofs.DirectionReadersDefs）：单段读取器 C1 至 C7 为 Chan.Proofs.DirectionReadersDefs.readOpen、Chan.Proofs.DirectionReadersDefs.readClose、Chan.Proofs.DirectionReadersDefs.readPrice、Chan.Proofs.DirectionReadersDefs.readOpenClose、Chan.Proofs.DirectionReadersDefs.readOpenPrice、Chan.Proofs.DirectionReadersDefs.readClosePrice、Chan.Proofs.DirectionReadersDefs.readAllThree；参数化在线与确认谓词为 Chan.Proofs.DirectionReadersDefs.oscillationPointWith、Chan.Proofs.DirectionReadersDefs.confirmedOscBuyWith、Chan.Proofs.DirectionReadersDefs.confirmedOscSellWith，取 Chan.Proofs.DirectionReadersDefs.readOpen 或 (Chan.Proofs.DirectionReadersDefs.readOpen, Chan.Proofs.DirectionReadersDefs.readOpen) 时与主干逐点相等（Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq、Chan.Proofs.DirectionReadersDefs.confirmedOscBuyWith_main_eq、Chan.Proofs.DirectionReadersDefs.confirmedOscSellWith_main_eq，给出充分条件，不主张唯一性）；镜像等变见 Chan.Proofs.DirectionReadersStructure.oscillationPointWith_mirror（以读取器镜像等变 Chan.Proofs.DirectionReadersStructure.ReaderMirrorEquiv 为充分假设）；相位与买卖侧互斥见 Chan.Proofs.DirectionReadersCoupling.firstPoint_oscillation_disjoint 与 Chan.Proofs.DirectionReadersCoupling.oscillation_buy_sell_disjoint；（2）塔接缝耦合（在正深度经 Chan.Defs.Signal.Decomposition.ofTowerStage? 由采用 Chan.Defs.Level.CoarseDirPolicy.firstSegment 的 Chan.Defs.Level.LevelTower 取出的分解且存在后继段时）：由 Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd、Chan.Proofs.DirectionReadersCoupling.tower_even_next_open_eq 与 Chan.Proofs.DirectionReadersCoupling.oscillation_open_blocks_confirmation_on_even，触边块为偶数长（起收不同）且在线起笔震荡点为真时，即时后继段起笔方向门必为假，故这一次现行确认版必为假（18 段规范塔深度 1 分解见证见 ChanTest.Fm2555CouplingWitnesses.osc_open_blocks_confirmed_witness）；该矛盾可从两头消除而原文未定：仅将确认版后继读法改为收笔或净价可在 23 段规范塔深度 1 分解上恢复确认（ChanTest.Fm2555CouplingWitnesses.osc_next_restore_23segs），反过来触边段改读收笔且存在后继段时，后继起笔方向门自动为真而不再独立筛选（Chan.Proofs.DirectionReadersCoupling.oscillation_close_guarantees_confirmation）；（3）主干五族块规则在规范塔深度 1 分解上的逐规则翻转见证与回归：ChanTest.Fm2555OscReachabilityWitnesses.sameLevel0_osc_flat_9segs（Chan.Defs.Level.sameLevelRule 0 配 Chan.Defs.Level.noCapRule 的 9 段平端折线，起收相等而与净价翻转，配对 9 段下界）、ChanTest.Fm2555OscReachabilityWitnesses.noCap_osc_13segs（Chan.Defs.Level.noCapRule 的 13 段折线）、ChanTest.Fm2555OscReachabilityWitnesses.sameLevelSearchLead0_osc_10segs（Chan.Defs.Level.sameLevelSearchLeadRule 0 配 Chan.Defs.Level.noCapRule 的 10 段折线，配对 10 段下界）、ChanTest.Fm2555OscReachabilityWitnesses.carryNine_all8_and_cleanSplit_osc_reachable（Chan.Defs.Level.carryNineRule 全部八组参数与 Chan.Defs.Level.cleanSplitRule 逐组见证）、ChanTest.Fm2555OscReachabilityWitnesses.sameLevelSearchLead1_delegate_osc_11segs（Chan.Defs.Level.sameLevelSearchLeadRule 1 取具体子规则 Chan.Defs.Level.carryNineRule Chan.Defs.Level.CarryNineParams.default 的 11 段见证）、3x3 布尔矩阵 ChanTest.Fm2555MatrixAndExtraWitnesses.probe_osc_grids，以及数字化回归 ChanTest.Fm2555CasesWitnesses.case054_d0_all_agree 与 ChanTest.Fm2555CasesWitnesses.case054_d1_all_agree（数字是构造选择，不是原文实例的复算，反侧全假核验见 ChanTest.Fm2555MatrixAndExtraWitnesses.extra_negativeCases）；在线版触边段读法、确认版后继段读法及是否接受偶数块上确认版不可用三个未定点留给 #2296 冻结时定。
```

改前完整 `history_revision` 原文（`formalization.yaml`）：
```text
主线买卖点谓词族按中阴阶段（一买卖、二买卖及其后回试点）、中枢震荡阶段（盘整背驰震荡买卖点）、离开阶段（三买卖）分层命名，完备性改写为纯结构起终点覆盖命题，区分名称归并与结构分类。依 #2557 与 PR #2563，补充登记四项来自 #2320 的见证（均属现行定义回归或存在见证，不作为双稿等价证明或分离路径最短性证明）：（1）(b) 类已分设两个观察谓词的已裁接口回归三条：ChanTest.Closeout2320Regressions.w20a_oscillation_waits_for_reversal（#2320 见证 W20a / U-4）、ChanTest.Closeout2320Regressions.w20b_gap_reversal_confirmed（#2320 见证 W20b / U-4）与 ChanTest.Closeout2320Regressions.w20c_sell_touch_unconfirmed（#2320 见证 W20c / U-4），区分已分设的在线震荡观察谓词（Chan.Defs.Signal.isOscillationBuy、Chan.Defs.Signal.isOscillationSell）与确认震荡观察谓词（Chan.Defs.Signal.isConfirmedOscillationBuy、Chan.Defs.Signal.isConfirmedOscillationSell）；（2）(c) 类读法分歧见证一条（归 #2555 结论）：ChanTest.Closeout2320Witnesses.oscillationBuy_flip_reachable（#2320 独审可达性见证，F7），在调用 Chan.Defs.Level.sameLevelSearchLeadRule 的深度 1 规范塔上区分触边段读起笔方向与读收笔方向对震荡买点的影响；按 #2555 结论，触边段读法原文未定、并列登记，主干不改，在线版与确认版各读何种方向量及是否接受偶数块上确认版不可用留给 #2296 冻结时定。
```

改后完整 `history_revision` 原文（`formalization.yaml`）：
```text
主线买卖点谓词族按中阴阶段（一买卖、二买卖及其后回试点）、中枢震荡阶段（盘整背驰震荡买卖点）、离开阶段（三买卖）分层命名，完备性改写为纯结构起终点覆盖命题，区分名称归并与结构分类。依 #2557 与 PR #2563，补充登记四项来自 #2320 的见证（均属现行定义回归或存在见证，不作为双稿等价证明或分离路径最短性证明）：（1）(b) 类已分设两个观察谓词的已裁接口回归三条：ChanTest.Closeout2320Regressions.w20a_oscillation_waits_for_reversal（#2320 见证 W20a / U-4）、ChanTest.Closeout2320Regressions.w20b_gap_reversal_confirmed（#2320 见证 W20b / U-4）与 ChanTest.Closeout2320Regressions.w20c_sell_touch_unconfirmed（#2320 见证 W20c / U-4），区分已分设的在线震荡观察谓词（Chan.Defs.Signal.isOscillationBuy、Chan.Defs.Signal.isOscillationSell）与确认震荡观察谓词（Chan.Defs.Signal.isConfirmedOscillationBuy、Chan.Defs.Signal.isConfirmedOscillationSell）；（2）(c) 类读法分歧见证一条（归 #2555 结论）：ChanTest.Closeout2320Witnesses.oscillationBuy_flip_reachable（#2320 独审可达性见证，F7），在调用 Chan.Defs.Level.sameLevelSearchLeadRule 的深度 1 规范塔上区分触边段读起笔方向与读收笔方向对震荡买点的影响；按 #2555 结论，触边段读法原文未定、并列登记，主干不改，在线版与确认版各读何种方向量及是否接受偶数块上确认版不可用留给 #2296 冻结时定。依 #2555 结论与 #2570（PR #2576，合入提交 9e658f8ed2a578e534bd7bb80ae3526a41069411），补记触边段与确认版后继段的并列读法、耦合定理与逐规则可达性见证（主干 Chan.Defs.Signal.oscillationPoint、Chan.Defs.Signal.isConfirmedOscillationBuy、Chan.Defs.Signal.isConfirmedOscillationSell 均不改；C1 至 C7 原文未定，并列登记）：（1）未落地参数化定义与主干充分相等定理（在 Chan.Proofs.DirectionReadersDefs）：单段读取器 C1 至 C7 为 Chan.Proofs.DirectionReadersDefs.readOpen、Chan.Proofs.DirectionReadersDefs.readClose、Chan.Proofs.DirectionReadersDefs.readPrice、Chan.Proofs.DirectionReadersDefs.readOpenClose、Chan.Proofs.DirectionReadersDefs.readOpenPrice、Chan.Proofs.DirectionReadersDefs.readClosePrice、Chan.Proofs.DirectionReadersDefs.readAllThree；参数化在线与确认谓词为 Chan.Proofs.DirectionReadersDefs.oscillationPointWith、Chan.Proofs.DirectionReadersDefs.confirmedOscBuyWith、Chan.Proofs.DirectionReadersDefs.confirmedOscSellWith，取 Chan.Proofs.DirectionReadersDefs.readOpen 或 (Chan.Proofs.DirectionReadersDefs.readOpen, Chan.Proofs.DirectionReadersDefs.readOpen) 时与主干逐点相等（Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq、Chan.Proofs.DirectionReadersDefs.confirmedOscBuyWith_main_eq、Chan.Proofs.DirectionReadersDefs.confirmedOscSellWith_main_eq，给出充分条件，不主张唯一性）；镜像等变见 Chan.Proofs.DirectionReadersStructure.oscillationPointWith_mirror（以读取器镜像等变 Chan.Proofs.DirectionReadersStructure.ReaderMirrorEquiv 为充分假设）；相位与买卖侧互斥见 Chan.Proofs.DirectionReadersCoupling.firstPoint_oscillation_disjoint 与 Chan.Proofs.DirectionReadersCoupling.oscillation_buy_sell_disjoint；（2）塔接缝耦合（在正深度经 Chan.Defs.Signal.Decomposition.ofTowerStage? 由采用 Chan.Defs.Level.CoarseDirPolicy.firstSegment 的 Chan.Defs.Level.LevelTower 取出的分解且存在后继段时）：由 Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd、Chan.Proofs.DirectionReadersCoupling.tower_even_next_open_eq 与 Chan.Proofs.DirectionReadersCoupling.oscillation_open_blocks_confirmation_on_even，触边块为偶数长（起收不同）且在线起笔震荡点为真时，即时后继段起笔方向门必为假，故这一次现行确认版必为假（18 段规范塔深度 1 分解见证见 ChanTest.Fm2555CouplingWitnesses.osc_open_blocks_confirmed_witness）；该矛盾可从两头消除而原文未定：仅将确认版后继读法改为收笔或净价可在 23 段规范塔深度 1 分解上恢复确认（ChanTest.Fm2555CouplingWitnesses.osc_next_restore_23segs），反过来触边段改读收笔且存在后继段时，后继起笔方向门自动为真而不再独立筛选（Chan.Proofs.DirectionReadersCoupling.oscillation_close_guarantees_confirmation）；（3）主干五族块规则在规范塔深度 1 分解上的逐规则翻转见证与回归：ChanTest.Fm2555OscReachabilityWitnesses.sameLevel0_osc_flat_9segs（Chan.Defs.Level.sameLevelRule 0 配 Chan.Defs.Level.noCapRule 的 9 段平端折线，起收相等而与净价翻转，配对 9 段下界）、ChanTest.Fm2555OscReachabilityWitnesses.noCap_osc_13segs（Chan.Defs.Level.noCapRule 的 13 段折线）、ChanTest.Fm2555OscReachabilityWitnesses.sameLevelSearchLead0_osc_10segs（Chan.Defs.Level.sameLevelSearchLeadRule 0 配 Chan.Defs.Level.noCapRule 的 10 段折线，配对 10 段下界）、ChanTest.Fm2555OscReachabilityWitnesses.carryNine_all8_and_cleanSplit_osc_reachable（Chan.Defs.Level.carryNineRule 全部八组参数与 Chan.Defs.Level.cleanSplitRule 逐组见证）、ChanTest.Fm2555OscReachabilityWitnesses.sameLevelSearchLead1_delegate_osc_11segs（Chan.Defs.Level.sameLevelSearchLeadRule 1 取具体子规则 Chan.Defs.Level.carryNineRule Chan.Defs.Level.CarryNineParams.default 的 11 段见证）、3x3 布尔矩阵 ChanTest.Fm2555MatrixAndExtraWitnesses.probe_osc_grids，以及数字化回归 ChanTest.Fm2555CasesWitnesses.case054_d0_all_agree 与 ChanTest.Fm2555CasesWitnesses.case054_d1_all_agree（数字是构造选择，不是原文实例的复算，反侧全假核验见 ChanTest.Fm2555MatrixAndExtraWitnesses.extra_negativeCases）；在线版触边段读法、确认版后继段读法及是否接受偶数块上确认版不可用三个未定点留给 #2296 冻结时定。
```

#### B-19（`formal_math/formalization.yaml` 与 `formal_math/HISTORY.md`）

`HISTORY.md` 条目头改前：`- **B-19**（#2323，#2557 修订）`；改后：`- **B-19**（#2323，#2557、#2570 修订）`。

改前原有正文末尾不删不改，在末尾追加以下原文（`formalization.yaml` 与 `HISTORY.md` 同句）：
```text
依 #2555 结论与 #2570（PR #2576，合入提交 9e658f8ed2a578e534bd7bb80ae3526a41069411），补记离开段既有裁定与连接段 C1 至 C9 并列读法的定理与见证（主干 Chan.Defs.Signal.firstPoint 与 Chan.Defs.Dynamics.divJudge 均不改）：（1）离开段保留收笔方向 Chan.Defs.Signal.Decomposition.closingDir?，系 #2320 裁定四既有裁定，#2555 未重开；正深度经 Chan.Defs.Signal.Decomposition.ofTowerStage? 由采用 Chan.Defs.Level.CoarseDirPolicy.firstSegment 的 Chan.Defs.Level.LevelTower 取出的分解在存在后继段时，离开段改读起笔在偶数块上会阻塞后继反弹段起笔方向门（Chan.Proofs.DirectionReadersCoupling.firstPoint_leave_open_blocks_rebound_on_even），按现行读收笔则保证后继反弹段起笔方向门为真（Chan.Proofs.DirectionReadersCoupling.firstPoint_leave_close_guarantees_rebound，不保证整套 Chan.Defs.Signal.secondStrength? 成立）；56 段函数输入极性错配见证见 ChanTest.Fm2555CouplingWitnesses.leave_open_vs_divJudge_polarity_witness（其价格表与粗段端价并非同一历史，核验见 ChanTest.Fm2555MatrixAndExtraWitnesses.extra_independentHistory）；（2）连接段现状为 Chan.Defs.Signal.firstPoint 逐段读起笔方向 Chan.Defs.Alt.Seg.dir、而 Chan.Defs.Dynamics.divJudge 比较两枢之间整段连接窗且与传入段下标无关（规格见 Chan.Defs.Dynamics.DivJudgeIndepOfIndex）；未落地参数化候选包含逐段 C1 至 C7（Chan.Proofs.DirectionReadersDefs.firstPointWith）、不设连接段方向门的 C8（Chan.Proofs.DirectionReadersDefs.firstPointNoConnDir、Chan.Proofs.DirectionReadersDefs.firstPoint_noConnDir）与整段连接窗净方向门 C9（Chan.Proofs.DirectionReadersDefs.net、Chan.Proofs.DirectionReadersDefs.c9），原文未定、并列登记；取 (Chan.Proofs.DirectionReadersDefs.readClose, Chan.Proofs.DirectionReadersDefs.readOpen) 时 Chan.Proofs.DirectionReadersDefs.firstPointWith 与主干 Chan.Defs.Signal.firstPoint 逐点相等（Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq，给出充分条件，不主张唯一性）；对宇宙 Type（Type 0）中的线性序价格，C9 蕴含 C8（Chan.Proofs.DirectionReadersDefs.c9_implies_c8），在各完成块末双枢满足整窗净方向与离开收笔一致时二者同真值（Chan.Proofs.DirectionReadersDefs.c9_eq_c8）；镜像等变见 Chan.Proofs.DirectionReadersStructure.firstPointWith_mirror、Chan.Proofs.DirectionReadersStructure.firstPointNoConnDir_mirror（均以读取器镜像等变 Chan.Proofs.DirectionReadersStructure.ReaderMirrorEquiv 为充分假设）与 Chan.Proofs.DirectionReadersStructure.c9_mirror（固定读法，无读取器等变前提）；一买一卖互斥见 Chan.Proofs.DirectionReadersCoupling.firstPoint_buy_sell_disjoint；（3）规范塔深度 1 分解上的逐规则翻转与真实力度见证（塔本身可含两行）：恒真力度下覆盖 Chan.Defs.Level.cleanSplitRule 与 Chan.Defs.Level.carryNineRule 全部八组参数，见 ChanTest.Fm2555TrendReachabilityWitnesses.carryNine_default_and_cleanSplit_firstPoint_33segs（33 段，第 1、2 组与 Chan.Defs.Level.cleanSplitRule）、ChanTest.Fm2555TrendReachabilityWitnesses.carryNine_requireEntry_all4_firstPoint_41segs（41 段，第 3 至 6 组）、ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_t_firstPoint_37segs 与 ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_f_firstPoint_37segs（37 段含退化跳空例，第 7、8 组，兼分离 C8 为真而 C9 为假）、ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_t_joined_79segs 与 ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_f_joined_79segs（79 段非退化共端折线，第 7、8 组，历史核验见 ChanTest.Fm2555TrendReachabilityWitnesses.seeded_joined_79segs_history）、49 段反向分歧见证 ChanTest.Fm2555CouplingWitnesses.conn_open_price_vs_close_witness 以及 C1 至 C9 真值向量核对 ChanTest.Fm2555MatrixAndExtraWitnesses.probe_conn_twoWindows；同一历史绑定 Chan.Defs.Dynamics.DivFrame 并接主干真实 Chan.Defs.Dynamics.divJudge 的见证见 ChanTest.Fm2555BridgeFramesWitnesses.P33.verified_t（33 段默认档：起笔为假，收笔、净价、C8 与 C9 为真）、ChanTest.Fm2555BridgeFramesWitnesses.P49.verified_t（49 段默认档：起笔、净价、C8 与 C9 为真，收笔为假）以及 ChanTest.Fm2555JoinedFrameWitnesses.verified_t 与 ChanTest.Fm2555JoinedFrameWitnesses.verified_f（79 段第 7、8 组：起笔、净价、C8 与 C9 为真，收笔为假）；数字化回归 ChanTest.Fm2555CasesWitnesses.case033_d1_all_agree 的数字为构造选择、非原文实例复算，所用塔 ChanTest.Fm2555CasesWitnesses.tower033_cn 合法但非规范（核验见 ChanTest.Fm2555MatrixAndExtraWitnesses.extra_negativeCases）；另四条与读取器无关的一类买卖点恒假定理（三条深度 1 与 Chan.Defs.Level.noCapRule 任意深度）见 B-1；连接段方向条件加在逐段、整窗还是不设以及读何种方向量两个未定点留给 #2296 冻结时定。
```

改前完整 `history_revision` 原文（`formalization.yaml`）：
```text
背驰比较段规定由规范分解 can(w) 唯一给出，并将力度函数抽象为独立接口（MACD 柱面积作为其具体实现之一）。依 #2557 与 PR #2563，补充登记三项见证（均属现行定义回归或存在见证，不作为双稿等价证明或分离路径最短性证明）：（1）(a) 类同一输入声明对照见证一条：ChanTest.Closeout2322Regressions.w5（#2322 见证 W5 / U-1），在同一输入上对比无向均线力度 Chan.Proxy.maAvgForce 与带号均线力度 Chan.Proxy.maSignedAvgForce（不写成原文矛盾）；（2）(c) 类读法分歧见证两条（归 #2555 结论）：ChanTest.Closeout2320Witnesses.trendFirstBuy_flip_reachable（#2320 独审对 F3 的 86 段规范塔补证，调用 Chan.Defs.Level.carryNineRule）与 ChanTest.Closeout2322Witnesses.wit_firstPoint_connector_dir_asymmetry（#2322 留待项 L6，手构深度 1 合法分解）。F3 在同一座 86 段规范塔上，连接段读起笔时一买为假，改读收笔或净价时为真。L6 在两份手构深度 1 合法分解上保持连接段收笔、净价方向与 Chan.Defs.Dynamics.divJudge 不变，只将第 3 段起笔由向上改为向下，现行 Chan.Defs.Signal.isFirstBuy 在切点 8 由假变真；按 #2555 结论，连接段方向条件加在哪个对象（逐段、整窗或不设）及读哪个方向量均原文未定、并列登记，主干 Chan.Defs.Signal.firstPoint 与 Chan.Defs.Dynamics.divJudge 不改，留给 #2296 冻结时定。
```

改后完整 `history_revision` 原文（`formalization.yaml`）：
```text
背驰比较段规定由规范分解 can(w) 唯一给出，并将力度函数抽象为独立接口（MACD 柱面积作为其具体实现之一）。依 #2557 与 PR #2563，补充登记三项见证（均属现行定义回归或存在见证，不作为双稿等价证明或分离路径最短性证明）：（1）(a) 类同一输入声明对照见证一条：ChanTest.Closeout2322Regressions.w5（#2322 见证 W5 / U-1），在同一输入上对比无向均线力度 Chan.Proxy.maAvgForce 与带号均线力度 Chan.Proxy.maSignedAvgForce（不写成原文矛盾）；（2）(c) 类读法分歧见证两条（归 #2555 结论）：ChanTest.Closeout2320Witnesses.trendFirstBuy_flip_reachable（#2320 独审对 F3 的 86 段规范塔补证，调用 Chan.Defs.Level.carryNineRule）与 ChanTest.Closeout2322Witnesses.wit_firstPoint_connector_dir_asymmetry（#2322 留待项 L6，手构深度 1 合法分解）。F3 在同一座 86 段规范塔上，连接段读起笔时一买为假，改读收笔或净价时为真。L6 在两份手构深度 1 合法分解上保持连接段收笔、净价方向与 Chan.Defs.Dynamics.divJudge 不变，只将第 3 段起笔由向上改为向下，现行 Chan.Defs.Signal.isFirstBuy 在切点 8 由假变真；按 #2555 结论，连接段方向条件加在哪个对象（逐段、整窗或不设）及读哪个方向量均原文未定、并列登记，主干 Chan.Defs.Signal.firstPoint 与 Chan.Defs.Dynamics.divJudge 不改，留给 #2296 冻结时定。依 #2555 结论与 #2570（PR #2576，合入提交 9e658f8ed2a578e534bd7bb80ae3526a41069411），补记离开段既有裁定与连接段 C1 至 C9 并列读法的定理与见证（主干 Chan.Defs.Signal.firstPoint 与 Chan.Defs.Dynamics.divJudge 均不改）：（1）离开段保留收笔方向 Chan.Defs.Signal.Decomposition.closingDir?，系 #2320 裁定四既有裁定，#2555 未重开；正深度经 Chan.Defs.Signal.Decomposition.ofTowerStage? 由采用 Chan.Defs.Level.CoarseDirPolicy.firstSegment 的 Chan.Defs.Level.LevelTower 取出的分解在存在后继段时，离开段改读起笔在偶数块上会阻塞后继反弹段起笔方向门（Chan.Proofs.DirectionReadersCoupling.firstPoint_leave_open_blocks_rebound_on_even），按现行读收笔则保证后继反弹段起笔方向门为真（Chan.Proofs.DirectionReadersCoupling.firstPoint_leave_close_guarantees_rebound，不保证整套 Chan.Defs.Signal.secondStrength? 成立）；56 段函数输入极性错配见证见 ChanTest.Fm2555CouplingWitnesses.leave_open_vs_divJudge_polarity_witness（其价格表与粗段端价并非同一历史，核验见 ChanTest.Fm2555MatrixAndExtraWitnesses.extra_independentHistory）；（2）连接段现状为 Chan.Defs.Signal.firstPoint 逐段读起笔方向 Chan.Defs.Alt.Seg.dir、而 Chan.Defs.Dynamics.divJudge 比较两枢之间整段连接窗且与传入段下标无关（规格见 Chan.Defs.Dynamics.DivJudgeIndepOfIndex）；未落地参数化候选包含逐段 C1 至 C7（Chan.Proofs.DirectionReadersDefs.firstPointWith）、不设连接段方向门的 C8（Chan.Proofs.DirectionReadersDefs.firstPointNoConnDir、Chan.Proofs.DirectionReadersDefs.firstPoint_noConnDir）与整段连接窗净方向门 C9（Chan.Proofs.DirectionReadersDefs.net、Chan.Proofs.DirectionReadersDefs.c9），原文未定、并列登记；取 (Chan.Proofs.DirectionReadersDefs.readClose, Chan.Proofs.DirectionReadersDefs.readOpen) 时 Chan.Proofs.DirectionReadersDefs.firstPointWith 与主干 Chan.Defs.Signal.firstPoint 逐点相等（Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq，给出充分条件，不主张唯一性）；对宇宙 Type（Type 0）中的线性序价格，C9 蕴含 C8（Chan.Proofs.DirectionReadersDefs.c9_implies_c8），在各完成块末双枢满足整窗净方向与离开收笔一致时二者同真值（Chan.Proofs.DirectionReadersDefs.c9_eq_c8）；镜像等变见 Chan.Proofs.DirectionReadersStructure.firstPointWith_mirror、Chan.Proofs.DirectionReadersStructure.firstPointNoConnDir_mirror（均以读取器镜像等变 Chan.Proofs.DirectionReadersStructure.ReaderMirrorEquiv 为充分假设）与 Chan.Proofs.DirectionReadersStructure.c9_mirror（固定读法，无读取器等变前提）；一买一卖互斥见 Chan.Proofs.DirectionReadersCoupling.firstPoint_buy_sell_disjoint；（3）规范塔深度 1 分解上的逐规则翻转与真实力度见证（塔本身可含两行）：恒真力度下覆盖 Chan.Defs.Level.cleanSplitRule 与 Chan.Defs.Level.carryNineRule 全部八组参数，见 ChanTest.Fm2555TrendReachabilityWitnesses.carryNine_default_and_cleanSplit_firstPoint_33segs（33 段，第 1、2 组与 Chan.Defs.Level.cleanSplitRule）、ChanTest.Fm2555TrendReachabilityWitnesses.carryNine_requireEntry_all4_firstPoint_41segs（41 段，第 3 至 6 组）、ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_t_firstPoint_37segs 与 ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_f_firstPoint_37segs（37 段含退化跳空例，第 7、8 组，兼分离 C8 为真而 C9 为假）、ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_t_joined_79segs 与 ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_f_joined_79segs（79 段非退化共端折线，第 7、8 组，历史核验见 ChanTest.Fm2555TrendReachabilityWitnesses.seeded_joined_79segs_history）、49 段反向分歧见证 ChanTest.Fm2555CouplingWitnesses.conn_open_price_vs_close_witness 以及 C1 至 C9 真值向量核对 ChanTest.Fm2555MatrixAndExtraWitnesses.probe_conn_twoWindows；同一历史绑定 Chan.Defs.Dynamics.DivFrame 并接主干真实 Chan.Defs.Dynamics.divJudge 的见证见 ChanTest.Fm2555BridgeFramesWitnesses.P33.verified_t（33 段默认档：起笔为假，收笔、净价、C8 与 C9 为真）、ChanTest.Fm2555BridgeFramesWitnesses.P49.verified_t（49 段默认档：起笔、净价、C8 与 C9 为真，收笔为假）以及 ChanTest.Fm2555JoinedFrameWitnesses.verified_t 与 ChanTest.Fm2555JoinedFrameWitnesses.verified_f（79 段第 7、8 组：起笔、净价、C8 与 C9 为真，收笔为假）；数字化回归 ChanTest.Fm2555CasesWitnesses.case033_d1_all_agree 的数字为构造选择、非原文实例复算，所用塔 ChanTest.Fm2555CasesWitnesses.tower033_cn 合法但非规范（核验见 ChanTest.Fm2555MatrixAndExtraWitnesses.extra_negativeCases）；另四条与读取器无关的一类买卖点恒假定理（三条深度 1 与 Chan.Defs.Level.noCapRule 任意深度）见 B-1；连接段方向条件加在逐段、整窗还是不设以及读何种方向量两个未定点留给 #2296 冻结时定。
```

## 四、乙、#2558 的 B-7 修订句收尾：台账改前改后原文

#### B-7（`formal_math/formalization.yaml` 与 `formal_math/HISTORY.md`）

改动句改前原文（`formalization.yaml` 与 `HISTORY.md` 同句）：
```text
本次只登记这两条字面命题。两条否定已在仓外验证，待独立的 audit PR 入库；B-7 整组仍以笔规则分离为目标，实际审核状态保持为空。
```

改动句改后原文（`formalization.yaml` 与 `HISTORY.md` 同句）：
```text
两条字面命题的否定定理已由 PR #2573（合入提交 b29b1f92c761b6b19f1f810e37f245396ed0459d，模块 Chan.Audit.Math.MainlinePenRefutations）入主干：Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral（经 W7c，两条分解首端不同）与 Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral_by_f6（经 F6，两条分解同首端）均证得 ¬ Chan.Audit.Literal.b7_penDecompUniqueLiteral，Chan.Audit.Math.MainlinePenRefutations.refute_b7_penOnlineStateAlwaysSomeLiteral（经 W8a；同一规则与破平策略下返回 some 的正向对照见证为 Chan.Audit.Math.MainlinePenRefutations.exW8c_penOnlineState_some）证得 ¬ Chan.Audit.Literal.b7_penOnlineStateAlwaysSomeLiteral；否定的是相对主干 Chan.Defs.Base.ValidPenDecomp 与 Chan.Defs.Base.penOnlineState 的字面读法（不否定原文），其中不唯一性否定与 #2560 带前提的唯一性（无包含且相邻局部分型均能成笔）不矛盾；B-7 整组仍以笔规则分离为目标，实际审核状态保持为空。
```

完整条目改前原文（`HISTORY.md`）：
```text
- **B-7**（#2323，#2559、#2558、#2560、#2557 修订）：成笔规则基于带真实原始极值下标追踪的 K 线序列参数化为 `PenRule`（包含处理后最少根数、分型中心真实极值原始下标间隔）以显式分离老笔与新笔，并用含回溯的确定性算法补齐同类分型筛选与相等保留的空白规则。依 #2321 裁定与 #2559 登记，主线笔解析器（`Chan.Defs.Base.Pen`）有五项已裁定保留的边界现象（不修改解析核，见证数据见 #2321）：（1）R-1 首端滞留：达到首极性全局极值的分型均不能作为任何合法笔的端点时，解析器输出零笔，如 20 根见证数据 `F1`（老笔、取早）上输出零笔，去掉首个分型后余下五项组成的合法四笔备选链满足饱和与不被压过检查，但该备选链不是解析器的实际输出；（2）R-2 尾端滞留：尾端被一个过近的反向极值遮住时其后的合法笔落在输出链外，如 32 根见证数据 `F2`（老笔、取早）上解析器输出三笔，其后五项组成的四笔备选链不是解析器的实际输出，且该备选链不通过不被压过检查；（3）R-3 起点极性依赖：更换更早一段历史可改变首极性并翻转后段取舍，如 16 根见证数据 `F3a` 与用五根替换 `F3a` 首根得到的 20 根见证数据 `F3b`（老笔、取早）后段相同，分别保留两笔与一笔；（4）R-4 破平策略改变笔数：同一输入取早与取晚可给出不同笔数，如见证数据 `F4`（老笔）上取早输出一笔、取晚输出两笔，下游不得假设笔数与破平策略无关；（5）R-9 尾端被突破且突破者被解析核放弃时方向仍按回退方向报：如 #2321 独审另构的 23 根见证数据 `exR9`（规则 `disjointFractalPenRule ⟨3, 0, false⟩`、取早）上，后续更低底分型严格突破尾端极值但被解析核放弃、栈未改变，`penOnlineState` 仍按回退方向报告状态。依 #2321 的 R-7 与 #2558，在 Chan/Audit/Literal/MainlinePen.lean（独立模块，因陈述引用主干笔定义而导入 Chan.Defs.Base.Pen，同目录其余四个模块仍不导入主线模块）新增两条笔的字面命题 Chan.Audit.Literal.b7_penDecompUniqueLiteral（对应 077:40）与 Chan.Audit.Literal.b7_penOnlineStateAlwaysSomeLiteral（对应 091:28），本次只登记这两条字面命题。两条否定已在仓外验证，待独立的 audit PR 入库；B-7 整组仍以笔规则分离为目标，实际审核状态保持为空。依 #2560 与 PR #2571，Chan.Defs.Base.penPivots 以 2n²+1 为燃料预算的充分性已证（见 Chan.Proofs.PenInvariantsBudget.r5_penPivots_budget_sufficient 与 Chan.Proofs.PenInvariantsBudget.r5_saturatePivots_reaches_fixpoint）：对任意线性序价格类型、笔规则、合并 K 线列与破平策略，设扫描到的局部分型数为 n，从解析器实际折栈得到的锚链出发，成功修补至多 2n² 次，以 2n²+1 为燃料返回的链从链首再调用 Chan.Defs.Base.penPivots.penRepair 必得 none，因而满足 Chan.Defs.Base.penChoicesSaturated，无额外输入前提；从不动点到声明式饱和是单向的（反向有反例，见 ChanTest.PenInvariantsWitnesses.witness_choicesSaturated_not_fixpoint），上界 2n² 是否紧没有证。依 #2557 与 PR #2563，补充登记七组来自 #2321 的 (a) 类同一输入声明或配置对照见证（均属现行定义回归，不作为双稿等价证明、分离路径最短性证明或原文矛盾）：ChanTest.Closeout2321Regressions.w4_disjointFractalPenRule_default（#2321 见证 W4），在同一输入上对比 Chan.Defs.Base.disjointFractalPenRule 作用于默认 Chan.Defs.Base.newPenRule（0 笔）与作用于规则三元组 ⟨3, 0, false⟩（1 笔）；ChanTest.Closeout2321Regressions.r9_internal_stack_tracking（#2321 留待项 R-9，采用独审另构的 23 根输入而非裁定 10 根 F9），固定规则 ⟨3, 0, false⟩ 在同一条边上对比打开与关闭 Chan.Defs.Base.disjointFractalPenRule 的拒绝与接受并核验在线栈不变；五条破平对照见证 ChanTest.Closeout2321Regressions.w7a_parsePens_tie_break（兼及历史原件对应项 ChanTest.Fm10dBaseRegressions.w7a_parsePens_tie_break，#2321 见证 W7a）、ChanTest.Fm10dBaseRegressionsB.f4_tie_changes_pen_count（#2321 留待项 R-4 见证 F4）、ChanTest.Fm10dBaseRegressionsB.f7_full_tie_diverges（#2321 见证 F7）、ChanTest.Fm10dBaseRegressionsB.interiorTie_oldPen_tie_break（#2321 历史原件第 345 行）与 ChanTest.Fm10dBaseRegressionsB.interiorTie_newPen_tie_break（#2321 历史原件第 391 行），分别在同一输入上对比 Chan.Defs.Base.PenTiePolicy.preferEarlier（取早）与 Chan.Defs.Base.PenTiePolicy.preferLater（取晚）。
```

完整条目改后原文（`HISTORY.md`）：
```text
- **B-7**（#2323，#2559、#2558、#2560、#2557 修订）：成笔规则基于带真实原始极值下标追踪的 K 线序列参数化为 `PenRule`（包含处理后最少根数、分型中心真实极值原始下标间隔）以显式分离老笔与新笔，并用含回溯的确定性算法补齐同类分型筛选与相等保留的空白规则。依 #2321 裁定与 #2559 登记，主线笔解析器（`Chan.Defs.Base.Pen`）有五项已裁定保留的边界现象（不修改解析核，见证数据见 #2321）：（1）R-1 首端滞留：达到首极性全局极值的分型均不能作为任何合法笔的端点时，解析器输出零笔，如 20 根见证数据 `F1`（老笔、取早）上输出零笔，去掉首个分型后余下五项组成的合法四笔备选链满足饱和与不被压过检查，但该备选链不是解析器的实际输出；（2）R-2 尾端滞留：尾端被一个过近的反向极值遮住时其后的合法笔落在输出链外，如 32 根见证数据 `F2`（老笔、取早）上解析器输出三笔，其后五项组成的四笔备选链不是解析器的实际输出，且该备选链不通过不被压过检查；（3）R-3 起点极性依赖：更换更早一段历史可改变首极性并翻转后段取舍，如 16 根见证数据 `F3a` 与用五根替换 `F3a` 首根得到的 20 根见证数据 `F3b`（老笔、取早）后段相同，分别保留两笔与一笔；（4）R-4 破平策略改变笔数：同一输入取早与取晚可给出不同笔数，如见证数据 `F4`（老笔）上取早输出一笔、取晚输出两笔，下游不得假设笔数与破平策略无关；（5）R-9 尾端被突破且突破者被解析核放弃时方向仍按回退方向报：如 #2321 独审另构的 23 根见证数据 `exR9`（规则 `disjointFractalPenRule ⟨3, 0, false⟩`、取早）上，后续更低底分型严格突破尾端极值但被解析核放弃、栈未改变，`penOnlineState` 仍按回退方向报告状态。依 #2321 的 R-7 与 #2558，在 Chan/Audit/Literal/MainlinePen.lean（独立模块，因陈述引用主干笔定义而导入 Chan.Defs.Base.Pen，同目录其余四个模块仍不导入主线模块）新增两条笔的字面命题 Chan.Audit.Literal.b7_penDecompUniqueLiteral（对应 077:40）与 Chan.Audit.Literal.b7_penOnlineStateAlwaysSomeLiteral（对应 091:28），两条字面命题的否定定理已由 PR #2573（合入提交 b29b1f92c761b6b19f1f810e37f245396ed0459d，模块 Chan.Audit.Math.MainlinePenRefutations）入主干：Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral（经 W7c，两条分解首端不同）与 Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral_by_f6（经 F6，两条分解同首端）均证得 ¬ Chan.Audit.Literal.b7_penDecompUniqueLiteral，Chan.Audit.Math.MainlinePenRefutations.refute_b7_penOnlineStateAlwaysSomeLiteral（经 W8a；同一规则与破平策略下返回 some 的正向对照见证为 Chan.Audit.Math.MainlinePenRefutations.exW8c_penOnlineState_some）证得 ¬ Chan.Audit.Literal.b7_penOnlineStateAlwaysSomeLiteral；否定的是相对主干 Chan.Defs.Base.ValidPenDecomp 与 Chan.Defs.Base.penOnlineState 的字面读法（不否定原文），其中不唯一性否定与 #2560 带前提的唯一性（无包含且相邻局部分型均能成笔）不矛盾；B-7 整组仍以笔规则分离为目标，实际审核状态保持为空。依 #2560 与 PR #2571，Chan.Defs.Base.penPivots 以 2n²+1 为燃料预算的充分性已证（见 Chan.Proofs.PenInvariantsBudget.r5_penPivots_budget_sufficient 与 Chan.Proofs.PenInvariantsBudget.r5_saturatePivots_reaches_fixpoint）：对任意线性序价格类型、笔规则、合并 K 线列与破平策略，设扫描到的局部分型数为 n，从解析器实际折栈得到的锚链出发，成功修补至多 2n² 次，以 2n²+1 为燃料返回的链从链首再调用 Chan.Defs.Base.penPivots.penRepair 必得 none，因而满足 Chan.Defs.Base.penChoicesSaturated，无额外输入前提；从不动点到声明式饱和是单向的（反向有反例，见 ChanTest.PenInvariantsWitnesses.witness_choicesSaturated_not_fixpoint），上界 2n² 是否紧没有证。依 #2557 与 PR #2563，补充登记七组来自 #2321 的 (a) 类同一输入声明或配置对照见证（均属现行定义回归，不作为双稿等价证明、分离路径最短性证明或原文矛盾）：ChanTest.Closeout2321Regressions.w4_disjointFractalPenRule_default（#2321 见证 W4），在同一输入上对比 Chan.Defs.Base.disjointFractalPenRule 作用于默认 Chan.Defs.Base.newPenRule（0 笔）与作用于规则三元组 ⟨3, 0, false⟩（1 笔）；ChanTest.Closeout2321Regressions.r9_internal_stack_tracking（#2321 留待项 R-9，采用独审另构的 23 根输入而非裁定 10 根 F9），固定规则 ⟨3, 0, false⟩ 在同一条边上对比打开与关闭 Chan.Defs.Base.disjointFractalPenRule 的拒绝与接受并核验在线栈不变；五条破平对照见证 ChanTest.Closeout2321Regressions.w7a_parsePens_tie_break（兼及历史原件对应项 ChanTest.Fm10dBaseRegressions.w7a_parsePens_tie_break，#2321 见证 W7a）、ChanTest.Fm10dBaseRegressionsB.f4_tie_changes_pen_count（#2321 留待项 R-4 见证 F4）、ChanTest.Fm10dBaseRegressionsB.f7_full_tie_diverges（#2321 见证 F7）、ChanTest.Fm10dBaseRegressionsB.interiorTie_oldPen_tie_break（#2321 历史原件第 345 行）与 ChanTest.Fm10dBaseRegressionsB.interiorTie_newPen_tie_break（#2321 历史原件第 391 行），分别在同一输入上对比 Chan.Defs.Base.PenTiePolicy.preferEarlier（取早）与 Chan.Defs.Base.PenTiePolicy.preferLater（取晚）。
```

`formalization.yaml` 中 `B-7` 的 `history_revision` 去掉反引号与加粗后与上列 `HISTORY.md` 改前、改后正文逐字一致；`audit_status` 仍为 `null`，`target_modules` 仍为 `["Chan.Defs.Pen", "Chan.Audit.Literal.PenAndSegment", "Chan.Audit.Literal.MainlinePen", "#2323"]`（仓内 `B-2`、`B-3`、`B-9`、`B-23`、`B-36`、`B-38`、`B-42` 七条已否证条目在 `target_modules` 中只列 `Chan.Audit.Literal.*`、未列 `Chan.Audit.Math.*`，本条目按既有体例保持不变）。

## 五、核验读数

### 1. 剥除注释与文档串后的代码体逐字节相等核验

- 运行对象：提交 `405150ee0945d1abb09605c6a32bf6f02a71e9d1` 相对基线 `9e658f8ed2a578e534bd7bb80ae3526a41069411`，脚本 `audit_checks.py`（日志 `logs/audit_checks.log`）。
- `formal_math/Chan/Defs/Signal/Phase.lean`：剥除行注释、嵌套块注释与文档串后逐字节相等（`4886` 字节）。
- `formal_math/Chan/Defs/Signal/Points.lean`：剥除行注释、嵌套块注释与文档串后逐字节相等（`5694` 字节）。
- `formal_math/Chan/Defs/Dynamics/Divergence.lean`：剥除行注释、嵌套块注释与文档串后逐字节相等（`16601` 字节）。
- `formal_math/statement-lock.json`：相对基线零差分。
- 上列 3 个 `.lean` 文件中既有 `[NNN:LL]` 原文引文行相对基线逐行不变。

### 2. 台账同步与引文核验

- 运行对象：提交 `405150ee0945d1abb09605c6a32bf6f02a71e9d1` 相对基线 `9e658f8ed2a578e534bd7bb80ae3526a41069411`，脚本 `audit_checks.py`（日志 `logs/audit_checks.log`）。
- `formal_math/formalization.yaml` 解析为 `46` 条目；仅 `B-1`、`B-4`、`B-7`、`B-13`、`B-19` 这 5 条目的 `history_revision` 变动，其余 41 条目以及这 5 条目的其余字段相对基线零变动。
- `35` 条非空 `history_revision` 与 `formal_math/HISTORY.md` 对应条目去掉反引号与加粗后逐条一致（`35/35`，`0` 不一致）。
- 本次未新增原文摘引；`formalization.yaml` 既有 `380` 条带课行引文与 `docs/chanlun/text/blog/` 正本对应行核验通过（`0` 失败）。

### 3. Lean `#check` 声明名核验

- 运行对象：提交 `405150ee0945d1abb09605c6a32bf6f02a71e9d1`，脚本 `audit_checks.py` 生成 `scripts/check_refs.lean`，脚本 `run_check_refs.py` 在 Lean `4.36.0` 下使用独占写时复制依赖副本（`packages-cow`）先编译 `55` 个导入模块（`109.4s`）再执行 `#check`（日志 `logs/check_refs.log`）。
- 核验范围：从 5 个改动文件的新增与改动文本中提取 `140` 个不重复全限定声明名（另记录 `4` 个模块名引用：`Chan.Audit.Math.MainlinePenRefutations`、`Chan.Proofs.DirectionReadersDefs`、`Chan.Proofs.DirectionReadersReachability`、`Chan.Proofs.DirectionReadersStructure`）及 `6` 个简称对照（`Option.none`、`Option.some`、`Bool.true`、`Bool.false`、`Chan.Defs.Signal.Decomposition.steps`、`Chan.Defs.Level.BlockRule.rank`）。
- 实测结果：退出码 `0`，标准输出 `1267` 行，标准错误 `0` 行，`0` 失败。

### 4. 七步闸门实测读数

- 运行对象：头提交 `405150ee0945d1abb09605c6a32bf6f02a71e9d1`，基线提交 `9e658f8ed2a578e534bd7bb80ae3526a41069411`，分支 `decl/ledger-closeout-b`，角色 `decl`，独占写时复制依赖副本 `packages-cow`，脚本 `scripts/run_gates.sh`（日志 `logs/gates.log`，退出码文件 `logs/gates_exit.txt`）。
- `git diff 9e658f8ed2a578e534bd7bb80ae3526a41069411 405150ee0945d1abb09605c6a32bf6f02a71e9d1 | git patch-id --stable`：`cbcd5140d20e7b01c60c5b8b48a2c75c7ffbda97`。
- 总退出码：`0`（`FM RESULT GREEN 七步全绿`），声明锁零差分：
  - 第 1 步 `precheck`：`GREEN`（`0.5s`，`role=decl`）
  - 第 2 步 `fetch`：`GREEN`（`9.0s`，受信 `840` 个文件，内容 `127` 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 `1519` 棵 Git 树）
  - 第 3 步 `auditor`：`GREEN`（`4.6s`，`sha256=f77bbec2275b612ee38f98d91f4c0e1a9cfc9f928c9cad94a716202badb11369`）
  - 第 4 步 `headers`：`GREEN`（`0.1s`，`127` 个文件头）
  - 第 5 步 `shape`：`GREEN`（`156.6s`，`127` 个文件分 `33` 组库导入，`5195` 条命令，`122` 个派生目标类节点；传递闭包 `3426` 个模块含工具链；`1762` 个外部模块通过 Lake 只读缓存核验）
  - 第 6 步 `build`：`GREEN`（`90.8s`，`3798` 个作业，`127` 个模块都有产物，`.lake` 目录项合乎形状表）
  - 第 7 步 `env`：`GREEN`（`6.8s`，`127` 个模块，`3564` 条锁行，声明锁零差分）

### 5. DevSkim 读数

- 运行对象：提交 `405150ee0945d1abb09605c6a32bf6f02a71e9d1` 的 5 个改动文件（`formal_math/Chan/Defs/Signal/Phase.lean`、`formal_math/Chan/Defs/Signal/Points.lean`、`formal_math/Chan/Defs/Dynamics/Divergence.lean`、`formal_math/formalization.yaml`、`formal_math/HISTORY.md`），本机缓存镜像 `devskim-scanner:1.0.90`（`1.0.90+fb2d676ce4`），脚本 `scripts/run_devskim.sh`。
- SARIF 发现数：`0`（日志 `logs/devskim-results.sarif`）。
- `scripts/devskim_reviewed_false_positives.py` 读数：`{"keys": [], "excluded_results": 0, "remaining_results": 0}`（日志 `logs/devskim_fp.log`）。
- `scripts/devskim_sarif_gate.sh`：退出码 `0`，相对 `.github/devskim-baseline.json` 零新增发现（日志 `logs/devskim_gate.log`）；未改动 `.github/devskim-reviewed-1488.json`。

## 六、未做事项

- 未修改任何受锁声明的陈述或定义体，未修改 `formal_math/statement-lock.json`。
- 未改动 `formal_math/Chan/Proofs/`、`formal_math/ChanTest/`、`formal_math/Chan/Audit/`、`formal_math/verification/`、`formal_math/lakefile.toml`、`rust/` 及旧目录 `formal/`。
- #2555 留给 #2296 冻结时决定的四件事（连接段方向门对象与方向量、触边段与确认版后继段方向量及偶数块不可用取舍、`F2` 是否收紧 `Chan.Defs.Signal.Decomposition.closingDir?`、四条一类买卖点恒假结论对规则选型的含义）这四项保持未决登记，不在本 PR 裁决。
- 未改动 `B-7` 的 `audit_status`（保持 `null`）或 `target_modules`（保持现有四项），未改动其余 41 条台账条目。
- 未合入 PR，未修改分支保护。

作者模型：gemini-4-neon。
