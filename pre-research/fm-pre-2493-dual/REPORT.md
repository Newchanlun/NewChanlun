# 票 #2493 双轨替换试验测量报告（FM-上层单元的形状）

- 基准提交：`main` 固定提交 `405fb24662acd41e689149b9f3dd318ab6b2e6e9`（主干 63 个文件逐字节核验一致，见 `logs/baseline-verify.log`）
- 试验工作目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2493-dual/`
- 试验性质：独立副本测量，不改动主干、不改动任何裁定、不修改受保护目录

---

## 一、结论汇总

1. **选定落法与平端策略**：选定**落法甲（直接扩展 `Seg` 追加真实端价 `entry`、`exit` 与三个证书字段）+ 平端策略 F1（`entry = exit` 时沿用块首段方向 `a.dir`）**。实测 `FM-lock-v3` 语句锁仅变动 **40 处修改 + 6 处移除 + 59 处新增**（3,424 条既有锁中 3,378 条即 **98.66%** 纹丝不动，波及 5 个受锁模块，仅 10 条人工声明变动、1 条移除）。相比之下，落法乙若只做消费端局部包装（乙-a）会在 L1 切点分叉输入上触发不可调和的塔切点与账本割裂（已在 30 段合成输入与真实 BTC 126 段行情上给出内核反例），若做全塔传播包装（乙-b）则需改写 13 个受锁模块至少 70 条人工声明的签名；平端策略 F2（无方向）会波及 19 个受锁模块至多 113 条引用 `Dir` 的声明并引入多处未裁语义。
2. **B 项核心性质状态**：
   - **逆向块冲突彻底消失**：已证明任意规则、任意合法双轨塔的全部已实现层每段均携带绑定底层块真实起止价的 `DirectedEndpoints`（`tower_allStages_base_endpoints`、`tower_allStages_directedEndpoints`），且只要基底满足无间断历史绑定，塔的每一层（含塔顶）均可直接构造 `DivFrame r d h`（`tower_allStages_divFrame_exists`）。独审见证 `A6`（33 段）、`A7`（36 段）与真实 BTC 1m（126 段）均已在 `carryNineRule .default` 双轨规范塔上内核固定构出全层 `DivFrame`。
   - **规则级唯一占优、五项接口律与规范塔存在唯一全部成立**：三条现行规则（任意参数 `carryNineRule p`、`Type 0` 的 `noCapRule`、任意目标深度 `sameLevelRule d sub` 与深度 0 无前件版）的 `DeterministicRule`、五项接口律全部 15 格（含 `LawOrderInvariant` 与 `LawMirrorInvariant`）、`LocalCanonicalUnique`、`CanonicalUniqueSpec` 与全部 5 条闭环唯一存在定理均成立；`CanonicalTowerHistory` 的四条非空恢复见证（`bS1C`、`bS1N`、`bC22`、`bN28`）、正例对照与参数充要分界亦在 `.dualTrack` 下全部保持。主干 `Chan/Proofs/` 里 `CanonicalTowerBase` 原样编译通过，`InterfaceLaws` 仅 8 条引理需改证明（陈述全不变），`Fm10bExpandBranch` 与 `CanonicalTowerExistence` 各自仅 1 条测试构造辅助函数需补字段，`CanonicalTowerHistory` 15 条见证声明仅需将字面量 `.firstSegment` 换为 `.dualTrack`。
   - **上层形状变化**：真实共端 `TrueJoined` 与单调缝价链 `SeamMonotone` 从「现行失守、门一在 L2 失守」升级为**任意层无条件保持、零覆盖损失**（`tower_allStages_trueJoined`、`tower_allStages_seamMonotone`）；凸包共端 `Joined` 仍不自动保持（4 段 `[0, 3, 1, 2, 0]` 仍为反例，`HullAtEndsDual` 仍充分）；方向交替 `Alternating` 不再等价于非末块全奇长 `OddNonfinalDual`，精确等价于相邻块净方向互异（无平端真实共端时即相邻切点价形成严格峰谷），全奇块失交替（10 段规范塔反例）与偶长块保交替（8 段规范塔反例）双方向均成立。
   - **上层成核与相邻同向率**：主干全部成核判定（`seedBounds`、`CanSeedCenter`、`extRun`、`Center.window?.isSome`、`firstSeedFrom`、`nineAt`、`blockExtWithin`）完全不读方向（已证全套 `SameRanges` 定理），故第 1 层成核输入占比与现行**逐点恒等**（100,000 条 60 段上默认九段均为 100.0000%，无上限均为 45.9720%）。净方向下 L1 相邻同向段比例在随机样本上显著**更少**（默认九段由 28.7546% 降至 24.3422%，无上限由 33.8971% 降至 23.8155%；单个 BTC 126 段样本窗口内为 4/14 升至 7/14）。
3. **C 项改动量与测试见证**：
   - 仅改 2 个核心定义文件后，其余 57 模块中只有 2 个定义模块（`Base.Segment`、`Level.CarryNine`）报错；补齐这 4 个定义文件后编译全部 59 个内容模块，**52/59 直接通过**（含全部 `ChanDyn`、`ChanChallenge`、`ChanExplore`、`Chan.Audit.Literal`、`Chan.Hypotheses`、`Chan.Defs.*`、`Chan.Proofs.CanonicalTowerBase`、`ChanTest.Fm10bChoiceSignal`），仅 3 模块直接失败、4 模块被阻塞。解除阻塞后对全部 8 个受波及下游模块逐条清点，编译器共报告 62 条失败声明（其中纯级联报错 28 条，其余为 5 处定义体、8 处纯证明、17 处仅替换 `.firstSegment` 标签、以及 `Fm10bParity` 中 4 条因双轨数学语义改变而真正失效的定理 `CutRow.dir_first`、`O1`、`O5`、`O5B3`）。
   - 既有 `ChanTest` 见证求值结果：`Fm10bChoiceCases`（7 组）、`Fm10bChoiceSignal`（全称）、`Fm10bPerfect`（6 组）及 `Fm10bParity.O4Witness` 全部保持不变；仅 `Fm10bParity` 的 `CutRow.dir_first` 与 `O1`（及推论 `O5`、`O5B3`）在逆向块上由真变假。
4. **D 项四个下游读数（100,000 条 60 段 `0..15` 随机折线，`seed = 2026120504`）**：
   - **默认九段 `CarryNine(default)`**：`zZone` 不同 **70,223 / 100,000（70.2230%）**；`classifyTrend` 不同 **43 / 100,000（0.0430%）**；第三类破坏不同 **137 / 100,000（0.1370%，`destroyed` 132/100,000 = 0.1320%）**，在线块尾（`req=false`）不同 **84 / 100,000（0.0840%）**，两者并集 **139 / 100,000（0.1390%）**，全塔 L1 切点分叉 **31 / 100,000（0.0310%）**；`DivFrame` 可构造占比 L1 由 **21,521 / 100,000（21.5210%）** 升至 **100,000 / 100,000（100.0000%）**，全层由 **21,024 / 100,000（21.0240%）** 升至 **100,000 / 100,000（100.0000%）**。
   - **无上限 `NoCap`**：`zZone` 不同 **27,030 / 100,000（27.0300%，占 L1 成核 45,972 条的 58.7967%）**；`classifyTrend` 不同 **17 / 100,000（0.0170%）**；第三类破坏不同 **143 / 100,000（0.1430%）**，在线块尾不同 **98 / 100,000（0.0980%）**，全塔 L1 切点分叉 **83 / 100,000（0.0830%）**；`DivFrame` 全层可构造占比由 **39,435 / 100,000（39.4350%）** 升至 **100,000 / 100,000（100.0000%）**。
   - **真实行情 BTC 1m（126 段，`CarryNine(default)`）**：L0 切出 15 块（含 5 个逆向块、0 个平端块），L1 切点实际发生分叉（现行 `[0, 79, 103]` 含第 2 层逆向块，双轨 `[0, 87]` 全塔 0 逆向块）；`zZone` 不同（15/22 窗）、`classifyTrend` 有效双中枢对不同、`thirdAt`/`destroyed` 不同，`DivFrame` 从不可构变为全层可构。
   - 四项最短内核见证均已达理论下界长度并经 Lean 4 内核固定：D4 为 **5 段**、D1 为 **11 段**、D3 为 **17 段**、D2 为 **20 段**（另附 30 段切点分叉见证与 BTC 126 段内核见证）。

---

## 二、A 项两种落法的比较

### 2.1 落法甲与落法乙的定义与机理对比

#### 落法甲（扩展 `Seg` 本体，本试验选定方案）

在 `Chan/Defs/Alt/Basic.lean` 中，保持 `Seg` 前三个字段（`dir` 序号 0、`range` 序号 1、`source` 序号 2）名称与投影索引不变，在其后追加真实首尾端价及三个命题级证书字段：

```lean
structure Seg (P : Type _) [LinearOrder P] where
  dir : Dir
  range : Bar P
  source : Span
  entry : P
  exit : P
  entryInside : range.lo ≤ entry ∧ entry ≤ range.hi
  exitInside : range.lo ≤ exit ∧ exit ≤ range.hi
  directed : match dir with | .up => entry ≤ exit | .down => exit ≤ entry
  deriving DecidableEq
```

在 `Chan/Defs/Level/Rule.lean` 中将 `CoarseDirPolicy` 替换为 `.dualTrack`，粗化 `BlockRule.coarsen` 时：
- 方向 `dir` 取 `dirOf a z`（由块首段 `a.entry` 与块末段 `z.exit` 决定的净方向，平端沿用 `a.dir`）；
- 区间 `range` 仍取整块凸包 `hullInterval a.range (tail.map Seg.range)`；
- 真实端价继承为 `entry := a.entry`、`exit := z.exit`；
- 三个证书字段在 `BlockRule.coarsen` 体内直接由凸包包含性与净方向比较证毕。

在 `Chan/Defs/Base/Segment.lean` 中，`Segment.toSeg` 直接记录首笔起点 `s.a.start.pivot.extreme` 与末笔终点 `lastPen.stop.pivot.extreme`（由 `Segment.forward` 保证方向相容），`parseSegments` 直接保留真实端价而不再经由仅存凸包的 `alternateRanges` 丢弃第 0 层真实端价。

#### 落法乙（`Seg` 不动，另加带真实端价的包装层 `DualSegWrap`）

保持主干原三字段 `Seg`（在 `PartADesign.lean` 中记为 `BareSeg`）不变，另建包装类型 `DualSegWrap` 携带 `core : BareSeg P` 及 `entry`/`exit`/`entryInside`/`exitInside`/`directed`。落法乙存在两条截然不同的落线：

1. **落线 乙-a（仅在消费端读包装，塔与块规则仍跑 `.firstSegment`）**：
   - **致命缺陷（切点与段表语义割裂）**：在主干中，`zZone`、`expandsWith`、`thirdAt`、`firstBreakOrExpand?` 并非纯终点消费者，它们直接嵌入 `carryNineRule` 与 `noCapRule` 的 `rank` 定义并参与第 1 层及更高层的块切分。因此当某输入的第 1 层规范切点在 `.firstSegment` 与双轨净方向下发生分叉时（100,000 条 60 段中默认九段有 31 条即 0.0310%，无上限有 83 条即 0.0830%，真实 BTC 1m 126 段全链本身即命中！），`DivFrame` 内嵌的 `StageLedger` 必须在同一份 `stage.steps` 上同时满足 `StageLedger.legal`（与塔的 `marks` 对齐）和 `DivFrame.observed`（要求 `DirectedEndpoints` 绑定真实历史首尾价）：
     - 若 `stage.steps` 维持 `.firstSegment` 方向，逆向块上 `DirectedEndpoints` 仍无解，除非删除 `DirectedEndpoints` 的方向约束；
     - 若在进入 `DivFrame` 前把 `stage.steps` 改标为净方向，则塔原有的第 1 层切点在新段表上不再满足 `DeterministicBlocks`（见 30 段内核见证 `wit_Bonus_cutsDiff_and_wrapper_splitBrain` 与 BTC 126 段内核见证 `wit_BTC_dualTrack_canonical_and_divFrame`），反过来双轨切点 `[0, 7]` 在现行段表上甚至令 `rC9.rank = none` 导致 `StageLedger` 根本不存在（`¬ Nonempty (StageLedger rC9 1 ysCutDiffCurr [0, 7])`）。
   - **第 0 层端价丢失**：主干 `parseSegments` 输出 `AltSeq P` 时已丢弃 `Segment` 内部极值以外的真实起止价；若 `Seg` 不携带 `entry`/`exit`，消费端仅凭 `LevelTower` 无法还原真实行情中第 0 层的非端点极值，必须额外在塔与账本外部重传 `History` 或 `List (Segment P)`。
2. **落线 乙-b（全塔传播 `DualSegWrap`）**：
   - 将 `AltSeq`、`Center`、`BlockRule`、`Stage`、`LevelTower`、`StageLedger`、`Decomposition`、`DivFrame` 的段类型统一替换为 `DualSegWrap P`。我们在 `PartADesign.lean` 中已证明 `seg_wrap_equiv`：`DualSegWrap P` 与落法甲的 `Seg P` 存在逐项双射同构，数学表达力完全相同，但受锁声明改动面比落法甲大一个数量级。

### 2.2 平端（`entry = exit`）方向策略比较

平端块在规范塔中真实可达且占比不可忽略：在 100,000 条 60 段随机折线上，默认九段 L0 共出现 **34,215 / 707,666（4.8349%）** 个平端块，无上限 L0 共出现 **7,019 / 275,016（2.5522%）** 个平端块（BTC 1m 126 段 L0 中为 0/15）。下表对比三种平端策略：

| 维度 | 策略 F1（沿用首段方向 `fallbackFirst`，选定） | 策略 F2（单列无方向 `Option Dir` / 三值 `Dir3`） | 朴素对照 F0（`entry ≤ exit` 固定判 `.up`） |
|---|---|---|---|
| 定义式 | `if a.entry < z.exit then .up else if z.exit < a.entry then .down else a.dir` | `if a.entry < z.exit then some .up else if z.exit < a.entry then some .down else none` | `if a.entry ≤ z.exit then .up else .down` |
| `OrderEmb` 保序不变 | 成立（`netDirFallbackFirst_mapEmb`） | 成立（`netDirOpt_mapEmb`） | 成立 |
| `OrderDual` 镜像等变 | 成立（`netDirFallbackFirst_dual`，因 `a.dir` 同步取反） | 成立（`netDirOpt_dual`） | **失败**（已证有限反例 `netDirNaiveLe_not_dual`，直接破坏 `LawMirrorInvariant`） |
| `DirectedEndpoints` 相容 | 无条件成立（`entry = exit` 对 `.up` 与 `.down` 均满足 `≤`） | 需改写 `DirectedEndpoints.directed` 新增无方向分支 | 成立 |
| `Dir` 下游改动面 | **0 条** `Dir` 消费者需改 | 涉及至多 **19 个受锁模块、113 条**引用 `Dir`/`.dir` 的声明；至少 `Center.zSegs`、`thirdBuyEvent`/`thirdSellEvent`/`thirdShapeAt`、`firstBreakOrExpand?`、`DirectedEndpoints`、`Decomposition.closingDir?`、`DivGeometry.leaveAt` 与 `AltSeq.alternating` 必须改签名并重裁「平端如何入 `zSegs`、能否作三买回试段」 | 不合格（违背接口律） |
| 语义评注 | 保留二值 `Dir`、与独审 R8 完全一致；平端块不引入额外未裁规则，且首段方向在镜像下自然反号 | 语义上对平端最纯粹（不借用首段方向打破平局），但代价是重开多条中枢与买卖点教义裁定 | 不可用 |

### 2.3 受锁声明变动范围比较（按声明全名列出）

借助仓内受信的 `FM-lock-v3` 机制（`Auditor/EnvGates.lean`），`Seg` 的投影哈希编码为 `.proj n i`。由于落法甲把新增字段全部追加在原三个字段（`0, 1, 2`）之后，**所有只通过投影读取 `s.dir`、`s.range`、`s.source` 的受锁声明哈希完全不变**。

1. **落法甲 + F1（实测 `FM-lock-v3`，共 5 个受锁模块变动）**：
   - **人工撰写受锁声明（10 条变动 + 1 条移除 + 7 条新增，其余 29 条变动与 5 条移除与 52 条新增均为 Lean 编译器自动生成的 `casesOn`/`rec`/`injEq`/`_proof_*`/`match_*`/`_f` 辅助条目）**：
     - 变动（10 条）：
       - `Chan.Defs.Alt.Seg.mk`
       - `Chan.Defs.Alt.Seg.mapEmb`
       - `Chan.Defs.Alt.dualSeg`
       - `Chan.Defs.Alt.dualAltSeq`
       - `Chan.Defs.Base.Segment.toSeg`
       - `Chan.Defs.Base.parseSegments`（另 `Chan.Defs.Base.alternateRanges` 的递归核 `alternateRanges._f`/`_sunfold`/`_unsafe_rec` 同步变动）
       - `Chan.Defs.Level.CoarseDirPolicy`
       - `Chan.Defs.Level.CoarseDirPolicy.dirOf`
       - `Chan.Defs.Level.BlockRule.coarsen`
       - `Chan.Defs.Level.nineAt`
     - 移除（1 条人工）：`Chan.Defs.Level.CoarseDirPolicy.firstSegment`
     - 新增（7 条人工）：`Chan.Defs.Alt.Seg.entry`、`Chan.Defs.Alt.Seg.exit`、`Chan.Defs.Alt.Seg.entryInside`、`Chan.Defs.Alt.Seg.exitInside`、`Chan.Defs.Alt.Seg.directed`、`Chan.Defs.Base.parseSegments.go`、`Chan.Defs.Level.CoarseDirPolicy.dualTrack`
     - 注：`Chan.Defs.Center.Center` 中仅 1 条编译器自动生成的等式引理 `Chan.Defs.Alt.dualSeg.eq_1` 随 `dualSeg` 变动；`Chan.Defs.Center` 本体、`Tower`、`NoCap`、`SameLevel`、`TrendType`、`Canonical`、`Signal.*`、`Dynamics.*`、`Limits.*`、`Hypotheses.*`、`Audit.Literal.*`、`ChanChallenge.*` 的全部人工受锁声明 **0 变动**。
2. **落法乙（静态源码全扫基线 33 个受锁模块）**：
   - **乙-a（仅消费端局部包装）**：即便忍受切点割裂，为向消费端提供真实端价与净方向，至少必须改动以下 4 个模块的受锁声明陈述：
     - `Chan.Defs.Base.parseSegments`
     - `Chan.Defs.Center.zSegs`、`Chan.Defs.Center.zZone`
     - `Chan.Defs.Signal.DirectedEndpoints`、`Chan.Defs.Signal.StageLedger`、`Chan.Defs.Signal.Decomposition`、`Chan.Defs.Signal.Decomposition.ofTowerStage?`
     - `Chan.Defs.Dynamics.DivFrame`、`Chan.Defs.Dynamics.DivGeometry.trendSide`、`Chan.Defs.Dynamics.DivGeometry.leaveAt`
     此外因其产生切点割裂，数学上不可自洽。
   - **乙-b（全塔传播 `DualSegWrap`，消除割裂）**：须将 `Seg P` 签名改写为 `DualSegWrap P`，波及 **13 个受锁模块、全部 70 条直接引用 `Seg` 的人工受锁声明**（均已核对存在于 `baseline/statement-lock.json`），外加经 `Center`/`Stage`/`AltSeq` 间接引用 `Seg` 的 `zZone`、`parseSegments`、`Stage.ascend`、`realize`、`LevelTower`、`DivFrame` 等，实际 `FM-lock-v3` 变动条目将达数百条。完整 70 条按模块如下：
     - `Chan.Defs.Alt.Basic`（5）：`Chan.Defs.Alt.Seg`、`Chan.Defs.Alt.dualSeg`、`Chan.Defs.Alt.Seg.mapEmb`、`Chan.Defs.Alt.AltSeq`、`Chan.Defs.Alt.AltSeq.mapEmb`
     - `Chan.Defs.Alt.Zigzag`（2）：`Chan.Defs.Alt.Seg.zigStart`、`Chan.Defs.Alt.Seg.zigEnd`
     - `Chan.Defs.Base.Segment`（2）：`Chan.Defs.Base.Segment.toSeg`、`Chan.Defs.Base.alternateRanges`（及 `Chan.Defs.Base.parseSegments`）
     - `Chan.Defs.Center.Center`（17）：`Chan.Defs.Center.seedBounds`、`Chan.Defs.Center.CanSeedCenter`、`Chan.Defs.Center`、`Chan.Defs.Center.zSegs`、`Chan.Defs.Center.window?`、`Chan.Defs.Center.extendsWith`、`Chan.Defs.Center.leavesUp`、`Chan.Defs.Center.leavesDown`、`Chan.Defs.Center.thirdBuyEvent`、`Chan.Defs.Center.thirdSellEvent`、`Chan.Defs.Center.thirdShapeAt`、`Chan.Defs.Center.firstShapeIndex?`、`Chan.Defs.Center.thirdAt`、`Chan.Defs.Center.thirdBuyAt`、`Chan.Defs.Center.thirdSellAt`、`Chan.Defs.Center.departureIndex?`、`Chan.Defs.Center.destroyed`
     - `Chan.Defs.Level.Rule`（15）：`Chan.Defs.Level.CoarseDirPolicy.dirOf`、`Chan.Defs.Level.BlockRule`、`Chan.Defs.Level.BlockRule.coarsen`、`Chan.Defs.Level.BlockRule.ends`、`Chan.Defs.Level.BlockRule.preferred`、`Chan.Defs.Level.checkStageInterfaceLaws`、`Chan.Defs.Level.InterfaceLaws`、`Chan.Defs.Level.extRun`、`Chan.Defs.Level.ExtRun`、`Chan.Defs.Level.blockExtWithin`、`Chan.Defs.Level.CarryBounded`、`Chan.Defs.Level.CarryBoundedProp`、`Chan.Defs.Level.BlockLengthBounded`、`Chan.Defs.Level.DeterministicBlocks`、`Chan.Defs.Level.DeterministicRule`
     - `Chan.Defs.Level.Tower`（3）：`Chan.Defs.Level.Stage`、`Chan.Defs.Level.closingDirBefore?`、`Chan.Defs.Level.LevelTower.closingDir?`
     - `Chan.Defs.Level.CarryNine`（11）：`Chan.Defs.Level.firstSeedFrom`、`Chan.Defs.Level.nineAt`、`Chan.Defs.Level.hasExpansionAfter`、`Chan.Defs.Level.firstBreakOrExpand?`、`Chan.Defs.Level.firstOnlineBreakOrExpand?`、`Chan.Defs.Level.earlyTimingPullback`、`Chan.Defs.Level.carrySeed?`、`Chan.Defs.Level.nineEnd?`、`Chan.Defs.Level.carryClass`、`Chan.Defs.Level.atCarryCap`、`Chan.Defs.Level.carryScore`
     - `Chan.Defs.Level.NoCap`（1）：`Chan.Defs.Level.completesUncapped`
     - `Chan.Defs.Level.TrendType`（3）：`Chan.Defs.Level.Finished`、`Chan.Defs.Level.classifyTrend`、`Chan.Defs.Level.TrendFormingProspect`
     - `Chan.Defs.Signal.Phase`（5）：`Chan.Defs.Signal.DirectedEndpoints`、`Chan.Defs.Signal.Endpoints`、`Chan.Defs.Signal.StageLedger`、`Chan.Defs.Signal.Decomposition`、`Chan.Defs.Signal.Decomposition.ofTowerStage?`
     - `Chan.Defs.Signal.Points`（2）：`Chan.Defs.Signal.BreakoutRetest`、`Chan.Defs.Signal.thirdGeometry`
     - `Chan.Defs.Dynamics.Divergence`（2）：`Chan.Defs.Dynamics.DivGeometry.passes`、`Chan.Defs.Dynamics.DivJudgeCausal`（及 `Chan.Defs.Dynamics.DivFrame`）
     - `Chan.Defs.Dynamics.StructImpulse`（2）：`Chan.Defs.Dynamics.segSlope`、`Chan.Defs.Dynamics.ImpulseLeg`
3. **结论**：**落法甲 + F1 改动面显著最小**（受锁人工声明 10 改 1 删 vs 乙-b 的 70+ 改），且从根源上消除乙-a 的切点割裂与端价丢失问题。下文 B、C、D 全部在**落法甲 + F1** 上完成。

---

## 三、B 项：替换之后还成立什么

### 3.1 逆向块冲突是否消失（`Dual2493/PartB1DivFrame.lean`、`PartB1MarketWitness.lean`）

**结论：完全消失。**

1. **一般定理（全层真实端价绑定 + 全层 `DirectedEndpoints`）**：
   - `coarsen_dualTrack_endpoints`：单块双轨粗化输出的 `u.entry` 与 `u.exit` 精确等于块首段 `entry` 与块末段 `exit`，且 `u.dir` 为对应净方向。
   - `tower_allStages_base_endpoints`：对任意规则 `r`、任意线序载体 `P`、任意 `base : AltSeq P` 与任意合法双轨塔 `t : LevelTower r .dualTrack base`，塔中全部已实现层（所有中间层与塔顶）满足 `StageEndpointsAligned base st`，即第 `k` 段的 `entry` 与 `exit` 精确等于底层 `base.items[st.raw[k]].entry` 与 `base.items[st.raw[k+1]-1].exit`。
   - `tower_allStages_directedEndpoints`：由此直接推出任意合法双轨塔的每一层每一段都存在绑定上述真实底层首尾价的 `DirectedEndpoints` 证书（直接由 `segToDirectedEndpoints` 给出）。
2. **一般定理（全层 `DivFrame` 可构造）**：
   - `frame_iff`：重证并固定段表 `xs` 存在 `DivFrame r d h` 的充要条件（对齐独审 `AuditFrame.lean`）。
   - `stage_ascend_historyBoundContig` 与 `tower_allStages_divFrame_exists`：只要底层 `base : AltSeq ℚ` 满足无间断历史绑定 `HistoryBoundContig h base.items`（任意折线 `pricesQ ps` 与任意含内部极值的 4 点展开 `quadSegsQ rs` 均已证满足该条件：`pricesQ_historyBoundContig`、`quadSegsQ_historyBoundContig`），则对**任意规则 `r` 与任意合法双轨塔 `t`**，塔中每一层 `d`（含所有中间层与塔顶）都存在真实 `DivFrame r d h` 使 `f.stage.steps = st.items`。
3. **独审见证上显式构造 `DivFrame`（均在默认九段 `rC9 = carryNineRule CarryNineParams.default` 规范塔上内核固定）**：
   - `wit_A6_dualTrack_divFrame`：独审见证 A6（33 段 `psA6`，`ValidDecomp = true ∧ IsLocalCanonical = true`，L0 切点 `[0,3,6,10,13,17,20,23,26,30,33]`，L1 切点 `[0,10,30]`），全层存在 `DivFrame rC9 d hA6`。
   - `wit_A7_dualTrack_divFrame`：独审见证 A7（36 段 `psA7`，`ValidDecomp = true ∧ IsLocalCanonical = true`，L0 切点 `[0,3,6,10,13,17,20,23,26,29,32,35]`，L1 切点 `[0,10,29]`），全层存在 `DivFrame rC9 d hA7`。
   - `wit_BTC_dualTrack_canonical_and_divFrame`：真实行情 BTC 1m 126 段样本（含非端点内部极值，展开为 504 点历史 `hBTC`），双轨规范塔 L0 切点 15 块、L1 切点 `[0, 87]`（`ValidDecomp = true ∧ IsLocalCanonical = true`），第 0、1、2 层全部存在 `DivFrame rC9 d hBTC`。

### 3.2 三条现行规则的规则级唯一占优、五项接口律与规范塔存在唯一（`Dual2493/PartB2*.lean`）

**结论：全部成立，无一退化，无反例，无未知项。**

| 性质类别 | `carryNineRule p`（任意参数） | `noCapRule`（`Type 0`） | `sameLevelRule d sub`（正深度委托 / 深度 0 任意 `sub`） | 证明位置 |
|---|---|---|---|---|
| `DeterministicRule`（规则级唯一占优） | 成立（`carry_det_param`） | 成立（`nocap_det`，主干原样通过） | 成立（`sameLevel_det` / `sameLevel_zero_det`，原样通过） | `CanonicalTowerBase` + `PartB2CanonicalTower` |
| `MinThree`（三段下界） | 成立（`carry_minThree_param`） | 成立（`nocap_minThree`，原样通过） | 成立（`sameLevel_minThree` / `sameLevel_zero_minThree`，原样通过） | `CanonicalTowerBase` + `PartB2CanonicalTower` |
| 接口律 1 `LawContracts` | 成立（`carryNine_contracts`） | 成立（`nocap_contracts`） | 成立（`sameLevel_contracts` / 深度 0 无前件） | `PartB2InterfaceLaws` |
| 接口律 2 `LawSeeded` | 成立（`carryNine_seeded`） | 成立（`nocap_seeded`） | 成立（`sameLevel_seeded` / 深度 0 无前件） | `PartB2InterfaceLaws` |
| 接口律 3 `LawOrderInvariant`（保序不变） | 成立（`carryNine_orderInvariant`） | 成立（`nocap_orderInvariant`） | 成立（`sameLevel_orderInvariant` / 深度 0 无前件） | `PartB2InterfaceLaws`（依赖 `coarsen_mapEmb`） |
| 接口律 4 `LawMirrorInvariant`（镜像不变） | 成立（`carryNine_mirrorInvariant`） | 成立（`nocap_mirrorInvariant`） | 成立（`sameLevel_mirrorInvariant` / 深度 0 无前件） | `PartB2InterfaceLaws`（依赖 `coarsen_dual`） |
| 接口律 5 `LawStable`（已确认前缀稳定） | 成立（`carryNine_stable`） | 成立（`nocap_stable`） | 成立（`sameLevel_stable` / 深度 0 无前件） | `PartB2InterfaceLaws` |
| 总接口律 `InterfaceLaws` | 成立（`carryNine_interfaceLaws`） | 成立（`nocap_interfaceLaws`） | 成立（`sameLevel_carry_interfaceLaws` / `sameLevel_nocap_interfaceLaws` / `sameLevel_zero_interfaceLaws`） | `PartB2InterfaceLaws` |
| `LocalCanonicalUnique` & 对象相等 | 成立（`localCanonical_carry_param_unique` / `_eq`） | 成立（`localCanonical_nocap_unique` / `_eq`） | 成立（`localCanonical_sameLevel_unique` / `_zero_unique`） | `PartB2CanonicalTower` |
| `CanonicalUniqueSpec` & 无前件闭环存在唯一 | 成立（`canonicalUniqueSpec_carry_param` / `closed_unique_carry`） | 成立（`canonicalUniqueSpec_nocap` / `closed_unique_nocap`） | 成立（`closed_unique_sameLevel_carry` / `_nocap` / `_zero`） | `PartB2CanonicalTower` |
| 历史恢复见证与参数分界 | `bC22`、`bPos`、`legacy_carry_universal_iff` 全保持 | `bN28`、`bPos` 全保持 | `bS1C`、`bS1N`、`bPos` 全保持 | `PartB2History` |

**保序与镜像两项为何在双轨下依然成立**：关键引理是 `coarsen_mapEmb` 与 `coarsen_dual`。在 `OrderEmb f` 下，`f.apply a.entry < f.apply z.exit ↔ a.entry < z.exit` 且平端沿用的 `a.dir` 不变，故 `dirOf` 逐点不变；在 `OrderDual` 下，`toDual a.entry < toDual z.exit ↔ z.exit < a.entry` 且平端沿用的 `(dualSeg a).dir = a.dir.flip`，故 `dirOf` 精确取反，使 `BlockRule.coarsen (xs.map dualSeg) i j .dualTrack = (BlockRule.coarsen xs i j .dualTrack).map dualSeg` 恒等成立。

**主干 `Chan/Proofs/` 能否原样通过编译**：
- `Chan/Proofs/CanonicalTowerBase.lean`：**原样零修改通过**。
- `Chan/Proofs/InterfaceLaws.lean`：**不能原样通过**，共 8 条引理编译失败，**全部仅为证明需微调（陈述零变化）**：`nineAt_prefix`、`nineAt_mapEmb`、`nineAt_dual`（证明体写死 `.firstSegment`），`coarsen_mapEmb`、`coarsen_dual`（`Seg` 新增依赖证明字段，改用 `seg_ext` 即可），`seg_mapEmb_inj`、`dualSeg_inj`（需补 `entry`/`exit` 单射分量），`firstBreakOrExpand?_dual`（`simp only [dualSeg]` 展开导致 `cases back.dir` 泛化失败，改用 `cases hbd : back.dir` 即过）。
- `Chan/Proofs/Fm10bExpandBranch.lean`：**不能原样通过**，全部一般定理（1..990 行）原样通过，仅末尾反例构造辅助函数 `mkSegI`（1 条定义体）因 `Seg.mk` 参数由 3 增至 8 报错，级联导致 10 条 `decide` 反例定理失败；补齐 `mkSegI` 后全文件原样通过。
- `Chan/Proofs/CanonicalTowerExistence.lean`：**不能原样通过**，全部主体定理（1..540 行）原样通过，仅辅助函数 `prices`（1 条定义体）因 `Seg.mk` 少字段报错，级联导致 4 条活跃见证定理失败；补齐 `prices` 后全文件原样通过。
- `Chan/Proofs/CanonicalTowerHistory.lean`：**不能原样通过**，前 589 行全部一般定理与参数分界原样通过，仅第 590..763 行的 7 条塔定义（`tS1C`、`tS1N`、`tC22`、`tN28`、`tPosC`、`tPosN`、`tPosS`）与 8 条见证定理（`recovered_S1C`、`recovered_S1N`、`recovered_C22`、`recovered_N28`、`pos_checks_carry`、`pos_checks_nocap`、`pos_checks_sameLevel`、`localCanonical_not_iff_legacy`）因类型或陈述中直接写出 `.firstSegment` 失败；将 `.firstSegment` 统一替换为 `.dualTrack` 后 15 条声明全部原样通过，求值结论不变。

### 3.3 上层形状：方向交替、单调缝价链与共端（`Dual2493/PartB3ShapeAndNucleation.lean`）

| 形状性质 | 现行 `.firstSegment` 下的保持条件 | 双轨 `.dualTrack` 下的保持条件 | 核验结论与定理 |
|---|---|---|---|
| **真实共端 `TrueJoined`**（`a.exit = b.entry`） | 主干 `Seg` 未承载真实端价 | 底层 `TrueJoined` 即可，**任意层无条件保持**，零门控、零覆盖损失 | `trueJoined_of_coarsen_row`、`tower_allStages_trueJoined` |
| **单调缝价链 `SeamMonotone`** | 现行不保；即使加奇长不逆向门（门一），L1 成立但在 **L2 失守**（35 段反例） | 底层 `TrueJoined`（含全部 `Zigzag`）即推出**任意层无条件保持 `SeamMonotone`**（零门控、零覆盖损失） | `seamMonotone_of_trueJoined`、`tower_allStages_seamMonotone` |
| **凸包共端 `Joined`**（`a.zigEnd = b.zigStart`） | 不自动保持（4 段反例 `O4Witness`），`HullAtEnds` 充分 | **仍不自动保持**（同一 4 段 `[0, 3, 1, 2, 0]` 仍为反例），`HullAtEndsDual` 仍充分，长度 `< 4` 最小性仍成立 | `O4Witness_dualTrack`、`O4Sufficient_dualTrack`、`O4Minimal_dualTrack`、`singletonCoarse_dualTrack` |
| **方向交替 `Alternating`** | 等价于非末块全奇长 `OddNonfinal`（`Fm10bParity.O1`） | **不再等价于 `OddNonfinal`**！精确充要条件为相邻块净方向互异；在 `TrueJoined` 且无平端时等价于相邻切点价形成严格峰谷而非单调推进 | `alternating_dualTrack_iff`、`alternating_dualTrack_trueJoined_nonflat_iff`、`wit_allOdd_loses_alt_canonical`、`wit_evenBlock_keeps_alt_canonical` |

**核对独审读数与成因机制**（100,000 条 60 段 `0..15` 随机折线，`seed = 2026120504`）：
- **默认九段 `CarryNine(default)`**（L1 至少 2 段的有 100,000 条）：
  - L1 方向交替率：现行 **12,294 / 100,000（12.2940%）**，双轨 **15,972 / 100,000（15.9720%，与独审约 16% 精确吻合）**。
  - 全奇数块输入（至少 2 块）共 **8,217 条**，其中双轨下失去交替的有 **2,786 / 8,217（33.9053%，与独审约三分之一 33.9% 精确吻合）**。
- **无上限 `NoCap`**（L1 至少 2 段的有 63,605 条）：
  - L1 方向交替率：现行 **18,019 / 63,605（28.3295%）**，双轨 **29,804 / 63,605（46.8580%）**。
  - 全奇数块输入（至少 2 块）共 **12,370 条**，其中双轨下失去交替的有 **880 / 12,370（7.1140%）**。
- **双方向成因与内核见证**：
  1. **为何全奇数块会失去交替**：奇数长块若超过 3 段且存在前导段或进位延伸，其末段止价可以越过首段起价形成逆向奇数块（已证 `threeSeg_zigzag_not_reversed`：3 段成核折线块永不逆向，因此逆向奇块至少 5 段，而在 `coreBroken` 纯延伸下更至少 7 段）。10 段默认九段规范塔见证 `wit_allOdd_loses_alt_canonical`（`[0, 1, 0, 4, 2, 5, 3, 7, 5, 7, 6]`，L0 切点 `[0, 3, 10]`，块长 `3` 与 `7` 全奇）：块 `#0` 由 `0` 涨至 `4`（`.up`），块 `#1` 首段向下 `4→2` 但末价回升至 `6 > 4`（净向 `.up`），相邻两块形成单调切点链 `0 < 4 < 6`，L1 方向为 `[.up, .up]` 失交替。
  2. **为何双轨总体交替率反而高于现行（15.97% > 12.29%，NoCap 46.86% > 28.33%）**：在 `firstSegment` 下，只要出现任意偶数长非末块，下块首段方向必与本块首段同向，必然破坏交替；但在双轨下，**4 段逆向偶长块**本身净向翻转，反而把下一块与本块的净方向重新拉开成反向！8 段默认九段规范塔见证 `wit_evenBlock_keeps_alt_canonical`（`[6, 7, 2, 5, 0, 1, 0, 6, 3]`，L0 切点 `[0, 4, 7]`）：块 `#0` 偶长 4 且逆向（`6→0`，双轨 `.down`），块 `#1` 净涨（`0→6`，双轨 `.up`），L1 方向为 `[.down, .up]` 反而保持交替。

### 3.4 上层成核是否受影响（`Dual2493/PartB3ShapeAndNucleation.lean` + 100,000 样本读数）

1. **主干成核判定完全不读方向（已证一般定理群）**：
   - 在 `PartB3ShapeAndNucleation.lean` 中，对任意满足 `SameRanges xs ys`（`xs.map Seg.range = ys.map Seg.range`）的两份段列，已证明 `seedBounds_eq_of_sameRange`、`canSeedCenter_eq_of_sameRanges`、`extRun_eq_of_sameRanges`、`window?_isSome_and_core_eq_of_sameRanges`、`firstSeedFrom_eq_of_sameRanges`、`nineAt_and_blockExtWithin_eq_of_sameRanges`。
   - 又由 `coarsen_range_eq_of_sameRanges`，双轨粗化的输出区间 `Seg.range` 仅由块内各段凸包决定，与方向取法无关。由于第 0 层基底在现行与双轨下完全相同，第 0 层切点逐条完全相同，因此第 1 层两套段表必满足 `SameRanges`，从而 `level1_nucleation_invariant_of_sameRanges` 保证**第 1 层每个起点的成核判定在每条输入上逐点恒等**。
2. **净方向下相邻同向段更少还是更多**：
   - **在 100,000 条 60 段随机样本上显著更少**：
     - 默认九段 `CarryNine(default)`（分母 = 607,666 个 L1 相邻对）：现行同向 **174,732 / 607,666（28.7546%）**，双轨同向 **147,919 / 607,666（24.3422%）**，减少 **4.4124 个百分点**。
     - 无上限 `NoCap`（分母 = 185,526 个 L1 相邻对）：现行同向 **62,888 / 185,526（33.8971%）**，双轨同向 **44,184 / 185,526（23.8155%）**，减少 **10.0816 个百分点**。
   - **真实行情 BTC 1m 126 段单窗口**：L1 共 14 个相邻对，现行同向 **4 / 14（28.5714%）**，双轨同向 **7 / 14（50.0000%）**（单条趋势行情中连续同向净推进块较多，与随机均值方向相反）。
3. **第 1 层与第 2 层成核输入占比对比**（100,000 条 60 段 `0..15`）：
   - **第 1 层成核占比（`firstSeedFrom 0 < m`）**：默认九段现行 **100,000 / 100,000（100.0000%）** vs 双轨 **100,000 / 100,000（100.0000%）**；无上限现行 **45,972 / 100,000（45.9720%）** vs 双轨 **45,972 / 100,000（45.9720%）**（两套规则均逐条完全一致，与定理精确互证）。
   - **第 2 层及更高层的间接影响**：第 1 层的块规则（`zZone`/`expandsWith`/`thirdAt`）读取 L1 段方向，故 L1 切点可能在极少数输入上分叉，从而间接影响塔深是否到达 2：默认九段深度 `≥ 2` 均为 **7,407 / 100,000（7.4070%）**（L2 成核均 0/100,000）；无上限深度 `≥ 2` 由 **311 / 100,000（0.3110%）** 降至 **238 / 100,000（0.2380%）**（L2 成核均 0/100,000）。

---

## 四、C 项：主干要动多少（失败清单、语句锁变动与 `ChanTest` 求值变化）

### 4.1 替换后全库编译失败声明清单（覆盖全部 59 个内容模块）

在独立副本 `trial/` 中先仅替换 2 个核心文件（`Chan/Defs/Alt/Basic.lean`、`Chan/Defs/Level/Rule.lean`，见 `logs/trial-pass1a-all.log`），其余 57 模块中只有 `Chan/Defs/Base/Segment.lean` 与 `Chan/Defs/Level/CarryNine.lean` 报错（47/59 直接通过，10 个被该 2 模块阻塞）。补齐这 4 个定义文件后重新全量编译 59 模块（保持 `Chan/Proofs/` 与 `ChanTest/` 原样不改，见 `logs/trial-pass1b-all.log`）：**52/59 通过，3 个直接失败，4 个被阻塞**。随后在外部临时探针目录 `build/probe-src/` 中仅修复阻塞前置，令 4 个被阻塞模块原样编译以暴露全部隐藏失败（见 `logs/trial-unblocked-probe.log` 与 `logs/trial-unblocked-probe-history.log`）。

**全部 59 模块分布汇总**：
- 零修改直接通过：**49 / 59**（其中 2 个为核心替换文件，另 49 个未改文件全过；包括全部 `ChanDyn` 5 模块、`ChanChallenge` 1 模块、`ChanExplore` 5 模块、`Chan.Audit.Literal` 4 模块、`Chan.Audit.Separation` 1 模块、`Chan.Hypotheses` 2 模块、`Chan.Proxy` 2 模块、`Chan.Defs` 中除上述 4 文件外的 16 模块、`Chan.Proofs.CanonicalTowerBase`、`ChanTest.Fm10bChoiceSignal`、`ChanTest.Fm10bPerfect`、`Chan`、`Chan.Smoke`）。
- 下游受波及模块（除 2 个核心替换文件外）：**共 8 个模块、62 条编译器报错声明**（其中 28 条为辅助构造失败引发的纯级联 `decide` 报错，15 条仅需替换 `.firstSegment` 标签，8 条仅需改证明，5 条定义体须改，4 条在 `Fm10bParity` 中因双轨数学语义改变而定理陈述本身不再成立）。

按模块分组的完整清单如下：

#### 1. `Chan.Defs.Base.Segment`（2 条报错 + 1 条语义升级）

| 声明名（行号） | 分类 | 原因说明 |
|---|---|---|
| `Segment.toSeg`（L188） | **定义体要跟着改** | `Seg.mk` 参数由 3 增至 8，补入首末笔真实端价及相容证书 |
| `alternateRanges`（L259） | **定义体要跟着改** | `Seg.mk` 少字段，按方向补凸包端点作为端价 |
| `parseSegments`（L271，未编译报错但须语义同步） | **定义体要跟着改** | 原先调用 `alternateRanges` 会丢弃 `Segment.toSeg` 保留的第 0 层真实端价，改写为直接沿用 `Segment.toSeg` 真实端价 |

#### 2. `Chan.Defs.Level.CarryNine`（1 条报错）

| 声明名（行号） | 分类 | 原因说明 |
|---|---|---|
| `nineAt`（L56） | **定义体要跟着改** | 体内粗化三段时引用已移除的 `.firstSegment`，改为 `.dualTrack`（因 `nineAt` 只读 `range`，行为恒等） |

#### 3. `Chan.Proofs.InterfaceLaws`（8 条报错，全部仅改证明）

| 声明名（行号） | 分类 | 原因说明 |
|---|---|---|
| `nineAt_prefix`（L284） | **只有证明要改** | 证明体 `coarsen_prefix` 实参写死 `.firstSegment`，换 `.dualTrack` 即过 |
| `coarsen_mapEmb`（L527） | **只有证明要改** | `Seg` 新增依赖证明字段，直接 `rw` 动机不类型合法，改用 `seg_ext` 逐字段证明即过 |
| `nineAt_mapEmb`（L551） | **只有证明要改** | 证明体 `cases BlockRule.coarsen ... .firstSegment` 换 `.dualTrack` 即过 |
| `seg_mapEmb_inj`（L631） | **只有证明要改** | `Seg.mk` 字段增至 8，补 `entry`/`exit` 单射分量并用 `seg_ext` 收尾 |
| `coarsen_dual`（L989） | **只有证明要改** | 同 `coarsen_mapEmb`，改用 `seg_ext` 并证净方向镜像取反即过 |
| `nineAt_dual`（L1013） | **只有证明要改** | 证明体 `cases BlockRule.coarsen ... .firstSegment` 换 `.dualTrack` 即过 |
| `dualSeg_inj`（L1108） | **只有证明要改** | 补 `entry`/`exit` 的 `OrderDual.ofDual` 单射分量并用 `seg_ext` 收尾 |
| `firstBreakOrExpand?_dual`（L1223） | **只有证明要改** | `simp only [dualSeg]` 展开后 `cases back.dir` 泛化失败，改为 `cases hbd : back.dir` 即过 |

#### 4. `Chan.Proofs.Fm10bExpandBranch`（11 条报错 = 1 条根因定义体 + 10 条纯级联）

| 声明名（行号） | 分类 | 原因说明 |
|---|---|---|
| `mkSegI`（L995） | **定义体要跟着改** | 测试段构造器 `Seg.mk` 仅提供 3 字段，按方向补齐 5 字段后全文件 1,220 行零错误通过 |
| `ceS0_hit`（L1021）、`not_prop1_A`（L1053）、`not_prop1_B`（L1066）、`not_prop1_B_on_alt`（L1118）、`not_prop3_zigzag_S0`（L1131）、`not_prop3_zigzag_A`（L1145）、`not_prop3_B`（L1159）、`not_prop7_S0`（L1189）、`not_prop7_A`（L1199）、`not_prop7_B`（L1209） | **无须改动（纯级联）** | 全因 `mkSegI` 失败致 `decide` 无法归约；修 `mkSegI` 后 10 条声明与证明零改动通过 |

#### 5. `Chan.Proofs.CanonicalTowerExistence`（解除阻塞后 5 条报错 = 1 条根因定义体 + 4 条纯级联）

| 声明名（行号） | 分类 | 原因说明 |
|---|---|---|
| `prices`（L542） | **定义体要跟着改** | 折线构造器 `Seg.mk` 仅提供 3 字段，补真实端价 `(a, b)` 及相容证书后全文件 663 行零错误通过 |
| `bPos_ends_nonempty_carry`（L563）、`bPos_ends_nonempty_nocap`（L570）、`carry_live`（L642）、`nocap_live`（L652） | **无须改动（纯级联）** | 全因 `prices` 失败致 `decide` 无法归约；修 `prices` 后 4 条声明与证明零改动通过 |

#### 6. `Chan.Proofs.CanonicalTowerHistory`（解除阻塞后 15 条报错，全为字面量 `.firstSegment`）

| 声明名（行号） | 分类 | 原因说明 |
|---|---|---|
| `tS1C`（L590）、`tS1N`（L603）、`tC22`（L617）、`tN28`（L630）、`tPosC`（L692）、`tPosN`（L696）、`tPosS`（L700） | **定义体（含类型签名）要跟着改** | 7 条塔实例显式写出策略 `.firstSegment`，替换为 `.dualTrack` 后即通过 |
| `recovered_S1C`（L634）、`recovered_S1N`（L647）、`recovered_C22`（L660）、`recovered_N28`（L673）、`pos_checks_carry`（L707）、`pos_checks_nocap`（L720）、`pos_checks_sameLevel`（L731）、`localCanonical_not_iff_legacy`（L756） | **定理陈述要改（仅换策略名）** | 8 条定理陈述中显式写出 `.firstSegment`；将其改为 `.dualTrack` 后无需改证明，全部内核通过，结论不变 |

#### 7. `ChanTest.Fm10bChoiceCases`（14 条报错 = 1 条根因定义体 + 13 条纯级联）

| 声明名（行号） | 分类 | 原因说明 |
|---|---|---|
| `seg`（L23） | **定义体要跟着改** | 测试段构造器 `Seg.mk` 仅提供 3 字段，按方向补齐 5 字段后全文件 223 行零错误通过（注：`endpoints` 的 3 参匹配 `\| mk d r _ =>` 在 Lean 4 中仍可自动编译通过） |
| `B4Witness`（L55）、`badEntryD`（L109）、`missingStart`（L112）、`missingRecent`（L142）、`inertD`（L155）、`missingEvent`（L158）、`baseD`（L165）、`missingDepth`（L168）、`insideD`（L181）、`seam_not_necessary`（L184）、`gapD`（L199）、`gapExemption`（L202）、`S4_actual_A1_F1_counter`（L213） | **无须改动（纯级联）** | 全因 `seg` 失败致 `decide` 卡住；修 `seg` 后 13 条声明与证明零改动通过 |

#### 8. `ChanTest.Fm10bParity`（解除阻塞后 6 条直接报错 + 3 条语义连带失效）

| 声明名（行号） | 分类 | 原因说明 |
|---|---|---|
| `CutRow`（L25） | **定义体要跟着改** | `coarsened` 字段写死 `.firstSegment`，需换 `.dualTrack` |
| `coarsenExists`（L97） | **定理陈述要改（换策略名）** | 陈述写死 `.firstSegment`，换 `.dualTrack` 后仍成立 |
| `CutRow.dir_first`（L103） | **定理陈述要改（双轨下数学为假）** | 断言 `(r.upper i).dir = (r.first i).dir`，在任何逆向块上为假，无法在双轨下保留原陈述 |
| `O1`（L133，因 `dir_first` 报错未单独触发但语义已失效） | **定理陈述要改（双轨下数学为假）** | 断言 `Alternating r.items ↔ OddNonfinal r`，双方向在双轨下均被推翻，须替换为 `alternating_dualTrack_iff` |
| `O5`（L280）、`O5B3`（L285，依赖 `O1`） | **定理陈述要改（前件须更新）** | 以 `OddNonfinal r` 经由 `O1` 推 `Alternating r.items`，在双轨下须改用净方向交替前件 |
| `counterRow`（L192） | **定义体要跟着改** | `upper` 的 `Seg.mk` 仅提供 3 字段，补齐 5 字段后 `O4Witness`/`O4Counter` 原样成立 |
| `singletonCoarse`（L237） | **定理陈述与证明要改** | 陈述写死 `.firstSegment`，换 `.dualTrack` 并补充利用 `xs[i].directed` 的证明后仍成立（见 `singletonCoarse_dualTrack`） |
| `singletonEnds`（L245） | **无须改动（纯级联）** | 因 `singletonCoarse` 失败而级联报错；修 `singletonCoarse` 后自动通过 |

### 4.2 语句锁精确变动（仓内受信 `FM-lock-v3`，见 `logs/trial-lock-diff.log`）

先对 `baseline/` 全量 33 个受锁模块跑 `scripts/lock_diff.py baseline`，与 `baseline/statement-lock.json` 核对结果：**`expect=3424 actual=3424 UNCHANGED=3424 CHANGED=0 REMOVED=0 ADDED=0`**（`logs/baseline-lock-check.json`，验证复现零偏差）。

再对 `trial/` 跑 `scripts/lock_diff.py trial`：
- 受锁模块数：33
- 基准锁条目：3,424；替换后锁条目：3,477
- **未变动（UNCHANGED）：3,378（98.66%）**
- **修改（CHANGED）：40（1.17%）**
- **移除（REMOVED）：6（0.18%）**
- **新增（ADDED）：59**

**全部 40 条 CHANGED 名单**：
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.Seg._sizeOf_1`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.Seg.casesOn`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.Seg.mapEmb`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.Seg.mk`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.Seg.mk._flat_ctor`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.Seg.mk.inj`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.Seg.mk.injEq`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.Seg.mk.noConfusion`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.Seg.mk.sizeOf_spec`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.Seg.noConfusion`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.Seg.noConfusionType`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.Seg.rec`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.Seg.recOn`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.dualAltSeq`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.dualAltSeq._proof_1`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.dualSeg`
- `[Chan.Defs.Center.Center]` `Chan.Defs.Alt.dualSeg.eq_1`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.instDecidableEqSeg.decEq`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.instDecidableEqSeg.decEq._proof_1`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.instDecidableEqSeg.decEq._proof_3`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.instDecidableEqSeg.decEq._proof_4`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.instDecidableEqSeg.decEq._proof_5`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.instDecidableEqSeg.decEq.match_1`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.Segment.toSeg`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.alternateRanges._f`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.alternateRanges._proof_7`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.alternateRanges._sunfold`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.alternateRanges._unsafe_rec`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.alternateRanges.match_1`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.alternateRanges.match_3`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.parseSegments`
- `[Chan.Defs.Level.Rule]` `Chan.Defs.Level.BlockRule.coarsen`
- `[Chan.Defs.Level.Rule]` `Chan.Defs.Level.BlockRule.coarsen.match_1`
- `[Chan.Defs.Level.Rule]` `Chan.Defs.Level.CoarseDirPolicy`
- `[Chan.Defs.Level.Rule]` `Chan.Defs.Level.CoarseDirPolicy.casesOn`
- `[Chan.Defs.Level.Rule]` `Chan.Defs.Level.CoarseDirPolicy.dirOf`
- `[Chan.Defs.Level.Rule]` `Chan.Defs.Level.CoarseDirPolicy.ofNat`
- `[Chan.Defs.Level.Rule]` `Chan.Defs.Level.CoarseDirPolicy.rec`
- `[Chan.Defs.Level.Rule]` `Chan.Defs.Level.CoarseDirPolicy.recOn`
- `[Chan.Defs.Level.CarryNine]` `Chan.Defs.Level.nineAt`

**全部 6 条 REMOVED 名单**：
- `Chan.Defs.Alt.dualAltSeq._proof_3`
- `Chan.Defs.Base.alternateRanges._proof_5`
- `Chan.Defs.Base.alternateRanges._proof_6`
- `Chan.Defs.Base.parseSegments.match_1`
- `Chan.Defs.Level.CoarseDirPolicy.firstSegment`
- `Chan.Defs.Level.CoarseDirPolicy.firstSegment.sizeOf_spec`

**全部 59 条 ADDED 名单**：
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.Seg.directed`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.Seg.entry`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.Seg.entryInside`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.Seg.exit`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.Seg.exitInside`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.Seg.mapEmb._proof_1`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.Seg.mapEmb._proof_2`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.Seg.mapEmb._proof_3`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Alt.Seg.mk.congr_simp`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.dualAltSeq._proof_2`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.dualSeg._proof_1`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.dualSeg._proof_2`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.dualSeg._proof_3`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.instDecidableEqSeg.decEq._proof_2`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.instDecidableEqSeg.decEq._proof_6`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.instDecidableEqSeg.decEq._proof_7`
- `[Chan.Defs.Alt.Basic]` `Chan.Defs.Alt.instDecidableEqSeg.decEq._proof_8`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.Segment.toSeg._proof_1`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.Segment.toSeg._proof_10`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.Segment.toSeg._proof_2`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.Segment.toSeg._proof_3`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.Segment.toSeg._proof_4`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.Segment.toSeg._proof_5`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.Segment.toSeg._proof_6`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.Segment.toSeg._proof_7`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.Segment.toSeg._proof_8`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.Segment.toSeg._proof_9`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.Segment.toSeg.match_1`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.alternateRanges._proof_10`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.alternateRanges._proof_2`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.alternateRanges._proof_3`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.alternateRanges._proof_8`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.alternateRanges._proof_9`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.alternateRanges.match_5`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.parseSegments._proof_2`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.parseSegments._proof_3`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.parseSegments._proof_4`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.parseSegments.go`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.parseSegments.go._f`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.parseSegments.go._proof_1`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.parseSegments.go._proof_2`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.parseSegments.go._proof_3`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.parseSegments.go._sunfold`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.parseSegments.go._unsafe_rec`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.parseSegments.go.match_1`
- `[Chan.Defs.Base.Segment]` `Chan.Defs.Base.parseSegments.go.match_3`
- `[Chan.Defs.Level.Rule]` `Chan.Defs.Level.BlockRule.coarsen._proof_1`
- `[Chan.Defs.Level.Rule]` `Chan.Defs.Level.BlockRule.coarsen._proof_2`
- `[Chan.Defs.Level.Rule]` `Chan.Defs.Level.BlockRule.coarsen._proof_3`
- `[Chan.Defs.Level.Rule]` `Chan.Defs.Level.BlockRule.coarsen._proof_4`
- `[Chan.Defs.Level.Rule]` `Chan.Defs.Level.BlockRule.coarsen._proof_5`
- `[Chan.Defs.Level.Rule]` `Chan.Defs.Level.BlockRule.coarsen._proof_6`
- `[Chan.Defs.Level.Rule]` `Chan.Defs.Level.BlockRule.coarsen._proof_7`
- `[Chan.Defs.Level.Rule]` `Chan.Defs.Level.BlockRule.coarsen._proof_8`
- `[Chan.Defs.Level.Rule]` `Chan.Defs.Level.BlockRule.coarsen.match_3`
- `[Chan.Defs.Level.Rule]` `Chan.Defs.Level.CoarseDirPolicy.dualTrack`
- `[Chan.Defs.Level.Rule]` `Chan.Defs.Level.CoarseDirPolicy.dualTrack.sizeOf_spec`
- `[Chan.Defs.Base.Segment]` `_private.Chan.Defs.Base.Segment.0.Chan.Defs.Base.Segment.toSeg._simp_4`
- `[Chan.Defs.Level.Rule]` `_private.Chan.Defs.Level.Rule.0.Chan.Defs.Level.BlockRule.coarsen._simp_5`

### 4.3 既有 `ChanTest` 测试见证求值结果对照

| 测试模块 | 见证名称 | 替换前（`.firstSegment`）求值 | 替换后（`.dualTrack`）求值 | 是否变化 |
|---|---|---|---|---|
| `ChanTest.Fm10bChoiceSignal` | 全部结构与信号蕴含定理（`A1`、`A2Minimal`、`A2Hull`、`entry_necessary` 等） | 全部成立 | 全部成立（零修改编译通过） | 不变 |
| `ChanTest.Fm10bChoiceCases` | `B4Witness`、`missingStart`、`missingSeam`、`missingRecent`、`missingEvent`、`missingDepth`、`seam_not_necessary`、`gapExemption`、`S4_actual_A1_F1_counter`（共 9 条） | 各自布尔值与存在/否定断言均成立 | 补齐 `seg` 辅助函数后全部求值逐位一致 | 不变 |
| `ChanTest.Fm10bPerfect` | `perfectKind_strict_case`（`2`）、`perfectKind_loose_case`（`1`）、`perfectKind_long_loose_case`（`1`）、`perfectKind_invalid_case`（`0`）、`stuck_case`（`true`）、`windowShape_case`（`true ∧ 2`） | `2, 1, 1, 0, true, (true, 2)` | 零修改编译通过，全部求值逐位一致 | 不变 |
| `ChanTest.Fm10bParity` | `O4Witness`（4 段 `[0, 3, 1, 2, 0]` 切 `[0, 3, 4]`）、`O4Counter`、`O4Minimal`、`O4Sufficient` | 块 `#0` 方向 `.up`、块 `#1` 方向 `.down`，`Alternating ∧ Joined ∧ AllOdd ∧ ¬ Joined r.items` 成立 | 块 `#0` 净向仍为 `.up`（`0→2`），块 `#1` 仍 `.down`（`2→0`），全部求值与结论不变（`O4Witness_dualTrack`） | 不变 |
| `ChanTest.Fm10bParity` | `CutRow.dir_first`、`O1`（及依赖 `O1` 的 `O5`、`O5B3`） | 恒成立（在任意交替底层上 `Alternating r.items ↔ OddNonfinal r` 为真） | **改变（由真变假）**：在任一逆向块上 `(r.upper i).dir = (r.first i).dir.flip ≠ (r.first i).dir`；10 段全奇块见证 `wit_allOdd_loses_alt_canonical` 上 `OddNonfinal = true` 而 `Alternating = false`；8 段偶块见证 `wit_evenBlock_keeps_alt_canonical` 上 `OddNonfinal = false` 而 `Alternating = true` | **改变** |

---

## 五、D 项：下游读数与最短规范塔见证

### 5.1 100,000 条 60 段随机折线读数（`seed = 2026120504`，价位 `0..15`，4 线程 × 25,000）

数据生成与口径严格对齐独审 `fm-pre-2493-measure-audit/REPRO.md`（程序见 `scripts/measure_dual.cpp` / `.cpp.txt`，原始输出见 `logs/downstream-measure.log`；所有重叠计数与独审 `AUDIT.md` R5、R8 逐位一致，例如默认九段覆盖段数 5,671,700、L0 块数 707,666、L0 逆向块 136,104、`zZone` 70,223、`classifyTrend` 43、切点分叉 31、全层 `DivFrame` 21,024 全部 100% 吻合）。

#### 表 5.1a：默认九段 `CarryNine(default)`（分母 = 100,000 条 60 段输入，另列子集分母）

| 观测维度 | 现行 `.firstSegment` | 双轨 `.dualTrack` | 差异计数与占比（明确分母与范围） |
|---|---|---|---|
| L0 覆盖段数 | 5,671,700 / 6,000,000（94.5283%） | 5,671,700 / 6,000,000（94.5283%） | 0 差异（L0 切点逐条恒等） |
| 全塔逆向块数（L0 / 全层） | 136,104 / 707,666（19.2328%） / 139,054 / 715,083 | **0 / 707,666（0.0000%）** / **0 / 715,083（0.0000%）** | 逆向块归零（另 L0 平端块 34,215 / 707,666 = 4.8349%） |
| **D1：教义外缘 `zZone` 不同** | 基线 | 双轨 | 任一合法 L1 中枢窗不同：**70,223 / 100,000（70.2230%，占 100,000 条 L1 成核输入的 70.2230%）**；贪心最大 L1 中枢不同：19,543 / 100,000（19.5430%）；按窗口计：362,168 / 1,573,731（23.0133%） |
| **D2：走势分类 `classifyTrend` 不同** | 基线 | 双轨 | L1 有效双中枢 `Finished` 对不同：**43 / 100,000（0.0430%）**；贪心最大 `Finished` 链不同：5 / 100,000（0.0050%）；并集：**43 / 100,000（0.0430%）** |
| **D3：第三类破坏与在线块尾不同** | 基线 | 双轨 | 任一 L1 窗 `departureIndex?` 不同：**137 / 100,000（0.1370%）**；`destroyed` 不同：**132 / 100,000（0.1320%）**；`firstOnlineBreakOrExpand?`（L1 `seed0`，`req=false`）不同：**84 / 100,000（0.0840%）**（`req=true` 为 **82 / 100,000 = 0.0820%**）；第三类或在线并集：**139 / 100,000（0.1390%）**；全塔切点（L1）分叉：**31 / 100,000（0.0310%）** |
| **D4：`DivFrame` 可构造占比** | L1：**21,521 / 100,000（21.5210%）**<br>全层：**21,024 / 100,000（21.0240%）** | L1：**100,000 / 100,000（100.0000%）**<br>全层：**100,000 / 100,000（100.0000%）** | 提升 +78.4790%（L1）/ +78.9760%（全层） |

#### 表 5.1b：无上限 `NoCap`（同一批 100,000 条 60 段输入）

| 观测维度 | 现行 `.firstSegment` | 双轨 `.dualTrack` | 差异计数与占比（明确分母与范围） |
|---|---|---|---|
| L0 覆盖段数 | 2,461,203 / 6,000,000（41.0200%） | 2,461,203 / 6,000,000（41.0200%） | 0 差异（L0 切点逐条恒等） |
| 全塔逆向块数（L0 / 全层） | 85,026 / 275,016（30.9167%） / 85,182 / 275,328 | **0 / 275,016（0.0000%）** / **0 / 275,255（0.0000%）** | 逆向块归零（另 L0 平端块 7,019 / 275,016 = 2.5522%） |
| **D1：教义外缘 `zZone` 不同** | 基线 | 双轨 | 任一合法 L1 窗不同：**27,030 / 100,000（27.0300%，占 45,972 条 L1 成核输入的 58.7967%）**；贪心 L1 中枢不同：14,887 / 100,000（14.8870%）；窗口级：89,740 / 273,638（32.7952%） |
| **D2：走势分类 `classifyTrend` 不同** | 基线 | 双轨 | L1 有效双中枢对不同：**17 / 100,000（0.0170%）**；贪心链不同：1 / 100,000（0.0010%）；并集：**17 / 100,000（0.0170%）** |
| **D3：第三类破坏与在线块尾不同** | 基线 | 双轨 | 任一 L1 窗 `departureIndex?` 不同：**143 / 100,000（0.1430%）**；`destroyed` 不同：**140 / 100,000（0.1400%）**；`firstOnlineBreakOrExpand?`（`req=false` / `req=true`）不同：**98 / 100,000（0.0980%）**；并集：**143 / 100,000（0.1430%）**；全塔 L1 切点分叉：**83 / 100,000（0.0830%）** |
| **D4：`DivFrame` 可构造占比** | L1：**39,439 / 100,000（39.4390%）**<br>全层：**39,435 / 100,000（39.4350%）** | L1：**100,000 / 100,000（100.0000%）**<br>全层：**100,000 / 100,000（100.0000%）** | 提升 +60.5610%（L1）/ +60.5650%（全层） |

### 5.2 真实行情样本读数（BTC 1m 126 条已确认线段，`data/btc-segs.txt`）

1. **全链（126 段，`CarryNine(default)`）**：
   - 塔深均为 2；L0 切点完全一致（15 块，覆盖 119 段：`[0,4,15,24,31,38,48,57,61,70,79,87,94,103,110,119]`）；L0 含 **5 个逆向块**（`#0 [0,4)`、`#1 [4,15)`、`#4 [31,38)`、`#7 [57,61)`、`#11 [87,94)`）、0 个平端块。
   - **第 1 层规范切点实际分叉**：现行 L1 切点为 `[0, 79, 103]`（局部 `[0, 10, 13]`，2 块，其中 1 块亦为第 2 层逆向块，全塔共 6 个逆向块）；双轨 L1 切点变为 `[0, 87]`（局部 `[0, 11]`，1 块，全塔 0 个逆向块）。
   - 四项下游对比：
     - **D1 (`zZone`)**：不同（15 / 22 个合法 L1 中枢窗不同，含贪心最大中枢）；
     - **D2 (`classifyTrend`)**：有效双中枢对不同（`clsPair = 1`，`clsGreedy = 0`）；
     - **D3 (第三类破坏与在线块尾)**：任一 L1 窗 `departureIndex?` 与 `destroyed` 均不同（`= 1`），`firstOnlineBreakOrExpand?`（`seed0`）相同（`= 0`），L1 切点分叉（`= 1`）；
     - **D4 (`DivFrame`)**：现行不可构（L1 = 0，全层 = 0），双轨全层可构（L1 = 1，全层 = 1，且已由 `wit_BTC_dualTrack_canonical_and_divFrame` 在 Lean 4 内核验证）。
   - 全链在 `NoCap` 下不产生任何 L0 块（空塔，深度 0，四项均无差异且双方 `DivFrame` 均可构）。
2. **14 条共端分子链（`CarryNine(default)`）**：
   - 共 14 条，其中 5 条形成非空 L0 块（`chain#4 [7,30)`、`chain#6 [31,43)`、`chain#8 [44,69)`、`chain#11 [71,82)`、`chain#13 [83,126)`）；
   - 有 3/5 条含逆向块（`chain#4`、`chain#6`、`chain#13`），现行 `DivFrame` 均不可构（2/5 可构），双轨 5/5 全部可构；
   - `chain#13 [83,126)`（43 段，4 块，1 个逆向块）发生 `zZone` 差异（1/5 非空子链）；14 条子链上 `classifyTrend` 与第三类/在线块尾差异均为 0。

### 5.3 四项各自最短规范塔见证（默认九段，Lean 4 内核固定于 `Dual2493/PartDWitnesses.lean`）

全部 4 条见证均验证了 `ValidDecomp = true ∧ IsLocalCanonical = true`，且全部达到理论最短段数下界（由 `threeSeg_zigzag_not_reversed`，每个逆向折线块至少 4 段，且默认九段 `coreBroken` 需末块后再多 1 个破坏段）：

1. **D4（`DivFrame` 可构造性），5 段（理论最短 `4 + 1 = 5`），定理 `wit_D4_divFrame`**：
   - 价位折线：`[1, 3, 2, 3, 0, 1]`；L0 切点：`[0, 4]`。
   - 差别来源块：**块 `#0 [0, 4)`**（范围 `[0, 3]`，首段 `1→3` 向上，末价回落至 `0`，净向 `1→0` 向下，属逆向块）。
   - 对照结果：现行方向为 `.up`，已证对任意 `s.dir = .up` 不存在 `p.entry = 1 ∧ p.exit = 0` 的 `DirectedEndpoints`，故 `DivFrame` 不可构；双轨方向为 `.down`，内核直接构造真实 `DivFrame rC9 1 hD4`。
2. **D1（`zZone` 教义外缘），11 段（理论最短 `3 + 3 + 4 + 1 = 11`），定理 `wit_D1_zZone`**：
   - 价位折线：`[2, 4, 3, 6, 5, 6, 2, 4, 3, 5, 1, 2]`；L0 切点：`[0, 3, 6, 10]`。
   - 差别来源块：**块 `#2 [6, 10)`**（范围 `[1, 5]`，首段 `2→4` 向上，末价 `1 < 2` 向下逆向）。块 `#0`（`[2, 6]` 向上）与块 `#1`（`[2, 6]` 向下）不逆向。
   - 对照结果：L1 中枢 `[0, 3)` 的核为 `[2, 5]`，首段 `#0` 向上；现行下 `#2` 标 `.up` 被纳入 `zSegs`，`zZone.hull = [1, 6]`；双轨下 `#2` 标 `.down` 不入 `zSegs`，`zZone.hull = [2, 6]`。
3. **D3（第三类破坏与在线块尾），17 段（理论最短 `3 + 3 + 3 + 3 + 4 + 1 = 17`），定理 `wit_D3_thirdAndOnline`**：
   - 价位折线：`[6, 4, 6, 1, 2, 1, 13, 11, 15, 1, 2, 0, 12, 9, 12, 11, 15, 14]`；L0 切点：`[0, 3, 6, 9, 12, 16]`，L1 切点：`[0, 12]`。
   - 差别来源块：**仅块 `#4 [12, 16)` 逆向**（范围 `[9, 15]`，首段 `12→9` 向下，净向 `12→15` 向上）。
   - 对照结果：L1 最大延伸中枢为 `z = [0, 4)`（核 `[1, 6]`）；现行下 `#4` 标 `.down`，误被判为离开段 `#3` 后的向上第三类买点回试段：`z.thirdAt .up ys 3 = true`、`z.departureIndex? .up ys = some 3`、`z.destroyed ys = true`、`firstBreakOrExpand? ys 0 false = some (4, false)`、`firstOnlineBreakOrExpand? ys 0 false = some (4, false)`；双轨下 `#4` 标 `.up`，以上五项全部变为 `false` / `none`。
4. **D2（`classifyTrend` 走势分类），20 段（理论最短 `3 + 3 + 4 + 3 + 3 + 3 + 1 = 20`），定理 `wit_D2_classifyTrend`**：
   - 价位折线：`[20, 26, 21, 29, 27, 28, 25, 26, 24, 26, 0, 5, 1, 8, 6, 7, 3, 4, 2, 7, 6]`；L0 切点：`[0, 3, 6, 10, 13, 16, 19]`，L1 切点：`[0, 10]`。
   - 差别来源块：**仅块 `#2 [6, 10)` 逆向**（范围 `[0, 26]`，首段 `25→26` 向上，净向 `25→0` 向下）。
   - 对照结果：L1 双中枢 `z1 = [0, 3)` 与 `z2 = [3, 6)`（`z2.zZone = [0, 8]`）；现行下 `#2` 标 `.up` 纳入 `z1.zSegs`，把 `z1.zZone` 拖宽至 `[0, 29]` 与 `z2` 重叠（`expandsWith = true`，`classifyTrend = none`）；双轨下 `#2` 标 `.down` 不入 `z1.zSegs`，`z1.zZone = [20, 29]` 与 `z2 = [0, 8]` 严格分离（`expandsWith = false`，`classifyTrend = some .downtrend`）。
5. **附加见证（L1 规范切点分叉与落法乙-a 割裂证伪，30 段），定理 `wit_Bonus_cutsDiff_and_wrapper_splitBrain`**：
   - 价位折线：`[9, 7, 8, 5, 6, 4, 13, 10, 13, 6, 7, 5, 12, 1, 2, 1, 4, 3, 14, 10, 13, 5, 9, 7, 15, 11, 14, 2, 12, 2, 9]`；L0 切点 `[0,3,6,9,13,16,24,29]`，逆向块 `#3 [9, 13)` 与 `#5 [16, 24)`。
   - 对照结果：现行 L1 唯一规范切点为 `[0, 4]`（原始 `[0, 13]`），双轨为 `[0, 7]`（原始 `[0, 29]`）；`DeterministicBlocks rC9 1 ysCutDiffDual [0, 4] = false` 且 `rC9.rank 1 ysCutDiffCurr [] 0 7 = none`，证明消费端局部重标方案无法与现行塔切点自洽。

---

## 六、每条新定理的陈述原文

以下逐字照抄本次试验全部新增模块及双轨复验核心模块中的定理陈述（共 97 条，全部通过 Lean 4.36 `-D warningAsError=true` 与无非标准公理审计，见 `logs/axioms.log`）：

### PartADesign.lean

```lean
theorem seg_ext {s1 s2 : Seg P}
    (hd : s1.dir = s2.dir) (hr : s1.range = s2.range) (hsp : s1.source = s2.source)
    (hen : s1.entry = s2.entry) (hex : s1.exit = s2.exit) : s1 = s2
```

```lean
theorem bar_ext {b1 b2 : Bar P} (hlo : b1.lo = b2.lo) (hhi : b1.hi = b2.hi) : b1 = b2
```

```lean
theorem segToDirectedEndpoints_prices (s : Seg P) :
    (segToDirectedEndpoints s).entry = s.entry ∧ (segToDirectedEndpoints s).exit = s.exit
```

```lean
theorem netDirFallbackFirst_mapEmb (f : OrderEmb A B) (a z : Seg A) :
    netDirFallbackFirst (a.mapEmb f) (z.mapEmb f) = netDirFallbackFirst a z
```

```lean
theorem netDirFallbackFirst_dual (a z : Seg A) :
    netDirFallbackFirst (dualSeg a) (dualSeg z) = (netDirFallbackFirst a z).flip
```

```lean
theorem netDirOpt_mapEmb (f : OrderEmb A B) (a z : Seg A) :
    netDirOpt (a.mapEmb f) (z.mapEmb f) = netDirOpt a z
```

```lean
theorem netDirOpt_dual (a z : Seg A) :
    netDirOpt (dualSeg a) (dualSeg z) = (netDirOpt a z).map Dir.flip
```

```lean
theorem netDirNaiveLe_not_dual :
    ∃ a z : Seg Nat, netDirNaiveLe (dualSeg a) (dualSeg z) ≠ (netDirNaiveLe a z).flip
```

```lean
theorem seg_wrap_equiv (s : Seg P) (w : DualSegWrap P) :
    wrapToSeg (segToWrap s) = s ∧ segToWrap (wrapToSeg w) = w
```

### PartB1DivFrame.lean

```lean
theorem frame_iff (r : BlockRule.{0}) (d : Nat) (h : List ℚ) (xs : List (Seg ℚ)) :
    (∃ f : DivFrame r d h, f.stage.steps = xs) ↔
    xs.Pairwise (fun a b => a.source.last ≤ b.source.first) ∧
    (∀ i : Fin xs.length, let s
```

```lean
theorem coarsen_dualTrack_endpoints {xs : List (Seg P)} {i j : Nat} {u : Seg P}
    (hc : BlockRule.coarsen xs i j .dualTrack = some u) :
    ∃ (hi : i < xs.length) (hj1 : j - 1 < xs.length),
      i < j ∧ j ≤ xs.length ∧
      u.entry = (xs[i]'hi).entry ∧
      u.exit = (xs[j - 1]'hj1).exit ∧
      u.dir = CoarseDirPolicy.dualTrack.dirOf (xs[i]'hi) (xs[j - 1]'hj1)
```

```lean
theorem stage_ascend_aligned {base : AltSeq P} {st up : Stage P} {marks localCuts : List Nat}
    (hal : StageEndpointsAligned base st)
    (hasc : st.ascend .dualTrack marks = some (localCuts, up)) :
    StageEndpointsAligned base up
```

```lean
theorem tower_allStages_base_endpoints {r : BlockRule.{u}} {base : AltSeq P}
    (t : LevelTower r .dualTrack base) {levels : List (Stage P × List Nat)} {top : Stage P}
    (hs : t.stages? = some (levels, top)) :
    ∀ st ∈ levels.map Prod.fst ++ [top], StageEndpointsAligned base st
```

```lean
theorem tower_allStages_directedEndpoints {r : BlockRule.{u}} {base : AltSeq P}
    (t : LevelTower r .dualTrack base) {levels : List (Stage P × List Nat)} {top : Stage P}
    (hs : t.stages? = some (levels, top)) :
    ∀ st ∈ levels.map Prod.fst ++ [top],
      ∃ hlen : st.raw.length = st.items.length + 1,
        ∀ (k : Nat) (hk : k < st.items.length),
          let r0
```

```lean
theorem coarsen_preserves_historyBound {h : List ℚ} {xs : List (Seg ℚ)} {i j : Nat} {u : Seg ℚ}
    (hb : HistoryBoundContig h xs)
    (hc : BlockRule.coarsen xs i j .dualTrack = some u) :
    ∃ (hi : i < xs.length) (hj1 : j - 1 < xs.length),
      u.source.first = (xs[i]'hi).source.first ∧
      u.source.last = (xs[j - 1]'hj1).source.last ∧
      u.source.last < h.length ∧
      bounds? h u.source = some (u.range.lo, u.range.hi) ∧
      h[u.source.first]? = some u.entry ∧
      h[u.source.last]? = some u.exit
```

```lean
theorem stage_ascend_historyBoundContig {h : List ℚ} {st up : Stage ℚ} {marks localCuts : List Nat}
    (hb : HistoryBoundContig h st.items)
    (hasc : st.ascend .dualTrack marks = some (localCuts, up)) :
    HistoryBoundContig h up.items
```

```lean
theorem divFrame_exists_of_historyBoundContig (r : BlockRule.{0}) (d : Nat)
    {h : List ℚ} {xs : List (Seg ℚ)} (hb : HistoryBoundContig h xs) :
    ∃ f : DivFrame r d h, f.stage.steps = xs
```

```lean
theorem tower_allStages_divFrame_exists {r : BlockRule.{0}} {h : List ℚ} {base : AltSeq ℚ}
    (hb : HistoryBoundContig h base.items)
    (t : LevelTower r .dualTrack base) {levels : List (Stage ℚ × List Nat)} {top : Stage ℚ}
    (hs : t.stages? = some (levels, top)) :
    (∀ d, ∀ st marks, levels[d]? = some (st, marks) →
      ∃ f : DivFrame r d h, f.stage.steps = st.items) ∧
    (∃ f : DivFrame r levels.length h, f.stage.steps = top.items)
```

```lean
theorem pricesQ_historyBoundContig (ps : List Nat) :
    HistoryBoundContig (ps.map (fun n : Nat => (n : ℚ))) (pricesQ ps)
```

```lean
theorem wit_A6_dualTrack_divFrame :
    ValidDecomp towerA6Nat = true ∧
    IsLocalCanonical towerA6Nat = true ∧
    ∃ (levels : List (Stage ℚ × List Nat)) (top : Stage ℚ),
      towerA6Q.stages? = some (levels, top) ∧
      (∀ d st marks, levels[d]? = some (st, marks) →
        ∃ f : DivFrame rC9 d hA6, f.stage.steps = st.items) ∧
      (∃ f : DivFrame rC9 levels.length hA6, f.stage.steps = top.items)
```

```lean
theorem wit_A7_dualTrack_divFrame :
    ValidDecomp towerA7Nat = true ∧
    IsLocalCanonical towerA7Nat = true ∧
    ∃ (levels : List (Stage ℚ × List Nat)) (top : Stage ℚ),
      towerA7Q.stages? = some (levels, top) ∧
      (∀ d st marks, levels[d]? = some (st, marks) →
        ∃ f : DivFrame rC9 d hA7, f.stage.steps = st.items) ∧
      (∃ f : DivFrame rC9 levels.length hA7, f.stage.steps = top.items)
```

### PartB1MarketWitness.lean

```lean
theorem quadSegsQ_historyBoundContig (rs : List (Nat × Nat × Nat × Nat × Dir))
    (hvalid : rs.all validRawTuple = true) :
    HistoryBoundContig (quadHistory rs) (quadSegsQ rs)
```

```lean
theorem wit_BTC_dualTrack_canonical_and_divFrame :
    ValidDecomp towerBTC = true ∧
    IsLocalCanonical towerBTC = true ∧
    DeterministicBlocks rC9 1 ysBTCCurr [0, 10, 13] = true ∧
    DeterministicBlocks rC9 1 ysBTCDual [0, 10, 13] = false ∧
    DeterministicBlocks rC9 1 ysBTCDual [0, 11] = true ∧
    ∃ (levels : List (Stage ℚ × List Nat)) (top : Stage ℚ),
      towerBTCQ.stages? = some (levels, top) ∧
      (∀ d st marks, levels[d]? = some (st, marks) →
        ∃ f : DivFrame rC9 d hBTC, f.stage.steps = st.items) ∧
      (∃ f : DivFrame rC9 levels.length hBTC, f.stage.steps = top.items)
```

### PartB3ShapeAndNucleation.lean

```lean
theorem seamMonotone_of_trueJoined {ys : List (Seg P)} (htj : TrueJoined ys) :
    SeamMonotone ys
```

```lean
theorem trueJoined_of_coarsen_row {xs : List (Seg P)} {m : Nat} (r : CutRowDual xs m)
    (htj : TrueJoined xs) : TrueJoined r.items
```

```lean
theorem tower_allStages_trueJoined {r : BlockRule.{u}} {base : AltSeq P}
    (htj : TrueJoined base.items)
    (t : LevelTower r .dualTrack base) {levels : List (Stage P × List Nat)} {top : Stage P}
    (hs : t.stages? = some (levels, top)) :
    ∀ st ∈ levels.map Prod.fst ++ [top], TrueJoined st.items
```

```lean
theorem tower_allStages_seamMonotone {r : BlockRule.{u}} {base : AltSeq P}
    (htj : TrueJoined base.items)
    (t : LevelTower r .dualTrack base) {levels : List (Stage P × List Nat)} {top : Stage P}
    (hs : t.stages? = some (levels, top)) :
    ∀ st ∈ levels.map Prod.fst ++ [top], SeamMonotone st.items
```

```lean
theorem singletonCoarse_dualTrack {xs : List (Seg P)} {i : Nat} (hi : i < xs.length) :
    BlockRule.coarsen xs i (i + 1) .dualTrack = some xs[i]
```

```lean
theorem O4Sufficient_dualTrack {xs : List (Seg P)} {m : Nat} (r : CutRowDual xs m)
    (hj : Joined xs) (he : HullAtEndsDual r) : Joined r.items
```

```lean
theorem O4Minimal_dualTrack {xs : List (Seg P)} {m : Nat} (r : CutRowDual xs m)
    (hj : Joined xs) (ho : AllOddDual r) (hl : xs.length < 4) : Joined r.items
```

```lean
theorem O4Witness_dualTrack :
    Alternating o4Xs ∧ Joined o4Xs ∧ AllOddDual o4Row ∧
    TrueJoined o4Row.items ∧ SeamMonotone o4Row.items ∧ ¬ Joined o4Row.items
```

```lean
theorem alternating_dualTrack_iff {xs : List (Seg P)} {m : Nat} (r : CutRowDual xs m) :
    Alternating r.items ↔
      ∀ (i : Nat) (h : i + 1 < m),
        CoarseDirPolicy.dualTrack.dirOf (r.first ⟨i, by omega⟩) (r.last ⟨i, by omega⟩) ≠
        CoarseDirPolicy.dualTrack.dirOf (r.first ⟨i + 1, h⟩) (r.last ⟨i + 1, h⟩)
```

```lean
theorem alternating_dualTrack_trueJoined_nonflat_iff {xs : List (Seg P)} {m : Nat}
    (r : CutRowDual xs m) (htj : TrueJoined xs)
    (hnonflat : ∀ i : Fin m, (r.first i).entry ≠ (r.last i).exit) :
    Alternating r.items ↔
      ∀ (i : Nat) (h : i + 1 < m),
        let p0
```

```lean
theorem threeSeg_zigzag_not_reversed {s0 s1 s2 : Seg P}
    (h0 : s0.entry = s0.zigStart ∧ s0.exit = s0.zigEnd)
    (h2 : s2.entry = s2.zigStart ∧ s2.exit = s2.zigEnd)
    (hdir02 : s0.dir = s2.dir)
    (hseed : (Center.seedBounds s0 s1 s2).1 ≤ (Center.seedBounds s0 s1 s2).2) :
    CoarseDirPolicy.dualTrack.dirOf s0 s2 = s0.dir
```

```lean
theorem wit_allOdd_loses_alt_canonical :
    ValidDecomp towerOddLose = true ∧
    IsLocalCanonical towerOddLose = true ∧
    (∀ p ∈ c0OddLose.marks.zip c0OddLose.marks.tail, (p.2 - p.1) % 2 = 1) ∧
    ∃ levels top, towerOddLose.stages? = some (levels, top) ∧
      top.items.map Seg.dir = [.up, .up] ∧ ¬ Alternating top.items
```

```lean
theorem wit_evenBlock_keeps_alt_canonical :
    ValidDecomp towerEvenKeep = true ∧
    IsLocalCanonical towerEvenKeep = true ∧
    (c0EvenKeep.marks[1]! - c0EvenKeep.marks[0]!) % 2 = 0 ∧
    ∃ levels top, towerEvenKeep.stages? = some (levels, top) ∧
      top.items.map Seg.dir = [.down, .up] ∧ Alternating top.items
```

```lean
theorem sameRanges_length {xs ys : List (Seg P)} (h : SameRanges xs ys) :
    xs.length = ys.length
```

```lean
theorem sameRanges_getElem? {xs ys : List (Seg P)} (h : SameRanges xs ys) (i : Nat) :
    (xs[i]?).map Seg.range = (ys[i]?).map Seg.range
```

```lean
theorem sameRanges_drop {xs ys : List (Seg P)} (h : SameRanges xs ys) (k : Nat) :
    SameRanges (xs.drop k) (ys.drop k)
```

```lean
theorem sameRanges_extract {xs ys : List (Seg P)} (h : SameRanges xs ys) (i j : Nat) :
    SameRanges (xs.extract i j) (ys.extract i j)
```

```lean
theorem seedBounds_eq_of_sameRange {a b c a' b' c' : Seg P}
    (ha : a.range = a'.range) (hb : b.range = b'.range) (hc : c.range = c'.range) :
    Center.seedBounds a b c = Center.seedBounds a' b' c'
```

```lean
theorem canSeedCenter_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys) (i : Nat) :
    Center.CanSeedCenter xs i = Center.CanSeedCenter ys i
```

```lean
theorem extRun_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys) (start : Nat) :
    extRun xs start = extRun ys start
```

```lean
theorem window?_isSome_and_core_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys)
    (i j : Nat) :
    (Center.window? xs i j).isSome = (Center.window? ys i j).isSome ∧
    (Center.window? xs i j).map Center.core = (Center.window? ys i j).map Center.core
```

```lean
theorem firstSeedFrom_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys) (start : Nat) :
    firstSeedFrom xs start = firstSeedFrom ys start
```

```lean
theorem coarsen_range_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys) (i j : Nat) :
    (BlockRule.coarsen xs i j .dualTrack).map Seg.range =
    (BlockRule.coarsen ys i j .dualTrack).map Seg.range
```

```lean
theorem nineAt_and_blockExtWithin_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys)
    (i bound : Nat) :
    nineAt xs i = nineAt ys i ∧ blockExtWithin bound xs = blockExtWithin bound ys
```

```lean
theorem level1_nucleation_invariant_of_sameRanges {l1Curr l1Dual : List (Seg P)}
    (hr : SameRanges l1Curr l1Dual) :
    (∀ i, Center.CanSeedCenter l1Curr i = Center.CanSeedCenter l1Dual i) ∧
    (∀ start, firstSeedFrom l1Curr start = firstSeedFrom l1Dual start) ∧
    (∀ start, extRun l1Curr start = extRun l1Dual start)
```

### PartDWitnesses.lean

```lean
theorem wit_D4_divFrame :
    ValidDecomp towerD4 = true ∧
    IsLocalCanonical towerD4 = true ∧
    (level1Of towerD4).map Seg.dir = [.down] ∧
    (relabelAsFirstSeg altD4.items c0D4.marks (level1Of towerD4)).map Seg.dir = [.up] ∧
    (∀ s : Seg ℚ, s.dir = .up → ∀ p : DirectedEndpoints s, ¬ (p.entry = (1 : ℚ) ∧ p.exit = (0 : ℚ))) ∧
    ∃ levels top, towerD4Q.stages? = some (levels, top) ∧
      levels.length = 1 ∧
      ∃ f : DivFrame rC9 1 hD4, f.stage.steps = top.items
```

```lean
theorem wit_D1_zZone :
    ValidDecomp towerD1 = true ∧
    IsLocalCanonical towerD1 = true ∧
    ysD1Curr.map Seg.dir = [.up, .down, .up] ∧
    ysD1Dual.map Seg.dir = [.up, .down, .down] ∧
    zD1Curr.zZone.hull.lo = 1 ∧ zD1Curr.zZone.hull.hi = 6 ∧
    zD1Dual.zZone.hull.lo = 2 ∧ zD1Dual.zZone.hull.hi = 6 ∧
    zD1Curr.zZone.hull ≠ zD1Dual.zZone.hull
```

```lean
theorem wit_D3_thirdAndOnline :
    ValidDecomp towerD3 = true ∧
    IsLocalCanonical towerD3 = true ∧
    ysD3Curr.map Seg.dir = [.down, .up, .down, .up, .down] ∧
    ysD3Dual.map Seg.dir = [.down, .up, .down, .up, .up] ∧
    zD3Curr.thirdAt .up ysD3Curr 3 = true ∧
    zD3Dual.thirdAt .up ysD3Dual 3 = false ∧
    zD3Curr.departureIndex? .up ysD3Curr = some 3 ∧
    zD3Dual.departureIndex? .up ysD3Dual = none ∧
    zD3Curr.destroyed ysD3Curr = true ∧
    zD3Dual.destroyed ysD3Dual = false ∧
    firstBreakOrExpand? ysD3Curr 0 false = some (4, false) ∧
    firstBreakOrExpand? ysD3Dual 0 false = none ∧
    firstOnlineBreakOrExpand? ysD3Curr 0 false = some (4, false) ∧
    firstOnlineBreakOrExpand? ysD3Dual 0 false = none
```

```lean
theorem wit_D2_classifyTrend :
    ValidDecomp towerD2 = true ∧
    IsLocalCanonical towerD2 = true ∧
    ysD2Curr.map Seg.dir = [.up, .down, .up, .up, .down, .up] ∧
    ysD2Dual.map Seg.dir = [.up, .down, .down, .up, .down, .up] ∧
    z1D2Curr.zZone.hull.lo = 0 ∧ z1D2Curr.zZone.hull.hi = 29 ∧
    z1D2Dual.zZone.hull.lo = 20 ∧ z1D2Dual.zZone.hull.hi = 29 ∧
    expandsWith z1D2Curr z2D2Curr = true ∧
    expandsWith z1D2Dual z2D2Dual = false ∧
    classifyTrend finD2Curr = none ∧
    classifyTrend finD2Dual = some .downtrend
```

```lean
theorem wit_Bonus_cutsDiff_and_wrapper_splitBrain :
    ValidDecomp towerCutDiffDual = true ∧
    IsLocalCanonical towerCutDiffDual = true ∧
    DeterministicBlocks rC9 1 ysCutDiffCurr [0, 4] = true ∧
    DeterministicBlocks rC9 1 ysCutDiffDual [0, 4] = false ∧
    DeterministicBlocks rC9 1 ysCutDiffDual [0, 7] = true ∧
    rC9.preferred 1 ysCutDiffCurr [] 0 4 = true ∧
    rC9.preferred 1 ysCutDiffDual [] 0 4 = false ∧
    rC9.rank 1 ysCutDiffCurr [] 0 7 = none ∧
    rC9.rank 1 ysCutDiffDual [] 0 7 = some 2 ∧
    ¬ Nonempty (StageLedger rC9 1 ysCutDiffCurr [0, 7])
```

### PartB2InterfaceLaws.lean（双轨复验主干核心定理）

```lean
theorem carryNine_contracts (p : CarryNineParams) : LawContracts (carryNineRule p)
```

```lean
theorem carryNine_seeded (p : CarryNineParams) : LawSeeded (carryNineRule p)
```

```lean
theorem carryNine_orderInvariant (p : CarryNineParams) : LawOrderInvariant (carryNineRule p)
```

```lean
theorem carryNine_mirrorInvariant (p : CarryNineParams) : LawMirrorInvariant (carryNineRule p)
```

```lean
theorem carryNine_stable (p : CarryNineParams) : LawStable (carryNineRule p)
```

```lean
theorem carryNine_interfaceLaws (p : CarryNineParams) : InterfaceLaws (carryNineRule p)
```

```lean
theorem nocap_contracts : LawContracts noCapRule
```

```lean
theorem nocap_seeded : LawSeeded noCapRule
```

```lean
theorem nocap_orderInvariant : LawOrderInvariant noCapRule
```

```lean
theorem nocap_mirrorInvariant : LawMirrorInvariant noCapRule
```

```lean
theorem nocap_stable : LawStable noCapRule
```

```lean
theorem nocap_interfaceLaws : InterfaceLaws noCapRule
```

```lean
theorem sameLevel_contracts (d : Nat) (sub : BlockRule.{u}) (hsub : LawContracts sub) :
    LawContracts (sameLevelRule d sub)
```

```lean
theorem sameLevel_seeded (d : Nat) (sub : BlockRule.{u}) (hsub : LawSeeded sub) :
    LawSeeded (sameLevelRule d sub)
```

```lean
theorem sameLevel_orderInvariant (d : Nat) (sub : BlockRule.{u}) (hsub : LawOrderInvariant sub) :
    LawOrderInvariant (sameLevelRule d sub)
```

```lean
theorem sameLevel_mirrorInvariant (d : Nat) (sub : BlockRule.{u}) (hsub : LawMirrorInvariant sub) :
    LawMirrorInvariant (sameLevelRule d sub)
```

```lean
theorem sameLevel_stable (d : Nat) (sub : BlockRule.{u}) (hsub : LawStable sub) :
    LawStable (sameLevelRule d sub)
```

```lean
theorem sameLevel_zero_interfaceLaws (sub : BlockRule.{u}) :
    InterfaceLaws (sameLevelRule 0 sub)
```

```lean
theorem sameLevel_carry_interfaceLaws (d : Nat) (p : CarryNineParams) :
    InterfaceLaws (sameLevelRule d (carryNineRule p))
```

```lean
theorem sameLevel_nocap_interfaceLaws (d : Nat) :
    InterfaceLaws (sameLevelRule d noCapRule)
```

### PartB2CanonicalTower.lean（双轨复验主干核心定理）

```lean
theorem carry_minThree_param (p : CarryNineParams) : MinThree (carryNineRule p)
```

```lean
theorem carry_det_param (p : CarryNineParams) : DeterministicRule (carryNineRule p)
```

```lean
theorem localCanonical_carry_param_unique (p : CarryNineParams) :
    LocalCanonicalUnique (carryNineRule p) dir base
```

```lean
theorem localCanonical_nocap_unique {A : Type} [LinearOrder A] {b : AltSeq A} :
    LocalCanonicalUnique noCapRule dir b
```

```lean
theorem localCanonical_sameLevel_unique (d : Nat) (sub : BlockRule.{u})
    (hd : DeterministicRule sub) (hm : MinThree sub) :
    LocalCanonicalUnique (sameLevelRule d sub) dir base
```

```lean
theorem localCanonical_sameLevel_zero_unique (sub : BlockRule.{u}) :
    LocalCanonicalUnique (sameLevelRule 0 sub) dir base
```

```lean
theorem canonicalUniqueSpec_carry_param (p : CarryNineParams) (extract : History P → AltSeq P) :
    CanonicalUniqueSpec (carryNineRule p) dir extract
```

```lean
theorem canonicalUniqueSpec_nocap {A : Type} [LinearOrder A] (extract : History A → AltSeq A) :
    CanonicalUniqueSpec noCapRule dir extract
```

```lean
theorem canonicalUniqueSpec_sameLevel (extract : History P → AltSeq P) (d : Nat)
    (sub : BlockRule.{u}) (hd : DeterministicRule sub) (hm : MinThree sub) :
    CanonicalUniqueSpec (sameLevelRule d sub) dir extract
```

```lean
theorem canonicalUniqueSpec_sameLevel_zero (extract : History P → AltSeq P)
    (sub : BlockRule.{u}) :
    CanonicalUniqueSpec (sameLevelRule 0 sub) dir extract
```

```lean
theorem closed_unique_carry (p : CarryNineParams) (extract : History P → AltSeq P)
    (h : History P) :
    ∃ a : LocalCanonicalDecomp (carryNineRule p) dir (extract h),
      ∀ b : LocalCanonicalDecomp (carryNineRule p) dir (extract h), a = b
```

```lean
theorem closed_unique_nocap {A : Type} [LinearOrder A]
    (extract : History A → AltSeq A) (h : History A) :
    ∃ a : LocalCanonicalDecomp noCapRule dir (extract h),
      ∀ b : LocalCanonicalDecomp noCapRule dir (extract h), a = b
```

```lean
theorem closed_unique_sameLevel_carry (d : Nat) (p : CarryNineParams)
    (extract : History P → AltSeq P) (h : History P) :
    ∃ a : LocalCanonicalDecomp (sameLevelRule d (carryNineRule p)) dir (extract h),
      ∀ b : LocalCanonicalDecomp (sameLevelRule d (carryNineRule p)) dir (extract h), a = b
```

```lean
theorem closed_unique_sameLevel_nocap {A : Type} [LinearOrder A]
    (d : Nat) (extract : History A → AltSeq A) (h : History A) :
    ∃ a : LocalCanonicalDecomp (sameLevelRule d noCapRule) dir (extract h),
      ∀ b : LocalCanonicalDecomp (sameLevelRule d noCapRule) dir (extract h), a = b
```

```lean
theorem closed_unique_sameLevel_zero (sub : BlockRule.{u}) (extract : History P → AltSeq P)
    (h : History P) :
    ∃ a : LocalCanonicalDecomp (sameLevelRule 0 sub) dir (extract h),
      ∀ b : LocalCanonicalDecomp (sameLevelRule 0 sub) dir (extract h), a = b
```

### PartB2History.lean（双轨复验主干核心定理）

```lean
theorem legacy_carry_universal_iff (p : CarryNineParams) (dir : CoarseDirPolicy) :
    (∀ b : AltSeq Nat, Nonempty (LegacyAllStartsDecomp (carryNineRule p) dir b)) ↔
      p.timing = .seeded ∧ p.searchLead = true
```

```lean
theorem recovered_S1C :
    bS1C.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) ∧
    ¬ Nonempty (LegacyAllStartsDecomp (sameLevelRule 1 defaultCarryRule) .dualTrack bS1C) ∧
    ValidDecomp tS1C = true ∧ IsLocalCanonical tS1C = true ∧ tS1C.cuts = [[0, 3, 6, 9, 12]]
```

```lean
theorem recovered_S1N :
    bS1N.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) ∧
    ¬ Nonempty (LegacyAllStartsDecomp (sameLevelRule 1 noCapRule) .dualTrack bS1N) ∧
    ValidDecomp tS1N = true ∧ IsLocalCanonical tS1N = true ∧ tS1N.cuts = [[0, 4, 8, 12, 16]]
```

```lean
theorem recovered_C22 :
    bC22.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) ∧
    ¬ Nonempty (LegacyAllStartsDecomp defaultCarryRule .dualTrack bC22) ∧
    ValidDecomp tC22 = true ∧ IsLocalCanonical tC22 = true ∧ tC22.cuts = [[0, 3, 6, 9, 12, 16, 21]]
```

```lean
theorem recovered_N28 :
    bN28.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) ∧
    ¬ Nonempty (LegacyAllStartsDecomp noCapRule .dualTrack bN28) ∧
    ValidDecomp tN28 = true ∧ IsLocalCanonical tN28 = true ∧ tN28.cuts = [[0, 5, 10, 14, 18, 23, 27]]
```

```lean
theorem pos_checks_carry :
    IsLocalCanonical (emptyTower defaultCarryRule .dualTrack bPos) = false ∧
    ValidDecomp tPosC = true ∧ IsLegacyAllStartsCanonical tPosC = true ∧ IsLocalCanonical tPosC = true ∧
    ∀ a : LocalCanonicalDecomp defaultCarryRule .dualTrack bPos, a.val.cuts = [[0, 5]]
```

```lean
theorem pos_checks_nocap :
    IsLocalCanonical (emptyTower noCapRule .dualTrack bPos) = false ∧
    ValidDecomp tPosN = true ∧ IsLegacyAllStartsCanonical tPosN = true ∧ IsLocalCanonical tPosN = true ∧
    ∀ a : LocalCanonicalDecomp noCapRule .dualTrack bPos, a.val.cuts = [[0, 5]]
```

```lean
theorem pos_checks_sameLevel :
    IsLocalCanonical (emptyTower (sameLevelRule 0 noCapRule) .dualTrack bPos) = false ∧
    ValidDecomp tPosS = true ∧ IsLegacyAllStartsCanonical tPosS = true ∧ IsLocalCanonical tPosS = true ∧
    ∀ a : LocalCanonicalDecomp (sameLevelRule 0 noCapRule) .dualTrack bPos, a.val.cuts = [[0, 3]]
```

```lean
theorem localCanonical_not_iff_legacy :
    (IsLocalCanonical (emptyTower defaultCarryRule .dualTrack bC) = true ∧
      IsLegacyAllStartsCanonical (emptyTower defaultCarryRule .dualTrack bC) = false) ∧
    (IsLocalCanonical (emptyTower noCapRule .dualTrack bN) = true ∧
      IsLegacyAllStartsCanonical (emptyTower noCapRule .dualTrack bN) = false) ∧
    (IsLocalCanonical (emptyTower (sameLevelRule 0 noCapRule) .dualTrack bS) = true ∧
      IsLegacyAllStartsCanonical (emptyTower (sameLevelRule 0 noCapRule) .dualTrack bS) = false)
```


---

## 七、没做完或证不出的

本试验要交付的 A、B、C、D、E 五大项全部完成，无未证出的核心定理。以下范围边界与未扩展项照实说明：

1. **落法乙-b 与平端策略 F2 未做第二份全库实敲重编译**：本试验按要求在比较后择定落法甲 + F1 做完 59 模块实替与全量 `FM-lock-v3` 差量；落法乙-b（70 条直接引用 `Seg` 的人工受锁声明）与平端策略 F2（113 条引用 `Dir`/`.dir` 的人工受锁声明）的改动清单是通过对 `baseline/` 全部 33 个受锁模块逐声明静态扫描并核对 `baseline/statement-lock.json` 得出的精确声明集合，未额外复制第二、第三份 `formal_math` 做完整编译。
2. **`trial/` 副本刻意保留 C.1 失败现场**：依铁律「编不过的既有定理照实记为失败，不用 `sorry` 顶上，也不删」，`trial/` 仅改 4 个定义文件，未修改 `Chan/Proofs/` 与 `ChanTest/`。被阻塞的 4 个模块的逐声明错误清单是通过外部临时目录 `build/probe-src/` 解除前置阻塞后测得（留存 `logs/trial-unblocked-probe.log` 与 `logs/trial-unblocked-probe-history.log`）；B.2 的全部接口律与规范塔存在唯一复验均以独立模块落于 `research/Dual2493/` 并全量编译与公理审计。
3. **`NoCap` 规则的 D 项最短内核见证**：D 项读数同时给出了 `CarryNine(default)` 与 `NoCap` 两套规则在 100,000 条 60 段及 BTC 126 段上的完整对照；四项最短内核固定规范塔见证聚焦主干默认规则 `carryNineRule CarryNineParams.default`，未另为 `NoCap` 单独构造 4 条内核见证。
4. **`parseSegments` 对非交替退化输入段的回退**：在 `trial/Chan/Defs/Base/Segment.lean` 中，若底层 `segmentTrace` 出现相邻两段同向的极端退化情形，`parseSegments.go` 强制翻转方向并回退取凸包两端以维持 `AltSeq` 交替与 `directed` 不变式；正常交替线段序列直接透传 `Segment.toSeg` 的真实首尾端价。

---

## 八、产物清单与 sha256、主干副本摘要对比、公理日志与构建日志位置、镜像提交 SHA

### 8.1 主干副本摘要对比

- 基准固定提交：`405fb24662acd41e689149b9f3dd318ab6b2e6e9`（`formal_math/` 共 63 个文件）
- 开工前摘要清单：`baseline-before.sha256`（63 行）
- 完工后摘要清单：`baseline-after.sha256`（63 行）
- 前后比对结果：`logs/baseline-diff.log`（**0 行差异，63/63 逐字节完全一致**）
- 与固定提交对象库逐文件核验：`logs/baseline-verify.log`（**`matched=63 mismatched=0 total=63`**）
- `trial/` 相对 `baseline/` 差异文件数：**仅 4 个**（`Chan/Defs/Alt/Basic.lean`、`Chan/Defs/Base/Segment.lean`、`Chan/Defs/Level/Rule.lean`、`Chan/Defs/Level/CarryNine.lean`）

### 8.2 公理日志、构建日志与卫生扫描位置

- 主干基线全量构建日志（59/59 通过）：`logs/baseline-build.log`
- 主干基线语句锁零偏差验证：`logs/baseline-lock-check.json`（`UNCHANGED=3424, CHANGED=0, REMOVED=0, ADDED=0`）
- 替换试验 Pass 1a 构建日志（仅改 2 核心文件）：`logs/trial-pass1a-all.log`
- 替换试验 Pass 1b 构建日志（补齐 4 定义文件，52/59 通过，3 失败，4 阻塞）：`logs/trial-pass1b-all.log`
- 解除阻塞探针日志：`logs/trial-unblocked-probe.log`、`logs/trial-unblocked-probe-history.log`
- 语句锁差量日志：`logs/trial-lock-diff.log`、`logs/trial-lock-diff.json`
- 新增研究模块全量构建日志（8/8 通过，`-D warningAsError=true`）：`logs/research-build.log`
- 全量公理清单审计日志（覆盖全部 12 模块、**1,403 条定理 = 713 条公开 + 690 条私有**，`union_axioms=[propext, Quot.sound, Classical.choice]`）：`logs/axioms.log`
- 静态禁用项卫生扫描日志（13 文件，`banned_code_hits=0`，零 `sorry`/`native_decide`/`axiom`/`unsafe`/`implemented_by`/`extern`）：`logs/hygiene.log`
- D 项 100,000 条随机样本 + BTC 126 段下游测量日志：`logs/downstream-measure.log`

### 8.3 产物清单与 sha256（汇总文件见 `artifacts.sha256`）

| 文件相对路径（位于 `/Volumes/AgentStorage/fm/tmp/fm-pre-2493-dual/`） | 字节数 | SHA-256 |
|---|---:|---|
| `baseline-before.sha256` | 5906 | `d19e054a68d330189afebee7d52059d807423abbec0849996fe9e59fcab7b7eb` |
| `baseline-after.sha256` | 5906 | `d19e054a68d330189afebee7d52059d807423abbec0849996fe9e59fcab7b7eb` |
| `data/btc-segs.txt` | 2107 | `774bcd091634ac4ccbd370da2221646f39bc369dec007beb5b67e0f8cfa784eb` |
| `trial/Chan/Defs/Alt/Basic.lean` | 4811 | `94ba21c53996d9af1e4049558ea53ede543f18c56ca24c9e9aa6e480f311ba66` |
| `trial/Chan/Defs/Base/Segment.lean` | 31092 | `12a9899bca33cccec6d7319f694971080f0e46ab764207ae8462d1f711442c14` |
| `trial/Chan/Defs/Level/Rule.lean` | 12623 | `b1d9cdc2291b698d86a89320fd12db2f025c609b5c2e8a148df81e8ed8639bc1` |
| `trial/Chan/Defs/Level/CarryNine.lean` | 10316 | `cf64511dc19beb44d6925b6835b098abc00e3df39388c4aefd659188da56efda` |
| `research/Dual2493/PartADesign.lean` | 7137 | `b7a1d71e7c98dc59af1dc338f5c0c12adf8319b330352bd0f5a770d5239d8881` |
| `research/Dual2493/PartB2InterfaceLaws.lean` | 94754 | `3e73dc34d8d025ffd89ae28efb7dbdca39e3c79845ce18b6a5c99fde2e721ee6` |
| `research/Dual2493/PartB2CanonicalTower.lean` | 33691 | `9b4f49bb77a974e13b5c39e68f49d8e2cc6da8379768ecbc1bec6318109c1aa8` |
| `research/Dual2493/PartB2History.lean` | 42561 | `6d1805627df93f79389b39add0c2423f6feee19e43e295d4e4c038993fe6f83b` |
| `research/Dual2493/PartB1DivFrame.lean` | 46925 | `f93c6f094ef11cd28ec008b4841ed796f76da3e9d4f0f6e21b55333e7bb35d84` |
| `research/Dual2493/PartB3ShapeAndNucleation.lean` | 41862 | `244c9919b4bce840550865102ce3305cc3398da20be7fbd713cd3949edbf5290` |
| `research/Dual2493/PartDWitnesses.lean` | 15559 | `a30ea2460ecacfb2ffa793126886c2f74fafcdfb1c8d18f681abc41729fd61ec` |
| `research/Dual2493/PartB1MarketWitness.lean` | 18494 | `dd48dc9291356de1e45d08f01442c42bceb3116d363d45f685ead42fbc9f1403` |
| `research/Dual2493/AuditAllAxioms.lean` | 2696 | `9d2be53bbfc2c5205d473d66c916b730bd6f4416e537e11219d8693b0227efba` |
| `scripts/lean.sh` | 992 | `31275f4159abef34bc6491dc2f6c83f01dd5be37a761eb64749a32fa1d909020` |
| `scripts/rebuild.py` | 4175 | `a1ed83926b195cdfe88541b5b6b720caa6870b15fc4fd9240121c31cea27b62b` |
| `scripts/lock_dump.lean` | 1058 | `26f299f9ac3835fd48f1f6a9ac09a424d5f845bbc5e3c899535ddaf4f273235a` |
| `scripts/lock_diff.py` | 3540 | `e9f0f2eaf642a804f389208c116defa79af64929826f6f079dde8522c5792a48` |
| `scripts/build_research.sh` | 1043 | `f6ab413836a4a859a666550816884b1741bbe5d3d07957675d49093a0fb44451` |
| `scripts/measure_dual.cpp` | 35952 | `8326be1963f1b92279af2b5a6f398ea936c658bc47c6af96c8f7193269312dc0` |
| `scripts/measure_dual.cpp.txt` | 35952 | `8326be1963f1b92279af2b5a6f398ea936c658bc47c6af96c8f7193269312dc0` |
| `logs/baseline-build.log` | 6026 | `cb8f77952d4e755eb613c3b5120f622978547a3c653e39ba0b3fa06c4a5ed303` |
| `logs/baseline-lock-check.json` | 122 | `7f265d40d8ced9faab5940847af3697eb844c2af50504c719c23870729da043f` |
| `logs/baseline-diff.log` | 96 | `09f1e60df28ff6dab38c2bc68aeaa949434d028d2c7abcf2538537539f653936` |
| `logs/baseline-verify.log` | 107 | `98240f562e5c6373caf320c795651a006ffd441a29b738cebed4a4e7d1520342` |
| `logs/trial-pass1a-all.log` | 2191 | `10e41bc1eb7ffb8a4d63a7a2212d0b211e8bdb04538f8329f94831a014f8bbab` |
| `logs/trial-pass1b-all.log` | 64712 | `c1c8c83654aeff68064c1dcd4a31353a2d406d64bebaacf1dddbdc7315d7b406` |
| `logs/trial-unblocked-probe.log` | 16106 | `88f09085c9d5dff9662f85c3a46b1c7267cd86227b4ccf7415ae3248a99c4e2d` |
| `logs/trial-unblocked-probe-history.log` | 8009 | `bf9311d6438540e481dec4e08a9e831d362016aaca1e7b61c6beb1240e1badb9` |
| `logs/trial-lock-diff.log` | 6632 | `bfe5f2058605b9a9b2383b07709cabe56fd8d7bf2f7a32de0068260d23a2234c` |
| `logs/trial-lock-diff.json` | 19503 | `537bed9a0ea1afb2aa7842b726ad5b8453e693939504686193b385ec4c2a7f58` |
| `logs/research-build.log` | 730 | `932daada1d902f3bce1d5a46ab78e50bd1d7974d88c866b1f3a3b63f895ad8e6` |
| `logs/axioms.log` | 186982 | `41ebf8eb1180836c9d967922292afb93f8c8f6f534cc3cd6717b9746958d2539` |
| `logs/hygiene.log` | 41 | `3e12d381c792ba1e3f4bdab3141935171d64b1e316d4db9fcd4e83f02cd9337a` |
| `logs/downstream-measure.log` | 8169 | `d8766ea56ca3743711c860a8e51b4ab40f31a9bddbf9c2ff5bdd374670e66a22` |

### 8.4 镜像提交 SHA

镜像同步命令：`/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "2493-dual"`。
- 镜像分支：`wip/fm-pre-research-mirror`
- 本次同步提交 SHA（本地回执，完整日志见 `logs/mirror.log`）：`f3a36549a6ba4f509724c1bf55e31182deac6ffd`（注：镜像白名单不收 `.cpp` 扩展名，已同步提供逐字节一致的 `scripts/measure_dual.cpp.txt` 以便镜像完整留存源码）。
