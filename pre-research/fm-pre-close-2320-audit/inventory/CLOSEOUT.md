# 票 #2320（FM-10c 声明包甲：M0 至 M9 与 M15 盲写对撞）收口盘点报告

- 任务目录：`/Volumes/AgentStorage/fm/tmp/fm-close-2320/`
- 盘点执行人：`gemini-4-neon`
- 基线主干提交：`origin/main` @ `55337a31d0c7a8e8c32a77a78b2c1ce4126cf8df`（经 `gh api` 实核与远端 `Newchanlun/NewChanlun` `main` 一致）
- 交付引用实核（在本地只读对象库与远端均可取到）：
  - 计划正本：`origin/evidence/2310-fm09-register` @ `4b75e60e9ef92b78460a4bf017f7f9b43a0c7b9c`（`fm09-register/FM-MASTER-PLAN-v2.md`）
  - 引文包：`origin/pack/fm10c` @ `951a22fb28d0bbc682653b96aee7bc7ed7ded901`
  - 盲写甲方：`origin/blind/fm10c-opus` @ `d7a2a8c094f643071dae87399f7a0bd13beb03c4`
  - 盲写乙方：`origin/blind/fm10c-astra` @ `9ab813738d7da4bd33843ba98c699b864f29ed53`
  - 对撞报告：`origin/evidence/2320-fm10c-collision` @ `8f07a67b93956cabd65c33ac93e131e8555bf985`
  - 融合声明（R5 通过基线）：`8c5ad6a215b41d6a905f02691964c947438637b8`
  - 融合声明（Fable 裁定落地头）：`origin/decl/fm10c-core` @ `dd0266900ffc9e1fcb3551f6ba79dac1908173e5`
  - 分离见证：`origin/audit/fm10c-collision` @ `c045918f95cf78e2948ce1ef71c52627573eb32c`
  - Fable 裁定：`origin/evidence/2320-fable-rulings` @ `a7d769b328f57665d87c38ca66f4930b87511f2a`

---

## 一、验收对照表（M0 至 M9 与 M15）

### 1.1 覆盖完整性核实

- 核对 `origin/pack/fm10c`（`04-interface-constraints.md`）清单：M0 至 M9 与 M15 共列明 **17 个文件、81 个必选公开定义**。
- 核对 `origin/evidence/2320-fm10c-collision`（`COLLISION-REPORT.md`）：覆盖上述 81 对必选公开定义（差集为空）外加 5 对双方共有辅助定义，总计 **86 对定义**。
- **是否有定义对无结论**：无。86 对均有明确结论：`EQUIV`（等价）46 对、`SEPARATED`（分离）37 对、`UNDECIDED`（未定）3 对。

### 1.2 逐模块验收对照表

注：分离见证文件均指 `origin/audit/fm10c-collision` @ `c045918f95` 下的 `formal_math/Chan/Audit/Separation/Fm10cSeparation.lean`（简称 `Fm10cSeparation.lean`，共 30 条 `decide` 定理，对应 20 组见证中的 13 组）。「无 Lean 入库见证」表示该组仅在对撞报告文字中给出有限反例，未落入 `Fm10cSeparation.lean`。

| 模块 | 文件（相对 `Chan/Defs/`） | 定义对（共 86 对：81 必选 + 5 辅助） | 对撞与裁定结论 | 分离见证文件与定理（`audit/fm10c-collision`） | 未定项与融合稿（`dd0266900f`）处理 |
|---|---|---|---|---|---|
| M0 | `Order/Bar.lean` | `Bar`、`Bar.contains`、`Bar.strictUp`、`Bar.strictDown`、`Quantizer`、`Quantizer.mapBar`（6 必选） | 6 `EQUIV` | 不适用 | 采 `[LinearOrder P]` 与 `DecidableEq`；46 组 `EQUIV` 仅在对撞报告列陈述，未写 Lean 等价证明 |
| M1 | `Order/IntervalAlg.lean` | `overlaps`、`overlapsList`、`interInterval`、`hullInterval`、`gapUp`、`gapDown`、`strictAbove`、`strictBelow`、`CoreHull`、`RelPos`、`relPos`（11 必选） | 11 `EQUIV` | 不适用 | 同上，融合为非空 `overlapsList` + `overlapsList?` 与 `RelPos.Holds` |
| M2 | `Path/History.lean` | `History`、`IsPrefix`、`Confirmed`、`DelayedCausal`、`LimitStable`（5 必选）；`RevisionCount`、`PendingCandidates`（2 必选） | 5 `EQUIV`；2 `SEPARATED`（`W1`、`W2`） | `W1`：`Fm10cSeparation.lean` `w1_revision_count`；`W2`：无 Lean 入库见证 | `W1` 采稳定地址 `Key` 与 `Option Nat` 层深；`W2` 采乙方 `FiniteImage` 主定义并留 `sampleCandidatesOn` |
| M3 | `Path/Symmetry.lean` | `dualBar`、`OrderEmb`、`mapBarEmb`（3 必选）；`SmallModel`（1 必选） | 3 `EQUIV`；1 `SEPARATED`（`W3`） | `W3`：无 Lean 入库见证 | `W3` 融合甲方结构载体 `SmallModel n bound` 与乙方去重秩压缩 `SmallModel.compress` |
| M4 | `Alt/Basic.lean` | `Dir`、`Dir.flip`（辅）、`Span`、`Seg`、`Seg.mapEmb`（辅）、`dualSeg`、`dualAltSeq`（5 必选 + 2 辅）；`AltSeq`（1 必选） | 7 `EQUIV`；1 `SEPARATED`（`W4`） | `W4`：`Fm10cSeparation.lean` `w4_empty_direction`、`w4_astra_empty_unique` | `W4` 采乙方 `List (Seg P)` 加 `List.IsChain` 消除空序列幽灵方向 |
| M4 | `Alt/Zigzag.lean` | `Zigzag`、`Zigzag.toAltSeq`（2 必选） | 2 `SEPARATED`（`W5a`、`W5b`） | `W5`：`Fm10cSeparation.lean` `w5a_non_extremal_joint`、`w5b_opus_two_lifts`、`w5b_astra_unique_lift` | 采乙方极值共端子类型使 `toAltSeq` 单射，非极值端价另立 `DirectedEndpoints` |
| M4 | `Alt/CutChain.lean` | `MultiAddress`（1 必选）；`CutChain`、`NestedCuts`、`Laminar`（3 必选） | 1 `EQUIV`；3 `SEPARATED`（`W6`、`W7`） | `W6`：无 Lean 入库见证；`W7`：`Fm10cSeparation.lean` `w7_empty_and_reversed_blocks` | `W6` 要求 `CutChain` 非空且单列 `anchoredZero`；`W7` 采乙方强制 `b.1 < b.2` |
| M5 | `Center/Center.lean` | `CanSeedCenter`、`Center`、`Center.core`（辅）、`Center.extendsWith`、`Center.leavesUp`、`Center.leavesDown`（5 必选 + 1 辅）；`Center.thirdBuyEvent`、`Center.thirdSellEvent`、`Center.destroyed`（3 必选） | 6 `EQUIV`；3 `SEPARATED`（`W8a`、`W8b`） | `W8`：`Fm10cSeparation.lean` `w8a_continuous_buy`、`w8b_continuous_sell` | `W8` 修复乙方跳空缺陷，兼收连续离开与跳空离开；Fable 裁定一移除 `Center` 上级交替约束与离开段方向合取项 |
| M6 | `Level/Rule.lean` | `Level`（1 必选）；`BlockRule`、`BlockRule.coarsen`（辅）、`InterfaceLaws`、`CarryBounded`、`DeterministicBlocks`（4 必选 + 1 辅） | 1 `EQUIV`；5 `SEPARATED`（`W9a` 至 `W9d`） | `W9a`：无 Lean 入库见证；`W9b`：`w9b_seeded_prefix_stability`；`W9c`：`w9c_extension_count_not_block_length`；`W9d`：`w9d_later_seed_breaks_tail_monotonicity`、`w9d_refutes_opus_tail_exhaust`（均在 `Fm10cSeparation.lean`） | 采乙方 `rank`/`confirmed` 骨架、越界守卫与切点级 `DeterministicBlocks`，采甲方 `ExtRun` 块内延伸界；Fable 裁定一将 `CoarseDirPolicy` 收窄为仅 `.firstSegment` |
| M6 | `Level/Tower.lean` | `LevelTower.cuts`、`LevelTower.sameCuts`（2 必选）；`LevelTower`（1 必选） | 2 `EQUIV`；1 `SEPARATED`（`W10a`）及轴 `U-1` | `W10a`：`Fm10cSeparation.lean` `w10a_even_block_before_another` | Fable 裁定一：深度 ≥ 1 采宽松 `List (Seg P)` 不要求高阶方向交替，新增 `closingDirBefore?` 与 `LevelTower.closingDir?` 导出收笔方向 |
| M6 | `Level/Canonical.lean` | `ValidDecomp`（1 必选）；`IsCanonical`、`CanonicalDecomp`（2 必选） | 1 `SEPARATED`（`W10a`/`W10b`）；2 `UNDECIDED` | `W10b`：`Fm10cSeparation.lean` `w10b_legal_nonpreferred_seed_split` | 2 项 `UNDECIDED` 经 Fable 裁定二收敛：固定 `IsCanonical := IsLocalCanonical` 承载在线确认；另保留参数化 `IsGlobalCanonical` / `IsGlobalCanonicalBy`（附 `GlobalPrefLaws`）作跨级重组视图，`CanonicalDecomp` 接收通用 `canon` 谓词并配特化 `LocalCanonicalDecomp` |
| M7 | `Level/CarryNine.lean` | `CarryNineParams`（1 必选）；`carryNineRule`（1 必选） | 1 `UNDECIDED`；1 `SEPARATED`（`W11a` 至 `W11d`） | `W11`：`Fm10cSeparation.lean` `w11a_nine_with_disjoint_hulls`、`w11b_non_seed_lead`、`w11c_core_break_without_retest`、`w11d_gap_pullback_upgrades` | `UNDECIDED` 经 Fable 裁定三收窄并参数化：`TimingPolicy` 减为 `seeded | coreBroken`，`RestartPolicy` 减为 `afterNine`，`EntryPolicy` 保留 `mayIncludeFirst | requireEntry` 与 `searchLead : Bool`，设默认 `CarryNineParams.default` 并补满九封顶条款与 `carryBound`（9/10） |
| M8 | `Level/SameLevel.lean` | `sameLevelRule`（1 必选） | 1 `SEPARATED`（`W12a`、`W12b`） | `W12`：无 Lean 入库见证 | 融合为 `sameLevelRule (atDepth : Nat := 0) (subRule : BlockRule)`：低于目标层委托 `subRule`，等于目标层三段成核，高于目标层返回 `none` |
| M8 | `Level/NoCap.lean` | `noCapRule`（1 必选） | 1 `SEPARATED`（`W13`） | `W13`：无 Lean 入库见证 | 融合前导 `firstSeedFrom` 与 `firstOnlineBreakOrExpand?`（`requireThird = false`），不设九段上限 |
| M9 | `Level/TrendType.lean` | `TrendKind`、`classifyTrend`（2 必选）；`TrendFormingProspect`（1 必选） | 2 `EQUIV`；1 `SEPARATED`（`W14a`、`W14b`） | `W14`：`Fm10cSeparation.lean` `w14a_continuous_leave`、`w14b_gap_leave_requires_progress` | `classifyTrend` 采乙方 `Finished`；`TrendFormingProspect` 融合通用 `departureIndex?` 与顺向推进 |
| M15 | `Signal/Phase.lean` | `Phase`（1 必选）；`phaseAt`（1 必选） | 1 `EQUIV`；1 `SEPARATED`（`W15`） | `W15`：无 Lean 入库见证 | 采乙方最近同级中枢状态机 `StageLedger` / `Decomposition` / `phaseAt`，补 `ofTowerStage?` 与 `closingAtBase` |
| M15 | `Signal/Points.lean` | `SecondStrength`（1 必选）；`StrengthJudge`、`BreakoutRetest`、`isFirstBuy`、`isFirstSell`、`secondStrength?`（辅）、`isSecondBuy`、`isSecondSell`、`isThirdBuy`、`isThirdSell`、`isPseudoThirdBuy`、`isPseudoThirdSell`、`isOscillationBuy`、`isOscillationSell`（12 必选 + 1 辅） | 1 `EQUIV`；13 `SEPARATED`（`W16` 至 `W20`，含轴 `U-2`/`U-3`/`U-4`） | `W16`：无 Lean 入库见证；`W17`：`w17a_core_vs_hull_buy`、`w17a_core_vs_hull_sell`、`w17b_fabricated_prev_and_underflow`、`w17b_prior_before_first_center`；`W18`：`w18_touch_zg_is_not_merged`；`W19`：`w19a_third_segment_is_leave`、`w19b_third_segment_leaves_up`、`w19c_depth_zero_routes_to_pseudo`；`W20a`：`w20a_oscillation_waits_for_reversal`（`W20b`/`W20c` 无 Lean 入库见证） | 轴 `U-2` 经 Fable 裁定四定为只锁出核（`< ZD`/`> ZG`），极值交 `StrengthJudge`；轴 `U-3` 在 `BreakoutRetest` 显式参数化 `allowGapLeave` 与 `useExitEndpoint`；轴 `U-4` 拆为在线 `isOscillation*` 与确认版 `isConfirmedOscillation*`；`W18` 改为严格不等号；`W19` 按 `depth = 0` / `0 < depth` 分流，在 `dd0266900f` 曾放宽至四段（后被 `#2296` 改回五段） |

---

## 二、与今天主干的对应（`decl/fm10c-core` 与 `audit/fm10c-collision`）

### 2.1 比对方法

- 对 `origin/decl/fm10c-core` @ `dd0266900f` 全部 17 个文件，先用 AST/语法级脚本提取全部 183 个命名声明（`structure`/`inductive`/`def`/`abbrev`/`theorem`/`class`，含 1 个 `private theorem`，不含匿名 `instance`），与今天主干 `origin/main` @ `55337a31d0` 逐声明按全限定名核对存在性；再对全部 17 个文件跑逐行 `unified diff`，逐条人工核查所有发生文本或语义变化的声明，并经 `git log` / `git diff dd0266900f 525dc7f3eb` 将每处变化精确归因至具体票号、PR 与提交 SHA。
- 对 `origin/audit/fm10c-collision` @ `c045918f95` 的 `Fm10cSeparation.lean` 全部 30 条定理，按定理名及见证陈述全局检索主干 `formal_math/Chan/Audit/` 与 `formal_math/ChanTest/`。

### 2.2 `decl/fm10c-core` @ `dd0266900f` 声明去向总览（共 183 个命名声明，缺失 0）

全部 183 个命名声明均已移植至主干原文件，无一缺失。其中 **9 个文件共 66 个声明逐字节未改**（`Order/Bar.lean` 8、`Order/IntervalAlg.lean` 13、`Path/History.lean` 15、`Path/Symmetry.lean` 7、`Alt/Zigzag.lean` 5、`Alt/CutChain.lean` 5、`Level/Tower.lean` 10、`Level/SameLevel.lean` 1、`Level/NoCap.lean` 2），另 8 个有改动文件内有 105 个声明定义体未改、12 个声明直接修改了定义体（合计 66 + 105 + 12 = 183）。

下表逐文件、逐声明列出全部 183 个声明的去向（对无改动声明按文件聚合列出全部精确声明名，对有改动或有语义联动声明单行展开说明）：

| 模块与文件（`Chan/Defs/`） | 声明名（`dd0266900f`） | 今天主干状态 | 主干位置与变更归因（票号 / PR / 提交） | 语义变化一句话说明 |
|---|---|---|---|---|
| M0 `Order/Bar.lean` | `Bar`、`Bar.contains`、`Bar.strictUp`、`Bar.strictDown`、`Quantizer`、`Quantizer.mapBar`、`Bar.toNonemptyInterval`、`Bar.ofNonemptyInterval`（8 项） | 原样在 | `Order/Bar.lean:12-48`（PR `#2451` `525dc7f3eb` 原样移植） | 无变化 |
| M1 `Order/IntervalAlg.lean` | `overlaps`、`overlapsList`、`interInterval`、`hullInterval`、`gapUp`、`gapDown`、`strictAbove`、`strictBelow`、`CoreHull`、`RelPos`、`relPos`、`overlapsList?`、`RelPos.Holds`（13 项） | 原样在 | `Order/IntervalAlg.lean:14-94`（PR `#2451`） | 无变化 |
| M2 `Path/History.lean` | `History`、`IsPrefix`、`FiniteImage`、`PendingCandidates`、`Confirmed`、`DelayedCausal`、`TailSpectrum`、`LimitStableTo`、`RevisionCount`、`RevisionCount.measure`、`LimitStable`、`sampleCandidatesOn`、`ConfirmedOn`、`DelayedCausalOn`、`StableBetween`（15 项） | 原样在 | `Path/History.lean:13-132`（PR `#2451`） | 无变化 |
| M3 `Path/Symmetry.lean` | `dualBar`、`OrderEmb`、`OrderEmb.strict`、`mapBarEmb`、`SmallModel`、`SmallModel.Valid`、`SmallModel.compress`（7 项） | 原样在 | `Path/Symmetry.lean:18-63`（PR `#2451`） | 无变化 |
| M4 `Alt/Basic.lean` | `Dir`、`Dir.flip`、`Span`、`Span.join`、`AltSeq`、`dualAltSeq`、`AltSeq.mapEmb`（7 项） | 原样在（定义体未改） | `Alt/Basic.lean:15-94`（`AltSeq.mapEmb` 仅类型随 `Seg` 更新） | 自身定义体无变化 |
| M4 `Alt/Basic.lean` | `Seg` | 已改 | `Alt/Basic.lean:44-52`（`#2493` / `#2500`，PR `#2518` `69364358c2`） | 新增入口价 `entry`、出口价 `exit` 及界内证据 `entryInside`、`exitInside`，`dir` 保持起笔方向不动（另增 `Seg.priceDir?` 与 `Seg.ofBounds`） |
| M4 `Alt/Basic.lean` | `dualSeg`、`Seg.mapEmb`（2 项） | 已改 | `Alt/Basic.lean:62-75`（`#2500`，PR `#2518` `69364358c2`） | 随 `Seg` 新增端价字段同步映射 `entry`/`exit` 及其界内证据 |
| M4 `Alt/Zigzag.lean` | `Seg.zigStart`、`Seg.zigEnd`、`Zigzag`、`Zigzag.toAltSeq`、`Zigzag.toAltSeq_injective`（5 项） | 原样在 | `Alt/Zigzag.lean:13-35`（PR `#2451`） | 无变化 |
| M4 `Alt/CutChain.lean` | `CutChain`、`CutChain.anchoredZero`、`NestedCuts`、`Laminar`、`MultiAddress`（5 项） | 原样在 | `Alt/CutChain.lean:11-41`（PR `#2451`） | 无变化 |
| M5 `Center/Center.lean` | `seedBounds`、`CanSeedCenter`、`Center`、`Center.core`、`Center.cover`、`Center.stop`、`Center.window?`、`Center.extendsWith`、`Center.leavesUp`、`Center.leavesDown`、`Center.thirdBuyEvent`、`Center.thirdSellEvent`、`Center.dual`（13 项） | 原样在 | `Center/Center.lean:15-174`（PR `#2451`） | 无变化 |
| M5 `Center/Center.lean` | `Center.zone` | 原样在（仅文档串改） | `Center/Center.lean:59-64`（PR `#2451` + `#2481` PR `#2483` `2c75c6b88b`） | 定义体不变仍为全覆盖凸包；`[020:58]` 引文移至新增的 `Center.zZone`（与 `zSegs`），注明教义分类读 `zZone` |
| M5 `Center/Center.lean` | `Center.thirdAt` | 已改 | `Center/Center.lean:138-139`（`#2296` 裁决题 1 / B-11，PR `#2451` `525dc7f3eb`） | 拆出无时序门的 `thirdShapeAt` 与 `firstShapeIndex?`，正式 `thirdAt` 强制 `z.start + 3 ≤ k`（至少五段）并取首个成立几何位，撤销四段特例 |
| M5 `Center/Center.lean` | `Center.thirdBuyAt`、`Center.thirdSellAt`、`Center.departureIndex?`、`Center.destroyed`（4 项） | 定义体原样在（语义联动） | `Center/Center.lean:146-163`（PR `#2451` 删去 `thirdSellAt` 文档串中四段描述） | 均调用 `Center.thirdAt`，语义随之变为至少五段下界 |
| M6 `Level/Rule.lean` | `Level`、`CoarseDirPolicy`、`CoarseDirPolicy.dirOf`、`BlockRule`、`BlockRule.ends`、`BlockRule.preferred`、`checkStageInterfaceLaws`、`checkInterfaceLaws`、`InterfaceLaws`、`extRun`、`ExtRun`、`blockExtWithin`、`CarryBounded`、`CarryBoundedProp`、`BlockLengthBounded`、`DeterministicBlocks`、`DeterministicRule`（17 项） | 原样在（`ends`/`preferred` 文档串缩句） | `Level/Rule.lean:13-204`（PR `#2451` 缩短两处 `[099:26]` 文档串） | 定义体无变化 |
| M6 `Level/Rule.lean` | `BlockRule.coarsen` | 已改 | `Level/Rule.lean:81-91`（`#2500`，PR `#2518` `69364358c2`） | 随 `Seg` 新增端价，粗化段继承块首段 `a.entry` 与块末段 `exit`，配新增定理 `coarsen_ends_inside` |
| M6 `Level/Tower.lean` | `Stage`、`Stage.bottom`、`Stage.ascend`、`realize`、`LevelTower`、`LevelTower.cuts`、`LevelTower.sameCuts`、`LevelTower.stages?`、`closingDirBefore?`、`LevelTower.closingDir?`（10 项） | 原样在 | `Level/Tower.lean:14-82`（PR `#2451`） | 文本未改（`Stage.ascend` 调 `BlockRule.coarsen` 自动传递端价） |
| M6 `Level/Canonical.lean` | `ValidDecomp`、`validDecomp_eq_of_sameCuts`、`isLocalCanonical_eq_of_sameCuts`、`GlobalPref`、`GlobalPrefLaws`、`IsGlobalCanonical`、`IsGlobalCanonicalBy`、`CanonicalDecomp`（8 项） | 原样在 | `Level/Canonical.lean:15-97`（PR `#2451`） | 无变化 |
| M6 `Level/Canonical.lean` | `IsLocalCanonical` | 已改 | `Level/Canonical.lean:33-39`（`#2475` / `#2486`，PR `#2488` `e309b4600e`） | 塔顶穷尽条款由检查全起点改为只检查起点 0（`(r.ends levels.length top.items [] 0).isEmpty`） |
| M6 `Level/Canonical.lean` | `IsCanonical`、`LocalCanonicalDecomp`（2 项） | 定义体原样在（语义联动） | `Level/Canonical.lean:54,101`（PR `#2488` 更新文档串） | 缩写指向 `IsLocalCanonical`，含义随顶层条款放宽（允许顶层非零起点可成块） |
| M7 `Level/CarryNine.lean` | `TimingPolicy`、`RestartPolicy`、`EntryPolicy`、`CarryNineParams`、`CarryNineParams.default`、`CarryNineParams.carryBound`、`firstSeedFrom`、`nineAt`、`carrySeed?`、`nineEnd?`、`carryStart`、`atCarryCap`（12 项） | 原样在 | `Level/CarryNine.lean:13-165`（PR `#2451`） | 无变化 |
| M7 `Level/CarryNine.lean` | `expandsWith` | 已改 | `Level/CarryNine.lean:70-73`（`#2296` 裁决题 2 / B-38，PR `#2451` `525dc7f3eb`） | 由 `relPos z.zone next.zone` 改为 `relPos z.zZone next.zZone`（教义相对位置只读 Z 段外缘） |
| M7 `Level/CarryNine.lean` | `firstBreakOrExpand?` | 已改 | `Level/CarryNine.lean:85-105`（`#2296` 裁决题 1 / B-11，PR `#2451` `525dc7f3eb`） | 第三类分支改调正式 `z.thirdAt`（五段门），`!requireThird` 扩展分支增补 `k ≤ z.stop` 与 `z.start + 3 ≤ k` 时序门 |
| M7 `Level/CarryNine.lean` | `hasExpansionAfter`、`firstOnlineBreakOrExpand?`、`earlyTimingPullback`、`carryClass`、`carryScore`、`carryNineRule`（6 项） | 定义体原样在（语义联动） | `Level/CarryNine.lean:76-186`（PR `#2451`） | 因调用 `expandsWith`、`departureIndex?` 或 `firstBreakOrExpand?`，语义联动 B-11 与 B-38 |
| M8 `Level/SameLevel.lean` | `sameLevelRule`（1 项） | 原样在 | `Level/SameLevel.lean:16-22`（PR `#2451`） | 无变化（另由 `#2487` / `#2539` PR `#2540` 在 `SameLevelSearchLead.lean` 新增并列实例 `sameLevelSearchLeadRule`） |
| M8 `Level/NoCap.lean` | `completesUncapped`、`noCapRule`（2 项） | 定义体原样在（语义联动） | `Level/NoCap.lean:17-29`（PR `#2451`） | 文本未改，因调用 `firstOnlineBreakOrExpand?` 语义联动 B-11 与 B-38 |
| M9 `Level/TrendType.lean` | `TrendKind`、`TrendKind.dual`、`Finished`（3 项） | 原样在 | `Level/TrendType.lean:15-38`（PR `#2451`） | 无变化 |
| M9 `Level/TrendType.lean` | `classifyTrend` | 已改 | `Level/TrendType.lean:46-54`（`#2296` 裁决题 2 / B-38，PR `#2451` `525dc7f3eb`） | 趋势相邻枢分离判据由 `zone.hull` 改为 `zZone.hull`（同向 Z 段外缘） |
| M9 `Level/TrendType.lean` | `TrendFormingProspect` | 定义体原样在（语义联动） | `Level/TrendType.lean:59-76`（PR `#2451`） | 文本未改，因调用 `z.departureIndex?` 语义联动 B-11 五段门 |
| M15 `Signal/Phase.lean` | `Phase`、`Endpoints`、`StageLedger`、`Decomposition`、`Decomposition.origin`、`realizeZeroStage`（private）、`Decomposition.ofTowerStage?`、`Decomposition.prices?`、`Decomposition.recent`、`phaseAt`（10 项） | 原样在 | `Signal/Phase.lean:15-141`（PR `#2451`） | 无变化（`Endpoints` 为 `DirectedEndpoints` 缩写） |
| M15 `Signal/Phase.lean` | `DirectedEndpoints` | 已改 | `Signal/Phase.lean:22-31`（`#2493` / `#2500`，PR `#2518` `69364358c2`） | 新增 `bound : entry = s.entry ∧ exit = s.exit` 绑定段内两价；`directed` 改读净价格方向 `s.priceDir?`（平端要求 `entry = exit`）；另由 PR `#2512`/`#2518` 新增 `DirectedEndpoints.fromSeg` |
| M15 `Signal/Points.lean` | `StrengthJudge`、`ahead`、`edge`、`BreakoutRetest`、`firstExit`、`firstPoint`、`isFirstBuy`、`isFirstSell`、`SecondStrength`、`secondStrength?`、`isSecondBuy`、`isSecondSell`、`oscillationPoint`、`isOscillationBuy`、`isOscillationSell`、`isConfirmedOscillationBuy`、`isConfirmedOscillationSell`（17 项） | 原样在 | `Signal/Points.lean:15-218`（PR `#2451`） | 无变化 |
| M15 `Signal/Points.lean` | `thirdGeometry` | 已改 | `Signal/Points.lean:106-118`（`#2296` 裁决题 1 / B-11，PR `#2451` `525dc7f3eb`） | 删去 `decide (z.start+2 ≤ i) &&` 四段特例，统一走 `z.thirdAt` 五段门 |
| M15 `Signal/Points.lean` | `thirdPoint` | 已改 | `Signal/Points.lean:160-162`（`#2296` 裁决题 1 / B-11，PR `#2451` `525dc7f3eb`） | 删去 `z.start + 2 == cut - 2` 四段阶段旁路，强制离开前 `phaseAt d (cut-2) = some .oscillation` |
| M15 `Signal/Points.lean` | `isThirdBuy`、`isThirdSell`、`isPseudoThirdBuy`、`isPseudoThirdSell`（4 项） | 定义体原样在（语义联动） | `Signal/Points.lean:168-187`（PR `#2451`） | 均调用 `thirdPoint`，语义联动 B-11 五段门 |

注：此外，在本包 `Chan/Defs/Level/` 目录下，今天主干后续还新增了两个并列块规则文件：`CleanSplit.lean`（`#2476` / `#2515`，PR `#2528` `9a3bba4637`，新增 `cleanSplitRule` 及配套辅助）和 `SameLevelSearchLead.lean`（`#2487` / `#2539`，PR `#2540` `60c66f9c88`，新增 `sameLevelSearchLeadRule`）。

### 2.3 分离见证（`origin/audit/fm10c-collision` @ `c045918f95`）在主干上的去向

经逐声明检索主干 `formal_math/Chan/Audit/` 与 `formal_math/ChanTest/`：

- **总体结果**：`origin/audit/fm10c-collision` 中 `formal_math/Chan/Audit/Separation/Fm10cSeparation.lean` 的 **30 条内核 `decide` 定理全部不在今天主干上**（0/30 在主干）。
- **原因**：按 `/Volumes/AgentStorage/fm/tmp/fable52-w2-handoff.md` §2.1 P0-1，`#2296` 的移植范围明确限定为 39 个业务模块（17 Core + 5 Base + 13 Dyn + 4 Literal），未包含 `audit/fm10c-collision` 分支。主干 `Chan/Audit/Separation/` 目前仅有 `CenterChoice.lean`（属于 `#2296` 语义裁定第 2 项的固定首对对照读法 `F1`，并非 `Fm10cSeparation.lean`）。
- **不在主干的全部 30 条分离见证定理清单**（均位于 `c045918f95:formal_math/Chan/Audit/Separation/Fm10cSeparation.lean`）：

| 见证组 | 定理名（`Fm10cSeparation.lean` 行号） | 今天主干状态 |
|---|---|---|
| `W1` | `w1_revision_count`（`:742`） | 不在主干 |
| `W4` | `w4_empty_direction`（`:752`）、`w4_astra_empty_unique`（`:757`） | 不在主干 |
| `W5` | `w5a_non_extremal_joint`（`:768`）、`w5b_opus_two_lifts`（`:781`）、`w5b_astra_unique_lift`（`:785`） | 不在主干 |
| `W7` | `w7_empty_and_reversed_blocks`（`:789`） | 不在主干 |
| `W8` | `w8a_continuous_buy`（`:804`）、`w8b_continuous_sell`（`:817`） | 不在主干 |
| `W9` | `w9b_seeded_prefix_stability`（`:854`）、`w9c_extension_count_not_block_length`（`:873`）、`w9d_later_seed_breaks_tail_monotonicity`（`:884`）、`w9d_refutes_opus_tail_exhaust`（`:891`） | 不在主干 |
| `W10` | `w10a_even_block_before_another`（`:905`）、`w10b_legal_nonpreferred_seed_split`（`:912`） | 不在主干 |
| `W11` | `w11a_nine_with_disjoint_hulls`（`:925`）、`w11b_non_seed_lead`（`:934`）、`w11c_core_break_without_retest`（`:945`）、`w11d_gap_pullback_upgrades`（`:955`） | 不在主干 |
| `W14` | `w14a_continuous_leave`（`:973`）、`w14b_gap_leave_requires_progress`（`:983`） | 不在主干 |
| `W17` | `w17a_core_vs_hull_buy`（`:1024`）、`w17a_core_vs_hull_sell`（`:1031`）、`w17b_fabricated_prev_and_underflow`（`:1058`）、`w17b_prior_before_first_center`（`:1090`） | 不在主干 |
| `W18` | `w18_touch_zg_is_not_merged`（`:1102`） | 不在主干 |
| `W19` | `w19a_third_segment_is_leave`（`:1126`）、`w19b_third_segment_leaves_up`（`:1149`）、`w19c_depth_zero_routes_to_pseudo`（`:1163`） | 不在主干（且 `W19a`/`W19b` 对应的四段放宽裁定已在 `#2296` B-11 改为五段） |
| `W20` | `w20a_oscillation_waits_for_reversal`（`:1187`） | 不在主干 |

此外，对撞报告 `W1` 至 `W20` 中有 7 组整组（`W2`、`W3`、`W6`、`W12`、`W13`、`W15`、`W16`）以及 `W9a`、`W20b`、`W20c` 当时未写成 `Fm10cSeparation.lean` 定理，也不在主干。

---

## 三、留待项现状

本节覆盖票 `#2320` 最后一条评论登记的 `F2`、`F3`、`F4`、`F7`，以及 R5 评论的 `R5-N1`/`R5-N2` 与 `RULINGS.md` 登记的全部留待项、非阻断项与待证义务。

其中针对 `F2`、`F3`、`F4`、`F7`，已在基于主干 `55337a31d0c7a8e8c32a77a78b2c1ce4126cf8df` 的隔离副本上运行 Lean 4.36.0 内核验证（脚本 `witnesses/Closeout2320Witnesses.lean`，sha256 `4fc87cc9952105f9b34c59226862fa36307846786a79473d3e028caea12922b2`，命令 `lake env lean -DautoImplicit=false -DwarningAsError=true Closeout2320Witnesses.lean`，退出码 `0`，四条定理公理依赖均为 `[propext, Quot.sound]`，只读 Mathlib 缓存 mtime 保持 `Nov 24 10:47:24 2026` 未变）。

| 编号与来源 | 原始登记内容 | 今天主干状态 | 核验证据、确切陈述与内核见证 |
|---|---|---|---|
| `F2` 残留（评论 10，P2） | 深度 ≥ 1 直接构造 `Decomposition` 仍可自由提供 `closingDir?`（深度 0 已由 `closingAtBase` 锁死） | **仍未解决** | 主干 `Signal/Phase.lean:60-67` 保持 `closingAtBase : depth = 0 → ...`，当 `depth ≥ 1` 时该约束空真，直接构造 `Decomposition` 可任填 `closingDir?`。**内核见证** `f2_depth1_free_closingDir_flips_firstBuy`：在完全相同的 `depth = 1`、`rule`、`steps`、`marks`、`ledger` 下，分别填 `closingDir? := fun _ => some .down` 与 `fun _ => some .up`，两者皆为合法 `Decomposition Int`，在同一 `cut = 8` 处 `isFirstBuy` 分别为 `true` 与 `false` |
| `F3`（评论 10，P2） | `Points.lean` 连接段开笔方向与离开段收笔方向在深度 ≥ 1 的对称性锚定 | **仍未解决** | 主干 `Signal/Points.lean:68-75` 的 `firstPoint` 逐字节未改：离开段读 `d.closingDir? (cut - 1)`，连接段 `connector` 仍读起笔方向 `connector.dir`（`:75` `decide (connector.dir = closing)`），未改读 `closingDir?` 或 `priceDir?`（`#2500` PR `#2518` 只改了 `DirectedEndpoints` 与 `Divergence.lean`）。**内核见证** `f3_depth1_connector_dir_asymmetry`：`depth = 1` 下连接段 `steps[3]` 的 `priceDir? = some .down` 且 `closingDir? 3 = some .down`，当模拟偶数块令 `steps[3].dir = .up` 时 `isFirstBuy = false`，仅改 `steps[3].dir = .down` 后为 `true` |
| `F4`（评论 10，P2） | A3 `confirmed` 在普通块上的途径二无界前看限制 | **仍未解决** | 主干 `Level/CarryNine.lean:181-186` 逐字节未改：`carryNineRule.confirmed` 仅对 `score == some 2` 或无更早升级的单段脱核九段封顶块返回 `true`，对一切九段前普通块恒返回 `false`。途径二 `earlyTimingPullback` 扫描距离无上界，因此即便出现完整第三类破坏，若将普通块标为 `confirmed = true` 必破坏 `InterfaceLaws` 稳定律（`Chan/Proofs/InterfaceLaws.lean:1481` `carryNine_stable`）。**内核见证** `f4_ordinary_block_confirmed_false_and_overridden_by_pullback`：在主干真实 `carryNineRule CarryNineParams.default` 下，5 段前缀 `f4Prefix` 已满足 `f4Center.thirdBuyAt f4Prefix 3 = true`，块 `[0, 4)` 得 `rank = some 0`、`confirmed = false`、`preferred = true`；延拓 2 段成重叠后枢后，`[0, 7)` 得 `rank = some 2`、`confirmed = true`，使 `[0, 4)` 的 `preferred` 翻转为 `false` |
| `F7`（评论 10，P3） | `oscillationPoint` 在深度 ≥ 1 的开笔与收笔方向口径 | **仍未解决** | 主干 `Signal/Points.lean:193-198` 逐字节未改：`oscillationPoint` 判定触边段 `a = d.steps[cut - 1]` 时仍检起笔方向 `a.dir = side.flip`（`:197`），未读收笔方向 `d.closingDir? (cut - 1)` 或 `a.priceDir?`。**内核见证** `f7_depth1_oscillationPoint_reads_opening_dir`：`depth = 1` 震荡阶段中触边段 `steps[3]` 满足 `priceDir? = some .down`、`closingDir? 3 = some .down`、`phaseAt = some .oscillation`，令 `steps[3].dir = .up`（模拟偶数块）时 `isOscillationBuy = false`，仅改 `steps[3].dir = .down` 后为 `true` |
| `R5-N1`（评论 8） | 后续外部回归日志回显脚本 SHA-256、被测提交与命令 | **已解决** | 已在 `#2320` Fable R2（评论 10，`dd0266900f`）落地并在回归日志独立复算脚本 SHA-256；后续主干验证已迁入仓内 `Chan/Proofs/`、`ChanTest/` 与 pstack Shipping 绑定 `head_sha`/`patch-id` 机制 |
| `R5-N2`（评论 8） | `carryClass` 的 `.thirdEvent` 档走离线扫描，待 `#2296` 登记与补注 | **已被后续改动取代** | `dd0266900f`（Fable 裁定三落地）已从 `TimingPolicy` 删除 `.thirdEvent` 档；今天主干 `CarryNine.lean:13-15,144-160` 仅留 `seeded | coreBroken` 两档，`carryClass` 不再调用 `firstBreakOrExpand?` |
| 裁定一 §1.6 待证定理 | 待证「衔接交替律」及「严格交替当且仅当非末块含奇数个底层段」 | **仍未解决** | 检索主干 `Chan/Proofs/` 与 `ChanTest/`（含 `RealEndpoints.lean`）：尚未写入并证明以 `closingDir?` 表述的衔接交替律或奇偶块长充要定理（`SameLevelSearchLeadWitnesses.lean` 仅含单个 7 段同向见证 `witness_odd_lead_nonfinal_upper_same_dir7`） |
| 裁定二 §2.4 义务 1、2 | 第一层 `IsLocalCanonical` 存在唯一；满足 `IsLocalCanonical` 则满足 `ValidDecomp` | **已解决** | `#2475` / `#2486`（PR `#2488`、`#2490`）已在主干 `Chan/Proofs/CanonicalTowerBase.lean` 证出 `localCanonical_exists_unique`（`:471`）与 `validDecomp_of_localCanonical`（`:534`），并在 `CanonicalTowerExistence.lean`、`CleanSplitLaws.lean`、`SameLevelSearchLead.lean` 对五条主干块规则全部证出存在唯一 |
| 裁定二 §2.4 义务 3 | 两层（`IsLocalCanonical` 与 `IsGlobalCanonical`）差异用 `RevisionCount` 度量、`PendingCandidates` 含第二层备选 | **仍未解决** | 检索主干 `Chan/Proofs/` 与 `ChanTest/`：`RevisionCount` 与 `IsGlobalCanonical` 均无证明定理入库 |
| 裁定二 §2.5 开关 | 单层让位（12 段例）是否启用（建议默认关闭） | **已保持关闭（未在台账显式登记）** | 主干 `CarryNine.lean` 未启用单层让位（符合建议默认关闭）；检索 `HISTORY.md` 与 `formalization.yaml` 未见对该备选开关的显式登记条目 |
| 裁定三 §3.6 残留注记 | 九段升级块压成一个上级段 vs `[043:44]`/`[057:42]` 三组结合的字面张力 | **已解决（并列实例入库）** | `#2476` / `#2515`（PR `#2528`、`#2529`、`#2532`）新增 `Chan/Defs/Level/CleanSplit.lean` 的 `cleanSplitRule` 与 `carryNineRule` 并列保留，已在 `Chan/Proofs/CleanSplit*.lean` 证出全部性质与关系并在 `HISTORY.md` B-1/B-4/B-32 登记 |
| 裁定四 §4.5 M17 契约 | M17 暴露极值谓词并对接 `StrengthJudge`；`judge` 镜像等变与因果性作为 `#2322` 命题义务；审计「极值蕴含出核」 | **部分解决（接口已落，命题未证）** | 主干 `Chan/Defs/Dynamics/Divergence.lean` 已暴露 `MakesNewExtreme`（`:37`）、实现 `divJudge : StrengthJudge ℚ`（`:213`，且读 `d.closingDir? j`）并定义命题规格 `DivJudgeMirrorEquiv`（`:230`）与 `DivJudgeCausal`（`:245`）；但检索 `Chan/Proofs/` 与 `ChanTest/`，两条命题规格及「极值蕴含出核」审计定理尚未入库证明 |
| `RULINGS.md` §6 项 1 | 文中有限反例（引理 1 至 5、命题 A 至 C、矩阵反例 1 至 6、裁定四反例）尚未经 Lean 内核机检入库 `Chan/Audit/` | **仍未解决** | 上述反例曾在仓外 `fm10c-core-evidence-fable-r2/FusedRegression.lean` 跑过，未移入主干 `Chan/Audit/` 或 `ChanTest/` |
| `RULINGS.md` §6 项 2 | 途径二与 `noCapRule` `requireThird = false` 边界未入矩阵重审 | **已解决** | PR `#2451` 已为 `firstBreakOrExpand?` 的 `!requireThird` 分支补 `k ≤ z.stop` 与 `z.start + 3 ≤ k` 时序门；`#2477` 完成 `noCapRule` 上层语义研究并定案保持现行 + 登记 6 种可选读法；`#2480`（PR `#2501`）移入 `Chan/Proofs/ScanLoopTight.lean`；`Chan/Proofs/Fm10bExpandBranch.lean` 入库扩展分支结构定理 |
| `RULINGS.md` 裁定一全覆盖凸包界定 | 旧裁定 `a7d769b328` 曾规定两枢相对位置读全覆盖 `zone` | **已被后续改动取代** | `#2296` 裁决题 2（B-38，PR `#2451`）改为单设同向 Z 段外缘 `Center.zZone` 供教义分类使用，并在 `HISTORY.md` B-38 明文更正 `a7d769b328` 的界定 |

---

## 四、M6 与 FM-10a 的衔接核验

### 4.1 FM-10a 的票号与结论

- **票号与状态**：`#2318`（FM-10a，多级表示与规范形唯一性原型，已关票，原型交付在 `proto/2318` @ `1a7da771b6c7e579873af6b5cc0fdaed9ccc117b`）。
- **核心结论（摘自 `#2318` 主控验收评论）**：
  1. 原计划 M6 卡片写的「接口律 + 进位有界律 ⟹ 唯一规范分解」不成立：在八段来回 `0,1,0,1,0,1,0,1,0` 上 `3+5` 与 `5+3` 共存（`osc8_anyFull_not_unique`，内核判例），进位有界对唯一性既不充分也不必要。
  2. 唯一性来自「块语言在每个起点至多定出一个终点（起点定终点），且尾部起点不再成块（尾部穷尽）」；满足这两条的五个候选在 Lean 中对任意序列均证出存在且唯一（`chain_unique`、`chain_exists`、`tower_unique`、`tower_exists` 等）。
  3. 判同标准取各级原始切点下标表相等（`cuts` 相等），证书不进判同（`osc9_both_certs` 表明同一切点表可同时带 `nineExt` 与 `seed3` 证书），且上一级必须保留块的实际值域（凸包）。
  4. 九段延伸不推出三组各自成核（`bend9_nine_without_third_seed`）；`carry`、`same`、`noCap` 的差异及规范进位下三处原文未定分支（成块时机、九段后重启、成核三段是否含块首段/进入段）交由 `#2296` 与 M7 声明包裁定或参数化。

### 4.2 `#2320` 对 FM-10a 结论的吸收情况

1. **引文包阶段（`origin/pack/fm10c` @ `951a22fb28`）**：`04-interface-constraints.md` 在 M6 `Level/Rule.lean` 明确要求导出 `DeterministicBlocks`（起点定终点加尾部穷尽条件，注明源自 `#2318`），在 `Level/Tower.lean` 要求 `LevelTower.cuts` 与 `LevelTower.sameCuts`（按各级原始切点表相等判同，不含证书），上级段保留实际凸包值域，并在 M7 `CarryNineParams` 中参数化 `#2318` 留出的三处分支。
2. **融合与 Fable 裁定阶段（`origin/decl/fm10c-core` @ `dd0266900f`）**：
   - `DeterministicBlocks` 落在 `Level/Rule.lean`，要求每层每个切点相邻对满足局部择优占优且从末切点起不再成块；
   - `LevelTower.cuts` 与 `LevelTower.sameCuts` 落在 `Level/Tower.lean`，并在 `Level/Canonical.lean` 附定理 `validDecomp_eq_of_sameCuts`、`isLocalCanonical_eq_of_sameCuts`（证书不进判同，仅切点表决定）；
   - `IsLocalCanonical` 与 `IsCanonical` 落在 `Level/Canonical.lean`，并依 Fable 裁定二将 `IsCanonical` 固定为 `IsLocalCanonical`，另立 `IsGlobalCanonical`/`IsGlobalCanonicalBy` 承载跨级重组视图。

### 4.3 今天主干上的规范性谓词及其演化关系（含 `#2475` 与 `#2486`）

- **`dd0266900f` 原写法的问题**：`decl/fm10c-core` @ `dd0266900f` 的 `IsLocalCanonical`（`Level/Canonical.lean:33-40`）对非顶层要求 `DeterministicBlocks`（只查末切点起不再成块），但对塔顶层写成 `(List.range top.items.length).all (fun i => (r.ends levels.length top.items [] i).isEmpty)`（查顶层全部起点 `0..len-1` 均不成块）。
- **`#2475` 核查与 `#2486` 落地改动**：
  - `#2475` 证实上述顶层全起点条款在默认九段、`noCapRule`、`sameLevelRule` 上均存在严格交替共端的无塔反例，且原 `CanonicalUniqueSpec` 允许自由传入规范谓词以致空塔平凡谓词即可满足。
  - `#2486` 通过 PR `#2488`（`e309b4600e3912be3b296d6391220598d93efb92`）将主干 `formal_math/Chan/Defs/Level/Canonical.lean:33-39` 的 `IsLocalCanonical` 顶层条款改为 `(r.ends levels.length top.items [] 0).isEmpty`（只查顶层起点 `0` 不再成块），并去掉 `Chan.Defs.Limits.CanonicalUniqueSpec` 的自由谓词参数直接绑定局部规范塔；PR `#2490`（`db5313de7511dab5ab9e39be674d1754b55e4737`）将存在唯一与接口律证明移入 `Chan/Proofs/`（`CanonicalTowerBase`、`InterfaceLaws`、`CanonicalTowerExistence`、`CanonicalTowerHistory`）。
- **结论**：M6 规范性谓词在 `#2320` 阶段已经以 FM-10a（`#2318`）的结论（起点定终点 + 尾部穷尽 + 切点表判同 + 上级保留凸包）为输入落地；今天主干上的 `IsLocalCanonical` / `IsCanonical` 是该输入经 `#2475` / `#2486` 修正顶层条款偏差后的版本，使「起点 0 尾部穷尽」与非顶层「末切点尾部穷尽」口径一致，并与 FM-10a 的 `tower_exists` / `tower_unique` 机制真正闭合。

---

## 五、程序性条件核验

对照票面验收条款「盲写简报只用手册 3.4 的固定模板，封存之后才揭示」以及 `FM-MASTER-PLAN-v2.md`（`4b75e60e9e`）第 3.4 节逐项核验：

### 5.1 盲写简报与固定模板比对

- 证据：`#2320` 评论 `7230761905`（发布时间 `2026-11-28T00:14:47Z`，未曾编辑）贴出了双方共用的简报正文，与手册 3.4（`FM-MASTER-PLAN-v2.md:624-631`）六行模板逐行对照：
  1. 第 1 行（「目标：...」）：逐字一致，仅填入 `<批号> = fm10c`。
  2. 第 2 行（「输入：...」）：逐字一致，仅填入 `fm10c` 与 `951a22fb28d0bbc682653b96aee7bc7ed7ded901`。
  3. 第 3 行（「产出：...」）：在模板基础上增加了具体文件数量与权限模式说明（「全部 17 个文件（文件模式 100644）」），分支后缀由 `<甲方写 f，乙方写 a>` 改为 `<甲方/乙方代号>`（实际分支名为 `blind/fm10c-opus` 与 `blind/fm10c-astra`）。
  4. 第 4 行（「验收：...」）：在模板 `lake build --wfail 退出码 0` 后新增「且 `#2312` 阻断门第 4、5、6、7 步除未更新 `statement-lock.json` 外红项为零」。
  5. 第 5 行（「不要推送分支...」）：逐字一致。
  6. 第 6 行（「固定约束：...」）：模板写「手册 3.9 的十四条，原样附后」，实际简报指向引文包 `04-interface-constraints.md` 第三节（同为 14 条，但条文按 `#2312` 阻断门与盲写阶段做了适配改写，例如第 5 条改为仅允许改列出的 17 个文件、第 6 条改为写定义阶段不写定理证明、第 11 条区分硬证据与二级旁证）。
- 核验判定：主干语义与防泄题禁读约束忠于模板，双方语义一致，但存在上述三处与手册 3.4 原模板文字的增补与适配（非严格「只填四处尖括号」），需如实记录。

### 5.2 先封存双侧 SHA 再揭示时间线核验

| 事件 | 时间（UTC） | 证据来源 |
|---|---|---|
| 引文包 `pack/fm10c` 提交 | `2026-11-27T00:52:06Z` | git commit `951a22fb28d0bbc682653b96aee7bc7ed7ded901`（无父提交） |
| 评论 2 宣布引文包封存 | `2026-11-27T00:52:30Z` | issue comment `7206824437`（`updated_at = created_at`） |
| 评论 3 记录双盲写派发与固定简报 | `2026-11-28T00:14:47Z` | issue comment `7230761905`（`updated_at = created_at`） |
| 乙方 `blind/fm10c-astra` 提交 | `2026-11-28T00:31:40Z` | git commit `9ab813738d7da4bd33843ba98c699b864f29ed53`（单提交，parent `e277af4a55`） |
| 甲方 `blind/fm10c-opus` 提交 | author `00:33:13Z` / committer `00:39:13Z` | git commit `d7a2a8c094f643071dae87399f7a0bd13beb03c4`（单提交，parent `e277af4a55`） |
| 评论 4 封存双侧完整 40 位 SHA | `2026-11-28T00:40:19Z` | issue comment `7231101071`（`updated_at = created_at`，未编辑；明写发布后立即推送揭示） |
| 对撞报告 `evidence/2320-fm10c-collision` 提交 | `2026-11-28T01:00:48Z` | git commit `8f07a67b93956cabd65c33ac93e131e8555bf985` |
| 评论 5 发布对撞结论 | `2026-11-28T01:01:30Z` | issue comment `7231363147` |

- **可核验事实**：
  1. 两盲写分支均基于同一基线 `e277af4a55` 各自仅含 1 个提交，互相无祖先关系，且远端分支头至今仍保持封存时的精确 SHA，无封存后补改。
  2. 封存评论 `7231101071` 创建于双侧本地提交完成后（`00:40:19Z` > `00:39:13Z`），早于对撞报告提交（`01:00:48Z`），且评论 `edited: false`（`updated_at == created_at`）。
  3. **不可由 git/GitHub 独立复核的部分（标为未核实）**：GitHub 仅保留评论创建时间戳，未保留已过期或未记录的分支推送服务器端精确时间戳，因此「推送发生在 `00:40:19Z` 之后」依赖评论 `7231101071` 的自述，无法从远端服务器日志独立复证。
- **与票面及手册 3.4 规则 1 的实际执行偏差（如实登记）**：
  1. **角色与模型调整**：票面正文原定「甲方 Fable `high`（SafeCode），乙方 Astra `xhigh`（Mac），对撞由 Sol 执行」；实际执行改为甲方 `claude-opus-5-5-high`（Mac Antigravity 内置额度）、乙方 `gpt-6.2-astra`（Mac Codex CLI）、对撞官 `gemini-4-neon-xhigh`（Mac）、合稿作者 `gpt-6.2-sol`、独审官 `claude-opus-5-5-high`、深层裁定 `claude-fable-5-2`。三模型家族互相独立，但偏离了票面正文写明的具体角色指派。
  2. **物理隔离机器**：手册 3.4 规则 1 写「甲方在 SafeCode，乙方在 Mac」，实际两盲写工位均运行在同一台 Mac 上，改为目录级与进程级隔离（非跨机物理隔离）。

---

## 六、关票还差什么

对照票面四条验收条件与本票登记的留待项，逐条列出满足情况与未满足项的最小补法建议（本盘点不代替主控下「可以关票」结论，也不自行执行修改）：

### 6.1 已满足的验收条件

1. **「每对定义有等价、分离、未定之一的结论」**：**已满足**。接口清单 81 对必选定义 + 5 对共有辅助定义共 86 对均有明确结论（46 `EQUIV`、37 `SEPARATED`、3 `UNDECIDED`），无漏项；融合后 17 个文件共 183 个命名声明已全数落地今天主干（部分经 `#2296`、`#2481`、`#2486`、`#2500` 演进）。
2. **「M6 的规范性谓词以 FM-10a 的结论为输入」**：**已满足**。`DeterministicBlocks`、`LevelTower.cuts`/`sameCuts`、`IsLocalCanonical`/`IsCanonical` 均吸收了 `#2318`（FM-10a）的结论，并经 `#2475` / `#2486` 修正顶层条款与补齐 `Chan/Proofs/` 存在唯一证明。
3. **「封存之后才揭示」的时间线可核部分**：双侧单提交 SHA 在封存评论 `7231101071` 公布后至今未改，且对撞晚于封存（推送服务端时间戳不可复核，如实标未核实）。

### 6.2 未满足或存在缺口的项与最小补法建议

| 缺口项 | 现状说明 | 最小补法建议 |
|---|---|---|
| 1. 分离见证未入主干（验收条件「分离路径按手册 3.4 的分离裁定入库」） | `origin/audit/fm10c-collision` @ `c045918f95` 的 `Fm10cSeparation.lean` 含 30 条 `decide` 定理，但一条都未移入主干 `Chan/Audit/Separation/` 或 `ChanTest/`；此外 `W2`、`W3`、`W6`、`W9a`、`W12`、`W13`、`W15`、`W16`、`W20b/c` 未写成 Lean 定理 | 若要求主干实体入库：开一张 `audit` 角色小 PR 将 `Fm10cSeparation.lean` 移入 `formal_math/Chan/Audit/Separation/`（按 `#2296` B-11 注释标明 `W19a/b` 已改回五段，不改受锁声明）；或者在关票说明中由主控明确裁定 `origin/audit/fm10c-collision` @ `c045918f95` 保留为过程审计分支即可、不再移植至主干，并在 `HISTORY.md` 登记其精确 SHA |
| 2. 46 对 `EQUIV` 未在 Lean 机检证明并留存 `Chan/Proofs`（手册 3.4 表） | 对撞报告第二节仅列出待机检陈述，未生成 Lean 证明，另一份盲写稿也未进 `Chan/Proofs` | 在关票说明中由主控明文豁免或裁定：盲写两稿保留在远端只读分支 `origin/blind/fm10c-{opus,astra}` 作过程归档，不对已过时草稿补写 46 条等价证明 |
| 3. 程序性偏差记录（模板微调、模型指派调整、同机目录隔离） | 简报有三处相对手册 3.4 模板的适配增补；甲方/对撞官实际角色与票面文字不同；双盲在同机 Mac 隔离而非跨机 | 在关票评论中逐条写明上述偏差并确认为已接受的过程变更，不需返工 |
| 4. 四项代码留待项仍未解决（`F2`、`F3`、`F4`、`F7`） | 均已获 Lean 4.36.0 内核见证确认在今天主干 `55337a31d0` 仍存在，且未在 `HISTORY.md` 或独立子票中挂账 | 最小补法为分流建账而不阻塞历史对撞票关票：把 `F2`（`Decomposition` 深度 ≥ 1 `closingDir?` 约束）、`F3`（`firstPoint` 连接段方向口径）与 `F7`（`oscillationPoint` 深度 ≥ 1 方向口径）合并开一张 `Signal` 高阶方向一致性小票（或登记进 `#2296` 冻结未决清单）；把 `F4`（途径二无界前看致普通块无法经 A3 确认）登记进 `HISTORY.md` B-1 / B-4 说明其为 `carryNine_stable` 下的固有边界 |
| 5. `RULINGS.md` 残留待证义务与单层让位登记 | 衔接交替律与奇偶充要定理、两层与 `RevisionCount` 关联、`DivJudgeMirrorEquiv`/`DivJudgeCausal` 证明与「极值蕴含出核」、`RULINGS.md` 有限反例内核入库、单层让位未启用登记，目前均未落主干 | 将待证定理归口到 W4 证明线既有票号（FM-21 承接衔接交替律与 `RevisionCount`、FM-41 承接 M17 契约两条证明、MA 审计线承接反例入库）；在 `HISTORY.md` B-1 补记单层让位（12 段例）默认关闭 |

---

## 七、给 `#2296` 冻结用的主干未定/参数化/并列实例清单（本包范围）

以下列出本包范围（M0 至 M9 与 M15，含主干 `Chan/Defs/{Order,Path,Alt,Center,Level,Signal}` 全部 19 个文件）中，在今天主干 `55337a31d0` 上语义仍保留为参数、开关或并列实例的声明及其出处票号：

| 模块与文件（`Chan/Defs/`） | 声明名 | 未定/参数化/并列形式 | 出处票号 |
|---|---|---|---|
| M0 `Order/Bar.lean` | `Quantizer`、`Quantizer.mapBar` | 显式单调量化/取整预处理映射参数（主线价格精确比较，不写死具体取整规则） | `#2320`、`#2323`（B-8） |
| M6 `Level/Rule.lean` | `BlockRule` | 级别分解规则接口参数（无全局唯一写死规则，所有上层构造按 `BlockRule` 参数化） | `#2295`（分叉 1）、`#2320`、`#2296`（语义裁定 1） |
| M6 `Level/Rule.lean` | `CoarseDirPolicy` | 粗化段方向策略类型参数；现已收窄为仅单构造子 `.firstSegment`（起笔方向），但类型级参数外壳仍保留 | `#2320`（裁定一）、`#2493`、`#2500` |
| M6 `Level/Canonical.lean` | `GlobalPref`、`GlobalPrefLaws`、`IsGlobalCanonical`、`IsGlobalCanonicalBy`、`CanonicalDecomp` | 跨级结合律重组偏好参数 `pref` / `onBase`（仅作不带在线确认的重组视图，无默认偏好；`IsCanonical` 已固定为 `IsLocalCanonical`） | `#2320`（裁定二）、`#2296`（语义裁定 3）、`#2475` / `#2486` |
| M7 `Level/CarryNine.lean` | `TimingPolicy`（`seeded | coreBroken`）、`EntryPolicy`（`mayIncludeFirst | requireEntry`）、`CarryNineParams`（含 `searchLead : Bool`）、`carryNineRule` | 规范进位三轴参数化实例（默认 `CarryNineParams.default = ⟨.coreBroken, .afterNine, .mayIncludeFirst, true⟩`，`RestartPolicy` 仅剩 `.afterNine`，但 `timing`/`entry`/`searchLead` 共 8 组参数均保留可调用；`entry = .requireEntry` 对应 `carryBound = 10`） | `#2318`（FM-10a）、`#2320`（裁定三）、`#2296` |
| M7 `Level/CleanSplit.lean` | `cleanSplitRule` | 与 `carryNineRule` 并列的洁净九段三分规则实例（三组均成核时切成三块 `[i, s+3)`/`[s+3, s+6)`/`[s+6, s+9)`，不替换现行、不设默认；另有未入主干备选 `regroupRule`/`dropRule`） | `#2476`、`#2515`（PR `#2528`、`#2529`、`#2532`） |
| M8 `Level/SameLevel.lean` | `sameLevelRule (atDepth : Nat := 0) (subRule : BlockRule)` | 同级别分解并列规则实例（目标层三段成核、不跳过前导段；低于目标层按 `subRule` 参数委托） | `#2320`、`#2296`、`#2487` |
| M8 `Level/SameLevelSearchLead.lean` | `sameLevelSearchLeadRule (atDepth : Nat := 0) (subRule : BlockRule)` | 与 `sameLevelRule` 并列的同级别前导搜索实例（目标层向右寻最早核并将前导并入首块，不替换现行、不设默认；另有连接单元/后缀读法登记为未落地备选） | `#2487`、`#2539`（PR `#2540`、`#2542`、`#2549`） |
| M8 `Level/NoCap.lean` | `noCapRule` | 不设九段延伸上限的并列对照规则实例（`#2477` 维持主干现行定义，另登记 6 种上层行为可选读法） | `#2320`、`#2296`、`#2477`、`#2480` |
| M15 `Signal/Phase.lean` | `Decomposition`（`rule`、`depth`、`ledger`、`closingDir?`） | 买卖点全部显式以分解账本 `Decomposition` 为输入参数，不绑定默认求解器；另深度 ≥ 1 的 `closingDir?` 尚未在类型上锁定（`F2` 残留） | `#2320`、`#2296`（B-4） |
| M15 `Signal/Points.lean` | `StrengthJudge`（接入 `firstPoint`、`isFirstBuy`/`Sell`、`secondStrength?`、`isSecondBuy`/`Sell`） | 抽象背驰与力度比较接口参数（含创新极值条件，具体实现由 M16/M17 注入） | `#2295`（分叉 3）、`#2320`（裁定四）、`#2322` |
| M15 `Signal/Points.lean` | `BreakoutRetest`（参数 `allowGapLeave : Bool`、`useExitEndpoint : Bool`） | 轴 `U-3` 两项显式布尔开关：是否允许首次跳空突破离开、离开段越界看实际收束终点还是整段区间极值 | `#2320`（对撞报告轴 `U-3`） |
| M15 `Signal/Points.lean` | `isOscillationBuy`/`isOscillationSell` 与 `isConfirmedOscillationBuy`/`isConfirmedOscillationSell` | 轴 `U-4` 并列两档谓词：触边段末零延迟在线版与后继反转段完成延迟 1 步确认版并列保留 | `#2320`（对撞报告轴 `U-4`） |

---

## 八、与票上评论所述不符的事实汇总

1. **角色与跨机隔离与票面/手册不符**：票面正文指定「甲方 Fable `high`（SafeCode），乙方 Astra `xhigh`（Mac），对撞由 Sol 执行」，手册 3.4 规则 1 指定甲方在 SafeCode、乙方在 Mac。实际执行为甲方 `claude-opus-5-5-high`（Mac）、乙方 `gpt-6.2-astra`（Mac）、对撞官 `gemini-4-neon-xhigh`（Mac）、合稿作者 `gpt-6.2-sol`，两盲写工位为同机 Mac 目录隔离。
2. **盲写简报模板存在三处适配增补**：相对手册 3.4「只填尖括号四项，不加别的内容」，实际简报在第 3 行增补文件数与权限模式、第 4 行增补 `#2312` 门禁条件、第 6 行改指引文包 `04-interface-constraints.md` 第三节经适配改写的十四条。
3. **等价对未写 Lean 证明也未留 `Chan/Proofs`**：手册 3.4 表要求等价对在 Lean 中证出等价且另一份连同证明留 `Chan/Proofs`。实际仅在 `COLLISION-REPORT.md` 列出 46 条待机检陈述，未在 Lean 中证出或入库。
4. **分离见证数量与落位与评论 5 措辞有出入**：评论 5 称「归并为 20 组有限 `Int`/`Nat` 可机检见证（`W1` 至 `W20`），已同步派工位在 `audit/fm10c-collision` 落地内核 `decide` 证明」，实际 `Fm10cSeparation.lean` 的 30 条定理仅覆盖其中 13 组（缺 `W2`、`W3`、`W6`、`W9a`、`W12`、`W13`、`W15`、`W16`、`W20b/c`），且全部 30 条均未合入主干 `origin/main`。
5. **评论 10 称 `F4` 为「A3 `confirmed`」存在简称误差**：`dd0266900f` 与今天主干的 `TimingPolicy` 已删去 A3（`.thirdEvent`）档；`F4` 实际指 `RULINGS.md` §3.6 设想将 A3 第三类事件改作普通块 `confirmed` 判据时，因途径二无界前看而无法对普通块置 `confirmed = true`。
6. **`dd0266900f` 与 `a7d769b328` 的两项旧裁定已被 `#2296` 推翻**：一是 `W19` 的四段放宽（第 3 成核段兼离开段）已在 `#2296` B-11（PR `#2451`）改回至少五段；二是 `a7d769b328` 令前后枢相对位置读全覆盖 `Center.zone` 已在 `#2296` B-38（PR `#2451`）更正为读同向 Z 段外缘 `Center.zZone`。
7. **文档串 `[099:26]` 移植时存在缩句**：`Level/Rule.lean`（`BlockRule.ends`、`BlockRule.preferred`）与 `Level/Canonical.lean`（`IsLocalCanonical`）的 `[099:26]` 在 PR `#2451` 移植时删去了第二句，而同文件 `IsGlobalCanonical`/`IsGlobalCanonicalBy` 保留了两句。

---

## 九、未做完或未核实的事项清单

1. **盲写分支远端推送服务端精确时间戳（未核实）**：GitHub API 未保留历史 `PushEvent` 的服务端推送时刻，无法从远端日志独立复证 `blind/fm10c-opus` 与 `blind/fm10c-astra` 推送到 `origin` 确实晚于封存评论 `7231101071`（`2026-11-28T00:40:19Z`）；已核实的是两分支单提交时间早于封存评论、评论未曾编辑、远端分支头至今仍是封存 SHA、且对撞报告提交晚于封存评论。
2. **盲写两稿 46 组 `EQUIV` 的 Lean 机检等价证明（未做）**：本任务仅做盘点取证，未为 `blind/fm10c-opus` 与 `blind/fm10c-astra` 补写 46 条 Lean 等价证明。
3. **本包之外的其余三张前置票（`#2321`、`#2322`、`#2323`）盘点（不在本任务范围）**：仅按需核查了 `#2322` 在主干 `Chan/Defs/Dynamics/Divergence.lean` 与 M15 裁定四契约的接口对齐情况，未对 `#2322` 全票做收口盘点。
4. **镜像同步脚本前缀过滤未收录 `fm-close-2320`（未同步至 `wip/fm-pre-research-mirror`）**：已按要求运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-close-2320"`，脚本退出码 `0` 但返回 `NO_CHANGES HEAD=a81b5264ca3291346889e1b8ec8b2cfdf9f78053`。经查该脚本第 65 行仅扫描 `fm-pre-*` 与 `fm33-pre-*` 前缀目录，忽略 `fm-close-*`；因同机存在并行盘点任务且未获授权改写共享脚本，未修改脚本也未绕过脚本手推镜像分支。本报告全文已完整附于回报正文。
