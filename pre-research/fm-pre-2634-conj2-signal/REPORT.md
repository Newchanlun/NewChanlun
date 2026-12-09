# #2634 猜想第二批丙：买卖点信号接入、一买二买与信号空窗研究报告

## 1. 任务元信息与环境记录

- 仓库：`Newchanlun/NewChanlun`
- 分支：`lab/conj2-signal`（已推送至 `origin`，未开 PR，未改动任何 issue 或 PR）
- 基线 SHA：`6fd8e944a2048893c5fcc6058b3117702352b7b1`
- 头 SHA：`ccc438ab1155907abacfb4180b8feb335d0d4c40`
- 主题目录：`Signal`（`formal_lab/ChanLab/Proved/Signal/` 与 `formal_lab/ChanLab/Refuted/Signal/`，入库检查完全认可新主题 `Signal`）
- 台账入账结果：`LAB GREEN OK 548`（原有 477 条 + 本次新增 71 条 `ChanLab.Signal.*`，其中已证 63 条、已否证 8 条，既有台账行 0 改动）
- 工具链：OrbStack Linux 内由 `scripts/fm_env.sh` 解析为 `Lean (version 4.36.0, aarch64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`，独占依赖副本从金源复制至 `/var/tmp/fm-pre-2634-conj2-signal/packages`，保持只读且未触发 Mathlib 重编
- 磁盘余量记录（`df -h`）：
  - 启动初检：Mac `/` 剩余 `56Gi`，`/Volumes/AgentStorage` 剩余 `20Gi`，OrbStack Linux `/dev/vdb1` (`/`) 剩余 `54G`（112G 总量）
  - 推送后复检：Mac `/` 剩余 `33Gi`（`/dev/disk3s1s1`），`/Volumes/AgentStorage` 剩余 `19Gi`（`/dev/disk7s1`），OrbStack Linux `/dev/vdb1` (`/`) 剩余 `32G`（113G 总量，含 7.3G 独占副本，收尾将清理自有目录）

以下全文记默认九段规则为 `R := carryNineRule CarryNineParams.default`，0 级同级别规则为 `S0 := sameLevelRule 0 noCapRule`。

---

## 2. 前置：买卖点信号认证器与求值入口

### 2.1 认证器结构与定理（`ChanLab/Proved/Signal/Certifier.lean`）

在 `formal_lab/ChanLab/Proved/Signal/Certifier.lean` 中实现可计算信号认证器，直接对接主线 `StageLedger`、`Decomposition`、`Decomposition.ofTowerStage?`、`phaseAt`、`firstPoint`、`secondStrength?`、`thirdGeometry`、`thirdPoint`、`isPseudoThirdBuy`、`isPseudoThirdSell`、`isThirdBuy`、`isThirdSell`、`oscillationPoint`、`isConfirmedOscillationBuy`、`isConfirmedOscillationSell`，不另写替身定义。

- **深度 0 入口**：`decompAtDepth0? pol r origin xs`，以 `0 :: walkRow r 0 xs [] 0` 为切点行，经 `certifyStage` 静态构造 `StageLedger r 0 xs marks` 并装入 `Decomposition P`。
- **深度 1 及任意深度入口**：`canonicalTower? r dir base` 由 `canonicalCuts` 构造合法 `LevelTower r dir base`，再经 `decompAtDepth? pol r dir depth origin base` 调用主线 `Decomposition.ofTowerStage?` 认证对应层账本，`decompAtDepth1?` 为深度 1 特化入口。
- **核心已证性质**：
  - `greedyCenters_spec`：贪心中枢列在任意块内满足起止有界、时间严格有序不交、实际切片一致且 `accounted` 完备；
  - `certifyStage_isSome_of_valid` / `certifyStage_isSome_of_walk`：合法切点表或占优行走 `Walk` 上认证必成功；
  - `decompAtDepth0?_isSome`（及特化 `decompAtDepth0?_carry_isSome`、`decompAtDepth0?_nocap_isSome`、`decompAtDepth0?_sameLevel0_isSome`）：只要 `r` 满足 `DeterministicRule r` 且 `origin ≤ xs.length`（无需额外 `Zigzag` 假设，对任意 `List (Seg P)` 成立），深度 0 认证总返回 `some`；
  - `canonicalTower?_isSome`、`decompAtDepth0?_eq_decompAtDepth0_tower`、`decompAtDepth1?_isSome`：在 `DeterministicRule r` 与 `MinThree r` 下规范塔必存在，深度 0 直出与塔提取一致，且只要塔包含深度 1 则深度 1 认证总返回 `some`。

### 2.2 中枢口径选择、替代口径对比与 `origin` 取法

- **主用口径 `.maxExt`**：每块内从首个可成核点 `s` 起取最大可延伸窗口 `min hi (s + extRun xs s)`，随后从其右边界递归向后贪心取下一枢，块内其余可成核位置由已取中枢自然覆盖（满足 `Finished.accounted`）。理由：`carryNineRule` 与 `noCapRule` 在判定中枢延伸、九段封顶与 `coreBroken` 离开时实际审视的正是从首个成核点起的最大延伸窗口，`.maxExt` 使信号层账本中枢边界与规则层窗口完全对齐。
- **替代口径 `.minSeed`**：每个中枢仅截留初始三段成核窗口 `[s, s + 3)`，再从 `s + 3` 起贪心取下一枢。
- **两种口径的信号分离实测（`R`，深度 0，`origin = 0`，3..7 段全量序型，与慢口径 `decompAtDepth0?` 逐条对拍 `slowMis = 0`）**：

| 段数 | 全量序型数 | `phaseAt` 差异数 | 类三买卖点差异数 | 确认版震荡点差异数 | 首例分离（折线价位，切点） |
|---:|---:|---:|---:|---:|---|
| 3 | 22 | 0 | 0 | 0 | 无 |
| 4 | 102 | 0 | 0 | 0 | 无 |
| 5 | 562 | 0 | 76 | 0 | `#[0, 3, 2, 3, 0, 1]` 切点 5（类三卖分离） |
| 6 | 3618 | 0 | 708 | 0 | 同型持续增多 |
| 7 | 26586 | 4884 | 7586 | 6340 | 阶段 `#[0, 2, 0, 3, 2, 3, 0, 1]` 切点 7；震荡 `#[0, 1, 0, 1, 0, 2, 1, 2]` 切点 6 |

- **内核分离与深度 1 判例（`ChanLab/Proved/Signal/CertifierCases.lean`）**：
  - `centerPolicy_separates_pseudoThird`：5 段 `[0, 3, 2, 3, 0, 1]` 切点 5，`.maxExt` 类三卖为 `true`，`.minSeed` 为 `false`；
  - `centerPolicy_separates_phase`：7 段 `[0, 2, 0, 3, 2, 3, 0, 1]` 切点 7，`.maxExt` 为 `.oscillation`，`.minSeed` 为 `.departure`；
  - `centerPolicy_separates_oscillation`：7 段 `[0, 1, 0, 1, 0, 2, 1, 2]` 切点 6，`.maxExt` 确认震荡买点为 `false`，`.minSeed` 为 `true`；
  - `depth1_signal_kernel_case`：13 段两层规范塔上经 `decompAtDepth1?` 在深度 1 成功认证并对主线 `phaseAt` 与信号求值。
- **`origin` 取法**：全序列扫描默认取 `origin = 0`；在一买或跨块一买切点 `cut` 后进入中阴段观察二买、新中枢与类三买时，经 `withOrigin? d cut` 在 O(1) 时间内将 `origin` 切换为 `cut`（共享已证 `StageLedger` 其余字段）。

### 2.3 力度判据代理与主线 `divJudge` 的差异

- **研究库幅度代理**：`segAmpNat` / `segAmpInt` 定义为单段终点与起点的绝对差 `|s.exit - s.entry|`；`ampStrengthNat` / `ampStrengthInt` 对应 `StrengthJudge Nat` / `StrengthJudge Int`，接收 `(d, z, compIdx, leaveIdx)`，直接比较比较段 `d.steps[compIdx]` 与离开段 `d.steps[leaveIdx]` 的幅度，当且仅当 `amp(leave) < amp(comp)` 返回 `true`。
- **与主线 `Dynamics/Divergence.lean` 中 `divJudge` 的口径差异**：
  1. 比较对象维度：`divJudge` 对指标序列做子区段力度汇总（支持抽象可加度量如 MACD 面积、斜率等），允许比较非单段或带外部指标的力度；本代理在无外部指标的纯价位序型空间上专门化为单段价差幅度 `|exit - entry|`；
  2. 几何位置门：`divJudge` 依赖调用方传入两段的索引与背驰辅助条件，而 `ampStrengthNat` / `ampStrengthInt` 只做纯单调幅度衰减比较（严格小于），中枢离开与方向门全部留给主线 `firstPoint` 与研究库 `crossBlockFirstBuyDetail?` 负责。

### 2.4 工具求值入口（`ChanLabTools/SignalEval.lean`）

提供 `formatSignals` / `printSignals`（单条折线逐切点阶段与 10 类信号打印）、`scanPolicyDiff`、`scanFirstPointReach`、`scanConj11And12`、`measureGaps` / `scanGaps` 等求值与扫描入口，不含 `sorry` 或自定义 `axiom`，不被 `ChanLab/` 导入。

---

## 3. 猜想 11：一买的可达性与结构止损

### 3.1 第一问：主线 `firstPoint` 的可达性（证出 + 否证分叉）

**精确陈述与证伪范围**：
在 `R`、`noCapRule`、`S0 := sameLevelRule 0 noCapRule` 的深度 0 与深度 1、`.maxExt` 与 `.minSeed` 口径下，以恒真力度判据 `alwaysWeakJudge`（测试几何上界）与幅度代理 `ampStrengthNat` 同步扫描 `exact 3..6` 全量与 `rand 12..17` 各 3000 条样本（种子 `263411`，每配置 18,000 条随机 + 全量小段）：

| 配置 | 穷举范围 | 随机范围（种子 `263411`） | 恒真力度命中 | 幅度代理命中 | 理论结论 |
|---|---|---|---:|---:|---|
| `R-maxExt-d0` | 3..6 | 12..17 x 3000 | 0 | 0 | **已证恒假**（`carry_maxExt_depth0_firstPoint_false`） |
| `R-minSeed-d0` | 3..6 | 12..17 x 3000 | 0 | 0 | 0 命中（两枢受途径二扩张重叠约束） |
| `R-maxExt-d1` | 3..6 | 12..17 x 3000 | 0 | 0 | 0 命中 |
| `R-minSeed-d1` | 3..6 | 12..17 x 3000 | 0 | 0 | 0 命中 |
| `noCap-maxExt-d0` | 3..6 | 12..17 x 3000 | 0 | 0 | **已证恒假**（`noCap_firstPoint_false_main`，全深度） |
| `noCap-minSeed-d0` | 3..6 | 12..17 x 3000 | 0 | 0 | **已证恒假**（同上） |
| `same0-maxExt-d0` | 3..6 | 12..17 x 3000 | 0 | 0 | **已证恒假**（`sameLevel0_depth0_firstPoint_false`） |
| `same0-minSeed-d0` | 3..6 | 12..17 x 3000 | 0 | 0 | **已证恒假**（同上） |
| `same0-maxExt-d1` | 3..6 | 12..17 x 3000 | 0 | 0 | **已证恒假**（`sameLevel0_depth1_firstPoint_false_main`） |

**核心理论发现（重要分叉）**：
1. **已证恒假的四条正定理（`ChanLab/Proved/Signal/FirstPointReachability.lean`）**：
   - `noCap_firstPoint_false_main`：`noCapRule` 任意深度下对任意合法 `StageLedger` 恒假（对接主线 `noCap_firstPoint_false`）；
   - `sameLevel0_depth0_firstPoint_false`：`sameLevelRule 0 sub` 深度 0 下每块长度恒为 3，容不下两个不交中枢，故对任意合法 `StageLedger` 恒假；
   - `sameLevel0_depth1_firstPoint_false_main`：`sameLevelRule 0 sub` 深度 1 下对任意合法 `StageLedger` 恒假（对接主线 `sameLevel0_firstPoint_false`）；
   - `carry_maxExt_depth0_firstPoint_false`：在 `R` 的 `.maxExt` 深度 0 认证器下，对任意 `Zigzag P` 与任意 `StrengthJudge P`，每个完成块最多含两枢且两枢时末枢止于块尾 `z2.stop = b.stop = cut`（`greedyCenters_maxExt_block_last_stop`），违背主线 `firstPoint` 的 `z.stop < cut` 门，从而主线 `firstPoint` 恒假。
2. **反差否证（`ChanLab/Refuted/Signal/CarryFirstPointAlwaysFalse.lean`）**：
   - 被否证陈述 `CarryFirstPointAlwaysFalse`：声称在 `R` 深度 0 的规范切点行上，对任意合法 `StageLedger` 主线 `firstPoint` 都恒假。
   - 否定定理 `CarryFirstPointAlwaysFalse_refuted`（结合 `carry_depth0_firstPoint_reachable_general`）：以 12 段折线 `carryFirstBuyWitness12 = [26, 40, 28, 38, 24, 25, 1, 7, 4, 6, 5, 26, 3]` 否证。其规范切点行就是单块 `[0, 12]`（途径二扩张合并），但在一般合法 `StageLedger` 中，可将后枢合法截短为 `[6, 10)`（仍满足 `Finished.accounted`），丢弃了第 11 段向上拉回段 `(5, 26)` 后，后枢教义外缘 `[1, 7]` 与前枢 `[24, 40]` 严格分离，同时第 12 段 `(26, 3)` 构成满足 `z.stop = 10 < 12` 与幅度衰减的离开段，使主线 `firstPoint carryFirstBuyDecomp12 ampStrengthNat .up 12 = true`！
   - **缠论读法**：主线 `StageLedger` 仅靠 `Finished.accounted` 未锁死块内中枢必须取最大延伸，导致途径二扩张块在截短后枢的账本表示下会被 `classifyTrend` 误判为「两枢分离下跌趋势」，进而使原本只该由跨块承担的一买在单块内意外亮起。在 `.maxExt` 规范口径下该漏洞关闭，主线单块 `firstPoint` 永不为真，因此需要跨块一买代理。

### 3.2 跨块一买代理定义（`ChanLab/Proved/Signal/CrossBlockFirstBuy.lean`）

在 `decompAtDepth0? .maxExt R 0 xs` 上定义 `crossBlockFirstBuyDetail? d judge cut` 与布尔投影 `crossBlockFirstBuy`：
1. 存在相邻已完成块 `(b1, b2)` 且 `b2.stop = cut`；
2. 前块末枢 `z1` 与末块首枢 `z2` 满足教义外缘严格下移 `gapDown z1.zZone.hull z2.zZone.hull`（`后 GG < 前 DD`）；
3. 末块离开段 `leaveIdx = cut - 1` 满足 `z2.start + 3 ≤ leaveIdx`、`leave.dir = .down` 与 `firstExit z2 .down leave.exit`；
4. 存在连接段下标 `connIdx ∈ [max (z1.start + 3) (z1.stop - 1), z2.start)` 满足 `conn.dir = .down` 且 `judge d z2 connIdx leaveIdx = true`。

连接段下界取 `max (z1.start + 3) (z1.stop - 1)` 而非 `z1.stop` 的原因：在共端折线与 `.maxExt` 口径下，向下离开 `z1` 的段 `xs[z1.stop - 1]` 起点触核而被吸进 `z1.cover`，紧随其后的 `xs[z1.stop]` 必向上，且 `zigzag_firstSeedFrom_le_succ` 保证 `z2.start ≤ z1.stop + 1`，故 `[z1.stop, z2.start)` 内永无向下连接段；纳入 `z1.stop - 1` 与主线 `Center.thirdAt` 认定末覆盖段为连续离开段的口径完全对称。

**条件穷举与随机证伪读数**：
- `exact 3..7`：跨块一买命中 `0`（因 `R` 下双块加确认段最少需要 9 段）；
- `condExact11`（严格交替双块下跌前缀条件穷举，8..10 段）：`len=8` 匹配 56 条，命中 `0`；`len=9` 匹配 432 条，跨块一买命中 `44`（首例 `#[7, 9, 6, 8, 3, 5, 2, 4, 0, 1]` 切点 8，证实 9 段为精确最短长度）；`len=10` 匹配 2840 条，跨块一买命中 `102`；
- `rand 12..17 x 3000`（`seed = 263412`，共 18,000 条随机样本）：跨块一买命中 `23` 次，11(a) 未跌破却撤销 `18` 次，跌破却未撤销 `11` 次，11(b) 未回核 `[ZD, ZG]` `1` 次。

### 3.3 猜想 11(a)：撤销等价于跌破（两方向均否证）

- **基线 9 段折线**：`cbFirstBuyBase9 = [20, 24, 21, 25, 10, 15, 8, 12, 4, 7]`，切点行 `[0, 4, 8]`，切点 `8` 成立跨块一买（`p1 = 4`，`z2.core = [10, 12]`，`z2.zZone.hull = [8, 15]`），由 `crossBlockFirstBuy_witness9_ok` 内核核验。
- **方向一 `CrossBlockRevokeImpliesBreak`（撤销 ⟹ 跌破）：已否证**（`CrossBlockRevokeImpliesBreak_refuted`，见 `Refuted/Signal/CrossBlockFirstBuyRevokeIffBreak.lean`）
  - **最短反例**：9 段基线延长至 11 段 `cbRevNoBreak11 = [20, 24, 21, 25, 10, 15, 8, 12, 4, 7, 5, 16]`。
  - **缠论读法**：新增两段 `(7, 5)` 与 `(5, 16)` 端点全部 `≥ 4`，从未跌破一买价 `4`；但第 11 段强劲向上拉回 `z2` 波动区 `[8, 15]`，使后枢 `[8, 11)` 与 `z2` 触发途径二扩张合并，切点行改写为 `[0, 4, 11]`，原切点 `8` 处的跨块一买信号因「结构升级吞并块边界」而被事后撤销。
- **方向二 `CrossBlockBreakImpliesRevoke`（跌破 ⟹ 撤销）：已否证**（`CrossBlockBreakImpliesRevoke_refuted`，同文件）
  - **最短反例**：9 段基线延长至 10 段 `cbBreakNoRev10 = [20, 24, 21, 25, 10, 15, 8, 12, 4, 7, 0]`。
  - **缠论读法**：第 10 段 `(7, 0)` 严格跌破一买价 `4`，但不会触发途径二拉回扩张，既有已完成块切点 `[0, 4, 8]` 纹丝不动；由前缀局部性定理 `crossBlockFirstBuy_eq_of_prefix_blocks`，切点 `8` 的跨块一买标签保持为真，即「价格创新低了，既有历史一买结构标签并未自动撤销」。

### 3.4 猜想 11(b)：一买未跌破时首个后续中枢前回到下跌末枢（两口径均否证）

- **核口径 `CrossBlockReturnsCoreBeforeNextCenter`（回 `[ZD, ZG]`）：已否证**（`CrossBlockReturnsCoreBeforeNextCenter_refuted`，见 `Refuted/Signal/CrossBlockFirstBuyReturnsCenter.lean`）。
- **放宽外缘口径 `CrossBlockReturnsHullBeforeNextCenter`（回教义外缘 `[DD, GG] = z2.zZone.hull`）：已否证**（`CrossBlockReturnsHullBeforeNextCenter_refuted`，同文件）。
- **最短反例（同时否证两口径）**：11 段折线 `cbNoReturn11 = [20, 24, 21, 25, 10, 15, 8, 12, 4, 7, 5, 7]`（由 `crossBlockFirstBuy_no_return_before_next_center_witness` 内核核验）。
- **缠论读法**：切点 `8` 成立跨块一买（`p1 = 4`），下跌末枢 `z2` 核区间 `[ZD, ZG] = [10, 12]`、教义外缘 `[DD, GG] = [8, 15]`。其后三段 `(4, 7), (7, 5), (5, 7)` 从未跌破 `4`，一买保持有效，但最高只反弹到 `7` 就直接在 `[8, 11)` 缩幅成核形成新的同级中枢，既未触及 `ZD = 10` 也未触及 `DD = 8`，即「背驰后没回中枢就先在下方成枢」。
- **补充观察**：若把 `[DD, GG]` 改读为全覆盖段包络 `z2.zone.hull`（而非教义 Z 段外缘 `z2.zZone.hull`），在 `.maxExt` 口径下离开段本身包含在 `z2.cover` 中，从而 `z2.zone.hull.lo ≤ p1` 恒成立，反弹首段起点 `p1` 便已平凡落在 `z2.zone.hull` 内，失去几何检验意义；采用主线教义分类所用的 `z2.zZone.hull` 才忠实反映中枢外缘。

### 3.5 猜想 11 对操盘意味着什么

现行单层规则（`noCapRule`、`sameLevelRule 0` 与 `R` 的规范 `.maxExt` 账本）下主线单块一买永不触发，实盘必须依赖跨块趋势口径才能识别一买。跨块一买算法不提供「跌破即自动撤销」的结构止损保证，价格跌破一买低点时历史一买标签仍可能保留；反过来，一买后若快速强劲反弹触发途径二扩张合并，算法会在从未跌破一买价的情况下把历史一买标签事后改写撤销。此外，背驰一买成立且不破新低并不保证行情必先拉回下跌末枢（无论 `[ZD, ZG]` 还是 `[DD, GG]`），算法允许价格在下方低位直接先构筑新同级中枢，因此不能把「必回前枢」当成算法保证的目标位。

---

## 4. 猜想 12：一二三买依次抬高（第 101 课第 38 行）

### 4.1 证伪与精确条件（原朴素猜想被否证，补齐新中枢核界后证出）

以一买切点 `cut1`（价格 `p1`）、跨块二买切点 `cut2 = cut1 + 2`（价格 `p2`，强度 `st2 = crossBlockSecondStrength? d0 judge (cut1 + 2)`）及以 `origin = cut1` 观察的类三买切点 `c3`（`isPseudoThirdBuy dOrg c3 = true`，最近同级中枢 `zNew = dOrg.recent cut1 c3`，价格 `p3`）为对象：

1. **原朴素猜想被否证（`ChanLab/Refuted/Signal/OneTwoThreeRisingFromStrengthOnly.lean`）**：
   - 被否证陈述 `OneTwoThreeRisingFromStrengthOnly`：仅凭 `st2 = .strongest ∨ st2 = .intermediate` 且在 `dOrg` 上出现 `isPseudoThirdBuy dOrg c3 = true`，即保证 `p1 < p2 ∧ p2 < p3`。
   - 否定定理 `OneTwoThreeRisingFromStrengthOnly_refuted`：以 18 段折线 `conj12InterFailP23Witness18 = [30, 34, 31, 35, 20, 25, 18, 22, 10, 16, 14, 17, 1, 5, 2, 6, 3, 12, 10]` 否证（内核判例 `one_two_three_inter_fail_p23_witness`）。切点 `8` 一买 `p1 = 10`，切点 `10` 二买 `p2 = 14`（强度 `.intermediate`），但首新枢 `[8, 12)` 被第 12 段 `(17, 1)` 向下打穿后，在下方 `[12, 17)` 另成第二中枢 `zNew2`（`core.hi = 5`），并于切点 `18` 触发类三买 `p3 = 10 ≤ 14 = p2`！
   - **缠论读法**：主线 `dOrg` 仅把 `origin` 钉在 `cut1`，并不阻止后续价格跌破首新枢后在更低处另成中枢再出类三买；该类三买相对的是「更低的第二中枢」，而不是承接二买的首个中枢，故仅靠二买强度不能封死 `p2 < p3`。

2. **精确可判定条件已证出（`ChanLab/Proved/Signal/OneTwoThreeRising.lean`，任意 `[LinearOrder P]` 与任意 `StrengthJudge P`）**：
   - `crossBlockSecondStrength_price_iff`：在一买离开段出口与实价一致（从而 `p1 < z2.core.lo`）的前提下，
     - `p1 < p2 ↔ st2 = .strongest ∨ st2 = .intermediate`，且 `st2 = .weak → p2 ≤ p1`；
   - `thirdPoint_up_price_gt_core_hi`：对任意分解 `dOrg`（任意深度，同时适用 `isPseudoThirdBuy` 与 `isThirdBuy`），只要 `thirdPoint dOrg .up c3 = true` 且 `dOrg.recent dOrg.origin c3 = some zNew`，必有 `zNew.core.hi < p3`；
   - `one_two_three_rising_of_condition`（主定理）：当满足精确可判定条件 **`(st2 = .strongest ∨ st2 = .intermediate) ∧ p2 ≤ zNew.core.hi`** 时，必有 **`p1 < p2 ∧ p2 < p3`**；
   - `one_two_three_rising_first_center`（首中枢自动推论）：若 `zNew` 正是自一买切点 `cut1` 成核的首个后续中枢（`zNew.start = cut1`）且二买回试段出口处于其低端（`p2 = test.range.lo`，对一切折线恒成立），则 `p2 ≤ zNew.core.lo ≤ zNew.core.hi` 自动成立，此时无需额外价格不等式，仅 **`st2 = .strongest ∨ st2 = .intermediate`** 即保证 **`p1 < p2 < p3`**！

### 4.2 三种二买强度的完整内核判例（`one_two_three_three_strength_examples`）

| 二买强度 | 见证折线（段数） | `cut1 (p1)` | `cut2 (p2)` | `c3 (p3)` | 价格序关系 | 结构备注 |
|---|---|---:|---:|---:|---|---|
| `strongest` | `conj12StrongestWitness20`（20 段） | `14 (5)` | `16 (20)` | `20 (27)` | `5 < 20 < 27` | 末块由九段封顶切出，反弹直穿 `z2.core.hi = 18`，回试低点 `20 > 18` |
| `intermediate` | `conj12InterWitness14`（14 段） | `8 (40)` | `10 (50)` | `14 (65)` | `40 < 50 < 65` | 首新枢 `[8, 13)` 核 `[50, 60]`，`p2 = 50 ≤ 60 < 65` |
| `weak` | `conj12WeakWitness14`（14 段） | `8 (40)` | `10 (30)` | `14 (65)` | `30 ≤ 40 < 65` | 二买跌破一买（`p2 = 30 ≤ 40 = p1`），首新枢核 `[40, 55]` |

### 4.3 猜想 12 对操盘意味着什么

只要一买后出现的二买在算法上被归为 `strongest` 或 `intermediate`，一买到二买就必然严格抬高，而归为 `weak` 时二买必然不高于一买。但是「二买到三买继续抬高」只在三买所依附的新中枢核上沿不低于二买价时才由算法保证（对紧接一买建立的首个新中枢自动满足）；若行情中途破坏了首个新中枢并在更低位置另建中枢，系统随后给出的类三买价格仍可能低于甚至远低于早先的二买价，实盘使用时必须绑定到同一承接中枢检查，不能跨中枢混用。

---

## 5. 猜想 13：信号最长空窗

### 5.1 精确前提、最小上界 `K = 7` 的证明与紧性否证

记 `hasSignalAt d judge cut` 为切点 `cut` 处主线 8 类常规信号（类三买卖点、确认版震荡买卖点、一买卖点、二买卖点）的逻辑或；记 `EndAtExtremes d` 为每段实价出口位于该段方向极值端（对一切折线 `prices ps` 恒成立）。

1. **无条件空窗上界不存在（已否证，`Refuted/Signal/SignalGapBoundSix.lean`）**：
   - `UnconditionalSignalGapBound_refuted`（结合 `risingAltSeq_no_signal`）：在一般交替段列 `AltSeq Nat` 上构造任意长度的单调抬升不交段列 `risingAltSeq K`（第 `i` 段值域 `[2i, 2i + 1]`），其永不成核，中枢列恒为空，全部切点无任何信号，故不加中枢存在前提不存在全局有限常数 `K`。
2. **有意义前提与最小可行上界 `K = 7`（已证出，`Proved/Signal/SignalGapBound.lean`）**：
   - **前提**：在 `R` 的 `.maxExt` 深度 0 认证器（`origin = 0`）下，共端交替段列 `zz : Zigzag P` 满足 `EndAtExtremes d`，且连续 `K` 个切点落在某个已登记中枢 `z ∈ d.ledger.centers` 的生存期 `[z.start + 1, z.stop]` 内（并要求 `z.start + 3 < d.steps.length`，保证成核切点后存在确认段）。
   - **三步证明链**：
     1. `altSeq_center_seed_confirmedOsc`（一般性引理，任意线性序 `P : Type u`、任意规则、任意层深与任意 `origin`）：只要 `d.steps` 交替、`EndAtExtremes d`、`d.origin ≤ z.start` 且 `z.start + 3 < d.steps.length`，则在成核切点 `c = z.start + 3` 处必触发确认版震荡买点或卖点；
     2. `carry_maxExt_center_len_le_nine`（任意 `P : Type u`、`Zigzag P` 与 `origin`）：`R(.maxExt)` 下账本全部中枢（含已完成块与 `walkRow` 终止后的未完成尾部）均满足 `z.stop ≤ z.start + 9`（其中未完成尾部严格 `< z.start + 9`）；
     3. `carry_maxExt_signal_gap_bound_seven`（主定理）：中枢生存期 `[z.start + 1, z.stop]` 至多包含 9 个切点，而成核信号必落在第 3 个位置 `z.start + 3`，其右侧至多剩 6 个切点（`z.start + 4 .. z.start + 9`），故任意连续 **`K = 7`** 个切点必包含 `z.start + 3`，从而对任意 `StrengthJudge P` 必至少出现 1 个信号！
3. **紧性否证 `K = 6`（已否证，`SignalGapBoundSix_refuted` 与 `carry_maxExt_signal_gap_six_attained`）**：
   - **最短达到空窗 6 的反例**：10 段缩幅震荡折线 `gapSixWitness10 = [0, 10, 0, 10, 1, 9, 2, 8, 3, 7, 4]`。
   - **缠论读法**：首三段形成宽核 `[0, 10]`（中枢 `[0, 9)`），在 `cut = 3` 触发确认版震荡卖点后，第 4 至第 9 段一路在核内严格缩幅收敛（端价 `1, 9, 2, 8, 3, 7` 均严格落在 `(0, 10)` 内，不触核边、不离核破坏），直至 9 段封顶结束，导致生存期 `[1, 9]` 内切点 `4, 5, 6, 7, 8, 9` 连续 6 处对任意力度判据均无信号。

### 5.2 穷举与随机样本最长空窗分布读数（`seed = 263413`）

#### (1) 小段全量（3..7 段）与条件穷举（8..10 段）

| 范围 | 方法与覆盖量 | `seedMiss` | 中枢生存期内最大空窗 | 达到该空窗的首例折线 |
|---|---|---:|---:|---|
| `len=3..6` | 全量序型（22 / 102 / 562 / 3618） | 0 | 2 / 2 / 2 / 2 | 均受限于段数不足 |
| `len=7` | 全量序型（26,586 条） | 0 | 3 | `#[0, 3, 0, 3, 1, 2, 1, 2]` |
| `len=8` | 条件穷举（首枢在 0 延伸至 8，6,336 条） | 0 | 4 | `#[8, 1, 7, 0, 6, 4, 5, 2, 3]` |
| `len=9` | 条件穷举（首枢在 0 延伸至 9，34,632 条） | 0 | 5 | `#[9, 2, 8, 1, 7, 5, 6, 3, 4, 0]` |
| `len=10` | 条件穷举（首枢在 0 核内严格缩幅延伸至 9，3,152 条） | 0 | 6 | `#[10, 1, 9, 0, 8, 6, 7, 4, 5, 2, 3]` |

#### (2) 12..17 段随机样本（12, 13, 14, 16 段各 3000 条；15, 17 段各 5000 条，`seed = 263413`）

| 段数 | 样本量 | 含中枢数 | `seedMiss` | 中枢内最大空窗 | 中枢内空窗分布 `g = 0,1,2,3,4,5,6,≥7` | 首成核起算空窗分布 `g = 0,1,2,3,4,5,6,7,8,≥9` | 全序列空窗分布 `g = 0,1,2,3,4,5,6,7,8,≥9` |
|---:|---:|---:|---:|---:|---|---|---|
| 12 | 3000 | 3000 | 0 | 6 | `0, 0, 2929, 50, 12, 5, 4, 0` | `116, 1907, 810, 141, 14, 6, 2, 1, 3, 0` | `0, 0, 2354, 620, 14, 6, 2, 1, 3, 0` |
| 13 | 3000 | 3000 | 0 | 6 | `0, 0, 2941, 41, 10, 4, 4, 0` | `86, 1836, 917, 142, 11, 3, 2, 1, 2, 0` | `0, 0, 2351, 630, 11, 3, 2, 1, 2, 0` |
| 14 | 3000 | 3000 | 0 | 6 | `0, 0, 2928, 52, 11, 5, 4, 0` | `44, 1814, 953, 161, 17, 5, 5, 0, 1, 0` | `0, 0, 2381, 591, 17, 5, 5, 0, 1, 0` |
| **15** | **5000** | **5000** | **0** | **6** | **`0, 0, 4889, 85, 18, 3, 5, 0`** | **`61, 2821, 1790, 296, 20, 7, 2, 0, 3, 0`** | **`0, 0, 3895, 1073, 20, 7, 2, 0, 3, 0`** |
| 16 | 3000 | 3000 | 0 | 6 | `0, 0, 2921, 52, 18, 8, 1, 0` | `22, 1592, 1147, 203, 24, 11, 0, 1, 0, 0` | `0, 0, 2307, 657, 24, 11, 0, 1, 0, 0` |
| **17** | **5000** | **5000** | **0** | **6** | **`0, 0, 4837, 116, 39, 6, 2, 0`** | **`24, 2554, 1966, 390, 50, 12, 3, 0, 1, 0`** | **`0, 0, 3724, 1210, 50, 12, 3, 0, 1, 0`** |

- 15 段达到中枢内最大空窗 6 的随机样例：`#[12, 2, 13, 2, 5, 3, 6, 3, 5, 3, 13, 2, 4, 0, 3, 1]`；
- 17 段达到中枢内最大空窗 6 的随机样例：`#[1, 0, 15, 3, 14, 5, 13, 5, 9, 7, 11, 1, 3, 1, 4, 0, 6, 2]`。
- 注：上表比例仅为随机序型抽样下的结构覆盖频次，不代表任何真实市场概率。

### 5.3 猜想 13 对操盘意味着什么

只要行情还处在 `R` 规则认定的同一个中枢生存期内，算法保证在任意连续 7 个已完结段切点中至少产生一次明确信号（至少中枢三段成核处必给出一次确认版震荡买点或卖点），不会陷入无限期静默。但算法允许最多连续 6 个切点完全无信号，这正是行情在宽核中枢内部不断缩幅收敛的形态，此时系统静默并非漏报，而是收敛段既未触边也未破核的必然结果；而若进入单边不重叠行情根本不成核，则信号空窗长度没有上界。

---

## 6. 推送前自查命令与退出码

所有命令均在 OrbStack Linux 工作目录 `/var/tmp/fm-pre-2634-conj2-signal/repo` 下执行（推送在 Mac 宿主侧直推 `lab/conj2-signal`）：

| 自查项 | 命令 | 退出码 | 结果摘要 |
|---|---|---:|---|
| 研究库全量构建 | `cd formal_lab && lake build --wfail ChanLab ChanLabTools` | `0` | `Build completed successfully (2164 jobs)`，0 警告 |
| 台账入库与核对 | `python3 -I formal_lab/tools/lab.py admit --check` | `0` | `LAB GREEN OK 548`（新增 71 条，原行 0 改动） |
| 预检脚本 | `git cat-file blob HEAD:.github/workflows/formal-math.yml >/dev/null && python3 -I formal_math/verification/precheck/precheck.py "$PWD" 6fd8e944a2048893c5fcc6058b3117702352b7b1 ccc438ab1155907abacfb4180b8feb335d0d4c40 lab/conj2-signal` | `0` | `PRECHECK GREEN OK ccc438ab1155907abacfb4180b8feb335d0d4c40 role=-` |
| 主线包无重编校验 | `cd formal_math && lake build --wfail` | `0` | `Build completed successfully (3996 jobs)`，无重编 |
| 公理独立核验 | `cd formal_lab && lake env lean /var/tmp/fm-pre-2634-conj2-signal/check_axioms.lean` | `0` | 全部新入账主定理与否证定理仅含 `propext`、`Classical.choice`、`Quot.sound` |
| 分支推送 | `git -C /Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-2634-conj2-signal/repo push -u origin lab/conj2-signal` | `0` | `[new branch] lab/conj2-signal -> lab/conj2-signal` |

---

## 7. 观察

1. **主线 `StageLedger` 的中枢截短自由度**：`Finished.accounted` 只要求块内每个可成核位置被某中枢覆盖，并未要求块内中枢取最大延伸。这直接导致 `R` 规则途径二扩张块可以合法截短后枢（丢弃引发扩张重合的拉回段），把扩张块「改扮」成两枢分离下跌趋势块，使主线单块 `firstPoint` 意外可达（`CarryFirstPointAlwaysFalse` 被 12 段折线否证）。如果未来主线要把「单块无一买」升格为不依赖认证器口径的定理，需要把块内中枢极大性纳入 `Finished` 或 `StageLedger` 约束。
2. **最强二买 `strongest` 在 `R(.maxExt)` 下的结构触发门槛**：若下跌末块由 `coreBroken` 结束，离开后的反弹首段必不触 `z2.core`，在共端折线上其高点严格低于 `z2.core.lo ≤ z2.core.hi`，从而二买回试段不可能留在 `z2.core.hi` 上方；因此 `strongest` 二买在 `R(.maxExt)` 下只能出现在下跌末块由九段封顶切出的情形（此时反弹首段允许直接上穿 `z2.core`）。
3. **`Zigzag` 与 `EndAtExtremes` 的精确区分**：主线 `Zigzag P` 约束相邻段 `p.1.zigEnd = p.2.zigStart`，但允许单段实际 `entry`/`exit` 落在 `[range.lo, range.hi]` 内部而非端点极值。对折线构造函数 `prices ps` 而言 `EndAtExtremes` 自动满足；在定理声明中将其显式化为最弱前提，避免了隐式假设。
4. **主线 `secondStrength?` 的宇宙层级**：因 `SecondStrength : Type 0` 且 `secondStrength?` 使用了 `Option` 的 `do` 语法，主线 `secondStrength?` 与 `isSecondBuy` / `isSecondSell` 固定在宇宙 0。研究库中底层核心引理（`altSeq_center_seed_confirmedOsc`、`carry_maxExt_center_len_le_nine`、`crossBlockSecondStrength_price_iff`、`thirdPoint_up_price_gt_core_hi`、`one_two_three_rising_of_condition` 等）均保持任意宇宙 `Type u`，仅直接汇总调用 `isSecondBuy` / `isSecondSell` 的 `hasSignalAt` 与外层包装定理落于 `Type 0`。
5. **跨块一买代理的已证稳定面与剩余探索方向**：本批次已在 `Zigzag` 上完整证明了中枢生存期内 `K = 7`；从 12..17 段随机读数还可看到，全序列（跨越多个块与中枢）最大空窗在 22,000 条样本中均不超过 `8`，背后原因是 `Zigzag` 上 `zigzag_firstSeedFrom_le_succ` 限制相邻两枢间最多间隔 1 段（`6 + 1 + 2 = 9`，故全局上界可望收紧至 `K ≤ 10`），留待后续如需要跨中枢全局空窗定理时继续推进。
