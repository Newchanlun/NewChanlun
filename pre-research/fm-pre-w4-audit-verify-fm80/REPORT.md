# FM-80（#2626）审计线见证非作者核验报告

总结论：`PASS+NOTES`

## 1. 核验对象与环境记录

- 票面：`Newchanlun/NewChanlun#2626`（FM-80，清单 B 的 B-1 至 B-5 及计划附录第七节第 1 至 5 项）。
- 任务书：`pack/w4-audit` 提交 `94fe3b356c26074abe120d48fc12def57d7ec246` 的 `VERIFY-FM-80.md`，实测 SHA-256 `d71bffda664863936c641d2253b74f377c092f522cde6ec03db7843de9bddc07`，与任务要求一致。
- 草稿来源：`wip/fm-pre-research-mirror` 提交 `d9fc2f635cec070c26258716b18c7093a7df091f` 的 `pre-research/fm-pre-w4-audit-draft-fm80/draft/formal_math/`（共 7 个 Lean 文件、11 条 `theorem`）及同目录 `REPORT.md`。
- 编译基线：主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b` 的 `formal_math/`，在 OrbStack Linux（Ubuntu arm64）的 `/var/tmp/fm-pre-w4-audit-verify-fm80/repo` 中以无 blob 稀疏浅检出方式准备；未改动共享主检出 `/Users/silencehan/Projects/NewChanlun`，未写入只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`，未从源码编译 Mathlib，未触碰 `formal/`，未运行七步闸门。
- 依赖准备：按基线 `formal_math/verification/runner/README.md`「Mac 并行闸门：依赖副本放在 Orb 原生文件系统」的「普通构建」方式，将只读金源经 `cp -a` 独立复制到 `/var/tmp/fm-pre-w4-audit-verify-fm80/repo/formal_math/.lake/packages`（保持只读权限），`realpath` 核对指向本任务目录，工具链经 `scripts/fm_env.sh` 选定 Lean 4.36.0 与 Lake 5.0.0。
- 环境空间（执行前 `df -h`）：
  - Mac 根卷 `/System/Volumes/Data`：926 GiB 总量，已用 865 GiB，可用 17 GiB（99%）。
  - 外置卷 `/Volumes/AgentStorage`：931 GiB 总量，已用 912 GiB，可用 19 GiB（98%）。
  - OrbStack 宿主侧 `/Users/silencehan/OrbStack`：116 GiB 总量，已用 93 GiB，可用 23 GiB（81%）；OrbStack Linux 内部 `/dev/vdb1`（btrfs）`/var/tmp`：可用 23 GiB（执行中回升至约 30 GiB）。

### 1.1 草稿文件 SHA-256 核对

全部 7 个文件的实测 SHA-256 与起草报告 `REPORT.md:54-60` 逐字节一致（完整日志见 `logs/draft-sha256.log`）：

| 相对路径（`formal_math/` 下） | 实测 SHA-256 | 与起草报告一致 |
|---|---|---|
| `Chan/Audit/Math/Fm80FixedExpansion.lean` | `95b74470575a3d5c5e3297bdb1ddb05e1d3990a3078b41f0be5dad565fbe210d` | 是 |
| `Chan/Audit/Math/Fm80LevelLiteral.lean` | `d83764665713673e2df14bdaa20c5c20c758a1030c857c71ba730e0cdcd64f46` | 是 |
| `Chan/Audit/Separation/Fm80Base.lean` | `603117df3fcdffa8e1882570e095ec902b49cbec0840ffa27bffc6bb217e9625` | 是 |
| `Chan/Audit/Separation/Fm80Centers.lean` | `bb9450d78d4e5cd4e8c3fd62cf4337e6feb089bfeafcc81cc406a9350732c913` | 是 |
| `Chan/Audit/Separation/Fm80Decomp.lean` | `8594ec620aaa1c7271ceddb11d62e73766453c56ed7cc266f973196252603609` | 是 |
| `Chan/Audit/Separation/Fm80LevelRules.lean` | `4cc08f98c8fd80cc69050eaa72d75bcfb2e826dfa899d0aa07cb900da935fc41` | 是 |
| `Chan/Audit/Separation/Fm80UpperScan.lean` | `ebaa6b87413a7b68204566a5a6a4b52bb278608f6e869c84706848de742e5c21` | 是 |

## 2. 逐文件结论汇总

| 文件 | 对应条目 | 定理数 | 结论 | 核心备注摘要 |
|---|---|---|---|---|
| `Chan/Audit/Separation/Fm80LevelRules.lean` | B-1 | 2 | `PASS` | 无阻断项；同一折线对比三条主干规则块语言，并用九段覆盖驱动三套字面函数读数。 |
| `Chan/Audit/Math/Fm80LevelLiteral.lean` | B-1 | 2 | `PASS` | 无阻断项；直接证明 `¬ b1_ruleAAndRuleBAgreeOnLevelLiteral` 与 `b1_threeLevelRulesSeparated`。 |
| `Chan/Audit/Separation/Fm80Decomp.lean` | B-4 | 1 | `PASS+NOTES` | 使用 `.seeded` 对照档规则；手构 `certifyTop` 经 `StageLedger` 与 `ofTowerStage?` 检核且合并塔无可成核窗口。 |
| `Chan/Audit/Separation/Fm80Base.lean` | B-5 | 1 | `PASS+NOTES` | 证据限于主干四个基底适配器（非原始三 K 线或三笔同价字面谓词），`segmentBase` 因 6 根 K 线长度不足呈空输出。 |
| `Chan/Audit/Separation/Fm80Centers.lean` | 附录 1、2 | 2 | `PASS+NOTES` | 附录 2 底层 `gapBase` 含跳空且仅分离 Z 段选择列表（两法凸包均为 `[0, 20]`）；`gapSeg` 用到自动参数豁免第 4 类。 |
| `Chan/Audit/Separation/Fm80UpperScan.lean` | 附录 3 | 1 | `PASS+NOTES` | 底层为手构含缺口 `AltSeq` 段表，`tower` 在 `.seeded` 下 `ValidDecomp = true` 但非局部规范（`IsLocalCanonical = false`）。 |
| `Chan/Audit/Math/Fm80FixedExpansion.lean` | 附录 4 | 2 | `PASS+NOTES` | `upCore` 未显式限制非空塔（见证两塔均恰为 1 层）；`nineTower` 用 `.seeded`（非规范）而 `sevenTower` 用默认档（局部规范）。 |

## 3. 逐文件逐定理五项封闭清单核验表

### 3.1 逐定理总表

| 文件与定理 | 对应条目 | 1. 编译与公理 | 2. 是否说明所称分离或否定 | 3. 输入来源与合法性检查 | 4. 引文核对 | 5. 模块分层与落点 |
|---|---|---|---|---|---|---|
| `Fm80LevelRules.lean` / `threeMainlineRules`（`:24`） | B-1 | 通过；`[propext, Quot.sound]`；无禁用词 | 是：同一 11 段折线在起点 0 上，`noCapRule`、`carryNineRule default`、`sameLevelRule 0 noCapRule` 合法首块尾依次为 `[(10,0)]`、`[(9,2)]`、`[(3,0)]` 且两两不同，另证 `nineAt = true` 与同级规则后续两块 `[3,6)`、`[6,9)`。 | 点价列经 `klineOverlapBase` 生成 11 段，全部由主干 `nineAt`、`BlockRule.ends`、`BlockRule.rank` 算出；无自由布尔或手填中间结构。 | 无引文 | 合规（`audit` 角色允许路径，导入均在 `FOUNDATION` 与 `AUDIT_LANES`，无重名） |
| `Fm80LevelRules.lean` / `threeLiteralReadouts`（`:38`） | B-1 | 通过；`[propext, Quot.sound]`；无禁用词 | 是：在 `covered = 9` 上，甲乙丙字面函数的 `(级别, 单元数)` 读数依次为 `(0,1)`、`(1,1)`、`(0,3)`，两两不同；文档串如实限定字面函数不检波动扩展。 | `covered` 由主干 `Center.window? steps 0 9` 算出（等于 9），再喂入受锁字面函数 `b1_rule{A,B,C}_*Literal`。 | 无引文 | 合规（同上） |
| `Fm80LevelLiteral.lean` / `refuteLiteralLevelAgreement`（`:14`） | B-1 | 通过；`[propext, Quot.sound]`；无禁用词 | 是：直接证伪 `formalization.yaml` B-1 指名的 `b1_ruleAAndRuleBAgreeOnLevelLiteral`（`¬ b1_ruleAAndRuleBAgreeOnLevelLiteral`）。 | 取 `Fm80LevelRules.covered`（由折线经 `klineOverlapBase` 与 `Center.window?` 算出）实例化自然数参数。 | 无引文 | 合规（`Chan.Audit.Math` 导入 `Chan.Audit.Separation` 符合 `run.py:2774-2775`，无重名） |
| `Fm80LevelLiteral.lean` / `literalThreeSeparate`（`:21`） | B-1 | 通过；`[propext, Quot.sound]`；无禁用词 | 是：直接证成 `formalization.yaml` B-1 指名的 `b1_threeLevelRulesSeparated`（三套字面规则输出两两不等且 `segCount ≥ 3`）。 | 同上，取 `(0, covered)` 实例化存在量词。 | 无引文 | 合规（同上） |
| `Fm80Decomp.lean` / `sameRawThirdSellSeparates`（`:69`） | B-4 | 通过；`[propext, Quot.sound]`；无禁用词 | 是：同一 15 段折线与同一规则 `rule` 下，两座不同切点塔均 `ValidDecomp = true`（合并塔 `IsLocalCanonical = true`，拆分塔 `false`），同一原始切点 15 经 `isThirdSell` 分别得 `some true` 与 `some false`。 | 点价列经 `klineOverlapBase` 生成 `base`；两塔经 `ValidDecomp` 与 `IsLocalCanonical` 检查；`certifyTop` 经 `Decomposition.ofTowerStage?` 与 `StageLedger` 类型约束检核，端点用 `DirectedEndpoints.fromSeg`，中枢用 `firstSeedFrom`、`extRun`、`Center.window?` 算出。 | 无引文 | 合规（仅导入 `Chan.Defs.*`，无重名） |
| `Fm80Base.lean` / `firstCentersFromOneFeed`（`:32`） | B-5 | 通过；`[propext, Quot.sound]`；无禁用词 | 是（限于主干四适配器）：同一 24 笔成交聚合成 6 根 K 线，四个主干基底适配器经 `firstSeedFrom` 与 `Center.window?` 算出的首核两两不同，依次为 `none`、`some (0,4,9)`、`some (0,2,9)`、`some (0,0,1)`。 | 24 笔带严格递增时间戳证明的 `Tick` 经 `hullInterval` 每 4 笔聚合为 6 根 `Bar`，再由主干 `segmentBase`、`fractalDirectBase`、`klineOverlapBase`、`tickBase` 与 `firstSeedFrom`、`Center.window?` 算出。 | 无引文 | 合规（仅导入 `Chan.Defs.*`，无重名） |
| `Fm80Centers.lean` / `fullHullVsZ`（`:27`） | 附录 1 | 通过；`[propext, Quot.sound]`；无禁用词 | 是：同两枢按 `z.zone` 判 `.expansionDown`、按 `z.zZone` 判 `.separatedDown`；因两外缘共享核且 `zZone.hull ⊆ zone.hull`，`relPos` 不可能反转涨跌方向，扩展与趋势分离即两者唯一可能的对立分类。 | 8 个点价经 `klineOverlapBase` 得 7 段，由主干 `Center.window?` 取 `[0,4)` 与 `[4,7)` 两枢，再由主干 `zone`、`zZone`、`relPos` 算出。 | 无引文 | 合规（仅导入 `Chan.Defs.*`，无重名） |
| `Fm80Centers.lean` / `directionVsParity`（`:56`） | 附录 2 | 通过；`[propext, Quot.sound]`；无禁用词 | 是（分离所选段集）：默认九段规则合法塔的上层 3 段全向上并成枢，方向筛选 `z.zSegs` 得来源首下标 `[0,4,8]`，相对成核首段的偶数下标筛选得 `[0,8]`。 | 12 段含跳空手构交替段表 `gapBase : AltSeq Int`（交替性由类型证成），经 `ValidDecomp gapTower = true`（实测 `IsLocalCanonical = true`）与 `gapTower.stages?`、`Center.window?`、`z.zSegs` 算出。 | 无引文 | 合规（同上；`gapSeg` 自动参数属 `EnvGates.lean:175-208` 第 4 类豁免） |
| `Fm80UpperScan.lean` / `oldScannerOutsideCandidates`（`:55`） | 附录 3 | 通过；`[propext, Quot.sound]`；无禁用词 | 是：合法塔粗化出的 10 段上层段表上，旧扫描器 `scanHitS0?` 在 `k = 6`（`z.stop = 3`，位于候选 `[2,3]` 之外）经 `.viaExpand` 命中，而同一位置 `hit.z.thirdAt` 为 `false`，且现行 `firstBreakOrExpand?` 返回 `none`。 | 32 段含前导缺口的手构交替段表 `lower : AltSeq Int`（交替性由类型证成，用 `mkSegI`），经 `ValidDecomp tower = true` 与 `tower.stages?` 粗化为上层 10 段，由 `scanHitS0?`、`thirdAt`、`firstBreakOrExpand?` 算出。 | 无引文 | 合规（导入 `Chan.Proofs.Fm10bExpandBranch` 符合 `run.py:2774-2775`，传递闭包无违规，无重名） |
| `Fm80FixedExpansion.lean` / `fixedWindowsSeparate`（`:56`） | 附录 4 | 通过；`[propext, Quot.sound]`；无禁用词 | 是：给出双向分离见证，固定九段三分塔上层成核而原段表无离开后两枢波动扩展（`upCore = true`, `waveExpansion = false`）；固定七段整块塔原段表命中离开后两枢扩展且 `earlyTimingPullback = true`、两枢 `zZone.hull` 闭交，而上层仅 1 段不成核（`upCore = false`）。 | 两条点价列经 `klineOverlapBase` 分别生成 9 段 `nineFeed` 与 7 段 `sevenFeed`，两塔均在定理中证 `ValidDecomp = true`，上层成核与波动扩展均由主干 `stages?`、`firstSeedFrom`、`Center.window?`、`departureIndex?`、`expandsWith`、`earlyTimingPullback` 算出。 | 无引文 | 合规（仅导入 `Chan.Defs.*`，无重名） |
| `Fm80FixedExpansion.lean` / `refuteFixedCutEquivalence`（`:66`） | 附录 4 | 通过；`[propext, Quot.sound]`；无禁用词 | 是：在明确两侧读法（`upCore` 与 `waveExpansion`）下，以 1 层合法塔 `nineTower` 否证对所有合法固定分解成立的普遍双条件。 | 复用 `seeded`、`nineFeed`、`nineTower`（`ValidDecomp = true`，且 `cuts.length = 1` 非空塔）。 | 无引文 | 合规（同上） |

### 3.2 五条清单专项核验记录

#### 清单 1：编译、公理与禁用写法
- 在 OrbStack 基线检出上逐个执行 `lake build --wfail --offline <模块>`，全部 7 个模块 0 警告、0 错误通过（日志见 `logs/build-and-axioms.log`），未触发任何 Mathlib 编译。
- 对全部 11 条 `theorem` 运行 `#print axioms`，全部仅依赖 `[propext, Quot.sound]`，未引入 `Classical.choice` 以外的任何公理。
- 全文正则扫描 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern`、`partial`、`#eval`、`set_option`，7 个文件命中数均为 0。
- 顺带核验基线 `Chan.Audit.Math.LiteralRefutations` 亦在同环境下 `lake build --wfail --offline` 通过，确证 B-2、B-3 既有基线见证无回归。

#### 清单 2：语义对齐与细节核查（含全部 NOTES 依据）
逐条对照 `formal_math/formalization.yaml`（B-1 至 B-5）、`formal_math/HISTORY.md`、票 #2626 与起草报告 `REPORT.md`，全部 11 条定理均未偷换目标或使用不同输入冒充同输入。下列细节记录为 `NOTES`（均不构成 `BLOCK`）：
1. **`Fm80Decomp.lean`（B-4）**：
   - 使用的块规则为 `carryNineRule { CarryNineParams.default with timing := .seeded }`（三段成核对照档），而非默认单段脱核档 `CarryNineParams.default`（在 `.coreBroken` 下未脱核的 `[0, 3)` 不可成块）。两座塔共用同一主干规则，且合并塔在同规则下满足 `IsLocalCanonical = true`，足以确立「同走势同规则下不同合法分解给出相反三卖判定」。
   - 文档串提到「原始切点 15 在两塔的层内下标各为 5、3」，经实测 `splitTower` 的 `top.raw = [0, 3, 6, 9, 12, 15]`、`mergedTower` 的 `top.raw = [0, 9, 12, 15]` 确与该说法一致，但定理陈述本身只断言 `sellAtRaw ... 15` 而不显式断言下标 `5`、`3`。
2. **`Fm80Base.lean`（B-5）**：
   - 本见证对比的是主干 `Chan/Defs/Base/Instance.lean` 中的四个适配器（`segmentBase`、`fractalDirectBase`、`klineOverlapBase`、`tickBase`）。起草报告已明确限定不将 `klineOverlapBase`（先做包含合并再跑 `priceRuns`）等同于 `017:40` 原始三根 K 线直接求交，也不将 `tickBase`（对成交跑 `priceRuns`）等同于 `035:16` 连续三笔同价成交字面判据。
   - 6 根 K 线上 `segmentBase` 输出空表（长度不足以形成三笔线段），因此它与其余三者的区分是「无首核 (`none`) 对有首核 (`some _`)」，其余三者首核为三个互不相同的非空区间 `[4, 9]`、`[2, 9]`、`[0, 1]`。
3. **`Fm80Centers.lean`（附录 1、2）**：
   - 附录 1 的 `fullHullVsZ`：由于对任意中枢均有 `z.zZone.core = z.zone.core` 且 `z.zZone.hull ⊆ z.zone.hull`，`relPos z.zone next.zone` 与 `relPos z.zZone next.zZone` 在数学上不可能出现涨跌方向相反，唯一可能的对立分类即「扩展 vs 趋势分离」（此处为 `.expansionDown` 对 `.separatedDown`）。
   - 附录 2 的 `directionVsParity`：经实测，上层 3 段区间依次为 `[0, 20]`、`[0, 20]`、`[10, 15]`，故方向筛选 `[0, 4, 8]` 与奇偶筛选 `[0, 8]` 的结果区间凸包同为 `[0, 20]`。本定理严格证成了「所选 Z 段集合不同」，但尚未在本样本上拉出两条筛选的外缘凸包数值差。
4. **`Fm80UpperScan.lean`（附录 3）**：
   - `tower` 在 `.seeded` 规则下满足 `ValidDecomp tower = true`，经实测 `IsLocalCanonical tower = false`（即合法塔而非局部规范塔），仍满足附录第 3 项「上级层非候选位置旧扫描器与 `thirdAt` 不一致」的要求。
5. **`Fm80FixedExpansion.lean`（附录 4）**：
   - `upCore` 定义为 `t.stages?.any fun (_, top) => (firstSeedFrom top.items 0).isSome`，未要求 `levels ≠ []`；若传入空塔（`t.cuts = []`），`top` 会退化为底层 `Stage.bottom s` 而非上层。不过在两份具体见证与 `refuteFixedCutEquivalence` 的证明中，所实例化的 `nineTower` 与 `sevenTower` 均经实测 `cuts.length = 1`（确实是 1 层塔的上层），故未借空塔取巧；如日后提升为受锁 `decl` 命题，应在 `upCore` 中显式要求 `levels ≠ []`。
   - `fixedWindowsSeparate` 中正向反例 `nineTower` 采用 `seeded`（`IsLocalCanonical = false`），反向反例 `sevenTower` 采用 `ordinary`（`IsLocalCanonical = true`）；两项各自固定合法分解不重分，且实测 `sevenTower` 在 `seeded` 下同样 `ValidDecomp = true`。
   - `waveWindow` 复用了主干 `earlyTimingPullback`（`CarryNine.lean:121`）的 `departureIndex? .up ys <|> departureIndex? .down ys` 写法（同时去除了九段封顶限制），在 `nineFeed` 上所有段均为 `[0, 1]`（任意两枢核心均重合，不依赖离开检法），在 `sevenFeed` 上 `depUp = none`、`depDn = some 3` 并同时验证了主干 `earlyTimingPullback = true` 与两枢 `zZone.hull` 闭交。

#### 清单 3：输入构造与合法性检查
- 全量核查 7 个文件的输入来源：无任何自由布尔、自由数值或 #2598 第 3 项点名的手填中间记录（如 `DivergenceObs`、`NestLevelRecord` 等）。
- 经主干基底适配器从行情/K 线算出：
  - `Fm80LevelRules.lean`、`Fm80LevelLiteral.lean`、`Fm80Decomp.lean`、`Fm80Centers.lean`（`fullHullVsZ`）、`Fm80FixedExpansion.lean` 均由点价列经 `klineOverlapBase` 生成 `AltSeq Int`。
  - `Fm80Base.lean` 由 24 笔带严格递增时间戳证明的 `Tick` 经 `hullInterval` 聚合成 6 根 `Bar`，分别送入主干四个基底适配器。
- 手构段表与塔的合法性核查：
  - `Fm80Centers.lean`（`gapBase`、`gapTower`）：手构 12 段交替段表 `AltSeq Int`（交替性由类型证成，7 至 8 与 10 至 11 处存在跳空，`AltSeq` 允许不共端），`gapTower` 在定理内证 `ValidDecomp gapTower = true`，另经实测 `IsLocalCanonical gapTower = true`。
  - `Fm80UpperScan.lean`（`lower`、`tower`）：手构 32 段交替段表 `AltSeq Int`（交替性由类型证成，四段块内首段与后三段留有前导缺口），`tower` 在定理内证 `ValidDecomp tower = true`（`IsLocalCanonical = false`）。
  - `Fm80Decomp.lean`（`splitTower`、`mergedTower`、`certifyTop`）：两塔在定理内均证 `ValidDecomp = true` 并给出 `IsLocalCanonical` 读数；`certifyTop` 作为主干 `Decomposition.ofTowerStage?` 的认证器参数，其 `StageLedger` 全部证明义务（`validMarks`、`legal`、`aligned`、`chronological`、`actual`、`respectsCuts`、`accounts`、`originBounded`）均经 Lean 内核校验，`price` 调用 `DirectedEndpoints.fromSeg`，`centers` 由主干 `firstSeedFrom`、`extRun`、`Center.window?` 算出。此外，`mergedTower` 塔顶仅 3 段（`[10,20]`、`[0,20]`、`[0,5]`），公共交为空，任何满足 `StageLedger.actual` 的账本在深度 1 均不可能登记中枢，因此合并塔的 `isThirdSell = false` 不依赖 `certifyTop` 的人工省略。
  - `Fm80FixedExpansion.lean`（`nineTower`、`sevenTower`）：两塔在定理内均证 `ValidDecomp = true`（`nineTower` 的 `IsLocalCanonical = false`，`sevenTower` 的 `IsLocalCanonical = true`）。

#### 清单 4：引文核对
- 对全部 7 个草稿文件扫描课行号格式（`[0-9]+:[0-9]+` 及 `第*课`），结果全部为 0 命中。
- 7 个文件均记为：**无引文**。
- 另对起草报告讨论到的第 20 课（`docs/chanlun/text/blog/020-第20课.md:44`）与第 54 课（`docs/chanlun/text/blog/054-第54课.md:20-58`）回核了仓内博文正本，确认报告所述两课内容、括弧分法及第 54 课末段内部结构说明均与博文正本一致。

#### 清单 5：模块分层与落点
对照基线门禁源码逐条核实（检查脚本见 `scripts/check_layering_and_names.py`，日志见 `logs/layering-and-names.log`）：
1. **角色路径白名单**：`formal_math/verification/precheck/precheck.py:36-37` 规定 `ROLES[b"audit"]` 允许修改 `Chan/Audit/Math/`、`Chan/Audit/Separation/`、`Chan/Audit/Cases/`、`ChanTest/`。7 个草稿文件全部落在 `Chan/Audit/Math/`（2 个）与 `Chan/Audit/Separation/`（5 个），全部合规。
2. **模块头与暴露规则**：`formal_math/verification/auditor/Auditor/Headers.lean:37-62` 要求首行 `module`、禁止 `prelude` / `meta import` / `import all`；`Auditor/Shape.lean:206-209` 规定暴露节为 `@[expose] public section`；`Shape.lean:173-178` 仅禁 `+native` 而允许 `+kernel`。全部 7 个文件均符合。`Fm80Centers.lean:33` 的 `gapSeg` 自动参数 `(h : lo ≤ hi := by decide)` 落入 `Auditor/EnvGates.lean:175-208` 的第 4 类豁免（自动参数战术载体）。
3. **导入方向与传递闭包**：`formal_math/verification/runner/run.py:2733-2775` 将 `Chan.Audit.Math.*` 与 `Chan.Audit.Separation.*` 均归入 `lane = "Chan.Audit"`（属于 `AUDIT_LANES`），允许导入 `FOUNDATION | PROOF_LANES | AUDIT_LANES`（含 `Chan.Defs`、`Chan.Proofs`、`Chan.Audit`、`Chan.Audit.Literal`），禁止导入 `ChanTest`、`ChanExplore`、`ChanChallenge`、`ChanDyn` 及整库 `Mathlib`。逐文件核查直接导入与完整传递闭包：
   - `Fm80LevelRules`：导入 `Chan.Defs.*` 与 `Chan.Audit.Literal.SignalsAndLevels`，直接与传递均无违规。
   - `Fm80LevelLiteral`：导入 `Chan.Audit.Separation.Fm80LevelRules`（同属 `AUDIT_LANES`），直接与传递均无违规。
   - `Fm80Decomp`、`Fm80Base`、`Fm80Centers`、`Fm80FixedExpansion`：仅导入 `Chan.Defs.*`，直接与传递均无违规。
   - `Fm80UpperScan`：导入 `Chan.Defs.Level.Canonical` 与 `Chan.Proofs.Fm10bExpandBranch`（属 `PROOF_LANES`），直接与传递均无违规。
4. **命名规范与重名检查**：7 个文件的模块名与 `namespace` 一一对应，文件头部、导入风格与同目录既有文件 `Chan/Audit/Math/LiteralRefutations.lean`、`Chan/Audit/Math/MainlinePenRefutations.lean`、`Chan/Audit/Separation/CenterChoice.lean` 一致。跨全仓基线与草稿间全部声明做全限定名冲突检测，0 处重名。

## 4. 对起草报告「不适用」「未决」与台账 `audit_status` 建议的核对

### 4.1 「不适用」与「未决」条目核对
- **性质上不适用**：起草报告未将任何一组或附录条目判为「性质上不适用」，与票 #2626 及 #2296 封闸审计 `46组.md` 一致。
- **未决（附录第 5 项：第 54 课的同图双分解）**：**理由成立**。经直接核对：
  1. `formal_math/sources/cases/fm60a/inventory/cases.jsonl` 中 `FM60A-026`、`FM60A-027`、`FM60A-028` 均标 `data_status = "仓内没有"`、`status = "依赖图片"`，文字仅给 `d1=g2`、`d2=g4` 两处等式，其余大小关系与 `d7g7` 内部三段（`054:54`）均未提供可核原始行情或逐段端点表；
  2. `docs/chanlun/text/blog/054-第54课.md:52,56` 两种括弧分法分别从 `d1`（略去单段 `g0d1`）和 `d2`（略去三段 `g0d1+d1g1+g1d2`）起算，直接作为全图塔会违反 `Chan/Defs/Level/Tower.lean:45` 的 `LevelTower.anchored`（零锚约束），而将 `g0d1` 单段作已完成块又违反 `Chan/Defs/Level/CarryNine.lean:147` 的至少三段约束（若改为 `searchLead` 并入首块则会改变首段凸包从而改写 5 分钟中枢区间）。因此判「未决」证据充分，不强行以像素估价充当原始输入是正确克制。

### 4.2 各组 `audit_status` 建议核对

| 组 | `formalization.yaml` 现值 / 目标值 | 起草报告建议 | 核对结论 | 依据 |
|---|---|---|---|---|
| B-1 | `None` / `已分离` | 入库后建议 `已分离`，主证据 `Fm80LevelRules.threeMainlineRules` | 够得上 | 主干三规则同折线分离（`threeMainlineRules`）及 `formalization.yaml` 点名的两条字面目标（`refuteLiteralLevelAgreement`、`literalThreeSeparate`）均已机检证成；入库登记建议同时列出字面否证与分离定理。 |
| B-2 | `已否证` / `已否证` | 维持 `已否证` | 够得上 | 基线 `Chan.Audit.Math.LiteralRefutations` 三条否证定理齐全且可编，核对无误。 |
| B-3 | `已否证` / `已否证` | 维持 `已否证` | 够得上 | 基线 `Chan.Audit.Math.LiteralRefutations.refute_b3_literalThirdDisjointFromOscillation` 已证成 `formalization.yaml` 点名目标，起草报告对其范围限定如实。 |
| B-4 | `None` / `已分离` | 一般分离入库后建议 `已分离`，与附录第 5 项分别登记 | 够得上 | `Fm80Decomp.sameRawThirdSellSeparates` 给出同走势、同规则下两座合法塔在同一原始切点 15 上的相反三卖判定，直接补齐 #2296 封闸审计 `30组状态差额.md` 指出的差额；与第 54 课历史判例分列登记合理。 |
| B-5 | `None` / `已分离` | 入库后建议 `已分离`，限于主干四个适配器 | 够得上（须保留范围限定） | `Fm80Base.firstCentersFromOneFeed` 从同源 24 笔成交与 6 根 K 线在四个主干适配器上产出两两不同的首核读数；须在台账修订段保留报告所写的适配器口径限定。 |

## 5. 观察

1. **既有回归入口校验**：起草报告「既有见证如何归档」一节逐项核对了 `ChanTest` 中的 7 个既有回归定理名称与作用，经本工位在基线 `ChanTest/` grep 核对，全名与行号均真实存在，其中 `w14_15_fractalDirect_and_klineOverlap`（`Closeout2321Regressions.lean:227`）确系此前清点笔误为 `w14_w15_base_builders` 之实名。
2. **可选加固建议（非阻断）**：
   - 若后续在入库前微调草稿，建议在 `Fm80FixedExpansion.upCore` 中增加非空塔判断（`!levels.isEmpty`），以免日后被引用或冻结时出现空塔退化读到底层的歧义；
   - `Fm80Centers.directionVsParity` 若将来需要同时分离外缘凸包数值，只需将中段上层段（或对应底层块 1）的价格区间拉出超过 `[0, 20]` 即可，无需改动现有架构。
   - 本报告中 `Fm80LevelRules` 与 `Fm80LevelLiteral` 已直接 `PASS`，其余 5 个文件均为 `PASS+NOTES`，无任何 `BLOCK`，满足后续按 `audit` 角色入库送审七步闸门的前置非作者核验条件。
