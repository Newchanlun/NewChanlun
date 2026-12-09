# FM-24（#2695）M9 走势类型陈述起草报告

## 一、环境、基线与产物摘要

* 任务票：`Newchanlun/NewChanlun#2695`（M9 `Chan.Defs.Level.TrendType`）
* 任务书：`pack/w4-stmts/briefs/DRAFT-FM-24.md`（提交 `bcd91a4876a79a6547525e3696e88068ac0fe766`），SHA-256 核对一致：`60e67c78ed307b1a63bf6fbc122794f655848ce393ec3cf53a49deea9f9bb0ef`
* 主干基线：`df15b54b2ff28dc41614e80c141cd0f662aa8b10`
* 工具链：`Lean (version 4.36.0, aarch64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`（按 `scripts/fm_env.sh` 解析，未另装工具链）
* 依赖挂载：`/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 以 `ro,relatime` 只读 bind 挂载至 OrbStack 临时克隆的 `formal_math/.lake/packages`，仅编译所用到的 `Chan.Defs.Level.TrendType`、`Chan.Defs.Level.CarryNine`、`Chan.Defs.Alt.Zigzag`、`Chan.Audit.Math.LiteralRefutations`，未写入金源，未重编 Mathlib。
* 两份交付文件 SHA-256：
  * `Fm24Stmts.lean`：`9a623006ce01a82e9e1c336a449df33593799b069044b2f3e8338da8d6006a73`（命名空间 `Chan.Proofs.TrendTypeBasics`，5 个辅助定义，25 条目标定理）
  * `Fm24Witnesses.lean`：`8667e7da06962026ea25c4029c898526286203cba37ba51782d111ec835582e2`（命名空间 `ChanTest.TrendTypeWitnesses`，17 条内核见证定理，零 `sorry`）

### 磁盘状态预检（`df -h`）

宿主机 macOS 关键卷：
* `/System/Volumes/Data`：总 926Gi，已用 824Gi，可用 57Gi（94%）
* `/Volumes/AgentStorage`：总 931Gi，已用 909Gi，可用 22Gi（98%）
* `/Users/silencehan/OrbStack`：总 112Gi，已用 58Gi，可用 54Gi（52%）

OrbStack Linux 关键卷：
* `/`（`/dev/vdb1`）：总 112G，已用 59G，可用 54G（52%）
* `/tmp`（`tmpfs`）：总 13G，已用 144K，可用 13G（1%）

## 二、逐项对照主干表

对票 #2695「待证清单」全部 7 项（多句项拆分）在基线 `df15b54b2ff28dc41614e80c141cd0f662aa8b10` 上按陈述本身逐条检索核对。

| 票面项 | 子项内容 | 主干状态 | 主干已有相关声明（全限定名、文件与行号）及覆盖差异 | 本次起草处理 |
|---|---|---|---|---|
| 1 | `classifyTrend` 有值的充要条件（含无值条件：零中枢、相触或重叠、方向混杂；不检查成核方向） | 缺 | 仅在 `Chan/Proofs/DirectionReadersReachability.lean`、`SecondPointCandidatesRules.lean` 内部展开计算，无公开一般定理；`ChanTest.CarryNineWitnesses.standardUp_example_not_upgrade_and_uptrend`（`formal_math/ChanTest/CarryNineWitnesses.lean:137`）仅为单条 7 段具体判例 | 起草 7 条一般定理（`classifyTrend_eq_consolidation_iff` 等）与 4 条具体见证（含全向下成核仍判上涨、相触判无值、混杂判无值） |
| 2 | 有值时三类互斥（及 M9 卡片「每个完成块恰属一类」） | 缺 | 全仓无公开定理；卡片字面无前提版「每个完成块恰属一类」在现行 `Finished` 上不成立（允许 `classifyTrend b = none`） | 起草 3 条一般定理（三几何条件两两互斥、有值时唯一分类与三分），并在见证中以零中枢完成块反驳字面无前提版 |
| 3 | 趋势至少五段（先定「段」指哪一层段及是否含 a、c） | 缺 | 全仓无 `Finished` 趋势跨度下界定理；`Chan.Proofs.DirectionReadersStructure.min_base_len_block_three`（`formal_math/Chan/Proofs/DirectionReadersStructure.lean:1147`）仅证块宽至少 3，不涉及趋势 | 明确「段」指 `Finished xs` 的本层输入段 `xs`（不含强制 a、c）。实算与推演给出更强紧界：一般段列（含 `AltSeq`）趋势跨度至少 6，共端交替 `Zigzag` 至少 7，形成前景 `TrendFormingProspect` 观测切点至少 `z.start + 6`。起草 3 条一般定理与 3 条紧性见证 |
| 4 | 对偶把上涨与下跌互换 | 缺（仅有两处私有引理） | `Chan.Proofs.DirectionReadersStructure.classifyTrend_dual`（`formal_math/Chan/Proofs/DirectionReadersStructure.lean:309`）与 `Chan.Proofs.SecondPointCandidatesMirror.classifyTrend_dual`（`formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean:126`）均为 `private theorem`，未对外公开，且缺 `finishedDual` 构造与 `TrendFormingProspect` 对偶定理 | 构造无 `sorry` 辅助定义 `finishedDual`，起草 6 条公开对偶定理（含 `TrendKind.dual` 对合、任意对偶中枢表、`finishedDual` 与 `TrendFormingProspect`）及 1 条具体对偶见证 |
| 5 | B-23 无限命题的否证证书入库 | 已有（审计字面层已覆盖，引用不重写） | `Chan.Audit.Math.LiteralRefutations.refute_b23_unconditionalHigherCenterWithoutLivenessLiteral`（`formal_math/Chan/Audit/Math/LiteralRefutations.lean:239-259`），已在 #2629 对账确认 `audit_status: 已否证`，本次核验 `#print axioms` 仅含 `[propext, Classical.choice, Quot.sound]`。差异：该证书作用于审计字面类型 `Chan.Audit.Literal.CompletedWave`/`B23CenterWitness`/`B23Connector`，未接入主干 `Finished`/`LevelTower`/`InfPath`（主干尚未定义无限完成块流）；台账 `formal_math/formalization.yaml:1435` 的 `delivery_state` 仍为 `待证反例陈述`，待收尾 `decl` 批统一处理 | 直接引用主干已有定理，不重写 |
| 6a-1 | M9 卡片：分解定理一（存在性） | 缺（主干仅有塔切点存在性，未绑定 `Finished` 分类） | `Chan.Proofs.LivenessBasics.decompExistsSpec_all_rules`（`formal_math/Chan/Proofs/LivenessBasics.lean:230`）与 `Chan.Proofs.CanonicalTower.localCanonical_exists_unique`（`formal_math/Chan/Proofs/CanonicalTowerBase.lean:471`）及 `CanonicalTowerExistence.lean` 仅证 `LevelTower` 切点存在唯一，不带每块 `Finished` 中枢账本，也不保证每块 `classifyTrend` 有值（如无可成核三段时无有值块） | 起草有限段列上的充要存在性定理 `finished_decomp_exists_iff`（存在覆盖 `[0, xs.length)` 且每块有分类的相邻完成块链，当且仅当存在至少一处 `CanSeedCenter`）及正反见证；与特定 `BlockRule` 塔自动对齐的版本记为形状未定 |
| 6a-2 | M9 卡片：分解定理二（任一完成走势类型至少三段） | 缺 | 全仓无针对 `Finished` 与 `classifyTrend` 的至少三段定理（`CanonicalTowerBase.lean:225` 的 `min3_of_laws` 仅针对满足接口律的 `BlockRule`） | 起草 `classifyTrend_isSome_imp_len_ge_three`（有分类的完成块跨度至少 3 段）及 3 段紧性见证 |
| 6b | M9 卡片：交替性（一个走势类型完成后必有同级别的下一个，且类型交替） | 形状未定（附有限后继可成核条件版） | 全仓无无限完成块流或同级别后继算子定义；`Chan.Defs.Limits.BoundedTerminationSpec`（`formal_math/Chan/Defs/Limits/Liveness.lean:65`）为抽象谓词接口，未与 `Finished`/`classifyTrend` 绑定 | 完整版登记为形状未定（详见第五节）；同时在现行有限声明上起草有限后继可成核条件下的存在性定理 `next_classified_block_exists_of_canSeed` 及前提实例，并在第 7 项对两类无前提加强版给出反例 |
| 6c | M9 卡片：加上「第三个与第一个重叠」的前提后才有至少大一级别的中枢 | 缺（主干仅有抽象区间 Helly 引理） | `Chan.Proofs.OrderIntervals.overlapsList_iff_pairwise_overlaps`（`formal_math/Chan/Proofs/OrderIntervals.lean:252`）仅对一般 `Bar P` 列表陈述，未落到 `Seg`、`Finished`、`BlockRule.coarsen` 与 `Center.window?` 高一级成核 | 起草一般相邻重叠三段版 `three_segs_canSeed_iff_of_adjacent_overlaps` 与 `Zigzag` 三连续完成块粗化版 `three_consecutive_blocks_higher_center_iff_of_zigzag`，配 1 条正例见证与 2 条去前提反例见证 |
| 7a | M9 卡片反例与审计：核不交而波动区间相交的块不是趋势 | 缺（主干仅有反口径对比判例） | `Chan.Proofs.OrderIntervals.relPos_expansion_imp_hulls_overlap`（`formal_math/Chan/Proofs/OrderIntervals.lean:440`）仅针对抽象 `CoreHull`；`ChanTest.CarryNineWitnesses.standardUp_example_not_upgrade_and_uptrend`（`formal_math/ChanTest/CarryNineWitnesses.lean:137`）与 `Chan.Proofs.CarryNineBasics.standardUp_zZone_separated_and_default_ordinary`（`formal_math/Chan/Proofs/CarryNineBasics.lean:1724`）展示了全覆盖包络 `zone.hull` 相交而教义外缘 `zZone.hull` 分离时仍为上涨趋势，提示本项「波动区间」须取 `zZone.hull` | 起草一般定理 `classifyTrend_eq_none_of_adjacent_expandsWith` 与具体见证 `wit_core_disjoint_zZone_overlap_not_trend`（`relPos z1.zZone z2.zZone = .expansionUp`、`expandsWith = true`、`classifyTrend = none`） |
| 7b | M9 卡片反例与审计：交替性无前提加强版的反例 | 缺 | 全仓无以 `Finished` 与 `classifyTrend` 写出的交替性无前提加强版反例 | 起草 2 条具体反例见证：`wit_alternation_no_successor_counterexample`（有未分残余段但无下一个有分类完成块）与 `wit_alternation_same_kind_adjacent_blocks`（首尾相接的盘整接盘整，以及 15 段无缺口 `Zigzag` 上首尾相接的上涨接上涨） |

## 三、写前实算与穷举结果

所有实算脚本与日志均保留于任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm24/`：
* Python 小模型穷举与随机检验脚本：`probe_small_models.py`（日志 `probe_small_models.log`）
* Lean `#eval` 与 B-23 `#print axioms` 探针：`probe_lean.lean`（日志 `probe_lean.log`）

实算核心结论：
1. **项 1、2、4 核对**：在手构边界段列与 400 组随机段列生成的 856 个合法 `Finished` 块（含 338 个 `none`、503 个 `consolidation`、7 个 `uptrend`、8 个 `downtrend`）上，`classifyTrend` 各分支充要条件、三几何条件两两互斥、一般跨度下界（有值至少 3 段、趋势至少 6 段）、对偶变换后合法性与 `classifyTrend` 等变性全部 0 反例。同时检出全向下成核却判 `uptrend`、外缘恰相触判 `none`、三枢方向混杂判 `none`、核不交而教义外缘相交判 `none` 四类具体见证。
2. **项 3 精确穷举**：在价位域 `{0, 1, 2, 3, 4}` 上对全部严格交替共端 `Zigzag` 折线穷举长度 `n = 1..6`：
   * `n = 1`（20 条）：趋势块 0 个
   * `n = 2`（60 条）：趋势块 0 个
   * `n = 3`（170 条）：趋势块 0 个
   * `n = 4`（492 条）：趋势块 0 个
   * `n = 5`（1414 条）：趋势块 0 个
   * `n = 6`（4074 条）：趋势块 0 个
   * `n = 7`：折线 `[3, 0, 2, 1, 6, 4, 5, 4]` 上出现 2 个 `uptrend` 块（`[(0, 3), (4, 7)]` 与 `[(0, 4), (4, 7)]`）；带独立连接段折线 `[2, 0, 1, 0, 5, 3, 4, 3]` 上同样出现 2 个 `uptrend` 块。
   * 形成中趋势前瞻 `TrendFormingProspect`：6 段 `Zigzag` 折线 `[10, 6, 9, 7, 15, 11, 18]` 与首枢 `[0, 4)` 在 `atCut = 5` 为 `false`，在 `atCut = 6` 为 `true`，且对偶后 `.down` 在 `atCut = 6` 为 `true`。
3. **项 6 核对**：
   * 分解定理一贪心构造在 1000 组随机段列（789 组含可成核三段、211 组无可成核三段）上 100% 吻合充要条件。
   * 三区间全穷举（价位 `0..4`，3375 组）：在 `overlaps b1 b2 ∧ overlaps b2 b3` 条件下，三者公共交非空与 `overlaps b1 b3` 等价，0 反例；检出去相邻重叠反例 `([0,0], [1,1], [0,0])` 与去第一第三重叠反例 `([0,0], [0,1], [1,1])`。
4. **项 5 B-23 核对**：Lean 4.36.0 直接校验 `Chan.Audit.Math.LiteralRefutations.refute_b23_unconditionalHigherCenterWithoutLivenessLiteral` 类型为 `¬Chan.Audit.Literal.b23_unconditionalHigherCenterWithoutLivenessLiteral`，依赖公理仅 `[propext, Classical.choice, Quot.sound]`。

## 四、新陈述与具体见证清单

### 4.1 `Fm24Stmts.lean`（命名空间 `Chan.Proofs.TrendTypeBasics`）

辅助定义（全部无 `sorry`）：
1. `IsConsolidation {xs : List (Seg P)} (b : Finished xs) : Prop`
2. `IsUptrend {xs : List (Seg P)} (b : Finished xs) : Prop`
3. `IsDowntrend {xs : List (Seg P)} (b : Finished xs) : Prop`
4. `finishedDual {xs : List (Seg P)} (b : Finished xs) : Finished (xs.map dualSeg)`
5. `IsClassifiedChain (xs : List (Seg P)) (blocks : List (Finished xs)) : Prop`

25 条一般陈述（均通过 `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.unusedVariables=true` 类型检查，零错误，与主干公开声明零重名；全部 13 条带前提陈述均经 `verify_axioms_and_premises.sh` 核验前提可满足）：

| 序号 | 票面项 | 定理名与完整签名 | 写前实算依据与前提实例 |
|---|---|---|---|
| 1 | 1 | `classifyTrend_eq_consolidation_iff {xs : List (Seg P)} (b : Finished xs) : classifyTrend b = some .consolidation ↔ IsConsolidation b` | 856 块实算 0 反例（无额外前提） |
| 2 | 1 | `classifyTrend_eq_uptrend_iff {xs : List (Seg P)} (b : Finished xs) : classifyTrend b = some .uptrend ↔ IsUptrend b` | 856 块实算 0 反例（无额外前提） |
| 3 | 1 | `classifyTrend_eq_downtrend_iff {xs : List (Seg P)} (b : Finished xs) : classifyTrend b = some .downtrend ↔ IsDowntrend b` | 856 块实算 0 反例（无额外前提） |
| 4 | 1 | `classifyTrend_isSome_iff {xs : List (Seg P)} (b : Finished xs) : (classifyTrend b).isSome = true ↔ IsConsolidation b ∨ IsUptrend b ∨ IsDowntrend b` | 856 块实算 0 反例（无额外前提） |
| 5 | 1 | `classifyTrend_eq_none_iff {xs : List (Seg P)} (b : Finished xs) : classifyTrend b = none ↔ b.centers = [] ∨ (2 ≤ b.centers.length ∧ ¬ b.centers.IsChain (fun a c => gapUp a.zZone.hull c.zZone.hull) ∧ ¬ b.centers.IsChain (fun a c => gapDown a.zZone.hull c.zZone.hull))` | 856 块实算 0 反例（无额外前提） |
| 6 | 1 | `classifyTrend_eq_none_of_adjacent_overlaps {xs : List (Seg P)} (b : Finished xs) {z1 z2 : Center P} (hmem : (z1, z2) ∈ b.centers.zip b.centers.tail) (hov : overlaps z1.zZone.hull z2.zZone.hull) : classifyTrend b = none` | 实算 0 反例；前提实例 `finTouchHull6` |
| 7 | 1 | `classifyTrend_eq_none_of_mixed_direction {xs : List (Seg P)} (b : Finished xs) {u1 u2 d1 d2 : Center P} (huMem : (u1, u2) ∈ b.centers.zip b.centers.tail) (hdMem : (d1, d2) ∈ b.centers.zip b.centers.tail) (hup : gapUp u1.zZone.hull u2.zZone.hull) (hdn : gapDown d1.zZone.hull d2.zZone.hull) : classifyTrend b = none` | 实算 0 反例；前提实例 `finMixed9` |
| 8 | 2 | `trendKind_clauses_pairwise_disjoint {xs : List (Seg P)} (b : Finished xs) : ¬ (IsConsolidation b ∧ IsUptrend b) ∧ ¬ (IsConsolidation b ∧ IsDowntrend b) ∧ ¬ (IsUptrend b ∧ IsDowntrend b)` | 856 块实算 0 反例（无额外前提） |
| 9 | 2 | `classifyTrend_existsUnique_of_isSome {xs : List (Seg P)} (b : Finished xs) (h : (classifyTrend b).isSome = true) : ∃! k : TrendKind, classifyTrend b = some k` | 856 块实算 0 反例；前提实例 `finConsol3` |
| 10 | 2 | `classifyTrend_trichotomy_of_isSome {xs : List (Seg P)} (b : Finished xs) (h : (classifyTrend b).isSome = true) : (classifyTrend b = some .consolidation ∧ classifyTrend b ≠ some .uptrend ∧ classifyTrend b ≠ some .downtrend) ∨ (classifyTrend b = some .uptrend ∧ classifyTrend b ≠ some .consolidation ∧ classifyTrend b ≠ some .downtrend) ∨ (classifyTrend b = some .downtrend ∧ classifyTrend b ≠ some .consolidation ∧ classifyTrend b ≠ some .uptrend)` | 856 块实算 0 反例；前提实例 `finAltUp6` |
| 11 | 3 | `trend_len_ge_six {xs : List (Seg P)} (b : Finished xs) (h : classifyTrend b = some .uptrend ∨ classifyTrend b = some .downtrend) : 6 ≤ b.stop - b.first` | 856 块实算 0 反例；紧性前提实例 `finAltUp6` |
| 12 | 3 | `trend_len_ge_seven_of_zigzag (z : Zigzag P) (b : Finished z.toAltSeq.items) (h : classifyTrend b = some .uptrend ∨ classifyTrend b = some .downtrend) : 7 ≤ b.stop - b.first` | `Zigzag` 长度 1..6 共 6230 条全穷举 0 趋势；紧性前提实例 `finZigzagUp7WithGapSeg` |
| 13 | 3 | `trendFormingProspect_atCut_ge_six {xs : List (Seg P)} {z : Center P} {d : Dir} {atCut : Nat} (h : TrendFormingProspect xs [z] d atCut = true) : z.start + 6 ≤ atCut ∧ atCut ≤ xs.length` | 实算 6 段紧性成立、5 段失败；前提实例 `prospect6` |
| 14 | 4 | `trendKind_dual_dual (k : TrendKind) : k.dual.dual = k` | 三枚举值穷举成立（无额外前提） |
| 15 | 4 | `classifyTrend_dual_of_centers {xs : List (Seg P)} {xs' : List (Seg (OrderDual P))} (b : Finished xs) (b' : Finished xs') (hcs : b'.centers = b.centers.map Center.dual) : classifyTrend b' = (classifyTrend b).map TrendKind.dual` | 856 块对偶实算 0 反例；前提实例 `finAltUp6` 与 `finAltUp6Dual` |
| 16 | 4 | `classifyTrend_finishedDual {xs : List (Seg P)} (b : Finished xs) : classifyTrend (finishedDual b) = (classifyTrend b).map TrendKind.dual` | 856 块对偶实算 0 反例（无额外前提） |
| 17 | 4 | `classifyTrend_finishedDual_uptrend_iff {xs : List (Seg P)} (b : Finished xs) : classifyTrend (finishedDual b) = some .uptrend ↔ classifyTrend b = some .downtrend` | 856 块对偶实算 0 反例（无额外前提） |
| 18 | 4 | `classifyTrend_finishedDual_downtrend_iff {xs : List (Seg P)} (b : Finished xs) : classifyTrend (finishedDual b) = some .downtrend ↔ classifyTrend b = some .uptrend` | 856 块对偶实算 0 反例（无额外前提） |
| 19 | 4 | `trendFormingProspect_dual (xs : List (Seg P)) (centers : List (Center P)) (d : Dir) (atCut : Nat) : TrendFormingProspect (xs.map dualSeg) (centers.map Center.dual) d.flip atCut = TrendFormingProspect xs centers d atCut` | Lean `#eval` 与 Python 实算吻合（无额外前提） |
| 20 | 6a-1 | `finished_decomp_exists_iff (xs : List (Seg P)) : (∃ blocks : List (Finished xs), IsClassifiedChain xs blocks) ↔ ∃ i, CanSeedCenter xs i = true` | 1000 组随机段列贪心验证 0 反例（无额外前提） |
| 21 | 6a-2 | `classifyTrend_isSome_imp_len_ge_three {xs : List (Seg P)} (b : Finished xs) (h : (classifyTrend b).isSome = true) : 3 ≤ b.stop - b.first` | 856 块实算 0 反例；紧性前提实例 `finConsol3` |
| 22 | 6b | `next_classified_block_exists_of_canSeed {xs : List (Seg P)} (b : Finished xs) (h : ∃ i, b.stop ≤ i ∧ CanSeedCenter xs i = true) : ∃ b' : Finished xs, b'.first = b.stop ∧ (classifyTrend b').isSome = true` | 贪心首核构造实算成立；前提实例 `finTC6First` |
| 23 | 6c | `three_segs_canSeed_iff_of_adjacent_overlaps (s1 s2 s3 : Seg P) (h12 : overlaps s1.range s2.range) (h23 : overlaps s2.range s3.range) : CanSeedCenter [s1, s2, s3] 0 = true ↔ overlaps s1.range s3.range` | 3375 组全穷举 0 反例；前提实例 `znoB1/B2/B3` 粗化三段 |
| 24 | 6c | `three_consecutive_blocks_higher_center_iff_of_zigzag (z : Zigzag P) (dir : CoarseDirPolicy) (b1 b2 b3 : Finished z.toAltSeq.items) (h12 : b1.stop = b2.first) (h23 : b2.stop = b3.first) {s1 s2 s3 : Seg P} (hs1 : BlockRule.coarsen z.toAltSeq.items b1.first b1.stop dir = some s1) (hs2 : BlockRule.coarsen z.toAltSeq.items b2.first b2.stop dir = some s2) (hs3 : BlockRule.coarsen z.toAltSeq.items b3.first b3.stop dir = some s3) : (Center.window? [s1, s2, s3] 0 3).isSome = true ↔ overlaps s1.range s3.range` | 3375 组全穷举 0 反例；前提实例 `zzNineOverlap` 三盘整块 |
| 25 | 7a | `classifyTrend_eq_none_of_adjacent_expandsWith {xs : List (Seg P)} (b : Finished xs) {z1 z2 : Center P} (hmem : (z1, z2) ∈ b.centers.zip b.centers.tail) (hexp : expandsWith z1 z2 = true) : classifyTrend b = none` | 856 块实算 0 反例；前提实例 `finCoreDisjointZZoneOverlap6` |

### 4.2 `Fm24Witnesses.lean`（命名空间 `ChanTest.TrendTypeWitnesses`）

17 条具体见证定理均在 Lean 4.36.0 内核通过验证，零 `sorry`，零 `native_decide`，`#print axioms` 全部仅含 `[propext]` 或 `[propext, Quot.sound]`：

| 序号 | 票面项 | 定理名 | 角色与内容 |
|---|---|---|---|
| 1 | 1、2 | `wit_zero_center_classify_none` | 2 段与 3 段无重叠零中枢完成块均得 `none`，反驳无前提「每个完成块恰属一类」 |
| 2 | 1 | `wit_touching_zZone_classify_none` | 两枢教义外缘在价位 2 恰相触，得 `none` |
| 3 | 1 | `wit_mixed_direction_classify_none` | 三枢前对 `gapUp`、后对 `gapDown` 方向混杂，得 `none` |
| 4 | 1 | `wit_all_down_seed_still_uptrend` | 6 段方向全为 `.down` 仍判 `some .uptrend`，验证 `classifyTrend` 不检查成核三段方向 |
| 5 | 3 | `wit_altSeq_six_segs_uptrend_tight` | 6 段严格交替 `AltSeq` 可达 `some .uptrend`（一般下界 6 紧性见证） |
| 6 | 3 | `wit_zigzag_seven_segs_uptrend_tight` | 7 段无缺口 `Zigzag` 可达 `some .uptrend`（`Zigzag` 下界 7 紧性见证，含双划分） |
| 7 | 3 | `wit_trendFormingProspect_six_segs_tight` | 6 段 `Zigzag` 上 `TrendFormingProspect` 在切点 5 为 `false`、切点 6 为 `true`（再少一步不行） |
| 8 | 4 | `wit_dual_swaps_uptrend_downtrend_and_keeps_consolidation` | 盘整、上涨、下跌三具体完成块与形成前景的对偶取值核验 |
| 9 | 6a-1、6a-2 | `wit_decomp_three_segs_consolidation_tight` | 3 段单枢盘整完成块跨度为 3，见证分解定理二下界 3 紧性与分解定理一正例 |
| 10 | 6a-1 | `wit_no_seed_no_classified_block` | 3 段无重叠段列处处 `CanSeedCenter = false` 且全段完成块分类为 `none` |
| 11 | 6b | `wit_next_block_exists_instance` | 6 段段列上首块后可成核并存在紧接有分类完成块的前件实例 |
| 12 | 6c | `wit_three_blocks_zigzag_overlap_gives_higher_center` | 9 段 `Zigzag` 三连续盘整块第三块与第一块粗化值域重叠，成高一级中枢 |
| 13 | 6c | `wit_three_blocks_zigzag_disjoint_no_higher_center` | 9 段 `Zigzag` 三连续盘整块相邻重叠但第三块与第一块分离，不成高一级中枢（去重叠前提反例） |
| 14 | 6c | `wit_three_segs_overlap13_without_adjacent_no_higher_center` | 三段 `[0,0]`、`[1,1]`、`[0,0]` 第一与第三重叠但不相邻重叠，不成核（去相邻重叠前提反例） |
| 15 | 7a | `wit_core_disjoint_zZone_overlap_not_trend` | 6 段两枢块核不交而教义外缘相交（`relPos = .expansionUp`、`expandsWith = true`），`classifyTrend = none` |
| 16 | 7b | `wit_alternation_no_successor_counterexample` | 5 段段列前 3 段为盘整完成块，后有 2 段残余但不存在起于 3 的下一有分类完成块 |
| 17 | 7b | `wit_alternation_same_kind_adjacent_blocks` | 6 段盘整接盘整，以及 15 段无缺口 `Zigzag` 上涨接上涨，否定现行 `Finished` 上「相邻完成块类别必不同」 |

## 五、形状未定的项及所缺内容

1. **项 6b（完整版交替性：一个走势类型完成后必有同级别的下一个，且完成即转化为不同类型）**：
   * 现行受锁声明仅提供了有界有限段列上的静态 `Finished xs` 与 `classifyTrend`。缺失以下三项定义，无法写出完整无条件交替性陈述：
     1. 无限价格路径 `InfPath P` 上按同级别演化的完成块流或后继完成块算子（连接 `InfPath`、`LevelTower` 与 `Finished` 序列的受锁接口）；
     2. 针对具体 `BlockRule` 的后继成块活性前提（保证完成块之后必在有限步内闭合下一个同级完成块，而不停在残余尾部或无止境中枢延伸，现行 `BoundedTerminationSpec` 为抽象谓词未绑定 `Finished`）；
     3. 极大完成块或转折截断规则（排除把同一段连续上涨人为拆成两个相邻 `.uptrend` 块，并区分允许盘整接盘整的 `sameLevelRule` 与禁止同类相接的非同级别分解口径）。
   * 现行有限声明上可确定的部分已拆出：正向有限后继可成核条件版写入 `Fm24Stmts.lean`（`next_classified_block_exists_of_canSeed`），两类无前提加强版的反例已作为内核见证写入 `Fm24Witnesses.lean`（项 7b）。
2. **项 6a-1 的深层规则绑定版（给定具体 `BlockRule` 产出的 `LevelTower` 各块均可自动赋予 `Finished` 且 `classifyTrend` 有值）**：
   * 现行 `LevelTower` 与 `ValidDecomp` 只产出各层切点链 `CutChain`，不自带 `StageLedger` 中的每块 `Finished` 中枢账本，且对 `carryNineRule` 的途径二升级块（两枢外缘相交），若把整块作为单个 `Finished` 传入 `classifyTrend` 会得到 `none` 而非三种分类之一。因此本票仅在纯 `Finished` 层面给出有限段列的充要存在性定理 `finished_decomp_exists_iff`，不强行把 `LevelTower` 切点与 `classifyTrend` 有值绑定。
3. **项 5（B-23 接入主干受锁类型的无限轨迹版本）**：
   * B-23 审计字面层否证已完整入库，无需重写。若未来需要在主干受锁 `Chan.Defs` 类型（`InfPath`、`LevelTower`、`Finished`）上重述同一无限否证，缺上述同款「无限走势上的同级完成块流与高一级中枢事件」受锁接口。

## 六、观察

1. **项 3「趋势至少五段」的实际下界比票面预期更强**：在现行 `Finished` 定义中，`ordered` 要求同块内相邻中枢时间不交（`z1.stop ≤ z2.start`），每个中枢 `cover` 至少 3 段，故任意完成趋势至少包含 6 个本层输入段（在允许中枢间缺口的 `AltSeq` 上 6 段紧致）；若要求底层为交替共端无缺口的 `Zigzag`，6 段因 `z1` 末段必属 `z1.zSegs` 且与 `z2.a` 共端导致两教义外缘重叠，精确下界为 7 段（紧致，且 7 段上有独立连接段与首枢延伸两种合法划分）。即便是形成中趋势前瞻 `TrendFormingProspect`，因离开段至少在 `z.start + 3`、回试段在 `k + 1`、且顺向新高推进段在 `follow = xs.extract (k + 2) atCut` 中至少占 1 段，其观测切点下界也是 `z.start + 6`（5 段失败，6 段可达）。所有三种口径都蕴含「至少 5 段」，但把定理直接写成精确紧界（6 与 7）更忠实于定义并避免了弱陈述。
2. **项 2 卡片字面「每个完成块恰属一类」需要限定「有值时」**：现行 `Finished` 明确允许零中枢、外缘相触/重叠、三枢方向混杂，此时 `classifyTrend` 返回 `none`，不属三类之一。把正向定理限定在 `(classifyTrend b).isSome = true` 上，并用具体见证反驳字面无前提版，可避免反例先行阶段被打回。
3. **项 7a 口径差须盯紧 `zZone.hull` 与 `zone.hull`**：主干 `CarryNineBasics.standardUp_zZone_separated_and_default_ordinary` 与 `CarryNineWitnesses.standardUp_example_not_upgrade_and_uptrend` 已证明，在首段向下的 7 段上涨折线上，两枢核不交、全覆盖包络 `zone.hull` 相交（`relPos z1.zone z2.zone = .expansionUp`），但教义外缘 `zZone.hull` 严格分离（`.separatedUp`），故 `classifyTrend` 仍返回 `some .uptrend`。因此「核不交而波动区间相交不是趋势」中的波动区间必须写成教义外缘 `zZone.hull`（即 `expandsWith z1 z2 = true`），绝不能误写成 `zone.hull`。
4. **主干重复私有引理**：`DirectionReadersStructure.lean:309` 与 `SecondPointCandidatesMirror.lean:126` 各自保留了一份几乎逐字相同的 `private theorem classifyTrend_dual`。本票把 `classifyTrend_dual_of_centers` 与 `classifyTrend_finishedDual` 升格为 `Chan.Proofs.TrendTypeBasics` 公开定理后，下游证明入库时两处均可直接复用或保持兼容。
5. **B-23 台账元数据留尾**：`formalization.yaml:1435` 的 B-23 `delivery_state` 仍为 `待证反例陈述`，但 `audit_status` 已为 `已否证`，且 #2629 对账评论已说明留待七个已否证组统一处理，本票仅作记录不改动台账。

## 七、校验日志与文件清单

任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm24/` 内容：
* `DRAFT-FM-24.md`：任务书原件（SHA-256 已核）
* `Fm24Stmts.lean`：25 条目标陈述与 5 个辅助定义（类型检查日志 `Fm24Stmts.check.log`）
* `Fm24Witnesses.lean`：17 条具体见证定理（类型检查日志 `Fm24Witnesses.check.log`）
* `REPORT.md`：本报告
* `probe_small_models.py` / `probe_small_models.log`：写前小模型穷举与随机实算脚本及输出
* `probe_lean.lean` / `probe_lean.log`：Lean `#eval` 探针与 B-23 `#print axioms` 校验日志
* `check_hygiene.py` / `check_hygiene.log`：禁用构造、破折号、重名扫描与 SHA-256 核验脚本及输出
* `verify_axioms_and_premises.sh` / `verify_axioms_and_premises.log`：17 条见证 `#print axioms` 与 13 条带前提陈述前提可满足性机械核验脚本及输出
* `setup_workspace.sh`、`build_deps.sh`、`run_lean.sh`：工作区搭建与单文件检验脚本
