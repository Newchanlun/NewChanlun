# 票 #2476 第二步研究报告：洁净九段三分规则 `cleanSplitRule` 的结构检验、关系定理、读数与原文对照

> 工作目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2476-step2/`
> 主干固定基线：`Newchanlun/NewChanlun` 提交 `405fb24662acd41e689149b9f3dd318ab6b2e6e9`（`formal_math/` 56 个主干文件逐字节一致，未作任何修改）
> 状态：A 至 F 全部项目已完成并经纯 Lean 内核清编与全量公理审计通过（703 条定理含私有与 280 条定义，仅依赖 Lean 标准三公理）；56 个主干基线文件复检逐字节一致。

## 一、结论汇总

1. **A 项（定义与在线确认时机）**：`cleanSplitRule` 已落为完整 `BlockRule`（`formal_math/ChanExplore/CleanSplit2476/Defs.lean`）。在未满 9 段及非洁净九段上，其 `rank` 与 `confirmed` 与主干现行默认档逐点全等（`cleanSplit_eq_carry_of_not_cleanNine`）；在九段延伸且三组按主干闭区间 `Center.CanSeedCenter` 各自成核（`cleanNineAt = true`）时，恰在第 9 段到达时一次性确认三块 `[i, s+3)`、`[s+3, s+6)`、`[s+6, s+9)`，得分均为 `some 2`，不晚于现行且由 `LawStable` 永不事后改写（`cleanSplit_online_timing_cleanNine`）。
2. **B 项（八项结构性质全数通过）**：规则级唯一占优、合法块至少三段、五项接口律（`LawContracts`、`LawSeeded`、`LawOrderInvariant`、`LawMirrorInvariant`、`LawStable`）以及主干规范塔（顶层只查起点 0）存在与唯一，**八格全为定理通过**，另证主干合取 `InterfaceLaws` 与单核延伸有界律 `CarryBoundedProp cleanSplitRule 9`。
3. **C 项（与其他候选关系）**：
   - **C1（与现行）**：规范塔第 0 层把三分块合并回去后与现行完全相同（双向互逆定理 `cleanSplit_l0_collapse_carry`）；整塔逐层相等的精确充要条件是现行塔所有已完成层的实际访问块首都未触发洁净三分（`cleanSplit_eq_carry_tower_iff`）。长度 `≤ 8` 必逐层相等（`cleanSplit_eq_carry_of_len_le_8`），9 段起出现第 0 层分歧（`wC1ShortestL0Diff9_spec`）。
   - **C2（与 `regroupRule`、`dropRule`）**：在三组都成核的洁净九段域 `CleanNineStage` 上三者第 0 层与逐层切点完全相同（`cleanSplit_regroup_drop_l0_eq_of_cleanNine`、`cleanSplit_regroup_drop_tower_eq_of_cleanNine`）；在某一组不成核的九段上，已用 5 条内核见证覆盖底层末组不成核（9/11/13 段）及非共端上层中组、中末组不成核：`cleanSplit` 保持一块，`regroup` 延后等待（如等到 11 段按 3+3+5 切），`drop` 丢弃不成核子窗并在续接时跳过。
   - **C3（上一层成核与底层自动性）**：三分后三块粗化的三个上层段**必然**在上一层成核，对任意层、任意一般段列及含前导段均成立（`cleanNine_coarsen_upper_seeds`、`cleanNine_ascend_upper_seeds`）；现行升级条件「三组凸包有公共交（`nineAt`）」在底层交替共端 `Zigzag P` 上**自动成立**（`zigzag_window9_imp_nineAt`），中组成核亦自动成立（`zigzag_window9_imp_mid_seed`），但两者在非共端上层均不成立（内核反例 `wC3UpperWindow9NotNineAt_spec`、`wC2UpperMidFail9_spec`）。
   - **C4（第 1 层及更高层）**：第 1 层分歧的全价域精确最短长度是 **13 段**（下界定理 `zigzag_len_le_12_no_l1_cuts` 与 13 段最短见证 `wC4ShortestL1Diff13_spec`）；第 1 层及以上**不存在**一般的塔深单调性或切点包含关系（内核反例：23 段现行深度 2 而 `cleanSplit` 深度 1 的 `wC4CarryDeeper23_spec`、25 段 L1 切点集互不包含的 `wC4IncompL1_25_spec`、41 段仅第 1 层触发三分的 `wC4UpperOnly41_spec`）。
4. **D 项（实测读数与全量纯内核对拍）**：60 条分层随机样本（240 次）与 BTC-1M 14 条连续子链（56 次）及完整 126 段（4 次）在四个规则上的规范塔全部通过 `CrossCheck.lean` 纯 Lean 内核验证零误差。在主随机批次（`0..15` 长度 60、`N=100,000`）上：全层触发三分占比 `95.3180%`（L0 `94.7830%`），L0 九段升级块被三分 `96.2932%`、保持一块 `3.7068%`；塔深 ≥ 2 从 `7.4070%` 升至 `90.7810%`（在全量 `0..5` 长度 9 至 14 上，L1 成核占比从 `0.00%` 至 `0.16%` 跃升至 `67.72%` 至 `75.97%`）；含偶数长块输入占比精确不变（由 `expandCleanNineSplits_even_block_count_eq` 保证，主随机同为 `91.7830%`），L1 方向交替占比微降（主随机 `12.2940%` 降至 `11.9850%`）；整塔与 `regroup` 不同 `9.3780%`、与 `drop` 不同 `9.3840%`（在 `0..5` 长度 9 至 14 全量上约 `0.88%` 至 `1.67%`，在 BTC-1M 完整 126 段与 14 条子链上均为 `0%`）。
5. **E 项（原文对照，只陈述不裁）**：四步核对 `033-第33课.md:16`（正文界 `:52` 之前、无行首注、无行内注）后，在三组都成核的九段上 `cleanSplitRule` 与该段全部三句相合；在有一组不成核的九段上，原文第 2 句前提未涉及该情形，而 `cleanSplitRule` 遵守第 3 句的 9 段截断限制却未在上一层立刻呈现为三段重合的大级别中枢。全 108 课正文未规定 12 段、15 段仍绑定同一旧核每 3 段继续切片（`033:16` 与 `092:22` 均在 9 处升级收口）；`cleanSplitRule` 沿用 `RestartPolicy.afterNine`，第 9 段后重新起核，不会在 12 段或 15 段自动补切第 4、5 块（内核见证 `wEOverNine_spec`）。

## 二、A 项：定义与所做选择

### 2.1 `cleanSplitRule` 的块规则定义

定义文件：`formal_math/ChanExplore/CleanSplit2476/Defs.lean`（命名空间 `ChanExplore.CleanSplit2476`）。

1. **洁净九段判定 `cleanNineAt`**
   在段列 `xs : List (Seg P)` 与成核起点 `seed : Nat` 处，定义：
   ```lean
   def cleanNineAt (xs : List (Seg P)) (seed : Nat) : Bool :=
     nineAt xs seed &&
       Center.CanSeedCenter xs seed &&
       Center.CanSeedCenter xs (seed + 3) &&
       Center.CanSeedCenter xs (seed + 6)
   ```
   其中 `nineAt xs seed` 为主干现行 `Chan.Defs.Level.nineAt`（要求 `[seed, seed + 9)` 存在固定核延伸窗口，且 `[seed, seed + 3)`、`[seed + 3, seed + 6)`、`[seed + 6, seed + 9)` 三个三段凸包有公共交）；三组各自成核统一使用主干闭区间口径 `Center.CanSeedCenter`。

2. **状态机重建（利用 `BlockRule` 的逆序既往块首 `past`）**
   状态类型为 `CleanSplitState`（`fresh`、`mid e2 e3`、`last e3`、`invalid`）。`evalCleanSplitState xs past i` 从 `.fresh` 出发，沿升序块首链 `past.reverse ++ [i]` 逐步执行 `stepCleanSplitState`：
   - `.fresh` 在块首 `cur` 处先查 `firstSeedFrom xs cur = some s`（前导段 `[cur, s)` 并入首块，与主干默认档 `searchLead = true`、`entry = .mayIncludeFirst` 完全一致）。
   - 若 `(Center.window? xs s (s + 9)).isSome = true`：
     - 当 `cleanNineAt xs s = true` 时，唯一合法首块尾为 `s + 3`，状态转入 `.mid (s + 6) (s + 9)`；
     - 当 `cleanNineAt xs s = false`（包含「`nineAt` 为真但某组不成核」与「`nineAt` 为假的普通九段封顶」两种情形）时，保持主干现行记成一块，唯一合法块尾为 `s + 9`，状态保持 `.fresh`。
   - 若 `(Center.window? xs s (s + 9)).isSome = false`：仅当首核已在当前段列脱核（`s + extRun xs s < xs.length`）时允许步进回 `.fresh`，否则转 `.invalid`。此门控使任何非 `.invalid` 状态在前缀延拓下严格保持不变。
   - `.mid e2 e3` 仅接受 `next = e2` 并转入 `.last e3`；`.last e3` 仅接受 `next = e3` 并回到 `.fresh`（即九段结束后从 `s + 9` 重新起算，与 `RestartPolicy.afterNine` 一致）。

3. **块类别 `cleanSplitClass`、分数 `cleanSplitScore` 与确认标志 `cleanSplitConfirmed`**
   - 若 `j > xs.length` 或 `j ≤ i`，返回 `none`。
   - 状态为 `.invalid`：返回 `none`。
   - 状态为 `.mid e2 _`：仅 `j = e2` 合法，类别 `some 1`，无更早 `some 1`，分数 `some 2`，`confirmed = true`。
   - 状态为 `.last e3`：仅 `j = e3` 合法，类别 `some 1`，无更早 `some 1`，分数 `some 2`，`confirmed = true`。
   - 状态为 `.fresh`：先取 `firstSeedFrom xs i = some seed`，`j < seed + 3` 返回 `none`，令 `cap := seed + 9`：
     - 若 `cleanNineAt xs seed = true`：仅 `j = seed + 3` 合法，类别 `some 1`，分数 `some 2`，`confirmed = true`。
     - 否则若 `cap ≤ j && (Center.window? xs seed cap).isSome`：仅 `j = cap` 合法；若 `nineAt xs seed = true` 则类别 `some 1`（分数 `some 2`，`confirmed = true`），否则类别 `some 0`（普通九段封顶，分数 `some 0`，由 `atCarryCap` 条款确认 `confirmed = true`）。
     - 否则若 `earlyTimingPullback xs seed j && blockExtWithin 9 (xs.extract i j)`：类别 `some 1`（首个此类 `j` 得 `some 2` 并确认，后续同类得 `some 1` 不先确认）。
     - 否则若 `cap ≤ j`：返回 `none`。
     - 否则（未满九段脱核）：若 `Center.window? xs seed j = some z`、`xs[j]? = some leave` 且 `¬ z.extendsWith leave`，则类别 `some 0`，分数 `some 0`，`confirmed = false`（因后续仍可能由途径二接管，与现行一致）。

4. **在线决定与确认时刻**
   - 当首核 `seed` 在前 8 段内尚未脱核且未到达第 9 段（`xs.length < seed + 9`）时，`cleanSplitRule` 与主干 `carryNineRule CarryNineParams.default` 均不给出任何合法块尾，也不确认任何块。
   - **恰在第 9 段到达时（`xs.length = seed + 9`）**：
     - 若第 9 段仍延伸首核（`(Center.window? xs seed (seed + 9)).isSome = true`），全部 9 段均已就位，`nineAt xs seed` 与三组 `Center.CanSeedCenter` 当场一次性判定，立即可确定走三分还是保持一块。
     - 走三分时，三块 `[i, seed + 3)`、`[seed + 3, seed + 6)`、`[seed + 6, seed + 9)` 各自的块尾为 `seed + 3`、`seed + 6`、`seed + 9`，分数均为 `some 2`，且三块均在同一时刻即满足 `confirmed = true`（定理 `cleanSplit_online_timing_cleanNine`）。
     - 保持一块时（无论因某组不成核还是因 `nineAt = false`），块尾为 `seed + 9`，得分与确认标志与主干现行逐点相同（定理 `cleanSplit_eq_carry_of_not_cleanNine`）。
     - 因此在线确认时刻与主干现行完全相同（均在第 9 段到达时，不晚于现行），且由 `cleanSplit_stable` 保证任何已确认块在后续延拓中永不改写。

### 2.2 不得不自己做的设计选择清单

1. **三分首块吸收前导段 `[i, seed)`**：当块首 `i < seed` 时，三分的三块记为 `[i, seed + 3)`、`[seed + 3, seed + 6)`、`[seed + 6, seed + 9)`，使切点链严格无空洞且与主干 `BlockRule` 接口兼容；三组各自成核的检验仍落在九段本体 `[seed, seed + 3)`、`[seed + 3, seed + 6)`、`[seed + 6, seed + 9)` 上，而不要求前导段 `[i, seed)` 参与重算首组核。
2. **「三组各自成核」包含首组显式写法并固定采用闭区间 `Center.CanSeedCenter`**：按题目要求采用主干 `Center.CanSeedCenter`（闭区间端点相切算相交）。虽然首组成核已由 `nineAt xs seed` 蕴含，定义仍显式合取三组以提高可读性。
3. **非洁净 `nineAt` 升级块保留 `some 1` 类别与 `some 2` 分数**：当 `nineAt xs seed = true` 但三组中至少一组不成核时，按「照现行记成一块」的要求，沿用现行的类别 `some 1`、分数 `some 2` 与直接确认，而不降格成类别 `some 0`；同时在 `stepCleanSplitState` 中允许 `next = s + 9` 直接回到 `.fresh`。
4. **九段之后重启点沿用 `RestartPolicy.afterNine`**：无论三分还是保持一块，九段窗口结算完毕后均在 `seed + 9` 处以 `.fresh` 状态重新起算下一块，不将第 10 段及以后继续并入同一母核。
5. **非九段状态步进门控 `s + extRun xs s < xs.length`**：在 `stepCleanSplitState` 的非九段分支加入该条件（沿用第一步 `SplitNine.lean` 的做法），排除伪造历史在尚未脱核的前缀上凭空提前切块导致延拓后突然触发九段而改变状态，从而保证全称一般段列上的 `LawStable`。
6. **三分后三块均按同一套规则处理，不区分层深 `k`**：`cleanSplitRule.rank` 与 `cleanSplitRule.confirmed` 均忽略层深参数 `k`，底层与各上层运行完全同一套判定，满足总缝规则。

## 三、B 项：结构性质（八格与总合取）

证明文件：`formal_math/ChanExplore/CleanSplit2476/Laws.lean`（已以 `autoImplicit=false`、`warningAsError=true` 清编通过，无未证空洞）。

| 编号 | 结构性质 | 结果 | 证明定理（`ChanExplore.CleanSplit2476`） |
|---:|---|---|---|
| 1 | 规则级唯一占优 `DeterministicRule` | 定理（通过） | `cleanSplit_det` |
| 2 | 合法块至少三段 `MinThree` | 定理（通过） | `cleanSplit_minThree` |
| 3 | 接口律 1：边界合约 `LawContracts` | 定理（通过） | `cleanSplit_contracts` |
| 4 | 接口律 2：块内成核 `LawSeeded` | 定理（通过） | `cleanSplit_seeded` |
| 5 | 接口律 3：序嵌入不变 `LawOrderInvariant` | 定理（通过） | `cleanSplit_orderInvariant` |
| 6 | 接口律 4：镜像对偶不变 `LawMirrorInvariant` | 定理（通过） | `cleanSplit_mirrorInvariant` |
| 7 | 接口律 5：已确认前缀稳定 `LawStable` | 定理（通过） | `cleanSplit_stable` |
| 8 | 主干规范塔（顶层只查起点 0）存在与唯一 | 定理（通过） | `cleanSplit_localCanonical_unique`、`cleanSplit_localCanonical_exists_eq`、`cleanSplit_canonicalUniqueSpec` |
| 附 | 主干五律合取 `InterfaceLaws` | 定理（通过） | `cleanSplit_interfaceLaws` |
| 附 | 单核延伸有界律 `CarryBoundedProp cleanSplitRule 9` | 定理（通过） | `cleanSplit_carryBounded9` |

要点说明：与第一步的 `splitNineRule` 相比，`cleanSplitRule` 通过在状态转移 `.fresh -> .mid` 时以 `cleanNineAt xs s = true` 作准入门，保证了 `.mid` 与 `.last` 状态的不变式 `CleanSplitState.Valid` 恒携带 `Center.CanSeedCenter xs i = true`，从而对任意价格载体、任意层深、任意一般段列（不要求交替或共端）与任意历史 `past` 均补全了 `LawSeeded`；同时借助 `window9_none_of_earlyTimingPullback` 保持了全称 `LawStable`，八项结构性质全数通过。

## 四、C 项：与其他候选的关系

一般定理证明文件：`formal_math/ChanExplore/CleanSplit2476/Relations.lean`；具体内核见证文件：`formal_math/ChanExplore/CleanSplit2476/Witnesses.lean`。两个模块均以 `autoImplicit=false`、`warningAsError=true` 纯内核清编通过。

### 4.1 C1：与主干现行 `carryNineRule CarryNineParams.default` 的关系

1. **第 0 层切点行展开与合并精确互逆（定理）**：
   - `cleanSplit_stage_expand_collapse`：对任意层深 `k`、任意段列 `xs : List (Seg P)`，`cleanSplitRule` 的单层规范切点行等于现行切点行经 `expandCleanNineSplits xs` 展开的结果，且把三分块合并回去（`collapseCleanNineSplits xs`）后与现行单层切点行逐位相等。
   - `cleanSplit_l0_collapse_carry`：对任意底层 `base : AltSeq P` 与任意粗化方向策略 `dir`，规范塔第 0 层切点行满足
     `tClean.val.cuts[0]? = tCarry.val.cuts[0]?.map (expandCleanNineSplits base.items)` 与
     `tCarry.val.cuts[0]? = tClean.val.cuts[0]?.map (collapseCleanNineSplits base.items)`。
     结论：把第 0 层的三分块合并回去后，与主干现行第 0 层完全相同。
2. **不触发三分的输入上整塔逐层相同（充要定理）**：
   - `cleanSplit_eq_carry_tower_iff`：对任意 `base : AltSeq P` 与 `dir`，两座规范塔全部切点表逐层相等（`tClean.val.cuts = tCarry.val.cuts`），当且仅当现行塔每个已完成层上的每个实际访问块首 `i` 均满足 `isCleanNineUpgradeAt entry.1.items i = false`（即全塔所有层都不触发洁净九段三分）。
   - `cleanSplit_eq_carry_tower_of_noCleanNine`：若现行塔各已完成层均无洁净九段窗口（`NoCleanNineStage`），则整塔逐层相等。
   - `cleanSplit_eq_carry_of_len_le_8`：长度不超过 8 的任意底层 `AltSeq P` 上，整塔逐层相等；而 9 段即出现第 0 层分歧（最短见证 `wC1ShortestL0Diff9_spec`，价格折线 `[0, 1, 0, 1, 0, 1, 0, 1, 0, 1]`，现行 `[[0, 9]]`，`cleanSplit` 为 `[[0, 3, 6, 9]]`）。
   - 注意「所有层均不触发」缺一不可：内核见证 `wC4UpperOnly41_spec`（41 段）在第 0 层完全不触发洁净三分、两者第 0 层切点完全相同，但在第 1 层触发洁净三分从而在第 1 层分歧。

### 4.2 C2：与 `regroupRule`、`dropRule` 的关系

1. **三组都成核的九段上三者第 0 层切点完全相同（定理）**：
   - 定义域条件 `CleanNineStage xs` 为：凡 `xs` 中存在九段同核窗口 `(Center.window? xs s (s + 9)).isSome = true`，均满足 `cleanNineAt xs s = true`（即 `nineAt` 成立且三组各自成核；在底层 `Zigzag P` 上，由 `zigzag_window9_imp_nineAt` 与 `zigzag_window9_imp_mid_seed`，此条件等价于每个九段同核窗口的末组 `[s+6, s+9)` 成核）。
   - `cleanSplit_regroup_drop_stage_eq_of_cleanNine`：在满足 `CleanNineStage xs` 的任意层 `k` 段列上，`cleanSplitRule`、`regroupRule`、`dropRule` 的单层规范切点行完全相同。
   - `cleanSplit_regroup_drop_l0_eq_of_cleanNine`：底层满足 `CleanNineStage base.items` 时，三者规范塔第 0 层切点行完全相同。
   - `cleanSplit_regroup_drop_tower_eq_of_cleanNine`：若各已完成层及塔顶均满足 `CleanNineStage`，则三者整塔逐层完全相同。
2. **有一组不成核时三者各自给什么（内核见证）**：
   在底层交替共端 `Zigzag P` 上，首组与中组必然成核，唯一可能不成核的是末组 `[s+6, s+9)`；而在非共端一般段列（如第 1 层及以上上层）上，中组或中末两组皆可能不成核。五个内核见证覆盖全部情形：

| 见证定理 | 输入类型与长度 | 价格或规格 | 三组成核情况 | `carryNine` | `cleanSplit` | `regroup` | `drop` |
|---|---|---|---|---|---|---|---|
| `wC2NonClean9_spec` | 底层 `Zigzag Nat`，9 段 | `[0,2,0,2,0,3,2,3,0,1]` | `(true, true, false)` | `[[0,9]]` | `[[0,9]]` | `[]` | `[[0,3,6]]` |
| `wC2NonClean11_spec` | 底层 `Zigzag Nat`，11 段 | `[0,2,0,2,0,3,2,3,0,1,0,1]` | `(true, true, false)`（延续 11 段成 3+3+5） | `[[0,9]]` | `[[0,9]]` | `[[0,3,6,11]]` | `[[0,3,6]]` |
| `wC2NonClean13DropSkip_spec` | 底层 `Zigzag Nat`，13 段 | `[0,5,3,5,3,5,4,5,2,3,2,3,0,1]` | `(true, true, false)`（后续 `[9,12)` 成块） | `[[0,9,12]]` | `[[0,9,12]]` | `[[0,3,6,11]]` | `[[0,3,6,12]]` |
| `wC2UpperMidFail9_spec` | 非共端上层，9 段 | 首 `[0,10]^3`、中 `[0,1],[2,3],[4,5]`、末 `[4,6]^3` | `(true, false, true)` | `[0,9]` | `[0,9]` | `[0]` | `[0,3,9]` |
| `wC2UpperMidLastFail9_spec` | 非共端上层，9 段 | 首 `[0,10]^3`、中 `[0,1],[2,3],[4,5]`、末 `[4,5],[6,7],[8,9]` | `(true, false, false)` | `[0,9]` | `[0,9]` | `[0]` | `[0,3]` |

   要点概括：在某一组不成核的九段上，`cleanSplitRule` 与主干现行保持一致（记为一块 `[i, s+9)` 并从 `s+9` 重启）；`regroupRule` 在第 9 段不出块，延后等待直至找到更长奇数三分法（如 11 段的 3+3+5）或脱核；`dropRule` 立即丢弃不成核子窗（末组不成核时先只产前两块，后续从 `minStart = s+9` 起算并把 `[s+6, s+9)` 吸收进下一块前导，如 `wC2NonClean13DropSkip_spec` 中的 `[6, 12)`；中组不成核而末组成核时把中组并入末组产 `[0, 3, 9]`；中末都不成核时只产 `[0, 3]`）。

### 4.3 C3：上一层成核与底层 `nineAt` 的自动性

1. **三分后三块粗化成的三个上层段必然在上一层成核（定理，不限于底层）**：
   - `cleanNine_coarsen_upper_seeds`：对任意线性序 `P`、任意层一般段列 `xs`、任意粗化方向策略 `dir`、任意前导起止 `i ≤ s`，只要 `cleanNineAt xs s = true`，三块 `[i, s+3)`、`[s+3, s+6)`、`[s+6, s+9)` 粗化得到的三个上层段 `g1, g2, g3` 必然满足 `Center.CanSeedCenter [g1, g2, g3] 0 = true` 且 `(Center.window? [g1, g2, g3] 0 3).isSome = true`（证明实质仅用到 `nineAt xs s = true` 与首块含前导段凸包单调放大，故有前导段时反而更松，同样必成核）。
   - `cleanNine_ascend_upper_seeds`：将上述结论直接提升到 `Stage.ascend` 产生的真实上层段列 `up.items` 的位置 `m`。
2. **现行升级条件「三个三段凸包有公共交」在底层交替共端输入上自动成立（定理）**：
   - `zigzag_window9_imp_nineAt`：对任意线性序 `P` 与底层交替共端折线 `z : Zigzag P`，只要 `(Center.window? z.val.items s (s + 9)).isSome = true`，必有 `nineAt z.val.items s = true`。核心构造：取第 `s+5` 段与第 `s+6` 段的共端点 `x`，将其截断投影至首核 `core` 得 `p = max core.lo (min core.hi x)`，则 `p` 同时落入首组 `[s, s+3)`（含 `core`）、中组 `[s+3, s+6)`（第 `s+5` 段触核且含 `x`）与末组 `[s+6, s+9)`（第 `s+6` 段触核且含 `x`）三者的凸包内。
   - 附加结构定理 `zigzag_window9_imp_mid_seed`：在底层 `Zigzag P` 上，九段同核窗口亦自动蕴含中组 `Center.CanSeedCenter z.val.items (s + 3) = true`。
3. **非共端上层边界反例（证明上述自动性仅限共端底层）**：
   - `wC3UpperWindow9NotNineAt_spec`：9 段非共端一般段列（首三段 `[0,10]`、中三段 `[0,1]`、末三段 `[9,10]`）满足九段同核延伸且三组各自成核，但中组凸包 `[0,1]` 与末组凸包 `[9,10]` 不相交，因此 `nineAt = false`、`cleanNineAt = false`。在该例上 `cleanSplitRule` 与主干现行均给出普通九段封顶 `[0, 9]`（得分 `some 0` 并确认），`regroupRule` 不出块，`dropRule` 不检查 `nineAt` 照常切出 `[0, 3, 6, 9]`。这表明「三凸包有公共交」在底层是自动成立的冗余条件，而在非共端上层起实质筛选作用。

### 4.4 C4：第 1 层及更高层的关系、最短见证与一般包含性检验

1. **分歧起点与精确最短长度**：
   - **第 0 层分歧**：精确最短长度为 **9 段**（`cleanSplit_eq_carry_of_len_le_8` 与 9 段见证 `wC1ShortestL0Diff9_spec`）。
   - **第 1 层分歧**：精确最短长度为 **13 段**（全价域任意线性序 `P` 成立）：
     - 下界定理 `zigzag_len_le_12_no_l1_cuts`：对任意线性序 `P`、任意长度 `≤ 12` 的底层 `Zigzag P` 与粗化策略 `dir`，主干现行与 `cleanSplitRule` 的规范塔均无第 1 层切点行（`tCarry.val.cuts[1]? = none ∧ tClean.val.cuts[1]? = none`）。
     - 13 段最短内核见证 `wC4ShortestL1Diff13_spec`（价格折线 `[0, 1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 5, 2, 3]`，最小实现价域为 0 至 5）：现行规范塔为 `[[0, 9, 12]]`（深度 1，无第 1 层），`cleanSplitRule` 规范塔为 `[[0, 3, 6, 9, 12], [0, 9]]`（深度 2，出现第 1 层 `[0, 9]`）。
2. **第 1 层及以上不存在一般的塔深单调性、子集包含关系或合并对应关系（逐条内核反例）**：
   - **否定「`cleanSplit` 塔深恒不小于现行」与「`carry.L1 ⊆ clean.L1`」**：内核见证 `wC4CarryDeeper23_spec`（23 段，折线 `[4,13,7,14,8,9,3,11,8,12,10,15,7,9,0,15,12,14,2,6,3,5,0,2]`）上，主干现行规范塔为 `[[0, 9, 12, 15, 18, 22], [0, 18]]`（深度 2），而 `cleanSplitRule` 为 `[[0, 3, 6, 9, 12, 15, 18, 22]]`（深度 1，无第 1 层）。成因：现行第 0 层 5 块在第 1 层由第 4 块脱核而提前结块 `[0, 18]`；三分把首块拆成三块后，新上层首核覆盖了其余全部上层段直至末尾，既未脱核也不满 9 块，导致第 1 层不结块。
   - **否定「`clean.L1 ⊆ carry.L1`」**：已由 `wC4ShortestL1Diff13_spec`（`clean` 有第 1 层 `[0, 9]` 而 `carry` 无第 1 层）直接否定。
   - **否定「两者皆有第 1 层时必有单向包含」**：内核见证 `wC4IncompL1_25_spec`（25 段，折线 `[8,6,8,5,6,1,7,4,8,0,1,0,3,2,4,3,6,4,8,6,8,7,8,5,6,3]`）上，主干现行规范塔为 `[[0, 9, 12, 19, 23], [0, 19]]`，`cleanSplitRule` 为 `[[0, 3, 6, 9, 12, 19, 23], [0, 9]]`；两个第 1 层切点集合 `[0, 19]` 与 `[0, 9]` 互不包含。
   - **仅在高层首次分歧**：内核见证 `wC4UpperOnly41_spec`（41 段）上，第 0 层切点行完全相同 `[0, 4, 7, 10, 13, 21, 25, 28, 36, 39]`，但第 1 层主干现行为 `[0, 39]`，`cleanSplitRule` 在第 1 层触发洁净九段三分得 `[0, 10, 25, 39]`。
   - **唯一保留的跨层结构对应**：由 C1 充要定理 `cleanSplit_eq_carry_tower_iff`，在直到第 `k` 层之前都未触发洁净九段三分的全部前缀层上，两者段列与切点完全一致；一旦在某一层首次触发三分，该层的展开与合回精确互逆，但进入其上一层后，上层中枢核、脱核时刻与路径二触发点均可能发生实质重排，不再保持切点包含或塔深单调性。

## 五、D 项：读数与 Lean 抽样对拍

### 5.1 样本范围、生成方式与对拍口径

计数程序：`scripts/measure_2476_step2.cpp`（已保留 `.txt` 文本副本并编译为 `build/measure_2476_step2`），同时计算四个规则（主干现行 `carryNineRule CarryNineParams.default`、`cleanSplitRule`、`regroupRule`、`dropRule`）的逐层规范塔。随机折线沿用 `fm-pre-2493-measure-audit/REPRO.md` 完全相同的 4 流 `mt19937_64` 生成器与种子；真实行情样本 BTC-1M 从固定基线提交 `405fb24662acd41e689149b9f3dd318ab6b2e6e9` 提取，与 `#2493` 审计版 `btc-segs.txt` 逐字节一致。

1. **主随机批次（`REPRO.md` 基准）**：价位 `0..15`、长度 60、`N = 100,000`、种子 `2026120504`（`CarryNine` 全部基线计数与 `fm-pre-2493-measure-audit/logs/replay.log` 的 `r60` 逐位吻合，如 `depth=[0,92593,7407]`、`L0 nineAt = 245767`、`all3 = 236657`）。
2. **补充随机批次**：窄价域 `0..5` 长度 60（`N = 100,000`，种子 `2026120503`）与长序列 `0..20` 长度 80（`N = 50,000`，种子 `2026120505`）。
3. **价位 `0..5` 全量枚举**：完成长度 6 至 14 全部枚举（其中长度 14 共 `383,997,292` 条折线，日志位于 `logs/measure.log` 与 `logs/exh05_len14.log`）；另附价位 `0..4` 长度 9 至 14 全量对照（见 `logs/measure.log`）。
4. **真实行情 BTC-1M**：完整 126 段确认线段列（`nonalternating = 0`、`nonjoined = 13`）及拆出的 14 条连续交替共端 Zigzag 子链（长度 1 至 43，日志 `logs/market.log`）。
5. **Lean 内核对拍**：由 `formal_math/ChanExplore/CleanSplit2476/CrossCheck.lean` 在纯 Lean 内核下（零 `#eval`、零 `native_decide`、零 `sorry`），对分层抽样 `samples_2476_step2.txt` 的全部 60 条序列（覆盖 `nonCleanKeep=12`、`diffRegroup=12`、`diffDrop=12`、`depth2=10`、`nonAlt=6`、`cleanSplit=4`、`plain=4`）在四个规则上的 240 次完整规范塔（切点、塔深、L1 成核、L1 交替、L0 偶数块），以及 BTC-1M 全部 14 条连续子链（56 次）与完整 126 段（4 次，合计 300 次完整规范塔内核证明）逐位核验全部通过，零误差。

### 5.2 D1：触发三分的输入占比，以及九段升级块被三分与保持一块的占比

（说明：在底层交替共端输入上，由定理 `zigzag_window9_imp_nineAt`，普通九段封顶无 `nineAt` 恒为 0 块，因此第 0 层 `nineAt` 升级块总数在现行与 `cleanSplitRule` 上完全相等。）

| 批次（范围与分母） | 触发三分输入（第 0 层 / 全体输入） | 触发三分输入（全层 / 全体输入；仅高层触发条数） | 第 0 层 `nineAt` 块总数 | 第 0 层三分占比（分子/分母） | 第 0 层保持一块占比（分子/分母） | 全层 `cleanSplit` 的 `nineAt` 三分 / 保持一块 |
|---|---|---|---|---|---|---|
| 随机 `0..15` len=60（`N=100,000`） | `94,783 / 100,000`（`94.7830%`） | `95,318 / 100,000`（`95.3180%`；仅上层 `535`） | `245,767` | `236,657 / 245,767`（`96.2932%`） | `9,110 / 245,767`（`3.7068%`） | `317,820 / 327,574`（`97.0224%`） / `9,754 / 327,574`（`2.9776%`） |
| 随机 `0..5` len=60（`N=100,000`） | `99,727 / 100,000`（`99.7270%`） | `99,730 / 100,000`（`99.7300%`；仅上层 `3`） | `394,344` | `385,584 / 394,344`（`97.7786%`） | `8,760 / 394,344`（`2.2214%`） | `484,380 / 493,543`（`98.1434%`） / `9,163 / 493,543`（`1.8566%`） |
| 随机 `0..20` len=80（`N=50,000`） | `48,662 / 50,000`（`97.3240%`） | `49,849 / 50,000`（`99.6980%`；仅上层 `1,187`） | `153,985` | `147,917 / 153,985`（`96.0594%`） | `6,068 / 153,985`（`3.9406%`） | `202,859 / 209,423`（`96.8657%`） / `6,564 / 209,423`（`3.1343%`） |
| 全量 `0..5` len=6..8 | `0%`（无九段窗口） | `0%` | `0` | 无定义（分母 0） | 无定义（分母 0） | 无定义（分母 0） |
| 全量 `0..5` len=9（`717,342`） | `485,814 / 717,342`（`67.7242%`） | 同第 0 层（`0`） | `497,822` | `485,814 / 497,822`（`97.5879%`） | `12,008 / 497,822`（`2.4121%`） | 同第 0 层 |
| 全量 `0..5` len=10（`2,520,286`） | `1,885,814 / 2,520,286`（`74.8254%`） | 同第 0 层（`0`） | `1,907,870` | `1,885,814 / 1,907,870`（`98.8439%`） | `22,056 / 1,907,870`（`1.1561%`） | 同第 0 层 |
| 全量 `0..5` len=11（`8,854,588`） | `6,572,398 / 8,854,588`（`74.2259%`） | 同第 0 层（`0`） | `6,669,238` | `6,572,398 / 6,669,238`（`98.5480%`） | `96,840 / 6,669,238`（`1.4520%`） | 同第 0 层 |
| 全量 `0..5` len=12（`31,109,184`） | `23,597,150 / 31,109,184`（`75.8527%`） | 同第 0 层（`0`） | `23,917,326` | `23,597,150 / 23,917,326`（`98.6613%`） | `320,176 / 23,917,326`（`1.3387%`） | 同第 0 层 |
| 全量 `0..5` len=13（`109,297,012`） | `82,803,846 / 109,297,012`（`75.7604%`） | 同第 0 层（`0`） | `83,942,758` | `82,803,846 / 83,942,758`（`98.6432%`） | `1,138,912 / 83,942,758`（`1.3568%`） | 同第 0 层 |
| 全量 `0..5` len=14（`383,997,292`） | `291,111,316 / 383,997,292`（`75.8108%`） | 同第 0 层（`0`） | `295,085,812` | `291,111,316 / 295,085,812`（`98.6531%`） | `3,974,496 / 295,085,812`（`1.3469%`） | 同第 0 层 |
| 全量 `0..4` len=14（`19,246,280`） | `15,698,624 / 19,246,280`（`81.5671%`） | 同第 0 层（`0`） | `15,860,944` | `15,698,624 / 15,860,944`（`98.9766%`） | `162,320 / 15,860,944`（`1.0234%`） | 同第 0 层 |
| BTC-1M 完整 126 段（单条） | 触发（第 0 层 5 次） | 触发（全层 6 次，含第 1 层 1 次） | `5` | `5 / 5`（`100.0000%`） | `0 / 5`（`0.0000%`） | `6 / 6`（`100.0000%`） / `0 / 6`（`0.0000%`） |
| BTC-1M 14 条连续子链（`N=14`） | `2 / 14`（`14.2857%`） | `2 / 14`（`14.2857%`；`0`） | `2` | `2 / 2`（`100.0000%`） | `0 / 2`（`0.0000%`） | `2 / 2`（`100.0000%`） / `0 / 2`（`0.0000%`） |

### 5.3 D2：第 1 层成核的输入占比与塔深分布的变化

| 批次（分母） | 现行 L1 成核 | `cleanSplit` L1 成核 | 现行塔深分布 `[0, 1, 2, 3]` | `cleanSplit` 塔深分布 `[0, 1, 2, 3]` | `clean` 更深 / 现行更深 |
|---|---|---|---|---|---|
| 随机 `0..15` len=60（`100,000`） | `100,000`（`100.0000%`） | `100,000`（`100.0000%`） | `[0, 92593 (92.5930%), 7407 (7.4070%), 0]` | `[0, 9219 (9.2190%), 90778 (90.7780%), 3 (0.0030%)]` | `83,377` / `0` |
| 随机 `0..5` len=60（`100,000`） | `100,000`（`100.0000%`） | `100,000`（`100.0000%`） | `[0, 99234 (99.2340%), 766 (0.7660%), 0]` | `[0, 1594 (1.5940%), 98406 (98.4060%), 0]` | `97,640` / `0` |
| 随机 `0..20` len=80（`50,000`） | `50,000`（`100.0000%`） | `50,000`（`100.0000%`） | `[0, 5029 (10.0580%), 44971 (89.9420%), 0]` | `[0, 120 (0.2400%), 49878 (99.7560%), 2 (0.0040%)]` | `4,911` / `0` |
| 全量 `0..5` len=9（`717,342`） | `0`（`0.0000%`） | `485,814`（`67.7242%`） | `[26110, 691232, 0, 0]` | `[26110, 691232, 0, 0]` | `0` / `0` |
| 全量 `0..5` len=10（`2,520,286`） | `1,584`（`0.0629%`） | `1,887,398`（`74.8882%`） | `[0, 2520286, 0, 0]` | `[0, 2520286, 0, 0]` | `0` / `0` |
| 全量 `0..5` len=11（`8,854,588`） | `3,352`（`0.0379%`） | `6,575,750`（`74.2638%`） | `[0, 8854588, 0, 0]` | `[0, 8854588, 0, 0]` | `0` / `0` |
| 全量 `0..5` len=12（`31,109,184`） | `31,934`（`0.1027%`） | `23,629,084`（`75.9553%`） | `[0, 31109184, 0, 0]` | `[0, 31109184, 0, 0]` | `0` / `0` |
| 全量 `0..5` len=13（`109,297,012`） | `83,116`（`0.0760%`） | `82,886,962`（`75.8364%`） | `[0, 109297012, 0, 0]` | `[0, 109296706, 306 (0.0003%), 0]` | `306` / `0` |
| 全量 `0..5` len=14（`383,997,292`） | `628,012`（`0.1635%`） | `291,739,328`（`75.9743%`） | `[0, 383997292, 0, 0]` | `[0, 383994268, 3024 (0.0008%), 0]` | `3,024` / `0` |
| BTC-1M 完整 126 段（单条） | 是（`1/1`） | 是（`1/1`） | 深度 `2`（L0 15 块，L1 2 块） | 深度 `2`（L0 25 块，L1 4 块） | 相同（同为深度 2） |
| BTC-1M 14 条连续子链（`14`） | `3 / 14`（`21.4286%`） | `3 / 14`（`21.4286%`） | `[9, 4, 1, 0]` | `[9, 3, 2, 0]` | `1` / `0` |

要点：在短序列全量上，L1 成核占比从接近 0%（0.00% 至 0.16%）跃升至 67.72% 至 75.97%，直接体现了九段三分在上一层补齐中枢的效果；在 60 段主随机批次上，塔深 ≥ 2 的输入占比由现行的 `7.4070%` 升至 `90.7810%`，且首次出现深度 3（`3 / 100,000`）。虽然理论上存在现行比 `cleanSplit` 更深的反例（23 段 `wC4CarryDeeper23_spec`），但在上述全部 25 万条随机样本与全部全量批次中 `carryDeeper` 观测计数均为 0。

### 5.4 D3：第 1 层方向交替与含偶数长块输入占比的变化

先给出由定理 `expandCleanNineSplits_even_block_count_eq` 解释的结构不变量：因为洁净九段三分把长度为 `(s - i) + 9` 的块拆成 `(s - i) + 3`、3、3，后两块恒为奇数长 3，首块与原块奇偶性相同，所以**在所有输入集上，`cleanSplitRule` 与主干现行的「第 0 层含偶数长块的输入数（`L0HasEven`）」与「第 0 层偶数长块总个数（`L0EvenBlks` 分子）」均精确相等**。发生变化的是：

1. **偶数块占全部第 0 层块的块级比例大幅下降**（分子不变，分母因每次三分增加 2 块而显著扩大）；
2. 原来落在第 0 层**末块**位置的偶数块（奇数条前导段加洁净九段）经三分后，其首块变为**非末偶数块**（其后紧接两个 3 段块），从而使**含非末偶数块输入占比（`L0NonLastEven`）上升**；在底层交替段列上，L1 出现同向相邻段等价于第 0 层存在非末偶数块，因此**按全体输入为分母的 L1 交替占比（`L1Alt(all)`）小幅下降**；而在短序列上若改以**至少含 2 个 L1 段的序列（`L1Pair`）为分母**，大量原本只有 1 块的新增无前导洁净九段序列涌入分母且全由奇数块构成，使 `L1Alt(pair)` 条件占比反而上升。

| 批次（分母 `N`） | 规则 | L1 方向交替（分母 = 全体 `N`） | L1 方向交替（分母 = L1 ≥ 2 段 `L1Pair`） | L0 含偶数长块（`L0HasEven / N`） | L0 含非末偶数块（`L0NonLastEven / N`） | L0 偶数块占比（偶数块 / 全部 L0 块） |
|---|---|---|---|---|---|---|
| 随机 `0..15` len=60（`100,000`） | 现行 `CarryNine` | `12,294 / 100,000`（`12.2940%`） | `12,294 / 100,000`（`12.2940%`） | `91,783 / 100,000`（`91.7830%`） | `87,706 / 100,000`（`87.7060%`） | `206,920 / 707,666`（`29.2398%`） |
| 随机 `0..15` len=60（`100,000`） | `cleanSplit` | `11,985 / 100,000`（`11.9850%`） | `11,985 / 100,000`（`11.9850%`） | `91,783 / 100,000`（`91.7830%`） | `88,015 / 100,000`（`88.0150%`） | `206,920 / 1,180,980`（`17.5210%`） |
| 随机 `0..5` len=60（`100,000`） | 现行 `CarryNine` | `32,538 / 100,000`（`32.5380%`） | `32,538 / 100,000`（`32.5380%`） | `74,444 / 100,000`（`74.4440%`） | `67,462 / 100,000`（`67.4620%`） | `123,409 / 654,118`（`18.8665%`） |
| 随机 `0..5` len=60（`100,000`） | `cleanSplit` | `31,784 / 100,000`（`31.7840%`） | `31,784 / 100,000`（`31.7840%`） | `74,444 / 100,000`（`74.4440%`） | `68,216 / 100,000`（`68.2160%`） | `123,409 / 1,425,286`（`8.6585%`） |
| 随机 `0..20` len=80（`50,000`） | 现行 `CarryNine` | `2,137 / 50,000`（`4.2740%`） | `2,137 / 50,000`（`4.2740%`） | `48,568 / 50,000`（`97.1360%`） | `47,863 / 50,000`（`95.7260%`） | `146,227 / 483,862`（`30.2208%`） |
| 随机 `0..20` len=80（`50,000`） | `cleanSplit` | `2,083 / 50,000`（`4.1660%`） | `2,083 / 50,000`（`4.1660%`） | `48,568 / 50,000`（`97.1360%`） | `47,917 / 50,000`（`95.8340%`） | `146,227 / 779,696`（`18.7544%`） |
| 全量 `0..5` len=10（`2,520,286`） | 现行 `CarryNine` | `2,519,990 / 2,520,286`（`99.9883%`） | `15,660 / 15,956`（`98.1449%`） | `350,730 / 2,520,286`（`13.9163%`） | `296 / 2,520,286`（`0.0117%`） | `350,744 / 2,537,826`（`13.8206%`） |
| 全量 `0..5` len=10（`2,520,286`） | `cleanSplit` | `2,448,884 / 2,520,286`（`97.1669%`） | `1,830,368 / 1,901,770`（`96.2455%`） | `350,730 / 2,520,286`（`13.9163%`） | `71,402 / 2,520,286`（`2.8331%`） | `350,744 / 6,309,454`（`5.5590%`） |
| 全量 `0..5` len=13（`109,297,012`） | 现行 `CarryNine` | `108,586,950 / 109,297,012`（`99.3503%`） | `7,403,966 / 8,114,028`（`91.2490%`） | `14,457,096 / 109,297,012`（`13.2273%`） | `710,062 / 109,297,012`（`0.6497%`） | `14,873,662 / 117,502,886`（`12.6581%`） |
| 全量 `0..5` len=13（`109,297,012`） | `cleanSplit` | `105,145,228 / 109,297,012`（`96.2014%`） | `81,436,010 / 85,587,794`（`95.1491%`） | `14,457,096 / 109,297,012`（`13.2273%`） | `4,151,784 / 109,297,012`（`3.7986%`） | `14,873,662 / 283,110,578`（`5.2537%`） |
| 全量 `0..5` len=14（`383,997,292`） | 现行 `CarryNine` | `378,683,754 / 383,997,292`（`98.6163%`） | `40,449,088 / 45,762,626`（`88.3889%`） | `73,045,144 / 383,997,292`（`19.0223%`） | `5,313,538 / 383,997,292`（`1.3837%`） | `73,752,880 / 430,406,208`（`17.1356%`） |
| 全量 `0..5` len=14（`383,997,292`） | `cleanSplit` | `367,301,332 / 383,997,292`（`95.6521%`） | `289,171,632 / 305,867,592`（`94.5414%`） | `73,045,144 / 383,997,292`（`19.0223%`） | `16,695,960 / 383,997,292`（`4.3479%`） | `73,752,880 / 1,012,628,840`（`7.2833%`） |
| BTC-1M 完整 126 段 | 现行 / `cleanSplit` | 均否（`0/1`） | 均否（`0/1`） | 均是（`1/1`） | 均是（`1/1`） | `4/15`（`26.6667%`）降至 `4/25`（`16.0000%`） |
| BTC-1M 14 条连续子链（`14`） | 现行 / `cleanSplit` | 均为 `11 / 14`（`78.5714%`） | 均为 `1 / 4`（`25.0000%`） | 均为 `3 / 14`（`21.4286%`） | 均为 `3 / 14`（`21.4286%`） | `7/13`（`53.8462%`）降至 `7/17`（`41.1765%`） |

### 5.5 D4：与 `regroupRule`、`dropRule` 各自的塔不同的输入占比

| 批次（分母 `N`） | `cleanSplit` vs `regroupRule`（整塔不同 / L0 不同） | `cleanSplit` vs `dropRule`（整塔不同 / L0 不同） | 对照：`cleanSplit` vs 现行（整塔 / L0 / L1 不同） | 对照：`regroup` vs `drop`（整塔不同） |
|---|---|---|---|---|
| 随机 `0..15` len=60（`100,000`） | `9,378 / 100,000`（`9.3780%`） / `8,790`（`8.7900%`） | `9,384 / 100,000`（`9.3840%`） / `8,790`（`8.7900%`） | `95,318`（`95.3180%`） / `94,783`（`94.7830%`） / `90,532`（`90.5320%`） | `9,384 / 100,000`（`9.3840%`） |
| 随机 `0..5` len=60（`100,000`） | `8,867 / 100,000`（`8.8670%`） / `8,507`（`8.5070%`） | `8,873 / 100,000`（`8.8730%`） / `8,507`（`8.5070%`） | `99,730`（`99.7300%`） / `99,727`（`99.7270%`） / `98,405`（`98.4050%`） | `8,873 / 100,000`（`8.8730%`） |
| 随机 `0..20` len=80（`50,000`） | `6,201 / 50,000`（`12.4020%`） / `5,755`（`11.5100%`） | `6,208 / 50,000`（`12.4160%`） / `5,755`（`11.5100%`） | `49,849`（`99.6980%`） / `48,662`（`97.3240%`） / `49,728`（`99.4560%`） | `6,208 / 50,000`（`12.4160%`） |
| 全量 `0..5` len=6..8 | `0`（`0.0000%`） | `0`（`0.0000%`） | `0`（`0.0000%`） | `0`（`0.0000%`） |
| 全量 `0..5` len=9（`717,342`） | `12,008 / 717,342`（`1.6740%`） / 同整塔 | `12,008 / 717,342`（`1.6740%`） / 同整塔 | `485,814`（`67.7242%`） / 同整塔 / `0` | `12,008`（`1.6740%`） |
| 全量 `0..5` len=10（`2,520,286`） | `22,056 / 2,520,286`（`0.8751%`） / 同整塔 | `22,056 / 2,520,286`（`0.8751%`） / 同整塔 | `1,885,814`（`74.8254%`） / 同整塔 / `0` | `22,056`（`0.8751%`） |
| 全量 `0..5` len=11（`8,854,588`） | `96,840 / 8,854,588`（`1.0937%`） / 同整塔 | `96,840 / 8,854,588`（`1.0937%`） / 同整塔 | `6,572,398`（`74.2259%`） / 同整塔 / `0` | `96,840`（`1.0937%`） |
| 全量 `0..5` len=12（`31,109,184`） | `320,176 / 31,109,184`（`1.0292%`） / 同整塔 | `320,176 / 31,109,184`（`1.0292%`） / 同整塔 | `23,597,150`（`75.8527%`） / 同整塔 / `0` | `320,176`（`1.0292%`） |
| 全量 `0..5` len=13（`109,297,012`） | `1,138,912 / 109,297,012`（`1.0420%`） / 同整塔 | `1,138,912 / 109,297,012`（`1.0420%`） / 同整塔 | `82,803,846`（`75.7604%`） / 同整塔 / `306`（`0.0003%`） | `1,138,912`（`1.0420%`） |
| 全量 `0..5` len=14（`383,997,292`） | `3,974,496 / 383,997,292`（`1.0350%`） / 同整塔 | `3,974,496 / 383,997,292`（`1.0350%`） / 同整塔 | `291,111,316`（`75.8108%`） / 同整塔 / `3,024`（`0.0008%`） | `3,974,496`（`1.0350%`） |
| 全量 `0..4` len=14（`19,246,280`） | `162,320 / 19,246,280`（`0.8434%`） / 同整塔 | `162,320 / 19,246,280`（`0.8434%`） / 同整塔 | `15,698,624`（`81.5671%`） / 同整塔 / `0` | `162,320`（`0.8434%`） |
| BTC-1M 完整 126 段（单条） | 相同（`0 / 1`，`0.0000%`） | 相同（`0 / 1`，`0.0000%`） | 不同（`1 / 1`，L0 与 L1 均不同） | 相同（`0 / 1`） |
| BTC-1M 14 条连续子链（`14`） | `0 / 14`（`0.0000%`） | `0 / 14`（`0.0000%`） | `2 / 14`（`14.2857%`） / `2` / `1` | `0 / 14`（`0.0000%`） |

要点：`cleanSplitRule` 与 `regroupRule`、`dropRule` 在短全量（长度 9 至 14）上约 98.3% 至 99.1% 的输入完全同塔，在 60 段主随机批次上约 90.6% 完全同塔，在真实行情 BTC-1M（无论完整 126 段还是 14 条连续子链）上则 100% 完全同塔；分歧严格集中在出现非洁净九段窗口（约 1% 至 4% 的九段升级块）的序列上。

## 六、E 项：原文对照（只陈述，不裁）

### 6.1 `033:16` 四步核对与逐字引出

权威正本路径：`docs/chanlun/text/blog/033-第33课.md`。四步核对结果如下：
1. **行号核对**：第 16 行（`033-第33课.md:16`），未漂移。
2. **正文界核对**：本课正文界标记 `---------↑正文---------` 位于第 52 行（`:52`），第 16 行严格在正文界之前。
3. **行首注核对**：第 16 行行首为「例如，」，不含「（注：」「(娇注：」「(加注：」等编者注标记。
4. **行内注核对**：全行经逐字目视检查，无任何插入的行内括号注。

逐字原文（`docs/chanlun/text/blog/033-第33课.md:16`）：

> 例如，5分钟级别的中枢不断延伸，出现9段以上的1分钟次级别走势。站在30分钟级别的中枢角度，3个5分钟级别的走势重合就形成了，而9段以上的1分钟次级别走势，每3段构成一个5分钟的中枢，这样也就可以解释成这是一个30分钟的中枢。这种情况，只要对中枢延伸的数量进行限制，就可以消除多义性，一般来说，中枢的延伸不能超过5段，也就是一旦出现6段的延伸，加上形成中枢本身那三段，就构成更大级别的中枢了。

### 6.2 `cleanSplitRule` 与 `033:16` 逐句对照

| 原文分句 | 三组都成核的九段（洁净九段，约占九段升级块的 96% 至 99%） | 有一组不成核的九段（非洁净九段，约占九段升级块的 1% 至 4%） |
|---|---|---|
| 第 1 句：「例如，5分钟级别的中枢不断延伸，出现9段以上的1分钟次级别走势。」 | 场景相合：首核 `seed` 连续延伸至第 9 段，满足 `(Center.window? xs seed (seed + 9)).isSome = true`。 | 场景相合：首核同样连续延伸至第 9 段（底层 `Zigzag` 上仅末组 `[seed+6, seed+9)` 不成核；非共端上层上中组或中末两组亦可不成核）。 |
| 第 2 句：「站在30分钟级别的中枢角度，3个5分钟级别的走势重合就形成了，而9段以上的1分钟次级别走势，每3段构成一个5分钟的中枢，这样也就可以解释成这是一个30分钟的中枢。」 | **逐句相合**：`cleanSplitRule` 将 9 段按 3+3+3 切为三块，三组各自满足 `Center.CanSeedCenter`（每 3 段构成一个本级中枢），且由 `cleanNine_coarsen_upper_seeds` 与 `cleanNine_ascend_upper_seeds`，三块粗化的三个上层段必然重合而成核（构成上一级别中枢）。 | **前提未被原文涉及，且结果与上层成枢表述不合**：原文此句以「每3段构成一个5分钟的中枢」为前提，对「9 段延伸同一首核但某 3 段自身不构成中枢」的情形原文未作交代；`cleanSplitRule` 退回现行记成上一层的一个段，没有在上一层立刻呈现为三段重合的大级别中枢，与该句「3个5分钟级别的走势重合就形成了」的形态表述不合。 |
| 第 3 句：「这种情况，只要对中枢延伸的数量进行限制，就可以消除多义性，一般来说，中枢的延伸不能超过5段，也就是一旦出现6段的延伸，加上形成中枢本身那三段，就构成更大级别的中枢了。」 | **相合**：由 `cleanSplit_carryBounded9` 保证任意合法块内单核连续延伸不超过 9 段（延伸不超过 5 段、第 6 段延伸到达即截断），由 `cleanSplit_online_timing_cleanNine` 保证在第 9 段到达时立即确认并产出三块，上一层立即可见更大级别中枢。 | **前半句相合，后半句在上一层表示上不合**：同样在第 9 段（3 段本体加 6 段延伸）截断，遵守了延伸数量上限，但只向上一层输出单个段（延续主干现行的表示缺口），未在上一层立刻构成更大级别中枢。 |

### 6.3 原文对「超过九段」（12 段、15 段等）的说法，以及 `cleanSplitRule` 在九段之后的处理

1. **全 108 课博文正本核查结果**：
   - 在 `033-第33课.md:16`（正文，界 `:52`）中，虽然第 1、2 句出现「9段以上」的措辞，但第 3 句紧接着以数量上限收束为「一般来说，中枢的延伸不能超过5段，也就是一旦出现6段的延伸，加上形成中枢本身那三段，就构成更大级别的中枢了」，即在 9 段处即已升格为大一级别中枢，并未进一步给出 12 段、15 段仍绑定同一旧核继续按每 3 段另算第 4 个、第 5 个小中枢的规则或算例。
   - 在 `092-第92课.md:22`（正文，界 `:44`，四步核对通过：行首为「当然，」，无编者注，无行内注）中，原文逐字为：
     > 当然，只要有波动，就可以用类似中枢、走势类型之类的手段去分析，不过Zn的数量不会过于庞大，不会超过9个数据，超过了，次级别就要升级了，所以这样的分析意义不大。
     同样明言超过 9 即已升级，不再按原级延伸继续计数。
   - 在全 108 课正文界之前全文检索「12段」「十二段」「15段」「十五段」「27段」「二十七段」，均无用于规定单一中枢超过 9 段延伸后按每 3 段继续切分的正文语句。正文界之后的答疑与解盘（如 `032-第32课.md:165/167`「延伸不能超过9个次级别，否则就变成更大级别的」、`064-第64课.md:46/477`「如果超过9段，则可以根据结合律看做更大一级别的中枢」，均为二级旁证）也只定性说明超过 9 段即升级为大一级别中枢，未规定第 10 至 12 段或第 13 至 15 段应继续按旧核每 3 段切块还是从第 9 段后重新起算。
2. **`cleanSplitRule` 在九段之后的段上如何处理**：
   - `cleanSplitRule` 沿用主干的 `RestartPolicy.afterNine`：无论前 9 段走洁净三分还是非洁净保持一块，均在 `seed + 9` 处结束该九段窗口并回到 `.fresh` 状态，从 `seed + 9` 起重新搜索 `firstSeedFrom xs (seed + 9)` 并建立**新核**，不再继续沿用第 `seed` 处的旧核。
   - 因此，若走势继续围绕同一旧核震荡到第 12 段或第 15 段，`cleanSplitRule` **不会**在满 12 段时自动切出第 4 个 3 段块，也**不会**在满 15 段时自动切出第 5 个 3 段块：
     - 内核见证 `wEOverNine_spec`（`[0, 1, 0, 1, ...]` 连续交替震荡）固定了精确行为：
       - 12 段时，规范塔为 `[[0, 3, 6, 9]]`（第 10 至 12 段 `[9, 12)` 虽成新核但尚未脱核也未满新核 9 段，不结第 4 块）；
       - 15 段时，规范塔仍为 `[[0, 3, 6, 9]]`（第 10 至 15 段围绕新核延伸 6 段仍未脱核也未满 9 段，不结块）；
       - 直到第 18 段时，后 9 段 `[9, 18)` 自身再次满足洁净九段条件，规范塔才推进为 `[[0, 3, 6, 9, 12, 15, 18]]`（若第 10 至 17 段期间脱离新核或触发途径二，则按新核提前结块）。
     - 在上一层（第 1 层）视角下，前 9 段已构成 3 个上层段并形成上层中枢核，第 10 段及以后若在新一轮结成新块，新块粗化成的上层段便作为该上层中枢的第 4 段延伸或离开段参与上层判定，而非把底层第 10 至 12 段继续当作原级九段延伸的延续。

## 七、每条定理的陈述原文

### 模块 `ChanExplore.CleanSplit2476.Defs` (`formal_math/ChanExplore/CleanSplit2476/Defs.lean`)

（本模块仅包含定义，不含公开定理。）

### 模块 `ChanExplore.CleanSplit2476.Laws` (`formal_math/ChanExplore/CleanSplit2476/Laws.lean`)

共 46 条公开定理：

```lean
theorem canSeedCenter_prefix {xs ys : List (Seg P)} (h : xs <+: ys) {k : Nat}
    (hk : k + 3 ≤ xs.length) :
    Center.CanSeedCenter ys k = Center.CanSeedCenter xs k

theorem cleanNineAt_imp_nineAt {xs : List (Seg P)} {seed : Nat}
    (h : cleanNineAt xs seed = true) : nineAt xs seed = true

theorem cleanNineAt_imp_window9 {xs : List (Seg P)} {seed : Nat}
    (h : cleanNineAt xs seed = true) : (Center.window? xs seed (seed + 9)).isSome = true

theorem cleanNineAt_imp_seeds {xs : List (Seg P)} {seed : Nat}
    (h : cleanNineAt xs seed = true) :
    Center.CanSeedCenter xs seed = true ∧
    Center.CanSeedCenter xs (seed + 3) = true ∧
    Center.CanSeedCenter xs (seed + 6) = true

theorem cleanNineAt_prefix {xs ys : List (Seg P)} (h : xs <+: ys) {seed : Nat}
    (hb : seed + 9 ≤ xs.length) :
    cleanNineAt ys seed = cleanNineAt xs seed

theorem extRun_prefix_of_lt {xs ys : List (Seg P)} (h : xs <+: ys) {s : Nat}
    (hs : (Center.window? xs s (s + 3)).isSome = true)
    (hlt : s + extRun xs s < xs.length) :
    extRun ys s = extRun xs s

theorem window?_eq_some_of_extRun {xs : List (Seg P)} {s j : Nat} {z : Center P}
    (hw : Center.window? xs s j = some z) : j ≤ s + extRun xs s

theorem canSeedCenter_mapEmb (f : OrderEmb P Q) (xs : List (Seg P)) (k : Nat) :
    Center.CanSeedCenter (xs.map (Seg.mapEmb f)) k = Center.CanSeedCenter xs k

theorem cleanNineAt_mapEmb (f : OrderEmb P Q) (xs : List (Seg P)) (seed : Nat) :
    cleanNineAt (xs.map (Seg.mapEmb f)) seed = cleanNineAt xs seed

theorem canSeedCenter_dual (xs : List (Seg P)) (k : Nat) :
    Center.CanSeedCenter (xs.map dualSeg) k = Center.CanSeedCenter xs k

theorem cleanNineAt_dual (xs : List (Seg P)) (seed : Nat) :
    cleanNineAt (xs.map dualSeg) seed = cleanNineAt xs seed

theorem stepCleanSplitState_valid (xs : List (Seg P)) {st : CleanSplitState} {cur next : Nat}
    (hv : st.Valid xs cur) :
    (stepCleanSplitState xs st cur next).Valid xs next

theorem walkCleanSplitState_valid (xs : List (Seg P)) :
    ∀ (l : List Nat) (st : CleanSplitState),
      (match l with | [] => True | i :: _ => st.Valid xs i) →
      (match l.getLast? with | none => True | some last => (walkCleanSplitState xs st l).Valid xs last)

theorem evalCleanSplitState_valid (xs : List (Seg P)) (past : List Nat) (i : Nat) :
    (evalCleanSplitState xs past i).Valid xs i

theorem stepCleanSplitState_prefix {xs ys : List (Seg P)} (h : xs <+: ys)
    {st : CleanSplitState} {cur next : Nat}
    (hne : stepCleanSplitState xs st cur next ≠ .invalid) :
    stepCleanSplitState ys st cur next = stepCleanSplitState xs st cur next

theorem walkCleanSplitState_invalid (xs : List (Seg P)) :
    ∀ l : List Nat, walkCleanSplitState xs .invalid l = .invalid

theorem walkCleanSplitState_prefix {xs ys : List (Seg P)} (h : xs <+: ys) :
    ∀ (st : CleanSplitState) (l : List Nat),
      walkCleanSplitState xs st l ≠ .invalid →
      walkCleanSplitState ys st l = walkCleanSplitState xs st l

theorem evalCleanSplitState_prefix {xs ys : List (Seg P)} (h : xs <+: ys)
    {past : List Nat} {i : Nat}
    (hne : evalCleanSplitState xs past i ≠ .invalid) :
    evalCleanSplitState ys past i = evalCleanSplitState xs past i

theorem stepCleanSplitState_mapEmb (f : OrderEmb P Q) (xs : List (Seg P))
    (st : CleanSplitState) (cur next : Nat) :
    stepCleanSplitState (xs.map (Seg.mapEmb f)) st cur next =
      stepCleanSplitState xs st cur next

theorem walkCleanSplitState_mapEmb (f : OrderEmb P Q) (xs : List (Seg P)) :
    ∀ (st : CleanSplitState) (l : List Nat),
      walkCleanSplitState (xs.map (Seg.mapEmb f)) st l = walkCleanSplitState xs st l

theorem evalCleanSplitState_mapEmb (f : OrderEmb P Q) (xs : List (Seg P))
    (past : List Nat) (i : Nat) :
    evalCleanSplitState (xs.map (Seg.mapEmb f)) past i = evalCleanSplitState xs past i

theorem stepCleanSplitState_dual (xs : List (Seg P))
    (st : CleanSplitState) (cur next : Nat) :
    stepCleanSplitState (xs.map dualSeg) st cur next =
      stepCleanSplitState xs st cur next

theorem walkCleanSplitState_dual (xs : List (Seg P)) :
    ∀ (st : CleanSplitState) (l : List Nat),
      walkCleanSplitState (xs.map dualSeg) st l = walkCleanSplitState xs st l

theorem evalCleanSplitState_dual (xs : List (Seg P)) (past : List Nat) (i : Nat) :
    evalCleanSplitState (xs.map dualSeg) past i = evalCleanSplitState xs past i

theorem cleanSplitScore_le_two {xs : List (Seg P)} {past : List Nat} {i j sc : Nat}
    (h : cleanSplitScore xs past i j = some sc) : sc ≤ 2

theorem cleanSplit_contracts : LawContracts cleanSplitRule.{u}

theorem cleanSplit_seeded : LawSeeded cleanSplitRule.{u}

theorem cleanSplit_minThree : MinThree cleanSplitRule.{u}

theorem cleanSplitClass_mapEmb (f : OrderEmb P Q) (xs : List (Seg P))
    (past : List Nat) (i j : Nat) :
    cleanSplitClass (xs.map (Seg.mapEmb f)) past i j = cleanSplitClass xs past i j

theorem cleanSplitScore_mapEmb (f : OrderEmb P Q) (xs : List (Seg P))
    (past : List Nat) (i j : Nat) :
    cleanSplitScore (xs.map (Seg.mapEmb f)) past i j = cleanSplitScore xs past i j

theorem cleanSplitConfirmed_mapEmb (f : OrderEmb P Q) (xs : List (Seg P))
    (past : List Nat) (i j : Nat) :
    cleanSplitConfirmed (xs.map (Seg.mapEmb f)) past i j = cleanSplitConfirmed xs past i j

theorem cleanSplit_orderInvariant : LawOrderInvariant cleanSplitRule.{u}

theorem cleanSplitClass_dual (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    cleanSplitClass (xs.map dualSeg) past i j = cleanSplitClass xs past i j

theorem cleanSplitScore_dual (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    cleanSplitScore (xs.map dualSeg) past i j = cleanSplitScore xs past i j

theorem cleanSplitConfirmed_dual (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    cleanSplitConfirmed (xs.map dualSeg) past i j = cleanSplitConfirmed xs past i j

theorem cleanSplit_mirrorInvariant : LawMirrorInvariant cleanSplitRule.{u}

theorem cleanSplit_det : DeterministicRule cleanSplitRule.{u}

theorem window9_none_of_earlyTimingPullback {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {seed j : Nat}
    (hno9 : (Center.window? xs seed (seed + 9)).isSome = false)
    (hpb : earlyTimingPullback xs seed j = true) :
    (Center.window? ys seed (seed + 9)).isSome = false

theorem cleanSplit_stable : LawStable cleanSplitRule.{u}

theorem cleanSplit_interfaceLaws : InterfaceLaws cleanSplitRule.{u}

theorem cleanSplit_localCanonical_unique (dir : CoarseDirPolicy) (base : AltSeq P) :
    LocalCanonicalUnique cleanSplitRule.{u} dir base

theorem cleanSplit_localCanonical_exists_eq (dir : CoarseDirPolicy) (base : AltSeq P) :
    ∃ a : LocalCanonicalDecomp cleanSplitRule.{u} dir base,
      ∀ b : LocalCanonicalDecomp cleanSplitRule.{u} dir base, a = b

theorem cleanSplit_canonicalUniqueSpec (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P) :
    CanonicalUniqueSpec cleanSplitRule.{u} dir extractBase

theorem cleanSplit_online_timing_cleanNine (k : Nat) (xs : List (Seg P)) (past : List Nat)
    {i seed : Nat}
    (hst : evalCleanSplitState xs past i = .fresh)
    (hseed : firstSeedFrom xs i = some seed)
    (hclean : cleanNineAt xs seed = true) :
    cleanSplitRule.rank k xs past i (seed + 3) = some 2 ∧
    cleanSplitRule.confirmed k xs past i (seed + 3) = true ∧
    cleanSplitRule.rank k xs (i :: past) (seed + 3) (seed + 6) = some 2 ∧
    cleanSplitRule.confirmed k xs (i :: past) (seed + 3) (seed + 6) = true ∧
    cleanSplitRule.rank k xs ((seed + 3) :: i :: past) (seed + 6) (seed + 9) = some 2 ∧
    cleanSplitRule.confirmed k xs ((seed + 3) :: i :: past) (seed + 6) (seed + 9) = true

theorem cleanSplit_eq_carry_of_not_cleanNine (k : Nat) (xs : List (Seg P)) (past : List Nat)
    (i j : Nat)
    (hst : evalCleanSplitState xs past i = .fresh)
    (hnot : isCleanNineUpgradeAt xs i = false) :
    cleanSplitRule.rank k xs past i j = (carryNineRule CarryNineParams.default).rank k xs past i j ∧
    cleanSplitRule.confirmed k xs past i j = (carryNineRule CarryNineParams.default).confirmed k xs past i j

theorem cleanSplit_carryBounded9 : CarryBoundedProp cleanSplitRule.{u} 9
```

### 模块 `ChanExplore.CleanSplit2476.Relations` (`formal_math/ChanExplore/CleanSplit2476/Relations.lean`)

共 31 条公开定理：

```lean
theorem mem_takeWhile_eq_true {α : Type _} {p : α → Bool} :
    ∀ {l : List α} {x : α}, x ∈ l.takeWhile p → p x = true

theorem list_findSome?_eq_none {α β : Type _} {f : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = none) → l.findSome? f = none

theorem walkCleanSplitState_snoc (xs : List (Seg P)) :
    ∀ (st : CleanSplitState) (l : List Nat) (a b : Nat),
      walkCleanSplitState xs st (l ++ [a, b]) =
        stepCleanSplitState xs (walkCleanSplitState xs st (l ++ [a])) a b

theorem evalCleanSplitState_cons (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    evalCleanSplitState xs (i :: past) j =
      stepCleanSplitState xs (evalCleanSplitState xs past i) i j

theorem walkRegroupState_snoc (xs : List (Seg P)) :
    ∀ (st : RegroupState) (l : List Nat) (a b : Nat),
      walkRegroupState xs st (l ++ [a, b]) =
        stepRegroupState xs (walkRegroupState xs st (l ++ [a])) a b

theorem evalRegroupState_cons (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    evalRegroupState xs (i :: past) j =
      stepRegroupState xs (evalRegroupState xs past i) i j

theorem walkDropState_snoc (xs : List (Seg P)) :
    ∀ (st : DropState) (l : List Nat) (a b : Nat),
      walkDropState xs st (l ++ [a, b]) =
        stepDropState xs (walkDropState xs st (l ++ [a])) a b

theorem evalDropState_cons (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    evalDropState xs (i :: past) j =
      stepDropState xs (evalDropState xs past i) i j

theorem winners_eq_of_rank_eq {r1 r2 : BlockRule.{u}} {k : Nat} {xs : List (Seg P)}
    {p1 p2 : List Nat} {i : Nat}
    (h : ∀ j, r1.rank k xs p1 i j = r2.rank k xs p2 i j) :
    r1.ends k xs p1 i = r2.ends k xs p2 i ∧ winners r1 k xs p1 i = winners r2 k xs p2 i

theorem window?_extRun_isSome {xs : List (Seg P)} {seed j : Nat} {z : Center P}
    (hw : Center.window? xs seed j = some z) :
    (Center.window? xs seed (seed + extRun xs seed)).isSome = true

theorem window9_of_window_ge9 {xs : List (Seg P)} {s u : Nat} {zu : Center P}
    (hwu : Center.window? xs s u = some zu) (hge : s + 9 ≤ u) :
    (Center.window? xs s (s + 9)).isSome = true

theorem earlyTimingPullback_false_of_window9 {xs : List (Seg P)} {seed t : Nat}
    (hw9 : (Center.window? xs seed (seed + 9)).isSome = true)
    (hlt : t < seed + 9) :
    earlyTimingPullback xs seed t = false

theorem carryNine_unique_winner_of_window9 (k : Nat) (xs : List (Seg P)) (past : List Nat)
    {i seed : Nat}
    (hs : firstSeedFrom xs i = some seed)
    (hw9 : (Center.window? xs seed (seed + 9)).isSome = true) :
    winners (carryNineRule CarryNineParams.default) k xs past i = [seed + 9]

theorem winners_singleton_of_unique_rank {r : BlockRule.{u}} {k : Nat} {xs : List (Seg P)}
    {past : List Nat} {i j sc : Nat}
    (hij : i < j) (hjlen : j ≤ xs.length)
    (hr : r.rank k xs past i j = some sc)
    (honly : ∀ t, t ≠ j → r.rank k xs past i t = none) :
    winners r k xs past i = [j]

theorem extRun_lt_len_of_carry_rank {xs : List (Seg P)} {past : List Nat} {i j seed sc : Nat}
    (hs : firstSeedFrom xs i = some seed)
    (hno9 : (Center.window? xs seed (seed + 9)).isSome = false)
    (hr : (carryNineRule CarryNineParams.default).rank 0 xs past i j = some sc) :
    seed + extRun xs seed < xs.length

theorem cleanSplit_walk_expand_carry (k : Nat) (xs : List (Seg P)) :
    ∀ {pCarry pClean : List Nat} {i : Nat} {tailCarry : List Nat},
      evalCleanSplitState xs pClean i = .fresh →
      Walk (carryNineRule CarryNineParams.default) k xs pCarry i tailCarry →
      Walk cleanSplitRule k xs pClean i (expandCleanNineSplits xs (i :: tailCarry)).tail

theorem collapse_expand_of_carry_walk (k : Nat) (xs : List (Seg P)) :
    ∀ {p : List Nat} {i : Nat} {tail : List Nat},
      Walk (carryNineRule CarryNineParams.default) k xs p i tail →
      collapseCleanNineSplits xs (expandCleanNineSplits xs (i :: tail)) = i :: tail

theorem cleanSplit_stage_expand_collapse (k : Nat) (xs : List (Seg P)) {lcCarry lcClean : List Nat}
    (hCarry : DeterministicBlocks (carryNineRule CarryNineParams.default) k xs lcCarry = true)
    (hClean : DeterministicBlocks cleanSplitRule k xs lcClean = true) :
    lcClean = expandCleanNineSplits xs lcCarry ∧
    collapseCleanNineSplits xs lcClean = lcCarry

theorem cleanSplit_l0_collapse_carry (dir : CoarseDirPolicy) (base : AltSeq P)
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir base)
    (tClean : LocalCanonicalDecomp cleanSplitRule dir base) :
    tClean.val.cuts[0]? = tCarry.val.cuts[0]?.map (expandCleanNineSplits base.items) ∧
    tCarry.val.cuts[0]? = tClean.val.cuts[0]?.map (collapseCleanNineSplits base.items)

theorem cleanSplit_eq_carry_tower_iff (dir : CoarseDirPolicy) (base : AltSeq P)
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir base)
    (tClean : LocalCanonicalDecomp cleanSplitRule dir base)
    {levels : List (Stage P × List Nat)} {top : Stage P}
    (hstages : tCarry.val.stages? = some (levels, top)) :
    tClean.val.cuts = tCarry.val.cuts ↔
      ∀ entry ∈ levels, ∀ i ∈ entry.2.dropLast, isCleanNineUpgradeAt entry.1.items i = false

theorem cleanSplit_eq_carry_tower_of_noCleanNine (dir : CoarseDirPolicy) (base : AltSeq P)
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir base)
    (tClean : LocalCanonicalDecomp cleanSplitRule dir base)
    {levels : List (Stage P × List Nat)} {top : Stage P}
    (hstages : tCarry.val.stages? = some (levels, top))
    (hno : ∀ entry ∈ levels, NoCleanNineStage entry.1.items) :
    tClean.val.cuts = tCarry.val.cuts

theorem cleanNineStage_walks_agree (k : Nat) (xs : List (Seg P)) (hclean : CleanNineStage xs) :
    ∀ {pClean : List Nat} {i : Nat} {tail : List Nat},
      evalCleanSplitState xs pClean i = .fresh →
      evalRegroupState xs pClean i = .fresh →
      evalDropState xs pClean i = .ready i →
      Walk cleanSplitRule k xs pClean i tail →
      Walk regroupRule k xs pClean i tail ∧ Walk dropRule k xs pClean i tail

theorem cleanSplit_regroup_drop_stage_eq_of_cleanNine (k : Nat) (xs : List (Seg P))
    (hclean : CleanNineStage xs) {lcClean lcRegroup lcDrop : List Nat}
    (h1 : DeterministicBlocks cleanSplitRule k xs lcClean = true)
    (h2 : DeterministicBlocks regroupRule k xs lcRegroup = true)
    (h3 : DeterministicBlocks dropRule k xs lcDrop = true) :
    lcClean = lcRegroup ∧ lcClean = lcDrop

theorem cleanSplit_regroup_drop_l0_eq_of_cleanNine (dir : CoarseDirPolicy) (base : AltSeq P)
    (hclean : CleanNineStage base.items)
    (tClean : LocalCanonicalDecomp cleanSplitRule dir base)
    (tRegroup : LocalCanonicalDecomp regroupRule dir base)
    (tDrop : LocalCanonicalDecomp dropRule dir base) :
    tClean.val.cuts[0]? = tRegroup.val.cuts[0]? ∧
    tClean.val.cuts[0]? = tDrop.val.cuts[0]?

theorem cleanSplit_regroup_drop_tower_eq_of_cleanNine (dir : CoarseDirPolicy) (base : AltSeq P)
    (tClean : LocalCanonicalDecomp cleanSplitRule dir base)
    (tRegroup : LocalCanonicalDecomp regroupRule dir base)
    (tDrop : LocalCanonicalDecomp dropRule dir base)
    {levels : List (Stage P × List Nat)} {top : Stage P}
    (hstages : tClean.val.stages? = some (levels, top))
    (hclean_lv : ∀ entry ∈ levels, CleanNineStage entry.1.items)
    (hclean_top : CleanNineStage top.items) :
    tClean.val.cuts = tRegroup.val.cuts ∧ tClean.val.cuts = tDrop.val.cuts

theorem cleanNine_coarsen_upper_seeds (xs : List (Seg P)) {i s : Nat} (his : i ≤ s)
    (hclean : cleanNineAt xs s = true) (dir : CoarseDirPolicy) :
    ∃ g1 g2 g3 : Seg P,
      BlockRule.coarsen xs i (s + 3) dir = some g1 ∧
      BlockRule.coarsen xs (s + 3) (s + 6) dir = some g2 ∧
      BlockRule.coarsen xs (s + 6) (s + 9) dir = some g3 ∧
      Center.CanSeedCenter [g1, g2, g3] 0 = true ∧
      (Center.window? [g1, g2, g3] 0 3).isSome = true

theorem cleanNine_ascend_upper_seeds (st : Stage P) (dir : CoarseDirPolicy)
    {row lc : List Nat} {up : Stage P} {m i s : Nat}
    (hasc : st.ascend dir row = some (lc, up))
    (hm3 : m + 3 < lc.length)
    (hi : lc[m]'(by omega) = i)
    (h1 : lc[m + 1]'(by omega) = s + 3)
    (h2 : lc[m + 2]'(by omega) = s + 6)
    (h3 : lc[m + 3]'hm3 = s + 9)
    (his : i ≤ s)
    (hclean : cleanNineAt st.items s = true) :
    Center.CanSeedCenter up.items m = true ∧
    (Center.window? up.items m (m + 3)).isSome = true

theorem zigzag_window9_imp_nineAt (z : Zigzag P) {s : Nat}
    (hw9 : (Center.window? z.val.items s (s + 9)).isSome = true) :
    nineAt z.val.items s = true

theorem zigzag_window9_imp_mid_seed (z : Zigzag P) {s : Nat}
    (hw9 : (Center.window? z.val.items s (s + 9)).isSome = true) :
    Center.CanSeedCenter z.val.items (s + 3) = true

theorem zigzag_len_le_12_no_l1_cuts (z : Zigzag P) (hlen : z.val.items.length ≤ 12)
    (dir : CoarseDirPolicy)
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir z.val)
    (tClean : LocalCanonicalDecomp cleanSplitRule dir z.val) :
    tCarry.val.cuts[1]? = none ∧ tClean.val.cuts[1]? = none

theorem expandCleanNineSplits_even_block_count_eq (xs : List (Seg P)) :
    ∀ l : List Nat,
      ((expandCleanNineSplits xs l).zip (expandCleanNineSplits xs l).tail).countP
        (fun p => decide ((p.2 - p.1) % 2 = 0)) =
      (l.zip l.tail).countP (fun p => decide ((p.2 - p.1) % 2 = 0))
```

### 模块 `ChanExplore.CleanSplit2476.Witnesses` (`formal_math/ChanExplore/CleanSplit2476/Witnesses.lean`)

共 16 条公开定理：

```lean
theorem cleanSplit_eq_carry_of_len_le_8 {P : Type u} [LinearOrder P]
    (dir : CoarseDirPolicy) (base : AltSeq P)
    (hlen : base.items.length ≤ 8)
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir base)
    (tClean : LocalCanonicalDecomp cleanSplitRule dir base) :
    tClean.val.cuts = tCarry.val.cuts

theorem mkLocalCanonicalOfCuts_cuts (r : BlockRule.{0}) (dir : CoarseDirPolicy) (base : AltSeq Nat)
    (rows : List (List Nat)) (hrows hnest hreal hval hcan) :
    (mkLocalCanonicalOfCuts r dir base rows hrows hnest hreal hval hcan).val.cuts = rows

theorem carry_unique_cuts_of_witness (dir : CoarseDirPolicy) (base : AltSeq Nat)
    (rows : List (List Nat))
    (hrows : rows.all (fun row => decide (2 ≤ row.length) &&
      decide (row.IsChain (· < ·)) &&
      row.all (fun x => decide (x ≤ base.items.length)) &&
      decide (row.head? = some 0)) = true)
    (hnest : (rows.zip rows.tail).all (fun p => p.2.all (fun j => p.1.contains j)) = true)
    (hreal : (realize dir (Stage.bottom base) rows).isSome = true)
    (hval : ValidDecomp (mkTowerOfCuts (carryNineRule CarryNineParams.default) dir base rows hrows hnest hreal) = true)
    (hcan : IsLocalCanonical (mkTowerOfCuts (carryNineRule CarryNineParams.default) dir base rows hrows hnest hreal) = true)
    (t : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir base) :
    t.val.cuts = rows

theorem cleanSplit_unique_cuts_of_witness (dir : CoarseDirPolicy) (base : AltSeq Nat)
    (rows : List (List Nat))
    (hrows : rows.all (fun row => decide (2 ≤ row.length) &&
      decide (row.IsChain (· < ·)) &&
      row.all (fun x => decide (x ≤ base.items.length)) &&
      decide (row.head? = some 0)) = true)
    (hnest : (rows.zip rows.tail).all (fun p => p.2.all (fun j => p.1.contains j)) = true)
    (hreal : (realize dir (Stage.bottom base) rows).isSome = true)
    (hval : ValidDecomp (mkTowerOfCuts cleanSplitRule dir base rows hrows hnest hreal) = true)
    (hcan : IsLocalCanonical (mkTowerOfCuts cleanSplitRule dir base rows hrows hnest hreal) = true)
    (t : LocalCanonicalDecomp cleanSplitRule dir base) :
    t.val.cuts = rows

theorem wC1ShortestL0Diff9_spec
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment wC1Zigzag9.val)
    (tClean : LocalCanonicalDecomp cleanSplitRule .firstSegment wC1Zigzag9.val) :
    wC1Zigzag9.val.items.length = 9 ∧
    cleanNineAt wC1Zigzag9.val.items 0 = true ∧
    tCarry.val.cuts = [[0, 9]] ∧
    tClean.val.cuts = [[0, 3, 6, 9]] ∧
    evalTowerCuts regroupRule .firstSegment wC1Zigzag9.val = [[0, 3, 6, 9]] ∧
    evalTowerCuts dropRule .firstSegment wC1Zigzag9.val = [[0, 3, 6, 9]]

theorem wC2NonClean9_spec
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment wC2NonClean9.val)
    (tClean : LocalCanonicalDecomp cleanSplitRule .firstSegment wC2NonClean9.val) :
    wC2NonClean9.val.items.length = 9 ∧
    nineAt wC2NonClean9.val.items 0 = true ∧
    Center.CanSeedCenter wC2NonClean9.val.items 0 = true ∧
    Center.CanSeedCenter wC2NonClean9.val.items 3 = true ∧
    Center.CanSeedCenter wC2NonClean9.val.items 6 = false ∧
    cleanNineAt wC2NonClean9.val.items 0 = false ∧
    tCarry.val.cuts = [[0, 9]] ∧
    tClean.val.cuts = [[0, 9]] ∧
    (∃ tR : LocalCanonicalDecomp regroupRule .firstSegment wC2NonClean9.val, tR.val.cuts = []) ∧
    (∃ tD : LocalCanonicalDecomp dropRule .firstSegment wC2NonClean9.val, tD.val.cuts = [[0, 3, 6]]) ∧
    evalTowerCuts regroupRule .firstSegment wC2NonClean9.val = [] ∧
    evalTowerCuts dropRule .firstSegment wC2NonClean9.val = [[0, 3, 6]]

theorem wC2NonClean11_spec
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment wC2NonClean11.val)
    (tClean : LocalCanonicalDecomp cleanSplitRule .firstSegment wC2NonClean11.val) :
    wC2NonClean11.val.items.length = 11 ∧
    nineAt wC2NonClean11.val.items 0 = true ∧
    cleanNineAt wC2NonClean11.val.items 0 = false ∧
    tCarry.val.cuts = [[0, 9]] ∧
    tClean.val.cuts = [[0, 9]] ∧
    (∃ tR : LocalCanonicalDecomp regroupRule .firstSegment wC2NonClean11.val, tR.val.cuts = [[0, 3, 6, 11]]) ∧
    (∃ tD : LocalCanonicalDecomp dropRule .firstSegment wC2NonClean11.val, tD.val.cuts = [[0, 3, 6]]) ∧
    evalTowerCuts regroupRule .firstSegment wC2NonClean11.val = [[0, 3, 6, 11]] ∧
    evalTowerCuts dropRule .firstSegment wC2NonClean11.val = [[0, 3, 6]]

theorem wC2NonClean13DropSkip_spec
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment wC2NonClean13.val)
    (tClean : LocalCanonicalDecomp cleanSplitRule .firstSegment wC2NonClean13.val) :
    wC2NonClean13.val.items.length = 13 ∧
    nineAt wC2NonClean13.val.items 0 = true ∧
    Center.CanSeedCenter wC2NonClean13.val.items 0 = true ∧
    Center.CanSeedCenter wC2NonClean13.val.items 3 = true ∧
    Center.CanSeedCenter wC2NonClean13.val.items 6 = false ∧
    tCarry.val.cuts = [[0, 9, 12]] ∧
    tClean.val.cuts = [[0, 9, 12]] ∧
    (∃ tR : LocalCanonicalDecomp regroupRule .firstSegment wC2NonClean13.val, tR.val.cuts = [[0, 3, 6, 11]]) ∧
    (∃ tD : LocalCanonicalDecomp dropRule .firstSegment wC2NonClean13.val, tD.val.cuts = [[0, 3, 6, 12]]) ∧
    evalTowerCuts regroupRule .firstSegment wC2NonClean13.val = [[0, 3, 6, 11]] ∧
    evalTowerCuts dropRule .firstSegment wC2NonClean13.val = [[0, 3, 6, 12]]

theorem wC2UpperMidFail9_spec :
    wC2UpperMidFail9.length = 9 ∧
    (Center.window? wC2UpperMidFail9 0 9).isSome = true ∧
    nineAt wC2UpperMidFail9 0 = true ∧
    Center.CanSeedCenter wC2UpperMidFail9 0 = true ∧
    Center.CanSeedCenter wC2UpperMidFail9 3 = false ∧
    Center.CanSeedCenter wC2UpperMidFail9 6 = true ∧
    cleanNineAt wC2UpperMidFail9 0 = false ∧
    evalLocalRow (carryNineRule CarryNineParams.default) 1 wC2UpperMidFail9 = [0, 9] ∧
    evalLocalRow cleanSplitRule 1 wC2UpperMidFail9 = [0, 9] ∧
    evalLocalRow regroupRule 1 wC2UpperMidFail9 = [0] ∧
    evalLocalRow dropRule 1 wC2UpperMidFail9 = [0, 3, 9]

theorem wC2UpperMidLastFail9_spec :
    wC2UpperMidLastFail9.length = 9 ∧
    (Center.window? wC2UpperMidLastFail9 0 9).isSome = true ∧
    nineAt wC2UpperMidLastFail9 0 = true ∧
    Center.CanSeedCenter wC2UpperMidLastFail9 0 = true ∧
    Center.CanSeedCenter wC2UpperMidLastFail9 3 = false ∧
    Center.CanSeedCenter wC2UpperMidLastFail9 6 = false ∧
    cleanNineAt wC2UpperMidLastFail9 0 = false ∧
    evalLocalRow (carryNineRule CarryNineParams.default) 1 wC2UpperMidLastFail9 = [0, 9] ∧
    evalLocalRow cleanSplitRule 1 wC2UpperMidLastFail9 = [0, 9] ∧
    evalLocalRow regroupRule 1 wC2UpperMidLastFail9 = [0] ∧
    evalLocalRow dropRule 1 wC2UpperMidLastFail9 = [0, 3]

theorem wC3UpperWindow9NotNineAt_spec :
    wC3UpperWindow9NotNineAt.length = 9 ∧
    (Center.window? wC3UpperWindow9NotNineAt 0 9).isSome = true ∧
    Center.CanSeedCenter wC3UpperWindow9NotNineAt 0 = true ∧
    Center.CanSeedCenter wC3UpperWindow9NotNineAt 3 = true ∧
    Center.CanSeedCenter wC3UpperWindow9NotNineAt 6 = true ∧
    nineAt wC3UpperWindow9NotNineAt 0 = false ∧
    cleanNineAt wC3UpperWindow9NotNineAt 0 = false ∧
    cleanSplitRule.rank 1 wC3UpperWindow9NotNineAt [] 0 9 = some 0 ∧
    cleanSplitRule.confirmed 1 wC3UpperWindow9NotNineAt [] 0 9 = true ∧
    evalLocalRow (carryNineRule CarryNineParams.default) 1 wC3UpperWindow9NotNineAt = [0, 9] ∧
    evalLocalRow cleanSplitRule 1 wC3UpperWindow9NotNineAt = [0, 9] ∧
    evalLocalRow regroupRule 1 wC3UpperWindow9NotNineAt = [0] ∧
    evalLocalRow dropRule 1 wC3UpperWindow9NotNineAt = [0, 3, 6, 9]

theorem wC4ShortestL1Diff13_spec
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment wC4ShortestL1Diff13.val)
    (tClean : LocalCanonicalDecomp cleanSplitRule .firstSegment wC4ShortestL1Diff13.val) :
    wC4ShortestL1Diff13.val.items.length = 13 ∧
    tCarry.val.cuts = [[0, 9, 12]] ∧
    tClean.val.cuts = [[0, 3, 6, 9, 12], [0, 9]] ∧
    tCarry.val.cuts.length = 1 ∧
    tClean.val.cuts.length = 2 ∧
    tCarry.val.cuts[1]? = none ∧
    tClean.val.cuts[1]? = some [0, 9]

theorem wC4CarryDeeper23_spec
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment wC4CarryDeeper23.val)
    (tClean : LocalCanonicalDecomp cleanSplitRule .firstSegment wC4CarryDeeper23.val) :
    wC4CarryDeeper23.val.items.length = 23 ∧
    tCarry.val.cuts = [[0, 9, 12, 15, 18, 22], [0, 18]] ∧
    tClean.val.cuts = [[0, 3, 6, 9, 12, 15, 18, 22]] ∧
    tCarry.val.cuts.length = 2 ∧
    tClean.val.cuts.length = 1 ∧
    tCarry.val.cuts[1]? = some [0, 18] ∧
    tClean.val.cuts[1]? = none

theorem wC4IncompL1_25_spec
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment wC4IncompL1_25.val)
    (tClean : LocalCanonicalDecomp cleanSplitRule .firstSegment wC4IncompL1_25.val) :
    wC4IncompL1_25.val.items.length = 25 ∧
    tCarry.val.cuts = [[0, 9, 12, 19, 23], [0, 19]] ∧
    tClean.val.cuts = [[0, 3, 6, 9, 12, 19, 23], [0, 9]] ∧
    (¬ ∀ x ∈ [0, 19], x ∈ [0, 9]) ∧
    (¬ ∀ x ∈ [0, 9], x ∈ [0, 19])

theorem wC4UpperOnly41_spec
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment wC4UpperOnly41.val)
    (tClean : LocalCanonicalDecomp cleanSplitRule .firstSegment wC4UpperOnly41.val) :
    wC4UpperOnly41.val.items.length = 41 ∧
    tCarry.val.cuts = [[0, 4, 7, 10, 13, 21, 25, 28, 36, 39], [0, 39]] ∧
    tClean.val.cuts = [[0, 4, 7, 10, 13, 21, 25, 28, 36, 39], [0, 10, 25, 39]] ∧
    tCarry.val.cuts[0]? = tClean.val.cuts[0]? ∧
    tCarry.val.cuts[1]? ≠ tClean.val.cuts[1]?

theorem wEOverNine_spec
    (t12 : LocalCanonicalDecomp cleanSplitRule .firstSegment wEOverNine12.val)
    (t15 : LocalCanonicalDecomp cleanSplitRule .firstSegment wEOverNine15.val)
    (t18 : LocalCanonicalDecomp cleanSplitRule .firstSegment wEOverNine18.val) :
    wEOverNine12.val.items.length = 12 ∧
    t12.val.cuts = [[0, 3, 6, 9]] ∧
    wEOverNine15.val.items.length = 15 ∧
    t15.val.cuts = [[0, 3, 6, 9]] ∧
    wEOverNine18.val.items.length = 18 ∧
    t18.val.cuts = [[0, 3, 6, 9, 12, 15, 18]]
```

### 模块 `ChanExplore.CleanSplit2476.CrossCheck` (`formal_math/ChanExplore/CleanSplit2476/CrossCheck.lean`)

共 10 条公开定理：

```lean
theorem crosscheck_samples_1_10 :
    checkAllFourOnPrices [1, 0, 4, 2, 5, 4, 5, 3, 5, 0]
      ([], 0, false, true, false)
      ([], 0, false, true, false)
      ([], 0, false, true, false)
      ([], 0, false, true, false) = true ∧
    checkAllFourOnPrices [5, 10, 5, 8, 5, 9, 5, 7, 6, 9, 2]
      ([[0, 9]], 1, false, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [2, 1, 5, 3, 5, 1, 2, 1, 2, 1, 2, 1]
      ([[0, 8]], 1, false, true, true)
      ([[0, 8]], 1, false, true, true)
      ([[0, 8]], 1, false, true, true)
      ([[0, 8]], 1, false, true, true) = true ∧
    checkAllFourOnPrices [6, 2, 5, 1, 6, 4, 5, 0, 6, 5, 9, 7, 8]
      ([[0, 9]], 1, false, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [2, 1, 3, 0, 2, 0, 2, 1, 3, 0, 2, 1, 3, 0]
      ([[0, 9]], 1, false, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [2, 3, 1, 2, 1, 5, 3, 7, 2, 8, 6, 8, 5, 6, 0]
      ([[0, 8]], 1, false, true, true)
      ([[0, 8]], 1, false, true, true)
      ([[0, 8]], 1, false, true, true)
      ([[0, 8]], 1, false, true, true) = true ∧
    checkAllFourOnPrices [4, 5, 0, 1, 0, 2, 1, 4, 0, 1, 0, 3, 0, 1, 0, 1]
      ([[0, 10]], 1, false, true, true)
      ([[0, 4, 7, 10]], 1, true, false, true)
      ([[0, 4, 7, 10]], 1, true, false, true)
      ([[0, 4, 7, 10]], 1, true, false, true) = true ∧
    checkAllFourOnPrices [0, 5, 0, 3, 1, 9, 3, 7, 0, 4, 1, 6, 2, 5, 4, 5, 2]
      ([[0, 9]], 1, false, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [4, 2, 5, 2, 4, 2, 3, 0, 3, 0, 4, 0, 5, 2, 5, 4, 5, 1]
      ([[0, 9]], 1, false, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false)
      ([[0, 3, 6, 9]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [8, 5, 9, 8, 9, 7, 8, 0, 2, 1, 9, 3, 8, 6, 7, 2, 10, 5, 7, 3, 10]
      ([[0, 10, 19]], 1, false, false, true)
      ([[0, 10, 13, 16, 19]], 1, true, false, true)
      ([[0, 10, 13, 16, 19]], 1, true, false, true)
      ([[0, 10, 13, 16, 19]], 1, true, false, true) = true

theorem crosscheck_samples_11_20 :
    checkAllFourOnPrices [3, 5, 1, 2, 1, 4, 1, 4, 0, 2, 0, 4, 3, 4, 2, 4, 2, 3, 0, 1, 0, 3]
      ([[0, 10, 21]], 1, false, false, true)
      ([[0, 4, 7, 10, 21]], 1, true, false, true)
      ([[0, 4, 7, 10, 21]], 1, true, false, true)
      ([[0, 4, 7, 10, 21]], 1, true, false, true) = true ∧
    checkAllFourOnPrices [6, 10, 2, 5, 0, 8, 6, 8, 1, 6, 5, 10, 1, 7, 2, 6, 1, 7, 1, 9, 1, 8, 7, 10, 6]
      ([[0, 8, 17]], 1, false, false, true)
      ([[0, 8, 11, 14, 17]], 1, true, false, true)
      ([[0, 8, 11, 14, 17]], 1, true, false, true)
      ([[0, 8, 11, 14, 17]], 1, true, false, true) = true ∧
    checkAllFourOnPrices [4, 5, 1, 2, 1, 3, 0, 2, 1, 4, 0, 3, 1, 4, 2, 4, 3, 5, 3, 5, 2, 5, 2, 5, 2, 4]
      ([[0, 10, 19]], 1, false, false, true)
      ([[0, 4, 7, 10, 13, 16, 19]], 1, true, false, true)
      ([[0, 4, 7, 10, 13, 16, 19]], 1, true, false, true)
      ([[0, 4, 7, 10, 13, 16, 19]], 1, true, false, true) = true ∧
    checkAllFourOnPrices [9, 4, 10, 3, 4, 2, 9, 2, 10, 9, 10, 2, 8, 0, 4, 2, 5, 3, 5, 4, 7, 2, 4, 3, 9, 1, 6]
      ([[0, 9, 19]], 1, false, true, true)
      ([[0, 3, 6, 9, 13, 16, 19]], 1, true, false, true)
      ([[0, 3, 6, 9, 13, 16, 19]], 1, true, false, true)
      ([[0, 3, 6, 9, 13, 16, 19]], 1, true, false, true) = true ∧
    checkAllFourOnPrices [0, 5, 3, 4, 3, 4, 1, 5, 0, 3, 1, 5, 0, 2, 0, 2, 0, 4, 3, 5, 1, 3]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 3, 6, 9, 18]], 1, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 20]], 1, true, true, false)
      ([[0, 3, 6, 9, 12, 15]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [2, 3, 2, 3, 2, 5, 3, 5, 0, 2, 0, 4, 3, 4, 0, 3, 2, 5, 0, 2, 0, 2, 0, 1, 0, 4]
      ([[0, 9, 21]], 1, false, true, true)
      ([[0, 9, 21]], 1, false, true, true)
      ([[0, 3, 6, 11, 21]], 1, true, true, true)
      ([[0, 3, 6, 21]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [4, 5, 3, 5, 1, 4, 1, 5, 1, 4, 1, 2, 0, 4, 0, 2, 1, 2, 0, 4]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 15]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 15]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 15]], 2, true, true, false) = true ∧
    checkAllFourOnPrices [4, 1, 2, 0, 1, 0, 1, 0, 5, 2, 5, 1, 4, 2, 3, 0, 1, 0, 2, 0, 2, 0, 4, 3]
      ([[0, 9, 18, 22]], 1, true, true, true)
      ([[0, 9, 18, 22]], 1, true, true, true)
      ([[0, 3, 6, 11, 18, 22]], 1, true, true, true)
      ([[0, 3, 6, 18, 22]], 1, true, false, true) = true ∧
    checkAllFourOnPrices [1, 0, 1, 0, 5, 3, 4, 3, 4, 2, 4, 1, 3, 1, 4, 3, 5, 2, 3, 0, 1, 0, 5, 3]
      ([[0, 11, 20]], 1, false, true, false)
      ([[0, 11, 20]], 1, false, true, false)
      ([[0, 11, 14, 17, 22]], 1, true, true, false)
      ([[0, 11, 14, 17]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [5, 10, 2, 6, 4, 9, 6, 10, 1, 5, 3, 5, 3, 7, 1, 3, 1, 5, 3, 10, 8, 9, 4]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 9, 12, 15, 18]], 1, true, true, false)
      ([[0, 3, 6, 11, 22]], 1, true, true, false)
      ([[0, 3, 6, 12, 15, 18]], 1, true, false, true) = true

theorem crosscheck_samples_21_30 :
    checkAllFourOnPrices [5, 4, 5, 1, 4, 2, 4, 3, 5, 4, 5, 0, 2, 0, 3, 0, 2, 1, 2, 0]
      ([[0, 9, 19]], 1, false, true, true)
      ([[0, 3, 6, 9, 13, 16, 19], [0, 16]], 2, true, false, true)
      ([[0, 3, 6, 9, 13, 16, 19], [0, 16]], 2, true, false, true)
      ([[0, 3, 6, 9, 13, 16, 19], [0, 16]], 2, true, false, true) = true ∧
    checkAllFourOnPrices [3, 4, 3, 5, 4, 5, 4, 5, 1, 5, 3, 5, 2, 3, 1, 3, 2, 4, 3, 4, 0, 2, 1, 2]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 12]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 12]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 12]], 2, true, true, false) = true ∧
    checkAllFourOnPrices [7, 8, 3, 6, 0, 3, 1, 3, 2, 7, 6, 8, 3, 8, 3, 4, 1]
      ([[0, 10, 14]], 1, false, false, true)
      ([[0, 10, 14]], 1, false, false, true)
      ([[0, 4, 7, 12]], 1, true, false, true)
      ([[0, 4, 7, 14]], 1, true, false, true) = true ∧
    checkAllFourOnPrices [5, 0, 3, 0, 1, 0, 2, 1, 5, 3, 5, 4, 5, 1, 4, 2, 4, 2, 3, 1, 4, 3]
      ([[0, 9, 20]], 1, false, true, false)
      ([[0, 9, 20]], 1, false, true, false)
      ([[0, 10, 20]], 1, false, false, true)
      ([[0, 3, 6, 17]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [2, 1, 3, 0, 1, 0, 3, 1, 2, 0, 5, 2, 4, 2, 5, 4, 5, 2, 3, 2, 4, 3, 4, 1]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 3, 6, 9, 18]], 1, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 20]], 1, true, true, false)
      ([[0, 3, 6, 9, 12, 15]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [9, 5, 8, 4, 5, 2, 9, 3, 6, 2, 10, 2, 9, 6, 9, 7, 9, 0, 5, 1, 2, 0, 1, 0, 6, 5, 7]
      ([[0, 9, 18, 24]], 1, true, true, true)
      ([[0, 3, 6, 9, 18, 24]], 1, true, true, true)
      ([[0, 3, 6, 9, 12, 15, 20, 24]], 1, true, true, true)
      ([[0, 3, 6, 9, 12, 15, 24]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [1, 8, 1, 4, 2, 6, 4, 6, 0, 1, 0, 10, 3, 4, 1]
      ([[0, 9]], 1, false, true, false)
      ([[0, 9]], 1, false, true, false)
      ([[0, 3, 6, 11]], 1, true, true, false)
      ([[0, 3, 6]], 1, false, true, false) = true ∧
    checkAllFourOnPrices [0, 1, 0, 2, 0, 2, 0, 2, 1, 4, 3, 5, 2, 3, 2, 5, 3, 5, 3, 5]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 15]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 15]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 15]], 2, true, true, false) = true ∧
    checkAllFourOnPrices [5, 4, 5, 2, 3, 0, 1, 0, 1, 0, 1, 0, 3, 1, 3, 2, 5, 4, 5, 2, 3, 0, 1, 0, 4, 0]
      ([[0, 3, 13, 16, 19]], 1, true, false, true)
      ([[0, 3, 7, 10, 13, 16, 19], [0, 16]], 2, true, false, true)
      ([[0, 3, 7, 10, 13, 16, 19], [0, 16]], 2, true, false, true)
      ([[0, 3, 7, 10, 13, 16, 19], [0, 16]], 2, true, false, true) = true ∧
    checkAllFourOnPrices [10, 2, 10, 1, 2, 1, 5, 2, 10, 7, 10, 5, 7, 5, 6, 3, 8, 5, 7, 3, 5, 2, 8, 7, 9, 8, 9]
      ([[0, 9, 16, 24]], 1, true, true, true)
      ([[0, 9, 16, 24]], 1, true, true, true)
      ([[0, 3, 6, 11, 14, 17, 20]], 1, true, true, false)
      ([[0, 3, 6, 16, 24]], 1, true, false, true) = true

theorem crosscheck_samples_31_40 :
    checkAllFourOnPrices [1, 3, 2, 4, 3, 5, 3, 4, 0, 2, 1, 2, 1, 2, 1, 3]
      ([[0, 9]], 1, false, true, false)
      ([[0, 9]], 1, false, true, false)
      ([[0, 3, 6, 11]], 1, true, true, false)
      ([[0, 3, 6]], 1, false, true, false) = true ∧
    checkAllFourOnPrices [1, 2, 1, 2, 1, 3, 2, 3, 0, 1, 0, 5, 0, 1, 0, 5, 1, 2, 1, 3, 0, 2]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 9, 12, 15, 18]], 1, true, true, false)
      ([[0, 3, 6, 11, 14, 17, 20]], 1, true, true, false)
      ([[0, 3, 6, 12, 15, 18]], 1, true, false, true) = true ∧
    checkAllFourOnPrices [10, 2, 6, 5, 7, 0, 5, 3, 8, 6, 8, 3, 8, 7, 8, 1, 7]
      ([[0, 9]], 1, false, true, false)
      ([[0, 9]], 1, false, true, false)
      ([[0, 3, 6, 11]], 1, true, true, false)
      ([[0, 3, 6]], 1, false, true, false) = true ∧
    checkAllFourOnPrices [0, 4, 2, 4, 0, 5, 0, 1, 0, 3, 0, 3, 0, 4, 0, 1, 0, 5, 2, 4, 1, 5, 4, 5]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 9, 12, 15, 20]], 1, true, true, false)
      ([[0, 9, 12, 15]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [0, 5, 0, 5, 3, 4, 1, 2, 1, 9, 6, 10, 7, 8, 2, 9, 1, 9, 8]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 9]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 9]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 9]], 2, true, true, false) = true ∧
    checkAllFourOnPrices [3, 2, 5, 1, 2, 0, 2, 0, 7, 3, 4, 1, 7, 6, 10, 4, 9, 8, 10, 1, 7]
      ([[0, 9, 12, 19]], 1, true, true, false)
      ([[0, 9, 12, 19]], 1, true, true, false)
      ([[0, 3, 6, 11, 19]], 1, true, true, true)
      ([[0, 3, 6, 12, 19]], 1, true, false, true) = true ∧
    checkAllFourOnPrices [10, 4, 8, 0, 10, 4, 7, 2, 9, 8, 10, 3, 4, 1, 4, 3, 6, 3, 10]
      ([[0, 9]], 1, false, true, false)
      ([[0, 9]], 1, false, true, false)
      ([[0, 3, 6, 11]], 1, true, true, false)
      ([[0, 3, 6]], 1, false, true, false) = true ∧
    checkAllFourOnPrices [2, 9, 0, 2, 0, 6, 5, 10, 5, 10, 5, 7, 4, 10, 7, 8, 4, 5, 3, 5, 0]
      ([[0, 8, 17]], 1, false, false, true)
      ([[0, 8, 17]], 1, false, false, true)
      ([[0, 8, 11, 14, 19]], 1, true, false, true)
      ([[0, 8, 11, 14]], 1, true, false, true) = true ∧
    checkAllFourOnPrices [9, 0, 7, 0, 4, 2, 5, 3, 9, 7, 8, 7, 8, 4, 10]
      ([[0, 9]], 1, false, true, false)
      ([[0, 9]], 1, false, true, false)
      ([[0, 3, 6, 11]], 1, true, true, false)
      ([[0, 3, 6]], 1, false, true, false) = true ∧
    checkAllFourOnPrices [10, 2, 5, 1, 2, 1, 2, 1, 8, 3, 6, 4, 7, 4, 5, 0, 2, 1, 6, 4, 9, 2, 4, 1, 7]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 3, 6, 11, 18]], 1, true, true, false)
      ([[0, 3, 6, 18]], 1, true, true, true) = true

theorem crosscheck_samples_41_50 :
    checkAllFourOnPrices [1, 0, 1, 0, 1, 0, 7, 1, 3, 1, 2, 1, 10, 9, 10, 4, 5, 4, 10, 2, 10, 3, 4, 0, 5, 2, 3]
      ([[0, 9, 12, 15, 24]], 1, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18, 21, 24], [0, 21]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18, 21, 24], [0, 21]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18, 21, 24], [0, 21]], 2, true, true, false) = true ∧
    checkAllFourOnPrices [5, 2, 5, 1, 2, 0, 3, 2, 5, 4, 5, 0, 5, 0]
      ([[0, 9]], 1, false, true, false)
      ([[0, 9]], 1, false, true, false)
      ([[0, 3, 6, 11]], 1, true, true, false)
      ([[0, 3, 6]], 1, false, true, false) = true ∧
    checkAllFourOnPrices [7, 9, 6, 7, 1, 9, 3, 8, 2, 9, 0, 3, 1, 4, 1, 3, 0, 3, 1, 4, 0, 2, 1, 6, 4, 8, 1]
      ([[0, 9, 18, 26]], 1, true, true, true)
      ([[0, 3, 6, 9, 12, 15, 18, 26], [0, 26]], 2, true, true, true)
      ([[0, 3, 6, 9, 12, 15, 18, 26], [0, 26]], 2, true, true, true)
      ([[0, 3, 6, 9, 12, 15, 18, 26], [0, 26]], 2, true, true, true) = true ∧
    checkAllFourOnPrices [2, 0, 2, 0, 7, 0, 1, 0, 8, 2, 6]
      ([[0, 9]], 1, false, true, false)
      ([[0, 9]], 1, false, true, false)
      ([], 0, false, true, false)
      ([[0, 3, 6]], 1, false, true, false) = true ∧
    checkAllFourOnPrices [2, 10, 2, 10, 9, 10, 8, 9, 6, 7, 1, 7, 3, 4, 1, 5, 2, 3, 2, 6, 3, 7, 3, 8, 3]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 9, 12, 15, 18]], 1, true, true, false)
      ([[0, 3, 6, 11, 14, 17, 20], [0, 11]], 2, true, true, false)
      ([[0, 3, 6, 12, 15, 18], [0, 12]], 2, true, false, true) = true ∧
    checkAllFourOnPrices [7, 10, 3, 9, 2, 4, 3, 8, 0, 8, 6, 7, 5, 6, 3, 9, 7, 8, 5, 6, 3, 10, 0, 1, 0, 5, 3]
      ([[0, 7, 16, 25]], 1, true, true, false)
      ([[0, 7, 16, 25]], 1, true, true, false)
      ([[0, 7, 10, 13, 18, 25]], 1, true, true, false)
      ([[0, 7, 10, 13, 25]], 1, true, true, true) = true ∧
    checkAllFourOnPrices [5, 0, 5, 2, 4, 2, 4, 3, 4, 0, 1, 0, 1, 0, 3, 0, 3, 0, 3, 1]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 9]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 9]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18], [0, 9]], 2, true, true, false) = true ∧
    checkAllFourOnPrices [1, 0, 3, 0, 3, 0, 1, 0, 1, 0, 3, 0, 4, 3, 4, 3, 5, 1, 5, 3, 5, 4, 5, 0, 1, 0]
      ([[0, 9, 18, 23]], 1, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18, 23], [0, 23]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18, 23], [0, 23]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 18, 23], [0, 23]], 2, true, true, false) = true ∧
    checkAllFourOnPrices [4, 1, 2, 0, 2, 1, 4, 3, 5, 0, 5, 1, 2, 0, 5, 2, 5, 0, 1, 0, 5, 1, 3, 0]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 9, 12, 15, 20]], 1, true, true, false)
      ([[0, 9, 12, 15]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [1, 0, 1, 0, 3, 1, 2, 0, 3, 2, 5, 3, 5, 1, 4, 1, 5, 4, 5, 0, 3, 1]
      ([[0, 11, 20]], 1, false, true, false)
      ([[0, 11, 20]], 1, false, true, false)
      ([[0, 11]], 1, false, true, false)
      ([[0, 11, 14, 17]], 1, true, true, false) = true

theorem crosscheck_samples_51_60 :
    checkAllFourOnPrices [0, 3, 1, 4, 3, 4, 3, 4, 0, 2, 0, 1, 0, 3, 2, 5, 0, 3]
      ([[0, 9, 16]], 1, false, true, false)
      ([[0, 9, 16]], 1, false, true, false)
      ([[0, 3, 6, 11]], 1, true, true, false)
      ([[0, 3, 6, 16]], 1, true, true, true) = true ∧
    checkAllFourOnPrices [4, 10, 9, 10, 5, 9, 4, 9, 2, 3, 2, 5, 0, 4, 2, 5, 1, 2, 0, 7, 4]
      ([[0, 11, 20]], 1, false, true, false)
      ([[0, 11, 20]], 1, false, true, false)
      ([[0, 11]], 1, false, true, false)
      ([[0, 11, 14, 17]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [0, 9, 4, 8, 7, 10, 8, 10, 6, 7, 1, 10, 2, 6, 5, 8, 4, 7, 6]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 9, 12, 15, 18]], 1, true, true, false)
      ([[0, 3, 6, 11]], 1, true, true, false)
      ([[0, 3, 6, 12, 15, 18]], 1, true, false, true) = true ∧
    checkAllFourOnPrices [6, 9, 2, 10, 9, 10, 7, 9, 5, 6, 2, 10, 6, 7, 4, 5, 2, 4, 1, 5, 3]
      ([[0, 9, 17]], 1, false, true, true)
      ([[0, 9, 17]], 1, false, true, true)
      ([[0, 3, 6, 11, 14]], 1, true, true, false)
      ([[0, 3, 6, 17]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [5, 9, 2, 9, 4, 9, 8, 9, 4, 7, 0, 8, 4, 7, 6, 7, 2, 8, 5, 10, 4, 5, 0, 9, 0]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 9, 12, 15, 18]], 1, true, true, false)
      ([[0, 3, 6, 11, 14, 17, 20]], 1, true, true, false)
      ([[0, 3, 6, 12, 15, 18]], 1, true, false, true) = true ∧
    checkAllFourOnPrices [1, 4, 3, 5, 3, 5, 4, 5, 1, 3, 0, 3, 1, 4, 3, 4, 2, 4, 3, 5, 4, 5]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 9, 12, 15, 18]], 1, true, true, false)
      ([[0, 3, 6, 11, 19]], 1, true, true, true)
      ([[0, 3, 6, 12, 15, 18]], 1, true, false, true) = true ∧
    checkAllFourOnPrices [1, 4, 0, 3, 0, 4, 3, 5, 3, 5, 0, 4, 0, 2, 0, 2, 1, 4, 3, 4, 2, 4]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 3, 6, 9, 18]], 1, true, true, false)
      ([[0, 3, 6, 9, 12, 15, 20], [0, 12]], 2, true, true, false)
      ([[0, 3, 6, 9, 12, 15], [0, 12]], 2, true, true, false) = true ∧
    checkAllFourOnPrices [0, 5, 3, 7, 1, 6, 5, 10, 0, 4, 0, 4, 2]
      ([[0, 9]], 1, false, true, false)
      ([[0, 9]], 1, false, true, false)
      ([[0, 3, 6, 11]], 1, true, true, false)
      ([[0, 3, 6]], 1, false, true, false) = true ∧
    checkAllFourOnPrices [4, 8, 1, 9, 5, 9, 8, 9, 0, 4, 1, 4, 2, 7, 3, 6, 0, 9, 5, 10, 4]
      ([[0, 9, 20]], 1, false, true, false)
      ([[0, 9, 20]], 1, false, true, false)
      ([[0, 3, 6, 11, 20]], 1, true, true, false)
      ([[0, 3, 6, 17]], 1, true, true, false) = true ∧
    checkAllFourOnPrices [10, 2, 9, 1, 8, 1, 4, 0, 8, 6, 10, 8, 9, 3, 4, 2, 3, 2, 7, 4, 6, 3, 8]
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 9, 18]], 1, false, true, false)
      ([[0, 3, 6, 11, 15, 18, 21]], 1, true, false, true)
      ([[0, 3, 6, 18]], 1, true, true, true) = true

theorem crosscheck_btc_14_chains :
    (let segs := segsOfPrices btcChain1Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [] [] [] []
     else false) = true ∧
    (let segs := segsOfPrices btcChain2Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [] [] [] []
     else false) = true ∧
    (let segs := segsOfPrices btcChain3Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [] [] [] []
     else false) = true ∧
    (let segs := segsOfPrices btcChain4Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [] [] [] []
     else false) = true ∧
    (let segs := segsOfPrices btcChain5Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [[0, 8, 17, 21]] [[0, 8, 17, 21]] [[0, 8, 17, 21]] [[0, 8, 17, 21]]
     else false) = true ∧
    (let segs := segsOfPrices btcChain6Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [] [] [] []
     else false) = true ∧
    (let segs := segsOfPrices btcChain7Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [[0, 4, 8]] [[0, 4, 8]] [[0, 4, 8]] [[0, 4, 8]]
     else false) = true ∧
    (let segs := segsOfPrices btcChain8Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [] [] [] []
     else false) = true ∧
    (let segs := segsOfPrices btcChain9Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [[0, 7, 16, 25]] [[0, 7, 16, 19, 22, 25], [0, 19]] [[0, 7, 16, 19, 22, 25], [0, 19]] [[0, 7, 16, 19, 22, 25], [0, 19]]
     else false) = true ∧
    (let segs := segsOfPrices btcChain10Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [] [] [] []
     else false) = true ∧
    (let segs := segsOfPrices btcChain11Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [] [] [] []
     else false) = true ∧
    (let segs := segsOfPrices btcChain12Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [[0, 7]] [[0, 7]] [[0, 7]] [[0, 7]]
     else false) = true ∧
    (let segs := segsOfPrices btcChain13Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [] [] [] []
     else false) = true ∧
    (let segs := segsOfPrices btcChain14Prices
     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
       checkCutsOnlyOnBase ⟨segs, h⟩ [[0, 10, 19, 27, 37], [0, 27]] [[0, 10, 13, 16, 19, 27, 37], [0, 27]] [[0, 10, 13, 16, 19, 27, 37], [0, 27]] [[0, 10, 13, 16, 19, 27, 37], [0, 27]]
     else false) = true

theorem crosscheck_btc_full_126_carry
    (t : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment btcFull126Base) :
    t.val.cuts = [[0, 4, 15, 24, 31, 38, 48, 57, 61, 70, 79, 87, 94, 103, 110, 119], [0, 79, 103]]

theorem crosscheck_btc_full_126_clean
    (t : LocalCanonicalDecomp cleanSplitRule .firstSegment btcFull126Base) :
    t.val.cuts = [[0, 4, 15, 24, 31, 38, 48, 51, 54, 57, 61, 64, 67, 70, 73, 76, 79, 87, 94, 97, 100, 103, 110, 113, 116, 119], [0, 67, 76, 94, 103]]

theorem crosscheck_btc_full_126_regroup_drop :
    (∃ tR : LocalCanonicalDecomp regroupRule .firstSegment btcFull126Base, tR.val.cuts = [[0, 4, 15, 24, 31, 38, 48, 51, 54, 57, 61, 64, 67, 70, 73, 76, 79, 87, 94, 97, 100, 103, 110, 113, 116, 119], [0, 67, 76, 94, 103]]) ∧
    (∃ tD : LocalCanonicalDecomp dropRule .firstSegment btcFull126Base, tD.val.cuts = [[0, 4, 15, 24, 31, 38, 48, 51, 54, 57, 61, 64, 67, 70, 73, 76, 79, 87, 94, 97, 100, 103, 110, 113, 116, 119], [0, 67, 76, 94, 103]])
```

## 八、没做完或证不出的

本任务 A、B、C、D、E、F 全部目标项均已完成，无任何 `sorry`、无证不出的目标命题、B 项八格无「未知」项。以下如实列出本步工作的有限覆盖范围与边界，供下游评审与合议参考：

1. **价位 `0..5` 全量枚举长度上限为 14**：已完成价位 `0..5` 长度 6 至 14 全量枚举（其中长度 14 计 `383,997,292` 条折线，双线程耗时 `145.90s`），未继续向长度 15（约 13.5 亿条）及以上枚举。
2. **C4 中三类高层反例未证其长度是全局最短**：对于第 1 层分歧本身，已以全价域定理 `zigzag_len_le_12_no_l1_cuts` 与 13 段内核见证 `wC4ShortestL1Diff13_spec` 证明 13 段为精确全局最短长度；而 `wC4CarryDeeper23_spec`（23 段，现行更深）、`wC4IncompL1_25_spec`（25 段，L1 切点集互不包含）与 `wC4UpperOnly41_spec`（41 段，仅第 1 层触发三分）仅作为否定一般塔深单调性与一般包含关系的内核反例，未证明不存在更短的同类见证。
3. **对照规则 `regroupRule` 与 `dropRule` 的唯一性未在本步重复证明**：两者的八项结构性质与规范塔唯一性已在第一步 `fm-pre-2476-nine` 证毕并经独审；本步在 `Witnesses.lean` 与 `CrossCheck.lean` 中对 `carryNineRule` 与 `cleanSplitRule` 以唯一性定理锁定全部 `LocalCanonicalDecomp`，对 `regroupRule` 与 `dropRule` 构造了真实 `LocalCanonicalDecomp` 存在见证并辅以 `evalTowerCuts` 求值核对。
4. **只陈述、不裁定、不改受锁声明**：遵循本票边界，本步不对非洁净九段三派选型作最终裁定，不修改主干 `formal_math/Chan/Defs/` 的受锁声明，亦不在 GitHub 上发评论或提交 PR。

## 九、产物清单与 sha256、主干文件摘要对比、公理日志与构建日志位置、镜像提交 SHA

### 9.1 产物清单与 sha256（汇总文件 `artifacts.sha256`）

| 相对路径（相对 `/Volumes/AgentStorage/fm/tmp/fm-pre-2476-step2/`） | 字节数 | SHA-256 |
|---|---:|---|
| `lean.sh` | 487 | `a5a28811fc0f5a32bc24820b53c238187692b6d015d9390222131a9719afd0b5` |
| `rebuild.py` | 2386 | `67c70437eb9ac970a4d8984cff4b99bf8090992d3a1bcedd532582513eac6b9e` |
| `baseline-before.sha256` | 5963 | `28064c0bc58f4684ffa58d56c41176fb3fd89fbb951529067eab090db8576a64` |
| `baseline-after.sha256` | 5963 | `28064c0bc58f4684ffa58d56c41176fb3fd89fbb951529067eab090db8576a64` |
| `samples_2476_step2.txt` | 10126 | `0aa6b134fcc3eb2e2c270d0bfc448b99d5c2bced21a99d43206e3b88964d0964` |
| `formal_math/ChanExplore/CleanSplit2476/Defs.lean` | 21083 | `0cd8f89414826011d1e15259b1318a26d98b710687f7c857f0166cfc69205bad` |
| `formal_math/ChanExplore/CleanSplit2476/Laws.lean` | 74156 | `71021bf2b87df6174c60b7c5186ebb837cd8a973ce083003dcb324b25b605752` |
| `formal_math/ChanExplore/CleanSplit2476/Relations.lean` | 144774 | `61c5655647c3eddf9d1f53b5a3bf217b21db60a3cd2b4281fe0780099b816b40` |
| `formal_math/ChanExplore/CleanSplit2476/Witnesses.lean` | 27109 | `3d4481c049a77eb674989b90e17570137aa40b11bc399f29dd581048f7aee6a1` |
| `formal_math/ChanExplore/CleanSplit2476/CrossCheck.lean` | 31772 | `b90b3151d5280ee193b2cecf78f9d7cb31ab93937aed0d77d94b40b7d65e9d93` |
| `formal_math/ChanExplore/CleanSplit2476/AuditAllAxioms.lean` | 2739 | `9ea008b2329f413718fd60907665fb23f8423c3c7ca04bb32569dac2f8e8f1b2` |
| `scripts/check_baseline.py` | 1138 | `eee6128a7214606ce148dcf08469b623a1d8920933b772409e8edbbe70e65358` |
| `scripts/parse_btc.py` | 1995 | `f80219ee20f0e60ec779efa963146c2e66c4ae04966d1908237f8930f16b3cc8` |
| `scripts/measure_2476_step2.cpp` | 39950 | `f1583e20d2d80509d2d5cadfa6442efd586ff25e33b40d5b25d4fe932b5c6e12` |
| `scripts/measure_2476_step2.cpp.txt` | 39950 | `f1583e20d2d80509d2d5cadfa6442efd586ff25e33b40d5b25d4fe932b5c6e12` |
| `scripts/gen_crosscheck.py` | 12287 | `b59de11a0166a2dee46c35a6c8dea62b5c46fbeec8bda29388100739698e9060` |
| `scripts/hygiene_check.py` | 2275 | `b74e2650098af0ffb3fce6a0568c627f0b25efda8f393cc0cebcbd658e82c5dc` |
| `scripts/extract_theorems.py` | 1493 | `39d5cf05a50969fe0658ac0651d7728c294596c0976c10a57647ff7b20c622aa` |
| `scripts/gen_manifest.py` | 2464 | `65d7bf7ec905bf0850450032b31986183785cc7ff5410e155fdaa82d71c026f9` |
| `logs/baseline-verify.log` | 6203 | `72cea00ab25bc4eef44ae8e7519ed1f81bf585fc4c7fa9758d310b49f1de6c50` |
| `logs/baseline-after-verify.log` | 6203 | `72cea00ab25bc4eef44ae8e7519ed1f81bf585fc4c7fa9758d310b49f1de6c50` |
| `logs/baseline-build.log` | 1374 | `4d3bc91968b6a41c06f6186ff68dc7d700e234633e913060dff9079c912d95f8` |
| `logs/clean-build.log` | 102347 | `e91f20186398c2e2fd3d54a4c0c75c7876e7693f1a6a5dce31a281861e0b6318` |
| `logs/axioms.log` | 100479 | `3a43260c9ef1c6140fdab3bf3fe64c1d7ee8bf7edfd44529a589937a6785061e` |
| `logs/hygiene.log` | 467 | `7ffe562291be7f62196fb99f0d95b53740da427f3a9f5fbebdfa0dda8ba9a161` |
| `logs/btc-parse.log` | 174 | `2bf19ee879db5cd4efa59fbbaa9443884a736e549d4552de7500fa802c9d3d15` |
| `logs/btc-segs.txt` | 2107 | `774bcd091634ac4ccbd370da2221646f39bc369dec007beb5b67e0f8cfa784eb` |
| `logs/market.log` | 4523 | `836b255f50c787d514b6cdffea71e3e927668641191e690c31647bea4e7be4c8` |
| `logs/measure.log` | 39768 | `58ba8474085d217d7d1e1d84c050824d1b2e69363f0aca9fd25b86e5a67c6709` |
| `logs/exh05_len14.log` | 2550 | `6e36a13c0ca0df5a7d2d597913689277437cdf2819584b087ddaff46061f361b` |
| `logs/samples-export.log` | 131 | `a340cf3c142b5847fb8a3b7a157decbf9e342fbce6c3f82f6ec8c95d3ceef8ec` |
| `logs/witness-search.log` | 581 | `f45221985ab54db9e6d947fad29b52cdd2f9e1bdea1447469322789ab8e26a28` |

### 9.2 主干文件摘要对比

- 固定主干提交：`Newchanlun/NewChanlun` `405fb24662acd41e689149b9f3dd318ab6b2e6e9`（`formal_math/` 下 56 个主干文件）。
- 开工前清单 `baseline-before.sha256` 与收工后清单 `baseline-after.sha256` 的 SHA-256 均为 `28064c0bc58f4684ffa58d56c41176fb3fd89fbb951529067eab090db8576a64`，`diff` 为空。
- 两次通过 `scripts/check_baseline.py` 逐文件拉取 GitHub raw 字节比对，`logs/baseline-verify.log` 与 `logs/baseline-after-verify.log` 逐字节一致（`VERIFIED_BASELINE_TOTAL=56 REF=405fb24662acd41e689149b9f3dd318ab6b2e6e9`）。

### 9.3 公理日志、卫生日志与构建日志位置

- **全量清编日志**：`logs/clean-build.log`（使用 `--force`、`autoImplicit=false`、`relaxedAutoImplicit=false`、`linter.unusedVariables=true`、`warningAsError=true` 清编全部 26 个模块，零警告零错误通过；其中 `Defs` 1.39s、`Laws` 5.56s、`Relations` 10.99s、`Witnesses` 7.79s、`CrossCheck` 112.32s、`AuditAllAxioms` 1.29s）。
- **全量公理清单日志（含全部私有定理与自动生成引理）**：`logs/axioms.log`（并同时复现于 `logs/clean-build.log` 尾部）。统计汇总：`AXIOM_SUMMARY total_theorems=703 total_defs=280 union_axioms=[propext, Quot.sound, Classical.choice]`，零非标准公理。
- **静态卫生扫描日志**：`logs/hygiene.log`（覆盖全部 6 个新增 `.lean` 文件，零 `sorry`、零 `native_decide`、零新增 `axiom`、零 `unsafe`、零 `implemented_by`、零 `extern`、`HYGIENE_RESULT=PASS`）。
- **读数与行情日志**：`logs/measure.log`、`logs/exh05_len14.log`、`logs/market.log`、`logs/btc-parse.log`、`logs/btc-segs.txt`、`logs/samples-export.log`、`logs/witness-search.log`。

### 9.4 镜像同步提交 SHA

- 同步命令：`/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "2476-step2"`（目标分支 `wip/fm-pre-research-mirror`）。
- 同步日志：`logs/mirror.log`。
- 完整产物首次推送提交 SHA：`03e342ff65b3ed958194359364b194ff5793d4cb`（包含全部 Lean 模块、脚本、日志、基线与产物 sha256 清单及本报告主体；回填本行与 `logs/mirror.log` 后的最终镜像提交 SHA 见本地 `logs/mirror.log` 与会话最终回报）。
