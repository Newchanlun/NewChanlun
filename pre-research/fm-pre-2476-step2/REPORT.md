# 票 #2476 第二步研究报告：洁净九段三分规则 `cleanSplitRule` 的结构检验、关系定理、读数与原文对照

> 工作目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2476-step2/`
> 主干固定基线：`Newchanlun/NewChanlun` 提交 `405fb24662acd41e689149b9f3dd318ab6b2e6e9`（`formal_math/` 56 个主干文件逐字节一致，未作任何修改）
> 状态：正在按项追加写入；已完成 A 项、B 项，继续推进 C、D、E 项。

## 一、结论汇总

（待全部项目完成后总汇更新。）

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

要点说明：与第一步的 `splitNineRule` 相比，`cleanSplitRule` 通过在状态转移 `.fresh → .mid` 时以 `cleanNineAt xs s = true` 作准入门，保证了 `.mid` 与 `.last` 状态的不变式 `CleanSplitState.Valid` 恒携带 `Center.CanSeedCenter xs i = true`，从而对任意价格载体、任意层深、任意一般段列（不要求交替或共端）与任意历史 `past` 均补全了 `LawSeeded`；同时借助 `window9_none_of_earlyTimingPullback` 保持了全称 `LawStable`，八项结构性质全数通过。
