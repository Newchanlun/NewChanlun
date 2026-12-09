# #2634 后枢已停延的普通块稳定：证明工位报告

## 1. 基本信息与磁盘检查

- 仓库：`Newchanlun/NewChanlun`
- 分支：`lab/tower-settled-confirm`（已推送至 `origin`，未开 PR，未改动任何 issue 或 PR）
- 基线 SHA（`origin/main`）：`adc6be8d8dfab8aeb031241f66b9a53e3ee05165`
- 头 SHA：`4d05a13cd437c482077a22b118353c0cddbb596c`
- 稳定 patch-id：`8a130ee9e863b3040475b96cead2a3409dca3bce`
- 变更文件（3 新增 + 1 台账仅新增行）：
  - `formal_lab/ChanLab/Proved/Tower/SettledConfirm.lean`（新增）
  - `formal_lab/ChanLab/Proved/Tower/SettledConfirmCases.lean`（新增）
  - `formal_lab/ChanLabTools/TowerSettled.lean`（新增）
  - `formal_lab/ledger.jsonl`（324 行增至 363 行，新增 39 行按 `name` 升序插入，原 324 行逐字节不变）

### 起始 `df -h` 读数

宿主机（macOS）：

- `/`：Size `926Gi`，Avail `57Gi`（`/System/Volumes/Data`：Used `824Gi`，Avail `57Gi`，94%）
- `/Volumes/AgentStorage`：Size `931Gi`，Used `910Gi`，Avail `21Gi`（98%）
- `/Users/silencehan/OrbStack`：Size `112Gi`，Used `58Gi`，Avail `54Gi`（52%）

OrbStack Linux：

- `/`（`/dev/vdb1`）：Size `113G`，Used `59G`，Avail `55G`（52%）
- 金源依赖 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 大小 `7.2G`，独占副本置于 Orb 原生文件系统 `/var/tmp/fm-pre-2634-settled/repo/formal_math/.lake/packages`，收尾已清理。

## 2. 条件定义与缠论读法

### 2.1 可判定条件 `isSettledOrdinary`

定义于 `formal_lab/ChanLab/Proved/Tower/SettledConfirm.lean`，对任意线性序 `P` 与任意段列 `xs : List (Seg P)`、起点 `i`、候选块尾 `j` 可判定、可求值：

1. 首成核存在：`firstSeedFrom xs i = some seed`（允许前导段 `i ≤ seed`，与 `carryNineRule CarryNineParams.default` 的 `searchLead = true`、`entry = .mayIncludeFirst` 对齐）。
2. 九段封顶前的普通脱核块：`seed + 3 ≤ j ∧ j < seed + 9`，`Center.window? xs seed j = some zMax`，`xs[j]? = some leave`，且 `¬ zMax.extendsWith leave`。
3. 前枢已确立第三类离开：`zMax.departureIndex? .up xs <|> zMax.departureIndex? .down xs = some k`。
4. 离开后首个后枢已成核并脱核停延：`firstSeedFrom xs (k + 1) = some n`，令 `m := n + extRun xs n`，要求 `Center.window? xs n m = some nextMax`、`xs[m]? = some nextLeave` 且 `¬ nextMax.extendsWith nextLeave`。
5. 前枢与后枢全部不超过 9 段的窗口均无扩张：对所有 `extra2 ∈ List.range (min (m - n - 2) 7)`，若 `Center.window? xs n (n + 3 + extra2) = some next`，则 `expandsWith zMax next = false`。

关于 `earlyTimingPullback` 枚举的全部 `extra ∈ List.range 7`：

- `seed + 3 + extra > j` 时，因前枢在 `j` 处脱核，对应窗口必为 `none`（由 `window?_none_of_not_extendsWith` 保证）；
- `seed + 3 + extra < j` 时，因紧后段仍在 `zMax` 核内延伸，对应窗口在任意截断前缀上 `departureIndex?` 恒为 `none`（由 `departureIndex?_none_of_longer_window` 保证）；
- 因此唯一可能触发途径二的前枢窗口就是最大窗口 `zMax`（`seed + 3 + extra = j`），无需把冗余循环写进谓词本体。

此外，因第三类离开事件 `k` 已在 `xs` 上成立，前缀保持（`departureIndex?_prefix`）与买卖互斥（`departureIndex?_up_down_exclusive`）直接把所有前缀与延长上的离开位置锁死为 `k`。因此本条件**不需要**任何额外的 `Zigzag` 或局部共端交替前提，对任意一般段列（含规范塔所有高层）直接成立。

### 2.2 扩展确认条件与扩展已确认塔

- `settledConfirmed k xs past i j := widerConfirmed k xs past i j || isSettledOrdinary xs i j`
- `settledConfirmedWalk`：沿默认九段规则 `walkRow` 的唯一占优轨迹推进，遇到首个不满足 `settledConfirmed` 的块即停。
- `settledConfirmedRow k xs := settledConfirmedWalk k xs [] 0`
- `settledConfirmedCutsGo` 与 `settledConfirmedCuts`：每层取 `settledConfirmedRow` 映射回底层原始坐标后经 `Stage.ascend` 粗化上升，与 `widerConfirmedCuts` 逐项平行。

### 2.3 缠论读法

前一个次级别中枢 `zMax` 在延伸至 `j` 处脱核，并由第三类买卖点事件（离开段 `k`、回试段 `k + 1`）确认离开。离开后的走势已形成下一个同级别中枢（起点 `n`），且该后枢自身也已完成延伸并在 `m` 处脱核结束，其全部有效窗口的 Z 段波动区间（`zZone`）均未与前枢波动区间产生扩张重叠（`expandsWith = false`）。按走势级别延续定理二（[020:44]）与本规则途径二的「只看离开后首个成核后枢」机制，前后两枢不再合成更大级别中枢，九段封顶亦因前枢脱核而永久失效，因此前一块的切点 `j` 在后续任意延长下均不会被改写。

## 3. 穷举核对与随机样本核对（步骤 1）

### 3.1 做法与范围

1. **4 到 8 段全量序型穷举**（共 250,666 个 `zigzag` 序型）：对每条折线、每个起点 `i`（满足 `i + 8 ≤ n`）与每个前缀长度 `L ∈ [i + 8 .. n]`，若 `isSettledOrdinary (xs.take L) i j = true`，核对全长 `xs` 上唯一占优块尾仍为 `[j]` 且 `isSettledOrdinary xs i j = true`。
2. **9 段全量序型分片穷举**（2,018,686 个 `zigzag` 序型，按 `key[0]! % 4` 拆 4 片经 `ChanLabTools.TowerSettled.verifyStabilityShard` 并行运行）：同样覆盖全部起点 `i` 与前缀长度 `L ∈ [i + 8 .. 9]`。
3. **4 到 7 段慢快对拍**（30,868 个序型）：用 `censusExact 4 7` 将快口径 `fastSettledWalk` 与慢口径 `walkRow`/`confirmedRow`/`widerConfirmedRow`/`settledConfirmedRow` 逐条对拍。
4. **10 到 17 段随机样本核对**：使用确定性 xorshift64 伪随机生成器（种子 `263420261209`，步长均匀取 1..8，每步强制交替共端）：
   - 预检脚本在 10 到 17 段每长度各抽 4,000 条（共 32,000 条）；
   - `TowerSettled.censusRandom` 在 12、15、17 段每长度各抽 5,000 条（共 15,000 条），对每条折线的每个起点 `i` 与首次命中前缀 `L` 逐段往后扩至全长 `L' ∈ [L .. n]` 核对块尾不变与条件保持，同时核对去末段后 `settledConfirmedRow` 仍是全长规范行与新确认行的前缀，并对前 200 条与慢口径逐条对拍。

### 3.2 核对结果

| 范围 | 序型或样本数 | 命中前缀实例 | 延长核对次数 | 反例数 | 慢快不一致 |
| :--- | ---: | ---: | ---: | ---: | ---: |
| 4 到 7 段全量 | 30,868 | 0 | 0 | 0 | 0 |
| 8 段全量 | 219,798 | 60 | 60 | 0 | 0 |
| 9 段全量 | 2,018,686 | 2,238 | 2,238 | 0 | 0 |
| 10 到 17 段随机（各 4,000） | 32,000 | 3,374 | 10,665 | 0 | 0 |
| 12、15、17 段随机（各 5,000，含去末段行稳） | 15,000 | 2,129 | 7,683 | 0 | 0 |

全部核对均为 **0 反例、0 慢快不一致、0 行稳违例**。

## 4. 新入账定理陈述与前提（共 39 条）

全部 39 条新定理已入账（`topic = Tower`，`source = #2634 后枢停延`），均位于 `ChanLab.Tower` 命名空间，无外部 `Zigzag` 或局部共端交替前提：

### 4.1 脱核停延、前缀保分与途径二封死（`SettledConfirm.lean`）

1. `window?_none_of_not_extendsWith`：中枢窗口 `xs[s..j)` 紧后段 `xs[j]` 不延伸核时，一切 `t > j` 均有 `Center.window? xs s t = none`。
2. `cap_window?_none_of_not_extendsWith`：若 `xs <+: ys`、`j < seed + 9` 且 `xs[j]` 脱离前枢核，则 `Center.window? ys seed (seed + 9) = none`（九段封顶不成立）。
3. `extRun_eq_of_not_extendsWith`：若 `xs <+: ys` 且中枢在 `m` 处脱核，则 `extRun xs n = m - n` 且 `extRun ys n = m - n`（后枢停延后窗口边界固定）。
4. `carryClass_le_prefix`：若 `xs <+: ys`、`firstSeedFrom xs i = some seed`、`j < xs.length`、`j < seed + 9`，则对一切 `t ≤ j` 与任意 `past`，`carryClass` 保持不变。
5. `carryScore_le_prefix`：同前提下，对一切 `t ≤ j` 与任意 `past`，`carryScore` 保持不变。
6. `departureIndex?_none_of_longer_window`：同一起点存在更长窗口 `j` 时，较短窗口 `w < j` 在任意截断前缀 `ys.take t` 上 `departureIndex?` 恒为 `none`。
7. `thirdShapeAt_prefix_eq`：`z.stop ≤ xs.length` 且 `q + 1 < xs.length` 时，`thirdShapeAt` 在前缀延长下不变。
8. `departureIndex?_prefix`：已确立的 `z.departureIndex? d xs = some k` 在任意前缀延长 `ys` 上仍为 `some k`。
9. `departureIndex?_or_prefix`：任一方向第三类离开的 `<|>` 合并结果在前缀延长下保持。
10. `departureIndex?_or_take_eq`：若 `z` 在 `xs` 上已有离开 `k`，则对任意延长 `ys` 与任意截断 `ys.take t`，若出现离开 `k'` 必有 `k' = k`。
11. `earlyTimingPullback_false_of_settled`：满足前枢脱核、离开 `k`、首个后枢 `n` 在 `m` 处停延且前枢与后枢不超过 9 段窗口无扩张时，对任意 `xs <+: ys` 与任意 `t`，`earlyTimingPullback ys seed t = false`。
12. `isSettledOrdinary_causes`：展开 `isSettledOrdinary xs i j = true` 的全部见证。
13. `isSettledOrdinary_prefix`：`isSettledOrdinary` 在任意前缀延长 `xs <+: ys` 下保持为真。
14. `carryClass_eq_of_isSettledOrdinary`：满足 `isSettledOrdinary xs i j = true` 且 `xs <+: ys` 时，任意 `past'` 下 `carryClass` 仅在 `t = j` 为 `some 0`，其余为 `none`。
15. `carryScore_eq_of_isSettledOrdinary`：同条件下 `carryScore` 仅在 `t = j` 为 `some 0`，其余为 `none`。
16. `settled_stable_of_isSettledOrdinary`（**核心稳定定理**）：设 `xs <+: ys` 且 `isSettledOrdinary xs i j = true`，则对任意层深 `k'` 与任意既往切点表 `past'`，有 `winners (carryNineRule CarryNineParams.default) k' ys past' i = [j]` 且 `(walkRow (carryNineRule CarryNineParams.default) k' ys past' i).head? = some j`。

### 4.2 扩展确认塔与包含稳定（`SettledConfirm.lean`）

17. `settledConfirmed_of_widerConfirmed`：`widerConfirmed` 蕴含 `settledConfirmed`。
18. `settledConfirmed_of_confirmed`：原 `confirmed` 蕴含 `settledConfirmed`。
19. `settledConfirmedWalk_cases`：`settledConfirmedWalk` 的空表或单步递归刻画。
20. `settledConfirmedWalk_prefix_walkRow`：同一段列上 `settledConfirmedWalk <+: walkRow`。
21. `widerConfirmedWalk_prefix_settledConfirmedWalk`：`widerConfirmedWalk <+: settledConfirmedWalk`。
22. `widerConfirmedRow_prefix_settledConfirmedRow`：`widerConfirmedRow <+: settledConfirmedRow`。
23. `confirmedRow_prefix_settledConfirmedRow`：原 `confirmedRow <+: settledConfirmedRow`。
24. `settledConfirmedWalk_geometry`：`settledConfirmedWalk` 严格递增且不越界。
25. `settledConfirmed_winners_stable`：单步稳定（任意段列 `xs <+: ys`）。
26. `settledConfirmedWalk_stable`：行走稳定（同时是 `ys` 规范行走与扩展确认行走的前缀）。
27. `settledConfirmedRow_stable`：单行稳定（同时是 `ys` 规范行与扩展确认行的前缀）。
28. `settledConfirmedCutsGo_stable`：高层逐层稳定（阶段形式）。
29. `settledConfirmedCuts_stable`：整塔稳定（底层 `base.items <+: base'.items` 时，每层均是延拓后规范塔与扩展确认塔对应行的前缀）。
30. `widerConfirmedCutsGo_prefix_settledConfirmedCutsGo`：阶段包含。
31. `widerConfirmedCuts_prefix_settledConfirmedCuts`：整塔包含（`widerConfirmedCuts` 逐层是 `settledConfirmedCuts` 的前缀）。
32. `confirmedCuts_prefix_settledConfirmedCuts`：整塔包含（原 `confirmedCuts` 逐层是 `settledConfirmedCuts` 的前缀）。

### 4.3 内核判例与前提必要性见证（`SettledConfirmCases.lean`）

33. `settledConfirmed_rise17`：17 段上升走势 `[4,0,3,2,8,7,15,11,13,12,20,18,25,21,23,22,30,28]` 上，`walkRow = [4, 14]`，`confirmedRow = []`，`widerConfirmedRow = []`，`isSettledOrdinary ... 0 4 = true`，`settledConfirmedRow = [4, 14]`，`settledConfirmedCuts = [[0, 4, 14]]`（全行、整塔获确认）。
34. `settledConfirmed_strict_short8`：8 段最短严格更宽折线 `[1,0,1,0,5,4,5,2,3]` 上，`walkRow = [4, 7]`，`confirmedRow = []`，`widerConfirmedRow = []`，`settledConfirmedRow = [4, 7]`，`widerConfirmedCuts = []`，`settledConfirmedCuts = [[0, 4, 7]]`。
35. `settledConfirmed_strict_twoLevel14`：14 段两层破冰折线 `[1,0,1,0,5,4,5,2,3,2,10,9,10,7,8]` 上，`walkRow = [4, 7, 10, 13]`，`widerConfirmedRow = []`，`widerConfirmedCuts = []`，`settledConfirmedRow = [4, 7, 10, 13]`，`settledConfirmedCuts = [[0, 4, 7, 10, 13], [0, 10]]`（等于整座 `canonicalCuts`，连带释放第 1 层）。
36. `settled_needs_next_stopped_witness`（必要性 1，去后枢停延）：9 段折线 `[4,0,3,2,8,7,10,8,11,4]` 的前 7 段已有后枢 `4..7` 成核且当时与前枢无扩张，仅缺第 8 段停延，前 7 段首块为 `[4]`，延长至 9 段后后枢继续延伸并扩张，被途径二改写为 `[9]`。
37. `settled_needs_next_seeded_witness`（必要性 2，去后枢成核）：同折线前 5 段前枢已脱核并确立离开，但 `firstSeedFrom xs5 4 = none`，前 5 段首块为 `[4]`，延长至 9 段改写为 `[9]`。
38. `settled_needs_no_expansion_witness`（必要性 3，去无扩张）：10 段折线 `[4,0,3,2,8,7,10,8,11,4,7]` 上后枢 `4..9` 已被第 10 段脱核停延，仅存在扩张 `expandsWith z0 z1 = true`，规范行直接取升级块 `[9]` 而非 `[4]`。
39. `settled_needs_departure_witness`（必要性 4，去前枢已有第三类离开）：8 段一般段列 `noDep8List` 前 5 段上前枢 `0..4` 已脱核但无第三类离开（第 5 段方向与前枢离开方向相同），前 5 段首块为 `[4]`，延长至 8 段后补出回试与扩张后枢，改写为 `[8]`。

注：前枢自身脱核（`¬ zMax.extendsWith leave`）与未达九段封顶（`j < seed + 9`）本身即「普通脱核块」定义；去掉前者块尾 `j` 在前缀上甚至不是合法普通候选，去掉后者落入九段封顶分支（已有原 `confirmed` 覆盖）。上述四则内核见证逐一说明 `isSettledOrdinary` 中其余四项条件缺一不可。

## 5. 第 0 层确认比例读数与块长分布（步骤 4）

### 5.1 三列对照（`confirmedRow` / `widerConfirmedRow` / `settledConfirmedRow`）

| 长度与口径 | 序型或样本数 | 规范切点数 | 原 `confirmedRow` | `widerConfirmedRow` | 新 `settledConfirmedRow` | 较 `wider` 增量 | 严格变长序型数 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 段全量 | 102 | 6 | 0 (0.00%) | 6 (100.00%) | 6 (100.00%) | +0.00pp | 0 |
| 5 段全量 | 562 | 96 | 0 (0.00%) | 18 (18.75%) | 18 (18.75%) | +0.00pp | 0 |
| 6 段全量 | 3,618 | 876 | 0 (0.00%) | 162 (18.49%) | 162 (18.49%) | +0.00pp | 0 |
| 7 段全量 | 26,586 | 9,212 | 2,388 (25.92%) | 3,944 (42.81%) | 3,944 (42.81%) | +0.00pp | 0 |
| 8 段全量 | 219,798 | 90,190 | 38,108 (42.25%) | 50,904 (56.44%) | 51,024 (56.57%) | +0.13pp | 60 |
| 9 段全量 | 2,018,686 | 1,959,710 | 1,483,014 (75.68%) | 1,609,778 (82.14%) | 1,611,746 (82.24%) | +0.10pp | 1,374 |
| 12 段随机（5,000，seed `263420261209`） | 5,000 | 5,916 | 4,024 (68.02%) | 5,080 (85.87%) | 5,232 (88.44%) | +2.57pp | 116 |
| 15 段随机（5,000，seed `263420261209`） | 5,000 | 7,559 | 4,227 (55.92%) | 5,696 (75.35%) | 5,982 (79.14%) | +3.78pp | 178 |
| 17 段随机（5,000，seed `263420261209`） | 5,000 | 8,921 | 5,206 (58.36%) | 6,763 (75.81%) | 7,117 (79.78%) | +3.97pp | 202 |

7、8、9 段的前两列数值与 #2693 报告（7 段 25.92% 对 42.81%，8 段 42.25% 对 56.44%，9 段 75.68% 对 82.14%）逐位吻合。7 段新列与 `wider` 持平是因为在 `Zigzag` 上 `isSettledOrdinary` 至少需要前枢 4 段加后枢 3 段加后枢脱核段 1 段，共 8 段才首次可能命中；进入 12、15、17 段后，新条件带来 +2.57pp 至 +3.97pp 的确认比例提升，且在多块折线上会解锁后续原本已被阻断的切点与高层塔。

### 5.2 新条件生效时的块长分布（4 到 8 段）

下表统计 `settledConfirmedWalk` 轨迹上由 `isSettledOrdinary` 触发（且未被 `widerConfirmed` 覆盖；在全部样本中二者计数完全一致）的步数，分别按前枢中枢长 `j - seed` 与总块长 `j - i`（含前导段 `seed - i`）列出：

| 长度与口径 | 中枢长 `j - seed`（4 / 5 / 6 / 7 / 8） | 总块长 `j - i`（4 / 5 / 6 / 7 / 8 / `>=9`） | 合计步数 |
| :--- | :--- | :--- | ---: |
| 8 段全量 | 60 / 0 / 0 / 0 / 0 | 60 / 0 / 0 / 0 / 0 / 0 | 60 |
| 9 段全量 | 1,374 / 0 / 0 / 0 / 0 | 1,356 / 18 / 0 / 0 / 0 / 0 | 1,374 |
| 12 段随机（5,000） | 85 / 0 / 31 / 0 / 0 | 83 / 2 / 29 / 2 / 0 / 0 | 116 |
| 15 段随机（5,000） | 118 / 0 / 52 / 0 / 13 | 116 / 2 / 50 / 2 / 13 / 0 | 183 |
| 17 段随机（5,000） | 144 / 0 / 45 / 0 / 20 | 141 / 3 / 45 / 0 / 19 / 1 | 209 |

## 6. 不可证报告

本任务书提出的全部命题（后枢停延稳定条件、成因引理、一般稳定定理、扩展已确认塔稳定性与包含关系、17 段与 8/14 段判例、四条前提必要性见证）均已完成形式化证明并通过内核检验，没有未决条目需要放入 `formal_lab/ChanLab/Open/`。

## 7. 自查命令与退出码

| 自查项 | 命令 | 退出码 | 关键输出 |
| :--- | :--- | :---: | :--- |
| 研究库严格构建 | `cd formal_lab && lake build --wfail ChanLab ChanLabTools` | `0` | `Build completed successfully (1946 jobs)` |
| 台账核验 | `python3 -I formal_lab/tools/lab.py admit --check` | `0` | `LAB GREEN OK 363` |
| 主线静态预检 | `python3 -I formal_math/verification/precheck/precheck.py "$PWD" adc6be8d8dfab8aeb031241f66b9a53e3ee05165 4d05a13cd437c482077a22b118353c0cddbb596c lab/tower-settled-confirm` | `0` | `PRECHECK GREEN OK 4d05a13cd437c482077a22b118353c0cddbb596c role=-` |
| 主线无重编验证 | `cd formal_math && lake build --wfail` | `0` | `Build completed successfully (3984 jobs)`（`Replayed Chan.Smoke`，无重编） |
| 公理检查 | `cd formal_lab && lake env lean /var/tmp/fm-pre-2634-settled/scratch/CheckAxioms.lean` | `0` | 39 条新定理中 19 条为 `[propext, Classical.choice, Quot.sound]`，20 条为 `[propext, Quot.sound]`，无其他公理 |
| 禁用写法与台账只增核对 | `git diff formal_lab/ledger.jsonl` 与 grep 检查 | `0` | 台账删除 0 行、新增 39 行；`ChanLab/` 与 `ChanLabTools/` 禁用写法 0 命中 |

## 8. 观察

1. **无需局部共端交替前提的结构原因**：PR #2693 的 `isShortThreeBreak` 需要阻止尚未出现的 `xs[i + 4]` 在 `z.stop = i + 3` 处触发第三类事件，因此依赖第 3、4 段共端交替迫使 `thirdShapeAt` 在 `i + 2` 抢先触发。而在 `isSettledOrdinary` 中，前枢最大窗口 `zMax` 的第三类离开事件 `k` 已经在 `xs` 上真实发生；由 `departureIndex?_prefix` 与 `departureIndex?_up_down_exclusive` 即可在任意一般段列上锁死所有前缀与延长上的离开位置，不需要任何共端或交替假设。这让新条件也能直接适用于规范塔的高层粗化段列（高层不要求交替）。
2. **中枢长为奇数（5 与 7 段）在 `Zigzag` 上恒触发扩张的现象与成因**：5.2 节中枢长 `j - seed` 在全部 8、9 段全量与 12、15、17 段随机样本上仅落在偶数 4、6、8，奇数 5 与 7 全为 0。原因可直接从 `zZone` 定义推出：在共端交替 `Zigzag` 上，中枢长 `j - seed` 为奇数时，离开段 `xs[j - 1]` 与成核首段 `xs[seed]` 同向，因而被计入前枢的 `zSegs`，把前枢波动区间 `zMax.zZone.hull` 一直拉到离开极值点（覆盖整个 `[B, H]`，其中 `xs[j]` 为回试段 `H -> B`）。离开后的首个后枢 `n = firstSeedFrom xs j` 必落在 `j`（以 `xs[j]` 起头，其 Z 段含端点 `H`）或 `j + 1`（当 `xs[j], xs[j+1], xs[j+2]` 不重叠时，相邻三段 `xs[j+1], xs[j+2], xs[j+3]` 必然重叠成核，以 `xs[j+1]` 起头，其 Z 段含端点 `B`），两种情形下后枢 `zZone.hull` 必然与前枢 `zZone.hull` 重叠，且两核分离，故 `expandsWith` 恒为 `true`。`rise17Zigzag` 的第二座中枢（5..10，中枢长 5）与第三座中枢（11..14）发生扩张升级为 14，正是这一机制的具体实例。总块长 `j - i` 出现 5 与 7，则来自 1 段前导段配偶数 4 或 6 段中枢（如 9 段中的 18 条 `seed = 1, j = 5` 实例）。
3. **线上使用的末段完成边界**：与 #2693 验收观察第 2 条相同，本模块的稳定定理面向已完成段列的前缀延长。`isSettledOrdinary` 依赖后枢后的脱核段 `xs[m]` 已落定；在线上实时计算中，若 `xs[m]` 仍处于未完成的延伸中（其端点还可能折返触及后枢核），不能将其视为已完成前缀。
4. **后续可继续放宽的两处小边界**：第一，若后枢已连续延伸满 9 段（`Center.window? xs n (n + 9)` 存在）且前 9 段内均未扩张，即便尚未出现第 10 段脱核，`earlyTimingPullback` 也会因 `next.cover.length ≤ 9` 而永久为假；本批按任务书要求仍要求后枢后出现脱核停延段。第二，当存在前导段（`seed > i`）且首中枢为 3 段脱核（`j = seed + 3`）时，`isShortThreeBreak`（限定 `j = i + 3`）与 `isSettledOrdinary`（要求有第三类离开 `k`）均不覆盖；若后续需要进一步收拢，只需把 `isShortThreeBreak` 从 `i` 推广到 `seed` 即可。
5. **与并列工位的台账隔离**：本分支按 `name` 升序仅插入 39 行新定理，原 324 行逐字节未改，后续由主控合并台账冲突即可。
