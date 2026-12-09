# #2634 猜想第二批戊：第 107 课趋势形成判据的可靠性研究报告

- 任务编号：#2634 猜想第二批戊（第 10 条，分四问，上涨与下跌双方向完整对偶）
- 目标仓库：`Newchanlun/NewChanlun`
- 交付分支：`lab/conj2-trend`（已推送至 `origin`，未开 PR，未评论或改动任何 issue/PR）
- 基线 SHA：`6fd8e944a2048893c5fcc6058b3117702352b7b1`
- 分支头 SHA：`f7bc66285fad46a1ba6d31d5fb56449ed2c084f4`
- 台账主题：`Tower`，来源：`#2634 猜想第二批`，入账总条数：510（基线 477 + 新增 33）

---

## 一、环境与磁盘记录（`df -h`）

启动时磁盘余量：
- macOS 宿主：`/` 可用 53Gi，`/Volumes/AgentStorage` 可用 20Gi
- OrbStack Linux（aarch64）：`/dev/vdb1` 总计 112G，已用 61G，可用 51G

推送前复查磁盘余量：
```text
Filesystem        Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1   926Gi    15Gi    25Gi    38%    459k  267M    0%   /
/dev/disk7s1     931Gi   912Gi    19Gi    98%     14M  204M    6%   /Volumes/AgentStorage
--- ORB ---
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       113G   89G   25G  79% /
```

构建隔离与依赖说明：
- 稀疏克隆于 OrbStack 原生文件系统 `/var/tmp/fm-pre-2634-conj2-trend/repo`（`--filter=blob:none --no-checkout`，检出 `formal_math formal_lab scripts`，并通过 `git cat-file blob HEAD:.github/workflows/formal-math.yml` 补取工作流对象，未检出 `.github/`）。
- 依赖独占副本由金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 复制至 `repo/formal_math/.lake/packages`，仅在私有副本恢复写权限，未写入金源，未重编 Mathlib。
- 全部构建采用 `LEAN_NUM_THREADS=4`，枚举并行度不超过 4 进程，每条命令均控制在 15 分钟以内。

---

## 二、精确陈述与口径说明

全文段列默认指共端交替段列 `ys : Zigzag P`（任意线性序价格载体 `P : Type u`，`[LinearOrder P]`），`xs <+: ys.toAltSeq.items`。

1. **前枢 `z` 的口径**：
   - 在已证一般定理中，无需额外假定 `z` 是「首块前枢最大窗口」，仅需 `z.departureIndex? d (xs.take atCut) = some k`（从而 `TrendFormingProspect xs [z] d atCut = true` 或 `TrendFormingNoNewHigh xs [z] d atCut = true` 均满足）。
   - 引理 `departureIndex?_imp_window?_and_dep` 证明：一旦 `z.departureIndex? d (xs.take atCut) = some k` 成立，`z` 自动满足 `Center.window? xs z.start z.stop = some z` 且在 `xs` 与任意延长 `ys` 上都处于最大延伸边界（`ys[z.stop]` 必不延伸 `z`）。
   - 在已否证陈述与 (d) 读数中，取最严格的首块前枢最大窗口口径（`firstSeedFrom xs 0 = some z.start` 且 `z = Center.window? xs z.start (z.start + extRun xs z.start)`），确保反例不是靠刻意挑非最大窗口造出来的。
2. **首个后枢 `next` 的口径**：
   - 离开下标为 `k`，离开后的首个成核起点为 `n = firstSeedFrom ys (k + 1)`。
   - 在已证一般定理中，`next` 对**任意合法延伸窗口** `Center.window? ys n m = some next` 一律成立（同时覆盖 3 段初核 `m = n + 3`、最大延伸窗口 `m = n + extRun ys n` 及全部中间窗口）。
   - 在已否证陈述与 (d) 读数中，取首个后枢的最大延伸窗口 `m = n + extRun ys n`。
3. **波动区间与核记号**：
   - 主线教义外缘（只读 Z 段凸包）为 `z.zZone`，其中 `GG = z.zZone.hull.hi`、`DD = z.zZone.hull.lo`，核为 `z.core = [ZD, ZG]`。
   - 全覆盖凸包（含全部覆盖段）为 `z.zone`，下文另附对照定理说明二者差别。

各子问精确陈述如下：

- **(a) 成立后的结局分类**：当 `TrendFormingProspect xs [z] .up atCut = true` 时，在任意延长 `ys : Zigzag P` 上，存在唯一离开下标 `k`，只要首个后枢 `next` 成立（`firstSeedFrom ys (k + 1) = some n` 且 `Center.window? ys n m = some next`），则 `relPos z.zZone next.zZone` 只能是 `.separatedUp` 或 `.expansionUp`，绝不会是 `.coresOverlap`、`.separatedDown`、`.expansionDown`。下跌方向完全对偶，只能是 `.separatedDown` 或 `.expansionDown`。
- **(b) 失效的价位与锐度**：
  - **原陈述（按字面条件）**：在 (a) 基础上，若 `ys` 上 `atCut` 之后全部段（从而全部端点）严格高于 `GG`，则首个后枢最大窗口必为 `.separatedUp`。
  - **修正陈述**：将约束起点从 `atCut` 改为离开后回试段 `k + 1`（即 `ys` 上自 `k + 1` 起全部段严格高于 `GG`，下跌对偶为严格低于 `DD`），则首个后枢任意窗口必为 `.separatedUp`（下跌为 `.separatedDown`）。
  - **锐度检验**：将严格不等式 `GG < s.range.lo` 放宽为允许触及 `GG ≤ s.range.lo` 是否仍成立；以及最紧价位是否就是 `GG`。
- **(c) 新高子句的作用**：定义去掉「创出离开段新高」子句的 `TrendFormingNoNewHigh`（只保留三类离开与回试以来各段不回核），检验 (a) 与修正版 (b) 是否仍成立，并检查原版与去新高版是否存在分离见证。
- **(d) 序型空间结局读数**：在 8、9 段全量与 15、17 段各 10,000 条随机样本上，`TrendFormingProspect` 为真后再延长至多 10 段，统计三种结局（趋势确立 `separatedUp`/`separatedDown`、合成更大中枢 `expansionUp`/`expansionDown`、尚未成后枢）的比例，并给出按前枢奇偶长度及去掉新高子句的对照读数。

---

## 三、总结论一览

| 猜想子问 | 结论 | 核心定理 / 否证条目 | 最弱前提 |
|---|---|---|---|
| (a) 成立后的结局二分（上涨/下跌） | **证出**（极强版本） | `zigzag_trendFormingProspect_up_outcomes` / `_down_outcomes`；最弱版 `zigzag_departure_up_outcomes` / `_down_outcomes` | 仅需 `Zigzag P` + 第三类离开确立（无需不回核与创新高） |
| (b) 原陈述（仅 `atCut` 之后 `> GG`） | **否证** | `TrendFormingAtCutAboveGG` / `TrendFormingAtCutAboveGG_refuted`（内核判例 `atCutAboveGGWitness7_kernel`） | 7 段理论最短反例 `[3,0,1,0,4,2,5,4]` |
| (b) 修正版（自回试段 `k + 1` 起 `> GG` / `< DD`） | **证出** | `post_departure_above_GG_separatedUp` / `post_departure_below_DD_separatedDown`；最早切点补救 `zigzag_earliest_cut_guard_GG_separatedUp` / `_DD_` | 修正主定理适用于任意 `List (Seg P)`（无需 `Zigzag` 与新高） |
| (b) 锐度（放宽为 `≥ GG` 允许触及） | **否证** | `TrendFormingGuardGeGG` / `TrendFormingGuardGeGG_refuted`（内核判例 `guardGeGGWitness7_kernel`） | 7 段理论最短反例 `[1,0,1,0,3,2,4,1]` |
| (b) 精确充要刻画与结构锁定 | **证出** | `relPos_separatedUp_iff_forall_zSegs_gt`（及下跌对偶）；`zigzag_back_le_GG_forces_expansionUp`；`zigzag_odd_center_departure_up_forces_expansionUp`；`zigzag_zone_always_expansionUp_after_departure`（均含下跌对偶） | `relPos` 充要刻画对任意中枢对成立；三组结构锁定定理需 `Zigzag P` |
| (c) 去掉新高子句后 (a)、(b) | **证出**（新高子句对结局分类与保护价位不起作用） | `zigzag_trendFormingNoNewHigh_up_outcomes` / `_down_outcomes`；`post_departure_above_GG_separatedUp`；分离见证 `noNewHighSepWitness7_kernel` | 同上；7 段见证 `[1,0,1,0,3,2,3,2]` 显示无新高也能走出 `.separatedUp` |
| (d) 序型延长结局比例 | **已完成读数** | `ChanLabTools.TrendFormingCheck`（不入台账） | 8/9 段全量 + 15/17 段各 10,000 条随机样本，全项 `other = 0` |

---

## 四、证伪做法、范围、种子与统计结果

证伪工具：`formal_lab/ChanLabTools/TrendFormingCheck.lean`（不入台账）。

### 4.1 证伪范围与方法

1. **3 至 8 段全量穷举**（`falsifyExact 3 8`，耗时 49 秒）：遍历全部共端交替折线序型（共 250,688 条），对每条折线检查全部中枢窗口、双方向（`.up`/`.down`）、全部合法切点 `atCut` 与全部后枢延伸窗口。
2. **9 段全量穷举**（`falsifyShard 9 0..3 4`，4 进程分片并行，耗时 2 分 38 秒）：遍历全部 2,018,686 条 9 段序型。
3. **10 段精确前件过滤全量穷举**（`falsifyLen10FilteredShard 0..3 4`，4 进程分片并行，耗时 9 分 28 秒至 13 分 26 秒）：枚举全部 219,798 条 8 段序型，保留所有「首块前枢在 8 段内已完成第三类离开（`k ≤ 6`）且在 `atCut ≤ 8` 上满足 `TrendFormingProspect` 或至第 8 段尚未回核（`trendFormingNoNewHigh ... 8 = true`，无损覆盖 `atCut = 9, 10` 才首次创新高的全部情形）」的 60,144 条前缀，再精确枚举其全部 2 步序型延长，共核验 5,269,996 条 10 段序列。
4. **12 至 17 段随机样本**（`falsifyRandom [12, 13, 14, 15, 16, 17] 3500 2634107001`，耗时 34 秒）：每长度 3,500 条（总计 21,000 条），种子 `2634107001`；偶数序号采用随机游走 `genRandomZigzag`，奇数序号采用有界均匀折线 `genBoundedZigzag`（与仓内 `TowerRewrite` 对齐）。

### 4.2 证伪汇总表

| 范围 | 序列数 | `tfpChecks` | `noNHChecks` | `depOnlyChecks` | (a)/(c)-(a) 失败 (`zZone`/`zone`) | 修正 (b)/(c)-(b) 失败 | 原 (b) 失败 (`bLitAtCutFail` / 首枢最大窗) | 锐度 `≥GG` 失败 (`bWeakTouchFail` / 首枢最大窗) | 非 Z 段跌破仍分离 | 无新高仍分离 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 至 6 段全量 | 4,304 | 0 | 0 | 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 | 0 |
| 7 段全量 | 26,586 | 1,480 | 6,300 | 7,764 | 0 / 0 | 0 / 0 | 448 / 448 | 118 / 118 | 0 | 240 |
| 8 段全量 | 219,798 | 45,604 | 173,300 | 240,404 | 0 / 0 | 0 / 0 | 12,604 / 7,196 | 2,596 / 1,140 | 0 | 1,632 |
| 9 段全量 | 2,018,686 | 1,159,388 | 4,012,492 | 6,029,364 | 0 / 0 | 0 / 0 | 255,916 / 90,942 | 40,538 / 12,558 | 1,272 | 16,300 |
| 10 段前件过滤全量 | 5,269,996 | 21,567,580 | 59,499,902 | 88,032,926 | 0 / 0 | 0 / 0 | 3,805,152 / 995,084 | 537,754 / 110,686 | 25,688 | 125,380 |
| 12 至 17 段随机（各 3,500，种子 `2634107001`） | 21,000 | 506,101 | 874,509 | 1,419,044 | 0 / 0 | 0 / 0 | 129,496 / 含于左列 | 30,763 / 含于左列 | 1,258 | 666 |

同步验证的三条结构不变式（上表全部范围内均为 **0 反例**）：
- `zoneSepHits = 0`：改用全覆盖凸包 `z.zone` 后从未出现 `.separatedUp`/`.separatedDown`；
- `oddLenSepFail = 0`：前枢长度 `z.cover.length` 为奇数（5、7、9 等）时从未出现 `.separatedUp`/`.separatedDown`；
- `backTouchSepFail = 0`：一旦回试段低点 `back.range.lo ≤ GG`（下跌 `DD ≤ back.range.hi`），从未出现 `.separatedUp`/`.separatedDown`。

---

## 五、最短反例、分离见证与缠论读法

### 5.1 原陈述 (b) 最短反例（7 段，理论最短）

- **条目**：`ChanLab.Tower.TrendFormingAtCutAboveGG` / `TrendFormingAtCutAboveGG_refuted`（内核判例 `atCutAboveGGWitness7_kernel`）
- **序列**：7 段折线 `atCutAboveGGWitness7 = [3, 0, 1, 0, 4, 2, 5, 4]`，6 段前缀 `atCutAboveGGPrefix6 = [3, 0, 1, 0, 4, 2, 5]`（3 至 6 段全量无前件与后枢同时成立的折线，故 7 段为理论最短）。
- **逐段拆解**：
  - 前枢最大窗口 `z = [0..4)`，覆盖 4 段 `[3,0]`、`[0,1]`、`[1,0]`、`[0,4]`，核 `core = [0, 1]`（`ZD = 0, ZG = 1`），Z 段为 `ys[0] = [0,3]` 与 `ys[2] = [0,1]`，故教义外缘上沿 `GG = 3`。
  - 离开段为 `ys[3] = [0, 4]`（`k = 3`）；第三类回试段为 `ys[4] = [2, 4]`（低点 `2 > 1 = ZG`，满足不回核，但 `2 ≤ 3 = GG`）；第 6 段 `ys[5] = [2, 5]` 创出新高 `5 > 4` 且不回核，因此在 `atCut = 6` 上 `TrendFormingProspect xs [z] .up 6 = true`。
  - 延长第 7 段 `ys[6] = [4, 5]`：`atCut = 6` 之后所有端点（`4` 与 `5`）全部严格高于 `GG = 3`。
  - 首个后枢 `firstSeedFrom ys 4 = some 4`，最大窗口 `next = [4..7)`（覆盖 `[2,4]`、`[2,5]`、`[4,5]`），其教义外缘下沿受 `ys[4]` 拖曳为 `2 ≤ 3 = GG`，故 `relPos z.zZone next.zZone = .expansionUp`（合成更大中枢，而非 `.separatedUp`）。
- **缠论读法**：主线 `TrendFormingProspect` 只检查回试段不回前枢核（`ZG < back.lo`），并不检查回试段是否站在波动上沿 `GG` 之上。在缠论笔段几何里，一旦三买回试低点已经落进前枢波动区间 `[ZG, GG]`（即核外、GG 内），后续哪怕行情一路高举高打再也不回 `GG`，新中枢的第一段已经把低点锚在 `GG` 以下，按教义外缘（`zZone`）两个中枢的波动区间必然重叠，自动触发中枢扩张，趋势确立读法从三买落地那一刻起就已注定失效。

### 5.2 (b) 锐度放宽（`≥ GG` 允许触及）最短反例（7 段，理论最短）

- **条目**：`ChanLab.Tower.TrendFormingGuardGeGG` / `TrendFormingGuardGeGG_refuted`（内核判例 `guardGeGGWitness7_kernel`）
- **序列**：7 段折线 `guardGeGGWitness7 = [1, 0, 1, 0, 3, 2, 4, 1]`，6 段前缀 `guardGeGGPrefix6 = [1, 0, 1, 0, 3, 2, 4]`。
- **逐段拆解**：前枢 `z = [0..4)`，`core = [0, 1]`，`GG = 1`。离开后三段依次为 `ys[4] = [2, 3]`、`ys[5] = [2, 4]`、`ys[6] = [1, 4]`，自 `k + 1 = 4` 起全部段都满足 `1 = GG ≤ s.range.lo`，仅末段恰好触及 `GG = 1`；但 `next = [4..7)` 的第三段 `ys[6]` 属于 Z 段（`next.zSegs` 含 `ys[4]` 与 `ys[6]`），使 `next.zZone.hull.lo = 1 = GG`，不满足 `gapUp` 所需的严格不等式，结果 `relPos z.zZone next.zZone = .expansionUp`。
- **缠论读法**：中枢分离要求波动区间严格不交（`GG < dd'`），哪怕只回踩精准点到 `GG` 一线不破，两个中枢外缘已经接触并发生扩张，因此最紧的单价位充分保护线是严格高于 `GG`（上涨）或严格低于 `DD`（下跌），不可放宽到「触及不破」。

### 5.3 非 Z 段跌破 `GG` 仍保持 `.separatedUp` 最短见证（9 段）

- **条目**：`ChanLab.Tower.nonZDipStillSepWitness9_kernel`
- **序列**：`[3, 0, 1, 0, 5, 4, 7, 6, 7, 2]`（3 至 8 段全量无此现象，9 段起首次出现）。
- **缠论读法**：前枢 `z = [0..4)` 的 `GG = 3`，首个后枢从 `n = k + 2 = 5` 开始延伸为偶数 4 段 `next = [5..9)`，其最后一段 `ys[8] = [2, 7]`（已跌破 `GG = 3`）按 `zSegs` 定义属于离开试探段而非 Z 段，教义外缘 `next.zZone` 只读 Z 段 `[ys[5], ys[7]]`（下沿 `4 > 3 = GG`），故 `relPos z.zZone next.zZone` 仍为 `.separatedUp`。这说明「自 `k + 1` 起全段 `> GG`」是充分条件而非必要条件；真正的充要条件由 `relPos_separatedUp_iff_forall_zSegs_gt` 给出，即后枢的全部 Z 段严格高于 `GG`。

### 5.4 (c) 去掉新高子句仍走出趋势确立的最短分离见证（7 段）

- **条目**：`ChanLab.Tower.noNewHighSepWitness7_kernel`
- **序列**：`[1, 0, 1, 0, 3, 2, 3, 2]`（`z = [0..4)`，`GG = 1`，离开段 `ys[3] = [0, 3]`，回试段 `ys[4] = [2, 3]`，后续 `ys[5] = [2, 3]` 未创出高于 `3` 的新高）。
- **缠论读法**：在 `atCut = 6` 上，`TrendFormingNoNewHigh` 为真而 `TrendFormingProspect` 为假（缺少创新高），但第 7 段 `ys[6] = [2, 3]` 成后枢 `next = [4..7)` 后仍有 `relPos z.zZone next.zZone = .separatedUp`。结合已证定理，第 107 课的「非背驰类向上」（在主线里编码为「创出离开段新高」）对 (a) 的结局二分与 (b) 的保护价位均不起逻辑作用。

---

## 六、已入账定理与前提清单（共 33 条）

全部 33 条均入 `formal_lab/ledger.jsonl`（`topic = "Tower"`，`source = "#2634 猜想第二批"`），零 `sorry`，`#print axioms` 仅依赖 `{propext, Classical.choice, Quot.sound}` 的子集。

### 6.1 `formal_lab/ChanLab/Proved/Tower/TrendFormingReliability.lean`（27 条）

1. **前缀不变性与对偶基础（6 条，任意 `List (Seg P)`）**：
   - `trendFormingNoNewHigh_dual`、`trendFormingNoNewHigh_of_trendFormingProspect`、`trendFormingNoNewHigh_prefix_eq`、`trendFormingProspect_prefix_eq`、`window?_of_extract_eq_cover`、`departureIndex?_imp_window?_and_dep`。
2. **核心几何与猜想 10 (a) / (c)-(a)（9 条）**：
   - `relPos_up_of_core_gapUp`、`relPos_down_of_core_gapDown`（任意 `CoreHull P`）；
   - `zigzag_departure_up_next_geometry`（`Zigzag P`：证明 `k = z.stop - 1`、`n ∈ {k + 1, k + 2}`、`gapUp z.core next.core`、且 `next.a.range.lo = back.range.lo`）；
   - `zigzag_departure_up_outcomes`、`zigzag_departure_down_outcomes`（最弱前提二分，仅需第三类离开，同时覆盖 `zZone` 与 `zone`）；
   - `zigzag_trendFormingProspect_up_outcomes`、`zigzag_trendFormingProspect_down_outcomes`（猜想 10 (a) 主定理）；
   - `zigzag_trendFormingNoNewHigh_up_outcomes`、`zigzag_trendFormingNoNewHigh_down_outcomes`（猜想 10 (c)-(a) 主定理）。
3. **猜想 10 (b) 修正版、精确充要刻画与结构锁定（12 条）**：
   - `relPos_separatedUp_iff_forall_zSegs_gt`、`relPos_separatedDown_iff_forall_zSegs_lt`（任意两中枢精确充要条件）；
   - `post_departure_above_GG_separatedUp`、`post_departure_below_DD_separatedDown`（猜想 10 (b) 修正主定理，适用于任意 `List (Seg P)`，无需 `Zigzag` 与新高）；
   - `zigzag_earliest_cut_guard_GG_separatedUp`、`zigzag_earliest_cut_guard_DD_separatedDown`（最早切点 `atCut = k + 3` 补救定理，只需额外守住回试段 `back` 与 `atCut` 之后严格越过 `GG`/`DD`）；
   - `zigzag_back_le_GG_forces_expansionUp`、`zigzag_back_ge_DD_forces_expansionDown`（回试段一旦触及或跌破 `GG` / 升破 `DD`，后续必然扩张）；
   - `zigzag_odd_center_departure_up_forces_expansionUp`、`zigzag_odd_center_departure_down_forces_expansionDown`（奇数长前枢永远无法分离，必扩张）；
   - `zigzag_zone_always_expansionUp_after_departure`、`zigzag_zone_always_expansionDown_after_departure`（改用全覆盖凸包 `zone` 时恒为扩张，永不分离）。

### 6.2 `formal_lab/ChanLab/Proved/Tower/TrendFormingCases.lean`（4 条内核判例）

- `atCutAboveGGWitness7_kernel`、`guardGeGGWitness7_kernel`、`nonZDipStillSepWitness9_kernel`、`noNewHighSepWitness7_kernel`（全部经 `decide +kernel` 核验）。

### 6.3 已否证区（2 条）

- `formal_lab/ChanLab/Refuted/Tower/TrendFormingAtCutAboveGG.lean`：`TrendFormingAtCutAboveGG` 及 `TrendFormingAtCutAboveGG_refuted`
- `formal_lab/ChanLab/Refuted/Tower/TrendFormingGuardGeGG.lean`：`TrendFormingGuardGeGG` 及 `TrendFormingGuardGeGG_refuted`

---

## 七、猜想 10 (d) 序型空间结局读数

> **口径声明**：以下全部比例均为**共端交替折线序型空间**上的组合占比，反映算法结构在无先验偏好序型中的分布，**不是任何真实金融市场的统计概率或胜率**。

### 7.1 读数设计

- 基准数据集：
  - **8 段全量**：219,798 条全部 8 段序型，每命中条抽样 20 条 10 步延长轨迹（种子 `2634107008`）；
  - **9 段全量**：2,018,686 条全部 9 段序型，4 进程分片并行，每命中条抽样 10 条 10 步延长轨迹（种子 `2634107009`）；
  - **15 段与 17 段随机样本**：各 10,000 条随机序型（各超 5,000 条要求；偶数随机游走、奇数有界均匀，种子 `2634107015`），每命中条抽样 50 条 10 步延长轨迹。
- 三种切点口径同步报告：
  - `end`：基准序列末端 `atCut = len` 恰好满足 `TrendFormingProspect`（首块前枢，双方向）；
  - `first`：取基准序列上**首次**使 `TrendFormingProspect` 成立的最早切点 `atCut ≤ len`，再从该切点延长 1 至 10 步（反映信号刚触发时的实时视角）；
  - `end_noNH`：末端口径去掉新高子句（`trendFormingNoNewHigh`）作为 (c) 问定量对照。
- 延长评估：
  - 近端 `e = 1` 与 `e = 2` 做**全量精确序型枚举**（利用「一旦后枢最大延伸已被后续段锁死，此后任何延长均不改变首个后枢与 `relPos`」的无损加速，已通过样本对拍 `eq=true` 验证与暴力枚举逐一相等）；
  - 远端 `e = 1..10` 在每步从合法单步序型后继中均匀随机采样，同时报告 1 至 10 步汇总占比、按前枢奇偶长度分层占比，以及 `e = 1`、`e = 2`、`e = 10` 单步切片。

### 7.2 汇总读数表（全项 `other = 0`，零异常结局）

#### A. 基准末端口径（`atCut = len`，`TrendFormingProspect = true`）

| 数据集 | 基线序列数 | 命中数 (命中率) | 偶枢 / 奇枢 | `e=1` 全量 (确立 / 扩张 / 未成) | `e=2` 全量 (确立 / 扩张 / 未成) | `e=1..10` 抽样汇总 (确立 / 扩张 / 未成) | 偶枢 `e=1..10` (确立 / 扩张 / 未成) | 奇枢 `e=1..10` (确立 / 扩张 / 未成) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 段全量 | 219,798 | 13,238 (6.02%) | 10,260 / 2,978 | 4.19% / 90.01% / 5.80% | 2.73% / 97.27% / 0.00% | **2.23% / 97.30% / 0.47%** | 2.88% / 96.54% / 0.59% | 0.00% / 99.93% / 0.07% |
| 9 段全量 | 2,018,686 | 129,788 (6.43%) | 79,638 / 50,150 | 2.64% / 92.61% / 4.74% | 2.11% / 97.89% / 0.00% | **2.52% / 97.14% / 0.34%** | 4.11% / 95.74% / 0.15% | 0.00% / 99.37% / 0.63% |
| 15 段随机 | 10,000 | 2,272 (22.72%) | 1,212 / 1,060 | 6.80% / 92.42% / 0.78% | 7.80% / 92.20% / 0.00% | **9.26% / 90.69% / 0.06%** | 17.35% / 82.62% / 0.03% | 0.00% / 99.92% / 0.08% |
| 17 段随机 | 10,000 | 2,119 (21.19%) | 1,163 / 956 | 7.47% / 91.90% / 0.62% | 9.09% / 90.91% / 0.00% | **10.79% / 89.16% / 0.04%** | 19.66% / 80.32% / 0.02% | 0.00% / 99.92% / 0.08% |

#### B. 首次触发切点口径（`first`，自 `TrendFormingProspect` 首次为真的 `atCut` 起延长）

| 数据集 | 命中数 (命中率) | 偶枢 / 奇枢 | `e=1` 全量 (确立 / 扩张 / 未成) | `e=2` 全量 (确立 / 扩张 / 未成) | `e=1..10` 抽样汇总 (确立 / 扩张 / 未成) | `e=10` 远端切片 (确立 / 扩张 / 未成) | 偶枢 `e=1..10` 确立率 | 奇枢 `e=1..10` 确立率 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 段全量 | 22,886 (10.41%) | 16,820 / 6,066 | 3.67% / 85.38% / 10.96% | 2.45% / 97.55% / 0.00% | **2.31% / 96.60% / 1.09%** | 1.52% / 98.48% / 0.00% | 3.14% | 0.00% |
| 9 段全量 | 284,484 (14.09%) | 196,886 / 87,598 | 3.21% / 86.12% / 10.67% | 2.06% / 97.94% / 0.00% | **2.06% / 96.87% / 1.07%** | 1.36% / 98.64% / 0.00% | 2.98% | 0.00% |
| 15 段随机 | 4,623 (46.23%) | 2,780 / 1,843 | 4.49% / 86.87% / 8.64% | 2.71% / 97.29% / 0.00% | **3.09% / 96.02% / 0.89%** | 2.07% / 97.93% / 0.00% | 5.14% | 0.00% |
| 17 段随机 | 5,025 (50.25%) | 3,058 / 1,967 | 4.27% / 87.38% / 8.34% | 2.60% / 97.40% / 0.00% | **2.85% / 96.28% / 0.86%** | 1.94% / 98.06% / 0.00% | 4.69% | 0.00% |

#### C. 去掉新高子句对照（`end_noNH`，末端 `trendFormingNoNewHigh = true`）

| 数据集 | 命中数 (命中率) | `e=1` 全量 (确立 / 扩张 / 未成) | `e=2` 全量 (确立 / 扩张 / 未成) | `e=1..10` 抽样汇总 (确立 / 扩张 / 未成) | 对比原版 `end` 确立率 |
|---|---:|---:|---:|---:|---:|
| 8 段全量 | 28,666 (13.04%) | 3.79% / 93.36% / 2.85% | 2.34% / 97.66% / 0.00% | 1.84% / 97.95% / 0.21% | 2.23% 降至 1.84% |
| 9 段全量 | 260,368 (12.90%) | 2.39% / 95.19% / 2.41% | 1.75% / 98.25% / 0.00% | 2.01% / 97.82% / 0.17% | 2.52% 降至 2.01% |
| 15 段随机 | 2,587 (25.87%) | 6.24% / 93.08% / 0.68% | 7.15% / 92.85% / 0.00% | 8.48% / 91.47% / 0.05% | 9.26% 降至 8.48% |
| 17 段随机 | 2,341 (23.41%) | 7.12% / 92.31% / 0.56% | 8.64% / 91.36% / 0.00% | 10.12% / 89.84% / 0.04% | 10.79% 降至 10.12% |

### 7.3 读数结构解读

1. **未成后枢在 `e ≥ 2` 恒归零**：全部 12 组实验在 `e = 2..10` 的 `unformed` 严格为 0。其数学原因已由 `zigzag_departure_up_next_geometry` 证出：触发时 `atCut ≥ k + 3` 而首个后枢起点 `n ≤ k + 2`，故只要再延长 2 段就必满足 `ys.length ≥ k + 5 ≥ n + 3`，首个后枢必定成型。
2. **奇枢确立率恒为 0.00%**：全部数据集上奇数长前枢的 `sep` 占比精确为 0.00%，与定理 `zigzag_odd_center_departure_up_forces_expansionUp` 严丝合缝。
3. **扩张占绝对多数的原因**：在无趋势偏置的序型空间里，一方面约三成至四成半命中落在奇数长前枢（结构锁死 100% 扩张），另一方面即使在偶数长前枢上，`TrendFormingProspect` 也未要求回试段高于 `GG` 且后续新中枢每个 Z 段都可能回踩到 `GG` 以下。在 15/17 段末端口径 `end` 中，因为条件筛选了「经历 15 至 17 段仍不回核」的序列，确立率较 `first` 口径显著抬升至 9.26% 与 10.79%（偶枢达 17.35% 与 19.66%）。

---

## 八、对操盘意味着什么

以下全部解读仅描述算法在**任何行情下严格保证的结构性质**，不对真实市场的未来涨跌做概率外推。

1. **关于 (a) 结局二分（已证）**：一旦 `TrendFormingProspect`（甚至只要第三类离开本身）在合法折线上确立，无论后面行情怎么走，新长出来的第一个后枢绝对不会与前枢发生核重叠，更不会反向分离或反向扩张，结局只剩「趋势确立」与「中枢扩张」二选一。这保证了该信号在结构上没有「直接翻成反向趋势」的可能，最大的结构退化就是变成更大级别震荡中枢。
2. **关于 (b) 失效价位与原陈述被否证（否证 + 修正已证）**：交易者绝不能在信号触发时只盯着「以后别跌破 `GG`」来判断趋势是否保住。必须**先回看三买回试段低点**（以及前枢段数的奇偶性）：如果前枢本身是奇数段（5、7、9 段等），或者三买回试段低点已经触及或低于 `GG`，那么算法已经提前锁死「后续必然合成更大中枢」，后面涨再高也无法把首个后枢变成 `separatedUp`。只有在前枢为偶数段、回试段严格站稳 `GG` 上方，且自回试段起后续各段始终严格不触及 `GG`（上涨）或 `DD`（下跌）时，算法才严格保证首个后枢必然确立趋势；一旦任何后续 Z 段哪怕精准触及 `GG` 一线不破，趋势分离保证即刻失效。
3. **关于 (c) 第 107 课「创出离开段新高」子句（已证）**：在本主线口径下，这条新高条件对「防反向/防核重叠」与「`GG` 保护线」两项结构保证都**不起任何逻辑作用**；实盘若希望从结构上过滤掉注定扩张的假趋势信号，真正起决定作用的补充过滤不是「是否创新高」，而是「前枢为偶数长」与「回试段及后续严格站在 `GG` 之上（下跌站在 `DD` 之下）」。
4. **关于 (d) 序型读数**：序型空间中绝大多数无偏延长最终落入中枢扩张（`first` 口径下约 96% 至 97% 扩张、仅约 2% 至 3% 确立趋势），且最多再走 2 段就必见分晓（`e ≥ 2` 时不再存在「尚未成后枢」）。这提醒交易者：主线 `TrendFormingProspect` 更准确地说是「已摆脱核重叠、进入方向性演化的早筛」，而非「大概率独立趋势确立」的保证；不过该占比来自无偏序型组合计数，不等同于真实市场胜率。

---

## 九、推送前自查命令与退出码

全部命令于分支头 `f7bc66285fad46a1ba6d31d5fb56449ed2c084f4` 依次执行并核验：

| 检查项 | 命令 | 关键输出 | 退出码 |
|---|---|---|---|
| 研究库与工具构建 | `cd formal_lab && LEAN_NUM_THREADS=4 MATHLIB_NO_CACHE_ON_UPDATE=1 lake build --wfail ChanLab ChanLabTools` | `Build completed successfully (1982 jobs).` | `0` |
| 台账核验 | `LEAN_NUM_THREADS=4 MATHLIB_NO_CACHE_ON_UPDATE=1 python3 -I formal_lab/tools/lab.py admit --check` | `LAB GREEN OK 510` | `0` |
| 提交预检 | `python3 -I formal_math/verification/precheck/precheck.py "$PWD" 6fd8e944a2048893c5fcc6058b3117702352b7b1 f7bc66285fad46a1ba6d31d5fb56449ed2c084f4 lab/conj2-trend` | `PRECHECK GREEN OK f7bc66285fad46a1ba6d31d5fb56449ed2c084f4 role=-` | `0` |
| 主线零重编核验 | `cd formal_math && LEAN_NUM_THREADS=4 MATHLIB_NO_CACHE_ON_UPDATE=1 lake build --wfail` | `Build completed successfully (3996 jobs).`（仅 `Replayed Chan.Smoke`，零重编） | `0` |
| 公理检查 | `cd formal_lab && lake env lean /var/tmp/fm-pre-2634-conj2-trend/check_axioms.lean` | 全部 33 条新定理仅含 `propext`、`Classical.choice`、`Quot.sound` 子集，无 `sorryAx` 与 `Lean.ofReduceBool` | `0` |
| 改动边界检查 | `GIT_PAGER=cat git diff --numstat 6fd8e944a2048893c5fcc6058b3117702352b7b1..HEAD` | 仅新增 5 个 `.lean` 文件并在 `formal_lab/ledger.jsonl` 纯新增 33 行（0 删除） | `0` |

---

## 十、观察

1. **与第二批甲第 1 条保护价位的结构对照**：
   - 在前枢结构稳定性问题（如「已落定中枢是否被后续段破坏或延伸」）中，关键价位是中枢核边 `ZG` / `ZD`（决定是否触核、是否构成三买或回核）。
   - 而在第 107 课趋势确立问题中，核边 `ZG` / `ZD` 仅够保证「不回核、不反向、只剩分离或扩张二选一」；要把「趋势确立」与「中枢扩张」彻底分开，保护价位必须外推到前枢教义外缘 `GG = z.zZone.hull.hi`（上涨严格 `> GG`）或 `DD = z.zZone.hull.lo`（下跌严格 `< DD`），且约束起点必须包含第三类回试段 `k + 1`，不能只从 `atCut` 往后看。
2. **奇数长前枢的隐性陷阱**：
   - 原本很容易误以为任意长度的前枢都能在三买后走出 `.separatedUp`。但在主线教义外缘 `zZone` 定义下，奇数长中枢的末段（同时也是第三类离开段）本身属于 Z 段，使得 `GG ≥ leave.hi = back.hi ≥ back.lo` 恒成立，从而在 `Zigzag` 上把「所有奇数长前枢」彻底锁死在 `.expansionUp`。这在 (d) 的全量与随机读数里占了命中样本的 22% 至 47%，是导致趋势确立比例偏低的头号结构因子。
3. **教义外缘 `zZone` 与全覆盖凸包 `zone` 的根本分野**：
   - 定理 `zigzag_zone_always_expansionUp_after_departure`（及下跌对偶）表明：如果把相对位置的定义从 `zZone` 换成全覆盖凸包 `zone`，在任何 `Zigzag` 上三买之后的首个后枢都**永远不可能分离**（100% 扩张）。这反过来从形式化上解释了为什么主线必须区分教义外缘 `zZone` 与全覆盖凸包 `zone`。
4. **10 段过滤口径的取舍**：
   - 10 段全量序型约 2,000 万条，若按任意中枢离开过滤仍有约 1,000 万条（单分片预计超 15 分钟）。因此按任务书「10 段可只枚举满足前件的部分」的指示，改为首块前枢无损前件过滤（精确覆盖全部首块前枢在 10 段内触发 `TrendFormingProspect` 并成后枢的序列，共 5,269,996 条、21,567,580 次核验），4 分片分别在 9 分 28 秒至 13 分 26 秒内全部完成，严格遵守 15 分钟上限。
5. **非 Z 段跌破的边角语义**：
   - 9 段见证 `nonZDipStillSepWitness9` 揭示了一个精微口径差：若首个后枢从 `k + 2` 起并延伸为偶数段，其最末一条离开试探段不属于 `next.zSegs`，哪怕跌破 `GG` 也不会把 `relPos z.zZone next.zZone` 变成 `.expansionUp`。这说明如果未来要在实盘口径中把「后枢最后一段反杀破 `GG`」也视作失效，需要区分「后枢 Z 段外缘」与「后枢全部覆盖段外缘」。
