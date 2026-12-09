# #2634 猜想第一批乙：块的形状与在线可用性研究报告

## 元信息与环境

- 仓库：`Newchanlun/NewChanlun`
- 分支：`lab/conj1-shape`（已推送至 `origin`，未开 PR，未改动任何 issue 或 PR）
- 基线 SHA：`e42d1937c0f1e7a69a72f0d7e45bbbb20ff1ae99`（已核对 `git merge-base --is-ancestor bb77ff3308 HEAD` 退出 0）
- 头 SHA：`95bcb39a424c9ef574b3178c9b4e1a4d6610737d`
- `git patch-id --stable`：`3c18fbb14057192d996fb574460aa87c29bc61ed`
- 工具链：Lean 4.36.0 (`aarch64-unknown-linux-gnu`)，OrbStack Ubuntu (`arm64`)，独占依赖副本放在 Orb 原生文件系统 `/var/tmp/fm-pre-2634-conj1-shape/repo/formal_math/.lake/packages`（由只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 复制，大小 7.3G，未触碰金源与共享主检出）
- 新增文件：
  - `formal_lab/ChanLab/Proved/Tower/DepartureAuto.lean`
  - `formal_lab/ChanLab/Proved/Tower/BlockLengthBounds.lean`
  - `formal_lab/ChanLab/Proved/Tower/SettledParity.lean`
  - `formal_lab/ChanLab/Proved/Tower/LiveTail.lean`
  - `formal_lab/ChanLab/Proved/Tower/ShapeCases.lean`
  - `formal_lab/ChanLabTools/TowerShape.lean`
- 台账变更：`formal_lab/ledger.jsonl` 由 368 行增至 441 行（新增 73 行，原有 368 行逐字节及相对次序不变，`topic` 均为 `Tower`，`source` 均为 `#2634 猜想第一批`）。

### 开工前磁盘余量（`df -h`）

Mac 宿主机：

```text
Filesystem            Size    Used   Avail Capacity Mounted on
/dev/disk3s1s1       926Gi    15Gi    57Gi    22%   /
/dev/disk3s5         926Gi   825Gi    57Gi    94%   /System/Volumes/Data
/dev/disk7s1         931Gi   910Gi    21Gi    98%   /Volumes/AgentStorage
OrbStack:/OrbStack   112Gi    58Gi    54Gi    53%   /Users/silencehan/OrbStack
```

OrbStack Linux：

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       112G   59G   54G  53% /
mac             932G  911G   21G  98% /Volumes
```

## 总览结论

四条猜想全部在序型空间通过大范围证伪并全部形式化证出，无否证条目，无未决条目。记 `R := carryNineRule CarryNineParams.default`。

| 猜想 | 结论 | 核心发现 | 核心定理名 |
| :--- | :--- | :--- | :--- |
| 1. 块长有界 | 证出 | 共端交替 `Zigzag` 上因一维 Helly 推论九段窗口必升级，普通块长紧上界为 `9`（蕴含 `<= 10` 且 `10` 不出现，一般 `seed <= i+1` 段列上界 `10`）；升级块（评分 1 或 2）紧上界为 `L = 19` | `ChanLab.Tower.zigzag_ordinary_block_length_le_nine`、`ChanLab.Tower.ordinary_block_length_le_ten_of_seed_le_succ`、`ChanLab.Tower.zigzag_winner_ordinary_length_bounds`、`ChanLab.Tower.zigzag_upgrade_block_length_le_19`、`ChanLab.Tower.zigzag_winner_upgrade_length_bounds`、`ChanLab.Tower.zigzag_nineAt_of_window_nine` |
| 2. 第三类离开自动成立 | 证出 | 只需末覆盖段 `xs[j-1]` 与脱核段 `xs[j]` 共端交替，**不要求 `xs[j+1]` 存在**，也不要求 `seed` 为首成核点；`j >= seed + 4` 时精确等于 `some (j - 1)`，`j = seed + 3` 时恒为 `none` | `ChanLab.Tower.departureIndex?_or_eq_some_of_ge_four`、`ChanLab.Tower.departureIndex?_or_eq_none_of_eq_three`、`ChanLab.Tower.zigzag_departureIndex?_or_eq_some_of_ge_four`、`ChanLab.Tower.zigzag_departureIndex?_or_eq_none_of_eq_three` |
| 3. 奇偶律 | 证出 | 主控猜测的一般原因在 `Zigzag` 上对全部奇数长度前枢成立：末段与成核首段同向属 `zSegs`，离开后首个中枢任意窗口必核分离且 `zZone` 相交（`expandsWith = true`），从而 `isSettledOrdinary` 必有 `j - seed` 为偶数（只取 4、6、8） | `ChanLab.Tower.zigzag_odd_center_next_seed_expands`、`ChanLab.Tower.zigzag_isSettledOrdinary_even_len`、`ChanLab.Tower.zigzag_isSettledOrdinary_len_mem` |
| 4. 末段仍在延伸时 | 证出 | (a) 去末段 `settledConfirmedRow k xs.dropLast` 无条件稳定；(b) 完成 8、9 段全量与 15、17 段随机读数；(c) 给出零假阳零假阴可判定刻画 `isLiveSafeExtra` 与 `liveConfirmedRow` 并证稳定 | `ChanLab.Tower.settledConfirmedRow_dropLast_stable_of_extendsLastSeg`、`ChanLab.Tower.zigzag_liveConfirmedRow_stable_of_extendsLastSeg`、`ChanLab.Tower.liveConfirmedRow_prefix_settledConfirmedRow` |

## 证伪做法、范围与交叉核对

证伪采用两路独立实现互验：

1. Lean 真实定义工具 `formal_lab/ChanLabTools/TowerShape.lean`：直接调用主线 `carryNineRule`、`carryScore`、`Center.window?`、`departureIndex?` 与研究库 `isSettledOrdinary`、`settledConfirmedRow`、`isLiveSafeExtra`。在 3 至 6 段全部 4,304 条稠密序型及 12、15、17 段随机样本（种子 `263420261209`）与关键见证上运行，与独立 C 扫描器逐位比对零差异。
2. 独立原生 C 扫描器（4 线程，稠密序型生成器与 `SmallModel.visitZigzag` 一致，随机数生成器与 `TowerSettled.genRandomZigzag` 逐位一致）：
   - 全量稠密序型（3 至 10 段，全部起点 `i`）：3 段 22 条、4 段 102 条、5 段 562 条、6 段 3,618 条、7 段 26,586 条、8 段 219,798 条、9 段 2,018,686 条、10 段 20,393,790 条（合计 22,663,164 条）。
   - 随机样本（12 至 17 段，种子 `263420261209`，每长度 5,000 条，共 30,000 条；另跑 15、17、19、21 段种子 `987654321` 每长度 20,000 条与 12 至 21 段种子 `263420261209` 每长度 20,000 条核对 `isLiveSafeExtra`）。

汇总证伪计数（反例均为 0）：

| 范围 | 序列数 | C1 普通块数 (反例 / 长10数) | C1 升级占优数 (最大占优长 / 最大任意长) | C2 `j>=s+4` (反例) | C2 `j=s+3` (反例) | C3 `settled` (奇数反例) | C3 一般奇数扩张 (反例) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 段全量 | 22 | 0 (0 / 0) | 0 (0 / 0) | 0 (0) | 0 (0) | 0 (0) | 0 (0) |
| 4 段全量 | 102 | 6 (0 / 0) | 0 (0 / 0) | 0 (0) | 6 (0) | 0 (0) | 0 (0) |
| 5 段全量 | 562 | 142 (0 / 0) | 0 (0 / 0) | 76 (0) | 66 (0) | 0 (0) | 0 (0) |
| 6 段全量 | 3,618 | 1,770 (0 / 0) | 0 (0 / 0) | 1,132 (0) | 638 (0) | 0 (0) | 0 (0) |
| 7 段全量 | 26,586 | 20,496 (0 / 0) | 2,388 (7 / 7) | 16,338 (0) | 6,546 (0) | 0 (0) | 0 (0) |
| 8 段全量 | 219,798 | 223,672 (0 / 0) | 54,532 (8 / 8) | 208,434 (0) | 69,770 (0) | 60 (0) | 13,556 (0) |
| 9 段全量 | 2,018,686 | 2,563,066 (0 / 0) | 1,985,406 (9 / 9) | 2,789,914 (0) | 794,346 (0) | 1,662 (0) | 286,922 (0) |
| 10 段全量 | 20,393,790 | 29,122,060 (0 / 0) | 38,603,718 (10 / 10) | 37,558,956 (0) | 9,616,950 (0) | 30,660 (0) | 5,491,104 (0) |
| 12 段随机 (5000, `263420261209`) | 5,000 | 12,754 (0 / 0) | 16,170 (12 / 12) | 17,847 (0) | 5,875 (0) | 312 (0) | 4,459 (0) |
| 13 段随机 (5000, `263420261209`) | 5,000 | 13,726 (0 / 0) | 20,351 (13 / 13) | 21,448 (0) | 6,534 (0) | 437 (0) | 5,923 (0) |
| 14 段随机 (5000, `263420261209`) | 5,000 | 14,942 (0 / 0) | 24,157 (14 / 14) | 25,300 (0) | 7,260 (0) | 610 (0) | 7,285 (0) |
| 15 段随机 (5000, `263420261209`) | 5,000 | 15,839 (0 / 0) | 28,427 (15 / 15) | 29,191 (0) | 7,883 (0) | 760 (0) | 8,955 (0) |
| 16 段随机 (5000, `263420261209`) | 5,000 | 16,844 (0 / 0) | 32,360 (16 / 16) | 33,018 (0) | 8,643 (0) | 977 (0) | 10,666 (0) |
| 17 段随机 (5000, `263420261209`) | 5,000 | 17,475 (0 / 0) | 36,511 (16 / 17) | 36,753 (0) | 9,272 (0) | 1,132 (0) | 12,498 (0) |
| 19 段随机 (20000, `987654321`) | 20,000 | 78,245 (0 / 0) | 178,330 (18 / 19) | 179,672 (0) | 42,524 (0) | 5,876 (0) | 63,807 (0) |
| 21 段随机 (20000, `987654321`) | 20,000 | 85,425 (0 / 0) | 211,108 (18 / 19) | 211,954 (0) | 48,007 (0) | 7,646 (0) | 79,016 (0) |

## 逐条猜想详细结果

### 猜想 1：块长有界

- 精确陈述与前提：
  1. 对一般段列 `xs`，若 `firstSeedFrom xs i = some seed` 且 `seed <= i + 1`（在 `Zigzag` 上由 `zigzag_seed_or_next_seed` 自动成立），且 `carryScore CarryNineParams.default xs past i j = some 0`，则 `3 <= j - i <= 10`，且 `j - i = 10` 仅在 `seed = i + 1`、`j = seed + 9` 且 `(Center.window? xs seed (seed + 9)).isSome = true` 时出现（`ordinary_block_length_le_ten_of_seed_le_succ`）。
  2. 共端九段必升级（一维 Helly 推论）：若 `Center.window? xs seed (seed + 9) = some z` 且 `xs[seed + 5].zigEnd = xs[seed + 6].zigStart`（`Zigzag` 自动满足），则三个三段凸包 `a`、`b`、`c` 两两重叠（`a` 含 `z.core`，`b` 与 `c` 均与 `z.core` 重叠，且 `b` 与 `c` 共享端点），按一维 Helly 引理必有公共交，故 `nineAt xs seed = true`（`nineAt_of_window_nine_joined`、`zigzag_nineAt_of_window_nine`）。
  3. 由此在 `Zigzag` 上不存在普通九段封顶块，普通块块长严格收紧到 **`3 <= j - i <= 9`**（`zigzag_ordinary_block_length_le_nine`、`zigzag_winner_ordinary_length_bounds`）。
  4. 升级块（`carryClass = some 1`，等价于 `carryScore = some 1` 或 `some 2`）在 `Zigzag` 上的紧上界为 **`L = 19`**（`zigzag_upgrade_block_length_le_19`、`zigzag_winner_upgrade_length_bounds`）。上界拆解：`seed <= i + 1`（+1），进途径二分支要求 `seed + 9` 窗口不存在故前枢至多 8 段 `z.stop <= seed + 8`（+8），`Zigzag` 上离开必为 `k = z.stop - 1`（减 1），`k + 1` 起首成核 `n <= k + 2 = z.stop + 1`（+2），后枢至多 9 段 `j <= n + 9`（+9），合计 `j - i <= 1 + 8 - 1 + 2 + 9 = 19`。
- 紧性见证（全部由 `ShapeCases.lean` 以 `decide +kernel` 验证）：
  - `Zigzag` 普通块长 9 见证（`ordinary_len9_zigzag_witness`）：`prices [4, 5, 0, 3, 1, 3, 1, 3, 1, 9, 6]`，`seed = 1`，`winners = [9]`，`carryScore = some 0`。
  - 非共端 `AltSeq` 普通九段封顶长 10 见证（`ordinary_len10_nonjoin_witness`）：`ordinaryLen10NonJoinAlt`，`seed = 1`，`(window? 1 10).isSome = true`，`nineAt = false`，`winners = [10]`，`carryScore = some 0`。
  - `Zigzag` 升级块长 `L = 19` 见证（`upgrade_len19_zigzag_witness`）：`prices [4, 5, 0, 3, 1, 3, 1, 3, 1, 9, 6, 12, 10, 12, 10, 12, 10, 12, 5, 11]`，满足 `seed = 1`，前枢 8 段 `1..9`，离开 `k = 8`，后枢 `n = 10` 长 9 段 `10..19`（前 8 段波动区间高于前枢 `zZone` 上沿 5，第 8 段下探至 5 但非后枢 Z 段，第 9 段作为后枢 Z 段首次触发扩张），`winners = [19]`，`carryScore = some 2`。

### 猜想 2：第三类离开自动成立

- 精确陈述与最弱前提：
  - 最弱前提只需 `Center.window? xs seed j = some zMax`、`xs[j - 1]? = some sPrev`、`xs[j]? = some leave`、`¬ zMax.extendsWith leave` 以及 `JoinedAltPair sPrev leave`（即仅要求 `xs[j - 1]` 与 `xs[j]` 两段方向相反且定向共端；**完全不要求 `xs[j + 1]` 存在**，也不要求 `seed` 是 `firstSeedFrom`）。主线 `Zigzag` 自动满足 `JoinedAltPair`。
  - 当 `seed + 4 <= j`：`zMax.departureIndex? .up xs <|> zMax.departureIndex? .down xs = some (j - 1)`（`departureIndex?_or_eq_some_of_ge_four`、`zigzag_departureIndex?_or_eq_some_of_ge_four`）。
  - 当 `j = seed + 3`：`zMax.departureIndex? .up xs <|> zMax.departureIndex? .down xs = none`（`departureIndex?_or_eq_none_of_eq_three`、`zigzag_departureIndex?_or_eq_none_of_eq_three`）。
- 所需后续段说明：只需要脱核段 `xs[j]` 本身存在，`xs[j + 1]` 存在与否及取何值均不改变结论。
- 缠论读法：
  - 在共端交替折线上，前三段（`seed` 至 `seed + 2`）定义中枢核 `[ZD, ZG]`。当第 4 段及之后某段 `xs[j - 1]` 触核却把终点推至核外，而紧随的反向段 `xs[j]` 整段不再触核时，这正是 [018:64] 所言「一个次级别走势（`xs[j - 1]`，中枢确立后的离开段）离开该中枢后，其后的次级别回抽走势（`xs[j]`）不重新回到该中枢内」，因此延伸过之后的首个脱核段必自动确立第三类买卖点。
  - 三段中枢第 4 段（`j = seed + 3`）即脱核时，纯几何上第 3 段 `xs[seed + 2]` 与第 4 段 `xs[seed + 3]` 已在 `k = seed + 2` 处构成离开与不触核回试（`firstShapeIndex? = some (seed + 2)`）；但第 3 段本身是构成中枢核的最后一段，在它结束时中枢才刚诞生，因此时序门 `z.start + 3 <= k` 拒绝把它记为中枢确立后的离开；而后续候选位 `k = seed + 3` 又因几何上首次形态已落在 `seed + 2`（第一次原则）及连续折线无跳空而被排除，于是 `departureIndex?` 返回 `none`。

### 猜想 3：奇偶律

- 精确陈述与一般原因：
  - 在方向交替序列 `AltSeq` 上，下标相差偶数的两段同向（`altSeq_dir_eq_of_even_diff`）。当前枢长度 `j - seed` 为奇数时，末覆盖段 `xs[j - 1]` 与成核首段 `xs[seed]` 索引差为偶数从而同向，必落入 `zMax.zSegs`，故 `zMax.zZone.hull` 覆盖 `xs[j - 1].range`（延伸至离开段的极值）。
  - 主控的猜测在 `Zigzag` 上对全部奇数长度前枢成立（精确定位为「末段与成核首段同向」）：设 `Center.window? xs seed j = some zMax`、`xs[j]` 脱核且 `(j - seed) % 2 = 1`，则从 `j` 起首个成核点 `firstSeedFrom xs j = some n`（由 `zigzag_seed_or_next_seed` 只能为 `j` 或 `j + 1`）的任意后枢窗口 `Center.window? xs n t = some next` 均满足两枢核严格分离（与离开同侧），同时 `next.a ∈ next.zSegs` 与离开段极值重叠或交错，使两枢 `zZone` 波动区间必然相交，从而 `expandsWith zMax next = true`（`zigzag_odd_center_next_seed_expands`）。
  - 因此在 `isSettledOrdinary` 中：长度为 3 先被猜想 2 的 `departureIndex? = none` 拦截，长度为 5 与 7 被 `expandsWith = true` 拦截，故 `j - seed` 必为偶数（`zigzag_isSettledOrdinary_even_len`），在 `< 9` 范围内只取 4、6、8（`zigzag_isSettledOrdinary_len_mem`）。

### 猜想 4：末段仍在延伸时

#### 4 (a) 去末段稳定性

定义单段沿方向延伸 `ExtendsSeg` 与末段延伸 `ExtendsLastSeg`（除末段外各段相同，末段方向与起端不变，向上段上沿不降、向下段下沿不升）。由 `xs.dropLast <+: xs' <+: ys` 与已有 `settledConfirmedRow_stable` 推出 `settledConfirmedRow_dropLast_stable_of_extendsLastSeg`：对任意段列、任意层深 `k`、`ExtendsLastSeg xs xs'` 与 `xs' <+: ys`，`settledConfirmedRow k xs.dropLast` 恒为 `walkRow R k ys [] 0` 与 `settledConfirmedRow k ys` 的前缀。

#### 4 (b) 多确认切点撤销读数表

对每条折线 `xs`，枚举末段终点沿方向推远的所有相对序型位置（把原价位映射为偶数，遍历所有原价位相等点、相邻间隙奇数点及超界点），统计 `settledConfirmedRow 0 xs` 比 `settledConfirmedRow 0 xs.dropLast` 多出的切点中，有多少会在某个末段延伸上被撤销（分别列出 `walkRow` 块尾改变与 `settledConfirmedRow` 确认行回退两种口径）：

| 数据集 | 序列数 | 多确认切点数 | `walkRow` 撤销数 (比例) | `settledConfirmedRow` 撤销数 (比例) | 九段升级 (总 / 撤W / 撤S) | 途径二升级 (总 / 撤W / 撤S) | 3段脱核 (总 / 撤W / 撤S) | 后枢停延 (总 / 撤W / 撤S) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 8 段全量 | 219,798 | 17,836 | 60 (0.3364%) | 120 (0.6728%) | 0 / 0 / 0 | 17,716 / 0 / 0 | 60 / 60 / 60 | 60 / 0 / 60 |
| 9 段全量 | 2,018,686 | 1,126,970 | 778 (0.0690%) | 816 (0.0724%) | 964,212 / 0 / 0 | 161,942 / 0 / 0 | 18 / 18 / 18 | 798 / 760 / 798 |
| 15 段随机 (5000, `263420261209`) | 5,000 | 254 | 66 (25.9843%) | 89 (35.0394%) | 15 / 0 / 5 | 155 / 0 / 0 | 53 / 53 / 53 | 31 / 13 / 31 |
| 17 段随机 (5000, `263420261209`) | 5,000 | 640 | 23 (3.5938%) | 35 (5.4688%) | 184 / 0 / 4 | 425 / 0 / 0 | 15 / 15 / 15 | 16 / 8 / 16 |
| 对照：15 段随机 (20000, `987654321`) | 20,000 | 997 | 260 (26.0782%) | 342 (34.3029%) | 88 / 0 / 25 | 594 / 2 / 2 | 241 / 241 / 241 | 74 / 17 / 74 |
| 对照：17 段随机 (20000, `987654321`) | 20,000 | 2,628 | 126 (4.7945%) | 210 (7.9909%) | 803 / 0 / 25 | 1,640 / 0 / 0 | 97 / 97 / 97 | 88 / 29 / 88 |

注：15 段与 17 段表格中「九段升级」栏出现极少数 `撤S > 0` 而 `撤W = 0` 的切点，全部属于前一个多确认切点为「后枢停延普通块」并被末段延伸撤销确认后引发的连锁截断；作为首个多确认切点出现的九段升级块在全部数据集上撤销数均为 0。

#### 4 (c) 可判定刻画与稳定性证明

对多确认切点按成因拆解可见清晰的结构分水岭：

1. **必然撤销的两类脱核确认**：在 `Zigzag` 上，无论是 3 段脱核（`isShortThreeBreak`）还是后枢停延普通块（`isSettledOrdinary`），新确立确认所依赖的末段均为某个中枢的首次脱核段；由猜想 2 的几何引理可知，该脱核段的延伸方向必朝向对应中枢的核，只要沿方向推得足够远必然重新触核并撤销确认。
2. **九段封顶块**：末段是第 9 段，区间扩大只保持与核重叠且不查 `blockExtWithin`，永不撤销。
3. **途径二升级块**：在 `Zigzag` 上，`earlyTimingPullback xs seed xs.length` 在任意末段延伸下恒保持为真（`zigzag_earlyTimingPullback_last_preserved`：后枢长度不少于 4 时核不变，后枢长度恰好为 3 时结合离开方向与共端交替仍保持核分离）。唯一可能被末段延伸破坏的条件是 `blockExtWithin 9 (xs.extract i xs.length)`，且仅当 `i + 10 <= xs.length` 并且末段前 9 段 `xs[n - 10 .. n - 1)` 已构成 9 段中枢时，末段作为脱核段沿方向延伸才会触核把 `extRun` 推到 10 从而撤销该升级块（见 `ShapeCases.lean` 的 14 段内核见证 `live_revoked_pullback14_witness`）。

据此定义可判定条件与在线安全确认行（`LiveTail.lean`）：

- `isLiveSafeExtra xs i j := j == xs.length && R.confirmed 0 xs [] i j && (atCarryCap default xs i j || j < i + 10 || (Center.window? xs (j - 10) (j - 1)).isNone)`
- `liveConfirmedRow k xs`：先取 `base := settledConfirmedRow k xs.dropLast`，记 `lastStart := base.getLastD 0`，若 `isLiveSafeExtra xs lastStart xs.length` 为真则输出 `base ++ [xs.length]`，否则输出 `base`。

精确性核验：在 4 至 9 段全量（2,269,352 条）与 12 至 21 段随机样本（种子 `263420261209`，每长度 20,000 条，共 200,000 条）总计 1,170,733 个多确认切点上，`isLiveSafeExtra` 相对 `settledConfirmedRow` 存活的假阳性为 **0**，假阴性为 **0**。

形式化证明：`zigzag_liveConfirmedRow_stable_of_extendsLastSeg` 证出对任意 `Zigzag`、任意末段沿方向延伸 `ExtendsLastSeg xs xs'`、任意后续延长 `xs' <+: ys` 与任意层深 `k`，`liveConfirmedRow k xs` 恒为 `walkRow R k ys [] 0` 与 `settledConfirmedRow k ys` 的前缀，且满足 `settledConfirmedRow k xs.dropLast <+: liveConfirmedRow k xs <+: settledConfirmedRow k xs`。

## 自查命令与退出码

1. 研究库严格构建：`cd formal_lab && LEAN_NUM_THREADS=4 lake build --wfail ChanLab ChanLabTools`
   - 退出码：`0`（`Build completed successfully (1960 jobs)`）
2. 入库与台账检查：`LEAN_NUM_THREADS=4 python3 -I formal_lab/tools/lab.py admit --check`
   - 退出码：`0`（`LAB GREEN OK 441`）
3. 台账只增不改核对：独立脚本逐行比对 `HEAD:formal_lab/ledger.jsonl`（368 行）与新台账（441 行），确认原 368 行逐字节及相对次序完全保留，新增 73 行按 `name` 排序插入，无重复，全部 `topic = "Tower"`、`source = "#2634 猜想第一批"`、`stale = false`。
   - 退出码：`0`（`LEDGER_DIFF_OK old=368 added=73 total=441`）
4. 公理核对：对全部 73 条新入账定理执行独立 `#print axioms`（`lake env lean check_axioms.lean`）
   - 退出码：`0`（全部 73 条仅依赖 `{propext, Classical.choice, Quot.sound}` 子集或零公理，无 `Lean.ofReduceBool`、无 `sorryAx`）
5. 禁用写法检查：在全部 5 个 `ChanLab/` 新文件与 `ChanLabTools/TowerShape.lean` 中 grep 禁用词
   - 退出码：`0`（`ChanLab/` 下零命中；`ChanLabTools/TowerShape.lean` 仅文件头注释中有 `#eval` 用法示例，无 `sorry` 与自定义 `axiom`）
6. 主线构建零重编核对：`cd formal_math && LEAN_NUM_THREADS=4 lake build --wfail`
   - 退出码：`0`（`Build completed successfully (3996 jobs)`，再次执行零重编仅回放 `Chan.Smoke`）
7. 主线预检：补取 `git cat-file blob HEAD:.github/workflows/formal-math.yml >/dev/null` 后运行 `python3 -I formal_math/verification/precheck/precheck.py "$PWD" e42d1937c0f1e7a69a72f0d7e45bbbb20ff1ae99 95bcb39a424c9ef574b3178c9b4e1a4d6610737d lab/conj1-shape`
   - 退出码：`0`（`PRECHECK GREEN OK 95bcb39a424c9ef574b3178c9b4e1a4d6610737d role=-`）

## 观察

1. 猜想 1 的意外收获：在 10 段全量 20,393,790 条 `Zigzag` 上普通 10 段块计数为 0，追查成因得出一维 Helly 推论 `nineAt_of_window_nine_joined`：共端折线上九段同核窗口的三段凸包必然两两重叠从而必有公共交，因此九段封顶在 `Zigzag` 上必然升级，不存在普通九段封顶块，普通块块长上界实为 9 而非 10。普通 10 段块只可能出现在非共端段列（如高层粗化序列）。
2. 猜想 4 (c) 的 `isLiveSafeExtra` 原本直觉上怀疑需要检查「延伸方向远离核」，实证与证明揭示了一个更干净的机制：在 `Zigzag` 上，凡脱核段（3 段脱核、后枢停延、或前序 9 段中枢之后的第 10 段）其延伸方向永远朝向对应核，因此唯一能存活的末段确认恰为未触及前序 9 段中枢约束的原档确认块（九段封顶或无前序 9 段中枢的途径二升级），这使 `isLiveSafeExtra` 成为一个不需方向分支的极简可判定条件，并在 117 万余条多确认切点上取得零假阳与零假阴。
3. 工程细节：OrbStack 内置 `leanc` 缺少宿主 C 标准库头文件，故高速独立枚举扫描器在 Mac 宿主用 Apple clang 编译到任务临时目录执行，并与 OrbStack 内 Lean 真实定义工具 `ChanLabTools.TowerShape` 在 3 至 6 段全量与随机样本上逐位对拍确认零差异；全部正式构建、入库、公理检查与预检均在 OrbStack 独占依赖副本中完成。推送因 OrbStack 内未配置 HTTPS 凭证助手，改由 Mac 宿主经 `gh auth git-credential` 直接指向 OrbStack 挂载路径中的本任务独立克隆仓完成推送，未触碰共享主检出。
4. `lab.py admit` 会要求模块内的 `private theorem` 也入台账（带 `_private.` 长名），为保持台账条目名称整洁，将 `LiveTail.lean` 的 5 条辅助引理改为普通公开引理入账，使全部 73 条新入账条目均为规范的 `ChanLab.Tower.*` 名称。
