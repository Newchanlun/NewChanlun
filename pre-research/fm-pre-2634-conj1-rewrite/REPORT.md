# #2634 猜想第一批甲：切点改写的动力学研究报告

## 1. 元信息与环境基线

- 仓库：`Newchanlun/NewChanlun`
- 分支：`lab/conj1-rewrite`
- 基线 SHA：`d74a8da4bd0db052851e21f86db57b1b456c60bf`（`bb77ff330805a4bca85b8103863edabacc5cd725` 的直接后代）
- 头 SHA：`bdb32040682597e8e7a412c6bf1d10699ea6f504`
- 研究库台账：`formal_lab/ledger.jsonl` 新增 36 行（共 404 行，仅按 `name` 排序插入，原有 368 行逐字节未动）
- 新增文件清单：
  - `formal_lab/ChanLab/Proved/Tower/RewriteDynamics.lean`（30 条已证定理与引理）
  - `formal_lab/ChanLab/Proved/Tower/RewriteDynamicsCases.lean`（4 条内核判例及可计算有限序型判据）
  - `formal_lab/ChanLab/Refuted/Tower/DelayBoundNine.lean`（1 条已否证条目 `ChanLab.Tower.DelayBoundNine`）
  - `formal_lab/ChanLab/Open/Tower/NeverRewrittenOrderType.lean`（1 条未决条目 `ChanLab.Tower.NeverRewrittenOrderTypeExact`）
  - `formal_lab/ChanLabTools/TowerRewrite.lean`（证伪与缺口读数工具，不入台账）

### 磁盘余量（开工前 `df -h`）

Mac 宿主：

```text
/dev/disk3s5         926Gi   825Gi    57Gi    94%  /System/Volumes/Data
/dev/disk7s1         931Gi   910Gi    21Gi    98%  /Volumes/AgentStorage
OrbStack:/OrbStack   112Gi    58Gi    54Gi    53%  /Users/silencehan/OrbStack
```

OrbStack Linux：

```text
/dev/vdb1            112G     59G     54G     53%  /
```

依赖副本从只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`（7.3G）复制至 OrbStack 原生文件系统独占目录 `/var/tmp/fm-pre-2634-conj1-rewrite/packages`，`formal_math/.lake/packages` 经 `realpath` 核验落在独占目录内，未触碰金源且未重编 Mathlib。共享主检出 `/Users/silencehan/Projects/NewChanlun` 全程未做任何写操作。

## 2. 总结论一览

记 `R := carryNineRule CarryNineParams.default`。

| 编号 | 猜想 | 结论 | 核心定理或条目名 | 最弱前提 |
| :--- | :--- | :--- | :--- | :--- |
| 1 | 改写只往后推（单步与整行） | 证出 | `ChanLab.Tower.rewrite_head_mono`、`ChanLab.Tower.rewrite_head_gt_len_of_ne`、`ChanLab.Tower.walkRow_prefix_or_firstDiff_lt`、`ChanLab.Tower.walkRow_firstDiff_lt` | 任意线性序、任意一般段列 `List (Seg P)`、`xs <+: ys`、任意起点 `i`、层深 `k`、既往表 `past`（不需要 `Zigzag`） |
| 2 | 至多改写一次（单步、强形式与整行） | 证出 | `ChanLab.Tower.rewrite_causes_first_upgrade_confirmed`、`ChanLab.Tower.rewrite_head_at_most_once`、`ChanLab.Tower.walkRow_at_most_once_fixed_prefix`、`ChanLab.Tower.walkRow_dropLast_prefix_zigzag`、`ChanLab.Tower.walkRow_idx_at_most_once_zigzag` | 单步、强形式与固定前缀整行：任意一般段列 `List (Seg P)`；按切点下标无条件整行版与非末块冻结：`xs`、`ys` 为 `Zigzag P`，`zs` 可为任意 `List (Seg P)` |
| 3 | 确认延迟有上界（`N = 10` 证出，`N = 9` 否证） | 证出（`N = 10`）且否证（`N = 9`） | 已证：`ChanLab.Tower.confirm_delay_bound_ten_head`、`ChanLab.Tower.confirm_delay_bound_ten_row`、`ChanLab.Tower.rewrite_jump_le_ten_of_prefix_zigzag`、`ChanLab.Tower.rewrite_jump_le_ten_zigzag`；已否证：`ChanLab.Tower.DelayBoundNine` | 短前缀 `xs : Zigzag P`，延长 `ys : List (Seg P)` 可为任意一般段列；`N = 10` 为精确最小常数，`N = 9` 有 14 段最短反例 |
| 4 | 现有充分条件缺口与精确判据 | 读数完成，有界视野等价已证，序型枚举等价入未决区 | 已证：`ChanLab.Tower.neverRewritten_iff_bounded_ten`、`ChanLab.Tower.leading_short3_stable_zigzag`、`ChanLab.Tower.gap_categories_kernel`；未决：`ChanLab.Tower.NeverRewrittenOrderTypeExact` | 15 段终局覆盖率 80.59%（606/752），17 段终局覆盖率 85.91%（1,195/1,391）；终局未覆盖全部分入三类结构缺口与前块阻断，「其他」为 0 |

## 3. 证伪做法、范围与结果

### 3.1 做法与交叉核验

1. **Lean 主实现**：在 `formal_lab/ChanLabTools/TowerRewrite.lean` 中基于主线 `carryNineRule CarryNineParams.default` 与 `walkRow` 实现快慢双口径检查 `checkSequence`，对每条段列 `xs` 在所有前缀对 `4 <= L1 < L2 <= n` 及全前缀链 `4..n` 上同时核验：
   - 猜想 1 单步（不消失且 `j <= j'`）与整行（前缀或首个不同位置严格增大）；
   - 非末块冻结性（`(walkRow (xs.take L1)).dropLast <+: walkRow (xs.take L2)`）；
   - 猜想 2 单步至多改写一次、改写强形式（`carryScore = some 2` 且 `R.confirmed = true`）、整行按切点下标版（每个下标 `m` 至多改写一次）；
   - 猜想 3 延迟上界 `N = 10` 的单步与整行稳定性，并记录最大跳跃 `maxJump = max (j' - j)` 与最大延迟 `maxDelay = max (L1 - j)` 及其见证。
   - 3 至 6 段全量及 12 至 17 段每长度前 100 条均与慢口径 `walkRow` 及 `R.confirmed` 逐条对拍，`slowMismatch = 0`。
2. **独立 C99 全量加速与交叉对拍**：为在 15 分钟内完成 9 段（2,018,686 条）和 10 段（20,393,790 条）完整序型空间穷举（不跳前缀），另在临时目录编写独立 C99 核验器，在 3 至 8 段全量（250,688 条）上与 Lean 逐段比对序列数与改写总数（7 段 26,586 条 / 2,388 次改写，8 段 219,798 条 / 38,108 次改写，逐位完全一致），随后全量扫描 9 段与 10 段。
3. **随机样本（12 至 17 段）**：在 Lean `ChanLabTools.TowerRewrite.falsifyRandom` 中每长度抽样 3,000 条（总计 18,000 条），种子 `263420261209`，偶数号采用步长 `1..8` 的交替随机游走 `genRandomZigzag`，奇数号采用有界均匀交替折线 `genBoundedZigzag`。

### 3.2 证伪汇总表

| 长度 | 空间与方式 | 样本数 | 慢快对拍错配 | 猜想 1 失败 | 非末块冻结失败 | 猜想 2（单步/强/下标）失败 | 猜想 3（`N=10` 单步/整行）失败 | 首块改写次数 | `maxJump` (`j'-j`) | `maxDelay` (`L1-j`) |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | Lean 全量 | 22 | 0 | 0 | 0 | 0 / 0 / 0 | 0 / 0 | 0 | 0 | 0 |
| 4 | Lean 全量 | 102 | 0 | 0 | 0 | 0 / 0 / 0 | 0 / 0 | 0 | 0 | 0 |
| 5 | Lean 全量 | 562 | 0 | 0 | 0 | 0 / 0 / 0 | 0 / 0 | 0 | 0 | 0 |
| 6 | Lean 全量 | 3,618 | 0 | 0 | 0 | 0 / 0 / 0 | 0 / 0 | 0 | 0 | 0 |
| 7 | Lean 全量 + C99 对拍 | 26,586 | 0 | 0 | 0 | 0 / 0 / 0 | 0 / 0 | 2,388 | 3 | 2 |
| 8 | Lean 4 分片全量 + C99 对拍 | 219,798 | 0 | 0 | 0 | 0 / 0 / 0 | 0 / 0 | 38,108 | 4 | 3 |
| 9 | C99 全量 | 2,018,686 | 已对拍 | 0 | 0 | 0 / 0 / 0 | 0 / 0 | 518,802 | 5 | 4 |
| 10 | C99 3 分片全量 | 20,393,790 | 已对拍 | 0 | 0 | 0 / 0 / 0 | 0 / 0 | 6,662,358 | 6 | 5 |
| 12 | Lean 随机（种子 `263420261209`） | 3,000 | 0 | 0 | 0 | 0 / 0 / 0 | 0 / 0 | 1,514 | 8 | 7 |
| 13 | Lean 随机（种子 `263420261209`） | 3,000 | 0 | 0 | 0 | 0 / 0 / 0 | 0 / 0 | 1,567 | 8 | 7 |
| 14 | Lean 随机（种子 `263420261209`） | 3,000 | 0 | 0 | 0 | 0 / 0 / 0 | 0 / 0 | 1,517 | 10 | 9 |
| 15 | Lean 随机（种子 `263420261209`） | 3,000 | 0 | 0 | 0 | 0 / 0 / 0 | 0 / 0 | 1,578 | 8 | 7 |
| 16 | Lean 随机（种子 `263420261209`） | 3,000 | 0 | 0 | 0 | 0 / 0 / 0 | 0 / 0 | 1,551 | 10 | 9 |
| 17 | Lean 随机（种子 `263420261209`） | 3,000 | 0 | 0 | 0 | 0 / 0 / 0 | 0 / 0 | 1,554 | 10 | 9 |

全量 3 至 10 段共 22,663,164 条序型与 12 至 17 段共 18,000 条随机样本中，猜想 1、猜想 2（含整行下标版）、非末块冻结性与猜想 3（`N = 10`）均零反例；14、16、17 段随机样本均直接命中 `maxJump = 10`、`maxDelay = 9`，说明 `N = 9` 必然被否证而 `N = 10` 紧致。

## 4. 四条猜想的精确陈述、证明拆解与反例读法

### 4.1 猜想 1：改写只往后推（已证）

- **精确陈述**：
  - 单步版（`ChanLab.Tower.rewrite_head_mono`）：对任意线性序 `P`、任意一般段列 `xs <+: ys`、任意层深 `k`、任意既往切点表 `past` 与任意起点 `i`，若 `(walkRow R k xs past i).head? = some j`，则存在 `j'` 使 `(walkRow R k ys past i).head? = some j'` 且 `j <= j'`；且若 `j' != j`，更有 `xs.length < j'` 与 `j < j'`（`rewrite_head_gt_len_of_ne`）。
  - 整行版（`ChanLab.Tower.walkRow_prefix_or_firstDiff_lt`、`walkRow_firstDiff_lt`）：对任意 `xs <+: ys`、任意 `k`、`past`、`i`，要么 `walkRow R k xs past i <+: walkRow R k ys past i`，要么存在首个不同下标 `m`，前 `m` 项完全相同，第 `m` 项两边分别为 `some a` 与 `some b`，且 `xs.length < b` 与 `a < b`。
- **成因拆解**：核心引理 `winners_carry_dichotomy` 与 `rewrite_dichotomy` 表明，默认九段规则下唯一占优块尾要么已获 `R.confirmed = true`（由主线接口律永久锁定），要么是 3 至 8 段脱核普通块且原前缀内无任何 `carryClass = some 1`；延长后旧普通块在 `j` 处仍保留 `some 0` 且唯一（`carryClass_default_eq_zero_unique`），而 `t <= xs.length` 处不会新冒出 `some 1`（`carryClass_eq_one_prefix`），故若出现新占优块尾 `j' != j`，必满足 `xs.length < j'` 且来自途径二 `earlyTimingPullback`。

### 4.2 猜想 2：至多改写一次（已证）

- **精确陈述**：
  - 强形式（`ChanLab.Tower.rewrite_causes_first_upgrade_confirmed`）：任意段列 `xs <+: ys` 上首块尾由 `j` 改写为 `j' != j` 时，在 `ys` 上必有 `carryScore .default ys past i j' = some 2`（首个升级块）、`R.confirmed k ys past i j' = true` 与 `earlyTimingPullback ys seed j' = true`。
  - 单步版（`ChanLab.Tower.rewrite_head_at_most_once`）：任意段列 `xs <+: ys <+: zs` 上，若首块尾在 `xs` 为 `j`、在 `ys` 为 `j' != j`，则在 `zs` 上仍为 `j'` 且 `R.confirmed k zs past i j' = true`。
  - 整行固定前缀版（`ChanLab.Tower.walkRow_at_most_once_fixed_prefix`，任意一般段列）：若前 `m` 个切点在 `xs`、`ys`、`zs` 上保持一致，则第 `m` 个切点至多改写一次。
  - 整行按切点下标版（`ChanLab.Tower.walkRow_idx_at_most_once_zigzag`，`Zigzag` 无条件成立）：对 `xs ys : Zigzag P` 与任意 `zs : List (Seg P)`（`xs <+: ys <+: zs`），对任意下标 `m`，若第 `m` 个切点在 `xs` 为 `j`、在 `ys` 为 `j' != j`，则在 `zs` 上仍为 `j'`。
- **成因拆解**：一般段列上单步改写后必落入 `carryScore = some 2`，即刻满足 `R.confirmed = true`，随后由 `winners_stable` 永久锁定。在 `Zigzag` 上进一步证出**非末块冻结定理**（`walkRow_dropLast_prefix_zigzag`）：一旦某切点 `j` 后面在 `xs` 内已经切出下一个切点 `j2`，说明首个后枢 `n = firstSeedFrom xs j` 在 `xs` 内要么已满 9 段、要么已脱核停延，故 `j` 永远无法再由途径二越过 `xs.length` 改写；因此整行中只有最后一个切点可能被改写，前 `m` 个切点自动保持一致。

### 4.3 猜想 3：确认延迟精确上界 `N = 10`（`N = 10` 已证，`N = 9` 已否证）

- **最小可行常数**：`N = 10`（主控粗估约 12，实际紧致值为 10）。
- **已证陈述**：
  - 单步版（`ChanLab.Tower.confirm_delay_bound_ten_head`）：对 `xs : Zigzag P` 与任意一般段列延长 `ys`（`xs.toAltSeq.items <+: ys`），只要从 `i` 起首块尾为 `j` 且 `j + 10 <= xs.toAltSeq.items.length`，则在 `ys` 上唯一占优块尾恒为 `j`。
  - 整行版（`ChanLab.Tower.confirm_delay_bound_ten_row`）：对 `xs : Zigzag P` 与任意一般段列延长 `ys`，`(walkRow R k xs.toAltSeq.items past i).takeWhile (fun c => decide (c + 10 <= xs.toAltSeq.items.length)) <+: walkRow R k ys past i`。
- **关键可读引理链**：
  1. `zigzag_seed_within_one`：共端交替段列上，任意连续 4 段必在前两位之一成核（`firstSeedFrom xs m = some n` 且 `n = m ∨ n = m + 1`），仅需弱序 `lo <= hi`。
  2. `leading_short3_stable_zigzag`：`Zigzag` 上任何 3 段脱核块（`j = seed + 3`，允许任意前导段 `seed >= i`）永不被改写，因此可被改写的普通块必满足 `seed + 4 <= j < seed + 9`。
  3. `departureIndex?_eq_pred_of_join_alt`：当 `seed + 4 <= j` 且 `xs[j]` 脱核时，`Zigzag` 上前枢最大窗口的第三类离开必唯一落在 `j - 1`，从而后枢搜索起点恒为 `k + 1 = j`。
  4. `rewrite_jump_le_ten_of_prefix_zigzag` 与 `rewrite_jump_le_ten_zigzag`：结合 `n <= j + 1` 与途径二后枢窗口长度至多 9 段（`j' - n <= 9`），必有 `j' <= (j + 1) + 9 = j + 10`。当 `j + 10 <= xs.length` 时与 `xs.length < j'` 矛盾。
- **`N - 1 = 9` 的最短反例（已否证入库 `ChanLab.Refuted.Tower.DelayBoundNine`）**：
  - 压缩稠密 14 段反例 `delayNineWitness14`：价位 `[3, 0, 2, 1, 5, 4, 9, 6, 8, 6, 8, 6, 8, 2, 7]`（13 段前缀 `delayNineWitness13` 价位 `[3, 0, 2, 1, 5, 4, 9, 6, 8, 6, 8, 6, 8, 2]`）。另在 14 段随机抽样中自然命中同构机制反例 `delayNineRandomWitness14`：`[1, 0, 1, 0, 4, 3, 10, 5, 6, 2, 10, 5, 6, 0, 10]`。
  - **为什么 14 段是最短长度**：由 `leading_short3_stable_zigzag` 知任何可被改写的 `Zigzag` 块尾满足 `j >= 4`；要使 `j + 9 <= xs.length` 成立必有 `xs.length >= 13`；要发生改写必有 `ys.length >= j' > xs.length >= 13`，故 `ys.length >= 14` 为理论绝对下界。
  - **缠论读法**（以 `delayNineWitness14` 为例）：
    - 前枢 `[0..4)` 核 `[1, 2]`、Z 段波动区间 `[0, 3]`；下标 4 段 `5 -> 4` 整体位于核上沿之上脱核离开，确立向上第三类买点（离开段在下标 3）。
    - 下标 5 段 `4 -> 9` 强拉抬升，下标 6 段 `9 -> 6` 未回踩至 5，使 `4..7` 无三段公共交，首个后枢顺延 1 段至下标 `n = 5` 处以 `4 -> 9, 9 -> 6, 6 -> 8` 成核，核为 `[6, 8]`（与前枢核 `[1, 2]` 严格分离），初始波动区间 `[4, 9]` 与前枢 `[0, 3]` 尚无重叠。
    - 后枢围绕 `[6, 8]` 延续至 13 段前缀（共 8 段）时，第 13 段（下标 12）`8 -> 2` 虽下探至 2，但方向向下、不属与后枢首段（向上）同向的 Z 段，因此 13 段前缀上后枢波动区间仍为 `[4, 9]`，两枢尚未构成扩展，首块切点仍停在 `4`（此时 `4 + 9 = 13 <= 13`）。
    - 加入第 14 段（下标 13）`2 -> 7` 后，该段向上且触核 `[6, 8]`，属后枢第 9 段且为 Z 段，恰把后枢波动区间下沿拉低至 `2 <= 3`，与前枢 `[0, 3]` 发生向上扩张，按走势级别延续定理二（[020:44]）合成高级别中枢，触发途径二把首块切点从 `4` 改写为 `14` 并即刻确认。

### 4.4 猜想 4：现有充分条件 `settledConfirmedRow` 的缺口读数与精确判据

读数工具：`ChanLabTools.TowerRewrite.censusGap`，采样分布与 PR #2706 `TowerSettled.lean` 同口径（`genRandomZigzag`，步长 `1..8` 交替游走），每长度 5,000 条，近端切点每条未确认切点尝试 200 次随机交替延长（游走与有界均匀各半）至终局长度 `stop + 10`。

#### 终局切点（`c + 10 <= xs.length`）覆盖率与未覆盖分类表

| 指标 | 15 段（5,000 条，种子 `263420261209`） | 17 段（5,000 条，种子 `263420261217`） |
| :--- | ---: | ---: |
| 规范切点总数 | 7,479 | 9,022 |
| 终局切点总数（`c + 10 <= len`） | 752 | 1,391 |
| `settledConfirmedRow` 覆盖数（占比） | 606（80.59%） | 1,195（85.91%） |
| 单步 `settledConfirmed` 自身覆盖数（占比） | 606（80.59%） | 1,213（87.20%） |
| 终局未覆盖总数（`settledConfirmedRow` 口径） | 146（19.41%） | 196（14.09%） |
| 分类 A：有前导段的 3 段脱核块（`stop = seed + 3, seed > start`） | 128（占未覆盖 87.67%，占终局 17.02%） | 147（占未覆盖 75.00%，占终局 10.57%） |
| 分类 B：后枢延伸满 9 段仍未停延（且前 9 段无扩张） | 12（占未覆盖 8.22%，占终局 1.60%） | 24（占未覆盖 12.24%，占终局 1.73%） |
| 分类 C：前后枢已有扩张但被 `blockExtWithin 9` 拦截 | 6（占未覆盖 4.11%，占终局 0.80%） | 7（占未覆盖 3.57%，占终局 0.50%） |
| 分类 D：自身已满足 `settledConfirmed`，仅因前块未确认被 `settledConfirmedRow` 阻断 | 0（0.00%） | 18（占未覆盖 9.18%，占终局 1.29%） |
| 分类 E：其他（含无第三类离开等） | 0（0.00%） | 0（0.00%） |

#### 各类未覆盖终局切点的样例与缠论读法（均已在 `RewriteDynamicsCases.lean` 经 `decide +kernel` 核验）

1. **分类 A（有前导段的 3 段脱核块）**：
   - 15 段样例 `gapCat0Sample15`：`[32, 37, 29, 31, 23, 27, 20, 25, 24, 32, 27, 35, 32, 35, 34, 36]`，`walkRow = [4, 12]`，`settledConfirmedRow = []`，首块 `start = 0, seed = 1, stop = 4`。
   - 缠论读法：首段 `32 -> 37` 为进入段，尚未成核；从下标 1 起的 3 段 `37 -> 29 -> 31 -> 23` 成核，第 5 段（下标 4）`23 -> 27` 或其前一段在 3 段核刚形成后即刻脱核离开。由于 `isShortThreeBreak` 目前只检查 `seed = i`（无前导段），未覆盖 `seed > i`；本模块已证 `leading_short3_stable_zigzag`，说明只要把 `isShortThreeBreak` 从 `i` 放宽到 `seed` 即可一举收回 75% 至 88% 的终局缺口。
2. **分类 B（后枢延伸满 9 段仍未停延且前 9 段无扩张）**：
   - 15 段样例 `gapCat1Sample15`：`[17, 23, 16, 18, 10, 11, 5, 7, 5, 12, 4, 10, 4, 7, 0, 7]`，`walkRow = [4, 14]`，`settledConfirmedRow = []`，首块 `[0..4)`，离开后首个后枢在下标 `5` 成核，连续延伸满 9 段至下标 `14` 触发后枢自身的九段封顶，且前 9 段内与前枢无扩张。
   - 缠论读法：前枢结束后，离开段形成的后继同级别中枢自身已震荡满九段升级（或封顶），在九段规则下其作为后枢参与途径二的窗口已达上限 9 段，后续即使继续延伸也不再与前枢合成途径二升级块；但 `isSettledOrdinary` 要求后枢在脱核段停延，故漏掉此类「后枢满 9 段封顶而未脱核」的情形。
3. **分类 C（前后枢已有扩张但被块内 9 段延伸界 `blockExtWithin 9` 拦截）**：
   - 15 段样例 `gapCat2Sample15`：`[29, 22, 29, 28, 36, 34, 40, 33, 37, 31, 38, 31, 34, 26, 31, 23]`，`walkRow = [4, 13]`，`settledConfirmedRow = []`，`earlyTimingPullback s2 0 13 = true`，但 `blockExtWithin 9 (s2.extract 0 13) = false`，根因是 `extRun s2 3 = 10`（下标 3 的离开段与后枢 `[4..13)` 共核形成 10 段连续单核延伸）。
   - 缠论读法：前后两枢在波动区间上确已扩张，但在九段进位规则下，把两枢合并为一个升级块会导致块内从离开段起出现超过 9 段的单核连续延伸，违反单核延伸进位界（`CarryBoundedProp`），规则强制拦截途径二升级并保持原切点 `4`；而 `isSettledOrdinary` 要求前后枢无扩张，故无法覆盖。这一发现同时完整解释了 PR #2706 独立验收报告中悬而未决的「后枢已停但条件不成立」19 条现象。
4. **分类 D（被前块未确认阻断的已确认终局切点）**：
   - 17 段样例 `gapBlockedSample17`：`[9, 7, 15, 12, 18, 17, 18, 13, 16, 15, 22, 20, 26, 24, 25, 22, 26, 22]`，`walkRow = [4, 7, 10]`，`settledConfirmedRow = []`。切点 `7`（块 `[4..7)`）自身满足 `isShortThreeBreak`（`settledConfirmed = true`），仅因首块 `[0..4)` 是有前导段的 3 段脱核块未获 `settledConfirmed` 放行，导致前缀行走在首步停下。

#### 近端切点（`c + 10 > xs.length`）的 200 次随机延长读数

| 指标 | 15 段（5,000 条，种子 `263420261209`） | 17 段（5,000 条，种子 `263420261217`） |
| :--- | ---: | ---: |
| 近端切点总数（`c + 10 > len`） | 6,727 | 7,631 |
| 单步 `settledConfirmed = true` 数 | 5,529（82.19%） | 6,271（82.18%） |
| 单步 `settledConfirmed = false` 数 | 1,198（17.81%） | 1,360（17.82%） |
| 其中 200 次随机延长找到改写 | 979（占未确认 81.72%） | 1,133（占未确认 83.31%） |
| 其中 200 次随机延长未找到改写 | 219（占未确认 18.28%，占全部近端 3.26%） | 227（占未确认 16.69%，占全部近端 2.97%） |
| 未见改写子分类 0：非末块（由非末块冻结定理必永不改写） | 45 | 71 |
| 未见改写子分类 1：有前导段 3 段脱核块（必永不改写） | 132 | 147 |
| 未见改写子分类 2：后枢满 9 段未停（必永不改写） | 0 | 0 |
| 未见改写子分类 3：已有扩张被 `blockExtWithin 9` 拦截（必永不改写） | 18 | 3 |
| 未见改写子分类 4：其余末块（低概率可改写或后枢被非扩张 `blockExtWithin` 阻塞） | 24（仅占未确认 2.00%） | 6（仅占未确认 0.44%） |

#### 「永不被改写」的有限可判定判据

1. **有界视野精确等价（已证）**：`ChanLab.Tower.neverRewritten_iff_bounded_ten` 证明对任意线性序 `P` 与任意 `xs : Zigzag P`，首块尾 `j` 在一切长度 `Zigzag P` 延长中都不被改写，精确等价于在所有长度不超过 `j + 10` 的 `Zigzag P` 延长中都不被改写。
2. **有限可判定序型枚举判据（实现入 `RewriteDynamicsCases`，等价性入未决区 `NeverRewrittenOrderTypeExact`）**：`ChanLab.Tower.neverRewrittenOrderType` 通过无 `partial` 的结构递归 `checkOrderTypeExtensions`，枚举最多 `j + 10 - xs.length` 步的全部严格交替稠密序型延长（复用已有秩或插入新秩），并经 `neverRewrittenOrderType_sanity` 在 13 段可改写反例（判 `false`）与 15 段终局样例（判 `true`）上通过内核核验；其与任意线性序保序嵌入下永不被改写的完整等价证明作为未决条目 `ChanLab.Tower.NeverRewrittenOrderTypeExact` 入库。

## 5. 推送前自查命令与退出码

所有命令均在 OrbStack 独占副本与 `/var/tmp/fm-pre-2634-conj1-rewrite/repo` 上执行（`LEAN_NUM_THREADS=4`）：

| 检查项 | 命令 | 退出码 | 结果摘要 |
| :--- | :--- | ---: | :--- |
| 研究库与工具构建 | `cd formal_lab && LEAN_NUM_THREADS=4 lake build --wfail ChanLab ChanLabTools` | 0 | `Build completed successfully (1958 jobs)`，零警告 |
| 台账与研究库审计 | `python3 -I formal_lab/tools/lab.py admit --check` | 0 | `LAB GREEN OK 404` |
| 主线无重编检查 | `cd formal_math && LEAN_NUM_THREADS=4 lake build --wfail` | 0 | `Build completed successfully (3996 jobs)`，仅 `Replayed Chan.Smoke`，零重编 |
| 主线预检门 | `git cat-file blob HEAD:.github/workflows/formal-math.yml > /dev/null && python3 -I formal_math/verification/precheck/precheck.py "$PWD" d74a8da4bd0db052851e21f86db57b1b456c60bf bdb32040682597e8e7a412c6bf1d10699ea6f504 lab/conj1-rewrite` | 0 | `PRECHECK GREEN OK bdb32040682597e8e7a412c6bf1d10699ea6f504 role=-` |
| 公理独立核验 | `cd formal_lab && lake env lean /var/tmp/fm-pre-2634-conj1-rewrite/scratch/check_axioms.lean` | 0 | 全部 35 条新定理仅依赖 `{propext, Classical.choice, Quot.sound}` 子集 |
| 禁用写法扫描 | `grep -rnE "native_decide\|axiom \|unsafe \|implemented_by\|\bsorry\b\|#eval\|import Lean" <4 个新 ChanLab 文件>` 及 `ChanLabTools/TowerRewrite.lean` 的 `sorry`/`axiom` 扫描 | 0 | 零命中 |
| 改动范围核对 | `git diff --name-status d74a8da4bd0db052851e21f86db57b1b456c60bf HEAD` 与 `git diff --numstat formal_lab/ledger.jsonl` | 0 | 仅 5 个新增 `.lean` 文件 + `ledger.jsonl` 纯新增 36 行（`36 0`） |
| 推送远端 | `git push -u origin lab/conj1-rewrite` | 0 | 推送 `bdb32040682597e8e7a412c6bf1d10699ea6f504` 至 `origin/lab/conj1-rewrite`，未开 PR |

## 6. 观察

1. **非末块冻结强于延迟常数 `N = 10`**：在 `Zigzag` 上，`walkRow_dropLast_prefix_zigzag` 表明只要下一块已经出现（无论后面还剩几段，哪怕只有 4 段而非 10 段），当前切点就已被永久冻结。这直接使整行版猜想 2 在 `Zigzag` 上甚至对任意切点下标 `m` 无条件成立，同时在猜想 4 近端探针中直接解释了 15 段 45/219 与 17 段 71/227 条「未确认但永不改写」的近端切点。
2. **`Zigzag` 前提的精确作用边界**：猜想 1 全套、猜想 2 单步与固定前缀整行版均不依赖 `Zigzag`，对任意 `List (Seg P)`（包括塔的所有高层粗化段列）直接成立。相反，猜想 3 的有限延迟上界 `N = 10` 与非末块冻结本质上依赖 `Zigzag` 的局部共端交替性质（每 4 段必成核、第 3/4 段脱核锁定离开于 `j - 1`）；在允许跳空的一般段列上，离开后可插入任意长互不相交的跳空段延迟后枢成核，故不存在有限常数 `N`。
3. **填平终局缺口的下一步路线极其清晰**：15 段与 17 段上终局切点未被 `settledConfirmedRow` 覆盖的 146 与 196 条切点中，「其他」均为 0，全部由三项结构缺口加上前块级联阻断穷尽：
   - 第一项（占未覆盖 75% 至 88%）：有前导段的 3 段脱核块，核心定理 `leading_short3_stable_zigzag` 已在本分支证出，只需并入下一版可计算确认条件即可直接将 15、17 段终局覆盖率分别拉升至约 97.6% 与 97.8%；
   - 第二项（占未覆盖 8% 至 12%）：后枢延伸满 9 段且前 9 段无扩张；
   - 第三项（占未覆盖 3.6% 至 4.1%）：前后枢扩张但触发 `blockExtWithin 9 = false`（该条件单调保持为假）。
   将这三项合并到扩展确认条件后，理论上在 `Zigzag` 上对所有满足 `c + 10 <= xs.length` 的终局切点应可达到接近 100% 的覆盖（实际仍可由非末块冻结定理顺带覆盖一切非末切点）。
4. **未决条目 `NeverRewrittenOrderTypeExact` 的后续证明路径**：已证的 `neverRewritten_iff_bounded_ten` 已经把无限长度归约到 `<= j + 10` 步；要补全 `NeverRewrittenOrderTypeExact`，只需把稠密序型单步插入树与主线 `small_model_reduction` / `walkRow_mapEmb` 接起来（正向用单步保序嵌入归纳，反向用 `ys` 上各段端点的稠密秩压缩构造路径），属于独立可切分的一小块工作，暂按未决形态入库。
5. **工具链与推送细节**：OrbStack Linux 内未配置 GitHub HTTPS 凭据，故推送改在 macOS 侧通过挂载路径对同一仓执行 `git push`，全程未打印任何凭据；在 OrbStack 试验 `:dynlib` 时 Lake 试图向只读依赖包写 `.c.o.export` 并被只读权限立即拒绝，当即中止且独占副本未受改动。
