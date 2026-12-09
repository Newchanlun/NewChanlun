# #2634 猜想第二批丁研究报告：切块规则一致条件、先后、终局延迟、改写次数与共识切点

## 1. 任务元信息与环境记录

- 关联议题：#2634（猜想第二批丁，第 14 条，分 (a) 至 (e) 五问）
- 仓库：`Newchanlun/NewChanlun`
- 基线 SHA：`6fd8e944a2048893c5fcc6058b3117702352b7b1`（`origin/main`）
- 交付分支：`lab/conj2-rules`（已推送至 `origin`，未开 PR，未改动任何 issue/PR）
- 交付头 SHA：`57502f7374a9a86c577840a79b33a7b7c24d8c94`
- 研究库主题（`topic`）：`Tower`
- 台账来源（`source`）：`#2634 猜想第二批`
- 新增台账条数：60 条（已证 55 条，其中核心定理与案例 26 条、辅助定理 29 条；已否证 5 条；未决 0 条），总计从 477 条增至 537 条
- 工具链：Lean 4.36.0（`aarch64-unknown-linux-gnu`，通过 `scripts/fm_env.sh` 加载，未另装），OrbStack Linux 原生文件系统独占依赖副本（源自金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`，未改金源，未重编 Mathlib）

### 磁盘余量记录（`df -h`）

| 时刻与环境 | 挂载点 | 总容量 | 已用 | 可用 | 使用率 |
|---|---|---:|---:|---:|---:|
| 开工前 Mac | `/`（Data 卷 828Gi） | 926Gi | 15Gi | 54Gi | 28%（Data 94%） |
| 开工前 Mac | `/Volumes/AgentStorage` | 931Gi | 911Gi | 20Gi | 98% |
| 开工前 OrbStack | `/`（`/dev/vdb1`） | 112G | 59G | 53G | 53% |
| 推送后 Mac | `/` | 926Gi | 15Gi | 41Gi | 28% |
| 推送后 Mac | `/Volumes/AgentStorage` | 931Gi | 911Gi | 20Gi | 98% |
| 推送后 OrbStack（清理前） | `/`（`/dev/vdb1`） | 112G | 74G | 39G | 66% |

### 记号约定

以下四条规则均作用于第 0 层经典行 `ChanLab.Tower.walkRow r 0 xs [] 0`（部分定理直接推广到任意层深 `k`、任意起点 `i` 与任意既往切点表 `past`）：

- `R := carryNineRule CarryNineParams.default`（九段进位加途径二合并规则）
- `NC := noCapRule`（中枢可无限延伸、不设上限、带三买/三卖时序门 `k >= seed + 3` 的规则）
- `CS := cleanSplitRule`（在 `R` 的基础上对满足干净九段拆分条件 `isCleanNineUpgradeAt` 的九段块拆成 3+3+3 的规则）
- `SL := sameLevelRule 0 noCapRule`（在第 0 层三段成核即切块的规则；证明推广至任意下层参数 `sameLevelRule 0 sub`）

---

## 2. 总体结论速览

| 子问 | 原始猜想 / 研究问题 | 结论 | 核心定理 / 反例文件 |
|---|---|---|---|
| (a1) `R` vs `NC` | 主控猜：每块九段内脱核且无途径二即相同 | 原猜想**否证**；修正为可判定充要条件并**证出** | `CarryEqNoCapNaive_refuted`（4 段）；`walkRow_carry_eq_nocap_iff_zigzag` |
| (a2) `R` vs `CS` | `R` 与 `CS` 一致的可判定充要条件 | **证出**（无须 `Zigzag`） | `walkRow_carry_eq_cleanSplit_iff` |
| (a3) `R` vs `SL` | `R` 与 `SL` 一致的可判定充要条件 | **证出**（推广至任意 `sub`） | `walkRow_carry_eq_sameLevel_zero_iff_zigzag` |
| (b) `R` vs `NC` 先后 | 主控猜：首个不同位置上 `R` 不晚于 `NC` | 原猜想**否证**；完整三分法与无途径二时 `R < NC` **证出** | `CarryFirstDiffLeNoCap_refuted`（7 段）；`walkRow_carry_nocap_firstDiff_zigzag`、`walkRow_carry_lt_nocap_of_no_pullback_zigzag` |
| (c) 终局延迟 `N_r` | 定出四条规则的最小 `N_r` 并证明；验证 `NC` 无限等待 | 全部**证出** / **否证**：`N_R = 10`（已有）；`N_NC = 0`（切点后防改写），但等块延迟无界（**否证**）；`N_CS = 10`（最小，`N = 9` **否证**）；`N_SL = 0` | `walkRow_nocap_prefix_stable`、`NoCapBlockWaitBound_refuted`、`walkRow_cleanSplit_confirm_delay_bound_ten_row`、`CleanSplitDelayBoundNine_refuted`（14 段）、`walkRow_sameLevel_zero_prefix_stable` |
| (d) 改写次数 | 同一切点在前缀链上至多被改写几次 | 全部**证出**：`R` 至多 1 次（已有）；`NC` 为 0 次；`CS` 至多 1 次（且 1 次可达）；`SL` 为 0 次 | `walkRow_nocap_zero_rewrites`、`walkRow_cleanSplit_idx_at_most_once_zigzag`、`ncEarlierWitness7_kernel`、`walkRow_sameLevel_zero_zero_rewrites` |
| (e) 共识切点 | `R` 与 `NC` 共有切点是否更不易改写；「共有且已离开」是否双终局 | 「共有且已离开即双终局」**否证**；读数显示在 `R` 中共识切点反而远更易改写；**证出**三项严格结构定理（`R` 独有同起点块 100% 终局；`R` 被改写块必为共识块；共识切点双终局充分条件） | `ConsensusDepartedTerminal_refuted`（5 延 7 段）；`carry_only_step_stable_zigzag`、`carry_only_head_stable_zigzag`、`carry_rewritten_step_is_consensus_zigzag`、`consensus_cut_terminal_sufficient_zigzag` |

---

## 3. 证伪方法、范围、种子与全量/抽样读数

读数与证伪工具落在 `formal_lab/ChanLabTools/TowerRuleComparison.lean`（不入台账，无 `sorry` 与自定义 `axiom`）。

### 3.1 序型空间枚举与随机抽样（检验 (a) 至 (e) 全部可判定断言）

- **3 至 9 段全量穷举**：使用 `SmallModel.visitZigzag` 与 `SmallModel.visitZigzagRange` 枚举首段向上的稠密交替序型；因四条规则与所有谓词均满足价格反演（上下镜像）不变性，首段向下与首段向上严格 1:1 对称，总序型数为单向计数的 2 倍。
- **慢速真值对拍**：3 至 6 段全量与 10 至 17 段每长度前 200 条样本均与真实 `ChanLab.Tower.walkRow` 逐项对拍，全部 `slowMis = 0`。
- **10 段前件子集全量穷举**：
  - `exact10_ext9_break`：全部 10 段首段向上且在起点 0 成核、`extRun 0 = 9` 且第 9 段破核的序型（单向 669,847 条，含镜像 1,339,694 条）。
  - `exact10_three_short3`：全部 10 段首段向上且连续三块均为 3 段即破核的序型（单向 32,079 条，含镜像 64,158 条）。
- **10 至 17 段随机样本**：每个长度各 5,000 条（超额满足「12 至 17 段各至少 3,000 条」要求），使用确定性 LCG 随机种子：`len = 10, 11` 用种子 `2026120910`，`len = 12..17` 用种子 `2026120901`。

#### 表 1：3 至 9 段全量与 10 段前件子集证伪读数（单向首段向上计数，全部修正定理反例数均为 0）

| 范围 | 样本数（单向 / 含镜像） | `R = NC` | `R = CS` | `R = SL` | 原 (a1) 反例 | (b) `R` 有 `NC` 无 | (b) `NC` 有 `R` 无 | (b) `R < NC` | (b) `NC < R` | 修正断言失配（a/b/c/d/e） | `CS` 最大观察延迟 | `CS` 最大改写 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| len 3 全量 | 11 / 22 | 11 | 11 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| len 4 全量 | 51 / 102 | 48 | 51 | 6 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| len 5 全量 | 281 / 562 | 271 | 281 | 31 | 10 | 10 | 0 | 0 | 0 | 0 | 0 | 0 |
| len 6 全量 | 1,809 / 3,618 | 1,725 | 1,809 | 112 | 84 | 84 | 0 | 0 | 0 | 0 | 0 | 0 |
| len 7 全量 | 13,293 / 26,586 | 11,475 | 13,293 | 1,105 | 624 | 624 | 0 | 0 | 1,194 | 0 | 2 | 1 |
| len 8 全量 | 109,899 / 219,798 | 85,213 | 109,899 | 7,059 | 5,632 | 5,632 | 0 | 0 | 19,054 | 0 | 3 | 1 |
| len 9 全量（5 分片合并） | 1,009,343 / 2,018,686 | 213,741 | 546,373 | 58,833 | 54,095 | 536,201 | 0 | 0 | 259,401 | 0 | 4 | 1 |
| len 10 `ext9_break` 全量 | 669,847 / 1,339,694 | 669,847 | 0 | 0 | 669,847 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| len 10 `three_short3` 全量 | 32,079 / 64,158 | 0 | 32,079 | 32,079 | 32,079 | 32,079 | 0 | 0 | 0 | 0 | 0 | 0 |

注：9 段全量 5 个不交分片覆盖 `[0, 1), [1, 2), [2, 3), [3, 4), [4, 9)`，单向合计 1,009,343 条（含镜像 2,018,686 条），与 `SmallModel` 精确计数一致。

#### 表 2：10 至 17 段随机样本证伪读数（每长度 5,000 条，全部修正定理反例数均为 0）

| 长度与种子 | 样本数 | `R = NC` | `R = CS` | `R = SL` | (b) `R` 有 `NC` 无 | (b) `NC` 有 `R` 无 | (b) `R < NC` | (b) `NC < R` | 修正断言失配 | `CS` 最大延迟 | `CS` 最大改写 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| len 10（`2026120910`） | 5,000 | 888 | 3,359 | 66 | 2,048 | 0 | 0 | 2,064 | 0 | 5 | 1 |
| len 11（`2026120910`） | 5,000 | 566 | 3,382 | 44 | 1,792 | 0 | 219 | 2,423 | 0 | 6 | 1 |
| len 12（`2026120901`） | 5,000 | 380 | 3,275 | 30 | 1,658 | 0 | 414 | 2,548 | 0 | 6 | 1 |
| len 13（`2026120901`） | 5,000 | 307 | 3,257 | 6 | 1,542 | 0 | 507 | 2,644 | 0 | 7 | 1 |
| len 14（`2026120901`） | 5,000 | 279 | 3,260 | 8 | 1,420 | 0 | 635 | 2,666 | 0 | 9 | 1 |
| len 15（`2026120901`） | 5,000 | 274 | 3,193 | 3 | 1,269 | 0 | 779 | 2,678 | 0 | 7 | 1 |
| len 16（`2026120901`） | 5,000 | 230 | 3,059 | 1 | 1,217 | 0 | 858 | 2,695 | 0 | 7 | 1 |
| len 17（`2026120901`） | 5,000 | 162 | 2,731 | 1 | 1,180 | 0 | 956 | 2,702 | 0 | 9 | 1 |

注：14 段随机样本自然发现 `CS` 延迟 9 改写见证 `#[8, 5, 12, 8, 15, 13, 20, 16, 20, 14, 18, 13, 18, 11, 16]`（13 段前缀切 `[4]`，14 段改写为 `[14]`）；入库最小反例进一步压简数值为 `[3, 0, 2, 1, 5, 4, 9, 6, 8, 6, 8, 6, 8, 2, 7]`（仍为 14 段，前缀 13 段切 `[4]`，延至 14 段改写为 `[14]`）。11 段随机样本自然发现最早的 `R < NC` 见证，压简后为 `rEarlierWitness11`（`R = [9]`，`NC = [10]`）。

### 3.2 问 (e) 共识切点专项读数

统计口径：对每条基础段列 `xs`，比较 `R` 与 `NC` 的行切点；对每条样本生成多组随机 1 至 10 段延长（8 段全量每条 40 组，种子 `2026120902`；9 段全量 8 个不交分片覆盖 `[0, 10)` 每条 20 组，种子 `2026120904`；15 段与 17 段各 5,000 条随机样本每条 100 组，种子 `2026120903`），观测每个切点在延长下是否发生至少一次改写。

#### 表 3：共识切点 vs 单边切点在延长下的改写观测（序型空间比例，非市场概率）

| 样本集（种子 / 延长次数） | `R` 共识切点（被改写 / 总数） | `R` 独有切点（被改写 / 总数） | 同起点 `R` 共识块（被改写 / 总数） | 同起点 `R` 独有块（被改写 / 总数） | `R` 首块共识 vs 独有 | `R` 共有且已离开（被改写 / 总数） | `NC` 共识与独有改写 |
|---|---|---|---|---|---|---|---|
| len 8 全量 109,899 条（`2026120902` / 40） | 18,868 / 18,898（99.84%） | 290 / 26,197（1.11%） | 19,158 / 19,188（99.84%） | **0 / 25,907（0.00%）** | 18,868/18,898 vs **0/24,656** | 18,868 / 18,898（99.84%） | 0/18,898 与 0/19,054 |
| len 9 全量 1,009,343 条（`2026120904` / 20） | 155,802 / 157,075（99.19%） | 13,492 / 822,780（1.64%） | 169,294 / 170,567（99.25%） | **0 / 809,288（0.00%）** | 155,478/156,751 vs **0/795,295** | 155,802 / 157,075（99.19%） | 0/157,075 与 0/266,303 |
| len 15 随机 5,000 条（`2026120903` / 100） | 486 / 1,155（42.08%） | 489 / 6,322（7.73%） | 975 / 1,482（65.79%） | **0 / 5,995（0.00%）** | 11/488 vs **0/4,512** | 486 / 946（51.37%） | 0/1,155 与 0/4,116 |
| len 17 随机 5,000 条（`2026120903` / 100） | 617 / 1,388（44.45%） | 439 / 7,454（5.89%） | 1,056 / 1,636（64.55%） | **0 / 7,206（0.00%）** | 0/516 vs **0/4,484** | 617 / 1,122（54.99%） | 0/1,388 与 0/4,720 |

#### 表 4：`R` 独有切点的四类拆解（被改写 / 总数）

| 样本集 | 3 段破核块（`e = 3`） | 9 段封顶块（`cap9`） | 途径二扩张块（`p2`） | 前序已分叉后的普通块（`postDivergeOrd`） |
|---|---|---|---|---|
| len 8 全量 | 0 / 6,853 | 0 / 0 | 0 / 19,054 | 290 / 290 |
| len 9 全量 | 0 / 67,781 | 0 / 482,106 | 0 / 259,401 | 13,492 / 13,492 |
| len 15 随机 | 0 / 1,123 | 0 / 1,632 | 0 / 3,062 | 489 / 505 |
| len 17 随机 | 0 / 1,182 | 0 / 2,013 | 0 / 3,793 | 439 / 466 |

注：前三类（同起点下 `R` 产出而 `NC` 未产出同一切点）的改写数在全部 1,129,242 条样本上恒为 **0**，这直接催生并证出了核心定理 `carry_only_step_stable_zigzag` 与 `carry_rewritten_step_is_consensus_zigzag`；第四类仅因前一块分叉导致起点不同，从它自己的起点看仍是 `R` 与 `NC` 的同起点共识普通块。

---

## 4. 逐问精确陈述、反例读法、定理清单与操盘读法

### 问 (a)：一致的精确条件

#### (a1) `R` 与 `noCapRule`

- **原始猜想（已否证）**：`ChanLab.Tower.CarryEqNoCapNaive`（`formal_lab/ChanLab/Refuted/Tower/CarryEqNoCapNaive.lean`）
  - 精确陈述：若共端交替段列 `zz` 沿 `R` 走出的每一块 `[p, j)` 都满足「九段内脱核（`extRun s < 9 ∧ s + extRun s < len`）且无途径二（`j = s + extRun s`）」，则 `walkRow R 0 = walkRow NC 0`。
  - 否证定理：`ChanLab.Tower.CarryEqNoCapNaive_refuted`（内核验证：`naiveEqWitness4_kernel`）。
  - 最短反例（4 段，顶点序列 `[0, 1, 0, 3, 2]`）：
    - 段列为 `[0->1, 1->0, 0->3, 3->2]`。前 3 段 `[0, 3)` 构成核 `[0, 1]`，第 3 段（索引 3，`3->2`）全段高于 1 立刻脱离中枢，故 `extRun = 3`。
    - `R` 允许 `extRun = 3` 的立即脱核块切出 `[3]`；而 `NC` 带有三买/三卖时序门 `k >= seed + 3`，要求块尾严格大于 `seed + 3`（即至少 4 段延伸才能成块），因此 `NC` 输出 `[]`。
  - 另一个直觉盲区：当 `extRun = 9` 且第 9 段恰好脱离中枢（`s + 9 < len`）时，`R` 切 `s + 9`，`NC` 同样切 `s + 9`，两者一致。
- **修正后的精确充要条件（已证出）**：
  - 可判定谓词：`ChanLab.Tower.carryEqNoCapCond`（对 `R` 走出的每一块 `[p, j)` 检核首核 `s = firstSeedFrom xs p` 满足 `4 ≤ extRun xs s ≤ 9 ∧ s + extRun xs s < xs.length ∧ j = s + extRun xs s`）。
  - 核心定理：`ChanLab.Tower.walkRow_carry_eq_nocap_iff_zigzag`（`formal_lab/ChanLab/Proved/Tower/RuleComparison.lean`）。
  - 最弱前提：`zz : Zigzag P`（`[LinearOrder P]`），任意层深 `k`、任意既往切点表 `past`、任意起点 `i`。

#### (a2) `R` 与 `cleanSplitRule`

- **精确充要条件（已证出）**：
  - 可判定谓词：`ChanLab.Tower.carryEqCleanSplitCond`（`R` 走出的每一个块起点均不触发 `isCleanNineUpgradeAt`；等价地，不存在能被 `cleanSplitRule` 拆成 3+3+3 的九段块）。
  - 核心定理：`ChanLab.Tower.walkRow_carry_eq_cleanSplit_iff`（及桥梁定理 `walkRow_cleanSplit_eq_expand`）。
  - 最弱前提：**任意 `xs : List (Seg P)`（不需要 `Zigzag`）**，任意层深 `k`、任意 `pCarry`、`pClean` 与起点 `i`，只需 `evalCleanSplitState xs pClean i = .fresh`（当 `pClean = []` 且 `i = 0` 时自动成立）。

#### (a3) `R` 与 `sameLevelRule 0 sub`

- **精确充要条件（已证出）**：
  - 可判定谓词：`ChanLab.Tower.carryEqSameLevelCond`（沿 `SL` 走出的每一块 `[p, p+3)` 都恰为 3 段后立即脱核，即 `extRun xs p = 3 ∧ p + 3 < xs.length`，且在 `SL` 最后一个切点 `last` 之后，剩余部分要么不足 4 段无法被 `R` 切出，要么首核 `s'` 延伸不足 9 段且至尾未脱核）。
  - 核心定理：`ChanLab.Tower.walkRow_carry_eq_sameLevel_zero_iff_zigzag`。
  - 最弱前提：`zz : Zigzag P`，任意下层规则 `sub : BlockRule`，任意既往切点表 `past` 与起点 `i`（第 0 层 `k = 0`）。

- **对操盘意味着什么（问 a）**：
  - 算法保证：`R` 与 `noCapRule` 完全一致，当且仅当每一块都是 4 至 9 段的普通离开块（不含 3 段即破核的短中枢、不含未离开的九段封顶块、也不含途径二合并块）。
  - 算法保证：`R` 与 `cleanSplitRule` 只在出现干净九段拆分组块时分叉；遇到两者一致时，意味着当前走势里没有触发九段三拆结构。
  - 算法保证：`R` 与 `sameLevelRule 0` 一致是极严苛的情形，意味着已完成的每一块都是 3 段成核后第 4 段即离开，且尾端没有触发九段封顶或更长离开。

---

### 问 (b)：`R` 与 `noCapRule` 不一致时的先后

- **原始猜想（已否证）**：`ChanLab.Tower.CarryFirstDiffLeNoCap`（`formal_lab/ChanLab/Refuted/Tower/CarryFirstDiffLeNoCap.lean`）
  - 精确陈述：若在首个不同位置上 `R` 与 `NC` 均给出了切点 `jR` 与 `jNC`，则必有 `jR ≤ jNC`。
  - 否证定理：`ChanLab.Tower.CarryFirstDiffLeNoCap_refuted`（内核验证：`ncEarlierWitness7_kernel`）。
  - 最短反例（7 段，顶点序列 `[0, 3, 2, 3, 0, 1, 0, 1]`）：
    - 前 4 段 `[0, 4)` 构成核 `[2, 3]`，第 4 段（`3->0`）下破 2 离开中枢，故 `extRun = 4`，`NC` 直接在第 4 段处切出 `[4]`。
    - 随后 3 段 `[4, 7)` 构成了新的下移核 `[0, 1]` 且与前核区间扩展合并满足 `earlyTimingPullback`（途径二合并），因此 `R` 撤销 4 的切点、把前后合并为大块，输出 `[7]`。结果 `NC = [4] < R = [7]`。
- **完整三分法与修正定理（已证出）**：
  - 引理 `nocap_winner_implies_carry_winner_zigzag`：`NC` 绝不可能在 `R` 停止的位置上切出块（每当 `NC` 切出，`R` 必有胜者）。
  - 完整三分法：`ChanLab.Tower.walkRow_carry_nocap_firstDiff_zigzag`（及单步版 `winners_carry_nocap_trichotomy_zigzag`）。在首个不同位置 `idx`（共同起点 `p`，首核 `s = firstSeedFrom xs p`，`e = extRun xs s`）必恰落以下三类之一：
    1. `R` 切出而 `NC` 停止：当且仅当 `(e = 3 ∧ s + 3 < len)`（3 段立即破核）或 `(e ≥ 9 ∧ s + e = len)`（9 段及以上未脱核封顶）；
    2. `R < NC`（`jR = s + 9 < s + e = jNC`）：当且仅当 `e ≥ 10 ∧ s + e < len`（中枢延伸超过 9 段后最终脱核，`R` 在 9 段提前切出，最短 11 段，`rEarlierWitness11_kernel`）；
    3. `NC < R`（`jNC = s + e < jR`）：当且仅当 `4 ≤ e ≤ 8 ∧ s + e < len` 且 `R` 触发途径二合并（`earlyTimingPullback xs s jR = true`）。
  - 修正版先序定理：`ChanLab.Tower.walkRow_carry_lt_nocap_of_no_pullback_zigzag`（只要首个不同块上未触发途径二合并，一旦两者都切出，必严格满足 `jR < jNC` 且 `jR = s + 9`）。
  - 最弱前提：`zz : Zigzag P`，任意层深 `k`、任意 `past`、任意起点 `i`。

- **对操盘意味着什么（问 b）**：
  - 算法保证：`noCapRule` 不会在 `R` 尚未切出的位置抢先给出切点；只要 `noCapRule` 切出了块，`R` 在同起点上也一定已经切出块。
  - 两者在同一起点给出不同切点时，顺序本身就指明了结构成因：若 `R` 更早（`R < NC`），算法保证当前中枢延伸达到或超过 10 段且已脱核，`R` 是在第 9 段提前截断；若 `noCapRule` 更早（`NC < R`），算法保证是前一个 4 至 8 段中枢触发了途径二扩张合并，`R` 把它并入了更大结构。

---

### 问 (c) 与问 (d)：各规则的终局延迟 `N_r` 与最大改写次数

#### 汇总表：四条规则的终局延迟与改写上界

| 规则 | 切点后防改写最小延迟 `N_r` | 等块闭合延迟（从成核到切出） | 同一切点最大改写次数 | 核心已证 / 已否证定理 | 最弱前提 |
|---|---|---|---|---|---|
| `R`（`carryNineRule default`） | **10**（已有） | 最多等 9 段（已有） | **1**（已有） | 既有 `RewriteDynamics` / `BlockLengthBounds` | `Zigzag` |
| `NC`（`noCapRule`） | **0**（切出即终局） | **无有限上界（否证）** | **0**（永不改写） | `walkRow_nocap_prefix_stable`、`walkRow_nocap_zero_rewrites`、`NoCapBlockWaitBound_refuted` | 安定与 0 改写无需 `Zigzag`（任意 `List (Seg P)`）；无界反例为 `Zigzag` 族 |
| `CS`（`cleanSplitRule`） | **10**（最小，`N = 9` 否证） | 最多等 9 段（同 `R`） | **1**（1 次可达） | `walkRow_cleanSplit_confirm_delay_bound_ten_row`、`walkRow_cleanSplit_confirm_delay_bound_ten_head`、`CleanSplitDelayBoundNine_refuted`、`walkRow_cleanSplit_idx_at_most_once_zigzag`、`ncEarlierWitness7_kernel` | `xs : Zigzag P`（至多一次改写另需 `ys : Zigzag P`），任意 `k, pClean, i` 满足 `.fresh` |
| `SL`（`sameLevelRule 0 sub`） | **0**（切出即终局） | 成核即切（3 段） | **0**（永不改写） | `walkRow_sameLevel_zero_prefix_stable`、`walkRow_sameLevel_zero_zero_rewrites` | 任意 `List (Seg P)`、任意 `sub`、任意 `past, i`（无需 `Zigzag`） |

#### 两个关键已否证项详解

1. **`noCapRule` 等块延迟无界**：`ChanLab.Tower.NoCapBlockWaitBound` 与 `NoCapBlockWaitBound_refuted`（`formal_lab/ChanLab/Refuted/Tower/NoCapBlockWaitBound.lean`）
   - 精确陈述：不存在常数 `N : Nat`，使得任意已成核且长度不少于 `N + 3` 的 `Zigzag` 段列上 `noCapRule` 必产出非空行。
   - 反例族：对任意 `N`，构造周期震荡交替段列 `oscZigzag (N + 3)`（顶点 `0, 1, 0, 1, ...` 交替共 `N + 3` 段）。前 3 段构成核 `[0, 1]`，之后每一段均落在 `[0, 1]` 内，中枢无限延伸不脱离，`noCapRule` 永远返回 `[]`。
   - 概念澄清：在 `noCapRule` 下，**「切点出现之后还要等多久才不被改写」的答案是 `N_NC = 0`（永不改写）**，而**「中枢成核之后还要等多久才出切点」不存在有限上界**。两件事在证明与交易读法上必须严格区分。

2. **`cleanSplitRule` 延迟上界不可压到 9**：`ChanLab.Tower.CleanSplitDelayBoundNine` 与 `CleanSplitDelayBoundNine_refuted`（`formal_lab/ChanLab/Refuted/Tower/CleanSplitDelayBoundNine.lean`）
   - 精确陈述：存在 `xs <+: ys`，在 `xs` 中 `CS` 切出 `c` 且 `c + 9 ≤ xs.length`，但在延长 `ys` 中该位置被改写。
   - 最短反例（14 段，顶点序列 `[3, 0, 2, 1, 5, 4, 9, 6, 8, 6, 8, 6, 8, 2, 7]`，内核验证：`delayNineWitness14_cleanSplit_kernel`）：
     - 在 13 段前缀上，前 4 段 `[0, 4)` 构成核 `[1, 2]` 且第 4 段（索引 4）向上脱离，`CS` 与 `R` 均切出 `[4]`，此时 `4 + 9 = 13 ≤ 13`。
     - 再走第 14 段（索引 13，`2->7`）后，后端核扩张拉回满足途径二合并，但并不满足九段干净三拆条件，因此 `CS` 将位置 0 的切点从 `4` 改写为 `14`（块 `[0, 14)`）。
   - 同时，1 次改写是紧的：在 5 段延 7 段反例 `[0, 3, 2, 3, 0, 1]` -> `[0, 3, 2, 3, 0, 1, 0, 1]` 上，`CS` 从 `[4]` 改写为 `[7]`。

- **对操盘意味着什么（问 c 与 d）**：
  - 算法保证：使用 `noCapRule` 或 `sameLevelRule 0` 时，一旦切点出现就永远不会被后续行情改写（0 延迟、0 改写）；但 `noCapRule` 的代价是中枢可以无限震荡延伸而不给切点，不存在最晚出信号时间。
  - 算法保证：使用 `cleanSplitRule` 与使用 `R` 具有完全相同的最坏防改写纪律，切点之后走满 10 段即终局，且同一个切点在任意延长链上最多被改写 1 次；走满 9 段仍不足以保证不改写（14 段反例明确给出第 10 段触发扩张合并并改写前切点的情形）。
  - 算法保证：与 `R` 相同，`cleanSplitRule` 在每条行里至多只有最后一个切点仍可能被改写（`walkRow_cleanSplit_dropLast_prefix_zigzag`），倒数第二个及更早的切点已经终局。

---

### 问 (e)：共识切点（同时出现在 `R` 与 `noCapRule` 的行里）

- **核心反直觉发现**：
  - 在 `NC` 自身的行里，所有切点（无论共识还是独有）改写率均为 0%（已证 `walkRow_nocap_zero_rewrites`）。
  - 但在 `R` 的行里，**共识切点不仅没有更不容易被改写，反而承担了绝大多数（同起点口径下是 100%）的改写**。原因是：`R` 中唯一能被后续行情改写的结构是「尚未触发途径二的 4 至 8 段普通离开块」，而这类块恰恰都会被 `NC` 同步切出；反之，同起点下只在 `R` 里出现、不在 `NC` 里出现的切点（3 段破核块、9 段封顶块、以及已触发途径二合并的块）全部已经终局，绝不会再被改写。
- **「共有且块后已离开」即双终局（已否证）**：`ChanLab.Tower.ConsensusDepartedTerminal` 与 `ConsensusDepartedTerminal_refuted`（`formal_lab/ChanLab/Refuted/Tower/ConsensusDepartedTerminal.lean`）
  - 精确陈述：若切点 `c` 同时出现在 `R` 与 `NC` 的行里，且对应块首核 `s` 已完成脱核离开（`s + extRun xs s = c < xs.length`），则对一切延长 `ys`，`c` 在两条规则的行里都不再改变。
  - 最短反例（5 段延 7 段，前缀 `[0, 3, 2, 3, 0, 1]` -> 延长 `[0, 3, 2, 3, 0, 1, 0, 1]`）：
    - 在 5 段前缀上，前 4 段成核 `[2, 3]`，第 4 段（索引 4，`0->1` 紧跟 `3->0` 离开段之后）之后已完成脱核，`R` 与 `NC` 均切出 `[4]`（共识切点且已离开）。
    - 延长 2 段至 7 段后，后 3 段成核并与前核形成途径二合并：`NC` 维持 `[4]` 不变，但 `R` 将 `[4]` 改写为 `[7]`。
- **证出的三项干净结构定理**：
  1. **同起点 `R` 独有块终局定理**：`ChanLab.Tower.carry_only_step_stable_zigzag`（及首块版 `carry_only_head_stable_zigzag`）。在任意 `xs : Zigzag P` 与任意延长 `ys`（`xs <+: ys`）上，若在同一起点 `i` 上 `R` 切出 `j` 而 `NC` 未切出 `j`，则对一切延长 `ys`，`R` 在起点 `i` 永远保持切出 `j`（0% 改写）。
  2. **改写必共识定理**：`ChanLab.Tower.carry_rewritten_step_is_consensus_zigzag`。若 `R` 在起点 `i` 切出的 `j` 在某次延长 `ys` 上被改写，则它在改写前必定同时是 `NC` 在起点 `i` 切出的共识块，且首核 `s` 必满足 `4 ≤ extRun xs s ≤ 8`、`s + extRun xs s < xs.length`、`j = s + extRun xs s`。
  3. **共识切点双终局充分条件**：`ChanLab.Tower.consensus_cut_terminal_sufficient_zigzag`。若 `c` 同时是 `R` 行第 `m` 个切点与 `NC` 行第 `m'` 个切点，只要满足「`c` 不是 `R` 行的最后一个切点（`m + 1 < rowR.length`）」或「`c` 之后已走满 10 段（`c + 10 ≤ xs.length`）」，则对一切延长 `ys`，`c` 在两条规则的行里同时终局。此外，由 `carry_cap9_confirmed` 可知，若该共识块恰为 9 段脱核块（`extRun = 9`），它在 `R` 与 `NC` 下亦直接双终局。

- **对操盘意味着什么（问 e）**：
  - 算法保证：如果操盘者在 `R` 上看到一个刚切出的最新切点（行尾切点）同时被 `noCapRule` 确认，这并不保证 `R` 不会在未来 10 段内把它合并改写；真正让 `R` 改写的，恰恰就是这种 4 至 8 段离开后的共识切点。
  - 算法保证：相反，如果一个切点在同一起点上只由 `R` 给出、而 `noCapRule` 未给出相同切点（3 段破核、9 段封顶或已触发途径二扩张），那么 `R` 已经将该切点锁定，后续任何行情都不会再改写它。
  - 算法保证：若需要共识切点在 `R` 与 `noCapRule` 两侧同时不可改写，算法给出的确定判据是满足以下任一条：该切点后已走出下一块（不再是 `R` 的行尾）、该切点后已走满 10 段、或该块本身已满 9 段。

---

## 5. 新增文件与入账清单

本次只新增以下 8 个文件，并在 `formal_lab/ledger.jsonl` 中按字典序纯新增 60 行（零删除、零修改既有行）：

1. `formal_lab/ChanLab/Proved/Tower/RuleComparison.lean`（51 条入账定理，含 4 个可判定定义 `rowBlockPairs`、`carryEqNoCapCond`、`carryEqCleanSplitCond`、`carryEqSameLevelCond`）
2. `formal_lab/ChanLab/Proved/Tower/RuleComparisonCases.lean`（4 条内核案例定理：`naiveEqWitness4_kernel`、`ncEarlierWitness7_kernel`、`rEarlierWitness11_kernel`、`delayNineWitness14_cleanSplit_kernel`）
3. `formal_lab/ChanLab/Refuted/Tower/CarryEqNoCapNaive.lean`（`CarryEqNoCapNaive` 与 `CarryEqNoCapNaive_refuted`）
4. `formal_lab/ChanLab/Refuted/Tower/CarryFirstDiffLeNoCap.lean`（`CarryFirstDiffLeNoCap` 与 `CarryFirstDiffLeNoCap_refuted`）
5. `formal_lab/ChanLab/Refuted/Tower/NoCapBlockWaitBound.lean`（`NoCapBlockWaitBound` 与 `NoCapBlockWaitBound_refuted`）
6. `formal_lab/ChanLab/Refuted/Tower/CleanSplitDelayBoundNine.lean`（`CleanSplitDelayBoundNine` 与 `CleanSplitDelayBoundNine_refuted`）
7. `formal_lab/ChanLab/Refuted/Tower/ConsensusDepartedTerminal.lean`（`ConsensusDepartedTerminal` 与 `ConsensusDepartedTerminal_refuted`）
8. `formal_lab/ChanLabTools/TowerRuleComparison.lean`（证伪枚举、随机采样与问 (e) 统计读数入口，不入台账）

---

## 6. 推送前自查命令与结果

| 检查项 | 执行命令 | 退出码 | 关键输出 |
|---|---|---:|---|
| 研究库与工具构建 | `cd formal_lab && LEAN_NUM_THREADS=4 MATHLIB_NO_CACHE_ON_UPDATE=1 lake build --wfail ChanLab ChanLabTools` | `0` | `Build completed successfully (2000 jobs).` |
| 台账核验 | `python3 -I formal_lab/tools/lab.py admit --check` | `0` | `LAB GREEN OK 537` |
| 公理检查（全部 60 条新增入账项） | `cd formal_lab && LEAN_NUM_THREADS=4 lake env lean /var/tmp/fm-pre-2634-conj2-rules/check_axioms.lean` 经 Python 校验 | `0` | `OK: 60 theorems verified, union of axioms = ['Classical.choice', 'Quot.sound', 'propext']` |
| 主线无重编检查 | `cd formal_math && LEAN_NUM_THREADS=4 MATHLIB_NO_CACHE_ON_UPDATE=1 lake build --wfail` | `0` | `Build completed successfully (3996 jobs).`（仅回放缓存 `Chan.Smoke` 信息，零重编） |
| 预检脚本 | `git cat-file blob HEAD:.github/workflows/formal-math.yml > /dev/null && python3 -I formal_math/verification/precheck/precheck.py "$PWD" 6fd8e944a2048893c5fcc6058b3117702352b7b1 57502f7374a9a86c577840a79b33a7b7c24d8c94 lab/conj2-rules` | `0` | `PRECHECK GREEN OK 57502f7374a9a86c577840a79b33a7b7c24d8c94 role=-` |
| 台账纯增量检查 | `git --no-pager diff --numstat formal_lab/ledger.jsonl` | `0` | `60 0 formal_lab/ledger.jsonl`（零删改） |
| 远端推送核验 | `git ls-remote origin refs/heads/lab/conj2-rules` | `0` | `57502f7374a9a86c577840a79b33a7b7c24d8c94 refs/heads/lab/conj2-rules` |

---

## 7. 观察

1. **`SmallModel.visitZigzagRange` 的半开区间语义**：该函数区间参数为 `[firstLo, firstHi)`（左闭右开）。初次分片跑 9 段时按闭区间传参漏掉了单向边界段，核对总数时立即发现并修正代码为半开分片、补跑了全部缺失区间，最终 9 段单向总数严格命中 1,009,343 条（含镜像 2,018,686 条）。
2. **10 段 `exact10_ext9_break` 单进程耗时超 15 分钟**：该次全量前件子集（单向 669,847 条）单进程实跑耗时 34 分 55 秒，超出任务书建议的单条命令 15 分钟上限。此后全部大批量枚举（如 9 段共识统计）均已改为 4 进程并发分片，单批控制在数分钟内。
3. **副产品新猜想线索**：在 10 段 `exact10_ext9_break` 全部 669,847 条（含镜像 1,339,694 条）样本上，`R = NC` 为 100%，而 `R = CS` 竟为 **0 / 669,847**（也就是凡在起点 0 成核且连续 9 段均在核内、第 10 段破核的 10 段交替序列，全部触发了 `isCleanNineUpgradeAt`）。这与我们在 15 段随机样本中观察到非干净 `window9`（2,071 / 64,700）的现象形成对照，值得后续核查：在起点 0 上 `extRun 0 = 9` 是否必然蕴含 `isCleanNineUpgradeAt`（或者非干净 `window9` 是否仅发生在第 9 段之后或特定边界）。
4. **`lab.py admit` 对辅助定理的台账要求**：`lab.py` 会扫描模块中所有 `theorem`（含 `private theorem`）并要求写入 `ledger.jsonl`。为避免私有 mangled 名称入账，本批将 29 条内部辅助引理提升为命名清晰的公开定理一并入账并通过 `LAB GREEN OK 537` 核验。
5. **OrbStack 推送凭据路由**：OrbStack Linux 容器未配置 GitHub 凭据，推送通过宿主机 Mac 直接对 OrbStack 挂载路径执行 `git -C ~/OrbStack/ubuntu/var/tmp/fm-pre-2634-conj2-rules/repo -c credential.helper='!gh auth git-credential' push -u origin lab/conj2-rules` 完成，全程未打印任何凭据，也未触碰 `/Users/silencehan/Projects/NewChanlun`。
