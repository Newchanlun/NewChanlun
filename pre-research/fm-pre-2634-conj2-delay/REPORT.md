# #2634 猜想第二批乙：确认延迟与大一级的转折（证伪与证明报告）

## 1. 基线、分支与环境概况

- 仓库：`Newchanlun/NewChanlun`
- 基线提交（`origin/main`）：`6fd8e944a2048893c5fcc6058b3117702352b7b1`
- 交付分支：`lab/conj2-delay`（已推送至 `origin`，未开 PR，未改动任何 issue/PR）
- 头提交 SHA：`837fdc93731e5753fdb35ba05a2faac7aebd3a1c`
- 默认规则：`R := carryNineRule CarryNineParams.default`
- 主题与入账：`topic = Tower`，`source = #2634 猜想第二批`，`admit --check` 绿灯通过，台账总条数 **627**（较基线 477 新增 150 条，含 49 条公开条目与 101 条模块内部引理，台账仅新增行，0 行删改）

### 环境磁盘余量（开工前 `df -h`）

| 环境 | 挂载点 | 总容量 | 已用 | 可用 |
|---|---|---|---|---|
| macOS 宿主机 | `/` | 926Gi | 860Gi | 56Gi |
| macOS 宿主机 | `/Volumes/AgentStorage` | 931Gi | 910Gi | 21Gi |
| macOS 宿主机 | `OrbStack:/OrbStack` | 111Gi | 58Gi | 53Gi |
| OrbStack Linux | `/dev/vdb1`（工作目录 `/var/tmp/fm-pre-2634-conj2-delay/`） | 112G | 59G | 54G |

依赖采用 OrbStack 原生文件系统独占副本（从只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 复制约 7.3G 至工作克隆内 `formal_math/.lake/packages`），未触碰共享主检出 `/Users/silencehan/Projects/NewChanlun`、金源与旧缓存，未重编 Mathlib 与 `formal_math`。

### 证伪引擎与 Lean 正本对拍

Python 参考引擎与 Lean 正本（`walkRow`、`canonicalCuts`、`settledConfirmedRow`、`liveConfirmedRow`、`onlineRow`）在 2,541 条序列上逐位对拍（4 至 6 段首段向上全量共 2,141 条 + 12 至 30 段随机样本 400 条），**差异数为 0**。

---

## 2. 总结论一览

| 猜想 | 结论 | 关键数值 | 核心 Lean 定理 / 否证条目 |
|---|---|---|---|
| 猜想 6：最短确认延迟 `L` | **证出（按块型完整分类）** | 全块 `L = 0`；普通块 `L = 1`；可改写普通块 `ord_c8_lead0` 为 `L = 2`，其余偶数普通块（`ord_c4_lead0/1`、`ord_c6_lead0/1`、`ord_c8_lead1`）为 `L = 4`；奇数普通块（`ord_c5`、`ord_c7`）为 `L = 无穷`（永不终局） | `upgrade_finalized_delay_zero`、`short3_finalized_delay_one`、`forcedExt10AtTail_stable_zigzag`、`odd_ordinary_always_rewritten_within_four`、`odd_ordinary_unfinalized`、`ord_ge4_unfinalized_at_delay_one`、`ord_unfinalized_at_delay_two`、`ord_unfinalized_at_delay_three`、`minDelay_*_cases` |
| 猜想 7：现行在线取法最大落后 `G` | **证出（紧上界 + 改进安全）** | 精确紧上界 **`G = 11`**（22 段内核见证取等）；改进版 `zigzagLiveConfirmedRow` 证出安全且将全部样本 `gap >= 4` 清零 | `onlineRow_contains_of_add_eleven`、`onlineLagElevenWitness22_kernel`、`zigzag_onlineRow_stable_of_extendsLastSeg`、`zigzagLiveConfirmedRow_stable_of_extendsLastSeg`、`settledConfirmedWalk_prefix_zigzagSettledWalk` |
| 猜想 8：第 1 层延迟上界 `M` | **否证（全段列无有限 `M`）+ 修正条件上界证出** | 无条件 `M = 无穷`（参数阶梯反例延迟 `4K + 1`）；抽样最大实测延迟 49；一旦第 1 层后枢在底层 `q` 成核，条件上界 `q + 181 <= xs.length` 终局 | `Layer1DelayBound` / `Layer1DelayBound_refuted`、`l1Staircase_delay_unbounded`、`upper_head_stable_after_post_seed`、`layer1_head_stable_after_post_seed_base_181` |
| 猜想 9：大一级买卖点高低交替 | **否证（块尾与第 1 层起笔均否证）+ 充要/充分条件证出** | 两者均**不成立**，最短反例均为 **8 段**；充要条件为后块/前块长为奇数；可判定充分条件为两相邻普通脱核块离开方向相反 | `Layer1BlockEndAlternates` / `Layer1BlockEndAlternates_refuted`、`Layer1SegDirAlternates` / `Layer1SegDirAlternates_refuted`、`layer1_blockEnd_alt_iff_odd_second_block`、`layer1_segDir_alt_iff_odd_first_block`、`layer1_blockEnd_alt_of_opposite_ordinary_leaves` |

---

## 3. 逐条详细结果

### 猜想 6：最短确认延迟 `L`

#### 3.1 精确陈述与块型完整分类

记 `FinalizedAt k xs past i c : Prop` 为：对任意共端交替段列延长 `ys : Zigzag P`（`xs.toAltSeq.items <+: ys.toAltSeq.items`），恒有 `winners R k ys.toAltSeq.items past i = [c]`。按块型（成核起点 `seed ∈ {i, i + 1}`，块尾 `c` 与评分）分类，精确最小延迟 `L`（满足 `t < c + L` 时必未定、且 `t = c + L` 存在已定样例）如下表：

| 块型 | 定义 | 精确最小延迟 `L` | 下界前提与构造 | 上界已定机制与 `t = c + L` 判例 |
|---|---|---|---|---|
| `upgrade_lead0` / `upgrade_lead1` | `carryScore = some 2`（含 9 段封顶升级与途径二升级） | **`0`** | `t < c` 块尾尚未到达 | `upgrade_finalized_delay_zero`（任意段列延长）；见证 `[2,3,2,3,0,1,0,2]`（`c=7, t=7`）与 `[3,4,0,1,0,3,2,3,0]`（`c=8, t=8`） |
| `ord_c3_lead0` / `ord_c3_lead1` | 3 段脱核普通块（`c = seed + 3`） | **`1`** | `ordinary_absent_at_le_end`（`t <= c` 时不出现） | `short3_finalized_delay_one`（`Zigzag` 上 `t = c + 1` 即定）；见证 `[0,1,0,3,2]`（`c=3, t=4`）与 `[4,5,2,3,0,1]`（`c=4, t=5`） |
| `ord_c8_lead0` | 无前导 8 段普通块（`seed = i, c = i + 8`） | **`2`** | `ord_ge4_unfinalized_at_delay_one`（`[LinearOrder P] [NoMinOrder P] [NoMaxOrder P]`，5 段逃离全部旧核并回拉） | `forcedExt10AtTail_stable_zigzag`（`t = 10` 时 `extRun(1) = 9` 且末段终点落于 `core(1..4)` 内，强迫任意 `Zigzag` 延长触核破 `blockExtWithin 9`）；见证 `[3,1,7,0,8,2,5,2,5,4,6]`（`c=8, t=10`） |
| `ord_c4_lead0` / `ord_c4_lead1`、`ord_c6_lead0` / `ord_c6_lead1`、`ord_c8_lead1` | 其余偶数长普通脱核块 | **`4`** | `ord_unfinalized_at_delay_two`（1 段回拉）与 `ord_unfinalized_at_delay_three`（至多 3 段回拉），**仅需 `[LinearOrder P]`**，无需无界序 | `settled_stable_of_isSettledOrdinary`（`t = c + 4`）；五类见证均已在 `minDelay_evenOrd_delayFour_cases` 内核验证 |
| `ord_c5_lead0/1`、`ord_c7_lead0/1` | 奇数长普通脱核块（`c = seed + 5` 或 `seed + 7`） | **`无穷`（永不终局）** | `odd_ordinary_unfinalized`（仅需 `[LinearOrder P]`，追加平段至 `c + 4` 即由 `odd_ordinary_always_rewritten_within_four` 必改写） | 不存在任何已定前缀 |

#### 3.2 证伪范围与方法

- 全量枚举：4 至 8 段共端交替序型全量验证（3..8 段合计 254,078 条，镜像对称折半去重后逐一核对精确 `tFinal`）。
- 随机抽样：9 至 15 段各 5,000 条（合计 35,000 条）核对各块型理论 `tFinal` 与精确判定式一致（`inexact = 0`）；另在 10 至 17 段逾 50,000 条随机样本上核对奇数长普通块（`ord_c5`、`ord_c7`），已定例为 0；并在 7 至 13 段各 25,000 条随机样本（种子 `2634006`）上实测 `t = c + 3` 改写策略（覆盖 `ord_c4/c6` 与 `ord_c8_lead1` 共 1,403 例，失败 0 例）。

#### 3.3 核心几何发现与前提说明

1. **为什么 `ord_c8_lead0` 只需 `L = 2` 而 `ord_c8_lead1` 需要 `L = 4`**：
   - 无前导 8 段块 `seed = i, c = i + 8` 在 `t = c + 2 = i + 10` 时，次窗 `s = i + 1` 已经连续延伸 9 段至末段。若末段终点落于 `core(i + 1 .. i + 4)` 内，则任意共端交替延长下一段必触该核，导致任何后续候选块尾触发 `extRun(i + 1) >= 10` 而违反 `blockExtWithin 9`，途径二被结构性封死。
   - 一旦存在前导段（`seed >= i + 1`），由于 `seed - 1` 处三段无交，内部几何引理 `lead1_core_next_subset_core_seed` 与 `lead1_even_leave_not_overlaps_two` 证明：`core(seed + 1 .. seed + 4) ⊆ core(seed .. seed + 3)` 且偶数脱核段 `xs[c]` 同时击穿 `core(seed + 1)` 与 `core(seed + 2)`。因此 `ord_c8_lead1` 永远不会在 `t = c + 2` 或 `t = c + 3` 被 10 段延伸封死，延迟必然回升到 `L = 4`。
2. **前提最弱化**：
   - `upgrade_finalized_delay_zero` 与 `blockExtBlocked10_stable` 不需要 `Zigzag`，对任意一般段列与任意层深 `k`、任意 `past`、任意起点 `i` 成立。
   - `ord_unfinalized_at_delay_two`、`ord_unfinalized_at_delay_three`、`odd_ordinary_unfinalized` 仅需 `Zigzag P` 与 `[LinearOrder P]`（不要求 `[NoMinOrder P]` / `[NoMaxOrder P]`）。
   - 仅 `ord_ge4_unfinalized_at_delay_one`（为覆盖 `ord_c8_lead0` 在 `t = c + 1` 逃离全部旧核）使用 `[NoMinOrder P] [NoMaxOrder P]`。

#### 3.4 对操盘意味着什么

- 算法在任何行情下都保证：只要出现升级块（评分 2），在块尾完成当下即可确认转折，无需额外等待；若出现 3 段脱核普通块，在脱核段刚结束（再多 1 段）时即已定，不会被后续行情推翻。
- 算法同时保证：前枢已延伸至 5 段或 7 段的普通脱核块（奇数长普通块）在共端行情下永不可当作终局切点，后续最多再走 4 段必然发生途径二改写；其余偶数长普通块（除极少数的无前导 8 段尾端锁核外）在块尾后再走不足 4 段时，算法无法给出终局保证，必须至少等到后 4 段确认或等待升级改写完成。

---

### 猜想 7：现行在线取法离理论最早差几段（`G`）

#### 3.1 精确陈述与上界证明

现行在线取法定义为（`ChanLab/Proved/Tower/OnlineLagBound.lean`）：

```lean
def onlineRow (xs : List (Seg P)) : List Nat :=
  let a := (walkRow (carryNineRule CarryNineParams.default) 0 xs.dropLast [] 0).dropLast
  let b := liveConfirmedRow 0 xs
  if b.length < a.length then a else b
```

- **理论紧上界（已证）**：`onlineRow_contains_of_add_eleven` 证明，对任意共端交替段列 `xs : Zigzag P` 与其第 0 层规范行切点 `c`，只要 `c + 11 <= xs.length`，则必有 `c ∈ onlineRow xs`。由于对一切切点均有 `c <= tFinal(c)`，故 **`tOnline(c) - tFinal(c) <= 11`**，即 `G = 11`。
- **紧性内核见证（已证）**：22 段折线 `onlineLagElevenWitness22`（价位 `[11, 12, 9, 10, 0, 7, 2, 4, 0, 1, 0, 5, 3, 7, 6, 8, 6, 8, 6, 8, 6, 8, 6]`，由 `onlineLagElevenWitness22_kernel` 经 `decide +kernel` 核验）：
  - 块 0 `[0, 4)` 是有前导段的 3 段脱核普通块（`ord_c3_lead1`），原 `settledConfirmed` 不识别它，导致 `liveConfirmedRow` 从第 0 块就被阻断为空；
  - 块 1 `[4, 11)` 是 7 段途径二升级块，在长度 `11` 时已获原规则确认，`tFinal(11) = 11`；
  - 块 2 `[11, 21)` 是有前导段的 9 段升级块（长 10 段），在长度 `21` 时 `walkRow(take 20) = [4, 11]`，去掉末切点只剩 `[4]`，直到长度 `22`（`walkRow(take 21) = [4, 11, 21]`）才首次输出 `11`。
  - 由此精确达到 **`tOnline(11) - tFinal(11) = 22 - 11 = 11`**，证出最小 `G = 11`（远大于主控预判的 2 到 3）。
- **缠论读法**：最大滞后并非来自当前块本身未确认，而是「前缀门闩阻断」效应。前一个已经终局的有前导 3 段小块未被原 `liveConfirmedRow` 放行，使在线确认链条在它那里截断；后续即使出现已经当场确认的升级大转折，也只能被动等待下一块完整走完（最长 10 段，即 1 段前导 + 9 段封顶）加上末段防改写的 1 段缓冲，合共多等 11 段。

#### 3.2 改进在线取法候选与安全证明

在 `ChanLab/Proved/Tower/OnlineLagBound.lean` 中提出可判定改进条件 `isLeadingShortThreeBreak`（将有/无前导 3 段脱核普通块纳入共端交替下的已定条件，构造 `zigzagSettledConfirmed` 与 `zigzagLiveConfirmedRow`），在不改动任何已有文件的前提下证明：
1. **严格更宽**：`settledConfirmedWalk_prefix_zigzagSettledWalk`（原已定行恒为改进版前缀）；
2. **在线安全**：`zigzagLiveConfirmedRow_stable_of_extendsLastSeg`（在 `Zigzag P` 上，末段沿自身方向任意延伸时，`zigzagLiveConfirmedRow 0 xs` 恒为延长后新规范行的前缀）；
3. 在 `onlineLagElevenWitness22` 上，改进版于长度 `11` 即输出 `[4, 11]`，将滞后从 **11 直接降至 0**。

#### 3.3 读数表（近端精确判定 + 远端已证定理截断）

**已定核对方法**：对每个规范切点 `c` 及前缀长度 `t ∈ [c, n]`，分层核对 `FinalizedAt`：
1. 若 `R.confirmed` 或 `isSettledOrdinary` 或 `isLeadingShortThreeBreak` 或 `isExtBlocked10` 或 `isForcedExt10AtTail` 成立，由已证定理直接判定为已定；
2. 若 `c = seed + 5` 或 `seed + 7`，由 `odd_ordinary_unfinalized` 直接判定为未定；
3. 若处于 `t < c + L` 的已证下界域（延迟 1/2/3），由下界定理直接判定为未定；
4. 其余边界情形以至多至 `c + 10` 的近端序型穷举/构造核对（由 N = 10 定理截断，无需向后看超过 `c + 10`）。

##### 总体差值分布（`gap = tOnline(c) - tFinal(c)`）

| 数据集 | 样本数与种子 | 规范切点总数 | 已定切点数 | 序列内均就绪数 | 序列末仍滞后数 (`pending`) | 现行 `onlineRow` 差值分布（均就绪） | 现行 `pending` 滞后下界分布 | 改进 `zigzagLiveConfirmedRow` 差值分布（均就绪） | 改进后 `pending` 数 |
|---|---|---|---|---|---|---|---|---|---|
| 8 段全量 | 219,798（全量） | 90,190 | 51,874 | 50,904 | 970 | `0: 38108, 1: 12796` | `>=1: 372, >=4: 598` | `0: 38108, 1: 13394` | 372 |
| 9 段全量 | 2,018,686（全量） | 1,959,710 | 1,619,950 | 1,612,724 | 7,226 | `0: 1483014, 1: 127916, 4: 1794` | `>=1: 838, >=2: 1812, >=5: 4576` | `0: 1483014, 1: 136098` | 838 |
| 15 段随机 | 6,000（种子 `2634715`） | 9,799 | 8,434 | 8,141 | 293 | `0: 6061, 1: 1958, 2: 11, 3: 17, 4: 41, 5: 11, 6: 24, 7: 4, 8: 9, 9: 4, 10: 1` | `>=1: 153, >=2: 35, >=3: 22, >=4: 44, >=5: 21, >=6: 3, >=8: 15` | `0: 6109, 1: 2151, 2: 16, 3: 9` | 149 |
| 17 段随机 | 6,000（种子 `2634717`） | 11,706 | 10,372 | 10,091 | 281 | `0: 7592, 1: 2296, 2: 9, 3: 19, 4: 69, 5: 22, 6: 36, 7: 6, 8: 16, 9: 23, 10: 3` | `>=1: 100, >=2: 37, >=3: 35, >=4: 39, >=5: 32, >=6: 22, >=7: 14, >=8: 2` | `0: 7694, 1: 2565, 2: 6, 3: 17` | 90 |

##### 现行 `onlineRow` 按块型分列（均就绪集合）

| 块型 | 8 段全量 | 9 段全量 | 15 段随机（6,000） | 17 段随机（6,000） |
|---|---|---|---|---|
| `upgrade_lead0` | `0: 34340` | `0: 1437938` | `0: 5195, 1: 4` | `0: 6556, 1: 1, 2: 2, 4: 1, 5: 4, 6: 1` |
| `upgrade_lead1` | `0: 3768` | `0: 45076` | `0: 866` | `0: 1036` |
| `ord_c3_lead0` | `1: 12796` | `1: 127340` | `1: 1875, 4: 4, 5: 4, 6: 4, 7: 1` | `1: 2194, 4: 10, 5: 9, 6: 6, 7: 3, 8: 3, 9: 14` |
| `ord_c3_lead1` | `0`（均 pending `>=4: 598`） | `4: 1794` | `4: 33, 5: 6, 6: 20, 7: 3, 8: 9, 9: 4, 10: 1` | `4: 53, 5: 6, 6: 26, 7: 2, 8: 13, 9: 9, 10: 3` |
| `ord_c4_lead0` | `0`（均 pending `>=1: 60`） | `1: 576` | `1: 47, 2: 4, 3: 8` | `1: 69, 3: 13` |
| `ord_c4_lead1` | `0` | `0`（pending `>=1: 18`） | `1: 12, 3: 1` | `1: 15, 3: 1` |
| `ord_c6_lead0` | `0` | `0` | `1: 14, 2: 1` | `1: 12, 3: 3` |
| `ord_c6_lead1` | `0` | `0` | `1: 1` | `1: 1` |
| `ord_c8_lead0` | `0` | `0` | `1: 5, 2: 6, 3: 8, 4: 4, 5: 1` | `1: 3, 2: 7, 3: 2, 4: 5, 5: 3, 6: 3, 7: 1` |
| `ord_c8_lead1` | `0` | `0` | `0` | `1: 1` |

##### 差值最大的几类样例与缠论读法

1. **`ord_c3_lead1` 自身大滞后（`gap = 10`）**：17 段随机样本 `[2, 1, 4, 3, 8, 7, 14, 9, 15, 13, 16, 10, 13, 11, 12, 5, 6, 0]`，首块 `[0, 4)` 在 `tFinal = 5` 已定，因未纳入原 `liveConfirmedRow`，被迫等到后块 `[4, 14)` 结束并加 1 段末段缓冲（`tOnline = 15`）。缠论读法：一段快速离开旧趋势后形成的 3 段标准小中枢加脱核三买/三卖，本身结构已定，但现行保守规则未把它当作确认门闩。
2. **受上游 `ord_c3_lead1` 阻断的后续升级块（`gap = 11` 极值）**：22 段见证 `onlineLagElevenWitness22`，块 1 `[4, 11)` 在 `tFinal = 11` 已升级确认，但上游块 0 为 `ord_c3_lead1`，导致直到 `tOnline = 22` 才经双去尾通道放行。
3. **`ord_c8_lead0` 尾端锁核型滞后（`gap = 7` / `pending >= 8`）**：17 段样本 `[6, 5, 15, 3, 13, 0, 16, 4, 14, 7, 10, 1, 9, 8, 12, 9, 11, 2]`，块 `[0, 8)` 在 `tFinal = 10` 已靠 10 段延伸封死终局，但原规则只看 `isSettledOrdinary`（要求后枢脱核），未识别尾端 10 段延伸封死。

#### 3.4 对操盘意味着什么

- 现行在线取法在任何行情下都保证不重绘（安全），且对任何规范切点最多滞后 **11 段**（而非 2 到 3 段）；在升级块与无阻断情形下通常滞后 0 到 1 段，但在出现带前导段的 3 段脱核普通块后，整条在线确认链会被截断，后续已确认转折最坏会延迟 11 段才出信号。
- 若启用已证安全的改进取法 `zigzagLiveConfirmedRow`（增补 `isLeadingShortThreeBreak`），在共端行情下仍保证永不重绘，且所有因有前导 3 段小块引发的 4 至 11 段长滞后都会消除。

---

### 猜想 8：大一级的延迟上界 `M`

#### 3.1 精确陈述与否证结论

采用研究库现行第 1 层口径：`canonicalCuts R .firstSegment xs.toAltSeq` 的第 1 行（即把第 0 层规范块按 `CoarseDirPolicy.firstSegment` 粗化为上层段列后，再跑一层 `walkRow R 1` 并映回底层段下标）。

- **无条件猜想 `Layer1DelayBound`（已否证）**：不存在有限常数 `M`，使得只要第 1 层切点 `p` 满足 `p + M <= xs.length`，则在任意共端交替延长 `ys` 上 `p` 仍留在第 1 层切点表中。
- **随机抽样预检（12,000 条）**：在 30、50、80 段随机样本（每长度含均匀随机与漂移随机各 2,000 条，种子 `2634801..2634806`）上，观察到的最大第 1 层延迟 `t - p` 随样本长度持续增长，在 80 段漂移随机样本上达到 **`t - p = 49`**（`r1(t) = [23, 53]` 被改写为 `r1(full) = [73]`，单次切点跳幅 55 段），提示无一致有限上界。
- **参数化阶梯反例族（内核证明 `l1Staircase_delay_unbounded` + `Layer1DelayBound_refuted`）**：
  - 对任意 `K >= 3`，构造共端交替前缀 `l1XsZigzag K`（长 `13 + 4K`）与延长 `l1YsZigzag K`（长 `16 + 4K`）：
    1. 前 12 段由 4 个 3 段普通底层块组成，粗化后在第 1 层形成 4 段普通中枢 `Z₁`（核 `[20, 50]`，波动区间 `[10, 60]`），且第 4 块上冲至 `120`；
    2. 随后接 `K` 个逐级抬高的 4 段普通底层块（`m = 1 .. K`，包络 `[100m + 10, 100m + 120]`），每块粗化方向均为向下；第 1 个台阶块 `[110, 220]` 严格高于 `Z₁` 核上沿从而在第 1 层切出首切点 **`p = 12`**；而任意连续 3 个台阶块两两不交（`100m + 120 < 100m + 210`），使第 1 层后枢 `firstSeedFrom up 4` 无限期为 `none`；
    3. 延长 `l1YsZigzag K` 仅在末尾追加 3 个底层段（价格走向 `100(K+1)+20 -> 30 -> 40`），仅改写最末一个底层块使其粗化包络下探至 `[30, 100K + 120]`；该块在第 1 层立即与前两个台阶块重叠成核 `N₁`，且因下沿 `30 <= 60` 与 `Z₁` 波动区间相交，直接触发第 1 层途径二扩张，将切点 **`12` 改写为 `15 + 4K`**；
    4. 延迟为 `(13 + 4K) - 12 = 4K + 1`，对任意预设的 `M : Nat` 取 `K = M + 3` 即构成反例。
- **缠论读法**：第 0 层本身严格遵循 `Zigzag` 共端交替，但粗化到第 1 层后，多个连续单边抬升的 4 段普通块全部以同方向起笔（不交替，亦无三段重叠），形成了「本级别一路走高却始终不构造次级别新中枢」的无中枢单边台阶。只要第 1 层新中枢一天不成核，行情无论走多远，一旦出现深幅急跌将末块拉回旧大中枢波动区间，整个单边台阶就会被途径二一次性并入旧大中枢的扩张升级。

#### 3.2 与主线定理 `three_pow_le_add_perLayer_of_minThree_tower` 的对照

- 主线 `Chan.Proofs.LivenessBasics` 中的 `three_pow_le_add_perLayer_of_minThree_tower` 与 `not_uniform_boundedTermination_of_minThree_tower` 证明的是：对满足最小 3 段成块条件的任意递归塔，层深 `d` 的终结步数至少按 `3^d` 增长，因此**不存在跨所有层深一致的有限上界**（不排除固定层深 `d = 1` 存在有限上界）。
- 本次否证 `Layer1DelayBound_refuted` 结论严格更强：在默认九段规则下，即便**固定在第 1 层**，仅因第 1 层粗化段列不再满足 `Zigzag` 必在 2 步内成核的性质，连固定层的无条件一致有限上界也不存在。二者逻辑完全自洽，不矛盾。

#### 3.3 修正后的正向定理（条件延迟上界 `181`）

由于否证的唯一根源是「第 1 层后枢可以无限期不成核」，在 `ChanLab/Proved/Tower/Layer1DelayConditional.lean` 中证出修正后的正向条件界：
- `upper_head_stable_after_post_seed`（任意一般段列，无需 `Zigzag`）：一旦上层前枢后实际存在后枢起点 `n1` 且 `n1 + 9 <= up.length`，则上层首切点在任意延长下立即终局；
- `zigzag_winner_block_len_le_19`：共端交替段列上默认九段规则任意单个第 0 层占优块长度至多为 19 段；
- `layer1_head_stable_after_post_seed_base_181`：在第 0 层为 `Zigzag` 的前提下，一旦第 1 层后枢在底层坐标 `q` 处实际成核，则底层再走至多 **`181` 段**（`= 9 * 19 + 10`，即 9 个最坏 19 段底层块再加 10 段底层终局缓冲），第 1 层首切点必然终局。

#### 3.4 对操盘意味着什么

- 在没有大一级新中枢成核之前，算法**不保证**大一级转折点会在任何固定底层段数内定型；连续同向台阶走得再长，只要大一级尚未出现三段重叠的新中枢，一次深回撤仍可把早先的大一级切点合并改写为扩张中枢。
- 一旦大一级新中枢实际成核（对应底层下标 `q`），算法才给出硬性有限上界保证：此后底层再走至多 181 段，该大一级切点必不再改写。实盘等待大一级确认时，关键判据不是「走了多少根底层段」，而是「大一级后枢是否已经成核」。

---

### 猜想 9：大一级的买卖点高低交替

#### 3.1 精确陈述与否证结论

对默认九段规则规范行相邻两块 `[0, c1)` 与 `[c1, c2)`，检验两种自然口径：
1. `Layer1BlockEndAlternates`：相邻两块的块尾收笔方向（`closingDirBefore?`）一高一低交替；
2. `Layer1SegDirAlternates`：第 1 层粗化段列（`CoarseDirPolicy.firstSegment`）相邻两段的起笔方向交替。

- **两者均被否证**，且最短反例长度均为 **8 段**（7 段全量 26,586 条序型中，全部含 2 块的 378 条序列均为 3+3 结构，连续同向比例为 `0%`）：
  - **块尾同向最短反例**（`layer1SameEndWitness8`）：价位 `[0, 1, 0, 3, 2, 3, 0, 5, 4]`，`walkRow = [3, 7]`，块 0 `[0, 3)` 末段下标 2 为 `.up`，块 1 `[3, 7)` 末段下标 6 也为 `.up`（两块皆为高点收尾，后块长 4 为偶数）。
  - **第 1 层起笔同向最短反例**（`layer1SameStartWitness8`）：价位 `[4, 5, 4, 5, 0, 1, 0, 3, 2]`，`walkRow = [4, 7]`，块 0 `[0, 4)` 首段下标 0 为 `.up`，块 1 `[4, 7)` 首段下标 4 也为 `.up`（前块长 4 为偶数）。
- **缠论读法**：块尾连续同向在交易上对应「同方向大一级结构连续完成」，例如下跌中枢向下脱核结束一段下跌后（第一类买点或中枢下破端），下一块经历偶数段盘整再度向下脱核结束（或先向上再向下拉回形成偶数段扩张升级块），结果相邻两个大一级块尾都是低点（类似「一个大买点之后不经完整反向大段、又出现下一个大买点」，或高点之后紧接高点）。这直接说明：不能把规范行的相邻块尾机械配对为「一买配一卖」的交替序列。

#### 3.2 读数表

| 数据集 | 样本数与种子 | 相邻块对数 | 块尾同向数（占比） | 第 1 层起笔同向数（占比） | 充分条件 `oppositeOrdinaryBreaks` 命中数 / 块尾交替数 | 同向普通离开命中数 / 块尾同向数 |
|---|---|---|---|---|---|---|
| 6 段全量 | 3,618（全量） | 0 | 0 | 0 | 0 / 0 | 0 / 0 |
| 7 段全量 | 26,586（全量） | 378 | 0 (0.00%) | 0 (0.00%) | 378 / 378 (100%) | 0 / 0 |
| 8 段全量 | 219,798（全量） | 3,082 | 586 (19.01%) | 306 (9.93%) | 2,496 / 2,496 (100%) | 586 / 586 (100%) |
| 9 段全量 | 2,018,686（全量） | 55,730 | 3,216 (5.77%) | 3,404 (6.11%) | 52,514 / 52,514 (100%) | 3,216 / 3,216 (100%) |
| 15 段随机 | 10,000（种子 `2634915`） | 6,392 | 2,163 (33.84%) | 1,601 (25.05%) | 973 / 973 (100%) | 346 / 346 (100%) |
| 17 段随机 | 10,000（种子 `2634917`） | 9,478 | 3,100 (32.71%) | 2,757 (29.09%) | 1,359 / 1,359 (100%) | 482 / 482 (100%) |

（注：以上比例为序型空间与随机序型样本上的算法统计读数，不代表任何真实市场概率。）

#### 3.3 充要刻画与可判定充分条件（已证）

在 `ChanLab/Proved/Tower/Layer1AlternationSuff.lean` 中证明：
1. **精确充要刻画（仅需 `AltSeq P`）**：
   - `layer1_blockEnd_alt_iff_odd_second_block`：相邻两块 `[i, c1)` 与 `[c1, c2)` 的块尾方向交替，当且仅当后块长度 `c2 - c1` 为奇数；
   - `layer1_segDir_alt_iff_odd_first_block`：第 1 层粗化相邻两段起笔方向交替，当且仅当前块长度 `c1 - i` 为奇数。
2. **可判定充分条件（仅需 `Zigzag P`）**：
   - 定义 `ordinaryBreakDir? xs i c`（判定块 `[i, c)` 为普通脱核块并直接读出向上/向下离开方向）与 `oppositeOrdinaryBreaks xs i c1 c2`（两相邻块均为普通脱核块且离开方向相反）；
   - `closingDir_eq_ordinaryBreakDir?`：共端交替段列上，普通脱核块的收笔方向恒等于其离开方向；
   - `layer1_blockEnd_alt_of_opposite_ordinary_leaves`：若 `oppositeOrdinaryBreaks xs i c1 c2 = true`，则两块块尾方向必然一高一低交替；
   - `layer1_blockEnd_same_of_same_ordinary_leaves`：若两相邻普通脱核块离开方向相同，则两块块尾方向必然同向。

#### 3.4 对操盘意味着什么

- 算法在任何行情下都**不保证**规范行相邻两块的块尾会自动高低交替，也不保证第 1 层粗化段列方向交替；把规范行切点当作天然的「高点、低点交替序列」使用，在偶数段块出现时必然出错。
- 算法严格保证：在共端交替行情下，若相邻两块均为普通脱核块且离开方向相反（或更一般地，后块包含奇数个底层段），则两块块尾必然一高一低交替；交易系统若需要高低交替的大一级拐点，必须显式检查块尾方向或离开方向条件，而不是假设切点列表天然交替。

---

## 4. 新增文件清单

### `formal_lab/ChanLab/`（11 个新增文件）

1. `ChanLab/Proved/Tower/MinConfirmDelay.lean`
2. `ChanLab/Proved/Tower/MinConfirmDelayLower.lean`
3. `ChanLab/Proved/Tower/MinConfirmDelayCases.lean`
4. `ChanLab/Proved/Tower/OnlineLagBound.lean`
5. `ChanLab/Proved/Tower/OnlineLagCases.lean`
6. `ChanLab/Proved/Tower/Layer1DelayConditional.lean`
7. `ChanLab/Proved/Tower/Layer1DelayCounterexample.lean`
8. `ChanLab/Proved/Tower/Layer1AlternationSuff.lean`
9. `ChanLab/Proved/Tower/Layer1AlternationCases.lean`
10. `ChanLab/Refuted/Tower/Layer1DelayBound.lean`
11. `ChanLab/Refuted/Tower/Layer1Alternation.lean`

### `formal_lab/ChanLabTools/`（1 个新增文件）

12. `ChanLabTools/TowerDelay.lean`（单序列在线滞后、第 1 层交替与参数阶梯反例读数入口，无 `sorry`，无自定义 `axiom`，不被 `ChanLab/` 导入，不入台账）

### `formal_lab/ledger.jsonl`

- 仅新增 150 行（477 -> 627），按 `name` 规范排序，已有 477 行 0 改动。

---

## 5. 自查命令与退出码记录

| 自查项 | 命令摘要 | 退出码 | 结果摘要 |
|---|---|---|---|
| 研究库与工具库全量构建 | `cd formal_lab && LEAN_NUM_THREADS=4 MATHLIB_NO_CACHE_ON_UPDATE=1 lake build --wfail ChanLab ChanLabTools` | `0` | `Build completed successfully (1994 jobs)`，0 警告 0 错误 |
| 台账与门禁核验 | `python3 -I formal_lab/tools/lab.py admit --check` | `0` | `LAB GREEN OK 627`（仅新增 150 行，0 删除） |
| 预检脚本 | `git cat-file blob HEAD:.github/workflows/formal-math.yml > /dev/null && python3 -I formal_math/verification/precheck/precheck.py "$PWD" 6fd8e944a2048893c5fcc6058b3117702352b7b1 837fdc93731e5753fdb35ba05a2faac7aebd3a1c lab/conj2-delay` | `0` | `PRECHECK GREEN OK 837fdc93731e5753fdb35ba05a2faac7aebd3a1c role=-` |
| 主线库无重编核验 | `cd formal_math && LEAN_NUM_THREADS=4 MATHLIB_NO_CACHE_ON_UPDATE=1 lake build --wfail` | `0` | `Build completed successfully (3996 jobs)`，无重编 |
| 新入账公开定理公理检查 | `lake env lean /var/tmp/fm-pre-2634-conj2-delay/check_axioms.lean`（覆盖全部 49 条公开定理与否定证明） | `0` | 全部仅依赖 `propext`、`Classical.choice`、`Quot.sound` 子集，无 `Lean.ofReduceBool` / `sorryAx` / 自定义公理 |
| 工具读数烟测 | `printf "import ChanLabTools.TowerDelay\n#eval ..." \| lake env lean --stdin` | `0` | 22 段见证返回 `[(4, some 10, some 6), (11, some 22, some 11), (21, none, some 21)]`，`K = 3` 返回 `(25, 28, [0, 12], [0, 27])` |
| 推送远端分支 | `GIT_TERMINAL_PROMPT=0 git push -u origin lab/conj2-delay` | `0` | `* [new branch] lab/conj2-delay -> lab/conj2-delay` |

---

## 6. 观察

1. **三个超出先验直觉的结构现象**：
   - **猜想 6 的 `ord_c8_lead0` 分裂**：原本容易以为全部 4..8 段偶数普通块统一具有 `L = 4`，但形式化检验挖出无前导 8 段块在 `t = c + 2` 即存在尾端锁核封死（`L = 2`），而带前导 8 段块因 `lead1_core_next_subset_core_seed` 结构性排除了这一现象而保持 `L = 4`；奇数长普通块（`ord_c5`/`ord_c7`）更是永不终局（`L = 无穷`）。
   - **猜想 7 的 `G = 11` 前缀截断效应**：多数切点（8/9 段全量 99%+，15/17 段样本 96%+）滞后确实为 0 或 1，但最坏值并非 2 到 3，而是 11。成因不是当前块确认慢，而是前缀中一个未被 `settledConfirmed` 识别的 `ord_c3_lead1` 截断了整条 `liveConfirmedRow`。把 `isLeadingShortThreeBreak` 纳入后，全部 15/17 段样本中 `gap >= 4` 归零。
   - **猜想 8 的单层无界与猜想 9 的同向粗化直连**：猜想 8 的第 1 层无有限延迟上界本质上由猜想 9 揭示的「第 1 层粗化段列不保证方向交替」驱动。因为连续同向的 4 段上升普通块可以在第 1 层任意延长且不成核，才得以在任意长延迟 `4K + 1` 后被一次深回撤改写。
2. **第 1 层条件延迟上界 `181` 的收紧空间**：目前证出的条件界 `q + 181 <= xs.length` 组合了「9 个最坏 19 段底层块 + 10 段底层终局缓冲」。实际行情中连续 9 个底层块全取最坏 19 段且均以途径二长块出现极为极端；若进一步细化多块连缀的总长约束，常数 181 还可收紧，但「后枢成核前无有限界、后枢成核后必有有限界」的定性分水岭已经完整封口。
3. **关于 `ChanLab/Refuted/` 的文件形态约束**：`lab.py admit` 的 `REFUTED_SHAPE` 闸门要求 `Refuted/` 目录下只能包含命题定义与对应的 `_refuted` 定理（不能混放辅助引理或反例构造定义），且 `ChanLab/` 内不得使用会生成 `meta` 声明的 autoparam（如 `:= by omega`）。本次已将反例构造分别置于 `ChanLab/Proved/Tower/Layer1DelayCounterexample.lean` 与 `Layer1AlternationCases.lean`，`Refuted/` 下保持纯陈述与纯否定证明。
