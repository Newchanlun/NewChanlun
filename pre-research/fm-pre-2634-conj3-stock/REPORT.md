# #2634 猜想第三批己研究报告：正股交易的回测有效性、区间套入场与高抛低吸次数

## 0. 任务元信息与环境记录

- 仓库：`Newchanlun/NewChanlun`
- 分支：`lab/conj3-stock`（已推送至 `origin`，未开 PR，未评论或改动任何 issue/PR）
- 基线 SHA（`origin/main`）：`71b85f9ff3cfeaf26ff053a489f1ba4845c034c3`
- 分支头 SHA：`42267ead23d2e547f84e73fa40dd7bdc8479981e`
- 规则口径：`R := carryNineRule CarryNineParams.default`，中枢口径 `.maxExt`，粗化方向策略 `.firstSegment`，段列前提为共端交替段列 `Zigzag`（部分一般引理不需 `Zigzag`，下文逐条标明）
- 入库台账：`formal_lab/ledger.jsonl` 新增 71 条（合计 762 条，全部通过 `admit --check`）
- 新增文件清单（共 7 个新建文件，仅追加 `formal_lab/ledger.jsonl` 71 行，未改动任何既有文件）：
  - `formal_lab/ChanLab/Proved/Tower/BacktestNoRepaint.lean`
  - `formal_lab/ChanLab/Refuted/Tower/NaiveLastCutNoRepaint.lean`
  - `formal_lab/ChanLab/Proved/Signal/NestedIntervalEntry.lean`
  - `formal_lab/ChanLab/Refuted/Signal/NestedIntervalSignalAlways.lean`
  - `formal_lab/ChanLab/Proved/Signal/OscillationCountBound.lean`
  - `formal_lab/ChanLab/Refuted/Signal/OscillationBuyPriceMonotone.lean`
  - `formal_lab/ChanLabTools/StockTradingEval.lean`

### 起始磁盘余量（`df -h`）

- macOS 宿主：
  - `/System/Volumes/Data`：总容量 926Gi，已用 826Gi，可用 55Gi（94%）
  - `/Volumes/AgentStorage`：总容量 931Gi，已用 913Gi，可用 19Gi（98%）
- OrbStack Linux（构建工作目录 `/var/tmp/fm-pre-2634-conj3-stock/repo`，独占依赖副本 7.3G 置于 Orb 原生文件系统）：
  - `/dev/vdb1`（`/`）：总容量 111G，已用 59G，可用 53G（53%）

---

## 1. 结论总览

| 编号 | 问题 | 结论 | 核心定理 / 否证名 | 关键读数 / 紧界 |
|---|---|---|---|---|
| S1 正面 | 现行在线取法（`onlineConfirmedRow`）的只读前缀下单规则无前视且不重画 | **证出** | `ChanLab.Tower.onlineOrderTriggeredAt_prices_prefixObservable`、`ChanLab.Tower.onlineOrdersAt_no_repaint`、`ChanLab.Tower.onlineOrdersAt_no_repaint_extendsLastSeg` | 3 至 7 段全量与 12 至 17 段每档 5000 随机样本（种子 `26340601`）零重画（`onlPh = 0`） |
| S1 反面 | 改用 `walkRow R 0 xs [] 0` 末切点下单时依据切点永不消失 | **否证** | `ChanLab.Tower.NaiveLastCutPersists`（`_refuted`） | 最短反例 7 段（5 段前缀切点 4 消失）；虚单占比：8 段全量 31.38%、9 段全量 35.87%、10 段全量 42.40%、15 段随机 38.48%、17 段随机 39.71% |
| S2 弱版 | 第 1 层块尾或第 1 层第三类买卖点对应底层坐标必为第 0 层切点 | **证出** | `ChanLab.Signal.canonicalCuts_row1_tail_subset_row0`、`ChanLab.Signal.level1_cut_maps_to_level0_cut`、`ChanLab.Signal.level1_thirdPoint_maps_to_level0_cut` | 对任意确定性最小三段规则与 `AltSeq P` 恒成立，全样本零反例 |
| S2 强版 | 第 1 层块尾或第 1 层第三类买卖点对应底层内部坐标必有第 0 层交易信号（类三或确认版震荡） | **否证** | `ChanLab.Signal.NestedL1BlockHasL0Signal`（`_refuted`）、`ChanLab.Signal.NestedL1ThirdHasL0Signal`（`_refuted`） | 最短反例：第 1 层块尾 19 段（`c = 15 < 19`）；第 1 层三买 22 段（内部 `c = 21 < 22`，末端不限则 19 段） |
| S2 充分条件 | 第 1 层事件所收尾的第 0 层块为普通脱核块（可判定：`carryClass default xs [] prev c = some 0`）时必有第 0 层交易信号 | **证出** | `ChanLab.Signal.ordinary_block_end_confirmedOsc`、`ChanLab.Signal.ordinary_block_ge4_pseudoThird_next`、`ChanLab.Signal.nested_level1_event_ordinary_has_level0_signal` | 13 至 32 段搜索命中 6391 个普通块（`ordGe4 = 1603`），零反例 |
| S3 次数上界 | 单中枢生存期内确认版震荡买点（与卖点）各自至多出现几次 | **证出（紧上界）** | `ChanLab.Signal.carry_maxExt_oscBuyCountInCover_le_four`（及卖点版、合计 `≤ 7`）、`ChanLab.Signal.carry_maxExt_oscBuyCountAttributed_le_five`（及卖点版）与 4 个内核可达性判例 | 覆盖期 `[z.start + 3, z.stop]`：买 `≤ 4`、卖 `≤ 4`、合计 `≤ 7`（10 段达界）；归属期 `{c \| recent = some z}`：买 `≤ 5`、卖 `≤ 5`（12 段达界） |
| S3 价格单调性 | 同中枢覆盖期内确认版震荡买点实价单调（依次不降或依次不升） | **否证** | `ChanLab.Signal.OscillationBuyPriceNonDecreasing`（`_refuted`）、`ChanLab.Signal.OscillationBuyPriceNonIncreasing`（`_refuted`） | 两方向最短反例均为 6 段：`[1,0,2,1,2,0,1]`（买价 `1, 0`）与 `[2,1,2,0,2,1,2]`（买价 `0, 1`） |

---

## 2. S1：回测无前视、不重画与末切点虚单读数

### 2.1 精确陈述

对任意层深 `k : Nat` 与任意段列 `xs : List (Seg P)`，定义现行在线确认行：
- `onlineConfirmedRow k xs`：比较 `(walkRow R k xs.dropLast [] 0).dropLast` 与 `liveConfirmedRow k xs`，取较长者（等长时取后者）。
- `onlineNewBlocksAt k xs (t + 1)`：前缀长 `t + 1` 的 `rowBlocks (onlineConfirmedRow k (xs.take (t + 1)))` 相对前缀长 `t` 新增的尾部块列表。
- 触发谓词 `isS1OrderTrigger xs i c := isDownBreakBlock xs i c || isThirdDepBlock xs i c`，其中：
  - `isDownBreakBlock xs i c`：`carryClass default xs [] i c = some 0`，且首枢最大窗口 `z = window? xs seed c` 在 `c` 处被 `xs[c]` 向下脱核（`z.leavesDown lv`）；
  - `isThirdDepBlock xs i c`：首枢存在且 `z = window? xs seed c` 在 `c` 处存在向上或向下第三类离开（`departureIndex? .up xs = some _` 或 `.down`）。
- 只读前缀交易规则：`onlineOrdersAt k xs t := (onlineNewBlocksAt k xs t).filter (fun p => isS1OrderTrigger (xs.take t) p.1 p.2)`，`onlineOrderTriggeredAt k xs t := !(onlineOrdersAt k xs t).isEmpty`。

**正面陈述（已证）**：
- **(a) 前缀可观测性（无前视）**：
  1. `onlineOrdersAt_take_eq`（任意段列，无需 `Zigzag`）：若 `xs.take t = ys.take t`，则 `onlineOrdersAt k xs t = onlineOrdersAt k ys t`。
  2. `onlineOrderTriggeredAt_prices_prefixObservable`（主线 `PrefixObservable` 形式）：对任意时刻 `t` 与层深 `k`，在原始价格流 `Nat → P` 上，谓词「在前缀长 `t` 时 `onlineOrderTriggeredAt k (prices (prefix t)) t = true`」满足主线 `Chan.Defs.Limits.PrefixObservable`（只依赖流的前 `t + 1` 个端点即前 `t` 段）。另证存在累计版 `exists_onlineOrderTriggered_prices_prefixObservable`。
- **(b) 切点与块型不重画**：
  1. `onlineOrdersAt_no_repaint`（任意层深 `k`、任意 `Zigzag P` 前缀 `xs`、任意一般延长 `xs.toAltSeq.items <+: ys`）：若 `(i, c) ∈ onlineOrdersAt k xs.toAltSeq.items t`（`t ≤ xs.length`），则在 `ys` 的规范行 `walkRow R k ys [] 0` 中 `(i, c) ∈ rowBlocks (walkRow R k ys [] 0)` 且 `c ∈ walkRow R k ys [] 0`；此外，对任意历史 `past` 与块型 `cls`，若 `carryClass default (xs.take t) past i c = some cls`，则 `carryClass default ys past i c = some cls`，且 `isS1OrderTrigger ys i c = true`（向下脱核与第三类离开均保持）。
  2. `onlineOrdersAt_no_repaint_extendsLastSeg`（实盘末段未封口版）：在允许时刻 `t` 的末段继续顺向延伸（`ExtendsLastSeg`）后再任意延长至 `ys` 时，依据切点 `c`、块对 `(i, c)`、块型与触发条件仍全部保持不变。

**反面陈述（已否证）**：
- `NaiveLastCutPersists`：若改为在前缀 `xs` 上取 `walkRow R 0 xs [] 0` 的最后一个切点块 `(i, c)` 下单，即便同时满足 `isDownBreakBlock = true` 与 `isThirdDepBlock = true`，存在共端交替延长 `xs <+: ys` 使切点 `c` 从 `walkRow R 0 ys [] 0` 中彻底消失。

### 2.2 证伪做法、范围与读数

- Lean 评估入口：`formal_lab/ChanLabTools/StockTradingEval.lean`（`scanS1Exact`、`scanS1Random`），并在 3 至 5 段与各随机档前 50 条上与主线 `walkRow` / `liveConfirmedRow` 逐位对拍（`slowMis = 0`）。
- C++20 交叉镜像（仅用于 8 至 10 段全量加速，在 3 至 7 段全部 30,890 条序列上与 Lean 实现 100% 逐位一致）：用于读取 8、9、10 段全量序型空间的虚单占比。
- 随机样本范围与种子：12 至 17 段各 5,000 条（交替混合 `genRandomZigzag` 与 `genBoundedZigzag`），固定种子 `26340601`。

#### S1 证伪与虚单占比读数表

| 样本集 | 序列数 | 在线规则下单数（虚单数） | 末切点触发下单总次（虚单数 / 占比） | 仅向下脱核末切点（虚单数 / 占比） | 仅第三类离开末切点（虚单数 / 占比） | 任意末切点（虚单数 / 占比） | 含末切点虚单的触发序列占比 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 3 至 6 段全量（Lean） | 4,304 | 0（0） | 0（0 / 0.00%） | 0（0 / 0.00%） | 0（0 / 0.00%） | 0（0 / 0.00%） | 0.00% |
| 7 段全量（Lean 与 C++ 一致） | 26,586 | 0（0） | 10,787（2,388 / 22.14%） | 4,606（1,194 / 25.92%） | 9,974（2,388 / 23.94%） | 11,600（2,388 / 20.59%） | 2,388 / 8,399（28.43%） |
| 8 段全量（C++） | 219,798 | 0（0） | 121,445（38,108 / 31.38%） | 45,095（19,054 / 42.25%） | 114,592（38,108 / 33.26%） | 128,298（38,108 / 29.70%） | 38,108 / 83,014（45.91%） |
| 9 段全量（C++） | 2,018,686 | 0（0） | 1,446,519（518,802 / 35.87%） | 497,749（259,401 / 52.11%） | 1,378,738（518,802 / 37.63%） | 2,478,512（518,802 / 20.93%） | 518,802 / 913,148（56.81%） |
| 10 段全量（C++） | 20,393,790 | 0（0） | 15,783,738（6,692,066 / 42.40%） | 4,918,665（3,346,033 / 68.03%） | 15,038,080（6,692,066 / 44.50%） | 27,720,794（6,692,066 / 24.14%） | 6,692,066 / 8,909,981（75.11%） |
| 12 段随机（Lean，5000，seed `26340601`） | 5,000 | 3,161（0） | 6,460（2,779 / 43.02%） | 2,063（1,409 / 68.30%） | 6,043（2,779 / 45.99%） | 8,611（2,779 / 32.27%） | 2,779 / 3,275（84.85%） |
| 13 段随机（Lean，5000，seed `26340601`） | 5,000 | 3,286（0） | 6,786（2,825 / 41.63%） | 2,229（1,380 / 61.91%） | 6,234（2,825 / 45.32%） | 9,157（2,825 / 30.85%） | 2,825 / 3,348（84.38%） |
| 14 段随机（Lean，5000，seed `26340601`） | 5,000 | 3,582（0） | 7,449（2,995 / 40.21%） | 2,510（1,480 / 58.96%） | 6,850（2,995 / 43.72%） | 9,828（2,995 / 30.47%） | 2,942 / 3,549（82.90%） |
| 15 段随机（Lean，5000，seed `26340601`） | 5,000 | 3,782（0） | 8,059（3,101 / 38.48%） | 2,748（1,527 / 55.57%） | 7,441（3,101 / 41.67%） | 10,596（3,101 / 29.27%） | 2,926 / 3,766（77.70%） |
| 16 段随机（Lean，5000，seed `26340601`） | 5,000 | 4,061（0） | 8,726（3,352 / 38.41%） | 3,012（1,688 / 56.04%） | 8,072（3,352 / 41.53%） | 11,598（3,352 / 28.90%） | 3,017 / 3,875（77.86%） |
| 17 段随机（Lean，5000，seed `26340601`） | 5,000 | 4,563（0） | 9,739（3,867 / 39.71%） | 3,272（1,934 / 59.11%） | 9,055（3,867 / 42.71%） | 12,738（3,867 / 30.36%） | 3,301 / 4,103（80.45%） |

说明：上述统计中「末切点触发下单」按前缀增长过程中每次新增的 `walkRow` 末切点记一次；「虚单」指该下单依据切点在完整序列的 `walkRow` 中不再存在。

### 2.3 最短反例与缠论读法（S1 反面）

- 最短反例（7 段，3 至 6 段穷举确认无更短反例）：
  - 5 段前缀 `[0, 3, 2, 3, 0, 1]`，延长 2 段至 `[0, 3, 2, 3, 0, 1, 0, 1]`。
- 缠论读法：
  - 第 5 段末时，前 4 段构成中枢 `[0, 4)`（核 `[2, 3]`），第 4 段 `0 → 1` 向下脱核且向下第三类离开已在下标 3 确立，故 `walkRow` 给出末切点 `[4]`，同时满足 `isDownBreakBlock` 与 `isThirdDepBlock`。
  - 价格继续震荡两段后，后 3 段 `[4, 7)` 形成新中枢并与前枢扩张相交，触发默认九段规则的途径二升级，整个区间合并为单个升级块 `[0, 7)`，原切点 `4` 从最终规范行中彻底消失。
  - 这说明：如果在回测里拿收盘后的完整规范行去画历史切点，或者实盘时拿尚未确认的 `walkRow` 末切点抢跑下单，会出现「实盘下了单、事后复盘切点没了」或「回测避开了实盘必踩的假切点」的严重失真。

### 2.4 S1 操盘读法（对操盘意味着什么）

- **整行层面（`onlineOrderTriggeredAt_prices_prefixObservable`、`onlineOrdersAt_no_repaint`）**：在任意共端交替行情及任意层深 `k` 下，只要严格按 `onlineConfirmedRow` 产生的新增切点下单，算法在时刻 `t` 的决策只读取截至 `t` 的历史段，且一旦发出下单指令，该指令依据的切点与块型在后续一切行情演化中永不撤销或改判；据此构建的回测与实盘信号在整条切点行上逐笔一致。
- **实盘末段未封口情形（`onlineOrdersAt_no_repaint_extendsLastSeg`）**：即使当前最新一段尚未封口、价格继续顺向拉长，算法已经通过 `onlineConfirmedRow` 确认的下单切点与块型仍不会发生重画。
- **末切点抢跑的反面警示（`NaiveLastCutPersists_refuted`）**：如果不等待 `onlineConfirmedRow` 确认而直接用当前 `walkRow` 最后一个切点下单，哪怕向下脱核与第三类离开均已出现，算法也无法保证该切点不被后续扩张升级吞并；上述序型空间读数仅刻画算法结构上的可改写空间，不代表真实市场的发生概率，但它证明末切点回测在逻辑上不可信。

---

## 3. S2：区间套入场

### 3.1 精确陈述

设 `d0` 为默认九段规则 `R`、`.maxExt` 口径、起点 `0` 的第 0 层分解（`decompAtDepth0?`），第 1 层分别按 `canonicalCuts R .firstSegment` 第 1 行（块尾）与 `decompAtDepth1? .maxExt R .firstSegment 0`（第 1 层第三类买点/卖点）求值。定义第 0 层交易信号谓词 `hasLevel0TradingSignal d0 c := isPseudoThirdBuy d0 c || isPseudoThirdSell d0 c || isConfirmedOscillationBuy d0 c || isConfirmedOscillationSell d0 c`，定义第 1 层局部下标回映到底层的坐标 `level1RawMap r base cut1 := (0 :: walkRow r 0 base.items [] 0)[cut1]?.getD 0` 与收尾第 0 层块起点 `level1BlockPrevCut`。

- **弱版（已证，最弱前提）**：
  - `canonicalCuts_row1_tail_subset_row0`：对任意满足 `DeterministicRule` 与 `MinThree` 的规则 `r`、任意粗化方向策略 `dir` 与任意 `AltSeq P`（无需 `Zigzag`），`canonicalCuts` 第 1 行除首元 `0` 外的每个切点必属于第 0 层 `walkRow r 0 base.items [] 0`。
  - `level1_cut_maps_to_level0_cut` 与 `level1_thirdPoint_maps_to_level0_cut`：任意第 1 层有效切点及任意经 `decompAtDepth1?` 求值的第 1 层三买/三卖点，映射回底层后必为第 0 层切点，且其收尾第 0 层块必在 `rowBlocks (walkRow r 0 base.items [] 0)` 中。
- **强版（已否证）**：
  - `NestedL1BlockHasL0Signal`：第 1 层块尾对应的底层内部切点（`c < xs.length`）未必有第 0 层交易信号。
  - `NestedL1ThirdHasL0Signal`：第 1 层第三类买卖点对应的底层内部切点（`c < xs.length`）未必有第 0 层交易信号。
- **可判定充分条件（已证）**：
  - 充分条件 A（`ordinary_block_end_confirmedOsc`）：在 `R`、`.maxExt`、`Zigzag P` 与 `EndAtExtremes d0` 下，只要收尾于 `c` 的第 0 层块 `(prev, c)` 满足可判定条件 `carryClass default xs [] prev c = some 0`（普通脱核块），则 `c < xs.length` 且在精确底层坐标 `c` 处必触发确认版震荡买点（向下脱核）或确认版震荡卖点（向上脱核），从而 `hasLevel0TradingSignal d0 c = true`。
  - 充分条件 B（`ordinary_block_ge4_pseudoThird_next`）：在充分条件 A 之上若首枢长度不少于 4（`firstSeedFrom xs prev = some seed ∧ seed + 4 ≤ c`）且满足 `StartAtExtremes d0`，则在紧随其后的切点 `c + 1` 处必触发第 0 层类三买点（向上脱核）或类三卖点（向下脱核）。
  - 综合推论（`nested_level1_event_ordinary_has_level0_signal`）：将条件 A、B 直接特化到第 1 层块尾与第 1 层第三类买卖点。

### 3.2 证伪做法、范围与读数

- 3 至 7 段全量（Lean，30,890 条）与 12 至 14 段随机每档 5,000 条（种子 `26340602`）：第 1 层块数恒为 0（第 1 层成块至少需 4 个第 0 层块，每块至少 3 段，故至少 12 段以上且需跨核结构）。
- 15 至 24 段随机每档 5,000 条（Lean，种子 `26340602`）：共检出 81 个第 1 层块尾，其中 `notCut = 0`、`noSig = 1`（在 20 段样本中直接命中无第 0 层信号反例）、普通块 65 个中 `noOsc = 0`、长度 `≥ 4` 普通块 16 个中 `noP3Next = 0`。
- 13 至 32 段结构与随机定向搜索（C++20 交叉验证，种子 `26340699`）：

| 事件类型 | 命中总次 | 非第 0 层切点 | 无第 0 层交易信号 | 满足普通块条件 A（缺震荡信号） | 满足条件 B `seed+4 ≤ c`（`c+1` 缺类三信号） |
|---|---:|---:|---:|---:|---:|
| 第 1 层块尾（`walkRow R 1`） | 10,468 | 0 | 241 | 6,391（0） | 1,603（0） |
| 第 1 层三买 / 三卖（`decompAtDepth1?`） | 973 | 0 | 133 | 668（0） | 361（0） |

### 3.3 最短反例与缠论读法（S2 强版）

1. **第 1 层块尾无第 0 层信号反例（19 段）**：
   - 折线：`[12, 14, 12, 16, 15, 17, 6, 13, 6, 13, 7, 11, 7, 11, 7, 10, 8, 10, 6, 7]`。
   - 缠论读法：第 0 层切点行 `[3, 6, 15, 18]`，`canonicalCuts` 第 1 行为 `[0, 15]`（对应第 1 层局部切点 `3`，且 `15 < 19` 为内部切点）。收尾第 0 层块 `[6, 15)` 是一个 9 段升级块，其末段 `[8, 10]` 完全收敛在中枢核 `[7, 11]` 内部、未触及核外边缘；因此确认版震荡买卖点不触发，而离开段又尚未形成，类三买卖点亦不触发，底层 4 项交易信号全为 `false`。
2. **第 1 层第三类买点无第 0 层信号反例（内部切点 22 段；末端不限则 19 段）**：
   - 22 段内部切点反例（入库核验）：`[14, 12, 14, 10, 11, 9, 14, 13, 15, 11, 12, 11, 25, 20, 25, 20, 24, 21, 24, 21, 24, 22, 23]`。
   - 缠论读法：第 0 层切点行 `[3, 6, 9, 12, 21]`，前 4 个第 0 层块在第 1 层形成中枢与离开，第 5 个第 0 层块 `[12, 21)` 高于第 1 层中枢核并构成第 1 层三买（`isThirdBuy d1 5 = true`，底层坐标 `c = 21 < 22`）；但 `[12, 21)` 本身是第 0 层的 9 段缩幅升级块，末段落在核内，导致 `c = 21` 处第 0 层 4 项交易信号全为 `false`。若不要求 `c < xs.length`，19 段折线 `[14, 12, 14, 10, 11, 9, 14, 13, 15, 11, 12, 11, 25, 22, 23, 22, 25, 24, 25, 24]` 在末端 `c = 19` 即可触发相同现象。

### 3.4 S2 操盘读法（对操盘意味着什么）

- **结构对齐层面（整行定理 `canonicalCuts_row1_tail_subset_row0`、`level1_thirdPoint_maps_to_level0_cut`）**：对任意交替段列与任意确定性最小三段规则，第 1 层每一个块尾及每一个第 1 层第三类买卖点，在底层坐标上都必然精确落在一个第 0 层切点上，不会悬空在段内部。
- **信号缺失的边界（`NestedL1BlockHasL0Signal_refuted`、`NestedL1ThirdHasL0Signal_refuted`）**：算法并不保证大级别结构点（哪怕是第 1 层三买）落地时小级别必然同步给出买卖信号；当收尾的小级别块是 9 段缩幅升级块或途径二升级块时，价格在核内收敛结束，小级别不会发出脱核类信号。
- **可判定入场抓手（单块定理 `ordinary_block_end_confirmedOsc`、`ordinary_block_ge4_pseudoThird_next`）**：只要程序在线查验收尾的第 0 层块满足可判定条件 `carryClass = some 0`（普通脱核块），算法就对一切行情保证在精确底层切点 `c` 处必有确认版震荡信号；若该普通块首枢段数不少于 4，算法进一步保证在下一切点 `c + 1` 处必有第 0 层类三信号，可直接作为自动化区间套过滤门槛。

---

## 4. S3：一个中枢里高抛低吸最多几轮与买点价格单调性

### 4.1 精确陈述

在默认九段规则 `R` 与 `.maxExt` 中枢口径（`origin = 0`）下，区分两种精确的中枢生存期口径：
1. **覆盖生存期**（`oscBuyCountInCover d z` / `oscSellCountInCover d z`）：切点 `c ∈ [z.start + 3, z.stop]`（`z` 自身成核后至 `z.stop` 覆盖结束）中触发确认版震荡买点/卖点的次数。
2. **全部归属期**（`oscBuyCountAttributed d z` / `oscSellCountAttributed d z`）：全部切点 `c ∈ [0, d.steps.length]` 中满足 `d.recent 0 c = some z` 且触发确认版震荡买点/卖点的次数（包含 `z.stop` 之后到下一个中枢成核之前仍归属于 `z` 的切点）。

**次数紧上界（全部已证并附内核可达性判例）**：
- 一般局部规律（任意规则、任意层深、任意 `Decomposition P`，无需 `Zigzag`）：
  - `confirmedOscBuy_sell_disjoint`：同一切点不能同时为确认版震荡买点与卖点。
  - `confirmedOscBuy_no_adjacent` / `confirmedOscSell_no_adjacent`：相邻两切点 `c` 与 `c + 1` 不能同时为确认版震荡买点（或同时为卖点），因为 `d.steps[c]` 方向不能同时向上又向下。
- 覆盖生存期紧上界（`Zigzag P`、`R`、`.maxExt`）：
  - `carry_maxExt_oscBuyCountInCover_le_four`：`oscBuyCountInCover d z ≤ 4`；
  - `carry_maxExt_oscSellCountInCover_le_four`：`oscSellCountInCover d z ≤ 4`；
  - `carry_maxExt_oscTotalCountInCover_le_seven`：`oscBuyCountInCover d z + oscSellCountInCover d z ≤ 7`；
  - 可达性判例：`carry_maxExt_oscBuyCountInCover_four_attained`（10 段 `[1,0,1,0,1,0,1,0,1,0,1]`，于切点 `3, 5, 7, 9` 精确取 4 次买点）与 `carry_maxExt_oscSellCountInCover_four_attained`（10 段 `[0,1,0,1,0,1,0,1,0,1,0]`，精确取 4 次卖点）。
- 全部归属期紧上界（`Zigzag P`、`R`、`.maxExt`）：
  - 先证 `carry_maxExt_exists_next_center_within_one`：在 `Zigzag` 上由「每 4 段必成核」，凡 `z.stop + 4 ≤ xs.length` 必在账本中存在后继中枢 `z'` 满足 `z'.start ≤ z.stop + 1`，从而 `d.recent 0 c = some z` 的切点全部落在 `[z.start + 3, z.stop + 3]`（至多 10 个切点）。
  - `carry_maxExt_oscBuyCountAttributed_le_five`：`oscBuyCountAttributed d z ≤ 5`；
  - `carry_maxExt_oscSellCountAttributed_le_five`：`oscSellCountAttributed d z ≤ 5`；
  - 可达性判例：`carry_maxExt_oscBuyCountAttributed_five_attained`（12 段 `[1,0,1,0,1,0,1,0,1,0,1,0,1]`，于切点 `3, 5, 7, 9, 11` 精确取 5 次买点）与 `carry_maxExt_oscSellCountAttributed_five_attained`（12 段 `[0,1,0,1,0,1,0,1,0,1,0,1,0]`，精确取 5 次卖点）。

**买点价格单调性（已否证）**：
- `OscillationBuyPriceNonDecreasing`（同中枢覆盖期内确认版震荡买点实价依次不低于前一个）：否证。
- `OscillationBuyPriceNonIncreasing`（同中枢覆盖期内确认版震荡买点实价依次不高于前一个）：否证。

### 4.2 证伪做法、范围与读数

- 全量穷举：3 至 7 段（Lean `scanS3Exact`）与 3 至 10 段（C++20 交叉验证，10 段共 20,393,790 条序列、30,374,298 个中枢）。
- 随机样本：12 至 17 段各 5,000 条（Lean `scanS3Random`，固定种子 `26340603`）。

#### S3 证伪读数表

| 样本集 | 序列数 | 检出中枢数 | 覆盖期最大买 / 卖 / 合计 | 归属期最大买 / 卖 / 合计 | 买价不降违例数 | 买价不升违例数 |
|---|---:|---:|---|---|---:|---:|
| 3 至 5 段全量（Lean） | 550 | 538 | 1 / 1 / 2 | 1 / 1 / 2 | 0 | 0 |
| 6 段全量（Lean） | 3,754 | 4,050 | 2 / 2 / 3 | 2 / 2 / 3 | 645 | 195 |
| 7 段全量（Lean） | 26,586 | 30,906 | 2 / 2 / 4 | 2 / 2 / 4 | 9,595 | 3,477 |
| 8 段全量（C++） | 219,798 | 280,296 | 3 / 3 / 5 | 3 / 3 / 5 | 109,590 | 45,356 |
| 9 段全量（C++） | 2,018,686 | 2,796,954 | 3 / 3 / 6 | 3 / 3 / 6 | 1,244,084 | 557,388 |
| 10 段全量（C++） | 20,393,790 | 30,374,298 | **4 / 4 / 7** | 4 / 4 / 7 | 14,193,934 | 6,839,586 |
| 12 段随机（Lean，5000，seed `26340603`） | 5,000 | 8,708 | 4 / 4 / 7 | **5 / 5 / 9** | 1,929 | 895 |
| 13 至 17 段随机（Lean，每档 5000，seed `26340603`） | 25,000 | 53,618 | 4 / 4 / 7 | 5 / 5 / 9 | 12,188 | 5,978 |

### 4.3 最短反例与缠论读法（S3 买点价格单调性）

两项反例均在 **6 段** 处达到理论最短（3 至 5 段内单中枢至多出现 1 个确认版震荡买点，不可能形成两买点比较）：
1. **依次不降反例（6 段）**：`[1, 0, 2, 1, 2, 0, 1]`。中枢 `z = [0, 6)` 核 `[1, 2]`，切点 `3` 确认版震荡买点实价为 `1`，切点 `5` 再次触发确认版震荡买点实价跌至 `0 < 1`（价格创中枢震荡新低，但仍落在核下沿以内并被下段拉回）。
2. **依次不升反例（6 段）**：`[2, 1, 2, 0, 2, 1, 2]`。中枢 `z = [0, 6)` 核 `[1, 2]`，切点 `3` 确认版震荡买点实价为 `0`，切点 `5` 确认版震荡买点实价抬升至 `1 > 0`（二次回踩低点抬高）。

### 4.4 S3 操盘读法（对操盘意味着什么）

- **单中枢生存期上界（单中枢整期定理 `carry_maxExt_oscBuyCountInCover_le_four` 与 `carry_maxExt_oscBuyCountAttributed_le_five`）**：在默认九段规则与 `.maxExt` 口径下，算法对任意共端交替行情保证，一个中枢在自身覆盖期内最多产生 4 次确认版震荡买点与 4 次确认版震荡卖点（合计数不超过 7 次）；即便把离开后至新中枢成核前的归属过渡期计入，单边也严格不超过 5 次，满九段即升级截断，不存在无限次高抛低吸的网格循环。
- **买点价格非单调（`OscillationBuyPriceNonDecreasing_refuted`、`OscillationBuyPriceNonIncreasing_refuted`）**：算法只保证每次确认版震荡买点发生在向下段结束后切点且价格处于中枢核下沿及以下区域，并不保证后续买点价格必然高于或低于前一次买点；正股分批低吸策略不能假设「越买越高」或「越买越低」，必须独立管理单笔成本与止损。

---

## 5. 自查与公理核验记录

全部自查均在提交 `42267ead23d2e547f84e73fa40dd7bdc8479981e` 后于 OrbStack 工作目录顺序执行：

| 检查项 | 命令 | 退出码 | 关键输出 |
|---|---|---:|---|
| 研究库与工具构建 | `cd formal_lab && LEAN_NUM_THREADS=4 MATHLIB_NO_CACHE_ON_UPDATE=1 lake build --wfail ChanLab ChanLabTools` | `0` | `Build completed successfully (2240 jobs).` |
| 台账与门禁核验 | `python3 -I formal_lab/tools/lab.py admit --check` | `0` | `LAB GREEN OK 762` |
| 分支预检 | `git cat-file blob HEAD:.github/workflows/formal-math.yml > /dev/null && python3 -I formal_math/verification/precheck/precheck.py "$PWD" 71b85f9ff3cfeaf26ff053a489f1ba4845c034c3 42267ead23d2e547f84e73fa40dd7bdc8479981e lab/conj3-stock` | `0` | `PRECHECK GREEN OK 42267ead23d2e547f84e73fa40dd7bdc8479981e role=-` |
| 主线零重编核验 | `cd formal_math && LEAN_NUM_THREADS=4 MATHLIB_NO_CACHE_ON_UPDATE=1 lake build --wfail` | `0` | `Build completed successfully (4004 jobs).`（零重编） |
| 公理核验 | 对全部 71 条新入账条目（66 条已证定理 + 5 条 `_refuted` 否定定理）逐一运行 `#print axioms` | `0` | 全部 71 条仅依赖 `propext`、`Classical.choice`、`Quot.sound` 的子集，无 `sorryAx` 或 `Lean.ofReduceBool` |

---

## 6. 观察

1. **S3 两种中枢生存期口径的精确差别**：中枢 `z` 在 `z.stop` 之后到下一个中枢 `z'` 成核（`z'.start + 3`）之前的至多 3 个切点上，`d.recent 0 c` 仍返回 `some z`。因此在覆盖生存期 `[z.start + 3, z.stop]` 下紧上界是 `4`（10 段达界），而在全归属期 `{c | d.recent 0 c = some z}` 下紧上界是 `5`（12 段达界）。将两个口径都严格证明并各自给出内核可达性判例，可避免后续策略代码误把归属期第 5 次信号当成异常。
2. **S2 强版区间套反例的结构统一性**：无论针对第 1 层块尾还是第 1 层第三类买卖点，所有无第 0 层信号的反例都来自同一根源，即收尾第 0 层块为升级块（九段封顶或途径二）且末段未脱核。反过来，一旦检查可判定条件 `carryClass default xs [] prev c = some 0`，普通脱核块的几何结构直接锁定精确切点 `c` 的确认版震荡信号以及（当 `seed + 4 ≤ c` 时）`c + 1` 的类三信号。
3. **S1 末切点虚单的高占比来源**：在默认九段规则下，一旦出现 4 段及以上前枢的向下脱核普通块，只要后续 2 段形成扩张相交即可触发途径二升级并吞并切点，因此 `walkRow` 末切点在 8 至 10 段全量上即出现 31.38% 至 42.40% 的虚单率；而 `onlineConfirmedRow` 通过与 `liveConfirmedRow` 取较长者，既保留了无滞后的已确认块，又彻底消除了全部虚单。
4. **研究库门禁细节**：`ChanLab/Refuted/` 要求文件内只出现 `X : Prop` 与 `X_refuted : ¬ X`，辅助反例折线应作为 `let` 绑定内联在 `_refuted` 证明体内，避免触发 `REFUTED_SHAPE`。
