# #2634 猜想第二批甲：结构止损位与信号失效研究报告

## 1. 元信息与环境状态

- 任务分支：`lab/conj2-stop`（已推送至 `origin`，未开 PR，未改动任何 issue/PR）
- 基线 SHA：`6fd8e944a2048893c5fcc6058b3117702352b7b1`（`origin/main`）
- 分支头 SHA：`a1f3b033051d835c4ccebb15cc7a3ab2154a6eb4`
- 台账主题：`Tower`，`source`：`#2634 猜想第二批`
- 台账条目数：基线 477 条，本次新增 50 条（46 条已证定理，4 条内核已否证命题），合 527 条（`LAB GREEN OK 527`）
- 新增文件：
  - `formal_lab/ChanLab/Proved/Tower/ThirdDeparturePersist.lean`
  - `formal_lab/ChanLab/Proved/Tower/RewriteJumpBounds.lean`
  - `formal_lab/ChanLab/Proved/Tower/StructuralStopLoss.lean`
  - `formal_lab/ChanLab/Proved/Tower/AdjacentCenterRelPos.lean`
  - `formal_lab/ChanLab/Proved/Tower/StopLossCases.lean`
  - `formal_lab/ChanLab/Refuted/Tower/StopLossWeakGG.lean`
  - `formal_lab/ChanLab/Refuted/Tower/CoreReturnInvalidatesThirdBuy.lean`
  - `formal_lab/ChanLab/Refuted/Tower/AdjacentSettledNoExpansion.lean`
  - `formal_lab/ChanLab/Refuted/Tower/RewriteJumpLeNine.lean`
  - `formal_lab/ChanLabTools/TowerStopLoss.lean`（读数入口，不入台账）
  - 仅追加排序行：`formal_lab/ledger.jsonl`（50 行新增，0 行删改）

### 启动前磁盘余量（`df -h` 摘要）

- macOS 根卷 `/dev/disk3s5`（`/System/Volumes/Data`）：容量 926Gi，已用 825Gi，可用 56Gi（94%）
- macOS 外置卷 `/dev/disk7s1`（`/Volumes/AgentStorage`）：容量 931Gi，已用 911Gi，可用 21Gi（98%）
- OrbStack 原生卷 `/dev/vdb1`（`/`）：容量 112G，已用 59G，可用 54G（53%）
- 金源依赖 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`：大小 7.3G，在 OrbStack `/var/tmp/fm-pre-2634-conj2-stop/packages` 建立独占副本，未改动金源且 Mathlib 零重编。

## 2. 结论总览

记 `R := carryNineRule CarryNineParams.default`，首块尾指 `(ChanLab.Tower.walkRow R k xs past i).head?`，前枢最大窗口 `zMax = Center.window? xs seed j`，核为 `[ZD, ZG] = [zMax.core.lo, zMax.core.hi]`，教义波动区间 `zMax.zZone.hull = [DD, GG]`。

| 编号 | 猜想 | 结论 | 核心定理或已否证条目 | 精确关键参数 |
| :--- | :--- | :--- | :--- | :--- |
| 1 | 结构保护价位 | 证出（`≥ GG` 否证） | `structural_stop_up_head`、`structural_stop_down_head`、`structural_stop_up_head_anyBlock`、`structural_stop_up_head_bounded_ten_zigzag`、`zigzag_structural_stop_up_endpoints`；锐度否证 `StopLossGeGG` | 保护价位且最紧价位：`GG = zMax.zZone.hull.hi`（向上严格大于 `>`，向下严格小于 `DD`），自脱核回试段 `j`（不含离开段 `j-1`）起算，至多保护 `[j, j+10)` |
| 2 | 跌回中枢即三买失败 | 原陈述否证；修正版证出 | 原陈述否证 `CoreReturnInvalidatesThirdBuy`；修正定理 `core_return_post_center_rewrites_up_zigzag`、`core_return_post_center_rewrites_down_zigzag`、`core_return_immediate_rewrites_up_zigzag` | 3 至 8 段全量无反例，9 段出现绝对最短反例 `[1, 0, 1, 0, 5, 4, 5, 2, 3, 1]`（且永久终局） |
| 3 | 三买三卖不撤销 | 证出 | `firstShapeIndex?_prefix`、`thirdAt_prefix`、`departureIndex?_prefix_eq`、`destroyed_prefix`、`firstBlock_zMax_departure_persist`、`zigzag_firstBlock_zMax_departure_persist` | 确立后（`some k` / `true`）无需额外长度前提即保持；全等保持（含 `none`/`false`）精确前提 `z.stop + 1 < xs.length` |
| 4 | 切点定下后相邻中枢只有三种关系 | 原陈述否证；修正版证出 | 原陈述否证 `AdjacentSettledNoExpansion`；修正定理 `adjacent_ord_ge4_no_expansion`、`zigzag_adjacent_ord_ge4_separated`、`zigzag_adjacent_ord_ge4_separated_or` | 理论最短终局两块长度 16 段即出现反例 `[0, 1, 0, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]`；修正前提（4 至 8 段脱核普通块 + `blockExtWithin 9`）下 `Zigzag` 上仅出现 `separatedUp`/`separatedDown` |
| 5 | 失效后切点最远挪多远 | 证出（`D = 9` 否证） | `rewrite_head_jump_le_ten_zigzag`、`walkRow_idx_rewrite_jump_le_ten_zigzag`、`walkRow_idx_jump_le_ten_zigzag`；锐度否证 `RewriteJumpLeNine` | 精确最小上界 `D = 10`（单步与整行版同为 10），14 段最小见证 `delayNineWitness14` 实现 `4 -> 14` |

## 3. 证伪做法、范围与对拍

1. **Lean 原生工具核验（`ChanLabTools.TowerStopLoss`）**：
   - 全量稠密共端交替序型枚举：3 段（22 条）、4 段（102 条）、5 段（562 条）、6 段（3,618 条）、7 段（26,586 条），合计 30,890 条。
   - 固定种子随机抽样（`seed = 263420261209`，`genRandomZigzag`）：12、13、14、15、16、17 段各 3,000 条（共 18,000 条），另加 20、22、25 段各 3,000 条（共 9,000 条）用于统计猜想 4 终局相邻块对分布。
2. **4 进程 Python 高速全量与前件穷举（先与 Lean 逐位对拍）**：
   - 在 7 段全量 26,586 条上与 `ChanLabTools.TowerStopLoss.runExact` 逐位核对，全部 13 项计数完全一致（0 误差）。
   - 8 段全量：219,798 条（0.33 秒）。
   - 9 段全量：2,018,686 条（2.61 秒）。
   - 10 段前件过滤穷举：在深度 5（前 4 段完成）剪去首块为 0 起 3 段脱核块（由 `leading_short3_stable_zigzag` 已证永不改写且无第三类离开，不满足猜想 1、2、5 前件）的分支，实访 19,327,800 条（31.25 秒）。

### 综合证伪读数表（猜想 1、2、3、5）

| 范围 | 样本量 | C1 向上前件 | `>GG` 失败 | `>=GG` 失败 | `>ZG` 失败（含 `(ZG,GG]` 改写） | 跳回试段 `p[j+2:]>GG` 失败 | C1 向下 `DD` 失败 | C2 原前件/失败 | C2 修正 2A 前件/失败 | C2 修正 2B 前件/失败 | C3 核验/失败 | C5 改写次数 / 最大跳距 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 至 5 段全量（Lean） | 686 | 0 | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| 6 段全量（Lean） | 3,618 | 142 | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0 / 0 | 0 / 0 | 284 / 0 | 0 / 0 |
| 7 段全量（Lean 与 Python 对拍一致） | 26,586 | 3,556 | 0 | 158 | 924 | 112 | 0 | 776 / 0 | 1,464 / 0 | 2,388 / 0 | 7,112 / 0 | 4,776 / 3 |
| 8 段全量（Python） | 219,798 | 47,761 | 0 | 909 | 12,896 | 796 | 0 | 13,952 / 0 | 25,408 / 0 | 38,304 / 0 | 已含于 Lean 规则同源 | 76,608 / 4 |
| 9 段全量（Python） | 2,018,686 | 605,151 | 0 | 9,781 | 145,233 | 9,409 | 0 | 221,098 / 672 | 343,360 / 0 | 528,913 / 0 | 同上 | 1,057,826 / 5 |
| 10 段前件过滤（Python） | 19,327,800 | 7,511,090 | 0 | 64,060 | 1,518,899 | 58,279 | 0 | 3,177,649 / 10,856 | 4,468,592 / 0 | 6,805,803 / 0 | 同上 | 13,611,606 / 6 |
| 12 段随机 x3000（Lean） | 3,000 | 2,293 | 0 | 135 | 908 | 284 | 0 | 690 / 59 | 466 / 0 | 1,665 / 0 | 4,256 / 0 | 3,121 (行 3,476) / 7 |
| 13 段随机 x3000（Lean） | 3,000 | 2,454 | 0 | 76 | 723 | 197 | 0 | 862 / 132 | 480 / 0 | 1,558 / 0 | 4,927 / 0 | 3,277 (行 3,662) / 8 |
| 14 段随机 x3000（Lean） | 3,000 | 2,460 | 0 | 90 | 709 | 191 | 0 | 902 / 195 | 430 / 0 | 1,563 / 0 | 5,026 / 0 | 3,246 (行 3,843) / 10 |
| 15 段随机 x3000（Lean） | 3,000 | 2,562 | 0 | 98 | 695 | 222 | 0 | 1,041 / 255 | 488 / 0 | 1,590 / 0 | 5,254 / 0 | 3,309 (行 4,042) / 8 |
| 16 段随机 x3000（Lean） | 3,000 | 2,957 | 0 | 86 | 713 | 188 | 0 | 1,157 / 332 | 456 / 0 | 1,634 / 0 | 5,764 / 0 | 3,275 (行 4,486) / 8 |
| 17 段随机 x3000（Lean） | 3,000 | 3,068 | 0 | 47 | 625 | 191 | 0 | 1,477 / 600 | 474 / 0 | 1,647 / 0 | 6,213 / 0 | 3,315 (行 4,977) / 10 |

## 4. 五条猜想逐条详述

### 猜想 1：结构保护价位

- **精确陈述与最弱单一价位条件**：
  - 一般段列（无需 `Zigzag`），任意起点 `i`、层深 `k`、既往表 `past`：若 `xs <+: ys`，`(walkRow R k xs past i).head? = some j`，`firstSeedFrom xs i = some seed`，`Center.window? xs seed j = some zMax`，且从下标 `j`（即离开段 `j-1` 之后的脱核回试段，排除离开段自身）起的所有段满足 `zMax.zZone.hull.hi < s.range.lo`（向上保护）或 `s.range.hi < zMax.zZone.hull.lo`（向下对偶保护），则 `(walkRow R k ys past i).head? = some j`。
  - 统一块型覆盖：对途径二升级块与九段封顶块，原前缀上已确认冻结，无需价位前提（`structural_stop_up_head_anyBlock`）。
  - `Zigzag` 强化：仅需保护 `[j, j + 10)` 内的至多 10 段（`structural_stop_up_head_bounded_ten_zigzag`）；向上脱核时，条件等价于从段 `j` 的终点 `p_{j+1}` 起所有端点严格高于 `GG`（`zigzag_structural_stop_up_endpoints`）。
- **锐度与最紧价位证明**：
  - 允许等号（`≥ GG`）即失效：7 段最短反例 `stopLossTouchGG7 = [1, 0, 2, 0, 3, 2, 3, 2]`（`ZD = 0, ZG = 1, GG = 2`，离开后全部端点 `[2, 3, 2]` 均 `> ZG` 且 `≥ GG`，仅触及 `GG = 2`，首块尾由 `4` 改写为 `7`），内核否证 `StopLossGeGG`。
  - 前枢较短窗口 `GG` 不够紧：9 段见证 `stopLossShortWindowGG9 = [1, 0, 1, 0, 3, 0, 4, 3, 4, 3]`，`window? 0 3` 的 `GG_3 = 1 < zMax(0..6)` 的 `GG_6 = 3`，离开后全部端点严格高于 `GG_3 = 1` 仅触及 `GG_6 = 3`，首块尾由 `6` 改写为 `9`。
  - 跳过回试段终点不够：7 段见证 `stopLossSkipBackSeg7 = [1, 0, 2, 0, 3, 2, 4, 3]`，仅回试段终点 `p_5 = 2 = GG`，其后 `p_6 = 4, p_7 = 3` 全严格高于 `GG`，首块尾仍由 `4` 改写为 `7`。
  - 综上，前枢最大窗口教义波动上沿 `GG = zMax.zZone.hull.hi`（严格大于，含回试段 `j`、排除离开段 `j-1`）是唯一最紧的单一保护价位。
- **对操盘意味着什么**：
  - 算法保证：只要三买回试段及其后 10 段内所有价格端点都严格守在前枢最大窗口波动上沿 `GG` 之上（连触碰 `GG` 都不发生），前一段走势块的切点就不会因为两枢扩张被向后吞并。
  - 若价格仅仅守住中枢核上沿 `ZG` 但触及或跌破了 `GG`，算法就不保证原切点不变；反过来，离开段本身的高低点不参与这条守位约束。

### 猜想 2：跌回中枢即三买失败

- **结论**：原陈述**否证**（`CoreReturnInvalidatesThirdBuy_refuted`）；给出两条精确修正定理并**证出**。
- **最短反例与缠论读法**：
  - 3 至 8 段全量 250,666 条无任何反例；9 段全量 2,018,686 条首次出现 672 例反例。
  - 绝对最短反例 `coreReturnNoFail9 = [1, 0, 1, 0, 5, 4, 5, 2, 3, 1]`（5 段前缀 `coreReturnNoFail5 = [1, 0, 1, 0, 5, 4]`）：前枢 `0..4` 核 `[0, 1]`、`GG = 1`，向上三买确立于 `k = 3`（回试段下标 `4`）。延长至 9 段后，第 9 段终点 `p_9 = 1 ∈ [0, 1]` 明确落入前枢核内，但后枢 `4..7`（核 `[4, 5]`，`DD = 2 > GG = 1`）已在第 8 段 `[2, 3]` 向下脱核停延，触发 `isSettledOrdinary = true` 永久锁定首块尾 `4`。此后无论怎样继续延长，首块尾恒为 `4`。
  - 缠论读法：三买之后先在高位独立走出并结束了下一个同级别波动分离中枢，随后才发生大幅反杀跌回原中枢核内。这属于后续走势的转折，不再把前后两座已完成分离的中枢合并为更大级别中枢，因此前块切点不被改写。
  - 另一类 9 段短反例（如 `[1, 0, 1, 0, 3, 2, 5, 4, 5, 0]`）：第 9 段暴跌至 `0` 穿回核内，但该段与后枢首段方向相反、不计入后枢 `zSegs`，在当下第 9 段完成时刻后枢的教义波动区间尚未拉回，需等下一同向段才可能确立扩张。
- **修正形式（已证）**：
  - 后枢延伸期触及 `GG` 必然改写（`core_return_post_center_rewrites_up_zigzag` 与向下对偶 `core_return_post_center_rewrites_down_zigzag`）：在 `Zigzag` 上，前块是 4 至 8 段向上脱核普通块，若首个后枢 `n = firstSeedFrom ys j` 在不超过 9 段的延伸窗口 `Center.window? ys n m = some next` 中存在一条 Z 段低点 `≤ GG`（特别地，跌回 `[ZD, ZG]`），且合并区间满足 `blockExtWithin 9 (ys.extract i m) = true`，则首块尾必然不再是 `j`。
  - 紧接回撤跌回核内必然改写（`core_return_immediate_rewrites_up_zigzag`）：在同一 4 至 8 段前块前提下，只要 `j + 3 ≤ ys.length`、紧接回撤段 `ys[j + 2]` 的低点 `≤ ZG` 且 `blockExtWithin 9 (ys.extract i (j + 3)) = true`，则 `j, j + 1, j + 2` 自动成核并扩张，首块尾必然不再是 `j`。
- **与猜想 1 的对比（价位从 `ZG` 放宽到 `GG` 之间的延长）**：
  - 改写看的是教义外缘 `GG` 而非核上沿 `ZG`。在 7 段全量中，离开后全程严格高于 `ZG`（从未跌回核内）却因触及或落入 `(ZG, GG]` 而改写的延长达 924 例（占向上前件 26.0%）；在 12 至 17 段随机样本中，此类「未跌回核却触发改写」的延长达 625 至 908 例/每 3,000 条，最短 7 段即由 `stopLossTouchGG7` 见证。
  - 反过来，在 14 至 17 段已终局样本（`j + 10 ≤ len`）中，跌回核 `[ZD, ZG]` 却仍保持首块尾不变的比例随长度增长显著上升（14 段 27/237，17 段 184/945），主因是后枢先停延锁定或 9 段封顶块本已确认，另有少量被 `blockExtWithin 9` 拦截。
- **对操盘意味着什么**：
  - 算法不保证「只要后续价格跌回原中枢核内，原切点就会失效」；如果价格先在上方完成了一个分离的次级别中枢并停延，后面再跌回原核内，前块切点依然不会变。
  - 真正让算法必然改写前块切点的情形，是三买后的首个后续中枢仍在 9 段延伸期内（尤其是紧接的那一笔回撤 `ys[j+2]`）就打到 `GG` 或核内，且不触发块内 10 段同核延伸界拦截。

### 猜想 3：三买三卖不撤销

- **精确陈述与前提（全部对一般段列 `List (Seg P)` 成立，无需 `Zigzag`）**：
  - 不撤销（无额外长度前提）：`thirdShapeAt_prefix_true`、`firstShapeIndex?_prefix`、`thirdAt_prefix`、`destroyed_prefix`（连同已有 `departureIndex?_prefix`）证明，对固定中枢窗口 `z`，只要在 `xs` 上已确立（`true` 或 `some k`），在一切延长 `ys ⊒ xs` 上原值不变。
  - 全等保持（含 `none`/`false`）：`firstShapeIndex?_prefix_eq`、`thirdAt_prefix_eq`、`departureIndex?_prefix_eq` 证明，当长度满足 `z.stop + 1 < xs.length` 时，两候选位置 `z.stop - 1` 与 `z.stop` 及其回试段均已落入 `xs`，`ys` 与 `xs` 上结果逐位全等。
  - 首块 `zMax` 版本：`firstBlock_zMax_departure_persist`（一般段列）与 `zigzag_firstBlock_zMax_departure_persist`（`Zigzag`）证明，`xs` 上首块前枢 `zMax = Center.window? xs seed j` 在 `j` 处脱核后，延长 `ys` 上 `firstSeedFrom ys i = some seed`、`Center.window? ys seed j = some zMax`、`extRun ys seed = j - seed` 全部不变，离开下标保持不变（在 `Zigzag` 且 `seed + 4 ≤ j` 下唯一等于 `j - 1`）。
- **对操盘意味着什么**：
  - 算法保证：针对同一个已经脱核定型的前枢窗口 `zMax`，一旦其第三类买点或卖点事件在已完成的段上确立，后续任何新段都不会撤销这个离开事件，也不会改变该中枢的最大延伸窗口与离开位置。
  - 需要注意区分「中枢层面的三买事件不撤销」与「走势块切点可能被后枢扩张合并」：前者永不撤销，后者在满足扩张条件时仍会把前后两枢合并进一个升级块。

### 猜想 4：切点定下后相邻中枢只有三种关系

- **结论**：原陈述**否证**（`AdjacentSettledNoExpansion_refuted`）；精确修正版**证出**（一般段列三分类 `adjacent_ord_ge4_no_expansion`，`Zigzag` 二分类加强 `zigzag_adjacent_ord_ge4_separated`）。
- **窗口选取口径**：
  - 按 `carryNineRule` 实际审视的窗口，前块末枢取：普通块与九段封顶块取主窗口 `Center.window? ys s1 j1`，途径二升级块取其后枢窗口 `Center.window? ys n1 j1`。
  - 后块首枢取两种口径同步检验：块内最大延伸窗口 `Center.window? ys s2 (s2 + min(extRun, j2 - s2, 9))`（下表 `relMax`）与首个 3 段成核窗口 `Center.window? ys s2 (s2 + 3)`（下表 `relSeed`）。
- **最短反例与三类扩张来源**：
  - 理论最短终局相邻两块长度为 16 段（因 `j1 ≥ 3`、`j2 ≥ 6` 且 `j2 + 10 ≤ len`）。16 段绝对最短反例 `adjacentSettledExp16 = [0, 1, 0, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]` 规范行为 `[3, 6, 15]`，前两块均满足 `c + 10 ≤ 16`，前块 `0..3` 与后块 `3..6` 的 `relPos = .expansionUp`。
  - 终局相邻两块仍出现 `expansionUp`/`expansionDown` 的三类结构成因：
    1. 前块为 3 段脱核普通块（`ord_3`）：无第三类离开（`DepartureAuto` 已证），不触发途径二，且因前枢长度为奇数 3，由奇偶律（`SettledParity`）后块首枢必与其扩张相交（100% 出现扩张）。
    2. 前块本身为升级块（九段封顶 `up_nine` 或途径二 `up_p2`）：规则不对已升级块再与后块做二次途径二合并。
    3. 前块为 4 至 8 段脱核普通块（`ord_4..8`）但被 `blockExtWithin 9` 拦截：如 22 段内核见证 `adjacentOrd8Blocked22`（规范行 `[8, 11, 21]`，前块 `0..8` 为 8 段普通块，因 `extRun 1 = 10 > 9` 使 `blockExtWithin 9` 为假而未合并，`relPos = .expansionDown`）。

### 猜想 4 终局相邻块对五种 `RelPos` 读数表（Lean 随机抽样各 3,000 条，种子 `263420261209`）

| 序列长度 | 终局相邻对数 | `separatedUp` | `separatedDown` | `expansionUp` | `expansionDown` | `coresOverlap` | `ord_4..8` 分布 `[sepU, sepD, expU, expD, cov]` | `ord_4..8` 且 `blockExtWithin 9` 核验/失败 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- | ---: |
| 16 段（`relMax`） | 31 | 0 (0.0%) | 0 (0.0%) | 16 (51.6%) | 15 (48.4%) | 0 (0.0%) | `[0, 0, 0, 0, 0]` | 0 / 0 |
| 17 段（`relMax`） | 71 | 0 (0.0%) | 1 (1.4%) | 37 (52.1%) | 33 (46.5%) | 0 (0.0%) | `[0, 1, 0, 0, 0]` | 1 / 0 |
| 20 段（`relMax`） | 173 | 10 (5.8%) | 6 (3.5%) | 65 (37.6%) | 79 (45.7%) | 13 (7.5%) | `[10, 6, 0, 0, 0]` | 16 / 0 |
| 22 段（`relMax`） | 534 | 19 (3.6%) | 20 (3.7%) | 181 (33.9%) | 189 (35.4%) | 95 (17.8%) | `[19, 20, 0, 3, 0]` | 39 / 0 |
| 25 段（`relMax`） | 1,069 | 56 (5.2%) | 58 (5.4%) | 316 (29.6%) | 347 (32.5%) | 238 (22.3%) | `[56, 58, 4, 8, 0]` | 106 / 0 |
| 25 段（`relSeed`） | 1,069 | 58 (5.4%) | 62 (5.8%) | 314 (29.4%) | 343 (32.1%) | 238 (22.3%) | 同上口径一致 | 同上 |

在 25 段 1,069 对中按前块类型拆分：
- `ord_3`（437 对）：`[0, 0, 212, 225, 0]`（100% 扩张）
- `ord_4..8`（126 对）：`[56, 58, 4, 8, 0]`（0% 核重叠；12 对扩张全被 `blockExtWithin 9` 拦截，其余 106 对 100% 严格分离）
- `up_nine`（184 对）：`[0, 0, 38, 47, 99]`（53.8% 核重叠，46.2% 扩张）
- `up_p2`（268 对）：`[0, 0, 62, 67, 139]`（51.9% 核重叠，48.1% 扩张）
- 注：其余 54 对为 `blockLastCenter?` 落入含前导段九段升级块边界（`j1 = s1 + 9` 且满足特定分派），与核心结论一致。

- **`coresOverlap` 样例与缠论读法**：
  - 20 段内核样例 `adjacentSettledCoresOverlap20 = [1, 0, 2, 0, 3, 2, 3, 2, 3, 2, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5]`，规范行 `[7, 10, 19]`，前两块尾 `7` 与 `10` 均满足 `c + 10 ≤ 20`。前块 `0..7` 是途径二升级块，其末枢 `4..7` 核为 `[2, 3]`；后块首枢 `7..10` 核同为 `[2, 3]`，`relPos = .coresOverlap`。
  - 全部实测中 `coresOverlap` 只在前块是升级块（`up_nine` 或 `up_p2`）时出现，在 4 至 8 段普通块后为 0（由 `SettledParity` 已证核必分离）。缠论读法：升级块按 `afterNine` 重启记账，不要求在截断点脱核；后续走势若仍围绕原核价位震荡，就形成核重叠但归属下一块的新中枢，不再继续吸收进前一个已封口的升级块。
- **对操盘意味着什么**：
  - 不能只看到规范行切出两个相邻终局块，就直接假定两块之间是趋势分离，更不能把任意两块的相对位置直接读成上涨或下跌趋势，因为 3 段脱核块、升级块与 10 段延伸拦截都会留下扩张或核重叠相邻块。
  - 只有当前块明确是 4 至 8 段脱核普通块且合并窗口不触发 `blockExtWithin 9` 拦截时，算法才保证它与后块首枢严格为 `separatedUp`（向上脱核）或 `separatedDown`（向下脱核），可直接读出本级别的严格分离方向。

### 猜想 5：失效后切点最远挪多远

- **精确陈述与证明**：
  - 在 `Zigzag` 上，对任意起点 `i`、层深 `k`、既往切点表 `past` 与前缀延长 `xs <+: ys`：
  - 单步首块尾版（`rewrite_head_jump_le_ten_zigzag`）：若首块尾由 `j` 改写为 `j' ≠ j`，则 `j < j'` 且 `j' - j ≤ 10`。
  - 整行强版（`walkRow_idx_rewrite_jump_le_ten_zigzag` 与推论 `walkRow_idx_jump_le_ten_zigzag`）：规范行中任一下标 `idx` 若发生改写（`r1[idx]? = some j` 且 `r2[idx]? ≠ some j`），则 `idx` 必为短序列行的最后一个切点（由非末块冻结定理），且长序列同一位置必存在新切点 `j'` 满足 `j < j'` 与 `j' - j ≤ 10`。
  - 精确性：`D = 9` 被 14 段最小见证 `delayNineWitness14`（13 段前缀首块尾 `4`，延长至 14 段改写为 `14`，`14 - 4 = 10`）内核否证（`RewriteJumpLeNine_refuted`）。精确最小常数 `D = 10`。
- **对操盘意味着什么**：
  - 算法保证：在共端交替段列上，已划出的规范行里只有最后一个切点可能失效改写，且一旦改写只会向后推移，最多推移 10 段（后枢起点最多晚 1 段、后枢窗口最多 9 段），不会把历史结构无限向后重排。

## 5. 自查命令与退出码

以下全部命令均在 OrbStack 独占工作区 `/var/tmp/fm-pre-2634-conj2-stop/repo` 下执行（`LEAN_NUM_THREADS=4`）：

1. `cd formal_lab && lake build --wfail ChanLab ChanLabTools`
   - 退出码：`0`（`Build completed successfully (1990 jobs).`）
2. `python3 -I formal_lab/tools/lab.py admit --check`
   - 退出码：`0`（`LAB GREEN OK 527`）
3. `cd formal_math && lake build --wfail`
   - 退出码：`0`（`Replayed Chan.Smoke`，`Build completed successfully (3996 jobs).`，零重编）
4. `python3 -I formal_math/verification/precheck/precheck.py "$PWD" 6fd8e944a2048893c5fcc6058b3117702352b7b1 a1f3b033051d835c4ccebb15cc7a3ab2154a6eb4 lab/conj2-stop`
   - 退出码：`0`（`PRECHECK GREEN OK a1f3b033051d835c4ccebb15cc7a3ab2154a6eb4 role=-`）
5. `cd formal_lab && lake env lean /var/tmp/fm-pre-2634-conj2-stop/check_axioms.lean`
   - 退出码：`0`（全部 50 条新入账定理仅依赖 `propext`、`Classical.choice`、`Quot.sound` 的子集，无自定义公理或 `sorryAx`）
6. `git --no-pager diff --numstat formal_lab/ledger.jsonl`（提交前核对）
   - 退出码：`0`（`50 0 formal_lab/ledger.jsonl`，只新增行、按字典序插入）

## 6. 观察

1. **教义外缘 `zZone` 与方向过滤的微妙后果**：在 9 段全量搜索中发现了一类非停延却暂不改写的猜想 2 反例（如 `[1, 0, 1, 0, 3, 2, 5, 4, 5, 0]`）：第 9 段虽大幅击穿前枢核与 `DD`，但因与后枢首段方向相反而不进入后枢 `zSegs`，当下不改变后枢 `zZone.hull`，要等到下一同向段才会把低点带入 `zZone`。这一现象完全由主线 `Center.zSegs` 定义决定。
2. **九段封顶升级块与 4 至 8 段普通块的界限**：在首轮测试 `ChanLabTools.TowerStopLoss` 时，未过滤 `j < seed + 9` 会把九段封顶升级块（`j = seed + 9`，已确认冻结）混入猜想 2 修正条件前件；加上 `j < seed + 9` 后，从 3 至 10 段穷举（逾 2,150 万条）到 12 至 17 段随机样本，修正 2A 与 2B 全部 0 失败，与 Lean 证明前提严丝合缝。
3. **猜想 4 窗口口径一致性**：在 16 至 22 段随机样本上，后块首枢取块内最大窗口（`relMax`）与取首个 3 段成核窗口（`relSeed`）五类计数逐项相同；直到 25 段 1,069 对中才出现极少数（6 对，0.56%）因后枢第 4 段及以后继续延伸才拉回产生扩张，从而由 `separated` 转为 `expansion`。
