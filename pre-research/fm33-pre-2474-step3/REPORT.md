# 票 #2474 第三步：分字段判例表、第 71 与 79 课调和定理、已确认段实际区间（`fm33-pre-2474-step3`）

## 一、结论汇总

本步工作目录为 `/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step3/`，未修改 `Chan/Defs`（27 份文件 sha256 清单摘要与主干固定提交 `d30836a667445adfa75ea4193db4a38af032f03f` 及第一步逐字节一致：`094bf22a1225867e1d0938bf6e706bf8e24a5f017b917f13d610341ff7182bd7`），未修改既有候选定义。全部 7 份新增 Lean 文件经 `./run.sh lake build --wfail --no-ansi` 零警告零错误通过，全部 87 条新增公开定理经 `#print axioms` 核验仅依赖 `{propext, Classical.choice, Quot.sound}` 子集（零 `sorry`、零 `native_decide`、零新增公理）。

三项任务核心结论如下：

1. **A 项（分字段判例表）**：
   - 将 26 组判例拆为 12 组原图输入与 14 组派生输入，将每行期望拆为甲级（原文直接断言，共 28 个原子字段）、乙级（原文加给定笔列推出）与丙级（接口约定），并按审计第三节将候选 1、5、6、8、8b 在第 79 课五组上的输出统一修正为准确措辞「零条已确认段加一条开放尾段」。
   - **只计甲级字段且只用原图输入（满 12 格 / 28 原子字段）**：候选 1 现行主线 `7/12`（`11/28`）、候选 2 纯分型 `8/12`（`18/28`，按审计 R4 口径 `79-下图` 记为可观测甲级相合）、候选 3 首笔并入 `9/12`（`21/28`）、候选 4 M4b `10/12`（`22/28`）、候选 5 只认新极值 `7/12`（`11/28`）、候选 6 第 81 课变体 `9/12`（`17/28`）、**候选 7 组合候选 `12/12`（`28/28`）**、候选 8 旧教义含 G-4 `6/12`（`14/28`，其中 3 格来自第 79 课原始首笔开窗、3 格来自生产 `closed_by_c`）、候选 8b 旧教义无 G-4 `9/12`（`17/28`，第 81 课原图 6 格全合，仅第 79 课 3 格不合）。
   - **加上乙级字段与 14 组派生输入后的变化**：原图 12 组补入乙级字段不改变任何候选的相合格数；加上 14 组派生输入后，全部 26 格甲+乙级得分为 C1 `19/26`、C2 `20/26`、C3 `23/26`、C4 `24/26`、C5 `19/26`、C6 `21/26`、C7 `26/26`、C8 `12/26`、C8b `21/26`。
2. **B 项（第 71 课与第 79 课调和定理）**：
   - 定义不含任何包含处理的直白谓词 `Rule71`（逐句对应 `071:30` 与 `071:32`），证明其在原始笔列上与现行主线第一种情况判据（`segmentBreak .main`）及旧教义 §7.1 第 4 条单点状态机（`oldCase1Single`）皆双向充要等价（有并列也等价）。
   - **待检验双向命题的裁定：不加限定的全称双向命题不成立**，存在两类精确障碍与理论绝对最短反例：
     1. 障碍一（并列破坏逆向）：`Rule71` 放行起点与转折点 P 价位并列的突破笔，组合候选严格分型要求 `p.start ≠ P`。理论最短反例为 6 笔 `v_tie_6 = [0,1,0,2,1,2,0]`（0 次并入）；另给 8 笔带 1 次首笔并入的并列反例 `v_absorb_tie_8 = [0,2,1,4,0,3,2,4,1]`。
     2. 障碍二（计入 M4b 第二步确认笔并入 `sweep` 破坏正向）：`reduceB` 中的 `sweep` 把确认笔与后续内包笔合并，抹平已发生的突破，即使完全无并列也让约化笔列上 `Rule71 = false`。理论最短反例为 8 笔 `v_sweep_8 = [0,2,1,5,2,4,0,3,2]`（另有严格不触边版 `v_sweep_strict_8`）。
   - **成立范围（全称证明）**：将约化限定为首笔包含约化（组合候选的 `Absorb.reduce` 与纯前向不偷看确认结果的 `cutForward` 在确认时逐位相同）：正向无条件成立（允许并列与任意多次首笔并入）；加无并列前提（`noTie`）双向充要成立；若在 `Rule71` 中补入排除并列起点（`rule71AfterNoTie`），则对任意并列、任意多次首笔并入双向无条件充要成立。
   - **第 79 课五组输入与反方向调和**：内核定理证完五组输入在顶点 3 均满足「原始笔列 `Rule71 = false`、首笔约化笔列 `Rule71 = true`」；且 `079:60` 至 `079:64` 原文逐句排除了「按原始首笔 34 开窗也能满足第 79 课」的反方向读法。
3. **C 项（已确认段的实际区间）**：
   - 另立定义 `FM33.ComboHull`（未改 `Combo.lean` 与 `Chan/Defs`），证明其切点与终结类型与组合候选逐点相同（`traceHull_rows_eq_combo`、`traceHull_cuts_eq_combo`），且每段 `actualRange` 与 `toSeg?` 均精确等于所覆盖原始笔的最小低点与最大高点（`traceHull_bounds`、`traceHull_actualRange_extrema`、`traceHull_toSeg_extrema`）。
   - 26 组判例全部经 `decide +kernel` 核完（`ComboHullCases.lean`），与审计 R8 表逐行完全一致：组合候选共 23 条已确认段，其中 4 条（`79-上图`、`79-下图改`、`79-上图去并列甲`、`79-上图去并列乙` 各自的第二段 `3→8N`）约化区间不等于实际区间（均丢失实际高点），0 条起点非实际极值。
   - 分析了接入主干 `Segment.toSeg` 与 `standardizeSegment`（`Chan/Defs/Base/Segment.lean:188-198`）及下游 `Segment.penSpan`、`parseSegments`、`segmentBase` 的两种方案与具体变动范围（不动 `Chan/Defs`）：`segmentBase` 之上的中枢、级别、信号、动力学层仅消费 `AltSeq P` 中的 `Seg P`，均无需改签名。
   - **价格 0 至 5、至多 10 笔枚举与一般下界定理**：双向共 `3,523,034` 条忠实笔链、`749,072` 条已确认段中，约化区间不等于实际区间的已确认段为 **`0 / 749,072`（`0.0000%`）**（对照：开放尾段中为 `105,216 / 3,320,990 = 3.1682%`，最短见 8 笔）。进一步在 Lean 中证明一般下界定理 `traceHull_confirmed_eq_reduced_of_le_ten`：**对任意线性序价位 `P` 与任意至多 10 笔的笔列，所有已确认段的实际区间恒等于约化区间**（理论最短必为 11 笔：3 笔前段加含并入的 5 笔中段加 3 笔确认尾）。补充枚举 11 笔（价位 0 至 5，双向共 `8,854,588` 条链、`2,535,308` 条已确认段）得 **`1,464 / 2,535,308`（`0.0577%`）**（`732` 上行 + `732` 下行，全为 `.noGap`），给出两条 11 笔最短内核见证，分别展示 `cutAt` 首笔并入失极值（UP `v = [0,1,0,4,0,3,2,3,1,4,2,5]`）与 `sweep` 确认笔并入失极值（DN `v = [2,1,2,0,3,2,5,2,4,1,2,0]`）。

## 二、A 项：分字段判例表、两张汇总表与字段出处表

### 2.1 输入分类与字段出处等级定义

按独立审计 R2 至 R4 与第三节的要求，将第一步的 26 组判例输入拆为两类，并将每行期望拆为甲、乙、丙三级字段：

1. **输入分类**：
   - **原图输入（12 组）**：第 79 课 3 组（`79-上图`、`79-下图`、`79-下图改`，分别对应 `079:56` 两图与 `079:64` 后半原文直接讨论的改图）、第 81 课 6 组（`81-1a`、`81-1d`、`81-1g`、`81-2a`、`81-2d`、`81-2g`，均保持原图可见末笔 `9 > 3` 且对应 `081:20` 原文直接讨论的 `5=7`、`5<7`、`5>7` 三种关系）、`078:52` 最小规则例（1 组）、`067:28` 无缺口标准顶底分型例（`067:28-上`、`067:28-下`，2 组）。
   - **派生输入（14 组）**：第 79 课 2 组局部去并列变体（`79-上图去并列甲`、`79-上图去并列乙`）、第 81 课 12 组末笔压力测试变体（`81-1b/1c/1e/1f/1h/1i` 与 `81-2b/2c/2e/2f/2h/2i`，将末笔改为平于 3 或不过 3）。
2. **字段出处等级**：
   - **甲级（原文直接断言）**：原文直接写出的段数、第一界位置、首个破坏属于第一种还是第二种、`079:62` 上图第二界 8 与第一种破坏、`079:64` 下图「该图属于未完成的图」等。所有引文均取自固定提交 `d30836a667445adfa75ea4193db4a38af032f03f` 的 `docs/chanlun/text/blog/`，已核对行号、逐字文本、正文界前、无行首注与无行内注（`067:28` 仅取句末娇注之前）。
   - **乙级（由原文加给定笔列推出）**：例如 `79-下图` 由 `079:64`「可以认为线段二延伸到了10」推出的第二段终点 10、`79-下图改` 由三段结论加给定笔列推出的第二界 8 与次段第一种破坏、`81-1g/2g` 三段时由给定笔列加 `067:28` 推出的第二界 6 与次段第一种破坏、`067:28-上/下` 给定 6 笔推出的总段数 2，以及 14 组派生输入由原文条件外推的对应字段。
   - **丙级（模型或输出接口约定）**：完整端点三元组 `List (Nat × Nat × Option SegTermKind)`、末段统一附带开放尾段与 `none`（`O`）标记、有限前缀终止位置（如 11、9、6）等。
3. **准确措辞核正（按审计第三节）**：第一步报告将候选 1、5、6、8、8b 在第 79 课五组上的输出 `[(0, 11, none)]` 简称为「得一段」，现改为准确表述「零条已确认段加一条开放尾段」，已由内核定理 `FM33.Table2474.Fields.lesson79_zero_confirmed_one_open` 固定。

### 2.2 汇总表一：只计甲级字段且只用原图输入（12 组原图输入，共 28 个甲级原子字段）

以下各列得分均直接引用第一步 234 条内核定理，经 `NEW4/ChanTest/Table2474Fields.lean` 中的内核定理 `score_orig_c1` 至 `score_orig_c8b` 认证。注：在 `79-下图` 一格上，按审计 R4 口径，候选 2 输出 `[(0, 3, some .noGap), (3, 10, none)]` 在可观测甲级字段上均合（记为相合，不再按机理重复扣分；其不含并入机理的缺陷已由其在 `79-上图` 与 `79-下图改` 的不合体现）。

| 候选 | 原图甲级相合格数（满 12） | 原图甲级原子字段通过数（满 28） | 相合的原图格 | 不合的原图格与归因 |
|---|---:|---:|---|---|
| 1 现行主线 | 7 / 12 | 11 / 28 | 81-1a, 81-1d, 81-2a, 81-2d, 078:52, 067:28-上, 067:28-下 | 79-上图, 79-下图, 79-下图改（均输出零条已确认段加一条开放尾段，与 079:60,62,64 不合，与 071:32 原始首笔字面相容）；81-1g, 81-2g（均零条已确认段加一条开放尾段，先查新极值作废） |
| 2 纯分型 | 8 / 12 | 18 / 28 | 79-下图, 81-1a, 81-1d, 81-2a, 81-2d, 078:52, 067:28-上, 067:28-下 | 79-上图, 79-下图改（均得 2 段 `0→3N, 3→10O`，第二段不在 8 切）；81-1g, 81-2g（零条已确认段加一条开放尾段） |
| 3 首笔并入（M4a） | 9 / 12 | 21 / 28 | 79-上图, 79-下图改, 81-1a, 81-1d, 81-2a, 81-2d, 078:52, 067:28-上, 067:28-下 | 79-下图（切成 3 段 `0→3N, 3→8N, 8→11O`，违 079:64 未完成）；81-1g, 81-2g（零条已确认段加一条开放尾段） |
| 4 首笔与确认笔并入（M4b） | 10 / 12 | 22 / 28 | 79-上图, 79-下图, 79-下图改, 81-1a, 81-1d, 81-2a, 81-2d, 078:52, 067:28-上, 067:28-下 | 81-1g, 81-2g（均零条已确认段加一条开放尾段，先查新极值作废） |
| 5 只认新极值臂 | 7 / 12 | 11 / 28 | 同候选 1 | 同候选 1（5 格不合） |
| 6 第 81 课观察器变体 | 9 / 12 | 17 / 28 | 81-1a, 81-1d, 81-1g, 81-2a, 81-2d, 81-2g, 078:52, 067:28-上, 067:28-下 | 79-上图, 79-下图, 79-下图改（均输出零条已确认段加一条开放尾段） |
| 7 组合候选 | 12 / 12 | 28 / 28 | 全部 12 组原图输入 | 无（0 格不合） |
| 8 旧教义（含 G-4 `strict`） | 6 / 12 | 14 / 28 | 81-1a, 81-1d, 81-1g, 078:52, 067:28-上, 067:28-下 | 两类分计：79-上图, 79-下图, 79-下图改（3 格，均零条已确认段加一条开放尾段，与 079:60,62,64 不合，与 071:32 原始首笔字面相容）；81-2a, 81-2d（2 格，错切为 3 段 `0→3N, 3→6N, 6→9O`）与 81-2g（1 格，段数 3 与第一界 3 均合，但首个破坏类型错判为第一种 `.noGap` 而非第二种 `.secondFractal`，违 081:24；此 3 格均来自生产实现 `closed_by_c`，非教义 §7.1 第 4 条字面） |
| 8b 旧教义（无 G-4 对照臂） | 9 / 12 | 17 / 28 | 81-1a, 81-1d, 81-1g, 81-2a, 81-2d, 81-2g, 078:52, 067:28-上, 067:28-下 | 79-上图, 79-下图, 79-下图改（3 格，均零条已确认段加一条开放尾段；第 81 课原图 6 格全合） |

### 2.3 汇总表二：加上乙级字段与派生输入之后的变化（由 12 格扩至 26 格）

以下变化均由内核定理 `score_orig_c1` 至 `score_orig_c8b` 与 `score_all26_c1` 至 `score_all26_c8b` 认证。仅在原图 12 组内补上乙级字段时，全部九个候选的相合与不合格集合完全不变；全部分数增量均来自新增的 14 组派生输入（2 组第 79 课去并列、12 组第 81 课末笔变体）。

| 候选 | 原图甲级（12 格） | 原图甲+乙级（12 格） | 派生 14 格（甲+乙级） | 全部 26 格（甲+乙级） | 加上乙级与派生后的具体变化 |
|---|---:|---:|---:|---:|---|
| 1 现行主线 | 7 / 12 | 7 / 12 | 12 / 14 | 19 / 26 | 2 组 79 去并列不合（仍为零条已确认段加一条开放尾段）；12 组 81 末笔变体全合（因 `h/i` 末笔不越过 3） |
| 2 纯分型 | 8 / 12 | 8 / 12 | 12 / 14 | 20 / 26 | 2 组 79 去并列不合（仍 2 段）；12 组 81 末笔变体全合 |
| 3 首笔并入（M4a） | 9 / 12 | 9 / 12 | 14 / 14 | 23 / 26 | 14 组派生全合（2 组 79 去并列与 12 组 81 末笔变体均合） |
| 4 首笔与确认笔并入（M4b） | 10 / 12 | 10 / 12 | 14 / 14 | 24 / 26 | 14 组派生全合；与组合候选的分歧全部集中在原图 `81-1g` 与 `81-2g` |
| 5 只认新极值臂 | 7 / 12 | 7 / 12 | 12 / 14 | 19 / 26 | 同候选 1 |
| 6 第 81 课观察器变体 | 9 / 12 | 9 / 12 | 12 / 14 | 21 / 26 | 2 组 79 去并列不合；12 组 81 末笔变体全合 |
| 7 组合候选 | 12 / 12 | 12 / 12 | 14 / 14 | 26 / 26 | 原图 12 格与派生 14 格全合，无不合格 |
| 8 旧教义（含 G-4 `strict`） | 6 / 12 | 6 / 12 | 6 / 14 | 12 / 26 | 2 组 79 去并列不合；图一 6 组末笔变体全合；图二 6 组末笔变体全不合（`2b/2c/2e/2f` 错切 3 段，`2h/2i` 段数与第一界均合但首个破坏类型错判第一种） |
| 8b 旧教义（无 G-4 对照臂） | 9 / 12 | 9 / 12 | 12 / 14 | 21 / 26 | 2 组 79 去并列不合；12 组 81 末笔变体全合 |

### 2.4 26 组判例的字段出处分级表（甲级、乙级、丙级与内核定理指针）

全部 26 行的单元格结果均直接引用第一步 `NEW4/ChanTest/Table2474{Lesson79,Lesson81Fig1,Lesson81Fig2,Core}.lean` 的 234 条内核定理，新增字段投影与首个破坏类型核对见 `NEW4/ChanTest/Table2474Fields.lean`。

| 判例行 | 输入类别 | 甲级字段（原文行号、归属与逐字引文） | 乙级字段（原文加给定笔列的推导） | 丙级字段（模型或输出接口约定） | 引用内核定理 |
|---|---|---|---|---|---|
| `79-上图` | 原图 | 段数=3，第一界=3，首破坏=第一种（`.noGap`），第二界=8，次破坏=第一种（`.noGap`）。作者正文 `079:60`「由于34都有第一种类型的笔突破，所以后面的特征序列就很清楚了，34、56、78，其中前两者可以进行包含关系处理，因此可以合并为36，所以78显然和12、36构成底分型……上面的分析，对两个图都是成立的，因此，两者都至少有两个线段。」作者正文 `079:62`「对于上图，显然89属于第一种情况的笔破坏，后面也延伸出特征序列分型，所以左图的第二线段也被破坏了，所以就是三线段。」 | 首段起于 0（由 `079:58` 作者正文「前提是这两个的前面都没有其他走势了」加输入起点 0 推出） | 完整三元组 `[(0,3,N),(3,8,N),(8,11,O)]` 中的末段终点 11 与开放标记 `O` | `cell_79_upper_c1..c8b`；`lesson79_zero_confirmed_one_open` |
| `79-下图` | 原图 | 至少两段且第二段未完成（已确认段数=1、总段数=2、第二段开放），第一界=3，首破坏=第一种（`.noGap`）。作者正文 `079:60`（同上）；作者正文 `079:64` 前半「下图，由于9-10是78的包含关系，所以可以认为线段二延伸到了10，而后面的10-11，只有一笔，因此必须再看两笔才知道是否满足第一种类型后继续延伸出特征序列分型的基本线段破坏要求，所以该图属于未完成的图。」 | 第二段开放延伸终点为 10（由 `079:64`「可以认为线段二延伸到了10」加本接口取最长奇数笔开放段推出，不吞入末笔 10-11） | 精确元组 `[(0,3,N),(3,10,O)]`（含开放尾段编码与 `none` 标记） | `cell_79_lower_c1..c8b`；`lesson79_zero_confirmed_one_open` |
| `79-下图改` | 原图（原文直接讨论反事实改图） | 段数=3，第一界=3，首破坏=第一种（`.noGap`）。作者正文 `079:60`（前半图形与下图相同）；作者正文 `079:64` 后半「如果9跌破7，而10的位置不变，那么就显然是三线段了。」 | 第二界=8，次破坏=第一种（`.noGap`）。推导：由 `079:60` 得 34、56 合为 36（`[2,7]`），新向上段特征序列为 `67=[5,7]`、`89=[4,9]`、`10-11=[1,8]`，前两元素重叠于 `[5,7]` 无缺口且构成顶分型高点在顶点 8（价 9），据 `067:28` 推得第二界 8、类型为第一种 | 完整三元组 `[(0,3,N),(3,8,N),(8,11,O)]` 中的末段终点 11 与 `O` 标记 | `cell_79_lower_mod_c1..c8b`；`lesson79_zero_confirmed_one_open` |
| `79-上图去并列甲`、`79-上图去并列乙`（2 行） | 派生（局部去并列） | 无独立原图断言（承袭 `079:60,62` 上图规则） | 保持与 `79-上图` 相同的包含与突破次序，外推段数=3、第一界=3（第一种）、第二界=8（第一种） | 完整三元组 `[(0,3,N),(3,8,N),(8,11,O)]` 与微调后具体价格 | `cell_79_upper_nt1_c1..c8b`；`cell_79_upper_nt2_c1..c8b` |
| `81-1a`、`81-1d`、`81-2a`、`81-2d`（4 行） | 原图（1a/2a 原图行高 `5=7`；1d/2d 正文讨论 `5<7`，均保持原图末笔 `9>3`） | 段数=1 且无已确认切分（零条已确认段加一条开放尾段）。网友回帖提出 `081:20`「如果５＝７或者５低于７，都是一段，如果５高于７，都是３段」，作者正文 `081:22`「发现已经有人把正确答案完整写出，所以必须给一朵大红花」与 `081:24`「这两种情况，都属于线段破坏的第二种情况，所以必须考虑高点下来走势的特征序列，而且必须考虑包含关系，所以上面这位网友的回答才是完整的」明确赞同（注：一段时无已确认终结，不强标 `F`） | 给定笔列中高点 3 后第二特征序列含包含合并后未成分型即被末笔 9 创新高作废，全列归为同一段 | 完整元组 `[(0,9,O)]` 的终点 9 与开放标记 `O` | `cell_81_1a/1d/2a/2d_c1..c8b` |
| `81-1g`、`81-2g`（2 行） | 原图（正文讨论 `5>7`，保持原图末笔 `9>3`） | 段数=3，第一界=3（高点），首个破坏类型=第二种（`.secondFractal`）。网友回帖 `081:20`「如果５高于７，都是３段」（作者 `081:22,24` 明确赞同）；作者正文 `081:24`「这两种情况，都属于线段破坏的第二种情况，所以必须考虑高点下来走势的特征序列，而且必须考虑包含关系」 | 第二界=6，次破坏=第一种（`.noGap`）。推导：高点 3 下行至 6 为向下段，其特征序列为 `45`（图一 `[6,8]`、图二 `[5,7]`）、`67`（图一 `[5,7]`、图二 `[3,6]`）、`89`（图一 `[6,10]`、图二 `[5,9]`），前两元素有重叠无缺口且在顶点 6 成底分型，按 `067:28` 推得第二界 6、第一种破坏 | 完整三元组 `[(0,3,F),(3,6,N),(6,9,O)]` 中的末段终点 9 与 `O` 标记 | `cell_81_1g/2g_c1..c8b`；`lesson81_first_break_kind_check` |
| `81-1b/1c/1e/1f`、`81-2b/2c/2e/2f`（8 行） | 派生（末笔平 3 或不过 3 变体） | 无原文逐例断言（原文未讨论末笔修改） | 保持同样缺口与 `5=7` 或 `5<7` 第二序列不成底分型结构，按 `081:20,24` 外推为 1 段（零条已确认段加一条开放尾段） | 完整元组 `[(0,9,O)]` 与修改后末笔及顶点 3 的构造值 | `cell_81_1b..1f_c1..c8b`；`cell_81_2b..2f_c1..c8b` |
| `81-1h/1i`、`81-2h/2i`（4 行） | 派生（末笔平 3 或不过 3 变体） | 无原文逐例断言（原文未讨论末笔修改） | 保持同样缺口与 `5>7` 第二序列底分型结构，按 `081:20,24` 与 `067:28` 外推为 3 段、第一界=3（第二种）、第二界=6（第一种） | 完整三元组 `[(0,3,F),(3,6,N),(6,9,O)]` 与修改后末笔构造值 | `cell_81_1h/1i/2h/2i_c1..c8b`；`lesson81_first_break_kind_check` |
| `078:52` | 原图（正文规则最小实例） | 段数=1 且无已确认切分（A、B、C 合一段）。作者正文 `078:52`「对于线段破坏的第二种情况，例如线段B对线段A是第二种情况，而线段C没有形成第二特征序列的分型又直接新高或新低了，这时候，不能认为这是三个线段，线段A、B、C加起来只能算是一个线段。」 | 9 笔上涨镜像中 12 与 34 有缺口，第二序列 `45=[5,6]` 与 `67=[3,7]` 包含合并后配 `89=[5,8]` 仍不足三元素，末笔创新高 8>7，无确认分界 | 完整元组 `[(0,9,O)]`、具体价位与上涨镜像选择 | `cell_78_52_c1..c8b` |
| `067:28-上`、`067:28-下`（2 行） | 原图（正文标准顶底分型实例） | 前段已确认结束（已确认段数 ≥ 1），第一界=3，首个破坏类型=第一种（`.noGap`）。作者正文 `067:28`（仅取句末娇注之前）「特征序列的顶分型中，第一和第二元素间不存在特征序列的缺口，那么该线段在该顶分型的高点处结束，该高点是该线段的终点；特征序列的底分型中，第一和第二元素间不存在特征序列的缺口，那么该线段在该底分型的低点处结束，该低点是该线段的终点；」 | 给定 6 笔输入余下三笔（顶点 3 至 6）尚未构成新的三笔破坏，故总段数=2（1 条已确认段加 1 条开放段） | 完整元组 `[(0,3,N),(3,6,O)]` 的开放末段终点 6、标记 `O` 与具体价位 | `cell_67_28_up_c1..c8b`；`cell_67_28_down_c1..c8b` |

## 三、B 项：第 71 课与第 79 课的调和定理

源码位置：`NEW4/ChanExplore/Reconcile7179.lean`（定义与一般定理）、`NEW4/ChanTest/Reconcile7179Witnesses.lean`（第 79 课五组输入与反例内核见证）。

### 3.1 直白谓词 `Rule71` 与原文 `071:30`、`071:32` 逐句对应表

`Rule71 (d : Dir) (pens : List (Pen P)) (pivot : Nat) : Bool := rule71After d (pens.drop pivot)` 不含任何特征序列包含处理或并入。其定义逐句对应固定提交 `docs/chanlun/text/blog/071-第71课.md`（正文界 46，第 30、32 行均为作者正文、无注）：

| 原文行号与逐字引文 | 谓词中的对应代码（`Reconcile7179.lean`） | 说明 |
|---|---|---|
| `071:30`「从转折点开始，如果第一笔就破坏了前线段，进而该笔延伸出三笔来」 | `rule71After` 匹配 `f :: s :: t :: rest`，检查 `f.dir ≠ d ∧ s.dir = d ∧ t.dir ≠ d`，不足三笔返回 `false` | 转折点后取第一笔 `f`（与原段反向）、第二笔 `s`（与原段同向）、第三笔 `t`（与第一笔同向）；入口门（前段末特征与 `f` 无缺口）独立置于 `Case1Gate` |
| `071:32`「2、最终，先破第一笔的开始位置，这样，旧线段只被一笔破坏，接着就延续原来的方向，那么，显然旧线段依然延续，新线段没有出现。」（在第三笔前发生） | `if advances d startPos s.stop.pivot.extreme then false else if advances d startPos t.stop.pivot.extreme then false` | 若第二笔 `s`（或第三笔 `t`）已先严格越过第一笔起点 `startPos`（转折点 P），旧段延续，返回 `false`；价位相等（并列）不算严格破 |
| `071:30`「其中第三笔破点第一笔的结束位置，那么，新的线段一定形成，前线段一定结束。」 | `else if advances d.flip endPos t.stop.pivot.extreme then true` | 第三笔 `t` 严格越过第一笔终点 `endPos`（向上段中向下破底，向下段中向上破顶），直接返回 `true` |
| `071:32`「这种情况还有更复杂一点的情况，就是第三笔完全在第一笔的范围内」 | `else if f.range.contains t.range then firstBreak d startPos endPos rest else false` | 第三笔 `t` 的闭区间完全落在第一笔 `f` 的闭区间内时，进入后续逐笔扫描 `firstBreak`（注：在交替共端且满足方向几何的笔链上，未破起点与终点即自动蕴含 `f.range.contains t.range`，见私引理 `third_contained_when_unbroken`） |
| `071:32`「这种情况，无非两种最后的结果：1、最终还是先破了第一笔的结束位置，这时候，新的线段显然成立，旧线段还是被破坏了；2、最终，先破第一笔的开始位置……旧线段依然延续，新线段没有出现。」 | `firstBreak` 顺次扫描 `rest`：先查 `advances d startPos price` 返回 `false`，再查 `p.dir ≠ d && advances d.flip endPos price` 返回 `true`，耗尽列表仍未分胜负返回 `false` | 逐笔判定先严格破终点还是先严格破起点，不改写第一笔区间 |

### 3.2 `Rule71` 直接作用在原始笔列上与现行主线、旧教义 §7.1 第 4 条的关系

1. **与现行主线第一种情况判据：完全等价（充要条件，有并列也等价）**。
   - 定理 `rule71After_iff_observeBreak_noGap` 与 `rule71_iff_segmentBreak_main_noGap` 证明：在第一种情况入口门（`Case1Gate`）、交替共端（`IsChain follows`）与单向方向几何（`geometry d`）下，`Rule71 d pens pivot = true` 当且仅当 `segmentBreak .main d (pens.take pivot) (pens.drop pivot) = some .noGap`。
   - 特别说明：该等价不依赖无并列假设（`noTie`），因为现行主线 `observeBreak` 第 130 行显式放行 `p.start.pivot.extreme = tip`，从而 `RawMain.T1` 已将其化为 `scanMain`，与 `Rule71` 完全一致。
2. **与旧教义 §7.1 第 4 条单点判据：完全等价（充要条件，有并列也等价）**。
   - 定理 `rule71After_iff_oldCase1Single` 证明：针对任一无缺口峰候选 `(a, b)`（`isPeak d a b = true`、`hasGapAB d a b = false`），在交替共端与方向几何下，`rule71After d (f :: s :: t :: rest) = true` 当且仅当旧教义第一特征序列状态机 `oldCase1Single`（复用 `OldDoctrine.appendFeature` 与 `OldDoctrine.caseOneConfirms`，含 R1、Tie1 与 R2 窗成员保留规则）在该候选处确认。证明的关键不变量 `appendFeature_preserves_killed` 表明：一旦某顺向笔严格越过 P，其后紧接的反向笔必使 `std[2]` 成为更高/更低元素，此后无论是否发生 R3 合并，`b` 永不复活。
   - 整段轨迹层面的说明：上述等价针对指定转折点 P 的第一种情况单点判据；在整段轨迹 `OldDoctrine.trace` 与 `segmentTrace .main` 之间仍可产生分歧，但其根源不在第一种情况单点判据本身，而在于前段标准特征序列的合并策略不同、有缺口时的 §4 G-4 `closedByC` 与第二种情况同笔顺序、以及 §7.1 第 8 条的未决第二种封段规则。

### 3.3 核心命题的裁定（证明与否定，含精确前提与两个理论最短反例）

对 B 项待检验命题：

> 在第一种情况（转折点前后两元素无缺口）下，组合候选在转折点 P 确认分界，当且仅当：把 P 之后的笔按组合候选的并入规则约化之后，约化笔列中有某根与首笔同向的笔严格越过约化首笔的终点，且在此之前原方向的价格没有严格越过 P。

**总裁定：不加限定的全称双向命题不成立（在「有并列」或「计入 M4b 第二步确认笔并入 `sweep`」时均存在理论最短内核反例）；在限定为「首笔包含约化（即 `071:42` 转折点后、确认笔之前的包含处理）」时，正向无条件成立，无并列时双向充要成立，且在 `Rule71` 中补入纯分型非并列条件（`p.start ≠ P`）后对任意并列、任意多次首笔并入均双向充要成立。**

各分支定理与反例逐一列明：

1. **首笔并入下的无条件正向成立（有并列、有多次并入皆成立）**。
   - 定理 `combo_noGap_implies_rule71_reduced`（依赖 `fracIdx_some_implies_rule71_reduced`）证明：在第一种情况入口门、共端链与方向几何下，只要组合候选 `breakPure81` 确认 `.noGap`，则组合候选的首笔约化 `Absorb.reduce` 与纯前向、不偷看确认结果的首笔包含约化 `cutForward` 必存在且逐位相同（定理 `cutForward_eq_reduce_of_fracIdx`），记为处方 `c`，并且 `rule71After d (c.apply xs) = true`。不仅如此，该确认甚至总在约化笔列的第三笔即直接触发 `071:30`（含中间存在并列跳过段 `mid'` 时，第三笔本身已严格破约化首笔终点）。
   - 内核见证 `witness_multi_absorb_and_tie_real`（12 笔真实 K 线解析链 `[0, 2, 1, 5, 0, 4, 1, 3, 2, 5, 1, 4, 1]`，2 次首笔并入 `extra = 4` 且后续夹带并列笔 `5→1`）验证：原始笔列上 `Rule71 = false`，首笔约化后 `Rule71 = true`、`rule71AfterNoTie = true`，与组合候选确认一致。
2. **首笔并入且无并列时的双向充要成立（有任意多次并入皆成立）**。
   - 定理 `combo_noGap_iff_rule71_reduce_noTie`（`Absorb.reduce` 版）与 `combo_noGap_iff_rule71_cutForward_noTie`（纯前向 `cutForward` 版，完全不预先调用 `fracIdx`）证明：在 `noTie d tip (s :: t :: rest)`（转折点后不存在起点与 P 价位相等的反向笔）下，组合候选在 P 确认第一种情况，当且仅当首笔约化笔列上 `Rule71` 成立。
3. **障碍一（有并列时逆向不成立，最短反例 6 笔，理论最短）**。
   - 原因：`Rule71` 只要求原方向价格不严格越过 P（允许 `p.start = P`），故起点与 P 并列而止价严格破约化首笔终点的反向笔会让 `Rule71` 返回 `true`；而组合候选使用 `067:20` 标准特征序列的严格顶/底分型，高点（或低点）相等的两元素触发包含合并而非分型右翼，因此要求 `p.start ≠ P` 而拒绝确认。
   - **最短反例（6 笔，0 次并入）**：顶点序列 `v_tie_6 = [0, 1, 0, 2, 1, 2, 0]`，首笔向上，转折点 `pivot = 3`（价 2）。前段特征 `[0,1]` 与首笔 `2→1` 重合于 1 无缺口，第三笔 `2→0` 起点与转折点 2 并列并跌破 1。`Rule71` 在原笔列与首笔约化笔列（`reduce` 与 `cutForward` 均 `extra = 0`）上皆返回 `true`，但组合候选 `breakPure81 = none`。已由裸笔与真实 K 线双路内核定理 `counterexample_tie_6_bare`、`counterexample_tie_6_real` 认证。由于前段至少 3 笔且转折点后至少 3 笔，6 笔是理论绝对最短反例。
   - **带首笔并入的并列反例（8 笔，1 次首笔并入）**：`v_absorb_tie_8 = [0, 2, 1, 4, 0, 3, 2, 4, 1]`，`pivot = 3`。纯前向 `cutForward` 先将首笔 `4→0` 与内包笔 `3→2` 合并为 `4→2`（`extra = 2`），随后并列笔 `4→1` 严格破约化终点 `2`（未破原始终点 `0`），使纯前向约化笔列上 `Rule71 = true`（而原始笔列上 `Rule71 = false`），组合候选仍为 `none`（内核定理 `counterexample_absorb_tie_8_real`）。
   - **修正后的无条件充要定理**：定理 `combo_noGap_iff_rule71NoTie_reduced` 证明，若在 `Rule71` 的破终点条件中补入排除并列起点（`rule71AfterNoTie`，即 `p.start.pivot.extreme ≠ startPos`），则无论有无并列、无论并入几次，对 `Absorb.reduce` 与纯前向 `cutForward` 二者，均与组合候选第一种情况确认双向充要等价。
4. **障碍二（若约化包含 M4b 第二步确认笔并入 `sweep`，正向不成立，最短反例 8 笔且完全无并列，理论最短）**。
   - 原因：M4b 的 `reduceB` 在首笔并入 `cutAt` 之后，还会对确认笔 `t` 向后调用 `sweep`（把 `t` 之后被 `t` 包含的同向笔并入 `t`，这是为下一段解析服务，而非为当前转折点确认服务）。当 `t` 吸收后续内包笔 `v` 后，新合成的 `t'` 保留 `t` 的起点与 `v` 的终点，丢失了 `t` 原先已经严格越过约化首笔终点的极值（与审计 R8 所指区间丢失同源），从而在 `reduceB` 输出的约化笔列上没有任何笔严格越过约化首笔终点，`Rule71` 返回 `false`。
   - **最短反例（8 笔，完全无并列，价位 0 至 5）**：`v_sweep_8 = [0, 2, 1, 5, 2, 4, 0, 3, 2]`，`pivot = 3`。首笔 `5→2`，确认笔 `4→0` 严格破 `2`（组合候选确认 `.noGap`），但 `reduceB` 的 `sweep` 将 `4→0` 与 `3→2` 合并为 `4→2`（`h = 2`），约化笔列 `[5→2, 2→4, 4→2]` 上 `Rule71 = false`（内核定理 `counterexample_sweep_8_bare`、`counterexample_sweep_8_real`）。另有严格不触边版 `v_sweep_strict_8 = [0, 3, 1, 7, 3, 6, 0, 5, 4]`（`6→0` 吸收 `5→4` 变 `6→4`，终点 `4 > 3`，内核定理 `counterexample_sweep_strict_8_real`）。由于前段至少 3 笔、确认需至少 3 笔、`sweep` 吞并至少 2 笔，8 笔是理论绝对最短反例。

### 3.4 第 79 课五组输入上的两种作用方式内核结论（B.4）

在全部五组经真实 K 线解析的 `ℚ` 笔列上，内核定理 `lesson79_*_reconcile_at3`（位于 `ChanTest/Reconcile7179Witnesses.lean`）固定了转折点 `pivot = 3` 处的两种作用方式结论：

| 输入 | 原始首笔 `34` | 原始笔列 `Rule71`（顶点 3） | 现行主线 `segmentBreak .main` | 首笔约化后 `36`（`extra`） | 首笔约化笔列 `Rule71`（顶点 3） | 组合候选 `breakPure81` | 内核定理 |
|---|---|---|---|---|---|---|---|
| `79-上图` | `4→12` | `false`（不切） | `none`（不切） | `4→9`（`extra = 2`） | `true`（切） | `some .noGap` | `lesson79_upper_reconcile_at3` |
| `79-下图` | `2→10` | `false`（不切） | `none`（不切） | `2→7`（`extra = 2`） | `true`（切） | `some .noGap` | `lesson79_lower_reconcile_at3` |
| `79-下图改` | `2→10` | `false`（不切） | `none`（不切） | `2→7`（`extra = 2`） | `true`（切） | `some .noGap` | `lesson79_lower_mod_reconcile_at3` |
| `79-上图去并列甲` | `4→12` | `false`（不切） | `none`（不切） | `4→9`（`extra = 2`） | `true`（切） | `some .noGap` | `lesson79_upper_nt1_reconcile_at3` |
| `79-上图去并列乙` | `8→24` | `false`（不切） | `none`（不切） | `8→18`（`extra = 2`） | `true`（切） | `some .noGap` | `lesson79_upper_nt2_reconcile_at3` |

### 3.5 反方向调和核查：是否存在使「原始首笔开窗」满足 `079:60` 的读法（B.5）

**结论：不存在。`079:60` 至 `079:64` 的正文逐句排除了「按原始首笔 34 开窗也能满足第 79 课」的可能。** 逐句核查如下：

1. **排除了「34 与 56 不合并」的读法**。`079:60` 作者正文逐字写明：「由于34都有第一种类型的笔突破，所以后面的特征序列就很清楚了，34、56、78，其中前两者可以进行包含关系处理，因此可以合并为36，所以78显然和12、36构成底分型，第一种类型笔破坏后延伸出标准的特征序列分型，那显然满足线段破坏的标准。」后句以因果链「因此可以合并为36，所以78显然和12、36构成底分型」将合并为 36 作为构成底分型与线段破坏的直接前提；若不合并而按原始首笔 34 开窗，如审计 R7 与上表内核定理所证，五组输入中 34 之后无任何一笔高过顶点 4（上图 12、下图 10），反而在 89 触及起价并在 10-11 跌破起点 3，按原始首笔 34 开窗必判在顶点 3 不切。
2. **排除了「把『可以合并』理解为可有可无」或「另寻其他分界点」的读法**。`079:60` 紧接断言：「上面的分析，对两个图都是成立的，因此，两者都至少有两个线段。」`079:62` 断言上图「左图的第二线段也被破坏了，所以就是三线段」；`079:64` 断言下图「可以认为线段二延伸到了10……所以该图属于未完成的图。如果9跌破7，而10的位置不变，那么就显然是三线段了。」按原始首笔开窗的全部规则（候选 1 现行主线、候选 5 极值臂、候选 6 第 81 课变体、候选 8 旧教义与候选 8b 旧教义无 G-4），在第 79 课全部五组 11 笔前缀上均输出零条已确认段加一条开放尾段 `[(0, 11, none)]`，不仅不在顶点 3 切，在整幅图上也找不出任何其他已确认分界，与「两者都至少有两个线段」「三线段」直接冲突。
3. **排除了「原图顶点 8 高于顶点 4」的读图怀疑**。审计 R2 已直接查核固定提交 `079:56` 外链对应的本机原图，两幅图中顶点 4 均明显高于顶点 8（下图 4 高于 8 高于 10）；并且若 8 本已高于 4，则 78 本就高于原始 34，正文无需特地指明「34、56……可以合并为36，所以78显然和12、36构成底分型」。
4. **调和方向的总结**：在原典文字下，第 71 课与第 79 课只有单向调和路径，即把 `071:42` 允许的转折点后同侧包含处理先行作用于首笔（仅限首笔包含，不含确认笔之后的 `sweep`），再对该约化笔列应用 `071:30` 与 `071:32` 的突破判法（并在存在与转折点 P 价位并列的反向笔时明确选用严格分型排除并列，抑或放行并列）。原文未明写 `071:32` 与 `071:42` 的先后优先级，本节将其精确表述为上述可机检的充要定理与反例边界。

## 四、C 项：已确认段的实际区间

源码位置：`NEW4/ChanExplore/ComboHull.lean`（`ComboHull` 定义、极值定理与至多 10 笔一般下界定理）、`NEW4/ChanTest/ComboHullCases.lean`（26 组判例内核核对）、`NEW4/ChanTest/ComboHullEnum.lean`（价位 0 至 5 枚举脚本）、`NEW4/ChanTest/ComboHullWitnesses.lean`（最短见证内核定理）。

### 4.1 `ComboHull` 定义与核心定理（C.1）

不修改既有 `Combo.lean` 与 `Chan/Defs`，另立 `FM33.ComboHull`：

1. **定义结构**：
   - `hullOfPens : List (Pen P) → Option (Bar P × Span)`：直接对非空原始笔切片计算 `hullInterval` 实际区间与 `Span.join` 原始 K 线跨度，不经过约化笔列。
   - `HullRow P`：包装组合候选的 `row : Row P`（切点、约化段、终结类型与确认时刻），另附 `origStart := row.seg.firstPen`、`origEnd := row.endVertex`、覆盖的原始笔切片 `origPens := (origPens.drop origStart).take (origEnd - origStart)`、以及按原始笔算出的 `actualRange : Option (Bar P)` 与 `actualSource : Option Span`。
   - `HullRow.toSeg?` 与 `HullRow.standardize?`：直接读取 `actualRange` 与 `actualSource`，构造基于实际区间的 `Seg P` 与标准化端点对（对齐 `078:58`）。
   - `traceHull origPens start := (traceB81 origPens start).map (attachHull origPens)`。
2. **已证一般定理（无任何价位或交替附加假设）**：
   - **与组合候选切点及终结类型逐点相同**：`traceHull_rows_eq_combo` 证明 `(traceHull pens start).map HullRow.row = traceB81 pens start`；`traceHull_cuts_eq_combo` 证明 `projHull (traceHull pens start) = FM33.Table2474.runC7 pens start`。
   - **原始笔覆盖非空性**：`traceHull_bounds` 证明对任意 `pens` 与 `start`，产出的每段 `h` 都满足 `h.origStart < h.origEnd ≤ pens.length`、`h.origPens = (pens.drop h.origStart).take (h.origEnd - h.origStart)`、`h.origPens ≠ []`、`h.actualRange.isSome = true`。
   - **实际区间精确极值**：`traceHull_actualRange_extrema` 与 `traceHull_toSeg_extrema` 证明每段 `h` 的 `h.actualRange = some r`（以及 `h.toSeg? = some seg`）中，`r.lo` 与 `r.hi` 分别是 `h.origPens` 所有原始笔低点的精确最小值与高点的精确最大值（既有全称下/上界，也有段内原始笔精确取到该极值的存在见证）。

### 4.2 26 组判例上的已确认段逐行核对（C.2，对拍审计 R8 表）

全部 26 组未缩放有理数真实笔列（`q79_*`、`q81_*`、`q78_52`、`q67_28_*`）经 `ChanTest/ComboHullCases.lean` 中 26 条 `decide +kernel` 定理及汇总定理 `hull_confirmed_all26_counts` 逐行核对，与审计 R8 表候选 7 一列逐格完全一致：共 **23 条已确认段**，其中 **4 条约化区间不等于实际区间**（且终点非实际极值），**0 条起点非实际极值**。另由 `hull_all_79_lower` 补充核验了 `79-下图` 开放尾段 `3→10O`（约化 `[2, 8]`、实际 `[2, 10]`），与审计 R8 正文读数一致。

| 判例 | 已确认段数 | 已确认段（端点与 N/F，两端价，约化区间，实际区间，起点/终点是否实际极值） | 约化与实际是否一致 | 内核定理 |
|---|---:|---|---|---|
| `79-上图` | 2 | `0→3N`（down，9→4，约化 `[4,9]`，实际 `[4,9]`，是/是）；`3→8N`（up，4→11，约化 `[4,11]`，实际 `[4,12]`，是/否） | 第 2 段不等（失高点 12） | `hull_confirmed_79_upper` |
| `79-下图` | 1 | `0→3N`（down，11→2，约化 `[2,11]`，实际 `[2,11]`，是/是）（另开放段 `3→10O` 约化 `[2,8]`、实际 `[2,10]`） | 已确认段相等 | `hull_confirmed_79_lower`；`hull_all_79_lower` |
| `79-下图改` | 2 | `0→3N`（down，11→2，约化 `[2,11]`，实际 `[2,11]`，是/是）；`3→8N`（up，2→9，约化 `[2,9]`，实际 `[2,10]`，是/否） | 第 2 段不等（失高点 10） | `hull_confirmed_79_lower_mod` |
| `79-上图去并列甲` | 2 | `0→3N`（down，9→4，约化 `[4,9]`，实际 `[4,9]`，是/是）；`3→8N`（up，4→11，约化 `[4,11]`，实际 `[4,12]`，是/否） | 第 2 段不等（失高点 12） | `hull_confirmed_79_upper_nt1` |
| `79-上图去并列乙` | 2 | `0→3N`（down，18→8，约化 `[8,18]`，实际 `[8,18]`，是/是）；`3→8N`（up，8→22，约化 `[8,22]`，实际 `[8,24]`，是/否） | 第 2 段不等（失高点 24） | `hull_confirmed_79_upper_nt2` |
| `81-1a` 至 `81-1f`（6 行） | 各 0 | 无 | 无已确认段 | `hull_confirmed_81_1a..1f` |
| `81-1g` | 2 | `0→3F`（up，0→9，约化 `[0,9]`，实际 `[0,9]`，是/是）；`3→6N`（down，9→5，约化 `[5,9]`，实际 `[5,9]`，是/是） | 相等 | `hull_confirmed_81_1g` |
| `81-1h` | 2 | `0→3F`（up，0→9，约化 `[0,9]`，实际 `[0,9]`，是/是）；`3→6N`（down，9→5，约化 `[5,9]`，实际 `[5,9]`，是/是） | 相等 | `hull_confirmed_81_1h` |
| `81-1i` | 2 | `0→3F`（up，0→10，约化 `[0,10]`，实际 `[0,10]`，是/是）；`3→6N`（down，10→5，约化 `[5,10]`，实际 `[5,10]`，是/是） | 相等 | `hull_confirmed_81_1i` |
| `81-2a` 至 `81-2f`（6 行） | 各 0 | 无 | 无已确认段 | `hull_confirmed_81_2a..2f` |
| `81-2g` | 2 | `0→3F`（up，0→8，约化 `[0,8]`，实际 `[0,8]`，是/是）；`3→6N`（down，8→3，约化 `[3,8]`，实际 `[3,8]`，是/是） | 相等 | `hull_confirmed_81_2g` |
| `81-2h` | 2 | `0→3F`（up，0→8，约化 `[0,8]`，实际 `[0,8]`，是/是）；`3→6N`（down，8→3，约化 `[3,8]`，实际 `[3,8]`，是/是） | 相等 | `hull_confirmed_81_2h` |
| `81-2i` | 2 | `0→3F`（up，0→9，约化 `[0,9]`，实际 `[0,9]`，是/是）；`3→6N`（down，9→3，约化 `[3,9]`，实际 `[3,9]`，是/是） | 相等 | `hull_confirmed_81_2i` |
| `078:52` | 0 | 无 | 无已确认段 | `hull_confirmed_78_52` |
| `067:28-上` | 1 | `0→3N`（up，2→9，约化 `[2,9]`，实际 `[2,9]`，是/是） | 相等 | `hull_confirmed_67_28_up` |
| `067:28-下` | 1 | `0→3N`（down，8→1，约化 `[1,8]`，实际 `[1,8]`，是/是） | 相等 | `hull_confirmed_67_28_down` |
| **全部 26 组汇总** | **23** | 约化与实际不等 **4 条**，起点非实际极值 **0 条**，终点非实际极值 **4 条** | 4 / 23 不等 | `hull_confirmed_all26_counts` |

### 4.3 接回主干 `Segment.toSeg` 与 `standardizeSegment` 的改动面分析（C.3，只分析不改 `Chan/Defs`）

核查 `NEW4/Chan/` 全部源文件，引用 `Segment`、`Segment.penSpan`、`Segment.toSeg`、`standardizeSegment`、`segmentOfPens`、`nextSegment`、`segmentTrace`、`parseSegments`、`segmentBase` 的主干定义全部集中在两处文件：`Chan/Defs/Base/Segment.lean`（167 至 285 行）与 `Chan/Defs/Base/Instance.lean`（3、54 至 57 行）。

#### 根本冲突点

1. **区间丢失来源**：`Segment P`（`Segment.lean:167-178`）只保存约化后的笔骨架 `a :: b :: c :: more`。`Pen.range`（`Pen.lean:114-117`）只取单笔起止两极值，故组合候选在 `splice? f p` 合并 `34`（`4→12`）与 `56`（`5→9`）为 `36`（`4→9`）时，虽然 `Pen.source`（`Pen.lean:121-124`）通过起止极值原位置仍跨住整个原始 K 线时间跨度，但中间顶点 4（价 12）从 `s.a.range` 中永久消失。于是 `Segment.toSeg`（`Segment.lean:188-191`）对 `s.a :: s.b :: s.c :: s.more` 取包络只得 `[4, 11]`，而 `standardizeSegment`（`Segment.lean:196-198`）读 `s.toSeg.range` 亦只得 `(4, 11)`，无法复原 `078:58` 要求的实际区间 `[4, 12]`。
2. **隐藏的连带错位 `Segment.penSpan`**：`Segment.penSpan`（`Segment.lean:182-183`）按 `⟨s.firstPen, s.firstPen + 2 + s.more.length, _⟩` 推算所辖笔的闭下标区间，它隐含假设「段内没有被并入删掉的原始笔」。对 `79-上图` 第二段（`firstPen = 3`，约化后 3 笔 `more = []`，实际覆盖原始笔下标 3 至 7 即顶点 3 至 8），`Segment.penSpan` 返回 `[3, 5]` 而非实际覆盖 `[3, 7]`。

#### 两种主干接入方案与受影响声明清单

| 方案 | 主干数据结构变动 | `Segment.toSeg` / `standardizeSegment` / `Segment.penSpan` | 上游与下游接口变动面 |
|---|---|---|---|
| **方案甲：扩展 `Segment P` 结构（或新增实际覆盖字段）** | 在 `Segment P` 中增设 `origPens : List (Pen P)`（附非空见证 `origNonEmpty : origPens ≠ []`）及 `endPen : Nat`（或由 `firstPen + origPens.length - 1` 推算）；保留原有 `a, b, c, more` 及其四条不变量（`common`、`evenTail`、`chain`、`forward`）作为约化骨架见证 | `Segment.toSeg` 改为对 `s.origPens` 求 `hullInterval` 与 `Span.join`（函数签名 `Segment P → Seg P` **不变**）；`standardizeSegment` 体与签名**均不变**，自动获得实际极值；`Segment.penSpan` 改为 `⟨s.firstPen, s.firstPen + s.origPens.length - 1, _⟩`（签名**不变**） | `segmentOfPens` 需接收原始笔切片或默认 `origPens := a :: b :: c :: more`；`segmentTrace` 切至组合候选算法后仍返回 `List (Segment P)`；`parseSegments`（`Segment.lean:280-283`）与 `segmentBase`（`Instance.lean:54-57`）签名与实现主体均基本不变；但既有在 `ChanExplore/` 中直接构造 `Segment.mk` 或依赖 `s.toSeg.range = hullInterval s.a.range ...` 的探索证明需同步适配新增字段 |
| **方案乙：保持 `Segment P` 不动，在 `segmentTrace` 层返回 `CoveredSegment P`（即 `ComboHull.HullRow` 的精简版）** | `Segment P` 逐字不变（作为约化段骨架记录）；新增 `structure CoveredSegment P` 含 `seg : Segment P`、`origEnd : Nat`、`origHead : Pen P`、`origTail : List (Pen P)`（天然非空，无需 `Option`） | 新增 `CoveredSegment.penSpan`、`CoveredSegment.toSeg`、`standardizeCoveredSegment`（分别对齐 `Segment.lean:182,188,196`）；原 `Segment.toSeg` 与 `standardizeSegment` 仅适用于未并入的原始笔段，或将 `Segment.toSeg` 改为显式接收 `origPens` 的版本 | `segmentTrace` 返回类型由 `List (Segment P)` 改为 `List (CoveredSegment P)`（或保留旧 `segmentTrace` 并新增组合入口）；`parseSegments` 中 `Segment.toSeg` 替换为 `CoveredSegment.toSeg`（返回类型仍为 `AltSeq P`）；`segmentBase` 签名与返回类型 `BaseInterface .segments P` 完全不变 |

#### 对主干上层模块的影响边界

经全文核查，`Chan/Defs/Base/Instance.lean:54-57` 的 `segmentBase` 是线段层接入递归塔的唯一出口，它只向上层暴露 `BaseOutput .segments P = ⟨AltSeq P⟩`（其中每项仅为 `Seg P = {dir, range, source}`）。`Chan/Defs/Center/`、`Chan/Defs/Level/`、`Chan/Defs/Signal/`、`Chan/Defs/Dynamics/` 与 `Chan/Defs/Limits/` 均不直接引用 `Segment`、`Segment.toSeg` 或 `standardizeSegment`。因此无论采用方案甲还是方案乙，只要 `parseSegments` 最终把基于原始覆盖笔的 `Seg P` 送入 `alternateRanges`，**中枢、级别、走势类型、买卖点与动力学各层的定义与定理签名全部零改动**，并且上层中枢将自动使用 `078:58` 要求的实际区间（例如 `79-上图` 第二段为 `[4, 12]` 而非 `[4, 11]`）。此外，`Segment.lean:281` 的 `parseSegments` 目前直接映射整条 `segmentTrace`（包含开放尾段），若下游希望区分已确认段与开放尾段，则需另在接口层显式过滤 `endedBy.isSome`（此项属发布策略，不属于 `toSeg` 区间修复本身）。

### 4.4 价格 0 至 5、至多 10 笔的枚举统计、一般下界定理与 11 笔最短见证（C.4）

#### 4.4.1 价格 0 至 5、1 至 10 笔全枚举结果（及 11 笔补充全枚举）

枚举程序：`NEW4/ChanTest/ComboHullEnum.lean`，完整日志见 `logs/combo-hull-enum-10.log`（`n = 1..10` 双向，耗时 1 分 18.54 秒）与 `logs/combo-hull-enum-11.log`（`n = 11` 双向，耗时 4 分 21.15 秒）。每组笔数与方向均经独立动态规划 `totalByDP` 校验总数、经 `FM33.Eval.loyal` 逐条校验笔链忠实性（`invalid = 0`）并校验 `noneActual = 0`。首笔向上与首笔向下在全部统计项上严格镜像相等。

| 笔数 `n` | 单向链数 | 双向链数 | 双向已确认段总数 | 双向「约化 ≠ 实际」已确认段数 | 已确认段占比 | 双向开放尾段总数 | 双向「约化 ≠ 实际」开放尾段数（对照） |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 15 | 30 | 0 | 0 | 0 | 0 | 0 |
| 2 | 55 | 110 | 0 | 0 | 0 | 0 | 0 |
| 3 | 190 | 380 | 0 | 0 | 0 | 310 | 0 |
| 4 | 671 | 1,342 | 0 | 0 | 0 | 1,188 | 0 |
| 5 | 2,353 | 4,706 | 0 | 0 | 0 | 4,270 | 0 |
| 6 | 8,272 | 16,544 | 680 | 0 | 0.0000% | 15,294 | 0 |
| 7 | 29,056 | 58,112 | 3,108 | 0 | 0.0000% | 54,160 | 0 |
| 8 | 102,091 | 204,182 | 25,614 | 0 | 0.0000% | 191,484 | 2,856 |
| 9 | 358,671 | 717,342 | 110,070 | 0 | 0.0000% | 675,258 | 9,724 |
| 10 | 1,260,143 | 2,520,286 | 609,600 | 0 | 0.0000% | 2,379,026 | 92,636 |
| **1 至 10 笔合计** | **1,761,517** | **3,523,034** | **749,072** | **0** | **0.0000%** | **3,320,990** | **105,216（3.1682%）** |
| 11（补充全枚举） | 4,427,294 | 8,854,588 | 2,535,308 | **1,464** | **0.0577%** | 8,374,630 | 317,990（3.7971%） |
| **1 至 11 笔合计** | **6,188,811** | **12,377,622** | **3,284,380** | **1,464** | **0.0446%** | **11,695,620** | **423,206（3.6185%）** |

说明：
1. 在 C.4 指定的 **1 至 10 笔、价格 0 至 5** 域上，全部 `3,523,034` 条链（其中含至少 1 条已确认段的链 `731,612` 条）共产生 `749,072` 条已确认段，**其中「约化区间 ≠ 实际区间」的数量为 `0`，占比为 `0.0000%`，该域内不存在已确认段见证**（而在同域的开放尾段上已出现 `105,216 / 3,320,990 = 3.1682%`，最短为 8 笔）。
2. 这不是价格范围 0 至 5 的巧合，而是组合候选的结构下界。我们在 `NEW4/ChanExplore/ComboHull.lean` 中已证明一般定理 `traceHull_confirmed_eq_reduced_of_le_ten`：**对任意线性序价位 `P` 与任意满足 `(pens.drop start).length ≤ 10` 的笔列（不限价位、无需交替假设），`ComboHull.traceHull` 产出的每一条已确认段都满足 `h.actualRange = some h.row.seg.toSeg.range`**。原因清晰：首段使用未经并入的原始笔；一旦发生首笔并入 `cutAt` 或确认笔并入 `sweep`，至少净删 2 笔，含并入的第二段本身至少占 `3 + 2 = 5` 根原始笔，加上前段至少 3 笔及确认第二段所需后缀至少 3 笔，理论绝对最短笔数必为 `3 + 5 + 3 = 11` 笔。
3. 顺延至 **11 笔**（价位 0 至 5）补充全枚举后，在双向 `8,854,588` 条链、`2,535,308` 条已确认段（来自 `2,358,808` 条含已确认段的链）中首次出现 **1,464 条**「约化区间 ≠ 实际区间」的已确认段（单向各 732 条，全部为 `endedBy = some .noGap`，`.secondFractal` 为 0 条），占 11 笔已确认段的 `0.0577%`（占 1 至 11 笔全部已确认段的 `0.0446%`，占 11 笔含已确认段链数的 `0.0621%`，占 11 笔总链数的 `0.0165%`）。

#### 4.4.2 理论最短见证（均已由 `ChanTest/ComboHullWitnesses.lean` 裸笔与真实 K 线双路内核定理固定）

1. **全局最短已确认段见证一（11 笔，UP 字典序最小，经 `cutAt` 首笔并入失极值）**：
   - 顶点：`v_hull_conf_11_up = [0, 1, 0, 4, 0, 3, 2, 3, 1, 4, 2, 5]`（价位 0 至 5，共 11 笔）。
   - 轨迹：`[(0→3 N), (3→8 N), (8→11 O)]`。首段 `0→3`（up）在顶点 3 被首笔 `4→0` 与内包笔 `3→2` 合并为 `4→2` 后由 `3→1` 确认；第二段 `3→8`（down，已确认 `.noGap`）约化区间为 `[1, 4]`，实际区间为 `[0, 4]`（丢失顶点 4 的实际低点 0，终点 1 非实际极值）。
   - 内核定理：`shortest_confirmed_hull_diff_11_up_bare`、`shortest_confirmed_hull_diff_11_up_real`。
2. **全局最短已确认段见证二（11 笔，DN 字典序最小，经 `sweep` 确认笔并入失极值）**：
   - 顶点：`v_hull_conf_11_dn_sweep = [2, 1, 2, 0, 3, 2, 5, 2, 4, 1, 2, 0]`（价位 0 至 5，共 11 笔）。
   - 轨迹：`[(0→3 N), (3→8 N), (8→11 O)]`。首段 `0→3`（down）在顶点 6 直接由 `2→5` 确认（无首笔并入），`reduceB` 的 `sweep` 将确认笔 `2→5` 与后续内包笔 `2→4` 合并为 `5→8`（`2→4`），丢失顶点 6 的高点 5；随后 `4→1→2→0` 确认第二段 `3→8`（up，已确认 `.noGap`），约化区间为 `[0, 4]`，实际区间为 `[0, 5]`。这表明两条并入通道（`cutAt` 与 `sweep`）在 11 笔处各自独立导致已确认段区间收缩。
   - 内核定理：`shortest_confirmed_hull_diff_11_dn_sweep_bare`、`shortest_confirmed_hull_diff_11_dn_sweep_real`。
3. **对照：最短开放尾段区间不等见证（8 笔，UP 字典序最小，非已确认段）**：
   - 顶点：`v_hull_open_8_up = [0, 1, 0, 3, 1, 2, 0, 2, 1]`（价位 0 至 5，共 8 笔）。
   - 轨迹：`[(0→3 N), (3→8 O)]`。已确认段 `0→3` 约化与实际均为 `[0, 3]`；开放尾段 `3→8`（down，`none`）经 `sweep` 后约化区间为 `[1, 3]`，实际区间为 `[0, 3]`。
   - 内核定理：`shortest_open_hull_diff_8_up_bare`、`shortest_open_hull_diff_8_up_real`。

## 五、每条定理的陈述原文（共 87 条，直接从源码逐字摘录）

### A 项分字段得分与措辞核正定理（20 条）

文件：`NEW4/ChanTest/Table2474Fields.lean`，命名空间：`FM33.Table2474.Fields`。

```lean
theorem lesson79_zero_confirmed_one_open :
    isZeroConfirmedOneOpen (runC1  q79_upper 0) = true ∧
    isZeroConfirmedOneOpen (runC5  q79_upper 0) = true ∧
    isZeroConfirmedOneOpen (runC6  q79_upper 0) = true ∧
    isZeroConfirmedOneOpen (runC8  q79_upper 0) = true ∧
    isZeroConfirmedOneOpen (runC8b q79_upper 0) = true ∧
    isZeroConfirmedOneOpen (runC8  q79_lower 0) = true ∧
    isZeroConfirmedOneOpen (runC8b q79_lower 0) = true ∧
    isZeroConfirmedOneOpen (runC8  q79_lower_mod 0) = true ∧
    isZeroConfirmedOneOpen (runC8b q79_lower_mod 0) = true ∧
    isZeroConfirmedOneOpen (runC8  q79_upper_nt1 0) = true ∧
    isZeroConfirmedOneOpen (runC8b q79_upper_nt1 0) = true ∧
    isZeroConfirmedOneOpen (runC8  q79_upper_nt2 0) = true ∧
    isZeroConfirmedOneOpen (runC8b q79_upper_nt2 0) = true

theorem lesson81_first_break_kind_check :
    firstBreakKind (runC6  q81_1g 0) = some .secondFractal ∧
    firstBreakKind (runC7  q81_1g 0) = some .secondFractal ∧
    firstBreakKind (runC8  q81_1g 0) = some .secondFractal ∧
    firstBreakKind (runC8b q81_1g 0) = some .secondFractal ∧
    firstBreakKind (runC6  q81_2g 0) = some .secondFractal ∧
    firstBreakKind (runC7  q81_2g 0) = some .secondFractal ∧
    firstBreakKind (runC8b q81_2g 0) = some .secondFractal ∧
    (segCount (runC8 q81_2g 0) = 3 ∧ firstBoundary (runC8 q81_2g 0) = some 3 ∧
      firstBreakKind (runC8 q81_2g 0) = some .noGap) ∧
    (segCount (runC8 q81_2h 0) = 3 ∧ firstBoundary (runC8 q81_2h 0) = some 3 ∧
      firstBreakKind (runC8 q81_2h 0) = some .noGap) ∧
    (segCount (runC8 q81_2i 0) = 3 ∧ firstBoundary (runC8 q81_2i 0) = some 3 ∧
      firstBreakKind (runC8 q81_2i 0) = some .noGap)

theorem score_orig_c1 :
    scoreOrigGradeA (runC1 · 0) = 7 ∧
    scoreOrigAtomicGradeA (runC1 · 0) = 11 ∧
    scoreOrigGradeAB (runC1 · 0) = 7

theorem score_orig_c2 :
    scoreOrigGradeA (runC2 · 0) = 8 ∧
    scoreOrigAtomicGradeA (runC2 · 0) = 18 ∧
    scoreOrigGradeAB (runC2 · 0) = 8

theorem score_orig_c3 :
    scoreOrigGradeA (runC3 · 0) = 9 ∧
    scoreOrigAtomicGradeA (runC3 · 0) = 21 ∧
    scoreOrigGradeAB (runC3 · 0) = 9

theorem score_orig_c4 :
    scoreOrigGradeA (runC4 · 0) = 10 ∧
    scoreOrigAtomicGradeA (runC4 · 0) = 22 ∧
    scoreOrigGradeAB (runC4 · 0) = 10

theorem score_orig_c5 :
    scoreOrigGradeA (runC5 · 0) = 7 ∧
    scoreOrigAtomicGradeA (runC5 · 0) = 11 ∧
    scoreOrigGradeAB (runC5 · 0) = 7

theorem score_orig_c6 :
    scoreOrigGradeA (runC6 · 0) = 9 ∧
    scoreOrigAtomicGradeA (runC6 · 0) = 17 ∧
    scoreOrigGradeAB (runC6 · 0) = 9

theorem score_orig_c7 :
    scoreOrigGradeA (runC7 · 0) = 12 ∧
    scoreOrigAtomicGradeA (runC7 · 0) = 28 ∧
    scoreOrigGradeAB (runC7 · 0) = 12

theorem score_orig_c8 :
    scoreOrigGradeA (runC8 · 0) = 6 ∧
    scoreOrigAtomicGradeA (runC8 · 0) = 14 ∧
    scoreOrigGradeAB (runC8 · 0) = 6

theorem score_orig_c8b :
    scoreOrigGradeA (runC8b · 0) = 9 ∧
    scoreOrigAtomicGradeA (runC8b · 0) = 17 ∧
    scoreOrigGradeAB (runC8b · 0) = 9

theorem score_all26_c1 :
    scoreDerivedGradeAB (runC1 · 0) = 12 ∧ scoreAll26GradeAB (runC1 · 0) = 19

theorem score_all26_c2 :
    scoreDerivedGradeAB (runC2 · 0) = 12 ∧ scoreAll26GradeAB (runC2 · 0) = 20

theorem score_all26_c3 :
    scoreDerivedGradeAB (runC3 · 0) = 14 ∧ scoreAll26GradeAB (runC3 · 0) = 23

theorem score_all26_c4 :
    scoreDerivedGradeAB (runC4 · 0) = 14 ∧ scoreAll26GradeAB (runC4 · 0) = 24

theorem score_all26_c5 :
    scoreDerivedGradeAB (runC5 · 0) = 12 ∧ scoreAll26GradeAB (runC5 · 0) = 19

theorem score_all26_c6 :
    scoreDerivedGradeAB (runC6 · 0) = 12 ∧ scoreAll26GradeAB (runC6 · 0) = 21

theorem score_all26_c7 :
    scoreDerivedGradeAB (runC7 · 0) = 14 ∧ scoreAll26GradeAB (runC7 · 0) = 26

theorem score_all26_c8 :
    scoreDerivedGradeAB (runC8 · 0) = 6 ∧ scoreAll26GradeAB (runC8 · 0) = 12

theorem score_all26_c8b :
    scoreDerivedGradeAB (runC8b · 0) = 12 ∧ scoreAll26GradeAB (runC8b · 0) = 21

```

### B 项第 71 与 79 课调和一般定理（13 条）

文件：`NEW4/ChanExplore/Reconcile7179.lean`，命名空间：`FM33.Reconcile7179`。

```lean
theorem firstBreak_iff_scanMain (d : Dir) (startPos endPos : P) (xs : List (Pen P)) :
    firstBreak d startPos endPos xs = true ↔ scanMain d startPos endPos xs = some .noGap

theorem rule71After_iff_scanMain (d : Dir) (f s t : Pen P) (rest : List (Pen P))
    (hch : (f :: s :: t :: rest).IsChain follows)
    (hgeo : geometry d (f :: s :: t :: rest))
    (hf : f.dir ≠ d) :
    rule71After d (f :: s :: t :: rest) = true ↔
      scanMain d f.start.pivot.extreme f.stop.pivot.extreme (s :: t :: rest) = some .noGap

theorem rule71After_iff_observeBreak_noGap (d : Dir) (f s t : Pen P) (rest : List (Pen P))
    (i j : Nat)
    (hch : (f :: s :: t :: rest).IsChain follows)
    (hgeo : geometry d (f :: s :: t :: rest))
    (hf : f.dir ≠ d) :
    rule71After d (f :: s :: t :: rest) = true ↔
      observeBreak d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false
        (s :: t :: rest) = some .noGap

theorem rule71_iff_segmentBreak_main_noGap (d : Dir) (pens : List (Pen P)) (pivot : Nat)
    (hgate : Case1Gate d (pens.take pivot) (pens.drop pivot))
    (hch : (pens.drop pivot).IsChain follows)
    (hgeo : geometry d (pens.drop pivot)) :
    Rule71 d pens pivot = true ↔
      segmentBreak .main d (pens.take pivot) (pens.drop pivot) = some .noGap

theorem rule71After_iff_oldCase1Single (d : Dir) (a : OldFeatElem P) (f s t : Pen P)
    (rest : List (Pen P)) (pivot : Nat) (initDir : Dir)
    (hpeak : isPeak d a ⟨f.range.hi, f.range.lo, pivot⟩ = true)
    (hnogap : hasGapAB d a ⟨f.range.hi, f.range.lo, pivot⟩ = false)
    (hch : (f :: s :: t :: rest).IsChain follows)
    (hgeo : geometry d (f :: s :: t :: rest))
    (hf : f.dir ≠ d) :
    rule71After d (f :: s :: t :: rest) = true ↔
      oldCase1Single d a f pivot initDir (s :: t :: rest) = true

theorem observeBreakFractal81_noGap_eq (d : Dir) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (ft st : Bool) (xs : List (Pen P)) :
    FM33.Combo.observeBreakFractal81 d .noGap tip base i u v ft st xs =
      observeBreakFractal d .noGap tip base i u v ft st xs

theorem breakPure81_noGap_eq_scanFractal (d : Dir) (before : List (Pen P))
    (f s t : Pen P) (rest : List (Pen P))
    (hgate : Case1Gate d before (f :: s :: t :: rest))
    (hch : (f :: s :: t :: rest).IsChain links)
    (hgeo : geometry d (f :: s :: t :: rest)) :
    FM33.Combo.breakPure81 d before (f :: s :: t :: rest) =
      scanFractal d f.start.pivot.extreme f.stop.pivot.extreme (s :: t :: rest)

theorem cutForward_eq_reduce_of_fracIdx (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat)
    (hit : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs = some k) :
    cutForward d f xs = reduce d f xs

theorem fracIdx_some_implies_rule71_reduced (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat)
    (hch : (f :: xs).IsChain links) (hgeo : geometry d (f :: xs)) (hf : f.dir ≠ d)
    (hit : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs = some k) :
    ∃ c, reduce d f xs = some c ∧ cutForward d f xs = some c ∧
      rule71After d (c.apply xs) = true ∧
      rule71AfterNoTie d (c.apply xs) = true

theorem combo_noGap_implies_rule71_reduced (d : Dir) (before : List (Pen P))
    (f s t : Pen P) (rest : List (Pen P))
    (hgate : Case1Gate d before (f :: s :: t :: rest))
    (hch : (f :: s :: t :: rest).IsChain links)
    (hgeo : geometry d (f :: s :: t :: rest))
    (hcombo : FM33.Combo.breakPure81 d before (f :: s :: t :: rest) = some .noGap) :
    ∃ c, reduce d f (s :: t :: rest) = some c ∧
      cutForward d f (s :: t :: rest) = some c ∧
      rule71After d (c.apply (s :: t :: rest)) = true

theorem combo_noGap_iff_rule71_reduce_noTie (d : Dir) (before : List (Pen P))
    (f s t : Pen P) (rest : List (Pen P))
    (hgate : Case1Gate d before (f :: s :: t :: rest))
    (hch : (f :: s :: t :: rest).IsChain links)
    (hgeo : geometry d (f :: s :: t :: rest))
    (hnt : noTie d f.start.pivot.extreme (s :: t :: rest)) :
    FM33.Combo.breakPure81 d before (f :: s :: t :: rest) = some .noGap ↔
      ∃ c, reduce d f (s :: t :: rest) = some c ∧
        rule71After d (c.apply (s :: t :: rest)) = true

theorem combo_noGap_iff_rule71_cutForward_noTie (d : Dir) (before : List (Pen P))
    (f s t : Pen P) (rest : List (Pen P))
    (hgate : Case1Gate d before (f :: s :: t :: rest))
    (hch : (f :: s :: t :: rest).IsChain links)
    (hgeo : geometry d (f :: s :: t :: rest))
    (hnt : noTie d f.start.pivot.extreme (s :: t :: rest)) :
    FM33.Combo.breakPure81 d before (f :: s :: t :: rest) = some .noGap ↔
      ∃ c, cutForward d f (s :: t :: rest) = some c ∧
        rule71After d (c.apply (s :: t :: rest)) = true

theorem combo_noGap_iff_rule71NoTie_reduced (d : Dir) (before : List (Pen P))
    (f s t : Pen P) (rest : List (Pen P))
    (hgate : Case1Gate d before (f :: s :: t :: rest))
    (hch : (f :: s :: t :: rest).IsChain links)
    (hgeo : geometry d (f :: s :: t :: rest)) :
    (FM33.Combo.breakPure81 d before (f :: s :: t :: rest) = some .noGap ↔
      ∃ c, reduce d f (s :: t :: rest) = some c ∧
        rule71AfterNoTie d (c.apply (s :: t :: rest)) = true) ∧
    (FM33.Combo.breakPure81 d before (f :: s :: t :: rest) = some .noGap ↔
      ∃ c, cutForward d f (s :: t :: rest) = some c ∧
        rule71AfterNoTie d (c.apply (s :: t :: rest)) = true)

```

### B 项第 79 课五组输入与反例内核见证（12 条）

文件：`NEW4/ChanTest/Reconcile7179Witnesses.lean`，命名空间：`FM33.Reconcile7179.Witnesses`。

```lean
theorem lesson79_upper_reconcile_at3 :
    checkLesson79At3 q79_upper 4 9 = true

theorem lesson79_lower_reconcile_at3 :
    checkLesson79At3 q79_lower 2 7 = true

theorem lesson79_lower_mod_reconcile_at3 :
    checkLesson79At3 q79_lower_mod 2 7 = true

theorem lesson79_upper_nt1_reconcile_at3 :
    checkLesson79At3 q79_upper_nt1 4 9 = true

theorem lesson79_upper_nt2_reconcile_at3 :
    checkLesson79At3 q79_upper_nt2 8 18 = true

theorem counterexample_tie_6_bare :
    let ps := FM33.Eval.fromDir .up v_tie_6
    ps.length = 6 ∧ FM33.Eval.loyal v_tie_6 ps = true ∧
    segmentBreak .main .up (ps.take 3) (ps.drop 3) = some .noGap ∧
    FM33.Combo.breakPure81 .up (ps.take 3) (ps.drop 3) = none ∧
    Rule71 .up ps 3 = true ∧
    (reduceAfterAt .up ps 3).map (fun p => (p.2, rule71After .up p.1)) = some (0, true) ∧
    (cutForwardAfterAt .up ps 3).map (fun p => (p.2, rule71After .up p.1)) = some (0, true)

theorem counterexample_tie_6_real :
    let ps := pensOfRat (toRatList v_tie_6)
    penSummaryRat ps = expectedSummaryRat .up (toRatList v_tie_6) ∧
    segmentBreak .main .up (ps.take 3) (ps.drop 3) = some .noGap ∧
    FM33.Combo.breakPure81 .up (ps.take 3) (ps.drop 3) = none ∧
    Rule71 .up ps 3 = true ∧
    (reduceAfterAt .up ps 3).map (fun p => (p.2, rule71After .up p.1)) = some (0, true) ∧
    (cutForwardAfterAt .up ps 3).map (fun p => (p.2, rule71After .up p.1)) = some (0, true)

theorem counterexample_absorb_tie_8_real :
    let ps := pensOfRat (toRatList v_absorb_tie_8)
    penSummaryRat ps = expectedSummaryRat .up (toRatList v_absorb_tie_8) ∧
    FM33.Combo.breakPure81 .up (ps.take 3) (ps.drop 3) = none ∧
    Rule71 .up ps 3 = false ∧
    (cutForwardAfterAt .up ps 3).map (fun p => (p.2, rule71After .up p.1, rule71AfterNoTie .up p.1)) =
      some (2, true, false)

theorem counterexample_sweep_8_bare :
    let ps := FM33.Eval.fromDir .up v_sweep_8
    ps.length = 8 ∧ FM33.Eval.loyal v_sweep_8 ps = true ∧
    FM33.Combo.breakPure81 .up (ps.take 3) (ps.drop 3) = some .noGap ∧
    (reduceAfterAt .up ps 3).map (fun p => (p.2, rule71After .up p.1)) = some (0, true) ∧
    (reduceBAfterAt .up ps 3).map (fun p => (p.2.1, p.2.2, rule71After .up p.1)) = some (0, 2, false)

theorem counterexample_sweep_8_real :
    let ps := pensOfRat (toRatList v_sweep_8)
    penSummaryRat ps = expectedSummaryRat .up (toRatList v_sweep_8) ∧
    FM33.Combo.breakPure81 .up (ps.take 3) (ps.drop 3) = some .noGap ∧
    (reduceAfterAt .up ps 3).map (fun p => (p.2, rule71After .up p.1)) = some (0, true) ∧
    (reduceBAfterAt .up ps 3).map (fun p => (p.2.1, p.2.2, rule71After .up p.1)) = some (0, 2, false)

theorem counterexample_sweep_strict_8_real :
    let ps := pensOfRat (toRatList v_sweep_strict_8)
    penSummaryRat ps = expectedSummaryRat .up (toRatList v_sweep_strict_8) ∧
    FM33.Combo.breakPure81 .up (ps.take 3) (ps.drop 3) = some .noGap ∧
    (reduceAfterAt .up ps 3).map (fun p => (p.2, rule71After .up p.1)) = some (0, true) ∧
    (reduceBAfterAt .up ps 3).map (fun p => (p.2.1, p.2.2, rule71After .up p.1)) = some (0, 2, false)

theorem witness_multi_absorb_and_tie_real :
    let ps := pensOfRat (toRatList v_multi_absorb_tie_12)
    penSummaryRat ps = expectedSummaryRat .up (toRatList v_multi_absorb_tie_12) ∧
    FM33.Combo.breakPure81 .up (ps.take 3) (ps.drop 3) = some .noGap ∧
    Rule71 .up ps 3 = false ∧
    (reduceAfterAt .up ps 3).map (fun p => (p.2, rule71After .up p.1, rule71AfterNoTie .up p.1)) =
      some (4, true, true) ∧
    (cutForwardAfterAt .up ps 3).map (fun p => (p.2, rule71After .up p.1, rule71AfterNoTie .up p.1)) =
      some (4, true, true)

```

### C 项 `ComboHull` 极值与至多 10 笔一般下界定理（8 条）

文件：`NEW4/ChanExplore/ComboHull.lean`，命名空间：`FM33.ComboHull`。

```lean
theorem traceHull_rows_eq_combo (pens : List (Pen P)) (start : Nat) :
    (traceHull pens start).map HullRow.row = traceB81 pens start

theorem traceHull_cuts_eq_combo (pens : List (Pen P)) (start : Nat) :
    projHull (traceHull pens start) = FM33.Table2474.runC7 pens start

theorem hullInterval_extrema (a : Bar P) (bs : List (Bar P)) :
    let h := hullInterval a bs
    (∀ b ∈ a :: bs, h.lo ≤ b.lo) ∧
    (∃ b ∈ a :: bs, b.lo = h.lo) ∧
    (∀ b ∈ a :: bs, b.hi ≤ h.hi) ∧
    (∃ b ∈ a :: bs, b.hi = h.hi)

theorem hullOfPens_extrema {ps : List (Pen P)} {r : Bar P} {sp : Span}
    (h : hullOfPens ps = some (r, sp)) :
    (∀ q ∈ ps, r.lo ≤ q.range.lo) ∧
    (∃ q ∈ ps, q.range.lo = r.lo) ∧
    (∀ q ∈ ps, q.range.hi ≤ r.hi) ∧
    (∃ q ∈ ps, q.range.hi = r.hi)

theorem traceHull_bounds (pens : List (Pen P)) (start : Nat) :
    ∀ h ∈ traceHull pens start,
      h.origStart < h.origEnd ∧
      h.origEnd ≤ pens.length ∧
      h.origPens = (pens.drop h.origStart).take (h.origEnd - h.origStart) ∧
      h.origPens ≠ [] ∧
      h.actualRange.isSome = true

theorem traceHull_actualRange_extrema (pens : List (Pen P)) (start : Nat) :
    ∀ h ∈ traceHull pens start,
      ∃ r : Bar P, h.actualRange = some r ∧
        (∀ q ∈ h.origPens, r.lo ≤ q.range.lo) ∧
        (∃ q ∈ h.origPens, q.range.lo = r.lo) ∧
        (∀ q ∈ h.origPens, q.range.hi ≤ r.hi) ∧
        (∃ q ∈ h.origPens, q.range.hi = r.hi)

theorem traceHull_toSeg_extrema (pens : List (Pen P)) (start : Nat) :
    ∀ h ∈ traceHull pens start,
      ∃ seg : Seg P, h.toSeg? = some seg ∧
        (∀ q ∈ h.origPens, seg.range.lo ≤ q.range.lo) ∧
        (∃ q ∈ h.origPens, q.range.lo = seg.range.lo) ∧
        (∀ q ∈ h.origPens, q.range.hi ≤ seg.range.hi) ∧
        (∃ q ∈ h.origPens, q.range.hi = seg.range.hi)

theorem traceHull_confirmed_eq_reduced_of_le_ten (pens : List (Pen P)) (start : Nat)
    (hlen : (pens.drop start).length ≤ 10) :
    ∀ h ∈ traceHull pens start,
      h.row.seg.endedBy.isSome = true →
      h.actualRange = some h.row.seg.toSeg.range

```

### C 项 26 组判例已确认段区间内核定理（28 条）

文件：`NEW4/ChanTest/ComboHullCases.lean`，命名空间：`FM33.Table2474.ComboHullCases`。

```lean
theorem hull_confirmed_79_upper :
    confirmedHullSummaries q79_upper =
      [some ⟨0, 3, .down, .noGap, 9, 4, 4, 9, 4, 9, true, true⟩,
       some ⟨3, 8, .up,   .noGap, 4, 11, 4, 11, 4, 12, true, false⟩]

theorem hull_confirmed_79_lower :
    confirmedHullSummaries q79_lower =
      [some ⟨0, 3, .down, .noGap, 11, 2, 2, 11, 2, 11, true, true⟩]

theorem hull_all_79_lower :
    allHullSummaries q79_lower =
      [some ⟨0, 3, .down, some .noGap, 11, 2, 2, 11, 2, 11, true, true⟩,
       some ⟨3, 10, .up,  none,        2, 8, 2, 8,  2, 10, true, false⟩]

theorem hull_confirmed_79_lower_mod :
    confirmedHullSummaries q79_lower_mod =
      [some ⟨0, 3, .down, .noGap, 11, 2, 2, 11, 2, 11, true, true⟩,
       some ⟨3, 8, .up,   .noGap, 2, 9, 2, 9, 2, 10, true, false⟩]

theorem hull_confirmed_79_upper_nt1 :
    confirmedHullSummaries q79_upper_nt1 =
      [some ⟨0, 3, .down, .noGap, 9, 4, 4, 9, 4, 9, true, true⟩,
       some ⟨3, 8, .up,   .noGap, 4, 11, 4, 11, 4, 12, true, false⟩]

theorem hull_confirmed_79_upper_nt2 :
    confirmedHullSummaries q79_upper_nt2 =
      [some ⟨0, 3, .down, .noGap, 18, 8, 8, 18, 8, 18, true, true⟩,
       some ⟨3, 8, .up,   .noGap, 8, 22, 8, 22, 8, 24, true, false⟩]

theorem hull_confirmed_81_1a : confirmedHullSummaries q81_1a = []

theorem hull_confirmed_81_1b : confirmedHullSummaries q81_1b = []

theorem hull_confirmed_81_1c : confirmedHullSummaries q81_1c = []

theorem hull_confirmed_81_1d : confirmedHullSummaries q81_1d = []

theorem hull_confirmed_81_1e : confirmedHullSummaries q81_1e = []

theorem hull_confirmed_81_1f : confirmedHullSummaries q81_1f = []

theorem hull_confirmed_81_1g :
    confirmedHullSummaries q81_1g =
      [some ⟨0, 3, .up,   .secondFractal, 0, 9, 0, 9, 0, 9, true, true⟩,
       some ⟨3, 6, .down, .noGap,         9, 5, 5, 9, 5, 9, true, true⟩]

theorem hull_confirmed_81_1h :
    confirmedHullSummaries q81_1h =
      [some ⟨0, 3, .up,   .secondFractal, 0, 9, 0, 9, 0, 9, true, true⟩,
       some ⟨3, 6, .down, .noGap,         9, 5, 5, 9, 5, 9, true, true⟩]

theorem hull_confirmed_81_1i :
    confirmedHullSummaries q81_1i =
      [some ⟨0, 3, .up,   .secondFractal, 0, 10, 0, 10, 0, 10, true, true⟩,
       some ⟨3, 6, .down, .noGap,         10, 5, 5, 10, 5, 10, true, true⟩]

theorem hull_confirmed_81_2a : confirmedHullSummaries q81_2a = []

theorem hull_confirmed_81_2b : confirmedHullSummaries q81_2b = []

theorem hull_confirmed_81_2c : confirmedHullSummaries q81_2c = []

theorem hull_confirmed_81_2d : confirmedHullSummaries q81_2d = []

theorem hull_confirmed_81_2e : confirmedHullSummaries q81_2e = []

theorem hull_confirmed_81_2f : confirmedHullSummaries q81_2f = []

theorem hull_confirmed_81_2g :
    confirmedHullSummaries q81_2g =
      [some ⟨0, 3, .up,   .secondFractal, 0, 8, 0, 8, 0, 8, true, true⟩,
       some ⟨3, 6, .down, .noGap,         8, 3, 3, 8, 3, 8, true, true⟩]

theorem hull_confirmed_81_2h :
    confirmedHullSummaries q81_2h =
      [some ⟨0, 3, .up,   .secondFractal, 0, 8, 0, 8, 0, 8, true, true⟩,
       some ⟨3, 6, .down, .noGap,         8, 3, 3, 8, 3, 8, true, true⟩]

theorem hull_confirmed_81_2i :
    confirmedHullSummaries q81_2i =
      [some ⟨0, 3, .up,   .secondFractal, 0, 9, 0, 9, 0, 9, true, true⟩,
       some ⟨3, 6, .down, .noGap,         9, 3, 3, 9, 3, 9, true, true⟩]

theorem hull_confirmed_78_52 : confirmedHullSummaries q78_52 = []

theorem hull_confirmed_67_28_up :
    confirmedHullSummaries q67_28_up =
      [some ⟨0, 3, .up, .noGap, 2, 9, 2, 9, 2, 9, true, true⟩]

theorem hull_confirmed_67_28_down :
    confirmedHullSummaries q67_28_down =
      [some ⟨0, 3, .down, .noGap, 8, 1, 1, 8, 1, 8, true, true⟩]

theorem hull_confirmed_all26_counts :
    let xs := all26ConfirmedHulls
    xs.length = 23 ∧
    (xs.countP fun o => match o with
      | some s => decide (s.reducedLo ≠ s.actualLo ∨ s.reducedHi ≠ s.actualHi)
      | none => true) = 4 ∧
    (xs.countP fun o => match o with
      | some s => !s.startIsActualExt
      | none => true) = 0 ∧
    (xs.countP fun o => match o with
      | some s => !s.endIsActualExt
      | none => true) = 4

```

### C 项最短见证内核定理（6 条）

文件：`NEW4/ChanTest/ComboHullWitnesses.lean`，命名空间：`FM33.Table2474.ComboHullWitnesses`。

```lean
theorem shortest_confirmed_hull_diff_11_up_bare :
    let ps := FM33.Eval.fromDir .up v_hull_conf_11_up
    FM33.Eval.loyal v_hull_conf_11_up ps = true ∧
    ps.length = 11 ∧
    summarizeBare ps =
      [some ⟨0, 3, .up,   some .noGap, 0, 4, 0, 4⟩,
       some ⟨3, 8, .down, some .noGap, 1, 4, 0, 4⟩,
       some ⟨8, 11, .up,  none,        1, 5, 1, 5⟩]

theorem shortest_confirmed_hull_diff_11_up_real :
    let ps := pensOfRat (toRatList v_hull_conf_11_up)
    penSummaryRat ps = expectedSummaryRat .up (toRatList v_hull_conf_11_up) ∧
    ps.length = 11 ∧
    confirmedHullSummaries ps =
      [some ⟨0, 3, .up,   .noGap, 0, 4, 0, 4, 0, 4, true, true⟩,
       some ⟨3, 8, .down, .noGap, 4, 1, 1, 4, 0, 4, true, false⟩]

theorem shortest_confirmed_hull_diff_11_dn_sweep_bare :
    let ps := FM33.Eval.fromDir .down v_hull_conf_11_dn_sweep
    FM33.Eval.loyal v_hull_conf_11_dn_sweep ps = true ∧
    ps.length = 11 ∧
    summarizeBare ps =
      [some ⟨0, 3, .down, some .noGap, 0, 2, 0, 2⟩,
       some ⟨3, 8, .up,   some .noGap, 0, 4, 0, 5⟩,
       some ⟨8, 11, .down, none,       0, 4, 0, 4⟩]

theorem shortest_confirmed_hull_diff_11_dn_sweep_real :
    let ps := pensOfRat (toRatList v_hull_conf_11_dn_sweep)
    penSummaryRat ps = expectedSummaryRat .down (toRatList v_hull_conf_11_dn_sweep) ∧
    ps.length = 11 ∧
    confirmedHullSummaries ps =
      [some ⟨0, 3, .down, .noGap, 2, 0, 0, 2, 0, 2, true, true⟩,
       some ⟨3, 8, .up,   .noGap, 0, 4, 0, 4, 0, 5, true, false⟩]

theorem shortest_open_hull_diff_8_up_bare :
    let ps := FM33.Eval.fromDir .up v_hull_open_8_up
    FM33.Eval.loyal v_hull_open_8_up ps = true ∧
    ps.length = 8 ∧
    summarizeBare ps =
      [some ⟨0, 3, .up,   some .noGap, 0, 3, 0, 3⟩,
       some ⟨3, 8, .down, none,        1, 3, 0, 3⟩]

theorem shortest_open_hull_diff_8_up_real :
    let ps := pensOfRat (toRatList v_hull_open_8_up)
    penSummaryRat ps = expectedSummaryRat .up (toRatList v_hull_open_8_up) ∧
    ps.length = 8 ∧
    confirmedHullSummaries ps =
      [some ⟨0, 3, .up, .noGap, 0, 3, 0, 3, 0, 3, true, true⟩] ∧
    allHullSummaries ps =
      [some ⟨0, 3, .up,   some .noGap, 0, 3, 0, 3, 0, 3, true, true⟩,
       some ⟨3, 8, .down, none,        3, 1, 1, 3, 0, 3, true, false⟩]

```

## 六、没做完或证不出的

按严格诚实口径，列出本步证伪、未覆盖或按任务边界未做之处：

1. **B 项不加限定的双向命题为假，无法按原字面证成**。如第三节所证，原命题在两处严格不成立：存在起点与转折点 P 价位并列的反向笔时逆向不成立（6 笔最短反例 `v_tie_6`）；若把「组合候选的并入规则」理解为包含 M4b 第二步 `sweep` 的完整 `reduceB`，即使完全无并列正向也不成立（8 笔最短反例 `v_sweep_8`）。本步如实给出两类理论最短内核反例，并在限定为首笔包含约化（`Absorb.reduce` 与纯前向 `cutForward`）下给出无条件正向、无并列双向充要、以及补入 `p.start ≠ P` 后的无条件双向充要定理。
2. **B 项旧教义等价限于第一种情况单点判据**。定理 `rule71After_iff_oldCase1Single` 覆盖指定转折点 P 的旧教义 §7.1 第 4 条单点状态机（含 R1、Tie1 与 R2 窗成员保留），未证整条轨迹 `OldDoctrine.trace` 与 `segmentTrace .main` 等价（二者在多段整条轨迹上本不等价，差在前段合并策略、有缺口时的 §4 G-4 `closedByC` 与 §7.1 第 8 条未决第二种封段）。
3. **B 项仅处理第一种情况（无缺口）**。有特征序列缺口的第二种情况不在本项调和定理范围内。
4. **C.4 在「至多 10 笔」域内不存在已确认段见证**。价格 0 至 5、1 至 10 笔全枚举得 `0 / 749,072`；一般定理 `traceHull_confirmed_eq_reduced_of_le_ten` 证明对任意线性序价位 `P` 与任意至多 10 笔的笔列都不可能出现已确认段约化区间与实际区间不等。为此本步补充跑完了 11 笔全枚举（价位 0 至 5，双向 `8,854,588` 条链），在理论最短长度 11 笔处给出两条最短内核见证（`cutAt` 与 `sweep` 通道各一），并附 8 笔开放尾段对照见证。
5. **未重复证明组合候选及其 `ComboHull` 包装的延拓稳定性**。按任务分工，组合候选延拓稳定与三处变体由并行目录 `/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-stability/` 负责，本步未触碰该目录也未重复其证明；`traceHull_rows_eq_combo` 已固定 `ComboHull` 切点与组合候选逐点相同。
6. **C.3 仅作主干影响面分析，未改写 `Chan/Defs`**。按铁律保持 `Chan/Defs` 与固定提交逐字节一致，未在主干中落地 `Segment.toSeg` 或 `standardizeSegment` 的接入改动。

## 七、产物清单与 sha256、`Chan/Defs` 摘要、日志位置与镜像同步

### 7.1 产物目录与关键日志位置

- 工作目录：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step3/`
- 沙盒执行脚本：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step3/run.sh`（通过 `sandbox-exec` 限制写权限仅在本工作目录，`TMPDIR` 指向本目录 `tmp/`）
- 完整报告：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step3/REPORT.md`
- 预热构建日志：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step3/logs/warmup-build.log`
- 最终干净构建日志（`./run.sh lake build --wfail --no-ansi`，3728 jobs，0 错误 0 警告）：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step3/build-wfail.log`
- 全部 87 条新增公开定理公理审计脚本与日志（0 非标准公理，全在 `{propext, Classical.choice, Quot.sound}` 子集内）：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step3/drafts/CheckStep3Axioms.lean`、`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step3/AXIOMS.log`
- C.4 全枚举日志：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step3/logs/combo-hull-enum-10.log`（1 至 10 笔双向）、`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step3/logs/combo-hull-enum-11.log`（11 笔双向）
- 固定提交原文摘本目录（提交 `d30836a667445adfa75ea4193db4a38af032f03f` 的第 67、71、78、79、81 课）：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step3/sources/`
- 校验清单：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step3/Defs.before.sha256`、`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step3/Defs.after.sha256`、`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step3/Sources.sha256`

### 7.2 `Chan/Defs` 逐字节校验摘要

`Defs.before.sha256` 与 `Defs.after.sha256`（涵盖 `NEW4/Chan/Defs/` 下全部 27 份 `.lean` 文件）经 `diff -u` 比对为零差异，且与第一步产物 `fm33-pre-2474-table/Defs.after.sha256` 完全一致。两份清单文件本身的 sha256 均为：

```text
094bf22a1225867e1d0938bf6e706bf8e24a5f017b917f13d610341ff7182bd7  Defs.before.sha256
094bf22a1225867e1d0938bf6e706bf8e24a5f017b917f13d610341ff7182bd7  Defs.after.sha256
```

与第一步目录 `fm33-pre-2474-table/NEW4`（排除 `.lake`）做 `diff -rq` 确认全部既有文件零改动，仅存在本步新增的 7 份 `.lean` 文件。

### 7.3 本步新增产物 sha256 清单（同步存盘于 `Sources.sha256`）

```text
cdeb2a073a98e9a4f48551b9a0692b426370f90e312d23bd3355f5087525ddf3  NEW4/ChanTest/Table2474Fields.lean
cb60b60f6ad89c9cefe388ece62549cd7025fa72f6c917ec5e09685509cc3518  NEW4/ChanExplore/Reconcile7179.lean
64299b7ac20139febb5a76252c14a6c4efa599a22ae3fc34447cb599b57c42a4  NEW4/ChanTest/Reconcile7179Witnesses.lean
9166a1156b4b4f51f92d8eaa431e44c854bbd17adcc63669ac5e9f8ac26edaab  NEW4/ChanExplore/ComboHull.lean
3b290f2fea840fc9dba043418ef6be862e94fc9fa5e8626791bc0af5ab9dbf58  NEW4/ChanTest/ComboHullCases.lean
2bae265fc195271c2ce0ce62103977de912576f4a131411fba50295eb88b05fa  NEW4/ChanTest/ComboHullEnum.lean
003103e722d69030c663c4ead5249fc7f6b7b90185153d5741b18cb340c3ca94  NEW4/ChanTest/ComboHullWitnesses.lean
d7d72ddf8bbc2ae0a607c3935a41b8f48ec8de983565a6c7d02aa58f3f791953  drafts/CheckStep3Axioms.lean
b0c49a0997e12d50d63a61010f5eda193b330ecf96ff15eee86abc06937b9fe9  run.sh
0a49f04c621354afd4906bcaf2b3b0d3aec376a0843ebb8afa5e52467fdb898b  AXIOMS.log
83d91110c9eee74187234cef08d832bc8b9142af38f878a17780299842c00412  build-wfail.log
996044039b15d598cb6aa945ae374476cab9131113e6dfde9bc825c6bf1862dc  logs/combo-hull-enum-10.log
d4b5ca55c43bca278fa7659cd504a84ceb55e409e312a3e097c0c796edac0978  logs/combo-hull-enum-11.log
094bf22a1225867e1d0938bf6e706bf8e24a5f017b917f13d610341ff7182bd7  Defs.before.sha256
094bf22a1225867e1d0938bf6e706bf8e24a5f017b917f13d610341ff7182bd7  Defs.after.sha256
```

### 7.4 镜像同步

本目录通过 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "2474-step3"` 同步至远端孤立分支 `wip/fm-pre-research-mirror`（相对路径 `pre-research/fm33-pre-2474-step3/`）。因提交哈希依赖本文件内容，实际生成的镜像提交 SHA 见收尾回报（亦可在镜像检出用 `git log -1 --diff-filter=A --format=%H -- pre-research/fm33-pre-2474-step3/REPORT.md` 查询）。
