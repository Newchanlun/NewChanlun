# 票 #2474 第四步报告：原始笔线段门与结构缺陷分析

基线提交：`d30836a667445adfa75ea4193db4a38af032f03f`
工作目录：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step4/`

## 一、结论汇总

1. **A 项（现象范围与理论分界）**：
   - 在全部 7 个被检算法（以及附加对照组 C3 M4a 与 `ComboNoSweep`）之间存在一道清晰的理论相变边界：
     - **不并确认笔（C1 现行主线、8b 旧教义对照臂、C3 仅首笔并入、`ComboNoSweep`）**与**确认笔只并紧邻一根（D3 `sweep1`）**：全部在 Lean 4 内核证得加强版一般定理 `RawValidAll`（含未完成末段在内，所有输出段的原始笔切片恒通过主干 `segmentOfPens`）。特别是 `FM33.Step4.D3.d3_rawValidAll` 证明了单次确认笔并入（`sweep1`）永远不会造出原始前三笔无公共交的段。
     - **确认笔递归连续向后吞并（C4 M4b、C7 组合候选、D1、D2）**：均不满足 `RawValid`，且四者共享同一 16 笔受检 K 线最短内核反例 `vv16`（确认七笔段 `6→13 N`，原始前三笔 `[4,12]`、`[0,12]`、`[0,2]` 无公共交；内核定理见 `Step4Witnesses.lean`）。
   - **全量与随机长样本统计**：
     - 全量枚举（价位 0 至 5，至多 11 笔，双向共 **12,377,622** 条链，其中 `n = 1..10` 为 3,523,034 条，`n = 11` 为 8,854,588 条，`invalid = 0`）：全部算法在已确认段与未完成末段上的 `RawValid` 违反数均为 **`0`**（原因见 4.4 节：产生开放段违反至少需 13 笔，产生已确认段违反至少需 16 笔）。
     - 随机更长样本（`n = 12..24`，价位 0..8 与 0..16 各 104,000 条，双向合计 **208,000** 条链）：C1、8b、C3、D3 违反均为 `0`；C4、C7、D1、D2 各自在已确认段中均恰有 **7 条违反**（P8 占 5 条、P16 占 2 条；段违反率约 **0.00352% 至 0.00365%**，有确认段链违反率约 **0.00554% 至 0.00572%**），在未完成末段中均恰有 **11 条违反**（P8 占 8 条、P16 占 3 条，占未完成段 **0.00650%**）。所有违反 **100% 仅由「原始前三笔无公共交」造成**，偶数笔、顶不高于底、共端链三项违规数全部为 `0`。
2. **B 项（加门候选）**：
   - 在 `ComboGate.lean` 实现两个必选加门候选 `ComboGateNext`（切点原始前三笔有公共交）与 `ComboGateBoth`（再加被确认段原始切片通过 `segmentOfPens`），另附对比门 `ComboGateCur`（仅检被确认段原始切片）。
   - **共端链等价**：内核定理 `comboGateBoth_eq_comboGateNext_of_chain` 证得在任意共端链与合法起点上，`ComboGateBoth` 与 `ComboGateNext` 逐行恒等（差异仅在非共端链上 `ComboGateBoth` 仍无条件保 `RawValid`）。
   - **26 组判例与 R2 三类得分**：三个加门候选与组合候选 7 逐格 0 差异；R2 口径得分均为实画四图 **4/4**、正文明确讨论五改图 **5/5**（合称图及正文情形 **9/9**）、其余派生 **17/17**、全表 **26/26**（`decide +kernel`）。
   - **`RawValid`**：`ComboGateNext`（共端链下）与 `ComboGateBoth`（无条件保 `RawValid`，共端链下保 `RawValidAll`）全部证得 `RawValidAll` 一般定理；`ComboGateCur` 无条件保 `RawValid`，但不保开放尾段 `RawValidAll`。
   - **延拓稳定与良构**：三个加门候选全部在 Lean 内核证得一般延拓稳定定理（任意线序、共端链与双向几何、允许并列）、燃料无关确定性定理、良构性定理与 `ComboHull` 实际区间极值定理；全量 12,377,622 条链与 208,000 条随机长链全前缀检查均 `rewrites = 0`。
   - **一致域边界**：「组合候选 7 已确认段本来就 `RawValid` 时，加门候选与其相同」对 `ComboGateNext` 与 `ComboGateBoth` **不成立**（13 笔内核反例 `vv13`，因未完成尾段 `6→13 O` 原始前三笔无交导致切点 6 被拒收）；对二者成立的精确充分条件是组合候选全部已确认段切点满足 `rawStartValid`（推论：全段满足 `RawValidAll` 且末段未完成）；对附加对照门 `ComboGateCur` 则无条件成立。
3. **C 项（16 笔见证成因）**：
   - 首笔并入（`cutAt`）不能单独造成该缺陷（定理 `absorb_m4a_rawValidAll` 与 `comboNoSweep_rawValidAll`）；确认笔单次并入（`sweep1`）亦不能造成该缺陷（定理 `d3_rawValidAll`）；**确认笔递归连续至少两次并入（`sweep`）可单独造成该缺陷**（16 笔内核见证 `ps16_sweep_alone_causes_violation` 中全程 `cut.extra = 0`，仅第 1 段确认笔经两次 `sweep` 删 4 笔即造成缺陷段 `6→13 N`）。
4. **D 项（原文核对，只陈述不裁）**：
   - 经固定提交 `d30836a667445adfa75ea4193db4a38af032f03f` 正本四步核对：`062:26` 断言「至少三笔」；`065:48` 与 `065:50` 断言「前三笔必须有重叠」与「至少三笔」；`077:62` 断言「至少三笔」与「单数笔」（紧邻 `077:64` 复述「开始三笔必须有重合」）；`078:20` 断言「顶高于底」。
   - 原文无直接话规定第 79 课包含合并之后 `065:48` 所称「前三笔」是指原始笔还是合并后元素；第 79 课两幅原图（及正文改图）全部段的原始前三笔公共交均非空（内核定理 `lesson79_all_segs_rawValid`）。

## 二、A 项表

性质定义见 `NEW4/ChanExplore/RawValid.lean`：`RawValid pens rs` 要求 `rs` 中每条已确认段 `(s, e, some r)` 的原始切片 `rawSlice pens s e` 不越界且 `(segmentOfPens s (some r) (rawSlice pens s e)).isSome = true`；加强版 `RawValidAll` 同时约束未完成末段。

### 2.1 七个被检算法（附 C3 与 `ComboNoSweep` 对照）总表

| 算法 | 理论判定（一般定理或最短内核反例） | 全量 `n = 1..11`（价位 0..5，双向共 12,377,622 链）确认段违反 / 总确认段 | 随机长样本 `n = 12..24`（P8 + P16 共 208,000 链）确认段违反 / 总确认段（占比） | 随机长样本有确认段链违反 / 总链（占比） | 确认段分项（前三笔无交 / 偶数笔 / 顶不高于底 / 其他） | 随机长样本未完成末段违反 / 总开放段（占比，分项） |
|:---|:---|:---|:---|:---|:---|:---|
| 现行主线 `C1` | **成立**（一般定理 `main_rawValid` / `segmentTrace_rawValidAll`，无前提） | `0 / 4,182,336` (0%) | `0 / 206,199` (0.00000%) | `0 / 117,378` (0.00000%) | `0 / 0 / 0 / 0` | `0 / 169,175` (0.00000%，全 0) |
| 旧教义对照臂 `8b` | **成立**（一般定理 `oldDoctrine_8b_rawValid` / `oldDoctrine_rawValidAll`，无前提） | `0 / 4,173,370` (0%) | `0 / 204,347` (0.00000%) | `0 / 114,783` (0.00000%) | `0 / 0 / 0 / 0` | `0 / 169,175` (0.00000%，全 0) |
| 候选 4 `M4b` | **不成立**（16 笔内核反例 `c4_rawValid_counterexample`，受检 K 线 `vv16`） | `0 / 3,280,688` (0%) | `7 / 194,700` (0.00360%) | `7 / 124,979` (0.00560%) | `7 / 0 / 0 / 0` | `11 / 169,175` (0.00650%，`11/0/0/0`) |
| 组合候选 7 `Combo` | **不成立**（16 笔内核反例 `c7_rawValid_counterexample`，受检 K 线 `vv16`） | `0 / 3,284,380` (0%) | `7 / 197,104` (0.00355%) | `7 / 125,495` (0.00558%) | `7 / 0 / 0 / 0` | `11 / 169,175` (0.00650%，`11/0/0/0`) |
| 变体 `D1`（K 线式特征包含） | **不成立**（16 笔内核反例 `d1_rawValid_counterexample`，受检 K 线 `vv16`） | `0 / 3,296,170` (0%) | `7 / 198,904` (0.00352%) | `7 / 126,419` (0.00554%) | `7 / 0 / 0 / 0` | `11 / 169,175` (0.00650%，`11/0/0/0`) |
| 变体 `D2`（并入后判缺口） | **不成立**（16 笔内核反例 `d2_rawValid_counterexample`，受检 K 线 `vv16`） | `0 / 3,227,886` (0%) | `7 / 191,599` (0.00365%) | `7 / 122,310` (0.00572%) | `7 / 0 / 0 / 0` | `11 / 169,175` (0.00650%，`11/0/0/0`) |
| 变体 `D3`（确认笔只并紧邻一根 `sweep1`） | **成立**（一般定理 `d3_rawValid` / `d3_rawValidAll`，共端链 + 双向几何） | `0 / 3,298,264` (0%) | `0 / 202,466` (0.00000%) | `0 / 125,495` (0.00000%) | `0 / 0 / 0 / 0` | `0 / 169,175` (0.00000%，全 0) |
| 附：候选 3 `M4a`（仅首笔并入） | **成立**（一般定理 `absorb_m4a_rawValid` / `absorb_m4a_rawValidAll`，共端链） | `0 / 3,463,132` (0%) | `0 / 219,653` (0.00000%) | `0 / 124,979` (0.00000%) | `0 / 0 / 0 / 0` | `0 / 169,175` (0.00000%，全 0) |
| 附：`ComboNoSweep`（组合去 `sweep`） | **成立**（一般定理 `comboNoSweep_rawValid` / `comboNoSweep_rawValidAll`，共端链） | 未单列枚举（由定理恒 0） | 未单列枚举（由定理恒 0） | 未单列枚举（由定理恒 0） | `0 / 0 / 0 / 0` | 恒 0（由定理） |

### 2.2 全量枚举与随机样本分批次明细

1. **全量枚举（价位 0 至 5，双向，严格交替整数顶点序列，逐条校验 `loyal = true` 且与 DP 理论计数一致，`invalid = 0`）**：
   - `n = 1..10`（日志 `logs/step4-exhaust-10.log`，总计 **3,523,034** 条链，含未完成段 3,320,990 条）：C1 确认段 961,448，C8b 958,868，C3 768,568，C4 748,536，C7 749,072，D1 751,072，D2 736,540，D3 749,072；全部算法确认段与开放段违反均为 `0`。
   - `n = 11`（日志 `logs/step4-exhaust-11.log`，UP 与 DN 各 4,427,294 条，双向对称合并总计 **8,854,588** 条链，含未完成段 8,374,630 条）：C1 确认段 3,220,888，C8b 3,214,502，C3 2,694,564，C4 2,532,152，C7 2,535,308，D1 2,545,098，D2 2,491,346，D3 2,549,192；全部算法确认段与开放段违反均为 `0`。
   - 两段合并即得表 2.1 中 `n = 1..11` 合计 **12,377,622** 条链（开放段 11,695,620 条），全 0 违反。
2. **随机更长样本（日志 `logs/step4-random.log`，`n = 12..24` 每长度每方向 4,000 条，`invalid = 0`）**：
   - **批次 P8（价位 0..8，104,000 条链，含开放段 87,700 条）**：
     - C4：`5/91,994` 确认段违反（5 链），`8/87,700` 开放段违反；
     - C7：`5/92,895` 确认段违反（5 链），`8/87,700` 开放段违反；
     - D1：`5/93,802` 确认段违反（5 链），`8/87,700` 开放段违反；
     - D2：`5/90,223` 确认段违反（5 链），`8/87,700` 开放段违反；
     - C1、C8b、C3、D3、GateNext、GateBoth 全部 `0` 确认段违反、`0` 开放段违反；GateCur `0` 确认段违反、`13/87,700` 开放段违反。
     - P8 样本最短确认段违反为 17 笔向下链 `v = [6,3,8,0,3,0,6,4,8,7,8,4,6,0,4,2,6,1]`（`bad = (6→13 N)`），最短开放段违反为 15 笔向下链 `v = [4,3,4,1,5,2,4,1,5,3,8,7,8,3,4,1]`（`bad = (8→15 O)`）。
   - **批次 P16（价位 0..16，104,000 条链，含开放段 81,475 条）**：
     - C4：`2/102,706` 确认段违反（2 链），`3/81,475` 开放段违反；
     - C7：`2/104,209` 确认段违反（2 链），`3/81,475` 开放段违反；
     - D1：`2/105,102` 确认段违反（2 链），`3/81,475` 开放段违反；
     - D2：`2/101,376` 确认段违反（2 链），`3/81,475` 开放段违反；
     - C1、C8b、C3、D3、GateNext、GateBoth 全部 `0` 确认段违反、`0` 开放段违反；GateCur `0` 确认段违反、`5/81,475` 开放段违反。
     - P16 样本最短确认段违反为 18 笔向下链 `v = [9,5,12,2,8,2,9,4,15,10,15,5,8,1,11,1,16,9,12]`（`bad = (6→13 N)`），最短开放段违反为 17 笔向上链 `v = [13,14,8,16,12,16,12,16,4,14,1,2,1,8,7,10,8,15]`（`bad = (8→17 O)`）。
   - 另在 `drafts/SearchD3.lean` 专项对抗测试中，对 125,000 条 `n = 16..28` 标准及高平顶对抗长链（D3 合计 152,549 条确认段与 110,373 条开放段）实测：C7 检出 6 条确认段违反与 11 条开放段违反，D3 全部 `0` 违反，与定理 `d3_rawValidAll` 完全一致。

## 三、B 项：加门候选的设计与六小项核验

本步在不改动既有候选（`Combo.lean`、`Absorb*.lean`、`OldDoctrine.lean` 等）与 `Chan/Defs` 的前提下，于 `NEW4/ChanExplore/ComboGate.lean` 定义统一原始笔门骨架 `atTimeGate` / `winnerGate` / `walkGate` / `traceGate` / `traceGateHull`，提供两个必选加门候选与一个附加对照门：

- **`ComboGateNext`（`traceGateNext` / `runGateNext`）**：在候选判定 `atTimeGate` 中增加原始笔转折起点门 `rawStartValid origPens (pos n)`，要求被确认段终点（即下一段起点，原下标 `pos n`）起的原始前三笔存在且有公共交（`overlapsList a.range [b.range, c.range]`）。
- **`ComboGateBoth`（`traceGateBoth` / `runGateBoth`）**：在 `ComboGateNext` 的转折起点门之外，再增加当前被确认段原始切片门 `rawSliceValid origPens (pos 0) (pos n) (some r)`，要求当前段覆盖的原始笔切片 `[pos 0, pos n)` 直接通过主干 `segmentOfPens`。
- **附：`ComboGateCur`（`traceGateCur` / `runGateCur`，附加对照门）**：仅检查当前被确认段原始切片通过 `segmentOfPens`，不检查下一段起点原始前三笔。用于对照检验「若仅堵住被确认段本身、不提前在转折点拦截，开放尾段与一致域会如何表现」。

**关键等价关系**：定理 `FM33.ComboGate.comboGateBoth_eq_comboGateNext_of_chain` 已在 Lean 内核严格证明：对任意满足共端链（`origPens.IsChain links`）的原始笔列与任意合法起点 `start ≤ origPens.length`，`traceGateBoth origPens start = traceGateNext origPens start` 逐行恒等。二者差异仅体现在非共端链输入上，`ComboGateBoth` 仍能无条件保证已确认段 `RawValid`（`comboGateBoth_rawValid_uncond`）。

---

### 3.1 加门候选一：`ComboGateNext`

#### 3.1.1 26 组全表逐格内核求值与 R2 三类口径得分

在全部 26 组未缩放有理数输入（经受检 `klineNormalize ⟨.up⟩` 与 `parsePens oldPenRule` 解析，全部位于 `NEW4/ChanTest/Step4Table26.lean`）上，逐格以 `decide +kernel` 证得 `runGateNext q* 0 = runC7 q* 0`（26 组 0 格差异，全表逐格与组合候选 7 完全一致）：

- 第 79 课 5 组（`q79_upper`、`q79_lower`、`q79_lower_mod`、`q79_upper_nt1`、`q79_upper_nt2`）：5/5 与组合候选 7 逐格一致；
- 第 81 课图一 9 组（`q81_1a` 至 `q81_1i`）：9/9 与组合候选 7 逐格一致；
- 第 81 课图二 9 组（`q81_2a` 至 `q81_2i`）：9/9 与组合候选 7 逐格一致；
- 三组规则构造例（`q78_52`、`q67_28_up`、`q67_28_down`）：3/3 与组合候选 7 逐格一致。

按独审 R2 三类口径，内核定理 `FM33.Step4.Table26.score_r2_gateNext` 给出精确得分：

| 口径类别 | 包含输入 | `ComboGateNext` 得分 | 组合候选 7 得分 | 差异 |
|:---|:---|---:|---:|---:|
| 实画四图 | 79 上、79 下、81 图一等高、81 图二等高 | **4 / 4** | 4 / 4 | 0 |
| 正文明确讨论五个改图 | 79 下改、81 图一 `d/g`、81 图二 `d/g` | **5 / 5** | 5 / 5 | 0 |
| 合计：图及正文情形（A/B 级 9 判例） | 上述 9 组 | **9 / 9** | 9 / 9 | 0 |
| 其余派生与规则构造 | 79 无并列 2 组、81 图一二各 6 组、78/67 三组 | **17 / 17** | 17 / 17 | 0 |
| 全表合计 | 全部 26 组 | **26 / 26** | 26 / 26 | 0 |

#### 3.1.2 `RawValid` 定理

已证明加强版一般定理 `FM33.ComboGate.comboGateNext_rawValidAll` 与推论 `FM33.ComboGate.comboGateNext_rawValid`（见 `NEW4/ChanExplore/ComboGateWellFormed.lean`）：对任意满足共端链（`origPens.IsChain links`）的原始笔列与合法起点 `start ≤ origPens.length`，`runGateNext origPens start` 输出的**每一条段（含未完成末段）**覆盖的原始笔切片全部通过主干 `segmentOfPens`。

实测核验：在全量枚举（价位 0 至 5，`n = 1..11` 合计 12,377,622 条链，含 3,284,380 条已确认段与 11,695,620 条开放尾段）与随机长样本（`n = 12..24`，P8 与 P16 合计 208,000 条链，含 197,082 条已确认段与 169,175 条开放尾段）上，已确认段与开放尾段违反数均为 `0`。

#### 3.1.3 延拓稳定

1. **一般定理**：已证明 `FM33.ComboGate.comboGateNext_stable` 与 `FM33.ComboGate.comboGateNext_stable_append`（见 `NEW4/ChanExplore/ComboGateStable.lean`）：对任意线序、满足共端链与双向几何（允许并列）的原始笔列 `origPens`，以及任意起点 `start` 与前缀长度 `k`，均有 `confirmedRows (traceGateNext (origPens.take k) start) <+: confirmedRows (traceGateNext origPens start)`。证明机理在于 `gateNext` 仅依赖原始笔列在转折点 `pos n` 之后的三笔，且当工作列长至少 `n + 3` 时这三笔必落在前缀 `origPens.take k` 内（`prefixStable_gateNext`），而确认笔 `sweep` 改写余尾时的无赢家性质仍由 `ComboStable.rewrite_tail_no_winner81` 直接保证。
2. **枚举核验**：
   - 全量 `n = 1..10`（价位 0 至 5，双向共 3,523,034 条链，与第二步同口径，日志 `logs/step4-exhaust-10.log`）：`rewrites = 0`；
   - 全量 `n = 11`（价位 0 至 5，双向共 8,854,588 条链，核验 `n = 10 → 11` 全部延拓步，日志 `logs/step4-exhaust-11.log`）：`rewrites = 0`（连同 `n = 1..10` 合计 12,377,622 条链全 0 改写）；
   - 随机长样本 `n = 12..24` 全前缀检查（208,000 条链，日志 `logs/step4-random.log`）：`rewrites = 0`。

#### 3.1.4 良构与确定性

- **燃料无关性与确定性**：定理 `FM33.ComboGate.comboGateNext_deterministic`（由通用 `walkGate_fuel_indep` 实例化）无条件证明对任意 `fuel ≥ (origPens.drop start).length`，步进输出恒等于 `traceGateNext origPens start`，结果由输入唯一确定。
- **良构性**：定理 `FM33.ComboGate.comboGate_wellformed_uncond`（无前提）与 `FM33.ComboGate.comboGateNext_wellformed`（共端链前提）证明：每段工作笔数至少 3 笔且为奇数，原始顶点跨度满足 `start ≤ firstPen`、`firstPen + 3 ≤ endVertex ≤ origPens.length`、原始跨度 `(endVertex - firstPen) % 2 = 1` 为奇数，相邻段首尾相接且方向严格交替，首段起于 `start`，除末段外全部已确认。

#### 3.1.5 与组合候选的一致域与分歧统计

1. **「组合候选的已确认段本来就 `RawValid` 时两者相同」是否成立**：**不成立**。
   - **最短内核反例（13 笔）**：定理 `FM33.Step4.Witnesses.gateNext_both_disagree_when_combo_rawValid` 在 13 笔受检 K 线链 `vv13 = [0,10,2,16,8,16,4,12,0,2,1,10,6,14]` 上证得：组合候选 7 输出 `[(0→3 N), (3→6 N), (6→13 O)]`，其两条已确认段 `0→3 N` 与 `3→6 N` 全部通过主干 `segmentOfPens`（即 `RawValid ps13 (runC7 ps13 0)` 成立），但因未完成尾段 `6→13 O` 的原始前三笔 `[4,12], [0,12], [0,2]` 无公共交，`ComboGateNext` 在切点 6 拒收，输出 `[(0→3 N), (3→12 O)]`，与组合候选 7 发生分歧。
2. **成立的精确一致域定理**（见 `NEW4/ChanExplore/ComboGateWellFormed.lean`）：
   - 定理 `FM33.ComboGate.comboGateNext_eq_combo_of_cuts_rawStart`：若组合候选 7 输出的每条已确认段终点切点 `r.endVertex` 均满足 `rawStartValid origPens r.endVertex = true`，则 `traceGateNext origPens start = traceB81 origPens start` 逐行恒等。
   - 推论 `FM33.ComboGate.comboGateNext_both_eq_combo_of_rawValidAll_openLast`：若组合候选 7 输出的**全部段（含开放尾段）均满足 `RawValidAll`**，且其全部已确认段之后紧接的下一段起点均有对应输出段（特别地，当序列以未完成尾段结束时必然满足），则 `traceGateNext origPens start = traceB81 origPens start` 逐行恒等。
3. **分歧统计**：
   - 全量 `n = 1..10`（3,523,034 条链）与 `n = 11`（8,854,588 条链），合计 **12,377,622** 条链：`diffFull = 0`、`diffConf = 0`、`diffWhenC7RV = 0`、`diffWhenC7RVA = 0`；
   - 随机 P8（`n = 12..24`，104,000 条链）：`diffFull = 13`（占比 0.0125%），`diffConf = 13`，其中组合候选已确认段全 `RawValid` 却仍分歧 `diffWhenC7RV = 8`（全部因开放尾段原前三笔无交），而组合候选全段 `RawValidAll` 时 `diffWhenC7RVA = 0`。样本中最短分歧为 15 笔向下链 `v = [4,3,4,1,5,2,4,1,5,3,8,7,8,3,4,1]`（`C7=[(0→3 N),(3→8 N),(8→15 O)]` vs `GateNext=[(0→3 N),(3→14 O)]`）；
   - 随机 P16（`n = 12..24`，104,000 条链）：`diffFull = 5`（占比 0.0048%），`diffConf = 5`，`diffWhenC7RV = 3`，`diffWhenC7RVA = 0`。样本中最短分歧为 17 笔向上链 `v = [13,14,8,16,12,16,12,16,4,14,1,2,1,8,7,10,8,15]`；
   - 理论与构造最短分歧见证：13 笔 `vv13`（如上，`gateNext_both_disagree_when_combo_rawValid`）。

#### 3.1.6 `ComboHull` 实际区间定理

已证明 `FM33.ComboGate.traceGateNextHull_rows_eq`、`traceGateNextHull_cuts_eq`、`traceGateNextHull_bounds`、`traceGateNextHull_actualRange_extrema` 与 `traceGateNextHull_toSeg_extrema`（由通用 `traceGateHull_*` 实例化）：`traceGateNextHull` 保持原始划分行列表与切点不变，且每段附带的 `actualRange`（及 `toSeg?` 之 `range`）的 `lo` 精确等于该段覆盖的全部原始笔区间最低价、`hi` 精确等于最高价。

---

### 3.2 加门候选二：`ComboGateBoth`

由定理 `FM33.ComboGate.comboGateBoth_eq_comboGateNext_of_chain`，在任意共端链与合法起点上，`ComboGateBoth` 与 `ComboGateNext` 逐行恒等。六小项结果如下：

1. **26 组全表逐格求值与 R2 三类得分**：`NEW4/ChanTest/Step4Table26.lean` 中 26 条逐格 `decide +kernel` 定理证得与组合候选 7 零差异；内核定理 `score_r2_gateBoth` 证得实画四图 **4/4**、正文明确讨论五改图 **5/5**（合 **9/9**）、其余派生 **17/17**、全表 **26/26**。
2. **`RawValid` 定理**：
   - 无条件版 `FM33.ComboGate.comboGateBoth_rawValid_uncond`：**无需共端链前提**，对任意 `origPens` 与任意 `start`，所有已确认段均满足 `RawValid`；
   - 共端链加强版 `FM33.ComboGate.comboGateBoth_rawValidAll`：在共端链与合法起点下，全部输出段（含未完成末段）满足 `RawValidAll`。
   - 全量枚举与随机样本（合计 208,000 条长链）均 0 违反，且与 `ComboGateNext` 差值计数 `nextVsBothDiff = 0`。
3. **延拓稳定**：一般定理 `FM33.ComboGate.comboGateBoth_stable` 与 `comboGateBoth_stable_append` 成立（共端链 + 双向几何，允许并列）；全量 `n = 1..11`（12,377,622 条，日志 `logs/step4-exhaust-10.log` 与 `logs/step4-exhaust-11.log`）与随机 `n = 12..24`（208,000 条全前缀）均 `rewrites = 0`。
4. **良构与确定性**：定理 `comboGateBoth_deterministic`、`comboGate_wellformed_uncond`、`comboGateBoth_wellformed` 全部证毕。
5. **一致域与分歧统计**：
   - 「组合候选已确认段本来就 `RawValid` 时两者相同」同样**不成立**，同一 13 笔内核反例 `gateNext_both_disagree_when_combo_rawValid` 直接证伪；
   - 成立的充分条件由 `comboGateBoth_eq_combo_of_rawValid_and_cuts`（组合候选已确认段全 `RawValid` 且所有已确认段切点满足 `rawStartValid`）与 `comboGateNext_both_eq_combo_of_rawValidAll_openLast`（全段 `RawValidAll` 且末段未完成）严格给出；
   - 全量与随机分歧统计与 `ComboGateNext` 完全一致（P8 `diffFull=13, diffWhenC7RV=8, diffWhenC7RVA=0`；P16 `diffFull=5, diffWhenC7RV=3, diffWhenC7RVA=0`）。
6. **`ComboHull` 实际区间定理**：`traceGateBothHull_rows_eq`、`traceGateBothHull_cuts_eq`、`traceGateBothHull_bounds`、`traceGateBothHull_actualRange_extrema`、`traceGateBothHull_toSeg_extrema` 全部证毕。

---

### 3.3 附加对照门：`ComboGateCur`（仅检当前被确认段原始切片）

为对照揭示「仅拦截当前被确认段、不拦截转折点下一段起点」的精确后果，额外实现并核验 `ComboGateCur`：

1. **26 组全表与 R2 得分**：26 组逐格 `decide +kernel` 与组合候选 7 零差异；内核定理 `score_r2_gateCur` 证得实画 4/4、正文改图 5/5（合 9/9）、其余派生 17/17、全表 26/26。
2. **`RawValid` 与 `RawValidAll`**：
   - 已确认段：无条件定理 `FM33.ComboGate.comboGateCur_rawValid_uncond` 证得对任意输入均满足 `RawValid`；
   - 未完成末段：**不满足 `RawValidAll`**。在 16 笔见证 `vv16` 上输出 `[(0→3 N), (3→6 N), (6→15 O)]`，开放尾段 `6→15 O` 原始前三笔无公共交；在随机长样本中，P8 出现 `13/87,700` 条开放尾段违反（包括被拒收的 5 条确认段退回开放尾段以及原本的 8 条开放尾段），P16 出现 `5/81,475` 条开放尾段违反。
3. **延拓稳定**：一般定理 `FM33.ComboGate.comboGateCur_stable` 与 `comboGateCur_stable_append` 成立；全量 `n = 1..11`（12,377,622 条）与随机 208,000 条全前缀检查均 `rewrites = 0`。
4. **良构与确定性**：定理 `comboGateCur_deterministic`、`comboGateCur_wellformed` 全部证毕。
5. **一致域与分歧统计**：
   - 「组合候选的已确认段本来就 `RawValid` 时两者相同」对 `ComboGateCur` **无条件成立**，见定理 `FM33.ComboGate.comboGateCur_eq_combo_of_rawValid`（无需共端链、无需几何前提、无需开放尾段额外条件）。
   - 分歧统计：全量 `n = 1..11`（12,377,622 条）为 `0`；随机 P8 `diffFull = 5, diffConf = 5, diffWhenC7RV = 0`（最短分歧 17 笔）；随机 P16 `diffFull = 2, diffConf = 2, diffWhenC7RV = 0`（最短分歧 18 笔）；构造最短分歧为 16 笔 `vv16`。
6. **`ComboHull` 实际区间定理**：`traceGateCurHull_rows_eq`、`traceGateCurHull_cuts_eq`、`traceGateCurHull_bounds`、`traceGateCurHull_actualRange_extrema`、`traceGateCurHull_toSeg_extrema` 全部证毕。

### 3.4 三个加门方案横向对比

| 维度 | `ComboGateNext` | `ComboGateBoth` | 附：`ComboGateCur` |
|:---|:---|:---|:---|
| R2 判例得分（实画 / 正文改 / 派生 / 全表） | 4/4, 5/5, 17/17, 26/26 | 4/4, 5/5, 17/17, 26/26 | 4/4, 5/5, 17/17, 26/26 |
| 已确认段 `RawValid` | 共端链下成立（定理） | **无条件成立**（定理） | **无条件成立**（定理） |
| 含开放末段 `RawValidAll` | **共端链下成立**（定理） | **共端链下成立**（定理） | **不成立**（13/16 笔反例） |
| 延拓稳定 | **成立**（定理） | **成立**（定理） | **成立**（定理） |
| 良构与确定性 | **成立**（定理） | **成立**（定理） | **成立**（定理） |
| 「Combo 本就 `RawValid` 则相同」 | **不成立**（13 笔反例 `vv13`） | **不成立**（13 笔反例 `vv13`） | **无条件成立**（定理） |
| 共端链上两两关系 | 与 `ComboGateBoth` 逐行恒等 | 与 `ComboGateNext` 逐行恒等 | 在开放尾段原前三笔无交时提前放行切点 |
| `ComboHull` 实际区间极值定理 | **成立**（定理） | **成立**（定理） | **成立**（定理） |

## 四、C 项：审计 16 笔见证上的逐笔说明与成因分析

独审第三步构造的 16 笔共端链顶点为：
`vv16 = [0, 10, 2, 16, 8, 16, 4, 12, 0, 2, 1, 10, 6, 14, 5, 10, 3]`
（经受检 `rawBarsRat`、`klineNormalize ⟨.up⟩`、`parsePens oldPenRule` 解析得到 16 根严格交替共端原始笔，编号 `p0` 至 `p15`，对应顶点 `0→1` 至 `15→16`）。

### 4.1 原始 16 笔清单

| 原笔号 | 顶点区间 | 方向与起止价 | 价格区间 |
|:---|:---|:---|:---|
| `p0` | `0→1` | 向上 `0→10` | `[0, 10]` |
| `p1` | `1→2` | 向下 `10→2` | `[2, 10]` |
| `p2` | `2→3` | 向上 `2→16` | `[2, 16]` |
| `p3` | `3→4` | 向下 `16→8` | `[8, 16]` |
| `p4` | `4→5` | 向上 `8→16` | `[8, 16]` |
| `p5` | `5→6` | 向下 `16→4` | `[4, 16]` |
| `p6` | `6→7` | 向上 `4→12` | `[4, 12]` |
| `p7` | `7→8` | 向下 `12→0` | `[0, 12]` |
| `p8` | `8→9` | 向上 `0→2` | `[0, 2]` |
| `p9` | `9→10` | 向下 `2→1` | `[1, 2]` |
| `p10` | `10→11` | 向上 `1→10` | `[1, 10]` |
| `p11` | `11→12` | 向下 `10→6` | `[6, 10]` |
| `p12` | `12→13` | 向上 `6→14` | `[6, 14]` |
| `p13` | `13→14` | 向下 `14→5` | `[5, 14]` |
| `p14` | `14→15` | 向上 `5→10` | `[5, 10]` |
| `p15` | `15→16` | 向下 `10→3` | `[3, 10]` |

### 4.2 逐笔演进表（组合候选 7、`ComboGateNext`、`ComboGateBoth`、附 `ComboGateCur`）

下表列出每读入一根原笔（共 `k` 笔，顶点 `0..k`）后，各候选的候选状态、并入动作与输出划分（原始实测日志见 `logs/trace16.log`）：

| 读入后总笔数 `k` | 新增原笔 | 候选与并入动作 | 组合候选 7 (`Combo`) | `ComboGateNext` / `ComboGateBoth`（共端链上恒同） | 附：`ComboGateCur` |
|---:|:---|:---|:---|:---|:---|
| 1 至 2 | `p0`、`p1` | 不足三笔，无合法段。 | `[]` | `[]` | `[]` |
| 3 至 4 | `p2`、`p3` | `0→3` 成立为开放段；`p3` 后尚不足三笔破坏。 | `[(0→3 O)]` | `[(0→3 O)]` | `[(0→3 O)]` |
| 5 | `p4` | 奇数开放延至 `0→5`；顶点 3 后只两笔，未到入口门。 | `[(0→5 O)]` | `[(0→5 O)]` | `[(0→5 O)]` |
| 6 | `p5` | 顶点 3 处开始 `p3=[8,16], p4=[8,16], p5=[4,16]` 有公共交 `[8,16]`，左特征 `p1=[2,10]` 与 `p3` 无缺口（第一种）。但 `p3 ⊆ p5` 按向上段取高高合并仍为 `[8,16]`，未形成严格右降，暂未确认。 | `[(0→5 O)]` | `[(0→5 O)]` | `[(0→5 O)]` |
| 7 | `p6` | 奇数开放延至 `0→7`；`p6` 同向且终点 `12 < 16` 未创段 1 新高，顶点 3 候选仍存续未确认。 | `[(0→7 O)]` | `[(0→7 O)]` | `[(0→7 O)]` |
| 8 | `p7` (`12→0`) | **段 1 (`0→3 N`) 确认**：`p7=[0,12]` 与 `[8,16]` 严格右降，`0→3` 按第一种无缺口确认（偏置 `k=4`）。首笔 `p3` 未发生首笔并入（`cut.extra=0`）；此时确认笔 `p7` 后无后续笔，`sweep` 删笔数 `h=0`。进入段 2（起于 3，向下），工作笔为 `p3..p7`（5 笔）。 | `[(0→3 N), (3→8 O)]` | `[(0→3 N), (3→8 O)]` | `[(0→3 N), (3→8 O)]` |
| 9 | `p8` (`0→2`) | 段 1 确认结果不变，`h=0`；段 2 工作笔 6 笔，无确认。此时顶点 6 起的原始前三笔 `p6=[4,12], p7=[0,12], p8=[0,2]` 全部走出，公共交为空（`max(4,0,0)=4 > 2=min(12,12,2)`）。 | `[(0→3 N), (3→8 O)]` | `[(0→3 N), (3→8 O)]` | `[(0→3 N), (3→8 O)]` |
| 10 | `p9` (`2→1`) | **确认笔第一次 `sweep` 并入**：段 1 确认笔 `p7=[0,12]` 包含同向笔 `p9=[1,2]`，跨过夹笔 `p8` 合并为工作笔 `7→10`（`12→1`, `[1,12]`），删笔数 `h=2`。段 2 工作笔缩为 5 笔（`3→4, 4→5, 5→6, 6→7, 7→10`），开放段延至 `3→10`。 | `[(0→3 N), (3→10 O)]` | `[(0→3 N), (3→10 O)]` | `[(0→3 N), (3→10 O)]` |
| 11 | `p10` (`1→10`) | 保持 `h=2`，段 2 工作笔 6 笔；在切点 6（工作位 `n=3`）后工作三笔为 `6→7 [4,12], 7→10 [1,12], 10→11 [1,10]`，公共交 `[4,10]`，但 `10→11` 终价 10 未高于 `6→7` 终价 12，未成顶/底分型确认。 | `[(0→3 N), (3→10 O)]` | `[(0→3 N), (3→10 O)]` | `[(0→3 N), (3→10 O)]` |
| 12 | `p11` (`10→6`) | **确认笔第二次 `sweep` 并入**：已并成的 `7→10 [1,12]` 继续包含同向笔 `p11=[6,10]`，跨过夹笔 `p10` 再次合并为工作笔 `7→12`（`12→6`, `[6,12]`），累计删笔数 `h=4`。段 2 工作笔缩为 5 笔（`3→4, 4→5, 5→6, 6→7, 7→12`），开放段延至 `3→12`。 | `[(0→3 N), (3→12 O)]` | `[(0→3 N), (3→12 O)]` | `[(0→3 N), (3→12 O)]` |
| 13 | `p12` (`6→14`) | **关键分歧时刻**：段 2 工作列为 6 笔（`3→4, 4→5, 5→6, 6→7, 7→12, 12→13`）。在切点 `n=3`（原顶点 6），左特征 `4→5 [8,16]` 与 `6→7 [4,12]` 无缺口；约化后三笔 `6→7 [4,12], 7→12 [6,12], 12→13 [6,14]` 有公共交 `[6,12]`，且 `12→13` 严格右升（`14>12` 且 `6>4`）。组合候选与 `ComboGateCur` 据此**确认段 2 (`3→6 N`)**（`extra=0, h=0`），开启段 3 (`6→13 O`)。但 `ComboGateNext` 与 `ComboGateBoth` 检查 `rawStartValid(6)`：原前三笔 `[4,12], [0,12], [0,2]` 无公共交，**拒收切点 6**，段 2 维持开放 `3→12 O`。 | `[(0→3 N), (3→6 N), (6→13 O)]` | `[(0→3 N), (3→12 O)]` | `[(0→3 N), (3→6 N), (6→13 O)]` |
| 14 | `p13` (`14→5`) | 组合候选与 `ComboGateCur` 在段 3（工作笔 4 笔）无新确认；`ComboGateNext` 与 `ComboGateBoth` 段 2 工作笔增至 7 笔，开放延至 `3→14 O`（切点 `n=5` 即原顶点 12 价位 6，未严格低于左特征 `6→7` 之低点 4，不通过左邻推进门）。 | `[(0→3 N), (3→6 N), (6→13 O)]` | `[(0→3 N), (3→14 O)]` | `[(0→3 N), (3→6 N), (6→13 O)]` |
| 15 | `p14` (`5→10`) | 组合候选与 `ComboGateCur` 段 3 延至 `6→15 O`；`ComboGateNext` 与 `ComboGateBoth` 段 2 工作笔 8 笔，仍无确认。 | `[(0→3 N), (3→6 N), (6→15 O)]` | `[(0→3 N), (3→14 O)]` | `[(0→3 N), (3→6 N), (6→15 O)]` |
| 16 | `p15` (`10→3`) | **组合候选确认缺陷段 (`6→13 N`)**：段 3 工作笔为 `6→7 [4,12], 7→12 [6,12], 12→13 [6,14], 13→14 [5,14], 14→15 [5,10], 15→16 [3,10]`。在工作切点 `n=3`（原顶点 13），工作切片 `6→7, 7→12, 12→13` 的约化前三笔公共交 `[6,12]` 非空，通过工作列 `segmentOfPens`，且 `15→16` 与 `13→14` 形成无缺口顶分型右降，故组合候选确认 `6→13 N`（原 7 笔，但原始前三笔 `[4,12], [0,12], [0,2]` 无公共交，被主干 `segmentOfPens` 拒收）。`ComboGateNext` 与 `ComboGateBoth` 自始拒绝了切点 6，扫完 16 笔后给出 `[(0→3 N), (3→16 O)]`（全通过 `segmentOfPens`）。`ComboGateCur` 在切点 13 检查本段原始切片 `6→13` 不过 `segmentOfPens` 而拒收，最终输出 `[(0→3 N), (3→6 N), (6→15 O)]`（已确认段全 `RawValid`，但开放尾段 `6→15 O` 原始前三笔无交）。 | `[(0→3 N), (3→6 N), (6→13 N), (13→16 O)]` | `[(0→3 N), (3→16 O)]` | `[(0→3 N), (3→6 N), (6→15 O)]` |

### 4.3 缺陷触发机制与加门后变化总结

1. **组合候选是在哪一步、因哪条规则确认该缺陷段的**：
   分两步埋雷与触发：先在 `k=8` 确认段 1（`0→3 N`）后，确认笔 `p7`（`12→0`）按确认笔包含并入规则（`Absorb.B.sweep`）在 `k=10` 吞并 `p8, p9`、在 `k=12` 再吞并 `p10, p11`，把原始五笔 `7→8..11→12` 压缩为单根工作笔 `7→12 [6,12]`，把原本跌破顶点 6 价位 4 的 `p8 [0,2]` 从工作笔列中抹去。随后在 `k=13`，段 2 在约化工作列上以第一种无缺口确认了 `3→6 N`，把原顶点 6 确立为段 3 起点；最终在 `k=16`，段 3 在工作列上用约化前三笔 `[4,12], [6,12], [6,14]`（公共交 `[6,12]`）通过工作列 `segmentOfPens`，并因 `p15` 形成无缺口分型右降而确认了 `6→13 N`。
2. **加门之后的划分变化**：
   - `ComboGateNext` 与 `ComboGateBoth` 在 `k=13` 考察切点 6 时，因原始前三笔 `p6=[4,12], p7=[0,12], p8=[0,2]` 无公共交直接拒收切点 6，继续扫描至 `k=16` 无其他合法切点确认，最终划分变为 `[(0→3 N), (3→16 O)]`，两段（含开放尾段）全部通过主干 `segmentOfPens`。
   - 附加对照门 `ComboGateCur` 在 `k=13` 允许 `3→6 N` 确认，但在 `k=16` 拒收 `6→13 N`，划分变为 `[(0→3 N), (3→6 N), (6→15 O)]`（已确认段全 `RawValid`，开放尾段 `6→15 O` 仍前三笔无交）。

### 4.4 成因判定：首笔并入 vs 确认笔并入（及单次并入 vs 连续两次并入的精确相变边界）

1. **首笔并入不能单独造成该现象（已证两条一般定理）**：
   - 定理 `FM33.Step4.absorb_m4a_rawValidAll`（候选 3 M4a，纯分型观察器）与 `FM33.Step4.comboNoSweep_rawValidAll`（组合候选 7 仅去掉 `sweep`、保留首笔并入 `cutAt` 与第 81 课观察器）在任意共端链与合法起点上严格证明：只做首笔并入（`cutAt`）、不做确认笔并入（`sweep`）时，每一条输出段（无论已确认段还是未完成末段）覆盖的原始笔切片**恒通过主干 `segmentOfPens`**。
   - 机理在于：`cutAt` 只改写新段的第 0 根工作笔，第 1 根及之后全部保持原始笔不变，因此下一段切点 `n ≥ 3` 处由 `breakPure` / `breakPure81` 检查的 `f, s, t` 正是下一段的原始前三笔；同时 `cutAt` 保留首笔起分型，段尾处于未改写区，原始首尾端价与工作段首尾端价恒等，且删笔数为偶数。因此**首笔并入单独绝对不可能造成 `RawValid` 违反**。
2. **确认笔只并紧邻一根（`sweep1`，即变体 D3）同样不能造成该现象（已证一般定理）**：
   - 定理 `FM33.Step4.D3.d3_rawValidAll` 在任意线序、共端链与双向几何前提下严格证明：当确认笔仅向后并入至多一根被包住的同向笔（`sweep1`）时，全部输出段（含未完成末段）同样**恒通过主干 `segmentOfPens`**。
   - 几何机理在于：若原始前三笔 `s, a, x` 无公共交（例如向上笔 `s=[v0,v1]`、向下笔 `a=[v2,v1]`、向上笔 `x=[v2,v3]` 满足 `v3 < v0`），则将 `a` 与下一根同向笔 `b=[v4,v3]` 做**单次** `sweep1` 合并后，合并笔 `cX` 的止端价为 `v4 ≤ v3 < v0`，依然严格越过转折点 `v0`；于是考察切点 `s` 时，`observeBreakFractal81` 在读入第一根反向笔 `cX` 时立即因新极值作废该切点（`advances_of_no_overlap_sweep1` 与 `breakPure81_first_advances_false`）。同时，由二态闭合不变式 `D3Inv`，任何单次合并笔 `cX` 绝不会在后续段中再次成为另一段的确认笔接受第二次 `sweep1`。
3. **确认笔连续向后吞并（递归 `sweep`，至少连续两次并入）可单独造成该现象（已获内核见证与理论下界）**：
   - 即使全程不发生任何首笔并入（每一步确认都有 `cut.extra = 0`），只要确认笔经递归 `sweep` **至少连续合并两次**（删除至少 4 笔），即可将合并笔的止端价抬回转折价以内，从而单独造出原始前三笔无公共交的已确认段。
   - 内核见证 `FM33.Step4.Witnesses.ps16_sweep_alone_causes_violation` 在 16 笔受检 K 线链 `vv16` 上验证：组合候选 7 连续三段确认的首笔并入均为 `w1.cut.extra = w2.cut.extra = w3.cut.extra = 0`，仅靠第 1 段确认笔 `p7` 连续两次 `sweep`（`h1 = 4`，依次吞并 `p8, p9` 与 `p10, p11`）便单独造成 `(6→13 N)` 违反 `RawValid`。
   - **最小笔数结构分析**：由上述机理（段 1 至少 3 笔，段 2 至少 3 笔，转折后需 `p0` 1 笔 + 确认笔 `p1` 1 笔 + 至少两次 `sweep` 4 笔 + 段 2 确认笔 1 笔 = **13 笔**才可首次产生开放尾段违反与 `GateNext`/`GateBoth` 分歧；再加至少 3 笔确认段 3 = **16 笔**才可首次产生已确认段违反与 `GateCur` 分歧），`vv13`（13 笔）与 `vv16`（16 笔）分别触及开放段违反与已确认段违反的最小构造笔数，这也解释了全量 `n = 1..11` 枚举为何全部为 0 违反。


## 五、D 项：原文核对与第 79 课原始前三笔检查

以下全部原文均采自固定提交 `d30836a667445adfa75ea4193db4a38af032f03f` 下 `docs/chanlun/text/blog/` 正本路径（副本留存于本目录 `sources/`）。每处引用均按四步核对：行号未漂、逐字无删改、位于该课 `---------↑正文---------` 界前且无行首编注、目视确认无行内注。

### 5.1 逐句四步核对与断言分解

| 课号与行号 | 正文界 | 四步核对结果 | 逐字原文 | 对四项条件的断言 |
|:---|---:|:---|:---|:---|
| `062:26` | 36 | 界前，无行首注，无行内注，逐字核对通过 | 「两个相邻的顶和底之间构成一笔，所谓笔，就是顶和底之间的其他波动，都可以忽略不算，但注意，一定是相邻的顶和底，隔了几个就不是了。而所谓的线段，就是至少由三笔组成。但这里有一个细微的地方要分清楚，因为结合律是必须遵守的，像图3这种，顶和底之间必须共用一个K线，这就违反结合律了，所以这不算一笔，而图4，就光是顶和底了，中间没有其他K线，一般来说，也最好不算一笔，而图5，是一笔的最基本的图形，顶和底之间还有一根K线。在实际分析中，都必须要求顶和底之间都至少有一K线当成一笔的最基本要求。」 | 直接断言「至少三笔」（「而所谓的线段，就是至少由三笔组成」）；未断言「前三笔重叠」「奇数笔」「顶高于底」。 |
| `065:46` | 56 | 界前，无行首注，无行内注，逐字核对通过 | 「对于从向下一笔开始的，其中的分型构成这样的序列：g1d1g2d2…gndn（其中di代表第i个底，gi代表第i个顶）。如果找到i和j，j>=i+2,使得gj>=di,那么称向下线段被笔破坏。」 | 定义向下线段被笔破坏的条件（与 `:44` 的向上线段对称）；对四项条件本身未直接断言。 |
| `065:47` | 56 | 空行（界前） | （空行） | 无。 |
| `065:48` | 56 | 界前，无行首注，无行内注，逐字核对通过 | 「线段有一个最基本的前提，就是线段的前三笔，必须有重叠的部分，这个前提在前面可能没有特别强调，这里必须特别强调一次。线段至少有三笔，但并不是连续的三笔就一定构成线段，这三笔必须有重叠的部分。由上面线段被笔破坏的定义可以证明：」 | 同时直接断言「线段的前三笔必须有重叠的部分」与「至少三笔」（「线段至少有三笔，但并不是连续的三笔就一定构成线段，这三笔必须有重叠的部分」）；未断言「奇数笔」「顶高于底」。 |
| `065:49` | 56 | 空行（界前） | （空行） | 无。 |
| `065:50` | 56 | 界前，无行首注，无行内注，逐字核对通过 | 「缠中说禅线段分解定理：线段被破坏，当且仅当至少被有重叠部分的连续三笔的其中一笔破坏。而只要构成有重叠部分的前三笔，那么必然会形成一线段，换言之，线段破坏的充要条件，就是被另一个线段破坏。」 | 将「有重叠部分的前三笔」与「必然形成一线段」及「线段被破坏当且仅当被另一个线段破坏」连结为充要条件；未另行断言「奇数笔」「顶高于底」。 |
| `065:51` | 56 | 空行（界前） | （空行） | 无。 |
| `065:52` | 56 | 界前，无行首注，无行内注，逐字核对通过 | 「以上，都是些最严格的几何定义，真想把问题搞清楚的，就请根据定义多多自己画图，或者对照真实的走势图，用定义多多分析。注意，所有分析的答案，只和你看的走势品种与级别图有关，在这客观的观照物与显微镜倍数确定的情况下，任何的分析都是唯一的，客观的，不以任何人的意志为转移的。」 | 声明上述定义客观唯一；对四项具体条件无新增断言。 |
| `077:62` | 92 | 界前，无行首注，无行内注，逐字核对通过 | 「有了笔以后，就是线段了。线段划分的最基本原则，就是线段必须至少有三笔，这是十分显然的，否则，一笔都能构成线段，那笔和线段又有什么区别？至于两笔为什么不能构成线段，这理由更简单，因为两笔，那么线段的两段的分型的性质肯定是一样的，和笔一样，一个完整线段的两段的分型不可能是同性质的。也就是说，和笔一样，线段也不可能从一个顶开始结束于一个顶，或者从一个底开始结束于一个底。由此可见，线段中包含笔的数目，都是单数的。」 | 直接断言「至少三笔」与「奇数笔」（原文称「单数的」），并由两端分型不同性质推出单数笔；紧邻下一实字行 `077:64`（界前，无注）另复述「而且，线段开始的那三笔，必须有重合，开始三笔没有重合的，是构不成线段的。」。未在此句断言「顶高于底」。 |
| `078:20` | 64 | 界前，无行首注，无行内注，逐字核对通过 | 「同样，正如同一笔不可能出现顶低于底的情况，同一线段中，两端的一顶一底，顶肯定要高于底，如果你划出一个不符合这基本要求的线段，那肯定是划错了。」 | 直接断言「顶高于底」（同一线段两端的一顶一底，顶肯定高于底）；未在此句另行断言其余三项（前一行 `078:18` 界前无注另陈述首尾同向与一顶一底）。 |

### 5.2 第 79 课包含合并之后，「笔」指原始笔还是合并后的元素，原文有无直接的话

只陈述原文实际所写，不作裁定：

1. 上述断言线段基本前提的各处正文（`062:26`、`065:48`、`065:50`、`077:62`、`077:64`、`078:20`）中，所称「笔」均承接前文由相邻顶底分型定义的笔（`062:26`、`065:40`、`077:38` 至 `077:60`），未在这些条款内讨论「特征序列包含合并后的元素是否算笔」。
2. 引入特征序列包含处理时，`067:18`（界前无注）定义特征序列元素，`067:20`（界前，避开行尾括号内娇注，正文部分为「关于特征序列，把每一元素看成是一K线，那么，如同一般K线图中找分型的方法，也存在所谓的包含关系，也可以对此进行非包含处理。经过非包含处理的特征序列，成为标准特征序列。以后没有特别说明，特征序列都是指标准特征序列。」）与 `071:42`（界前无注，正文「但假设的转折点后的顶分型的元素，是可以应用包含关系的」）均以「特征序列（分型）的元素」称呼参与包含合并的对象。
3. 第 79 课实际运用包含合并的两段正文如下（正文界 `079:130`，以下两行均界前、无行首注、无行内注）：
   - `079:60`：「这些图形好象很复杂，其实，只要找到其特征序列就可以。由于34都有第一种类型的笔突破，所以后面的特征序列就很清楚了，34、56、78，其中前两者可以进行包含关系处理，因此可以合并为36，所以78显然和12、36构成底分型，第一种类型笔破坏后延伸出标准的特征序列分型，那显然满足线段破坏的标准。上面的分析，对两个图都是成立的，因此，两者都至少有两个线段。」
   - `079:64`：「下图，由于9-10是78的包含关系，所以可以认为线段二延伸到了10，而后面的10-11，只有一笔，因此必须再看两笔才知道是否满足第一种类型后继续延伸出特征序列分型的基本线段破坏要求，所以该图属于未完成的图。如果9跌破7，而10的位置不变，那么就显然是三线段了。」
4. **直接结论**：原文没有直接的话规定「在第 79 课做了特征序列包含合并之后，`065:48` 与 `077:64` 所说的『线段的前三笔』是指原始笔，还是指包含合并后的元素」。正文中既没有把包含合并后的特征序列元素明文改称为「笔」以替代 `065:48` 的「前三笔」，也没有专门讨论过「原始前三笔无重叠但合并后前三笔有重叠」的情形（如下表所示，第 79 课两幅图自身各段的原始前三笔全有公共交，未遇到这一冲突）。

### 5.3 第 79 课两幅图各段的原始前三笔公共交数值核对

按 `Table2474Input.lean` 固定顶点序列逐段计算（区间记作闭区间 `[lo, hi]`，三笔公共交为 `[max lo, min hi]`）：

| 图例与顶点序列 | 段（原下标与类型） | 原始笔数 | 原始前三笔区间 | 三笔公共交 | 是否非空 |
|:---|:---|---:|:---|:---|:---|
| 79 上图 `[9,5,8,4,12,5,9,7,11,4,6,1]` | `0→3`（向下，已确认 N） | 3 | `[5, 9]`、`[5, 8]`、`[4, 8]` | `[5, 8]` | 是 |
| 79 上图 `[9,5,8,4,12,5,9,7,11,4,6,1]` | `3→8`（向上，已确认 N） | 5 | `[4, 12]`、`[5, 12]`、`[5, 9]` | `[5, 9]` | 是 |
| 79 上图 `[9,5,8,4,12,5,9,7,11,4,6,1]` | `8→11`（向下，未完成 O） | 3 | `[4, 11]`、`[4, 6]`、`[1, 6]` | `[4, 6]` | 是 |
| 79 下图 `[11,3,6,2,10,3,7,5,9,6,8,1]` | `0→3`（向下，已确认 N） | 3 | `[3, 11]`、`[3, 6]`、`[2, 6]` | `[3, 6]` | 是 |
| 79 下图 `[11,3,6,2,10,3,7,5,9,6,8,1]` | `3→10`（向上，未完成 O） | 7 | `[2, 10]`、`[3, 10]`、`[3, 7]` | `[3, 7]` | 是 |
| 附：79 下图改 `[11,3,6,2,10,3,7,5,9,4,8,1]` | `0→3`（向下，已确认 N） | 3 | `[3, 11]`、`[3, 6]`、`[2, 6]` | `[3, 6]` | 是 |
| 附：79 下图改 `[11,3,6,2,10,3,7,5,9,4,8,1]` | `3→8`（向上，已确认 N） | 5 | `[2, 10]`、`[3, 10]`、`[3, 7]` | `[3, 7]` | 是 |
| 附：79 下图改 `[11,3,6,2,10,3,7,5,9,4,8,1]` | `8→11`（向下，未完成 O） | 3 | `[4, 9]`、`[4, 8]`、`[1, 8]` | `[4, 8]` | 是 |

第 79 课两幅原图（以及正文讨论的「如果 9 跌破 7」改图）的所有已确认段与开放尾段，其原始前三笔全部具有非空公共交，并已由内核定理 `FM33.Step4.Table26.lesson79_all_segs_rawValid`（`decide +kernel`）固定。

## 六、每条定理的陈述原文

以下逐条原样抄录第四步全部 7 个新增 Lean 模块中的 176 条公开定理完整陈述（所有私有辅助定理与全部公开定理的公理依赖均已完整记录在 `AXIOMS.log` 中）：

### `ChanExplore/RawValid.lean`

```lean
theorem rawValid_of_rawValidAll {pens : List (Pen P)} {rs : List SegRow}
    (h : RawValidAll pens rs) : RawValid pens rs
```

```lean
theorem segmentOfPens_spec {i : Nat} {r : Option SegTermKind} {xs : List (Pen P)} {s : Segment P}
    (h : segmentOfPens i r xs = some s) :
    xs = s.a :: s.b :: s.c :: s.more ∧ s.firstPen = i ∧ s.endedBy = r
```

```lean
theorem segmentOfPens_len {i : Nat} {r : Option SegTermKind} {xs : List (Pen P)} {s : Segment P}
    (h : segmentOfPens i r xs = some s) :
    3 + s.more.length = xs.length
```

```lean
theorem rawSegValid_of_segmentOfPens_take {pens : List (Pen P)} {i len : Nat}
    {r : Option SegTermKind} {s : Segment P}
    (h : segmentOfPens i r ((pens.drop i).take len) = some s) :
    RawSegValid pens (s.firstPen, s.firstPen + 3 + s.more.length, s.endedBy)
```

```lean
theorem segmentTrace_rawValidAll (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat) :
    RawValidAll pens (projSegs (segmentTrace cfg pens start))
```

```lean
theorem main_rawValid (pens : List (Pen P)) (start : Nat) :
    RawValid pens (FM33.Table2474.runC1 pens start)
```

```lean
theorem oldDoctrine_rawValidAll (cfg : FM33.OldDoctrine.OldDoctrineConfig)
    (pens : List (Pen P)) (start : Nat) :
    RawValidAll pens (projSegs (FM33.OldDoctrine.trace cfg pens start))
```

```lean
theorem oldDoctrine_8b_rawValid (pens : List (Pen P)) (start : Nat) :
    RawValid pens (FM33.Table2474.runC8b pens start)
```

```lean
theorem segmentOfPens_raw_of_parts {pens : List (Pen P)} {s e : Nat}
    {reason : Option SegTermKind}
    (ch : pens.IsChain links)
    (hge3 : s + 3 ≤ e)
    (hle : e ≤ pens.length)
    (hodd : (e - s) % 2 = 1)
    (hov : RawStartOverlap pens s)
    (hfwd : ∀ p0 pLast, pens[s]? = some p0 → pens[e - 1]? = some pLast →
      advances p0.dir p0.start.pivot.extreme pLast.stop.pivot.extreme = true) :
    RawSegValid pens (s, e, reason)
```

```lean
theorem absorb_m4a_rawValidAll (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hstart : start ≤ pens.length) :
    RawValidAll pens (FM33.Table2474.runC3 pens start)
```

```lean
theorem absorb_m4a_rawValid (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hstart : start ≤ pens.length) :
    RawValid pens (FM33.Table2474.runC3 pens start)
```

```lean
theorem comboNoSweep_rawValidAll (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hstart : start ≤ pens.length) :
    RawValidAll pens (projRows (trace81NoSweep pens start))
```

```lean
theorem comboNoSweep_rawValid (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hstart : start ≤ pens.length) :
    RawValid pens (projRows (trace81NoSweep pens start))
```

（本文件公开定理共 13 条。）

### `ChanExplore/D3RawValid.lean`

```lean
theorem sweep1_bound (a : Pen P) (xs : List (Pen P)) :
    (sweep1 a xs).extra ≤ xs.length
```

```lean
theorem sweep1_even (a : Pen P) (xs : List (Pen P)) :
    (sweep1 a xs).extra % 2 = 0
```

```lean
theorem sweep1_start (a : Pen P) (xs : List (Pen P)) :
    (sweep1 a xs).head.start = a.start
```

```lean
theorem sweep1_stop_pivot (a : Pen P) (xs : List (Pen P)) :
    ∃ p, (a :: xs)[(sweep1 a xs).extra]? = some p ∧ (sweep1 a xs).head.stop.pivot = p.stop.pivot
```

```lean
theorem sweep1_cases (a : Pen P) (xs : List (Pen P)) :
    sweep1 a xs = ⟨a, 0⟩ ∨
    ∃ x b bs g, xs = x :: b :: bs ∧ a.range.contains b.range ∧ splice? a b = some g ∧
      sweep1 a xs = ⟨g, 2⟩
```

```lean
theorem sweep1_good (d : Dir) (a : Pen P) (xs : List (Pen P))
    (ch : (a :: xs).IsChain links) (hg : geometry d (a :: xs)) :
    ((sweep1 a xs).apply xs).IsChain links ∧ geometry d ((sweep1 a xs).apply xs)
```

```lean
theorem edit1_len (j : Nat) (ps : List (Pen P)) :
    (edit1 j ps).1.length + (edit1 j ps).2 = ps.length
```

```lean
theorem edit1_even (j : Nat) (ps : List (Pen P)) :
    (edit1 j ps).2 % 2 = 0
```

```lean
theorem edit1_good (d : Dir) (j : Nat) (ps : List (Pen P))
    (ch : ps.IsChain links) (hg : geometry d ps) :
    (edit1 j ps).1.IsChain links ∧ geometry d (edit1 j ps).1 ∧
    (edit1 j ps).1.head?.map Pen.start = ps.head?.map Pen.start
```

```lean
theorem edit1_append (pre : List (Pen P)) (a : Pen P) (rest : List (Pen P)) :
    edit1 pre.length (pre ++ a :: rest) =
      (pre ++ (sweep1 a rest).apply rest, (sweep1 a rest).extra)
```

```lean
theorem advances_of_no_overlap_sweep1 {s a x b cX : Pen P}
    (ch : ([s, a, x, b]).IsChain links)
    (hg : ∀ d', geometry d' [s, a, x, b])
    (hno : ¬ overlapsList s.range [a.range, x.range])
    (hsp : splice? a b = some cX) :
    advances s.dir.flip s.start.pivot.extreme cX.stop.pivot.extreme = true
```

```lean
theorem observeBreakFractal81_first_advances_none (d2 : Dir) (mode : SegTermKind)
    (tip base : P) (i : Nat) (m : FeatureElem P) (cX : Pen P) (rest : List (Pen P))
    (hadv : advances d2 tip cX.stop.pivot.extreme = true) :
    observeBreakFractal81 d2 mode tip base i [m] [] false false (cX :: rest) = none
```

```lean
theorem breakPure81_first_advances_false {d2 : Dir} {chunk : List (Pen P)}
    {s cX t : Pen P} {rest : List (Pen P)} {r : SegTermKind}
    (hbrk : breakPure81 d2 chunk (s :: cX :: t :: rest) = some r) :
    advances d2 s.start.pivot.extreme cX.stop.pivot.extreme = false
```

```lean
theorem d3_rawValidAll (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    RawValidAll pens (projRows (traceD3 pens start))
```

```lean
theorem d3_rawValid (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    RawValid pens (projRows (traceD3 pens start))
```

（本文件公开定理共 15 条。）

### `ChanExplore/ComboGate.lean`

```lean
theorem rawSliceValid_iff_rawSegValid (origPens : List (Pen P)) (s e : Nat) (reason : Option SegTermKind) :
    rawSliceValid origPens s e reason = true ↔ RawSegValid origPens (s, e, reason)
```

```lean
theorem atTimeGate_none (origPens : List (Pen P)) (pos : Nat → Nat) (ps : List (Pen P)) :
    atTimeGate gateNone origPens pos ps = atTime81 0 0 ps
```

```lean
theorem winnerGate_none (origPens : List (Pen P)) (pos : Nat → Nat) (ps : List (Pen P)) :
    winnerGate gateNone origPens pos ps = winner81 0 0 ps
```

```lean
theorem walkGate_none (origPens : List (Pen P)) (pos : Nat → Nat) (ps : List (Pen P)) (fuel : Nat) :
    walkGate gateNone origPens pos ps fuel = walkB81 pos ps fuel
```

```lean
theorem traceGate_none (origPens : List (Pen P)) (start : Nat) :
    traceGate gateNone origPens start = traceB81 origPens start
```

（本文件公开定理共 5 条。）

### `ChanExplore/ComboGateWellFormed.lean`

```lean
theorem atTimeGate_props (g : RawGate P) (origPens : List (Pen P)) (pos : Nat → Nat)
    (ps : List (Pen P)) (w : Win P)
    (hat : atTimeGate g origPens pos ps = some w) :
    3 ≤ w.size ∧ w.size % 2 = 1 ∧ w.size + 3 ≤ ps.length ∧
    w.row.seg.firstPen = 0 ∧ w.row.endVertex = w.size ∧
    w.row.seg.endedBy.isSome ∧
    segmentOfPens 0 w.row.seg.endedBy (ps.take w.size) = some w.row.seg ∧
    ∃ (a f : Pen P) (r : SegTermKind) (k : Nat),
      ps.head? = some a ∧
      w.row.seg.a = a ∧
      w.row.seg.endedBy = some r ∧
      g origPens pos w.size r = true ∧
      w.row.confirmIdx = some k ∧
      ps.drop w.size = f :: ps.drop (w.size + 1) ∧
      f.dir ≠ a.dir ∧
      k = ps.length - w.size - 1 ∧
      w.cut.head.start = f.start ∧
      w.cut.head.dir = f.dir ∧
      ((r = .noGap ∧ w.cut.extra ≤ k ∧
          cutAt a.dir f (ps.drop (w.size + 1)) k = some w.cut) ∨
       (r ≠ .noGap ∧ w.cut = ⟨f, 0⟩))
```

```lean
theorem winnerGate_props (g : RawGate P) (origPens : List (Pen P)) (pos : Nat → Nat)
    (ps : List (Pen P)) (w : Win P)
    (hw : winnerGate g origPens pos ps = some w) :
    3 ≤ w.size ∧ w.size % 2 = 1 ∧ w.size + 3 ≤ ps.length ∧
    w.row.seg.firstPen = 0 ∧ w.row.endVertex = w.size ∧
    w.row.seg.endedBy.isSome ∧
    segmentOfPens 0 w.row.seg.endedBy (ps.take w.size) = some w.row.seg ∧
    ∃ (a f : Pen P) (r : SegTermKind) (k : Nat),
      ps.head? = some a ∧
      w.row.seg.a = a ∧
      w.row.seg.endedBy = some r ∧
      g origPens pos w.size r = true ∧
      w.row.confirmIdx = some k ∧
      ps.drop w.size = f :: ps.drop (w.size + 1) ∧
      f.dir ≠ a.dir ∧
      k ≤ ps.length - w.size - 1 ∧
      w.cut.head.start = f.start ∧
      w.cut.head.dir = f.dir ∧
      ((r = .noGap ∧ w.cut.extra ≤ k ∧
          cutAt a.dir f (ps.drop (w.size + 1)) k = some w.cut) ∨
       (r ≠ .noGap ∧ w.cut = ⟨f, 0⟩))
```

```lean
theorem reduceB_len_step_gate (g : RawGate P) (origPens : List (Pen P)) (pos : Nat → Nat)
    (ps : List (Pen P)) (w : Win P)
    (hw : winnerGate g origPens pos ps = some w) :
    let k := w.row.confirmIdx.getD 0
    let res := reduceB w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
    res.1.length + w.size + w.cut.extra + res.2 = ps.length ∧
    res.1.length + 3 ≤ ps.length
```

```lean
theorem walkGate_fuel_indep (g : RawGate P) (origPens : List (Pen P)) (pos : Nat → Nat)
    (ps : List (Pen P)) (f₁ f₂ : Nat)
    (h₁ : ps.length ≤ f₁) (h₂ : ps.length ≤ f₂) :
    walkGate g origPens pos ps f₁ = walkGate g origPens pos ps f₂
```

```lean
theorem comboGate_deterministic (g : RawGate P) (origPens : List (Pen P)) (start fuel : Nat)
    (hf : (origPens.drop start).length ≤ fuel) :
    walkGate g origPens (start + ·) (origPens.drop start) fuel = traceGate g origPens start
```

```lean
theorem comboGateNext_deterministic (origPens : List (Pen P)) (start fuel : Nat)
    (hf : (origPens.drop start).length ≤ fuel) :
    walkGate gateNext origPens (start + ·) (origPens.drop start) fuel = traceGateNext origPens start
```

```lean
theorem comboGateBoth_deterministic (origPens : List (Pen P)) (start fuel : Nat)
    (hf : (origPens.drop start).length ≤ fuel) :
    walkGate gateBoth origPens (start + ·) (origPens.drop start) fuel = traceGateBoth origPens start
```

```lean
theorem comboGateCur_deterministic (origPens : List (Pen P)) (start fuel : Nat)
    (hf : (origPens.drop start).length ≤ fuel) :
    walkGate gateCur origPens (start + ·) (origPens.drop start) fuel = traceGateCur origPens start
```

```lean
theorem walkGate_wellformed_base (g : RawGate P) (origPens : List (Pen P)) (pos : Nat → Nat)
    (ps : List (Pen P)) (fuel : Nat)
    (hp : PosInvBase origPens.length pos ps.length) :
    let rs := walkGate g origPens pos ps fuel
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      pos 0 ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧ r.endVertex ≤ origPens.length) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = pos 0) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome)
```

```lean
theorem walkGate_wellformed_chain (g : RawGate P) (origPens : List (Pen P)) (pos : Nat → Nat)
    (ps : List (Pen P)) (fuel : Nat)
    (ch : ps.IsChain links) (hp : PosInv origPens.length pos ps.length) :
    let rs := walkGate g origPens pos ps fuel
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      pos 0 ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧
      (r.endVertex - r.seg.firstPen) % 2 = 1 ∧ r.endVertex ≤ origPens.length) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen ∧ r₁.seg.a.dir ≠ r₂.seg.a.dir) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = pos 0 ∧ ps.head?.map Pen.dir = some r.seg.a.dir) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome)
```

```lean
theorem comboGate_wellformed_uncond (g : RawGate P) (origPens : List (Pen P)) (start : Nat)
    (hstart : start ≤ origPens.length) :
    let rs := traceGate g origPens start
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      start ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧ r.endVertex ≤ origPens.length) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = start) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome)
```

```lean
theorem comboGate_wellformed (g : RawGate P) (origPens : List (Pen P)) (start : Nat)
    (ch : origPens.IsChain links) (hstart : start ≤ origPens.length) :
    let rs := traceGate g origPens start
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      start ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧
      (r.endVertex - r.seg.firstPen) % 2 = 1 ∧ r.endVertex ≤ origPens.length) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen ∧ r₁.seg.a.dir ≠ r₂.seg.a.dir) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = start) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome)
```

```lean
theorem comboGateNext_wellformed (origPens : List (Pen P)) (start : Nat)
    (ch : origPens.IsChain links) (hstart : start ≤ origPens.length) :
    let rs := traceGateNext origPens start
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      start ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧
      (r.endVertex - r.seg.firstPen) % 2 = 1 ∧ r.endVertex ≤ origPens.length) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen ∧ r₁.seg.a.dir ≠ r₂.seg.a.dir) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = start) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome)
```

```lean
theorem comboGateBoth_wellformed (origPens : List (Pen P)) (start : Nat)
    (ch : origPens.IsChain links) (hstart : start ≤ origPens.length) :
    let rs := traceGateBoth origPens start
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      start ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧
      (r.endVertex - r.seg.firstPen) % 2 = 1 ∧ r.endVertex ≤ origPens.length) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen ∧ r₁.seg.a.dir ≠ r₂.seg.a.dir) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = start) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome)
```

```lean
theorem comboGateCur_wellformed (origPens : List (Pen P)) (start : Nat)
    (ch : origPens.IsChain links) (hstart : start ≤ origPens.length) :
    let rs := traceGateCur origPens start
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      start ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧
      (r.endVertex - r.seg.firstPen) % 2 = 1 ∧ r.endVertex ≤ origPens.length) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen ∧ r₁.seg.a.dir ≠ r₂.seg.a.dir) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = start) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome)
```

```lean
theorem comboGateNext_rawValidAll (origPens : List (Pen P)) (start : Nat)
    (ch : origPens.IsChain links) (hstart : start ≤ origPens.length) :
    RawValidAll origPens (runGateNext origPens start)
```

```lean
theorem comboGateNext_rawValid (origPens : List (Pen P)) (start : Nat)
    (ch : origPens.IsChain links) (hstart : start ≤ origPens.length) :
    RawValid origPens (runGateNext origPens start)
```

```lean
theorem comboGateBoth_rawValidAll (origPens : List (Pen P)) (start : Nat)
    (ch : origPens.IsChain links) (hstart : start ≤ origPens.length) :
    RawValidAll origPens (runGateBoth origPens start)
```

```lean
theorem walkGate_rawValid_of_implies_cur (g : RawGate P)
    (himp : ∀ origPens pos n r, g origPens pos n r = true →
      rawSliceValid origPens (pos 0) (pos n) (some r) = true)
    (origPens : List (Pen P)) (pos : Nat → Nat) (ps : List (Pen P)) (fuel : Nat) :
    RawValid origPens (projRows (walkGate g origPens pos ps fuel))
```

```lean
theorem comboGateBoth_rawValid_uncond (origPens : List (Pen P)) (start : Nat) :
    RawValid origPens (runGateBoth origPens start)
```

```lean
theorem comboGateCur_rawValid_uncond (origPens : List (Pen P)) (start : Nat) :
    RawValid origPens (runGateCur origPens start)
```

```lean
theorem comboGateBoth_eq_comboGateNext_of_chain (origPens : List (Pen P)) (start : Nat)
    (ch : origPens.IsChain links) (hstart : start ≤ origPens.length) :
    traceGateBoth origPens start = traceGateNext origPens start
```

```lean
theorem atTimeGate_none_of_atTime81_none (g : RawGate P) (origPens : List (Pen P))
    (pos : Nat → Nat) (ps : List (Pen P))
    (h : atTime81 0 0 ps = none) :
    atTimeGate g origPens pos ps = none
```

```lean
theorem winnerGate_none_of_winner81_none (g : RawGate P) (origPens : List (Pen P))
    (pos : Nat → Nat) (ps : List (Pen P))
    (h : winner81 0 0 ps = none) :
    winnerGate g origPens pos ps = none
```

```lean
theorem walkGate_eq_walkB81_of_rowGate (g : RawGate P) (origPens : List (Pen P))
    (pred : SegRow → Bool)
    (hgate_eq : ∀ pos n r, g origPens pos n r = pred (pos 0, pos n, some r))
    (pos : Nat → Nat) (ps : List (Pen P)) (fuel : Nat)
    (hall : ∀ r ∈ walkB81 pos ps fuel, ∀ kind, r.seg.endedBy = some kind →
      pred (r.seg.firstPen, r.endVertex, some kind) = true) :
    walkGate g origPens pos ps fuel = walkB81 pos ps fuel
```

```lean
theorem comboGateCur_eq_combo_of_rawValid (origPens : List (Pen P)) (start : Nat)
    (h : RawValid origPens (FM33.Table2474.runC7 origPens start)) :
    traceGateCur origPens start = traceB81 origPens start
```

```lean
theorem comboGateNext_eq_combo_of_cuts_rawStart (origPens : List (Pen P)) (start : Nat)
    (h : ∀ r ∈ traceB81 origPens start, r.seg.endedBy.isSome = true →
      rawStartValid origPens r.endVertex = true) :
    traceGateNext origPens start = traceB81 origPens start
```

```lean
theorem comboGateBoth_eq_combo_of_rawValid_and_cuts (origPens : List (Pen P)) (start : Nat)
    (hrv : RawValid origPens (FM33.Table2474.runC7 origPens start))
    (hcuts : ∀ r ∈ traceB81 origPens start, r.seg.endedBy.isSome = true →
      rawStartValid origPens r.endVertex = true) :
    traceGateBoth origPens start = traceB81 origPens start
```

```lean
theorem comboGateNext_both_eq_combo_of_rawValidAll_openLast (origPens : List (Pen P)) (start : Nat)
    (hstart : start ≤ origPens.length)
    (hrva : RawValidAll origPens (FM33.Table2474.runC7 origPens start))
    (hlast : ∀ l, (traceB81 origPens start).getLast? = some l → l.seg.endedBy = none) :
    traceGateNext origPens start = traceB81 origPens start ∧
    traceGateBoth origPens start = traceB81 origPens start
```

```lean
theorem traceGateHull_rows_eq (g : RawGate P) (origPens : List (Pen P)) (start : Nat) :
    (traceGateHull g origPens start).map HullRow.row = traceGate g origPens start
```

```lean
theorem traceGateHull_cuts_eq (g : RawGate P) (origPens : List (Pen P)) (start : Nat) :
    projHull (traceGateHull g origPens start) = projRows (traceGate g origPens start)
```

```lean
theorem traceGateHull_bounds (g : RawGate P) (origPens : List (Pen P)) (start : Nat)
    (hstart : start ≤ origPens.length) :
    ∀ h ∈ traceGateHull g origPens start,
      h.origStart < h.origEnd ∧
      h.origEnd ≤ origPens.length ∧
      h.origPens = (origPens.drop h.origStart).take (h.origEnd - h.origStart) ∧
      h.origPens ≠ [] ∧
      h.actualRange.isSome = true
```

```lean
theorem traceGateHull_actualRange_extrema (g : RawGate P) (origPens : List (Pen P)) (start : Nat)
    (hstart : start ≤ origPens.length) :
    ∀ h ∈ traceGateHull g origPens start,
      ∃ r : Bar P, h.actualRange = some r ∧
        (∀ q ∈ h.origPens, r.lo ≤ q.range.lo) ∧
        (∃ q ∈ h.origPens, q.range.lo = r.lo) ∧
        (∀ q ∈ h.origPens, q.range.hi ≤ r.hi) ∧
        (∃ q ∈ h.origPens, q.range.hi = r.hi)
```

```lean
theorem traceGateHull_toSeg_extrema (g : RawGate P) (origPens : List (Pen P)) (start : Nat)
    (hstart : start ≤ origPens.length) :
    ∀ h ∈ traceGateHull g origPens start,
      ∃ seg : Seg P, h.toSeg? = some seg ∧
        (∀ q ∈ h.origPens, seg.range.lo ≤ q.range.lo) ∧
        (∃ q ∈ h.origPens, q.range.lo = seg.range.lo) ∧
        (∀ q ∈ h.origPens, q.range.hi ≤ seg.range.hi) ∧
        (∃ q ∈ h.origPens, q.range.hi = seg.range.hi)
```

```lean
theorem comboGateNextHull_actualRange_extrema (origPens : List (Pen P)) (start : Nat)
    (hstart : start ≤ origPens.length) :
    ∀ h ∈ traceGateNextHull origPens start,
      ∃ r : Bar P, h.actualRange = some r ∧
        (∀ q ∈ h.origPens, r.lo ≤ q.range.lo) ∧
        (∃ q ∈ h.origPens, q.range.lo = r.lo) ∧
        (∀ q ∈ h.origPens, q.range.hi ≤ r.hi) ∧
        (∃ q ∈ h.origPens, q.range.hi = r.hi)
```

```lean
theorem comboGateBothHull_actualRange_extrema (origPens : List (Pen P)) (start : Nat)
    (hstart : start ≤ origPens.length) :
    ∀ h ∈ traceGateBothHull origPens start,
      ∃ r : Bar P, h.actualRange = some r ∧
        (∀ q ∈ h.origPens, r.lo ≤ q.range.lo) ∧
        (∃ q ∈ h.origPens, q.range.lo = r.lo) ∧
        (∀ q ∈ h.origPens, q.range.hi ≤ r.hi) ∧
        (∃ q ∈ h.origPens, q.range.hi = r.hi)
```

```lean
theorem comboGateCurHull_actualRange_extrema (origPens : List (Pen P)) (start : Nat)
    (hstart : start ≤ origPens.length) :
    ∀ h ∈ traceGateCurHull origPens start,
      ∃ r : Bar P, h.actualRange = some r ∧
        (∀ q ∈ h.origPens, r.lo ≤ q.range.lo) ∧
        (∃ q ∈ h.origPens, q.range.lo = r.lo) ∧
        (∀ q ∈ h.origPens, q.range.hi ≤ r.hi) ∧
        (∃ q ∈ h.origPens, q.range.hi = r.hi)
```

（本文件公开定理共 37 条。）

### `ChanExplore/ComboGateStable.lean`

```lean
theorem prefixStable_gateNext : PrefixStableGate (gateNext (P
```

```lean
theorem prefixStable_gateCur : PrefixStableGate (gateCur (P
```

```lean
theorem prefixStable_gateBoth : PrefixStableGate (gateBoth (P
```

```lean
theorem walkGate_stable (g : RawGate P) (hg : PrefixStableGate g)
    (origX origY : List (Pen P)) (pos : Nat → Nat) {xs ys : List (Pen P)} (f₁ f₂ : Nat)
    (hpO : origX <+: origY) (hp : xs <+: ys) (hf : f₁ ≤ f₂)
    (hpos : PosInvBase origX.length pos xs.length)
    (chY : ys.IsChain links) (hgY : ∀ d, geometry d ys) :
    confirmedRows (walkGate g origX pos xs f₁) <+: confirmedRows (walkGate g origY pos ys f₂)
```

```lean
theorem comboGate_stable (g : RawGate P) (hg : PrefixStableGate g)
    (pens : List (Pen P)) (k start : Nat)
    (ch : pens.IsChain links) (hgP : ∀ d, geometry d pens) :
    confirmedRows (traceGate g (pens.take k) start) <+: confirmedRows (traceGate g pens start)
```

```lean
theorem comboGate_stable_append (g : RawGate P) (hg : PrefixStableGate g)
    (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hgP : ∀ d, geometry d (pens ++ extra)) :
    confirmedRows (traceGate g pens start) <+: confirmedRows (traceGate g (pens ++ extra) start)
```

```lean
theorem comboGateNext_stable (pens : List (Pen P)) (k start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d, geometry d pens) :
    confirmedRows (traceGateNext (pens.take k) start) <+: confirmedRows (traceGateNext pens start)
```

```lean
theorem comboGateNext_stable_append (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d, geometry d (pens ++ extra)) :
    confirmedRows (traceGateNext pens start) <+: confirmedRows (traceGateNext (pens ++ extra) start)
```

```lean
theorem comboGateBoth_stable (pens : List (Pen P)) (k start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d, geometry d pens) :
    confirmedRows (traceGateBoth (pens.take k) start) <+: confirmedRows (traceGateBoth pens start)
```

```lean
theorem comboGateBoth_stable_append (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d, geometry d (pens ++ extra)) :
    confirmedRows (traceGateBoth pens start) <+: confirmedRows (traceGateBoth (pens ++ extra) start)
```

```lean
theorem comboGateCur_stable (pens : List (Pen P)) (k start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d, geometry d pens) :
    confirmedRows (traceGateCur (pens.take k) start) <+: confirmedRows (traceGateCur pens start)
```

```lean
theorem comboGateCur_stable_append (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d, geometry d (pens ++ extra)) :
    confirmedRows (traceGateCur pens start) <+: confirmedRows (traceGateCur (pens ++ extra) start)
```

（本文件公开定理共 12 条。）

### `ChanTest/Step4Table26.lean`

```lean
theorem gateNext_79_upper     : runGateNext q79_upper     0 = runC7 q79_upper     0
```

```lean
theorem gateNext_79_lower     : runGateNext q79_lower     0 = runC7 q79_lower     0
```

```lean
theorem gateNext_79_lower_mod : runGateNext q79_lower_mod 0 = runC7 q79_lower_mod 0
```

```lean
theorem gateNext_79_upper_nt1 : runGateNext q79_upper_nt1 0 = runC7 q79_upper_nt1 0
```

```lean
theorem gateNext_79_upper_nt2 : runGateNext q79_upper_nt2 0 = runC7 q79_upper_nt2 0
```

```lean
theorem gateBoth_79_upper     : runGateBoth q79_upper     0 = runC7 q79_upper     0
```

```lean
theorem gateBoth_79_lower     : runGateBoth q79_lower     0 = runC7 q79_lower     0
```

```lean
theorem gateBoth_79_lower_mod : runGateBoth q79_lower_mod 0 = runC7 q79_lower_mod 0
```

```lean
theorem gateBoth_79_upper_nt1 : runGateBoth q79_upper_nt1 0 = runC7 q79_upper_nt1 0
```

```lean
theorem gateBoth_79_upper_nt2 : runGateBoth q79_upper_nt2 0 = runC7 q79_upper_nt2 0
```

```lean
theorem gateCur_79_upper      : runGateCur  q79_upper     0 = runC7 q79_upper     0
```

```lean
theorem gateCur_79_lower      : runGateCur  q79_lower     0 = runC7 q79_lower     0
```

```lean
theorem gateCur_79_lower_mod  : runGateCur  q79_lower_mod 0 = runC7 q79_lower_mod 0
```

```lean
theorem gateCur_79_upper_nt1  : runGateCur  q79_upper_nt1 0 = runC7 q79_upper_nt1 0
```

```lean
theorem gateCur_79_upper_nt2  : runGateCur  q79_upper_nt2 0 = runC7 q79_upper_nt2 0
```

```lean
theorem gateNext_81_1a : runGateNext q81_1a 0 = runC7 q81_1a 0
```

```lean
theorem gateNext_81_1b : runGateNext q81_1b 0 = runC7 q81_1b 0
```

```lean
theorem gateNext_81_1c : runGateNext q81_1c 0 = runC7 q81_1c 0
```

```lean
theorem gateNext_81_1d : runGateNext q81_1d 0 = runC7 q81_1d 0
```

```lean
theorem gateNext_81_1e : runGateNext q81_1e 0 = runC7 q81_1e 0
```

```lean
theorem gateNext_81_1f : runGateNext q81_1f 0 = runC7 q81_1f 0
```

```lean
theorem gateNext_81_1g : runGateNext q81_1g 0 = runC7 q81_1g 0
```

```lean
theorem gateNext_81_1h : runGateNext q81_1h 0 = runC7 q81_1h 0
```

```lean
theorem gateNext_81_1i : runGateNext q81_1i 0 = runC7 q81_1i 0
```

```lean
theorem gateBoth_81_1a : runGateBoth q81_1a 0 = runC7 q81_1a 0
```

```lean
theorem gateBoth_81_1b : runGateBoth q81_1b 0 = runC7 q81_1b 0
```

```lean
theorem gateBoth_81_1c : runGateBoth q81_1c 0 = runC7 q81_1c 0
```

```lean
theorem gateBoth_81_1d : runGateBoth q81_1d 0 = runC7 q81_1d 0
```

```lean
theorem gateBoth_81_1e : runGateBoth q81_1e 0 = runC7 q81_1e 0
```

```lean
theorem gateBoth_81_1f : runGateBoth q81_1f 0 = runC7 q81_1f 0
```

```lean
theorem gateBoth_81_1g : runGateBoth q81_1g 0 = runC7 q81_1g 0
```

```lean
theorem gateBoth_81_1h : runGateBoth q81_1h 0 = runC7 q81_1h 0
```

```lean
theorem gateBoth_81_1i : runGateBoth q81_1i 0 = runC7 q81_1i 0
```

```lean
theorem gateCur_81_1a  : runGateCur  q81_1a 0 = runC7 q81_1a 0
```

```lean
theorem gateCur_81_1b  : runGateCur  q81_1b 0 = runC7 q81_1b 0
```

```lean
theorem gateCur_81_1c  : runGateCur  q81_1c 0 = runC7 q81_1c 0
```

```lean
theorem gateCur_81_1d  : runGateCur  q81_1d 0 = runC7 q81_1d 0
```

```lean
theorem gateCur_81_1e  : runGateCur  q81_1e 0 = runC7 q81_1e 0
```

```lean
theorem gateCur_81_1f  : runGateCur  q81_1f 0 = runC7 q81_1f 0
```

```lean
theorem gateCur_81_1g  : runGateCur  q81_1g 0 = runC7 q81_1g 0
```

```lean
theorem gateCur_81_1h  : runGateCur  q81_1h 0 = runC7 q81_1h 0
```

```lean
theorem gateCur_81_1i  : runGateCur  q81_1i 0 = runC7 q81_1i 0
```

```lean
theorem gateNext_81_2a : runGateNext q81_2a 0 = runC7 q81_2a 0
```

```lean
theorem gateNext_81_2b : runGateNext q81_2b 0 = runC7 q81_2b 0
```

```lean
theorem gateNext_81_2c : runGateNext q81_2c 0 = runC7 q81_2c 0
```

```lean
theorem gateNext_81_2d : runGateNext q81_2d 0 = runC7 q81_2d 0
```

```lean
theorem gateNext_81_2e : runGateNext q81_2e 0 = runC7 q81_2e 0
```

```lean
theorem gateNext_81_2f : runGateNext q81_2f 0 = runC7 q81_2f 0
```

```lean
theorem gateNext_81_2g : runGateNext q81_2g 0 = runC7 q81_2g 0
```

```lean
theorem gateNext_81_2h : runGateNext q81_2h 0 = runC7 q81_2h 0
```

```lean
theorem gateNext_81_2i : runGateNext q81_2i 0 = runC7 q81_2i 0
```

```lean
theorem gateBoth_81_2a : runGateBoth q81_2a 0 = runC7 q81_2a 0
```

```lean
theorem gateBoth_81_2b : runGateBoth q81_2b 0 = runC7 q81_2b 0
```

```lean
theorem gateBoth_81_2c : runGateBoth q81_2c 0 = runC7 q81_2c 0
```

```lean
theorem gateBoth_81_2d : runGateBoth q81_2d 0 = runC7 q81_2d 0
```

```lean
theorem gateBoth_81_2e : runGateBoth q81_2e 0 = runC7 q81_2e 0
```

```lean
theorem gateBoth_81_2f : runGateBoth q81_2f 0 = runC7 q81_2f 0
```

```lean
theorem gateBoth_81_2g : runGateBoth q81_2g 0 = runC7 q81_2g 0
```

```lean
theorem gateBoth_81_2h : runGateBoth q81_2h 0 = runC7 q81_2h 0
```

```lean
theorem gateBoth_81_2i : runGateBoth q81_2i 0 = runC7 q81_2i 0
```

```lean
theorem gateCur_81_2a  : runGateCur  q81_2a 0 = runC7 q81_2a 0
```

```lean
theorem gateCur_81_2b  : runGateCur  q81_2b 0 = runC7 q81_2b 0
```

```lean
theorem gateCur_81_2c  : runGateCur  q81_2c 0 = runC7 q81_2c 0
```

```lean
theorem gateCur_81_2d  : runGateCur  q81_2d 0 = runC7 q81_2d 0
```

```lean
theorem gateCur_81_2e  : runGateCur  q81_2e 0 = runC7 q81_2e 0
```

```lean
theorem gateCur_81_2f  : runGateCur  q81_2f 0 = runC7 q81_2f 0
```

```lean
theorem gateCur_81_2g  : runGateCur  q81_2g 0 = runC7 q81_2g 0
```

```lean
theorem gateCur_81_2h  : runGateCur  q81_2h 0 = runC7 q81_2h 0
```

```lean
theorem gateCur_81_2i  : runGateCur  q81_2i 0 = runC7 q81_2i 0
```

```lean
theorem gateNext_78_52      : runGateNext q78_52      0 = runC7 q78_52      0
```

```lean
theorem gateNext_67_28_up   : runGateNext q67_28_up   0 = runC7 q67_28_up   0
```

```lean
theorem gateNext_67_28_down : runGateNext q67_28_down 0 = runC7 q67_28_down 0
```

```lean
theorem gateBoth_78_52      : runGateBoth q78_52      0 = runC7 q78_52      0
```

```lean
theorem gateBoth_67_28_up   : runGateBoth q67_28_up   0 = runC7 q67_28_up   0
```

```lean
theorem gateBoth_67_28_down : runGateBoth q67_28_down 0 = runC7 q67_28_down 0
```

```lean
theorem gateCur_78_52       : runGateCur  q78_52      0 = runC7 q78_52      0
```

```lean
theorem gateCur_67_28_up    : runGateCur  q67_28_up   0 = runC7 q67_28_up   0
```

```lean
theorem gateCur_67_28_down  : runGateCur  q67_28_down 0 = runC7 q67_28_down 0
```

```lean
theorem score_r2_c7 :
    scoreR2_drawn4 (runC7 · 0) = 4 ∧
    scoreR2_textMod5 (runC7 · 0) = 5 ∧
    scoreR2_rest17 (runC7 · 0) = 17 ∧
    scoreAll26GradeAB (runC7 · 0) = 26
```

```lean
theorem score_r2_gateNext :
    scoreR2_drawn4 (runGateNext · 0) = 4 ∧
    scoreR2_textMod5 (runGateNext · 0) = 5 ∧
    scoreR2_rest17 (runGateNext · 0) = 17 ∧
    scoreAll26GradeAB (runGateNext · 0) = 26
```

```lean
theorem score_r2_gateBoth :
    scoreR2_drawn4 (runGateBoth · 0) = 4 ∧
    scoreR2_textMod5 (runGateBoth · 0) = 5 ∧
    scoreR2_rest17 (runGateBoth · 0) = 17 ∧
    scoreAll26GradeAB (runGateBoth · 0) = 26
```

```lean
theorem score_r2_gateCur :
    scoreR2_drawn4 (runGateCur · 0) = 4 ∧
    scoreR2_textMod5 (runGateCur · 0) = 5 ∧
    scoreR2_rest17 (runGateCur · 0) = 17 ∧
    scoreAll26GradeAB (runGateCur · 0) = 26
```

```lean
theorem lesson79_all_segs_rawValid :
    allSegsRawValid q79_upper (runC7 q79_upper 0) = true ∧
    allSegsRawValid q79_lower (runC7 q79_lower 0) = true ∧
    allSegsRawValid q79_lower_mod (runC7 q79_lower_mod 0) = true
```

（本文件公开定理共 83 条。）

### `ChanTest/Step4Witnesses.lean`

```lean
theorem ps16_valid_chain :
    ps16.length = 16 ∧
    penSummaryRat ps16 = expectedSummaryRat .up (toRatList vv16) ∧
    ps16.IsChain links
```

```lean
theorem ps13_valid_chain :
    ps13.length = 13 ∧
    penSummaryRat ps13 = expectedSummaryRat .up (toRatList vv13) ∧
    ps13.IsChain links
```

```lean
theorem ps16_slice_6_13_only_common_fails :
    let sl := rawSlice ps16 6 13
    sl.length = 7 ∧
    (sl.take 3).map (fun p => (p.range.lo, p.range.hi)) = [(4, 12), (0, 12), (0, 2)] ∧
    (segmentOfPens 6 (some .noGap) sl).isNone = true ∧
    (match sl with
      | a :: b :: c :: more =>
        !decide (overlapsList a.range [b.range, c.range]) &&
        (more.length % 2 == 0) &&
        decide ((a :: b :: c :: more).IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot)) &&
        advances a.dir a.start.pivot.extreme ((c :: more).getLast (by simp)).stop.pivot.extreme
      | _ => false) = true
```

```lean
theorem c4_rawValid_counterexample :
    runC4 ps16 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 13, some .noGap), (13, 16, none)] ∧
    ¬ RawValid ps16 (runC4 ps16 0)
```

```lean
theorem c7_rawValid_counterexample :
    runC7 ps16 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 13, some .noGap), (13, 16, none)] ∧
    ¬ RawValid ps16 (runC7 ps16 0)
```

```lean
theorem d1_rawValid_counterexample :
    projRows (traceD1 ps16 0) =
      [(0, 3, some .noGap), (3, 6, some .noGap), (6, 13, some .noGap), (13, 16, none)] ∧
    ¬ RawValid ps16 (projRows (traceD1 ps16 0))
```

```lean
theorem d2_rawValid_counterexample :
    projRows (traceD2 ps16 0) =
      [(0, 3, some .noGap), (3, 6, some .noGap), (6, 13, some .noGap), (13, 16, none)] ∧
    ¬ RawValid ps16 (projRows (traceD2 ps16 0))
```

```lean
theorem ps16_gate_and_safe_outputs :
    runGateNext ps16 0 = [(0, 3, some .noGap), (3, 16, none)] ∧
    runGateBoth ps16 0 = [(0, 3, some .noGap), (3, 16, none)] ∧
    runGateCur ps16 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 15, none)] ∧
    (runGateNext ps16 0).all (fun r => decide (RawSegValid ps16 r)) = true ∧
    (runGateBoth ps16 0).all (fun r => decide (RawSegValid ps16 r)) = true ∧
    (projRows (traceD3 ps16 0)).all (fun r => decide (RawSegValid ps16 r)) = true ∧
    (projRows (trace81NoSweep ps16 0)).all (fun r => decide (RawSegValid ps16 r)) = true
```

```lean
theorem ps16_sweep_alone_causes_violation :
    (match winner81 0 0 ps16 with
      | none => false
      | some w1 =>
        let k1 := w1.row.confirmIdx.getD 0
        let (qs1, h1) := FM33.Absorb.B.reduceB w1.cut w1.row.seg.endedBy k1 (ps16.drop (w1.size + 1))
        match winner81 0 0 qs1 with
        | none => false
        | some w2 =>
          let k2 := w2.row.confirmIdx.getD 0
          let (qs2, h2) := FM33.Absorb.B.reduceB w2.cut w2.row.seg.endedBy k2 (qs1.drop (w2.size + 1))
          match winner81 0 0 qs2 with
          | none => false
          | some w3 =>
            w1.cut.extra == 0 && h1 == 4 &&
            w2.cut.extra == 0 && h2 == 0 &&
            w3.cut.extra == 0) = true
```

```lean
theorem gateNext_both_disagree_when_combo_rawValid :
    runC7 ps13 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 13, none)] ∧
    RawValid ps13 (runC7 ps13 0) ∧
    ¬ RawValidAll ps13 (runC7 ps13 0) ∧
    runGateNext ps13 0 = [(0, 3, some .noGap), (3, 12, none)] ∧
    runGateBoth ps13 0 = [(0, 3, some .noGap), (3, 12, none)] ∧
    runGateNext ps13 0 ≠ runC7 ps13 0 ∧
    runGateBoth ps13 0 ≠ runC7 ps13 0 ∧
    runGateCur ps13 0 = runC7 ps13 0
```

```lean
theorem ps16_prefix_evolution :
    runC7 (ps16.take 8) 0 = [(0, 3, some .noGap), (3, 8, none)] ∧
    runGateNext (ps16.take 8) 0 = [(0, 3, some .noGap), (3, 8, none)] ∧
    runC7 (ps16.take 10) 0 = [(0, 3, some .noGap), (3, 10, none)] ∧
    runGateNext (ps16.take 10) 0 = [(0, 3, some .noGap), (3, 10, none)] ∧
    runC7 (ps16.take 12) 0 = [(0, 3, some .noGap), (3, 12, none)] ∧
    runGateNext (ps16.take 12) 0 = [(0, 3, some .noGap), (3, 12, none)] ∧
    runC7 (ps16.take 13) 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 13, none)] ∧
    runGateNext (ps16.take 13) 0 = [(0, 3, some .noGap), (3, 12, none)] ∧
    runC7 (ps16.take 16) 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 13, some .noGap), (13, 16, none)] ∧
    runGateNext (ps16.take 16) 0 = [(0, 3, some .noGap), (3, 16, none)]
```

（本文件公开定理共 11 条。）


## 七、没做完或证不出的

本步 A、B、C、D、E 五大交付项与 7 个新增定理模块（176 条手写公开定理，公理审计覆盖全部 1,003 条公开及私有定理，零违规）已全部完成，无因卡点放弃的目标定理。以下三项范围与边界限制如实记明：

1. **16 笔与 13 笔最短性的形式化下界未单独定理化**：第 4.4 节从结构上说明了产生开放段违反及 `ComboGateNext`/`ComboGateBoth` 分歧至少需要 13 笔、产生已确认段违反至少需要 16 笔，且全量 `n = 1..11`（12,377,622 条链）与随机 `n = 12..24`（208,000 条链）实测均未见更短反例；但未对 `n = 12..15` 做指数级全量枚举，也未把「对任意 `n ≤ 15` 的共端链，C4/C7/D1/D2 均满足 `RawValid`」另立一条独立 Lean 定理。
2. **全量 `n = 1..11` 拆分两份无重叠日志汇总**：`n = 1..10`（3,523,034 条链，全 11 算法含稳定性）存于 `logs/step4-exhaust-10.log`，`n = 11`（8,854,588 条链，跳过 `depth < 10` 重复计算，在 `depth = 10` 算三门父节点并在 `depth = 11` 算全 11 算法）存于 `logs/step4-exhaust-11.log`；两份日志均各自通过 DP 精确计数校验且 `invalid = 0`，报告表二为二者逐项精确相加结果。
3. **非共端链分歧未单造人工反例**：在所有共端链输入上已证 `comboGateBoth_eq_comboGateNext_of_chain`；对不满足共端链的人工拼装输入，`ComboGateBoth` 仍无条件保证 `RawValid`（`comboGateBoth_rawValid_uncond`），而 `ComboGateNext` 不假设原链连续性。本步未另写人工非共端链上的二者分歧测试。

## 八、产物清单与核验位置

### 8.1 基线与 `Chan/Defs` 完整性核验

- 固定基线提交：`d30836a667445adfa75ea4193db4a38af032f03f`。
- `Chan/Defs/` 下全部 27 份 `.lean` 文件开工前逐字节比对固定提交远端原文 0 差异，收尾后再次校验 `diff -u Defs.before.sha256 Defs.after.sha256` 为 0 差异，且与第一步至第三步清单摘要完全一致：
  - `Defs.before.sha256`：`094bf22a1225867e1d0938bf6e706bf8e24a5f017b917f13d610341ff7182bd7`
  - `Defs.after.sha256`：`094bf22a1225867e1d0938bf6e706bf8e24a5f017b917f13d610341ff7182bd7`
- 除本步新增的 8 份源码文件（7 份定理与见证模块 + 1 份枚举脚本 `Step4Enum.lean`）外，`NEW4/` 中其余 104 份既有文件（含 `lakefile.toml`、`lean-toolchain`、`Chan/Defs/*`、全部既有候选定义与第一至三步定理文件）逐字节校验零改动。
- 禁用词检查（`sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern`）：全部 8 份新增 Lean 文件零命中。

### 8.2 构建日志与全覆盖公理审计日志

- 全仓严格构建日志（`run.sh lake build --wfail --no-ansi`，3,752 个任务，零错误零警告）：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step4/logs/build-wfail.log`
- 初始基线构建日志：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step4/logs/init-build.log`
- 全覆盖公理审计日志（由 `drafts/CheckStep4Axioms.lean` 通过 Lean 元编程遍历全部 7 个新增模块中的 1,003 条公开与 `_private.*` 定理，全部仅依赖 `[propext, Classical.choice, Quot.sound]` 之子集，`bad = 0`）：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step4/AXIOMS.log`
- 全量与随机枚举及 16 笔逐笔日志：
  - `/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step4/logs/step4-exhaust-10.log`
  - `/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step4/logs/step4-exhaust-11.log`
  - `/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step4/logs/step4-random.log`
  - `/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step4/logs/trace16.log`

### 8.3 本步全部产物 sha256 清单（同步存盘于 `Sources.sha256`）

```text
1150b6a97ba6d19b485b68a4802b994ff5e75e5614bffa19fc8b3118958d0309  AXIOMS.log
094bf22a1225867e1d0938bf6e706bf8e24a5f017b917f13d610341ff7182bd7  Defs.after.sha256
094bf22a1225867e1d0938bf6e706bf8e24a5f017b917f13d610341ff7182bd7  Defs.before.sha256
0458233ac814c1ce921b9d0caf8b7f636e15cf3d96f3caa288258dbf19cf11c4  NEW4/ChanExplore/ComboGate.lean
4872c0638ffebae8f5b6751339fc3d0ef758c40473b61407258bdc005539551e  NEW4/ChanExplore/ComboGateStable.lean
bebebf6192e9fe898c9930be44c78cc8f936391fd6aedfa2867d79c48870282f  NEW4/ChanExplore/ComboGateWellFormed.lean
6cc6145ea90709b4f5cc798caa95cc5276ad006d9793e5d370bd4068e2f626a8  NEW4/ChanExplore/D3RawValid.lean
909b0c994ae76d98114d2dd091394f4426a2e606f49d29639f58cc7090b8fcc8  NEW4/ChanExplore/RawValid.lean
5d92c56e84b5ebae957288f120a3c3de1febcc4e96f9c8b682470486e7201805  NEW4/ChanTest/Step4Enum.lean
4a5ef9dfe8ab098c4728d827d5dfb77ce9d28eb976c13100440033a026c7be6a  NEW4/ChanTest/Step4Table26.lean
3819b65900ec0b293322ef9979d41a7b4ffd53a704e4703a2785a04854ffb2fe  NEW4/ChanTest/Step4Witnesses.lean
294283169d3b19590105a3ffc268bf326d472afacb3f02ab1be6aa2e27a1a0c7  drafts/CheckStep4Axioms.lean
2c065d8f02d5038306fa596032a60c063e55704e07ea4a119ca758df88db15b2  drafts/SearchD3.lean
a8e89b389ff2903a525fd7e4e81c6411ed91d15b85080989c31264826b4bf75d  drafts/Step4Exhaust11.lean
8b513c2084000cdd747229f3bb295d51e7109eefd2e9eea11e08027f291030ff  drafts/Trace16.lean
d7c4abb16f81d6cf493dea8cbf81924aa9712b9e68c6322167732d013d3e1495  logs/build-wfail.log
9c26f882a2c0b518c61f979efa46d72b7a76047bf33906fc7fd20029338b77c6  logs/init-build.log
297b93580853cad1c80107cab989b1a7f6645e8890bf5812329fb74398974efe  logs/step4-exhaust-10.log
959e9d2eee1b2f030737622534507aee1f639d721aa7fbf620fde9111d834f9d  logs/step4-exhaust-11.log
4ad8b7eb0e8eeb2e00fc9837480cec1e8b5724630b1fa1b951e34fa18a4c9d51  logs/step4-random.log
c5c502289c0446ad2aca9947ac8071f967a145e2232731e430ac246dadc64c30  logs/trace16.log
0a28c52dd07df1feee83c13576016479ca3cccacc37d3e13c0b6dfb3e76ed6bd  run.sh
```

### 8.4 镜像同步

本目录通过 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "2474-step4"` 同步至远端孤立分支 `wip/fm-pre-research-mirror`（相对路径 `pre-research/fm33-pre-2474-step4/`）。因提交哈希依赖本报告内容本身，实际生成的镜像提交 SHA 见最终汇报（亦可在镜像检出用 `git log -1 --format=%H -- pre-research/fm33-pre-2474-step4/REPORT.md` 核查）。
