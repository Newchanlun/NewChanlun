# 票 #2474 第二步：组合候选的结构定理与剩余分歧一致域（`fm33-pre-2474-stability`）

## 一、结论汇总

1. **A 项（组合候选延拓稳定，对应原文 `071:38`「线段的划分，都是可以当下完成的」）**：**成立，已由 Lean 内核定理证毕**（`FM33.Combo.Stable.combo_stable`、`combo_stable_append`、`combo_stable_endpoints`、`combo_stable_connectPivots`）。最小前提仅两项：共端链（`pens.IsChain links`）与双向几何（`∀ d, geometry d pens`），**不需要无并列前提**，对任意线序价位 `P`、任意起点 `start`、任意截断与末尾追加长度均成立。经验交叉核查中，价位 `0..5`、长度 `1..10` 双向全量 **3,523,034** 条交替共端折线及价位 `0..8`、长度 `11..18` 随机 **40,000** 条更长折线（逐全部前缀核对）均为 **0 改写**。
2. **B 项（良构与确定性）**：**全部由 Lean 内核定理证毕**（`FM33.Combo.WellFormed.walkB81_fuel_indep`、`combo_deterministic`、`combo_wellformed_uncond`、`combo_wellformed`）。输出对充足燃料无关且由输入唯一确定；每段内部与原始跨度均至少 3 笔且为奇数笔，相邻段首尾相接且方向严格交替，覆盖输入前缀 `[start, lastEnd] ⊆ [start, pens.length]`，除末段外全部已确认。
3. **C 项（端点与实际高低点）**：**不成立（已由否定全称定理与最短内核反例证毕）**。即使限定输入经受检原版管线 `klineNormalize ⟨.up⟩` 与 `parsePens oldPenRule` 解析且满足共端链与双向几何，组合候选输出的已确认线段起点与终点均不恒为其覆盖原始笔区间 `[firstPen, endVertex)` 内的实际极值。
   - **已确认段（`endedBy.isSome`）**：在 `0..5`、至多 `10` 笔全量枚举的 **749,072** 个已确认段中，**302,750** 段违反（**40.42%**），位于 731,612 条含已确认段折线的 302,750 条中（41.38%）。起点违反 **300,258** 段（40.08%），最短反例 **6 笔**（`[1, 2, 0, 3, 1, 2, 0]`）；终点违反 **7,550** 段（1.01%），最短反例 **8 笔**（`[0, 4, 1, 2, 0, 3, 1, 2, 0]`）；双端同时违反 **5,058** 段（0.68%），最短 **8 笔**（`[1, 4, 1, 2, 0, 3, 1, 2, 0]`）。
   - **未完成末段（`endedBy = none`，单独统计）**：在同枚举的 **3,320,990** 个未完成末段中，**2,359,112** 个违反（**71.04%**；起点违反 1,652,852 个占 49.77%，终点违反 1,347,852 个占 40.59%，双端 641,592 个占 19.32%）；最短反例 **3 笔**（起点 `[1, 2, 0, 2]`，终点 `[0, 2, 0, 1]`）。
4. **D 项（原文未讲的三处剩余分歧面与一致域）**：三处单点变体（D1 分界前 K 线式方向、D2 按并入后中心元素判缺口、D3 确认笔只并紧邻一根 `sweep1`）在第一步 26 组正文判例上经 `decide +kernel` 全表核检均为 **26 / 26 全合（0 格不同）**，即均未被现有正文判例淘汰；但三者在更长折线上均与 `Combo` 存在实质分歧，且各自内核短链下界定理与最短分歧见证精确吻合：
   - **D1**：`≤ 9` 笔共端链恒等（`traceD1_eq_combo_short`），全量 `n = 1..10` 共 **4,352** 条不同（全在 `n = 10`，占 `n = 1..10` 的 0.1235%），最短 **10 笔**（`[0, 3, 1, 2, 0, 1, 0, 4, 2, 3, 0]`）；一致域充分条件为 `D1SafeSeq`（首次逆向非包含步后不再有包含，自动覆盖长度 `≤ 2` 与无包含特征序列）。
   - **D2**：`≤ 7` 笔共端链恒等（`traceD2_eq_combo_short`），全量 `n = 1..10` 共 **12,564** 条不同（`n = 8..10`，占 0.3566%），最短 **8 笔**（`[0, 1, 0, 4, 0, 3, 2, 3, 0]`）；内核定理进一步证明 D2 分歧**严格单向**（`D2GapUnchanged_of_hasGap`：原首笔有缺口时永不变为无缺口；仅原无缺口且后续反向笔远端越过 `l` 近端并入制造假缺口时才分歧，见 `D2GapUnchanged_of_no_cross`）。
   - **D3**：`≤ 9` 笔无条件逐行恒等（`traceD3_eq_combo_short`），局部精确充要条件为「确认笔不发生连续两次同向包含吞并」（`sweep_eq_sweep1_iff`）；全量 `n = 1..10` 上线段端点与终结类型摘要（`SegRow`）**0 条不同**，仅在 `n = 10` 出现 **19,544** 条内部 `Row` 约化笔数不同（最短 10 笔 `[0, 1, 0, 3, 1, 2, 0, 1, 0, 1, 0]`）；在 `n = 11` 立即产生 `SegRow` 与已确认段数实质分歧（`n = 11..18` 随机 40,000 条中 `SegRow` 不同 **507** 条占 1.27%，内部 `Row` 不同 **1,761** 条占 4.40%，11 笔见证 `[4, 6, 5, 8, 2, 6, 0, 3, 0, 2, 1, 6]` 与 0..5 价位见证 `[2, 4, 3, 5, 1, 4, 0, 3, 0, 2, 1, 5]`）。

---

## 二、A 项：组合候选的延拓稳定

### 2.1 枚举检查（全量 1 至 10 笔与随机 11 至 18 笔）

脚本：`NEW4/ChanTest/Combo2474Enum.lean`，完整运行日志：`ENUM.log`。

全量枚举覆盖价位集合 `{0, 1, 2, 3, 4, 5}` 上全部长度为 `n = 1..10`、上下两方向起笔的严格交替共端折线，每个长度均与动态规划总数 `totalByDP` 严格对拍，且每条折线均通过 `FM33.Eval.loyal` 检验（`invalid = 0`）。深度优先遍历按长度逐笔延伸，每一步直接核查父前缀已确认段列表是否为当前已确认段列表的前缀（`isPrefixList parentConf confC`）。

| 笔数 `n` | 总条数（上 + 下） | 合法检验失败 `invalid` | 延拓改写数 `rewrites` |
|---:|---:|---:|---:|
| 1 | 30（15 + 15） | 0 | 0 |
| 2 | 110（55 + 55） | 0 | 0 |
| 3 | 380（190 + 190） | 0 | 0 |
| 4 | 1,342（671 + 671） | 0 | 0 |
| 5 | 4,706（2,353 + 2,353） | 0 | 0 |
| 6 | 16,544（8,272 + 8,272） | 0 | 0 |
| 7 | 58,112（29,056 + 29,056） | 0 | 0 |
| 8 | 204,182（102,091 + 102,091） | 0 | 0 |
| 9 | 717,342（358,671 + 358,671） | 0 | 0 |
| 10 | 2,520,286（1,260,143 + 1,260,143） | 0 | 0 |
| **全量合计（1..10）** | **3,523,034** | **0** | **0** |

补充随机更长样本：价位集合 `{0..8}`，长度 `n = 11..18`，每长度每方向 2,500 条（固定种子确定性伪随机生成器，每长度 5,000 条，总计 **40,000** 条）。对每条折线逐全部非空前缀 `k = 1..n-1` 核查 `confirmedRows (traceB81 (ps.take k) 0) <+: confirmedRows (traceB81 ps 0)`，共计核查 **540,000** 个前缀延拓对：`invalid = 0`，`rewrites = 0`。

### 2.2 形式化证明、最小前提与第 81 课顺序改动说明

核心证明文件：`NEW4/ChanExplore/ComboStable.lean`。

主定理：
- `FM33.Combo.Stable.walkB81_stable`
- `FM33.Combo.Stable.combo_stable`（截断前缀形式）
- `FM33.Combo.Stable.combo_stable_append`（末尾追加形式）
- `FM33.Combo.Stable.combo_stable_endpoints`（端点与终结类型摘要形式）
- `FM33.Combo.Stable.combo_stable_connectPivots`（合法分型链 `connectPivots` 桥接推论，配合 `connectPivots_chain` 与 `connectPivots_geometry`）

**最小前提说明**：
1. `ch : pens.IsChain links`：相邻两笔首尾分型相同（共端链），自动保证方向交替且起止分型间隔满足拼接构造所需的不等式。
2. `hg : ∀ d, geometry d pens`：双向几何，即每根笔的价格闭区间 `[lo, hi]` 与其起止分型极值按方向对齐。由 `connectPivots_geometry` 可知，任何满足相邻 `ValidPenPair` 的合法分型链（即受检 `parsePens` 的正常笔输出）均自动满足此两条前提。
3. **不需要无并列前提**：与 `fm33-pre-absorb-c` 的 `B3_ties` 相同，价格允许任意并列相等；且对任意线序类型 `P` 与任意起点 `start` 均成立。

**第二种情况第 81 课顺序改动的处理机理**：
组合候选 `FM33.Combo.traceB81` 相对 `FM33.Absorb.B.traceB` 的唯一结构改动，是将 `observeBreakFractal` 替换为 `observeBreakFractal81`：在 `.secondFractal`（有缺口）分支下，同一笔到来时先更新第一、第二特征序列栈并判定分型，分型未成立时才检查该笔是否创出原段方向新极值（`advances d tip p.stop.pivot.extreme`）。证明稳定性时，这一改动通过三条引理完全闭合：
1. **第一种情况逐笔恒等**（`observeBreakFractal81_noGap_eq`）：当 `kind = .noGap` 时，`observeBreakFractal81` 与 `observeBreakFractal` 对任意输入逐笔相等。因此第一种情况的确认提取、闭式 `T2`、定位引理 `locate_all`、首笔并入 `cutAt` 与确认笔并入 `sweep` 的二分分析全部成立。
2. **第二种情况零收缩与单调持久化**（`observeBreakFractal81_kind`、`observeBreakFractal81_append`）：当赢家按 `r = .secondFractal` 确认时，`atTime81` 固定选用恒等处方 `⟨f, 0⟩`，`reduceB` 不触发 `edit` / `sweep` 收缩，余尾精确保持 `rawX <+: rawY` 且无损继承共端链与双向几何；同时 `winner81` 通过 `inits.findSome?` 按确认时刻取最早赢家，由前缀单调性立即推出 `winner81 0 0 ys = some w`。
3. **新顺序下的改写余尾无赢家引理**（`secondFractal81_two_none` 与 `rewrite_tail_no_winner81`）：延拓稳定唯一可能被破坏的节点，是前一段以 `.noGap` 确认后、确认笔在更长输入 `ys` 上发生 `sweep` 延拓改写，导致 `qsX` 不再是 `qsY` 的前缀。此时由 `sweep_dichotomy`，必须证旧约化笔列 `qsX = u0 :: (mid ++ s :: cX :: rem)` 上 `winner81 0 0 qsX = none`。分两类位置分析：
   - 切分点落在 `mid` 内（`n ≤ mid.length`）：由 `mid_stops_at_tip` 与 `stdFeatureSeq_far_eq`，切分前后末特征元素与首笔同顶/同底，必然无缺口（`¬ hasFeatureGap`），落回 `.noGap` 分支并由 `observeBreakFractal81_noGap_eq` 归结到 `fracIdx_rewrite_none`。
   - 切分点恰为 `n = mid.length + 1` 且 `rem = [x]`：这是唯一可能存在缺口从而进入 `.secondFractal` 分支的情形。此时分界后余尾恰为三笔 `[s, cX, x]`，扣除首笔 `s` 后送入 `observeBreakFractal81` 的仅剩两笔 `[cX, x]`（`cX` 与原段同向、`x` 与原段反向）。在「先认分型、后查新极值」的新顺序下，第二特征序列仅收录同向笔 `cX`，栈长至多为 1，不可能形成三元分型（`recentFeatureTurn` 恒为 `false`），因此 `secondFractal81_two_none` 证得该分支恒返 `none`。从而无论是否发生缺口，旧约化笔列必无已确认段，延拓稳定严格成立。

---

## 三、B 项与 C 项

### 3.1 B 项：良构与确定性

核心证明文件：`NEW4/ChanExplore/ComboWellFormed.lean`。

1. **燃料无关与确定性**（零前置前提）：
   - `reduceB_len_step`：每确认一段，约化后的余尾长度至少减少 3（`res.1.length + 3 ≤ ps.length`），且与消耗笔数精确守恒（`res.1.length + w.size + w.cut.extra + res.2 = ps.length`）。
   - `walkB81_fuel_indep`：对任意满足 `ps.length ≤ f₁` 且 `ps.length ≤ f₂` 的燃料，`walkB81 pos ps f₁ = walkB81 pos ps f₂`，永不因燃料耗尽截断。
   - `combo_deterministic`：`traceB81 pens start` 对任意充足燃料与 `walkB81` 恒等，输出由输入唯一确定。
2. **无条件基础良构**（`combo_wellformed_uncond`，仅需 `start ≤ pens.length`）：
   - 每段内部至少 3 笔且为奇数笔：`3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1`；
   - 每段原始跨度满足：`start ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧ r.endVertex ≤ pens.length`（覆盖输入前缀）；
   - 相邻段首尾相接：`rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen)`；
   - 首段起于 `start`：`∀ r ∈ rs.head?, r.seg.firstPen = start`；
   - 除末段外全部已确认：`∀ r ∈ rs.dropLast, r.seg.endedBy.isSome`。
3. **共端链完整良构**（`combo_wellformed`，仅需 `pens.IsChain links` 与 `start ≤ pens.length`，无需几何前提）：
   - 利用 `mark_even`、`cutAt_even_chain`、`sweep_even`、`edit_even` 证明所有并入缩减的笔数恒为偶数，配合坐标不变式 `PosInv`，进一步证得每段覆盖的原始笔数恒为奇数（`(r.endVertex - r.seg.firstPen) % 2 = 1`），且相邻段方向严格交替（`r₁.seg.a.dir ≠ r₂.seg.a.dir`）。

### 3.2 C 项：端点与实际高低点

核心见证与否定定理文件：`NEW4/ChanTest/ComboExtremaWitness.lean`；全量与随机统计来源：`ENUM.log`。

**定性结论**：组合候选 `FM33.Combo.traceB81` 输出的已确认线段端点**不恒为**该段覆盖原始笔区间 `[firstPen, endVertex)` 内的实际最高点或最低点。起点与终点各自均有内核反例，且在受检原版管线 `klineNormalize ⟨.up⟩` 与 `parsePens oldPenRule` 解析出的真实共端双向几何笔列上同样成立（否定全称定理 `confirmed_start_not_always_extreme` 与 `confirmed_end_not_always_extreme`）。

#### 3.2.1 已确认段与未完成末段分开统计（价位 0 至 5、1 至 10 笔全量枚举）

| 笔数 `n` | 已确认段数 | 已确认段违反数（比例） | 已确认起点违 / 终点违 | 未完成末段数 | 未完成末段违反数（比例） | 末段起点违 / 终点违 |
|---:|---:|---:|---:|---:|---:|---:|
| 1..2 | 0 | 0 | 0 / 0 | 0 | 0 | 0 / 0 |
| 3 | 0 | 0 | 0 / 0 | 310 | 170（54.84%） | 100 / 100 |
| 4 | 0 | 0 | 0 / 0 | 1,188 | 600（50.51%） | 404 / 292 |
| 5 | 0 | 0 | 0 / 0 | 4,270 | 3,122（73.11%） | 2,044 / 1,890 |
| 6 | 680 | 228（33.53%） | 228 / 0 | 15,294 | 9,890（64.67%） | 7,310 / 4,902 |
| 7 | 3,108 | 1,038（33.40%） | 1,038 / 0 | 54,160 | 41,542（76.70%） | 29,246 / 25,368 |
| 8 | 25,614 | 9,752（38.07%） | 9,708 / 132 | 191,484 | 132,364（69.13%） | 97,954 / 68,642 |
| 9 | 110,070 | 41,032（37.28%） | 40,822 / 630 | 675,258 | 506,696（75.04%） | 358,728 / 316,808 |
| 10 | 609,600 | 250,700（41.13%） | 248,462 / 6,788 | 2,379,026 | 1,664,728（69.98%） | 1,157,066 / 929,850 |
| **全量合计（1..10）** | **749,072** | **302,750（40.42%）** | **300,258 / 7,550**（双端 5,058） | **3,320,990** | **2,359,112（71.04%）** | **1,652,852 / 1,347,852**（双端 641,592） |

按折线条数口径（全量 `n = 1..10`）：含已确认段的折线共 731,612 条，其中 302,750 条至少有一条已确认段违反极值性质（41.38%）。

随机更长样本（`n = 11..18`，价位 `0..8`，40,000 条）对照：
- **已确认段**：共 23,707 段（位于 18,707 条折线），违反 **11,014** 段（**46.46%**；起点违 10,540 段占 44.46%，终点违 1,206 段占 5.09%，双端违 732 段占 3.09%；折线违反 10,860 / 18,707 占 58.05%）。
- **未完成末段**：共 33,565 段，违反 **22,575** 段（**67.26%**；起点违 13,034，终点违 15,844，双端 6,303）。

#### 3.2.2 最短内核反例与成因说明

全部反例均已在 `NEW4/ChanTest/ComboExtremaWitness.lean` 中用 `decide +kernel` 同时对枚举构造（`fromDir`）与真实 K 线管线（`pensOfInt`，经 `klineNormalize ⟨.up⟩` + `parsePens oldPenRule`）双口径证毕，并验证了忠实解析、共端链与双向几何：

1. **已确认段起点非极值（全局最短 6 笔）**：`[1, 2, 0, 3, 1, 2, 0]`（向上起笔）。输出 `[(0→3 N), (3→6 O)]`。首段 `0→3`（向上已确认段）起点价位 `1`，高于其内部顶点 2（第 2 笔终点）的价位 `0`。成因：线段首笔起点由前段终点或给定起点固定，第 2 笔跌破起点后第 3 笔创出新高仍满足三笔重叠与 `078:20` 顶高于底（`3 > 1`），后续三笔无缺口顶分型直接确认 `0→3`。
2. **已确认段终点非极值（全局最短 8 笔）**：`[0, 4, 1, 2, 0, 3, 1, 2, 0]`（向上起笔）。输出 `[(0→5 N), (5→8 O)]`。首段 `0→5`（向上已确认段）终点顶点 5 价位 `3`，严格低于其内部顶点 1（第 1 笔终点）的价位 `4`。成因：顶点 1 处（价位 4）之后第 2、3 笔仅运行至 `1, 2` 未构成破坏，第 4 笔回落至 `0` 使分界前标准化特征序列依次出现 `[1, 4]` 与 `[0, 2]`，其末特征元素为 `l = [0, 2]`；随后顶点 5（价位 `3`）满足门 2（`3 > 2 = l.hi`）且后续 `3→1→2→0` 形成无缺口顶分型，确认该向上段止于非历史高点 `3`。
3. **已确认段双端同时非极值（最短 8 笔）**：`[1, 4, 1, 2, 0, 3, 1, 2, 0]`（向上起笔）。输出 `[(0→5 N), (5→8 O)]`。首段 `0→5` 起点 `1 > 0`（顶点 4）且终点 `3 < 4`（顶点 1），两端均非实际极值。
4. **未完成末段非极值（全局最短 3 笔，与已确认段分开）**：起点违反 `[1, 2, 0, 2]`（`0→3 O`，起点 `1 > 0`），终点违反 `[0, 2, 0, 1]`（`0→3 O`，终点 `1 < 2`）。

---

## 四、D 项：原文未讲三处分歧面与一致域

三处变体定义见 `NEW4/ChanExplore/ComboVariants.lean`（经通用骨架 `traceBWith` 参数化，并证毕 `traceBWith_combo` 保证默认参数与 `FM33.Combo.traceB81` 逐字等价，三处变体各只改该一处，其余完全相同）。26 组正文判例逐格内核求值见 `NEW4/ChanTest/ComboVariantsTable26.lean`（78 条 `decide +kernel` 定理，输入均为未缩放有理数笔列 `q79_*`、`q81_*`、`q78_52`、`q67_28_*`）。一致域定理见 `NEW4/ChanExplore/ComboVariantsAgree.lean`，最短分歧见证见 `NEW4/ChanTest/ComboVariantsWitness.lean`。

### 4.1 D1：分界前特征序列包含处理（固定方向带回溯 `stdFeatureSeq` 对 K 线式方向 `klineFeatureSeq`）

| 维目 | 结论与内核证据 |
|---|---|
| 变体定义 | 仅将 `breakPure81` 中分界前标准化 `stdFeatureSeq d` 换为 `klineFeatureSeq d`（对齐 `Chan.Defs.Base.klineNormalize ⟨d⟩`：非包含追加时按高点升降切分包含方向，包含时仅合并末根不向前级联回溯）；其余与 `Combo` 逐行相同（入口 `FM33.Combo.Variants.traceD1`） |
| 26 组判例内核求值 | **26 / 26 全合**（与 `Combo` 差异格数：**0**；78 条全表中的 `d1_*` 26 条 `decide +kernel` 全部通过） |
| 0..5、1..10 笔全量分歧 | 总数 3,523,034 条中 **4,352** 条不同（`0.1235%`）；`n = 1..9` 全为 **0** 条，`n = 10` 为 **4,352** 条（`0.1727%`，且已确认段 `SegRow` 层面即全部不同） |
| 11..18 笔随机样本分歧 | 40,000 条中 **768** 条不同（`1.92%`，均在已确认段层面不同） |
| 全局最短分歧见证 | **10 笔**（价位 `0..4`，向上起笔）：`[0, 3, 1, 2, 0, 1, 0, 4, 2, 3, 0]`；`Combo = [(0→7 N), (7→10 O)]`，`D1 = [(0→9 O)]`。已由 `d1_10_dir_diverge` 与真实 K 线解析 `d1_10_raw_diverge` 内核证毕 |
| 一致域充分条件定理 | 1. 局部：`stdFeatureSeq_eq_klineFeatureSeq`，条件 `D1SafeSeq d xs`（在顺序扫描中一旦出现逆向非包含步，此后不再出现包含合并）；其纯结构推论含长度 `≤ 2`（`D1SafeSeq_of_len_le_two`）与相邻无包含（`D1SafeSeq_of_inclusionFree`）。<br>2. 轨迹：`traceD1_eq_combo`（沿轨迹所有余尾 `≥ 3` 笔的候选块均满足 `D1SafeSeq`）。<br>3. 纯原始输入短链下界：`traceD1_eq_combo_short`（任意共端链 `pens.length ≤ 9` 时 `traceD1 pens start = traceB81 pens start`，证得分歧至少需 **10 笔**，与最短见证精确闭合） |
| 分歧机理 | 固定方向 `stdFeatureSeq` 始终沿原段方向合并并向左回溯；当分界前特征序列出现至少 3 个元素（至少 7 笔的前置块 + 3 笔破坏确认 = 10 笔）且先发生逆向非包含步再发生包含时，`klineFeatureSeq` 已切换为反向包含方向且不回溯，改变末元素 `l` 的区间，从而改变门 2（`advances d l.near f.start`）或有无缺口判定 |

### 4.2 D2：有无缺口判定时机（按原始首笔 `m₀` 对按首笔并入后的中心元素 `m`）

| 维目 | 结论与内核证据 |
|---|---|
| 变体定义 | 仅将 `breakPure81` 中「先由 `hasFeatureGap l m₀` 锁定第一种/第二种再运行 `observeBreakFractal81`」改为 `observeBreakFractal81_D2`：在首次形成第一分型右转时，用此时经过同侧包含合并后的中心元素 `m`（即 `u'.reverse` 首元）判 `hasFeatureGap l m` 再锁定分支；其余与 `Combo` 逐行相同（入口 `FM33.Combo.Variants.traceD2`） |
| 26 组判例内核求值 | **26 / 26 全合**（与 `Combo` 差异格数：**0**；26 条 `d2_*` `decide +kernel` 全部通过） |
| 0..5、1..10 笔全量分歧 | 总数 3,523,034 条中 **12,564** 条不同（`0.3566%`）；`n = 1..7` 全为 **0** 条，`n = 8` 为 **232** 条，`n = 9` 为 **960** 条，`n = 10` 为 **11,372** 条（均在已确认段 `SegRow` 层面不同） |
| 11..18 笔随机样本分歧 | 40,000 条中 **1,025** 条不同（`2.56%`，均在已确认段层面不同） |
| 全局最短分歧见证 | **8 笔**（价位 `0..4`，向上起笔）：`[0, 1, 0, 4, 0, 3, 2, 3, 0]`；`Combo = [(0→3 N), (3→8 O)]`，`D2 = [(0→7 O)]`。已由 `d2_8_dir_diverge` 与真实 K 线解析 `d2_8_raw_diverge` 内核证毕 |
| 一致域充分条件定理 | 1. 局部：`observeBreakFractal81_D2_eq` 与 `breakPure81_D2_eq_of_safe`，条件 `D2GapUnchanged` / `D2NoSpuriousGap`（首次形成第一分型右转时 `decide (hasFeatureGap l m) = decide (hasFeatureGap l m₀)`）。<br>2. **单向性定理**：`D2GapUnchanged_of_hasGap`（门 2 成立且原首笔已有缺口时，因 `pushFeature` 单调推移栈底区间，缺口永不消失，`D2GapUnchanged` 恒成立）。<br>3. **无越界几何定理**：`D2GapUnchanged_of_no_cross`（门 2 成立且原无缺口时，若后续反向笔远端均未越过 `l` 近端，即向上段 `p.range.lo ≤ l.range.hi`、向下段 `l.range.lo ≤ p.range.hi`，则并入永不生出假缺口）。<br>4. 轨迹与短链下界：`traceD2_eq_combo` 与 `traceD2_eq_combo_short`（任意共端链 `pens.length ≤ 7` 时恒等，证得分歧至少需 **8 笔**，与最短见证精确闭合） |
| 分歧机理 | D2 分歧**严格单向**，绝不会把原有缺口变成无缺口。唯一触发情形是：原首笔 `f` 与 `l` 无缺口，随后被包含的反向笔按原段方向并入 `m₀`（向上取 `max lo`，向下取 `min hi`）抬高/压低中心元素远端使其跨过 `l` 近端，在 `m` 与 `l` 之间凭空生出缺口，导致 D2 把原本第一种情况确认强行降格为需要第二特征序列分型的第二种情况 |

### 4.3 D3：确认笔并入范围（连续并入到第一根不被包住的同向笔 `sweep` 对只并紧邻一根 `sweep1`）

| 维目 | 结论与内核证据 |
|---|---|
| 变体定义 | 仅将 `FM33.Absorb.B.sweep` 换为单步 `sweep1`（若确认笔 `a` 之后 `x :: b :: rest` 满足 `a.range.contains b.range` 且 `splice? a b = some g`，则仅并入 `b` 即停，返回 `⟨g, 2⟩`，不再继续向后扫描）；`edit1` 与 `reduceB1` 相应调用 `sweep1`；其余与 `Combo` 逐行相同（入口 `FM33.Combo.Variants.traceD3`） |
| 26 组判例内核求值 | **26 / 26 全合**（与 `Combo` 差异格数：**0**；26 条 `d3_*` `decide +kernel` 全部通过） |
| 0..5、1..10 笔全量分歧 | 总数 3,523,034 条中：`n = 1..9` 逐行完全相等（**0** 条不同）；`n = 10` 上**线段端点与终结类型摘要 `SegRow` 不同条数为 `0`**，但完整 `Row`（第 2 段内部约化笔数）不同 **19,544** 条（占 `n = 10` 的 `0.7755%`，占 `n = 1..10` 的 `0.5547%`） |
| 11..18 笔随机样本分歧 | 40,000 条中：线段端点与已确认段 `SegRow` 实质分歧 **507** 条（`1.27%`，自 `n = 11` 起即出现），完整 `Row` 不同 **1,761** 条（`4.40%`） |
| 最短分歧见证 | 1. **10 笔内部 `Row` 差异见证**（价位 `0..3`）：`[0, 1, 0, 3, 1, 2, 0, 1, 0, 1, 0]`；双方 `SegRow` 同为 `[(0→3 N), (3→10 O)]`，但第 2 段内部约化笔数 `Combo` 为 `3`、`D3` 为 `5`（`d3_row10_dir_diff`、`d3_row10_raw_diff`）。<br>2. **11 笔 `SegRow` 与已确认段实质分歧见证**：`[4, 6, 5, 8, 2, 6, 0, 3, 0, 2, 1, 6]`（`ENUM.log` 随机样本）与价位压缩至 `0..5` 的 `[2, 4, 3, 5, 1, 4, 0, 3, 0, 2, 1, 5]`；两者均为 `Combo = [(0→3 N), (3→10 O)]`，`D3 = [(0→3 N), (3→8 N), (8→11 O)]`（`d3_seg11_raw_diverge`、`d3_seg11_p5_raw_diverge`） |
| 一致域充分条件定理 | 1. **局部精确充要定理**：`sweep_eq_sweep1_iff`（`sweep a xs = sweep1 a xs` 当且仅当 `xs` 不满足 `x :: b :: y :: c :: rest` 下的连续两次同向包含拼接）。<br>2. **无连包几何充分条件**：`sweep_eq_sweep1_of_no_double_contain`（基于 `splice_range_contained`：只要确认笔 `a` 不同时包含紧邻同向笔 `b` 与再下一同向笔 `c`，则 `sweep = sweep1`）；另有余尾长度 `≤ 3` 无条件相等 `sweep_eq_sweep1_of_len_le_three`。<br>3. 轨迹与短链下界：`traceD3_eq_combo` 与 `traceD3_eq_combo_short`（**无链无几何前提**，`pens.length ≤ 9` 时 `traceD3 pens start = traceB81 pens start`，证得任何差异至少需 **10 笔**，与 10 笔 `Row` 见证精确闭合） |
| 分歧机理 | 触发二次吞并至少需首段确认（`≥ 6` 笔，确认笔在第 5 位）再加后续 4 笔（共 `10` 笔）。在恰好 `10` 笔时，`Combo` 余尾缩为 3 笔、`D3` 余尾缩为 5 笔，两者均不足 6 笔而无法确认第 2 段，故端点摘要仍同为 `[(0→3 N), (3→10 O)]`，差异仅显现在内部 `Row` 笔数；增至 `11` 笔时，`D3` 的 6 笔余尾恰可确认第 2 段（`3→8 N`）并引出第 3 段，而 `Combo` 因第二次吞并把第 9 笔一并吃掉，余尾仅 4 笔而不破坏，造成真实段数与端点分歧 |

---

## 五、每条定理的陈述原文

以下逐字照抄本步新增全部核心模块中的公开 `theorem` 陈述（不含证明体，含 7 个新增模块共 176 条公开定理；其中 `ComboVariantsTable26.lean` 78 条同构求值定理给出前 6 条原文与全量命名规则说明）。

### 5.1 `NEW4/ChanExplore/ComboStable.lean`（12 条）

```lean
theorem observeBreakFractal81_noGap_eq (d : Dir) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (a b : Bool) (xs : List (Pen P)) :
    observeBreakFractal81 d .noGap tip base i u v a b xs =
      observeBreakFractal d .noGap tip base i u v a b xs

theorem observeBreakFractal81_kind (d : Dir) (kind r : SegTermKind) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (a b : Bool) (xs : List (Pen P))
    (h : observeBreakFractal81 d kind tip base i u v a b xs = some r) : r = kind

theorem observeBreakFractal81_append (d : Dir) (kind : SegTermKind) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (a b : Bool) (xs ys : List (Pen P)) (r : SegTermKind)
    (h : observeBreakFractal81 d kind tip base i u v a b xs = some r) :
    observeBreakFractal81 d kind tip base i u v a b (xs ++ ys) = some r

theorem secondFractal81_two_none (d : Dir) (tip base : P) (i : Nat)
    (m : FeatureElem P) (s t : Pen P) (hs : s.dir = d) (ht : t.dir ≠ d) :
    observeBreakFractal81 d .secondFractal tip base i [m] [] false false [s, t] = none

theorem rewrite_tail_no_winner81 (d : Dir) (tip : P) (u0 : Pen P) (mid : List (Pen P))
    (s cX : Pen P) (rem : List (Pen P))
    (hu : u0.dir ≠ d) (hs : s.dir = d) (hcX : cX.dir ≠ d)
    (hs_stop : s.stop.pivot = cX.start.pivot)
    (hs_not : advances d tip s.stop.pivot.extreme = false)
    (hs_ne : cX.start.pivot.extreme ≠ tip)
    (hsk : skips d tip u0.stop.pivot.extreme mid)
    (hrem : rem = [] ∨ ∃ x, rem = [x] ∧ x.dir = d ∧ advances d cX.start.pivot.extreme x.stop.pivot.extreme = false)
    (ch : (u0 :: (mid ++ s :: cX :: rem)).IsChain links)
    (hg : ∀ d', geometry d' (u0 :: (mid ++ s :: cX :: rem))) :
    winner81 0 0 (u0 :: (mid ++ s :: cX :: rem)) = none

theorem walkB81_stable (pos : Nat → Nat) {xs ys : List (Pen P)} (f g : Nat)
    (hp : xs <+: ys) (hf : f ≤ g)
    (chY : ys.IsChain links) (hgY : ∀ d, geometry d ys) :
    confirmedRows (walkB81 pos xs f) <+: confirmedRows (walkB81 pos ys g)

theorem combo_stable (pens : List (Pen P)) (k start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d, geometry d pens) :
    confirmedRows (traceB81 (pens.take k) start) <+: confirmedRows (traceB81 pens start)

theorem combo_stable_append (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d, geometry d (pens ++ extra)) :
    confirmedRows (traceB81 pens start) <+: confirmedRows (traceB81 (pens ++ extra) start)

theorem combo_stable_endpoints (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d, geometry d (pens ++ extra)) :
    FM33.Table2474.projRows (confirmedRows (traceB81 pens start)) <+:
      FM33.Table2474.projRows (confirmedRows (traceB81 (pens ++ extra) start))

theorem connectPivots_chain (a : RetainedFractal P) (xs : List (LocalFractal P)) :
    (connectPivots a xs).IsChain links

theorem connectPivots_geometry (r : PenRule) (bars : List (MergedBar P))
    (a : RetainedFractal P) (xs : List (LocalFractal P))
    (h : (a.pivot :: xs).IsChain (ValidPenPair r bars)) :
    ∀ d, geometry d (connectPivots a xs)

theorem combo_stable_connectPivots (r : PenRule) (bars : List (MergedBar P))
    (a : RetainedFractal P) (xs : List (LocalFractal P)) (k start : Nat)
    (h : (a.pivot :: xs).IsChain (ValidPenPair r bars)) :
    confirmedRows (traceB81 ((connectPivots a xs).take k) start) <+:
      confirmedRows (traceB81 (connectPivots a xs) start)
```

### 5.2 `NEW4/ChanExplore/ComboWellFormed.lean`（16 条）

```lean
theorem mark_le (d : Dir) (tip L : P) (i last : Nat) (xs : List (Pen P))
    (hlast : last ≤ i - 1) (hi : 1 ≤ i) :
    mark d tip L i last xs ≤ i - 1 + xs.length

theorem mark_even (d : Dir) (tip L : P) (prev : Pen P) (i last : Nat) (xs : List (Pen P))
    (ch : (prev :: xs).IsChain links)
    (hlast : last % 2 = 0)
    (hpar : prev.dir = d ↔ i % 2 = 0) :
    mark d tip L i last xs % 2 = 0

theorem cutAt_bounds (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat) (c : Cut P)
    (hc : cutAt d f xs k = some c) :
    c.extra ≤ k ∧ c.extra ≤ xs.length ∧ c.head.start = f.start ∧ c.head.dir = f.dir

theorem cutAt_even_chain (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat) (c : Cut P)
    (ch : (f :: xs).IsChain links) (hr : f.dir ≠ d) (hc : cutAt d f xs k = some c) :
    c.extra % 2 = 0 ∧ (c.apply xs).IsChain links

theorem sweep_even (a : Pen P) (xs : List (Pen P)) :
    (sweep a xs).extra % 2 = 0

theorem sweep_chain (a : Pen P) (xs : List (Pen P)) (ch : (a :: xs).IsChain links) :
    ((sweep a xs).apply xs).IsChain links

theorem edit_len (j : Nat) (ps : List (Pen P)) :
    (edit j ps).1.length + (edit j ps).2 = ps.length

theorem edit_even (j : Nat) (ps : List (Pen P)) :
    (edit j ps).2 % 2 = 0

theorem edit_chain (j : Nat) (ps : List (Pen P)) (ch : ps.IsChain links) :
    (edit j ps).1.IsChain links ∧ (edit j ps).1.head?.map Pen.start = ps.head?.map Pen.start

theorem reduceB_len_step (ps : List (Pen P)) (w : Win P)
    (hw : winner81 0 0 ps = some w) :
    let k := w.row.confirmIdx.getD 0
    let res := reduceB w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
    res.1.length + w.size + w.cut.extra + res.2 = ps.length ∧
    res.1.length + 3 ≤ ps.length

theorem walkB81_fuel_indep (pos : Nat → Nat) (ps : List (Pen P)) (f₁ f₂ : Nat)
    (h₁ : ps.length ≤ f₁) (h₂ : ps.length ≤ f₂) :
    walkB81 pos ps f₁ = walkB81 pos ps f₂

theorem combo_deterministic (pens : List (Pen P)) (start fuel : Nat)
    (hf : (pens.drop start).length ≤ fuel) :
    walkB81 (start + ·) (pens.drop start) fuel = traceB81 pens start

theorem walkB81_wellformed_base (pensLen : Nat) (pos : Nat → Nat) (ps : List (Pen P)) (fuel : Nat)
    (hp : PosInvBase pensLen pos ps.length) :
    let rs := walkB81 pos ps fuel
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      pos 0 ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧ r.endVertex ≤ pensLen) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = pos 0) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome)

theorem walkB81_wellformed_chain (pensLen : Nat) (pos : Nat → Nat) (ps : List (Pen P)) (fuel : Nat)
    (ch : ps.IsChain links) (hp : PosInv pensLen pos ps.length) :
    let rs := walkB81 pos ps fuel
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      pos 0 ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧
      (r.endVertex - r.seg.firstPen) % 2 = 1 ∧ r.endVertex ≤ pensLen) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen ∧ r₁.seg.a.dir ≠ r₂.seg.a.dir) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = pos 0 ∧ ps.head?.map Pen.dir = some r.seg.a.dir) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome)

theorem combo_wellformed_uncond (pens : List (Pen P)) (start : Nat) (hstart : start ≤ pens.length) :
    let rs := traceB81 pens start
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      start ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧ r.endVertex ≤ pens.length) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = start) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome)

theorem combo_wellformed (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hstart : start ≤ pens.length) :
    let rs := traceB81 pens start
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      start ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧
      (r.endVertex - r.seg.firstPen) % 2 = 1 ∧ r.endVertex ≤ pens.length) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen ∧ r₁.seg.a.dir ≠ r₂.seg.a.dir) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = start) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome)
```

### 5.3 `NEW4/ChanExplore/ComboVariants.lean`（4 条）

```lean
theorem atTimeWith_combo (i carry : Nat) (ps : List (Pen P)) :
    atTimeWith breakPure81 i carry ps = atTime81 i carry ps

theorem winnerWith_combo (i carry : Nat) (ps : List (Pen P)) :
    winnerWith breakPure81 i carry ps = winner81 i carry ps

theorem walkBWith_combo (pos : Nat → Nat) (ps : List (Pen P)) (fuel : Nat) :
    walkBWith breakPure81 reduceB pos ps fuel = FM33.Combo.walkB81 pos ps fuel

theorem traceBWith_combo (pens : List (Pen P)) (start : Nat) :
    traceBWith breakPure81 reduceB pens start = FM33.Combo.traceB81 pens start
```

### 5.4 `NEW4/ChanExplore/ComboVariantsAgree.lean`（26 条）

```lean
theorem atTimeWith_congr_mem {brk₁ brk₂ : Dir → List (Pen P) → List (Pen P) → Option SegTermKind}
    (i carry : Nat) (ps : List (Pen P))
    (h : ∀ a, ps.head? = some a → ∀ n ∈ sizes ps.length,
      brk₁ a.dir (ps.take n) (ps.drop n) = brk₂ a.dir (ps.take n) (ps.drop n)) :
    atTimeWith brk₁ i carry ps = atTimeWith brk₂ i carry ps

theorem winnerWith_congr {brk₁ brk₂ : Dir → List (Pen P) → List (Pen P) → Option SegTermKind}
    (ps : List (Pen P)) (h : LocalBrkAgree brk₁ brk₂ ps) :
    winnerWith brk₁ 0 0 ps = winnerWith brk₂ 0 0 ps

theorem walkBWith_congr_brk
    {brk₁ brk₂ : Dir → List (Pen P) → List (Pen P) → Option SegTermKind}
    {red : Cut P → Option SegTermKind → Nat → List (Pen P) → List (Pen P) × Nat}
    (pos : Nat → Nat) (ps : List (Pen P)) (fuel : Nat)
    (h : TraceBrkAgree brk₁ brk₂ red ps fuel) :
    walkBWith brk₁ red pos ps fuel = walkBWith brk₂ red pos ps fuel

theorem walkBWith_congr_red
    {brk : Dir → List (Pen P) → List (Pen P) → Option SegTermKind}
    {red₁ red₂ : Cut P → Option SegTermKind → Nat → List (Pen P) → List (Pen P) × Nat}
    (pos : Nat → Nat) (ps : List (Pen P)) (fuel : Nat)
    (h : TraceRedAgree brk red₁ red₂ ps fuel) :
    walkBWith brk red₁ pos ps fuel = walkBWith brk red₂ pos ps fuel

theorem stdFeatureSeq_eq_klineFeatureSeq (d : Dir) (xs : List (FeatureElem P))
    (hsafe : D1SafeSeq d xs) :
    stdFeatureSeq d xs = klineFeatureSeq d xs

theorem D1SafeSeq_of_len_le_two (d : Dir) (xs : List (FeatureElem P)) (hlen : xs.length ≤ 2) :
    D1SafeSeq d xs

theorem D1SafeSeq_of_inclusionFree (d : Dir) (xs : List (FeatureElem P))
    (hfree : xs.IsChain (fun a b => ¬ hasInclusion a.range b.range)) :
    D1SafeSeq d xs

theorem breakPure81_short_after (d : Dir) (before after : List (Pen P)) (h : after.length < 3) :
    breakPure81 d before after = none ∧ breakPure81_D1 d before after = none ∧ breakPure81_D2 d before after = none

theorem breakPure81_D1_eq_of_safe (d : Dir) (before after : List (Pen P))
    (hsafe : 3 ≤ after.length → D1SafeSeq d (featureSeq d before)) :
    breakPure81_D1 d before after = breakPure81 d before after

theorem traceD1_eq_combo (pens : List (Pen P)) (start : Nat)
    (hsafe : D1SafeTrace (pens.drop start) (pens.drop start).length) :
    traceD1 pens start = traceB81 pens start

theorem traceD1_eq_combo_short (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hlen : pens.length ≤ 9) :
    traceD1 pens start = traceB81 pens start

theorem observeBreakFractal81_D2_locked_second (d : Dir) (l : FeatureElem P) (tip base : P)
    (i : Nat) (u v : List (FeatureElem P)) (b : Bool) (xs : List (Pen P)) :
    observeBreakFractal81_D2 d l tip base i u v (some .secondFractal) b xs =
      observeBreakFractal81 d .secondFractal tip base i u v true b xs

theorem observeBreakFractal81_D2_locked_noGap (d : Dir) (l : FeatureElem P) (tip base : P)
    (i : Nat) (u v : List (FeatureElem P)) (b : Bool) (xs : List (Pen P)) :
    observeBreakFractal81_D2 d l tip base i u v (some .noGap) b xs =
      observeBreakFractal81 d .noGap tip base i u v true b xs

theorem observeBreakFractal81_D2_eq (d : Dir) (l : FeatureElem P) (hasGap₀ : Bool)
    (tip base : P) (i : Nat) (u v : List (FeatureElem P)) (b : Bool) (xs : List (Pen P))
    (hgap : D2GapUnchanged d l hasGap₀ tip i u xs) :
    observeBreakFractal81_D2 d l tip base i u v none b xs =
      observeBreakFractal81 d (if hasGap₀ then .secondFractal else .noGap) tip base i u v false b xs

theorem breakPure81_D2_eq_of_safe (d : Dir) (before after : List (Pen P))
    (hsafe : D2NoSpuriousGap d before after) :
    breakPure81_D2 d before after = breakPure81 d before after

theorem D2GapUnchanged_of_hasGap (d : Dir) (l m₀ : FeatureElem P) (tip : P) (i : Nat) (xs : List (Pen P))
    (hgate2 : advances d (near d l.range) (near d m₀.range) = true)
    (hgap : hasFeatureGap l m₀) :
    D2GapUnchanged d l true tip i [m₀] xs

theorem D2GapUnchanged_of_no_cross (d : Dir) (l m₀ : FeatureElem P) (tip : P) (i : Nat) (xs : List (Pen P))
    (hgate2 : advances d (near d l.range) (near d m₀.range) = true)
    (hng : ¬ hasFeatureGap l m₀)
    (hnocross : ∀ p ∈ xs, p.dir ≠ d → advances d (near d l.range) (far d p.range) = false) :
    D2GapUnchanged d l false tip i [m₀] xs

theorem D2GapUnchanged_of_two_pens (d : Dir) (l m₀ : FeatureElem P) (tip : P) (i : Nat)
    (s t : Pen P) (rest : List (Pen P))
    (hs : s.dir = d) (hrest : ∀ q ∈ rest, q.dir = d) :
    D2GapUnchanged d l (decide (hasFeatureGap l m₀)) tip i [m₀] (s :: t :: rest)

theorem traceD2_eq_combo (pens : List (Pen P)) (start : Nat)
    (hsafe : D2SafeTrace (pens.drop start) (pens.drop start).length) :
    traceD2 pens start = traceB81 pens start

theorem traceD2_eq_combo_short (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hlen : pens.length ≤ 7) :
    traceD2 pens start = traceB81 pens start

theorem sweep_eq_sweep1_iff (a : Pen P) (xs : List (Pen P)) :
    sweep a xs = sweep1 a xs ↔
      match xs with
      | _ :: b :: _ :: c :: _ =>
        a.range.contains b.range →
          match splice? a b with
          | some g => g.range.contains c.range → splice? g c = none
          | none => True
      | _ => True

theorem sweep_eq_sweep1_of_len_le_three (a : Pen P) (xs : List (Pen P)) (h : xs.length ≤ 3) :
    sweep a xs = sweep1 a xs

theorem splice_range_contained {a b g : Pen P}
    (inc : a.range.contains b.range) (hsp : splice? a b = some g) :
    a.range.contains g.range

theorem sweep_eq_sweep1_of_no_double_contain (a : Pen P) (xs : List (Pen P))
    (h : ∀ x b y c rest, xs = x :: b :: y :: c :: rest →
      a.range.contains b.range → ¬ a.range.contains c.range) :
    sweep a xs = sweep1 a xs

theorem traceD3_eq_combo (pens : List (Pen P)) (start : Nat)
    (hsafe : D3NoDoubleSweepTrace (pens.drop start) (pens.drop start).length) :
    traceD3 pens start = traceB81 pens start

theorem traceD3_eq_combo_short (pens : List (Pen P)) (start : Nat)
    (hlen : pens.length ≤ 9) :
    traceD3 pens start = traceB81 pens start
```

### 5.5 `NEW4/ChanTest/ComboExtremaWitness.lean`（23 条）

```lean
theorem confStart6_raw_faithful :
    penSummaryInt pConfStart6_raw = expectedSummaryInt .up vConfStart6

theorem confStart6_dir_valid :
    pConfStart6_dir.IsChain links ∧ (∀ d, geometry d pConfStart6_dir)

theorem confStart6_raw_valid :
    pConfStart6_raw.IsChain links ∧ (∀ d, geometry d pConfStart6_raw)

theorem confStart6_dir_trace :
    projRows (traceB81 pConfStart6_dir 0) = [(0, 3, some .noGap), (3, 6, none)]

theorem confStart6_raw_trace :
    projRows (traceB81 pConfStart6_raw 0) = [(0, 3, some .noGap), (3, 6, none)]

theorem confStart6_dir_violates_start :
    ∃ r ∈ confirmedRows (traceB81 pConfStart6_dir 0),
      ¬ segStartIsExtreme pConfStart6_dir r ∧ segEndIsExtreme pConfStart6_dir r

theorem confStart6_raw_violates_start :
    ∃ r ∈ confirmedRows (traceB81 pConfStart6_raw 0),
      ¬ segStartIsExtreme pConfStart6_raw r ∧ segEndIsExtreme pConfStart6_raw r

theorem confEnd8_raw_faithful :
    penSummaryInt pConfEnd8_raw = expectedSummaryInt .up vConfEnd8

theorem confEnd8_dir_valid :
    pConfEnd8_dir.IsChain links ∧ (∀ d, geometry d pConfEnd8_dir)

theorem confEnd8_raw_valid :
    pConfEnd8_raw.IsChain links ∧ (∀ d, geometry d pConfEnd8_raw)

theorem confEnd8_dir_trace :
    projRows (traceB81 pConfEnd8_dir 0) = [(0, 5, some .noGap), (5, 8, none)]

theorem confEnd8_raw_trace :
    projRows (traceB81 pConfEnd8_raw 0) = [(0, 5, some .noGap), (5, 8, none)]

theorem confEnd8_dir_violates_end :
    ∃ r ∈ confirmedRows (traceB81 pConfEnd8_dir 0),
      segStartIsExtreme pConfEnd8_dir r ∧ ¬ segEndIsExtreme pConfEnd8_dir r

theorem confEnd8_raw_violates_end :
    ∃ r ∈ confirmedRows (traceB81 pConfEnd8_raw 0),
      segStartIsExtreme pConfEnd8_raw r ∧ ¬ segEndIsExtreme pConfEnd8_raw r

theorem confBoth8_raw_faithful :
    penSummaryInt pConfBoth8_raw = expectedSummaryInt .up vConfBoth8

theorem confBoth8_raw_trace :
    projRows (traceB81 pConfBoth8_raw 0) = [(0, 5, some .noGap), (5, 8, none)]

theorem confBoth8_raw_violates_both :
    ∃ r ∈ confirmedRows (traceB81 pConfBoth8_raw 0),
      ¬ segStartIsExtreme pConfBoth8_raw r ∧ ¬ segEndIsExtreme pConfBoth8_raw r

theorem openStart3_raw_faithful :
    penSummaryInt pOpenStart3_raw = expectedSummaryInt .up vOpenStart3

theorem openStart3_raw_violates_start :
    projRows (traceB81 pOpenStart3_raw 0) = [(0, 3, none)] ∧
    ∃ r ∈ traceB81 pOpenStart3_raw 0, r.seg.endedBy = none ∧ ¬ segStartIsExtreme pOpenStart3_raw r

theorem openEnd3_raw_faithful :
    penSummaryInt pOpenEnd3_raw = expectedSummaryInt .up vOpenEnd3

theorem openEnd3_raw_violates_end :
    projRows (traceB81 pOpenEnd3_raw 0) = [(0, 3, none)] ∧
    ∃ r ∈ traceB81 pOpenEnd3_raw 0, r.seg.endedBy = none ∧ ¬ segEndIsExtreme pOpenEnd3_raw r

theorem confirmed_start_not_always_extreme :
    ¬ (∀ (pens : List (Pen Int)), pens.IsChain links → (∀ d, geometry d pens) →
      ∀ r ∈ confirmedRows (traceB81 pens 0), segStartIsExtreme pens r)

theorem confirmed_end_not_always_extreme :
    ¬ (∀ (pens : List (Pen Int)), pens.IsChain links → (∀ d, geometry d pens) →
      ∀ r ∈ confirmedRows (traceB81 pens 0), segEndIsExtreme pens r)
```

### 5.6 `NEW4/ChanTest/ComboVariantsWitness.lean`（17 条）

```lean
theorem d1_10_raw_faithful :
    penSummaryInt pD1_10_raw = expectedSummaryInt .up vD1_10

theorem d1_10_raw_valid :
    pD1_10_raw.IsChain links ∧ (∀ d, geometry d pD1_10_raw)

theorem d1_10_dir_diverge :
    runC pD1_10_dir = [(0, 7, some .noGap), (7, 10, none)] ∧
    runD1 pD1_10_dir = [(0, 9, none)] ∧
    runC pD1_10_dir ≠ runD1 pD1_10_dir

theorem d1_10_raw_diverge :
    runC pD1_10_raw = [(0, 7, some .noGap), (7, 10, none)] ∧
    runD1 pD1_10_raw = [(0, 9, none)] ∧
    projRows (confirmedRows (traceB81 pD1_10_raw 0)) ≠
      projRows (confirmedRows (traceD1 pD1_10_raw 0))

theorem d2_8_raw_faithful :
    penSummaryInt pD2_8_raw = expectedSummaryInt .up vD2_8

theorem d2_8_raw_valid :
    pD2_8_raw.IsChain links ∧ (∀ d, geometry d pD2_8_raw)

theorem d2_8_dir_diverge :
    runC pD2_8_dir = [(0, 3, some .noGap), (3, 8, none)] ∧
    runD2 pD2_8_dir = [(0, 7, none)] ∧
    runC pD2_8_dir ≠ runD2 pD2_8_dir

theorem d2_8_raw_diverge :
    runC pD2_8_raw = [(0, 3, some .noGap), (3, 8, none)] ∧
    runD2 pD2_8_raw = [(0, 7, none)] ∧
    projRows (confirmedRows (traceB81 pD2_8_raw 0)) ≠
      projRows (confirmedRows (traceD2 pD2_8_raw 0))

theorem d3_row10_raw_faithful :
    penSummaryInt pD3_row10_raw = expectedSummaryInt .up vD3_row10

theorem d3_row10_dir_diff :
    runC pD3_row10_dir = [(0, 3, some .noGap), (3, 10, none)] ∧
    runD3 pD3_row10_dir = [(0, 3, some .noGap), (3, 10, none)] ∧
    (traceB81 pD3_row10_dir 0).map (fun r => 3 + r.seg.more.length) = [3, 3] ∧
    (traceD3 pD3_row10_dir 0).map (fun r => 3 + r.seg.more.length) = [3, 5]

theorem d3_row10_raw_diff :
    runC pD3_row10_raw = [(0, 3, some .noGap), (3, 10, none)] ∧
    runD3 pD3_row10_raw = [(0, 3, some .noGap), (3, 10, none)] ∧
    (traceB81 pD3_row10_raw 0).map (fun r => 3 + r.seg.more.length) = [3, 3] ∧
    (traceD3 pD3_row10_raw 0).map (fun r => 3 + r.seg.more.length) = [3, 5]

theorem d3_seg11_raw_faithful :
    penSummaryInt pD3_seg11_raw = expectedSummaryInt .up vD3_seg11

theorem d3_seg11_raw_valid :
    pD3_seg11_raw.IsChain links ∧ (∀ d, geometry d pD3_seg11_raw)

theorem d3_seg11_raw_diverge :
    runC pD3_seg11_raw = [(0, 3, some .noGap), (3, 10, none)] ∧
    runD3 pD3_seg11_raw = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    projRows (confirmedRows (traceB81 pD3_seg11_raw 0)) ≠
      projRows (confirmedRows (traceD3 pD3_seg11_raw 0))

theorem d3_seg11_p5_raw_faithful :
    penSummaryInt pD3_seg11_p5_raw = expectedSummaryInt .up vD3_seg11_p5

theorem d3_seg11_p5_dir_diverge :
    runC pD3_seg11_p5_dir = [(0, 3, some .noGap), (3, 10, none)] ∧
    runD3 pD3_seg11_p5_dir = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]

theorem d3_seg11_p5_raw_diverge :
    runC pD3_seg11_p5_raw = [(0, 3, some .noGap), (3, 10, none)] ∧
    runD3 pD3_seg11_p5_raw = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]
```

### 5.7 `NEW4/ChanTest/ComboVariantsTable26.lean`（78 条）

覆盖全部 26 组未缩放有理数判例输入（`q79_upper`、`q79_lower`、`q79_lower_mod`、`q79_upper_nt1`、`q79_upper_nt2`、`q81_1a` 至 `q81_1i`、`q81_2a` 至 `q81_2i`、`q78_52`、`q67_28_up`、`q67_28_down`）乘以 3 变体（`d1_*`、`d2_*`、`d3_*`），每条形式与以下前 6 条同构且全部以 `by decide +kernel` 证毕（全部 78 条逐条清单见 `AXIOMS.log`）：

```lean
theorem d1_79_upper     : runD1 q79_upper     0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]
theorem d2_79_upper     : runD2 q79_upper     0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]
theorem d3_79_upper     : runD3 q79_upper     0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]
theorem d1_79_lower     : runD1 q79_lower     0 = [(0, 3, some .noGap), (3, 10, none)]
theorem d2_79_lower     : runD2 q79_lower     0 = [(0, 3, some .noGap), (3, 10, none)]
theorem d3_79_lower     : runD3 q79_lower     0 = [(0, 3, some .noGap), (3, 10, none)]
```

---

## 六、没做完或证不出的

本步要求的 A（延拓稳定枚举与内核证明）、B（良构与确定性内核证明）、C（端点极值否定定理、分开统计与最短内核反例）、D（三处变体 26 组判例内核求值、枚举分歧统计与最短见证、一致域定理）、E（报告与镜像同步）已全部完成，无卡住未证出的核心命题。

如实说明以下范围边界与未进一步展开的更强方向：
1. **D 项一致域的充要性边界**：D3 的局部算子已证得精确充要条件（`sweep_eq_sweep1_iff`）；D1、D2 与 D3 在整条轨迹 `traceDᵢ = traceB81` 层面给出的均为**充分条件**（带各自短链下界定理 `≤ 9`、`≤ 7`、`≤ 9` 与局部充分/单向几何定理），未进一步构造不依赖步进轨迹的纯静态充要刻画。另，D3 在 `n = 10` 时 `SegRow` 摘要恒等已由 0..5 全量枚举核实并在 4.3 节给出结构说明，但形式化短链定理 `traceD3_eq_combo_short` 证明的是更强的完整 `Row` 逐行相等（`n ≤ 9`），未单独补充 `n = 10` 的 `projRows` 相等定理。
2. **A 项与 `parsePens` 的上游桥梁**：`combo_stable_connectPivots` 将前提收束至 `(a.pivot :: xs).IsChain (ValidPenPair r bars)`，直接复用已有引理 `FM33.connected_valid_forward`；本步未另行重证 `penPivots` 内部对任意无包含 K 线列恒产合法 `ValidPenPair` 链。
3. **C 项子类刻画**：本步已完整证明「已确认段起点与终点均不恒为实际极值」并给出最短反例与全量比例，未继续构造确保端点必为极值的特殊输入子类条件。
4. **枚举范围**：全量枚举覆盖价位 `0..5`、长度 `1..10`（3,523,034 条），长度 `11..18` 采用随机抽样（40,000 条，价位 `0..8`），未对 11 笔以上做全量穷举。

---

## 七、产物清单与 sha256、`Chan/Defs` 摘要、公理日志、构建日志与镜像提交 SHA

### 7.1 `Chan/Defs` 与 `Combo.lean` 完好性摘要

- 开工前 `Chan/Defs` 清单：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-stability/Defs.before.sha256`（27 个文件，整文件 SHA-256：`094bf22a1225867e1d0938bf6e706bf8e24a5f017b917f13d610341ff7182bd7`）
- 收工后 `Chan/Defs` 清单：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-stability/Defs.after.sha256`（27 个文件，整文件 SHA-256：`094bf22a1225867e1d0938bf6e706bf8e24a5f017b917f13d610341ff7182bd7`）
- 逐字节对比：`cmp -s Defs.before.sha256 Defs.after.sha256` 退出码 0，零差异，与第一步目录及主干提交 `d30836a667445adfa75ea4193db4a38af032f03f` 完全一致（其中 `Chan/Defs/Base/Segment.lean` SHA-256 为 `0c1a9492e54f85a6360d393f404e2bfa08d43a69a98ed11a125d2daa0576a557`）。
- 组合候选定义 `NEW4/ChanExplore/Combo.lean` SHA-256：`ead17ab7669310863c94cfeea96dabcb185a7a047f8b29af810d41136313ce07`，与第一步目录逐字节一致，未做改动。

### 7.2 构建日志、公理日志、枚举日志与关键词卫生

- **全仓冷编译日志**：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-stability/build-wfail.log`
  命令：删空全部 9 个新增模块的 `.olean`/`.ilean` 后执行 `./run lake build --wfail --no-ansi`，退出码 0，`Build completed successfully (3732 jobs).`，0 错误、0 警告。
- **公理核检日志**：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-stability/AXIOMS.log`
  命令：`./run lake env lean ChanTest/Axioms2474Stability.lean`，覆盖本步全部 **176** 条新增公开定理，自动逐条审计确认 **176 / 176** 条均仅依赖标准公理 `{propext, Classical.choice, Quot.sound}` 的子集，0 条 `sorryAx`、0 条 `Lean.ofReduceBool`、0 条 `Lean.trustCompiler`、0 条自定义公理。
- **枚举与随机抽样日志**：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-stability/ENUM.log`
  命令：`./run lake env lean --run ChanTest/Combo2474Enum.lean 10`（耗时 4 分 03 秒，26 组核对 + 3,523,034 条全量枚举 + 40,000 条随机长样本）。
- **关键词卫生**：对全部 8 个证明与内核求值模块检索 `sorry|admit|native_decide|partial|unsafe|implemented_by|extern|opaque|ofReduceBool|trustCompiler|^axiom`，结果 **0 命中**（独立命令行枚举脚本 `Combo2474Enum.lean` 仅在 DFS 遍历处使用 `partial def`，无 `sorry`/`native_decide`/`axiom`/`unsafe`）。
- **磁盘占用**：`du -sh /Volumes/AgentStorage/fm/tmp/fm33-pre-2474-stability` 为 118 MiB（全部构建缓存与临时文件均位于外置盘 `/Volumes/AgentStorage`，未触碰只读 Mathlib 缓存、旧目录 `formal/`、Mac 主检出与冻结控制器）。

### 7.3 产物清单与 SHA-256（见 `Sources.sha256`）

```text
ead17ab7669310863c94cfeea96dabcb185a7a047f8b29af810d41136313ce07  NEW4/ChanExplore/Combo.lean
a4cc1c8fa8144952b8b326709f3b0dacbded625ebc913d3c43cedffd5024f15a  NEW4/ChanExplore/ComboStable.lean
a63da3bcc5db86284209fdeaf759f16c1238c1305eaafec252e015c6b81e67bb  NEW4/ChanExplore/ComboWellFormed.lean
049853f29dc9d4b6537a69667b12425f59b4b56b5cfbeb53276a87302ceedcd2  NEW4/ChanExplore/ComboVariants.lean
51076d63ec100a5a121a84f71fcd7640b9160729160c1ec7ee25f84a8bbfea9f  NEW4/ChanExplore/ComboVariantsAgree.lean
436a7b9f99e968216949b55e25d1be76e113539508e9f0a77022818c34ac73e0  NEW4/ChanTest/Combo2474Enum.lean
55d2ee6c68f03cb9d499a5ee04096420a057e664fcda147df872dd2d91ba8320  NEW4/ChanTest/ComboExtremaWitness.lean
47ab8f69aacb5eeaf3cbb354237791b2a9d776ab47ddae0ece209a51cd76b39b  NEW4/ChanTest/ComboVariantsWitness.lean
41bfba18eb492ef161c0956588e6ad591b7ffc8ec237324558b1a30d20b0cd8f  NEW4/ChanTest/ComboVariantsTable26.lean
4f7c5debdaf316a79946c4079217273f6031d9fab0fa1a90d3fb5661d88978e6  NEW4/ChanTest/Axioms2474Stability.lean
8ec922c6a2fd179bef62327f5b0bf8613ec98d88f8a47d885dc28c7c009ee1b7  AXIOMS.log
446e9e8dcd610082174c51da024a054a95ead76a9bd473117d994bbea03fedcd  ENUM.log
f1dffa0e7b0526b7652f1a706436731e96f2bc217ec1fed3eeee3cba52c9d253  build-wfail.log
094bf22a1225867e1d0938bf6e706bf8e24a5f017b917f13d610341ff7182bd7  Defs.before.sha256
094bf22a1225867e1d0938bf6e706bf8e24a5f017b917f13d610341ff7182bd7  Defs.after.sha256
```

### 7.4 镜像同步

本目录通过 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "2474-stability"` 同步至远端孤立分支 `wip/fm-pre-research-mirror`（`pre-research/fm33-pre-2474-stability/`）。因提交哈希依赖本报告内容，本次同步生成的镜像提交 SHA 见最终回报。
