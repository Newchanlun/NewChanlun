# FM-块极值与小转大归类前置研究报告（Issue #2479）

- 基线提交：`d30836a667445adfa75ea4193db4a38af032f03f`（全部 37 个既有 `Chan/` 与 `ChanTest/` 文件经 SHA-1 比对与主干逐字节一致，零改动）
- 工作目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2479-extreme/`
- 编译器版本：Lean 4.36.0（`--threads=2 -D warningAsError=true`，零警告零错误，81 条公开定理全部通过 `#print axioms` 公理审计）
- 已裁前提（不重开）：#2296 语义裁定第 4 项（上一级把块当段时取整块凸包；不设「块极值必在两端」的公理；`053:18` 后半段不推广到任意基底或任意层）。

## 一、结论汇总

1. **A 项（块的穷尽互斥分类与三条规则可达性）**：
   - 在交替共端、严格非退化（无 `lo = hi` 平段）、含成核窗（段数不少于 3）的底层块上，按「奇偶（2）× 首段方向（2）× 最高点位置（4）× 最低点位置（4）× 净方向关系（3）」共划出 **192** 种穷尽互斥组合（`card_allBlockClasses`、`classifyBlock_exhaustive_and_exclusive`）。其中 **24** 种可行（`card_possibleClasses`），**168** 种由统一不可能定理证为不可达（`validBaseBlock_classify_possible`、`validBaseBlock_impossible_of_not_possible`）。
   - 主干 `CoarseDirPolicy` 唯一选项为 `.firstSegment`（`coarseDirPolicy_eq_firstSegment`），故粗化方向恒等于首段方向；粗化方向与净方向严格一致当且仅当 `netRel = .aligned`（24 类中占 12 类），满足真实端点 `DirectedEndpoints` 约束当且仅当 `netRel ≠ .reversed`（24 类中占 18 类，6 类逆向块结构性不兼容）。
   - 与既有清点 `fm-pre-block-extreme` 的「12 种非标准块」精确对号：16 种粗类为 2 种标准奇数 + **6 种非标准奇数** + **6 种严格单端/内部非标准偶数** + **2 种 `bothEnds` 首尾并列偶数块**（旧清点置于边界附注）；4 种双内部极值粗类按 `aligned / flat / reversed` 各裂为 3 类（增加 `4 × 2 = 8` 项），总计 `2 + 6 + 6 + 2 + 8 = 24` 类。
   - 三条现行规则在规范塔（`ValidDecomp ∧ IsLocalCanonical`）第 0 层可达数：`carryNineRule default` 为 **24 / 24**，`noCapRule` 为 **24 / 24**，`sameLevelRule 0` 为 **精确 10 / 24**（全部 10 种奇数非逆向类；12 种偶数类与 2 种奇数逆向类证为不可达）。
2. **B 项（上层段列形状与替代粗化方案对照）**：
   - **全奇数长块**：第 0 层（或任意已交替层）粗化后**恒方向交替**（`OddNonfinal` 充要）；但第 1 层及以上若更底层曾切出偶数块，全奇数块不再保证第 2 层方向交替（`wit_B1_depth1_allOdd_breaks_d2_alt`）。弱口径接缝单调（`PairwiseSeam` 与相邻凸包重叠 `AdjOverlap`）**无条件恒成立**（即使含偶数块亦然）；强口径接缝单调（#2477 的单调缝价链 `SeamMonotone`）仅在无逆向块（`NoReversed`）时成立，对一般全奇数长块**不恒成立**（无上限 `[5,5,5]` 与默认九段 `[3,9,3]` 规范塔反例均已证）。共端（`Joined`）**可能但不必然**（`HullAtEnds` 时必然成立，但 6 段 `[3,3]` 同级别规范塔即断开）。
   - **含偶数长块**：相邻凸包仍有交（`AdjOverlap` 与 `PairwiseSeam` 永不破灭），但 `Alternating`、`SeamMonotone`（至少需 3 块，`m ≤ 2` 恒成立）与 `Joined` 三者可同时破坏；已给出自由 `CutRow`（5 段）及默认九段（8 段破交替共端、11 段三破）与无上限（9 段破交替共端、15 段三破）规范塔见证。
   - **替代粗化方案**：在保留整块凸包（M0 / M2a / M2b）前提下，只要存在逆向块或偶数块，「全奇数块方向交替」「真实端点单调（`DirectedEndpoints`）」「真实端点共端」存在刚性权衡：首段方向（M0 / M2a）保交替而破 6 类逆向块的 `DirectedEndpoints`（M2a 保真实共端，M0 亦破 `Joined`）；净方向（M1b / M2b）无条件保共端与 `DirectedEndpoints`，但连全奇数块也破方向交替；首尾端点区间（M1a / M1b）额外丢失内部极值，违背 `053:18` 与 #2296 裁定第 4 项。
3. **C 项（与「小转大」的关系）**：
   - **原文是否讲过「块极值不在两端」与「小转大」的对应关系**：**原文未讲**。经四步核验（界前/界后、行首注、行内注、正本路径 `docs/chanlun/text/blog/`），109 篇缠师博文正文中两类讨论零共现、零因果关联（注：检索起点中的 `105:452` 与 `106:186` 均位于 `↑正文` 之后的答疑解盘区，属二级旁证而非正文）。
   - **A 项 24 类与 `DivFrame` / `SmallDivTriggersBigTurn` 的数学关系**：**6 类逆向块**（A06、A12、A14、A18、A20、A24）因违反 `DirectedEndpoints`，在主干 `CoarseDirPolicy.firstSegment` 下与 `DivFrame` 及 `SmallDivTriggersBigTurn` **严格互斥**（`reversed_block_disjoint_divFrame`、`reversed_block_disjoint_smallDiv`）；其余 **18 类非逆向块**（2 类标准 + 8 类奇数非逆向 + 8 类偶数非逆向）全部与 `SmallDivTriggersBigTurn = true` **相交且互不包含**（`all_18_nonreversed_intersect_smallDiv` 给出全部 18 类共现与非共现见证，`wit_C2_smallDiv_all_standard_endpoints` 证纯标准端点场景亦可触发小转大）。
   - **`SmallDivTriggersBigTurn` 与 `trendEndClassify ... .reverseThird` 的逻辑关系**：**互不蕴含且相交**（三条非空内核见证 W1、W2、W3：`wit_C3_smallDiv_not_implies_reverseThird`、`wit_C3_smallDiv_and_reverseThird_both_true`、`wit_C3_reverseThird_not_implies_smallDiv`）。根因在于检验层级不同：前者检验大级旧趋势的**次级别（`big - 1`）**最后中枢出现反向三类点（`044:24`），后者检验**本级别（`big`）**最后中枢自身出现反向三类点（`z'.departureIndex?`）。
4. **D 项（既有 `.chanlun/definitions/` 裁定清点）**：
   - 既有五份教义正本已对「小转大名分」（`beichi.md` #815 M-4：归转折二分类第二支，线段层归特征序列、走势层归中枢扩展）、「上级方向交替无保证」（`zhongshu.md` Z-3 与 §4.1 退场条件②、§9.5 #804 例外）及「单中枢方向端点退回」（`qushi.md` #900）作出阶段性登记；但对「一般块极值不在两端（A 项 24 类）」「偶数块引发的同向相邻与强接缝断链（B 项）」均未立正式教义正本，且旧教义的「线段层无小转大」与 `formal_math` 新塔 `DivFrame` 需按层次对照、不可直接混用。

## 二、A 项分类表

### 2.1 分类维度与穷尽互斥证明

- 分类映射 `classifyBlock` 将任意非空底层块 `blk` 唯一映射至五元组 `BlockClass = (parity, firstDir, hiLoc, loLoc, netRel)`（定理 `classifyBlock_exhaustive_and_exclusive`：`∃! c, classifyBlock blk hne = c`）。
- 全部 192 种组合由 `allBlockClasses` 显式列出，经定理 `mem_allBlockClasses`（穷尽）与 `nodup_allBlockClasses`（互斥无重）证明构成完全划分。
- 最高点与最低点位置四分 `ExtLoc` 定义如下（对任意极值 `v ∈ {H, L}`，比较首端 `p0` 与尾端 `pn`）：
  - `start`：`p0 = v ∧ pn ≠ v`（首端达极值，尾端未达）；
  - `finish`：`p0 ≠ v ∧ pn = v`（尾端达极值，首端未达）；
  - `interior`：`p0 ≠ v ∧ pn ≠ v`（仅内部顶点达极值）；
  - `bothEnds`：`p0 = v ∧ pn = v`（首尾两端并列达极值，定理 `odd_never_bothEnds` 证明仅偶数块可达）。
- 首段方向与首尾净方向关系三分 `NetRel` 定义如下：
  - `aligned`：首段向上且 `p0 < pn`，或首段向下且 `pn < p0`（此时按主干唯一策略 `CoarseDirPolicy.firstSegment` 粗化后的方向与净方向严格一致，`coarseMatchesNet_iff_aligned`）；
  - `flat`：`p0 = pn`（平端；粗化方向与净方向不严格一致，但满足 `DirectedEndpoints` 的非严格方向门 `entry ≤ exit` / `exit ≤ entry`）；
  - `reversed`：首段向上且 `pn < p0`，或首段向下且 `p0 < pn`（逆向；既与粗化方向相反，也违反 `DirectedEndpoints`）。

### 2.2 全部 24 种可行类的完整分类、内核见证与既有清点对号表

下表全部 24 个 `carryNineRule default` / `noCapRule` 共享见证均满足 `strictUniqueEndExtrema = true`（非 `bothEnds` 的端点极值不在内部重现），并经 `carryNine_reaches_all_24_check` 与 `noCap_reaches_all_24_check`（`decide +kernel`）核验为真实规范塔；`sameLevelRule 0` 的 10 个 3 段见证经 `sameLevel0_reaches_all_10_check` 核验。

| 精细编号 | 奇偶 | 首段方向 | 最高点 | 最低点 | 净方向关系 | 粗化方向=净方向（`.firstSegment`） | 兼容 `DirectedEndpoints` | 既有清点对号（`fm-pre-block-extreme` §6.2 / §6.3） | 默认九段 / 无上限共享规范塔见证（顶点链，切点 `[0, stop]`） | 同级别第 0 层（`sameLevelRule 0`） |
|---:|---|---|---|---|---|---|---|---|---|---|
| A01 | 奇 | 向上 | 尾端 | 首端 | 同向 `aligned` | 是 | 是 | 标准块 #4（可行 #1，非 12 非标准之一） | `[0,2,1,3,2,4,3]`，`[0,5]` | 可达：`[0,2,1,3]`，`[0,3]` |
| A02 | 奇 | 向上 | 尾端 | 内部 | 同向 `aligned` | 是 | 是 | 非标准奇数 #6（可行 #2，12 非标准之 1） | `[1,2,0,1,0,3,2]`，`[0,5]` | 可达：`[1,2,0,3]`，`[0,3]` |
| A03 | 奇 | 向上 | 内部 | 首端 | 同向 `aligned` | 是 | 是 | 非标准奇数 #7（可行 #3，12 非标准之 2） | `[0,2,1,5,1,4,3]`，`[0,5]` | 可达：`[0,3,1,2]`，`[0,3]` |
| A04 | 奇 | 向上 | 内部 | 内部 | 同向 `aligned` | 是 | 是 | 非标准奇数 #9 同向子类（可行 #4，12 非标准之 3） | `[2,4,0,1,0,3,2]`，`[0,5]` | 可达：`[1,3,0,2]`，`[0,3]` |
| A05 | 奇 | 向上 | 内部 | 内部 | 平端 `flat` | 否 | 是 | 非标准奇数 #9 平端子类（可行 #4 细分） | `[3,4,0,1,0,3,2]`，`[0,5]` | 可达：`[1,2,0,1]`，`[0,3]` |
| A06 | 奇 | 向上 | 内部 | 内部 | 逆向 `reversed` | 否 | 否 | 非标准奇数 #9 逆向子类（可行 #4 细分） | `[4,5,0,1,0,3,2]`，`[0,5]` | **不可达**（`length_three_seeded_not_reversed`） |
| A07 | 奇 | 向下 | 首端 | 尾端 | 同向 `aligned` | 是 | 是 | 标准块 #11（可行 #5，非 12 非标准之一） | `[4,2,3,2,3,0,1]`，`[0,5]` | 可达：`[3,1,2,0]`，`[0,3]` |
| A08 | 奇 | 向下 | 首端 | 内部 | 同向 `aligned` | 是 | 是 | 非标准奇数 #12（可行 #6，12 非标准之 4） | `[6,3,5,0,3,1,2]`，`[0,5]` | 可达：`[3,0,2,1]`，`[0,3]` |
| A09 | 奇 | 向下 | 内部 | 尾端 | 同向 `aligned` | 是 | 是 | 非标准奇数 #17（可行 #7，12 非标准之 5） | `[2,1,3,2,3,0,1]`，`[0,5]` | 可达：`[2,1,3,0]`，`[0,3]` |
| A10 | 奇 | 向下 | 内部 | 内部 | 同向 `aligned` | 是 | 是 | 非标准奇数 #18 同向子类（可行 #8，12 非标准之 6） | `[2,0,4,3,4,1,2]`，`[0,5]` | 可达：`[2,0,3,1]`，`[0,3]` |
| A11 | 奇 | 向下 | 内部 | 内部 | 平端 `flat` | 否 | 是 | 非标准奇数 #18 平端子类（可行 #8 细分） | `[1,0,4,3,4,1,2]`，`[0,5]` | 可达：`[1,0,2,1]`，`[0,3]` |
| A12 | 奇 | 向下 | 内部 | 内部 | 逆向 `reversed` | 否 | 否 | 非标准奇数 #18 逆向子类（可行 #8 细分） | `[1,0,5,4,5,2,3]`，`[0,5]` | **不可达**（`length_three_seeded_not_reversed`） |
| A13 | 偶 | 向上 | 内部 | 首端 | 同向 `aligned` | 是 | 是 | 非标准偶数 #25（可行 #9，12 非标准之 7） | `[0,4,3,4,1,2]`，`[0,4]` | **不可达**（`sameLevel0_block_reachable_subset`） |
| A14 | 偶 | 向上 | 内部 | 尾端 | 逆向 `reversed` | 否 | 否 | 非标准偶数 #26（可行 #10，12 非标准之 8） | `[2,3,2,3,0,1]`，`[0,4]` | **不可达**（同上） |
| A15 | 偶 | 向上 | 内部 | 首尾并列 | 平端 `flat` | 否 | 是 | 既有清点 §6.2 边界附注 1（`[0,1,0,1,0]`，未单列进 12 主表） | `[0,3,2,3,0,1]`，`[0,4]` | **不可达**（同上） |
| A16 | 偶 | 向上 | 内部 | 内部 | 同向 `aligned` | 是 | 是 | 非标准偶数 #27 同向子类（可行 #11，12 非标准之 9） | `[1,7,4,7,0,5,2,3]`，`[0,6]` | **不可达**（同上） |
| A17 | 偶 | 向上 | 内部 | 内部 | 平端 `flat` | 否 | 是 | 非标准偶数 #27 平端子类（可行 #11 细分） | `[1,4,3,4,0,4,1,2]`，`[0,6]` | **不可达**（同上） |
| A18 | 偶 | 向上 | 内部 | 内部 | 逆向 `reversed` | 否 | 否 | 非标准偶数 #27 逆向子类（可行 #11 细分） | `[3,4,0,3,1,2]`，`[0,4]` | **不可达**（同上） |
| A19 | 偶 | 向下 | 首端 | 内部 | 同向 `aligned` | 是 | 是 | 非标准偶数 #30（可行 #12，12 非标准之 10） | `[4,0,1,0,3,2]`，`[0,4]` | **不可达**（同上） |
| A20 | 偶 | 向下 | 尾端 | 内部 | 逆向 `reversed` | 否 | 否 | 非标准偶数 #33（可行 #13，12 非标准之 11） | `[2,0,1,0,3,2]`，`[0,4]` | **不可达**（同上） |
| A21 | 偶 | 向下 | 首尾并列 | 内部 | 平端 `flat` | 否 | 是 | 既有清点 §6.2 边界附注 1（`[1,0,1,0,1]`，未单列进 12 主表） | `[3,0,1,0,3,2]`，`[0,4]` | **不可达**（同上） |
| A22 | 偶 | 向下 | 内部 | 内部 | 同向 `aligned` | 是 | 是 | 非标准偶数 #36 同向子类（可行 #14，12 非标准之 12） | `[4,0,1,0,5,1,3,2]`，`[0,6]` | **不可达**（同上） |
| A23 | 偶 | 向下 | 内部 | 内部 | 平端 `flat` | 否 | 是 | 非标准偶数 #36 平端子类（可行 #14 细分） | `[3,0,1,0,4,0,3,2]`，`[0,6]` | **不可达**（同上） |
| A24 | 偶 | 向下 | 内部 | 内部 | 逆向 `reversed` | 否 | 否 | 非标准偶数 #36 逆向子类（可行 #14 细分） | `[1,0,4,0,3,2]`，`[0,4]` | **不可达**（同上） |

### 2.3 全部 168 种不可能组合的排除机制

所有 168 种 `IsPossibleClass c = false` 的组合均由统一不可能定理 `validBaseBlock_classify_possible` / `validBaseBlock_impossible_of_not_possible` 在任意线性序载体 `[LinearOrder P]` 上排除，结构原因分四族：

1. **首段严格推进约束**（`start_lt_hi_of_head_up`、`lo_lt_start_of_head_down`）：首段向上必有 `p0 < H`（排除全部 `hiLoc ∈ {start, bothEnds}`）；首段向下必有 `L < p0`（排除全部 `loLoc ∈ {start, bothEnds}`）。
2. **末段严格推进约束**（`last_dir_of_alternating`、`lo_lt_end_of_last_up`、`end_lt_hi_of_last_down`）：奇数块末段同首段，偶数块末段反首段。故末段向上必有 `L < pn`（排除 `loLoc ∈ {finish, bothEnds}`），末段向下必有 `pn < H`（排除 `hiLoc ∈ {finish, bothEnds}`）。由此直接导出：偶数向上块必有 `hiLoc = interior`，偶数向下块必有 `loLoc = interior`，且奇数块永不出现 `bothEnds`（`odd_never_bothEnds`）。
3. **端点极值锁死净方向**：剩余 16 种可行 `(parity, firstDir, hiLoc, loLoc)` 粗类中，凡至少一个极值落在首端或尾端者（12 种粗类），`p0` 与 `pn` 的大小关系唯一锁死（例如 `p0 = L ∧ pn ≠ L ⟹ p0 < pn`，`p0 = L = pn ⟹ p0 = pn`），因此其余 2 种 `NetRel` 全部不可能（共排除 `12 × 2 = 24` 种）。
4. **仅 4 种双内部极值粗类保留全部 3 种净方向**：`(odd, up, int, int)`、`(odd, down, int, int)`、`(even, up, int, int)`、`(even, down, int, int)` 各贡献 3 类（`4 × 3 = 12`），加锁死净方向的 12 类，合计 `12 + 12 = 24` 可行类，余 `192 - 24 = 168` 全为不可能。
5. **退化边界附注**：若放弃 `StrictSegs` 允许 `Bar.lo = Bar.hi` 平段，常值 3 段块 `degenerateFlatBlock` 落入 168 种严格不可能类之一的 `(odd, up, bothEnds, bothEnds, flat)`（`degenerate_flat_block_outside_24`），证明 `StrictSegs` 是排除 168 类的必要前提。

## 三、B 项：上层段列的形状

本节全部定理与反例均形式化于 `ChanExplore/UpperStageShape.lean`。为了避免「接缝单调」与「断缝」的多义性，先显式分层四个由强到弱的接缝不变量（三步蕴含已由 `seamMonotone_of_joined`、`adjOverlap_of_seamMonotone`、`pairwiseSeam_of_adjOverlap` 证毕）：

`Joined`（凸包端点共端：`a.zigEnd = b.zigStart`）`→` `SeamMonotone`（存在单调缝价链 `∃ p`，对应 #2477 预研定义）`→` `AdjOverlap`（相邻段闭区间有交 `overlaps a.range b.range`）`→` `PairwiseSeam`（逐对弱接缝单调：升接降时 `a.lo ≤ b.hi`，降接升时 `b.lo ≤ a.hi`）。

### 3.1 若规范塔某一层的块全是奇数长，上一层段列的三个性质

1. **是否恒方向交替（`Alternating`）？分层结论**：
   - **第 0 层（或任意本身满足 `Alternating` 的层）**：**恒方向交替**。定理 `coarsen_alternating_iff_oddNonfinal` 证明在 `Alternating xs` 上 `Alternating r.items ↔ OddNonfinal r`，推论 `allOdd_implies_alternating_of_alt` 给出全奇数块必保上层方向交替。
   - **第 1 层及以上（若更底层含偶数块导致本层已不交替）**：**不恒方向交替**。内核见证 `wit_B1_depth1_allOdd_breaks_d2_alt`（规则 `sameLevelRule 1 rCarryNine`，20 段折线 `[20,22,20,22,10,14,11,17,16,18,10,12,11,16,14,15,10,12,11,16,14]`）的第 0 层含 1 个 4 段偶数块，第 1 层切点 `[0, 3, 6]` 全部为奇数长 3 段，但第 2 层仍产出同向相邻段 `[up, up]`（`¬ Alternating`）。
2. **是否恒满足接缝单调？按两档口径精确分化**：
   - **弱口径（逐对弱接缝单调 `PairwiseSeam` 及更强的相邻凸包重叠 `AdjOverlap`）**：**恒成立，甚至不依赖奇数长**。定理 `coarsen_adjOverlap_of_joined` 与 `coarsen_preserves_adjOverlap` 证明，只要底层 `Joined`，无论奇块还是偶块、无论到塔的第几层，整块凸包粗化后的上层恒满足 `AdjOverlap` 与 `PairwiseSeam`（因为底层相邻块在切点处共享的价格同时落入前后两块的凸包）。
   - **强口径（存在单调缝价链 `SeamMonotone`，即 #2477 预研中的不变量）**：**仅在每块不逆向（`NoReversed`，例如 `sameLevelRule 0` 全为 3 段成核块）时恒成立**（定理 `coarsen_seamMonotone_of_noReversed`）；**对一般全奇数长块并不恒成立**。原因是长度至少 5 段的奇数块可以出现 A06 / A12 逆向类（首段向下却净向上，或首段向上却净向下）。内核规范塔反例两份：
     - 无上限规则 `wit_B1_odd_break_sm_NC`（16 段底层 `[0,4,2,4,2,6,5,14,10,12,8,9,7,8,7,10,9]`，切点 `[0, 5, 10, 15]`，块长全奇 `[5, 5, 5]`）：第 1 层为 `[up [0,6], down [5,14], up [7,10]]`，满足 `Alternating ∧ AdjOverlap ∧ PairwiseSeam`，但 `6 < 7` 与中段向下矛盾，证得 `¬ SeamMonotone`。
     - 默认九段规则 `wit_B1_odd_break_sm_C9`（16 段底层 `[0,6,2,8,7,16,12,14,12,18,15,17,15,19,17,21,20]`，切点 `[0, 3, 12, 15]`，块长全奇 `[3, 9, 3]`）：第 1 层为 `[up [0,8], down [7,18], up [15,21]]`，同样满足 `Alternating ∧ AdjOverlap ∧ PairwiseSeam`，但 `¬ SeamMonotone`。
3. **是否可能共端（`Joined`）？**：**可能共端，但不恒共端**。
   - **可能共端**：当每块满足 `HullAtEnds`（A01 / A07 标准块）时必然共端（定理 `coarsen_joined_of_hullAtEnds`）；内核规范塔正例 `wit_B1_odd_joined_props`（`sameLevelRule 0`，折线 `[0,2,1,3,1,2,0]`，切点 `[0, 3, 6]`）同时满足 `Alternating ∧ SeamMonotone ∧ Joined`。
   - **不恒共端**：即使全为长度 3 的奇数块，只要出现非标准块就会断开凸包端点。内核规范塔反例 `wit_B1_odd_not_joined_props`（`sameLevelRule 0`，6 段底层 `[0,3,1,2,0,1,0]`，切点 `[0, 3, 6]`）产出 `[up [0,3], down [0,2]]`，`zigEnd = 3 ≠ 2 = zigStart`，证得 `¬ Joined`（自由 `CutRow` 下 `Fm10bParity.O4Minimal` 最小长度为 4 段；在规范塔双成核块下 `3 + 3 = 6` 段即理论最短）。

### 3.2 若含偶数长的块，上一层最坏会怎样（同向相邻段、断缝）与最短见证

1. **最坏边界定性**：
   - **不可能坏到相邻凸包严格断开**：定理 `coarsen_adjOverlap_of_joined` 证明即使含偶数长块，相邻上层块的凸包闭区间仍然恒有交（`AdjOverlap` 与 `PairwiseSeam` 永不破灭）。
   - **其余三个性质可全部同时破坏**：只要含非末偶数块，`Alternating` 必然破坏（出现同向相邻段）；凸包端点 `Joined` 断开；若至少 3 块且含偶数逆向块（定理 `coarsen_seamMonotone_of_le_two` 证明 `m ≤ 2` 块时 `SeamMonotone` 恒成立，故 3 块为破坏 `SeamMonotone` 的精确下界），则 `Alternating`、`SeamMonotone`、`Joined` 三者同时破坏。
2. **最短见证清单（全部经 `decide +kernel` 核验）**：
   - **自由 `CutRow`（含 1 个偶数成核块）绝对最短（5 段底层）**：定理 `even_seeded_min_lengths` 证得至少需 5 段（若第二块亦成核则至少需 7 段）；见证 `wit_B2_min5_props`（`[0,2,1,2,1,2]`，切点 `[0, 4, 5]`）达到下界 5 段，证得 `¬ Alternating ∧ ¬ Joined`。
   - **规范塔最短同向相邻 + 不共端（`¬ Alternating ∧ ¬ Joined`）**：
     - 默认九段 `wit_B2_alt_C9_props`：8 段底层 `[5,6,2,4,0,1,0,5,2]`，切点 `[0, 4, 7]`（块长 `[4, 3]` 加 1 段脱核尾，达到 2 成核块 `4 + 3 + 1 = 8` 段下界），第 1 层 `[up [0,6], up [0,5]]`。
     - 无上限 `wit_B2_alt_NC_props`：9 段底层 `[4,5,2,4,2,3,1,2,0,1]`，切点 `[0, 4, 8]`（块长 `[4, 4]` 加 1 段三类回试尾，达到 `noCapRule` 2 块 `4 + 4 + 1 = 9` 段下界），第 1 层 `[up [2,5], up [0,3]]`。
   - **规范塔最坏情形（同时打破 `Alternating`、`SeamMonotone`、`Joined`，保留 `AdjOverlap`）**：
     - 默认九段 `wit_B2_worst_C9_props`：11 段底层 `[20,14,18,12,13,10,11,2,5,3,7,6]`，切点 `[0, 3, 7, 10]`（块长 `[3, 4, 3]` 加 1 段脱核尾，达到 3 块含偶中块 `3 + 4 + 3 + 1 = 11` 段下界），第 1 层 `[down [12,20], up [2,13], up [2,7]]`。
     - 无上限 `wit_B2_worst_NC_props`：15 段底层 `[14,12,13,12,13,10,11,8,10,2,4,2,3,2,5,4]`，切点 `[0, 5, 9, 14]`（块长 `[5, 4, 5]` 加 1 段回试尾），第 1 层 `[down [10,14], up [2,11], up [2,5]]`。

### 3.3 替代粗化方案的数学对照（#2296 语义裁定第 4 项不重开）

在 `UpperStageShape.lean` 中并列形式化了基线 M0 与四种替代粗化取法（M1a、M1b、M2a、M2b），比较在交替共端底层上的全部性质与代价：

| 方案 | 区间 / 端点表示 | 上层方向策略 | 保留整块凸包（`053:18` / #2296 裁定 4） | 全奇数块保 `Alternating` | 任意分块保 `SeamMonotone` / `RichDirected` | 任意分块保共端（`Joined` / `RichActualJoined`） | 关键定理与代价反例 |
|---|---|---|---|---|---|---|---|
| **M0（主干现行）** | `Seg.range =` 整块凸包 `[L, H]`，无独立端点 | `.firstSegment` | **是** | **是**（`OddNonfinal` 充要） | 否（仅 `NoReversed` 成立；5 段奇逆向与偶逆向均破） | 否（仅 `HullAtEnds` 成立；3 段非标准即破） | `coarsen_alternating_iff_oddNonfinal`、`coarsen_adjOverlap_of_joined`、`wit_B1_odd_break_sm_*` |
| **M1a（首尾区间 + 首段向）** | `Seg.range = [min p0 pn, max p0 pn]` | `.firstSegment` | **否（丢内部极值）** | **是**（同 M0） | 否（`NoReversed` 下成立，逆向块破） | 否（`NoReversed` 下恒共端，无需 `HullAtEnds`；逆向块破） | `m1a_joined_and_seam_of_noReversed`、`wit_M1_loses_hull`、`wit_M2a_breaks_directed_and_M1a_breaks_joined` |
| **M1b（首尾区间 + 净方向）** | `Seg.range = [min p0 pn, max p0 pn]` | `netDir`（平端沿首段） | **否（丢内部极值）** | **否（全奇数块亦破）** | **是（无条件恒成立）** | **是（无条件恒共端）** | `m1b_always_joined_and_seamMonotone`、`wit_M1_loses_hull`、`wit_M1b_M2b_break_alt_even_allOdd` |
| **M2a（双轨 `RichSeg` + 首段向）** | `entry := p0, exit := pn`，另存 `hull := [L, H]` | `.firstSegment` | **是** | **是**（`OddNonfinal` 充要） | **否（6 类逆向块破 `RichDirected`）** | **是（`RichActualJoined` 无条件恒成立）** | `m2a_always_actualJoined_and_alt_iff`、`wit_M2a_breaks_directed_and_M1a_breaks_joined` |
| **M2b（双轨 `RichSeg` + 净方向）** | `entry := p0, exit := pn`，另存 `hull := [L, H]` | `netDir`（平端沿首段） | **是** | **否（全奇数块亦破）** | **是（`RichDirected` 无条件恒成立）** | **是（`RichActualJoined` 无条件恒成立）** | `m2b_always_actualJoined_and_directed`、`wit_M1b_M2b_break_alt_even_allOdd` |

**数学对照结论（不可能三角）**：在保留整块凸包（M0 / M2a / M2b）的前提下，只要块语言允许出现 5 段及以上奇数逆向块或偶数块，「方向严格交替（至少全奇数块交替）」「方向与真实起止价单调一致（`DirectedEndpoints` / `RichDirected`）」「真实起止价共端」三者之间存在刚性权衡：
- 选首段方向（M0 / M2a）保住全奇数块方向交替，代价是 6 类逆向块必然违反 `DirectedEndpoints`（M2a 至少保住真实端点共端，M0 则连 `Joined` 也失去）；
- 选净方向（M1b / M2b）无条件修复共端与 `DirectedEndpoints`，代价是连全奇数块也失去方向交替（且 6 类平端块须依赖平局打破规则），M1a / M1b 更额外牺牲整块凸包，直接违背 `053:18` 与 #2296 裁定第 4 项。

## 四、C 项：与「小转大」的关系

### 4.1 缠师博文原文四步核验清点（正本路径 `docs/chanlun/text/blog/`）

全部引用均基于基线提交 `d30836a667445adfa75ea4193db4a38af032f03f` 的正本路径 `docs/chanlun/text/blog/`，逐条执行四步核验：① 行号未漂；② 逐字无删改；③ 作者归属（查 `↑正文` 分界线前后 + 行首「（注：」「(娇注：」标记）；④ 目视剥离行内编者注。以下从提示的 6 处起点（`043:34`、`044:24`、`053:18`、`056:64`、`078:58`、`105:452`）扩展至全部相关正文段落，并明确标出非正文编注与界后答疑区条目：

| 课号:行号 | `↑正文` 行号与归属 | 四步核验注记 | 主题归属 | 逐字摘录（行内编注已按第四步剥离并在注记栏标明） |
|---|---|---|---|---|
| `043:14` | `↑正文` 在 L52；行首「（注：」 | **非作者编注（排除）** | 小转大 | （编注原文：`（注：小转大的情况在29课已经表达清楚，此处再细化）`，不作正文依据） |
| `043:26` | L52 前；纯【正文】 | 四步全过 | 小转大 | 「注意，这两种不同的转折方式的区分是十分关键的。所有的转折都与背驰相关，但加上背驰的级别与当下走势级别的关系，就有了这两种不同的转折方式。由于背驰的级别不可能大于当下走势的级别，例如一个30分钟级别的背驰，只可能存在于一个至少是30分钟级别的走势类型中，所以就有这两种不同转折方式的明确分类。」 |
| `043:32` | L52 前；纯【正文】 | 四步全过 | 小转大 | 「二、背驰级别小于于当下的走势级别」 |
| `043:34` | L52 前；纯【正文】 | 四步全过（检索起点 1） | 小转大 | 「这种情况下，是走势已经明显没有相应级别的背驰，例如，一个30分钟的走势类型，明确显示没有出现30分钟的背驰，也就是背驰段最终不成立，但却出现一个1分钟级别的背驰，用一个最简单的形式向上的a+A+b+B+c，A、B是30分钟中枢，在c中出现1分钟背驰，而c对b在30分钟级别并没有出现背驰，这时候并不必然保证c的1分钟转折的最终走势就一定不跌回B里，但即使这个回跌出现，其形式也和第一种情况不同。这第二种情况，必然要先形成一个比1分钟级别要大的中枢，然后向下突破，最终形成回跌到B中的走势。」 |
| `043:38` | L52 前；含行尾娇注 | **已剥离行尾注** `(娇：上下中枢的区别）.` | 小转大 | 「在第一种情况中，其回跌是必然的，而第二种情况，在形成一个比1分钟大的中枢后，并不必然回跌，可以往上突破，使得a+A+b+B+c继续延伸。」 |
| `043:42` | L52 前；纯【正文】 | 四步全过 | 小转大与走势分解 | 「至于小级别背驰引发大级别转折的情况，这种情况比较复杂，但分解的原则是一致的」 |
| `043:44` | L52 前；纯【正文】 | 四步全过 | 走势类型分解原则 | 「缠中说禅走势类型分解原则：一个某级别的走势类型中，不可能出现比该级别更大的中枢，一旦出现，就证明这不是一个某级别的走势类型，而是更大级别走势类型的一部分或几个该级别走势类型的连接。」 |
| `043:48` | L52 前；含两处行内注 | **已剥离行内注** `(注：纯中枢分解）` 与 `（注：同级别分解）` | 小转大分解点 | 「如果C和B有重合，那么a+A+b+B+c+C=a+A+b+（B+c+C），其中（B+c+C）必然演化成一个日线中枢，那么a+A+b+B+c只是一个日线级别走势类型的一部分，如果一定要按30分钟级别来进行同级别分解，那么该分解点就是那1分钟的背驰点，a+A+b+B+c+C=（a+A+b+B+c）+C。」 |
| `044:14` | `↑正文` 在 L66；纯【正文】 | 四步全过 | 小转大 | 「唯一可能出现困难的，就是“背驰级别小于于当下的走势级别”这种情况，也就是所谓的小级别转折引发大级别转折，对这种情况，还要进行进一步的分析。」 |
| `044:20` | L66 前；纯【正文】 | 四步全过 | 小转大机制 | 「不妨假设c`是c中最后一个5分钟的中枢，显然，这个1分钟的顶背驰，只能出现在c`之后，而这个顶背驰必然使得走势拉回c`里，也就是说，整个运动，都可以看成了围绕c`的一个震荡，而这个震荡要出现大的向下变动，显然要出现c`的第三类卖点」 |
| `044:22-26` | L66 前；纯【正文】 | 四步全过（检索起点 2） | 小背驰-大转折定理 | 「缠中说禅小背驰-大转折定理：」「小级别顶背驰引发大级别向下的必要条件是该级别走势的最后一个次级别中枢出现第三类卖点；」「小级别底背驰引发大级别向上的必要条件提是该级别走势的最后一个次级别中枢出现第三类买点。」 |
| `044:28` | L66 前；行首「（注：」 | **非作者编注（排除）** | 小转大 | （编注原文为对 L24-26 的转述，不作正文依据） |
| `044:30` | L66 前；纯【正文】 | 四步全过 | 必要非充分 | 「注意，关于这种情况，只有必要条件，而没有充分条件，也就是说不能有一个充分的判断使得一旦出现某种情况，就必然导致大级别的转折。小级别顶背驰后，最后一个次级别中枢出现第三类卖点并不一定就必然导致大级别的转折。」 |
| `049:54` | `↑正文` 在 L78；纯【正文】 | 四步全过（注：同课 L52 含行内娇注，此处仅引 L54） | 小转大归中枢扩展 | 「注意，小级别转大级别其实并不复杂，一样可以看成一个新中枢，只是该中枢有可能和前面的重合，而趋势中是不可能出现的。」 |
| `053:18` | `↑正文` 在 L36；纯【正文】 | 四步全过（检索起点 3） | 块凸包与非端点极值 | 「一个最简单的例子，三个5分钟级别的走势重叠构成一个30分钟中枢，站在30分钟级别的角度，5分钟的走势都可以看成就是一个线段，没有内部结构的，这线段的高低点就是对应5分钟走势的高低点；而站在5分钟的次级别1分钟上看，每段5分钟的高低点都不绝对是在5分钟走势的结束或开始位置，当然，按1分钟的级别重新用结合律重新组合，总能让高低点分别在开始或结束的位置，但站在分笔的级别上，这又不行了。」 |
| `053:28` | L36 前；纯【正文】 | 四步全过 | 小转大与二类买卖点 | 「但在小级别转大级别的情况下，第二类买卖点就是最佳的，因为在这种情况下，没有该级别的第一类买卖点。」 |
| `053:38-42` | L36 后；界后非正文 | **界后非作者附录（排除）** | 小转大 | （位于 `↑正文` 标记 L36 之后，且 `beichi.md` #815 M-4 已核实为非正文，不作正文依据） |
| `054:54` | `↑正文` 在 L76；纯【正文】 | 四步全过 | 粗化取高低点 | 「三个小括弧里的1分钟中枢重叠构成了大括弧里的5分钟高一级别中枢。中枢的区间是[d2，g5]，注意，这时候，就要把1分钟的走势当成线段，小括弧里的都是线段，高低点就是这线段的端点。」 |
| `056:50` | `↑正文` 在 L74；纯【正文】 | 四步全过 | 小转大与二类卖点 | 「其实，第二类卖点除了在小级别转大级别上比第一类卖点优越，在一些特殊的突发情况下，就是最佳的卖点。」 |
| `056:64` | L74 前；纯【正文】 | 四步全过（检索起点 4） | 盘背内部小转大 | 「例如，C段的高点，没有重回B段内部最后一个反弹的启始位置，这并不违反理论，因为在B段内部，最后一段向下并没有背驰，他的转折，完全是小级别转大级别造成的（由于级别太小，可以从柱子的缩短参考看出），这自然就不一定能回到最后一个反弹的启始位置。」 |
| `056:66` | L74 前；纯【正文】 | 四步全过 | 盘背内部小转大 | 「这个例子说明，一个大的盘整背驰段的内部结构，完全可以不必有该级别的背驰，完全可以小级别转大级别，昨天的图上就有这样一个标准的例子。」 |
| `060:44` | `↑正文` 在 L60；纯【正文】 | 四步全过 | 线段下小转大 | 「而细致分别线段以下级别，就知道45-46其实是一个小级别转大级别，而红箭头后第一次拉起不创新高，就可以出掉了」 |
| `070:48` | `↑正文` 在 L64；纯【正文】 | 四步全过 | 线段端点非极值 | 「没有人规定分段的结束位置一定是最高、最低的，关键要有至少三笔，因为从37开始到最高的位置，没有三笔，所以不能认为线段已经完成。」 |
| `072:72` | `↑正文` 在 L78；纯【正文】 | 四步全过 | 线段层取消类小转大 | 「为什么说原来的不精确，因为按照原来没有特征序列的定义，那么线段里都要继续存在类似小级别转大级别的情况，而有了特征序列后，就不再需要这种情况了，这样才能把线段给精确划分。」 |
| `077:80` | `↑正文` 在 L92；纯【正文】 | 四步全过 | 线段层取消类小转大 | 「那么，为什么要区分第二种情况，因为是不希望在线段的层次上出现小级别转大级别这样不确定的情况，用第二种情况就能解决这个问题。」 |
| `078:20` | `↑正文` 在 L64；纯【正文】 | 四步全过 | 线段顶高于底 | 「同一线段中，两端的一顶一底，顶肯定要高于底，如果你划出一个不符合这基本要求的线段，那肯定是划错了。」 |
| `078:42` | L64 前；纯【正文】 | 四步全过（括号内为缠师自注贴图数据修正） | 线段起点非最高点 | 「这种情况下，如果那向上笔突破线段B的高点，这时候就会出现，线段的开始点并不是最高点的情况。」 |
| `078:58-60` | L64 前；纯【正文】 | 四步全过（检索起点 5） | 线段凸包标准化 | 「如果线段中，最高或最低点不是线段的端点，那么，在任何以线段为基础的分析中，例如把线段为基础构成最小级别的中枢等，都可以把该线段标准化为最高低点都在端点。因为，在以线段为基础的分析中，都把线段当成一个没有内部结构的基本部件，所以，只需要关心这线段的实际区间就可以，这样就可以只看其高低点。」 |
| `105:452` | `↑正文` 在 L30；**界后答疑区** | **二级旁证，非正文**（检索起点 6） | 趋势中枢三买转大 | 「至于还有不破位，直接小级别转大级别的情况，那是第二中枢出现第三类买点的情况，这种不常见的情况万一出现，都在理论的可观察范围内，所以还是充分把握的。」（注：须降级标注为界后解盘/答疑，不得按【正文】援引） |
| `106:186` | `↑正文` 在 L46；**界后答疑区** | **二级旁证，非正文** | 不出 c 直接三买扩展 | 「二、不大规范地的，就是直接从该中枢第三类买点扩展成更大级别的反弹。这等于标准的下跌走势a+A+b+B+c中的c不出现」（注：界后答疑，二级旁证） |

### 4.2 原文是否把「块极值不在两端」与「小转大」对应？及 A 项 24 类与 `SmallDivTriggersBigTurn` 的精确关系

1. **原文口径判定：原文未讲**。
   - 缠师博文正文中讨论「块/线段的高低点不在首尾端点」的文本（`053:18`、`070:48`、`078:42`、`078:58-60`）关注的是**形态与递归粗化层**（把次级别完成走势或线段抽象为无内部结构的基本部件，只取实际高低点区间，且笔段完成规则允许极值不在首尾）；
   - 讨论「小转大」的正文（`043:26-48`、`044:14-48`、`049:54`、`053:28`、`056:50,64,66`、`060:44`、`072:72`、`077:80`）关注的是**动力学与转折分类层**（背驰级别严格小于当下走势级别，无本级别第一类买卖点，必要条件为大级别旧趋势最后一个次级别中枢出现反向第三类买卖点，走势层归中枢扩展）。
   - 两族文本在全部 109 篇博文正文中**零共现、零因果对应**：既没有说「极值不在两端就是小转大」，也没有说「小转大必然表现为极值不在两端」。
2. **形式化模型中的精确数学关系（`ChanExplore/SmallToLargeRel.lean`）**：
   设 `StepFromCoarsenedBlock f i blk hne pol` 表示 `DivFrame` 中某段 `f.stage.steps[i]` 是由底层块 `blk` 按主干策略 `pol`（唯一为 `.firstSegment`）粗化而来，且其来源首尾价格对齐该块真实起止价 `blockStart` / `blockEnd`。则 A 项 24 种可行类按 `NetRel` 严格一分为二：
   - **6 类逆向块（A06、A12、A14、A18、A20、A24，`netRel = .reversed`）与 `DivFrame` 及 `SmallDivTriggersBigTurn` 严格互斥**：
     - 定理 `reversed_block_disjoint_divFrame` 证明：任何 `DivFrame` 的账本都要求每段持有 `DirectedEndpoints`（向上段 `entry ≤ exit`，向下段 `exit ≤ entry`）；而 6 类逆向块的首段方向与首尾净方向严格相反，按 `.firstSegment` 粗化后不可能满足 `DirectedEndpoints`，故**永远无法作为真实端点段载入任何 `DivFrame`**。
     - 推论 `reversed_block_disjoint_smallDiv` 证明：凡 `SmallDivTriggersBigTurn = true` 时，其所依赖的大级别 `g` 与次级别 `sub` 的 `DivFrame` 均不可能包含任何由这 6 类逆向块粗化而来的段。
   - **18 类非逆向块（2 类标准 A01/A07 + 8 类非标准奇数非逆向 + 8 类偶数非逆向，`netRel ≠ .reversed`）全部与 `SmallDivTriggersBigTurn = true` 相交且互不包含**：
     - 定理 `all_18_nonreversed_intersect_smallDiv`（基于通用追加构造定理 `nonreversed_18_cooccurs_smallDiv_by_append` 与 18 类规格核验 `nonreversed18_specs_valid`）证明：全部 18 类中的每一类，都既存在可与 `SmallDivTriggersBigTurn = true` 共现于同一大级 `DivFrame` 的内核见证，也存在与 `SmallDivTriggersBigTurn = false` 共现的见证（`tail = []`，`smallDiv_and_reverseThird_false_of_empty_tail`）。
     - 定理 `wit_C2_smallDiv_all_standard_endpoints` 进一步证明：`SmallDivTriggersBigTurn = true` 可在大小级别全部段均为纯端点极值段（`entry = zigStart ∧ exit = zigEnd`，不含任何非标准块）的场景下成立，故**小转大并不蕴含存在非标准块**。

### 4.3 `SmallDivTriggersBigTurn` 与 `trendEndClassify ... .reverseThird` 的逻辑关系

**结论：两者在 `formal_math` 主干定义下互不蕴含且相交（三种非空情形全部存在内核见证）**。结构根源在于两者检验反向三类点的**层级不同**：
- `SmallDivTriggersBigTurn rule analyse small big since turn h tail side spec mode`（`Divergence.lean`）要求：① `small < big`；② 小级别 `small` 存在背驰确认 `DivConfirmed`；③ 大级别 `big` 在 `h ++ tail` 上存在旧趋势 `oldTrend?`；④ **次级别 `big - 1`** 在该旧趋势覆盖的最后次级中枢上出现反向第三类买卖点（`subBreak ... thirdOnly := true`，对应 `044:24`）。
- `trendEndClassify rule analyse depth since h tail side spec mode .reverseThird`（`TrendType.lean`）要求大级别 `depth`（即 `big`）自身在 `h ++ tail` 上通过 `DivGeometry.confirmedCase?` 检出**本级别 `big` 自身最后中枢**出现反向第三类买卖点（`z'.departureIndex?` 在反方向有回试不回核）。

三类非空内核见证均在 `SmallToLargeRel.lean` 中用共享规则 `anySeededRule`、`small = 0`、`big = 1`、`side = .up`、`mode = .strict` 证毕（边界退化情形另有 `smallDiv_false_at_big_zero` 与 `smallDiv_and_reverseThird_false_of_empty_tail`）：

| 见证编号与定理 | `SmallDivTriggersBigTurn` | `trendEndClassify ... .reverseThird` | 共享行情与构造机制 |
|---|---|---|---|
| **W1** `wit_C3_smallDiv_not_implies_reverseThird` | `true` | `false` | `hW1 = [0,1,0,1,5,4,5,4,9,7,9,7,10]`，`tailW1 = [5,6,5,6]`。大级旧趋势含中枢 A（核 `[0,1]`）与 B（核 `[4,5]`），小级在 `7..12` 发生盘整背驰并在 `12..14`（`10→5→6`）跌破小枢 `z0`（核 `[7,9]`）构成小级三卖；但全程停留在 `≥ 5 > 4 = B.core.lo`，大级中枢 B 不出现三卖，故 `reverseThird = false`。 |
| **W2** `wit_C3_smallDiv_and_reverseThird_both_true` | `true` | `true` | `hW1` 同上，`tailW2 = [1,2,1,2]`。小级跌破 `z0` 核 `[7,9]` 成小级三卖（`10→1→2`），同时大幅跌破大级中枢 B 核 `[4,5]` 且回抽到 `2 < 4` 构成大级中枢 B 自身三卖，两条件同时为 `true`。 |
| **W3** `wit_C3_reverseThird_not_implies_smallDiv` | `false` | `true` | `hW3 = [0,1,0,1,5,4,5,4,7,6,7,6,11]`，`tailW3 = [1,2,1,2]`。大级同样在 B 上形成清晰三卖（`reverseThird = true`），但小级离开段力度 `11 - 6 = 5 > 3 = 7 - 4` 强于进入段，小级不满足背驰（`DivConfirmed = false`），故 `SmallDivTriggersBigTurn = false`。 |

## 五、D 项：既有 `.chanlun/definitions/` 裁定清点

检索基线提交 `d30836a667445adfa75ea4193db4a38af032f03f` 下的全部五份相关教义正本（`beichi.md`、`zoushi.md`、`qushi.md`、`level_recursion.md`、`zhongshu.md`），汇总其对「小转大」「块极值不在两端」「上层方向交替」的既有裁定与未裁边界（仅如实对照，不以旧 Rust/Python 塔教义直接代裁 `formal_math` 新框架）：

| 正本文件与位置 | 既有裁定或登记内容 | 涉及主题 | 与本票 A / B / C 项的对照关系 |
|---|---|---|---|
| `beichi.md:164-240`（#815 M-4 裁定） | 裁定「小转大」是缠师给转折二分类第二支起的俗称，非独立概念、不另立正本文件；线段层的「类小转大」归特征序列（`072:72`、`077:80`），走势层的「小转大」归中枢扩展（`049:54`）；明记 `053:38-42` 为界后非正文，并订正「缠师把小转大完全取消了」只覆盖线段层、未覆盖走势层。 | 小转大 | 与 C.1 四步核验完全一致；同时补充说明：旧教义把走势层小转大归入中枢扩展，而 `formal_math` 主干在 `Divergence.lean` 中另以 `SmallDivTriggersBigTurn` 形式化了 `044:24` 的必要条件（次级三类点），且与本级 `reverseThird` 互不蕴含（C.3）。 |
| `beichi.md:135-146`、`:286-307`（#814 D-2）、`:621,686-694` | 摘录 `044:22-30` 小背驰-大转折定理（必要非充分）；D-2 裁定次级别背驰确认必须保留 Extreme（创新高/新低）条件，撤除无 Extreme 降级通道；将「低级别背驰是高级别背驰的必要条件」标为 `[新缠论:选择]`。 | 小转大 / 背驰前提 | 与 C.3 见证 W3（不背驰但大级三卖）及主干 `SmallDivTriggersBigTurn` 仅作必要条件而不设充分条件的口径呼应。 |
| `zoushi.md:172-173`、`:243-261`、`:437-455` | v1 走势极值字段取 `max(center.gg)` / `min(center.dd)`（031 号谱系：波动极值）；#1 已结算问题记录「走势完成不蕴含本级别背驰（小转大机制），任一买卖点对应某级别背驰」；#1226 给出自同构性判别式。 | 小转大 / 块极值 | 未对单块极值不在首尾的 24 种几何分类立规；`max(center.gg)/min(center.dd)` 取整块包络极值与 #2296 裁定第 4 项（整块凸包）大方向一致，但未处理无中枢段或非中枢连接段极值与方向的关系。 |
| `qushi.md:74-175`（#815 M-1/M-2）、`:179-193`（#900 例外）、`:197-201`、`:280-310` | M-1/M-2 定死盘整=1中枢、趋势≥2外缘分离中枢；#804 ③ 例外（#900）登记单中枢 Compose 方向在缺多中枢比较时退回「首末子走势 `hi` 端点规则」；显式登记「盘整有无方向未裁」；P-3 记录小转大代码实测清单。 | 块方向 / 小转大 | 与 B.3 方向策略对照直接相关：旧 Rust 塔在单中枢盘整上退回首末端点方向（类似 M1b/M2b 净方向思路），而 `formal_math` 主干在 `BlockRule.coarsen` 中目前统一使用 `CoarseDirPolicy.firstSegment`（M0），导致 6 类逆向块与 `DirectedEndpoints` 冲突（A 项与 C.2）。 |
| `level_recursion.md:16-33,112-168`（#815 M-3）、`:278-292`（#827）、`:324-335` | M-3 裁定级别由递归定义；#827 区分纵向造级别与横向读级别；Move 完成判定采用 `settled` 标记以兼容无本级背驰的小转大完成。 | 级别递归 / 小转大 | 未对块长奇偶与上层段列方向交替、接缝单调建立不变量约束。 |
| `zhongshu.md:81-94`（Z-3）、`:210-233`（S-7）、`:250-252`（#1478 端点条款）、`:322-360`（S-3）、`:398-415`（Z-5）、`:540,551`、`:615-623`（§9.5 #804 例外） | Z-3 裁定方向交替是中枢构造必要条件，同时在 `:91` 与 `:540` 援引 `recursive_tower.rs:772` 自陈「上级方向交替均无保证」；§4.1 端点条款退场条件②显式标注「上级单元（端点不相连、方向交替无保证）」；S-3 裁定中枢破坏 ≡ 第三类买卖点；§9.5 登记「≥9 段升级奇数号子窗首单元与父 seed 反向」作 #804 例外（占配额 1/3）。 | 上层方向交替 / 端点不共端 / 块升级 | 直接对应 B 项全部核心发现：旧塔已观察到上级单元「端点不相连、方向交替无保证」却只留作观察注记与退场条件；本票 B 项首次在 Lean 内核里精确定位出两件事的分离成因：**不共端**源于非标准块凸包粗化（即使 3 段奇数块也破坏 `Joined`），**方向不交替**源于偶数长块在 `.firstSegment` 下的粗化，**强接缝断链**（`¬ SeamMonotone`）源于逆向块（5 段以上奇逆向与偶逆向），而**相邻凸包重叠**（`AdjOverlap`）则在全塔各层无条件保持。 |

## 六、每条定理的陈述原文

以下逐字摘录本次新增 3 个 Lean 模块全部 81 条公开 `theorem` 的精确签名（保留源码行号，不含证明体；所有 81 条均已列入 `ChanExplore/AuditAxioms.lean` 并经 `#print axioms` 核验）。

### 6.1 A 项模块：`ChanExplore/BlockExtremeClass.lean`

#### `card_allBlockClasses`（`BlockExtremeClass.lean:L163`）

```lean
theorem card_allBlockClasses : allBlockClasses.length = 192
```

#### `card_possibleClasses`（`BlockExtremeClass.lean:L167`）

```lean
theorem card_possibleClasses : (allBlockClasses.filter IsPossibleClass).length = 24
```

#### `card_impossibleClasses`（`BlockExtremeClass.lean:L171`）

```lean
theorem card_impossibleClasses :
    (allBlockClasses.filter (fun c => !IsPossibleClass c)).length = 168
```

#### `mem_allBlockClasses`（`BlockExtremeClass.lean:L176`）

```lean
theorem mem_allBlockClasses (c : BlockClass) : c ∈ allBlockClasses
```

#### `nodup_allBlockClasses`（`BlockExtremeClass.lean:L181`）

```lean
theorem nodup_allBlockClasses : allBlockClasses.Nodup
```

#### `classifyBlock_exhaustive_and_exclusive`（`BlockExtremeClass.lean:L185`）

```lean
theorem classifyBlock_exhaustive_and_exclusive (blk : List (Seg P)) (hne : blk ≠ []) :
    ∃! c : BlockClass, classifyBlock blk hne = c
```

#### `coarseDirPolicy_eq_firstSegment`（`BlockExtremeClass.lean:L190`）

```lean
theorem coarseDirPolicy_eq_firstSegment (pol : CoarseDirPolicy) : pol = .firstSegment
```

#### `coarsen_whole_eq_blockHull`（`BlockExtremeClass.lean:L194`）

```lean
theorem coarsen_whole_eq_blockHull (blk : List (Seg P)) (hne : blk ≠ []) (pol : CoarseDirPolicy) :
    ∃ s, BlockRule.coarsen blk 0 blk.length pol = some s ∧
      s.dir = (blk.head hne).dir ∧ s.range = blockHull blk hne
```

#### `coarseMatchesNet_iff_aligned`（`BlockExtremeClass.lean:L209`）

```lean
theorem coarseMatchesNet_iff_aligned (pol : CoarseDirPolicy) (blk : List (Seg P)) (hne : blk ≠ []) :
    coarseMatchesNet pol blk hne = true ↔ (classifyBlock blk hne).netRel = .aligned
```

#### `coarseCompatibleDirected_iff_ne_reversed`（`BlockExtremeClass.lean:L228`）

```lean
theorem coarseCompatibleDirected_iff_ne_reversed (pol : CoarseDirPolicy)
    (blk : List (Seg P)) (hne : blk ≠ []) :
    coarseCompatibleDirected pol blk hne = true ↔ (classifyBlock blk hne).netRel ≠ .reversed
```

#### `seg_mem_blockHull`（`BlockExtremeClass.lean:L272`）

```lean
theorem seg_mem_blockHull {blk : List (Seg P)} (hne : blk ≠ []) {s : Seg P} (hs : s ∈ blk) :
    (blockHull blk hne).lo ≤ s.range.lo ∧ s.range.hi ≤ (blockHull blk hne).hi
```

#### `alternating_dir_at`（`BlockExtremeClass.lean:L290`）

```lean
theorem alternating_dir_at {xs : List (Seg P)} (halt : Alternating xs)
    {k : Nat} (hk : k < xs.length) (h0 : 0 < xs.length) :
    xs[k].dir = if k % 2 = 0 then xs[0].dir else xs[0].dir.flip
```

#### `last_dir_of_alternating`（`BlockExtremeClass.lean:L308`）

```lean
theorem last_dir_of_alternating {blk : List (Seg P)} (hne : blk ≠ []) (halt : Alternating blk) :
    (blk.getLast hne).dir =
      if blk.length % 2 = 1 then (blk.head hne).dir else (blk.head hne).dir.flip
```

#### `start_lt_hi_of_head_up`（`BlockExtremeClass.lean:L323`）

```lean
theorem start_lt_hi_of_head_up {blk : List (Seg P)} (hne : blk ≠ [])
    (hstr : StrictSegs blk) (hup : (blk.head hne).dir = .up) :
    blockStart blk hne < (blockHull blk hne).hi
```

#### `lo_lt_start_of_head_down`（`BlockExtremeClass.lean:L332`）

```lean
theorem lo_lt_start_of_head_down {blk : List (Seg P)} (hne : blk ≠ [])
    (hstr : StrictSegs blk) (hdn : (blk.head hne).dir = .down) :
    (blockHull blk hne).lo < blockStart blk hne
```

#### `lo_lt_end_of_last_up`（`BlockExtremeClass.lean:L341`）

```lean
theorem lo_lt_end_of_last_up {blk : List (Seg P)} (hne : blk ≠ [])
    (hstr : StrictSegs blk) (hup : (blk.getLast hne).dir = .up) :
    (blockHull blk hne).lo < blockEnd blk hne
```

#### `end_lt_hi_of_last_down`（`BlockExtremeClass.lean:L350`）

```lean
theorem end_lt_hi_of_last_down {blk : List (Seg P)} (hne : blk ≠ [])
    (hstr : StrictSegs blk) (hdn : (blk.getLast hne).dir = .down) :
    blockEnd blk hne < (blockHull blk hne).hi
```

#### `start_end_in_blockHull`（`BlockExtremeClass.lean:L359`）

```lean
theorem start_end_in_blockHull {blk : List (Seg P)} (hne : blk ≠ []) :
    (blockHull blk hne).lo ≤ blockStart blk hne ∧ blockStart blk hne ≤ (blockHull blk hne).hi ∧
    (blockHull blk hne).lo ≤ blockEnd blk hne ∧ blockEnd blk hne ≤ (blockHull blk hne).hi
```

#### `validBaseBlock_classify_possible`（`BlockExtremeClass.lean:L373`）

```lean
theorem validBaseBlock_classify_possible {blk : List (Seg P)} (hv : ValidBaseBlock blk) :
    IsPossibleClass (classifyBlock blk (by intro h; have := hv.len_ge; simp [h] at this)) = true
```

#### `validBaseBlock_impossible_of_not_possible`（`BlockExtremeClass.lean:L533`）

```lean
theorem validBaseBlock_impossible_of_not_possible {c : BlockClass} (himp : IsPossibleClass c = false)
    {blk : List (Seg P)} (hv : ValidBaseBlock blk) :
    classifyBlock blk (by intro h; have := hv.len_ge; simp [h] at this) ≠ c
```

#### `odd_never_bothEnds`（`BlockExtremeClass.lean:L542`）

```lean
theorem odd_never_bothEnds {blk : List (Seg P)} (hv : ValidBaseBlock blk)
    (hodd : blk.length % 2 = 1) :
    let hne : blk ≠ []
```

#### `length_three_seeded_not_reversed`（`BlockExtremeClass.lean:L556`）

```lean
theorem length_three_seeded_not_reversed {blk : List (Seg P)} (hv : ValidBaseBlock blk)
    (hlen3 : blk.length = 3) :
    (classifyBlock blk (by intro h; simp [h] at hlen3)).netRel ≠ .reversed
```

#### `sameLevel0_block_reachable_subset`（`BlockExtremeClass.lean:L619`）

```lean
theorem sameLevel0_block_reachable_subset {sub : BlockRule.{0}} {xs : List (Seg P)}
    (halt : Alternating xs) (hjoin : Joined xs) (hstr : StrictSegs xs)
    {past : List Nat} {i j : Nat}
    (hrank : ((sameLevelRule 0 sub).rank 0 xs past i j).isSome = true)
    (hj_le : j ≤ xs.length) :
    let blk
```

#### `validBaseBlock_of_bool`（`BlockExtremeClass.lean:L738`）

```lean
theorem validBaseBlock_of_bool {blk : List (Seg Int)} (hb : validBaseBlockBool blk = true) :
    ValidBaseBlock blk
```

#### `canonical_tower_of_check`（`BlockExtremeClass.lean:L822`）

```lean
theorem canonical_tower_of_check {r : BlockRule.{0}} {ps : List Int} {stop : Nat} {target : BlockClass}
    (hchk : checkSingleBlockCanonical r ps stop target = true) :
    ∃ (base : Zigzag Int) (t : LevelTower r .firstSegment base.val),
      base.val.items = polyI ps ∧
      t.cuts = [[0, stop]] ∧
      ValidDecomp t = true ∧
      IsLocalCanonical t = true ∧
      ∃ (hv : ValidBaseBlock (base.val.items.extract 0 stop)),
        classifyBlock (base.val.items.extract 0 stop)
          (by intro h; have := hv.len_ge; simp [h] at this) = target
```

#### `shared24_covers_all_possible`（`BlockExtremeClass.lean:L974`）

```lean
theorem shared24_covers_all_possible :
    (allBlockClasses.filter IsPossibleClass).all
      (fun c => shared24Specs.any (fun e => e.1 == c)) = true ∧
    shared24Specs.length = 24
```

#### `carryNine_reaches_all_24_check`（`BlockExtremeClass.lean:L981`）

```lean
theorem carryNine_reaches_all_24_check :
    shared24Specs.all (fun e => checkSingleBlockCanonical rCarryNine e.2.1 e.2.2 e.1) = true
```

#### `noCap_reaches_all_24_check`（`BlockExtremeClass.lean:L986`）

```lean
theorem noCap_reaches_all_24_check :
    shared24Specs.all (fun e => checkSingleBlockCanonical rNoCap e.2.1 e.2.2 e.1) = true
```

#### `carryNine_reaches_all_24`（`BlockExtremeClass.lean:L991`）

```lean
theorem carryNine_reaches_all_24 (c : BlockClass) (hc : IsPossibleClass c = true) :
    ∃ (base : Zigzag Int) (t : LevelTower rCarryNine .firstSegment base.val) (stop : Nat),
      t.cuts = [[0, stop]] ∧ ValidDecomp t = true ∧ IsLocalCanonical t = true ∧
      ∃ (hv : ValidBaseBlock (base.val.items.extract 0 stop)),
        classifyBlock (base.val.items.extract 0 stop)
          (by intro h; have := hv.len_ge; simp [h] at this) = c
```

#### `noCap_reaches_all_24`（`BlockExtremeClass.lean:L1008`）

```lean
theorem noCap_reaches_all_24 (c : BlockClass) (hc : IsPossibleClass c = true) :
    ∃ (base : Zigzag Int) (t : LevelTower rNoCap .firstSegment base.val) (stop : Nat),
      t.cuts = [[0, stop]] ∧ ValidDecomp t = true ∧ IsLocalCanonical t = true ∧
      ∃ (hv : ValidBaseBlock (base.val.items.extract 0 stop)),
        classifyBlock (base.val.items.extract 0 stop)
          (by intro h; have := hv.len_ge; simp [h] at this) = c
```

#### `sl0_covers_all_10_odd_nonreversed`（`BlockExtremeClass.lean:L1025`）

```lean
theorem sl0_covers_all_10_odd_nonreversed :
    (allBlockClasses.filter (fun c => IsPossibleClass c && (c.parity == .odd) && (c.netRel != .reversed))).all
      (fun c => sl0_10Specs.any (fun e => e.1 == c)) = true ∧
    sl0_10Specs.length = 10
```

#### `sameLevel0_reaches_all_10_check`（`BlockExtremeClass.lean:L1032`）

```lean
theorem sameLevel0_reaches_all_10_check :
    sl0_10Specs.all (fun e => checkSingleBlockCanonical rSameLevel0 e.2.1 e.2.2 e.1) = true
```

#### `sameLevel0_reaches_all_10`（`BlockExtremeClass.lean:L1037`）

```lean
theorem sameLevel0_reaches_all_10 (c : BlockClass)
    (hc : IsPossibleClass c = true) (hodd : c.parity = .odd) (hnrev : c.netRel ≠ .reversed) :
    ∃ (base : Zigzag Int) (t : LevelTower rSameLevel0 .firstSegment base.val),
      t.cuts = [[0, 3]] ∧ ValidDecomp t = true ∧ IsLocalCanonical t = true ∧
      ∃ (hv : ValidBaseBlock (base.val.items.extract 0 3)),
        classifyBlock (base.val.items.extract 0 3)
          (by intro h; have := hv.len_ge; simp [h] at this) = c
```

#### `degenerate_flat_block_outside_24`（`BlockExtremeClass.lean:L1064`）

```lean
theorem degenerate_flat_block_outside_24 :
    Alternating degenerateFlatBlock ∧ Joined degenerateFlatBlock ∧ HasSeed degenerateFlatBlock ∧
    classifyBlock degenerateFlatBlock (by decide) = ⟨.odd, .up, .bothEnds, .bothEnds, .flat⟩ ∧
    IsPossibleClass (classifyBlock degenerateFlatBlock (by decide)) = false
```

### 6.2 B 项模块：`ChanExplore/UpperStageShape.lean`

#### `seamMonotone_of_joined`（`UpperStageShape.lean:L76`）

```lean
theorem seamMonotone_of_joined {ys : List (Seg P)} (hj : Joined ys) : SeamMonotone ys
```

#### `adjOverlap_of_seamMonotone`（`UpperStageShape.lean:L110`）

```lean
theorem adjOverlap_of_seamMonotone {ys : List (Seg P)} (hsm : SeamMonotone ys) : AdjOverlap ys
```

#### `pairwiseSeam_of_adjOverlap`（`UpperStageShape.lean:L121`）

```lean
theorem pairwiseSeam_of_adjOverlap {ys : List (Seg P)} (hov : AdjOverlap ys) : PairwiseSeam ys
```

#### `adjOverlap_of_joined`（`UpperStageShape.lean:L131`）

```lean
theorem adjOverlap_of_joined {xs : List (Seg P)} (hj : Joined xs) : AdjOverlap xs
```

#### `cutRow_upper_dir_and_contains`（`UpperStageShape.lean:L145`）

```lean
theorem cutRow_upper_dir_and_contains {xs : List (Seg P)} {m : Nat} (r : CutRow xs m) (i : Fin m) :
    (r.upper i).dir = (r.first i).dir ∧
    (r.upper i).range.lo ≤ (r.first i).range.lo ∧ (r.first i).range.hi ≤ (r.upper i).range.hi ∧
    (r.upper i).range.lo ≤ (r.last i).range.lo ∧ (r.last i).range.hi ≤ (r.upper i).range.hi
```

#### `coarsen_alternating_iff_oddNonfinal`（`UpperStageShape.lean:L184`）

```lean
theorem coarsen_alternating_iff_oddNonfinal {xs : List (Seg P)} {m : Nat}
    (r : CutRow xs m) (halt : Alternating xs) :
    Alternating r.items ↔ OddNonfinal r
```

#### `allOdd_implies_alternating_of_alt`（`UpperStageShape.lean:L242`）

```lean
theorem allOdd_implies_alternating_of_alt {xs : List (Seg P)} {m : Nat}
    (r : CutRow xs m) (halt : Alternating xs) (hodd : AllOdd r) :
    Alternating r.items
```

#### `coarsen_preserves_adjOverlap`（`UpperStageShape.lean:L248`）

```lean
theorem coarsen_preserves_adjOverlap {xs : List (Seg P)} {m : Nat}
    (r : CutRow xs m) (hov : AdjOverlap xs) :
    AdjOverlap r.items ∧ PairwiseSeam r.items
```

#### `coarsen_adjOverlap_of_joined`（`UpperStageShape.lean:L284`）

```lean
theorem coarsen_adjOverlap_of_joined {xs : List (Seg P)} {m : Nat}
    (r : CutRow xs m) (hj : Joined xs) :
    AdjOverlap r.items ∧ PairwiseSeam r.items
```

#### `coarsen_seamMonotone_of_noReversed`（`UpperStageShape.lean:L290`）

```lean
theorem coarsen_seamMonotone_of_noReversed {xs : List (Seg P)} {m : Nat}
    (r : CutRow xs m) (hj : Joined xs) (hnrev : NoReversed r) :
    SeamMonotone r.items
```

#### `coarsen_joined_of_hullAtEnds`（`UpperStageShape.lean:L345`）

```lean
theorem coarsen_joined_of_hullAtEnds {xs : List (Seg P)} {m : Nat}
    (r : CutRow xs m) (hj : Joined xs) (hhe : HullAtEnds r) :
    Joined r.items
```

#### `coarsen_seamMonotone_of_le_two`（`UpperStageShape.lean:L374`）

```lean
theorem coarsen_seamMonotone_of_le_two {xs : List (Seg P)} {m : Nat}
    (r : CutRow xs m) (hj : Joined xs) (hm : m ≤ 2) :
    SeamMonotone r.items
```

#### `not_seamMonotone_of_mid_down_jump`（`UpperStageShape.lean:L428`）

```lean
theorem not_seamMonotone_of_mid_down_jump {ys : List (Seg P)} {s0 s1 s2 : Seg P}
    (h0 : ys[0]? = some s0) (h1 : ys[1]? = some s1) (h2 : ys[2]? = some s2)
    (hd : s1.dir = .down) (hgap : s0.range.hi < s2.range.lo) :
    ¬ SeamMonotone ys
```

#### `not_seamMonotone_of_mid_up_drop`（`UpperStageShape.lean:L443`）

```lean
theorem not_seamMonotone_of_mid_up_drop {ys : List (Seg P)} {s0 s1 s2 : Seg P}
    (h0 : ys[0]? = some s0) (h1 : ys[1]? = some s1) (h2 : ys[2]? = some s2)
    (hd : s1.dir = .up) (hgap : s2.range.hi < s0.range.lo) :
    ¬ SeamMonotone ys
```

#### `wit_B1_odd_joined_canonical`（`UpperStageShape.lean:L515`）

```lean
theorem wit_B1_odd_joined_canonical :
    ValidDecomp tower_B1_odd_joined = true ∧
    IsLocalCanonical tower_B1_odd_joined = true ∧
    tower_B1_odd_joined.cuts = [[0, 3, 6]]
```

#### `wit_B1_odd_joined_props`（`UpperStageShape.lean:L521`）

```lean
theorem wit_B1_odd_joined_props :
    ∃ ys, level1Of tower_B1_odd_joined = some ys ∧
      Alternating ys ∧ SeamMonotone ys ∧ Joined ys
```

#### `wit_B1_odd_not_joined_canonical`（`UpperStageShape.lean:L551`）

```lean
theorem wit_B1_odd_not_joined_canonical :
    ValidDecomp tower_B1_odd_not_joined = true ∧
    IsLocalCanonical tower_B1_odd_not_joined = true ∧
    tower_B1_odd_not_joined.cuts = [[0, 3, 6]]
```

#### `wit_B1_odd_not_joined_props`（`UpperStageShape.lean:L557`）

```lean
theorem wit_B1_odd_not_joined_props :
    ∃ ys, level1Of tower_B1_odd_not_joined = some ys ∧
      Alternating ys ∧ AdjOverlap ys ∧ PairwiseSeam ys ∧ ¬ Joined ys
```

#### `wit_B1_odd_break_sm_NC_canonical`（`UpperStageShape.lean:L590`）

```lean
theorem wit_B1_odd_break_sm_NC_canonical :
    ValidDecomp tower_B1_odd_break_sm_NC = true ∧
    IsLocalCanonical tower_B1_odd_break_sm_NC = true ∧
    tower_B1_odd_break_sm_NC.cuts = [[0, 5, 10, 15]]
```

#### `wit_B1_odd_break_sm_NC_props`（`UpperStageShape.lean:L596`）

```lean
theorem wit_B1_odd_break_sm_NC_props :
    ∃ ys, level1Of tower_B1_odd_break_sm_NC = some ys ∧
      Alternating ys ∧ AdjOverlap ys ∧ PairwiseSeam ys ∧ ¬ SeamMonotone ys ∧ ¬ Joined ys
```

#### `wit_B1_odd_break_sm_C9_canonical`（`UpperStageShape.lean:L634`）

```lean
theorem wit_B1_odd_break_sm_C9_canonical :
    ValidDecomp tower_B1_odd_break_sm_C9 = true ∧
    IsLocalCanonical tower_B1_odd_break_sm_C9 = true ∧
    tower_B1_odd_break_sm_C9.cuts = [[0, 3, 12, 15]]
```

#### `wit_B1_odd_break_sm_C9_props`（`UpperStageShape.lean:L640`）

```lean
theorem wit_B1_odd_break_sm_C9_props :
    ∃ ys, level1Of tower_B1_odd_break_sm_C9 = some ys ∧
      Alternating ys ∧ AdjOverlap ys ∧ PairwiseSeam ys ∧ ¬ SeamMonotone ys ∧ ¬ Joined ys
```

#### `wit_B1_depth1_allOdd_breaks_d2_alt`（`UpperStageShape.lean:L682`）

```lean
theorem wit_B1_depth1_allOdd_breaks_d2_alt :
    ValidDecomp tower_B1_depth1_allOdd_breaks_d2_alt = true ∧
    IsLocalCanonical tower_B1_depth1_allOdd_breaks_d2_alt = true ∧
    ∃ top, (tower_B1_depth1_allOdd_breaks_d2_alt.stages?.map Prod.snd) = some top ∧
      top.items.length = 2 ∧ ¬ Alternating top.items
```

#### `even_seeded_min_lengths`（`UpperStageShape.lean:L706`）

```lean
theorem even_seeded_min_lengths {P : Type _} [LinearOrder P] {xs : List (Seg P)} {m : Nat}
    (r : CutRow xs m) {i : Nat} (hi : i + 1 < m)
    (heven : 4 ≤ r.cut (i + 1) - r.cut i) :
    5 ≤ xs.length ∧ (3 ≤ r.cut (i + 2) - r.cut (i + 1) → 7 ≤ xs.length)
```

#### `wit_B2_min5_props`（`UpperStageShape.lean:L736`）

```lean
theorem wit_B2_min5_props :
    xs_B2_min5.length = 5 ∧ Alternating xs_B2_min5 ∧ Joined xs_B2_min5 ∧
    ¬ Alternating row_B2_min5.items ∧ ¬ Joined row_B2_min5.items
```

#### `wit_B2_alt_C9_props`（`UpperStageShape.lean:L772`）

```lean
theorem wit_B2_alt_C9_props :
    base_B2_alt_C9.val.items.length = 8 ∧
    ValidDecomp tower_B2_alt_C9 = true ∧
    IsLocalCanonical tower_B2_alt_C9 = true ∧
    ∃ ys, level1Of tower_B2_alt_C9 = some ys ∧ ¬ Alternating ys ∧ ¬ Joined ys
```

#### `wit_B2_alt_NC_props`（`UpperStageShape.lean:L794`）

```lean
theorem wit_B2_alt_NC_props :
    base_B2_alt_NC.val.items.length = 9 ∧
    ValidDecomp tower_B2_alt_NC = true ∧
    IsLocalCanonical tower_B2_alt_NC = true ∧
    ∃ ys, level1Of tower_B2_alt_NC = some ys ∧ ¬ Alternating ys ∧ ¬ Joined ys
```

#### `wit_B2_worst_C9_props`（`UpperStageShape.lean:L816`）

```lean
theorem wit_B2_worst_C9_props :
    base_B2_worst_C9.val.items.length = 11 ∧
    ValidDecomp tower_B2_worst_C9 = true ∧
    IsLocalCanonical tower_B2_worst_C9 = true ∧
    ∃ ys, level1Of tower_B2_worst_C9 = some ys ∧
      ¬ Alternating ys ∧ ¬ SeamMonotone ys ∧ ¬ Joined ys ∧ AdjOverlap ys
```

#### `wit_B2_worst_NC_props`（`UpperStageShape.lean:L846`）

```lean
theorem wit_B2_worst_NC_props :
    base_B2_worst_NC.val.items.length = 15 ∧
    ValidDecomp tower_B2_worst_NC = true ∧
    IsLocalCanonical tower_B2_worst_NC = true ∧
    ∃ ys, level1Of tower_B2_worst_NC = some ys ∧
      ¬ Alternating ys ∧ ¬ SeamMonotone ys ∧ ¬ Joined ys ∧ AdjOverlap ys
```

#### `m1a_joined_and_seam_of_noReversed`（`UpperStageShape.lean:L984`）

```lean
theorem m1a_joined_and_seam_of_noReversed {xs : List (Seg P)} {m : Nat}
    (r : CutRow xs m) (hj : Joined xs) (hnrev : NoReversed r) :
    Joined (rowM1a r) ∧ SeamMonotone (rowM1a r)
```

#### `m1b_always_joined_and_seamMonotone`（`UpperStageShape.lean:L1020`）

```lean
theorem m1b_always_joined_and_seamMonotone {xs : List (Seg P)} {m : Nat}
    (r : CutRow xs m) (hj : Joined xs) :
    Joined (rowM1b r) ∧ SeamMonotone (rowM1b r) ∧ AdjOverlap (rowM1b r) ∧ PairwiseSeam (rowM1b r)
```

#### `m2a_always_actualJoined_and_alt_iff`（`UpperStageShape.lean:L1064`）

```lean
theorem m2a_always_actualJoined_and_alt_iff {xs : List (Seg P)} {m : Nat}
    (r : CutRow xs m) (halt : Alternating xs) (hj : Joined xs) :
    RichActualJoined (rowM2a r) ∧ (RichAlternating (rowM2a r) ↔ OddNonfinal r)
```

#### `m2b_always_actualJoined_and_directed`（`UpperStageShape.lean:L1117`）

```lean
theorem m2b_always_actualJoined_and_directed {xs : List (Seg P)} {m : Nat}
    (r : CutRow xs m) (hj : Joined xs) :
    RichActualJoined (rowM2b r) ∧ RichDirected (rowM2b r)
```

#### `wit_M1_loses_hull`（`UpperStageShape.lean:L1151`）

```lean
theorem wit_M1_loses_hull :
    let blk
```

#### `wit_M1b_M2b_break_alt_even_allOdd`（`UpperStageShape.lean:L1179`）

```lean
theorem wit_M1b_M2b_break_alt_even_allOdd :
    AllOdd row_B3_allOdd_netDir ∧
    ¬ Alternating (rowM1b row_B3_allOdd_netDir) ∧
    ¬ RichAlternating (rowM2b row_B3_allOdd_netDir)
```

#### `wit_M2a_breaks_directed_and_M1a_breaks_joined`（`UpperStageShape.lean:L1211`）

```lean
theorem wit_M2a_breaks_directed_and_M1a_breaks_joined :
    AllOdd row_B3_allOdd_netDir ∧
    ¬ RichDirected (rowM2a row_B3_allOdd_netDir) ∧
    ¬ Joined (rowM1a row_B3_allOdd_netDir)
```

### 6.3 C 项模块：`ChanExplore/SmallToLargeRel.lean`

#### `reversed_block_disjoint_divFrame`（`SmallToLargeRel.lean:L22`）

```lean
theorem reversed_block_disjoint_divFrame
    {rule : BlockRule.{0}} {depth : Nat} {h : List ℚ}
    (f : DivFrame rule depth h) (i : Fin f.stage.steps.length)
    {blk : List (Seg ℚ)} (hv : ValidBaseBlock blk) (pol : CoarseDirPolicy)
    (hstep : StepFromCoarsenedBlock f i blk (by intro he; have
```

#### `reversed_block_disjoint_smallDiv`（`SmallToLargeRel.lean:L49`）

```lean
theorem reversed_block_disjoint_smallDiv
    {rule : BlockRule.{0}} {analyse : DivAnalysis rule}
    {small big since turn : Nat} {h tail : List ℚ} {side : Dir}
    {spec : ForceSpec} {mode : ForceCompareMode}
    (hsd : SmallDivTriggersBigTurn rule analyse small big since turn h tail side spec mode = true) :
    ∃ g sub,
      analyse big (h ++ tail) = some g ∧
      analyse (big - 1) (h ++ tail) = some sub ∧
      (∀ (i : Fin g.stage.steps.length) (blk : List (Seg ℚ)) (hv : ValidBaseBlock blk) (pol : CoarseDirPolicy),
        StepFromCoarsenedBlock g i blk (by intro he; have
```

#### `smallDiv_false_at_big_zero`（`SmallToLargeRel.lean:L82`）

```lean
theorem smallDiv_false_at_big_zero
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (small since turn : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode) :
    SmallDivTriggersBigTurn rule analyse small 0 since turn h tail side spec mode = false
```

#### `smallDiv_and_reverseThird_false_of_empty_tail`（`SmallToLargeRel.lean:L90`）

```lean
theorem smallDiv_and_reverseThird_false_of_empty_tail
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (small big since turn : Nat) (h : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode) :
    SmallDivTriggersBigTurn rule analyse small big since turn h [] side spec mode = false ∧
    trendEndClassify rule analyse big since h [] side spec mode .reverseThird = false
```

#### `wit_C3_smallDiv_not_implies_reverseThird`（`SmallToLargeRel.lean:L409`）

```lean
theorem wit_C3_smallDiv_not_implies_reverseThird :
    SmallDivTriggersBigTurn anySeededRule analyseW1 0 1 0 12 hW1 tailW1 .up specW1 .strict = true ∧
    trendEndClassify anySeededRule analyseW1 1 0 hW1 tailW1 .up specW1 .strict .reverseThird = false ∧
    (analyseW1 1 hW1).isSome = true ∧ (analyseW1 1 fullW1).isSome = true ∧
    (analyseW1 0 hW1).isSome = true ∧ (analyseW1 0 fullW1).isSome = true
```

#### `wit_C3_smallDiv_and_reverseThird_both_true`（`SmallToLargeRel.lean:L581`）

```lean
theorem wit_C3_smallDiv_and_reverseThird_both_true :
    SmallDivTriggersBigTurn anySeededRule analyseW3 0 1 0 13 hW3 tailW3 .up specW1 .strict = true ∧
    trendEndClassify anySeededRule analyseW3 1 0 hW3 tailW3 .up specW1 .strict .reverseThird = true
```

#### `wit_C3_reverseThird_not_implies_smallDiv`（`SmallToLargeRel.lean:L604`）

```lean
theorem wit_C3_reverseThird_not_implies_smallDiv :
    trendEndClassify anySeededRule analyseW2 1 0 hW3 tailW3 .up specW1 .strict .reverseThird = true ∧
    (∀ small turn, SmallDivTriggersBigTurn anySeededRule analyseW2 small 1 0 turn hW3 tailW3 .up specW1 .strict = false) ∧
    (analyseW2 0 hW3).isSome = true ∧ (analyseW2 0 fullW3).isSome = true
```

#### `nonreversed_18_cooccurs_smallDiv_by_append`（`SmallToLargeRel.lean:L1107`）

```lean
theorem nonreversed_18_cooccurs_smallDiv_by_append
    (ps : List Int) (stop : Nat) (target : BlockClass)
    (hspec : validBaseBlockBool ((polyI ps).extract 0 stop) = true ∧
      classifyPoly? (ps.take (stop + 1)) = some target ∧
      target.netRel ≠ .reversed ∧
      ps.length ≥ stop + 1 ∧ stop ≥ 3) :
    let pBlock
```

#### `nonreversed18_specs_valid`（`SmallToLargeRel.lean:L1535`）

```lean
theorem nonreversed18_specs_valid :
    nonreversed18Specs.length = 18 ∧
    (allBlockClasses.filter (fun c => IsPossibleClass c && (c.netRel != .reversed))).all
      (fun c => nonreversed18Specs.any (fun e => e.1 == c)) = true ∧
    nonreversed18Specs.all (fun e =>
      validBaseBlockBool ((polyI e.2.1).extract 0 e.2.2) &&
      (classifyPoly? (e.2.1.take (e.2.2 + 1)) == some e.1) &&
      (e.1.netRel != .reversed) &&
      decide (e.2.1.length ≥ e.2.2 + 1) && decide (e.2.2 ≥ 3)) = true
```

#### `all_18_nonreversed_intersect_smallDiv`（`SmallToLargeRel.lean:L1547`）

```lean
theorem all_18_nonreversed_intersect_smallDiv (c : BlockClass)
    (hc : IsPossibleClass c = true) (hnrev : c.netRel ≠ .reversed) :
    (∃ (analyse : DivAnalysis anySeededRule) (h tail : List ℚ)
       (g : DivFrame anySeededRule 1 (h ++ tail)) (idx : Fin g.stage.steps.length)
       (blkQ : List (Seg ℚ)) (hvQ : ValidBaseBlock blkQ),
       SmallDivTriggersBigTurn anySeededRule analyse 0 1 0 12 h tail .up specW1 .strict = true ∧
       analyse 1 (h ++ tail) = some g ∧
       classifyBlock blkQ (by intro he; have
```

#### `wit_C2_smallDiv_all_standard_endpoints`（`SmallToLargeRel.lean:L1578`）

```lean
theorem wit_C2_smallDiv_all_standard_endpoints :
    SmallDivTriggersBigTurn anySeededRule analyseW1 0 1 0 12 hW1 tailW1 .up specW1 .strict = true ∧
    (∀ i : Fin frame1_fullW1.stage.steps.length,
      let s
```


## 七、没做完或证不出的

本节照实列出本次研究的能力边界、未涵盖的推广情形与后续可选深化方向，不弱化或掩盖任何未证命题：

1. **第 2 层及以上塔深的全规则穷尽分类未做**：A 项 24 类可达性穷尽（`carryNineRule default` 24/24、`noCapRule` 24/24、`sameLevelRule 0` 10/24）严格限定在第 0 层（交替共端严格底层段列）。在 B.1 中已用 `wit_B1_depth1_allOdd_breaks_d2_alt` 证得第 1 层全奇数块在第 2 层仍可破方向交替，但未对第 1 层、第 2 层所有组合规则的块类可达集合做二次穷尽枚举。
2. **`noCapRule` 最坏三破见证（`wit_B2_worst_NC_props`，15 段）未证长度全局最小**：B.2 中默认九段的 11 段三破见证（`[3,4,3]` + 1 段尾）已由理论块长下界（3 块、含 1 偶中块、外加 1 段完成尾）锁死为最小；无上限规则 15 段见证（`[5,4,5]` + 1 段尾）已证为合法规范塔且三性质全破，但是否存在 13 段或 14 段（例如 `[4,4,4]` + 1 段尾）的更短 `noCapRule` 规范塔三破见证尚未穷举验证。
3. **C.2 / C.3 的 `DivFrame` 见证使用通用成核规则 `anySeededRule`，未端到端穿通具体两条生产规则的两层 `LevelTower`**：`SmallToLargeRel.lean` 中的 W1 / W2 / W3 与全部 18 类非逆向块相交定理都在合法 `DivFrame anySeededRule`（满足 `StageLedger` 全部字段与 `observed` 价格绑定）上给出完全核验的内核见证，这已严格证明主干谓词 `SmallDivTriggersBigTurn` 与 `trendEndClassify ... .reverseThird` 在主干定义域上的逻辑关系（互斥、相交、互不蕴含）。但若要求同一条底层价格序列同时通过 `carryNineRule default` 或 `noCapRule` 的规范塔自动生成第 0 层与第 1 层 `DivFrame` 且同时触发 `SmallDivTriggersBigTurn`，仍需额外的 `LevelTower → DivAnalysis` 桥接构造（主干 `Divergence.lean` 自身未提供此桥接器），本次未另造该桥接器。
4. **C.1 之外的答疑全量统计未做**：C.1 严格按四步核验核实了全部相关正文段落及提示起点的两处界后答疑（`105:452`、`106:186`），确认全部 109 篇博文正文中「块极值不在两端」与「小转大」零共现；但未对全部 109 篇课后数千条读者回复/答疑区逐条做人工语义标注（答疑区在权威链中本身不作定义依据）。
5. **非严格退化段（`Bar.lo = Bar.hi` 平段）仅作单反例界定**：`degenerate_flat_block_outside_24` 证得放宽 `StrictSegs` 会立刻溢出 24 类之外，未对允许平段的宽版本重新划分 192 类的可行子集。

## 八、产物清单与 sha256、既有文件摘要对比、公理日志与构建日志位置、镜像提交 SHA

### 8.1 新增与审计产物清单及 SHA-256

| 文件（相对 `/Volumes/AgentStorage/fm/tmp/fm-pre-2479-extreme/`） | 字节数 | SHA-256 |
|---|---:|---|
| `NEW4/ChanExplore/BlockExtremeClass.lean` | 55712 | `1976b42ebc88db3c6e1a452a2bc401664904ea54d7054b590e252e553138d4cf` |
| `NEW4/ChanExplore/UpperStageShape.lean` | 63774 | `65c0ccd37e7103bd24329cc2ef6bc23aff4bb642f19df6afabdb86ea8b798e42` |
| `NEW4/ChanExplore/SmallToLargeRel.lean` | 84435 | `05b190558e51be6d0e6ab2fb39d559e746ce603d9ed96ada52931261deb3a4e1` |
| `NEW4/ChanExplore/AuditAxioms.lean` | 5577 | `84cbc3be0dbf77a6f713276705cedd214df38c44a9c9e09023fe382fc65e764c` |
| `lean.sh` | 492 | `2e294414771059d983bf7732367ce0f56160e4d983ed72e4c88ec0f8b8896b80` |
| `BUILD.log` | 291 | `26ee38f1d5b6859653ab42ac3144c645fbb5c8fef576eb8e3cbeec32dc8a486e` |
| `AXIOMS.log` | 8425 | `e9562b728d68c940b6b86bf8cd826a5a839fbedffb52dc1e3c4504ca6e22f535` |
| `baseline-before.sha256` | 3522 | `ad89701ffe5a043299c47a90a763c8f541643cdd37e69908c43a716bedde3ce7` |
| `baseline-after.sha256` | 3522 | `ad89701ffe5a043299c47a90a763c8f541643cdd37e69908c43a716bedde3ce7` |
| `BASELINE_DIFF.log` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |

注：`REPORT.md` 自身不包含自身哈希，其最终内容与字节以镜像提交为准；所有中间临时脚本与只读对照快照（`tmp_work/`）已于同步前清除。

### 8.2 既有文件前后摘要对比

- 对比范围：`NEW4/Chan/` 与 `NEW4/ChanTest/` 全部 37 个既有 `.lean` 文件（开工时已用 `git hash-object` 与固定提交 `d30836a667445adfa75ea4193db4a38af032f03f` 逐一核对，`matched=37, mismatches=0`）。
- 操作前清单：`baseline-before.sha256`（SHA-256：`ad89701ffe5a043299c47a90a763c8f541643cdd37e69908c43a716bedde3ce7`）
- 操作后清单：`baseline-after.sha256`（SHA-256：`ad89701ffe5a043299c47a90a763c8f541643cdd37e69908c43a716bedde3ce7`）
- `diff -u` 结果：`BASELINE_DIFF.log` 精确为 **0 字节**（全部 37 个既有文件零改动）。
- 禁用符号核验：`NEW4/ChanExplore/*.lean` 全文扫描 `sorry`、`native_decide`、`axiom `、`unsafe `、`implemented_by`、`@[extern` 全部 **0 命中**。

### 8.3 构建日志与公理审计日志位置

- 构建日志：`/Volumes/AgentStorage/fm/tmp/fm-pre-2479-extreme/BUILD.log`（三个新增模块全部使用 Lean 4.36.0 `--threads=2 -D warningAsError=true` 从零构建，`EXIT=0`，零警告）。
- 公理审计日志：`/Volumes/AgentStorage/fm/tmp/fm-pre-2479-extreme/AXIOMS.log`（`ChanExplore/AuditAxioms.lean` 对三个模块全部 81 条公开定理逐条执行 `#print axioms`，全部仅依赖标准公理 `propext`、`Classical.choice`、`Quot.sound` 或无公理；零 `sorryAx`、零 `Lean.ofReduceBool`、零 `Lean.trustCompiler`）。

### 8.4 镜像同步

- 同步命令：`/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "2479-extreme"`
- 同步输出记录与最终镜像提交 SHA 见同目录 `MIRROR.log` 以及最终交付回复。
