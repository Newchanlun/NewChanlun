# FM-块极值与小转大归类前置研究报告（Issue #2479）

- 基线提交：`d30836a667445adfa75ea4193db4a38af032f03f`（全部 37 个既有 `Chan/` 与 `ChanTest/` 文件与主干逐字节一致）
- 工作目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2479-extreme/`
- 已裁前提（不重开）：#2296 语义裁定第 4 项（上一级把块当段时取整块凸包；不设「块极值必在两端」的公理；`053:18` 后半段不推广到任意基底或任意层）。
- 进度标记：A 项（`ChanExplore/BlockExtremeClass.lean`）与 B 项（`ChanExplore/UpperStageShape.lean`）已完成并经 Lean 4.36.0 零警告内核验证；C、D 项随后续步骤追加。

## 一、结论汇总

（待 B、C、D 项完成后补齐总表；A 项核心结论已定稿如下。）

1. **A 项（块的完全分类）**：在交替共端、严格非退化（无 `lo = hi` 平段）、含成核窗（段数不少于 3）的底层块上，按「段数奇偶（2）× 首段方向（2）× 整块最高点位置（4：首端、尾端、内部、首尾并列）× 整块最低点位置（4）× 首段方向与首尾净方向关系（3：同向 `aligned`、平端 `flat`、逆向 `reversed`）」共计 **192** 种理论组合（`card_allBlockClasses`）。其中 **24** 种可行（`card_possibleClasses`），**168** 种由统一不可能定理 `validBaseBlock_classify_possible` 与 `validBaseBlock_impossible_of_not_possible` 一次性证为不可能（`card_impossibleClasses`）。
2. **与主干 `CoarseDirPolicy` 的关系**：主干 `CoarseDirPolicy` 当前唯一构造子为 `.firstSegment`（`coarseDirPolicy_eq_firstSegment`），故任意选项下粗化方向恒等于首段方向；粗化方向与首尾净方向严格一致当且仅当 `netRel = .aligned`（`coarseMatchesNet_iff_aligned`，24 类中占 12 类），满足真实端点 `DirectedEndpoints` 方向约束当且仅当 `netRel ≠ .reversed`（`coarseCompatibleDirected_iff_ne_reversed`，24 类中占 18 类，6 类逆向块结构性不兼容）。
3. **与既有清点「12 种非标准块」的逐一对号**：
   - 将 24 种精细类投影到 `(奇偶, 首段方向, 最高点位置, 最低点位置)` 得 16 种粗类：2 种标准奇数块（`HullAtEnds` 成立）+ **6 种非标准奇数块** + **6 种严格单端/内部非标准偶数块** + **2 种首尾并列极值偶数块**（`bothEnds`，即 `[0,1,0,1,0]` 与 `[1,0,1,0,1]`，既有清点将其放在边界附注而非 12 种主表中）。
   - 若再按净方向关系细分，4 种双内部极值粗类（奇上、奇下、偶上、偶下）各自按 `aligned / flat / reversed` 一分为三（多出 `4 × 2 = 8` 项精细子类），因此 `2 + 6 + 6 + 2 + 8 = 24` 类，每一处增减均完全对应。
4. **三条现行规则在规范塔（`ValidDecomp = true ∧ IsLocalCanonical = true`）第 0 层的实际可达类**：
   - `carryNineRule CarryNineParams.default`（默认九段）：**24 / 24 全可达**（`carryNine_reaches_all_24`，全部给 `decide +kernel` 单块规范塔见证）。
   - `noCapRule`（无上限）：**24 / 24 全可达**（`noCap_reaches_all_24`，与默认九段共享同一批 24 个严格唯一端点极值规范塔见证）。
   - `sameLevelRule 0`（同级别第 0 层）：**精确 10 / 24 可达、14 / 24 不可达**。全部 10 种奇数非逆向类均已给 3 段规范塔内核见证（`sameLevel0_reaches_all_10`）；全部 12 种偶数类与 2 种奇数逆向类由定理 `sameLevel0_block_reachable_subset` 与 `length_three_seeded_not_reversed` 证为不可达。
5. **退化边界附注**：若放弃 `StrictSegs` 允许 `Bar.lo = Bar.hi` 单价平段，常值 3 段块 `degenerateFlatBlock` 落入 168 种严格不可能类之一的 `(odd, up, bothEnds, bothEnds, flat)`（`degenerate_flat_block_outside_24`），说明 `StrictSegs` 是全部排除定理的必要前提。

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

## 三、B 项：上层段列的形状

本节全部定理与反例均形式化于 `ChanExplore/UpperStageShape.lean`。为了避免「接缝单调」与「断缝」的多义性，先显式分层四个由强到弱的接缝不变量（三步蕴含已由 `seamMonotone_of_joined`、`adjOverlap_of_seamMonotone`、`pairwiseSeam_of_adjOverlap` 证毕）：

`Joined`（凸包端点共端：`a.zigEnd = b.zigStart`）`→` `SeamMonotone`（存在单调缝价链 `∃ p`，对应 #2477 预研定义）`→` `AdjOverlap`（相邻段闭区间有交 `overlaps a.range b.range`）`→` `PairwiseSeam`（逐对弱接缝单调：升接降时 `a.lo ≤ b.hi`，降接升时 `b.lo ≤ a.hi`）。

### 3.1 若规范塔某一层的块全是奇数长，上一层段列的三个性质

1. **是否恒方向交替（`Alternating`）？分层结论**：
   - **第 0 层（或任意本身满足 `Alternating` 的层）**：**恒方向交替**。定理 `coarsen_alternating_iff_oddNonfinal` 证明在 `Alternating xs` 上 `Alternating r.items ↔ OddNonfinal r`，推论 `allOdd_implies_alternating_of_alt` 给出全奇数块必保上层方向交替。
   - **第 1 层及以上（若更底层含偶数块导致本层已不交替）**：**不恒方向交替**。内核见证 `wit_B1_depth1_allOdd_breaks_d2_alt`（规则 `sameLevelRule 1 rCarryNine`，20 段折线 `[20,22,20,22,10,14,11,17,16,18,10,12,11,16,14,15,10,12,11,16,14]`）的第 0 层含 1 个 4 段偶数块，第 1 层切点 `[0, 3, 6]` 全部为奇数长 3 段，但第 2 层仍产出同向相邻段 `[up, up]`（`¬ Alternating`）。
2. **是否恒满足接缝单调？按两档口径精确分化**：
   - **弱口径（逐对弱接缝单调 `PairwiseSeam` 及更强的相邻凸包重叠 `AdjOverlap`）**：**恒成立，甚至不依赖奇数长**。定理 `coarsen_adjOverlap_of_joined` 与 `coarsen_preserves_adjOverlap` 证明，只要底层 `Joined`，无论奇块还是偶块、无论到塔的第几层，整块凸包粗化后的上层恒满足 `AdjOverlap` 与 `PairwiseSeam`（因为底层相邻块在切点处共享的价格同时落入前后两块的凸包）。
   - **强口径（存在单调缝价链 `SeamMonotone`，即 #2477 预研中的不变量）**：**仅在每块不逆向（`NoReversed`，例如 `sameLevelRule 0` 全为 3 段成核块）时恒成立**（定理 `coarsen_seamMonotone_of_noReversed`）；**对一般全奇数长块并不恒成立**！原因是长度至少 5 段的奇数块可以出现 A06 / A12 逆向类（首段向下却净向上，或首段向上却净向下）。内核规范塔反例两份：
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

（以下第四至第八节待 C、D 项完成后依次填入。）
