# 票 #2477 第二步研究报告：无上限规则候选完整块规则的结构检验、分歧频次测量与原文对照

基线提交：`405fb24662acd41e689149b9f3dd318ab6b2e6e9`（主干 `main` 固定提交，副本内 56 个 `formal_math/Chan/` 文件逐字节一致，零修改）。
工作目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2477-step2/`。

---

## 一、结论汇总

参数化三轴框架补入旧教义 Z-5 与 S-3 后，24 组配置在线扫描器与完整块规则层面精确归并为 **7 个互不重复的完整块规则**（21 对两两均已用 Lean 内核定理证明分离）。**7 个候选作为完整块规则全部通过 B 项全部结构检验（0 个被块规则结构性质淘汰）。** 在 `REPRO.md` 主随机批次（100,000 条 60 段严格交替共端折线，价位 0 至 15）上，第 0 层切点分歧严格为 0，全部分歧始于第 1 层；任一候选与主干现行 `noCapRule`（`C0`）塔切点不同的总占比仅 `23 / 100,000`（`0.0230%`），但以「至少一个候选在第 1 层成块（深度 ≥ 2）」的 329 条输入为分母时占比达 `23 / 329`（`6.9909%`）。在默认九段途径二（`earlyTimingPullback`）与各候选同一段列的闭合与块尾对照（C.4）中，内核定理证明两者永不在同一块尾同时闭合，只要候选闭合即 100% 不一致：主随机批次 L0 起点 0 上全部 7 候选不一致率同为 `89,490 / 100,000`（`89.4900%`），`C0` 第 1 层起点 0 上（分母 45,972 条第 1 层成核输入）不一致率为 `0.6656%` 至 `0.7157%`。

| 候选编号 | 参数配置 `(起扫, 闭合, 限同侧)` | B 项完整块规则结构检验（五项合计） | 扫描器级补充性质备注 | C.1 相对 `C0` 塔切点分歧（`r60` 分母 100,000 / `r80` 分母 50,000） | C.4 与 `earlyTimingPullback` 不一致（`r60` L0 起点 0 分母 100,000 / `C0` L1 起点 0 分母 45,972） | 与五处原文关系简表（`018:64` / `020:44` / `020:58` / `020:60` / `036:30`，只陈述不裁） |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `C0`（主干现行 `noCapRule`） | `(.afterK, .current, false)` | 全部通过（主干已有定理） | 违背严版 `Prop1`、全序列 `Prop3`、`Prop7` | 基线 `0` / 基线 `0` | `89.4900%`（89,490） / `0.6765%`（311） | 不合（无三类点可闭合） / 不合（可跳完整中间枢） / 字面相合（可异侧闭合） / 扩展路径未涉及 / 优先破坏相合，扩展细节未涉及 |
| `C1`（与 `C1CutEnd` 恒同） | `(.fromStop, .current, false)` | 全部通过（无淘汰） | 满足无跳枢 `cand_fromStop_no_skip`；违背全序列 `Prop3`、`Prop7` | `0.0180%`（18） / `0.0360%`（18） | `89.4900%`（89,490） / `0.7157%`（329） | 不合（无三类点可闭合） / 相合（不跳中间枢） / 字面相合（可异侧闭合） / 扩展路径未涉及 / 优先破坏相合，扩展细节未涉及 |
| `Z5`（旧教义 Z-5 续扫） | `(.z5SkipBreak, .current, false)` | 全部通过（无淘汰） | 违背严版 `Prop1`、全序列 `Prop3`、`Prop7` | `0.0000%`（0） / `0.0020%`（1） | `89.4900%`（89,490） / `0.6765%`（311） | 不合（无三类点可闭合） / 不合（可跳完整中间枢） / 字面相合（可异侧闭合） / 扩展路径未涉及 / 优先破坏相合，扩展细节未涉及 |
| `C2/S3`（旧教义 S-3，含全部 `requireThird`） | `(.afterK, .requireThird, false)` | 全部通过（无淘汰） | 唯一满足全序列 `Prop3`；在线等价 `Center.destroyed` | `0.0050%`（5） / `0.0100%`（5） | `89.4900%`（89,490） / `0.6656%`（306） | 相合（充要等价 `destroyed`） / 扩展路径未涉及 / 扩展路径未涉及 / 相合（仅认三类点） / 相合（仅认明确破坏） |
| `C3`（限同侧） | `(.afterK, .current, true)` | 全部通过（无淘汰） | 满足主干 `Prop7`；违背严版 `Prop1`、全序列 `Prop3` | `0.0000%`（0） / `0.0020%`（1） | `89.4900%`（89,490） / `0.6765%`（311） | 不合（无三类点可闭合） / 不合（可跳完整中间枢） / 原文未涉及（严于字面析取） / 扩展路径未涉及 / 优先破坏相合，扩展细节未涉及 |
| `C13`（与 `fromCutEnd+true` 恒同） | `(.fromStop, .current, true)` | 全部通过（无淘汰） | 满足无跳枢与自起点同侧；违背主干固定 `k+1` 起点 `Prop7`（反例 `wit_C13_fails_trunk_prop7`） | `0.0180%`（18） / `0.0380%`（19） | `89.4900%`（89,490） / `0.7157%`（329） | 不合（无三类点可闭合） / 相合（不跳中间枢） / 原文未涉及（严于字面析取） / 扩展路径未涉及 / 优先破坏相合，扩展细节未涉及 |
| `Z5+3`（Z-5 且限同侧） | `(.z5SkipBreak, .current, true)` | 全部通过（无淘汰） | 满足自起点同侧；违背严版 `Prop1`、全序列 `Prop3` | `0.0000%`（0） / `0.0020%`（1） | `89.4900%`（89,490） / `0.6765%`（311） | 不合（无三类点可闭合） / 不合（可跳完整中间枢） / 原文未涉及（严于字面析取） / 扩展路径未涉及 / 优先破坏相合，扩展细节未涉及 |

---

## 二、A 项：候选清单、旧教义编码与精确归并

### 2.1 三轴参数空间与旧教义精确配置

在 `formal_math/ChanExplore/Step2477/Candidates.lean` 中，将第一步的参数化框架扩展为三轴共 `4 × 3 × 2 = 24` 组配置：

1. **后枢搜索起点 `ExpStartPolicy`（4 档）**：
   - `.afterK`：起点为 `k + 1`（主干现行）。
   - `.fromStop`：起点恒为 `z.stop`（候选 `C1` 系列）。
   - `.fromCutEnd`：起点恒为 `cutEnd`（候选 `C1CutEnd` 系列）。
   - `.z5SkipBreak`（**补入旧教义 Z-5**）：按 `.chanlun/definitions/zhongshu.md` 第 398 至 414 行，下一中枢扫描起点为前枢末成员下标加二，即 `last + 2 = (z.stop - 1) + 2 = z.stop + 1`，恒跳过突破段 `xs[z.stop]`。
2. **闭合分支策略 `ClosurePolicy`（3 档）**：
   - `.current`：主干现行，同一步 `k` 先查第三类事件，不成立时在 `gateB z k` 下查扩展分支。
   - `.requireThird`（**补入旧教义 S-3**）：按 `.chanlun/definitions/zhongshu.md` 第 322 至 365 行，中枢破坏唯一等价于第三类买卖点，取消扩展分支单独闭合（`allowExpand = false`）。
   - `.thirdFirst`：先全列扫第三类事件，为空再扫扩展分支（第一步候选 `C2ThirdFirst`）。
3. **扩展方向同侧开关 `sameSide : Bool`（2 档）**：
   - `false`：主干现行，后枢满足对称析取 `expandsWith z nxt`。
   - `true`：后枢必须满足与离开侧一致的 `sameSideExpands side z nxt`。

完整块规则 `candRule sp cp sameSide` 仅把主干 `noCapRule` 中 `completesUncapped` 所调用的 `firstOnlineBreakOrExpand? xs seed false` 替换为 `firstOnlineBreakOrExpandCand? sp cp sameSide xs seed false`，其余字段（`rank` 恒返 `some 0` 或 `none`，`confirmed` 等同成块谓词）完全不动。定理 `ruleC0_eq_noCapRule` 证明 `ruleC0.{0}` 与主干 `noCapRule` 的 `rank` 及 `confirmed` 逐点相等。

### 2.2 精确等价归并定理（24 组配置折叠为 7 个不重复块规则）

全部由 `ChanExplore/Step2477/Candidates.lean` 给出内核证明：

1. **归并一（`fromStop ≡ fromCutEnd`，离线、在线、块规则全同）**：
   - 定理 `start_fromStop_eq_fromCutEnd`、`start_fromStop_eq_fromCutEnd_online`、`completesCand_fromStop_eq_fromCutEnd` 证明：任意线序价格、任意段列、任意闭合策略与同侧开关下，`.fromStop` 与 `.fromCutEnd` 逐点相等（因一切可达命中均满足 `hit.cutEnd = z.stop`，见 `scanStepCand_hit_geometry`）。这把 24 组缩减至 18 组。
2. **归并二（`thirdFirst ≡ current`，在线与块规则全同，仅离线不同）**：
   - 定理 `online_thirdFirst_eq_current`、`completesCand_thirdFirst_eq_current` 证明：在线前缀从短到长扫描时，第三类事件至迟在前缀长度 `t = k + 2 ≤ z.stop + 2` 触发，而任何后枢三段成核至少需要前缀长度 `t ≥ z.stop + 3`（`scanStepCand_short_eq_false`），因此在线模式下第三类事件必然严格早于任何扩展分支被发现，`.thirdFirst` 与 `.current` 在线与块规则完全相等。
   - 同时由内核见证 `wit_off_thirdFirst_diff`（7 段 `w_off_thirdFirst`）固定两者离线确实不同：离线 `.current` 在 `k = 3` 经 `.viaExpand` 抢占，离线 `.thirdFirst` 在 `k = 4` 经 `.viaThird` 命中（块尾均为 `4`），在线两者完全一致。这把剩余 18 组缩减至 12 组。
3. **归并三（全部 `.requireThird` 配置在线与块规则全折叠为单一规则 `C2/S3`，且等价旧教义 S-3）**：
   - 定理 `online_requireThird_short`、`online_requireThird_indep`、`firstOnline_requireThird_eq_trunk_true`、`completesCand_requireThird_indep` 证明：在 `.requireThird` 下，在线首命中恒发生在 `t = hit.k + 2 ≤ z.stop + 2`，此时 `hasExp` 恒为 `false`（长度不足以形成任何后枢），故结果完全独立于起扫策略 `sp` 与同侧开关 `sameSide`，且逐点等于主干 `firstOnlineBreakOrExpand? xs seed true`。
   - 定理 `requireThird_iff_destroyed` 与 `online_requireThird_isSome_iff_destroyed` 进一步证明：`requireThird` 命中当且仅当最大前枢 `z` 存在且 `z.destroyed xs = true`。这直接回答了 A 项关于 S-3 的问题：**旧教义 S-3 精确就是框架里「取消扩展单独闭合（`requireThird`）」的那一种，并且其所有 8 组 `(sp, sameSide)` 变体（含 `C123All` 与 `Z5ReqThird`）作为在线块规则全部恒等于同一个规则 `C2/S3`。** 这把 12 组缩减至至多 7 组。
4. **旧教义 Z-5 与框架其余候选的关系（全都不相同）**：
   - 在严格交替共端折线上，定理 `cand_online_all_eq_on_zigzag` 与 `completesCand_all_eq_on_zigzag` 证明全部 24 组配置（含 `Z5`、`Z5+3`、`C2/S3`）的在线扫描器与完整块规则逐点相等。但即使在严格交替共端折线上，`Z5` 的**离线** `hasExp` 标志仍可与 `C0` 不同（内核见证 `wit_zig_off_Z5_hasExp_diff`，7 段折线 `[2, 0, 3, 1, 4, 3, 4, 3]` 上离线 `C0` 得 `hasExp = true`，离线 `Z5` 跳过突破段得 `hasExp = false`）。
   - 在一般（上层粗化）段列上，`Z5`（不限同侧）与 `Z5+3`（限同侧）均与原框架全部 5 种候选不同：
     - `Z5` 与 `C0` 的差别落在 `k = z.stop - 1`：`C0` 从 `k + 1 = z.stop` 起扫，而 `Z5` 跳过 `z.stop` 从 `z.stop + 1` 起扫（`w_C0_vs_Z5` 证 `C0` 闭合而 `Z5` 不闭合）。
     - 限同侧时呈现非平凡的严格单调包含关系 **`C3 ⊊ Z5+3`**：定理 `completesCand_C3_subset_Z5S` 证明凡 `C3` 闭合处 `Z5+3` 必在同一点闭合（因为若 `k = z.stop - 1` 走扩展分支且 `z.stop` 成核，则 `z.stop` 起步的后枢必然位于离开侧异侧，无法通过 `C3` 的同侧校验，故 `C3` 能命中时 `z.stop` 必然不成核，从而 `firstSeedFrom z.stop = firstSeedFrom (z.stop + 1)`）；反之 `w_C3_lt_Z5S`（8 段）证明 `Z5+3` 闭合而 `C3` 不闭合。
5. **7 个候选两两不可再并（全部 21 对内核分离）与包含偏序**：
   - 定理 `cand_agree_when_both_some` 证明：任意两候选在同一 `(xs, i)` 上若均闭合，块尾必同等于 `seed + extRun xs seed`；故两候选分歧当且仅当一方闭合另一方不闭合。
   - 定理 `all_21_pairs_distinct`（`Witnesses.lean`）使用 5 条 7 至 8 段极短见证（`w_C1_C13_only`、`w_oppSide_only`、`w_noThird_all6`、`w_C0_vs_Z5`、`w_C3_lt_Z5S`）逐一用内核证明全部 21 对互不相等。
   - 已证的闭合集合包含链为：`C2/S3 ⊆ C3 ⊊ Z5+3 ⊆ Z5`，`C3 ⊆ C0`，`C2/S3 ⊆ C13 ⊆ C1`。

### 2.3 7 个不重复候选的一句话定义与相对主干改动点

| 编号 | 规则缩写 | 一句话定义 | 相对主干现行 `noCapRule`（`C0`）的唯一改动点 | 归并掉的别名 |
| :--- | :--- | :--- | :--- | :--- |
| 1 | `C0`（`ruleC0`） | 现行无上限规则：同 `k` 先判第三类事件再判不限同侧扩展，后枢从 `k + 1` 起扫。 | 无改动（与主干 `noCapRule` 逐点相等，定理 `ruleC0_eq_noCapRule`）。 | `C2ThirdFirst`（在线与块规则恒同） |
| 2 | `C1`（`ruleC1`） | 固定前枢终点起扫：保留不限同侧扩展分支，但后枢始终从 `z.stop` 起扫，不跳过以离开段起步的中枢。 | 将 `hasExpansionAfter` 的起扫点由 `k + 1` 改为 `z.stop`。 | `C1CutEnd`、`(.fromStop/.fromCutEnd, .thirdFirst, false)` |
| 3 | `Z5`（`ruleZ5`） | 旧教义 Z-5 续扫且不限同侧：保留不限同侧扩展分支，但后枢始终从末成员下标加二（`z.stop + 1`）起扫，恒跳过突破段。 | 将 `hasExpansionAfter` 的起扫点由 `k + 1` 改为 `z.stop + 1`。 | `(.z5SkipBreak, .thirdFirst, false)` |
| 4 | `C2/S3`（`ruleC2S3`） | 旧教义 S-3 纯第三类闭合：取消扩展分支单独闭合，仅当最大前枢存在第三类买卖点（`Center.destroyed`）时闭合块。 | 将 `firstOnlineBreakOrExpand?` 调用参数 `requireThird` 由 `false` 改为 `true`（关闭 `.viaExpand` 分支）。 | 全部 8 组 `requireThird` 变体（含 `C123All`、`Z5ReqThird`） |
| 5 | `C3`（`ruleC3`） | 现行起点加同侧约束：保留 `k + 1` 起扫与扩展闭合，但要求扩展后枢必须与离开侧 `side` 同侧（向上离配 `.expansionUp`，向下离配 `.expansionDown`）。 | 将 `hasExpansionAfter` 内的 `expandsWith z nxt` 改为 `sameSideExpands side z nxt`。 | `(.afterK, .thirdFirst, true)` |
| 6 | `C13`（`ruleC13`） | 固定前枢终点起扫加同侧约束：后枢从 `z.stop` 起扫，且要求扩展后枢与离开侧 `side` 同侧。 | 同时将起扫点由 `k + 1` 改为 `z.stop`，并将 `expandsWith` 改为 `sameSideExpands side`。 | `(.fromCutEnd, .current/.thirdFirst, true)`、`(.fromStop, .thirdFirst, true)` |
| 7 | `Z5+3`（`ruleZ5S`） | 旧教义 Z-5 续扫加同侧约束：后枢恒从 `z.stop + 1` 起扫，且要求扩展后枢与离开侧 `side` 同侧。 | 同时将起扫点由 `k + 1` 改为 `z.stop + 1`，并将 `expandsWith` 改为 `sameSideExpands side`。 | `(.z5SkipBreak, .thirdFirst, true)` |

---

## 三、B 项：作为完整块规则的结构检验

将全部 7 个候选接回完整块规则 `candRule.{u} sp cp sameSide`（仅替换主干 `noCapRule` 中读在线首命中那一处，其余不动）。所有检验均在 `formal_math/ChanExplore/Step2477/StructureLaws.lean` 中对宇宙多态参数 `(sp, cp, sameSide)` 统一证明（`C0` 一列同时直接引用 `Chan/Proofs/` 既有主干定理）。

### 3.1 完整块规则结构检验总表（0 个被结构性质淘汰）

| 检验项 | `C0`（主干 `noCapRule`） | `C1` | `Z5` | `C2/S3` | `C3` | `C13` | `Z5+3` |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| 1. 规则级唯一占优 `DeterministicRule` | 通过（主干 `CanonicalTowerBase.lean:681` `nocap_det`） | 通过（`candRule_det`） | 通过（`candRule_det`） | 通过（`candRule_det`） | 通过（`candRule_det`） | 通过（`candRule_det`） | 通过（`candRule_det`） |
| 2. 合法块至少三段 `MinThree` | 通过（主干 `CanonicalTowerBase.lean:741` `nocap_minThree`） | 通过（`candRule_minThree`） | 通过（`candRule_minThree`） | 通过（`candRule_minThree`） | 通过（`candRule_minThree`） | 通过（`candRule_minThree`） | 通过（`candRule_minThree`） |
| 3.1 接口律一 `LawContracts` | 通过（主干 `InterfaceLaws.lean:1723` `nocap_contracts`） | 通过（`candRule_contracts`） | 通过（`candRule_contracts`） | 通过（`candRule_contracts`） | 通过（`candRule_contracts`） | 通过（`candRule_contracts`） | 通过（`candRule_contracts`） |
| 3.2 接口律二 `LawSeeded` | 通过（主干 `InterfaceLaws.lean:1743` `nocap_seeded`） | 通过（`candRule_seeded`） | 通过（`candRule_seeded`） | 通过（`candRule_seeded`） | 通过（`candRule_seeded`） | 通过（`candRule_seeded`） | 通过（`candRule_seeded`） |
| 3.3 接口律三 `LawOrderInvariant` | 通过（主干 `InterfaceLaws.lean:1766` `nocap_orderInvariant`） | 通过（`candRule_orderInvariant`） | 通过（`candRule_orderInvariant`） | 通过（`candRule_orderInvariant`） | 通过（`candRule_orderInvariant`） | 通过（`candRule_orderInvariant`） | 通过（`candRule_orderInvariant`） |
| 3.4 接口律四 `LawMirrorInvariant` | 通过（主干 `InterfaceLaws.lean:1771` `nocap_mirrorInvariant`） | 通过（`candRule_mirrorInvariant`） | 通过（`candRule_mirrorInvariant`） | 通过（`candRule_mirrorInvariant`） | 通过（`candRule_mirrorInvariant`） | 通过（`candRule_mirrorInvariant`） | 通过（`candRule_mirrorInvariant`） |
| 3.5 接口律五 `LawStable` | 通过（主干 `InterfaceLaws.lean:1808` `nocap_stable`） | 通过（`candRule_stable`） | 通过（`candRule_stable`） | 通过（`candRule_stable`） | 通过（`candRule_stable`） | 通过（`candRule_stable`） | 通过（`candRule_stable`） |
| 3（总）五项总接口律 `InterfaceLaws` | 通过（主干 `InterfaceLaws.lean:1841` `nocap_interfaceLaws`） | 通过（`candRule_interfaceLaws`） | 通过（`candRule_interfaceLaws`） | 通过（`candRule_interfaceLaws`） | 通过（`candRule_interfaceLaws`） | 通过（`candRule_interfaceLaws`） | 通过（`candRule_interfaceLaws`） |
| 4. 主干规范塔（顶层只查起点 0）存在与唯一 | 通过（主干 `CanonicalTowerExistence.lean:232,269,303,353` `localCanonical_nocap_unique` / `_eq` / `canonicalUniqueSpec_nocap` / `closed_unique_nocap`） | 通过（`candRule_localCanonical_unique` / `_eq` / `_canonicalUniqueSpec` / `_closed_unique`） | 通过（同左） | 通过（同左） | 通过（同左） | 通过（同左） | 通过（同左） |
| 5. 在线确认块尾不被后续追加改写 | 通过（主干 `Fm10bExpandBranch.lean:845` `prop4_B` + `nocap_stable` + `candRule_confirmed_end_permanent`） | 通过（`candRule_online_monotone` + `candRule_confirmed_end_permanent`） | 通过（同左） | 通过（同左） | 通过（同左） | 通过（同左） | 通过（同左） |
| 附：非空真活跃见证（`bPos` 上确认块尾 5） | 通过（主干 `CanonicalTowerExistence.lean:652` `nocap_live`） | 通过（`candRule_live_bPos`） | 通过（`candRule_live_bPos`） | 通过（`candRule_live_bPos`） | 通过（`candRule_live_bPos`） | 通过（`candRule_live_bPos`） | 通过（`candRule_live_bPos`） |
| **结构淘汰结论** | **保留（全过）** | **保留（全过）** | **保留（全过）** | **保留（全过）** | **保留（全过）** | **保留（全过）** | **保留（全过）** |

**为什么全部 7 个候选都能无损通过 B 项结构检验**：
1. 核心几何原因由 `cand_cutEnd_eq_extStop_online` 给出：不论怎么改写后枢起扫起点、扩展分支开关或同侧过滤，只要命中，块尾必然唯一钉死在最大前枢终点 `seed + extRun xs seed`（满足 `seed + 3 ≤ cutEnd < xs.length`），天然保证了 `DeterministicRule`、`MinThree`、`LawContracts`、`LawSeeded` 与规范塔存在唯一。
2. `sameSide = true` 不破坏镜像对称 `LawMirrorInvariant`：定理 `sameSideExpands_dual` 证明，在序对偶变换下，离开侧 `side` 翻转为 `side.flip`，而 `relPos` 的 `.expansionUp` 与 `.expansionDown` 同步互换，因此 `sameSideExpands side.flip z1.dual z2.dual = sameSideExpands side z1 z2`。
3. 全部候选外层均沿用「由短到长前缀首次命中」的在线包装，故满足前缀单调 `onlineScanHitCand?_prefix`，进而推出 `LawStable`、`Prop4_OnlineMonotone` 以及延拓上保持唯一占优 `winners = [j]`（`candRule_confirmed_end_permanent`）。

### 3.2 扫描器级补充性质对照（不属 B 项淘汰条件，仅作区分参考）

虽然块规则级五项结构性质无法淘汰任何候选，但在第一步研究与主干 `Fm10bExpandBranch.lean` 所讨论的**扫描器级补充性质**上，7 个候选分化明确：

| 扫描器补充性质 | `C0` | `C1` | `Z5` | `C2/S3` | `C3` | `C13` | `Z5+3` |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| 不跳过 `z.stop` 可成核中间中枢（无跳枢） | 否（反例 `wit_D_020_44_skip_middle_center`） | 是（定理 `cand_fromStop_no_skip`） | 否（反例 `wit_D_020_44_skip_middle_center`） | 空真（不走扩展） | 否（反例 `wit_D_020_44_skip_middle_center`） | 是（定理 `cand_fromStop_no_skip`） | 否（反例 `wit_D_020_44_skip_middle_center`） |
| 全序列 `Prop2_FirstDeparture`（离开下标上界） | 是（`cand_prop2_all`） | 是 | 是 | 是 | 是 | 是 | 是 |
| 全序列 `Prop3_SameAnchor`（扩展与第三类同锚） | 否（主干 `not_prop3_B`） | 否（`w_noThird_all6`） | 否（`w_noThird_all6`） | 是（`cand_prop3_requireThird`） | 否（`w_noThird_all6`） | 否（`w_noThird_all6`） | 否（`w_noThird_all6`） |
| 在线 `Prop5_TwoTierOrder`（两档切点序） | 是（`cand_prop5_online_all`） | 是 | 是 | 是 | 是 | 是 | 是 |
| 全序列 `Prop6_FiveSegBound`（五段下界） | 是（`cand_prop6_all`） | 是 | 是 | 是 | 是 | 是 | 是 |
| 主干 `Prop7_SameSideExpansion`（固定 `k+1` 起点同侧） | 否（主干 `not_prop7_B`） | 否（`w_oppSide_only`） | 否（`w_oppSide_only`） | 空真 | 是（`cand_prop7_afterK_sameSide`） | **否（反例 `wit_C13_fails_trunk_prop7`）** | 仅自身起点同侧（`cand_prop7_ownStart_sameSide`） |
| 自身起扫点下同侧扩展不变式 | 否 | 否 | 否 | 空真 | 是 | 是（`cand_prop7_ownStart_sameSide`） | 是（`cand_prop7_ownStart_sameSide`） |

---

## 四、C 项：实际塔上的分歧频次测量

### 4.1 输入批次与 Lean 抽样对拍

全部计数由 `measure_2477.cpp`（同步存档为 `measure_2477.cpp.txt`）计算，与 Lean 源码定义通过 `ChanExplore/Step2477/CrossCheck.lean` 逐条对拍：38 条覆盖短序列（6 至 15 段）、长随机序列（60 至 120 段，覆盖 `C1`/`C2/S3`/`C13` 实塔分歧与途径二命中）以及 BTC 126 段实盘（含起点 0、后缀起点 19 与默认九段第 1 层）上共 **527 / 527 项检查 100% 零偏差通过**（见 `logs/crosscheck.log`：`CROSSCHECK_PASS samples=38 totalChecks=527`；其中全部 12 条短序列额外验证快速扫描入口与主干 `Chan.Proofs.CanonicalTower.winners` 逐位相等）。

测量覆盖以下输入集（原始日志见 `logs/measure_2477.log` 与 `logs/measure_2477_extra.log`）：
1. **主随机批次 `r60`（完全沿用 `fm-pre-2493-measure-audit/REPRO.md`）**：严格交替共端折线，价位 `0..15`，段长 `60`，`N = 100,000`，种子 `2026120504ULL`（4 线程确定性分片）。
2. **敏感性随机批次 `r80`（`REPRO.md` 另一随机批次）**：价位 `0..20`，段长 `80`，`N = 50,000`，种子 `2026120505ULL`。
3. **敏感性随机批次 `r120`（更长折线）**：价位 `0..15`，段长 `120`，`N = 50,000`，种子 `2026120506ULL`。
4. **敏感性随机批次 `r60_v5`（窄价域对照）**：价位 `0..5`，段长 `60`，`N = 100,000`，种子 `2026120503ULL`。
5. **真实行情 BTC 样本（`logs/btc-segs.txt`）**：Binance BTCUSDT 1 分钟级别 21,360 根 K 线经固定提交主干 `a_segment_v1` 提取的 126 条确认线段（`nonalternating = 0`，`nonjoined = 13`）。除完整起点 0 外，补充测量全部 126 个后缀切片 `[start..126)` 与默认九段第 1 层。
6. **价位 0 至 5 严格交替共端全量枚举（长度 6 至 13）**：长度 13 共 `109,297,012` 条（与 `#2493` 一致）。

### 4.2 C.1 塔切点分歧占比与两两分歧矩阵（分层报告）

#### （1）严格交替共端随机批次：第 0 层分歧严格为 0，全部分歧始于第 1 层

| 候选（对比 `C0`） | `r60`（`N=100,000`，L0 分歧 / L1 首次分歧 / 占总输入 / 占 `C0` L1 成核 45,972 / 占任一候选深度 ≥ 2 的 329 条） | `r80`（`N=50,000`，L0 / L1 / 占总输入 / 占 `C0` L1 成核 22,490 / 占任一候选深度 ≥ 2 的 359 条） | `r120`（`N=50,000`，L0 / L1 / 占总输入 / 占 `C0` L1 成核 23,538 / 占任一候选深度 ≥ 2 的 279 条） | `r60_v5`（`N=100,000`） |
| :--- | :--- | :--- | :--- | :--- |
| `C1` | `0` / `18` / `0.0180%` / `0.0392%` / `5.4711%` | `0` / `18` / `0.0360%` / `0.0800%` / `5.0139%` | `0` / `13` / `0.0260%` / `0.0552%` / `4.6595%` | `0`（`0.0000%`） |
| `Z5` | `0` / `0` / `0.0000%` / `0.0000%` / `0.0000%` | `0` / `1` / `0.0020%` / `0.0044%` / `0.2786%` | `0` / `1` / `0.0020%` / `0.0042%` / `0.3584%` | `0`（`0.0000%`） |
| `C2/S3` | `0` / `5` / `0.0050%` / `0.0109%` / `1.5198%` | `0` / `5` / `0.0100%` / `0.0222%` / `1.3928%` | `0` / `4` / `0.0080%` / `0.0170%` / `1.4337%` | `0`（`0.0000%`） |
| `C3` | `0` / `0` / `0.0000%` / `0.0000%` / `0.0000%` | `0` / `1` / `0.0020%` / `0.0044%` / `0.2786%` | `0` / `1` / `0.0020%` / `0.0042%` / `0.3584%` | `0`（`0.0000%`） |
| `C13` | `0` / `18` / `0.0180%` / `0.0392%` / `5.4711%` | `0` / `19` / `0.0380%` / `0.0845%` / `5.2925%` | `0` / `13` / `0.0260%` / `0.0552%` / `4.6595%` | `0`（`0.0000%`） |
| `Z5+3` | `0` / `0` / `0.0000%` / `0.0000%` / `0.0000%` | `0` / `1` / `0.0020%` / `0.0044%` / `0.2786%` | `0` / `1` / `0.0020%` / `0.0042%` / `0.3584%` | `0`（`0.0000%`） |
| **任一候选 ≠ `C0`** | `0` / `23` / **`0.0230%`** / `0.0500%` / **`6.9909%`** | `0` / `23` / **`0.0460%`** / `0.1023%` / **`6.4067%`** | `0` / `17` / **`0.0340%`** / `0.0722%` / **`6.0932%`** | `0`（`0.0000%`） |

核对结论：在全部严格交替共端输入上（含 `r60`、`r80`、`r120`、`r60_v5` 与全量枚举 `e6..e13` 合计超过 1.52 亿条序列），第 0 层切点分歧严格为 **0**，与定理 `completesCand_all_eq_on_zigzag` 完全吻合；所有塔切点分歧均从 **第 1 层（`L1`）** 开始（`L2` 及以上首次分歧为 0）。总样本分歧占比低（`0.0230%` 至 `0.0460%`）的原因是 `noCapRule` 第 0 层不设九段上限，60 至 120 段底层折线仅在 `0.31%` 至 `0.72%` 的输入上产出第 1 层块（深度 ≥ 2）；一旦限定到确实在第 1 层成块的输入子集，约 **`6.1%` 至 `7.0%`** 的塔出现候选切点分歧。

#### （2）两两塔切点分歧矩阵

**`r60` 主随机批次（分母 = 100,000 条输入，括号内为占总输入百分比）**：

| | `C0` | `C1` | `Z5` | `C2/S3` | `C3` | `C13` | `Z5+3` |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `C0` | 0 (0.0000%) | 18 (0.0180%) | 0 (0.0000%) | 5 (0.0050%) | 0 (0.0000%) | 18 (0.0180%) | 0 (0.0000%) |
| `C1` | 18 (0.0180%) | 0 (0.0000%) | 18 (0.0180%) | 23 (0.0230%) | 18 (0.0180%) | 0 (0.0000%) | 18 (0.0180%) |
| `Z5` | 0 (0.0000%) | 18 (0.0180%) | 0 (0.0000%) | 5 (0.0050%) | 0 (0.0000%) | 18 (0.0180%) | 0 (0.0000%) |
| `C2/S3` | 5 (0.0050%) | 23 (0.0230%) | 5 (0.0050%) | 0 (0.0000%) | 5 (0.0050%) | 23 (0.0230%) | 5 (0.0050%) |
| `C3` | 0 (0.0000%) | 18 (0.0180%) | 0 (0.0000%) | 5 (0.0050%) | 0 (0.0000%) | 18 (0.0180%) | 0 (0.0000%) |
| `C13` | 18 (0.0180%) | 0 (0.0000%) | 18 (0.0180%) | 23 (0.0230%) | 18 (0.0180%) | 0 (0.0000%) | 18 (0.0180%) |
| `Z5+3` | 0 (0.0000%) | 18 (0.0180%) | 0 (0.0000%) | 5 (0.0050%) | 0 (0.0000%) | 18 (0.0180%) | 0 (0.0000%) |

**`r80` 批次（分母 = 50,000 条输入，括号内为占总输入百分比）**：

| | `C0` | `C1` | `Z5` | `C2/S3` | `C3` | `C13` | `Z5+3` |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `C0` | 0 (0.0000%) | 18 (0.0360%) | 1 (0.0020%) | 5 (0.0100%) | 1 (0.0020%) | 19 (0.0380%) | 1 (0.0020%) |
| `C1` | 18 (0.0360%) | 0 (0.0000%) | 19 (0.0380%) | 23 (0.0460%) | 19 (0.0380%) | 1 (0.0020%) | 19 (0.0380%) |
| `Z5` | 1 (0.0020%) | 19 (0.0380%) | 0 (0.0000%) | 4 (0.0080%) | 0 (0.0000%) | 18 (0.0360%) | 0 (0.0000%) |
| `C2/S3` | 5 (0.0100%) | 23 (0.0460%) | 4 (0.0080%) | 0 (0.0000%) | 4 (0.0080%) | 22 (0.0440%) | 4 (0.0080%) |
| `C3` | 1 (0.0020%) | 19 (0.0380%) | 0 (0.0000%) | 4 (0.0080%) | 0 (0.0000%) | 18 (0.0360%) | 0 (0.0000%) |
| `C13` | 19 (0.0380%) | 1 (0.0020%) | 18 (0.0360%) | 22 (0.0440%) | 18 (0.0360%) | 0 (0.0000%) | 18 (0.0360%) |
| `Z5+3` | 1 (0.0020%) | 19 (0.0380%) | 0 (0.0000%) | 4 (0.0080%) | 0 (0.0000%) | 18 (0.0360%) | 0 (0.0000%) |

#### （3）真实行情 BTC 126 段样本与价位 0 至 5 全量枚举

- **BTC 126 段原样输入（起点 0）**：全部 7 个候选均返回 `depth = 0`（切点均为空，分歧 `0 / 1`）。直接原因是首核 `[1, 4)` 仅含三段即在下标 4 向下跳空离开，`k = 3` 违反五段下界 `z.start + 3 ≤ k`，`k = 4` 的回试段下标 5 仍向下导致 `side = .up` 不满足越核条件，故 7 个候选均无法在起点 0 闭合首块。
- **BTC 全部 126 个后缀切片 `[start..126)`**：由于真实行情确认线段虽严格交替（`nonalternating = 0`）但含 13 处不共端缺口（`nonjoined = 13`），**分歧提前发生在第 0 层**：`25 / 126`（`19.8413%`，分母为 126 个后缀）上 `C1` 与 `C13` 与其余 5 个候选（`C0, Z5, C2/S3, C3, Z5+3`）在第 0 层即分歧。典型例子为从下标 19 起算的 107 段后缀：`C0/Z5/C2/S3/C3/Z5+3` 切点为 `[[19,27,31,35,39,44], [19,39]]`（停在 44），而 `C1/C13` 在下标 44 处的缺口凭 `z.stop` 后枢闭合，续切出 `[[19,27,31,35,39,44,49,57,61,84,90,103,107,121], [19,39,90]]`（多切 8 个 L0 块和 1 个 L1 块，已由 `CrossCheck.lean` 在 Lean 内对齐）。
- **价位 0 至 5 严格交替共端全量枚举（长度 6 至 13）**：长度 13 共 `109,297,012` 条输入，第 0 层与全塔切点 7 候选分歧全为 **0**（`0.0000%`）；且因每块至少 4 段、第 1 层成核至少需 3 块并能重叠，长度 ≤ 13 上 `noCapRule` 的 `L1seed` 恒为 0。

### 4.3 C.2 差别成因分类（区分「离开下标不同」与「块尾不同」）

按第一步独审口径，在 `C0` 规范塔的第 1+ 层成核决策点上，将三处行为分别按「改变块尾（一方闭合另一方不闭合）」与「不改变块尾（仅离开下标 `k`、在线时刻 `t` 或离线 `hasExp` 标志不同）」拆开计量：

| 指标（沿 `C0` 塔第 1+ 层成核决策点统计） | `r60`（决策点 `46,074` / 含 L1+ 核输入 `45,972` / 总输入 `100,000`） | `r80`（决策点 `22,631` / 输入 `22,490` / 总输入 `50,000`） | `r120`（决策点 `23,694` / 输入 `23,538` / 总输入 `50,000`） | BTC 126 后缀（决策点 `74` / 输入 `66` / 总 `126`） |
| :--- | :--- | :--- | :--- | :--- |
| 第三类事件闭合（7 候选全同） | `307`（占决策点 `0.6663%`） | `339`（`1.4979%`） | `272`（`1.1480%`） | `14`（`18.9189%`） |
| 任两候选块尾不同（必为 `pullbackDep? = none` 扩展驱动） | `23` 点 / `23` 条输入（占总 `0.0230%`，占 L1+ 核输入 `0.0500%`） | `23` 点 / `23` 条（`0.0460%` / `0.1023%`） | `17` 点 / `17` 条（`0.0340%` / `0.0722%`） | `0`（注：BTC 25 处分歧发生在第 0 层非共端缺口） |
| **行为 1（跳过起点）**：`C0` 在线跳过 `z.stop` 闭合 | `5` 点（全为 `n = z.stop + 1`，严版 `0`；且此 5 点上 `C1` 也在同块尾闭合，仅时刻 `t` 不同） | `4` 点（全为 `step1`，严版 `0`，与 `C1` 仅 `t` 不同） | `3` 点（全为 `step1`，严版 `0`，与 `C1` 仅 `t` 不同） | `0` |
| **行为 1 导致块尾不同**：`C0` 跳过 `z.stop` 致未闭，而 `C1` 用 `z.stop` 闭合 | **`18` 点 / `18` 条输入**（`0.0180%` / `0.0392%`，全部改变块尾） | **`18` 点 / `18` 条**（`0.0360%` / `0.0800%`） | **`13` 点 / `13` 条**（`0.0260%` / `0.0552%`） | L1+ 为 `0`；L0 后缀为 **`25` 条（`19.8413%`）** |
| **行为 2（离开位置不同，在线）**：`C0` 走扩展而 `pullbackDep? = none` | **`5` 点 / `5` 条输入**（`0.0050%` / `0.0109%`，100% 改变 `C0 vs C2/S3` 块尾）；在线抢占 `0` | **`5` 点 / `5` 条**（`0.0100%` / `0.0222%`）；在线抢占 `0` | **`4` 点 / `4` 条**（`0.0080%` / `0.0170%`）；在线抢占 `0` | `0` |
| **行为 2（仅离开下标不同，块尾相同）**：`C0` 离线抢占或两候选同尾异 `k` | 离线抢占 `0`；两候选在线同尾异 `k` 为 `0` | 离线抢占 `0`；两候选在线同尾异 `k` 为 `0` | 离线抢占 `0`；**`C0 vs C13` 同尾异 `k` 实测 `1` 点** | **离线抢占 `8` 点（`6.3492%` / `12.1212%`，块尾相同仅 `k` 不同）** |
| **行为 3（异侧扩展，在线）**：`C0` 仅凭异侧扩展闭合 | `0` 点（`0.0000%`） | **`1` 点 / `1` 条**（`0.0020%` / `0.0044%`，全部导致 `C3` 不闭合，改变块尾） | **`1` 点 / `1` 条**（`0.0020%` / `0.0042%`，导致 `C3` 不闭合，改变块尾） | `0`（离线异侧扩展 8 点均因离线抢占，不改在线块尾） |
| **行为 3（仅离线标志不同，块尾相同）**：离线 `.viaThird` 异侧标志 | `0` 点 | `0` 点 | `0` 点 | `0` 点 |

核心成因结论：
1. 在 `noCapRule` 实际塔上，**占比最高的块尾分歧来源是行为 1 的「反向效应」**：`C0` 在 `k = z.stop` 跳过 `z.stop` 导致未闭合，而 `C1`/`C13` 不跳过 `z.stop` 从而闭合（在 `r60` 占全部分歧的 `18 / 23 = 78.26%`，`r80` 占 `18 / 23 = 78.26%`，`r120` 占 `13 / 17 = 76.47%`）。
2. **第二大来源是行为 2（无第三类事件凭扩展闭合）**：`C0` 经扩展闭合而 `C2/S3` 不闭合（`r60` 占 `5 / 23 = 21.74%`，`r80` 占 `5 / 23 = 21.74%`，`r120` 占 `4 / 17 = 23.53%`）。
3. **行为 3（异侧扩展改变块尾）与 `Z5` 相对 `C0` 的分歧最罕见**：`r60` 中未命中（0 例），`r80` 与 `r120` 中各占 `1 / 23` 与 `1 / 17`（且均同时触发 `C0 vs C3`、`C0 vs Z5` 与 `C0 vs Z5+3`）。
4. 严格区分「离开下标不同」与「块尾不同」：在线模式下 `C0` 永不抢占 `pullbackDep?`（0 例），但在 `r120` 实测检出 1 例 `C0` 与 `C13` 闭合于同一块尾但在线离开下标 `k` 不同；在 BTC 后缀第 1 层实测检出 8 例离线抢占（块尾相同，仅离线 `k` 不同）。

### 4.4 C.3 各候选塔产出：第 1 层成核占比与塔深分布

因为严格交替共端输入上全部 7 候选第 0 层完全相同，**第 1 层成核占比在全部严格交替共端批次上 7 候选严格相等**；差异完全体现在**深度 1 与深度 2 的转移**（即第 1 层是否闭合出块）：

| 批次（分母 = 总输入条数） | 候选 | 第 1 层成核占比 | 深度 0 | 深度 1 | 深度 2 | 深度 3+ |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `r60`（100,000） | `C0`、`Z5`、`C3`、`Z5+3` | `45,972` (`45.9720%`) | `10,510` (`10.5100%`) | `89,179` (`89.1790%`) | `311` (`0.3110%`) | `0` |
| `r60`（100,000） | `C1`、`C13` | `45,972` (`45.9720%`) | `10,510` (`10.5100%`) | `89,161` (`89.1610%`) | `329` (`0.3290%`, 较 `C0` +18) | `0` |
| `r60`（100,000） | `C2/S3` | `45,972` (`45.9720%`) | `10,510` (`10.5100%`) | `89,184` (`89.1840%`) | `306` (`0.3060%`, 较 `C0` -5) | `0` |
| `r80`（50,000） | `C0` | `22,490` (`44.9800%`) | `5,374` (`10.7480%`) | `44,284` (`88.5680%`) | `342` (`0.6840%`) | `0` |
| `r80`（50,000） | `C1` | `22,490` (`44.9800%`) | `5,374` (`10.7480%`) | `44,267` (`88.5340%`) | `359` (`0.7180%`, 较 `C0` +17) | `0` |
| `r80`（50,000） | `C13` | `22,490` (`44.9800%`) | `5,374` (`10.7480%`) | `44,268` (`88.5360%`) | `358` (`0.7160%`, 较 `C0` +16) | `0` |
| `r80`（50,000） | `Z5`、`C3`、`Z5+3` | `22,490` (`44.9800%`) | `5,374` (`10.7480%`) | `44,285` (`88.5700%`) | `341` (`0.6820%`, 较 `C0` -1) | `0` |
| `r80`（50,000） | `C2/S3` | `22,490` (`44.9800%`) | `5,374` (`10.7480%`) | `44,289` (`88.5780%`) | `337` (`0.6740%`, 较 `C0` -5) | `0` |
| `r120`（50,000） | `C0` | `23,538` (`47.0760%`) | `4,908` (`9.8160%`) | `44,826` (`89.6520%`) | `266` (`0.5320%`) | `0` |
| `r120`（50,000） | `C1`、`C13` | `23,538` (`47.0760%`) | `4,908` (`9.8160%`) | `44,813` (`89.6260%`) | `279` (`0.5580%`, 较 `C0` +13) | `0` |
| `r120`（50,000） | `Z5`、`C3`、`Z5+3` | `23,538` (`47.0760%`) | `4,908` (`9.8160%`) | `44,827` (`89.6540%`) | `265` (`0.5300%`, 较 `C0` -1) | `0` |
| `r120`（50,000） | `C2/S3` | `23,538` (`47.0760%`) | `4,908` (`9.8160%`) | `44,830` (`89.6600%`) | `262` (`0.5240%`, 较 `C0` -4) | `0` |
| `r60_v5`（100,000） | 全部 7 候选 | `48,045` (`48.0450%`) | `12,320` (`12.3200%`) | `87,680` (`87.6800%`) | `0` (`0.0000%`) | `0` |
| BTC 126 后缀（126） | `C0`、`Z5`、`C2/S3`、`C3`、`Z5+3` | `66` (`52.3810%`) | `22` (`17.4603%`) | `90` (`71.4286%`) | `14` (`11.1111%`) | `0` |
| BTC 126 后缀（126） | `C1`、`C13` | `80` (`63.4921%`) | `19` (`15.0794%`) | `73` (`57.9365%`) | `34` (`26.9841%`, 较 `C0` +20) | `0` |
| 全量 `0..5 len=13`（109,297,012） | 全部 7 候选 | `0` (`0.0000%`) | `70,581,484` (`64.5777%`) | `38,715,528` (`35.4223%`) | `0` (`0.0000%`) | `0` |

### 4.5 C.4 默认九段规则途径二（`earlyTimingPullback`）与各候选在同一段列上的对照

**先给结构性定理结论（`Candidates.lean` `earlyTimingPullback_implies_all_close_and_lt`）**：
对任意段列 `xs`、起点核 `seed`、任意候选 `(sp, cp, sameSide)`，只要 `earlyTimingPullback xs seed j = true`，则全部 7 个候选必在 `zStop = seed + extRun xs seed` 闭合（且 `hasExp = false`），并且满足 **`zStop + 3 ≤ j`**。因此：
- 「仅途径二闭合、候选不闭合」恒为 **0**；
- 「两者同时闭合且块尾相同」恒为 **0**（因为途径二把前后两个扩展中枢合并为一个高级别块，块尾在后枢末 `j`；而无上限规则块尾在前枢末 `zStop`）；
- 两者在同一段列上对「是否闭合、块尾在哪」回答一致，**当且仅当两者均不闭合**；只要候选闭合，就 100% 不一致（要么双闭异尾，要么仅候选闭）。

下面按「同一段列」的不同切面报告实测占比（所有批次中 `bothSame = 0`、`onlyEtp = 0` 全部零反例核实）：

| 段列切面（分母 = 成核决策点数） | 候选 | 候选闭合占比 | 与 `earlyTimingPullback` 不一致占比（双闭异尾 + 仅候选闭） | 与 `carryNineRule.default` 完整胜者不一致占比 | 与内层 `pullbackDep?` 离开下标不一致占比 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `r60` L0 起点 0（分母 `100,000`） | 全部 7 候选 | `89.4900%` (`89,490`) | **`89.4900%`** (`58,486` 双闭异尾 + `31,004` 仅候选闭) | `93.3470%` (`93,347`) | `0.0000%` (`0`) |
| `r60` L0 `C0` 全切点（分母 `371,384`） | 全部 7 候选 | `74.0517%` (`275,016`) | **`74.0517%`** (`191,469` + `83,547`) | `90.5874%` (`336,427`) | `0.0000%` (`0`) |
| `r60` `C0` L1 起点 0（分母 `45,972`） | `C0`、`Z5`、`C3`、`Z5+3` | `0.6765%` (`311`) | **`0.6765%`** (`94` 双闭异尾 + `217` 仅候选闭) | `1.7859%` (`821`) | `0.0109%` (`5`) |
| `r60` `C0` L1 起点 0（分母 `45,972`） | `C1`、`C13` | `0.7157%` (`329`) | **`0.7157%`** (`94` + `235`) | `1.7467%` (`803`) | `0.0500%` (`23`) |
| `r60` `C0` L1 起点 0（分母 `45,972`） | `C2/S3` | `0.6656%` (`306`) | **`0.6656%`** (`94` + `212`) | `1.7967%` (`826`) | `0.0000%` (`0`) |
| `r60` `C9` L1 起点 0（分母 `100,000`） | `C0` / `C1` / `C13` / `Z5,C3,Z5+3` / `C2/S3` | `0.7620%` / `0.8380%` / `0.8370%` / `0.7310%` / `0.7270%` | **`0.7620%` / `0.8380%` / `0.8370%` / `0.7310%` / `0.7270%`**（其中双闭异尾均为 `355`） | `7.0000%` / `6.9240%` / `6.9250%` / `7.0310%` / `7.0350%` | `0.0350%` / `0.1110%` / `0.1100%` / `0.0040%` / `0.0000%` |
| `r80` L0 起点 0（分母 `50,000`） | 全部 7 候选 | `89.2520%` (`44,626`) | **`89.2520%`** (`30,157` + `14,469`) | `93.0280%` (`46,514`) | `0.0000%` (`0`) |
| `r80` `C0` L1 起点 0（分母 `22,490`） | `C0` / `C1` / `C13` / `Z5,C3,Z5+3` / `C2/S3` | `1.5207%` / `1.5963%` / `1.5918%` / `1.5162%` / `1.4984%` | **`1.5207%` / `1.5963%` / `1.5918%` / `1.5162%` / `1.4984%`**（双闭异尾均为 `129`） | `8.6305%` / `8.5549%` / `8.5594%` / `8.6349%` / `8.6527%` | `0.0222%` / `0.0978%` / `0.0934%` / `0.0178%` / `0.0000%` |
| `r120` `C0` L1 起点 0（分母 `23,538`） | `C0` / `C1,C13` / `Z5,C3,Z5+3` / `C2/S3` | `1.1301%` / `1.1853%` / `1.1258%` / `1.1131%` | **`1.1301%` / `1.1853%` / `1.1258%` / `1.1131%`**（双闭异尾均为 `125`） | `14.7124%` / `14.6572%` / `14.7166%` / `14.7294%` | `0.0170%` / `0.0722%` / `0.0127%` / `0.0000%` |
| BTC 126 段 L0 起点 0（分母 `1`） | 全部 7 候选 | `0.0000%` (`0`) | **`0.0000%`**（双方均不闭合） | `100.0000%` (`1`，`C9` 闭于 4) | `0.0000%` (`0`) |
| BTC `C9` L1 起点 0（15 段，分母 `1`） | 全部 7 候选 | `100.0000%` (`1`，闭于 7) | **`100.0000%`**（双闭异尾：`etp=10` vs 候选 `7`） | `100.0000%` (`1`) | `0.0000%` (`0`) |
| BTC 126 后缀 L0 起点 0（分母 `124` 成核点） | `C0,Z5,C2/S3,C3,Z5+3` / `C1,C13` | `83.8710%` (`104`) / `86.2903%` (`107`) | **`83.8710%` / `86.2903%`**（双闭异尾均 `59`） | `81.4516%` / `79.0323%` | `0.0000%` / `2.4194%` (`3`) |
| 全量 `0..5 len=6` L0 起点 0（分母 `16,544`） | 全部 7 候选 | `12.0527%` (`1,994`) | **`12.0527%`** (`0` + `1,994`) | `14.4342%` (`2,388`) | `0.0000%` (`0`) |
| 全量 `0..5 len=7` L0 起点 0（分母 `58,112`） | 全部 7 候选 | `17.9034%` (`10,404`) | **`17.9034%`** (`3,366` + `7,038`) | `20.0647%` (`11,660`) | `0.0000%` (`0`) |
| 全量 `0..5 len=8` L0 起点 0（分母 `204,182`） | 全部 7 候选 | `20.2604%` (`41,368`) | **`20.2604%`** (`19,922` + `21,446`) | `22.4868%` (`45,914`) | `0.0000%` (`0`) |
| 全量 `0..5 len=9` L0 起点 0（分母 `717,342`） | 全部 7 候选 | `24.7600%` (`177,614`) | **`24.7600%`** (`105,168` + `72,446`) | `96.3602%` (`691,232`) | `0.0000%` (`0`) |
| 全量 `0..5 len=10` L0 起点 0（分母 `2,520,286`） | 全部 7 候选 | `26.8450%` (`676,570`) | **`26.8450%`** (`454,492` + `222,078`) | `100.0000%` (`2,520,286`) | `0.0000%` (`0`) |
| 全量 `0..5 len=11` L0 起点 0（分母 `8,854,588`） | 全部 7 候选 | `30.5288%` (`2,703,202`) | **`30.5288%`** (`1,951,130` + `752,072`) | `100.0000%` (`8,854,588`) | `0.0000%` (`0`) |
| 全量 `0..5 len=12` L0 起点 0（分母 `31,109,184`） | 全部 7 候选 | `32.3401%` (`10,060,748`) | **`32.3401%`** (`7,728,054` + `2,332,694`) | `95.8604%` (`29,821,390`) | `0.0000%` (`0`) |
| 全量 `0..5 len=13` L0 起点 0（分母 `109,297,012`） | 全部 7 候选 | `35.4223%` (`38,715,528`) | **`35.4223%`** (`26,967,056` + `11,748,472`) | `96.1097%` (`105,044,990`) | `0.0000%` (`0`) |

---

## 五、D 项：原文与旧教义对照（只陈述，不裁）

### 5.1 五处博文正本四步核对结果

由 `verify_citations.py` 直接从固定提交 `405fb24662acd41e689149b9f3dd318ab6b2e6e9` 的 `docs/chanlun/text/blog/` 拉取核验（完整日志见 `logs/citations.log`）：

1. **`018:64`**（`docs/chanlun/text/blog/018-第18课.md`，正文界第 68 行；`64 < 68`、非行首注、0 处行内注，四步全过）：
   > 某级别“缠中说禅走势中枢”的破坏，当且仅当一个次级别走势离开该“缠中说禅走势中枢”后，其后的次级别回抽走势不重新回到该“缠中说禅走势中枢”内。
2. **`020:44`**（`docs/chanlun/text/blog/020-第20课.md`，正文界第 94 行；`44 < 94`、非行首注、0 处行内注，四步全过）：
   > 缠中说禅走势级别延续定理二：更大级别缠中说禅走势中枢产生，当且仅当围绕连续两个同级别缠中说禅走势中枢产生的波动区间产生重叠。
3. **`020:58`**（`docs/chanlun/text/blog/020-第20课.md`，正文界第 94 行；`58 < 94`、非行首注、0 处行内注，四步全过）：
   > 缠中说禅走势中枢中心定理二：前后同级别的两个缠中说禅走势中枢，后GG<前DD，等价于下跌及其延续；后DD>前GG等价于上涨及其延续。后ZG<前ZD且后GG>=前DD，或后ZD>前ZG且后DD=<前GG，则等价于形成高级别的走势中枢。
4. **`020:60`**（`docs/chanlun/text/blog/020-第20课.md`，正文界第 94 行；`60 < 94`、非行首注、0 处行内注，四步全过）：
   > 由定理一，可以得到第三类买卖点定理：一个次级别走势类型向上离开缠中说禅走势中枢，然后以一个次级别走势类型回试，其低点不跌破ZG，则构成第三类买点；一个次级别走势类型向下离开缠中说禅走势中枢，然后以一个次级别走势类型回抽，其高点不升破ZD，则构成第三类卖点。
5. **`036:30`**（`docs/chanlun/text/blog/036-第36课.md`，正文界第 42 行；`30 < 42`、非行首注，**检出两处行内注，须目视剥离**）：
   - 剥离的行内注一（字符偏移 421）：`(注：注意中枢出现3买卖点的扩展成功标志性意义）`（编者注，不作原文依据）。
   - 剥离的行内注二（字符偏移 530）：`(娇注：因为精确线段定义在后期给出，此处这个中枢划分非合理划分）`（娇注，不作原文依据）。
   - 避开两注后的连续逐字正文片段：
     > 有人可能要问，那么中枢扩展的定义是否不适用？当然适用，中枢扩展的定义是在两个中枢都完全走出来的情况下定义的，而实际操作中，往往第二个中枢还没有走完，还在继续延伸中，所以，除非出现明确的、符合理论定义的破坏，就可以根据有利于判断、操作的原则，对走势进行当下的组合

旧教义旁证（固定提交 `.chanlun/definitions/zhongshu.md`）：§4.3（第 260 至 266 行）扩展判据取对称析取；S-3（第 322 至 365 行）裁定中枢破坏唯一等价于第三类买卖点，对应本表 `C2/S3`；Z-5（第 398 至 414 行）裁定下一中枢扫描起点为末成员下标加二（跳过突破段），对应本表 `Z5` 与 `Z5+3`。

### 5.2 三个核心问题的明确回答

1. **`020:44` 的「连续两个同级别中枢」对「跳过一个完整的中间中枢再判扩展」意味着什么**：
   - `020:44` 明确以「**连续两个**同级别缠中说禅走势中枢」作为波动区间重叠产生更大级别中枢的前提。
   - 若前枢 `z` 终结于 `z.stop` 后，紧接着 `[z.stop, z.stop + 3)` 本身已构成一个完整的同级别三段中枢 `z_mid`，却跳过 `z_mid` 去取更靠后的 `n ≥ z.stop + 3` 处的中枢 `z_nxt` 与 `z` 判重叠，则 `(z, z_nxt)` 之间夹着一个完整同级别中枢，不满足「连续两个」。
   - 内核见证 `wit_D_020_44_skip_middle_center`（9 段 `w_skipStrict_all4`）证明：`C0`、`Z5`、`C3`、`Z5+3` 四者均会跳过完整三段中间中枢 `[3, 6)` 去取 `n = 6` 在 `t = 9` 闭合，而 `C1`、`C13` 不跳过（定理 `cand_fromStop_no_skip`），就在 `t = 6` 使用中间中枢 `[3, 6)` 闭合。对 `C0` 与 `Z5`，44 段真实规范塔见证 `wit_realTower44_canonical_and_divergence` 进一步证明该跳枢现象可在严格交替共端底层粗化出的第 1 层段列上发生。
   - 顺记旧教义 Z-5 的张力：Z-5 跳过突破段的本意是 `027:854` / `028:770` 规定的「两中枢不共用连接段」，但在不交替/不共端的上层段列上，机械跳过 `z.stop` 会把以 `z.stop` 起步的完整三段中间中枢一并跳过。

2. **`018:64` 的破坏定义对「没有第三类买卖点、只凭扩展闭合」意味着什么**：
   - `018:64` 以「当且仅当」将中枢破坏唯一界定为离开后回抽不重新回到中枢内（与 `020:60` 第三类买卖点同义，在主干中对应 `Center.destroyed`）。
   - 若把无上限规则的「块闭合」等同于「该前枢已遭破坏」，则任何在 `Center.destroyed = false` 时仅靠 `.viaExpand` 闭合块的候选都直接违背 `018:64` 的「仅当」方向。内核见证 `wit_D_018_64_close_without_destroyed`（7 段 `w_noThird_all6`）证明 `C0`、`C1`、`Z5`、`C3`、`C13`、`Z5+3` 六个候选全部在 `z.destroyed = false` 时闭合了块尾 3；仅有 `C2/S3` 满足充要等价定理 `online_requireThird_isSome_iff_destroyed`。
   - 需要照实注明的建模边界：`018:64` 界定的是「中枢破坏」而非形式化框架内的「块切割时机」；如果认为「无上限块规则在扩展形成时即可切出前枢」与「中枢是否被破坏」不是同一件事，则 `018:64` 单独不构成硬性淘汰。本步只陈述两者的逻辑对应，不替原文裁定。

3. **`020:58` 的两个不等式对「限不限同侧」意味着什么**：
   - `020:58` 给出的条件是「后 ZG < 前 ZD 且后 GG >= 前 DD，或后 ZD > 前 ZG 且后 DD <= 前 GG」，这是对两个中枢核心与波动区间的**对称逻辑析取**，公式本身不出现「离开段方向 `side`」，也未写「向上离开须配后 ZD > 前 ZG、向下离开须配后 ZG < 前 ZD」。
   - 因此按字面公式：`C0`、`C1`、`Z5`（`sameSide = false`）直接对应 `020:58` 的对称析取，但内核见证 `wit_D_020_58_opposite_side_expansion`（7 段 `w_oppSide_only`）表明三者可在向上离开时仅凭向下扩展 `.expansionDown` 闭合块；而 `C3`、`C13`、`Z5+3`（`sameSide = true`）是在 `020:58` 之上额外收紧离开侧与扩展侧一致，属于**原文未涉及**的额外约束（`020:58` 原文未讨论不交替段列上离开侧与后枢位置异侧的情形）。

### 5.3 逐候选与五处原文关系总表（只陈述，不裁）

| 候选 | `018:64`（中枢破坏定义） | `020:44`（连续两个同级别中枢） | `020:58`（中心定理二两不等式） | `020:60`（第三类买卖点定理） | `036:30`（剥离两处行内注后的正文） |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `C0` | 在「闭合即破坏」口径下**不合**（见证 `wit_D_018_64_close_without_destroyed`、44 段实塔 `wit_realTower44_canonical_and_divergence`） | **不合**（跳过完整三段中间枢 `[3,6)`，见证 `wit_D_020_44_skip_middle_center`、44 段实塔 `wit_realTower44_canonical_and_divergence`） | 字面公式**相合**（对称析取）；若要求离开侧同侧则可异侧闭合（见证 `wit_D_020_58_opposite_side_expansion`） | 三类分支**相合**；无三类点走扩展路径**原文未涉及**（若要求必经三类点则不合） | 优先明确破坏**相合**；无破坏时凭后枢三段即闭合属**原文未涉及** |
| `C1` | 在「闭合即破坏」口径下**不合**（见证 `wit_D_018_64_close_without_destroyed`、32 段实塔 `wit_realTower32_C1_C13_vs_C0`） | **相合**（不跳中间枢，定理 `cand_fromStop_no_skip`） | 字面公式**相合**；若要求离开侧同侧则可异侧闭合（见证 `wit_D_020_58_opposite_side_expansion`） | 三类分支**相合**；扩展路径**原文未涉及** | 优先明确破坏**相合**；扩展即时闭合属**原文未涉及** |
| `Z5` | 在「闭合即破坏」口径下**不合**（见证 `wit_D_018_64_close_without_destroyed`、44 段实塔） | **不合**（跳过完整三段中间枢 `[3,6)`，见证 `wit_D_020_44_skip_middle_center`、44 段实塔） | 字面公式**相合**；若要求离开侧同侧则可异侧闭合（见证 `wit_D_020_58_opposite_side_expansion`） | 三类分支**相合**；扩展路径**原文未涉及** | 优先明确破坏**相合**；扩展即时闭合属**原文未涉及** |
| `C2/S3` | **相合**（定理 `online_requireThird_isSome_iff_destroyed` 证充要等价） | **原文未涉及**（在线不走扩展闭合分支，不发生跳枢） | **原文未涉及**（在线不走扩展闭合分支） | **相合**（仅认第三类买卖点闭合） | **相合**（无明确破坏时不固化闭合） |
| `C3` | 在「闭合即破坏」口径下**不合**（见证 `wit_D_018_64_close_without_destroyed`） | **不合**（跳过完整三段中间枢 `[3,6)`，见证 `wit_D_020_44_skip_middle_center`） | **原文未涉及**（比字面析取更严，排除了 `w_oppSide_only` 中异侧扩展） | 三类分支**相合**；扩展路径**原文未涉及** | 优先明确破坏**相合**；扩展即时闭合属**原文未涉及** |
| `C13` | 在「闭合即破坏」口径下**不合**（见证 `wit_D_018_64_close_without_destroyed`、32 段实塔） | **相合**（不跳中间枢，定理 `cand_fromStop_no_skip`） | **原文未涉及**（比字面析取更严；按自身起点同侧，但按主干 `k+1` 有反例 `wit_C13_fails_trunk_prop7`） | 三类分支**相合**；扩展路径**原文未涉及** | 优先明确破坏**相合**；扩展即时闭合属**原文未涉及** |
| `Z5+3` | 在「闭合即破坏」口径下**不合**（见证 `wit_D_018_64_close_without_destroyed`） | **不合**（跳过完整三段中间枢 `[3,6)`，见证 `wit_D_020_44_skip_middle_center`） | **原文未涉及**（比字面析取更严，排除了 `w_oppSide_only` 中异侧扩展） | 三类分支**相合**；扩展路径**原文未涉及** | 优先明确破坏**相合**；扩展即时闭合属**原文未涉及** |

---

## 六、每条定理的陈述原文

以下逐字照抄本项目全部 3 个定理模块中的 109 条源码定理与引理（公开 95 条、私有 14 条；不含证明体）。Lean 环境中连同编译器生成的证明辅助条目共 380 条 `.thmInfo` 均已通过全量公理核验（`AXIOM_SUMMARY total_theorems=380 pub=318 priv=62 union_axioms=[propext, Classical.choice, Quot.sound]`）。

### `formal_math/ChanExplore/Step2477/Candidates.lean`（公开定理 44 条，私有引理 12 条）

```lean
-- L152 (public): window_props
theorem window_props {xs : List (Seg P)} {i j : Nat} {z : Center P}
    (hw : Center.window? xs i j = some z) :
    z.start = i ∧ z.stop = j ∧ i + 3 ≤ j ∧ j ≤ xs.length ∧ xs.extract i j = z.cover

-- L176 (public): cover_overlaps
theorem cover_overlaps {z : Center P} {s : Seg P} (hm : s ∈ z.cover) :
    overlaps z.core s.range

-- L193 (public): cover_getElem_mem
theorem cover_getElem_mem {xs : List (Seg P)} {z : Center P} {k : Nat} {s : Seg P}
    (hcov : xs.extract z.start z.stop = z.cover)
    (hk1 : z.start ≤ k) (hk2 : k < z.stop) (hs : xs[k]? = some s) :
    s ∈ z.cover

-- L204 (public): not_leaves_of_overlaps
theorem not_leaves_of_overlaps {z : Center P} {s : Seg P} (hov : overlaps z.core s.range) :
    ¬ z.leavesUp s ∧ ¬ z.leavesDown s

-- L214 (public): disj_of_not_extends
theorem disj_of_not_extends {z : Center P} {s : Seg P} (hne : ¬ z.extendsWith s) :
    z.leavesUp s ∨ z.leavesDown s

-- L222 (public): thirdAt_info
theorem thirdAt_info {xs : List (Seg P)} {z : Center P} {d : Dir} {k : Nat}
    (ht : z.thirdAt d xs k = true) :
    z.start + 3 ≤ k ∧ (k = z.stop - 1 ∨ k = z.stop) ∧ z.thirdShapeAt d xs k = true

-- L234 (public): thirdShapeAt_cross_gap
theorem thirdShapeAt_cross_gap {xs : List (Seg P)} {z : Center P} {d : Dir} {k : Nat}
    {leave back : Seg P}
    (hl : xs[k]? = some leave) (hb : xs[k + 1]? = some back)
    (hsh : z.thirdShapeAt d xs k = true) :
    match d with
    | .up => z.core.hi < leave.range.hi ∧ back.dir = .down ∧ z.leavesUp back ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.leavesUp leave))
    | .down => leave.range.lo < z.core.lo ∧ back.dir = .up ∧ z.leavesDown back ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.leavesDown leave))

-- L250 (public): scanStepCand_cases
theorem scanStepCand_cases {sp : ExpStartPolicy} {allow sameSide : Bool}
    {xs : List (Seg P)} {z : Center P} {k : Nat} {hit : ScanHit P}
    (hs : scanStepCand sp allow sameSide xs z k = some hit) :
    ∃ leave back, xs[k]? = some leave ∧ xs[k + 1]? = some back ∧
      hit.z = z ∧ hit.k = k ∧ hit.side = back.dir.flip ∧
      hit.cutEnd = (if (match back.dir.flip with
          | .up => decide (z.leavesUp leave)
          | .down => decide (z.leavesDown leave)) then k else k + 1) ∧
      ((hit.branch = .viaThird ∧ z.thirdAt hit.side xs k = true ∧
          hit.hasExp = hasExpFrom sameSide xs z hit.side (expSearchStart sp z k hit.cutEnd)) ∨
       (hit.branch = .viaExpand ∧ z.thirdAt hit.side xs k = false ∧
          allow = true ∧ gateB z k = true ∧ hit.hasExp = true ∧
          (match hit.side with
            | .up => z.core.hi < leave.range.hi
            | .down => leave.range.lo < z.core.lo) ∧
          hasExpFrom sameSide xs z hit.side (expSearchStart sp z k hit.cutEnd) = true))

-- L326 (public): scanHitCand?_some_props
theorem scanHitCand?_some_props {sp : ExpStartPolicy} {cp : ClosurePolicy} {sameSide : Bool}
    {xs : List (Seg P)} {seed : Nat} {req : Bool} {hit : ScanHit P}
    (h : scanHitCand? sp cp sameSide xs seed req = some hit) :
    Center.window? xs seed (seed + extRun xs seed) = some hit.z ∧
    (∃ next, xs[hit.z.stop]? = some next ∧ ¬ hit.z.extendsWith next) ∧
    hit.z.stop - 1 ≤ hit.k ∧
    ∃ allow, scanStepCand sp allow sameSide xs hit.z hit.k = some hit

-- L379 (public): scanStepCand_hit_geometry
theorem scanStepCand_hit_geometry {sp : ExpStartPolicy} {allow sameSide : Bool}
    {xs : List (Seg P)} {seed k : Nat} {z : Center P} {next : Seg P} {hit : ScanHit P}
    (hw : Center.window? xs seed (seed + extRun xs seed) = some z)
    (hn : xs[z.stop]? = some next) (hne : ¬ z.extendsWith next)
    (hk_ge : z.stop - 1 ≤ k)
    (hs : scanStepCand sp allow sameSide xs z k = some hit) :
    hit.z = z ∧ hit.k = k ∧ z.start + 3 ≤ k ∧ k ≤ z.stop ∧
    hit.cutEnd = z.stop ∧ k + 1 < xs.length ∧ z.stop ≤ expSearchStart sp z k hit.cutEnd

-- L445 (private): takeWhile_append_stop
private theorem takeWhile_append_stop {α : Type _} (p : α → Bool) (l rest : List α) (x : α)
    (hall : ∀ a ∈ l, p a = true) (hx : p x = false) :
    (l ++ x :: rest).takeWhile p = l

-- L454 (public): extRun_prefix_eq
theorem extRun_prefix_eq {xs ys : List (Seg P)} (hpre : xs <+: ys) {seed : Nat} {z : Center P}
    {next : Seg P}
    (hw : Center.window? xs seed (seed + extRun xs seed) = some z)
    (hn : xs[z.stop]? = some next) (hne : ¬ z.extendsWith next) :
    extRun ys seed = extRun xs seed ∧
    Center.window? ys seed (seed + extRun ys seed) = some z ∧
    ys[z.stop]? = some next

-- L499 (public): cand_cutEnd_eq_extStop_offline
theorem cand_cutEnd_eq_extStop_offline (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    {xs : List (Seg P)} {seed : Nat} {req : Bool} {hit : ScanHit P}
    (h : scanHitCand? sp cp sameSide xs seed req = some hit) :
    hit.cutEnd = seed + extRun xs seed ∧
    seed + 3 ≤ hit.cutEnd ∧ hit.cutEnd < xs.length

-- L512 (public): cand_cutEnd_eq_extStop_online
theorem cand_cutEnd_eq_extStop_online (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    {xs : List (Seg P)} {seed : Nat} {req : Bool} {t : Nat} {hit : ScanHit P}
    (h : onlineScanHitCand? sp cp sameSide xs seed req = some (t, hit)) :
    hit.cutEnd = seed + extRun xs seed ∧
    seed + 3 ≤ hit.cutEnd ∧ hit.cutEnd < xs.length ∧ t ≤ xs.length

-- L532 (public): cand_agree_when_both_some
theorem cand_agree_when_both_some
    (sp1 : ExpStartPolicy) (cp1 : ClosurePolicy) (ss1 : Bool)
    (sp2 : ExpStartPolicy) (cp2 : ClosurePolicy) (ss2 : Bool)
    {xs : List (Seg P)} {i j1 j2 : Nat}
    (h1 : completesCand sp1 cp1 ss1 xs i j1 = true)
    (h2 : completesCand sp2 cp2 ss2 xs i j2 = true) :
    j1 = j2

-- L564 (public): cand_baseline_eq_firstBreak
theorem cand_baseline_eq_firstBreak {A : Type} [LinearOrder A] (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    firstBreakOrExpandCand? .afterK .current false xs seed req =
      firstBreakOrExpand? xs seed req

-- L571 (public): cand_baseline_eq_firstOnline
theorem cand_baseline_eq_firstOnline {A : Type} [LinearOrder A] (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    firstOnlineBreakOrExpandCand? .afterK .current false xs seed req =
      firstOnlineBreakOrExpand? xs seed req

-- L593 (public): completesCand_baseline_eq
theorem completesCand_baseline_eq {A : Type} [LinearOrder A] (xs : List (Seg A)) (i j : Nat) :
    completesCand .afterK .current false xs i j = completesUncapped xs i j

-- L601 (public): ruleC0_eq_noCapRule
theorem ruleC0_eq_noCapRule {A : Type} [LinearOrder A] (k : Nat) (xs : List (Seg A))
    (past : List Nat) (i j : Nat) :
    (ruleC0.{0}).rank k xs past i j = noCapRule.rank k xs past i j ∧
    (ruleC0.{0}).confirmed k xs past i j = noCapRule.confirmed k xs past i j

-- L610 (private): step_fromStop_eq_fromCutEnd
private theorem step_fromStop_eq_fromCutEnd {xs : List (Seg P)} {z : Center P} {i j k : Nat} {nxt : Seg P}
    (hw : Center.window? xs i j = some z) (hn : xs[z.stop]? = some nxt)
    (hne : ¬ z.extendsWith nxt) (hk : z.stop - 1 ≤ k) (allow side : Bool) :
    scanStepCand .fromStop allow side xs z k = scanStepCand .fromCutEnd allow side xs z k

-- L666 (public): start_fromStop_eq_fromCutEnd
theorem start_fromStop_eq_fromCutEnd (cp : ClosurePolicy) (sameSide : Bool)
    (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    scanHitCand? .fromStop cp sameSide xs seed req =
      scanHitCand? .fromCutEnd cp sameSide xs seed req

-- L688 (public): start_fromStop_eq_fromCutEnd_online
theorem start_fromStop_eq_fromCutEnd_online (cp : ClosurePolicy) (sameSide : Bool)
    (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    onlineScanHitCand? .fromStop cp sameSide xs seed req =
      onlineScanHitCand? .fromCutEnd cp sameSide xs seed req

-- L695 (public): completesCand_fromStop_eq_fromCutEnd
theorem completesCand_fromStop_eq_fromCutEnd (cp : ClosurePolicy) (sameSide : Bool)
    (xs : List (Seg P)) (i j : Nat) :
    completesCand .fromStop cp sameSide xs i j =
      completesCand .fromCutEnd cp sameSide xs i j

-- L703 (private): findSome?_range_eq_of_first
private theorem findSome?_range_eq_of_first {α : Type _} {f g : Nat → Option α} (N : Nat)
    (h : ∀ t < N, (∀ s < t, f s = none ∧ g s = none) → f t = g t) :
    (List.range N).findSome? f = (List.range N).findSome? g

-- L723 (private): thirdShapeAt_prefix_eq
private theorem thirdShapeAt_prefix_eq {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {z : Center P} {d : Dir} {k : Nat}
    (hz : z.stop ≤ xs.length) (hk : k + 1 < xs.length) :
    z.thirdShapeAt d ys k = z.thirdShapeAt d xs k

-- L732 (public): thirdAt_prefix_eq
theorem thirdAt_prefix_eq {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {z : Center P} {d : Dir} {k : Nat}
    (hz : z.stop ≤ xs.length) (hk : k + 1 < xs.length) :
    z.thirdAt d ys k = z.thirdAt d xs k

-- L773 (public): hasExpFrom_false_of_short
theorem hasExpFrom_false_of_short (sameSide : Bool) {xs : List (Seg P)} {z : Center P}
    {side : Dir} {start : Nat} (hshort : xs.length < start + 3) :
    hasExpFrom sameSide xs z side start = false

-- L786 (public): scanStepCand_short_eq_false
theorem scanStepCand_short_eq_false {sp : ExpStartPolicy} {sameSide : Bool}
    {xs : List (Seg P)} {seed k : Nat} {z : Center P} {next : Seg P}
    (hw : Center.window? xs seed (seed + extRun xs seed) = some z)
    (hn : xs[z.stop]? = some next) (hne : ¬ z.extendsWith next)
    (hk_ge : z.stop - 1 ≤ k) (hshort : xs.length < z.stop + 3) :
    scanStepCand sp true sameSide xs z k = scanStepCand sp false sameSide xs z k

-- L817 (public): viaThird_triggers_at_k_add_two
theorem viaThird_triggers_at_k_add_two {sp : ExpStartPolicy} {sameSide : Bool}
    {xs : List (Seg P)} {seed k : Nat} {z : Center P} {next : Seg P} {hit : ScanHit P}
    (hw : Center.window? xs seed (seed + extRun xs seed) = some z)
    (hn : xs[z.stop]? = some next) (hne : ¬ z.extendsWith next)
    (hstep : scanStepCand sp false sameSide xs z k = some hit) :
    ∃ h', scanStepCand sp false sameSide (xs.take (k + 2)) z k = some h' ∧
      Center.window? (xs.take (k + 2)) seed (seed + extRun (xs.take (k + 2)) seed) = some z ∧
      (xs.take (k + 2))[z.stop]? = some next ∧
      k + 2 ≤ xs.length ∧ z.stop - 1 ≤ k ∧ k ≤ z.stop

-- L903 (public): online_thirdFirst_eq_current
theorem online_thirdFirst_eq_current (sp : ExpStartPolicy) (sameSide : Bool)
    (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    onlineScanHitCand? sp .thirdFirst sameSide xs seed req =
      onlineScanHitCand? sp .current sameSide xs seed req

-- L977 (public): completesCand_thirdFirst_eq_current
theorem completesCand_thirdFirst_eq_current (sp : ExpStartPolicy) (sameSide : Bool)
    (xs : List (Seg P)) (i j : Nat) :
    completesCand sp .thirdFirst sameSide xs i j =
      completesCand sp .current sameSide xs i j

-- L985 (private): findSome?_range_minimal
private theorem findSome?_range_minimal {α : Type _} {f : Nat → Option α} {N : Nat} {v : α}
    (h : (List.range N).findSome? f = some v) :
    ∃ t < N, f t = some v ∧ ∀ s < t, f s = none

-- L1009 (private): scanStepCand_false_same_core
private theorem scanStepCand_false_same_core (sp1 sp2 : ExpStartPolicy) (ss1 ss2 : Bool)
    (xs : List (Seg P)) (z : Center P) (k : Nat) :
    ((scanStepCand sp1 false ss1 xs z k).map (fun h => (h.z, h.k, h.side, h.cutEnd, h.branch))) =
    ((scanStepCand sp2 false ss2 xs z k).map (fun h => (h.z, h.k, h.side, h.cutEnd, h.branch)))

-- L1025 (public): online_requireThird_short
theorem online_requireThird_short {sp : ExpStartPolicy} {sameSide : Bool}
    {xs : List (Seg P)} {seed : Nat} {req : Bool} {t : Nat} {hit : ScanHit P}
    (h : onlineScanHitCand? sp .requireThird sameSide xs seed req = some (t, hit)) :
    t = hit.k + 2 ∧ hit.branch = .viaThird ∧ hit.hasExp = false

-- L1089 (public): online_requireThird_indep
theorem online_requireThird_indep (sp : ExpStartPolicy) (sameSide : Bool)
    (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    onlineScanHitCand? sp .requireThird sameSide xs seed req =
      onlineScanHitCand? .afterK .requireThird false xs seed false

-- L1217 (public): firstOnline_requireThird_eq_trunk_true
theorem firstOnline_requireThird_eq_trunk_true {A : Type} [LinearOrder A]
    (sp : ExpStartPolicy) (sameSide : Bool)
    (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    firstOnlineBreakOrExpandCand? sp .requireThird sameSide xs seed req =
      firstOnlineBreakOrExpand? xs seed true

-- L1228 (public): completesCand_requireThird_indep
theorem completesCand_requireThird_indep (sp : ExpStartPolicy) (sameSide : Bool)
    (xs : List (Seg P)) (i j : Nat) :
    completesCand sp .requireThird sameSide xs i j =
      completesCand .afterK .requireThird false xs i j

-- L1236 (public): thirdAt_of_departureIndex?_eq_some
theorem thirdAt_of_departureIndex?_eq_some {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (h : z.departureIndex? d xs = some k) : z.thirdAt d xs k = true

-- L1240 (public): departureIndex?_eq_some_of_thirdAt
theorem departureIndex?_eq_some_of_thirdAt {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (h : z.thirdAt d xs k = true) : z.departureIndex? d xs = some k

-- L1256 (public): thirdAt_dir_exclusive
theorem thirdAt_dir_exclusive {z : Center P} {xs : List (Seg P)} {k1 k2 : Nat}
    (h1 : z.thirdAt .up xs k1 = true) (h2 : z.thirdAt .down xs k2 = true) : False

-- L1266 (private): scanHitCand?_requireThird_props
private theorem scanHitCand?_requireThird_props {sp : ExpStartPolicy} {sameSide : Bool}
    {xs : List (Seg P)} {seed : Nat} {req : Bool} {hit : ScanHit P}
    (h : scanHitCand? sp .requireThird sameSide xs seed req = some hit) :
    Center.window? xs seed (seed + extRun xs seed) = some hit.z ∧
    (∃ next, xs[hit.z.stop]? = some next ∧ ¬ hit.z.extendsWith next) ∧
    scanStepCand sp false sameSide xs hit.z hit.k = some hit

-- L1291 (public): requireThird_iff_destroyed
theorem requireThird_iff_destroyed (sp : ExpStartPolicy) (sameSide : Bool)
    (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    (∃ hit, scanHitCand? sp .requireThird sameSide xs seed req = some hit) ↔
    (∃ z, Center.window? xs seed (seed + extRun xs seed) = some z ∧ z.destroyed xs = true)

-- L1358 (public): online_requireThird_isSome_iff_destroyed
theorem online_requireThird_isSome_iff_destroyed (sp : ExpStartPolicy) (sameSide : Bool)
    (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    (onlineScanHitCand? sp .requireThird sameSide xs seed req).isSome = true ↔
    (∃ z, Center.window? xs seed (seed + extRun xs seed) = some z ∧ z.destroyed xs = true)

-- L1398 (private): no_cand_expand_on_zigzag
private theorem no_cand_expand_on_zigzag {xs : List (Seg P)} {seed k : Nat} {z : Center P}
    {next leave back : Seg P}
    (halt : Alternating xs) (hjoin : Joined xs)
    (hw : Center.window? xs seed (seed + extRun xs seed) = some z)
    (hnext : xs[z.stop]? = some next) (hnoext : ¬ z.extendsWith next)
    (hk_ge : z.stop - 1 ≤ k) (hgate : gateB z k = true)
    (hleave : xs[k]? = some leave) (hback : xs[k + 1]? = some back)
    (hnot3 : z.thirdAt back.dir.flip xs k = false)
    (hcross : match back.dir.flip with
      | .up => z.core.hi < leave.range.hi
      | .down => leave.range.lo < z.core.lo) :
    False

-- L1509 (public): scanHitCand?_eq_requireThird_on_zigzag
theorem scanHitCand?_eq_requireThird_on_zigzag (sp : ExpStartPolicy) (cp : ClosurePolicy)
    (sameSide : Bool) {xs : List (Seg P)} {seed : Nat} {req : Bool}
    (halt : Alternating xs) (hjoin : Joined xs) :
    scanHitCand? sp cp sameSide xs seed req =
      scanHitCand? sp .requireThird sameSide xs seed req

-- L1565 (private): alternating_take
private theorem alternating_take {xs : List (Seg P)} (halt : Alternating xs) (t : Nat) :
    Alternating (xs.take t)

-- L1574 (private): joined_take
private theorem joined_take {xs : List (Seg P)} (hjoin : Joined xs) (t : Nat) :
    Joined (xs.take t)

-- L1585 (public): cand_online_all_eq_on_zigzag
theorem cand_online_all_eq_on_zigzag (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    {xs : List (Seg P)} {seed : Nat} {req : Bool}
    (halt : Alternating xs) (hjoin : Joined xs) :
    onlineScanHitCand? sp cp sameSide xs seed req =
      onlineScanHitCand? .afterK .current false xs seed false

-- L1603 (public): completesCand_all_eq_baseline_on_zigzag
theorem completesCand_all_eq_baseline_on_zigzag (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    {xs : List (Seg P)} (halt : Alternating xs) (hjoin : Joined xs) (i j : Nat) :
    completesCand sp cp sameSide xs i j = completesCand .afterK .current false xs i j

-- L1612 (public): completesCand_all_eq_on_zigzag
theorem completesCand_all_eq_on_zigzag {A : Type} [LinearOrder A]
    (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    {xs : List (Seg A)} (halt : Alternating xs) (hjoin : Joined xs) (i j : Nat) :
    completesCand sp cp sameSide xs i j = completesUncapped xs i j

-- L1621 (private): expandsWith_of_sameSide
private theorem expandsWith_of_sameSide {side : Dir} {z nxt : Center P}
    (h : sameSideExpands side z nxt = true) : expandsWith z nxt = true

-- L1627 (private): hasExpFrom_unsided_of_sameSide
private theorem hasExpFrom_unsided_of_sameSide {xs : List (Seg P)} {z : Center P}
    {side : Dir} {start : Nat} (h : hasExpFrom true xs z side start = true) :
    hasExpFrom false xs z side start = true

-- L1646 (public): completesCand_of_requireThird
theorem completesCand_of_requireThird (sp0 sp : ExpStartPolicy) (cp : ClosurePolicy)
    (ss0 ss : Bool) {xs : List (Seg P)} {i j : Nat}
    (h : completesCand sp0 .requireThird ss0 xs i j = true) :
    completesCand sp cp ss xs i j = true

-- L1713 (public): completesCand_unsided_of_sameSide
theorem completesCand_unsided_of_sameSide (sp : ExpStartPolicy) (cp : ClosurePolicy)
    {xs : List (Seg P)} {i j : Nat}
    (h : completesCand sp cp true xs i j = true) :
    completesCand sp cp false xs i j = true

-- L1818 (public): completesCand_C3_subset_Z5S
theorem completesCand_C3_subset_Z5S {xs : List (Seg P)} {i j : Nat}
    (h : completesCand .afterK .current true xs i j = true) :
    completesCand .z5SkipBreak .current true xs i j = true

-- L2053 (public): earlyTimingPullback_implies_all_close_and_lt
theorem earlyTimingPullback_implies_all_close_and_lt
    (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    {xs : List (Seg P)} {seed j : Nat}
    (hetp : earlyTimingPullback xs seed j = true) :
    firstOnlineBreakOrExpandCand? sp cp sameSide xs seed false = some (seed + extRun xs seed, false) ∧
    seed + extRun xs seed + 3 ≤ j

```

### `formal_math/ChanExplore/Step2477/StructureLaws.lean`（公开定理 37 条，私有引理 2 条）

```lean
-- L28 (public): sameSideExpands_mapEmb
theorem sameSideExpands_mapEmb (side : Dir) (z1 z2 : Center A) :
    sameSideExpands side (centerMapEmb f z1) (centerMapEmb f z2) =
      sameSideExpands side z1 z2

-- L34 (public): hasExpFrom_mapEmb
theorem hasExpFrom_mapEmb (sameSide : Bool) (xs : List (Seg A)) (z : Center A)
    (side : Dir) (start : Nat) :
    hasExpFrom sameSide (xs.map (Seg.mapEmb f)) (centerMapEmb f z) side start =
      hasExpFrom sameSide xs z side start

-- L53 (public): scanStepCand_mapEmb
theorem scanStepCand_mapEmb (sp : ExpStartPolicy) (allow sameSide : Bool)
    (xs : List (Seg A)) (z : Center A) (k : Nat) :
    scanStepCand sp allow sameSide (xs.map (Seg.mapEmb f)) (centerMapEmb f z) k =
      (scanStepCand sp allow sameSide xs z k).map (scanHitMapEmb f)

-- L90 (private): findSome?_map_comm
private theorem findSome?_map_comm {α β γ : Type _} (l : List α) (g : α → Option β) (m : β → γ) :
    l.findSome? (fun x => (g x).map m) = (l.findSome? g).map m

-- L100 (public): scanHitCand?_mapEmb
theorem scanHitCand?_mapEmb (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    scanHitCand? sp cp sameSide (xs.map (Seg.mapEmb f)) seed req =
      (scanHitCand? sp cp sameSide xs seed req).map (scanHitMapEmb f)

-- L141 (public): firstOnlineBreakOrExpandCand?_mapEmb
theorem firstOnlineBreakOrExpandCand?_mapEmb (sp : ExpStartPolicy) (cp : ClosurePolicy)
    (sameSide : Bool) (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    firstOnlineBreakOrExpandCand? sp cp sameSide (xs.map (Seg.mapEmb f)) seed req =
      firstOnlineBreakOrExpandCand? sp cp sameSide xs seed req

-- L168 (public): completesCand_mapEmb
theorem completesCand_mapEmb (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    (xs : List (Seg A)) (i j : Nat) :
    completesCand sp cp sameSide (xs.map (Seg.mapEmb f)) i j =
      completesCand sp cp sameSide xs i j

-- L181 (public): sameSideExpands_dual
theorem sameSideExpands_dual (side : Dir) (z1 z2 : Center A) :
    sameSideExpands side.flip z1.dual z2.dual = sameSideExpands side z1 z2

-- L210 (public): hasExpFrom_dual
theorem hasExpFrom_dual (sameSide : Bool) (xs : List (Seg A)) (z : Center A)
    (side : Dir) (start : Nat) :
    hasExpFrom sameSide (xs.map dualSeg) z.dual side.flip start =
      hasExpFrom sameSide xs z side start

-- L229 (public): scanStepCand_dual
theorem scanStepCand_dual (sp : ExpStartPolicy) (allow sameSide : Bool)
    (xs : List (Seg A)) (z : Center A) (k : Nat) :
    scanStepCand sp allow sameSide (xs.map dualSeg) z.dual k =
      (scanStepCand sp allow sameSide xs z k).map scanHitDual

-- L280 (public): scanHitCand?_dual
theorem scanHitCand?_dual (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    scanHitCand? sp cp sameSide (xs.map dualSeg) seed req =
      (scanHitCand? sp cp sameSide xs seed req).map scanHitDual

-- L321 (public): firstOnlineBreakOrExpandCand?_dual
theorem firstOnlineBreakOrExpandCand?_dual (sp : ExpStartPolicy) (cp : ClosurePolicy)
    (sameSide : Bool) (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    firstOnlineBreakOrExpandCand? sp cp sameSide (xs.map dualSeg) seed req =
      firstOnlineBreakOrExpandCand? sp cp sameSide xs seed req

-- L348 (public): completesCand_dual
theorem completesCand_dual (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    (xs : List (Seg A)) (i j : Nat) :
    completesCand sp cp sameSide (xs.map dualSeg) i j =
      completesCand sp cp sameSide xs i j

-- L362 (public): onlineScanHitCand?_prefix
theorem onlineScanHitCand?_prefix (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    {xs ys : List (Seg A)} (hpre : xs <+: ys) {seed : Nat} {req : Bool} {v : Nat × ScanHit A}
    (hv : onlineScanHitCand? sp cp sameSide xs seed req = some v) :
    onlineScanHitCand? sp cp sameSide ys seed req = some v

-- L391 (public): firstOnlineBreakOrExpandCand?_prefix
theorem firstOnlineBreakOrExpandCand?_prefix (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    {xs ys : List (Seg A)} (hpre : xs <+: ys) {seed : Nat} {req : Bool} {v : Nat × Bool}
    (hv : firstOnlineBreakOrExpandCand? sp cp sameSide xs seed req = some v) :
    firstOnlineBreakOrExpandCand? sp cp sameSide ys seed req = some v

-- L400 (public): completesCand_prefix
theorem completesCand_prefix (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    {xs ys : List (Seg A)} (hpre : xs <+: ys) {i j : Nat}
    (h : completesCand sp cp sameSide xs i j = true) :
    completesCand sp cp sameSide ys i j = true

-- L415 (public): candRule_online_monotone
theorem candRule_online_monotone (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    Prop4_OnlineMonotone (fun xs seed req => firstOnlineBreakOrExpandCand? sp cp sameSide xs seed req)

-- L425 (public): candRule_det
theorem candRule_det (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    DeterministicRule (candRule.{u} sp cp sameSide)

-- L439 (public): candRule_minThree
theorem candRule_minThree (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    MinThree (candRule.{u} sp cp sameSide)

-- L460 (public): candRule_contracts
theorem candRule_contracts (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    LawContracts (candRule.{u} sp cp sameSide)

-- L482 (public): candRule_seeded
theorem candRule_seeded (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    LawSeeded (candRule.{u} sp cp sameSide)

-- L508 (public): candRule_orderInvariant
theorem candRule_orderInvariant (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    LawOrderInvariant (candRule.{u} sp cp sameSide)

-- L514 (public): candRule_mirrorInvariant
theorem candRule_mirrorInvariant (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    LawMirrorInvariant (candRule.{u} sp cp sameSide)

-- L519 (private): candRule_score_zero
private theorem candRule_score_zero {A : Type u} [LinearOrder A]
    (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    {k : Nat} {xs : List (Seg A)} {past : List Nat} {i j sc : Nat}
    (h : (candRule.{u} sp cp sameSide).rank k xs past i j = some sc) : sc = 0

-- L527 (public): candRule_stable
theorem candRule_stable (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    LawStable (candRule.{u} sp cp sameSide)

-- L553 (public): candRule_interfaceLaws
theorem candRule_interfaceLaws (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    InterfaceLaws (candRule.{u} sp cp sameSide)

-- L563 (public): candRule_localCanonical_unique
theorem candRule_localCanonical_unique {A : Type u} [LinearOrder A]
    (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    (dir : CoarseDirPolicy) (base : AltSeq A) :
    LocalCanonicalUnique (candRule.{u} sp cp sameSide) dir base

-- L570 (public): candRule_localCanonical_eq
theorem candRule_localCanonical_eq {A : Type u} [LinearOrder A]
    (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    (dir : CoarseDirPolicy) (base : AltSeq A) :
    ∃ a : LocalCanonicalDecomp (candRule.{u} sp cp sameSide) dir base,
      ∀ b : LocalCanonicalDecomp (candRule.{u} sp cp sameSide) dir base, a = b

-- L578 (public): candRule_canonicalUniqueSpec
theorem candRule_canonicalUniqueSpec {A : Type u} [LinearOrder A]
    (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    (dir : CoarseDirPolicy) (extract : History A → AltSeq A) :
    CanonicalUniqueSpec (candRule.{u} sp cp sameSide) dir extract

-- L585 (public): candRule_closed_unique
theorem candRule_closed_unique {A : Type u} [LinearOrder A]
    (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    (dir : CoarseDirPolicy) (extract : History A → AltSeq A) (h : History A) :
    ∃ a : LocalCanonicalDecomp (candRule.{u} sp cp sameSide) dir (extract h),
      ∀ b : LocalCanonicalDecomp (candRule.{u} sp cp sameSide) dir (extract h), a = b

-- L594 (public): candRule_confirmed_end_permanent
theorem candRule_confirmed_end_permanent {A : Type u} [LinearOrder A]
    (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    (k : Nat) (xs ys : List (Seg A)) (past : List Nat) (i j : Nat)
    (hcf : (candRule.{u} sp cp sameSide).confirmed k xs past i j = true)
    (hpre : xs <+: ys) :
    (candRule.{u} sp cp sameSide).confirmed k ys past i j = true ∧
    (candRule.{u} sp cp sameSide).rank k ys past i j = some 0 ∧
    winners (candRule.{u} sp cp sameSide) k ys past i = [j]

-- L624 (public): candRule_live_bPos
theorem candRule_live_bPos (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    positiveCandidate (candRule.{0} sp cp sameSide) 0 bPos.items 5 = true

-- L653 (public): cand_fromStop_no_skip
theorem cand_fromStop_no_skip (cp : ClosurePolicy) (sameSide : Bool)
    {P : Type u} [LinearOrder P] {xs : List (Seg P)} {seed n m : Nat} {req : Bool} {hit : ScanHit P}
    (_h : scanHitCand? .fromStop cp sameSide xs seed req = some hit)
    (hfs : firstSeedFrom xs hit.z.stop = some n)
    (hm1 : hit.z.stop ≤ m) (hm2 : m < n) :
    (Center.window? xs m (m + 3)).isNone = true

-- L664 (public): cand_prop2_all
theorem cand_prop2_all (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    Prop2_FirstDeparture (fun xs seed req => scanHitCand? sp cp sameSide xs seed req)

-- L672 (public): cand_prop3_requireThird
theorem cand_prop3_requireThird (sp : ExpStartPolicy) (sameSide : Bool) :
    Prop3_SameAnchor (fun xs seed req => scanHitCand? sp .requireThird sameSide xs seed req)

-- L694 (public): cand_prop5_online_all
theorem cand_prop5_online_all (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    Prop5_TwoTierOrder (fun xs seed req => firstOnlineBreakOrExpandCand? sp cp sameSide xs seed req)

-- L756 (public): cand_prop6_all
theorem cand_prop6_all (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    Prop6_FiveSegBound (fun xs seed req => scanHitCand? sp cp sameSide xs seed req)

-- L763 (public): cand_prop7_afterK_sameSide
theorem cand_prop7_afterK_sameSide (cp : ClosurePolicy) :
    Prop7_SameSideExpansion (fun xs seed req => scanHitCand? .afterK cp true xs seed req)

-- L773 (public): cand_prop7_ownStart_sameSide
theorem cand_prop7_ownStart_sameSide (sp : ExpStartPolicy) (cp : ClosurePolicy)
    {P : Type u} [LinearOrder P] {xs : List (Seg P)} {seed : Nat} {hit : ScanHit P}
    (hhit : scanHitCand? sp cp true xs seed false = some hit) (hbr : hit.branch = .viaExpand) :
    hasExpFrom true xs hit.z hit.side (expSearchStart sp hit.z hit.k hit.cutEnd) = true

```

### `formal_math/ChanExplore/Step2477/Witnesses.lean`（公开定理 14 条，私有引理 0 条）

```lean
-- L113 (public): w_C1_C13_only_eval
theorem w_C1_C13_only_eval :
    ruleC0.confirmed 0 w_C1_C13_only [] 0 3 = false ∧
    ruleC1.confirmed 0 w_C1_C13_only [] 0 3 = true ∧
    ruleZ5.confirmed 0 w_C1_C13_only [] 0 3 = false ∧
    ruleC2S3.confirmed 0 w_C1_C13_only [] 0 3 = false ∧
    ruleC3.confirmed 0 w_C1_C13_only [] 0 3 = false ∧
    ruleC13.confirmed 0 w_C1_C13_only [] 0 3 = true ∧
    ruleZ5S.confirmed 0 w_C1_C13_only [] 0 3 = false

-- L123 (public): w_oppSide_only_eval
theorem w_oppSide_only_eval :
    ruleC0.confirmed 0 w_oppSide_only [] 0 3 = true ∧
    ruleC1.confirmed 0 w_oppSide_only [] 0 3 = true ∧
    ruleZ5.confirmed 0 w_oppSide_only [] 0 3 = true ∧
    ruleC2S3.confirmed 0 w_oppSide_only [] 0 3 = false ∧
    ruleC3.confirmed 0 w_oppSide_only [] 0 3 = false ∧
    ruleC13.confirmed 0 w_oppSide_only [] 0 3 = false ∧
    ruleZ5S.confirmed 0 w_oppSide_only [] 0 3 = false

-- L133 (public): w_noThird_all6_eval
theorem w_noThird_all6_eval :
    ruleC0.confirmed 0 w_noThird_all6 [] 0 3 = true ∧
    ruleC1.confirmed 0 w_noThird_all6 [] 0 3 = true ∧
    ruleZ5.confirmed 0 w_noThird_all6 [] 0 3 = true ∧
    ruleC2S3.confirmed 0 w_noThird_all6 [] 0 3 = false ∧
    ruleC3.confirmed 0 w_noThird_all6 [] 0 3 = true ∧
    ruleC13.confirmed 0 w_noThird_all6 [] 0 3 = true ∧
    ruleZ5S.confirmed 0 w_noThird_all6 [] 0 3 = true

-- L143 (public): w_C0_vs_Z5_eval
theorem w_C0_vs_Z5_eval :
    ruleC0.confirmed 0 w_C0_vs_Z5 [] 0 4 = true ∧
    ruleZ5.confirmed 0 w_C0_vs_Z5 [] 0 4 = false

-- L148 (public): w_C3_lt_Z5S_eval
theorem w_C3_lt_Z5S_eval :
    ruleC3.confirmed 0 w_C3_lt_Z5S [] 0 4 = false ∧
    ruleZ5S.confirmed 0 w_C3_lt_Z5S [] 0 4 = true

-- L154 (public): all_21_pairs_distinct
theorem all_21_pairs_distinct :
    -- 1..6: C0 vs others
    (∃ xs : List (Seg Nat), ∃ i j, ruleC0.confirmed 0 xs [] i j ≠ ruleC1.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleC0.confirmed 0 xs [] i j ≠ ruleZ5.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleC0.confirmed 0 xs [] i j ≠ ruleC2S3.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleC0.confirmed 0 xs [] i j ≠ ruleC3.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleC0.confirmed 0 xs [] i j ≠ ruleC13.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleC0.confirmed 0 xs [] i j ≠ ruleZ5S.confirmed 0 xs [] i j) ∧
    -- 7..11: C1 vs others
    (∃ xs : List (Seg Nat), ∃ i j, ruleC1.confirmed 0 xs [] i j ≠ ruleZ5.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleC1.confirmed 0 xs [] i j ≠ ruleC2S3.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleC1.confirmed 0 xs [] i j ≠ ruleC3.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleC1.confirmed 0 xs [] i j ≠ ruleC13.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleC1.confirmed 0 xs [] i j ≠ ruleZ5S.confirmed 0 xs [] i j) ∧
    -- 12..15: Z5 vs others
    (∃ xs : List (Seg Nat), ∃ i j, ruleZ5.confirmed 0 xs [] i j ≠ ruleC2S3.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleZ5.confirmed 0 xs [] i j ≠ ruleC3.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleZ5.confirmed 0 xs [] i j ≠ ruleC13.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleZ5.confirmed 0 xs [] i j ≠ ruleZ5S.confirmed 0 xs [] i j) ∧
    -- 16..18: C2/S3 vs others
    (∃ xs : List (Seg Nat), ∃ i j, ruleC2S3.confirmed 0 xs [] i j ≠ ruleC3.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleC2S3.confirmed 0 xs [] i j ≠ ruleC13.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleC2S3.confirmed 0 xs [] i j ≠ ruleZ5S.confirmed 0 xs [] i j) ∧
    -- 19..20: C3 vs C13, Z5+3
    (∃ xs : List (Seg Nat), ∃ i j, ruleC3.confirmed 0 xs [] i j ≠ ruleC13.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleC3.confirmed 0 xs [] i j ≠ ruleZ5S.confirmed 0 xs [] i j) ∧
    -- 21: C13 vs Z5+3
    (∃ xs : List (Seg Nat), ∃ i j, ruleC13.confirmed 0 xs [] i j ≠ ruleZ5S.confirmed 0 xs [] i j)

-- L221 (public): wit_off_thirdFirst_diff
theorem wit_off_thirdFirst_diff :
    (scanHitCand? .afterK .current false w_off_thirdFirst 0 false).map (fun h => (h.k, h.cutEnd, h.branch)) =
      some (3, 4, .viaExpand) ∧
    (scanHitCand? .afterK .thirdFirst false w_off_thirdFirst 0 false).map (fun h => (h.k, h.cutEnd, h.branch)) =
      some (4, 4, .viaThird) ∧
    onlineScanHitCand? .afterK .current false w_off_thirdFirst 0 false =
      onlineScanHitCand? .afterK .thirdFirst false w_off_thirdFirst 0 false

-- L235 (public): wit_zig_off_Z5_hasExp_diff
theorem wit_zig_off_Z5_hasExp_diff :
    w_zig_off_Z5.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) ∧
    (scanHitCand? .afterK .current false w_zig_off_Z5 0 false).map (fun h => (h.k, h.cutEnd, h.hasExp, h.branch)) =
      some (3, 4, true, .viaThird) ∧
    (scanHitCand? .z5SkipBreak .current false w_zig_off_Z5 0 false).map (fun h => (h.k, h.cutEnd, h.hasExp, h.branch)) =
      some (3, 4, false, .viaThird) ∧
    onlineScanHitCand? .afterK .current false w_zig_off_Z5 0 false =
      onlineScanHitCand? .z5SkipBreak .current false w_zig_off_Z5 0 false

-- L246 (public): wit_C13_fails_trunk_prop7
theorem wit_C13_fails_trunk_prop7 :
    ¬ Prop7_SameSideExpansion (fun xs seed req => scanHitCand? .fromStop .current true xs seed req)

-- L274 (public): wit_D_020_44_skip_middle_center
theorem wit_D_020_44_skip_middle_center :
    Center.CanSeedCenter w_skipStrict_all4 3 = true ∧
    firstSeedFrom w_skipStrict_all4 4 = some 6 ∧
    (onlineScanHitCand? .afterK .current false w_skipStrict_all4 0 false).map
      (fun p => (p.1, p.2.z.stop, p.2.k, p.2.cutEnd, p.2.branch)) = some (9, 3, 3, 3, .viaExpand) ∧
    (onlineScanHitCand? .z5SkipBreak .current false w_skipStrict_all4 0 false).map
      (fun p => (p.1, p.2.z.stop, p.2.k, p.2.cutEnd, p.2.branch)) = some (9, 3, 3, 3, .viaExpand) ∧
    (onlineScanHitCand? .afterK .current true w_skipStrict_all4 0 false).map
      (fun p => (p.1, p.2.z.stop, p.2.k, p.2.cutEnd, p.2.branch)) = some (9, 3, 3, 3, .viaExpand) ∧
    (onlineScanHitCand? .z5SkipBreak .current true w_skipStrict_all4 0 false).map
      (fun p => (p.1, p.2.z.stop, p.2.k, p.2.cutEnd, p.2.branch)) = some (9, 3, 3, 3, .viaExpand) ∧
    (onlineScanHitCand? .fromStop .current false w_skipStrict_all4 0 false).map
      (fun p => (p.1, p.2.z.stop, p.2.k, p.2.cutEnd, p.2.branch)) = some (6, 3, 3, 3, .viaExpand) ∧
    (onlineScanHitCand? .fromStop .current true w_skipStrict_all4 0 false).map
      (fun p => (p.1, p.2.z.stop, p.2.k, p.2.cutEnd, p.2.branch)) = some (6, 3, 3, 3, .viaExpand)

-- L294 (public): wit_D_018_64_close_without_destroyed
theorem wit_D_018_64_close_without_destroyed :
    (Center.window? w_noThird_all6 0 (0 + extRun w_noThird_all6 0)).any
      (fun z => z.stop == 3 && !z.destroyed w_noThird_all6) = true ∧
    ruleC0.confirmed 0 w_noThird_all6 [] 0 3 = true ∧
    ruleC1.confirmed 0 w_noThird_all6 [] 0 3 = true ∧
    ruleZ5.confirmed 0 w_noThird_all6 [] 0 3 = true ∧
    ruleC3.confirmed 0 w_noThird_all6 [] 0 3 = true ∧
    ruleC13.confirmed 0 w_noThird_all6 [] 0 3 = true ∧
    ruleZ5S.confirmed 0 w_noThird_all6 [] 0 3 = true ∧
    ruleC2S3.confirmed 0 w_noThird_all6 [] 0 3 = false

-- L308 (public): wit_D_020_58_opposite_side_expansion
theorem wit_D_020_58_opposite_side_expansion :
    (onlineScanHitCand? .afterK .current false w_oppSide_only 0 false).any
      (fun p => p.2.branch == .viaExpand && !hasExpFrom true (w_oppSide_only.take p.1) p.2.z p.2.side (p.2.k + 1)) = true ∧
    ruleC0.confirmed 0 w_oppSide_only [] 0 3 = true ∧
    ruleC1.confirmed 0 w_oppSide_only [] 0 3 = true ∧
    ruleZ5.confirmed 0 w_oppSide_only [] 0 3 = true ∧
    ruleC3.confirmed 0 w_oppSide_only [] 0 3 = false ∧
    ruleC13.confirmed 0 w_oppSide_only [] 0 3 = false ∧
    ruleZ5S.confirmed 0 w_oppSide_only [] 0 3 = false

-- L356 (public): wit_realTower44_canonical_and_divergence
theorem wit_realTower44_canonical_and_divergence :
    ValidDecomp tower44_C0 = true ∧ IsLocalCanonical tower44_C0 = true ∧
    ValidDecomp tower44_C2S3 = true ∧ IsLocalCanonical tower44_C2S3 = true ∧
    ValidDecomp tower44_C3 = true ∧ IsLocalCanonical tower44_C3 = true ∧
    ValidDecomp tower44_Z5S = true ∧ IsLocalCanonical tower44_Z5S = true ∧
    (level1Of tower44_C0).any (fun ys =>
      Center.CanSeedCenter ys 3 && firstSeedFrom ys 4 == some 6 &&
      ruleC0.confirmed 1 ys [] 0 3 && ruleC1.confirmed 1 ys [] 0 3 &&
      ruleZ5.confirmed 1 ys [] 0 3 && ruleC13.confirmed 1 ys [] 0 3 &&
      !ruleC2S3.confirmed 1 ys [] 0 3 && !ruleC3.confirmed 1 ys [] 0 3 &&
      !ruleZ5S.confirmed 1 ys [] 0 3) = true

-- L395 (public): wit_realTower32_C1_C13_vs_C0
theorem wit_realTower32_C1_C13_vs_C0 :
    ValidDecomp tower32_C0 = true ∧ IsLocalCanonical tower32_C0 = true ∧
    ValidDecomp tower32_C1 = true ∧ IsLocalCanonical tower32_C1 = true ∧
    ValidDecomp tower32_C13 = true ∧ IsLocalCanonical tower32_C13 = true ∧
    (level1Of tower32_C0).any (fun ys =>
      !ruleC0.confirmed 1 ys [] 0 3 && ruleC1.confirmed 1 ys [] 0 3 &&
      !ruleZ5.confirmed 1 ys [] 0 3 && !ruleC2S3.confirmed 1 ys [] 0 3 &&
      !ruleC3.confirmed 1 ys [] 0 3 && ruleC13.confirmed 1 ys [] 0 3 &&
      !ruleZ5S.confirmed 1 ys [] 0 3) = true

```


---

## 七、没做完或证不出的

1. **B 项结构检验未淘汰任何候选**：7 个互不重复的完整块规则均通过全部五项结构检验，无法单靠完整块规则的结构性质筛出唯一修法。若需区分，须在块规则之外结合扫描器补充性质（见 3.2 节）或按原文口径作裁定（本步依要求只陈述不裁）。
2. **21 对分离见证中的实塔覆盖边界**：7 个候选的全部 21 对两两分离已由短一般段列（7 至 8 段）的 Lean 内核定理 `all_21_pairs_distinct` 完全证明；从严格交替共端底层出发的**真实规范塔**分离见证，随机搜索与 44 段实塔合计已覆盖 18 / 21 对（其中 32 段与 44 段两座规范塔已写入 `Witnesses.lean` 做纯内核证明）。余下 3 对（`C0 vs Z5`、`C1 vs C13`、`C3 vs Z5+3`）中，`C0 vs Z5` 与 `C1 vs C13` 已在 `r80` / `r120` 随机批次里测得实塔分歧样本，尚未单独写成 Lean 实塔内核见证；`C3 vs Z5+3` 在严格交替共端底层粗化出的真实规范塔上尚未搜到实塔实例（目前仅有一般 8 段段列内核见证 `w_C3_lt_Z5S`），它在真实粗化塔上的可达性仍属开放问题。
3. **价位 0 至 5 全量枚举的长度上限**：完成了长度 6 至 13 的全部严格交替共端折线全量枚举（长度 13 共 `109,297,012` 条，耗时 155 秒，与 `#2493` 一致）；长度 14 约 3.84 亿条受共享 Mac 算力与时间预算所限未继续推进。并且长度 ≤ 13 在 `noCapRule` 下第 1 层尚无法成核（`L1seed = 0`），该批次在 7 候选塔切点分歧上恒为 0，仅在 C.4 的第 0 层 `earlyTimingPullback` 对照上给出有效全量读数。
4. **真实行情 BTC 样本起点 0 塔深为 0**：`logs/btc-segs.txt` 完整 126 段从起点 0 出发时，全部 7 候选均在首核 `[1, 4)` 处因五段下界与回试方向条件而不成块（深度 0），因此在单条完整行情起点 0 上无法直接观测 7 候选塔切点分歧；报告已补充全部 126 个后缀切片及默认九段第 1 层的测量与 Lean 对拍作为真实行情补充读数。
5. **不改主干受锁声明、不做裁定**：按票面与铁律，本步未改动 `formal_math/Chan/` 任何主干文件，未在 GitHub 发评论、开 PR 或推送主仓代码，亦不对 7 个候选作最终裁决。

---

## 八、产物清单、摘要对比与日志位置

### 8.1 关键验证摘要

- **主干 56 文件逐字节一致性**（`baseline-before.sha256` vs `baseline-after.sha256`，详见 `logs/BASELINE_DIFF.log` 与 `logs/pinned.log`）：
  ```text
  TRUNK_FILES_CHECKED=56
DIFF_COUNT=0
  ```
- **禁用词卫生扫描**（`sorry`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern`，详见 `logs/HYGIENE.log`）：
  ```text
  === HYGIENE SCAN (ChanExplore/Step2477/*.lean) ===
  formal_math/ChanExplore/Step2477/AuditAxioms.lean: code_hits=0
  formal_math/ChanExplore/Step2477/Candidates.lean: code_hits=0
  formal_math/ChanExplore/Step2477/CrossCheck.lean: code_hits=0
  formal_math/ChanExplore/Step2477/StructureLaws.lean: code_hits=0
  formal_math/ChanExplore/Step2477/Witnesses.lean: code_hits=0
TOTAL_CODE_HITS=0
  ```
- **全量公理清单摘要**（覆盖全部 3 个核心模块 380 条公开与私有 `.thmInfo`，详见 `logs/AXIOMS.log`）：
  ```text
  AXIOM_SUMMARY total_theorems=380 pub=318 priv=62 union_axioms=[propext, Classical.choice, Quot.sound]
  ```
- **清编与对拍日志**（详见 `logs/BUILD.log` 与 `logs/crosscheck.log`）：
  ```text
  [BUILD] Chan.Defs.Order.Bar
[OK] Chan.Defs.Order.Bar (0.53s)
[BUILD] Chan.Defs.Path.Symmetry
[OK] Chan.Defs.Path.Symmetry (0.70s)
[BUILD] Chan.Defs.Alt.Basic
[OK] Chan.Defs.Alt.Basic (0.69s)
[BUILD] Chan.Defs.Order.IntervalAlg
[OK] Chan.Defs.Order.IntervalAlg (0.56s)
[BUILD] Chan.Defs.Center.Center
[OK] Chan.Defs.Center.Center (0.76s)
[BUILD] Chan.Defs.Alt.CutChain
[OK] Chan.Defs.Alt.CutChain (0.59s)
[BUILD] Chan.Defs.Level.Rule
[OK] Chan.Defs.Level.Rule (0.70s)
[BUILD] Chan.Defs.Level.CarryNine
[OK] Chan.Defs.Level.CarryNine (0.79s)
[BUILD] Chan.Defs.Alt.Zigzag
[OK] Chan.Defs.Alt.Zigzag (0.62s)
[BUILD] Chan.Proofs.Fm10bExpandBranch
[OK] Chan.Proofs.Fm10bExpandBranch (2.54s)
[BUILD] Chan.Defs.Level.Tower
[OK] Chan.Defs.Level.Tower (0.65s)
[BUILD] Chan.Defs.Level.Canonical
[OK] Chan.Defs.Level.Canonical (0.66s)
[BUILD] Chan.Defs.Path.History
[OK] Chan.Defs.Path.History (0.63s)
[BUILD] Chan.Defs.Level.TrendType
[OK] Chan.Defs.Level.TrendType (0.68s)
[BUILD] Chan.Defs.Signal.Phase
[OK] Chan.Defs.Signal.Phase (0.77s)
[BUILD] Chan.Defs.Limits.Liveness
[OK] Chan.Defs.Limits.Liveness (0.67s)
[BUILD] Chan.Defs.Level.NoCap
[OK] Chan.Defs.Level.NoCap (0.68s)
[BUILD] Chan.Defs.Level.SameLevel
[OK] Chan.Defs.Level.SameLevel (0.64s)
[BUILD] Chan.Proofs.CanonicalTowerBase
[OK] Chan.Proofs.CanonicalTowerBase (1.85s)
[BUILD] Chan.Proofs.InterfaceLaws
[OK] Chan.Proofs.InterfaceLaws (3.70s)
[BUILD] Chan.Proofs.CanonicalTowerExistence
[OK] Chan.Proofs.CanonicalTowerExistence (1.36s)
[BUILD] ChanExplore.Step2477.Candidates
[OK] ChanExplore.Step2477.Candidates (4.50s)
[BUILD] ChanExplore.Step2477.StructureLaws
[OK] ChanExplore.Step2477.StructureLaws (1.66s)
[BUILD] ChanExplore.Step2477.Witnesses
[OK] ChanExplore.Step2477.Witnesses (8.11s)
DONE: 24 modules up to date.
BTC C9 L1 len=15 etp=some 10 C0_win=some 7
CROSSCHECK_PASS samples=38 totalChecks=527
  ```
- **镜像提交 SHA**：`归档提交完整 SHA 以收尾镜像脚本回执与本机回执行为准`（分支 `wip/fm-pre-research-mirror`，归档目录 `pre-research/fm-pre-2477-step2/`，同步脚本 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "2477-step2"`，详见 `logs/MIRROR.log`）。

### 8.2 日志与核心产物位置索引

- 构建日志：`logs/BUILD.log`、`logs/trunk-build.log`
- 公理清单日志（含全部公开与私有定理）：`logs/AXIOMS.log`
- 禁用词卫生日志：`logs/HYGIENE.log`
- 主干 56 文件固定提交校验与前后摘要对比：`logs/pinned.log`、`logs/BASELINE_DIFF.log`、`baseline-before.sha256`、`baseline-after.sha256`
- 测量原始输出：`logs/measure_2477.log`、`logs/measure_2477_extra.log`、`logs/witness_candidates.txt`、`logs/crosscheck_samples.txt`、`logs/crosscheck.log`
- 四步引文核对日志：`logs/citations.log`
- 镜像同步日志：`logs/MIRROR.log`

### 8.3 全部非主干产物清单与 SHA-256

（主干 56 文件摘要另见 `baseline-before.sha256` 与 `baseline-after.sha256`；本目录全部产物汇总见 `artifacts.sha256`。）

| 相对路径 | SHA-256 | 字节数 |
| :--- | :--- | ---: |
| `baseline-after.sha256` | `e0f3fc7613a9d65fb513f16d5ad480a43f3b84333cfe28b427bd02755bbe83b2` | 5291 |
| `baseline-before.sha256` | `e0f3fc7613a9d65fb513f16d5ad480a43f3b84333cfe28b427bd02755bbe83b2` | 5291 |
| `build_report.py` | `77616161ba8fca50172fb475afb017ab755bc270bf5f2b8be843808dc21942bc` | 59986 |
| `check_hygiene_and_baseline.py` | `a3eac35f54b0c64702912d950e61fb6b4445d2cfd5060242539102fe61bfd53a` | 5043 |
| `extract_theorem_statements.py` | `f52e6ca94b1940819f5fbea6ed156797b78f904c77f9fb5e2ffe6c57c4f5dce5` | 2381 |
| `formal_math/Chan.lean` | `c2e588730c8d7dacd0a55d7be2cea67b7ea2c2ba43fc2e5d652985dcefe0dbc7` | 33 |
| `formal_math/ChanExplore/Bench.lean` | `65560f4a3cce73d5635a0e1510cb1cdddba18df88119a01cda810a92ce7945b4` | 3421 |
| `formal_math/ChanExplore/BuildAnchor.lean` | `09722c367eb6ffc52e712e60edeb38d8c255e5266373c6fabc0667b47829c555` | 84 |
| `formal_math/ChanExplore/Examples.lean` | `e508655d24372d598b561ca7b85b3434d591ba557513e27a013f71220e683ed1` | 6094 |
| `formal_math/ChanExplore/Search.lean` | `75c0cb1c55449ea0b4a9085f73f72aa35f634b58c4e0188812fdf48f179ae847` | 2938 |
| `formal_math/ChanExplore/Step2477/AuditAxioms.lean` | `47da569e3664dcd9f603fcb5c25ef0ad0725401a6e2430c6734c7b24b3a50a2f` | 2392 |
| `formal_math/ChanExplore/Step2477/Candidates.lean` | `77d7b34686b758921767c3e6b9216c64c1cbc438935b339e4467bf3bf6f64aec` | 118916 |
| `formal_math/ChanExplore/Step2477/CrossCheck.lean` | `d1981832b4e141af0b6d997bb7343bc2ece1416b0c6c0fd85afa08c0602c4cef` | 34266 |
| `formal_math/ChanExplore/Step2477/StructureLaws.lean` | `c66c0edf67f9038a768cd537239cf39a903367b7dc5903314d3936237ebc02bb` | 39364 |
| `formal_math/ChanExplore/Step2477/Witnesses.lean` | `92f34ea20c327cf844e54edb2b46c52b1c511e92d8c5ed4c13667ed8d5ce2c9a` | 23143 |
| `formal_math/ChanExplore.lean` | `a0758fe55f5d08e23ce852ffdd8ff9c3735783f24cce12c2fbf66f7e5b2948e0` | 5792 |
| `formal_math/ChanTest/Fm10bChoiceCases.lean` | `19e6f82f71e8c96afad651185974d0fe90b515201bcc73bb8378a2f64564e58a` | 9769 |
| `formal_math/ChanTest/Fm10bChoiceSignal.lean` | `15c16879dc72e9e7360b497c641b6a15e495df298a038e54b7fe12f88b371f84` | 16458 |
| `formal_math/ChanTest/Fm10bParity.lean` | `2a82d17f948ee7b1cfd9baa4ff49d947439224bd96620bdc7f3dd2304f935fa6` | 12913 |
| `formal_math/ChanTest/Fm10bPerfect.lean` | `efa81296e804d95f7cbbc1bda2a5901a530189149640062dd8f2d8a93c42c2f2` | 7263 |
| `formal_math/ChanTest/Probe.lean` | `93bcca6e60a29a61072badb2f763e24e5a25586fab60563e915574b9c287acdd` | 154 |
| `formal_math/lake-manifest.json` | `75988a86b1c609f9605aa8a4c7a3c4884d0bc0fe8cd8468f03341cccc3f83245` | 3122 |
| `formal_math/lakefile.toml` | `3c683bebc4fbf65cd8e05f106a96649f5feb84d0fa750f7c5af246e13fd62688` | 622 |
| `formal_math/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` | 25 |
| `generate_crosscheck.py` | `9cdd0399d3b07be44b67b26aedd480e5148289ee2da54abdc54091891b2c3099` | 13136 |
| `lean.sh` | `04d9f3f48606db4f35e1a3145f602594e62642cfa338a61b14f6b5d0c14d9be4` | 465 |
| `logs/AXIOMS.log` | `561e652bbdbfc4a9f5833759f90262866f06785ce77c14c2f7ef96261beec4b3` | 49224 |
| `logs/BASELINE_DIFF.log` | `a86ce2203a34818b0420a972be8d019808ecd6093405ce3fe346e48f75e1f7a8` | 36 |
| `logs/BUILD.log` | `aafd6a70a37e3e779951f525765bb1aae69d7288c95467609ddc87e56e98b927` | 1863 |
| `logs/HYGIENE.log` | `33013b2e5145348e293537e6945b1331613a8c6d7d8ae893f50b1e2575918213` | 392 |
| `logs/btc-segs.txt` | `774bcd091634ac4ccbd370da2221646f39bc369dec007beb5b67e0f8cfa784eb` | 2107 |
| `logs/citations.log` | `f6e7f02d8805c5d1721f47c9d397e02e82c5c9c22400174b18cce1eb6b13f394` | 12401 |
| `logs/crosscheck.log` | `15e1ce1102e4172fe826501fb2a586ddfdbf20fdec5c6cee0f5f58eebf4a3cbd` | 86 |
| `logs/crosscheck_samples.txt` | `b97644ca69195aab0911bf07ec343f2929f27c2f1f8d0c29452becbe4292f3ff` | 13632 |
| `logs/measure_2477.log` | `5a9c747f703d1bf090501275b9d7f36c344e311171ccb7c761a72de3e8022e33` | 141251 |
| `logs/measure_2477_extra.log` | `58560be9287617afa523feee87f80dec74abd88b156af13e770e717789726cfe` | 25144 |
| `logs/pinned.log` | `e5916913284129351b0b1e3246c23d6ca326510004760fee1952ff27ac3f5977` | 2451 |
| `logs/trunk-build.log` | `21dd4c6e989895d5afafcdcd90af411b3338a39113ad8027329dff9d8da1e914` | 1518 |
| `logs/witness_candidates.txt` | `2e2dce27a02afb74c39acdc22a97d338a5d69e9468ccfca6e1894035499c31c3` | 9598 |
| `measure_2477.cpp` | `c9068e30097f3ec9887f626e7f237f2d4009d2906dab6b90bbd3a40ef5ef7451` | 69631 |
| `measure_2477.cpp.txt` | `c9068e30097f3ec9887f626e7f237f2d4009d2906dab6b90bbd3a40ef5ef7451` | 69631 |
| `rebuild.py` | `9491f400fcb8aac830a34389b2be012843aa252d56511b5a6e9331ce8364053f` | 2376 |
| `verify_citations.py` | `da2e6eb1001027a5b740467f13ed3f158dc9e66471846ef1951ce56add5cc98e` | 3946 |

本地归档回执：镜像提交 SHA 为 `d37532519db02f6cbc084737fbcc8d4cd172d85d`。该提交已核对包含上述报告正文、全部新 Lean 源码、测量代码文本副本、主干 56 文件摘要与全部日志；本回执行在推送后补记。
