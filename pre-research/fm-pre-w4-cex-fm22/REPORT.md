# FM-22（#2667）陈述草稿非作者反例先行核验报告

可冻结 12 条，须改 0 条，须删 0 条，建议追加 0 条。

## 1. 元信息与输入核验

- 目标票：`Newchanlun/NewChanlun#2667`（FM-22，M7 `Chan/Defs/Level/CarryNine` 默认九段进位规则）
- 任务书：`pack/w4-stmts/briefs/CEX-FM-22.md`（提交 `2257c065a1e9b41f974be221ab6dacb0cfade265`），SHA-256 `d434d9f610074f68257a008ce0b0997214425ae79cddf5be8070feeecb51e708`（核对一致）
- 待核陈述草稿：`pack/w4-stmts/draft/Fm22Stmts.lean`（提交 `5a58a1949e275feb0a1a73d96ed1fc588e8c8d87`），SHA-256 `e4bd960c50a37c774b2a58c53f17d6b97398edf95117ca96cd0bc83e7f524394`（核对一致，12 条定理与 3 个辅助定义）
- 待核见证草稿：`pack/w4-stmts/draft/Fm22Witnesses.lean`（提交 `5a58a1949e275feb0a1a73d96ed1fc588e8c8d87`），SHA-256 `092caeb91f69ffcfeab6effcab121ef537a3cb560c0b56ce9604c0595935f63e`（核对一致，8 条见证与 9 个辅助定义）
- 起草报告：`pre-research/fm-pre-w4-draft-fm22/REPORT.md`（分支 `wip/fm-pre-research-mirror`，提交 `7ee55a3ab8c01b76d719e68b02cbcc5c408e3d3d`，SHA-256 `f48a1eecaabe0e0f8e9c6759b05e73040649c3f9ec1cb4c05e7e98b0ad1ab734`）
- 主干基线：`93e86d558563463f1765b880ae1eb91b454ee6b6`
- 核验立场：独立进程非作者核验，不沿用起草方结论与实算脚本；开工前已先卸载上一个失败工位遗留在 OrbStack 内的 packages 挂载点并删除重建两个任务目录，全部类型检查、公理检查、平凡战术探针、Python 穷举与 Lean 内核复核均独立重跑。
- 禁用构造与命名碰撞核查：`Fm22Stmts.lean` 与 `Fm22Witnesses.lean` 均零 `native_decide`、零 `axiom`、零 `unsafe`、零 `implemented_by`、零局部 `set_option`、零 `#eval`、零 `extern`、零 `partial`；32 个顶层声明与基线 `Chan/`、`ChanTest/` 零重名冲突。两文件在基线 `93e86d558563463f1765b880ae1eb91b454ee6b6` 上均以退出码 0 通过 `lake env lean`（`Fm22Stmts.lean` 仅报 12 处 `sorry` 警告，`Fm22Witnesses.lean` 零警告）。

## 2. 「主干已有」两行独立核查

经直接读取主干源码并用 `lake env lean` 做 `#check` 与 `#print axioms`（见 `logs/check_baseline.log`），起草方登记为主干已有的两项均**属实**，无缺陈述，前提均未比票面收窄：

| 票面项 | 主干声明 | 实读签名与定义覆盖 | 额外前提 | 公理依赖 | 核查结论 |
|---|---|---|---|---|---|
| 第 1 项（五条接口律） | `Chan.Proofs.InterfaceLaws.carryNine_interfaceLaws`（`InterfaceLaws.lean:1667`）、`carryNine_default_interfaceLaws`（`:1676`）及五条分拆子句定理（`:1352, :1375, :1402, :1407, :1481`） | 展开为主干 `Chan.Defs.Level.InterfaceLaws`（`Rule.lean:141`），经 `checkStageInterfaceLaws` 全称量化任意宇宙 `u` 的线性序价格载体、任意层深 `k`、任意一般段列 `xs ys : List (Seg A)`（不要求方向交替）、任意严格保序嵌入 `f`、任意历史 `past` 与任意下标 `i j`，覆盖边界合约、成核要求、序嵌入不变、镜像对偶不变、已确认前缀稳定五条律 | 无 | `propext`, `Classical.choice`, `Quot.sound`（无 `sorryAx`） | 属实，完全覆盖 |
| 第 7 项（规则级唯一占优） | `Chan.Proofs.CanonicalTower.carry_det_param`（`CanonicalTowerExistence.lean:174`）、`carry_det`（`:206`），另附规范塔存在唯一 `localCanonical_carry_param_unique`（`:222`）、`localCanonical_carry_default_unique`（`:227`）、`canonicalUniqueSpec_carry_default`（`:298`）、`closed_unique_carry`（`:346`） | 展开为主干 `Chan.Defs.Level.DeterministicRule`（`Rule.lean:201`），对任意宇宙 `u`、全部 `CarryNineParams` 与默认档、任意层深、任意一般段列、任意历史与起点 `i`，只要 `ends ≠ []` 则占优块尾恰有 1 个；规范塔存在性亦已在同文件证毕 | 无 | `propext`, `Classical.choice`, `Quot.sound`（无 `sorryAx`） | 属实，完全覆盖 |

## 3. 12 条一般陈述逐条核验表（`Fm22Stmts.lean`）

| 序号 | 定理名（`Chan.Proofs.CarryNineBasics`） | 对应票面项 | 类型检查 | 前提可满足 | 语义与空洞核查 | 独立穷举反例数 | 平凡探针一步闭环 | 判定 |
|---:|---|---|---|---|---|---:|---|---|
| 1 | `carryNine_carryBounded` | 第 2 项 | 通过 | 无 Prop 前提（覆盖 8 组参数档） | 精确对应 `CarryBoundedProp` 与 `p.carryBound`（9/10）；内核证毕 8 档全紧，非空洞 | 0 | 无（6 战术全败） | 可冻结 |
| 2 | `carryNine_default_carryBounded` | 第 2 项 | 通过 | 无前提 | 默认档单核连续延伸界 9，与 `BlockLengthBounded` 区分清楚 | 0 | 无（6 战术全败） | 可冻结 |
| 3 | `firstBreakOrExpand_true_eq_departureIndex` | 第 3 项 | 通过 | 无 Prop 前提（`Type 0` 与主干一致） | 离线 `requireThird = true` 档与最大延伸枢 `departureIndex?` 及 `hasExpansionAfter` 逐点相等，切点恒为 `z.stop`；空列/越界两边同为 `none`，非空输入大量命中，非空洞 | 0 | 无（6 战术全败） | 可冻结 |
| 4 | `firstOnlineBreakOrExpand_true_eq_departureIndex` | 第 3 项 | 通过 | 无 Prop 前提（`Type 0` 与主干一致） | 在线 `requireThird = true` 档与 `departureIndex?` 切点一致，且因首次命中前缀仅余 1 段无法成后核，第二分量恒为 `false`；非空洞 | 0 | 无（6 战术全败） | 可冻结 |
| 5 | `firstBreakOrExpand_false_eq_true_of_zigzag` | 第 3 项 | 通过 | 可满足（含正常折线与带退化点段折线） | 离线 `requireThird = false` 与 `true` 档在 `Zigzag P` 上逐输入相等；非交替路径（3,072 例）与严格交替非共端 `AltSeq`（`altNonJoined`）均分离两档，交替与共端两条件皆不可省 | 0 | 无（6 战术全败） | 可冻结 |
| 6 | `earlyTimingPullback_implies_third_and_zZone_expansion` | 第 4 项 | 通过 | 可满足（`pullback7` 等，内核实证） | 结论在原段列 `xs`（非截断 `xs.take j`）上给出 `j ≤ xs.length`、主干正式第三类事件 `z.thirdAt d xs k = true`、首成核 `firstSeedFrom xs (k + 1) = some n` 及按 `zZone` 的扩展关系，完全合票面 | 0 | 无（6 战术全败） | 可冻结 |
| 7 | `carryNine_upgrade_cases` | 第 4 项 | 通过 | 可满足（途径一 `flat9`、途径二 `pullback7` 两支均有实证） | 全部参数档 `carryClass = some 1` 分流为九段进位或途径二（含 `blockExtWithin` 门）；两支实算零重叠，非空洞 | 0 | 无（6 战术全败） | 可冻结 |
| 8 | `standardUp_not_upgrade` | 第 5 项 | 通过 | 可满足（100 种不同序型，含等号边界） | `StandardUpPrices` 在 8 价位完全穷举 1,890 组（覆盖任意线性序全部 100 种序型），全部 8 组 `CarryNineParams` 及任意 `j` 均不判升级；非窄至单形、不含升级反例 | 0 | 无（6 战术全败） | 可冻结 |
| 9 | `standardUp_zZone_separated_and_default_ordinary` | 第 5 项 | 通过 | 可满足（同上） | 前枢 `[0, 4)` 与后枢 `[4, 7)` 存在，全包络 `zone` 为 `.expansionUp` 而 `zZone` 为 `.separatedUp`（`expandsWith = false`），默认规则起点 0 恰在 `j = 4` 给 `some 0` 其余为 `none` | 0 | 无（6 战术全败） | 可冻结 |
| 10 | `carryNine_depthShiftAgreement` | 第 8 项 | 通过 | 无 Prop 前提（覆盖 8 组参数档与全部 `k`） | 实读 `CarryNine.lean:181-186`，`rank` 与 `confirmed` 深度参数均为 `_`；加强版深度无关性，非空洞 | 0（定义核查） | 无（6 战术全败） | 可冻结 |
| 11 | `carryNine_depthShiftRank` | 第 8 项 | 通过 | 无 Prop 前提（覆盖 8 组参数档与全部 `k`） | 精确对应票面第 8 项要求的 `Chan.Proofs.LevelTowerBasics.DepthShiftRank r r k` | 0（定义核查） | 无（6 战术全败） | 可冻结 |
| 12 | `carryNine_local_canonical_restart_cuts_iff` | 第 8 项 | 通过 | 可满足（`flat9Tower`, `k = 1`，内核实证） | 主干 `Chan.Proofs.LevelTowerBasics.local_canonical_restart_cuts_iff` 的直接特化，消去 `DepthShiftRank` 前件，完全合票面第 8 项 | 0（直接特化） | 无（6 战术全败） | 可冻结 |

## 4. 独立穷举与对抗搜索总表

所有搜索由独立编写的 `scripts/cex_search.py` 与 `scripts/cex_extra.py` 从主干定义重新实现并执行，关键边界与新发现均经 `scripts/lean_cross_audit.lean` 在 Lean 4 内核（`decide +kernel`）交叉复核。

| 编号 | 穷举或搜索域 | 界与覆盖特征 | 样本与检验规模 | 有效命中数 | 反例数 |
|---|---|---|---|---:|---:|
| A | 一般 `List (Seg P)`（全量穷举） | 价位 `{0, 1}`，长 0 至 6（6 种合法段型含退化点段 `[0,0]`/`[1,1]`、非交替、跳空），`seed ∈ [0, L+1]`，全部 8 档 `CarryNineParams`（长 0 至 5，`i ∈ [0, L+1]`） | 55,987 条段列（其中 169 条为含退化段的 `Zigzag`）；436,700 次扫描器对拍；507,616 次 `CarryBounded` 检验 | 扫描器 T 档命中 6,768 次 | 0 |
| B | `Zigzag P`（含退化 `lo = hi` 段，全量穷举） | 价位 `{0, 1, 2}`，长 0 至 7，允许点段且相邻严格反向共端，`seed ∈ [0, L+1]` | 2,849 条 `Zigzag`；23,420 次扫描器检验 | 扫描器 T 档命中 1,396 次；长 7 途径二命中 166 次 | 0 |
| C | 共端路径基准（独立全量重跑） | 价位 `{0, 1, 2, 3, 4}`，长 0 至 7，相邻价位不等（含交替与非交替），多起点 `seed` | 109,225 条路径（其中 17,963 条严格交替）；557,510 次多起点扫描器检验 | `seed = 0` T 档命中 20,140 次；在线与离线分离 4,970 次；非交替 F/T 分离 3,072 次；长 7 途径二命中 4,970 次 | 0 |
| D1 | 3 价位严格交替折线（全量穷举） | 价位 `{0, 1, 2}`，长 0 至 11，全部 8 组 `CarryNineParams`，含 `i = 0, 1, L, L+1` | 1,967 条折线；35,144 次 `CarryBounded` 检验 | 升级命中 18,808 次（九段 18,808，途径二 0，重叠 0）；8 档最大延伸恰达 9/10 | 0 |
| D2 | 4 价位严格交替折线（全量穷举） | 价位 `{0, 1, 2, 3}`，长 0 至 10，全部 8 组 `CarryNineParams`（`i = 0`）及扫描器在线/离线 F/T 档 | 32,418 条折线；259,344 次 `CarryBounded` 检验 | 升级命中 182,264 次（九段 156,164，途径二 26,100，重叠 0）；途径二命中 6,442 次；8 档最大延伸恰达 9/10，最大总块长全达 10 | 0 |
| E | `StandardUpPrices`（有限模型完全穷举） | 价位 `{0..7}^8` 上全部满足 `StandardUpPrices` 的 8 元组（因 `carryNineRule` 满足序嵌入不变性，该集合覆盖任意线性序 `P` 上全部序型）；测全部 8 组 `CarryNineParams` 与 `j ∈ [0, 9]` | 1,890 组（归约为 100 种互不同构的序型） | 全包络 `.expansionUp`、教义外缘 `.separatedUp`、默认规则仅 `j = 4` 给 `some 0` 全部 1,890/1,890 成立 | 0 |
| F | 乱填字段与对抗模糊测试 | 长 0 至 15、价位 0 至 6，随机方向、退化点段、随机合法 `entry`/`exit` 与随机 `Span`、非交替、跳空、前导加九段、越界 `seed`/`i`/`j`，全部 8 组 `CarryNineParams` | 40,000 组对抗样本 | 扫描器 T 档命中 1,853 次（在线离线分离 519 次）；途径二命中 679 次；升级命中 44,942 次（九段 23,498，途径二 21,444，重叠 0） | 0 |

## 5. 逐专题核查细则

### 5.1 第 2 项：块内连续延伸界

- 定义核对：`CarryBoundedProp r bound`（`Rule.lean:177`）要求对任意层深、段列、历史与起点 `i`，`r.ends` 给出的每个合法块尾 `j` 都满足 `i + 3 ≤ j` 且 `blockExtWithin bound (xs.extract i j) = true`（块内任一起点的单核连续延伸 `extRun` 不超过 `bound`）。`CarryNineParams.carryBound`（`CarryNine.lean:42`）在 `.mayIncludeFirst` 档取 9，在 `.requireEntry` 档取 10。
- 结构理由：在 `carryClass`（`CarryNine.lean:144-160`）中，途径二分支显式检查 `blockExtWithin p.carryBound (xs.extract i j)`；其余分支均有 `j ≤ seed + 9`。对 `s ≥ seed` 剩余长度不超过 9；对 `carryStart p i ≤ s < seed` 因 `firstSeedFrom` 极小性不成核故 `extRun = 0`；在 `.requireEntry` 档中若 `s = i` 且 `seed = i + 1` 则块总长至多 10，若 `seed ≥ i + 2` 则 `CanSeedCenter xs (i + 1) = false`，进而 `extRun` 在 `i` 处至多为 3（因为若延伸至第 4 段，则第 4 段与前 3 段核的交必落入后 3 段的交，与 `i + 1` 不成核矛盾）。
- 紧性复核：`Fm22Witnesses.lean` 的三条见证（`default_carryBound_tight_at_9`、`requireEntry_carryBound_tight_at_10`、`default_blockLength_exceeds_9_with_lead`）均过内核；我方进一步在 `lean_cross_audit.lean` 的 `all8Params_carryBound_tight` 中以 `decide +kernel` 验证全部 8 组 `CarryNineParams` 的 `p.carryBound` 均紧。

### 5.2 第 3 项：扫描器与离开下标

- 参数与等价双方：
  - `firstBreakOrExpand?`（`CarryNine.lean:85`）与 `firstOnlineBreakOrExpand?`（`:109`）的第三个参数 `requireThird : Bool` 决定档位：T 档为 `true`，F 档为 `false`。
  - 经 `#check` 核实，两函数在主干中的价格类型均为 `P : Type`（`Type 0`），草稿三条陈述取 `{P : Type}` 与主干严格对齐。
  - `firstBreakOrExpand_true_eq_departureIndex` 把离线 T 档对齐到 `(Center.window? xs seed (seed + extRun xs seed)).bind fun z => (z.departureIndex? .up xs <|> z.departureIndex? .down xs).map fun k => (z.stop, hasExpansionAfter xs z k)`。因 `k = z.stop - 1` 时 `leave ∈ z.cover` 必与核重叠（`gap = false`，`cutEnd = k + 1 = z.stop`），而 `k = z.stop` 时 `thirdShapeAt` 要求 `leavesUp`/`leavesDown`（`gap = true`，`cutEnd = k = z.stop`），故切点恒为 `z.stop`。
  - `firstOnlineBreakOrExpand_true_eq_departureIndex` 把在线 T 档对齐到同一 `departureIndex?` 的 `(z.stop, false)`。因 `thirdAt` 仅读取下标至多 `k + 1` 且首次命中前缀长为 `k + 2`，该前缀中 `k + 1` 之后仅余 1 段无法成 3 段后核，故 `hasExpansionAfter` 恒为 `false`。
  - `firstBreakOrExpand_false_eq_true_of_zigzag` 在 `z : Zigzag P` 上断言离线 F 档与 T 档逐输入相等。
- 边界与非空洞：空列、单元素、`seed ≥ xs.length`、不成核时两端均返回 `none`；非空输入在独立穷举中产生数万次真实命中（且在线与离线第二分量在 4,970 条路径上真实分离），故非空洞。在非交替路径（3,072 例）及严格交替但非共端的 `AltSeq`（见 `lean_cross_audit.lean` 的 `altNonJoined_separates_false_vs_true`）上 F 档与 T 档均分离，说明 `Zigzag P` 的交替与共端两项前提均不可省。

### 5.3 第 4 项：途径二

- 前提可满足：`pullback7`（`seed = 0, j = 7`）使 `earlyTimingPullback = true` 且 `carryClass = some 1`；`flat9` 使九段分支 `carryClass = some 1`；全部经内核实证。
- 主干声明对应：结论中的「正式第三类事件」用的是主干 `Chan.Defs.Center.thirdAt`（`Center.lean:138`），且量化在原段列 `xs` 而非截断前缀 `xs.take j` 上；「按 `zZone` 为扩展关系」直接展开 `expandsWith`（`CarryNine.lean:70`）为 `relPos z.zZone next.zZone = .expansionUp ∨ relPos z.zZone next.zZone = .expansionDown`。
- 截断还原安全性：因 `Center.window? (xs.take j) n j = some next` 强制 `j ≤ xs.length` 且 `n + 3 ≤ j`，又 `k + 1 ≤ n`，故 `z.stop + 1 ≤ k + 2 < j`，`firstShapeIndex?` 与 `firstSeedFrom` 在 `[0, j)` 内读取的全部位置与原段列 `xs` 完全一致，穷举 11,000+ 命中零反例。

### 5.4 第 5 项：标准上涨折线

- `StandardUpPrices`（`Fm22Stmts.lean:38-41`）定义七段「下上下上下上下」共端折线的 10 条序条件：前 7 条保证七段严格交替，后 3 条中 `p3 ≤ p0`、`p7 ≤ p4` 分别是 `[0, 3)` 与 `[4, 7)` 成核的充要条件，`max p0 p2 < min p5 p7` 恰好等价于 `z1.zZone` 与 `z2.zZone` 构成 `.separatedUp`（而 `s3` 自动延伸前枢至 `[0, 4)` 并拉高全包络 `z1.zone.hi = p4 > p5 ≥ min p5 p7` 使全包络判为 `.expansionUp`）。
- 宽窄评估：
  - 未窄到单一形状：在 `{0..7}^8` 完全穷举得 1,890 组、归约为 **100 种互不同构的序型**（包含 `p3 = p0`、`p7 = p4` 等紧边界）。
  - 未宽到含升级折线：在全部 100 种序型与全部 8 组 `CarryNineParams` 上零升级反例，两条陈述全量成立。
  - 边界说明（重要）：若在经典七段上涨折线前额外拼入一段向上进入段（例如八段折线 `[0, 10, 6, 9, 7, 20, 16, 19, 17]`），默认档 `CarryNineParams.default` 因 `entry := .mayIncludeFirst` 会把首段向上段吸收入前枢 `[0, 5)`，使 `z.a.dir = .up`，从而将离开段 `7->20` 纳入 `z.zSegs` 与 `z.zZone`，导致 `earlyTimingPullback = true` 且 `carryClass = some 1` 判为升级（内核已证 `standardUp8_with_up_entry_upgrades_under_default`）；仅 `.requireEntry` 档在该八段折线上不判升级。因此 `StandardUpPrices` 限定首段向下的七段构型不是随意收窄，而是默认 `.mayIncludeFirst` 规则下「标准两枢上涨折线不判升级」成立的实质几何边界。

### 5.5 第 8 项：塔的移位

- 实读 `CarryNine.lean:168-186`：`carryScore` 函数签名不含深度参数；`carryNineRule p` 的 `rank` 与 `confirmed` 均以 `_` 忽略第一个层深参数。故 `DepthShiftAgreement` 与 `DepthShiftRank` 对全部 8 组 `CarryNineParams` 与任意平移量 `k` 均无条件成立。
- 实读 `LevelTowerBasics.lean:980-987`：`carryNine_local_canonical_restart_cuts_iff` 逐参数对齐 `Chan.Proofs.LevelTowerBasics.local_canonical_restart_cuts_iff`，仅将 `r` 与 `restart` 均特化为 `carryNineRule.{u} p` 并省去可由 `carryNine_depthShiftRank p k` 直接提供的 `hshift` 前件。前提在非空规范塔 `flat9Tower`（`k = 1`）上可满足（内核已证 `flat9Tower_restart_premise_sat`）。

### 5.6 第 6、9 项未决理由独立复核

- **第 6 项（九段进位区间 `[4015, 4122]` 内核判例）**：独立核查 `formal_math/sources/cases/fm60a/`（`inventory/cases.jsonl`、`inventory/classification.jsonl`、`author-statements/kernel-cases.jsonl`、`market/raw-manifest.json`、`market/cases-digitized.jsonl`）及 `docs/chanlun/text/blog/056-第56课.md`、`057-第57课.md`、`docs/chanlun/text/chan99/0046-第二十五节 具体走势的分析.md`、`docs/chanlun/mineru/`。确认：
  1. `FM60A-017` 至 `FM60A-021` 全部明确登记 `data_status: "仓内没有"`，其中 `FM60A-020` 与 `FM60A-021` 登记 `status: "依赖图片"`；
  2. `market/windows/` 中 12 例已数字化窗口仅含日线/周线/月线（`FM60A-038.csv` 为上证日线，虽含 2007-05-30 当日日线，但不含 1 分钟 OHLC）；
  3. 第 56、57 课正文与答疑仅字面提及 4087、4122、4077、4015（及答疑网友提及 4027）等少数点位，不含 0 至 10 线段的完整端点价位与时刻表，且 057:42 字面「10 个线段」与算式九项（12 至 910）存在原文计数出入。
  4. 结论：登记为未决、不用手编数据顶替完全属实。
- **第 9 项（「连接段最完美」的第二准则）**：全仓检索 `Chan/` 确认 `GlobalPref`、`GlobalPrefLaws`、`IsGlobalCanonical`、`IsGlobalCanonicalBy` 仅作为抽象偏好接口定义于 `Chan/Defs/Level/Canonical.lean:57-91`，无具体偏好族声明；按票面与总计划第 5.2 节登记为开放项属实。

## 6. 平凡战术探针全表

逐条单独把 `Fm22Stmts.lean` 中每条定理的 `sorry` 替换为单一战术（`rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`）并跑 `lake env lean`（完整原始输出见 `logs/tactic_probes.log`）：

| 定理名 | `rfl` | `decide` | `simp` | `omega` | `grind` | `aesop` | 空洞判断 |
|---|---|---|---|---|---|---|---|
| `carryNine_carryBounded` | 失败 | 失败 | 失败 | 失败 | 失败 | 失败 | 非空洞 |
| `carryNine_default_carryBounded` | 失败 | 失败 | 失败 | 失败 | 失败 | 失败 | 非空洞 |
| `firstBreakOrExpand_true_eq_departureIndex` | 失败 | 失败 | 失败 | 失败 | 失败 | 失败 | 非空洞 |
| `firstOnlineBreakOrExpand_true_eq_departureIndex` | 失败 | 失败 | 失败 | 失败 | 失败 | 失败 | 非空洞 |
| `firstBreakOrExpand_false_eq_true_of_zigzag` | 失败 | 失败 | 失败 | 失败 | 失败 | 失败 | 非空洞 |
| `earlyTimingPullback_implies_third_and_zZone_expansion` | 失败 | 失败 | 失败 | 失败 | 失败 | 失败 | 非空洞 |
| `carryNine_upgrade_cases` | 失败 | 失败 | 失败 | 失败 | 失败 | 失败 | 非空洞 |
| `standardUp_not_upgrade` | 失败 | 失败 | 失败 | 失败 | 失败 | 失败 | 非空洞 |
| `standardUp_zZone_separated_and_default_ordinary` | 失败 | 失败 | 失败 | 失败 | 失败 | 失败 | 非空洞 |
| `carryNine_depthShiftAgreement` | 失败 | 失败 | 失败 | 失败 | 失败 | 失败 | 非空洞（定义展开后因深度参数为 `_` 成立，属目标性质本身） |
| `carryNine_depthShiftRank` | 失败 | 失败 | 失败 | 失败 | 失败 | 失败 | 非空洞（同上，对应票面第 8 项目标） |
| `carryNine_local_canonical_restart_cuts_iff` | 失败 | 失败 | 失败 | 失败 | 失败 | 失败 | 非空洞（直接特化主干重起定理） |

结果：12 条定理在 6 种单一平凡战术下均无一步闭环，无空洞通过。

## 7. 见证文件核验（`Fm22Witnesses.lean`）

已独立重跑 `lake env lean`（退出码 0，零警告）并执行 `#print axioms`（见 `logs/check_witness_axioms.log`），全部 8 条见证均无 `sorryAx` 且无 `Lean.ofReduceBool`：

| 见证定理名 | 对应项 | 公理依赖 | 陈述真实性核对 | 文档串与手给输入核查 |
|---|---|---|---|---|
| `default_carryBound_tight_at_9` | 第 2 项 | `propext`, `Quot.sound` | 属实，紧性见证准确 | 文档串与陈述一致；`flat9Segs` 未明写为手给合成输入 |
| `requireEntry_carryBound_tight_at_10` | 第 2 项 | `propext`, `Quot.sound` | 属实，紧性见证准确 | 文档串与陈述一致；`flat10Segs` 未明写为手给合成输入 |
| `default_blockLength_exceeds_9_with_lead` | 第 2 项 | `propext`, `Quot.sound` | 属实，前导 1 段加 9 段同核，分离 `CarryBounded 9` 与 `BlockLengthBounded 9` | 文档串与陈述一致；`leadPlusNineSegs` 未明写为手给合成输入 |
| `scanner_online_vs_offline_hasExp_sep` | 第 3 项 | `propext` | 属实，在线与离线 T 档第二分量分离 | 文档串略宽：写明 `departureIndex? .down` 为 `some 3`，陈述体写的是 `.up <|> .down = some 3`（内核复核确为 `.up = none`、`.down = some 3`）；`pullback7Segs` 未明写为手给输入 |
| `scanner_nonAlt_false_vs_true_sep` | 第 3 项 | `propext` | 属实，非交替路径分离 F 档与 T 档 | 文档串略宽：第一合取项写 `(Center.window? ...).bind (...) = none`，单看未显式断言最大延伸枢存在（但第三合取项迫使该窗非空；内核复核确为 `z.stop = 3`）；`nonAlt7Segs` 未明写为手给输入 |
| `pullback_witness_third_and_zZone` | 第 4 项 | `propext`, `Quot.sound` | 属实，途径二正例与三卖、`zZone` 扩展均对齐 | 文档串与陈述一致；`pullback7Segs` 未明写为手给输入 |
| `standardUp_example_not_upgrade_and_uptrend` | 第 5 项 | `propext`, `Quot.sound` | 属实，经典例分离 `zone` 与 `zZone` 且 `classifyTrend = some .uptrend` | 文档串两处略宽：(1) 写「途径二为假」，陈述体仅验 `j = 7`（内核复核 `j < 12` 均假）；(2) 写「由该两枢构成的 `Finished`」，陈述类型只写 `b.centers.length = 2` 未暴露 `b.centers = [z1, z2]`（虽证明体确由 `[z1, z2]` 构造）；`standardUp7Segs` 未明写为人工示例输入 |
| `default_multiple_upgrades_ranked_uniquely` | 第 7 项 | `propext`, `Quot.sound` | 属实，展示 `score = 2` 胜出 `score = 1` 与 `0` | 文档串与陈述一致；`multiUpgrade8Segs` 未明写为手给输入 |

## 8. 阻断与替换签名

按封闭阻断清单（有反例、前提不可满足、与票面对应项意思不符、类型检查不过）逐项核查：

- 阻断条数：0 条。
- 替换签名：无。因此未改写 `Fm22Stmts.lean` 与 `Fm22Witnesses.lean`。

## 9. 建议追加的签名

- 建议追加条数：0 条。
- 说明：第 1 项与第 7 项经核确由主干完整覆盖，无需补写陈述；第 3 项的在线版 F/T 在 `Zigzag P` 上相等（`firstOnlineBreakOrExpand? z.val.items seed false = firstOnlineBreakOrExpand? z.val.items seed true`）是第 5 条陈述沿前缀的直接推论，且票面未单列，留作观察记录而不额外扩充冻结面。

## 10. 观察

1. **标准上涨折线的 8 段边界现象**：在经典 7 段上涨折线前拼入 1 段向上进入段形成 8 段折线 `[0, 10, 6, 9, 7, 20, 16, 19, 17]` 时，默认规则 `CarryNineParams.default`（`entry := .mayIncludeFirst`）会把首段向上段吸收入首枢 `[0, 5)`，使 `z.a.dir = .up`，从而把向上离开段 `7->20` 计入 `z.zSegs` 与 `z.zZone`，结果在 `j = 8` 触发途径二并判为升级（`ends = [(5, 0), (8, 2)]`）；只有切换到 `entry := .requireEntry` 时才不升级（`ends = [(5, 0)]`）。该现象已在 `scripts/lean_cross_audit.lean` 的 `standardUp8_with_up_entry_upgrades_under_default` 以 `decide +kernel` 证毕，说明 `StandardUpPrices` 取 7 段首段向下构型是默认规则下不判升级的真实几何边界。
2. **`Zigzag P` 的共端条件不可省**：起草方仅在非交替路径 `nonAlt7Segs` 上分离了扫描器 F 档与 T 档。我方另在 `scripts/lean_cross_audit.lean` 的 `altNonJoined_separates_false_vs_true` 构造并经内核验证了一条严格交替但非共端的 `AltSeq Nat`（第 4 段向上跳空离开后第 5 段回触核上沿），其离线与在线 T 档均为 `none` 而 F 档均为 `some (4, true)`，说明 `firstBreakOrExpand_false_eq_true_of_zigzag` 中 `Zigzag P` 的交替与共端两项前提均不可放松。
3. **延伸界 8 档全紧性**：除起草方见证的默认档（9）与 `reqEntryParams`（10）外，我方独立穷举与内核定理 `all8Params_carryBound_tight` 确认全部 8 组 `CarryNineParams` 均精确达到各自的 `p.carryBound`（4 组 `.mayIncludeFirst` 全达 9，4 组 `.requireEntry` 全达 10），且 4 价位全量穷举中 8 组参数的总块长均可达 10（即使 `searchLead = false` 与 `.mayIncludeFirst` 亦可由途径二超过 9）。
4. **见证文件入库前的文档串微调建议（非阻断）**：`Fm22Witnesses.lean` 的 8 条见证全部经内核通过且无 `sorryAx`，建议入库进 `ChanTest/` 时做两项小修：(a) 在模块头或 7 组输入定义旁注明其为手给构造输入（`standardUp7Segs` 注明出自 #2296 裁定书 V4-2 人工示例），避免误读为实盘数据；(b) 把第 7 节指出的 3 处略宽文档串（`scanner_online_vs_offline_hasExp_sep`、`scanner_nonAlt_false_vs_true_sep`、`standardUp_example_not_upgrade_and_uptrend`）收紧到与陈述类型逐项对应，或相应把陈述体补全。
5. **在线 F/T 在 `Zigzag` 上的一致性**：在 32,418 条 4 价位严格交替折线上 `firstOnlineBreakOrExpand?` 的 F 档与 T 档零失配，因其前缀仍为 `Zigzag`，故是 `firstBreakOrExpand_false_eq_true_of_zigzag` 的直接推论。

## 11. 环境、磁盘读数（`df -h`）与清理

宿主机（macOS Apple Silicon，原始读数见 `logs/df_host.txt`）：
- `/`（`/dev/disk3s1s1`）：总 926Gi，可用 58Gi（`/System/Volumes/Data` 已用 823Gi，使用率 94%）
- `/Volumes/AgentStorage`（`/dev/disk7s1`）：总 931Gi，已用 906Gi，可用 26Gi（使用率 98%）
- `/Users/silencehan/OrbStack`：总 113Gi，已用 58Gi，可用 55Gi（使用率 52%）

OrbStack Linux（原始读数见 `logs/df_orb.txt`）：
- `/`（`/dev/vdb1`）：总 114G，已用 59G，可用 56G（使用率 52%）
- `/tmp`（`tmpfs`）：总 13G，可用 13G

环境执行与隔离：
- 共享主检出 `/Users/silencehan/Projects/NewChanlun` 全程未做任何写操作、未执行 `git fetch`、未建工作树。
- OrbStack 工作目录建于 `/var/tmp/fm-pre-w4-cex-fm22/repo`（无 blob 稀疏克隆 `formal_math scripts`，检出 `93e86d558563463f1765b880ae1eb91b454ee6b6`），金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 以 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂载至 `formal_math/.lake/packages`，仅离线编译所需 `Chan` 模块，未编译 Mathlib，未触碰同机其他工位目录与挂载点（如 `/var/tmp/verify-2600-r4-ram`）。
- 收尾已卸载 `/var/tmp/fm-pre-w4-cex-fm22/repo/formal_math/.lake/packages`、确认零残余挂载点后删除 `/var/tmp/fm-pre-w4-cex-fm22`。

## 12. 任务目录产出索引

- `REPORT.md`：本报告
- `inputs/`：核验用输入副本（`CEX-FM-22.md`、`Fm22Stmts.lean`、`Fm22Witnesses.lean`、`draft-REPORT.md`、`issue-2667.json`、`issue-2667.txt`、`w2-2296-plan-appendix.md`、`w2-2296-ruling-r2.md`）
- `scripts/setup_orb_repo.sh`：OrbStack 无 blob 稀疏克隆与只读挂载脚本
- `scripts/check_lean_files.sh`：两份草稿文件类型检查脚本
- `scripts/run_lean_probes.py`：见证公理检查、主干已有定理检查与 12 x 6 平凡战术探针脚本
- `scripts/cex_search.py`：独立反例搜索主脚本（测试 A 至 G）
- `scripts/cex_extra.py`：4 价位全量穷举、非共端 `AltSeq` 分离验证与禁用构造静态审计脚本
- `scripts/lean_cross_audit.lean`：Lean 4 内核交叉复核、8 档紧性、前提可满足与新边界见证文件
- `logs/`：`df_host.txt`、`df_orb.txt`、`check_stmts.log`、`check_witnesses.log`、`check_witness_axioms.log`、`check_baseline.log`、`tactic_probes.log`、`cex_search.log`、`cex_search_summary.json`、`cex_extra.log`、`cex_extra_summary.json`、`lean_cross_audit.log`
