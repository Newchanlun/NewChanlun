## 结论对账（FM-21，#2649）

### 待证清单

1. **主干已有。** `Chan.Proofs.CanonicalTower.validDecomp_emptyTower` 对任意规则、粗化方向策略与底层交替段列，给出空塔满足 `Chan.Defs.Level.ValidDecomp = true`。另主干 `Chan.Proofs.CanonicalTower.emptyTower_checks` 在零起点无候选（`r.ends 0 base.items [] 0 = []`）时同时给出 `Chan.Defs.Level.ValidDecomp = true` 与 `Chan.Defs.Level.IsLocalCanonical = true`。

2a. **定理。** 衔接交替律：`Chan.Proofs.LevelTowerBasics.realized_stage_seam` 在首段方向策略 `.firstSegment` 下，对塔已实现出的正深度层（层号 `k + 1`）中相邻两块，给出前块收笔方向等于后块方向取反，不依赖账本提取。主干已有 `Chan.Proofs.DirectionReadersStructure.tower_seam_alternates` 覆盖成功提取带账本 `Decomposition` 后的衔接交替。

2b. **定理。** 奇长与严格交替等价：`Chan.Proofs.LevelTowerBasics.realized_stage_alternates_iff_odd_nonlast` 在 `.firstSegment` 下，对塔已实现出的正深度层（层号 `k + 1`，对应切点行 `t.cuts[k]? = some row`），给出该层相邻段方向互异当且仅当该行每个非末块覆盖奇数个底层段。

3a. **主干已有。** 切点嵌套与层状族：`Chan.Defs.Alt.NestedCuts.nested` 给出相邻行包含，`Chan.Proofs.CutChainBasics.nested_trans` 推广到任意两行（`r ≤ s`）；`Chan.Proofs.CutChainBasics.nestedCuts_laminar` 给出全部半开块构成层状族，`Chan.Proofs.CutChainBasics.upper_block_union_of_lower` 给出任一下块与上块不交或包含于上块。

3b. **主干已有。** 多级地址：在带空值地址 `Chan.Defs.Alt.MultiAddress`（类型为 `List (Option Nat)`）口径下，`Chan.Proofs.CutChainBasics.multiAddress_length`、`Chan.Proofs.CutChainBasics.multiAddress_some_iff`、`Chan.Proofs.CutChainBasics.multiAddress_none_iff`、`Chan.Proofs.CutChainBasics.blocksOf_unique_cover`、`Chan.Proofs.CutChainBasics.multiAddress_upper_some_imp_lower` 刻画每个底层位置在每行至多被唯一一块覆盖、未覆盖行记 `none` 且上层命中蕴含下层命中（同一块内不同底层段共享地址，不反向唯一标识底层段）。

4. **定理。** 成核律推出级别数对数界：`Chan.Proofs.LevelTowerBasics.valid_tower_threefold_and_base_width` 在 `Chan.Defs.Level.ValidDecomp t = true` 与三段下界 `Chan.Proofs.CanonicalTower.MinThree r` 前提下，推出切点族满足相邻行三倍覆盖 `ThreeFold` 且首行每块宽度至少为 3。结合主干 `Chan.Proofs.CanonicalTower.min3_of_laws`（接口律推出三段下界）与 `Chan.Proofs.CutChainBasics.threeFold_blocks_pow_le`、`Chan.Proofs.CutChainBasics.threeFold_depth_bound`（在 `ThreeFold`、首行宽下界与该行非空前提下给出 `3 ^ (r + 1) ≤ n`，其中第 `r` 个切点行对应层号 `r + 1`），得到正深度层的乘方界。

5. **主干已有。** 规范塔唯一性：`Chan.Proofs.CanonicalTower.sameCuts_of_localCanonical` 仅需两座塔均满足 `Chan.Defs.Level.IsLocalCanonical = true` 即推出切点相同，前提弱于规则级唯一占优 `Chan.Defs.Level.DeterministicRule`；`Chan.Proofs.CanonicalTower.levelTower_eq_of_sameCuts` 在同规则、策略、基底下进一步给出两塔对象相等。

6a. **定理，附反例。** 票面负面结果与空塔等价：在手给 4 段折线 `reportedBase`（价位 `[5, 6, 0, 2, 1]`）、规则 `sameLevelRule 0 noCapRule` 与 `.firstSegment` 下，`ChanTest.LevelTowerWitnesses.reported_prices_top_checks` 见证深度 0 起点 0 无候选、起点 1 有候选 `[(4, 0)]`，空塔满足现式 `Chan.Defs.Level.IsLocalCanonical = true` 且旧式 `Chan.Proofs.CanonicalTower.History.IsLegacyAllStartsCanonical = false`（主干 `Chan.Proofs.CanonicalTower.History.badTop_no_legacy` 可排除全部旧式塔，`Chan.Proofs.CanonicalTower.emptyTower_unique` 给出零起点无候选时现式规范塔唯一且为空；主干 `Chan.Proofs.CanonicalTower.History.legacy_missing_sameLevel0_nocap` 使用另一条折线）。一般陈述 `Chan.Proofs.LevelTowerBasics.empty_canonical_iff_all_valid_empty` 证明，在锚定起点 0 的语义下，空塔满足 `Chan.Defs.Level.IsLocalCanonical = true` 当且仅当该基底上全部满足 `Chan.Defs.Level.ValidDecomp = true` 的塔皆为空塔。

6b. **定理，附反例。** 存在性前提：主干已有充分条件 `Chan.Proofs.CanonicalTower.localCanonical_exists_unique`（前提为 `Chan.Defs.Level.DeterministicRule` 加当前价格类型上的三段下界）与 `Chan.Proofs.CanonicalTower.canonicalUniqueSpec_of_det_minThree`（前提为 `DeterministicRule` 加全局 `Chan.Proofs.CanonicalTower.MinThree`），以及三个实例上的 `Chan.Proofs.CanonicalTower.localCanonical_carry_param_unique`、`Chan.Proofs.CanonicalTower.localCanonical_nocap_unique`（`Type 0`）、`Chan.Proofs.CanonicalTower.localCanonical_sameLevel_unique`（要求子规则满足确定性与三段下界）与 `Chan.Proofs.CanonicalTower.localCanonical_sameLevel_zero_unique`。反例见证 `ChanTest.LevelTowerWitnesses.deterministic_without_local_existence` 给出手构单段规则 `singletonRule` 满足 `Chan.Defs.Level.DeterministicRule`，但在 `.firstSegment` 与手给单段折线 `soleSegment` 上不存在 `Chan.Defs.Level.LocalCanonicalDecomp`，否证仅凭规则级确定性即可推出存在性。

7a. **定理，附反例。** 高级别切点确认不早于低级别：按 `Chan.Defs.Path.Confirmed` 读时，`Chan.Proofs.LevelTowerBasics.confirmed_present_cut_descends` 对任意塔快照函数 `snap`、历史 `h`、原始切点 `j` 与切点行下标 `lo ≤ hi`（第 `k` 个切点行对应层号 `k + 1`），若高切点行 `Chan.Proofs.LevelTowerBasics.cutPresent snap hi j h = true` 且满足 `Chan.Defs.Path.Confirmed (cutPresent snap hi j) h`（即该切点已出现并在全部有限延拓中保持出现），则低切点行 `lo` 同样为真且满足 `Chan.Defs.Path.Confirmed`。按规则接口 `Chan.Defs.Level.BlockRule.confirmed` 标志读时结论不成立：`ChanTest.LevelTowerWitnesses.confirmation_flag_not_inherited` 在手构规则 `confirmationOmitted`（满足 `Chan.Defs.Level.InterfaceLaws`）、手给 9 段折线 `alternating9` 与手给规范塔 `confirmationTower` 上，首块标志 `firstFlag` 第 0 层为 `some false`、第 1 层为 `some true`；`ChanTest.LevelTowerWitnesses.confirmed_flag_upper_before_lower` 在手给 0/1 交替折线族（段数 0 至 10）、手构延后规则 `delayed`、`.firstSegment` 与手给切点行读数函数 `reads` 上，证 `n = 0..8` 返回 `(true, false, false)`、`n = 9` 返回 `(true, false, true)`、`n = 10` 返回 `(true, true, true)`（各步通过 `reads` 内的局部规范性检查，未显式构造 `LevelTower`；在原始切点 9 出现的 `n ≥ 9` 范围内，深度 1 局部块 `(0, 3)` 对应原始区间 `[0, 9)` 于 `n = 9` 为真，深度 0 块 `(6, 9)` 原始坐标于 `n = 10` 才为真），否证规则标志读法下同切点上层不早于下层确认。

7b. **部分完成。** 区间套与层状最右链：几何层已证 `Chan.Proofs.LevelTowerBasics.parent_has_unique_rightmost_descendant`，在任意 `Chan.Defs.Alt.NestedCuts n` 中锁定上层第 `k` 行任一块 `b` 后，在任一严格更低层 `i < k` 恰有一个块 `c` 满足 `b.1 ≤ c.1 ∧ c.2 = b.2`。反例见证 `ChanTest.LevelTowerWitnesses.rightmost_completed_blocks_disjoint` 在手给 12 段折线 `alternating12`、组合规则 `exactTriples` 与手给规范塔 `rightmostTower`（切点 `[[0, 3, 6, 9, 12], [0, 9]]`）上，两行末块分别为 `some (9, 12)` 与 `some (0, 9)`，互不相交且互不包含，否证「各行直接取全行末块即构成嵌套最右链」的读法。未决：将信号层区间套事件（如主干 `Chan.Defs.Dynamics.NestedDivChain`）识别为 `LevelTower` 的锁定父块最右链，尚缺所选父块约定以及同一快照中闭来源跨度到塔半开原始块的保序边界映射。

8. **定理。** 分解不变量：`Chan.Proofs.LevelTowerBasics.stage_segment_eq_direct_coarsen` 在 `.firstSegment` 下，对任意已实现塔（不要求 `ValidDecomp` 或 `IsLocalCanonical`）的任一已实现阶段中第 `i` 个段，若其左右原始坐标为 `l` 与 `h`，则该段等于在底层 `base.items` 上直接按 `.firstSegment` 粗化 `[l, h)` 的结果。结合前述 `realized_stage_seam`、`realized_stage_alternates_iff_odd_nonlast`、`valid_tower_threefold_and_base_width`（带 `ValidDecomp` 与 `MinThree`）及主干 `Chan.Proofs.RealEndpoints.tower_allStages_base_endpoints`（全阶段底层端价对齐）、`Chan.Proofs.RealEndpoints.tower_allStages_trueJoined`（带 `TrueJoined base.items` 前提下全阶段共端）与 `nestedCuts_laminar`，刻画已实现塔与合法分解的不变量。

9a. **反例（内核见证）。** 去掉进位有界律后两棵合法树：`ChanTest.LevelTowerWitnesses.distinct_full_legal_trees` 在手给 12 段折线 `alternating12`、手构规则 `freeExtension`（满足 `InterfaceLaws`）与 `.firstSegment` 下，给出两座均满足 `ValidDecomp = true` 且切点表不等的满覆盖塔 `groupedThree`（`[[0, 3, 6, 12], [0, 12]]`）与 `groupedFour`（`[[0, 4, 8, 12], [0, 12]]`），且 `CarryBounded freeExtension 10 0 alternating12.items [] 0 = false`；`ChanTest.LevelTowerWitnesses.free_extension_no_uniform_bound` 证对任意自然数上界 `bound`，`freeExtension` 均不满足全局 `Chan.Defs.Level.CarryBoundedProp`。

9b. **反例（内核见证）。** 违反至少三段使级别数无界：`ChanTest.LevelTowerWitnesses.fixed_singleton_unbounded` 在手给单段折线 `soleSegment`（价位 `[0, 1]`）、手构单段规则 `singletonRule` 与 `.firstSegment` 下，对任意自然数 `n` 构造重复 `n` 次 `[0, 1]` 的塔 `repeatSingleton n`，满足 `cuts.length = n` 且 `ValidDecomp = true`。

10a. **定理。** 塔的移位：`Chan.Proofs.LevelTowerBasics.local_canonical_restart_cuts_iff` 在塔满足 `IsLocalCanonical = true`、前 `k` 行切点（`k ≤ t.cuts.length`）按同策略 `dir` 实现出保留原始坐标的阶段 `st`、且重起规则 `restart` 满足评分深度平移一致 `Chan.Proofs.LevelTowerBasics.DepthShiftRank r restart k`（仅比较 `rank`，不约束 `confirmed`）的前提下，给出从深度 0 与 `st` 出发满足 `Run restart dir 0 st rows` 当且仅当 `rows = t.cuts.drop k`。另定义 `Chan.Proofs.LevelTowerBasics.DepthShiftAgreement`（同时比较 `rank` 与 `confirmed`），本 PR 无定理用到它。

10b. **部分完成。** 三个规则实例的层深一致分类：`ChanTest.LevelTowerWitnesses.samelevel_unshifted_restart_changes_cuts` 在手给 9 段折线 `alternating9`、规则 `sameLevelRule 0 noCapRule`、`.firstSegment` 与手给单行规范塔 `shiftedBaseTower`（切点 `[[0, 3, 6, 9]]`）上，见证塔顶起点 0 候选在绝对深度 1 为 `some []`、未平移深度重设为 0 时为 `some [(3, 0)]`，否证同级别规则在不平移目标参数时直接重起与原后缀一致；`ChanTest.LevelTowerWitnesses.nocap_restart_keeps_suffix_on_joined24` 在手给 24 段共端折线 `b`、`noCapRule`、`.firstSegment` 与手给两行规范合法塔 `tower`（切点 `[[0, 4, 9, 14, 18, 23], [0, 18]]`）上，见证原后缀为 `[[0, 18]]`，自底层沿首行 `r1` 上升至阶段 `s` 后深度 0 满足 `DeterministicBlocks noCapRule 0 s.items [0, 4] = true`（按 `r1` 下标对应原始切点 `[0, 18]`），将 `s` 重置为局部下标再沿 `[0, 4]` 上升至 `u` 后深度 1 从起点 0 无候选。`CarryNine`、`NoCap`、`SameLevel` 三个规则族在 `DepthShiftRank` 或 `DepthShiftAgreement` 下的全称分类定理未随本票入库，按票面转交 FM-22、FM-23。

### 阶梯读数

第一级（`gemini-4-neon`，`thought_level: high`）：尝试 8 条，证出 8 条，都在第一轮；第二级与第三级各尝试 0 条。10 条见证文件定理随冻结件入库，不计入证明阶梯。出处：https://github.com/Newchanlun/NewChanlun/issues/2649#issuecomment-7514123061 。

### 入库与核验

PR #2655，squash 提交 `{{SQUASH_2655}}`；独审评论：{{REVIEW_2655}}。本票新增文件：`formal_math/Chan/Proofs/LevelTowerBasics.lean`（8 条公开定理、3 个公开定义）与 `formal_math/ChanTest/LevelTowerWitnesses.lean`（10 条公开定理）。

### 留给后续

- 票面已登记的开放问题：现式规范塔（`Chan.Defs.Level.IsLocalCanonical`）锚在起点 0，起点 0 无候选而后续位置有候选的输入只得到空塔；是否需要允许跳过前导段的塔语义，留待 W4 退出报告开放障碍清单裁定（可对照主干 `formal_math/Chan/Proofs/SameLevelSearchLead.lean`）。
- 第 7b 项未决部分：把信号层区间套事件（如 `Chan.Defs.Dynamics.NestedDivChain`）对应到 `LevelTower` 的锁定父块最右链，等补所选父块约定与同一快照闭来源跨度到塔半开原始块的保序边界映射。
- 第 10b 项转出部分：`CarryNine`、`NoCap`、`SameLevel` 三个规则族在 `DepthShiftRank` / `DepthShiftAgreement` 下的全称分类定理，按票面转交 FM-22、FM-23。
