## `formal_math/Chan/Proofs/LevelTowerBasics.lean`（核 12 条，改 11 处）

- 第 6 行 `module-doc`（模块说明偏宽、误把等式称作等价且遗漏前提）
  原句：# 级别塔基础性质

  本模块给出级别塔已实现层的交替与衔接、合法塔的三倍覆盖与首行宽度、直接粗化等价、
  重起运行后缀等价、稳定切点存在下传、父块最右后代唯一性与空塔规范等价。
  替换：# 级别塔基础性质\n\n本模块定义深度平移条件（DepthShiftRank、DepthShiftAgreement）与切点存在读数 cutPresent，并给出以下结果：在首段方向策略 .firstSegment 下，已实现正深度层相邻块方向交替与对应行非末块覆盖奇数个底层段的等价、非末块收笔方向等于后一块方向取反、以及已实现层任意段等于按原始左右坐标对底层切片的直接粗化；在 ValidDecomp 与 MinThree 前提下，级别塔的嵌套切点满足相邻两行三倍覆盖 ThreeFold 且首行（若存在）每块至少跨 3 段；在 IsLocalCanonical、前 k 行可实现（k ≤ t.cuts.length）与 DepthShiftRank 前提下，从第 k 层重起的 Run 切点表与原塔后缀 t.cuts.drop k 的等价；对任意塔快照函数，cutPresent 存在读数及其在 Path.Confirmed 下的稳定性向不高于当前层的各层（lo ≤ hi）下传；在嵌套切点族 NestedCuts 中，上层块在任一严格更低层中恰有一个包含于其中且共享右端点的块；对任意规则、粗化方向策略与底层交替段列，空塔满足 IsLocalCanonical = true 等价于同一输入上所有满足 ValidDecomp = true 的级别塔切点表均为空。

- 第 23 行 `DepthShiftRank`（表述过宽与未写明相等及量化范围）
  原句：比较绝对深度 k+j 与重起深度 j 的评分；运行切点只依赖这个条件。
  替换：规则深度平移的评分一致谓词：对任意线序价格载体、局部深度 j、段列、历史与起止下标，重起规则 restart 在深度 j 的 rank 与原规则 r 在深度 k + j 的 rank 相等（不约束 confirmed 标志）。

- 第 28 行 `DepthShiftAgreement`（确认口径未点明且遗漏量化范围）
  原句：重起规则在局部深度 j 的评分和确认，与原规则在绝对深度 k+j 一致。
  替换：规则深度平移的评分与确认标志一致谓词：对任意线序价格载体、局部深度 j、段列、历史与起止下标，重起规则 restart 在深度 j 的 rank 与 confirmed 标志均与原规则 r 在深度 k + j 的对应值相等。

- 第 804 行 `realized_stage_alternates_iff_odd_nonlast`（遗漏策略前提与层行对应关系）
  原句：实现出的正深度层，其相邻块起笔交替，当且仅当该层每个非末块覆盖奇数个底层段。
  替换：在首段方向策略 .firstSegment 下，对塔 t 已实现出的正深度层 upper（层号 k + 1，对应切点行 t.cuts[k]? = some row），其段列相邻块方向交替（dir 互异），当且仅当该行每个非末块覆盖奇数个底层段（(block.2 - block.1) % 2 = 1）。

- 第 863 行 `valid_tower_threefold_and_base_width`（谓词未点明与三倍覆盖范围偏宽）
  原句：合法塔在三段下界下满足各行之间的三倍覆盖，且首行每块至少跨三个底层段。
  替换：对任意规则 r、粗化方向策略 dir 与底层交替段列 base，若塔 t 满足 ValidDecomp t = true 且 r 满足三段下界 MinThree r，则 t.partition 满足相邻两行之间的三倍覆盖 ThreeFold，且首行（若存在）的每个块满足 b.1 + 3 ≤ b.2。

- 第 942 行 `stage_segment_eq_direct_coarsen`（遗漏策略前提）
  原句：对任意已实现层的块，在原始坐标中直接粗化其底层切片，得到与逐层粗化完全相同的段。
  替换：在首段方向策略 .firstSegment 下，对塔 t 已实现的任一阶段 st（含顶层）中的第 i 个段 s，若其左右原始坐标为 st.raw[i]? = some l 与 st.raw[i + 1]? = some h，则在底层 base.items 上直接粗化 [l, h) 所得结果 BlockRule.coarsen base.items l h .firstSegment 等于 some s。

- 第 971 行 `local_canonical_restart_cuts_iff`（谓词未点明与遗漏前提）
  原句：在已实现的第 k 层用匹配的规则从深度零重起，保留原始坐标，其唯一运行切点表正是原规范塔的后缀。
  替换：对满足 IsLocalCanonical t = true 的塔 t，若前 k 行切点（k ≤ t.cuts.length）按同一策略 dir 实现出阶段 st（保留原始坐标），且重起规则 restart 满足 DepthShiftRank r restart k，则从深度 0 与阶段 st 出发满足 Run restart dir 0 st rows 当且仅当 rows = t.cuts.drop k。

- 第 992 行 `realized_stage_seam`（遗漏前提且未陈述实际结论）
  原句：已实现层的块按原始坐标衔接，无须先构造分解账本。
  替换：在首段方向策略 .firstSegment 下，对塔 t 已实现出的正深度层 upper（层号 k + 1）中满足 i + 1 < upper.items.length 的相邻两块，第 i 块的收笔方向 t.closingDir? (k + 1) i 等于第 i + 1 块方向取反（(upper.items[i + 1]?).map (fun s => s.dir.flip)）。

- 第 1037 行 `confirmed_present_cut_descends`（快照函数与层号边界表述不准）
  原句：对同一座塔快照中的同一原始切点，若高层已出现且在所有有限延拓中保持存在，低层也如此。这里的确认是切点存在读数的稳定性，不是 BlockRule.confirmed 的评分接口标志。
  替换：对任意塔快照函数 snap、历史 h、原始切点 j 与层号 lo ≤ hi，若 cutPresent snap hi j h = true 且满足 Chan.Defs.Path.Confirmed (cutPresent snap hi j) h（在全部有限延拓中保持为 true），则第 lo 层同样满足 cutPresent snap lo j h = true 且 Chan.Defs.Path.Confirmed (cutPresent snap lo j) h。这里的确认指 Path.Confirmed 下的切点存在稳定性，不是规则接口的 BlockRule.confirmed 标志。

- 第 1051 行 `parent_has_unique_rightmost_descendant`（遗漏载体前提与严格层序条件）
  原句：锁定父块后，任一下层中恰有一个包含于父块且与之共享右边界的块。
  替换：在嵌套切点族 part : NestedCuts n 中，对上层第 k 行（part.rows[k]? = some high）中的任意块 b ∈ blocksOf high 与任一严格更低层 i < k（part.rows[i]? = some low），blocksOf low 中恰有一个块 c 满足 b.1 ≤ c.1 ∧ c.2 = b.2。

- 第 1081 行 `empty_canonical_iff_all_valid_empty`（谓词未点明）
  原句：在固定的锚零塔语义中，空塔规范当且仅当同一输入没有非空合法塔。
  替换：对任意规则 r、粗化方向策略 dir 与底层交替段列 base，在各行锚定于 0 且可实现的 LevelTower 语义下，空塔 emptyTower r dir base 满足 IsLocalCanonical = true，当且仅当所有满足 ValidDecomp t = true 的塔 t : LevelTower r dir base 均满足 t.cuts = []。

## `formal_math/ChanTest/LevelTowerWitnesses.lean`（核 10 条，改 10 处）

- 第 20 行 `reported_prices_top_checks`（过时过程措辞、未说明手给折线与规则策略及谓词未点明）
  原句：票面的具体折线从 0 无候选、从 1 有候选；现式接受空塔，旧式拒绝这座塔。
  替换：在手给 4 段共端折线 reportedBase（价位 [5, 6, 0, 2, 1]）、同级别规则实例 sameLevelRule 0 noCapRule 与首段方向策略 .firstSegment 下，深度 0 从起点 0 的候选块尾为 []、从起点 1 为 [(4, 0)]；空塔满足 IsLocalCanonical = true，而 History.IsLegacyAllStartsCanonical = false。

- 第 76 行 `confirmation_flag_not_inherited`（判例写成泛述、未说明手构对象、遗漏合取项且确认口径未点明）
  原句：在两层局部规范塔上，上一级块可返回已确认，而其首个下级子块未确认。
  替换：对手构规则 confirmationOmitted（复用 exactTriples.rank，并将深度 0 的 confirmed 置为 false）、手给 9 段 0/1 交替折线 alternating9、首段方向策略 .firstSegment 与手给两行塔 confirmationTower（切点 [[0, 3, 6, 9], [0, 9]]），confirmationOmitted 满足 InterfaceLaws，该塔满足 IsLocalCanonical = true，且按 BlockRule.confirmed 标志读取各层首块（firstFlag）时第 0 层为 some false、第 1 层为 some true。

- 第 91 行 `rightmost_completed_blocks_disjoint`（判例写成泛述、未说明手给对象与规则策略及遗漏合取项）
  原句：各层各自取最右完成块，可以得到互不包含的两个块。
  替换：在手给 12 段 0/1 交替折线 alternating12、同级别组合规则实例 exactTriples（sameLevelRule 1 (sameLevelRule 0 noCapRule)）、首段方向策略 .firstSegment 与手给两行塔 rightmostTower（切点 [[0, 3, 6, 9, 12], [0, 9]]）上，该塔满足 IsLocalCanonical = true，且各行末块 rowLastBlock 依次为 some (9, 12) 与 some (0, 9)（作为半开区间互不相交且互不包含）。

- 第 132 行 `distinct_full_legal_trees`（判例写成泛述、未说明手构对象、遗漏合取项且谓词未点明）
  原句：同一十二段可形成两棵满覆盖合法树；它们的底层切点不同，且规则在此不满足界 10。
  替换：在手给 12 段 0/1 交替折线 alternating12、手构规则 freeExtension 与首段方向策略 .firstSegment 下，freeExtension 满足 InterfaceLaws，手给两座塔 groupedThree 与 groupedFour 均满足 ValidDecomp = true，其切点表分别为 [[0, 3, 6, 12], [0, 12]] 与 [[0, 4, 8, 12], [0, 12]]（两表不等，两行均覆盖至 12），且 CarryBounded freeExtension 10 0 alternating12.items [] 0 = false。

- 第 144 行 `free_extension_no_uniform_bound`（未说明手构规则、谓词未点明且混入证明内部细节）
  原句：任给进位界，固定的自由延伸规则都在同值域的长段列上违反该界。
  替换：对任意自然数上界 bound，手构规则 freeExtension 均不满足全局进位有界律 CarryBoundedProp freeExtension bound。

- 第 197 行 `fixed_singleton_unbounded`（未说明手构规则与基底且谓词未点明）
  原句：只用一个底层段即可反复上升：对任意高度，复用同一切点行能得到该高度的合法塔。
  替换：在手给单段折线 soleSegment（价位 [0, 1]）、手构单段规则 singletonRule 与首段方向策略 .firstSegment 下，对任意自然数 n，重复 n 次切点行 [0, 1] 构造的塔 repeatSingleton n 满足 (repeatSingleton n).cuts.length = n 且 ValidDecomp (repeatSingleton n) = true。

- 第 253 行 `deterministic_without_local_existence`（未说明手构对象与策略且谓词未点明）
  原句：只要求规则级唯一占优时，单段规则不停粗化，在这个固定的有限基底上没有局部规范塔。
  替换：手构单段规则 singletonRule 满足 DeterministicRule singletonRule，但在首段方向策略 .firstSegment 与手给单段折线 soleSegment（价位 [0, 1]）上不存在 LocalCanonicalDecomp singletonRule policy soleSegment。

- 第 269 行 `samelevel_unshifted_restart_changes_cuts`（判例写成泛述、未说明手给对象与规则策略及遗漏合取项）
  原句：SameLevel 0 的塔顶在绝对深度 1 停止；固定同一规则重置深度 0 后却会继续成块。
  替换：在手给 9 段 0/1 交替折线 alternating9、同级别规则实例 sameLevelRule 0 noCapRule、首段方向策略 .firstSegment 与手给单行塔 shiftedBaseTower（切点 [[0, 3, 6, 9]]）上，该塔满足 IsLocalCanonical = true 且 cuts = [[0, 3, 6, 9]]；在塔顶从起点 0 读取候选块尾 restartFirstEnds 时，绝对深度 1 返回 some []，而未做深度平移重设为深度 0 返回 some [(3, 0)]。

- 第 285 行 `nocap_restart_keeps_suffix_on_joined24`（遗漏策略、谓词未点明且重起细节表述偏略）
  原句：手给一条 24 段共端折线并选用不设上限规则，指定两行的塔合法且局部规范。
  第一层原始切点为 [0,4,9,14,18,23]；在该层重起，局部切点 [0,4] 对应原始切点 [0,18]，随后停止。
  替换：在手给 24 段共端交替折线 b（由 25 点价位表 ps 经 prices 生成）、不设上限规则实例 noCapRule 与首段方向策略 .firstSegment 下，手给两行塔 tower（切点行 r1 = [0, 4, 9, 14, 18, 23] 与 r2 = [0, 18]）满足 IsLocalCanonical = true、ValidDecomp = true 且 tower.cuts.drop 1 = [[0, 18]]；自底层沿 r1 上升至阶段 s 后，深度 0 满足 DeterministicBlocks noCapRule 0 s.items [0, 4] = true（按 r1 下标对应原始切点 [0, 18]），将 s 坐标重置为局部下标并沿 [0, 4] 再上升至 u 后，深度 1 从起点 0 满足 (noCapRule.ends 1 u.items [] 0).isEmpty = true。

- 第 334 行 `confirmed_flag_upper_before_lower`（未说明手构规则与读数函数、遗漏策略、确认口径与段数表述不准）
  原句：手给交替折线和延后底层确认的规则，逐一检查 0 至 10 段的局部规范读数。
  同一原始切点 9 的接口标志在上层首次报真于第 9 段，在下层首次报真于第 10 段。
  替换：在手给 0/1 交替折线族（段数 n 从 0 至 10）、手构规则 delayed（复用 exactTriples.rank，将深度 0 的 confirmed 延后至 10 ≤ xs.length）、首段方向策略 .firstSegment 与手给切点行读数函数 reads 下，(List.range 11).map reads 对 n = 0..8 返回 (true, false, false)，对 n = 9 返回 (true, false, true)，对 n = 10 返回 (true, true, true)：各步均通过局部规范性检查（未显式构造 LevelTower），而原始切点 9 对应的 BlockRule.confirmed 标志在上层块 (0, 3)（深度 1）于段数 n = 9 首次为 true，在下层块 (6, 9)（深度 0，past = [3, 0]）于段数 n = 10 首次为 true。

## 观察

1. 两个文件均无新写的「课号:行号」引文、缠论原文句子、破折号或装饰性表情符号；唯一的过程性或易过期措辞出现在 `formal_math/ChanTest/LevelTowerWitnesses.lean` 第 20 行（`票面`、`现式`、`旧式`），已列入替换清单。`formal_math/Chan/Proofs/LevelTowerBasics.lean` 第 35 行 `cutPresent` 的文档串如实描述了定义体及该行不存在时返回假的行为，无须改动。
2. 冻结见证名与陈述之间的对应关系有以下几处需要在文档串中补清（不建议改名）：`samelevel_unshifted_restart_changes_cuts` 直接断言的是塔顶起点 0 的 `restartFirstEnds` 在深度 1 为 `some []`、深度 0 为 `some [(3, 0)]`，而非直接比较两座塔的切点表；`distinct_full_legal_trees` 的对象是满足 `ValidDecomp` 的两座 `LevelTower`，不是独立树类型；`rightmost_completed_blocks_disjoint` 直接断言的是末块列表 `[some (9, 12), some (0, 9)]`，不交性由这两个具体半开区间读出；`nocap_restart_keeps_suffix_on_joined24` 在重起检查时把上升后阶段 `s` 的原始坐标重置为局部下标 `List.range (s.items.length + 1)`，与 `local_canonical_restart_cuts_iff` 保留原始坐标的形式不同，且陈述未直接包含 `[0, 4]` 按 `r1` 对应 `[0, 18]` 的等式。
3. `formal_math/ChanTest/LevelTowerWitnesses.lean` 第 300 行的 `private theorem lawful : InterfaceLaws delayed` 证明了 `delayed` 满足接口律，但未合取进公开定理 `confirmed_flag_upper_before_lower` 的陈述中（与 `confirmation_flag_not_inherited`、`distinct_full_legal_trees` 不同）；同时 `reads` 直接在 `realize` 结果上计算局部规范条件，没有显式构造 `LevelTower` 对象。
4. `formal_math/ChanTest/LevelTowerWitnesses.lean` 中的辅助定义（包括公开的 `firstFlag`、`rowLastBlock`、`restartFirstEnds`、`reads` 等）均无文档串，因此不在替换清单内；从定义体看，缺值时 `firstFlag`、`rowLastBlock`、`restartFirstEnds` 返回 `none`，`reads` 在 `realize` 失败时返回 `(false, false, false)`。
5. `formal_math/Chan/Proofs/LevelTowerBasics.lean` 第 29 行的公开定义 `DepthShiftAgreement` 在本次核查的两个文件中未被任何定理引用，`local_canonical_restart_cuts_iff` 仅使用了 `DepthShiftRank`。
