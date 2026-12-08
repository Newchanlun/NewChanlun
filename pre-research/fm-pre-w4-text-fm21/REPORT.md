## `formal_math/Chan/Proofs/LevelTowerBasics.lean`（核 12 条，改 12 处）

- 第 6 行 `module-doc`（等价类型与前提不明）
  原句：# 级别塔基础性质

  本模块给出级别塔已实现层的交替与衔接、合法塔的三倍覆盖与首行宽度、直接粗化等价、
  重起运行后缀等价、稳定切点存在下传、父块最右后代唯一性与空塔规范等价。
  替换：# 级别塔基础性质\n\n采用首段方向策略时，已实现的正深度层起笔交替当且仅当每个非末块跨奇数个底层段；该层任意相邻块的前块收笔与后块起笔反向。已实现层中，按该层段的左右原始边界直接粗化底层会返回该段。若塔通过 `ValidDecomp` 且规则满足 `MinThree`，每对相邻切点行的上行块至少包含三个下行块，若有首行，首行每块也至少跨三个底层段。\n\n原塔通过 `IsLocalCanonical`，`k` 不超过切点行数，前 `k` 行实现成功且重起规则满足 `DepthShiftRank` 时，从前缀所得层以重起规则和原方向策略在深度零运行得到某切点表，当且仅当该表是原塔去掉前 `k` 行所得的后缀。高行中已出现且在所有有限延拓中保持的原始切点，在下行也如此。给定上行的父块及任一已取到的下行，下行恰有一块包含于父块且与之共享右界。固定基底、规则和方向策略时，零行塔通过 `IsLocalCanonical`，当且仅当所有通过 `ValidDecomp` 的塔都没有切点行。

- 第 23 行 `DepthShiftRank`（全称评分相等与运行前提混写）
  原句：比较绝对深度 k+j 与重起深度 j 的评分；运行切点只依赖这个条件。
  替换：对每种线序价格类型及所有深度 `j`、段列、既往切点和起止位置，重起规则在深度 `j` 的 `rank` 与原规则在深度 `k + j` 的 `rank` 相等。

- 第 28 行 `DepthShiftAgreement`（确认标志与量词不明）
  原句：重起规则在局部深度 j 的评分和确认，与原规则在绝对深度 k+j 一致。
  替换：对每种线序价格类型及所有深度 `j`、段列、既往切点和起止位置，重起规则在深度 `j` 的 `rank` 与 `confirmed` 分别等于原规则在深度 `k + j` 的相应读数。

- 第 35 行 `cutPresent`（切点行下标不明）
  原句：在当前快照的第 k 个切点行读取原始切点 j 是否存在；该行不存在时返回假。
  替换：在历史 `h` 的快照 `snap h` 中，查询下标从零起算的切点行 `k` 是否包含原始切点 `j`；行不存在或不包含 `j` 时返回 `false`。

- 第 804 行 `realized_stage_alternates_iff_odd_nonlast`（方向策略与行层对应前提遗漏）
  原句：实现出的正深度层，其相邻块起笔交替，当且仅当该层每个非末块覆盖奇数个底层段。
  替换：采用 `.firstSegment`，且塔实现成功并读到深度 `k + 1` 的层及切点行 `k` 时，该层相邻块的起笔方向交替，当且仅当该行每个非末块跨过奇数个底层段。

- 第 863 行 `valid_tower_threefold_and_base_width`（三倍覆盖的相邻行范围不明）
  原句：合法塔在三段下界下满足各行之间的三倍覆盖，且首行每块至少跨三个底层段。
  替换：塔通过 `ValidDecomp` 且规则满足 `MinThree` 时，每对相邻切点行的上行每块至少包含下行三个块；若存在首行，首行每块至少跨三个底层段。

- 第 942 行 `stage_segment_eq_direct_coarsen`（方向策略和读取前提遗漏）
  原句：对任意已实现层的块，在原始坐标中直接粗化其底层切片，得到与逐层粗化完全相同的段。
  替换：塔以 `.firstSegment` 策略实现成功时，若在所得层表（含塔顶）中取到一层，并读到该层的段及其左右原始边界，以这两个边界对底层段列直接执行 `.firstSegment` 粗化会返回该段。

- 第 971 行 `local_canonical_restart_cuts_iff`（规范谓词与重起前提不明）
  原句：在已实现的第 k 层用匹配的规则从深度零重起，保留原始坐标，其唯一运行切点表正是原规范塔的后缀。
  替换：原塔通过 `IsLocalCanonical`，`k` 不超过切点行数，前 `k` 行实现得到 `st`，且规则满足 `DepthShiftRank r restart k` 时，从 `st` 以原方向策略和重起规则在深度零运行得到 `rows`，当且仅当 `rows = t.cuts.drop k`；切点仍用原始坐标。

- 第 992 行 `realized_stage_seam`（未说明方向结论及其前提）
  原句：已实现层的块按原始坐标衔接，无须先构造分解账本。
  替换：采用 `.firstSegment` 且塔实现成功时，若读到深度 `k + 1` 的层且块 `i + 1` 存在，块 `i` 按原始边界读出的收笔方向等于块 `i + 1` 起笔方向的反向。

- 第 1037 行 `confirmed_present_cut_descends`（快照随历史变化与确认术语不明）
  原句：对同一座塔快照中的同一原始切点，若高层已出现且在所有有限延拓中保持存在，低层也如此。这里的确认是切点存在读数的稳定性，不是 BlockRule.confirmed 的评分接口标志。
  替换：给定按历史取塔的快照函数，若 `lo ≤ hi` 且原始切点 `j` 在当前历史及其每个有限延拓的快照中都出现在行 `hi`，它也都出现在行 `lo`；这里的稳定性由 `Chan.Defs.Path.Confirmed` 表示，不读取 `BlockRule.confirmed`。

- 第 1051 行 `parent_has_unique_rightmost_descendant`（锁定暗示确认且缺少行读取范围）
  原句：锁定父块后，任一下层中恰有一个包含于父块且与之共享右边界的块。
  替换：给定嵌套切点表，若已取到行 `i` 和行 `k` 且 `i < k`，则对行 `k` 的每个父块，行 `i` 恰有一个块包含于该父块且与之共享右边界。

- 第 1081 行 `empty_canonical_iff_all_valid_empty`（空塔与规范合法谓词不明）
  原句：在固定的锚零塔语义中，空塔规范当且仅当同一输入没有非空合法塔。
  替换：固定基底、规则和方向策略时，零切点行的 `emptyTower` 通过 `IsLocalCanonical`，当且仅当所有通过 `ValidDecomp` 的同参数塔都没有切点行。

## `formal_math/ChanTest/LevelTowerWitnesses.lean`（核 10 条，改 10 处）

- 第 20 行 `reported_prices_top_checks`（规则来源与判据名称不明）
  原句：票面的具体折线从 0 无候选、从 1 有候选；现式接受空塔，旧式拒绝这座塔。
  替换：对手给价位 `[5,6,0,2,1]` 生成的折线，`sameLevelRule 0 noCapRule` 在深度零、空既往切点下从位置 `0` 无候选，从位置 `1` 只给出块尾和评分 `(4,0)`；以该规则和 `.firstSegment` 构成的空塔通过 `IsLocalCanonical`，不通过 `History.IsLegacyAllStartsCanonical`。

- 第 76 行 `confirmation_flag_not_inherited`（手构规则与接口标志未标明）
  原句：在两层局部规范塔上，上一级块可返回已确认，而其首个下级子块未确认。
  替换：手构规则 `confirmationOmitted` 保留 `exactTriples`（`sameLevelRule 1 (sameLevelRule 0 noCapRule)`）的评分并将深度零的 `confirmed` 置假，且满足 `InterfaceLaws`；在手给切点行 `[0,3,6,9]` 和 `[0,9]`、通过 `IsLocalCanonical` 的塔上，`firstFlag` 读到深度 `1` 首块的 `some true` 和其深度 `0` 首个子块的 `some false`。

- 第 91 行 `rightmost_completed_blocks_disjoint`（固定判例与区间关系不明）
  原句：各层各自取最右完成块，可以得到互不包含的两个块。
  替换：在交替折线上手给两行构成 `rightmostTower`，规则为 `sameLevelRule 1 (sameLevelRule 0 noCapRule)`；该塔通过 `IsLocalCanonical`，两行最后一块的端点对依次为 `(9,12)` 和 `(0,9)`，按左闭右开解释时两块不相交。

- 第 132 行 `distinct_full_legal_trees`（塔与规则手构及界的检查范围不明）
  原句：同一十二段可形成两棵满覆盖合法树；它们的底层切点不同，且规则在此不满足界 10。
  替换：在手给的十二段交替折线上，用满足 `InterfaceLaws` 的手构规则 `freeExtension` 指定两座塔：切点表分别为 `[[0,3,6,12],[0,12]]` 与 `[[0,4,8,12],[0,12]]`，彼此不同且均通过 `ValidDecomp`；在该底层段列上，深度零、空既往切点、起点零处的 `CarryBounded` 界 `10` 检查为假。

- 第 144 行 `free_extension_no_uniform_bound`（反例的段列构造与界的含义不明）
  原句：任给进位界，固定的自由延伸规则都在同值域的长段列上违反该界。
  替换：对每个给定的进位界，重复手给的同一个段 `flat` 构造反例段列，否定手构规则 `freeExtension` 满足该界的 `CarryBoundedProp`；这里的界检查的是块内单核连续延伸，不是块总长。

- 第 197 行 `fixed_singleton_unbounded`（遗漏手构规则与塔高口径）
  原句：只用一个底层段即可反复上升：对任意高度，复用同一切点行能得到该高度的合法塔。
  替换：以手给的一个底层段为基底，使用手构单段规则 `singletonRule`；对任意 `n`，把切点行 `[0,1]` 重复 `n` 次所得的 `repeatSingleton n` 恰有 `n` 个切点行，并通过 `ValidDecomp`。

- 第 253 行 `deterministic_without_local_existence`（特例写成假设且规范谓词不明）
  原句：只要求规则级唯一占优时，单段规则不停粗化，在这个固定的有限基底上没有局部规范塔。
  替换：手构单段规则 `singletonRule` 满足 `DeterministicRule`，但在固定的单段基底 `soleSegment` 和 `.firstSegment` 策略下，不存在 `LocalCanonicalDecomp`，即不存在同时通过 `ValidDecomp` 和 `IsLocalCanonical` 的塔。

- 第 269 行 `samelevel_unshifted_restart_changes_cuts`（只读首块候选而非重跑切点表）
  原句：SameLevel 0 的塔顶在绝对深度 1 停止；固定同一规则重置深度 0 后却会继续成块。
  替换：在手给的九段交替折线上，用 `sameLevelRule 0 noCapRule` 和指定切点表 `[[0,3,6,9]]` 构成的 `shiftedBaseTower` 通过 `IsLocalCanonical`；对同一个已实现塔顶，以同一规则、空既往切点和起点零查询，深度 `1` 无候选，深度 `0` 只给出块尾和评分 `(3,0)`。这里比较首块候选，不比较两次运行的切点表。

- 第 285 行 `nocap_restart_keeps_suffix_on_joined24`（重编号与重起所检查的范围不明）
  原句：手给一条 24 段共端折线并选用不设上限规则，指定两行的塔合法且局部规范。
  第一层原始切点为 [0,4,9,14,18,23]；在该层重起，局部切点 [0,4] 对应原始切点 [0,18]，随后停止。
  替换：手给二十四段共端折线和两行切点，用 `noCapRule` 构成的塔通过 `ValidDecomp` 与 `IsLocalCanonical`，去掉首行 `[0,4,9,14,18,23]` 后的原始切点表为 `[[0,18]]`；首行粗化所得层在深度 `0` 对局部切点 `[0,4]` 通过 `DeterministicBlocks`，其中 `r1` 下标 `0` 和 `4` 的原始边界为 `0` 和 `18`；将该层按局部下标重编号并沿 `[0,4]` 上升后，深度 `1`、空既往切点和起点零处无候选。

- 第 334 行 `confirmed_flag_upper_before_lower`（手给切点行与布尔读数含义不明）
  原句：手给交替折线和延后底层确认的规则，逐一检查 0 至 10 段的局部规范读数。
  同一原始切点 9 的接口标志在上层首次报真于第 9 段，在下层首次报真于第 10 段。
  替换：`reads` 在手给的交替折线上按段数给定切点行，用手构规则 `delayed` 检查各行的 `DeterministicBlocks` 及塔顶从起点零无候选，并分别检查原始切点 `9` 在下行、上行是否存在且相应 `confirmed` 标志为真。段数 `0` 至 `10` 的首项均真；段数 `0` 至 `8` 时后两项均假，`9` 时仅上行项为真，`10` 时两项均真。

## 观察

按源码中的独立注释块计数，模块标题计在模块说明内；两文件没有独立节标题、带注释的私有声明、新增课号行号引文、缠论原句、破折号或装饰性表情符号。

直接粗化的结论是粗化结果相等；起笔交替、重起运行后缀和空塔局部规范的结论均为双向。重起定理只要求评分深度平移一致，不要求确认标志也一致。

见证的冻结名称有两处容易读宽：`samelevel_unshifted_restart_changes_cuts` 只比较同一塔顶在两个深度的首块候选；`nocap_restart_keeps_suffix_on_joined24` 固定一条输入和一座手给塔，只检查给定后缀及重编号后的一次上升与停止，不是一般重起定理。

见证实际用到 `sameLevelRule`、`noCapRule` 及手构变体，没有调用默认九段规则。`confirmed_flag_upper_before_lower` 使用的是 `reads` 按段数构造的读数，不是 `LevelTower` 快照或 `Chan.Defs.Path.Confirmed`。

无文档串的读取辅助函数中，`firstFlag` 读不到实现结果、指定层或第二个局部切点时返回 `none`；`rowLastBlock` 少于两个切点时返回 `none`；`restartFirstEnds` 映射 `stages?`，有塔顶但无候选时返回 `some []`；`reads` 在 `realize` 失败时返回 `(false,false,false)`。
