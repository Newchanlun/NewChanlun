# FM-15 甲组，陈述冻结前的非作者核验

## 1. 环境

主干 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4`，票 #2593 的评论 7481576738。代码块共 4398 字节，SHA-256 实测为 `d103cde0e44e5dc6db340cd2ffcc63cfd8bd2fe23323db9db9e634ec9a5c5761`，与指定值一致。OrbStack Linux aarch64，Lean 4.36.0（611c117b）。检查前 Orb 的 /var/tmp 可用 9,346,548 KiB，macOS 根卷可用 9,544,756 KiB，均低于复制门槛。金源以 Linux 只读绑定挂至本任务的 formal_math/.lake/packages，findmnt 实测 ro。只用已编译依赖，直接调用钉选的 Lean 编译本任务模块。原稿类型检查退出 0，18 条警告均为原有的 sorry。

## 2. 逐条表

行数从 0 到 3。表中个数是互异的结构输入，不把一个塔的不同位置或行号重复算作多个塔。行内及层间索引在每个结构上另外穷尽，等价归约见第 5 节。六种探针均在原始导入和原始定义下单独运行；“均未闭合”指 rfl、decide、simp、omega、grind、aesop 都未一步证完。甲 1、甲 2、甲 3 指票面待证清单的一至三项。

| 名字 | 穷举 | 探针 | 判断 | 一句说明 |
| --- | --- | --- | --- | --- |
| `blocksOf_length` | 无反例，n≤6，247 条链 | 均未闭合 | 可冻结 | 甲 1 辅助。四个切点 [1,2,4,5] 确有三个块，单切点有零块。 |
| `blocksOf_lt` | 无反例，n≤6，247 条链 | 均未闭合 | 可冻结 | 甲 1 辅助。同一行的 [2,4) 实际检验左端严格小于右端。 |
| `blocksOf_bounded` | 无反例，n≤6，247 条链 | 均未闭合 | 可冻结 | 甲 1 辅助。取 n=5，[4,5) 的右端可等于 n。 |
| `blocksOf_pairwise_disjoint` | 无反例，n≤6，247 条链 | 均未闭合 | 可冻结 | 甲 1 辅助。[1,2) 与 [2,4) 端点相接，按右开语义不交。 |
| `blocksOf_length_le` | 无反例，n≤6，247 条链 | 均未闭合 | 可冻结 | 甲 3 基础界。n=3、切点 [0,1,2,3] 取到等号。 |
| `blocksOf_unique_cover` | 无反例，n≤6，247 条链 | 均未闭合 | 可冻结 | 甲 2 唯一性。i=3 时 [2,4) 的两个候选块号都只能是 1。 |
| `blocksOf_cover_iff` | 无反例，n≤6，247 条链 | 均未闭合 | 可冻结 | 甲 2 覆盖域。切点 [1,2,4,5]，i=1 在内，i=0、5 在外。 |
| `nested_trans` | 无反例，n≤6，0 至 3 行，21,844 座塔 | 均未闭合 | 可冻结 | 甲 1 辅助。跨两行仍是高行切点包含于低行切点，未倒置。 |
| `nestedCuts_laminar` | 无反例，n≤6，0 至 3 行，21,844 座塔 | 均未闭合 | 可冻结 | 甲 1 主结论。低行 [2,4) 可真包含于高行 [1,5)，不要求所有块互不相交。 |
| `upper_block_union_of_lower` | 无反例，n≤6，0 至 3 行，21,844 座塔 | 均未闭合 | 可冻结 | 甲 1 辅助。陈述排除高块截断低块；命名比实际结论强，见观察。 |
| `multiAddress_length` | 无反例，n≤6，0 至 3 行，21,844 座塔 | 均未闭合 | 可冻结 | 甲 2 辅助。每行一个 Option，空地址也占一格；是 List.length_map 的特例。 |
| `multiAddress_some_iff` | 无反例，n≤6，0 至 3 行，21,844 座塔 | 均未闭合 | 可冻结 | 甲 2 主结论。块号按半开端点取值，与单行唯一覆盖合用。 |
| `multiAddress_none_iff` | 无反例，n≤6，0 至 3 行，21,844 座塔 | 均未闭合 | 可冻结 | 甲 2 无地址情形。行内无覆盖返回 some none；行越界返回外层 none。 |
| `multiAddress_mono` | 无反例，n≤6，0 至 3 行，21,844 座塔 | 均未闭合 | 可冻结 | 甲 2 辅助。同一行 i=1、j=4 的块号 0、2 确可严格增加。 |
| `multiAddress_upper_some_imp_lower` | 无反例，n≤6，0 至 3 行，21,844 座塔 | 均未闭合 | 可冻结 | 甲 2 辅助。若高行覆盖 i，则被保留的左右边界间必有低行块覆盖 i。 |
| `threeFold_blocks_mul_le` | 无反例，n≤9，0 至 3 行，1,398,100 座塔；ThreeFold 成立 42,232，其中 40,186 座塔存在满足全部行前提的取值 | 均未闭合 | 可冻结 | 甲 3 相邻行引理。有两个有效行时比较它们，不涉及原始段到首行。 |
| `threeFold_blocks_pow_le` | 无反例，n≤9，0 至 3 行，1,398,100 座塔；ThreeFold 成立 42,232，其中 42,222 座塔存在满足全部行前提的取值 | 均未闭合 | 须改 | 甲 3 主结论。原式只累计行间的 r 次粗化，少计生成首行的一次。 |
| `threeFold_depth_bound` | 无反例，n≤9，0 至 3 行，1,398,100 座塔；ThreeFold 成立 42,232，其中 42,057 座塔存在满足全部行前提的取值 | 均未闭合 | 须改 | 甲 3 深度推论。非空行 r 对应深度 r+1，原界只约束 r 次行间粗化。 |


## 3. 须改 2 条，须删 0 条

两条均因阻断条件 (c) 退回。18 条原式在界内都没有反例；问题是两条深度公式算的不是票面所指的级。基线 `formal_math/Chan/Defs/Level/Tower.lean:17–28,34–38,71–80` 给出对应关系：底层是原始段，首行调用一次 `Stage.ascend`；`LevelTower.closingDir?` 在深度 0 读底层，在深度 `r+1` 读 `cuts[r]?`。仅就任意 `NestedCuts` 计算行号时，原来的两条界仍有意义，但都少数了第一次粗化。

**最小区别实例。** 一个原始段，唯一切点行是 [0,1]。该行有一个非空块；原 `ThreeFold` 因没有相邻行而成立。原数量界和原深度界都给出 1 ≤ 1。直接把指数改为真实深度 1 却没有添首行条件，便分别要求 1 ≤ 0 和 3 ≤ 1。这个实例反驳的是“只改指数就够”，不是原来的弱不等式。以下整段已由 Lean 的 `decide` 编译通过：

```lean
import Fm15AStmts
open Chan.Defs.Alt Chan.Proofs.CutChainBasics

private def row : CutChain 1 := ⟨[0, 1], by decide, by decide, by decide⟩
private def t : NestedCuts 1 := ⟨[row], by decide⟩
local instance : Decidable (ThreeFold t) := by unfold ThreeFold; infer_instance

example : ThreeFold t ∧ t.rows[0]? = some row ∧ blocksOf row ≠ [] ∧
    (blocksOf row).length * 3^0 ≤ 1 ∧ 3^0 ≤ 1 ∧
    ¬ (∀ b ∈ blocksOf row, b.1 + 3 ≤ b.2) ∧
    ¬ ((blocksOf row).length ≤ 1 / 3^1) ∧ ¬ (3^1 ≤ 1) := by decide
```

**完整替换签名。** 保留原辅助定义。相邻行的 `ThreeFold` 用于归纳步；`h0` 只管首行，要求每个半开块至少含三个原始单位段。取不到首行时不凭空加覆盖要求。两式均在原命名空间针对原辅助定义通过类型检查，并在原枚举范围内另验了新判据。

```lean
theorem threeFold_blocks_pow_le {n : Nat} (cuts : NestedCuts n)
    (h3 : ThreeFold cuts)
    (h0 : ∀ first ∈ cuts.rows.take 1, ∀ b ∈ blocksOf first, b.1 + 3 ≤ b.2)
    {r : Nat} {row : CutChain n} (hr : cuts.rows[r]? = some row) :
    (blocksOf row).length ≤ n / 3 ^ (r + 1) := by sorry

theorem threeFold_depth_bound {n : Nat} (cuts : NestedCuts n)
    (h3 : ThreeFold cuts)
    (h0 : ∀ first ∈ cuts.rows.take 1, ∀ b ∈ blocksOf first, b.1 + 3 ≤ b.2)
    {r : Nat} {row : CutChain n} (hr : cuts.rows[r]? = some row)
    (hne : blocksOf row ≠ []) : 3 ^ (r + 1) ≤ n := by sorry
```

`threeFold_blocks_pow_le` 现在给出第 `r+1` 级块数的整数商界。`threeFold_depth_bound` 现在对该级确有块时给出相应的原始段数下界。非空前提不能降成“有这一行”：单切点行有行无块，可以重复任意多次。相邻两行间的 `threeFold_blocks_mul_le` 本来就不负责首行与底层的关系，可以原样冻结。

**新前提也有非空实例。** 取 27 个原始段，三行切点分别为 [0,3,6,9,12,15,18,21,24,27]、[0,9,18,27]、[0,27]。三行分别有 9、3、1 个块，顶行是下标 2、实际深度 3，两条替换结论均取等。`Witnesses.lean` 用 `decide` 同时核过首行条件、相邻行条件、顶行取值、非空性及两个等号。

## 4. 遗漏

甲 1 无遗漏：`nestedCuts_laminar` 直接对各行所有半开块断言主干的 `Laminar`。甲 2 无遗漏：`multiAddress_some_iff` 给出块号与覆盖的双向关系，`blocksOf_unique_cover` 排除第二个块号，`multiAddress_none_iff` 处理没有覆盖的位置；合法切点行可局部起步，故不应要求每个位置在每行都有地址。

甲 3 唯一遗漏是从原始段到首行的三段条件及随之而来的正确深度界。原稿没有给出第 1 级的 `块数 ≤ n / 3`；行间乘三不等式只负责后续各级。两条替换签名合上这一缺口，不需要另立覆盖整个底层的前提。

## 5. 观察

**穷举覆盖。** 主干要求一行切点非空，允许单切点、非零起点、未覆盖尾部，也允许塔没有行或相邻行相等。`Enumerate.lean` 从 0 至 n 的非空子序列生成首行，以每个下行的非空子序列生成上行。每个切点子集只有一种严格递增排列；构造时 Lean 再决定非空、严格递增、有界及相邻行嵌套证书。给定 n，令 m=n+1，单行数为 2^m−1。在行数恰为 h 时（h≥1），每个切点只需指定它从底部连续出现了几行，故有 (h+1)^m−h^m 种；减项排除了空顶行。0 至 3 行的总数为 4^m。每个 n 的实际访问数都与此独立公式相等，详见 `enum-01.log` 至 `enum-18.log`。

**可判定版本。** `Predicates.lean` 调用原版 `blocksOf`、`allBlocks`、`Laminar` 与 `MultiAddress`，不调用草稿的占位定理。第 6、7 条的自然数位置检查到 n+1，所有更大位置因块右端不超过 n 而等价；第 6 条遍历全部能返回 some 并覆盖该位置的有序下标对。含行号、块号的蕴含只需检查满足 some 前提的取值；两个 iff 还检查越界得到的结果。第 12 条检查每个有限位置、所有有效块号、首个越界号，以及算法实际返回的号；行与块的存在量词由相应下标的查询结果确定。第 13 条按有行无块和无此行区分两层 Option。第 14 条遍历所有有序位置对，第 15 条从每个有地址的上行向下遍历到首行。最后三条枚举全部塔，先判定原 `ThreeFold`，仅在成立时检验结论；对替换式再另外判定首行宽度。

**前提和方向。** `Witnesses.lean` 的同一座塔给出表中甲 1、甲 2 的具体取值：n=5，低、中、高三行分别为 [1,2,4,5]、[1,4,5]、[1,5]。第 8、10、15 条用 r=0、s=2；第 10 条可取低块 [2,4)、高块 [1,5)，反向包含为假。第 6 条用 i=3、k=k′=1、b=b′=(2,4)；第 12 条取 i=3、r=0、k=1，第 13 条取 i=0、r=0，第 14 条取 i=1、j=4、r=0，第 15 条取 i=3、s=2、k=0。另取 n=6、行 [1,3] 可以在 Fin 6 内分别命中未覆盖前缀、左端、右开端点及其后缀。

原 `ThreeFold` 在 n=9 时有 4,760 座两行均有块的二行塔，三行均有块的三行塔恰有 1 座：[0,1,…,9]、[0,3,6,9]、[0,9]。第 16 条取 r=1、下行为中行、上行为顶行；第 17、18 条取 r=2、顶行为 [0,9]，都实际命中前提并取等。相反，重复两行 [0,1] 保持层状性但不满足三倍条件。这里“前提不可满足”没有命中任何一条。

**三个辅助定义。** `blocksOf` 将相邻切点依次配对，本身不编码开闭，谓词以 `lo ≤ i ∧ i < hi` 解读。`allBlocks` 保留所有行及重复块，主干 `Laminar` 允许相等块彼此包含，正合题意。`ThreeFold` 的计数方向正确：检查上行块所包含的下行块数，既不要求所有下行块都被上行选走，也不对未覆盖前缀、尾部强加分组。它没有检查首行块内有几个原始段，不能单独代表所有级的三段条件。

**主干重合与命名。** 在指定基线的 `formal_math/` 中，没有找到可直接替代这 18 条的 Chan 专用全称定理。第 11 条是钉选标准库的 `List.length_map` 直接实例，`List.length_map _` 已实际按原签名核过；六个裸战术均失败，并不表示这条需要另写归纳。第 1 条的等式已在 `CleanSplitUpper.lean:231` 以局部 `have hzlen` 出现，依据是 `List.length_zip` 和 `List.length_tail`，局部证明没有可引用的独立全名。第 12、13 条可复用 `List.getElem?_map`、`List.findIdx?_eq_some_iff_getElem` 和 `List.findIdx?_eq_none_iff`。前一个 some 刻画带有“此前都未命中”，原式要用单行不交性消掉这项；不能只把当前块满足判据当作首个命中。以上通用名称均经 `#check`。

票中提到的 `Chan.Proofs.CanonicalTower.cutChain_eq_of_marks` 与 `Chan.Proofs.CanonicalTower.nestedCuts_eq_of_map_marks` 判对象相等。`Chan.Proofs.CanonicalTower.Fit.nest` 只给相邻行嵌套，不能直接代替第 8 条跨任意行的传递性。`ChanTest.Closeout2320Regressions.w7_empty_and_reversed_blocks` 和 `ChanTest.Closeout2320Regressions.w6_non_zero_anchored_nested` 是具体见证。`Chan.Proofs.DirectionReadersStructure.min_base_len_block_three` 仅在带提取证书和 `RowMin` 的塔上处理深度 1，与第 18 条相邻而非同题。上述项目名称均已在该基线编译后 `#check`，输出分别在 `references.log` 和 `project-references.log`。

第 10 条名字 `upper_block_union_of_lower` 容易被读成“高块等于若干低块之并”；签名实际只排除相交而不包含。甲 1 要求的是层状性，不是写出并集等式，这条作为辅助可以冻结。第 1、11 条都是结构恒等式，不是因前提矛盾得出的空结论。

**结论：可冻结 16 条，须改 2 条，须删 0 条。** 两条替换仅核签名、有界输入与具体见证，没有提交一般性证明。
