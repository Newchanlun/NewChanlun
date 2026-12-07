# FM-12 陈述核验（#2590）

## 1. 环境

基线 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4`，取自 GitHub 提交归档。评论 7481573080 的 Lean 代码块按原换行提取，SHA-256 为 `db4844e1232ae472a10c41f05daa54892b26c5a2bca8bbc6107d658bcb562f75`，与指定值一致。OrbStack Linux aarch64，Lean 4.36.0（611c117b）。原样检查草稿退出 0，51 个占位警告。

空间预检：Orb 的 `/var/tmp` 可用 9,412,084 KiB，Mac 根卷可用 9,578,260 KiB，分别低于 10 GiB、12 GiB。按任务的低空间分支，将 `golden-packages-v4.36.0` 只读绑定到本任务的 `build/formal_math/.lake/packages`，在 Orb 内确认挂载选项为 `ro`。直接用指定工具链的 Lean 前端编译本任务所需的 Chan 模块，读取现成依赖，不跑七步。

## 2. 逐条表

价格域为 `Fin k` 的通常序与反序，k 依次取 1、2、3、4。列举每个合法闭区间、每个核含于外壳的组合、五个标签、每个长度 0 至 3 的列表参数。带首项时整表最长 4，两个列表参数均取同一界。函数域：对每个 k 取全部单调自映射（分别 1、3、10、35 个，含常值、恒等和部分合并），以及全部到 `Fin (k+1)` 的保序嵌入（分别 2、3、4、5 个）。反序同时反转源、目标。参数无额外前提时，表中的例子给出一个合法输入。

表中输入数是两个序及四个 k 合计的**满足全部前提、实际检查结论**的元组数，不是把假前提算作通过。置换只生成不同置换；子集关系只生成原表成员上的所有非空有序表，允许重复；映射后的候选核壳从目标域按四个等式筛选。这些筛选不丢任何满足前提的输入。`Enumerate.lean` 使用基线定义，`logs/enum-NN.log` 依次记录通常序与反序各自的四组（有效输入数，反例数）。探针在草稿原导入、原命名空间下对匿名陈述分别执行，一步后仍有目标即失败；列出全部成功战术，空集记作「都不行」。

缩记：`ij` 表示通常序中闭区间 [i,j]；`U`、`V` 表示核壳（核，壳）。未列同题的行没有在本基线 Chan 系列模块找到同签名定理。各行标号对应票面待证清单，不强把辅助性质算成票面交付。

| 名字 | 穷举 | 探针 | 判断 | 一句说明 |
|:---|:---|:---|:---|:---|
| `contains_refl` | 无反例；k=1…4，双序；40 | grind、aesop | 可冻结 | M0 辅助：取 a=01，区间覆盖自身；自反律无前提。 |
| `contains_trans` | 无反例；k=1…4，双序；240 | grind | 可冻结 | M0 辅助：03 包含 12，12 包含 11，传递方向正确。 |
| `contains_antisymm` | 无反例；k=1…4，双序；40 | 都不行 | 可冻结 | M0 辅助：令 a=b=12，两边互含迫使两个端点分别相同。 |
| `strictUp_irrefl` | 无反例；k=1…4，双序；40 | simp、grind、aesop | 可冻结 | M0 辅助：a=12 时检查同一低点与高点不可能各自严格升高。 |
| `strictUp_trans` | 无反例；k=1…4，双序；22 | grind | 可冻结 | M0 辅助：00、11、22 给出两次严格上升。 |
| `contains_or_strict` | 无反例；k=1…4，双序；292 | grind | 可冻结 | M0 辅助：01 与 12 同向上升，11 与 11 可双向包含；此处只断言穷尽，不断言四项互斥，见观察。 |
| `strictUp_not_contains` | 无反例；k=1…4，双序；54 | grind | 可冻结 | M0 辅助：01 到 12 两端都升高，与包含或下降不相容。 |
| `ofNonemptyInterval_toNonemptyInterval` | 无反例；k=1…4，双序；40 | rfl、aesop | 可冻结 | M0 辅助：01 转换后再返回，端点不变；定义等式而非假前提。 |
| `toNonemptyInterval_ofNonemptyInterval` | 无反例；k=1…4，双序；40 | rfl、aesop | 可冻结 | M0 辅助：独立构造 Mathlib 闭区间 [1,2]，反向往返保留值。 |
| `overlaps_iff_exists_common` | 无反例；k=1…4，双序；292 | grind | 可冻结 | 第 1 项：01 与 12 的公共价位只能是 1，00 与 22 无公共点。 |
| `overlaps_iff_lo_le_hi` | 无反例；k=1…4，双序；292 | 都不行 | 可冻结 | 第 1 项辅助：01 与 12 的交叉端点比较均成立，00 与 22 不成立。 |
| `overlaps_refl` | 无反例；k=1…4，双序；40 | 都不行 | 可冻结 | 第 1 项辅助：取 a=01，合法闭区间自身非空。 |
| `overlaps_comm` | 无反例；k=1…4，双序；292 | grind、aesop | 可冻结 | 第 1 项辅助：交换 01 与 12 不改变重叠；交换 00 与 22 也不改变不重叠。 |
| `overlaps_of_contains` | 无反例；k=1…4，双序；112 | 都不行 | 可冻结 | 第 1 项辅助：令 a=03、b=12，被包含区间自身非空。 |
| `overlaps_of_touch` | 无反例；k=1…4，双序；70 | 都不行 | 可冻结 | 第 7 项的通则：01 与 12 使 a.hi=b.lo 成立；具体单点见证见第 4 节。 |
| `overlaps_iff_not_gap` | 无反例；k=1…4，双序；292 | 都不行 | 可冻结 | 第 1 项辅助：00 与 22 只有向上缺口，01 与 12 两向都无缺口。 |
| `gapUp_not_gapDown` | 无反例；k=1…4，双序；42 | 都不行 | 可冻结 | 第 1 项辅助：给定 a=00、b=22 有向上缺口，反向严格不等式不成立。 |
| `gapUp_imp_strictUp` | 无反例；k=1…4，双序；42 | 都不行 | 可冻结 | 第 1 项辅助：00 与 22 使向上缺口成立；反向蕴含不成立，如 01、12。 |
| `interInterval_mem_iff` | 无反例；k=1…4，双序；746 | 都不行 | 可冻结 | 第 6 项：01 与 12 有交，p=1 是成员，p=0 不是成员。 |
| `interInterval_contained` | 无反例；k=1…4，双序；208 | 都不行 | 可冻结 | 第 6 项辅助：01 与 12 的交是 11，两边都覆盖它。 |
| `interInterval_greatest` | 无反例；k=1…4，双序；400 | 都不行 | 可冻结 | 第 6 项辅助：a=02、b=13、c=12 同时满足重叠及两个包含前提。 |
| `overlapsList_iff_exists_common` | 无反例；k=1…4，双序，表长 0…3；25,576 | 都不行 | 可冻结 | 第 2 项：01 与余表 [12,11] 的同一见证是 1；量词先选 p 再遍历全表。 |
| `overlapsList_iff_forall_lo_le_hi` | 无反例；k=1…4，双序，表长 0…3；25,576 | 都不行 | 可冻结 | 第 2 项辅助：00 加余表 [22] 能使右边全称为假，低点与高点量词的对象都含首项。 |
| `overlapsList_iff_pairwise_overlaps` | 无反例；k=1…4，双序，表长 0…3；25,576 | 都不行 | 可冻结 | 第 2 项辅助：01、12、11 两两重叠，00、22 则不；区间在一维线序上。 |
| `overlapsList_nil` | 无反例；k=1…4，双序；40 | 都不行 | 可冻结 | 第 2 项边界：首项取 01，只有余表为空，整组仍非空。 |
| `overlapsList_singleton` | 无反例；k=1…4，双序；292 | rfl、simp、grind、aesop | 可冻结 | 第 2 项边界：01 加余表 [12] 是两段闭交，重叠和不重叠均可取到。 |
| `overlapsList_perm` | 无反例；k=1…4，双序，表长 0…3；402,676 | 都不行 | 可冻结 | 第 2 项辅助：01::[12,11] 与 11::[01,12] 是跨首项置换。 |
| `overlapsList_of_superset` | 无反例；k=1…4，双序，表长 0…3；1,062,160 | 都不行 | 可冻结 | 第 2 项辅助：原表 [01,12,11] 有公共价 1，子表 [12,12] 的成员来自原表，允许重复。 |
| `overlapsList?_iff_exists_common` | 无反例；k=1…4，双序，表长 0…3；2,828 | 都不行 | 可冻结 | 第 2 项列表接口：整表 [] 必须返回假，[11] 返回真，非空前提不能删。 |
| `hullInterval_contains_head` | 无反例；k=1…4，双序，表长 0…3；25,576 | 都不行 | 可冻结 | 第 3 项：首项 12，余表 [01]；与主干私有 hullInterval_contains_init 同题。 |
| `hullInterval_contains_mem` | 无反例；k=1…4，双序，表长 0…3；66,072 | 都不行 | 可冻结 | 第 3 项：首项 12，余表 [01]，取成员 b=01；与主干私有 hullInterval_contains_mem 同题。 |
| `hullInterval_least` | 无反例；k=1…4，双序，表长 0…3；33,064 | 都不行 | 可冻结 | 第 3 项：c=03、a=11、bs=[02,23] 满足全部包含前提；是最小包络而非最大包络。 |
| `hullInterval_lo_attained` | 无反例；k=1…4，双序，表长 0…3；25,576 | 都不行 | 可冻结 | 第 3 项辅助：a=12、bs=[01]，低端取自 01；主干 hullInterval_extrema 已给见证。 |
| `hullInterval_hi_attained` | 无反例；k=1…4，双序，表长 0…3；25,576 | 都不行 | 可冻结 | 第 3 项辅助：a=12、bs=[23]，高端取自 23；主干 hullInterval_extrema 已给见证。 |
| `hullInterval_perm` | 无反例；k=1…4，双序，表长 0…3；402,676 | 都不行 | 可冻结 | 第 3 项辅助：[12,01] 与 [01,12] 是置换，首项也可改变。 |
| `relPos_holds` | 无反例；k=1…4，双序；2,952 | 都不行 | 可冻结 | 第 4 项：U=(00,01)、V=(22,12) 为向上扩张；返回标签本身提供存在见证。 |
| `relPos_eq_of_holds` | 无反例；k=1…4，双序；2,952 | 都不行 | 可冻结 | 第 4 项：同一 U、V 配 k=expansionUp 满足前提；所有满足 Holds 的标签只能等于返回值。 |
| `relPos_holds_iff` | 无反例；k=1…4，双序；14,760 | 都不行 | 可冻结 | 第 4 项：同一 U、V 配 expansionUp 为真，配 coresOverlap 为假；与前两行合起来给出唯一性。 |
| `relPos_swap` | 无反例；k=1…4，双序；2,952 | 都不行 | 可冻结 | 第 4 项辅助：交换 (00,01) 与 (22,12) 把向上扩张变成向下扩张。 |
| `relPos_self` | 无反例；k=1…4，双序；112 | 都不行 | 可冻结 | 第 4 项辅助：U=(11,02) 与自身的核重叠，不会误归入扩张。 |
| `relPos_separatedUp_iff` | 无反例；k=1…4，双序；2,952 | 都不行 | 可冻结 | 第 4 项辅助：(00,00) 与 (22,22) 的壳严格分离，端点相触不满足严格分离。 |
| `relPos_expansionUp_iff` | 无反例；k=1…4，双序；2,952 | 都不行 | 可冻结 | 第 4 项辅助：U=(00,01)、V=(22,12)，核分离、壳仅触边仍是向上扩张。 |
| `relPos_coresOverlap_iff` | 无反例；k=1…4，双序；2,952 | 都不行 | 可冻结 | 第 4 项辅助：(01,02) 与 (12,13) 的核仅在 1 相交，标签是核重叠。 |
| `relPos_expansion_imp_hulls_overlap` | 无反例；k=1…4，双序；1,036 | 都不行 | 可冻结 | 第 4 项辅助：(00,01) 与 (22,12) 的壳相触；交换两者也能满足另一个前提分支。 |
| `relPos_of_mapBarEmb` | 无反例；k=1…4，双序，全嵌入；14,204 | 都不行 | 可冻结 | 第 4 项换价辅助：通常序取 f(i)=i 或 i+1，目标选对应的核壳像；比已有 Center 特例更一般。 |
| `relPos_of_dualBar` | 无反例；k=1…4，双序；2,952 | 都不行 | 可冻结 | 第 4 项对偶辅助：取 (00,01)、(22,12)，将每个核和壳反序互换端点，即同时满足四个等式。 |
| `mapBar_contains` | 无反例；k=1…4，双序，全单调自映射；2,782 | 都不行 | 可冻结 | 第 5 项辅助：a=03、b=12，恒等与常值量化器都满足包含前提。 |
| `mapBar_overlaps` | 无反例；k=1…4，双序，全单调自映射；5,464 | 都不行 | 可冻结 | 第 5 项：01 与 12 相触，恒等与常值量化器都保持重叠；只要求正向。 |
| `mapBar_overlapsList` | 无反例；k=1…4，双序，表长 0…3，全单调自映射；235,304 | 都不行 | 可冻结 | 第 5 项列表推广：01 加 [12,11] 有公共价 1，恒等与常值量化器都能取。 |
| `mapBar_hullInterval` | 无反例；k=1…4，双序，表长 0…3，全单调自映射；809,508 | 都不行 | 可冻结 | 第 5 项辅助：a=12、bs=[01,23]，恒等和合并价格的映射均可与取包络交换。 |
| `mapBar_gap_reflect` | 无反例；k=1…4，双序，全单调自映射；610 | 都不行 | 可冻结 | 第 5 项辅助：恒等映射下 00、22 有像缺口，故前提可满足；只反射向上缺口，不能充当正向不保持的反例。 |

## 3. 须改与须删

可冻结 51 条，须改 0 条，须删 0 条，无替换签名。六种探针各对 51 个陈述独立运行，共 306 次；11 条至少被一种战术一步证完。两个区间转换的往返等式及 `overlapsList_singleton` 可用 `rfl`，前两条检验表示互转，后一条检验单元素折叠退化为二元重叠。其余一步成功的性质用到了序、端点不等式或定义。各条都有有效输入，未见不可满足前提或量词把待证结论预设为真。按陈述累计检查 3,231,344 个有效输入，界内反例为 0。

## 4. 遗漏

**第 5 项缺两个缺口不保持的反例。** `mapBar_overlaps` 覆盖了保持重叠。`mapBar_gap_reflect` 说的是「像有向上缺口，则原来有向上缺口」，这个方向正确。清单另要证明「原来有缺口」不能保证「像有缺口」。取常值映射 q(p)=0，原区间 [0,0] 到 [2,2] 有向上缺口，交换两者有向下缺口；两种顺序的像都变为 [0,0] 与 [0,0]。

**第 7 项缺具名或封闭的具体见证。** 折线 2 → 3 → 0 → 1 给出上、下、上三段 [2,3]、[0,3]、[0,1]，两处首尾相接，但第一与第三段不交。对于相触，[0,1] 与 [1,2] 的唯一公共价为 1；若要同样使用三段，将折线终点从 1 改为 2，三段的唯一公共价为 2。`overlaps_of_touch` 已覆盖相触算重叠的通则，不是这样的封闭见证。

[Witnesses.lean](Witnesses.lean) 的五个封闭 `example` 直接使用 M0/M1 定义，均以 `by decide` 独立通过 Lean 4.36.0 检查。它们是给主控补清单用的本地见证，不改原 51 条。主干已有另一种载体 `DirectedSeg` 的否定证书：

* `Chan.Audit.Math.LiteralRefutations.refute_b2_reply019ConnectedThreeAlwaysOverlapLiteral`
* `Chan.Audit.Math.LiteralRefutations.refute_b2_reply019NoBoundaryOnlyOverlapLiteral`

其余票面项均有覆盖：第 1、2、6 项分别是二元、列表及交区间的成员刻画；第 3 项由覆盖首项、覆盖余表成员、最小性合成；第 4 项由 `relPos_holds` 给出存在性，`relPos_eq_of_holds` 使任何两个满足条件的标签都等于返回值，故互斥。无需另列十个标签对。折线特例「三段之交等于首末两段之交」按票面归 FM-15。

## 5. 观察

1. **包络已有可复用的证明。** `hullInterval_contains_head`、`hullInterval_contains_mem` 分别与主干私有的 `Chan.Proofs.CleanSplit.hullInterval_contains_init`、`Chan.Proofs.CleanSplit.hullInterval_contains_mem` 同题。测试模块公开的 `ChanTest.Fm10bChoiceSignal.hull_mem_bounds` 同时覆盖首项和余表。生产侧宜直接引用公开的 `Chan.Proofs.SegLand.hullInterval_extrema`：它还给出 `hullInterval_lo_attained`、`hullInterval_hi_attained` 所需的见证，只需对称端点等式。`hullInterval_least` 的两条分量分别有私有的 `Chan.Proofs.CleanSplit.hullInterval_ge_lo_of_all`、`Chan.Proofs.CleanSplit.hullInterval_hi_le_of_all`。这些共用结果不构成删签名的理由，不必重新归纳列表。
2. **区间包含的四分与核壳位置的五分不同。** `contains_or_strict` 在拆开是否互相包含后，与私有的 `Chan.Proofs.PenInvariantsUniqueness.strictUp_or_strictDown_of_not_hasInclusion` 为等价表述；其四支在 a=b 时可同时满足两个包含分支，陈述只要求析取。第 4 项的五个 `RelPos.Holds` 才要求互斥。通常序 `Fin 4` 的 35 个合法核壳构成 1,225 对，向上分离 45、向下分离 45、向上扩张 220、向下扩张 220、核重叠 695，各标签都能实际出现。见 `Labels.lean`、`logs/labels.log`。
3. **不要把已有嵌入特例当成一般单调映射。** `Chan.Proofs.InterfaceLaws.relPos_mapEmb` 的输入是两个 `Center` 的 `zZone`，草稿接收任意合法 `CoreHull`。`Chan.Proofs.InterfaceLaws.mapBarEmb_overlaps`、`Chan.Proofs.InterfaceLaws.mapBarEmb_overlapsList`、`Chan.Proofs.InterfaceLaws.mapBarEmb_hullInterval` 接收反射序的嵌入，不包含可压平价格的量化器。前两条原有双向结论不能照搬给量化器，草稿所写的正向结论正确。

上述主干名字均在 [Baseline.lean](Baseline.lean) 中做了 `#check`，完整类型见 [logs/baseline-check.log](logs/baseline-check.log)；私有名仅在核验文件中通过 `import all` 读取。枚举器的标签交换函数与原草稿逐构造子的定义相等，由 [SwapLink.lean](SwapLink.lean) 的 `rfl` 单独核对。
