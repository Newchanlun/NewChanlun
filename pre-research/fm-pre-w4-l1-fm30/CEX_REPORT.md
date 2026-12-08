# FM-30 陈述冻结前核验

## 1. 环境

基线 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`。宿主 Apple Silicon，开始时 `df -h`：系统盘 926 GiB，可用 62 GiB；AgentStorage 931 GiB，可用 21 GiB（使用率 98%）；OrbStack 原生卷 116 GiB，可用 59 GiB。Linux aarch64 Lean 4.36.0，工具链提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。仅从指定归档解出 formal_math 与 fm_env.sh。金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 在任务的 `formal_math/.lake/packages` 上只读绑定，findmnt 报 `ro,relatime`。Lean 直接读取预编译依赖，只精化本基线的项目模块和核验稿，不启动 Lake 依赖构建。

陈述与判例分别从指定评论提取，保留末尾单换行。两项 SHA-256 分别精确匹配 `a9256678f82d7efe70725d4b9cebe795f323a55d20070bcdce845c81afa42a2f`、`be6bcecd6959184fb058b5c5f081c61c306b69c2a0b07e6a821e95803e0b9423`。原 27 个签名通过类型检查。6 个判例仅替换证明体为 `decide +kernel`，全部通过。

## 2. 逐条表

价格实例一是通常序 `Fin 4`（10 种合法区间），实例二是 `OrderDual (Fin 3)`（6 种合法区间）。每个适用实例跑两种初始方向；两个策略参数独立取值。每个有函数参数的价格域各取两个嵌入：通常序的 `i ↦ i`、`i ↦ 2*i+1` 到 `Fin 9`，以及它们在三价格域到七价格域上的对偶。单价、等值列、连续包含均未过滤。以下记号给出每行的界：

* R：原始列长 0 至 5。S：R 后再独立追加任意一根。P：拼接后总长 0 至 5，每一切点均枚举，含左右任一为空。T：任意首两根，另有长 0 至 5 的余列，整列最长 7。
* A：单根。B：有序区间对。M：每根合法区间配尽 3 个跨度 [0,0]、[0,1]、[1,1] 与两处独立取 0 或 1 的极值下标，每个价格域分别有 120、72 种 M。两根的跨度不必相接，极值下标不必在跨度内。C：候选参数 a 遍历 M，若真实首项或末项不在池中则另加入。前件 `some a = ...` 最多仅有一个解；先按等式过滤再检结论。第 22 行直接按这个唯一解计数。
* L：在 M 字母表上的合并列长 0 至 5。长度至 2 逐列直接检查。长度 3 至 5 按实际表头、原列是否成链、像列是否成链的四格状态合并等价后缀，逐个向左添加 M 中的每个元素，累加精确重数。因为 IsChain 只新增一条相邻边，同一格的所有词产生相同更新；每层两个布尔值不一致的格都必须为零。这里报告覆盖的不同输入数，不是循环体调用数。
* 数量合并两个价格域，条件行另报前提命中数。探针独立试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`，不导入草稿定理。说明中的小区间默认在通常序 Fin 4。

| 名字 | 穷举 | 探针 | 判断 | 一句说明 |
|:---|:---|:---|:---|:---|
| `klineNormalize_inclusionFree` | 无反例；R，240,884 组 | 都不行 | 可冻结 | 项 1；输入 [0,0]、[1,1] 的输出有相邻项，不靠空列成立。 |
| `klineNormalize_adjacent_strict` | 无反例；R，240,884 组 | 都不行 | 可冻结 | 项 1；[0,0] 到 [1,1] 严格上升，倒序严格下降。 |
| `not_hasInclusion_iff_strict` | 无反例；B，136 组 | grind | 可冻结 | 项 1；相等区间含而不严格，两个不同单价可严格而不含。 |
| `klineNormalize_singleton` | 无反例；A，32 组 | rfl、aesop | 可冻结 | 项 2；任取 [1,2]，低高下标都为 0。 |
| `klineNormalize_of_inclusionFree` | 无反例；R，240,884 组，前提命中 10,992 | 都不行 | 可冻结 | 项 2；[0,0]、[1,1] 满足前提且生成两个独立来源。 |
| `klineNormalize_idempotent_range` | 无反例；R，481,768 组 | 都不行 | 可冻结 | 项 2；第一次可真合并，第二次方向任取，只比较值域。 |
| `klineNormalize_length_eq_iff` | 无反例；R，240,884 组 | 都不行 | 可冻结 | 项 2；不同单价保长，相等单价会缩短，两侧都取到。 |
| `klineNormalize_eq_nil_iff` | 无反例；R，240,884 组 | 都不行 | 可冻结 | 项 3；空输入和单根分别检验等价式的两种真值组合。 |
| `klineNormalize_length_le` | 无反例；R，240,884 组 | 都不行 | 可冻结 | 项 3；相等两根使不等式严格，不相含两根取等号。 |
| `klineNormalize_rawCount_sum` | 无反例；R，240,884 组 | 都不行 | 可冻结 | 项 3；两根相等时输出只有一项，该项 rawCount 为 2。 |
| `klineNormalize_source_chain` | 无反例；R，240,884 组 | 都不行 | 可冻结 | 项 3；两个不同单价产生相接跨度，不靠单项成链。 |
| `klineNormalize_head_source` | 无反例；R×C，28,101,932 组，前提命中 240,880 | 都不行 | 可冻结 | 项 3；取 [1,2] 及其 singleton 0，head? 前提成立。 |
| `klineNormalize_getLast_source` | 无反例；R×C，28,250,880 组，前提命中 240,880 | 都不行 | 可冻结 | 项 3；取 [1,2] 及其 singleton 0，getLast? 前提成立。 |
| `klineNormalize_lowAt` | 无反例；R，240,884 组 | 都不行 | 可冻结 | 项 7；向上合并 [0,3]、[1,2] 后低价来自第 1 根。 |
| `klineNormalize_highAt` | 无反例；R，240,884 组 | 都不行 | 可冻结 | 项 7；同一合并的高价来自第 0 根，低高来源可分开。 |
| `klineNormalize_range_within_raw_hull` | 无反例；R，240,884 组 | 都不行 | 可冻结 | 项 7 的较弱推论；低、高各自寻找跨度内见证，不要求同根。 |
| `klineNormalize_snoc_nil` | 无反例；A，32 组 | rfl、aesop | 可冻结 | 项 5；空前缀追加 [1,2] 确立递推起点。 |
| `klineNormalize_snoc_of_inclusion` | 无反例；S×C，277,059,840 组，前提命中 1,260,332 | 都不行 | 可冻结 | 项 5；xs=[[0,3]]、a=其 singleton 0、b=[1,2]，两前提成立。 |
| `klineNormalize_snoc_of_not_inclusion` | 无反例；S×C，277,059,840 组，前提命中 1,073,828 | 都不行 | 可冻结 | 项 5；xs=[[0,0]]、a=其 singleton 0、b=[1,1]，两前提成立。 |
| `klineNormalize_dropLast_prefix` | 无反例；P，1,416,884 组 | 都不行 | 可冻结 | 项 5；三个逐升单价后再追加，受保护前缀可有两项。 |
| `klineNormalize_length_mono` | 无反例；P，1,416,884 组 | 都不行 | 可冻结 | 项 5；追加包含时长度不变，不含时增加。 |
| `klineNormalize_append_last_source_first` | 无反例；P×C，165,524,736 组，前提命中 1,176,000 | 都不行 | 可冻结 | 项 5；xs=[[0,3]]，a=其 singleton 0，追加 [1,2] 后同位置跨度向右长。 |
| `klineNormalize_policy_irrelevant` | 无反例；T，45,788,064 组，前提命中 18,225,648 | 都不行 | 可冻结 | 补充项；首对 [0,0]、[1,1] 满足前提，含首对可见判例反向对照。 |
| `hasInclusion_mapBarEmb` | 无反例；B，272 组 | 都不行 | 可冻结 | 项 4；包含与非包含两类区间均经两种严格嵌入检验。 |
| `mergePair_mapEmb` | 无反例；M²，78,336 组 | 都不行 | 可冻结 | 项 4；比较整个结构，两个来源可倒置或重叠，两极值下标可乱填。 |
| `klineNormalize_mapEmb` | 无反例；R，481,768 组 | 都不行 | 可冻结 | 项 4；比较整个合并列表，不仅检查价格。 |
| `isInclusionFree_mapMergedBar_iff` | 无反例；L，54,108,945,028 组 | 都不行 | 可冻结 | 项 4；扰动来源与极值字段，包含和非包含两侧都可取到。 |

统计：可冻结 27 条，须改 0 条，须删 0 条。27 条中只有三条被所试战术一步证完。第 3 行由 `grind` 证完，是线序区间的实质分类；第 4、17 行均可由 `rfl` 或 `aesop` 单独证完，给非空单根输出及空前缀递推定基。两行定义等价，但承担的票面位置不同。没有把“已有同题”或“战术一步成功”算作阻断。

## 3. 须改与须删

无。没有替换签名。原陈述均未触发反例、前提不可能、偏离对应目标或类型检查失败这四项。

## 4. 遗漏

七项目标均有落点。第 1 项由表第 1 至 3 行覆盖，第 2 项由第 4 至 7 行覆盖，第 3 项由第 8 至 13 行覆盖，第 7 项由第 14 至 16 行覆盖，第 5 项由第 17 至 22 行覆盖，第 23 行另作初始方向的补充，第 4 项的严格换价部分由第 24 至 27 行覆盖。不在 27 行里的是第 4 项的镜像部分和第 6 项的实物判例：前者引用现有 `Chan.Proofs.PenInvariantsDual.klineNormalize_dual`，后者由本次独立通过内核的两组外包线补齐。合并这三处材料，没有待证清单遗漏。

## 5. 观察

### 追加一根：三种情形互斥且穷尽

输入为空时直接生成下标 0 的单根。输入非空时，由第 8 行可知已有输出非空，因此必有且只有一个末项 a。它与新根要么包含，要么不包含，分别对应第 18、19 行，可据此完整续算。在包含分支，先前只有一个输出项时没有过非包含步，方向仍为初始方向；已有两项以上时，最近一次非包含步使两个高点严格有序。其后连续包含只会向上取较大值或向下取较小值，不能跨回前一项的高点，所以从末两项读到的方向仍对。第 19 行不必调用 lastDir，因为当前根独立落位。另将任意字段的空列、单项和两项逐一与只保留相同值域的版本对照，两个方向合计 39,556 组，lastDir 结果完全一致。对更长列该函数也只读末两项。

### 幂等：值域不变，来源必须按新坐标解释

设 z 是第一遍输出，第二遍输入只是 z 的各项值域。第一次合并的原始来源不能从这些值域单独复原。更强的结论是第二遍的第 j 项恰为 `MergedBar.singleton z[j].range j`：跨度是 [j,j]，低、高下标均是 j，策略 q 任意。严格的列表签名如下。它在“第一遍输出无包含”和“无包含输入逐根成为 singleton”两个草稿命题成立时就是直接推论，这个条件推导由 Lean 核过。

```lean
def fullIdem {P : Type} [LinearOrder P]
    (p q : InitIncludePolicy) (xs : List (Bar P)) : Prop :=
    let z := klineNormalize p xs
    klineNormalize q (z.map (·.range)) =
      (z.map (·.range)).zipIdx.map (fun t => MergedBar.singleton t.1 t.2)
```

若要在原始坐标下比整个记录，保留 z：分别用第二遍的 source.first、source.last 查 z 中相应项的来源首、来源末；用第二遍的 lowAt、highAt 分别查 z 中相应项的 lowAt、highAt。值域保留第二遍自己的值域。`Strong.lean` 的 `liftToRaw` 实现四处查表，越界返回 none。上述单根公式与 `twice.mapM (liftToRaw z) = some z` 共同检过 481,768 组。若不重排，向上规范化 [[0,3],[1,2]] 的首轮来源为 [0,1]，低、高下标为 1、0；第二轮同一值域的来源为 [0,0]，低、高下标均为 0。这个不等式已由 `decide +kernel` 核过。反例针对未重排的强化式，不针对第 6 行。

### 主干同题与复用边界

下列行号均属于指定基线。普通导入看不到的私有名用 `import all` 作 `#check`；精化输出在 `existing.log`，具体回归的检查在 `controls.log`。

| 草稿或票面 | 主干全限定名与行号 | 能复用的结论 |
|:---|:---|:---|
| 第 1 行 | `Chan.Proofs.PenStateMachine.normalized_free`，PenStateMachine.lean:501，private | 命题完全相同。 |
| 第 11、14、15 行 | `Chan.Proofs.PenStateMachine.normalized_provenance`，PenStateMachine.lean:538，private | 第二合取就是第 11 行；第一合取的 normInside 给出了两处下标的跨度界。它没有原始下标处低价或高价相等的结论。 |
| 票面第 4 项镜像 | `Chan.Proofs.PenInvariantsDual.klineNormalize_dual`，PenInvariantsDual.lean:1205 | 正是目标，策略要翻转，映射交换低、高下标。公开定理可直接引用。 |
| 第 3 行的区间二分 | `Chan.Proofs.PenInvariantsUniqueness.strictUp_or_strictDown_of_not_hasInclusion`，PenInvariantsUniqueness.lean:39，private；`Chan.Proofs.OrderIntervals.contains_or_strict`、`Chan.Proofs.OrderIntervals.strictUp_not_contains`，OrderIntervals.lean:50、63 | 前者已证正向；后两条公开结果合用，下降时交换两根，可得整个双向式。PenStateMachine.lean:468、478 的私有 `Chan.Proofs.PenStateMachine.normFreeOfAlign`、`Chan.Proofs.PenStateMachine.normTurn` 则是有方向参数的两侧。 |
| 第 24 行 | `Chan.Proofs.SymmetryBasics.mapBarEmb_contains`，SymmetryBasics.lean:151 | 已证单向 contains 在换价前后的双向等价；交换 a、b 再取析取，得到第 24 行。 |

`Chan.Proofs.PenInvariantsDual.hasInclusion_dualBar_iff`（:58，private）、`Chan.Proofs.PenInvariantsDual.isInclusionFree_dualMergedBar_iff`（:64）、`Chan.Proofs.PenInvariantsDual.mergePair_dual`（:1145，private）和 `Chan.Proofs.PenInvariantsDual.klineNormalize_loop_dual`（:1149，private）属于镜像族，不是 24 至 27 行的保序嵌入版。`Chan.Proofs.PenStateMachine.normPersist`（:472，private）给出方向在连续合并中的保持。PenBridge 没有与 27 行同题的一般定理：例如 :158 的 `Chan.Proofs.PenBridge.parsePens_klineNormalize_isChain_links` 判的是输出的笔链；PenStateMachine.lean:7867 的私有 `Chan.Proofs.PenStateMachine.tail_locality_normalized` 也判末分型，不判规范化输出前缀。私有结论建议在其所在模块提供公开入口，或提取公共引理，不必重证。

具体回归不是一般定理：Fm10dBaseRegressions.lean:56、59、61、64 分别是 `ChanTest.Fm10dBaseRegressions.w1_klineNormalize_barKeys`、`w1_klineNormalize_inclusionFree`、`w1_klineNormalize_equal_cascade`、`w1_klineNormalize_mirror_ok`。ChanTest/PenBridge.lean:83 的 `ChanTest.PenBridge.witness_kline_append_not_pen_prefix` 是追加后笔前缀可变的例子，不能反驳第 20 行。

### 六条判例实际说明了什么

| 判例 | 内核与语义 |
|:---|:---|
| `swallowA_drops_unique_high` | 通过。原始高点 [1,0,2] 中只有末根取 2；两种初始方向的输出高点均为 [1,0]。这个输入也是 ChanExplore/Examples.lean:128 的 `ChanExplore.outerDropsHigh_found` 在探索版搜索器找到的输入，本次检的是正式函数。 |
| `swallowB_drops_unique_high` | 通过。三根都非单价，输入高点 [11,10,12]，输出高点 [11,10]。原始最高价 12 只出现一次，所有输出高点严格低于它。该陈述显式覆盖初始向上。 |
| `policy_matters_on_first_inclusion` | 通过。首对包含时，向上得 [6,10]，向下得 [5,9]，所以“首对不含”的前提不可任意删去。首对包含并非策略必然改变输出，例如两根完全相同。 |
| `append_rewrites_last_only` | 通过。第一项整条记录不动，末项由 [3,8] 变成 [4,8]，来源末与低点下标都变为 2。 |
| `inclusion_not_transitive` | 通过。A 含于 B，B 包含 C，但 A 与 C 互不包含。等式给出 A、B、C 次序的唯一输出 [3,9]；标题若还意指“两个排列输出不同”，判例正文只计算了一个排列，没有写出第二个比较。 |
| `quantizer_does_not_commute` | 通过。除 4 取整前输出两项，取整后只剩一项；先规范化再逐项映射不会改变项数，所以两条路线不相等。 |

复核入口：`Enum30.lean` 与 `enum.log` 对应有界模型；`Probe_*.lean` 与 `probe_*.log` 对应一步战术；`Strong.lean` 与 `strong.log` 对应强化式和坐标；`WitnessKernel.lean` 是实际运行的内核判例。表中“可冻结”指本次检查没有命中四种阻断条件。
