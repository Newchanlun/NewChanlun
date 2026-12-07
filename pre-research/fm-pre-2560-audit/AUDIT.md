# #2560 仓外独立核验

裁决：七项数学命题均成立。第 1 项可以作为下游饱和性依据。作者把两个爬山见证的端点秩变化写反了，需要更正文档与见证注释，不需要改预算证明。以下结论针对研究稿，不是入库 PR 的七步验收。

审核人：gpt-6.2-astra，非作者。工作目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2560-audit/`。开工时远端 `git ls-remote origin refs/heads/main` 与本地 `origin/main` 同为 `c2b2586c5504c5f022fa0bc1ef8d35e4e87c0ca6`。作者基线为 `74f4d38f7e3ded7075ea71effb9f2c0ef46e5e47`；两者间仅 #2561 合入，数学包仅新增 `Chan/Audit/Math/LiteralRefutations.lean`。所审基础定义与 `PenBridge` 无差异。

本机原报告及八文件与镜像 `35a2e991b4efd4e6aa33032aa53d1e37ac346b91` 同路径对象逐字节相同。依据为票 #2560、裁定 `cafc9adeed14b7e9a11adc1fb861b322f60cf2df` 第 2、3、4、6.3 节，以及盘点镜像 `a04d281f7fdb58560ea898604c252f7964b91477` 中独审第 9 项与 `inventory/CLOSEOUT.md` 第 4.2 节。

## 通用核验

用 Lean 4.36.0，单线程，将基线从 Git 对象取副本。先重编 9 个主干依赖模块至 PenBridge，再按依赖顺序编译研究稿。统一 `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`；未使用作者的编译产物。八份 SHA-256 均与原报告第 4.1 节一致。

| 文件 | 退出码 | 秒 | SHA-256 |
|:---|---:|---:|:---|
| PenCommon.lean | 0 | 2.416 | `2030e92aeb200e254ebcc8225736aaf51cde7f81f8f2a9bfa19acd646d2e7e12` |
| R5_Budget.lean | 0 | 1.798 | `aad0fe707e1af8234d93fb12a46c38f009b690fcc7b348454d136354b4aff4db` |
| INV_P123.lean | 0 | 3.570 | `24da15173ec92bf9d7158d1a79eb475f1df40169b3c8cc0ead0dbf321edc5eeb` |
| INV1_Decomp.lean | 0 | 2.792 | `e33f58b2dad49c98f5f15309965d966abe3a2f293922f780d98ec2c8c9aaa37a` |
| StateCriterion.lean | 0 | 0.965 | `126bac79e9a10c1795ab957bb3c50d6d15b91e178391c5a5e70143af3c1bde3d` |
| INV2_Dual.lean | 0 | 4.942 | `0210d480f6e2fca448a36c51ab6ca3bf8d1cf7b77937411bd84d27820db35bc3` |
| TU12_R10_Uniqueness.lean | 0 | 14.085 | `d9221584212bdb78793df5c7aee2c194855e46d79fb0f0063c20e5d648393a1a` |
| R5_StepWitnesses.lean | 0 | 1.758 | `8c2a9921effadf6cc52d773fe922aad3d746a1c8684425c7a9942faa9ff5f699` |

对八份全文逐词扫描，`sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`partial`、`opaque` 各零处。全部 `set_option`：无，包括关闭检查和调整深度、心跳的选项。审阅文件中用于打印全名和隐藏长证明项的选项不属于被审八文件。

原报告第 4.2 节 32 个名字逐一 `#print`、`#print axioms`，没有漏项。14 条为 `[propext, Classical.choice, Quot.sound]`，18 条为 `[propext, Quot.sound]`，每条均与原表相符。完整陈述及逐条公理在 `logs/Names.log`，证明项依赖在 `logs/Dependencies.log`。

打印结果中用到的目标常量均为 `Chan.Defs.Base` 下的 `penPivots`、`penPivots.penRepair`、`penPivots.saturatePivots`、`penChoicesSaturated`、`penChainUndominated`、`ValidPenDecomp`、`ValidPenPair`、`scanLocalFractals`、`parsePens`、`penOnlineState`、`klineNormalize`。见证的表面陈述调用自己的计数器，展开该计数器后才涉及主干；另用独立计数器交叉核验。没有本地同名重定义、`local notation` 或 `open … hiding`。五个自定义 `abbrev` 是 `Fm2560.EdgeRel`、`MemberInv`、`ClusterInv`、`StackInv` 和明确标旧的 `ValidPenDecompOld`。前四个描述布尔边及栈成员不变量，最后一个未冒充主干强化谓词。

## 1. R-5 预算充分：成立

**可写入主干的注释：** 对任意线性序价格类型、笔规则、合并 K 线列和破平策略，设扫描所得局部分型数为 n。从解析器实际折栈锚链出发，成功修补至多 2n² 次；以 2n²+1 为燃料返回的链再从链首调用 `penRepair` 必得 `none`，因而满足 `penChoicesSaturated`。无额外输入前提。

精确匹配：`r5_penPivots_budget_sufficient` 写最终的 `penPivots r bars tie`；`r5_saturatePivots_reaches_fixpoint` 写展开式。`BudgetExact.lean` 按盘点 4.2 的四个 let 抄目标，两条定理分别一次 `exact` 通过。量词为任意宇宙的 `P`、`[LinearOrder P]`、`r`、`bars`、`tie`。两条研究稿定理中取早只是可省略实参的默认值。无非空、无包含、归一化来源、规则字段或破平限制。

```lean
let allPivots := scanLocalFractals bars
let edge := fun a b => decide (ValidPenPair r bars a b)
let init := ((allPivots.foldl (penPivots.stepPivots edge) []).head?.map
  (fun c => (c.first.1 :: c.first.2).reverse)).getD []
let out := penPivots.saturatePivots tie edge allPivots
  (2 * allPivots.length ^ 2 + 1) init
penPivots.penRepair tie edge allPivots none out = none
```

`Pen.lean:146至152、216至247、254至260`：外层给 `saturatePivots` 的第四参是燃料；后者每轮给 `penRepair` 的第四参才是 `prior := none`，表示从链首开始，没有已固定的前驱。递归查尾部才传 `some a`。等式右边的 `none` 是没有可执行的修补，与左边这个无前驱实参不是一回事。

证明的三处承重引理（文件 `R5_Budget.lean`）：

1. `penRepair_potential_lt:158`。令 V 为全体候选，n 为其长度。秩为 `1 + (V.filter (preferPivot tie x ·)).length`，链势为所有端点的 `n + rank(x)` 之和。在 V 中，自身不能严格优于自身，所以秩至多 n；传递性和旧端点自身给出严格替换时的秩差。对任意布尔边和前驱，只要 xs 的成员均在 V，每次返回 `some ys` 都严格增势。逐分支：前扩替换首点并多一个点，净增至少 2；后扩时当前后缀必是单点，从一变二，净增至少 2；择优替换至少增 1；内部细分插两点至少增 2(n+1)；只有尾部发生修补时保持头部，递归取得严格增量。空链不可能成功修补。无分支被绕过。
2. `chainPotential_le_two_mul_sq:136`。成员包含不是长度界。扫描从逐根移动的窗口得到 V 按 first 严格递增；`ValidPenPair` 强制 `a.first + 3 ≤ b.first`，故合法链也按 first 严格递增，不会重复。同一排序下，成员包含给出保序子列，故链长至多 n，每项至多 2n。起始成员包含与合法边由 `foldl_stepPivots_inv` 得到；`penRepair_preserves_all` 保持两者。没有假定输入本身无包含。
3. `saturatePivots_fixpoint_of_budget:258`。对 fuel 作普通归纳：正燃料时成功一步至少增势 1；燃料为零时，若还可修补，则合法后继势会超过 2n²，矛盾。一般引理要求边沿 first 前进、V 有序、xs 是 V 内合法链，且 `2*n^2 ≤ Φ(xs)+fuel`。这些条件对实际锚链已证。可取 fuel 为 2n²；主干多给一次检查额度。这里的步数是成功改链次数，不是扫描次数或执行时间。

桥接是单向的：`penChoicesSaturated_of_penRepair_none:345` 对任意 V、xs、prior，以 `decide (ValidPenPair r bars · ·)` 作边，由 `penRepair tie edge V prior xs = none` 推出 `penChoicesSaturated r bars V prior xs = true`。它逐项排除等值替身延伸、严格更优替换与细分，并递归检查剩余链。反向不成立：`AuditSteps.saturatedNeedNotBeFixed` 给出反例，7 根锯齿老笔的实际锚链已声明式饱和，取晚仍可做等值替换。强化分解另需不被两端同时压过，不能把该项算进这个桥。

独立计数器直接调用主干修补，记录链到首次 `none`，并要求终链等于实际 `penPivots`。20 条定宽五价档伪随机输入，种子 2560，根数 20 至 40、分型数 5 至 19；每条都跑老笔、新笔、六根笔、开启分型区间开关的新笔，各配取早和取晚。160 次的成功修补介于 0 至 6，全部不超过各自 2n²。四个命名例的 (n, 步数) 分别为锯齿 7 (5,2)、锯齿 13 (11,5)、爬山 14 (11,6)、爬山 24 (21,14)，独立计数及与实际终链相等也由 `decide` 核实。两份爬山例的总步数正确，替身秩的解释相反，详见勘误。

## 2. INV-1：成立

裁定 210 行的四层要求均有对应。合法链是保序子列和合法相邻边（`inv1_sublist`、`inv1_isChain_validPenPair`）；旧 S 与强化 S⁺ 分别有 `inv1_validPenDecompOld`、`inv1_validPenDecomp`；非空见 `inv1_nonempty_of_scan_nonempty`；连接不截断见 `inv1_parsePens_length_eq`，即笔数恰为保留分型数减一（自然数截断减法）。最后一项不是分解谓词的合取项。非空引理写作「输出为空 ⇒ 扫描为空」，即所需方向的逆否表述，非空扫描时由 INV-P3 给出实际成员。

旧 S 是四项：保序子列、每条相邻边合法、非空扫描不许空解、旧的选择饱和。第四项只检查实际首尾能否直接延伸，另拒绝接通两邻的严格更优同性替换及在相邻端点间插入两个点形成三条边，并逐点递归。`ValidPenDecompOld` 忠实保留这四项。我也逐项核对了裁定前提交 `261e5fa0bc583cd3558510e7e9c1bdc0eb220a5e` 的 `Pen.lean`：旧谓词的四项、前后延伸、支配与细分测试均一致。主干 `ValidPenDecomp` 将延伸扩大到仍接得上另一侧邻点的同极性等值替身，并增加不得被一支合法笔两端同时严格压过的第五项，吻合裁定 265 至 311 行。S⁺ 推 S 时，可用端点自己作替身。旧 S 没有被悄悄换成 S⁺。

`inv1_chainUndominated` 的反证：任何合法笔有一顶一底，必有一端与首极性相同。若两端各压过链内全部同性端点，该端就严格胜过 INV-P3 已保留的全历史最优点，矛盾；扫描为空时连候选笔也不存在。`inv1_choicesSaturated` 用预算的单向桥；两条完整分解依赖它。子列、合法边、非空、不被压过、连接长度的证明均不用预算文件中的声明。

## 3. INV-2：成立

价格类型换为 `OrderDual P`。主干 `Chan.Defs.Path.dualBar` 把原 hi 放到对偶 lo、原 lo 放到对偶 hi；`dualMergedBar` 保留 source 并交换 lowAt、highAt。`dualLocalFractal` 保留 first，依原顺序映射左、中、右三根，翻转顶底；center 与极值原始下标不变。`dualRetainedFractal` 同时映射 pivot、previous；`dualPen` 映射起点和终点而不交换两者；`dualOnlineState` 翻方向、保阶段。`Cases.lean` 直接对点价序列 [2,9,3] 扫描得中心 1 的顶，映射后确为中心 1 的底，底的对偶价格还原为 9。不是恒等映射。

`inv2_penPivots_dual`、`inv2_parsePens_dual`、`inv2_penOnlineState_dual` 都用同一 tie；两种策略只看时间先后，符合裁定 95、211 行「取早对偶后仍是取早」。旧 S 和 S⁺ 对偶均是双向等价。`klineNormalize_dual` 左侧用 `⟨policy.initial.flip⟩` 及 `xs.map dualBar`，右侧为原策略归一化结果逐根 `map dualMergedBar`，端到端取笔也已证。全程未倒转时间序列，无额外无包含或规则前提。

## 4. INV-P1 至 INV-P3：成立

P1：扫描非空时，实际折栈非空，末帧首代表的性质是第一个分型的性质。首分型建单帧栈；单步保持 `StackPolInv`，故任意处理前缀也成立。P2：从满足该结构不变量的栈作一步，所得栈仍满足它；栈底首代表要么是原代表，要么恰为本次新分型，且同性质、`betterExtreme = true`。这允许等值者加入帧，不把帧成员变动误称为栈底代表被替换。

P3：扫描为 f₀ :: fs 时，存在输出成员 c，性质等于 f₀.kind；对每个扫描到的同性 y，若首极性为顶则 y.extreme ≤ c.extreme，否则 c.extreme ≤ y.extreme。只保证至少一个达到该价格的位置，不保证第一个、唯一一个或全部并列位置。证明先在在线栈中保持最优帧，说明实际锚链含该帧的等值成员，再证明任意燃料下的修补不会丢失这个性质；不要求达到不动点。

给 #2562 的独立补证 `Audit2560.isolatedExtrema`：设扫描非空，达到首极性全局极值的**每个**分型 c，对扫描中的**每个** y 均无合法边 c 到 y 或 y 到 c，则 `(penPivots r bars tie).length = 1 ∧ parsePens r bars tie = []`。由 P3 取 c，由子列性知它在扫描内。若输出至少两点，合法链上每个点都与某个相邻点有入边或出边；该邻点也在扫描内，与前提矛盾。空链由 c 的存在排除。只排除出边或只要求某个并列位置孤立，都不是此推论。

## 5. T-U1-2：成立

`Fm2560.tu12_r10_unique_decomp_any_rule` 对任意宇宙价格 P 及线性序、规则 r、合并列 bars，完整命题如下（V 是 `scanLocalFractals bars` 的简写）：

```lean
IsInclusionFree bars →
V.IsChain (ValidPenPair r bars) →
  (∀ xs, Fm2560.ValidPenDecompOld r bars xs ↔ xs = V) ∧
  (∀ xs, ValidPenDecomp r bars xs ↔ xs = V) ∧
  ValidPenDecomp r bars V ∧
  (∀ tie, penPivots r bars tie = V)
```

裁定 0.3 节明确规定 E 就是 `ValidPenPair r bars`；扫描表按位置严格有序，`IsChain` 要求表中相邻两两成笔，没有要求任意两点都成笔。无包含是 `IsInclusionFree bars`，用来从内部价格越界找出相应分型。`item5_tu12_unique_decomp` 明带开关为假、无包含、相邻合法这三个前提。旧 S 的双向等价既给存在也给任意解唯一，全表满足 S⁺ 另有明文结论。证明不是由解析函数的确定性偷推声明式唯一，而是从旧 S 排除缺首、可细分的跳点、缺尾，才用 INV-1 为全表提供合法解。

## 6. R-10：成立

`item6_r10_unique_decomp_disjoint` 将同一强定理特化到开关为真。通用定理不需要限制开关，是因为证明了真分支，不是丢弃了它。`ValidPenPair` 此时额外要求两端三根窗口整体的 low、high **分别**严格同向，而非闭区间无交集。底起顶终的跳边分为 i 到 p、p 到 q、q 到 j，其中 p 是内部最高顶，q 是 p 之后的内部最低底。`TU12_R10_Uniqueness.lean:463、568、711` 各自接收 `hreq : r.requireDisjointFractal = true`，从对应两条相邻合法边取整体区间不等式。第一边用 p 前邻及 i 后邻，第二边用 p 后邻及 q 前邻，第三边用 j 前邻及 q 后邻；配合两极值的选取、大边包络和顶窗最高价、底窗最低价等式得六个标量严格不等式，在 528、662、774 行实际交给三条边。顶起底终从对偶得到。特化包装中的开关证明不用再用一次，不构成空证。

独立可满足性见证使用点价合并根。正例 [2,0,2,4,6,8,6,4,2,0,2,4,6,8,6]，四分型中心 [1,5,9,13]。同一输入配新笔、开启区间开关的新笔，两者都无包含、相邻合法、全表满足主干 S⁺，两种 tie 的实际输出都等于全表。负例只把第一个 2 改成 100：仍无包含，四分型中心不变，关开关时前述检查仍全真；开开关时，首个底窗最高价为 100，不低于随后顶窗最高价 8，第一边失败。相邻成笔、全表 S⁺、两种 tie 输出全表这四个检查均为假。正负两例均用 `decide`，不是把待验定理套回自己。

## 7. 状态判据：成立

`item7_penOnlineState_none_equiv` 显式合取三对双向等价：状态为 none ⇔ 保留链为空，保留链为空 ⇔ 扫描为空，状态为 none ⇔ 扫描为空。第一对展开实际 `getLast?` 分支；存在末端时，后续根为空或非空都不会产生 none。第二对分别用非空保持和子列性，第三对传递。与裁定 428 行相同，无额外前提；单个保留分型可以零笔，不能把「零笔」替代「保留链为空」。

## 跨项依赖

实际 import（左侧导入右侧）：`PenCommon → Chan.Proofs.PenBridge`；`R5_Budget → PenCommon`；`INV_P123 → R5_Budget`；`INV1_Decomp → INV_P123`；`StateCriterion → INV1_Decomp`；`INV2_Dual → INV1_Decomp`；`TU12_R10_Uniqueness → INV2_Dual`；`R5_StepWitnesses → TU12_R10_Uniqueness`。无环。

另外对每条主定理从已编译声明的类型和证明体递归收集八个模块内的常量，不用公理集合猜依赖。第 1 项只依赖更早的共用不变量，不依赖 INV-1 或 INV-P3。INV-P1 至 P3、INV-1 声称独立的五条、全部三条状态定理、所选链/笔/状态与归一化的对偶、旧 S 对偶、四个计数见证，均没有到预算文件声明的依赖。两个完整分解和选择饱和用第 1 项；第 5、6 项通过 INV-1 用第 1 项。S⁺ 的额外对偶定理 `inv2_validPenDecomp_dual` 没有用预算数学，但按实际产物，引用了在 R5_Budget 首次生成的三个方程辅助：`Chan.Defs.Base.penChoicesSaturated.eq_1`、`.eq_def` 及 `_private.R5_Budget.0.Chan.Defs.Base.penChoicesSaturated.match_1.splitter`。因此不能说所有对偶定理的编译依赖都与该文件无关。

## 原报告的措辞勘误

1. 第 22 行原文「`saturatePivots` 在……步内对任意线性序、规则、合并 K 线列与破平策略必达不动点」。应改为「从实际折栈锚链出发，任意这些输入至多成功修补 2n² 次，故主干燃料充足」。函数本身还能接受任意手造锚链，主定理不这样量化。
2. 第 36 行原文「`preferPivot tie x a = true` 推出 `pivotRank a < pivotRank x`」。应改为「旧端点 `a ∈ V` 且 x 优于 a 时，rank(a) < rank(x)」。严格见证是 a 自身。
3. 第 44 行原文「由强归纳……凡满足 `2 * n ^ 2 ≤ chainPotential xs + fuel` 的燃料均必在预算内到达不动点」。应改为「对 fuel 普通归纳；当 V 严格有序，边沿 first 前进，xs 是 V 内的合法链时，该不等式足够；实际锚链满足这些条件」。
4. 第 47 行原文「Python 脚本与 Lean 内核双核」；第 54、60、67、68 行把步型序列标「内核已证」。应改为「表是 Python 数据；原四条内核等式确认 n、燃料、总成功次数及终链已固定，不记过程步型」。第 51 行「观察最大 n」对爬山行应为「所列最佳步数样本的 n」；脚本该段存的是 best_info[1]，未统计搜索期间 n 的最大值。首行的 n=4 是六根至多四个内部中心且交替点价可以取到，并非该段日志打印的最大值。
5. 第 74 行原文「观察到的最大步数随 n 呈线性增长」。应改为「取晚锯齿见证在 n=5、11 时分别为 2、5 步；作者爬山日志中 n=53 的一例是 37 步。有限样本不能给出最坏步数的渐近阶」。第 143 行「实测到约 0.7n 线性增长」应相应改为「该具体样本的比值为 37/53，约 0.70；普遍上界是 2n²，紧性未定」。
6. 第 75 行原文「`prepend_swap` 确实会把旧链首端由较晚等值端点降秩到较早等值端点」。应改为「这两例都是取晚，旧端点换成**更晚**的同性等值点，且**升秩**。最坏估计允许旧端损失至多 n−1 秩，但这两例不是损失见证」。Python 标签只检查替身是否与旧端点不同，不比较秩。
7. 第 136 行原文「含 `prepend_swap` 降秩，实测 6 步达不动点」。应改为「共 6 步；第 1 步的链中心 [4] 变 [2,6]，旧端点 4 的替身是 6，秩由 2 升到 3」。第 137 行原文「含第 9 步 `prepend_swap` 降秩，实测 14 步达不动点」。应改为「共 14 步；第 9 步 [6,13,18] 变 [3,8,13,18]，旧端点 6 的替身是 8，秩由 3 升到 4」。两处同样错误的 Lean 见证注释也应同步改；`RankWitnesses.lean` 的两条 `decide` 已逐值确认。扩展的数学下界是即使旧端降秩仍至少净增 2，不依赖作者的取晚样本。若要展示真实的端点降秩，可原样保留 exClimb14，仅将 tie 改为取早：同样从 [4] 前扩到 [2,6]，端点秩由 6 降到 5，总势由 17 升到 32。新增内核见证 `climb14EarlierDrops` 用 `rfl` 通过。

## 入库建议

1. 采用主干模块头 `module`、精确的 `public import`、模块说明、`@[expose] public section` 及职责清楚的 `Chan.Proofs.*` 命名空间。导出预算、不动点到饱和、解析合法性、对偶、极值与唯一性的公共定理，私有化仅供本文件使用的辅助项。旧 S 保留带 Old 的独立名字。四个计算见证放 `ChanTest/`，不让生产证明导入见证或 Python 搜索。八文件所带的 32 行裸 `#print axioms` 应移到仓外审计驱动；当前受信运行器形状门将裸 `#print axioms` 列为红例，不能原封不动搬入。
2. 直接复用 `Chan.Proofs.PenBridge.penPivots_isChain_validPenPair` 和 `parsePens_length_eq`。PenCommon 中五个 List/Option 辅助与 PenBridge 私有同名函数重复；将真需跨模块使用的共用部分抽出，勿照抄私有代码。对照 #2557 的候选 `299890b4eec78045f94551165b4b5dcf9beba0bb`：PenSublist 已提供 `penPivots_subset_scanLocalFractals` 和 `penPivots_sublist`，不再发布第二份子列证明。仍需保留中间锚链的合法性、单步修补保持性、扫描位置与原 K 线对应等更强引理；最终子列定理替代不了它们。
3. 减掉为了顺序编译而串起的导入。预算与栈极性分别导入共享引理；旧 S 定义与是否满足 S 分开；状态只用子列与非空；唯一性再汇入 INV-1 和对偶。用包内完整模块路径替代研究稿的顶层模块名，不整包 `import Mathlib`。当前 `Chan.lean` 仅公开导入 Smoke，库配置用 `Chan.*` 和 `ChanTest.+` 参与整包构建；下游精确导入所属证明模块，不为此把研究或测试库加到根入口。
4. 在实际入库候选上登记角色、检查整包导入与七步闸门，通过后再把注释指向落地后的全限定名。此基线 `Pen.lean:249至251` 实际是三行肯定式势能说明，没有字面「待证义务」，应补证明指针而非按旧文本盲替换。独审未修改它。

## 新增证据与验收边界

新增核验源码 SHA-256，以下均为最终版本，退出码均为 0：

| 文件 | 核验 | SHA-256 |
|:---|:---|:---|
| BudgetExact.lean | 盘点原目标，两种写法分别 exact | `be28ef23163a22206d99057d8f2e170e37dcf7fed08f2b11c608c52261890e23` |
| StepAudit.lean | 独立计数、终链、160 次抽查、四见证、反向不蕴含 | `9dc53d5226d5ec4f58e11bbb9d0bf2d141f2f0d2fcf5a3ed2e50324b8014fac3` |
| RankWitnesses.lean | 取晚两例升秩，改取早一例降秩且总势递增 | `0dbccacb95c08ab47a027f0dc402fb103efef67f4ffb0b2e92da6be34c3ef391` |
| IsolatedExtreme.lean | 所有并列极值孤立则恰留一分型并零笔 | `3b107ecd452f6ff9e436140bc948fd8761adee4dba75fe7c3fc2316b43f5e018` |
| Cases.lean | 具体顶底对偶、开关正负例、两种 tie 的实际输出 | `2033a856aac6b18d806f97d9ddb0e404830aaaf6f5df5e40c0d9d8f23950057e` |
| Names.lean | 32 条打印全名、公理 | `1dbc3df573cf3830030c002e177f8e7a314fdd005d1a33415c7af160eeaf6143` |
| Dependencies.lean | 声明类型与证明体的传递依赖 | `a1b0fd96b6b593aa9c1fea52ed36d6c298b5dcbf04545ba0af1b30d70890b8da` |

七项封闭核验没有未决项。没有重跑作者全量 Python 搜索、证明一般最坏步数渐近阶或运行未来入库候选的七步闸门。七步、模块整理、报告与注释勘误归入库负责人；数学结论不以作者的搜索表为依据。原件收在 `inventory/`。镜像路径为 `wip/fm-pre-research-mirror:pre-research/fm-pre-2560-audit/`，本报告所在提交的 SHA 见独审回报。
