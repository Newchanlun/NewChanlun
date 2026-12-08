# FM-21（#2649）陈述起草

主干基线：10cd29857b1805699638177e05324c6cf152c2e5。任务书来自 43588a51b1d36f714b5042de9632e2996a7955ab，已按指定 SHA-256 校验。已读 [#2649 票面](https://github.com/Newchanlun/NewChanlun/issues/2649) 和 [#2293 的移位追加决定](https://github.com/Newchanlun/NewChanlun/issues/2293)。

交付 4 条待证陈述、8 条已核验见证。两份文件分别通过 OrbStack 上的 lake env lean；陈述文件仅有预期的 4 条 sorry 警告，见证文件零警告。四条陈述均有满足全部前件的 Lean 实例。这里交的是起草结果，下一关是非作者的反例先行。

## 逐项对照

以下主干路径均相对于 formal_math，行号以钉选基线为准。

| 项 | 状态 | 主干证据与本次交付 |
| --- | --- | --- |
| 1 空塔恒合法 | 已有，完整覆盖 | Chan.Proofs.CanonicalTower.validDecomp_emptyTower（Chan/Proofs/CanonicalTowerBase.lean:555）对任意规则、策略和基底成立。emptyTower_checks（:560）额外要求零起点无尾才给局部规范性；Chan.Audit.Math.Fm84EmptyTower.emptyTowerCannotSupplyFirstCut（Chan/Audit/Math/Fm84EmptyTower.lean:34）说明空塔不能代替已有候选时的首块进展。 |
| 2a 衔接交替 | 已有，适配口径 | Chan.Proofs.DirectionReadersStructure.tower_seam_alternates（Chan/Proofs/DirectionReadersStructure.lean:1086）在成功提取的正深度 Decomposition 上，前块收笔等于后块起笔反向，既不要求规范，也不要求价格共端。现有签名有提取前件，票面的方向结论已有，不另起同题定理。 |
| 2b 严格交替与非末块奇长等价 | 测试道已有单行模型；证明道的任意塔已实现层陈述缺 | ChanTest.Fm10bParity.O1（ChanTest/Fm10bParity.lean:133）用 CutRow；Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd（Chan/Proofs/DirectionReadersStructure.lean:974）对应提取后某块的首末同向，并非直接陈述整层相邻起笔交替。新增 realized_stage_alternates_iff_odd_nonlast，量化任意已实现正深度层，包括顶层。 |
| 3a 切点逐级嵌套 | 已有，完整覆盖 | Chan.Defs.Alt.NestedCuts.nested（Chan/Defs/Alt/CutChain.lean:24）给相邻行包含；Chan.Proofs.CutChainBasics.nested_trans（Chan/Proofs/CutChainBasics.lean:473）给任意两层的包含。 |
| 3b 块构成层状族 | 已有，完整覆盖 | Chan.Proofs.CutChainBasics.nestedCuts_laminar（Chan/Proofs/CutChainBasics.lean:481）、upper_block_union_of_lower（:502）。对所有几何塔成立。 |
| 3c 每段唯一多级地址 | 已有，按带空值地址完整覆盖 | Chan.Defs.Alt.MultiAddress（Chan/Defs/Alt/CutChain.lean:37）；Chan.Proofs.CutChainBasics.multiAddress_length（Chan/Proofs/CutChainBasics.lean:512）、multiAddress_some_iff（:518）、multiAddress_none_iff（:552）、blocksOf_unique_cover（:425）、multiAddress_upper_some_imp_lower（:602）。每行至多一个覆盖块，待分尾无地址，不声称每行必有块。 |
| 4 成核律推出深度对数界 | 上界已有，规则到几何的桥缺 | Chan.Proofs.CanonicalTower.min3_of_laws（Chan/Proofs/CanonicalTowerBase.lean:225）；Chan.Proofs.CutChainBasics.threeFold_blocks_pow_le（Chan/Proofs/CutChainBasics.lean:645）、threeFold_depth_bound（:656）直接给正深度 d 的 3^d ≤ n，等价于 d ≤ floor(log₃ n)。已有界假定切点族三倍覆盖和首行宽度。补桥 valid_tower_threefold_and_base_width；空塔高度 0，空基底不代入实数对数。 |
| 5 局部规范塔唯一 | 已有，覆盖更强 | Chan.Proofs.CanonicalTower.sameCuts_of_localCanonical（Chan/Proofs/CanonicalTowerBase.lean:423）只需两塔均满足现式局部规范性，无须规则级唯一占优或进位有界；levelTower_eq_of_sameCuts（:522）再提升到塔相等。不涵盖全局偏好最大化。 |
| 6a 票面同级别负例 | 旧式成立，现式反转 | Chan.Proofs.CanonicalTower.History.legacy_missing_sameLevel0_nocap（Chan/Proofs/CanonicalTowerHistory.lean:288）和 empty_localCanonical_sameLevel0_bS（:335）使用另一折线 [1,0,3,2,3]，不能换名引用。原折线 [5,6,0,2,1] 实算各起点尾为 [[],[(4,0)],[],[]]，内核见证 reported_prices_top_checks。用同文件 badTop_no_legacy（:251）排除所有旧式塔，用 Chan.Proofs.CanonicalTower.emptyTower_unique（Chan/Proofs/CanonicalTowerBase.lean:566）得现式唯一空塔。 |
| 6b 存在性的前提 | 已有充分条件；只有唯一占优仍不足 | Chan.Proofs.CanonicalTower.localCanonical_exists_unique（Chan/Proofs/CanonicalTowerBase.lean:471）给规则级唯一占优加三段下界；:487 给任意历史抽取器版本。Chan.Proofs.CanonicalTower.localCanonical_carry_param_unique、localCanonical_nocap_unique、localCanonical_sameLevel_unique（Chan/Proofs/CanonicalTowerExistence.lean:222、232、237）给实例。新见证 deterministic_without_local_existence 保住纯唯一占优不足的结论，反例不满足三段条件。 |
| 7a 高级确认不早于低级 | 时间陈述形状未定；静态读法已有反例 | Chan.Defs.Level.BlockRule.confirmed（Chan/Defs/Level/Rule.lean:39）只返回布尔值；Chan.Proofs.InterfaceLaws.LawStable（Chan/Proofs/InterfaceLaws.lean:56）管本层前缀，不提供跨层发布时间。confirmation_flag_not_inherited 给满足接口律的两层局部规范塔，首个低层子块标志 false，上层块 true。 |
| 7b 区间套是最右链 | 位置陈述形状未定；逐行取最后一块读法已反 | rightmost_completed_blocks_disjoint 的下行最右块 [9,12) 与上行最右块 [0,9) 不相交，且塔是局部规范的。同一原始位置的覆盖块可用 Chan.Proofs.CutChainBasics.upper_block_union_of_lower 和 multiAddress_upper_some_imp_lower 得包含链；还缺选择该位置及判断区间套事件的定义。 |
| 8 合法分解不变量 | 已列候选，部分已有，补一个正命题和反例 | 同塔结构量见第 2、3、4 项；端价对齐与共端见 Chan.Proofs.RealEndpoints.tower_allStages_base_endpoints、tower_allStages_trueJoined（Chan/Proofs/RealEndpoints.lean:407、444）。补 stage_segment_eq_direct_coarsen，比端价对齐多覆盖段的完整字段。切点和正深度层数不跨合法分解保持，见下文。 |
| 9a 无进位界仍有两棵合法树 | 已有较弱分离，补满覆盖见证 | Chan.Audit.Separation.Fm84TiedCuts.tiedFirstCuts 与 existsWithoutCanonicalUnique（Chan/Audit/Separation/Fm84TiedCuts.lean:47、52）给两并列块尾，但仅显式给一座合法塔。distinct_full_legal_trees 给同一满足接口律的规则、同一底层的两棵满覆盖合法树；free_extension_no_uniform_bound 对任意候选进位界给违反实例。 |
| 9b 去掉三段下界后高度无界 | 缺，补已证家族 | fixed_singleton_unbounded：固定只含一段的基底和固定单段规则，对每个自然数 n 复用 [0,1] 恰好 n 次，所得塔合法。不是一座无限对象，也不要求它规范。 |
| 10 塔的移位 | 缺，已探针并起草 | Chan.Proofs.CanonicalTower.Run（Chan/Proofs/CanonicalTowerBase.lean:163）已有任意开始深度和运行唯一性 run_unique（:179）。缺少切下前缀、以匹配规则从 0 重起的等价。补 local_canonical_restart_cuts_iff 与同级别反例。 |

## 口径与观察

**规范与合法分开。** Chan.Defs.Level.ValidDecomp（Chan/Defs/Level/Canonical.lean:15）逐块检查评分有值。IsCanonical（:54）是 IsLocalCanonical（:33）的别名：非顶层每个切点按局部唯一占优并尾尽，顶层只查起点 0。IsGlobalCanonical（:77）比较合法塔的全局偏好最大性，IsGlobalCanonicalBy（:88）另携带偏好族法则；严格偏序允许多个最大元，不适用第 5 项的唯一性定理。CanonicalUniqueSpec（Chan/Defs/Limits/Liveness.lean:52）还带 InterfaceLaws 和历史抽取器前件。

**规则条件不互换。** DeterministicRule（Chan/Defs/Level/Rule.lean:201）说有尾时全局量化的该点评分最大者唯一；DeterministicBlocks（:189）检查指定切点行上的选择和尾尽。Chan.Proofs.InterfaceLaws.LawSeeded（Chan/Proofs/InterfaceLaws.lean:37）要求至少三段且块内有种子；MinThree 只保留它对深度界需要的长度投影。CarryBounded（Chan/Defs/Level/Rule.lean:170）量的是块内单核连续延伸，CarryBoundedProp（:177）才是其全称版，不能用作块总长或唯一占优的同义词。

**不为现式存在性加入吸收前导段门槛。** 探针测了弱读法：同一层、空历史下，某较后起点有候选时，较早起点是否也有候选。原票四段已经击破 SameLevel 0；默认 CarryNine 在独立段字段域出现 132 对失败，NoCap 在长样本出现 1790 对失败。同类型数值是起点对而非不同输入数。现式接受顶层零起点无候选的空塔，所以失败不影响上面的充分条件。若任务改为「只要后面有核就强制从 0 吸收」，这是另一种块规则语义，可对照 Chan.Proofs.SameLevelSearchLead.sameLevelSearchLead_zero_nonempty_iff（Chan/Proofs/SameLevelSearchLead.lean:612），不是现式规范塔存在性的补丁。

**第 7 项需要定对象。** 时间版需要每次底层扩展的共同原始时钟、跨快照的切点身份、时间等号的口径，以及上层何时能消费下层已确认与未确认块。静态真假不能替代首次确认时刻。区间套版需要定义从信号、终点还是活跃尾部选择同一原始位置，以及待分尾或上层无覆盖时在哪里终止。现有地址只描述覆盖，不指定业务选择。

**第 8 项候选逐一裁清。** 衔接、层状性和满足三段下界时的深度上界对任一合法塔分别成立；给定原始块区间的粗化段全字段相等是新候选。切点不保持由两棵满覆盖树反驳；高度也不保持，同一规则和同一基底上有合法空塔与合法两行塔。逐层块数和多级地址的具体索引随分解走；如原始位置 3，在两棵满覆盖树的首行分别进入第 1 块与第 0 块（块号从 0 开始）。给定相同原始区间不等于所有分解都必须出现该区间。

## 第 10 项：以粗化段列重起

优先用一般 Stage，不强塞 AltSeq。粗化规则只继承起笔方向，某些上层输入起笔并不交替。探针保留完整段字段，先以局部连续坐标重起，再经起始 Stage.raw 回译每行切点，与原塔后缀逐行比较；完整 Seg 序列也逐层比较。签名直接采用共享原始坐标上的 Run，避免把坐标改标与深度移位绑在一起。

固定每次重起的规则有两个候选条件：DepthShiftRank 只要求评分对应，足以决定声明式运行切点；DepthShiftAgreement 还要求 confirmed 对应，留给未来确需在线标志一起迁移的陈述。后者没有把两个层级的首次确认时刻当成同一对象。

| 实例 | 正深度重起次数 | 原后缀实际还有行 | 不移规则参数时不一致 | 移参数后不一致 |
| --- | ---: | ---: | ---: | ---: |
| 默认 CarryNine | 8475 | 1 | 0 | 0 |
| SameLevel 1，委托默认 CarryNine | 8509 | 36 | 36 | 0 |
| SameLevel 0，委托 NoCap | 11972 | 0 | 2754 | 0 |
| NoCap | 939 | 0 | 0 | 0 |

每个实例共端严格折线 3188 个，包括 0 至 12 段、价格字母表 {0,1,2} 的全部方向交替输入，首方向不限。另穷举 18662 个独立字段输入，包括 0 至 5 段、六种闭区间在各位置独立选取、两种首方向，允许共端与起笔、端价方向脱钩，统一来源跨度。长桥接组有两个固定输入和 35 条确定种子的 36 段折线；CarryNine 另加 81 段交替折线。各组重起次数包括最后一个已实现层，但不计 k=0。长组记录 CarryNine 和 NoCap 分别有 21、14 次非交替的重起输入。

* CarryNine 所有参数档与 NoCap 的 rank 和 confirmed 均不读取层深；premises-body.txt 中的两个 rfl 检查验证强版条件。NoCap 本次样本没有原后缀仍有行的正深度重起，不把这 939 次当成非空后缀证据。
* SameLevel 保持同一个绝对目标参数不具有层深一致性。SameLevel 0 在 9 段交替折线上给原塔 [[0,3,6,9]]，到深度 1 原后缀空，旧参数从 0 重起则再切 [[0,9]]。SameLevel 1 委托默认 CarryNine 时，27 段交替折线的原后缀 [[0,27]] 在不移参数时反而丢失。新相对目标应为 d-k；若 k>d 则用静默规则；k≤d 且用到委托层时，委托规则也必须在对应深度上匹配。样本中的两种委托均不读取深度，故参数平移实测全过。不能把这一分类推及任意深度相关委托。

## 实算与前提样本

| 新陈述 | 写入前的实算 | 满足前件的样本 |
| --- | --- | --- |
| 第 2b 项 realized_stage_alternates_iff_odd_nonlast | geometry-probe.py 穷举 n≤10、深度≤3 的锚零嵌套切点，两种首方向合计 2796202 条带方向路径，衔接和奇偶等价均无反例。 | 12 段、行 [0,3,6,9,12] 的第一层。 |
| 第 4 项 valid_tower_threefold_and_base_width | 同一几何探针的 81 条三折非空路径均满足 3^h 乘顶层块数不超过 n；WitnessProbe.lean 核对具体两行塔的规则合法性。几何探针遍历切点，不枚举所有 BlockRule。 | 同一 12 段塔，目标精确三段规则的 MinThree 由主干定理给出。 |
| 第 8 项 stage_segment_eq_direct_coarsen | Geometry.lean 以真实 Stage.ascend 在长度≤7 的 147 个交替方向价位输入及其 147 个端价和来源变体上穷举锚零上升至三层。2635092 次成功粗化的每一块均与底层切片直接粗化全字段相同。根区间 [0,12) 的两棵不同父子结构也直接复算。 | 12 段例的第二次粗化顶段。 |
| 第 10 项 local_canonical_restart_cuts_iff | Probe.lean 的穷举、固定与长桥接结果见上表，WitnessProbe.lean 对原参数和移参数的候选集直接实算。 | 九段两行局部规范塔，绝对深度 1，重置 SameLevel 目标为 0，原后缀非空。 |

存在性与无界见证的实算在 WitnessProbe.lean：单段重复 0 至 7 层都能实现，深度 0 至 7 的唯一合法尾始终为 1，同一单段反复粗化不变。Lean 见证将这一个固定点推到任意自然数高度，并排除有限规范塔。两棵树的进位界失败先检验界 10，再在 Lean 中对任意界用同值域的长段列构造反例。确认与最右块也先用实际 Run 输入和 ValidDecomp 判定复算，再写见证。

## 构建与环境

开工 df -h：macOS 根卷可用 61 GiB，OrbStack 根文件系统可用 58 G，AgentStorage 可用约 28 GiB。完整原始输出见 disk-host.log 和 disk-orb.log。OrbStack 直连 GitHub 的 SSH、HTTPS 握手失败；任务书克隆和指定提交的 fetch、show 经 macOS 的 Git 传输到 VM 原生目录，基线对象经共享主检出的只读 Git 传输进入同一稀疏克隆。基线检出、依赖副本、构建和 Lean 探针均在 OrbStack；未在共享主检出写入或 fetch。

金源使用 OrbStack 原生文件系统独占副本（7.3 G）。工具链 v4.36.0，仅对所需 Chan 模块构建，无 Mathlib 重编译，不跑七步闸门。记录见 build.log、Fm21Stmts-check.log、Fm21Witnesses-check.log 和 premises-check.log；三项单文件检查均退出 0。

## 新陈述完整签名

### 第 2b 项

```lean
theorem realized_stage_alternates_iff_odd_nonlast
    {r : BlockRule.{u}} {base : AltSeq P} (t : LevelTower r .firstSegment base)
    {levels : List (Stage P × List Nat)} {top upper : Stage P}
    {k : Nat} {row : List Nat}
    (hreal : t.stages? = some (levels, top))
    (hstage : (levels.map Prod.fst ++ [top])[k+1]? = some upper)
    (hrow : t.cuts[k]? = some row) :
    upper.items.IsChain (fun a b => a.dir ≠ b.dir) ↔
      ∀ block ∈ (row.zip row.tail).dropLast, (block.2 - block.1) % 2 = 1
```

### 第 4 项

```lean
theorem valid_tower_threefold_and_base_width
    {r : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LevelTower r dir base) (hvalid : ValidDecomp t = true) (hmin : MinThree r) :
    ThreeFold t.partition ∧
      ∀ first ∈ t.partition.rows.take 1, ∀ b ∈ blocksOf first, b.1 + 3 ≤ b.2
```

### 第 8 项

```lean
theorem stage_segment_eq_direct_coarsen
    {r : BlockRule.{u}} {base : AltSeq P} (t : LevelTower r .firstSegment base)
    {levels : List (Stage P × List Nat)} {top st : Stage P}
    (hreal : t.stages? = some (levels, top))
    (hst : st ∈ levels.map Prod.fst ++ [top])
    {i l h : Nat} {s : Seg P}
    (hseg : st.items[i]? = some s) (hleft : st.raw[i]? = some l)
    (hright : st.raw[i+1]? = some h) :
    BlockRule.coarsen base.items l h .firstSegment = some s
```

### 第 10 项

```lean
theorem local_canonical_restart_cuts_iff
    {r restart : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LevelTower r dir base) (hc : IsLocalCanonical t = true)
    {k : Nat} {lower : List (Stage P × List Nat)} {st : Stage P}
    (hprefix : realize dir (Stage.bottom base) (t.cuts.take k) = some (lower,st))
    (hk : k ≤ t.cuts.length) (hshift : DepthShiftRank r restart k)
    (rows : List (List Nat)) :
    Run restart dir 0 st rows ↔ rows = t.cuts.drop k
```

## 交付文件 SHA-256

    9b2aa40707959e7b82189417a4765bb7d39379deb04134eaf12e90595f8e71bf  Fm21Stmts.lean
    a67e34b75512184104bd4cea41c1ccb10c98fb3a4c6ffe76b0986619d84e9e46  Fm21Witnesses.lean

另外检查 8 条见证的传递公理依赖，只有 Lean 标准公理，无 sorryAx 或自定义公理。见 witness-axioms.log。
