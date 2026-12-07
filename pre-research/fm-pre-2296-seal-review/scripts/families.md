## 怎样读逐键裁定

一条锁键不一定是一条待证定理。194 个现存键按实际承担的七种职责分组，三条删除键另列。各组的量词、见证、反例和未定依赖适用于表中点名的键；构造器、投影、匹配器等以所属定义为对象，不能把同一业务见证乘算成几十个独立定理。逐键表给新增或变值、来源、所属源码行、变化、备注。锁里旧值和新值在 [差集](logs/差集.json)，逐键内核类型和引用在 [类型](logs/内核类型.txt) 和 [引用](logs/内核引用.txt)。源码路径相对 [固定版本的 formal_math](https://github.com/Newchanlun/NewChanlun/tree/4f151271be6c716cac7cea797d02f02b5a54b4cd/formal_math)，生成名的行号指生成它的源码，不虚构独立行号。下文省略共同前缀的主干定理与见证，可在 [见证全名与类型](logs/见证全名.txt) 查阅本次 Lean 检查结果。

### 甲　唯一的是切点，不是任意规则都能产出有用的塔

**读源码。** #2475 裁定、#2486 实施、#2488 落锁。旧塔顶不许任何起点成块，新塔顶只问起点 0，非顶层仍要求逐块恰有一个占优尾，从最后一个切点起没有下一块。旧四参规格允许调用者把「空切点」充作整个规范。新规格固定局部规范，在接口五律成立时，对每个历史存在合法规范塔，所有此类塔切点相同。没有把待证的全塔唯一性设成前提；每块端点判定的唯一与合成塔的存在是两件事。B-4、B-24、B-32 的限定与此相符。

**见证与界限。** `Chan.Proofs.CanonicalTower.History.legacy_missing_carry_default` 与 `Chan.Proofs.CanonicalTower.History.empty_localCanonical_carry_bC` 对照旧无塔和新空塔；`Chan.Proofs.CanonicalTower.History.sameCuts_legacy_and_localCanonical` 给旧塔存在时的一致性。`Chan.Proofs.CanonicalTower.canonicalUniqueSpec_carry_param` 是正例；`Chan.Proofs.CanonicalTower.canonicalUniqueSpec_vacuous_on_badRule` 是前件假的空真；`Chan.Proofs.CanonicalTower.silentRule_canonicalUniqueSpec` 是五律为真也只给空塔的例子。两例否定「用此规格验规则质量」，不否定规格。一般构造用确定性与三段下界；noCap 实例的宇宙限于 Type 0。

### 乙　新段保存端价，区间证书不证明它来自行情

**读源码。** #2493 对照端价与归一化包络，#2500 决定只改段内端价、不改起笔方向。#2512 为分角色迁移铺路，#2518 才实际存价。旧三字段段只有方向、包络、来源，固定三者后段数据即定。新构造器另存两价与两项闭区间证书；同一旧段可有许多不同的新段。顺序嵌入分别映射两端，序对偶分别取对偶值，不将入口出口作时间倒序。结构大小、消去、构造器单射与判等相应变化。证明无关，判等比较新价格，但不以两份不同的界证明区分行情。两条私有 simp 项是凸包引理的局部证明，不是绕开证书的新入口。

**构造与粗化。** `Segment.toSeg` 按首笔起、末笔止分型极值取价；仅有区间的 `alternateRanges` 按方向代填两极。界引理的前提是实际首末笔或组成块的段各自有界；全块凸包中的结论不是输入字段。`BlockRule.coarsen` 要求非空合法半开区间，越界不截短，所得起笔、入口来自首子段，出口来自末子段。`parseSegments.go` 只整方向，不重写两价、包络和来源。主配置不共端输入实际可把两个下段整成先下、后上的一对；`ChanTest.SegLandWitnesses.witness_unlinked_counterexample_trace_and_parse` 是反例。`Chan.Proofs.SegLand.parseSegments_main_eq_map_toSeg` 要求笔链共端及双向几何；`Chan.Proofs.SegLand.parseSegments_preserves_fields` 的四项投影对任意输入成立。

**证书与非平凡性。** 新 `DirectedEndpoints.bound` 将证书值绑定到段自身。旧 `directed` 约束起笔方向与证书两价，新 `directed` 读净价三分；已有 bound 时它总可导出。同一段的任意两张证书相等，本次另证；真实观察须再提供历史来源，不能用「存在端点证书」冒充。`Chan.Proofs.RealEndpoints.priceDir?_eq_none_iff`、`priceDir?_mapEmb`、`priceDir?_dualSeg` 在同一命名空间给恒等与对称。`Chan.Proofs.RealEndpoints.coarsen_first_endpoints`、`tower_allStages_trueJoined` 分别给粗化和带基底前提的共端。`ChanTest.Fm2500RealEndpoints.wit_D4_realEndpoints_divFrame` 的上起笔段价从 1 降至 0，`wit_flat_realEndpoints_divFrame` 给同为 4 的无净方向段及两侧离开恒假局部例；`wit_BTC_realEndpoints_canonical_and_divFrame` 是指定数据与帧，不是背驰信号通例。

**窗口。** `leaveAt` 的方向门改为净价，还需末价严格出沿且本段或前段包络触核。`consolWindowPair` 改了入枢同向、离开后反向回拉的读法，两窗口分别形成，不作降档。上游帧、时序、已离开及锚定等条件仍须满足。平端只令该段在相应有向位置失格，不使全帧恒空。`Chan.Proofs.DivergenceLimitsInternalBranch.consolWindowPair_zStart_entry_none` 证的是指定起点下入窗为空；`ChanTest.Fm2556InternalBranchWitnesses.wit_b4_internal_vs_b1235_reverseThird` 显示换比较域可以改变标签。均不推翻现行条件。台账 B-9、B-15、B-19、B-21、B-32、B-38 与「帧用指定段表」「端点只在有来源时为实测」分开读。

### 丙　主配置改变的是确认时序和下一段看到的笔表

**读源码。** #2474 依据图例选择 SegLand，#2517 落地，#2522 改主配置。非主三配置未获同样的修改授权。`segmentBreak` 新分支从两枚 false、由首特征初始化的栈起算；`observeBreakMain` 的两个 Bool 是可重放的历史状态，不是调用者给主分段器的预计算确认。任意直接调用内部步进器则没有状态真实性保证。无缺口先判原向创新极值撤回；无撤回时同侧已转折，或起价与 tip 并列且逆破 base，两者有一即可。有缺口同笔双转折先于撤回。`splicePen?` 要异类及下标差至少三；`markFirstAbsorb` 从 1、0 游标记首笔并入；`editConfirmOnce` 用单向闭包含，成功只并一次。`atTimeMain` 比同一前缀的奇数候选；`nextSegment` 比前缀后比候选长度；`segmentTrace.walkMain` 把余列和坐标映射带到下一步。用任意 pos、燃料、真假锁存器直接调用不是合法见证。无输入或越界不产段；自然数的减二、减额与除二仅用于有限候选及坐标，不是隐式价格零。

**证据。** `Chan.Proofs.SegLand.segmentTrace_main_eq_modelSegmentTrace` 是模型到现行输出的全记录等式；`Chan.Proofs.SegLand.segmentTrace_main_confirmed_stable_append` 保持已确认前缀，不能写成任意 K 线追加必保留原笔列或开放尾段。`Chan.Proofs.SegLand.parseSegments_eq_nonmainRef_of_ne_main` 核三种非主；`ChanTest.SegLandCases.segland_main_all26_cases` 含九格有出处、十七格派生；`ChanTest.SegLandWitnesses.witness_tie_unlinked_latched_confirm` 以未逆破 base 仍由另一支确认，否定把并列回查写成普遍必要条件。`ChanTest.SegLandWitnesses.witness_lesson81_2g_four_properties_and_oob` 有非空确认与越界。旧主、SegMin、双端严格包含与新主的全域相等没有作为本次结论；#2474 的其他幸存读法并非生产失败的兜底。B-2、B-6、B-9 按上述条件使用。

### 丁　九段可切成三块，不等于上层已完成一块

**读源码。** #2476 裁定、#2515 实施、#2528 新增并列实例。先检 `nineAt`，再检三组三段各自有闭区间公共交，单点相切也可成核；只满足首组三段不够。`CleanSplitState` 是四态数据，mid、last 的自然数是预期右开边界，裸构造器不保证合法。算分从 fresh 回放逆序块首，不接受自由「已升级」标志。fresh 到 mid、last、再回 fresh 的端点为首核加 3、6、9；无同核九段时，从 fresh 走一步保留 fresh 要首核已经脱核，而从 last 合法到 e3 可直接回 fresh。invalid 吸收。状态判等、构造子区分、递归实现没有额外金融陈述。`cleanSplitClass` 的 0、1 是算出的类别，`cleanSplitScore` 的 0、1、2 是优先级，`cleanSplitConfirmed` 不是可填字段。合法三分与默认不同，fresh 且非洁净才有逐候选一致性。

**证据。** `Chan.Proofs.CleanSplit.cleanSplit_interfaceLaws`、`Chan.Proofs.CleanSplit.cleanSplit_eq_carry_of_not_cleanNine`、`Chan.Proofs.CleanSplit.cleanSplit_eq_carry_tower_iff` 分别给五律、条件相等、整塔相等域。`ChanTest.CleanSplitWitnesses.witness_shortest_l0_diff9` 给第 0 层的 [0,3,6,9] 对 [0,9]；`witness_shortest_l1_diff13` 给第 1 层的 13 段分歧；`witness_nonclean_last_fail9` 给末组三段不成核时两者同为 [0,9]；`witness_interface_gate7`、`witness_interface_nonfresh` 分开任意历史与规范走法。上述短名均属同一测试命名空间。没有证据把三分变成唯一可用表示。B-1、B-4、B-32 所记三分不替换默认档，也不回答所有途径二问题。

### 戊　吸收前导是并列入口，不是失败后改用另一规则

**读源码。** #2487 选择 B1 作为 B 族代表、#2539 实施、#2540 入锁。目标层以下委托同一调用者指定的子规则；目标层自 i 搜最早核 s，只接受右端 s+3，得分 0 且即确认；目标层以上无块。无核返回 none。atDepth 默认为 0 不等于系统默认选择本实例。A 族仅查 i 的 `sameLevelRule` 仍独立；没有运行中换规则。子规则是块语言参数，不是自由信号读数。

**证据。** `Chan.Proofs.SameLevelSearchLead.sameLevel_eq_searchLead_zero_iff`、`sameLevelSearchLead_zero_nonempty_iff`、`sameLevelSearchLead_zero_interfaceLaws` 分别给同塔域、非空域、五律。`ChanTest.SameLevelSearchLeadWitnesses.witness_lead4_divergence` 用 1,0,3,2,3 得 [[0,4]] 对 []；`witness_empty_no_seed3` 与 `witness_nonempty_two_blocks6` 给负正例。规则能出块不等于能在指定深度出一类点，见口径 4。B-1、B-4、B-32 没承诺信号可达。

### 己　B-17 是可证伪的经验命题，不是从定义推出的回拉定理

**读源码。** #2478 发现旧式的一致正回复与推力衰竭已足够，背驰不起作用。#2484 明确选择 B0，#2537 落新名。定义中 s 固定，取截至 onset 的同一前缀，读该级分解和最近枢，要求所给 q 为真且枢核与锚相等时存在严格更晚 t。上离开只需价格 ≤ 核上沿；下离开只需价格 ≥ 核下沿。允许等号和一步跳过整个核，不保证离散样本落核，没有独立的起价在核外前件。q 可恒假，也可闭包捕获未来；固定为真实在线判据前不能将此接口当作从行情推得背驰。本次用 Lean 分别构造恒假 q、把将来后件放入 q，都能平凡满足 B0；没有从这些例子得出「B0 本身恒真」。

**证据。** `ChanTest.DynamicsCrossingWitnesses.wit_consol_refutes_divReturnsToCenterHyp` 与 `wit_trend_refutes_divReturnsToCenterHyp` 给真实结构判据为真的负例；`wit_active_agreement` 给非空真在 t=9 越沿；`wit_crossed_without_budget` 分离越沿与有限推力预算。读层器按前缀构造，不是失败率估计。`Chan.Proofs.DynamicsCrossing.divReturnsToCenterHyp_of_exists_exhaustion_pullback` 是充分条件，证明中不使用背驰与配准，故不得包装为背驰机理证明。B-17 登记经验假设及这种充分条件，没有把价格回核当作公理。

### 庚　两个已被证伪的全称式应冻结其原貌，且只作否证靶

**读源码及内核。** #2321 裁定 R-7、#2558、#2569 补入的是 Literal 下取值 Prop 的定义，不是正面定理，也不是首端政策开关。第一个量化任意规则和无包含 Int 合并 K 线列的任意两条合法划分，只断言至多一条，不断言存在。第二个还量化破平策略，增加非空前件，断言存在 some 状态。两个全称式都为假，但单个实例的后件并非恒假。`Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral` 与 `refute_b7_penDecompUniqueLiteral_by_f6` 各用两条不同的合法分解反驳同一全称，分别首端不同、相同；`refute_b7_penOnlineStateAlwaysSomeLiteral` 用非空无包含的 W8a，`exW8c_penOnlineState_some` 给方向及阶段实际存在的正输入。两条否定均已在目标提交，不能沿用冻结输入快照上「只在仓外」的旧状态。B-7 的 R-7 不是图工程的 R7。
