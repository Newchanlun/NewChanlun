# #2296 声明封闸审阅

**裁定：BLOCK。** 绑定主干 `4f151271be6c716cac7cea797d02f02b5a54b4cd`，声明锁 Git 对象 `95bfabf4686d0c46b8262f212c5f289159602741`。差集里没有发现须改写的数学公式。阻止原样封闸的是一处必须订正的引文归属；正式验收另须满足计划规定的审阅档位。

|从 #2451 到指定头|适合|带备注可以|不适合原样封闸|合计|
|:---|---:|---:|---:|---:|
|新增|134|9|0|143|
|同名变值|43|7|1|51|
|现存合计|177|16|1|194|

另有 3 个删除键，均已找到去向，197 个差异键全部落表。旧锁 3424 项，新锁 3564 项。开工及收尾读回的远端主干均为指定头。#2595 两处文档串与两份台账文件有差异，锁与声明体无变化。

**阻1，出处与作者归属。** [Chan.Defs.Base.parseSegments，第 494 至 495 行](https://github.com/Newchanlun/NewChanlun/blob/4f151271be6c716cac7cea797d02f02b5a54b4cd/formal_math/Chan/Defs/Base/Segment.lean#L494-L495)。唯一二级引文把读者天眼的问句与答者的回答作为一个未分署名的摘句。它逐字匹配，问答本身也真实；归属是问题。第 78 课第 198 至 206 行和台账 B-6 第 441 至 445 行能定位分界。建议只引 `[二级旁证 078:206] 如果前面还有走势，那这根本分不了，要看前面的走势。如果前面没有任何走势，那就是三段。`，保留原来的文档串结束标记。两条正文证据与算法均不须改。该键的现锁值为 `0a39f60391313c54a67c1935ac08b68e509f6d9282c51006f96767b520e1a4f7`。#2323 允许可辨认的答者摘句作旁证，#2559 的连续子串复核没有解决此处归属。不把这个沿袭自旧文档串的问题归罪于端价迁移。

**正式签字条件。** 本次以非作者独立进程、`gpt-6.2-astra / xhigh` 审阅。总计划 §3.6 指定 #2296 正式封闸用 `max`。本报告给出差集和阻塞证据，不计作一次已通过或已熔断的 `max` 封闸。建议在已安排的声明角色 PR 一并修正文档串，由符合档位的非作者在修订头核对；若 #2597 改锁，再审实际新增的差集。没有发评论、改业务分支或代票主作决定。

**七步验收。** 独立检出与 Orb 独占 ext4 依赖副本，基线和目标同取审阅头，证明角色，七步全绿，退出 0。命令、分步读数和原始日志在报告末节。#2597 的二类入口、#2598 的六类补欠及桥接归属不计本轮阻塞。两条 B-7 全称命题只适合做否证靶；把它们列成正面证明义务，会与主干已证否定直接冲突。


## 证据、方法和历史基线

**已用命令或 Lean 核实**：Git 的固定对象、八次顺序差分、完整 JSON 键值、两个版本的内核类型、现头直接引用、七步、本文另写的 Lean 例。**读源码得出**：各定义在什么条件下承诺什么、裁定与台账的关系、引文归属、若换读法的影响和逐键裁定。历史 PR 的绑定与结论读取其原始评论，没有把历史验收人跑过的检查写成本次运行。**未能核实**：文末逐项列出。下文“未见矛盾”指给定版本的源码和列明的证据，不是对 Lean 一致性的元证明。

[上一次正式验收](https://github.com/Newchanlun/NewChanlun/pull/2451#issuecomment-7432201989) 绑定 `06e305cdcf64fa42abc6e916f07ee5dea053743f`，它和合入头 `525dc7f3ebed4b5e2aadf1629c36eaa824402b84` 的声明锁完整相等。本轮以合入头为旧值，对比指定新头的 JSON 键集合及共有键的值。与[封闸审计原件](https://github.com/Newchanlun/NewChanlun/tree/c0b5fc9289ed89dd1a59c8eb5ca220a1c1f244ae/pre-research/fm-pre-2296-seal-audit)一致：其日志可逐字对照八次计数、逐名对照五个结构族；它不是 197 键的逐名表。另比对审计头 `2a84466a7c39fa2648c9824e885c6e912e8103cd` 与指定头，整个字典相等，因此两轮差集逐键同值。#2512 新增的四个 fromSeg 临时证明在 #2518 又删掉，不计净删除；同一新增键后续换值也不重复计数。

|改锁 PR|裁定、实施|最后非作者记录的头|过去的判定|该次新增 / 删除 / 变值|
|:---|:---|:---|:---|:---|
|[#2488 正文及历轮记录](logs/票2488.md)|#2475、#2486|`fcdc2e0a49`|[PASS](https://github.com/Newchanlun/NewChanlun/pull/2488#issuecomment-7447281718)|0 / 0 / 2|
|[#2512 正文及历轮记录](logs/票2512.md)|#2493、#2500|`54a0463dbd`|[PASS+NOTES](https://github.com/Newchanlun/NewChanlun/pull/2512#issuecomment-7459503779)|8 / 0 / 0|
|[#2518 正文及历轮记录](logs/票2518.md)|#2493、#2500|`41bbcc2341`|[PASS+NOTES](https://github.com/Newchanlun/NewChanlun/pull/2518#issuecomment-7460701224)|35 / 6 / 48|
|[#2522 正文及历轮记录](logs/票2522.md)|#2474、#2517|`ebdc014df8`|[PASS+NOTES](https://github.com/Newchanlun/NewChanlun/pull/2522#issuecomment-7461700022)|31 / 0 / 5|
|[#2528 正文及历轮记录](logs/票2528.md)|#2476、#2515|`08415b6bdc`|[PASS](https://github.com/Newchanlun/NewChanlun/pull/2528#issuecomment-7463086583)|68 / 0 / 0|
|[#2537 正文及历轮记录](logs/票2537.md)|#2478、#2484|`bc59e74cc4`|[PASS+NOTES](https://github.com/Newchanlun/NewChanlun/pull/2537#issuecomment-7465475495)|1 / 1 / 0|
|[#2540 正文及历轮记录](logs/票2540.md)|#2487、#2539|`2c2333b2c2`|[PASS+NOTES](https://github.com/Newchanlun/NewChanlun/pull/2540#issuecomment-7466068730)|2 / 0 / 0|
|[#2569 正文及历轮记录](logs/票2569.md)|#2321 R-7、#2558|`779188dc97`|[PASS](https://github.com/Newchanlun/NewChanlun/pull/2569#issuecomment-7471324099)|2 / 0 / 0|

[原票与收窄裁定](logs/票2296.md)；[冻结输入](logs/输入7471485952.md)；[§3.6、§3.7 和八项原文](logs/计划条款.md)；[上轮审计全文](logs/上轮审计.md)；[#2595 的实际差分](logs/2595源码差分.txt)。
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

## 封闸依据及其适用范围

本轮是 #2296 在 [范围裁定](https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7483850385) 中列的第三件事。票面第一条：差集维持抽象段、枢、规则、塔，.main 的 K 线管道是基底而不是核的假设；B-17 留在假设层。第二条：本轮两个字面靶均有主干内核否定；不能把这一事实扩成 46 组已齐。第三条：七步实过；对差集作了下列语义审查。#2597 与 #2598 的分工和未获授权的整票签字均不能由七步绿灯替代。

**§3.6 十项。** ① 出处与归属：在 11 个来源文件抽取关联声明文档的带课行引文，30 次、23 个不同课行，30 次逐字命中，29 处位于正文分界之前，1 处是混合答疑。102:38 的引用在行内娇注之前截止，091:28 也在娇注之前截止；081:20 的图例判断在说明中署为读者，作者回应另列 081:22、24。078:206 的问题见阻1。② 量词与严格性：甲的“同历史、所有合法局部规范塔”、己的“同一前缀、严格更晚”、庚的 Int、非空/无包含分别查验。③ 等号：成核用闭交，净价相等取 none；回核沿用非严格价格不等式；拼接间距可等于 3，端点闭包含不等于双端严格包含。④ 垃圾值：空输入、越界、截断减法、整数除法都按相应函数入口审，不用 none 当成 0 价。consolWindowPair 先要求 opened、有效时间窗、非空末价；z.start−1 前有 since < z.start。⑤ 前提可满足：见甲到庚给的非空真见证，假前件例另列。⑥ 抽象测试：已用两价固定范围的反向和平端、虚构状态与规范状态、实际回调与恒假回调、两规则同输入分离；这些是语义区分例，不是对所有蓝图节点执行自动替换。⑦ 结论形状：唯一性只判切点而要求存在；端点的 bound、directed 是证书字段，不用其投影充实证；己的后件不可从「已假设 B0」重新提取再号称推出。⑧ module：实际文件头与导入由 headers、shape 验，B-7 独立 Literal 模块可导入具体笔，没把字面假命题放入 Defs。⑨ 力度四参数：本轮没有新增默认力度。窗口几何只定比较窗；在真实实例须另外指定 ForceSpec.window、potential、reading、endpoint。己的 q 类型不强制四项，不能对任意 q 宣称是此种力度判据。⑩ 假设五项见下。

**B-17 的五项不混算。** 第一项，定义是 Prop，不是 axiom。第二项，两个非空真的结构反模型和满足见证均有实名，见己。第三项，两动力条件的充分定理直接给后件，不需要背驰；#2478 的单删前件实验是历史研究，不是本轮在主干重演的两条必要性定理，不得给它安上「去掉背驰必有反例」。第四项，在目标 Lean 环境枚举 B0 的项目类型与定义依赖（含归纳体到构造子，非透明定理不展证明），见 [清单](logs/B17定义依赖.txt)。定义明确写了越沿事件为后件，不拿命名的回拉结论谓词作结构前件；但高阶实参可以捕获整个后件，本次已有可编译反例。未定位可供穷尽比较的正式“全部结论谓词”注册表。第五项，未定位 B0 整体、带价格变换及对应 q 的正仿射等变定理。固定任意 q 甚至可以读绝对价格；要证等变，先约束或同时变换 q、读层器、价格与锚。不能用 ForceRecipe 的等变规格充 B0 的证明。手册第 238 至 244 行的红线另查 Final 不引 ChanDyn。该头没有 Chan/Final 模块；runner 的 allowed_edge 禁止这条依赖，不能据空集声称已有 Final 产物。这些差额限制可声称的定理，不推翻 #2484 对 B0 的经验假设裁定。

**§3.7 与 R1 至 R8。** §3.6 的声明清单未按 R 编号；§3.7 的 R1 至 R8 是针对 #2296 等裁定草稿的附加审查。以下按其原义列出本材料能给的判定，不把分片当整份裁定草稿。

|项|本轮记录|
|:---|:---|
|R1 引用|BLOCK。正文抽样逐字成立，混合答疑摘入读者问句，见阻1。与旧锁头相同的文字仍是本轮变值声明的依据。|
|R2 教义与自由度|PASS（本差集）。差集在本包裁定域内可用。原教义 zhongshu.md §1.3 排除单点核，而 #2476 保留本包闭交语义并登记分歧；三分不是旧严格成核的证明。两种前导及九段表示均不在运行中因失败而更换。|
|R3 可执行验收|PASS（本差集）。锁的差集、旧/新类型、反例、七步输出可重核。缺少某个未来定理不能充当通过该定理的验收。|
|R4 Destination|PASS（本差集）。本轮只判定固定头差集；不修改生产、不选 F2，不替票主签字。八个改锁 PR 都对应下表的裁定/实施票。|
|R5 宽严两档|PASS（本差集）。未见新增将严格失败交给较松判断的入口。搜索前导与不搜索、单块与洁净三分是调用前选定的规则；两种比较窗有独立对象。|
|R6 影响与依赖|PASS（本差集）。已列跨锁语义、十二项及 #2597、#2598 和前置票；没有整份待批草稿的 blocking 边原件，不认定整图完整。|
|R7 分级|PASS（本差集）。这是固定版本的非作者审阅，不起草 T/P 决策。未就二类入口、扩展升级或资金事项代作任何政策选择。#2321 的同名 R-7 是两条字面命题的归档要求。|
|R8 考古|PASS（本差集）。复查三处：旧全起点与现 0 起点、#2518 的旧列表匹配与新局部递归、B-17 的四前件与新反模型。对「共端」另以 zigEnd/zigStart 对 exit/entry 复搜并造了分离例；对混合答疑另查台账只摘答者。没有提交整票最终 archaeology.md，因此不代签整份草稿的 R8。|

## 冻结输入：会改哪个接口

这里区分三类关系：声明本身选择了某读法、换用它的下游会变、以及仅在未来更换数据载体时才须重编。后两类都不等于现有陈述错误。

|号|本轮声明、邻接对象与换读法的后果|
|:---|:---|
|1 连接段|差集中的 `Chan.Defs.Alt.Seg.priceDir?` 提供净价候选，不决定使用它。现行逐段起笔门在未变的 `Chan.Defs.Signal.firstPoint`，整连接窗在 `Chan.Defs.Dynamics.divJudge`。若改为净价、收笔、整窗或无门，改调用处；保留三值读数器，平端不冒充同向。|
|2 触边|同一 priceDir? 可供选型，但 `Chan.Defs.Signal.oscillationPoint` 和后继确认读法不在差集。换读法改触边或后继条件及其可达性；不须改段价定义。|
|3 F2|当前拟保持 `Chan.Defs.Signal.Decomposition.closingDir?` 并对声称来自塔的定理带提取等式；本差集不因此要改。改为分解携带塔来源，改 Decomposition 构造及直接构造帧的证明；若下沉到 Seg，首要改变 `Chan.Defs.Alt.Seg.mk` 及消去/判等族、`Seg.ofBounds`、`Seg.mapEmb`、`Chan.Defs.Alt.dualSeg`、`Chan.Defs.Base.Segment.toSeg`、`alternateRanges`、`parseSegments` 与 `Chan.Defs.Level.BlockRule.coarsen`，后者传末子段收笔。段实价、净价及标准化折线共端都不能给出这个收笔。没有未来补丁，不给假精确差数。|
|4 规则可达性|直接用于规则选择的是 `Chan.Defs.Level.sameLevelSearchLeadRule` 和 `cleanSplitRule`，不是改其定义才能解除恒假的保证。主干 `Chan.Proofs.DirectionReadersReachability` 下 `sameLevel0_firstPoint_false`、`sameLevelSearchLead0_firstPoint_false`、`sameLevelSearchLead1_firstPoint_false` 在深度 1 提取域上成立；`noCap_firstPoint_false` 在 Type 0 的任意深度成立。更换方向读取器不能使这些规则的相应一类点成真；要证明可达，换到有见证的规则及其输入，而不是改写否定定理。|
|5 极值参照|本差集无 `Chan.Defs.Dynamics.MakesNewExtreme` 或 passes 的改锁；换参照改的是实际 q 的信号，不改 `Chan.Hypotheses.DivReturnsToCenterHyp s q` 的模式。它的任一具体使用都要说明 q 用哪档。|
|6 内部反转|直接相关 `Chan.Defs.Dynamics.DivGeometry.consolWindowPair` 及被它用作再离筛选的 `leaveAt`。当前入窗只在 since < z.start 时可有值；主确认以 z.start 作起点，故该入窗为空，不是任意调用两个窗皆空。改入枢参照、整段或末段要改选窗或调用起点；与反向三类同现时的归属改 confirmedCase? 的标签次序，未必改 leaveAt。己的结构判据实例也须重验。|
|7 钉住当下|差集无 `NestedDivChain` 或固定右端点规格。新增钉住的公共谓词可与旧语义并存，不需把本轮两个窗口函数改为定位定理。|
|8 有界终结|本轮唯一性规格 `Chan.Defs.Limits.CanonicalUniqueSpec` 不承诺时限；`BoundedTerminationSpec` 未变。按层、指定层、跨层统一界应在各自入口表述，不改存在唯一为有界活性。|
|9 二类入口|差集没有二类入口。已由 #2597 承接。现 `Chan.Defs.Signal.secondStrength?`、`isSecondBuy`、`isSecondSell` 只覆盖已有本级一类后的回试；改入参或添不以本级一类为前置的新口后另验，不把本轮结论外推成完整二类定义。|
|10 U-3|邻接的 `Chan.Defs.Dynamics.DivGeometry.leaveAt` 当前看段实际末价；正式一买 `Chan.Defs.Signal.firstExit`、三卖 `thirdGeometry`、独立模板 `BreakoutRetest` 是三个不同对象。若只改正式一买或三卖，不自动改变 leaveAt；若要求背驰离开也改用极值，须改其越沿门、重验 `consolWindowPair`。|
|11 十二段让位|局部确认使用 `Chan.Defs.Level.IsLocalCanonical`、`Chan.Defs.Limits.CanonicalUniqueSpec`。若仅添加无确认的全局重组偏好，不要改这两个；若用让位取代局部规范，须改规范谓词、存在唯一的对象及证明。当前未启用，不把任一长度 12 的见证冒充该例。|
|12 九段及途径二|直接涉及 `Chan.Defs.Level.cleanSplitClass`、`cleanSplitScore`、`cleanSplitConfirmed`、`cleanSplitRule`。洁净三组单点也算交；若改普通九段的成核门，另涉及 `cleanNineAt`、`isCleanNineUpgradeAt`、`stepCleanSplitState`、`walkCleanSplitState`、`evalCleanSplitState`、`CleanSplitState` 族的阶段和边界。若仅改变途径二跳空或前枢上限，改 `earlyTimingPullback` 或 `blockExtWithin 9` 等候选判断并重证稳定性及一致域，不必重写状态判等。扩展升级现在记一块，没有已定的新上层表示。|

#2598 已承接：46 组反例及修复、30 组状态、自由布尔或标量的字面层对照、节点蓝图、Challenge、门禁覆盖与 CarryCapBridge 的归属。这些不占本轮“不适合”计数。#2597 与第 6、10、11、12 条如实登记、第 3 条 F2 处置，仍由 #2296 主控按票上顺序收尾。

## 锁值不变，不等于定义展开后语义不变

* `Chan.Defs.Level.IsCanonical`、`LocalCanonicalDecomp` 直接或间接引用新局部规范。旧不存在规范塔的 bC 现在可取空塔，是已分离的语义变化。不是每座旧塔的切点都变。
* `Chan.Defs.Signal.Endpoints`、`StageLedger.price`、`Decomposition.prices?` 的合法证书域随新绑定收紧。旧结构同一段能另选有向端价；现只能读 s.entry、s.exit。`DivFrame`、基于段价的一类点和第三类几何继承这项约束。原类型名 `Chan.Defs.Alt.Seg` 本身锁值也没变，但新构造器允许同包络、同来源、同起笔而端价不同的段。`Chan.Defs.Alt.Zigzag` 约束的是按方向定向的包络缝；本次 Lean 构造同为 [0,5] 的相邻段，包络缝相等，实际出口 1 与下一入口 4 不等。故旧“共端”不得自动用于真实共端定理。
* `Chan.Defs.Base.segmentBase` 继承主配置分段和端价；直接分型、区间重叠、成交等使用区间适配的路径得到代填价，不因此获得历史采样开收。粗化通过 `Chan.Defs.Level.Stage.ascend`、`LevelTower.stages?`、`Chan.Defs.Signal.Decomposition.ofTowerStage?` 改变高层段的价与可造证书。对仅用方向和范围的成核规则不能反过来说“所有结果变了”：`Chan.Proofs.RealEndpoints.canSeedCenter_eq_of_sameDirRange` 及 `tower_valid_canonical_eq_of_sameDirRange` 给保留域，后者要求规则条件。
* `Chan.Defs.Dynamics.DivGeometry.consolWindows`、`Chan.Defs.Dynamics.ConsolDiv` 等继承局部门由起笔改读净价及平端拒绝的效果；不是所有趋势窗都经过 leaveAt。新增并列实例和两个 Literal 命题不改变旧调用默认值。全体其余可达锁键及最短依赖链在 [候选影响表](logs/未变键依赖路径.txt)。类型引用、展开调用、构造器变化都可造成可达，不能把可达数量报作每一项都有分离见证。

## 被删除的三个键

1. `Chan.Defs.Base.alternateRanges._proof_7`。旧 Lean 类型断言给尾列头向及交替证书，将三字段首段接上后，新表头方向为 d。新 `Chan.Defs.Base.alternateRanges._proof_8` 证明相同投影事实，首段换为按 d 代填、携带两价和界证的七字段记录。在“表头方向”观察下等价，两个版本的记录类型不是同一载体，不是可跨版本照抄的全类型等式。
2. `Chan.Defs.Base.parseSegments.match_1`。新 `Chan.Defs.Base.parseSegments.go.match_1` 承担空表/非空表消去；已打印新 parseSegments 展开式，外层也实际调用这个新名字。给定当代 Seg 的列表，两个匹配器在 nil/cons 分支形状上相同。新父函数不是旧函数的改名：旧非空分支先丢价只映射 range、source；新分支保留两价，仅整方向。
3. `Chan.Hypotheses.DivReturnsToCenterStmt`。原名已移除，新 `Chan.Hypotheses.DivReturnsToCenterHyp` 不要求活性、惯性、推力衰竭、一致正回复，仍要求 q 与最近枢配准。旧保证由后两动力条件推出；新经验假设不与旧保证等价，两条主干反模型否定新假设的普遍成立。旧式的可用充分条件落在 `Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback`、`divReturnsToCenterHyp_of_exists_exhaustion_pullback`。首两项的旧类型和替代名均已独立编译核对，见 [旧环境](logs/旧辅助类型.txt) 与 [现环境](logs/合同例.txt)。

## 194 个现存键的逐名判定

按职责编组，每个键只计一次。“源码”相对 formal_math/；私有名、消去器、辅助证明的行号是生成它的源声明。地位列是对当前键本身的判定，不把父层风险一律传给生成码。每个键的变化原因和正反见证取本行及该组正文；机器派生项本身没有独立的金融命题。类型与单射、判别、展开等式是这些项自身可核的证明；直接及间接引用不能区分哪次行情真的成立。若换读法，先依冻结输入表区分改定义、只改调用方和只需重编。

### 甲组逐键：2 项

|声明全名|变动与 PR|源码|本键的含义与变化|地位|
|:---|:---|:---|:---|:---|
| `Chan.Defs.Level.IsLocalCanonical` | 同名变值 #2488 | `Chan/Defs/Level/Canonical.lean:33` | 非顶层仍需唯一占优与尾部穷尽；塔顶由所有起点缩到 0。 | 带备注可以 甲1 |
| `Chan.Defs.Limits.CanonicalUniqueSpec` | 同名变值 #2488 | `Chan/Defs/Limits/Liveness.lean:52` | 从任给筛选谓词改为固定局部规范，存在塔且任意二塔切点相同。 | 带备注可以 甲1 |

### 乙组逐键：83 项

|声明全名|变动与 PR|源码|本键的含义与变化|地位|
|:---|:---|:---|:---|:---|
| `Chan.Defs.Alt.Seg._sizeOf_1` | 同名变值 #2518 | `Chan/Defs/Alt/Basic.lean:44` | 结构大小或构造项大小公式。 所属语义：三字段改为七字段，起笔、包络、来源外另存首尾价及两证书。 | 适合  |
| `Chan.Defs.Alt.Seg.casesOn` | 同名变值 #2518 | `Chan/Defs/Alt/Basic.lean:44` | 对本载体按构造子或字段消去。 所属语义：三字段改为七字段，起笔、包络、来源外另存首尾价及两证书。 | 适合  |
| `Chan.Defs.Alt.Seg.mk` | 同名变值 #2518 | `Chan/Defs/Alt/Basic.lean:44` | 构造器或扁平构造、构造器合同引理；采用本行所属载体的新字段。 所属语义：三字段改为七字段，起笔、包络、来源外另存首尾价及两证书。 | 适合  |
| `Chan.Defs.Alt.Seg.mk._flat_ctor` | 同名变值 #2518 | `Chan/Defs/Alt/Basic.lean:44` | 构造器或扁平构造、构造器合同引理；采用本行所属载体的新字段。 所属语义：三字段改为七字段，起笔、包络、来源外另存首尾价及两证书。 | 适合  |
| `Chan.Defs.Alt.Seg.mk.congr_simp` | 新增 #2518 | `Chan/Defs/Alt/Basic.lean:44` | 构造器或扁平构造、构造器合同引理；采用本行所属载体的新字段。 所属语义：三字段改为七字段，起笔、包络、来源外另存首尾价及两证书。 | 适合  |
| `Chan.Defs.Alt.Seg.mk.inj` | 同名变值 #2518 | `Chan/Defs/Alt/Basic.lean:44` | 构造器同一性的字段分解。 所属语义：三字段改为七字段，起笔、包络、来源外另存首尾价及两证书。 | 适合  |
| `Chan.Defs.Alt.Seg.mk.injEq` | 同名变值 #2518 | `Chan/Defs/Alt/Basic.lean:44` | 构造器同一性的字段分解。 所属语义：三字段改为七字段，起笔、包络、来源外另存首尾价及两证书。 | 适合  |
| `Chan.Defs.Alt.Seg.mk.noConfusion` | 同名变值 #2518 | `Chan/Defs/Alt/Basic.lean:44` | 构造器不混同及同构造器字段判等。 所属语义：三字段改为七字段，起笔、包络、来源外另存首尾价及两证书。 | 适合  |
| `Chan.Defs.Alt.Seg.mk.sizeOf_spec` | 同名变值 #2518 | `Chan/Defs/Alt/Basic.lean:44` | 结构大小或构造项大小公式。 所属语义：三字段改为七字段，起笔、包络、来源外另存首尾价及两证书。 | 适合  |
| `Chan.Defs.Alt.Seg.noConfusion` | 同名变值 #2518 | `Chan/Defs/Alt/Basic.lean:44` | 构造器不混同及同构造器字段判等。 所属语义：三字段改为七字段，起笔、包络、来源外另存首尾价及两证书。 | 适合  |
| `Chan.Defs.Alt.Seg.noConfusionType` | 同名变值 #2518 | `Chan/Defs/Alt/Basic.lean:44` | 构造器不混同及同构造器字段判等。 所属语义：三字段改为七字段，起笔、包络、来源外另存首尾价及两证书。 | 适合  |
| `Chan.Defs.Alt.Seg.rec` | 同名变值 #2518 | `Chan/Defs/Alt/Basic.lean:44` | 对本载体按构造子或字段消去。 所属语义：三字段改为七字段，起笔、包络、来源外另存首尾价及两证书。 | 适合  |
| `Chan.Defs.Alt.Seg.recOn` | 同名变值 #2518 | `Chan/Defs/Alt/Basic.lean:44` | 对本载体按构造子或字段消去。 所属语义：三字段改为七字段，起笔、包络、来源外另存首尾价及两证书。 | 适合  |
| `Chan.Defs.Alt.Seg.entry` | 新增 #2518 | `Chan/Defs/Alt/Basic.lean:48` | 存入入口价，只保证包络内；不是从范围唯一恢复。 | 带备注可以 乙1 |
| `Chan.Defs.Alt.Seg.entryInside` | 新增 #2518 | `Chan/Defs/Alt/Basic.lean:50` | 入口价闭区间界的投影。 | 适合  |
| `Chan.Defs.Alt.Seg.exit` | 新增 #2518 | `Chan/Defs/Alt/Basic.lean:49` | 存入出口价，只保证包络内；不是从范围唯一恢复。 | 带备注可以 乙1 |
| `Chan.Defs.Alt.Seg.exitInside` | 新增 #2518 | `Chan/Defs/Alt/Basic.lean:51` | 出口价闭区间界的投影。 | 适合  |
| `Chan.Defs.Alt.Seg.mapEmb` | 同名变值 #2518 | `Chan/Defs/Alt/Basic.lean:71` | 原来映射包络，现在同时映射实价并保持界证。 | 适合  |
| `Chan.Defs.Alt.Seg.mapEmb._proof_1` | 新增 #2518 | `Chan/Defs/Alt/Basic.lean:71` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：原来映射包络，现在同时映射实价并保持界证。 | 适合  |
| `Chan.Defs.Alt.Seg.mapEmb._proof_2` | 新增 #2518 | `Chan/Defs/Alt/Basic.lean:71` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：原来映射包络，现在同时映射实价并保持界证。 | 适合  |
| `Chan.Defs.Alt.Seg.ofBounds` | 新增 #2512、#2518 | `Chan/Defs/Alt/Basic.lean:97` | 过渡助手曾丢弃两价；最终原样存两价与界证。 | 适合  |
| `Chan.Defs.Alt.Seg.priceDir?` | 新增 #2518 | `Chan/Defs/Alt/Basic.lean:56` | 严格价序派生上、下；相等无方向，不回退取起笔。 | 适合  |
| `Chan.Defs.Alt.dualSeg` | 同名变值 #2518 | `Chan/Defs/Alt/Basic.lean:62` | 反转方向与价序；两价各自对偶化，不互换时间顺序。 | 适合  |
| `Chan.Defs.Alt.dualSeg._proof_1` | 新增 #2518 | `Chan/Defs/Alt/Basic.lean:62` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：反转方向与价序；两价各自对偶化，不互换时间顺序。 | 适合  |
| `Chan.Defs.Alt.dualSeg._proof_2` | 新增 #2518 | `Chan/Defs/Alt/Basic.lean:62` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：反转方向与价序；两价各自对偶化，不互换时间顺序。 | 适合  |
| `Chan.Defs.Alt.dualSeg.eq_1` | 同名变值 #2518 | `Chan/Defs/Alt/Basic.lean:62` | 新函数体对应的展开等式。 所属语义：反转方向与价序；两价各自对偶化，不互换时间顺序。 | 适合  |
| `Chan.Defs.Alt.instDecidableEqSeg.decEq` | 同名变值 #2518 | `Chan/Defs/Alt/Basic.lean:52` | 由所属定义派生，见该键内核类型。 所属语义：派生段判等由三项数据扩至五项数据，界证明无关。 | 适合  |
| `Chan.Defs.Alt.instDecidableEqSeg.decEq._proof_1` | 同名变值 #2518 | `Chan/Defs/Alt/Basic.lean:52` | 旧为三字段段的自等；新为段价在界证明的自等。 | 适合  |
| `Chan.Defs.Alt.instDecidableEqSeg.decEq._proof_2` | 新增 #2518 | `Chan/Defs/Alt/Basic.lean:52` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：派生段判等由三项数据扩至五项数据，界证明无关。 | 适合  |
| `Chan.Defs.Alt.instDecidableEqSeg.decEq._proof_3` | 同名变值 #2518 | `Chan/Defs/Alt/Basic.lean:52` | 旧用来源跨度不同推出段不等，新用出口价不同推出段不等。 | 适合  |
| `Chan.Defs.Alt.instDecidableEqSeg.decEq._proof_4` | 同名变值 #2518 | `Chan/Defs/Alt/Basic.lean:52` | 旧用包络不同推出段不等，新用入口价不同推出段不等。 | 适合  |
| `Chan.Defs.Alt.instDecidableEqSeg.decEq._proof_5` | 同名变值 #2518 | `Chan/Defs/Alt/Basic.lean:52` | 旧用起笔方向不同推出段不等，新用来源跨度不同推出段不等。 | 适合  |
| `Chan.Defs.Alt.instDecidableEqSeg.decEq._proof_6` | 新增 #2518 | `Chan/Defs/Alt/Basic.lean:52` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：派生段判等由三项数据扩至五项数据，界证明无关。 | 适合  |
| `Chan.Defs.Alt.instDecidableEqSeg.decEq._proof_7` | 新增 #2518 | `Chan/Defs/Alt/Basic.lean:52` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：派生段判等由三项数据扩至五项数据，界证明无关。 | 适合  |
| `Chan.Defs.Alt.instDecidableEqSeg.decEq.match_1` | 同名变值 #2518 | `Chan/Defs/Alt/Basic.lean:52` | 生成的分支消去器，随匹配对象和分支改变。 所属语义：派生段判等由三项数据扩至五项数据，界证明无关。 | 适合  |
| `Chan.Defs.Base.Segment.toSeg` | 同名变值 #2518 | `Chan/Defs/Base/Segment.lean:268` | 补存首笔起与末笔止分型极值，不再只给凸包。 | 适合  |
| `Chan.Defs.Base.Segment.toSeg._proof_1` | 新增 #2518 | `Chan/Defs/Base/Segment.lean:268` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：补存首笔起与末笔止分型极值，不再只给凸包。 | 适合  |
| `Chan.Defs.Base.Segment.toSeg._proof_2` | 新增 #2518 | `Chan/Defs/Base/Segment.lean:268` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：补存首笔起与末笔止分型极值，不再只给凸包。 | 适合  |
| `Chan.Defs.Base.Segment.toSeg._proof_3` | 新增 #2518 | `Chan/Defs/Base/Segment.lean:268` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：补存首笔起与末笔止分型极值，不再只给凸包。 | 适合  |
| `Chan.Defs.Base.alternateRanges._f` | 同名变值 #2518 | `Chan/Defs/Base/Segment.lean:472` | 编译器递归或展开实现；不单独充当业务公理。 所属语义：递归按方向代填包络两端，非历史开收。 | 适合  |
| `Chan.Defs.Base.alternateRanges._proof_2` | 新增 #2518 | `Chan/Defs/Base/Segment.lean:472` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：递归按方向代填包络两端，非历史开收。 | 适合  |
| `Chan.Defs.Base.alternateRanges._proof_3` | 新增 #2518 | `Chan/Defs/Base/Segment.lean:472` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：递归按方向代填包络两端，非历史开收。 | 适合  |
| `Chan.Defs.Base.alternateRanges._proof_6` | 同名变值 #2518 | `Chan/Defs/Base/Segment.lean:472` | 旧新均由尾交替及尾首向推得全表交替；新表头另带按方向代填的首末价与两份界证明。 | 适合  |
| `Chan.Defs.Base.alternateRanges._proof_8` | 新增 #2518 | `Chan/Defs/Base/Segment.lean:472` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：递归按方向代填包络两端，非历史开收。 | 适合  |
| `Chan.Defs.Base.alternateRanges._sunfold` | 同名变值 #2518 | `Chan/Defs/Base/Segment.lean:472` | 编译器递归或展开实现；不单独充当业务公理。 所属语义：递归按方向代填包络两端，非历史开收。 | 适合  |
| `Chan.Defs.Base.alternateRanges._unsafe_rec` | 同名变值 #2518 | `Chan/Defs/Base/Segment.lean:472` | 编译器递归或展开实现；不单独充当业务公理。 所属语义：递归按方向代填包络两端，非历史开收。 | 适合  |
| `Chan.Defs.Base.alternateRanges_ends_inside` | 新增 #2518 | `Chan/Defs/Base/Segment.lean:464` | 以方向代填两端的闭区间包含证明。 | 适合  |
| `Chan.Defs.Base.parseSegments` | 同名变值 #2518 | `Chan/Defs/Base/Segment.lean:495` | 旧版仅传包络与跨度，现保留真实端价；采样引文混入读者问句。 | 不适合原样封闸 阻1 |
| `Chan.Defs.Base.parseSegments._proof_1` | 新增 #2518 | `Chan/Defs/Base/Segment.lean:495` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：旧版仅传包络与跨度，现保留真实端价 | 适合  |
| `Chan.Defs.Base.parseSegments._proof_2` | 新增 #2518 | `Chan/Defs/Base/Segment.lean:495` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：旧版仅传包络与跨度，现保留真实端价 | 适合  |
| `Chan.Defs.Base.parseSegments.go` | 新增 #2518 | `Chan/Defs/Base/Segment.lean:500` | 递归保留四项价格、范围、来源投影，按指定首向整成交替，不保任意列表的原方向。 | 带备注可以 乙2 |
| `Chan.Defs.Base.parseSegments.go._f` | 新增 #2518 | `Chan/Defs/Base/Segment.lean:500` | 编译器递归或展开实现；不单独充当业务公理。 所属语义：递归保留四项价格、范围、来源投影，按指定首向整成交替，不保任意列表的原方向。 | 适合  |
| `Chan.Defs.Base.parseSegments.go._sunfold` | 新增 #2518 | `Chan/Defs/Base/Segment.lean:500` | 编译器递归或展开实现；不单独充当业务公理。 所属语义：递归保留四项价格、范围、来源投影，按指定首向整成交替，不保任意列表的原方向。 | 适合  |
| `Chan.Defs.Base.parseSegments.go._unsafe_rec` | 新增 #2518 | `Chan/Defs/Base/Segment.lean:500` | 编译器递归或展开实现；不单独充当业务公理。 所属语义：递归保留四项价格、范围、来源投影，按指定首向整成交替，不保任意列表的原方向。 | 适合  |
| `Chan.Defs.Base.parseSegments.go.match_1` | 新增 #2518 | `Chan/Defs/Base/Segment.lean:500` | 生成的分支消去器，随匹配对象和分支改变。 所属语义：递归保留四项价格、范围、来源投影，按指定首向整成交替，不保任意列表的原方向。 | 适合  |
| `Chan.Defs.Base.segment_ends_inside` | 新增 #2518 | `Chan/Defs/Base/Segment.lean:228` | 从首笔、末笔及全笔凸包证明两端位于闭包络。 | 适合  |
| `_private.Chan.Defs.Base.Segment.0.Chan.Defs.Base.segment_ends_inside._simp_1_1` | 新增 #2518 | `Chan/Defs/Base/Segment.lean:228` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：从首笔、末笔及全笔凸包证明两端位于闭包络。 | 适合  |
| `Chan.Defs.Dynamics.DivGeometry.consolWindowPair` | 同名变值 #2518 | `Chan/Defs/Dynamics/Divergence.lean:156` | 入枢同向、再离回拉反向两门改读净价，调用的新 leaveAt 也改变再离窗。 | 带备注可以 乙3 |
| `Chan.Defs.Dynamics.DivGeometry.leaveAt` | 同名变值 #2518 | `Chan/Defs/Dynamics/Divergence.lean:143` | 局部离开门由起笔改为净方向，仍须末价严格越沿和相交。 | 带备注可以 乙3 |
| `Chan.Defs.Level.BlockRule.coarsen` | 同名变值 #2518 | `Chan/Defs/Level/Rule.lean:81` | 原来仅合并范围、来源；新段继承首入口及末出口，方向仍取首子段起笔。 | 带备注可以 乙1 |
| `Chan.Defs.Level.BlockRule.coarsen._proof_1` | 新增 #2518 | `Chan/Defs/Level/Rule.lean:81` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：原来仅合并范围、来源；新段继承首入口及末出口，方向仍取首子段起笔。 | 适合  |
| `Chan.Defs.Level.BlockRule.coarsen._proof_2` | 新增 #2518 | `Chan/Defs/Level/Rule.lean:81` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：原来仅合并范围、来源；新段继承首入口及末出口，方向仍取首子段起笔。 | 适合  |
| `Chan.Defs.Level.BlockRule.coarsen._proof_3` | 新增 #2518 | `Chan/Defs/Level/Rule.lean:81` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：原来仅合并范围、来源；新段继承首入口及末出口，方向仍取首子段起笔。 | 适合  |
| `Chan.Defs.Level.coarsen_ends_inside` | 新增 #2518 | `Chan/Defs/Level/Rule.lean:43` | 证明块首入口与块末出口均落在全块凸包。 | 适合  |
| `_private.Chan.Defs.Level.Rule.0.Chan.Defs.Level.coarsen_ends_inside._simp_1_1` | 新增 #2518 | `Chan/Defs/Level/Rule.lean:43` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：证明块首入口与块末出口均落在全块凸包。 | 适合  |
| `Chan.Defs.Signal.DirectedEndpoints._sizeOf_1` | 同名变值 #2518 | `Chan/Defs/Signal/Phase.lean:22` | 结构大小或构造项大小公式。 所属语义：由原方向的两端允许值改为段价的绑定证书；构造器五字段变六字段。 | 适合  |
| `Chan.Defs.Signal.DirectedEndpoints.casesOn` | 同名变值 #2518 | `Chan/Defs/Signal/Phase.lean:22` | 对本载体按构造子或字段消去。 所属语义：由原方向的两端允许值改为段价的绑定证书；构造器五字段变六字段。 | 适合  |
| `Chan.Defs.Signal.DirectedEndpoints.match_1` | 同名变值 #2518 | `Chan/Defs/Signal/Phase.lean:22` | 旧按起笔方向二分；新对可选净价方向分无、上、下三支。 | 适合  |
| `Chan.Defs.Signal.DirectedEndpoints.mk` | 同名变值 #2518 | `Chan/Defs/Signal/Phase.lean:22` | 构造器或扁平构造、构造器合同引理；采用本行所属载体的新字段。 所属语义：由原方向的两端允许值改为段价的绑定证书；构造器五字段变六字段。 | 适合  |
| `Chan.Defs.Signal.DirectedEndpoints.mk._flat_ctor` | 同名变值 #2518 | `Chan/Defs/Signal/Phase.lean:22` | 构造器或扁平构造、构造器合同引理；采用本行所属载体的新字段。 所属语义：由原方向的两端允许值改为段价的绑定证书；构造器五字段变六字段。 | 适合  |
| `Chan.Defs.Signal.DirectedEndpoints.mk.inj` | 同名变值 #2518 | `Chan/Defs/Signal/Phase.lean:22` | 构造器同一性的字段分解。 所属语义：由原方向的两端允许值改为段价的绑定证书；构造器五字段变六字段。 | 适合  |
| `Chan.Defs.Signal.DirectedEndpoints.mk.injEq` | 同名变值 #2518 | `Chan/Defs/Signal/Phase.lean:22` | 构造器同一性的字段分解。 所属语义：由原方向的两端允许值改为段价的绑定证书；构造器五字段变六字段。 | 适合  |
| `Chan.Defs.Signal.DirectedEndpoints.mk.noConfusion` | 同名变值 #2518 | `Chan/Defs/Signal/Phase.lean:22` | 构造器不混同及同构造器字段判等。 所属语义：由原方向的两端允许值改为段价的绑定证书；构造器五字段变六字段。 | 适合  |
| `Chan.Defs.Signal.DirectedEndpoints.mk.sizeOf_spec` | 同名变值 #2518 | `Chan/Defs/Signal/Phase.lean:22` | 结构大小或构造项大小公式。 所属语义：由原方向的两端允许值改为段价的绑定证书；构造器五字段变六字段。 | 适合  |
| `Chan.Defs.Signal.DirectedEndpoints.noConfusion` | 同名变值 #2518 | `Chan/Defs/Signal/Phase.lean:22` | 构造器不混同及同构造器字段判等。 所属语义：由原方向的两端允许值改为段价的绑定证书；构造器五字段变六字段。 | 适合  |
| `Chan.Defs.Signal.DirectedEndpoints.noConfusionType` | 同名变值 #2518 | `Chan/Defs/Signal/Phase.lean:22` | 构造器不混同及同构造器字段判等。 所属语义：由原方向的两端允许值改为段价的绑定证书；构造器五字段变六字段。 | 适合  |
| `Chan.Defs.Signal.DirectedEndpoints.rec` | 同名变值 #2518 | `Chan/Defs/Signal/Phase.lean:22` | 对本载体按构造子或字段消去。 所属语义：由原方向的两端允许值改为段价的绑定证书；构造器五字段变六字段。 | 适合  |
| `Chan.Defs.Signal.DirectedEndpoints.recOn` | 同名变值 #2518 | `Chan/Defs/Signal/Phase.lean:22` | 对本载体按构造子或字段消去。 所属语义：由原方向的两端允许值改为段价的绑定证书；构造器五字段变六字段。 | 适合  |
| `Chan.Defs.Signal.DirectedEndpoints.bound` | 新增 #2518 | `Chan/Defs/Signal/Phase.lean:27` | 入口与出口必须逐个等于同一段的两价，不能另选。 | 适合  |
| `Chan.Defs.Signal.DirectedEndpoints.directed` | 同名变值 #2518 | `Chan/Defs/Signal/Phase.lean:28` | 由起笔二分改为净价三分；在 bound 后总可导出，不是独立市场信号。 | 带备注可以 乙1 |
| `Chan.Defs.Signal.DirectedEndpoints.fromSeg` | 新增 #2512、#2518 | `Chan/Defs/Signal/Phase.lean:155` | 曾按方向取包络两端，最终直接投影段内价并派生三分支顺序。 | 适合  |
| `Chan.Defs.Signal.DirectedEndpoints.fromSeg._proof_1` | 新增 #2512、#2518 | `Chan/Defs/Signal/Phase.lean:155` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：曾按方向取包络两端，最终直接投影段内价并派生三分支顺序。 | 适合  |
| `Chan.Defs.Signal.DirectedEndpoints.fromSeg._proof_2` | 新增 #2512、#2518 | `Chan/Defs/Signal/Phase.lean:155` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：曾按方向取包络两端，最终直接投影段内价并派生三分支顺序。 | 适合  |

### 丙组逐键：36 项

|声明全名|变动与 PR|源码|本键的含义与变化|地位|
|:---|:---|:---|:---|:---|
| `Chan.Defs.Base.atTimeMain` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:350` | 在给定观察前缀内按长度选首个可确认项，附确认方式及工作表编辑信息。 | 适合  |
| `Chan.Defs.Base.atTimeMain.match_1` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:350` | 生成的分支消去器，随匹配对象和分支改变。 所属语义：在给定观察前缀内按长度选首个可确认项，附确认方式及工作表编辑信息。 | 适合  |
| `Chan.Defs.Base.atTimeMain.match_3` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:350` | 生成的分支消去器，随匹配对象和分支改变。 所属语义：在给定观察前缀内按长度选首个可确认项，附确认方式及工作表编辑信息。 | 适合  |
| `Chan.Defs.Base.atTimeMain.match_5` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:350` | 生成的分支消去器，随匹配对象和分支改变。 所属语义：在给定观察前缀内按长度选首个可确认项，附确认方式及工作表编辑信息。 | 适合  |
| `Chan.Defs.Base.atTimeMain.match_7` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:350` | 生成的分支消去器，随匹配对象和分支改变。 所属语义：在给定观察前缀内按长度选首个可确认项，附确认方式及工作表编辑信息。 | 适合  |
| `Chan.Defs.Base.editConfirmOnce` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:331` | 仅单向闭包含、拼接成功才一次净删两笔；不循环，不成功返回原表。 | 适合  |
| `Chan.Defs.Base.editConfirmOnce._f` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:331` | 编译器递归或展开实现；不单独充当业务公理。 所属语义：仅单向闭包含、拼接成功才一次净删两笔；不循环，不成功返回原表。 | 适合  |
| `Chan.Defs.Base.editConfirmOnce._sunfold` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:331` | 编译器递归或展开实现；不单独充当业务公理。 所属语义：仅单向闭包含、拼接成功才一次净删两笔；不循环，不成功返回原表。 | 适合  |
| `Chan.Defs.Base.editConfirmOnce._unsafe_rec` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:331` | 编译器递归或展开实现；不单独充当业务公理。 所属语义：仅单向闭包含、拼接成功才一次净删两笔；不循环，不成功返回原表。 | 适合  |
| `Chan.Defs.Base.editConfirmOnce.match_1` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:331` | 生成的分支消去器，随匹配对象和分支改变。 所属语义：仅单向闭包含、拼接成功才一次净删两笔；不循环，不成功返回原表。 | 适合  |
| `Chan.Defs.Base.editConfirmOnce.match_3` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:331` | 生成的分支消去器，随匹配对象和分支改变。 所属语义：仅单向闭包含、拼接成功才一次净删两笔；不循环，不成功返回原表。 | 适合  |
| `Chan.Defs.Base.editConfirmOnce.match_5` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:331` | 生成的分支消去器，随匹配对象和分支改变。 所属语义：仅单向闭包含、拼接成功才一次净删两笔；不循环，不成功返回原表。 | 适合  |
| `Chan.Defs.Base.editConfirmOnce.match_7` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:331` | 生成的分支消去器，随匹配对象和分支改变。 所属语义：仅单向闭包含、拼接成功才一次净删两笔；不循环，不成功返回原表。 | 适合  |
| `Chan.Defs.Base.markFirstAbsorb` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:316` | 按实际反向笔更新首笔并入位置；越远端或并列回查触发止步。 | 适合  |
| `Chan.Defs.Base.markFirstAbsorb._f` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:316` | 编译器递归或展开实现；不单独充当业务公理。 所属语义：按实际反向笔更新首笔并入位置；越远端或并列回查触发止步。 | 适合  |
| `Chan.Defs.Base.markFirstAbsorb._sunfold` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:316` | 编译器递归或展开实现；不单独充当业务公理。 所属语义：按实际反向笔更新首笔并入位置；越远端或并列回查触发止步。 | 适合  |
| `Chan.Defs.Base.markFirstAbsorb._unsafe_rec` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:316` | 编译器递归或展开实现；不单独充当业务公理。 所属语义：按实际反向笔更新首笔并入位置；越远端或并列回查触发止步。 | 适合  |
| `Chan.Defs.Base.nextSegment` | 同名变值 #2522 | `Chan/Defs/Base/Segment.lean:388` | 主配置改最早可确认前缀优先，再取短候选；无确认则取最长合法开放段。 | 适合  |
| `Chan.Defs.Base.nextSegment.match_1` | 同名变值 #2522 | `Chan/Defs/Base/Segment.lean:388` | 旧消去可选终止原因，新消去可选的最早确认候选，包含长度、原因和工作表编辑数据。 | 适合  |
| `Chan.Defs.Base.nextSegment.match_3` | 同名变值 #2522 | `Chan/Defs/Base/Segment.lean:388` | 旧消去笔列表，新消去可选终止原因；不是同编号指同一输入。 | 适合  |
| `Chan.Defs.Base.nextSegment.match_5` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:388` | 生成的分支消去器，随匹配对象和分支改变。 所属语义：主配置改最早可确认前缀优先，再取短候选；无确认则取最长合法开放段。 | 适合  |
| `Chan.Defs.Base.observeBreakMain` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:150` | 双栈扫描；无缺口先判撤回，有缺口先判双转折。累计 Bool 是内部状态。 | 带备注可以 丙1 |
| `Chan.Defs.Base.observeBreakMain._f` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:150` | 编译器递归或展开实现；不单独充当业务公理。 所属语义：双栈扫描；无缺口先判撤回，有缺口先判双转折。累计 Bool 是内部状态。 | 适合  |
| `Chan.Defs.Base.observeBreakMain._sunfold` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:150` | 编译器递归或展开实现；不单独充当业务公理。 所属语义：双栈扫描；无缺口先判撤回，有缺口先判双转折。累计 Bool 是内部状态。 | 适合  |
| `Chan.Defs.Base.observeBreakMain._unsafe_rec` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:150` | 编译器递归或展开实现；不单独充当业务公理。 所属语义：双栈扫描；无缺口先判撤回，有缺口先判双转折。累计 Bool 是内部状态。 | 适合  |
| `Chan.Defs.Base.segmentBreak` | 同名变值 #2522 | `Chan/Defs/Base/Segment.lean:181` | 主配置改进新双栈；其他配置不变，三笔方向、共交、越旧极值仍须成立。 | 适合  |
| `Chan.Defs.Base.segmentTrace` | 同名变值 #2522 | `Chan/Defs/Base/Segment.lean:414` | 主配置递推编辑后的工作表并映回原笔表，非主继续走旧路径。 | 带备注可以 丙1 |
| `Chan.Defs.Base.segmentTrace.walkMain` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:435` | 按燃料递减、保留坐标映射；投回原切片不能成段的行不发出。 | 适合  |
| `Chan.Defs.Base.segmentTrace.walkMain._f` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:435` | 编译器递归或展开实现；不单独充当业务公理。 所属语义：按燃料递减、保留坐标映射；投回原切片不能成段的行不发出。 | 适合  |
| `Chan.Defs.Base.segmentTrace.walkMain._sunfold` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:435` | 编译器递归或展开实现；不单独充当业务公理。 所属语义：按燃料递减、保留坐标映射；投回原切片不能成段的行不发出。 | 适合  |
| `Chan.Defs.Base.segmentTrace.walkMain._unsafe_rec` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:435` | 编译器递归或展开实现；不单独充当业务公理。 所属语义：按燃料递减、保留坐标映射；投回原切片不能成段的行不发出。 | 适合  |
| `Chan.Defs.Base.segmentTrace.walkMain.match_1` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:435` | 生成的分支消去器，随匹配对象和分支改变。 所属语义：按燃料递减、保留坐标映射；投回原切片不能成段的行不发出。 | 适合  |
| `Chan.Defs.Base.segmentTrace.walkMain.match_3` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:435` | 生成的分支消去器，随匹配对象和分支改变。 所属语义：按燃料递减、保留坐标映射；投回原切片不能成段的行不发出。 | 适合  |
| `Chan.Defs.Base.splicePen?` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:306` | 保留首起分型和末止分型，异类且下标间距至少三才拼接。 | 适合  |
| `Chan.Defs.Base.splicePen?._proof_1` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:306` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：保留首起分型和末止分型，异类且下标间距至少三才拼接。 | 适合  |
| `Chan.Defs.Base.splicePen?._proof_2` | 新增 #2522 | `Chan/Defs/Base/Segment.lean:306` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：保留首起分型和末止分型，异类且下标间距至少三才拼接。 | 适合  |

### 丁组逐键：68 项

|声明全名|变动与 PR|源码|本键的含义与变化|地位|
|:---|:---|:---|:---|:---|
| `Chan.Defs.Level.CleanSplitState` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState._sizeOf_1` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 结构大小或构造项大小公式。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState._sizeOf_inst` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 结构大小或构造项大小公式。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.casesOn` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 对本载体按构造子或字段消去。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.ctorElim` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 对本载体按构造子或字段消去。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.ctorElimType` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 对本载体按构造子或字段消去。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.ctorIdx` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 构造器序号计算。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.ctorIdx._impl` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 构造器序号计算。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.fresh` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 状态构造子 fresh。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.fresh.elim` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 对本载体按构造子或字段消去。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.fresh.sizeOf_spec` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 结构大小或构造项大小公式。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.invalid` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 状态构造子 invalid。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.invalid.elim` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 对本载体按构造子或字段消去。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.invalid.sizeOf_spec` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 结构大小或构造项大小公式。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.last` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 状态构造子 last。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.last.elim` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 对本载体按构造子或字段消去。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.last.inj` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 构造器同一性的字段分解。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.last.injEq` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 构造器同一性的字段分解。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.last.noConfusion` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 构造器不混同及同构造器字段判等。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.last.sizeOf_spec` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 结构大小或构造项大小公式。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.mid` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 状态构造子 mid。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.mid.elim` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 对本载体按构造子或字段消去。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.mid.inj` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 构造器同一性的字段分解。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.mid.injEq` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 构造器同一性的字段分解。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.mid.noConfusion` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 构造器不混同及同构造器字段判等。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.mid.sizeOf_spec` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 结构大小或构造项大小公式。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.noConfusion` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 构造器不混同及同构造器字段判等。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.noConfusionType` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 构造器不混同及同构造器字段判等。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.rec` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 对本载体按构造子或字段消去。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.CleanSplitState.recOn` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:38` | 对本载体按构造子或字段消去。 所属语义：四态载体，mid 存两端、last 存一端，invalid 吸收；不是合法切点证书。 | 适合  |
| `Chan.Defs.Level.cleanNineAt` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:22` | nineAt 加三组三段的闭区间成核。 | 适合  |
| `Chan.Defs.Level.cleanSplitClass` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:93` | 由状态及三核产生 1、0 或无类。fresh 非洁净才进入默认分类。 | 适合  |
| `Chan.Defs.Level.cleanSplitClass._sparseCasesOn_1` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:93` | 生成的分支消去器，随匹配对象和分支改变。 所属语义：由状态及三核产生 1、0 或无类。fresh 非洁净才进入默认分类。 | 适合  |
| `Chan.Defs.Level.cleanSplitClass.match_1` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:93` | 生成的分支消去器，随匹配对象和分支改变。 所属语义：由状态及三核产生 1、0 或无类。fresh 非洁净才进入默认分类。 | 适合  |
| `Chan.Defs.Level.cleanSplitConfirmed` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:128` | 首选升级立即确认，fresh 的合格封顶在无更早升级时另行确认。 | 适合  |
| `Chan.Defs.Level.cleanSplitRule` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:158` | 各层共用同一判定，洁净九段三分是并列实例；非另一个失败放行档。 | 带备注可以 丁1 |
| `Chan.Defs.Level.cleanSplitScore` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:120` | 最早升级候选排 2，稍后升级排 1，普通排 0，非法无分。 | 适合  |
| `Chan.Defs.Level.cleanSplitScore.match_1` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:120` | 生成的分支消去器，随匹配对象和分支改变。 所属语义：最早升级候选排 2，稍后升级排 1，普通排 0，非法无分。 | 适合  |
| `Chan.Defs.Level.evalCleanSplitState` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:83` | 从 fresh 出发，逆序历史翻正后与当前块首拼接重建。 | 适合  |
| `Chan.Defs.Level.instDecidableEqCleanSplitState` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:43` | 四态及携带下标的派生判等。 | 适合  |
| `Chan.Defs.Level.instDecidableEqCleanSplitState.decEq` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:43` | 由所属定义派生，见该键内核类型。 所属语义：四态及携带下标的派生判等。 | 适合  |
| `Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_1` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:43` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：四态及携带下标的派生判等。 | 适合  |
| `Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_10` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:43` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：四态及携带下标的派生判等。 | 适合  |
| `Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_11` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:43` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：四态及携带下标的派生判等。 | 适合  |
| `Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_12` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:43` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：四态及携带下标的派生判等。 | 适合  |
| `Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_13` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:43` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：四态及携带下标的派生判等。 | 适合  |
| `Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_14` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:43` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：四态及携带下标的派生判等。 | 适合  |
| `Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_15` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:43` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：四态及携带下标的派生判等。 | 适合  |
| `Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_16` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:43` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：四态及携带下标的派生判等。 | 适合  |
| `Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_17` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:43` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：四态及携带下标的派生判等。 | 适合  |
| `Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_2` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:43` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：四态及携带下标的派生判等。 | 适合  |
| `Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_3` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:43` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：四态及携带下标的派生判等。 | 适合  |
| `Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_4` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:43` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：四态及携带下标的派生判等。 | 适合  |
| `Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_5` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:43` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：四态及携带下标的派生判等。 | 适合  |
| `Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_6` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:43` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：四态及携带下标的派生判等。 | 适合  |
| `Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_7` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:43` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：四态及携带下标的派生判等。 | 适合  |
| `Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_8` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:43` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：四态及携带下标的派生判等。 | 适合  |
| `Chan.Defs.Level.instDecidableEqCleanSplitState.decEq._proof_9` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:43` | 派生的局部证明，确切前件和结论见该键内核类型。 所属语义：四态及携带下标的派生判等。 | 适合  |
| `Chan.Defs.Level.instDecidableEqCleanSplitState.decEq.match_1` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:43` | 生成的分支消去器，随匹配对象和分支改变。 所属语义：四态及携带下标的派生判等。 | 适合  |
| `Chan.Defs.Level.isCleanNineUpgradeAt` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:30` | 从当前块首搜首核；无核为假。 | 适合  |
| `Chan.Defs.Level.stepCleanSplitState` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:56` | 验相邻步和各态预定端点；fresh 的不足九段分支只在已脱核时前进。 | 适合  |
| `Chan.Defs.Level.stepCleanSplitState.match_1` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:56` | 生成的分支消去器，随匹配对象和分支改变。 所属语义：验相邻步和各态预定端点；fresh 的不足九段分支只在已脱核时前进。 | 适合  |
| `Chan.Defs.Level.stepCleanSplitState.match_3` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:56` | 生成的分支消去器，随匹配对象和分支改变。 所属语义：验相邻步和各态预定端点；fresh 的不足九段分支只在已脱核时前进。 | 适合  |
| `Chan.Defs.Level.walkCleanSplitState` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:76` | 以当前状态遍历相邻块首，少于两个不走一步。 | 适合  |
| `Chan.Defs.Level.walkCleanSplitState._f` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:76` | 编译器递归或展开实现；不单独充当业务公理。 所属语义：以当前状态遍历相邻块首，少于两个不走一步。 | 适合  |
| `Chan.Defs.Level.walkCleanSplitState._sunfold` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:76` | 编译器递归或展开实现；不单独充当业务公理。 所属语义：以当前状态遍历相邻块首，少于两个不走一步。 | 适合  |
| `Chan.Defs.Level.walkCleanSplitState._unsafe_rec` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:76` | 编译器递归或展开实现；不单独充当业务公理。 所属语义：以当前状态遍历相邻块首，少于两个不走一步。 | 适合  |
| `Chan.Defs.Level.walkCleanSplitState.match_1` | 新增 #2528 | `Chan/Defs/Level/CleanSplit.lean:76` | 生成的分支消去器，随匹配对象和分支改变。 所属语义：以当前状态遍历相邻块首，少于两个不走一步。 | 适合  |

### 戊组逐键：2 项

|声明全名|变动与 PR|源码|本键的含义与变化|地位|
|:---|:---|:---|:---|:---|
| `Chan.Defs.Level.sameLevelSearchLeadRule` | 新增 #2540 | `Chan/Defs/Level/SameLevelSearchLead.lean:21` | 目标层搜首核，前导并入块；下层委托、上层停止。 | 带备注可以 戊1 |
| `Chan.Defs.Level.sameLevelSearchLeadRule.match_1` | 新增 #2540 | `Chan/Defs/Level/SameLevelSearchLead.lean:21` | 生成的分支消去器，随匹配对象和分支改变。 所属语义：目标层搜首核，前导并入块；下层委托、上层停止。 | 适合  |

### 己组逐键：1 项

|声明全名|变动与 PR|源码|本键的含义与变化|地位|
|:---|:---|:---|:---|:---|
| `Chan.Hypotheses.DivReturnsToCenterHyp` | 新增 #2537 | `Chan/Hypotheses/Dynamics.lean:100` | 新经验命题删除四个动力前件，仅在所给回调、最近枢配准为真时要求将来越沿。 | 带备注可以 己1 |

### 庚组逐键：2 项

|声明全名|变动与 PR|源码|本键的含义与变化|地位|
|:---|:---|:---|:---|:---|
| `Chan.Audit.Literal.b7_penDecompUniqueLiteral` | 新增 #2569 | `Chan/Audit/Literal/MainlinePen.lean:24` | 无包含 Int 输入、任一笔规则、任意两条合法分解至多一个；未断言存在。 | 带备注可以 庚1 |
| `Chan.Audit.Literal.b7_penOnlineStateAlwaysSomeLiteral` | 新增 #2569 | `Chan/Audit/Literal/MainlinePen.lean:40` | 任一规则、破平策略，非空无包含输入的在线状态须有值；字面否证靶。 | 带备注可以 庚1 |

## 16 个带备注声明：下游可以证明什么

下列备注是裁定的使用条件。带备注不要求为凑数修改声明。

|备注|完整声明名|使用条件|
|:---|:---|:---|
|甲1| `Chan.Defs.Level.IsLocalCanonical`、`Chan.Defs.Limits.CanonicalUniqueSpec` |塔顶只查起点 0。存在且唯一的是合法局部规范塔的切点，不是非空性或规则质量。接口律不成立可空真；满足接口律也可以只产生空塔。|
|乙1| `Chan.Defs.Alt.Seg.entry`、`Chan.Defs.Alt.Seg.exit`、`Chan.Defs.Level.BlockRule.coarsen`、`Chan.Defs.Signal.DirectedEndpoints.directed` |抽象段只保证端价在包络内。粗化传首入口、末出口；证书绑定后方向不等式可导出。区间适配器可代填极值。要说实测或真实共端，另给行情来源或共端前提。|
|乙2| `Chan.Defs.Base.parseSegments.go` |保留范围、来源、入口、出口，按传入首向整成交替；不对任意列表保留原方向。主配置要与原段映射相等，须带笔链条件。|
|乙3| `Chan.Defs.Dynamics.DivGeometry.leaveAt`、`Chan.Defs.Dynamics.DivGeometry.consolWindowPair` |方向读端价次序，端价相等时没有净方向。主确认从枢起点出发时入窗为空，不是所有输入与两窗口都为空；内部反转与 U-3 不可用该接口代裁。|
|丙1| `Chan.Defs.Base.observeBreakMain`、`Chan.Defs.Base.segmentTrace` |锁存器从合法扫描产生；直接传两个真值不证明行情已确认。主配置改写下一步的工作笔表，已确认前缀的稳定性不保证开放尾段或任意追加后的笔输入不变。|
|丁1| `Chan.Defs.Level.cleanSplitRule` |洁净九段三分为并列表示，不替换默认。上层成核不是上层成块；与默认档逐候选相等须从 fresh 且非洁净升级出发。|
|戊1| `Chan.Defs.Level.sameLevelSearchLeadRule` |可吸收前导并切出块，不是生成一类点的存在定理。低层委托、目标层搜首核、上层停止；目标深度 0 或 1 在报告所述深度 1 提取域均已有恒假定理。|
|己1| `Chan.Hypotheses.DivReturnsToCenterHyp` |只冻结带判据的经验假设。判据须独立、在线且非空真才有解释力；恒假判据空真，捕获后件的判据能循环自证，真实盘整与趋势判据各有反模型。结论是后来越沿，不保证离散落核。|
|庚1| `Chan.Audit.Literal.b7_penDecompUniqueLiteral`、`Chan.Audit.Literal.b7_penOnlineStateAlwaysSomeLiteral` |只冻结已证伪的字面命题作为否证靶，不得冻结为公理或正面待证目标。不同首端与相同首端都有唯一性反例；状态必有值有非空反例。|

除两个刻意入库的否证靶、B-17 当作全称保证时的两个反模型，以及正文所列较强解读的分离例外，本次没有找到与各声明**按其身份和量词使用**相反的主干定理。空前件、空输入和派生自等不是实质的正见证。每个主声明的直接具名定理见 [按声明列的定理索引](logs/逐名定理.txt)；该表含否证、条件定理和边界例，不把“有一条引用”当成正反两侧均已覆盖。

## 七步实跑和未核实事项

`formal_math/verification/runner/run.py` 在固定头的独立 sparse 检出上运行；`--base` 和 `--head` 均取该头，分支参数 `proof/fm-pre-2296-seal-review`，这是冻结快照的静态验收，并非重演八个 PR 的写入角色预检。依赖是只读缓存的一份独立复制，位于 Orb 的独占 ext4 挂载点。实际参数见 [脚本](scripts/gate.sh)，原始输出见 [七步](logs/gate.log)、[退出码](logs/gate-exit.txt)、[文件系统](logs/packages-fs.txt)。

|步|结果|耗时|实读|
|:---|:---|---:|:---|
|1 precheck|绿|0.7 秒|证明角色|
|2 fetch|绿|1.6 秒|840 个受信文件，127 个内容模块，9 份依赖，1519 棵 Git 树|
|3 auditor|绿|5.4 秒|独立工作目录构建并取得审计器|
|4 headers|绿|0.1 秒|127 个文件头|
|5 shape|绿|416.1 秒|33 组，5195 条命令，122 个派生目标类节点，传递闭包 3426 个模块，1762 个外部模块通过核验|
|6 build|绿|130.4 秒|3798 个构建任务，127 个模块均有产物|
|7 env|绿|6.5 秒|127 个模块，3564 条锁行|

**额外实跑。** 旧版 54 个差异键、现版 194 个全部从 Lean 环境取到类型；删除键另查现环境确实没有这三个名。本轮 [Lean 例](scripts/Contracts.lean) 通过，输出在 [合同例](logs/合同例.txt)。包括下列两个极端：

```lean
example (s : DynamicsInputs) : DivReturnsToCenterHyp s (fun _ _ _ => False) :=
  fun h => False.elim h
example (s : DynamicsInputs) : DivReturnsToCenterHyp s (fun _ _ _ => later s) :=
  fun predicts _ => predicts
```

这里的 `later s` 就是定义所问的将来越沿事件，不是行情算出的在线背驰。示例刻意违反实证解释来界定接口。两条 B-7 否定也在同一文件直接从主干定理取出。原始导入环境、编译器辅助名警告与核验状态都保留。项目类型、定义体与构造子的直接引用共 1651 条；573 个未改锁键存在通往改变键的路径。没有把 573 报成行为改变的数量。

**未能核实或不在本轮声称之内。** 没有证明 573 个候选逐一存在行为差异、每个生成名各自有市场正反样本或所有可能的 Lean 定理均无矛盾。引文核的是具名关联文档串中的 30 处，不是逐字审全包。没有给出 B-17 任意具体判据的因果性或正仿射等变，也没有定位到穷尽“登记结论谓词”的机器表。本地没有重跑八个历史 PR 的 CI、100 对历史盲写等价、46 组反例或全部分离路径最短性。本次没有按 max 作正式封闸；不对整份蓝图或整票 R6、R8 签字。#2597 的将来裁定、本票待补的台账文字、#2598 的承接工作均未算作完成。

**复查入口。** 先用 [差集脚本](scripts/delta.py) 在 [独立检出](scripts/checkout.sh) 的两个 Git 对象上重算，再按 [旧类型脚本](scripts/old-types.py)、[内核探针](scripts/Probe.lean)、[考古](scripts/考古.sh) 或 [引文抽查](scripts/quotes.py) 定点核对。读完可用 [清理脚本](scripts/clean-audit.sh) 删除本次私有构建环境。报告和镜像不含可执行构建产物。
