# FM-10b 声明冻结审计

对象：[固定主干提交 2a84466a7c](https://github.com/Newchanlun/NewChanlun/tree/2a84466a7c39fa2648c9824e885c6e912e8103cd/formal_math)。下文的文件均相对于该提交的 `formal_math/`，工作流相对于仓根。未另标时，声明的含义是读源码所得；数量、路径、锁差分、内核检查均有同目录日志。外部报告的实验只作来源记录。

## 甲　三条验收

|#2296 的验收|状态|决定状态的证据|
|:--|:--|:--|
|1 架构与覆盖|满足|按第一条明列的架构与领域覆盖判定，不把后续证明完成度混入。M0 至 M19b 各有实现；抽象核不以 K 线为输入。但冻结交付还要求全节点蓝图与 Challenge 骨架。M20 无正式模块，M21 只有不含业务声明的构建锚，缺全节点图及其与声明的对应。不能把后续证明尚未完成误作当前缺陷，缺的是承接这些证明的蓝图。|
|2 原典漏洞与修复|部分满足|46 组均有命题、课行和处置。按指定两个目录核实，6 组两侧都有，22 组只有修复，2 组只有反例，2 组两侧均未定位，14 组性质不适用。35 组有双账修订句，30 组实际状态空、目标为已分离。账外及 ChanTest 的证明另记，不冒充 Audit 的证明。|
|3 三个零、门禁与非作者封闸|不满足|同提交本地七步全绿，3564 条锁相符。但受锁 Literal 就有自由真值及力度值；还存在把关键完成条件交给前提的条件定理。语法形状门不是计划的定理语义门。找到历史声明版与分片 PASS，未找到本版本全包按 §3.6 封闸的 PASS。|

### 审计基线与证据边界

开工时远端为 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4`。之间八个主干提交中，#2584 只改本包 runner 的 README、run.py、selftest.py；#2583 新增准入表补录工具、资料与 DevSkim 记录。其余六个改 Rust 或通用 CI。逐提交逐路径在 [主干推进日志](logs/main-advance.log)，不将新版 runner 或补录成果算给本次对象。独立 sparse checkout 没有检出旧 formal 目录。

采用指定的 [4b75e60e9e 计划原件](logs/master-plan.md)，特别是 40 至 121、153 至 167、348 至 424、659 至 667、861 至 869、921 至 940 行。用 cmp 对本机 Spotlight 返回的 11 份同名文件分组：[副本明细](logs/plan-copies.txt)。其中三份相同；另有 r2（文件差异增加160行、删除147行）和 r3（增加189行、删除175行），分别见提交 `28104cdcaf`、`77c6aa6eb8`。r3 将 14 项表改为指向主册，明确 M4 是项目选择、M7 是项目默认，并修订引文归属。没有拿返修后的手册替换指定依据。落地口径发生变化的地方，同时对照后来的正式裁定。

票面及全部五条评论见 [#2296](logs/2296.json)，[冻结输入](logs/freeze-input.md)是旧基线 `7e2a35d9e7` 的快照。[map 决策](logs/map-decisions.txt)与[完整正文](logs/2293.json)说明此后四张前置票及其后续已关闭。六份来源分别为 [2320](logs/2320-结论.md)、[2321](logs/2321-结论.md)、[2322](logs/2322-结论.md)、[2323](logs/2323-结论.md)、[2555](logs/2555-结论.md)、[2556](logs/2556-结论.md)。后述“已入库”以本次检出为准。

### 甲1　四种基底接入同一个核心

`Chan/Defs/Base/Instance.lean:15,39,46,54,73,128,135` 的 `BaseTag` 四个实际标签为 segments、directFractals、klineOverlap、ticks，分别由 segmentBase、fractalDirectBase、klineOverlapBase、tickBase 产出 AltSeq。笔是线段管道的一环，不是和这四个标签并列的第五种基底。价格区间段可以有非极值端点；底层要方向交替，共端 Zigzag 是子类型；塔上层是 List (Seg P)，不强加交替。M19a 是受锁的假设层，M19b 是默认构建、未入锁的研究库，两者不能互换。

下表对齐 §2.4 全部 26 行。文件名省略 .lean；D 表示 Chan/Defs。实物明细及校验用 [文件清单](logs/paths.txt)、[模块导入表](logs/imports.txt)，前者含测试夹具，后者只列真实业务模块。DAG 是设计依赖，不是要求每个文件直接导入前一张卡。

|模块|审计提交上的文件|与计划的关系|
|:--|:--|:--|
|M0|D/Order/Bar|闭区间、精确序、Quantizer|
|M1|D/Order/IntervalAlg|公共交、外缘与核相对位置|
|M2|D/Path/History|PendingCandidates、RevisionCount；规格不等于已为每个分解构造候选|
|M3|D/Path/Symmetry|序嵌入、对偶、小模型压缩|
|M4|D/Alt/{Basic,CutChain,Zigzag}|Seg 与 AltSeq 为母类型，折线为子型|
|M5|D/Center/Center|目录拆分；CanSeedCenter、window?、thirdAt|
|M6|D/Level/{Rule,Tower,Canonical}，D/Limits/Liveness|BlockRule、LevelTower、IsLocalCanonical；存在与唯一性规格实际在 Limits，证明在 Proofs/CanonicalTower*|
|M7|D/Level/CarryNine|默认配置属于该实例；核心接收规则参数|
|M8|D/Level/{SameLevel,NoCap,SameLevelSearchLead,CleanSplit}|前两项如计划；另增吸收前导与洁净九段三分的并列实例|
|M9|D/Level/TrendType|Finished、classifyTrend 按完成块与核几何分类，不必导入具体 M7/M8 实例|
|M10|D/Base/Kline|klineNormalize，开头包含政策参数化|
|M11|D/Base/Fractal|合并 K 线到局部分型|
|M12|D/Base/Pen|规则、声明式合法分解、解析与在线状态|
|M13|D/Base/Segment|主配置为已修的分段规则，证明族另在 Proofs/SegLand*|
|M14|D/Base/Instance|四基底及带标签深度；不是在核里按基底改中枢定义|
|M15|D/Signal/{Phase,Points}|Decomposition、阶段、一二三类、类第三及震荡点|
|M16a|Chan/Proxy/{Ema,MaArea,Macd}|代理核单列，未入锁，不是默认力度|
|M16b|D/Dynamics/StructImpulse|结构速度与冲量读法|
|M16c|D/Dynamics/{Potential,ForceSpec}|ForceSpec 四项，窗口、势、读法、端点；不替用户选默认力度|
|M17|D/Dynamics/Divergence|在线、确认、嵌套、趋势终结；部分比较读法在 Proofs|
|M18|D/Limits/Liveness|前缀、稳定、有界终结、弱安全；单层有界活性假设实际在 M19a|
|M19a|Chan/Hypotheses/Dynamics|LivenessHyp、InertiaHyp、ExhaustionHyp、PullbackHyp 等；DivReturnsToCenterHyp 不是已证的无条件返回|
|M19b|ChanDyn/{Well,Thrust,Field,Agents,BuildAnchor}|回拉势、推力预算、多枢场、参与者与轨道；可研究而不令主核反向依赖|
|M20|未见 Chan/Exec|后续 FM-61 的增量精化没有对应业务文件|
|M21|ChanChallenge/BuildAnchor:1 至 2|仅 module 和注释；Chan/Final、Chan/Audit/Index、正式 Challenge 均无|
|MA|Chan/Audit/Literal 五文件、Math 两文件、Separation/CenterChoice|没有 Chan/Audit/Cases；有独立的 sources/cases/fm60a 数据、脚本与清单，并非无任何案例。部分分离见证在 ChanTest|

[计划 §1.1 的 14 项逐项对照](logs/14项架构修订.md)补列了计划到实际裁定的变化。超出模块表的实物还包括 `Chan/Smoke`、`ChanTest`、`ChanExplore` 和证明文件，它们分别是基础冒烟、回归、探索和证明，不是缺失蓝图节点的替名。计划 §1.4 排除的均线交易法、利润定理、概率、权证和点位类比，不能因 Defs 中找不到而扣分。[#2315 的差额记录](logs/2315.json)明确 Verso 在 Lean 4.36.0 的兼容问题，采纳 YAML 产 JSON/DOT 的退路；本提交未定位实际全节点生成器或图。46 组台账不是节点与 Lean 声明的一一对应表。

### 甲2　46 组逐组取证

[逐组清单](logs/46组.md)每行均给 Audit 否定实名、Defs 修复实名、代码行、YAML 与 HISTORY 行及原典课行。为便于复核，分类按**在所要求的目录至少有一项对题成果**，不以整组所有子义务都已闭合作为计数单位；有专门写明未定位完整正向对象的，不由泛用载体凑数。

* 反例与修复都有 6 组：2、3、7、9、36、38。
* 只有修复 22 组：1、4、5、6、8、10、11、12、13、14、15、16、18、19、20、21、22、24、26、28、29、32。
* 只有反例 2 组：23、42。23 对无活性版本给了否定；42 的已证否定只涉及 077:44 分支划分，不给其他两个勘误作证。
* 都没有 2 组：17、37。17 是**位置差额**：保证已改为 Hypotheses 的经验假设，盘整与趋势反模型在 ChanTest。37 有 Literal 计数模型，未见对应 Defs 中的 Zn 条件越界命题。前者不能解释为项目尚未处理 B-17。
* 性质不适用 14 组：25、27、30、31、33、34、35、39、40、41、43、44、45、46。这里“不适用”仅指不该强要一对数学声明。词表、引文、模型地位及案例记录仍要履行各自的义务。

`python3 scripts/ledger.py` 与 [盘点日志](logs/ledger-inspection.txt)：46 条各有 exact_proposition、citations、disposition，380 条课行引用记录；129 个显式 literal_lean_defs 均为不同实名，全部在锁内。35 条 history_revision 非空，去掉反引号及加粗与 HISTORY 配对 35/35，逐字字符一致 19/35。余下 11 组 25、33、34、35、39、40、41、43、44、45、46 无独立修订句，仍有原典行和处置说明。检查的是索引和文字对应，不是为 380 条引文重新做作者归属审定。

`Audit/Math/LiteralRefutations` 的 11 个 `refute_b*` 否定覆盖 B-2、3、9、23、36、38、42。`MainlinePenRefutations` 另以三条定理否定 B-7 的两个字面命题，其中两条用不同输入反驳同一个唯一性命题。Literal 下只定义 `…Separated : Prop` 不算证出存在。Separation/CenterChoice 给第三类对照的条件定理和分离长度下界；具体 B4Counter 在 ChanTest。B-7 仍挂目标“已分离”不抹去刚才的两条真实否定，也不意味着所有笔规则已在 Audit 内分开。

**实际与目标不同的 30 组**皆为 `null → 已分离`：1、4、5、6、7、8、10、11、12、13、14、15、16、17、18、19、20、21、22、24、25、26、27、28、29、30、31、32、37、39。差的是本组目标的实际完成登记及相应证据定位；不能从空值推断组内全无证明。其余 16 组：7 已否证、5 不可证伪、2 判例记录、2 排除的两状态均空。30 组分别缺哪一种对照、归档或可用说明，另列[状态差额表](logs/30组状态差额.md)。每组在 [逐组表](logs/46组.md)可回查。

### 甲3　三个零与实际在跑的门

**方法与发现。** 对实际五个 Lake 根及入口共 127 个 .lean 做词法扫描，排除 verification 的必红和必绿夹具，不排除业务 Literal、ChanTest 或 ChanExplore。扫描被测数据、结构字段、Bool/数值绑定、量词和直接返回前提的写法；再从构建后的 `.olean` 用 Lean 4.36.0 `import all` 检查包括私有、自动生成项的 **9344 个 theorem 环境条目**。证据：[字段](logs/fields.txt)、[标量与布尔语法位置](logs/scalars.txt)、[内核命中](logs/kernel-scan.txt)、[核对脚本](scripts/probe-body.txt)。词法行包括返回类型与证明中间值，不把它们全部当作自由输入。

1. **全包零预计算占位不成立。** Literal/DynamicsAndAudit:19 至 43 的 DivergenceObs 三个自由 Bool 可任意写成真、假、假，即得到 b16_exAnteAndExPostSeparated 所需的结论；没有价格序列。NestLevelRecord 两个布尔量直接标记同级背驰与小转大；B31PairwiseLeaveCase 两个力度整数、两个回拉 Bool 允许自行选择“前强已回、后弱未回”。Literal/SignalsAndLevels 的 SecondBuyCandidate 直接给是否首吻、次级两段是否完成；BottomThirdSellScenario 给 hasBottomDivergence；UpTrendCandidate 给完成、三买、非背驰及不交枢数。这些是确实入锁的逻辑对照输入，适合说明不能从纯标签推出什么，不是从构造出的行情独立得到的反模型。CompletedWave.isUp 是原始方向标签，非把“有更大枢”作为输入；B23 真正检查相连和重叠。其余原始价格、跨度、观察下标、政策、对应数据的证明字段也不能仅据类型判违规。
2. **主线也要说清读数契约。** Signal/Points:15,73 的 StrengthJudge 是自由回调，正式 divJudge:223 按数据计算，两者不等同；ChanTest.Closeout2320Regressions.alwaysTrueJudge:62 的几何回归不能给力度真实性背书。F2 不是 Bool 字段，却有同类自由度，见乙3。BlockRule.rank、confirmed 是替换规则的接口；CarryNineParams.searchLead、PenRule.requireDisjointFractal、BreakoutRetest 的两个开关是显式选型，不是把答案传进来。ForceSpec 的势函数、ImpulseLeg 初始观测及 ChanDyn 的推力、预算、响应函数是模型输入或带条件的系数；只有声称它们是由同一行情唯一反推时才缺依据。ScanHit.hasExp 储存扫描证据，实际生产桥定理另查；ChanTest.Fm10bPerfect.Path.seeds 是玩具种子，不是正式成核。字段的逐行分类在 [绑定判读](logs/绑定判读.md)。
3. **有条件定理把决定性一步列作前提。** Chan.Proofs.DivergenceLimitsBoundedTerm.CarryCapBridge:276 与 t3_of_liveness_and_cap_bridge:290、t2_of_all_layer_liveness_and_cap_bridge：段足够就使同一待决对象完成或升级，是待推导的机制。给此桥后从活性取得段数和时限仍有内容，不能宣称已从 carryNineRule 单独推出终结。M19bD0StrengthenedPullbackModel 的 monotone/symmetric/timeInvariant 是明确的加强公设，DivReturnsToCenterHyp 是经验假设，可被反模型否定；均不能回作无条件主定理。FiniteImage.exactImage 是有限像证书，读证书的判定程序不证明该证书对任意读数器存在。
4. **把同一式子直接当作假设与结论**：Lean 展开顶层 forall 后按表达式结构逐个比较，唯一命中 `Chan.Defs.Order.instDecidableOverlapsList?._proof_1`。源码 IntervalAlg:77 至 78 是空表的 `isFalse id`，产生否定 False 的辅助证明，不是业务定理。这个检查不能判定任意逻辑等价；上项的实质前提靠读陈述找到。**平凡存在唯一**：源码的 ExistsUnique、∃!、total_unique_of_fun 无业务命中，内核顶层 ExistsUnique 无命中；再读手写 ∃ 加 ∀ 和唯一性族。Limits/Liveness:52 的 CanonicalUniqueSpec 要局部规范塔并与每一合法规范塔切点一致，CanonicalTower.localCanonical_exists_unique 用确定性和长度下界；SegLandMain:556 的 deterministic 比较所有足够燃料，不是 f(x)=f(x)。坏规则能使规格前件假，silentRule 有唯一空塔，是对规则质量的反例，不是对默认实例证明充数。未核得全包任意定义展开或逻辑等价下的形式化“零”；也未把普通 rfl 包装引理算作业务唯一性定理。

**增加一轮可约简前提检查。** 在同一批 9344 个定理上把合取前提拆到最多六层，检查同一头常量下与目标可约简相等的子式。[46 次命中的全限定名、投影方向、核内前提和目标](logs/前提扫描类型.txt)中，6 个属 Defs：segmentOfPens 的四个生成项从成段证书取四个分量，prices? 的辅助项复用合法下标，另一个是空重叠表的 isFalse id。另 40 个全在 ChanTest，2 个取 QuadSeg 端点范围证明，38 个取测试帧的成核、范围和账本证明，都是构造证书的投影，不是新的业务结论。逐条读取结果见同一日志。对不同头但逻辑等价的假设仍不可据此断言为零；CarryCapBridge 属需读语义的案例。

**十六道逐门核对。** 编号以指定计划 §2.3 为准。后来的 [#2312 用户裁定](https://github.com/Newchanlun/NewChanlun/issues/2312#issuecomment-7164343103) 已把 7 至 10 从硬门改成报告；这四项不再是四个独立机械合入红灯。实际 runner 的第 5 步“shape”是 Lean 命令形状，非计划第 8 门。主干 push 或 PR 有快速路径，下面所说“运行”是改动受管文件触发重路径时的承担者，不等于这个 SHA 的托管作业每项执行过。

|门|脚本、作业与实况|
|:--|:--|
|1 钉选|已运行。runner/run.py 第2、3步检查清单 9 依赖、包对象及工具链，lean-toolchain 固定 v4.36.0。|
|2 零告警|已运行。lakefile.toml:5 至 8 固定选项；auditor/Auditor/Shape.lean 与 runner 第6步 lake build --wfail。|
|3 禁构造及公理|已运行。Shape、EnvGates 第5、7步，查私有和生成项并按来源豁免。不是对所有元程序的语义证明；当前未有 Final 主定理可守。|
|4 内核重放|CI 重路径 verification/ci/run_pr_gate.sh:269 至 280 调 run_lake_check.sh；手动 formal-math-paranoid，工作流无夜间 schedule。本地七步不含 lake check，目标 push cancelled。|
|5 语句比对|重路径同脚本:284 至 299 调 comparator.sh；有样板，ChanChallenge 只有空锚，comparator.sh:201 至 225 明定无正式对象。不能报业务挑战已比对。|
|6 声明锁、路径|已运行。precheck/precheck.py:20 至 48 的角色表；EnvGates.lean:32 至 105 序列化，runner 第7步比对。非作者是否真审不是哈希能检查的。|
|7 抽象测试|已降为非阻断审阅报告；目标树未见 run_gates.py --report 或对每个节点抽象替换的 CI。report_cases 语料不是执行器。|
|8 前提、唯一性、未用前提|同上，无常设全语义扫描。当前审计探针只取若干可判定信号，不是补建该门。|
|9 每节点见证、删前提反例|同上。ChanTest 参与构建；没有节点到可满足性与必要性见证的覆盖门。|
|10 减法、除法、默认值签注|同上；源码出现不自动判错，未定位逐处签注校验。|
|11 引文|独立 check_admit_identity.py 实跑绿，49 个准入文件、110 个语料文件。无每 PR 逐条比对引文的已审门，身份脚本也未见于该工作流；report_citations.py 属辅助。|
|12 蓝图与词表|未定位全节点、术语一一对应和状态生成作业。headers 检查 Lean 导入不是蓝图一致性门。|
|13 力度口径|部分。ForceSpec:25 至 29 四字段、无默认；第4步禁止 Defs 导入 Proxy。未见逐定理语义绑定四项或禁用默认实例的专门 CI。|
|14 动力学假设|部分。第7步查公理，第4步管依赖方向；Hypotheses 有命名 Prop、部分成对见证。未见逐假设五项、撤前提反例、等变及结论谓词闭包的完整作业。|
|15 模块及导入|已运行。Headers.lean 解析文件头；runner 第4步查方向及闭包、第7步检查暴露范围。|
|16 Audit 真实性|部分。Math 定理受内核和公理检查，fm60a 有数据及专用 check.py；未见对每个 Audit 条目执行全部五项的 CI。Literal 也不会因只是定义一个未证的 Prop 而判红。|

**七步实跑。** [脚本](scripts/gate.sh)、[原始运行日志](logs/gate.log)、[退出码](logs/gate-exit.txt)。独立检出、Orb 的独占 ext4 依赖副本、不共享可写缓存，base=head 均为目标提交，使用 proof 角色验证静态主干快照，不是模拟一次声明改动的权限批准。precheck 0.6 秒；fetch 1.3 秒（840 个受信文件，9 依赖，1519 棵 Git 树）；auditor 5.6 秒；headers 0.1 秒（127 文件）；shape 128.0 秒（33 组、5195 命令、122 派生目标、1762 外部缓存）；build 89.2 秒（127 模块）；env 5.7 秒（3564 锁行）。均 GREEN，退出 0。相同 SHA 的托管 [formal-math-main 47785629994](https://github.com/Newchanlun/NewChanlun/actions/runs/47785629994) 被取消，未执行步骤，不能引用后续提交的绿灯替代。

**曾审过什么。** [三份独审记录的原件位置与结论摘录](logs/历史独审范围.md)。 语义裁定 s7 的 PASS 绑的是文本提交 `07a8da1638`，NEW4 源码审绑定 39 个业务模块。 [#2451 非作者声明 PR 验收](https://github.com/Newchanlun/NewChanlun/pull/2451#issuecomment-7432201989) 是正式历史分片记录：head `06e305cdcf64fa42abc6e916f07ee5dea053743f`，base `7e155536fd7fa7199b099acdef62ee23beb9a21c`，main，稳定 patch-id `86c338f5b8086ea19578065c2c5d73a5e0556751`，锁 3424。合入 `525dc7f3eb`；#2455、#2457 分别是审计与证明 PR，均未改锁。12 月 7 日汇总附记也明确是“只交输入”。查了该票评论、map 决策、三张 PR 记录、s7 与 NEW4 的审查范围：**未定位对当前 3564 条和全节点蓝图的 §3.6、FM-10b 的 R1 至 R8 整体 PASS**。分片和本次事实审计都不代签它。

|#2451 后改锁 PR|合入|新增|删除|同名变值|合计锁行|
|:--|:--|--:|--:|--:|--:|
|2488|e309b4600e|0|0|2|3424|
|2512|56f70b38e3|8|0|0|3432|
|2518|69364358c2|35|6|48|3461|
|2522|3f3b46c4e0|31|0|5|3492|
|2528|9a3bba4637|68|0|0|3560|
|2537|e1fa810862|1|1|0|3560|
|2540|60c66f9c88|2|0|0|3562|
|2569|7e2a35d9e7|2|0|0|3564|

按 first-parent 读每一版 JSON 键集合和值，不是数文本行。旧版对本次最终版：新增 143、删除 3、同名变值 51，**197 个不同键有最终差异，净增 140**。逐次变化不能相加当去重数。见 [锁差分及结构族清单](logs/lock-changes.txt)。

## 乙　12 条口径并非同一种选择

**摘要。** 1、2、5、7、8 的研究候选已入库；保留主干、另列候选是有实物的处置。3 是结构体的契约选择，4 是选规则时不能违反的定理，二者不是缺一个读取器。6 只有部分选择已经实现。9 若把现行入口当作完整二类定义，会漏掉正文明说的一类情形。10 的两个开关不在正式信号管线上；11 没有十二段专项实例；12 已有两种九段规则，但不是扩展、反向跳空及长前枢都有备选。后四条不能只写「候选均已并列入库」。下文的“没有”是对本次检出的同对象、同用途候选，不包含名称相似的其他谓词。每条的精确全限定名、源文件行号及是否在锁中另见[按题号列出的声明索引](logs/12项声明.md)。正反见证均参建本提交七步闸门；本次未重新生成研究所用的行情或最短路径。

**1　连接段。** 受锁的 `firstPoint` 先按离开段收笔筛方向，再在两枢之间逐段找同向起笔；实际的 `divJudge` 比较整段连接窗，不读传入的连接下标，但读离开下标。Proofs 的 `firstPointWith` 可传七种方向读取器，`firstPointNoConnDir` 不设连接方向门，`c9` 对整窗净方向设门。`firstPointWith_main_eq` 证离开读收笔、连接读起笔的组合等于主干；`c9_implies_c8` 无条件，`c9_eq_c8` 要方向相合。同历史的 P33 和 P49 两个 `verified_t` 在真实判定上把起笔与收笔分别挡掉一次。它们也是换读法须重述真值的下游；镜像定理另要求对应的读取器等变。研究见证能区分函数，正文未给这些输入贴上对错标签。可并列。

**2　触边与确认。** `oscillationPoint` 读触边段起笔，两条 `isConfirmedOscillation…` 读后继起笔。Proofs 的 `oscillationPointWith`、`confirmedOscBuyWith`、`confirmedOscSellWith` 分别参数化，三个主干专化等式均在。正深度成功取塔、偶数触边块且有后继，`oscillation_open_blocks_confirmation_on_even` 证在线真则本次确认假；不是在线事件永远不能确认。18 段见证取到此情形；23 段见证保持在线读法，单改后继就能恢复确认。改触边为收笔则有 `oscillation_close_guarantees_confirmation`，筛选能力随之改变。不要求每个在线信号都被下一段确认时，现行与正文不冲突；不能同时承诺相反的确认性质。

**3　F2，M4 的明确边界。** `Chan.Defs.Signal.Decomposition.closingAtBase` 只约束深度零；`Chan.Defs.Signal.Decomposition.ofTowerStage?` 的成功结果用塔的 `closingDir?`。我另写并通过 Lean 例：给任意正深度现有分解及任意函数，可保持其余字段不变，替换收笔。第二层 `extra_f2Deep` 区分末子段的起笔和收笔。 `ofTowerStage_closingDir_eq`、`tower_open_close_iff_odd`、`tower_seam_alternates` 陈述都对塔或提取有要求；`frame_iff` 的反向构造只证同段表能成帧，没有证明所填高层收笔来自塔。没有三个不同结构体实现之间的无条件相等定理；不存在否定成功提取结果的正文反例。

|F2 处置|必须改变的契约|本次可复现的数量及对 M4 的影响|
|:--|:--|:--|
|保留直接构造，在声称塔性质的定理中写提取等式或所需接缝|已有结构与构造器不改。末段没有后继，不能靠接缝条件识别它的收笔。需要末段真实性时带提取等式。|现有锁变动 **0**；不改 `Chan/Defs/Alt/Basic.lean`，M0 至 M4 可依现行 `Seg` 做证明。可直接引用上述定理，而不是新建并列读法。|
|将来源变成分解内在要求|若要使任意正深度构造均有塔来源，改 `Decomposition` 的构造器和消去器、投影或证明字段，重接 `ofTowerStage?` 及直接构造帧的调用。增一个带证书子型而仍允许裸分解，可不改旧接口，但不能称旧接口已被收紧。|该名称族现有 **31** 键，锁内直接触及该族 **92** 键。M4 **不必改**，改的是信号层及其调用。换哪几个投影、增加哪些键取决于来源证书类型；没有候选补丁，不能把 92 写作锁差。|
|下沉为每个 `Seg` 的字段|改 `Seg.mk`、递归器、构造辅助 `Seg.ofBounds`、映射和镜像，四基底适配器赋底层收笔；`BlockRule.coarsen` 传块内**末子段的收笔**。经 `Stage.ascend`、`LevelTower.closingDir?`、`Decomposition.ofTowerStage?` 单源读取；保留两份独立可填字段不算下沉。|`Seg` 族现有 **31** 键，锁内直接触及该族 **420** 键；与分解族相交 **60**，并集 **452**。M4 **必须改**；就算有默认值，构造器的核内类型仍会变。实际新旧锁差和传递影响数未定。|

计数来自 [Lean 直接引用及锁内交集](logs/F2直接依赖.txt)：取两个名称前缀本身，及类型或定义体直接引用前缀的锁键，包括生成项，不计不透明定理证明体，也不是对未来哈希变化作预测。此前 #2518 对真实端价的改动是另一设计，不作本次下沉的数字。三案中只有第一案能在不猜未来接口的条件下给出确切锁差。

**4　规则能不能产生一类点。** 受锁规则 `sameLevelRule 0`、`sameLevelSearchLeadRule 0/1` 对任意子规则，在深度 1 的持证分解上都不产生一类点；`noCapRule` 在任意深度同样，但所证价格类型属于 Type。四条 `…firstPoint_false` 量化任意离开和连接读取器，不要求规范塔。换读取器不能救回事件。候选是已有规则实例而非新读法：`carryNineRule` 默认与 `cleanSplitRule` 有 33 段正例；没有这四个规则与可达规则的全域相等定理。若换规则，四条否定仍适用于原规则，不得移植到新规则；变的是下游一类点的可达域。

**5　创新极值比谁。** `MakesNewExtreme` 只比前一窗；`DivGeometry.passes` 用它与力度门。`ExtremeRefKind`、`makesNewExtremeWith`、`passesWith` 实现前窗、闭跨度、前窗加枢覆盖、从走势起点四种，两个 earlierOnly 等式对齐主干。无锚时 C1=C3 等只是充分条件。P25 的 `realTrendSeparation` 在真实趋势窗口上使 C1 真、C2 假；四档全通过也可收在核内。改默认会改这些窗口的通过值、下游极值到出核的蕴含前提；`037:20` 要求创新高低，未指定比较集。可并列，不能写成其中一种已被原文淘汰。

**6　内部反转。** 正式 `DivGeometry.confirmedCase?` 以末枢起点调 `consolWindowPair`，首次入枢窗恒空；仍可能由再离窗返回。Proofs 的 `InternalScopeMode`、`confirmedCaseWith` 参数化起点，zStart 特化等于主干，也等于只查再离窗；相邻枢有 B1/B4 的一致定理。前枢末点 B4 比末连接段，测试层另有真实的整段实现 `confirmedWholeEntry`、P25 的 `multiConnection`、`wholeEntryInternal`。重叠标签见证 `wit_b4_internal_vs_b1235_reverseThird`，入枢参照集翻转见 P21。**没有定位一般的标签优先次序参数及其对齐定理**。换默认会使现行的入窗恒空定理失去对象，并改变同一条延拓的标签。可冻结现行的有限语义；不能宣称三项选择均已有并列接口。

**7　区间套定位。** `NestedDivChain` 与 `StrictNestedDivChain` 不额外钉住每项右端。Proofs 的 `RightEndPolicy`、两个 With 与两个 Pinned 谓词均在；unconstrained 特化等式和三种钉法在主链条件下等价已证。钉住蕴含未钉，单层一致，`wit_n1_true_n23_false_early_end` 给两层反向不成立；擦除严格性定理不保证末端就是当下。若将两种用法直接换成钉住，现有早收链正例失效。留 Proofs 是已有实物；若定位 API 必须从 Defs 导入，可保留旧签名并新增锁条目。

**8　有界终结。** `BoundedTerminationSpec` 跨层共享新增底层样本数的界；未排除用 pending 限在某一层。Proofs 有 Uniform、PerLayer、AtDepth 三个规格；`t1_eq_main`、`t2_iff_forall_t3`、`t1_implies_t2` 给出了精确方向。指数时钟反例 T2 真、无 T1；另有任意层均待决而统一界 1 成立；单层活性与 T3 也不推出 T2。改成 T2 或 T3 后，原来排除统一界的定理不能排除新规格。现行作为强规格未被否定。补前提定理 `t3_of_liveness_and_cap_bridge` 不能冒充从九段规则独立推出；需要 Defs 公共入口才要改锁。

**9　二类点没有本级一类的入口。** `secondStrength?` 先查 `firstPoint … (cut-2)`，`isSecondBuy`、`isSecondSell` 都只取该 Option 是否有值。[本次 Lean 例](scripts/contract-tests.lean)已证一类为假必返回 none；另查得现行二类函数只量化 Type，而一类函数是宇宙多态。正文 `053:28` 明说小转大没有该级别第一类、第二类却是最佳，`072:42` 也区分两者；`101:22` 支持现行子情况而非唯一入口。未定位同用途的独立二类入口、接入参数、对齐定理或两个二类入口的分离见证。小转大研究中的 `sameFrameRetrospective` 是否定事后信息接入**一类**，不能补二类。回归 `w17a_core_vs_hull_buy/sell` 与 `w18_touch_zg_is_not_merged` 支持一类后回试分级；额外入口可保留旧分支，替换总谓词则要重核不发生的反例。**不自洽的是把现行冻结成全称定义，不是保留已有特例。**

**10　U-3 出核判端点还是极值。** 正式 `firstExit` 比离开段实际末价与核沿，`firstPoint` 调它；`thirdGeometry` 经 `Center.thirdAt` 调几何和时序、另验起价，没调独立的 `BreakoutRetest`。后者确有 allowGapLeave、useExitEndpoint 两开关，且在锁里；`w16_breakout_retest_switches` 分开模板的运行结果。已有 `window_exit_implies_firstExit_of_extreme_at_end` 等充分条件和端价仍在核内的反例；没找到两条正式信号以同一参量切换并与现行逐点相等的定理。改主线会改变一买及三卖能否成立，不能以模板回归替它验收。可保留现行，不可把模板称为已接通的平行信号。

**11　十二段例的单层让位。** `IsCanonical` 别名为 `IsLocalCanonical`，现行确认是逐层局部占优；`IsGlobalCanonical` 与带法则版 `IsGlobalCanonicalBy` 是只比较切点的重组视图，没有在线确认。偏好已参数化，但不是指定的十二段让位规则；未定位 B-1 专项、该例的正式偏好实例、与现行相等定理或分离见证。`witness_over_nine_restart` 等其他十二段长度的输入不能顶替。局部规范的 `sameCuts_of_localCanonical`、`run_of_localCanonical` 不能移植为全局让位后的确认唯一性。可以明确不启用；若写为已有并列候选则缺实物。

**12　九段是否记一块。** 普通九段有两个受锁规则：`carryNineRule` 与 `cleanSplitRule`。后者仅在三个三段组均成核时三分。`cleanSplit_eq_carry_of_not_cleanNine`、`cleanSplit_eq_carry_tower_iff` 给出一致条件，`witness_shortest_l0_diff9`、`witness_shortest_l1_diff13` 给分离。上层成核不等于已闭成一块。扩展触发、反向跳空及途径二能否用超过九段的前枢另说：现行 `earlyTimingPullback` 的有限搜索不自动排除跳空；有 `w11d_gap_pullback_upgrades`；`carryNine_ordinary_unconfirmed`、`carryNine_beforeCap_unconfirmed` 只证现行确认函数。未定位扩展升级的新上层表示或上述两项全部参数化、全域一致的实现；regroup/drop 两个对照只在研究稿。放宽前枢或禁止跳空必须重新核对升级、确认和两规则等价域，不能把普通九段双规则的结论套给它们。

## 丙　哪些是冻结前的决定，哪些是冻结后的证明

**摘要。** 第一，与正文或见证冲突的结论、影响下游却未选定的签名，须在冻结说明里当场处理。第二，票面要求的蓝图、对应关系、真实反例和非作者独审，是本次交付，不是以后补证明就自动成立。第三，定清了输入、结论、前提和模块的证明义务，可以未证进入证明期；不能提前套用总计划 §5.3 的节点完成称号。以下判断供主控划定冻结范围，不替其裁定候选或签署封闸。

### 丙1　冻结前必须能说清的对象

* **二类点的覆盖域。** 乙9 已有正文与内核两面的反证。以版本四为受锁子入口，与宣称它覆盖所有二类，是不同的结论。要冻结完整规格，就要交代无本级一类时由哪个不同入口表达。不能用小转大的一类点读法代替。
* **模型、证明和观察。** T1 是规格而非九段定理；指定层的活性不能推出各层同一时限完成。若要列为 Challenge，现在就须给对前提和量词。无阻尼模型越沿不等于离散样本落核，单次几何离开不等于完整系统安全。乙3 的三案牵动不同模块，不改 M4 可明写采用当前来源条件；乙6、10、11、12 可明确部分待选或暂不启用，不能登记成全面实现。
* **逐节点及逐组的证据。** 甲2 列出没有双目录证据的组、正式排除项及理由；要求机检反例的不能以手填真值、命题定义、单臂回归或“目标已分离”顶替。全局蓝图须能查节点所依赖的声明、未证规格、正反见证、锁边界，并有业务 Challenge 清单承接独审。历史异构审的真实范围与后来锁变动见甲3。缺这些时，可以说明哪部分可作证明基线，不能称第 2、3 条已封闸。
* **文字超出类型的承诺。** 台账如作规范引用，应先限定 B-3 的比较模式、B-19 的分解来源和 B-20 的嵌套形式，见丙4。存在 GlobalPrefLaws 不代表每个调用已交证书。修正文档、限定范围，与决定改变结构是三件不同的事。

### 丙2　冻结输入第二类逐项归位

|冻结汇总中的问题|本提交实际状态与是否可进证明期|
|:--|:--|
|1 divJudge 三契约与镜像见证|Divergence:240、255、264 定义的是 Prop；内核按三名检查定理类型，未见直接引用三契约的证明。仓外的因果与下标证明、读取器的镜像定理、单塔真实力度正例都不等于成对正深度真实判定镜像。可冻结规格；镜像结论、见证未交。|
|2 M6 两份规范的差异|RevisionCount.measure 与 PendingCandidates 是载体，不是局部与全局差额的实例。局部确认、全局仅重组定清，可列 FM-21 证明义务；不能声称任意偏好的差异已穷尽。|
|3 途径二策略矩阵及重组|两个 unconfirmed 定理不证任意策略延迟下界。矩阵与重组见证可后做；若调整跳空或前枢上限，先决定改哪一个接口、例子属于哪档。|
|4 活性和终结|#2568 指定层定理有 StepsMonotone 与 CarryCapBridge，不是旧的无桥命题。可用 T1/T2/T3 的条件关系；统一或逐层结论留后。|
|5 基底段数、区间及与分型直连逐段等同|归 M10/M14。无分型而有单向走势时不能不加条件地宣称两基底同长。规范形长度、首尾边界与跨度取法需写进节点；一般证明可后做。|
|6 无包含、完整输出对偶、rangeStep 严格化|规范化的开头策略已明示；翻转策略的对偶或原输入无包含不等于任意输出无包含、两个调用者全输入不变。可作为带比较域的证明义务。|
|7 笔与线段|四项修改的全输入端到端等价、一般时间反演及单端条件不能用有限例或价格序对偶替代。不同于旧索引，#2571 已把 2n²+1 预算、折栈及状态不变量、带前提唯一性入 Chan/Proofs/PenInvariants*；#2573 已否定两条 R-7 字面命题。可带剩余证明前进，不重开无条件唯一性。|
|8 越沿与离散落核|无阻尼显式 a+M、插值触核关系据收口报告为纸证，带阻尼未证。逃逸需作用半径，离散落核需步长和核宽。可研究有条件结论，不得声称任意离散行情回到核内。|
|9 M15、M17 外缘对照及 L13|离枢阈值与背驰确认不是同一接口，未定位所要求的两套审计对照。有限作用范围与一致正下界互斥是 Well 注释而非已证门，L_break、L_avg 未定位入库读法。若宣称已有严格修复，阻断该项；明列研究候选则可后做。|
|10 FM-42|比较 W9a、W9b 及翻转实例，须在同一候选和参数域验平移、正仿射、镜像、判弱到有限步越沿。当前四参数、无默认可作基线；净推力与强弱刻画、是否需要扩接口属后续工作。|
|11 FM-52|模型 A 的有限期限临界预算、B 的全初值稳定域、观测力度到未来资源的可独立违反桥梁都是设计或证明义务。双组延迟启动只覆盖所造模型。冻结范围限于研究接口时可带入，不能把桥当作普适结论。|
|12 代理层及同帧两窗|ZeroAxisBoundData 的界是 DIF 不是 DEA；DEA 需复合卷积核。w13_combined 用两帧，不是同帧两窗；仓外 u2_both_windows_no_fallback 不是此提交的入库证明。标清代理与比较窗即可继续。|
|13 第三段卖点几何|DivergenceCloseout:200 的 weakSafety_exit_in_third_leg 以配准后对象为输入；不证明交易系统能选出买入后的首个同级枢。已有几何结论，选择与配准可后证。|
|14 L14 面积|DivergenceCloseout:84 的 maSignedArea_eq_endpointDiff 已有 1 ≤ s、s ≤ e；Closeout2322Regressions:1939 的 reversed_interval_endpoint_counterexample 已入库。不是仍待入库的证明；若蓝图包括倒窗，先改陈述。|
|15 三卖离开与一买结构出核|全域相等未证；窗口极值与端价相合时有单向定理，限制见乙10。可后证对齐域，不得冻结无条件等价。|
|16 方向见证|#2576 已入 89 条定理与见证，包括塔奇偶与接缝；#2578 已登记。C8/C9 在严格共端且同历史上的分离、56 段例同历史重建、深度至少 2 与逐规则最短性，仍未核。特定输入的差异不依赖这些穷举。|

### 丙3　冻结输入第三类逐项归位

|事项|判断|
|:--|:--|
|1 三声明包的分流|#2563 已入回归与收口证明；#2574 已将 41 项分离见证登记到 13 组。真歧义是否有双臂、是否在 Audit/Separation，仍要逐项辨明。要满足票面第 2 条，此差额不能改名为以后补证明。|
|2 两个参考字段|35/35 去格式同步不等于正文语义一致，逐字仅 19/35；36 个目标名有 13 个没有同名模块文件，33 组含 #2323。全局蓝图如用这些字段定位，先给出实际映射；文字格式统一可后做。|
|3 等价与最短性|三包 46、23、31 对，共 100 对，属“对撞报告判为等价，未经 Lean 证明”；保留比较域或投影限定。37、15、43 对分离的最短性未核。已有裁定不补全部等价证明，不必重做，但不能改称内核等价或最短。|
|4 盲写过程|按各票结论记录隔离和修订实际如何发生，不能写物理隔离、封存后零改稿。无需重走历史流程，它也不能替代对新锁的独审。|
|5 纸证和回归对应|#2320 裁定第 6 节引理 1 至 5、A 至 C 应区分纸证、有限断言与一般证明。途径一例不能证明途径二，现行回归不是历史每项原样再验。可入证明计划；若作为第 2 条机检反例，须先有确切对应。|
|6 笔边界与行情发生率|R-1、R-2 真实发生率未测；R-8 保留原数据断言，未按星号表重构同输入。边界现象已登记，频率属经验工作，不妨碍冻结数学定义。|
|7 同行问答与引文|17 个课行的 21 处仅作二级旁证；075:105 是两个字面包含声明各自唯一指定引文。门11验材料身份，不验逐句。可在字面探索中保留二级材料，不能当作决定读法的一级正文。|
|8 锁域|EnvGates.lean:32 至 35 明列 Defs、Hypotheses、Audit.Literal、ChanChallenge。ChanDyn、Chan.Proxy、Chan.Proofs、ChanTest、Audit.Math/Separation 能构建不等于其自身声明入锁。|
|9 判例证据|#2555 三例是构造数据；#2556 不是同一行情经现行规则生出的规范塔。均线两吻间差不变号、裸价与指定层成段、跨层同跨度的具体塔、第 27 课面积与第 61 课原图未重建。可作后续实例，不得称为原图复算。|
|10 审计覆盖|#2320 的 12 个直接改动声明与所有旧依赖的逐一审计、#2322 的 W9 外部候选、W29 首步与排斥势、W35b 单维跳变均不能由合写回归代替。前者关系当前封闸范围；后者可作后续见证。#2337 涉 018:36 的准入补录属后续 #2583，不反推本次提交已准入。|

### 丙4　独立抽查得到的文字与指针差额

1. **文档串比类型强，Lean 已核。** Path/History:90 至 99 将 Chan.Defs.Path.RevisionCount 说明为零修订时没有最深层，裸结构体可构造 rewritten=0、deepest=some 1；约定适用于 measure 的输出。Level/Canonical:72 至 92 的 IsGlobalCanonical 注释说调用者按 GlobalPrefLaws 提供偏好，签名却只接关系，甚至能传恒真，所得谓词对任何塔都不成立；显式强制法则的是 IsGlobalCanonicalBy。两个反例及 F2、二类入口、B-16 的五条 [Lean 检查](scripts/contract-tests.lean) 同一轮[退出 0](logs/contract-tests.log)。不要把“调用约定”解释为“类型保证”。
2. **台账与当前读法。** HISTORY:7 与 YAML 的 B-3（组首 142）说力度取“不大于”，而 ForceSpec:110 的 forceWeaker 有 strict 与 nonStrict；B-19（组首 1262，HISTORY:23）首句说规范分解唯一给窗，Divergence:110 的 trendWindowOfDecomp? 却接受所给分解，不要求规范塔来源；B-20（组首 1306，HISTORY:24）首句说连续降至零且严格收缩，Divergence:466、481 的两档并非如此，后文部分限定反而正确。不能按这三句录成全局结论。B-10 已写第 101 课版本四，恰好说明现有声明可作为子情形保留。
3. **哪些指针真坏。** 全量比对 YAML 的 129 个 literal_lean_defs，零悬空。36 个 Chan.* 目标名中有 13 个无同名文件，详见[清单](logs/ledger-inspection.txt)；集合目录、历史名、拟建模块应分开，不能称 13 个不存在的 Lean 声明。另对 YAML、HISTORY、Defs、Hypotheses、Audit/Literal 的全限定文本做[字符串抽取](logs/全限定名引用.txt)。其中 Chan.Hypotheses.DivReturnsToCenterStmt 在 B-17 是被新假设替代的历史名，InternalScopeMode.prevStop 是枚举构造器，均不报作现行声明悬空。乙表中的候选与见证均有具体位置；未对每个短名与散文引用做全库逐字语义核验。
4. **未核实边界。** 本次未证明任意逻辑等价均能被自动识别，未重走历史盲写、行情回放或所有最短性证明；未为尚未选定的 F2 结构伪造精确锁差。目标 SHA 的托管作业未运行七步；可用证据是同 SHA 的本地独立七步。未定位整包封闸签字，不等价于任何未公开记录都不存在。

### 复算入口

固定提交的[源码浏览入口](https://github.com/Newchanlun/NewChanlun/tree/2a84466a7c39fa2648c9824e885c6e912e8103cd/formal_math)在此，报告中的行号不指向可变主干。在同一台机空工作目录中执行 bash scripts/checkout.sh、bash scripts/gate.sh 复建同一受信快照；bash scripts/probe.sh、bash scripts/run-extra.sh、bash scripts/run-premises-types.sh 复现内核索引、五项合同检查与含合取投影的扫描。python3 scripts/inventory.py、scripts/ledger.py、scripts/complements.py、scripts/choices.py、scripts/bindings.py、scripts/references.py 生成分类、声明索引及引用。最后 bash scripts/clean-audit.sh 只清除此审计的独立检出及专用卷。在保留的 setup-gate.log 中，对完全相同的 tar 扩展属性提示作了计数归并，七步的 gate.log 保留原始逐行输出。
