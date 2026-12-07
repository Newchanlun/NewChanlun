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
