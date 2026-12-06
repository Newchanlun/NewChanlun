# 票 #2493 双轨替换独立审计

## 一、总评

**可采用数学与测量结果，不支持据此把全局改净向作为修复背驰帧的必要条件，或直接改 #2320 裁定一。** 两个方案在同一历史前提下都已证出指定层段表可构帧。仅为解决这项冲突时，保留起笔、分开价格方向有更窄的语义影响；如果要改教义外缘和第三类回试的方向，须把这两个消费者作为独立裁定对象。

可用：63 文件基准、核心定理及其量词、62 个编译报错声明、语句锁差分、给定抽样的原始计数和真实行情切点。须限定：成帧不保证采用规范账本；真实共端必须由底层给出；外缘和分类比例有指定窗的分母；O5、O5B3 的双轨反例用到退化段。不能用：由弱帧存在推出有效背驰信号、由 70.223% 推出误判率、或由 98.66% 旧锁不动推出行为几乎不变。

## 二、R1 至 R9 逐项

### R1　支持（限清单内文件）

直接从固定 Git 对象取出 63 份内容逐字节比较，作者的基准源码及工具链、锁文件均相同；这不是对整棵 formal_math 的 955 个文件的比较。试验副本只改 4 份定义。新建空编译目录，仅链接指定缓存，以 Lean 4.36.0 和 warningAsError 重编 8 个研究模块。另跑公理枚举器：8 个研究模块加 4 个修改模块，按来源模块枚举每个 thmInfo，公开 713 条、私有 690 条，共 1,403 条，传递公理仅 propext、Quot.sound、Classical.choice。13 份代码（含审计器）去注后的禁词扫描零命中。见 logs/inputs.log、logs/research.log、logs/axioms.log。这不是对所有导入库逐声明做卫生扫描。

### R2　支持但须加限定

trial/Chan/Defs/Alt/Basic.lean 中 Seg 依次为 dir、range、source、entry、exit、entryInside、exitInside、directed。两份区间证书分别为 lo ≤ entry ≤ hi、lo ≤ exit ≤ hi；最后一份按上取 entry ≤ exit、按下取 exit ≤ entry，都允许相等。Base/Segment 的 toSeg 取首笔起分型极值、末笔止分型极值。parseSegments.go 只在输入方向和期望方向相等时透传，否则翻向并以凸包两端代价。本审进一步证明这条回退对公开入口不可达：research/AuditParse.lean 的 parse_records_exact 对任意配置、任意笔表、任意起点，证明 parseSegments.items 恰等于 segmentTrace.map Segment.toSeg。理由是确认破坏先排除下一首笔同向，递归恰好消费整块；开放末段不再递归。故从该入口转来的第 0 层确实保留源线段的两价，作者所谓“极端退化时回退”只适用于孤立的 go，不是该入口的可达反例。源索引与给定行情历史的同一性仍须另证。见 logs/parse-exact.log。

Level/Rule 的粗化保留整块范围和来源凸包，首 entry 与末 exit 原样上载。F1 严格升取上、严格降取下、相等取首段方向；F2 同样比较但平端取 none；F0 用 ≤ 固定平端向上。PartADesign:70 至 125 的保序嵌入、对偶交换和 F0 平端镜像反例已重编。F0 的保序性由序嵌入反映 ≤ 直接推出，文件没有单列该定理。包装与扩展结构逐字段互逆。30 段见证中，首向段表接受规范切点 [0,4]，净向段表不接受，却接受 [0,7]；首向在终点 7 的 rank 为 none，故不能配这个账本。BTC 上也有切点分叉。这排除了把两套计算的段表、切点混用，不排除保留一套塔和起笔语义、只改变价格证书的设计。乙方案签名代价是静态引用计数，不是任何实现都必改的下界。

### R3　支持

证明文件在研究目录，核心对象不是影子定义。PartB2InterfaceLaws 导入重编的 Chan.Proofs.CanonicalTowerBase；PartB2CanonicalTower 从它和研究版接口律取证；PartB2History 又导入研究版存在性。三条规则、Seg、coarsen、InterfaceLaws、LocalCanonicalDecomp、CanonicalUniqueSpec 都落在本次 trial 的 Chan 命名空间。五个 Law 包装确实另有研究命名空间，但五段定义正文与主干逐字相同。原样比较整个文件则不同：接口证明多了 2 个辅助定理并修了证明；存在性改了折线见证 prices 的构造；历史模块 7 个塔和 8 个定理显写的策略名改了。逐段源码差异及声明头在 evidence/source-* 和 logs/structures.log。另在原 Chan.Proofs 命名空间只换需要修的前置，三个证明模块均独立编过（logs/probes.log）。不能据此说保留失败现场的 trial 不经修改便能编这三个模块。

1. DeterministicRule 是任意层、任意段列、任意过去切点和起点，在合法块尾非空时恰有一个占优尾；MinThree 是 rank 返回某个分数即 i+3≤j。两者都不要求交替，不保证每次都有候选。
2. 接口 15 格是三种规则各自的边界、成核、保序、镜像、已确认前缀稳定，对一般段列成立。九段参数任意；无上限及其委托限 Type 0；一般同级别子规则逐格要有对应性质，深度 0 不调用子规则。确定性与三段下界的提升同理，各要对应前件。
3. 存在唯一的是给定规则、方向策略和同一有限交替基底 AltSeq 后的局部规范塔，不要求底层共端。一般正深度同级别子规则须有确定性与三段下界；零深度不用前件。五个 closed_unique 实例覆盖九段、无上限、同级委托两种以及同级零深度。规格本身仍以 InterfaceLaws 为前件；这些具体实例已消去前件。唯一并不意味着塔非空、不同政策切点相同或固定提取器会得到同一个段列。相对固定主干未发现偷减量词或新增这些前件；段类型及政策含义已变，这不是旧新两套输出相等的定理。

### R4　支持但须加限定

PartB1DivFrame:326、339 的全层端价结论只要 stages? 实现成功，适用于任意规则及已实现各层含顶层，绑定的是基底段表中记录的 entry、exit。要绑定历史 h，:363、735 另要求 HistoryBoundContig：来源跨度两两按时序、相邻跨度不漏一个原始点，每段在历史内、闭跨度极值等于 range、真实首尾价格各等于记录的端价。这是新的基底充分条件，原 DivFrame.observed 已要求同表与同历史的价格和极值、chronological 已要求次序，但不要求相邻段之间无遗漏。若漏点中有越界极值，合并后的历史极值不能从两个子段凸包得到。

复核此前 AuditFrame.frame_iff 与本轮 :40 的同一充要式：固定段表能装帧，当且仅当时序成立且每段有与指定历史端点及极值相符的有向证书。双轨给出方向相容证书，无间断绑定使该充要条件在粗化下传递。充分性构造明确取 marks=[0]、completed=[]、centers=[]、opened=none，closingDir? 返回当层 Seg.dir；:735 只保证 f.stage.steps=st.items，不保证 f.stage.marks=marks、收笔函数等于塔的收笔函数或含实际完成块。故可以说逆向端价障碍消失，不能说已构出规范切点、非空账本和背驰信号的完整连接。A6（33 段）、A7（36 段）、D4（5 段）及 BTC 的逐层存在定理独立重编通过。BTC 有 126 条样本段，hBTC 是按每段 [entry,lo,hi,exit] 构造的 504 点历史，不是原始逐分钟成交时序。

### R5　支持但须加限定

PartB3ShapeAndNucleation:189、211 均写有 htj : TrueJoined base.items，以及 stages? 成功。其结论分别是全部已实现层（含顶层）相邻真实 exit=entry，以及存在同一串缝价 p，使每段的两个缝价都落在其凸包内，并按该段方向弱单调。无须选块、删块或另加奇偶条件；不是任意基底都具备真实共端，也不是从仅有基底 SeamMonotone 推出结论。BTC 基底 125 个相邻边界有 13 个不共端，已在 logs/market-source.log 复核；它不是这条全称蕴含的正例。凸包共端是另一种 Joined，四段 [0,3,1,2,0] 切 3+1，两侧凸包端是 3 与 2，不相等；底层凸包共端加每块 HullAtEndsDual 仍充分。

:372 的充要式是相邻两块按首 entry、末 exit 及平端首向算出的方向互异；:392 在输入真实共端且各块非平端时等价于相邻切点价构成严格峰谷。规范实塔反例：10 段切 [0,3,10]，3+7 全奇，第二块首向下但 4 到 6，净向结果上、上；8 段切 [0,4,7]，首块偶长且 6 到 0，结果下、上。旧奇偶式两个方向均失效。

:597 至 855 在相同区间序列 SameRanges 下证 seedBounds、CanSeedCenter、extRun、window? 的存在与核、firstSeedFrom、nineAt、blockExtWithin 相等，不是整个 Center 对象相等。相同基底投影与相同 L0 切点给出相同 L1 凸包，故各起点成核一致。100,000 条默认九段同为 100,000，无上限同为 45,972。这个推论不把 L1 的所有切点、所有层的成核率或外缘包括进来。

**方向去向。** 下列消费处是固定主干实际调用，不是由名称推测。双轨在高层读到净向，平端读块首段的当层方向，不一定是原始起笔。

|消费者|对双轨的具体影响|
|:--|:--|
|Center.zSegs、zZone；Level.expandsWith、classifyTrend；DivGeometry.trendSide|前者按 s.dir=z.a.dir 筛覆盖段；后三者读被改变的外缘。数核和成核不是这条路径。|
|Center.thirdBuyEvent、thirdSellEvent、thirdShapeAt、thirdAt、departureIndex?、destroyed；CarryNine.firstBreakOrExpand?、firstOnlineBreakOrExpand?，及两条块规则的相关分支|回试读净向，扫描器用 back.dir.flip 定离开侧；正式几何不等式仍读区间。切分可随之改变；切点变化会改变下一层输入。|
|TrendFormingProspect；Signal/Points:51、75、137、197、214、218|顺向推进、三类点离开和回试、连接段、二类点的反弹回试、震荡及后续确认，凡直接取 .dir 均改为净向。firstPoint 的 closingDir? 则仍是外供收笔；塔自己的 closingDir? 在上层由原始切点左边的基底段导出，不能拿净向代替。|
|DirectedEndpoints、DivFrame.observed；DivGeometry.leaveAt、consolWindowPair、confirmedCase? 与小转大相关判断|证书方向须与物理首末价相容；observed 核对历史，不用净向替换历史。离开、入枢、反向触核等显式 .dir 改读净向，原价推进、收笔和力度是分开的输入。空账本帧不给出这些信号的实测频率。|
|ForceWindow.ofDecomp?、ImpulseLeg.followedBy、Seg.zigStart/zigEnd|分别比较两段同向、相邻腿异向、按方向选凸包端，不都读真实端价。结构力度的腿若确实取自底层，不能把高层改向当成该输入已改变。|

### R6　支持但须加限定

**失败声明逐名对上；语句锁逐名、逐值对上。** 固定版 59/59 通过，基准锁 3,424/3,424 一致。只替换 Basic、Rule 冷编是 47 过、2 败、10 阻塞。四个定义文件全部换上后冷编是 52 过、3 败、4 阻塞。逐个修前置，不改被测模块，再显露下游错误；Fm10bPerfect 解阻后原样通过。“49 个不改即过”指整个过程最终有 49 个原样可过（52 减 4 个已改定义，再加解阻的 Perfect）；不应理解为头一遍有 49 个未改模块直接绿。复现、去重和逐项配对见 logs/two.log、logs/trial.log、logs/probes.log、logs/failures.txt、logs/failure-comparison.txt。

|失败模块|按声明去重的编译器诊断|
|:--|:--|
|Base.Segment，2|Segment.toSeg、alternateRanges|
|Level.CarryNine，1|nineAt|
|Proofs.InterfaceLaws，8|nineAt_prefix、coarsen_mapEmb、nineAt_mapEmb、seg_mapEmb_inj、coarsen_dual、nineAt_dual、dualSeg_inj、firstBreakOrExpand?_dual|
|Proofs.Fm10bExpandBranch，11|mkSegI、ceS0_hit、not_prop1_A、not_prop1_B、not_prop1_B_on_alt、not_prop3_zigzag_S0、not_prop3_zigzag_A、not_prop3_B、not_prop7_S0、not_prop7_A、not_prop7_B|
|Proofs.CanonicalTowerExistence，5|prices、bPos_ends_nonempty_carry、bPos_ends_nonempty_nocap、carry_live、nocap_live|
|Proofs.CanonicalTowerHistory，15|tS1C、tS1N、tC22、tN28、tPosC、tPosN、tPosS、recovered_S1C、recovered_S1N、recovered_C22、recovered_N28、pos_checks_carry、pos_checks_nocap、pos_checks_sameLevel、localCanonical_not_iff_legacy|
|ChanTest.Fm10bChoiceCases，14|seg、B4Witness、badEntryD、missingStart、missingRecent、inertD、missingEvent、baseD、missingDepth、insideD、seam_not_necessary、gapD、gapExemption、S4_actual_A1_F1_counter|
|ChanTest.Fm10bParity，6|CutRow、coarsenExists、CutRow.dir_first、counterRow、singletonCoarse、singletonEnds|

合计 62，跨两个替换阶段，并含前置失败引发的级联；不是 62 条命题为假。parseSegments 是语义上要改，不在 62 内。O1、O5、O5B3 在原样编译没有独立报错，也不在 62 内。作者列出的受影响事项比这 62 条多；“4 条失真”不可作为 62 的互斥分类。

**锁。** 33 个受锁模块，旧锁 3,424，新锁 3,477，不变 3,378、改 40、删 6、增 59。使用固定提交的 EnvGates 源码和本审重编对象；logs/lock-trial.json 与送审 JSON 完全一致。按作者将公开构造器、字段和显名辅助定义也纳入“人工声明”的口径，去除公共前缀 Chan.Defs 后如下：

|操作|完整名单（同一命名空间合并书写）|
|:--|:--|
|改 10|Alt.Seg.mk、Alt.Seg.mapEmb、Alt.dualSeg、Alt.dualAltSeq、Base.Segment.toSeg、Base.parseSegments、Level.CoarseDirPolicy、Level.CoarseDirPolicy.dirOf、Level.BlockRule.coarsen、Level.nineAt|
|删 1|Level.CoarseDirPolicy.firstSegment|
|增 7|Alt.Seg.entry、Alt.Seg.exit、Alt.Seg.entryInside、Alt.Seg.exitInside、Alt.Seg.directed、Base.parseSegments.go、Level.CoarseDirPolicy.dualTrack|

5 个受锁模块为 Alt.Basic、Base.Segment、Level.Rule、Level.CarryNine、Center.Center。最后一个仅记自动生成的 dualSeg.eq_1。按该口径，自动条目改 **30**、删 5、增 52；作者 §2.3 的“其余 29 条变动”是算术错。源码中 alternateRanges 的递归实现也改了，锁报在其递归辅助条目，不在上述 10 个名字里。锁未变只说明该锁的编码未变，不能据此说消费者行为未变。

**四条失真的命题及替代。** 原件为固定版 ChanTest/Fm10bParity:103、133、280、285。直接服务 #2296 语义裁定第 4 项；O5B3 又把该项的形状前件接到裁定第 2 项正式首个第三类事件与固定首对控制读法的 B3。此处 B3 是定理名，不是台账编号 B-3。参见 evidence/2296-semantic.md:153 至 195，以及 B-9（凸包与形状）、B-1、B-11（正式第三类读法）的记录。

|原命题|双轨反例|可用的替代|
|:--|:--|:--|
|dir_first：每块 upper.dir=first.dir|D4：[1,3,2,3,0,1] 前四段，首段上、块从 1 到 0，净向下。|用首 entry、末 exit 的严格比较，平端取首向，见 coarsen_dualTrack_endpoints。|
|O1：底层交替时，Alternating upper ↔ OddNonfinal|R5 的 3+7 和 4+3 两个规范塔分别反驳两方向。|alternating_dualTrack_iff；真实共端且非平端时可改用严格峰谷。|
|O5：底层交替、凸包共端、非末块全奇、HullAtEnds，推出上层交替且凸包共端。|下面的七段反例满足全部四个前提，上层仍有相邻同向。共端半句仍真。|把奇偶前件换成相邻块净向互异，配 O4Sufficient_dualTrack；前件中的底层交替不再是这条推导所需。|
|O5B3：在 O5 同样四个前提下，对所有 z、d、k，固定首对控制读法 = z.thirdAt。|同一七段反例，取前 3 个上层段成核、方向上、k=3，左假右真。不是仅因旧证明失效便宣称命题为假。|以上一行的新前件得到上层交替和共端，再用既有 CenterChoice.B3。固定首对读法仍只作对照。|

为免把反例用错，在 research/AuditParity.lean 独立构了 **O5、O5B3 的同一见证**。基底七段按“起价到止价、方向”依序为 1 到 0 下、0 到 1 上、1 到 1 下、1 到 2 上、2 到 2 下、2 到 3 上、3 到 2 下；切点 [0,1,2,5,6,7]。第三块虽 3 段且凸包真在两端，净向上、首向下。上层为下、上、上、上、下；前枢核心 [1,1]，固定首对选下标 2，但正式首个合法几何事件在 3。logs/parity-witness.log 内核核过全部前件及两个反结论，公理不含占位。该见证用到允许的平价基底段，只反驳原声明的全称域；并且这个限定可以证明，而不只是没搜到：research/AuditStrictParity.lean 在双轨粗化上重证，若每个块的首个下级段都有严格正的区间宽度，则在原 HullAtEnds 前提下，O5 与 O5B3 原结论均成立。因为凸包包含首段，若上层方向与首段相反而 zigStart 相等，首段低高必相等，与正宽度矛盾。日志见 logs/strict-parity.log。不可拿 R5 的 10 段例冒充满足 HullAtEnds 的反例。

### R7　支持但须加限定

自己编译作者计数器；4 条 mt19937_64 流各取 25,000 条，首种子 2026120504，各流偏移见 measure_dual.cpp:636 起。每条 60 段、严格交替共端、整数价 0 至 15。以下默认分母是 100,000 **条输入**，不是交易次数或市场频率。原始数据在 logs/batch.log 与 logs/market.log。本审在相同随机流另把尾标志与尾坐标分开，见 scripts/metric-semantics.py、logs/metric-semantics.log。

|测的量|默认九段分子|无上限分子|
|:--|--:|--:|
|任一合法 L1 窗的教义外缘不同|70,223|27,030|
|有效两枢或贪心完成窗的走势分类不同|43|17|
|任一窗向上或向下的离开位置不同|137|143|
|任一窗的 destroyed 布尔量不同|132|140|
|在线返回值不同（不要求第三类，含扩展标志）|84|98|
|只比较在线块尾坐标或有无，不比较扩展标志|75|83|
|离开位置不同或在线返回值不同|139|143|
|destroyed 不同或在线块尾坐标不同|134|140|
|L1 规范切点不同|31|83|
|各层均无严格逆向块，首向与双轨|21,024 与 100,000|39,435 与 100,000|

70.223% 指一条输入里只要一窗不同就计一票。若逐窗计，默认九段是 362,168/1,573,731（23.0133%）；若只看贪心窗则是 19,543/100,000。分类的 43 条里，贪心完成窗只有 5 条，不是 43 个既定生产完成块被改判。在线的 84 条中有 9 条只改扩展标志。0.139% 原始计数成立，若把「第三类破坏与在线块尾」逐字理解为 destroyed 或坐标变化，则为 **0.134%**。专门核对 L1 切点后，31 条全部在该层有差，未见只在更高层分叉者。100% 是无逆向判据配合本批输入的历史绑定及 R4 弱帧充要式，并非逐条构造带规范账本的信号帧。

行情从固定提交的 BTC 一分钟夹具重新提取：21,360 根、1,139 笔、126 条已确认段，对 entry、exit、lo、hi 共同做保序秩映射，逐字节对上作者数据。默认九段 L0 完成 15 块、覆盖 119/126 段，5 个严格逆向、0 个平端。L1 原始段坐标从 [0,79,103] 变为 [0,87]；22 个合法 L1 窗有 15 个外缘不同；两枢分类见差，贪心分类未见差。BTC 两个在线返回值比较均未变，不能从切点变了推断这个窗口的在线读数也变了。

**020:52 正文逐字如下。** 固定树正本第 20 课第 52 行，位于第 94 行正文界前，行首与行内均无编者注。

> 对于第一种有a1=b1,b2=c2；对第二种有a2=b2,b1=c1。但无论是哪种情况，中枢的公式都可以简化为[max（a2,c2），min（a1,c1）]。显然，A、C段，其方向与中枢形成的方向是一致的，由此可见，在中枢的形成与延伸中，由与中枢形成方向一致的次级别走势类型的区间重叠确定。例如，回升形成的中枢，由向上的次级别走势类型的区间重叠确定，反之依然。为方便起见，以后都把这些与中枢方向一致的次级别走势类型称为Z走势段，按中枢中的时间顺序，分别记为Zn等，而相应的高、低点分别记为gn、dn,定义四个指标：GG=max(gn),G=min(gn),D=max(dn),DD=min(dn)，n遍历中枢中所有Zn。

方向的参照是「中枢形成的方向」，被选择的是与它一致的次级别走势类型。该行未把任意高层粗化块的方向定义为起笔或首尾净变化。D1 见证底层切点 [0,3,6,10]：零基编号 0、1、2 三块凸包依次为 [2,6]、[2,6]、[1,5]；首向为上、下、上，选 0、2，外缘 [1,6]；净向为上、下、下，只选 0，外缘 [2,6]。两边成核首段均向上。这里只区别两种计算。

### R8　支持但须加限定

下表区分原文失真、需明确读法，以及本来仍成立的内容。证据是固定提交 formalization.yaml、HISTORY.md，以及 #2320 票评论指向的裁定原件 a7d769b328f57665d87c38ca66f4930b87511f2a。未用生产习惯倒推原裁定。

|条目|采用作者双轨后的文字后果|
|:--|:--|
|B-9，formalization.yaml:717|“主线抽象核塔底……仅依赖方向与值域”不再准确：粗化方向还读独立的真实端价，Seg 也有新证书。“整块凸包”及“不设块极值必在两端的公理”仍准确。第 4 项里的 O1、O5 不能按原句援用。|
|B-1，:87|三条块规则、成核和在线/离线职责仍在。途径二及无上限正式扫描所用 thirdAt、expandsWith、zZone 已间接改义，不能把“架构不改”延伸为“高层切点不改”。同理 B-11 的“首个正式第三类事件”仍是首个，但回试段所读方向不是原先的起笔。|
|B-21，HISTORY.md:25|小转大与 reverseThird 的区分、块极值和小转大待归类仍准确。反向第三类触发及所依赖的帧和窗可变；有帧不等于有小转大，更不等于解决待归类事项。未发现该条直写首向的句子。|
|B-32，HISTORY.md:35；另见 B-4|给定规则和同一基底的局部规范塔存在唯一仍真。不能把“同切点”跨政策解读；该条“旧条款有塔时两者同切点”原是同一政策下两个规范条款的比较，不是一个应删除的错误。若 trial 就是候选主干，声称证明已可在原 Chan/Proofs 直接使用不实，须一并移植 R3 的证明。|
|B-38，formalization.yaml:2290|“筛选与成核首段同向的覆盖段”从代码上仍真，但“同向”两端都改成净向，集合、DD/GG 和下游分类可变。须写清参照的字段含义，不能把 020:52 当作新区分的现成裁定。|
|显名引用 CoarseDirPolicy 的条目|固定版 formalization.yaml 和 HISTORY.md 对该标识符及 firstSegment 字面零命中。真正明写的是 #2320 原件第 1.1、1.6 节及变更表第 357 行、#2296 第 4 项 CutRow.coarsened、Level/Rule 与 Fm10bParity。没有把模块引用伪装成台账里的直接引文。|

旧有而双轨没有的还有：任意层直接取 Seg.dir 即读出该原始块的起笔；在相同底层方向与切点下不看端价即可决定上层方向；用前块收笔与后块 Seg.dir 直接表达衔接交替；仅凭非末块长度奇偶推回上层交替；以及 R6 四条旧命题。平端虽沿首向，在更高层沿的是首个下级段的标签，不保证递归回原始起笔。旧收笔函数仍可用，若另从原始切点读真起笔，两者的衔接交替仍成立。O2 关于交替序列内部奇数长切片首末方向、O3 关于相邻底层边界、O4 凸包共端的反例与充分条件都不能列成双轨损失。Tower:72 至 73 把两个目标标“待证”，不可把注释报成既有全层 Lean 定理。

#2320 原件第 48 至 53、59 至 93 行明确要求上层用宽松段表，允许偶块，不用虚拟连接、不归并，不以交替或奇偶作准入。虚拟段会造假核并破坏严格切点，归并会删除合法切点；保序同型的偶块不能靠方向档保证上层总交替。选起笔是为了保持底层切点处起、收笔角色，尤其回试读起笔、一类离开段可读收笔。另一个理由是原载体没有真实端价，二值 Dir 没有“无向”；走势方向交给 TrendKind，盘整无向。双轨添价解决了缺少输入，以 F1 给平端约定，并未制造第三种走势类型。它与宽松段表、真实凸包、不强制交替相容，但与第 50、78、85、86、92 行对起笔及下游角色的明文冲突；并非只推翻了一个实现细节。

### R9　支持（保留起笔的小方案已有实证）

另从固定基准建 small/，与作者 trial/ 分开。Seg 只追加两个普通价格字段，不另加结构证书。coarsen 仍用 .firstSegment，入口继承块首、出口继承块末；parseSegments 的交替化只改方向，不用凸包价冒充真实端价。Seg.priceDir 独立比较两个真实端价，平端回起笔。不能只改 DivFrame 的一行：原 StageLedger.price 所要的 DirectedEndpoints 仍会在逆向块拒真价。本原型让该证书显式绑定到 Seg 上的两价，由 priceDir 判有向性，保留两个段内证明及 DivFrame.observed 对同一历史原价和范围的核验。背驰窗中的 leaveAt、consolWindowPair 对价格推进、入枢和反向触核的显式段向改读 priceDir；其余起笔消费者不必改读。没有构造一张净向段表来混配首向切点。

**同一全层命题已证。** small/AuditSmallFrame.lean 对任意块规则及首段方向塔，在与作者相同的 HistoryBoundContig、stages? 前提下，全层含塔顶存在同规则、深度、历史及指定段表的 DivFrame。由历史闭跨度的极值反证端价在段内，不假定 Seg 本身自带证书；logs/small-frame.log 的公理仅三项标准公理。此定理和作者定理一样，只保证指定段表的帧，未保证规范完成账本。small/AuditSmallParity.lean 在小方案上用固定主干原陈述与原证明编过 dir_first、O1、O5、O5B3 四条。small/AuditSmallMarket.lean 内核确认 BTC 的现行 L1 原始切点 [0,79,103] 仍合法且局部规范；同一首块 dir=上、priceDir=下、真实价 110 到 107。

**实际锁代价。** 同一基准、33 个受锁模块、同一个 EnvGates；两个试验的差分 JSON 均在 logs/。

|口径|作者全局改净向|本审只另设价格方向|
|:--|--:|--:|
|修改 / 删除 / 新增|40 / 6 / 59|44 / 1 / 15|
|三类合计|105|60|
|受影响的旧锁（改加删）|46|45|
|不动的旧锁|3,378|3,379|
|涉及受锁模块|5|6|
|直接改动内容源码模块|4|5|

按总条数小 45 项，主要少在新增。改写已有条目反多 4 项、涉及模块多 1 个，没有“所有维度都更小”。小方案额外触及共用 Signal.Phase 与 Dynamics.Divergence；不改方向政策构造器、nineAt 或 Center.zSegs 的读法，保留原有 Z 段筛选与奇偶律。若任务仅是消除指定段表的端价冲突，**不需要**把 zZone、classifyTrend 或第三类回试改读净向。若业务另要求它们表示价格净推进，那是新的语义决定，不能由构帧命题代批。对任意外部构造的独立 Center，新增价格字段还会影响整段等值比较，不能把“筛选条件不变”推广为所有外部输入逐位不变。

原型全量遍历 59 个内容模块为 52 过、3 直接失败、4 阻塞。作者全局方案也尚未修完其自身的 59 模块。这两者都不是可合主干补丁。尤其在小方案里，任意手工 Seg 可以把价格填到凸包之外；旧示例 endpoints(s) 不可能为这种任意 s 构造同时满足新绑定与段内界的账本证书。实际迁移须让该类调用者提供段内证据，或将强绑定限定于历史帧接口。未能核实全体旧调用者会接受这一接口变化，也没有测量实际背驰信号命中率。力窗同向、点位回试等其他消费者保留原判据；本原型没有把所有与背驰有间接关系的信号重定义为净向信号。

## 三、清单之外的发现

1. 公开 parseSegments 入口的标准化回退不可达，并非作者说的退化行情特例。这个结论是对任意笔表的内核证明，不以 BTC 恰好交替为根据。
2. 在原有 HullAtEnds 等前提上只加“各块首段值域非退化”，双轨也能保住 O5 和 O5B3。这比直接把旧奇偶前件全部换掉更接近原用途；严格价格折线不能用 R6 那个退化反例解释。
3. 主干第三类破坏有“是否破坏”和“在哪个位置破坏”两个可观察量，在线结果有尾坐标及扩展标志。原样复现不会区分它们；同批数据的 134 与 139 正是不同问题的答案。

## 四、产物与日志位置、镜像提交 SHA

本目录为 /Volumes/AgentStorage/fm/tmp/fm-pre-2493-dual-audit/。独立基准、作者方案、小方案分别在 baseline/、trial/、small/。按 REPRO.md 可复算。锁核对看 logs/lock-baseline.json、logs/lock-trial.json、logs/lock-small.json；失败声明逐名位置与配对看 logs/failures.txt、logs/failure-comparison.txt。核心证明重编及完整公理清单在 logs/research.log、logs/axioms.log。新增反例与保留条件见 research/AuditParity.lean、research/AuditStrictParity.lean；第 0 层真实端价见 research/AuditParse.lean；小方案的帧、奇偶、真实塔分别见 small/AuditSmallFrame.lean、small/AuditSmallParity.lean、small/AuditSmallMarket.lean。

历史与实测口径分别在 evidence/2320-rulings.md、evidence/2296-semantic.md、evidence/formalization.yaml、evidence/020.md、logs/batch.log、logs/metric-semantics.log、logs/market-source.log、logs/market.log。镜像分支为 wip/fm-pre-research-mirror，提交标题 mirror(pre-research): 2493-dual-audit。提交号在首次完整收录本报告的提交生成后记录于本地回执。

镜像提交 SHA：0c78e7add2976f9847268023a2b9ac6c27e66801。已核对该提交内的完整报告与推送前本地正文一致；本行是推送后的本地回执。
