# #2500 真实端价设计独立审计

## 一、总评

本次审计绑定主干 `405fb24662acd41e689149b9f3dd318ab6b2e6e9` 与送审目录的 `proto.patch.txt`。**本轮不予原稿 PASS。保留核心数学设计，修订后以乙路线落地。** 推荐保留起笔方向，另存首尾价和两项段内证书；背驰帧的三个声明的四处方向读取不扩大到买卖点或教义外缘。原型 61/61 冷编零告警，81 项语句锁变化逐名对上。旧四条奇偶命题未改，同基底规范切点的不变性有证明和独立行情对照。

落地前须完成四项：把“公开签名零修改”收窄到手写普通定义、列出两个构造器与 directed 投影，并补全公理扫描的 CanonicalTowerBase；按 R4、R5、R6、R8 改正窗口、规则前提、行情来源、见证范围与台账文字；用 R9 已实编的四步替换“撤七模块或松门禁”的二选一；把 R10 的内核反例列入 #2474 的联合验收。不要求等待 #2474 后续算法裁定才落 #2500。

## 二、R1 至 R10 逐项

### R1　支持但须加限定

从本机 Git 对象库对固定提交的 `formal_math` 整树执行 `git archive`，与旧审计目录的 base 全树逐字节相同。对新导出的副本执行 `git apply --no-index --check` 和实际应用，两步成功，应用结果与本次用于编译的 candidate 全树相同。移走 candidate 的旧产物后，在空私有输出目录用 Lean 4.36.0、两线程、`autoImplicit=false`、`relaxedAutoImplicit=false`、`warningAsError=true` 编过全部 61 个内容模块。基准 59 个模块的既有重编记录与已核实的基准匹配。见 `logs/pinned.txt`、`logs/independent-clean.log`、`scripts/lean.sh`。

12 个补丁文件去除可嵌套块注释和行注释后，七个指定禁词零命中。独立运行公理枚举器，15 个模块共 1,518 条内核定理，公开 764、私有 754；传递公理只有 propext、Quot.sound、Classical.choice。另用全内容内核环境核对，503 个新增或类型变化的定理无一漏列。但“全部改动定理”不能只比类型。我在同一进程分别载入新旧私有内核环境，先核实构造器确为 3 与 7 字段，再逐名比较 1,970 对同名定理的证明项。31 项不同，其中 CanonicalTowerBase.lean:248 的 **Chan.Proofs.CanonicalTower.coarsen_exists 不在作者的清单内**；该源文件未改，重新精化的证明项却变了。独审将该模块补入，共扫描 1,639 条（公开 840、私有 799），含漏项在内仍只有上述三种标准公理。作者的原清单覆盖主张不成立，补扫后的数学卫生通过。见 `scripts/ProofBodies.lean`、`logs/proof-bodies.txt`、`logs/axioms16.log`、`logs/ax-coverage.txt`。这里验的是内容冷编和公理，不是 Linux 七步门禁已绿。

### R2　支持但须加限定

源码层所有原有手写独立 `theorem` 的陈述、手写普通 `def` 的签名均保留，未发现削弱其假设或结论。**全部公开接口不变则不成立。** `Seg.mk` 由 3 个字段增至 7 个（新增两价、两证），`DirectedEndpoints.mk` 由 5 个增至 6 个，公开证明投影 `DirectedEndpoints.directed` 改了返回命题；不能把它们从调用方迁移成本里扣掉。归纳器和自动等式引理也变。对 59 个基准模块的 5,351 个内核常量按模块、种类、宇宙参数数目和规范化类型逐名比对，共有 32 个同名条目的类型变化（18 个定理、10 个定义、2 个构造器、2 个递归器），另有 7 个旧名消失（6 个定理、1 个定义）；全部例外及对应模块见 `logs/types.txt`，包括未受锁的 `Seg.mapEmb.eq_1` 与 `BlockRule.coarsen.eq_1`。这是类型比对，函数体和依赖定义改义另计。

逐文件的旧源码修改如下；其余 49 个旧内容模块源码逐字节相同。

|固定版相对路径|实际修改及含义|
|:---|:---|
|Chan/Defs/Alt/Basic.lean:41 至 51|Seg 增字段；dualSeg 对端价取序对偶，mapEmb 映端价。旧三个投影的值保持。整段相等现在还比较两价。|
|Chan/Defs/Base/Segment.lean:188、259、280|toSeg 取笔端，alternateRanges 对只有区间的输入按向填价，parseSegments 改由局部 go 传记录。三者的旧函数头未改。|
|Chan/Defs/Level/Rule.lean:46|coarsen 新继承块的真实两端，未改合法切片条件和旧三个投影。|
|Chan/Defs/Signal/Phase.lean:21 至 26|DirectedEndpoints 强绑定并改有向性的判据；这是契约变化。|
|Chan/Defs/Dynamics/Divergence.lean:144、168、173|两函数三处价格方向门有意改义，签名不变。|
|Chan/Proofs/InterfaceLaws.lean:547、633、1009、1118|coarsen_mapEmb、coarsen_dual 新证末段出口在映射下相符；seg_mapEmb_inj 用保序反射保两端单射，dualSeg_inj 恢复两端相等。都是更丰富的对象等式，没有偷换输入。|
|Chan/Proofs/CanonicalTowerExistence.lean:543|prices 的各相邻价 a、b、方向、包络及索引原样，新增端价恰是 a、b。|
|Chan/Proofs/Fm10bExpandBranch.lean:995|mkSegI 仍接同四个参数，有向填区间两端，不解释成调用者按时间给了 lo、hi。|
|ChanTest/Fm10bChoiceCases.lean:23、68|seg 保留原 d、区间与来源，按 d 填价。endpoints 虽仍接受所有 Seg Nat，却从“按方向取凸包极值”变成“取段内记录的两价”。例如向上、包络 [0,3]、端价 0、2，旧读 0、3，新读 0、2。既有见证的数字输入未换；任意输入上的函数含义确实改变。|
|ChanTest/Fm10bParity.lean:201|counterRow.upper 首块保留向上、[0,3]、跨度 [0,3]，补 0、2，正是原折线 [0,3,1,2,0] 首三段的首尾。不是把 3 改成 2 消掉反例：凸包末端仍是 3。|

`CutRow.dir_first`、`O1`、`O5`、`O5B3` 的声明与证明体均未在补丁中动过，均在独立冷编通过；仍说起笔、zigStart/zigEnd 的凸包语义，不是新真实端点的奇偶定理。四条的源码均零改；其中 CutRow.dir_first 重新精化后的内核证明项有变化，另外三条未列入证明项变化名单。

### R3　支持但须加限定

1. 对任意裸段保留旧测试接口 `endpoints (s : Seg Nat) : Endpoints s`、同时要求强绑定及段内界，就必须让合法段能提供这两个事实。内置两项 Prop 或等价的有界价格表示都行。若只是删除证书，取包络 [0,1]、入口 2 即推出 2 ≤ 1；构帧仍可用历史或外置良构前提，无前提全段构证则不能。不要说唯一办法是两个命名字段，或只增加两把锁。
2. 非平端两种净向相同。平端时二值回起笔，两种弱不等式均可证；三值取 none，要求相等也可证。两种表示都与全层构帧、严格保序和镜像相容，前者利用起笔在镜像下也翻转。这些定理选不出平端政策。推荐 none，因为“净推进”不应把同价说成向上或向下；这是价格窗口的显式行为选择，不是 #2493 已测的信号收益。精确影响见 R4。
3. 对真正的 Segment，入口是 a.start.pivot.extreme，出口是 (c :: more).getLast 的 stop.pivot.extreme，forward 保证两价沿首笔严格有序。`parse_records_exact cfg pens start` 对任意配置、笔表、起点断言 `(parseSegments cfg pens start).items = (segmentTrace cfg pens start).map Segment.toSeg`，没有假设输入本已交替。粗化成功时 `coarsen_first_endpoints` 给出 i < j ≤ length，并取 xs[i].entry 与 xs[j−1].exit。若输入本来只有区间，alternateRanges 的同名字段是沿向分配的包络两端，不是从 K 线观测到的开收价；结构证书只保证在区间内。即使线段端价正确，也还需历史绑定才能说它们是给定历史在 source.first、source.last 的样本。
4. 若要整个 StageLedger 对同一段不能另造价格，bound 恰好绑定两项而不绑定 dir，未过强。否则 [0,3] 的顺向段可同时给出 0、3 或 1、2 等多个旧证书，仅有方向一致挡不住。只修 DivFrame 时也可局部绑定，但不会满足本稿“所有账本同源”的契约。bound 与段内界成立后 directed 是可推导的证书，不是额外的行情信号。

### R4　支持但须加限定

认同只迁移三条旧声明，四处读点。独立取证有两份互补清单：`logs/dir-source.txt` 给出固定版逐行源码命中、所属声明及原句（含同名的非 Seg 字段供排除）；`logs/dir-kernel.txt` 给出类型或值直接含 Seg.dir 常量或相应内核投影的 143 个条目（含派生项）。交集不能代替两份清单：例如 `toSeg` 读取的是 Pen.dir，`zZone` 是经 zSegs 间接读取，`Base.Instance.fractalDirectBase`、`priceRuns` 在依赖类型或证明中出现该投影，并非新方向门。A.5 大体覆盖决策点，但把直接、间接与举例混称“全部”；`TrendFormingProspect` 自己还读段的 dir；`CanonicalTowerExistence`、`Fm10bChoiceSignal`、`Fm10bPerfect` 不应标作源码直接读取。基底、镜像保序、交替与 zig、成枢和第三类事件、块规则及收盘方向、走势、点位、动力学和活性假设的逐行位置见前一份清单；未发现 #2493 所需的第四个背驰帧净向门。

|旧声明|逐点对照|
|:---|:---|
|DirectedEndpoints.directed|顺向非平段，固定同一对真实端价时，仍是同一个弱不等式；任意旧账本并非全等价，新 bound 排除了另填一对价。逆向时对调不等号，真实端价得以构证。平端改为相等，二值回退也能构证但不表达无净向。|
|DivGeometry.leaveAt|同段、同账本出口、同核、同 side，顺向非平时相同。逆向时方向门随净价翻转，能否离开仍须出口越过核边；平端对两个 side 都是假。|
|DivGeometry.consolWindowPair|所有参与段均顺向非平、其余帧输入相同时两窗逐点相同。逆向入枢段现在可与 progresses 一致，反向触核门按真实回拉；平端不通过该局部门。函数返回两个 Option，不是 Bool。入枢段原本就受历史严格推进约束；再离窗搜最后一次离开，并在后缀里找任一合格回拉，一条平段不能推出整对为空。|

保留方向的含义不能笼统写成“不会矛盾”。`scripts/DirectionProbe.lean` 独立构造并由内核核验：

1. 深度 1，同标向上的两段分别从 0 到 3、从 3 到 1，`ForceWindow.ofDecomp? d 0 1 none` 仍返回 some。它比较起笔而非净涨跌，定义在 Potential.lean:27，不在 Divergence.lean；背驰帧的两个窗口走后者自己的几何函数，不调用这个助手。
2. `ImpulseLeg.followedBy` 接受起笔相反但同涨的两腿，0 到 3 接 3 到 4，时间和价格都共端，两腿沿上的速度都为正。速度本身没算错，“接续”不是“价格先上再下”的证明。底层意图没有落实成该类型的层级前提。
3. 对合法的测试分解，三段 [2,4] 建枢后，标下段实际 0 到 2，标上段实际 2 到 1，`isConfirmedOscillationBuy sd 4 = true`。这是完整谓词，不只是某一个 guard；不是证明市场上发生了这个买点。一类点的连接方向、二类点的反弹与回试角色、震荡点的后继方向同属结构标签；读真实价的附加比较没有把这些标签变成净向。
4. `trendSide` 只判相邻中枢的教义外缘严格分离，不断言某段净涨跌；`trendWindow?` 另以历史检验两个整体跨度的 progresses，不需改 zZone。其他比较例如第三类事件若要求 cover 等于一段切片，必须用同一段表构造中枢；现在整段相等也比较端价。

本票保留起笔标签。前两种现象交动力学口径（可接 #2478），点位的含义另行登记；不能把这三处见证解释为应立即扩改买卖点或上层方向。见 `logs/direction-probe.log` 及 #2493 关票长评。

### R5　支持但须加限定

**算法没换，不等于无前提的跨版本 Lean 等式。** 直接比较两树，Center/Center、Level/CarryNine、NoCap、SameLevel、Tower、Canonical、TrendType 文件均逐字节相同；Divergence.trendSide 也未改。coarsen 改了，但原有三个投影的公式未改。新证明里的 SameDirRange 是整张表逐位同起笔、同值域，不要求同来源或同端价。它比较新表示中的两份输入。跨版结论还用到：擦去新增字段后的输入和逐块粗化仍给出旧表示的三个投影，不是调用一次新定理就比较了两个版本。

* 成核：对任意 i，canSeedCenter_eq_of_sameDirRange 保布尔成核值；window?_zZone_eq_of_sameDirRange 对任意 i、j 保窗口的成功或失败，成功时核、普通外缘及 zZone 相同，不是整个 Center 的记录相等。
* 三条块规则和切点：coarsen_sameDirRange 保成功或失败并保输出起笔和值域。DirRangeRule 要求任意同方向值域输入上 rank 和 confirmed 都相同；CarryNine 任意参数成立，NoCap 在 Type 0 成立，SameLevel 的一般提升要求子规则具有该性质。tower_valid_canonical_eq_of_sameDirRange 还以相同 cuts 比较有效性和局部规范性；localCanonical_cuts_eq_of_sameDirRange 则从两份已存在的局部规范分解和该规则性质推出 cuts 相等，不预设同 cuts，也不负责存在。存在唯一另由 CanonicalTowerExistence 的既有闭环实例在新旧两边按原前提编过（固定版第 338 至 376 行：任意参数九段、Type 0 无上限、二者为子规则的同级别、目标深度 0 任意子规则；均为给定历史和抽取器）。三条规则的五项接口律沿用原陈述，为新对象相等而适配的四个证明体见 R2。不能推广成对任意规则无条件存在规范塔。完整定理头见 R6 附件。
* 实测：独立重新编译 C++ 对照器，按原种子 2026120504 重放了全部 100,000 条 60 段折线和 126 段 BTC 样本。三种规则各有 100,000/100,000 条切点一致。默认九段成核差 0/6,715,083、zZone 差 0/36,648,113，715,083 个上层块中 139,054 个逆向、34,676 个平端。BTC 默认九段为 0/143 与 0/719，17 个上层块中 6 个逆向；另两规则在该 BTC 样本没有上层块。逐规则分母见 `logs/sample.log`。这是共用窗口与选择逻辑的 C++ 模型对照，不是两个 Lean 可执行文件分别跑了十万条，也不是行情信号覆盖率。BTC 端点与极值取自行情段的保序编码，504 个点是供构帧的合成历史，不是 504 根原始一分钟收盘。
* B.5 对 SameLevel(0) 未见逆向的成因有误。单靠奇数段并不足够：[2,3,0,1] 的三段严格交替、首笔向上、净价却向下。若另有三段共同交集，首段下界为起价、末段上界为止价，交集非空才推出起价不高于止价；向下情形对称。样本读数保留，解释应改。

又用两个各自编译的 Lean 环境做了独立抽样，不走 C++ 的窗口函数。取同一随机种子的第 1 条折线和 BTC 全样本，给定候选切点后，两边各用主干自己的 DeterministicBlocks 逐层核验规范性和塔顶穷尽，并对每层枚举所有 i、j。两边规范性均为 true；随机样本的 66 个起点、612 个成功窗口，BTC 的 143 个起点、719 个成功窗口，逐位置、逐成功窗口的核、普通外缘、教义外缘完全相同，分母也与 C++ 对上。未成功窗口通过完整枚举与逐行输出比对排除。见 `scripts/lean_samples.py`、`logs/lean-samples.log` 及两份 `logs/lean-sample-*.txt`。

### R6　支持但须加限定

`logs/theorem-statements.txt` 收录 23 条公开定理的完整 Lean 陈述及所需的谓词定义，文档 B.4 写的 21 应改为 23。`segDirectedEndpoints` 另是一条构造函数。关键量词如下：

1. 对任意线序 P、任意同宇宙规则 r、交替基底 base、策略 firstSegment 的几何塔 t，只要 t.stages? 返回 levels、top，所有中间层和顶层都成立。StageEndpointsAligned 还给出 raw 数量比段数多一、严格递增、边界不越过基底末尾。第 k 段对应底层的 [raw[k],raw[k+1])，入口取首段，出口取末段。每段都存在 DirectedEndpoints，证书中的两价正是上述两价。无需额外假设 ValidDecomp、规范性、历史，亦不覆盖其他方向策略。小修原型的底层对齐结论相同；新结构排除了越界段，因此在新类型上多得“无历史即可为任一段构证”，不能反推旧类型的每个元素都有证书。
2. 同一塔若另有 TrueJoined base.items，即每相邻两段前出口等于后入口，则每个已实现层（含顶层）也满足 TrueJoined。相邻段来源坐标相接不等于价格相等。小修原型已有全层对齐，本稿将其共端推论独立立名。BTC 的 125 个接缝里有 13 个价格不接，不能用作此前提的正例。
3. 全层构帧限定 P 为有理数、r 为 Type 0 上的规则、共同历史 h 为有理数列表，还要求基底 HistoryBoundContig：来源两两依时序不重叠（可共端），相邻闭跨度中间不漏样本，各来源末端未越界，闭跨度极值正好等于 range，首末采样等于段自身的两价。不要求相邻价格相等或覆盖整段 h 的首尾。对每个 d、st、marks，若 levels[d]? = some (st,marks)，则存在 DivFrame r d h，且 f.stage.steps = st.items；另在 levels.length 有帧使用 top.items。这与 AuditSmallFrame.lean:694 的前提和结论形状相同，端价契约已改。frame_iff 的精确充要条件只要两两时序及逐段账本证书、界内、极值、两价匹配，不额外要求层间传递用的“相邻无漏样”。
4. 三条限定确已写入文档串：RealEndpoints.lean:510、547（真共端），570、963、972（指定段表、不是信号）；另见 Alt/Basic:37、Level/Rule:76、Dynamics/Divergence:42。构造确实可取 marks=[0]、完成块和中枢均为空、opened=none。故它不保证塔的规范 marks 进入该帧，更没有证明 TrendDiv 或 ConsolDiv 为真。

独立冷编五个命名内核见证均通过。D4 在 5 段输入的 [0,4) 块首笔上、真价 1 到 0；平端块是 4 到 4，在所构的顶层帧上对任意中枢、任意方向 leaveAt 第 0 段都为假。BTC 保留默认九段的两排切点，第二排 [0,79,103]，L1 首块标上、价 110 到 107，三层均可构帧。A6 的 35 个价确为 34 段；A7 的 37 个价确为 36 段。与旧 PartAConsumers 对照：原 A6 还问 trendEndClassify；原 A7 用同一折线的 30 价前缀及其 8 个上层段问盘整窗口。本稿验的是完整输入的规范塔和帧，未重现那个前缀的窗口判定，不应写成两个原信号见证已接通。见 ChanTest/Fm2500RealEndpoints.lean:257 至 798 及 `logs/direction-probe.log`。

### R7　支持

基线 33 个受锁模块的 3,424 把锁逐名逐值对上。用固定版 EnvGates 对自己冷编出的推荐原型算得：3,378 不变，44 改、2 删、35 增，净得 3,457 把，涉及 6 个模块。81 项逐名和每个旧值、新值与作者清单相同。含完整名称的 `logs/locks.log` 及完整值的 `logs/locks.json` 为准。推荐方案由源重编；另外两个对照是用本审计器重读各自保留的编译环境，没有把作者未交付的 proto_nocert 源码说成已经复编。对照结果及集合差见 `logs/lock-compare.txt`。

* 人写的变化：改 Seg、DirectedEndpoints 两个结构及后者 directed 字段，改 dualSeg、Seg.mapEmb、Segment.toSeg、alternateRanges、parseSegments、BlockRule.coarsen、leaveAt、consolWindowPair 八个定义的实现。锁里两结构体现为两个 mk 等，alternateRanges 的变化在递归工作函数而非最外层同名包装；decEq 来自 deriving，并非另一个手写函数。没有删除手写声明。
* 人写或由显式字段产生的新增为 Seg.entry、exit、entryInside、exitInside、priceDir?，segment_ends_inside、alternateRanges_ends_inside、coarsen_ends_inside，局部 parseSegments.go 和 DirectedEndpoints.bound，共 10 个；另外 25 个由编译器生成。删除的是 alternateRanges._proof_7、parseSegments.match_1。Center.Center 只受自动生成的 dualSeg.eq_1 波及，没有改 Center 的源码。
* 相对此前二值无段内证书小修（44、1、15），先单改三值，无证书版得到 45、1、15：多改 DirectedEndpoints.match_1；新增名称 priceDir 换成 priceDir?，coarsen 的自动 _proof_3 换为 _proof_1。再把两项证书放回 Seg，alternateRanges._proof_7 从“改”转到“删”，新增再多 20 项，含 2 个投影、3 个公开段内引理和 15 个编译器项。A.1“锁面仅增加 2 条”不成立；A.7 的 Alt.Basic 自动项小标题写 18，所列实为 16。

### R8　不支持

原引文行未被改写，也未改挂到别的声明：对全部补丁文件，把带课号行号的原文连同紧邻声明逐项比较，差异为零（`logs/quotes.txt`）。新写及改写的声明、模块和小节文档串全文定位在 `logs/docstrings.txt`。逐句对照代码后的必要纠正如下；未列出的定义解释、映射、段内界、已实现层和三条限定与所述声明相符。

|文档串或正文|应怎么改|
|:---|:---|
|Alt/Basic:37；Signal/Phase 的 Endpoints 旧注|Seg 只能保证字段在界内。由 Segment、历史实测或相应构造律才能称“真实”；仅有区间的基底是代填。Endpoints 原注“独立实际端点证书”应改成“绑定段内两价的证书”。|
|RealEndpoints:7、1863 至 1866|注明 sameLevel 在目标深度 0 或子规则满足 DirRangeRule 时成立；同切点下两项判定相等、已存在规范分解间切点相等、五个实例的存在唯一，是三个命题，分别引用。|
|RealEndpoints:647、1444|bounds 等价式补“末端下标未越界”；越界时截出的 samples 可以非空而 bounds? 为 none。把“同步有值”改成“同时失败，或同时成功且方向与区间相同”。空切片 i=j 即是两边均失败。|
|Fm2500RealEndpoints:6、242、257、286、301、351、396、443、779|D4 与平端见证只核验 5 段例子，未证全域最短；要写最短须限定规则、输入域并给下界。A6/A7 标明验证的是完整折线规范塔和可构帧，并非旧点位或旧窗口结果。BTC 是行情秩编码的 126 个段摘要；504 点按入口、最低、最高、出口构造，并不声称盘中先低后高。|
|Fm2500RealEndpoints:578 至 596|mkQuadSeg 对非法元组并不报错，而返回零价替代段；说明前提。BTC 的合法性有内核检查，实际行情见证未走替代分支。不要把这个测试助手作为任意实测数据的无损入口。|
|DESIGN A.3、A.5、A.7、B.2、B.4、B.5、C.3|依 R2、R4、R5、R6、R7 修正公开接口、方向消费者、平端对整窗的说法、计数和奇数段解释；ForceWindow.ofDecomp? 的归属是 Potential.lean:27。|

逐项对照固定版 HISTORY.md:13、19、25、35、38 及 formalization.yaml 对应 id。**B-9 必改**：区分塔算法只读方向和值域与段对象另携两价；补粗化首末、真共端前提及区间基底的代填，不顺手改 #2474 的裁定。**B-15 必改**：明确三处比较及平端局部门，构帧不等于信号、不等于规范账本。**B-21 可短引 B-15**：本票没有证明小转大或 trendEndClassify 的新关系，保留该项现有独立归类线。**B-32 可短引新定理**：两份局部规范分解在所列规则条件下切点相同，而非新构的帧已拿到这些切点。**B-38 应明确保留旧口径**：zSegs 仍按起笔，zZone 不改，没有新定教义外缘。两份台账保持一致；A.8 是将来建议，原型补丁未改台账；A.9 的 PR-2 列了 B-9、B-15、B-21、B-38，却漏列自己承诺的 B-32。

### R9　不支持原稿的二选一，推荐乙

角色障碍属实。固定版 verification/precheck/precheck.py:27 至 37 及其 README:76 至 79 排除 decl 写 Chan/Proofs 和 ChanTest；proof 可写两者（受信探针除外），不能改 statement-lock.json。verification/runner/run.py 的 step_build 运行 lake build --wfail，lakefile.toml 列五个默认目标并包含上述模块。仅换五个 Defs 文件独立实测为 52 过、3 直接失败、4 依赖受阻：直接失败是 InterfaceLaws、Fm10bExpandBranch、Fm10bChoiceCases，确有 7 字段构造器只给 3 项的错误。说明“只改定义”不可行，不说明“无法连续迁移”。

**甲：技术上可行，不采用。** 要摘的是 Chan/Proofs 下的 InterfaceLaws、CanonicalTowerExistence、CanonicalTowerHistory、Fm10bExpandBranch，以及 ChanTest 下的 Fm10bChoiceCases、Fm10bParity、Fm10bPerfect，不多不少。59 个内容模块直接导入边中，History 引 Existence，Existence 引 InterfaceLaws，Parity 与 Perfect 各引 ChoiceCases；没有集合外的模块导入集合内。以新定义临时移走这七个后，剩余 52 个全编过。代价是主干确实不再提供规范塔存在唯一、相关接口律和奇偶回归等承诺；文件能消失，并不表示这些能力一直在。原定四张的锁依次为 0、44/2/35、0、0（顺序为改、删、增），三张内容变更后再由 decl 更新台账。见 `logs/declonly.log`、`logs/suspended-build.log`、`logs/stages.log`。

**乙：可行，已实编，四张均不撤定理。** 关键不是让旧的匿名构造器自动兼容，而是先让调用者不再依赖构造器的字段数。以下锁数各自相对上一张；四份有顺序的源码与锁补丁在 `stages/`，是在固定主干上验证的迁移样例，不含尚待采纳的台账文字或 R8 的文案修订。

|顺序及角色|改动路径（相对 formal_math）|验收及锁|
|:---|:---|:---|
|1．decl|Chan/Defs/Alt/Basic.lean、Chan/Defs/Signal/Phase.lean、statement-lock.json|只增 Seg.ofBounds 和 DirectedEndpoints.fromSeg。前者先接真实两价及界内证据，旧表示只存旧三项；后者在旧表示按方向取包络两端。原样调用者 59/59 通过。0 改、0 删、8 增。|
|2．proof|Chan/Proofs/{CanonicalTowerExistence,Fm10bExpandBranch,InterfaceLaws}.lean；ChanTest/{Fm10bChoiceCases,Fm10bParity}.lean|改五个既有文件，不改声明头，不移任何模块，旧结构全量 59/59。锁 0/0/0。|
|3．decl|Chan/Defs/{Alt/Basic,Base/Segment,Dynamics/Divergence,Level/Rule,Signal/Phase}.lean、statement-lock.json、formalization.yaml、HISTORY.md|加字段及绑定；ofBounds 开始存两价；fromSeg 改读记录。五个调用文件与第 2 步逐字节相同，在新结构上全部通过。台账按 R8 写定义现状，不预报第 4 步已合入。相对第 2 步 48 改、6 删、35 增。|
|4．proof|Chan/Proofs/RealEndpoints.lean、ChanTest/Fm2500RealEndpoints.lean|移入新定理及内核见证。见证 prices_getElem 的证明须再展开 Seg.ofBounds；首次移入实测该处红，补展开后全量 61/61。锁 0/0/0。|

第 2 步的四个关键证明不是改陈述：两条 coarsen 交换律把原包络等式与 getLast_map 并用，通过 fromSeg 的出口投影取得末段对应关系；映射单射用序反射恢复相等、镜像单射恢复上下界并保留其余投影相等。后两条不再按固定字段数拆尽全部等式。prices 保留相邻原价 a、b；counterRow 仍手写 [0,3] 和独立期望端价 0、2，不以被测函数重算期望值。迁移代码和两侧逐字节比对见 `scripts/bridge.py`、`stages/02-proof.patch.txt`、`logs/stages.log`。四份补丁顺次试贴成功，最终源码与实编副本一致；见 `logs/stage-apply.log`。

这条路线最终相对固定基准为 **44 改、2 删、39 增，3,461 把锁**，不是将每张 PR 的变化数直接相加，也不是原型的 3,457。中间助手的派生项在第 3 步更新或消失。每张实际 PR 仍由其头提交跑受信 Linux 七步门禁及独审；Mac 的分步实编不代替 CI。若项目要求事后用完成时态登记 proof 的提交号，可再做纯文本 decl 台账收尾，零锁，不是跨结构编译的前置条件。

**丙：不采用，也不需要。** 现行 infra 白名单不含普通内容，跨角色开关本身是门禁政策变化。既然乙验证了连续迁移，不应为这次升级放宽分支保护或必需检查。

### R10　支持但须加限定

建议 #2500 先落，#2474 以其为基线。文件重叠是 Chan/Defs/Base/Segment.lean、statement-lock.json、formalization.yaml、HISTORY.md；台账交点是 B-9。#2500 改 Segment.toSeg、alternateRanges、parseSegments，#2474 第五步试稿改 observeBreak、nextSegment、segmentTrace 并增工作笔与原始切片的转换。源码没有同时重写同一个旧函数，但新证明直接展开 #2474 要换的实现。GitHub 上 #2474 最新第五步独审明确没有批准原样替换；以下实测只绑定第五步的 replace-trial.patch.txt，不能外推第六步尚未定稿的候选。

在新端价原型上并入第五步 Segment 改动，4 个补丁块中 3 个无模糊匹配直接落下，剩下一处只按原补丁插回 walkSegMin。Segment 模块重编通过；RealEndpoints 原证明有两处确定失败：第 103 行 next_spec 原期望 some Segment，新搜索返回包含切法的四元组；第 186 行依赖 segmentTrace 等于旧 walk，主配置现走 walkSegMin。见 `logs/joint-apply.log`、`logs/joint.log` 及 `evidence/joint-step5.patch.txt`。

**结论分两层。** ① 对两稿的联合副本，Segment.toSeg 的首笔起点价与末笔止点价公式仍以 rfl 成立。我还单独证明了对任意配置、任意笔表、任意起点，parseSegments 与 trace.map toSeg 逐项的入口、出口、包络和来源完全相同。见 `scripts/JointEndpoints.lean`、`logs/joint-endpoints.log`。② 包含 dir 的原全记录等式对联合副本则**为假，不只是旧证明编不过**。从 12 个顶点 [9,5,8,4,12,5,9,7,11,4,6,1] 解析出笔，将下标 4 笔的起分型下标加一并重造该笔的合法见证，保持价格与单笔类型有效，但打断它与前笔的分型共端。旧定理允许任意 List (Pen P)，所以这属于其量化域。联合副本主配置原始 trace 剩下两段，起笔下标 [0,8]，方向 [下,下]；parseSegments 强制为 [下,上]。两边的真实端价仍同为 [(36,16),(44,4)]。完整不等式由内核证明，见 `scripts/TraceCounter.lean`、`logs/trace-counter.log`。这个反例不声称正常 parsePens 输出一定出现同向相邻段。

#2474 的实施者须以该反例作回归，明确并验证原始切片不能成段时是停止还是允许丢行继续，及所有配置、所有原有输入的方向契约。若维持 #2500 的公开全称式，就必须让最终 trace 所有相邻段的起笔交替；若只保证合法笔链，需显式裁定收窄契约，另保上面的无前提端价透传定理，不能静默给 parse_records_exact 加前提。两票不应各自提交一份从旧基线生成的最终 statement-lock.json。

## 三、清单之外的发现

1. 端价绑定和行情来源是不同保证。生产线段、纯区间基底和测试的四点展开都可产生同类型的 Seg；只有相应构造或历史证书说明“真实”针对的是什么。设计稿已说明行情四点展开，此说明应与 BTC 见证一起保留。
2. 随机实验中的 all_layers_directed_ok 只算端价在界及有向不等式；已按两价选方向后，该不等式自动为真。它没有运行 Lean 的历史、账本或信号判定。要复述这列，用“全层段端价相容”，不要用“实际背驰信号覆盖”。
3. 迁移时不要将 Seg 的整记录相等当作“相同方向和值域”的同义词；新表示还比较两价。需要只读形状的结论应使用 SameDirRange；需要真实账本的结论则不应擦去两价。R2 的测试助手与 R4 的中枢覆盖分别示范了这两个边界。

## 四、产物与日志位置、镜像提交 SHA

审计根目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2500-design-audit/`。复算入口见 `REPRO.md`。

|用途|可消费的产物|
|:---|:---|
|复核原型与公开接口|`logs/pinned.txt`、`logs/independent-clean.log`、`logs/hygiene.txt`、`logs/types.txt`、`logs/axioms16.log`、`logs/proof-bodies.txt`、`logs/ax-coverage.txt`|
|复核方向与数值|`scripts/DirectionProbe.lean`、`logs/dir-source.txt`、`logs/dir-kernel.txt`、`logs/sample.log`、`logs/lean-samples.log` 及两份逐窗输出|
|复核命题、文档及锁|`logs/theorem-statements.txt`、`logs/docstrings.txt`、`logs/quotes.txt`、`logs/locks.json`、`logs/lock-compare.txt`|
|采用乙|`stages/01-decl.patch.txt` 至 `04-proof.patch.txt`；`logs/pr1-build.log`、`logs/bridge-old-r5.log`、`logs/bridge-new-final.log`、`logs/stages.log`、`logs/stage-apply.log`|
|与 #2474 交接|`evidence/joint-step5.patch.txt`、`scripts/JointEndpoints.lean`、`scripts/TraceCounter.lean`、`logs/joint.log`、`logs/joint-endpoints.log`、`logs/trace-counter.log`|

镜像分支 `wip/fm-pre-research-mirror`，提交标题 `mirror(pre-research): 2500-design-audit`，报告路径 `pre-research/fm-pre-2500-design-audit/AUDIT.md`。镜像内可用 `git log -1 --format=%H -- pre-research/fm-pre-2500-design-audit/AUDIT.md` 取本版提交号；本机报告在推送完成后回填实值。

镜像提交 SHA：`fe5b7b49c613be4f05e538640b965e5f121c92f1`。远端分支已回读，提交内 AUDIT.md 已与推送时的报告逐字节核对。
