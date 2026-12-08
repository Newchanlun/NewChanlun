开工实读 PR 头 e0b11622d5113a07ed7ac698a15b4511e9d2dd8d，目标 main。磁盘读数见 disk.log。
第 1 项：运行 47976032479 作业 147173495360，app 15368，pull_request_target，七步全绿。原始 FM 行见 gate.log。第 7 项差分均为新增，共 15 个模块，patch-id 与受信 runner 对象见 patch.log、runner.log。
第 4 项：Orb 的 Lean 4.36.0 指定 15 模块构建通过；49 次 #print axioms，无公理 2 条，其余 47 条仅白名单。第 7 项：基线 formal_math 源文件不含这 15 个新命名空间的末名，当前候选通过 headers、build、env；禁用记号及整包导入均无命中。第 6 项草稿：15 份逐字节对照，9 份完全相同，6 份的全部变动见 draftdiff.log。
逐对象计算见 figures.log；规则接口反例、三层链及完成块见 rules.log；B-41 作者材料、替代折线与 B-31 尾段见 cases.log、more.log。
核验结论：**BLOCK**。W1 的时点 12 是回看得到的块边界，不是两块已经完成的观察时点。手构帧和塔的适用范围也须补齐。

## 绑定与其余检查

核验者：gpt-6.2-astra，xhigh，非作者独立进程。结论 **BLOCK**。第 5、6 项阻断。第 2 项按三张票各条具体承诺核，不把组内局部见证当作整组完成。第 1、2、3、4、7 项未检出阻断。

* head_sha：`e0b11622d5113a07ed7ac698a15b4511e9d2dd8d`；base_sha：`d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d`；base_branch：`main`。隔离检出重算 `git diff base head | git patch-id --stable`：`9f5a8e59a80671f11395d0434eb46be3bcb40d0d`。
* 第 1 项：[运行 47976032479，作业 147173495360](https://github.com/Newchanlun/NewChanlun/actions/runs/47976032479/job/147173495360)。`formal-math-pr`，GitHub Actions app 15368，`pull_request_target`，绑定头 `completed/success`。基线独立解析的 runner blob 为 `ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0`。以下是该托管作业的实际行：


```text
FM_CI PREFLIGHT_OK mode=pr base=d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d head=e0b11622d5113a07ed7ac698a15b4511e9d2dd8d
FM MODE baseline trusted=d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d base=d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d head=e0b11622d5113a07ed7ac698a15b4511e9d2dd8d 受信代码取自基线
FM RUNNER blob=ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0 from=d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d:formal_math/verification/runner/run.py
FM STEP 1 precheck GREEN 0.5s role=audit
FM STEP 2 fetch GREEN 2.5s 受信 840 个文件，内容 168 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树
FM STEP 3 auditor GREEN 8.3s binary=/home/runner/work/_temp/fm-gate-CqsqZl/run_workdir/trusted/verification/auditor/.lake/build/bin/fm_audit sha256=31cabd2b4d027225877da915ed56dcadc2028ef4f9e4b5c75245220589a026d8
FM STEP 4 headers GREEN 0.2s 168 个文件头
FM STEP 5 shape GREEN 338.7s 168 个文件分 41 组库导入，6829 条命令，134 个派生目标类节点；传递闭包 3428 个模块（含工具链）；1764 个外部模块通过 Lake 只读缓存核验
FM STEP 6 build GREEN 298.7s 168 个模块都有产物，.lake 全部目录项合乎形状表
FM STEP 7 env GREEN 12.0s 168 个模块，3664 条锁行
FM RESULT GREEN 七步全绿
FM_CI GREEN mode=pr base=d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d head=e0b11622d5113a07ed7ac698a15b4511e9d2dd8d
```

## 第 5 项：文档与实际对象不符

1. **`Separation/Fm83Turn.lean:492至494`，把延拓后的判定写成了当时已知。** 原句：「附录第 3 条。#2479 W1 在时点 12 已有同级上涨完成块与相邻盘整完成块，最后一段实价从 10 到 5 才进入后继；对此输入的三个终结标签均为假。」
   替换：「附录第 3 条。前缀截至时点 12，此时大级账本还没有完成块。加入后缀后，大级账本给出相邻的上涨块和盘整块，回看交界为时点 12。上涨块末段实价由 4 到 10，盘整块首段由 10 到 5；指定输入的三个终结标签均为假。」
   依据：第 159 至 165 行前缀账本的 `completed=[]`；第 193 至 199、207 至 223、241 行延拓账本的块为 [0,8)、[8,11)。从段表读出的交界两段是 (7,12,4,10)、(12,13,10,5)。第 499 行明确对 `frame1_fullW1` 而非前缀帧调用 `oldTrend?`。

2. **`Separation/Fm83Windows.lean:9至11`，模块说明只适用于 B-19。** 原题：「FM-83 同一行情的两种合法分解」。原句：「段表不变，只重述第一枢是否接纳触核的一段。两臂都经过完成块、端价和段源坐标校验。」
   替换标题：「FM-83：B-19 的同行情分解对照与 B-18 的两个终结实例」。替换说明：「B-19 的两臂共用行情、段表与切点 [0,9]，只改变首枢覆盖。B-18 的独立离开例用第一臂追加 11；直接反转例另用 W16 的行情、规则和前后帧。两例不是保持同一输入的对照。」
   依据：第 25、40 至 48、61 至 66、106 至 109、156、184 至 190、239、285 至 291 行。两个 B-18 前缀连第二个价格都不同，分别是 2、3。

3. **`Math/Fm83Return.lean:36`，规则名掩盖了实际生效的分支。** 原句：「见证构造所用的第 0 层同级别无上限块规则。」
   替换：「见证使用 `sameLevelRule 0 noCapRule`。第 0 层按恰好三段成核判块，高于第 0 层不收块；作为低层参数传入的 `noCapRule` 在这里没有可达层。」
   依据：`Chan/Defs/Level/SameLevel.lean` 的 `rank` 只在 `k < atDepth` 时调用子规则。见证的 `atDepth=0`；对同一七段表，层 0 首尾候选是 [3]，层 1 是 []。

4. **`Math/Fm83Return.lean:48至50`，公开辅助函数未限下标。** 原句：「从历史 `h` 的第 `i` 与 `i + 1` 项构造单步段。」
   替换：「按 `i` 与 `i+1` 取两个端价，各自越界时取 0，再构造单步段；`observedFrom` 只枚举有对应样本的下标。」
   依据：两个端价各用一次 `getD 0`；实算 `rawSeg [] 0` 的入口、出口都是 0。

5. **`Separation/Fm83Turn.lean:25至30`，成核不是规则给分的唯一前提。** 原句：「只要区间内存在可成核三段即返回 `some 0` 的块规则。」
   替换：「`rank` 只在 `i+3≤j≤xs.length` 且 [i,j) 内有可成核三段时给 `some 0`，否则给 `none`；`confirmed` 恒假。」
   依据：在四段的 `steps0_hW1` 上，下标 1 确能成核；以 0 起步，右界 4 得 `some 0`，右界 5 得 `none`。

6. **`Math/Fm84B31.lean:45`，价格段写成了笔。** 原句：「B-31：指定行情上，中枢核 [12,14]，向下出核力度 9 后回到核，向上出核力度 4，余下一笔仍在核外。」
   替换：「B-31：指定行情上，中枢核为 [12,14]。向下离开力度为 9，后续样本回核；向上离开力度为 4，余下的价格段从 16 到 15，终点仍在核外。」
   依据：第 24 至 43 行从点 K 线走 `klineOverlapBase`、`klineNormalize`、`priceRuns`，没有成笔调用。末段的原始下标为 8、9，回核谓词读取价样本。

7. **`Cases/Fm85AuthorCases.lean:9`，没有把给定的关系与补全的全序分开。** 原句：「第 54 课取陈述库给定的端点次序、触边关系与 18.5 元起点，按分构造前缀。」
   替换：「第 54 课取陈述库的 18.5 元起点、触边等式和不触核关系，另选与它们相容的整数分值补全端点次序，构造局部折线。」
   依据：026 的 AS1、AS2、AS5 给出 `g0=18.5`、`g2=d1`、`g4=d2` 与 `d3g3` 不触核，不给第 29 行整个全序。只将 `d4` 从 1843 改为 1845，即可反转它与 `d3=1844` 的次序；两窗口的核、离开段号 4 和两相接窗口都不变。

## 第 6 项：正文的范围与清单

8. **正文第 18 行，文件表漏一组。** 原单元格：「#2630，B-24」。替换：「#2630，B-24、B-32」。
   依据：`Math/Fm84EmptyTower.lean:6、25至31` 均点名 B-32；`silentExistenceByEmptyTower` 用静默规则使首块进展前件不触发。

9. **正文第 36 行后，补明 B-15 至 B-22 的手构输入。** 原段只有：「B-18 的结论限现行分类器；B-21 的三例限合法构造帧，同源规范两层塔上没有另核。」保留，补：
   「B-15、B-16 和 B-17 的跳核例共用手构单枢帧。B-16 对照的是在线信号与后验确认，未另算字面记录的后继是否转折。B-17 的趋势反模型有手构分解、读层器和只认指定前缀的分析器。B-18 两个正标签来自不同构造行情；三标签全假的例子在延拓账上定位转折。B-19 的两个完成块使用同一段表和切点，但手选不同首枢覆盖，两条切点行均不满足局部定尾。B-20 主档例手给层 2 和层 0 的帧；全称反例手给层 2、1、0 的帧并从行情求背驰与转折，不是从一座规范塔逐层抽取。B-21 手给前缀及延拓帧，W2 与 W3 的行情相同，低层前缀的开段状态不同。B-22 的两个完成块也是手选的。上述帧的类型核验账本与已列段的源坐标；它不保证规则满足全称接口律。`Fm83Consol.witnessRule`（含 W16）和 `Fm83Nest.rule` 实际不满足该律。」
   依据：`Fm83Consol:39至44、66至119`，`Fm83Return:61至70、91至148`，`Fm83Windows:40至87、184至190、285至301`，`Fm83Nest:21至22、76至105、111至136、143至175`，`Fm83NestLiteral:64至89、109至180`，`Fm83Turn:277至283、439至469`，`Fm83TrendKind:31至38`。实算 B-19 两臂首块尾候选均为 3 至 9，均非局部定尾；在空段表取 `i=j=0`，两条常值规则仍给 `some 1`、`some 0`，`checkStageInterfaceLaws` 均为假。此限制不能只写在 B-21。

10. **正文第 40 行，补明哪些塔是手构的，以及哪些塔局部规范。** 原段：「`Fm84TiedCuts.lean`：用的是忽略历史参数的常值抽取器与手构规则 `tieRule`，规则与塔的合法性在文件里证了。`Fm84Pending.lean` 的 `exactExtensionImage` 是 `abbrev`，不是定理。」保留，补：
   「B-24 的空塔是显式零行构造：总合法，局部规范当且仅当底层起点 0 没有候选。平局例手给切点 [[0,3]]，塔合法但不局部规范，尾 3、4 并列。B-26 手取线段基底空塔，并给分型基底一行 [0,9]；B-28 对向上延拓手给一行 [0,3,6,9]。后三座塔均已检查合法且局部规范，切点不是由分解算法输出的。」
   依据：`Fm84EmptyTower:18至42`、`Fm84TiedCuts:19至49`、`Fm84BasesAndRules:17至46`、`Fm84Pending:49至59`。后三座塔的（深度，合法，局部规范）分别为 (0,真,真)、(1,真,真)、(1,真,真)；平局塔为 (1,真,假)。

11. **正文第 41 行，补明判例数据来源与复算边界。** 原句：「输入是按判例库给的字面数值与相对序构造的合成序值，不是历史行情。九例里其余部分因缺分钟行情、图段表或末段内部数据没有重算。」
   替换：「026 保留 18.5 元起点和原文触边、不触核关系，其余分值及未定的端点次序由见证补全；两个三卖窗口均延至离开段，再读紧随的回试。031 保留 5386.39、5386.47，按前一个数是低点的条件构造两翼与高价；043 取 6124 起点及四段框架，其余价位是方向探针。它们都不是历史行情。其余部分未作原例回放：027、028 已有符号分解和对 g7 的作者陈述，未重建末段内部；真实交易日的图、分钟行情或 MACD 输入也不能由陈述还原。」
   依据：`Fm85AuthorCases:28至36、47至55、78至91、94至104` 与判例库 026 AS1/2/5/7/8、027 AS3至7、028 AS5至7、031 AS1、043 AS1/5。判例库未把 026 至 028 的内核陈述列成必须取得历史行情才能读取的资料。


第 4、7 项：在 Orb 的稀疏隔离检出以 Lean 4.36.0 对 15 个指定模块运行 `lake build --wfail`，成功。依赖先经 Lake 只读就绪检查，无需源码编译 Mathlib。49 次 `#print axioms`：23 条有三种白名单公理，15 条仅 propext 与 Quot.sound，9 条仅 propext，2 条无公理（`strengthenedPullbackClosure`、`countBoundary`）。十个禁用记号、整包导入 Mathlib、生产模块向 ChanTest 倒引均零命中。基线 formal_math 的 Lean 源中找不到 15 个新增命名空间的末名；托管 headers、build、env 对候选闭包通过。

第 6 项其余事实：15 个路径均为 A，逐文件 numstat 和 theorem 数同正文表，合计 2522 行、49 个公开 theorem（19、24、6），另有 3 个 abbrev、15 个 private theorem。37cb70ab 到 d5c0e1ae 的 formal_math 差分为空。正文给定的三份草稿提交、三份报告与路径均可读取；原报告结论分别为 BLOCK、PASS+NOTES、PASS+NOTES。逐字节比对结果见下，报告只用来核对历史转述，不作为本轮证明。

* 相同的 9 份：Fm83TrendKind；Fm84EmptyTower、Fm84TiedCuts、Fm84M14、Fm84BasesAndRules、Fm84Pending、Fm84B31、Fm84B37；Fm85AuthorCases。
* Fm83Consol、Fm83Turn、Fm83Windows 各只删除 2 行 set_option；Fm83Nest 另改了 W17a 文档，Fm83NestLiteral 另去掉未用的 hk；Fm83Return 只改文档，去掉 9 个旧限定前缀和两处旧编号。W17a 可在基线 ChanTest/Closeout2322Regressions.lean 的 Paper 命名空间第 1327 行定位；#2556 结论评论的右端裁定确为「保留现行，建议另加」。没有另发现定理陈述或证明变更。

专项裁定：

* B-20：两份证书均成立。第一份只用一个同时跳级且等跨度的例子分离两档，未分别隔离两个因素。第二份在固定行情与分析器上，以一条合法三层链反驳全称式。它既不否定存在式，也没提供全链逐层背驰的正例。
* B-17、B-22 的组目标均未完成。Return 的结论是特定反模型，Consol 明写不分类后继；TrendKind 测的是形态前景代理，不读取力度。B-37 证窗口内例及剥离升级和活性的边界反例，实际终结层未做，文件第 60、81 至 82 行已限制。三组没有把整组完成写成 Lean 结论。文档定位可再给 B-17、B-22 分别点明早晚保证未对照、非背驰类向上未检验。
* B-41：三组实例均为合成，未冒称历史回放。直接对读基线 kernel-cases.jsonl；026 的第 54 课作者归属、字面标尺、触边与回试见正本 054:20、24、32、34，均在第 76 行正文界前。031 的两数来自 081:30；043 的 6124、四段与方向口径分别对应 102:346、024:70，后者属作者答疑。15 文件的文档串没有「课:行」逐字引句。B-41 的局部结果、数据缺口及 026 补序另见第 5、6 项。
* B-31 没有证明自由记录的字面存在式；B-25 否定的是项目的非退化逐点同号加强式，不评经验效果。正文所列 B-27、30、33 至 35、39、40、43 至 46 没有新增对应文件；“不适用”按三票结论指本批不要求行情见证，不是要删除这些组的台账状态。B-23、36、38、42 在前序已有结论，不计入本 PR 的 49 条。

观察：任务书提到的「追平记录」不是这份 8881 字节 PR 正文中的标题；本轮只采用能与基线、头、runner 三者精确绑定的成功作业。主干已在绑定基线之后纳入 #2638 的 formal_lab，主干前进不是本轮阻断。
## 第 3 项：手构对象逐一核算

下表中的「定尾」是主干 `DeterministicBlocks rule depth steps marks`。它只检查本行，不是整塔的 `IsLocalCanonical`。表内各帧都有 `DivFrame` 的规则、层号、观测、时序及开段边界证书；`StageLedger.legal` 只证明该账本所选块合法，不能推出全称 `InterfaceLaws`。分析器把指定帧配给指定历史和层号，其自身没有「局部规范」这一类型字段。

|手构对象|实算层号、段数、切点、完成块数；定尾|
|:--|:--|
|Consol 单枢分解及 `oneFrame/analysis`|0，4，[0]，0；假。只认同一前缀。|
|Return 的 `stageT []/frameT`、`readerT 0 obsT`、`analyseT`|0，7，[0]，0；假。层 0 前九价匹配时 reader 拼观察段；analyse 只认完整等于 obsT 的层 0 前缀。|
|Return 的 `plainDecomp k xs`|深度恒为参数 k，零完成块、零登记枢，[0]。该行定尾当且仅当从 0 无候选。对相同七段 `bookT []`，k=0 有候选 3 为假，k=1 无候选为真。|
|Nest 的 `crossingFrame/absentLowerFrame/actualLowerFrame`|分别 (2,7)、(0,1)、(0,1)，均 [0]、零完成、定尾假。`missingLower/validLower` 共用上帧，低层唯一步的跨度从 [0,1] 换成 [8,9]。|
|Turn 的 W1、W3 低层帧|前缀 (0,4)，两条延拓各 (0,7)，均 [0]、零完成、定尾假。W2 低层前缀复用 W1 的 stage，将 opened 从 11 改成 none；其余用 W3。|
|Turn 的 W1、W3 大级帧|共用前缀 (1,7)，[0]，0；两份延拓各 (1,11)，[0,8,11]，2；定尾均假。W2/W3/W1 的分析器均只在 0、1 层和各自两条指定历史上返回帧；W1WithoutSmall 只换 W1 的低层前缀帧。|
|NestLiteral 的 `topPre/middlePre/middleFull` 与 `analyse`|分别 (2,7,[0],0)、(1,8,[0],0)、(1,12,[0,9,12],2)，定尾均假；层 0 转给 W1。顶层没有相应延拓帧。源区间认证针对帧中列出的段，不保证每个价样本都落在某个已列段内。|
|Windows 的 `finished false/true`、两种 `stage`|均为层 0、9 段、[0,9]、一个 [0,9) 完成块；定尾均假。两个 B-19 首枢按 window? 分别取 [0,3)、[0,4)，末枢均 [5,8)。用于 B-18 的 `frame/frameExtended` 都取短枢臂，opened 从 9 变 none。|
|Windows 的 W16、`directAnalysis`|前缀 (0,7,[0],0)，延拓 (0,10,[0,9],1)，定尾均假。后继实际扩张末枢；末枢与上涨完成块都止于 9。|
|TrendKind 的 `earlyBlock/lateBlock`|同一八段上手给 [0,6)、[0,8)，内含一个、两个从 window? 计算的枢，均有 Finished 的 inside、ordered、accounted 义务。没有构造 LevelTower，块本身无塔深度与整塔规范值。|
|EmptyTower、TiedCuts、BasesAndRules、Pending|空塔通式按 cuts=[] 代入 ValidDecomp、IsLocalCanonical。具体平局塔、线段空塔、分型塔、向上延拓塔依次为 ([[0,3]],真,假)、([],真,真)、([[0,9]],真,真)、([[0,3,6,9]],真,真)。|
|AuthorCases 三条手构段列|对 segs026、segs026Strict、segs043 分别重算相邻反向及 Zigzag 共端谓词，六个布尔都为真；PR 文件本身未附这三份证书。|

规则另核：`witnessRule` 的 rank 恒为 some 1、confirmed 恒真；`Fm83Nest.rule` 的 rank 恒为 some 0、confirmed 恒假；两者有上文空表反例。对 `anySeededRule` 另以 Lean 证明了全称 `InterfaceLaws`：有分必有界且成核，保序换价及对偶保持成核，恒不确认使延拓义务空真；这不是候选文件内已有的定理。`baseRule` 用基线 `sameLevel_zero_interfaceLaws` 核过。平局规则由候选内 `tieRuleInterfaceLaws` 全称证明。B-26、28、29、32 的 `carry`、`cleanSplitRule` 是主干规则，不是手填分数。

逐行情的观测值没有被自由标签替代：例如 B-20 的两个布尔由主干计算，B-31 的力度由 evalForce 计算、回核由模块内样本谓词计算；B-37 的区间来自实际构造的整数段。B-31 公设推论、B-24 一般存在式、B-37 对计数边界代入 9 与 10 的定理都按各自签名审，不把条件推论当行情见证。
## 49 条公开定理逐条核对
判「是」针对本条在票中所称的具体结果，不把局部证书计作整组已完成。序号、文件和行号取自绑定头。

**Fm85AuthorCases**
1. `case026_seed_and_touch`（第 40 行）：是。026 AS5：同一折线前 2 段无核，第 3 段成核 [1848,1849]，第 4 段延伸后核不变。
2. `case026_two_windows_at_g3`（第 49 行）：是。026 AS5/7/8/11：两个延到第 5 段的窗口都从段号 4 离开、经段号 5 回试到 g3；两核分别为 [1848,1849]、[1848,1848]。返回 4 是离开段号，不是 g3 的顶点下标。
3. `case026_as6_geometry_yes_formal_no`（第 60 行）：是。026 AS6：只降低 g2；主干事件、形状为真，首形状 2，时序 0+3≤2 为假，Center.thirdSellAt 为假。
4. `case026_as9_adjacent_windows`（第 72 行）：是。026 AS9：两次 window? 给 [1,4)、[4,7)，连接段为空；只核实例前件，未证明一般禁令。
5. `case031_as1_lows_do_not_locate_top`（第 89 行）：是。031 AS1/3：给定低点与两翼，改一根高价；经 klineNormalize、scanLocalFractals，顶的原始下标由 2 变 1。
6. `case043_as5_both_orientations_seed`（第 98 行）：是。043 AS5：整体收低的同一条四段折线，两种起笔的三段窗口均成核 [6121,6123]；只测接口。

**Fm83NestLiteral**
7. `b20_marketTraceChecks`（第 203 行）：是。同一路径、同一目标 12，三层记录分别为 (8,12,真,假)、(9,12,假,真)、(11,12,真,假)。布尔来自 DivOnline 与 TurnWithoutSameLevelDiv；中层的观察跨度是 [9,12]，指定力度后窗是 [7,12]。
8. `refute_b20_everyValidNestChainHasAllSameLevelDivProposal`（第 216 行）：是。用上一条具体链代入台账锁定的全称式本身，合法链不满足逐层同级背驰；没有否证存在式。

**Fm83Return**
9. `b17_trendNeedNotReturn`（第 180 行）：是。9 点前缀的 TrendDiv、DivOnline 真；最近枢核 [6,7]。时点 8 以后交替为 8、9，虽有四个列名的动力学条件，仍否定此模型的 DivReturnsToCenterHyp。不是 B-17 全组分离。

**Fm84B31**
10. `strengthenedPullbackClosure`（第 19 行）：是。对 D0 字面加强模型，依次用给定的单调、对称、跨时不变公设推出结论，是条件证明，不是把三条公设当行情观测。
11. `pairwiseFiniteSeparation`（第 46 行）：是。同一行情由点 K 线抽段、取核 [12,14]、evalForce 得 9 和 4；模块内 returned 对两段给真、假。
12. `pairwiseUpperSuffixOutside`（第 55 行）：是。同一十点历史以后以 15 延续；对每个 t>8，延续价高于 14。

**Fm84B37**
13. `seedCore`（第 35 行）：是。交替整数价的前三段经 window? 得核 [2,8]。
14. `countBoundary`（第 38 行）：是。把边界参数 9、10 传字面计数分类器，分别是窗口内、升级档；不是从行情检测到了升级。
15. `withinNineWindow`（第 57 行）：是。以第 n+3 段实际极值作区间，头九个中点为 5；证字面窗口存在式。
16. `refuteNoUpgradeBoundary`（第 61 行）：是。同一无限交替价，各次区间合法且中点始终不越界，直接否定去掉升级和活性的边界命题。
17. `endingGeometryDoesNotSupplyMonitor`（第 83 行）：是。行情 [2,8,2,8,2,12,10] 经主干抽段，正式第三类真；离开段符合震荡区间但中点未越界，回试中点越界但不符合震荡区间定义。
18. `midpointExitWithoutThird`（第 88 行）：是。末两价改为 16、8，回试触核且中点越界，正式第三类假；不是实际终结监控。

**Fm84EmptyTower**
19. `legacyExistenceByEmptyTower`（第 19 行）：是。任意规则、抽取器与历史均可用零行空塔满足旧式合法存在；不是现行进展式。
20. `silentExistenceByEmptyTower`（第 26 行）：是。静默规则无首尾候选，现行存在式的进展前件恒假，故空塔足够。
21. `emptyTowerCannotSupplyFirstCut`（第 34 行）：是。假设首块尾候选非空，空塔的头行为 none，不可能给出所要求首块。

**Fm84M14**
22. `twoPricesDifferentSigns`（第 20 行）：是。[0,1] 上对比细参 (3,4,3) 先算后采样与粗参 (1,2,2) 先采样后算，收盘柱不同号。
23. `proxyOnTwoPrices`（第 25 行）：是。相同两价和收盘对齐，主干 firstValue 代理给细柱正、粗柱零。
24. `refutePointwiseSignEquiv`（第 208 行）：是。k≥2、1≤fast<slow、sig>1。对任意候选合法细参，用末点脉冲使粗柱零、细柱正，否定字面逐点同号加强命题。

**Fm83Consol**
25. `b15_singleCenterConsolNotTrend`（第 126 行）：是。同一个单枢帧、同一力度窗，ConsolDiv 真，TrendDiv 假。
26. `b16_samePrefixDifferentConfirmation`（第 139 行）：是。固定在线为真的同一六价前缀，对 [8]、[12,8]、[10] 的后验确认依次真、假、假；不是三个后继走势标签。
27. `b16_postHocCannotBePrefixSignal`（第 147 行）：是。同一个前缀函数值不能同时等于两条后缀的相反确认值；函数作全称参数，不是自由确认标签。
28. `b16_confirmationUsesOwnReturnGuard`（第 155 行）：是。对任意后缀，从本例确认成立提取确认函数自己用过的越沿条件。
29. `b17_crossingNeedNotTouch`（第 170 行）：是。追加 5 跳过核，越沿确认真，DivTouchedCore 假；不是早晚保证的直接对照。

**Fm83Nest**
30. `b20_mainAndStrictSeparate`（第 179 行）：是。固定 validLower、同一历史与同一条 (2,0) 等跨度链，主档真、严格档假；另换 missingLower 后，下层无该跨度，主档为假。

**Fm83TrendKind**
31. `b22_formingAndFinishedSeparate`（第 43 行）：是。同一八段，手选 [0,6) 单枢与 [0,8) 双枢完成块，前景/分类为 真/盘整、假/上涨；不是检验非背驰类向上。

**Fm83Turn**
32. `wit_C3_smallDiv_not_implies_reverseThird`（第 286 行）：是。W1 小级触发真、反向三类假，两级前后帧都存在。
33. `wit_C3_smallDiv_and_reverseThird_both_true`（第 448 行）：是。W3 复用前缀，更换后缀与对应帧，两个判据同时真。
34. `wit_C3_reverseThird_not_implies_smallDiv`（第 473 行）：是。W2 使用 W3 行情，低级前缀无开段，反向三类真；对任意 small、turn，小级触发假。
35. `b18_finishedTurnWithoutThreeLabels`（第 495 行）：是。在延拓完成账上证相邻上涨、盘整与时点 12 的交界；指定大级比较窗的三个标签皆假。票称的事后反例成立，文档称在 12 已有两块则不是。
36. `b21_smallTriggerWithoutBigDivergence`（第 510 行）：是。同一个 W1，低级触发与大级无本级背驰转折均真，而反向三类标签假。
37. `b21_bigTurnWithoutSmallTrigger`（第 522 行）：是。保留行情及大级账，低级前缀换无开段帧，低级在线背驰与指定触发为假，大级无本级背驰转折仍真。

**Fm83Windows**
38. `b19_twoLegalDecompositions`（第 95 行）：是。同价同段、两种合法账本，均判上涨；前窗 [3,5]、[4,5]，后窗同为 [8,9]，divJudge 真、假。不是两座规范塔。
39. `b18_independentDivergentExit`（第 148 行）：是。短枢臂末枢截至原始 8；独立 c=[8,9]，追加 11 后在指定窗得 divergentExit。
40. `b18_directReversalWithoutIndependentExit`（第 347 行）：是。另一行情延拓后末枢覆盖原候选离开段，完成块与末枢同止；原窗 TrendDiv 假、reverseThird 真。不是与上一条同一行情。

**Fm84BasesAndRules**
41. `differentBasesDifferentFirstLayer`（第 26 行）：是。同一 12 根点 K，线段基底 0 段、分型直连 9 段；同一九段规则前者无候选、后者确认尾 9。
42. `differentBasesDifferentDepth`（第 43 行）：是。同一行情与规则的两座手构塔经 ValidDecomp 和 IsLocalCanonical 均为真，切点行数 0 与 1。
43. `differentRulesDifferentFirstCut`（第 50 行）：是。固定分型直连底层，检验 9 和 3 两个块尾：九段规则偏好 9，洁净三分偏好 3；不声称比较了三种规则。

**Fm84Pending**
44. `twoExtensionReads`（第 26 行）：是。同一八段前缀追加 0、1 后由 cleanSplitRule 实算；尾 3 的确认分别假、真，有限延拓样本像为这两项。
45. `currentReadNotConfirmed`（第 45 行）：是。用追加 1 改变当前布尔读数，否定主干全延拓不变性 Confirmed。
46. `completedCanonical`（第 57 行）：是。向上延拓的实际段表配手给切点，塔合法且局部规范，行恰为 [0,3,6,9]。

**Fm84TiedCuts**
47. `tieRuleInterfaceLaws`（第 37 行）：是。从 rankAt、恒假 confirmed 证明手构 tieRule 五条全称接口律。
48. `tiedFirstCuts`（第 47 行）：是。四段常值抽取的见证塔合法，主干 winners 恰为 [3,4]。
49. `existsWithoutCanonicalUnique`（第 52 行）：是。用同一规则与抽取器，合法首块满足存在式；在空历史的同一底层首尾并列，反证局部规范唯一规格。

发评前再读：头与正文均未变。正文 8881 字节，SHA-256 为 `9be2295e9f361412da59430026283eec8d330853bbf29612196a30eb6fdb1910`。远端 main（直接读 refs/heads/main）：`6ee0c9cdf6ba31283d94883f2830aa833cde8109`。
