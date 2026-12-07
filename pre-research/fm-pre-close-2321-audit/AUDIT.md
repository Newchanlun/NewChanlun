# 票 #2321 独立核验

工作目录：/Volumes/AgentStorage/fm/tmp/fm-pre-close-2321-audit/。原样附件 inventory/CLOSEOUT.md 的 SHA-256 为 e6d9b5ea393bf81de02b4a3e1eff9c742349b4540d7b23eeac65b034838f9193，inventory/CloseoutKernelChecks.lean 为 fcb86cf7d90544d427602f4dbf47550eb938962b295dd2eda4660739fc860318。

关键结论：599 行历史回归原件可重跑；子列定理已经独立证出；六根有限域穷举无预算反例；冻结表的 start、offset、boundary 需订正。

基线 f6012b17cb9b1f208b95c1fd444daa80a5776e47，取 git archive 中的 formal_math，Lean 4.36.0。本次核验不裁决关票。

1. 成立。原件在 logs/CloseoutKernelChecks.lean。开启 -DautoImplicit=false -DwarningAsError=true 原件退出 0；在逐字副本末尾追加 17 条 #print axioms，退出 0。m10_ex1_up/down/free、m10_ex2_up/down/free、witness_r7_w7c_nonunique 依赖 propext；r5_small_old_earlier_part1/part2、r5_small_old_later、r5_small_other_rules、witness_r1_head_stall、witness_r2_tail_stall、witness_r3_start_polarity、witness_r4_tie_changes_count、witness_r7_f6_and_w8a、witness_r9_broken_tail_abandoned 依赖 propext 和 Quot.sound。

2. 部分不成立。M10 的四组区间输出和两条双策略 IsInclusionFree 均成立。按低、高、来源首末、低高极值下标、原始根数排列，例一上行首根 (12,20,0,1,1,0,2)、下行 (10,18,0,1,0,1,2)，次根均 (11,19,2,2,2,2,1)；例二为 (13,20,0,2,2,0,3) 或 (10,17,0,2,0,2,3)，次根均 (15,22,3,3,3,3,1)。报告称「两条定理」应为六条。

七条 witness 依次核到如下：
* R-1：20 根的实际 penPivots 留 B@1(0)，parsePens 长度 0。扫描表去首，余 5 项成 ValidPenPair 链，饱和与不被压过均真，故有合法四笔备选。
* R-2：32 根保留 T@1(59)、B@5(16)、T@9(35)、B@13(8)，parsePens 长度 3。扫描表去前四项，余 5 项成链，不被压过为假。定理没有断言备选不饱和，原回归另证它通过饱和。
* R-3：两组 penPivots 输出分别是 B@1(16)、T@5(35)、B@9(8) 与 T@14(51)、B@18(24)。原文「前加 5 根前缀」应改为「以 5 根替换首根，净增 4 根」，16 根变 20 根。
* R-4：F4 上 parsePens 取早 1 笔、取晚 2 笔，penPivots 的中心分别是 [1,5]、[2,6,10]。
* R-7 第一条：W7c 的两条不同候选链各过 ValidPenPair、penChoicesSaturated、penChainUndominated；不是解析器返回两解。第二条：F6 的两条同首候选链亦如此，另证 W8a 无状态、W8c 为向上延伸。
* R-9：23 根的保留中心 [6,9,13]，B@17(0) 在扫描表中，实返向下构造。作者的定理并不直接断言 K5 的内步。本审 R9Tracking.lean 另证处理中心 17 前后实际栈相等、与中心 9 的边关开关时成立、开开关时不成立。原注「栈底 B@6」不准确：在线栈底簇的 first 在 4，laterRev 含中心 6；6 是输出链选中的同价成员。开关查分型区间两端严格同向，不要求区间没有交集。
* 上述计算使用主干定义，没有影子解析器。F1、F2、F3a/b、F4、F6、F7、F9 的价格数据与裁定相符，F7、F9 在被审文件中用于步数而非完整历史性质。W6a/b、W7a/b/c、W8a 与历史见证数据相符，W8c 与裁定第四节相符。被审文件无 F5、W8b、W8d；裁定未列名 F8。exR9 是另构的 23 根，不是裁定 F9 的 10 根。两个 tieDrop 样本照星号重构，不是原回归的点价串。故「覆盖 F1 至 F9、W6 至 W8」应按实列名。
* R-5 的 28 组是 16+6+6 个三元组。n 指扫描分型数。repairStepsToFixpoint 从真实折栈锚链开始，每获 some ys 算一步，首次 none 算零，预算恰为零时仍检查是否可修。定理逐项比较 (n,2n²+1,some k,两项检查的合取) 而非仅证较小燃料的输出相等。步数 0、1、2 均实有，报告这句成立。

3. 成立，补做穷举。Int 价位 0、1、2 的六种闭区间；长度 0 至 6 的每个有序串，含平价、重复与包含，原始下标为串中位置，均用 MergedBar.singleton。共 55,987 串，乘老笔、新笔、六根笔、disjointFractalPenRule newPenRule 与两种破平，共 447,896 次。按真实扫描分型数 n 取预算 2n²+1，直接对 penPivots 返回值再作 penRepair；未见可继续修补的输出。按相同在线锚点独立累计成功修补次数，上界实测 1；6,552 次发生一次修补。长度 0 至 6 对应运行数 8、48、288、1,728、10,368、62,208、373,248。不是任意长度或任意合并跨度的定理。Exhaustive.lean 解释执行退出 0。

独立有效域计数：上述串中相邻无包含的有 763 串，共 6,104 次，其中 1,976 次修补一步，未见预算不足。exhaustive.log 各列依次是根数、组合数、失败数、观察最大步数、非零步数组合数、无包含组合数、该子域最大步数、该子域非零步数组合数。

4. 计数成立。重数对撞矩阵的 41 个编号行，各模块的（等价，分离，未定）为 (4,2,0)、(5,2,0)、(6,4,2)、(5,4,0)、(3,3,1)，合计 (23,15,3)。十对抽查：
* 2 MergedBar：等价的比较域是规范化输出，甲手造失配 rawCount 的对象不在此域；无分离定理，融合取乙。3 hasInclusion：等价，无分离定理，两侧都是双向包含的析取。
* 8 classifyTriple：分离，sep_classifyTriple_domain_and_dual，取乙的域外 none。12 RetainedFractal：分离，sep_retainedFractal_shared_bar，取乙的前驱及不共根证明。
* 18 disjointFractalPenRule：分离，sep_disjointFractalPenRule_default，取乙的规则修饰器。22 parsePens：未定 U-1，sep_parsePens_tie_break、sep_parsePens_contradiction_backtrack、sep_parsePens_nonunique_saturated；裁为在线保首极值、多步严格反证、默认取早。
* 25 penOnlineState：未定 U-2，sep_penOnlineState_empty_and_sticky；裁为无保留分型返 none，突破改取 back，阶段看末根的严格极值。30 stdFeatureSeq：分离，sep_stdFeatureSeq_cascade_inclusion，取乙递归消包含。
* 38 segmentBase：分离，sep_segmentBase_end_to_end，融合取显式策略、规则、起点及段配置，裁定 §6.2 保持。40 klineOverlapBase：未定 U-3，sep_fractalDirect_and_klineOverlap，裁为先消包含、两端严格才定向。23 项等价是对撞官的静态分类，不是 23 个 Lean 证明。

5. 成立。直接读取两个提交的五份 Git blob，用列首命令抽取结构、归纳类型、定义、缩写和定理，where 附属函数计入父声明；跳过注释，按名比对命令正文。旧 8+13+22+24+13=80，新 8+13+22+31+13=87。缺 0，改 6，增 7。除 Segment 外四文件 Git 无差异。新增 segment_ends_inside、alternateRanges_ends_inside、observeBreakMain、splicePen?、markFirstAbsorb、editConfirmOnce、atTimeMain。775 是该命名空间含生成声明的锁项数，不能用作手写声明总数。

6. 成立。#2296 的 #2451（525dc7f3eb）移植五文件。六处本体改动如下：
* #2493 研究、#2500 实施、#2518（69364358c2）：Segment.toSeg 保留首笔起点与末笔终点及界内证书；alternateRanges 只有区间输入，依方向代填端价；parseSegments 用 go 交替赋 dir，保留 toSeg 的真实端价。
* #2474 研究、#2517 实施、#2522（3f3b46c4e0）：segmentBreak 在 .main 调 observeBreakMain，无缺口先查撤回，有缺口同笔先查双信号；nextSegment 的 .main 取首次可确认前缀，同前缀先试较短候选；segmentTrace 的 .main 在工作笔列上有条件地并笔，按 pos 投回原列。其余三配置保留旧观察与枚举路径。#2519（5695538d0d）与 #2526（1706824f4e）是证明与回归，不是这六处的改码提交。

7. 部分不成立。Kline:15,60,72 由调用者给 initial，首个非包含步后用实际方向。Instance:54,73,128 的三个 K 线基底传入 policy；未见省略 policy 自选向上的公开生产入口。调用者可固定方向：ChanTest/SegLandWitnesses:54 的 pensOfInt、SegLandCases:42 的 pensOfRat 明填向上，ChanTest/PenBridge:122 明测两个方向会产生不同单笔。不能把「无缺省形参」写成「调用处均不固定方向」。

PenBridge:116、143 的 connectPivots_isChain_links、parsePens_isChain_links 证相邻两笔前止等于后起；:57 的 penLinks 不含「前笔止点的 previous 等于前笔起点」，后者来自 Pen.linked。:505 penPivots_isChain_validPenPair 证相邻端点满足规则；:561 connectPivots_advances_and_length 以有效端点链为前提，证严格推进与长度等于尾表长度；:593 parsePens_length_eq 证笔数等于端点数减一。按产出、扫描、链、子列和成员陈述检查冻结源码，未找到已有的一般子列证明。

本审已证 AuditSublist.penPivots_sublist：对任意 P、[LinearOrder P]、规则 r、合并列 bs、策略 tie，(penPivots r bs tie).Sublist (scanLocalFractals bs)。没有无包含假设。证明先保留每个栈成员和每次修补的来源，再由合法边严格递增、扫描顺序严格递增得到保序子列。Sublist.lean SHA-256 4f6b3e270268aecf570731b954b86e150199260a95cabffe4c3f2870ab3e073c，退出 0，公理 propext、Classical.choice、Quot.sound。位置是审阅目录，不是冻结主干。

8. 「裁定原文照录」不成立。报告合并事项、见证、建议三列，多数事项大意相符，但 R-6 漏「第二、四节」，R-8 压缩了 badRewind 的条件及判定方向，R-9 漏「4.3 末段」。以下为 cafc9adeed 裁定 629 至 638 行，三列分别为事项、见证、建议：

| R-1 | 首端滞留：首极性的全局极值接不上任何笔时，输出长期为零笔 | F1 | 写入冻结说明；在 `Chan/Audit` 设一条对照臂量化其发生频率 |
| R-2 | 尾端滞留：尾端被一个过近的反向极值遮住时，其后的合法笔都落在链外 | F2 | 同上 |
| R-3 | 起点极性依赖：多给一段更早的历史可以翻转后段的取舍 | F3a、F3b | 写入冻结说明；`parsePens` 的文档串写明 INV-P1 至 INV-P3 |
| R-4 | 破平策略可以改变笔数 | F4 | 已并入 M-6 的文档串；下游不得假设笔数与破平无关 |
| R-5 | `saturatePivots` 的 `2n²+1` 预算只有数值证据 | 无反例 | 列为证明义务；若预算耗尽，函数会静默返回未饱和的链，INV-1 随之失效 |
| R-6 | 待证定理清单：INV-1、INV-2、INV-P1 至 INV-P3、T-U1-2、`penOnlineState` 的 `none` 判据 | 第二、四节 | 进入 `#2296` 之后的证明阶段 |
| R-7 | 字面命题归档：`077:40` 的全称唯一性（`W7c`、F6 证伪）；`091:28` 的任何当下（首个分型之前不成立）；`077:44` 的笔误 | `W7c`、F6、`W8a` | 归 `Chan/Audit/Literal` |
| R-8 | R1 至 R3 回归锁的原始数据本工位未能读取。本文的星号案例是重构 | 3.4 的表 | 主控用原脚本复核三点：`tieDropEarlier` 的零笔孤点应被 S⁺ 拒绝；`badRewind` 的截断后缀若其首端压过全部弃笔的同性端点，S⁺ 不拒绝，属预期；M-3 之后 `penOnlineState` 的期望值在尾端被突破的案例上会变 |
| R-9 | `penOnlineState` 在尾端被突破且新分型被解析核放弃时的方向 | 4.3 末段 | 约定已给出，备查 |
| R-10 | 带不相交开关的规则未纳入 T-U1-2 | 2.3 | 证明阶段另行处理 |

9. 状态部分成立。
* R-1、R-2：见证成立；未找到主干频率对照臂或冻结说明。未交付的是测量与告知，不是已裁定要修的解析缺陷。
* R-3：Pen:272 至 276 确实记栈底极性、严格更优替换及首极性的全局最优极值。R-4：Pen:126 至 128 确实记 F4 的一笔与两笔。裁定第 230 行另要求四类边界写进冻结说明，不能将文档串等同冻结登记。
* R-5：有燃料的函数按 Nat 递减终止；缺的是实际锚链用足预算后的不动点，以及与声明式饱和的关系。预算用完直接返回，不等于一定返回未饱和链。
* R-6：裁定 137 至 142、185、210 至 214、428 行：INV-1 是输出合法、满足旧 S 和强化 S⁺、非空分型集上输出非空、连接不截断；INV-2 是对偶输入的输出等于输出的对偶；INV-P1 是栈底帧性质等于第一局部分型的性质；INV-P2 是栈底只被同性质且严格更优者替换；INV-P3 是输出链含首极性的全历史最优极值，可等值。T-U1-2 的前提是无包含、开关为假、按位置的相邻局部分型均满足 E，结论是满足旧 S 的分解恰为全表，且全表满足 S⁺。状态判据是 none、保留分型空、局部分型空三者等价。固定主干中，报告所指已证的两个 INV-1 性质（合法相邻边、连接不截断）成立；不截断不是 ValidPenDecomp 的合取项。未检出其余上述一般定理。本次新增的子列定理在主干之外。
* R-7：Literal 的四个文件中，077:44 有 PenAndSegment:378、389、400 的两情形及其互斥穷尽字面命题；不是已证的否证。未找到 077:40 全称分解唯一、091:28 任何历史都有方向这两个字面声明。
* R-8：git ls-remote 取得 730 个分支头，逐个查树名（跳过禁入的 formal 目录）；镜像头从其自身检出读取。本票两 evidence、decl、audit、两 blind、pack、main 均无原文件名。在所查分支头没有同名文件，不能推出从未提交、没有异名副本或本机原件不存在。
* 本机找回评论 9 所指原件 /Volumes/AgentStorage/fm/tmp/fm10d-base-evidence-fable/Fm10dRegression.lean，599 行，SHA-256 a29a2ad8b66dfc8c09cb2ced0c0282bf17cdbec009be705ffa30d4a618393a31 与评论完整一致。未改源码，在 34e0523776 与 f6012b17 上编译均退出 0，92 个 theorem/example。用同一文件对裁定前 261e5fa0bc 编译退出 1，12 处报错在 471、475、482、491、508、511、512、513、523、549、554、583 行。原 tieDropEarlier/Later 是 11/9 根点价，星号重构是 8/7 根定宽区间；原孤点均拒。原 badRewind 与带 B0 的指定后缀拒，三组一端等值的指定链仍合法。W8c 与 W8d 的第 13 至 15 根期望向上延伸；这是可重跑的原件，不是只剩摘要。
* R-9：代码先判是否突破再判阶段。Pen:309 至 312 的文档串记一般突破规则，没有单列突破者被 K5 放弃的子情形。R-10：未检出开关为真的相应一般证明或反例。若陈述为 T-U1-2 的扩展，要保留原命题的无包含前提，并区分旧 S 与现行 S⁺，不能悄悄只问现行 ValidPenDecomp 的唯一性。

10. 成立，限这五个具体事实。HISTORY 的 B-7、B-36、B-42 在 11、36、39 行；formalization.yaml 相应条目起于 460、2121、2424 行。B-7 记等值归属留白、回溯与新老笔间隔；B-36 记站稳边沿与成笔有别；B-42 记 077:44 笔误。另 B-6 提到「任意破平策略」的共端几何与线段燃料；不是破平会改笔数。按语义查两台账，未找到首端零笔但后段成链、尾端遗漏后续合法链、前置历史翻转输出、取早一笔取晚两笔、突破者遭放弃后仍报 back 这五项冻结登记。

11. 「第 4 节已清点其余事项」不完整。应按性质分开：
* 裁定 230、249 行：四类现象必须进入冻结说明，包括 R-4。128 行的代码文档满足 M-6，不替代冻结说明。
* 裁定 387 行：「回归锁因此应分两层：谓词层锁 3.4 表里前三行，解析层锁其余各行。」这与恢复 599 行原数据不是同一事项。评论 7 第 4 项、评论 9 的 R-8 三项列了历史锁；原件可运行，但未见其以同名文件进主干。
* 裁定 428、475 至 478、501 行：none 判据有「保留分型空」这个中间条件；等值触及不破，破平可改阶段；算法以无包含为理论前提，after 为空在合法来源上不可达是另一个陈述。文档已记前提、等值与一般突破，不应把逐例状态核算写成这几条的一般证明。
* 裁定 329 至 333、450、501、556、565 至 567 行：S⁺ 蕴含旧 S、谓词对偶、合法解存在、在线状态对偶、翻转开头策略后的 K 线基底对偶，以及 rangeStep 修改不改变两个实际调用者输出，有推理或有限测试记录；与 INV-2「所选链对偶」不是同一命题。这些是证据边界，不自动增加票面验收项。
* 裁定 688、695 行：三个条文草案当时未编；穷举限 6 分型/4 价档，随机至 22 分型。旧实验为 Python 移植，不是当前实现的定理。原文件现在在融合稿和主干均通过，不能倒推历史上已编译。
* 对撞 283 至 284、296、332、337 行：无包含的一般保持性、合法域内乙稿单端条件加包络蕴含双端严格，以及全域序对偶/时间反演，是静态推演或蓝图，不是逐点 Lean 证明。若将来恢复 pending 须区分外包与延迟重算，这是条件性设计备注，主干没有第三态。
* 对撞 338、339、344 行的三项待裁现已由 U-1 至 U-3 处置。评论 6 的 B-1/B-2、评论 7 的 B-1-R2、O-2、评论 7/8 的待裁与待 #2296 冻结，是历史阶段门；不能将已处理的回溯修正和仍欠的证明、台账混列。
* 手册 §3.4 的等价、分离、未定与归档要求在报告第 1、5、6 节有部分提及，第 4 节未区分：手册的未定是界内无分离路径，对撞的 U-1 至 U-3 却已有见证、未定的是选型；手册分离要求有界穷举的最小路径，对撞第 12 行自述手算；错误案与真歧义的目的地分别是 ChanTest 与 Chan/Audit/Separation 加台账。不能把 15 条有限定理视为三个程序条件均已履行。手册是过程对照，不升格为新票面。

12. 成立。历史见证文件列出 15 个 theorem sep_*；冻结主干无同名声明。原件试编退出 1，首错 469:18：Seg.mk 需 7 个显式字段，实际提供 3 个；646、1469 等处也用旧构造。旧文件比的是两套内嵌定义，改其类型适配与验证现行主干输出是两种不同交付。

13. 分离见证逐条改写。每条旧定理原形都在两份副本间作比较，这一层属于 (i)。以下按有决策价值的具体路径另判；不把落选稿取值与主干不同误算为后续票推翻。表中省略共同前缀 sep_，段/笔五元组依次是方向、区间低、区间高、来源首、来源末。Regression.lean 中的 w*_ok 为完整陈述，在固定主干与 34e0523776 各编译退出 0；SHA-256 21babe241bfb76ebb2cf1b2900527cf1d0fbcf01de13bdaf75cac2ff5a6ceec1。

|序|旧定理|路径分类及已通过的主干断言|
|---:|---|---|
|1|klineNormalize_pending|(ii) W1 上/下各 2 根；pending 分支无主干对应。|
|2|classifyTriple_domain_and_dual|(ii) W2 全等、相应对偶、混合包含三例均 none。|
|3|retainedFractal_shared_bar|(ii) W3 两端点不满足异性且隔三的合取，不存在带该前驱的第二个 RetainedFractal。|
|4|disjointFractalPenRule_default|(ii) W4 默认修饰器 0 笔，修饰 ⟨3,0,false⟩ 为 1 笔。|
|5|validPenPair_envelope_and_dual|(ii) W5a 真实中途下破被拒；W5b 空包络隔离实验的乙稿两个真值已失效，属 (iii) 的值变更，但发生于融合而非 #2517。现行原序与对偶均假，仍对称。|
|6|validPenDecomp_empty_and_skip|(ii) W6a 空链、W6b 跳过中间两点的链，现行 S⁺ 都拒。|
|7|parsePens_tie_break|(ii) W7a 早取 (上,0,14,1,9)，晚取 (上,0,14,5,9)。|
|8|parsePens_contradiction_backtrack|(ii) W7b 现取 (下,12,25,7,11)。|
|9|parsePens_nonunique_saturated|(ii) W7c 两候选都满足完整 ValidPenDecomp，默认实际取 (上,0,20,1,11)。|
|10|penOnlineState_empty_and_sticky|(ii) W8a 为 none，W8b 为 some 向上延伸，综合了两稿不同的部分。|
|11|stdFeatureSeq_cascade_inclusion|(ii) W10 单个元素，区间 [12,20]、跨度 [1,5]。|
|12|segment_forward_and_parse|(ii) W9 主配置 [(上,0,20,1,21)]，anyThreePens/eachTurningPoint 为 [(上,0,20,1,13),(下,10,20,13,25)]；thirdPenBreaksFirst/extremeVertex 在 W12c 为 [(上,0,20,1,37)]。W11 拒构段；W12a/b/c 主配置各一段，分别 (上,5,20,1,13)、(上,0,30,1,37)、(上,0,20,1,37)。|
|13|segmentBase_end_to_end|(ii) W13 原始点价经 segmentBase 向上开头、其余缺省，得 [(上,5,20,1,13)]。|
|14|fractalDirect_and_klineOverlap|(ii) W14 两策略直连 2/1 段；W15 两策略重叠基底均空，不取乙稿的两段。|
|15|tickBase_flat_span|(ii) W16a [(上,10,15,0,2)]；W16b [(上,10,15,0,2),(下,12,15,2,3)]。|

没有一条因为包含旧命名空间就不能提取单侧回归。上述 W9、W12、W13 在五元组投影上的结果没有因 SegLand 改写而失效；它们不检查新增 entry/exit，也不证明新旧算法在别的输入上等价。原 15 条双稿比较仍有区别于这些回归的档案价值。

14. 六条不是六项事实冲突。2026-11-28 UTC，乙提交 02:48:29（ea71754a86），甲 02:58:25（1fd3f0fe5e），封存评论 4 于 02:59:34 创建及更新。GitHub GraphQL 的 lastEditedAt=null、includesCreatedEdit=false。对撞报告 03:18:05、评论 5 于 03:18:17。两个远端头与封存 SHA 匹配；创建及提交时间戳不证明首次推送时间，也不排除中途移走又指回。
* ① 评论 5「将先行……合成……（14 条 decide 分离定理）」是计划；评论 6「15 条分离定理……覆盖 W1 至 W16」与文件吻合。实有 15 条，证法含 decide、cbv、rfl、simp，W13 单列。这是计划与交付差异。
* ② 评论 7「2n^2 + 1 势能界保证必终止且满足 ValidPenDecomp」强于证据。Pen:254 的燃料递归会终止；燃料足够、真实输出总满足 S⁺ 才是未证处。
* ③ 评论 9 原话是「登记留待 #2296 冻结前/证明阶段项（不阻断本步）」下的「含 Pen.lean:249-251 saturatePivots 2n²+1 预算注释改为待证义务（R-5）」，不是声称已经改完。两版 249 至 251 行原文：

```lean
  -- 候选按同类极值及破平顺序各取 1..n 的秩，每个端点计 n + 秩。
  -- 择优替换严格增秩；细分增加两项；扩展新增一项且至多让一个旧端点降 n-1 秩。
  -- 每次修补总分严格增加，而链无重复、至多 n 项，总分不超过 2n²。
```
* ④ 评论 9「核内回归 Fm10dRegression.lean（599 行……）……exit 0」属实，原件与回跑见第 9 项。评论并未声称推过该文件。
* ⑤ 票面原句「分离路径入库」，评论 6 给的是 audit/fm10d-collision 的远端坐标，不是 main。历史入远端成立；按必须入 main 的口径未满足。W2 交接明确「只移植 39 个业务模块」。不能据此倒推票面已定义入库等于入 main。
* ⑥ 评论 3「先登记双方统一输入与盲写简报」实际是摘要，非 §3.4 固定模板逐字原文；实际下发文本未核实。对撞第 12 行「全量静态语义推演与有限整数模型逐步骤手算复核」，不是手册 §3.3/3.4 的 Lean 等价证明；手册指定 Sol，对撞元数据和评论 5 登记 Gemini Neon。是过程偏离，不是 23 项等价都假的证据。

15. 第 7 节六组声明存在，冻结表不完整。逐行：
* M10 initial 是调用者传入的 Dir，无缺省；四个入口及测试固定实参见第 7 项。
* M12 三个常值 old=(4,0,false)、new=(3,3,false)、six=(3,4,false)，第四个是函数 disjointFractalPenRule，可修饰任意 PenRule，默认修饰 new。ValidPenPair、penChoicesSaturated、penChainUndominated、ValidPenDecomp 也收规则。
* M12 PenTiePolicy 两个构造子都没有「默认构造」；是三个函数的 tie 形参缺省取 preferEarlier。segmentBase 内部省略 tie，不向调用者暴露它。
* M13 BreakConfirmRule={thirdPenBreaksFirst,anyThreePens}，PivotRule={eachTurningPoint,extremeVertex}。两者笛卡尔积四种，第一项各取第一个即 .main，按整个配置分派，不是四路均独立拨两个开关。segmentBreak、nextSegment、segmentTrace、parseSegments 显式收 cfg；segmentBase 才给 cfg 缺省。SegMin 与双端严格确认笔并入在 B-6 有文字登记，不是这四种配置的构造子。
* M13/M14 起点：segmentTrace:414、parseSegments:495 的 start 是必填；segmentBase:54 的 start 才默认 0。
* M14 BaseTag={segments,directFractals,klineOverlap,ticks}，BaseLevel、BaseOutput、BaseInterface 由 tag 索引；四个具名基底并列，线段为文档所称主线默认，不是 BaseTag 有缺省形参。范围止于 tickBase 的实现，实际文件 140 行。
* 五模块公开顶层定义共有 7 个函数、9 个带缺省值的形参位置：Pen:36 disjointFractalPenRule.rule:=newPenRule；Pen:146/280/316 penPivots.tie、parsePens.tie、penOnlineState.tie 各 :=.preferEarlier；Segment:63 featureSeq.offset:=0；Segment:88 stdFeatureSeq.boundary:=none；Instance:54 至 55 segmentBase.r:=oldPenRule、start:=0、cfg:=.main。有 boundary 时分界两侧分别标准化，无时整列标准化。
* 枚举输入与算法状态不要当成待选教义。mergePair、featureSeq、pushFeature、stdFeatureSeq、advances、recentFeatureTurn、observeBreak、observeBreakMain、segmentBreak、isExtremeVertex、markFirstAbsorb、alternateRanges 等按显式 Dir 计算；两个观察器显式接收 SegTermKind 与 firstTurn/secondTurn 状态，segmentOfPens 接收 Option SegTermKind。TripleKind、FractalKind、PenPhase 和 SegTermKind 的结果标签不是新增策略。反过来，stdFeatureSeq.boundary 确实改变是否跨界合并，不能从接口清单略去。

## 主控引用时的替换

1. 「回归脚本仅留过本地构建摘要」改为「本机找回与评论 9 摘要相同的原件，融合稿和冻结主干各通过 92 个断言；所查远端树没有同名文件」。
2. 「封存后零改稿」改为「封存评论未编辑，现存盲写头与封存值相同；首次推送时点及中间移动未核实」。
3. 「评论 9 说已修改预算注释」改为「评论 9 登记待改；冻结基线仍保留势能论证」。与 599 行文件未入主干一样，这不是评论虚报完成。
4. 「无终止性定理」改为「有燃料递归会停；未找到一般预算足够达到不动点的证明」。燃料归零不等于必然未饱和。
5. 「F3b 前加五根」「覆盖 F1 至 F9、W6 至 W8」「栈底 B@6」分别按第 2 项替换。R-1、R-2 的「仍未解决」须指明缺冻结登记及发生率，不宜写成待修解析器。
6. 「共端定理还证前驱字段」「连接定理尚缺」改为「前驱字段来自 Pen.linked；主干缺一般子列定理，独审核验目录现有已编译证明」。
7. 「三个函数的 start 默认 0」改为「segmentBase 默认 0；另外两个必填」。补列规则修饰器、offset、boundary、cfg 的缺省值。
8. 「裁定原文照录」改为「合并摘述」或直接用原表。R-10 的提问保留无包含前提和 S/S⁺ 区别。
9. 「分离路径未入库」「因为 SegLand 改写，旧见证已被取代」分别改为「旧定理在远端审计分支，不在冻结主干」「旧文件因构造器变更不能直接编；有限分离路径的主干投影可分别验，W5b 值变化早于 SegLand」。26 组是 segmentTrace 的切点与终结方式判例（9 组原文依据、17 组派生），不是对历史 M-1 至 M-4 改前改后的普遍端到端等价证明。
10. 23 项等价与三项未定是对撞矩阵分类。不要把它们写成双方定义在任意手造输入上已证等价，或手册的「穷举无分离路径」。把「两条 M10 定理」改为「六条」。
11. 「Instance 的八项均不依赖已改 Seg」应限于文本未改：BaseOutput.seq 的类型 AltSeq 含 Seg，BaseInterface.build 返回 BaseOutput，载体变化会传导。

未核实首次推送及双方实际收到的简报，未检查历史所有提交或禁入目录中的异名归档；未把有限实验当作一般预算、唯一性或对偶定理。未作关票决定。
