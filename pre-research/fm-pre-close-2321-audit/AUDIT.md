# 票 #2321 独立核验

基线 f6012b17cb9b1f208b95c1fd444daa80a5776e47，取 git archive 中的 formal_math，Lean 4.36.0。本次核验不裁决关票。

1. 成立。原件在 logs/CloseoutKernelChecks.lean。开启 -DautoImplicit=false -DwarningAsError=true 原件退出 0；在逐字副本末尾追加 17 条 #print axioms，退出 0。m10_ex1_up/down/free、m10_ex2_up/down/free、witness_r7_w7c_nonunique 依赖 propext；r5_small_old_earlier_part1/part2、r5_small_old_later、r5_small_other_rules、witness_r1_head_stall、witness_r2_tail_stall、witness_r3_start_polarity、witness_r4_tie_changes_count、witness_r7_f6_and_w8a、witness_r9_broken_tail_abandoned 依赖 propext 和 Quot.sound。

3. 成立，补做穷举。Int 价位 0、1、2 的六种闭区间；长度 0 至 6 的每个有序串，含平价、重复与包含，原始下标为串中位置，均用 MergedBar.singleton。共 55,987 串，乘老笔、新笔、六根笔、disjointFractalPenRule newPenRule 与两种破平，共 447,896 次。按真实扫描分型数 n 取预算 2n²+1，直接对 penPivots 返回值再作 penRepair；未见可继续修补的输出。按相同在线锚点独立累计成功修补次数，上界实测 1；6,552 次发生一次修补。长度 0 至 6 对应运行数 8、48、288、1,728、10,368、62,208、373,248。不是任意长度或任意合并跨度的定理。Exhaustive.lean 解释执行退出 0。

12. 成立。历史见证文件列出 15 个 theorem sep_*；冻结主干无同名声明。原件试编退出 1，首错 469:18：Seg.mk 需 7 个显式字段，实际提供 3 个；646、1469 等处也用旧构造。旧文件比的是两套内嵌定义，改其类型适配与验证现行主干输出是两种不同交付。

独立有效域计数：上述串中相邻无包含的有 763 串，共 6,104 次，其中 1,976 次修补一步，未见预算不足。exhaustive.log 各列依次是根数、组合数、失败数、观察最大步数、非零步数组合数、无包含组合数、该子域最大步数、该子域非零步数组合数。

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
