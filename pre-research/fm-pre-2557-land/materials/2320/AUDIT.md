# 票 #2320 独立核验

基线 55337a31d0c7a8e8c32a77a78b2c1ce4126cf8df；远端 main 在本次开始时为 f6012b17cb9b1f208b95c1fd444daa80a5776e47。

1. 成立。原文件 SHA-256 为 4fc87cc9952105f9b34c59226862fa36307846786a79473d3e028caea12922b2；从指定提交导出 formal_math，逐依赖编译，用 Lean 4.36.0、-DautoImplicit=false -DwarningAsError=true 编译原文件，退出 0。F2、F3、F4、F7 的 #print axioms 分别均为 propext、Quot.sound。
2. 报告未区分依赖字段，按整对象读不成立。F2 两个构造使用相同规则、步骤、切点和同一账本项，区别是收笔函数，末字段是随之换类型的证明。定理正文显式比较深度、步骤、切点和一买结果，没显式比较规则与账本。F3、F7 在原始段数据上各只改第 3 号段的 dir；不是整个分解仅此一字段不同。F3 重建依赖 steps 的账本；F7 还在中枢 more 中存入改向后的触边段。两例固定有关位置的收笔与净价。F4 的 r 确为主干 carryNineRule CarryNineParams.default。见证注释中回抽 [25,30]、再延拓三段、后枢 [18,35] 应分别改为 [22,30]、两段、[18,30]；追加价格上界均为 30。定理证明给定输入的选优翻转，不是任意普通块均不可确认的反定理。
3. 固定塔取出的分解不会发生 F2 式任填。Reachability.lean 的 fromTowerClosing 对 Int 价格、任意深度、任意认证回调证明，成功返回必有 d.closingDir? = t.closingDir? k。深度一读取 cuts[0][i+1] 所示底层边界左段。方向分歧在真实规范塔上可达：价格点 10,20,10,20,10,20,10,12,5,8,4，底层是共端 Zigzag，sameLevelSearchLeadRule 0 noCapRule，规范且合法的切点 [0,3,6,10]。由 ofTowerStage? 成功返回的深度一账本，第三个粗段为底层 [6,10)，起笔上、收笔下、净价下。cut=3 当前震荡买为假，保持其余条件而改读收笔或净价都为真。该例不含完成趋势，一买翻转由下面的独立趋势例证明。编译退出 0。
4. 成立，有条件。CarryNine.lean:181 至 186 的定义直接推出 rank=some 0 且 atCarryCap=false 时 confirmed=false；九段相对于首核，不是相对于输入总长。InterfaceLaws.lean:1481 的 carryNine_stable 证明已确认块在延拓后仍占优，不是这条否定命题。在 Chan/Proofs 中未定位单列该否定命题的定理。
5. 成立。两棵提交树的同路径 17 文件，剥离嵌套块注释及行注释，按顶层命令边界、命名空间与声明标识符配对，比较除空白外的源码；不计自动生成字段投影、构造子、匿名实例。共 183，缺失 0，直接改 12。九份文件逐字不变。逐文件读数见随附比对表。
6. 12 项直接修改的提交归因成立，联动说明有下述订正。#2296 / #2451 / 525dc7f3eb：thirdAt 加五段门及最早形态，firstBreakOrExpand? 引用正式第三类事件并收紧扩展支，thirdGeometry 去掉四段放行，thirdPoint 去掉阶段旁路，expandsWith、classifyTrend 分别改用 Z 段外缘判扩展、趋势。#2486 / #2488 / e309b4600e：IsLocalCanonical 塔顶查起点 0。#2500 / #2518 / 69364358c2：Seg 存两价两证，dualSeg 对偶两价，Seg.mapEmb 换价，BlockRule.coarsen 保留首入末出，DirectedEndpoints 绑定并改按净价定向。构造助手先由 #2512 / 56f70b38e3 引入。联动抽核 thirdBuyAt、thirdSellAt、departureIndex? 直接到 thirdAt，destroyed 经 departureIndex?；isThirdBuy、isPseudoThirdSell 直接到 thirdPoint。调用分直接与传递。firstPoint、Stage.ascend、dualAltSeq 等同样存在传递依赖，19 不是全图计数。
7. 两个新规则文件成立，若理解为新增声明清单则不完整。原 17 文件新增八项：Seg.priceDir?、Seg.ofBounds、zSegs、zZone、thirdShapeAt、firstShapeIndex?、coarsen_ends_inside（公开定理）、DirectedEndpoints.fromSeg。报告散见这些名字。另两文件除两条规则外，CleanSplit 还有 cleanNineAt、isCleanNineUpgradeAt、CleanSplitState、stepCleanSplitState、walkCleanSplitState、evalCleanSplitState、cleanSplitClass、cleanSplitScore、cleanSplitConfirmed。不能将两个文件描述成仅增加两项声明。
8. 数量成立，证明方式与零的范围需订正。30 条具名 theorem，编号前缀为 W1、4、5、7、8、9、10、11、14、17、18、19、20，共 13 个整组；整组缺 2、3、6、12、13、15、16，另缺 9a、20b、20c。27 条直接 by decide，另三条分别用消去、Subtype.ext、反证。主干无原文件及这些同名定理；这不是「主干既有等价性质为零」的证据。

第 3 项补证。F3 也可达。ReachableTrend.lean 对 carryNineRule {default with timing := .seeded, entry := .requireEntry} 的 86 段共端 Zigzag 证明，底层切点 [0,10,19,30,40,50,60,64,68,78,82,86]，第二行原始切点 [0,86]，IsCanonical 与 ValidDecomp 均真。经 ofTowerStage? 得深度一、局部切点 [0,11]；两个账内中枢覆盖 [0,3)、[4,9)，连接段 3 对应底层 [30,40)，起笔上、收笔下、实际端价 14 至 12，末段收笔下。固定同一账本、恒真力度判定和 cut=11，主干 firstPoint 买侧为假，只改连接段方向读取，收笔版和净价版均真。编译退出 0，canon 与 flipReachable 的公理均为 propext、Classical.choice、Quot.sound。本例与震荡例都是存在性，不给发生频率。该例完整端价序列：[45, 51, 40, 54, 45, 55, 45, 55, 40, 54, 43, 53, 44, 48, 30, 49, 27, 43, 28, 45, 31, 48, 15, 25, 11, 20, 10, 25, 10, 19, 14, 18, 12, 22, 14, 21, 12, 23, 14, 23, 12, 21, 13, 21, 15, 23, 12, 19, 10, 21, 10, 19, 11, 24, 11, 26, 15, 18, 14, 21, 11, 26, 10, 24, 15, 18, 15, 16, 8, 14, 5, 16, 8, 17, 10, 18, 8, 18, 9, 13, 7, 20, 5, 16, 10, 16, 5]。两个例子均以显式回调交付经过主干 StageLedger 字段校验的账本；未假定库内有自动产账器。
第 4 项补证。Reachability.lean 的 beforeCapUnconfirmed 在 Int 价格上对任意策略、输入及位置证明：rank=some 0、命中首核 seed 且 j<seed+9，推出 confirmed=false。首核以后早于九段的途径二升级不属于这个命题。earlyTimingPullback 先取 xs.take j，对给定 j 不读块尾之后；原例不能证明任意长延迟。

9. 历史分离与现行回归分开。Fm10cSeparation.lean 有 1195 行、49570 字节，不导入主干；72 至 329 行和 331 至 732 行分别内嵌 Opus、Astra 在 Int/Nat 上的有限模型及对撞所用定义，不是两份 17 文件稿原样合并。按原定理的可保留内容分，下表「同输入」指保留原价列和所列账本窗口；换覆盖另写。i 是只有旧臂才有的精确陈述，ii 是可实测的裁定，iii 是四段裁定已撤。跨两臂的历史合取本身都不是主干声明。

| 原定理 | 类别 | 现行断言与实测 |
|---|---|---|
| w1_revision_count | ii | 稳定地址 0 被撤、1 不变，measure = (1,some 0)。通过 |
| w4_empty_direction | ii | 空 AltSeq 对偶的 items=[]。通过 |
| w4_astra_empty_unique | ii | 任意 x.items=[] 则 x=empty。消去后 rfl，通过 |
| w5a_non_extremal_joint | ii | 两段的极值接头 10≠8。通过 |
| w5b_opus_two_lifts | i，附 ii 对照 | 甲稿独立端点表的两个不同提升在同一投影下相等，主干无这种遗忘映射。用原 (9,1) 和 (0,10) 建段，当前两个 toAltSeq 反而不同。通过 |
| w5b_astra_unique_lift | ii | 单段 (0,10) 的投影相等推出 Zigzag 相等。消去后 rfl，通过；主干已有 Zigzag.toAltSeq_injective |
| w7_empty_and_reversed_blocks | ii | [(3,3)] 和 [(1,4),(3,2)] 均非 Laminar。通过 |
| w8a_continuous_buy | ii | 五段例的三段种子对第 3、4 号段 thirdBuyEvent 真；原三段覆盖 destroyed 假，计入连续离开段的四段覆盖 destroyed 真。通过 |
| w8b_continuous_sell | ii | 卖侧同样为事件真，三段覆盖破坏假，四段覆盖破坏真。通过 |
| w9b_seeded_prefix_stability | ii | 三段前缀 [0,3) 为 some 0 且未确认；扩到九段，该三段块不占优。通过 |
| w9c_extension_count_not_block_length | ii | 独立进入段十段块 rank=some 2，块内延伸≤9 真，块长≤9 假。通过 |
| w9d_later_seed_breaks_tail_monotonicity | ii | 同级规则对 [0] 的 DeterministicBlocks 为真。通过 |
| w9d_refutes_opus_tail_exhaust | ii | 改写反例而不重建甲方全称律：起点 0 无合法尾，1 有。通过 |
| w10a_even_block_before_another | ii | ascend [0,4,7] 给 [up,up]。现行 noCap 在两块上分别 some 0、none；不可把几何可成塔写成规则合法。通过 |
| w10b_legal_nonpreferred_seed_split | ii | 三段分法三个 rank 均 some 0，首三段不占优，九段占优。通过 |
| w11a_nine_with_disjoint_hulls | ii | nineAt 假，默认档九段仍以 some 0 封顶、confirmed 真。保留「不是升级」，不保留乙稿 none。通过 |
| w11b_non_seed_lead | ii | 首核=some 1，带前导的 [0,4) 得 some 0。通过 |
| w11c_core_break_without_retest | ii | 默认档单段脱核，[0,3) 得 some 0。通过 |
| w11d_gap_pullback_upgrades | ii | 跳空回拉，[0,7) 得 some 2。通过 |
| w14a_continuous_leave | ii | 连续例推进高点 40 为真，29 为假。通过 |
| w14b_gap_leave_requires_progress | ii | 跳空例推进高点 40 为真，29 为假。通过 |
| w17a_core_vs_hull_buy | ii | 恒真 judge，一买 8 和二买 10 真。通过 |
| w17a_core_vs_hull_sell | ii | 关于 60 取镜像后一卖 8 和二卖 10 真。通过 |
| w17b_fabricated_prev_and_underflow | ii | 原单枢账本 classifyTrend 为 consolidation，一买 4 假。通过 |
| w17b_prior_before_first_center | ii | 只认 (0,8) 一买假，只认 (4,8) 真。通过 |
| w18_touch_zg_is_not_merged | ii | 回试触 ZG，二买成立，强度 intermediate 而非 strongest。通过 |
| w19a_third_segment_is_leave | iii | 四段卖例 thirdShapeAt 真，深度一正式三卖、深度零类三卖均假。通过 |
| w19b_third_segment_leaves_up | iii | 四段买例 thirdShapeAt 真，深度一正式三买、深度零类三买均假。通过 |
| w19c_depth_zero_routes_to_pseudo | ii，有账本条件 | 原乙方五段价格、窗口 [0,3)：正式和类三买都假；采用原甲方覆盖 [0,4)：正式假，类三买真。不能称原账本上类三买真。通过 |
| w20a_oscillation_waits_for_reversal | ii | 无后继时在线真、确认假；补 (8,18) 上行段，确认真。通过 |

10. 以下各项在 COLLISION-REPORT.md 有具体输入，均为 ii。核验文件 Regressions.lean 同时覆盖第 9、10 项，SHA-256 ef029ec9e62e57fc0341c05e2c77c33e3c269df9d5194810fc7ab64326cc31ae，严格编译退出 0。有限读数用 decide；任意对象上的唯一性另做结构消去，精确像用接口给的 exactImage，不声称无界存在量词靠枚举证明。

| 原文行、见证 | 主干输入及结果，均通过 |
|---|---|
| 271 至 276，W2 | f=min(length,2)，样本 [[],[0],[1]] 去重得 [0,1]；尾 [0,0] 可达 2，任一精确候选像含 2 |
| 278 至 283，W3 | [10,20]、[20,30] 压缩得 (0,1)、(1,2) |
| 298 至 303，W6 | N=6，[2,5] 是合法局部切点，两行可嵌套但非零锚；空表违反 nonempty |
| 324，W9a | 一段 [10,20]，coarsen 0 5 为 none |
| 362 至 366，W12 | 九段同区间。目标 0 的上一层 rank=none；目标 1 并委托 seeded 时底层 [0,9) 得 some 2，三个三段块粗化后的目标层 [0,3) 得 some 0。后两读数是两个指定的 rank 查询，不是同一规范塔轨迹 |
| 368 至 373，W13 | 五段连续破坏 noCap [0,4) 得 some 0；四段无回试 [0,3) 得 none |
| 382 至 387，W15 | 七段双枢，origin=1、cut=7 为震荡，cut=0 和 8 为 none |
| 389 至 393，W16 | 原两段跳空无触界前段，四种开关均假；(15,18) 收束、极高 30 的刺破例，读实际终点假、读范围真 |
| 428，W20b | 8 跳至 9 的反转，在线与确认买均真 |
| 429，W20c | 无后继的卖侧触边，在线真、确认假 |

11. 部分成立。裁定二 §2.4 义务一、二有主干定理。CanonicalTowerBase.lean:471 的 localCanonical_exists_unique 在规则确定、任何有分块至少三段的条件下给出存在及切点唯一，允许空塔。:534 的 validDecomp_of_localCanonical 对任一局部规范塔推出 ValidDecomp，不需上述两项假设。五个规则实例的证据如下：

| 规则 | 主干定理及适用条件 |
|---|---|
| carryNineRule | CanonicalTowerExistence.lean:222 的 localCanonical_carry_param_unique，任意参数；:227 单列默认档 |
| noCapRule | 同文件 :232 的 localCanonical_nocap_unique，价格位于 Type 0 |
| sameLevelRule | 同文件 :237 的 localCanonical_sameLevel_unique，任意目标深度时须子规则满足 DeterministicRule 与 MinThree；:243 的 localCanonical_sameLevel_zero_unique 对深度零免去这两个前提 |
| cleanSplitRule | CleanSplitLaws.lean:535 的 cleanSplit_localCanonical_unique |
| sameLevelSearchLeadRule | SameLevelSearchLead.lean:565 的 localCanonical_sameLevelSearchLead_unique 同样有两项子规则前提；:575 的 localCanonical_sameLevelSearchLead_zero_unique 是零深度版 |

R5-N1 对指定 Fable R2 成立：日志四行分别绑定 dd0266900f、脚本 SHA-256、严格命令和退出码 0；本次对原 FusedRegression.lean 复算为 475d883afcf6e559507c43822f822dc550b887a8f169f968b08073b736955b7a。不可推广为所有后续回归均已迁入主干。R5-N2 已被删除 .thirdEvent 档取代。旧全覆盖凸包用于两枢分类已被 B-38 的 zZone 取代。

「途径二与 noCapRule 边界重审已解决」不成立。#2477 关闭时保留主干并登记六种替代读法，给出三处上层可达性；离开位置不等于块尾。#2480 的 PR #2501 合入 93740f6a05；ScanLoopTight.lean:367、:480 有 firstBreakOrExpandTight?_eq_firstBreakOrExpand?、noCapRuleTight_eq_noCapRule。Fm10bExpandBranch.lean 的 prop2_B、prop6_B、expandB_unreachable_on_zigzag、not_prop3_B、not_prop7_B 分别处理首离开锚、五段下界、共端折线不可达及两项一般域反例。它们不是带途径二的策略矩阵，也不是裁定二的新重组见证。FusedRegression.lean:522 至 557 的参考规则是 referenceLocalRule、sameLevelRule 1 referenceLocalRule，不能用来填该缺项。裁定三 §3.6 已有 cleanSplitRule 并列实现、性质与 B-1/B-4/B-32 登记；洁净九段才三分，非洁净扩展升级仍可为一块。这解决「能分别表达」，没有裁定唯一解释，也没有「全部性质与关系」的封闭清单。单层让位十二段例为非默认选择，未定位专门台账条目。

12. 「奇偶充要定理没有入库」不成立。ChanTest/Fm10bParity.lean:133，ChanTest.Fm10bParity.O1 对任一以真实 coarsen 粗化的 CutRow，在 Alternating xs 下证明 Alternating r.items ↔ OddNonfinal r。:160 的 O2 证明奇数长切片首末方向相同。:169 的 O3 证明相邻底层块的端价相接，不是收笔与下一段起笔的方向律。在固定提交的 formal_math 中，以定义、别名、字段和证明目标交叉检索，未定位以 LevelTower 收笔和下一段起笔陈述的一般衔接交替律。也未定位两层分解差异与 RevisionCount.measure 的联系、全局备选进入 PendingCandidates 的定理。Divergence.lean:230、:245 是 DivJudgeMirrorEquiv、DivJudgeCausal 的 Prop 规格；未定位实例证明。:37 的 MakesNewExtreme 比较窗口极值，Points.lean:56 的 firstExit 比较实际末价与核边；未定位由前者推出后者的定理。本项结论为上述命题未定位，不是说 RevisionCount 或任一极值从未在证明中出现。

13. 「第三节覆盖全部留待」不成立。以下把遗漏的开放问题、已办的历史建议和不属于本票的条件分开。R1 至 R5 指融合独审 REVIEW-R1.md 至 REVIEW-R5.md；Fable 轮次另注。评论 7231710781、7231940535 是摘要，细目据原审阅文件。

| 原文位置 | 内容与本次核到的状态 |
|---|---|
| R1:72 至 79；R2:88 至 94 | N1 规范谓词显式化；N2 去粗化方向缺省值；N3 接口律扩到一般段表并补全称有界律；N5 区分独立突破模板与正式信号；N6 删除弱引文；N7 回归加 module 与命名空间；N8 说明 origin 处实质门在 Finished。R2 逐项记已修。R1:75 的 N4 另列：上层同向三段可成核却未必能建旧 Finished；裁定一后来移除 Center 交替前提，不属上述七项。 |
| R2:125 | N1：反向跳空 down[10,20] 接 up[0,5] 的输入域是否排除。当前 AltSeq 的交替约束不等于共端约束；未找到本项在该轮正式冻结的证据，不能把旧扫描器会卡死照搬到现行定义。 |
| R2:126 至 130；R3:80 至 83 | N2 公开九段延伸界的反例及取舍；N4 切点判同引理入公开模块；N5 更正 27 加 3 并把 W14a 对乙稿窗口全称化；N6 清四处弱引文。R3 逐项记已修。N3 单列：大于九段的长前枢能否参与途径二，与 [020:44] 是否相符，建议交 #2296 的 M7。后来封顶规则改了旧前提，现行 earlyTimingPullback 枚举 3 至 9 段前枢、后枢也至多 9 段；未定位专门论证长前枢读法的定理。 |
| R3:73 至 74；R4:101 至 102 | N1 第三类事件扫描与升级的回归；N2 destroyed 的静态判定含义。R4 记已处理，不是两个新阻断。 |
| R4:108 至 109；R5:111、117 | N1 引文核验未绑定被审头，R5 复核通过；N2 仓外新增九行回归的归档与运行记录。R5 接受仓外留存，余项才是 R5-N1；并非九行已经合入主干。 |
| Fable R1:189 至 194、204、206；R2:76 至 103 | seeded 的 extTwelve 切点 [0,3,6,9] 与尾部穷尽，pureNine 三段与九段都合法但升级优先，C2 连续切点 [0,10,20,30]，宽进入段 C1/C2 首块分别九段与十段。这四项有 R2 仓外回归记录。F5 的带规律偏好包装、F6 的回归证据绑定也有对应物。F3 原文要求与 #2322 K-4 一并裁锚点，不能只登记 Signal 的字段选择。 |
| Fable R2:113 | 第七步 LOCK_UNLISTED 的 989 与 994。按两份原始 gate 输出的文件及声明名配对，新增 IsGlobalCanonicalBy、realize.eq_1、realize.eq_2、closingAtBase、ofTowerStage?._proof_7、私有 realizeZeroStage，删 closingDir?._default。是增六减一，不是仅出现五个新声明。 |
| RULINGS.md:377 | 明说「并入途径二后裁定二的具体见证需要另造」。不同于扫描等价、也不同于最大延伸与两核分离边界；本次未定位替代见证。 |
| RULINGS.md:92、160、275、288、318、328 至 348、405 | 净价方向可另作可空派生量；全局唯一性要额外偏好前提；若保留 B2/B3 或波动边界档则限审计。:318 提出三卖离开段与一买结构出核对齐引理；S3 的端点或极值留 U-3，M17 定极值参照集、力度及小转大例外，不能用 StrengthJudge 的类型签名交差。:405 的 [018:36] 正文待 #2337 补录，属引文债，不是 #2320 的代码义务。 |
| COLLISION-REPORT.md:138、191、434 至 451、464 至 480 | 46 对等价是待机检陈述；另有 14 份建议分离落点，含 M5 连续第三类、M6 偶数成塔、M15 比较段与四段第三类等高危项，不是 14 份已进主干的文件。局部与全局、九段 A/B/C、高层方向 U-1、离枢 U-2 后有裁定；U-3 明留 #2296 冻结，独立 BreakoutRetest 的开关不替正式 thirdGeometry 选值；U-4 通过拆在线与确认谓词处理。 |

14. 可查时间和执行工位成立，物理隔离的强断言未核实。2026-11-28 UTC：乙提交作者与提交者时间均 00:31:40；甲为 00:33:13 与 00:39:13。共同父提交 e277af4a55，各一提交。封存评论 7231101071 创建 00:40:19，REST 的创建与更新时间一致，GraphQL 的 lastEditedAt 为空，includesCreatedEdit 为假；对撞提交在 01:00:48。实取两远端头仍分别为 d7a2a8c094f643071dae87399f7a0bd13beb03c4、9ab813738d7da4bd33843ba98c699b864f29ed53。它们证明当前头相符，不证明中途从未移动或首次推送在封存后。

评论 7230761905 记甲用 Antigravity 内置 Opus、乙用本机 Codex CLI，甲的构建由编排者代跑。甲的原始派工记录显示 antigravity / claude-opus-5-5-high 及指定 Mac 的 scratch/out；甲乙的 opus-gate3.out、astra-gate.out 分别绑定两头与同一 Mac 的不同验证目录。可说同机工作区与验证，不能进而证明云模型物理同机、两方无越界读取或系统级强隔离。封存评论的「完全物理隔离」不能当作独立证据。甲侧实际派工还另规定 out、交付方式与禁读边界，不能把公开模板等同于两份实际派工全文。未逐字比对乙侧私有简报。

15. 第八节第 4 条的数量成立，评论的语气须改。评论 7231363147 原文：「37 对，归并为 20 组有限 `Int`/`Nat` 可机检见证（`W1` 至 `W20`），已同步派工位在 `audit/fm10c-collision` 落地内核 `decide` 证明」。这是派工，未明说 20 组已完成。产出实为 13 组。

第 7 条成立。比对 dd0266900f 与首移植 525dc7f3eb，Rule.lean 的 BlockRule.ends、BlockRule.preferred 及 Canonical.lean 的 IsLocalCanonical 将原文档串的两句缩成一句。保留「如果后面包括d+e+f延伸出9段，然后又直接上去了，划分中，必须首先保证5分钟中枢的成立。」删去「换言之，划分的原则很明确，就是必须保证中枢的确立，在这前提下，可以根据结合律，使得连接中枢的走势保持最完美的形态。」固定主干 Rule.lean:94、100，Canonical.lean:32 可见缩句，后者 :74、85 的全局两声明保留两句。这是对两版文件的引用核对。

16. 13 行的具名对象存在；「未定」「可注入的值」「已裁定而并列的观察方式」不能合并统计。逐行如下：

| 行 | 核验及必要订正 |
|---|---|
| 1 Quantizer | 显式单调映射，可合并价位，未指定取整算法。 |
| 2 BlockRule | 接口分别给 rank 和 confirmed；传入规则不等于每个辅助函数均读取它。 |
| 3 CoarseDirPolicy | 现有构造子为 .firstSegment，coarsen 需要显式方向实参；不是仍可改选收笔的开关。 |
| 4 GlobalPref 一行 | pref、onBase 和 CanonicalDecomp 的 canon 是不同参数。裸 IsGlobalCanonical 没有规律证书；IsGlobalCanonicalBy 才接带规律的包装，局部缩写不随之变化。 |
| 5 CarryNineParams | timing=.coreBroken，restart=.afterNine，entry=.mayIncludeFirst，searchLead=true。构造组合数 2×1×2×2=8，不等于证明八种行为两两可分；独立进入段 carryBound 为 10，另一档 9。 |
| 6 cleanSplitRule | fresh 从当前 i 寻首核 s；须 nineAt 为真，且 s、s+3、s+6 三个三段窗各成核。之后切在 s+3、s+6、s+9；首块可含前导。并非任意三组成核都三分。 |
| 7 sameLevelRule | 低于 atDepth 委托 subRule，目标层从当前起点试三段，不跳前导；高于目标无合法块尾。 |
| 8 sameLevelSearchLeadRule | 目标层从每次调用的 i 寻最早核，前导并入这次的块，不限整行第一块。 |
| 9 noCapRule | 主干实例走 requireThird=false，不设九段上限。#2477 的六种替代读法不是本包主干六个可直接调用的规则实例。 |
| 10 Decomposition | 显式传分解和认证账本，不选默认解。深度零有 closingAtBase；深度一的自由字段与由塔提取的情况必须区分。 |
| 11 StrengthJudge | 是可注入函数，类型没有创新极值证明字段；恒真函数可用。要声称某一实例强制极值，须看该实例。 |
| 12 BreakoutRetest | allowGapLeave、useExitEndpoint 是函数的两个 Bool 形参，不是结构体字段。首次跳空还须 i>0、前段触界；另一开关选真实端点对或按方向取区间边界。正式 thirdGeometry 不调用此模板。 |
| 13 震荡在线与确认 | 两个公开观察谓词；确认版多检查有反向后继，不要求两段端价相等，不是一个可偷偷回退的准入开关。 |

漏列的直接策略参数是 firstBreakOrExpand? 与 firstOnlineBreakOrExpand? 公开的 requireThird。若采用报告自己的宽口径，还应分类列出：全像 PendingCandidates 与有限样本 sampleCandidatesOn（以及 legal/f）；Confirmed/ConfirmedOn、DelayedCausal/DelayedCausalOn、LimitStable/LimitStableTo/StableBetween 的观察域；RevisionCount.measure 的地址/层深/读值参数；CarryBounded、CarryBoundedProp 与 BlockLengthBounded 的不同度量；Decomposition.ofTowerStage? 的 certify 与 BreakoutRetest 的 prices 回调。它们不是一串待裁的市场规则。zone/zZone 及 thirdShapeAt/thirdAt 是用途已区分的观测，不列为互换策略。

### 不能照抄的结论

| 原文或可定位短语 | 应改为 |
|---|---|
| 「F2……皆为合法 Decomposition」「F3、F7 仅改 steps[3].dir」 | F2 为可直接构造的类型实例，固定同一塔不会任填；F3、F7 是基础段输入仅改一个方向，依赖账本也重建；比较判据在真实塔上确实能翻转。 |
| 「#2518 只改了 DirectedEndpoints 与 Divergence.lean」 | 该提交在 Defs 还改了 Alt/Basic、Base/Segment、Level/Rule，并改 Signal/Phase；Signal/Points 的那一行未改。 |
| 「途径二无界前看……必破坏」 | 当前固定块尾 j 的途径二只读 take j；原见证证明一次延拓撤销普通候选的占优。若在这个前缀确认它，稳定性会失败；没有由该例得到任意延迟下界。 |
| 「AltSeq.mapEmb 仅类型随 Seg 更新」「均调用 Center.thirdAt」 | mapEmb 的声明类型文本没变，表示及段映射变了；destroyed 等是传递调用。thirdAt 是先找最早几何位，再核同一位置时序，不是跳过过早形态再找。 |
| 「共 30 条 decide 定理」「主干 0 条」「移入分离文件即可」 | 27 条直接 decide，3 条结构证明；原文件及同名定理未移植，已有同义性质。手册 §3.4 按错误、真歧义、双方均错分流到 ChanTest、带台账的双臂审计或重做；原样移植旧模型不能代替当前定义回归。 |
| 「奇偶块长充要定理仍未解决」 | O1 已证相邻粗段方向严格交替的奇偶充要式；带塔收笔的衔接命题另列。 |
| 「五条主干块规则全部证出存在唯一」 | 五个规则族有相应定理，存在唯一的对象和对子规则、价格宇宙的前提见第 11 项。 |
| 「途径二与 noCapRule……已解决」「三分……全部性质与关系」 | 扫描及若干边界有定理；未定位含途径二的矩阵与重组见证。洁净三分已并列实现，不代表字面张力已裁。 |
| 「上述反例曾在仓外……跑过」「后续主干验证已迁入」 | 原脚本和日志证实所列有限断言；纸面一般命题、参考规则和真实含途径二的规则须分别点名。R2 一份绑定日志不能证明后续全迁。 |
| 「无封存后补改」「双方语义一致」「物理隔离」 | 两远端头现与封存相同，服务器首次揭示时间未核；同一 Mac 有两个工位的路径及验证证据，证不出全程隔离或两份实际派工内容相同。 |
| 「20 组都已落地」「StrengthJudge 含创新极值条件」「三组均成核时切成三块」 | 分别改为评论记派工、实得 13 组；接口可接含极值的实现；满足 fresh、首核与 cleanNineAt 才三分。 |

### 边界

本核验不裁定起笔、收笔、净价哪一种符合教义，不给信号频率、外部真实力度实例上的一买结论或关票裁决。对撞原文件分类在给定分离输入及裁定含义上进行，不能按同名数量代替等价证明。没有补证明 46 对两稿等价，未取得首次推送的独立服务器记录、两工位全程隔离证据或含途径二的重组见证；原报告的未关闭项不能据本次搜索宣称绝不存在。
