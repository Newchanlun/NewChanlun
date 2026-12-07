# 票 #2320 独立核验

基线 55337a31d0c7a8e8c32a77a78b2c1ce4126cf8df；远端 main 在本次开始时为 f6012b17cb9b1f208b95c1fd444daa80a5776e47。

1. 成立。原文件 SHA-256 为 4fc87cc9952105f9b34c59226862fa36307846786a79473d3e028caea12922b2；从指定提交导出 formal_math，逐依赖编译，用 Lean 4.36.0、-DautoImplicit=false -DwarningAsError=true 编译原文件，退出 0。F2、F3、F4、F7 的 #print axioms 分别均为 propext、Quot.sound。
2. 部分成立。F2 两个构造使用相同规则、步骤、切点和同一账本项，区别是收笔函数，末字段是随之换类型的证明。定理正文显式比较深度、步骤、切点和一买结果，没显式比较规则与账本。F3、F7 在原始段数据上各只改第 3 号段的 dir；不是整个分解仅此一字段不同。F3 重建依赖 steps 的账本；F7 还在中枢 more 中存入改向后的触边段。两例固定有关位置的收笔与净价。F4 的 r 确为主干 carryNineRule CarryNineParams.default。见证注释中回抽 [25,30]、再延拓三段、后枢 [18,35] 应分别改为 [22,30]、两段、[18,30]；追加价格上界均为 30。定理证明给定输入的选优翻转，不是任意普通块均不可确认的反定理。
3. 固定塔取出的分解不会发生 F2 式任填。Reachability.lean 的 fromTowerClosing 对 Int 价格、任意深度、任意认证回调证明，成功返回必有 d.closingDir? = t.closingDir? k。深度一读取 cuts[0][i+1] 所示底层边界左段。方向分歧在真实规范塔上可达：价格点 10,20,10,20,10,20,10,12,5,8,4，底层是共端 Zigzag，sameLevelSearchLeadRule 0 noCapRule，规范且合法的切点 [0,3,6,10]。由 ofTowerStage? 成功返回的深度一账本，第三个粗段为底层 [6,10)，起笔上、收笔下、净价下。cut=3 当前震荡买为假，保持其余条件而改读收笔或净价都为真。该例不含完成趋势，不能据此声称规范塔的一买翻转。编译退出 0。
4. 成立，有条件。CarryNine.lean:181 至 186 的定义直接推出 rank=some 0 且 atCarryCap=false 时 confirmed=false；九段相对于首核，不是相对于输入总长。InterfaceLaws.lean:1481 的 carryNine_stable 证明已确认块在延拓后仍占优，不是这条否定命题。在 Chan/Proofs 中未定位单列该否定命题的定理。
5. 成立。两棵提交树的同路径 17 文件，剥离嵌套块注释及行注释，按顶层命令边界、命名空间与声明标识符配对，比较除空白外的源码；不计自动生成字段投影、构造子、匿名实例。共 183，缺失 0，直接改 12。九份文件逐字不变。逐文件读数见随附比对表。
6. 12 项归因成立。#2296 / #2451 / 525dc7f3eb：thirdAt 加五段门及最早形态，firstBreakOrExpand? 引用正式第三类事件并收紧扩展支，thirdGeometry 去掉四段放行，thirdPoint 去掉阶段旁路，expandsWith、classifyTrend 分别改用 Z 段外缘判扩展、趋势。#2486 / #2488 / e309b4600e：IsLocalCanonical 塔顶查起点 0。#2500 / #2518 / 69364358c2：Seg 存两价两证，dualSeg 对偶两价，Seg.mapEmb 换价，BlockRule.coarsen 保留首入末出，DirectedEndpoints 绑定并改按净价定向。构造助手先由 #2512 / 56f70b38e3 引入。联动抽核 thirdBuyAt、thirdSellAt、departureIndex? 直接到 thirdAt，destroyed 经 departureIndex?；isThirdBuy、isPseudoThirdSell 直接到 thirdPoint。调用分直接与传递。firstPoint、Stage.ascend、dualAltSeq 等同样存在传递依赖，19 不是全图计数。
7. 原 17 文件新增八项：Seg.priceDir?、Seg.ofBounds、zSegs、zZone、thirdShapeAt、firstShapeIndex?、coarsen_ends_inside（公开定理）、DirectedEndpoints.fromSeg。报告散见这些名字。另两文件除两条规则外，CleanSplit 还有 cleanNineAt、isCleanNineUpgradeAt、CleanSplitState、stepCleanSplitState、walkCleanSplitState、evalCleanSplitState、cleanSplitClass、cleanSplitScore、cleanSplitConfirmed。不能将两个文件描述成仅增加两项声明。
8. 30 条具名 theorem，编号前缀为 W1、4、5、7、8、9、10、11、14、17、18、19、20，共 13 个整组；整组缺 2、3、6、12、13、15、16，另缺 9a、20b、20c。27 条直接 by decide，另三条分别用消去、Subtype.ext、反证。主干无原文件及这些同名定理；这不是「主干既有等价性质为零」的证据。

第 3 项补证。F3 也可达。ReachableTrend.lean 对 carryNineRule {default with timing := .seeded, entry := .requireEntry} 的 86 段共端 Zigzag 证明，底层切点 [0,10,19,30,40,50,60,64,68,78,82,86]，第二行原始切点 [0,86]，IsCanonical 与 ValidDecomp 均真。经 ofTowerStage? 得深度一、局部切点 [0,11]；两个账内中枢覆盖 [0,3)、[4,9)，连接段 3 对应底层 [30,40)，起笔上、收笔下、实际端价 14 至 12，末段收笔下。固定同一账本、恒真力度判定和 cut=11，主干 firstPoint 买侧为假，只改连接段方向读取，收笔版和净价版均真。编译退出 0，canon 与 flipReachable 的公理均为 propext、Classical.choice、Quot.sound。本例与震荡例都是存在性，不给发生频率。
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
| w19c_depth_zero_routes_to_pseudo | ii，有账本条件 | 原乙方五段价格、窗口 [0,3)：正式和类三买都假；同价格窗口改 [0,4)：正式假，类三买真。不能称原账本上类三买真。通过 |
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
