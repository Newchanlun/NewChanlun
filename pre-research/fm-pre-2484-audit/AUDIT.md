# 票 #2484 独立审计

对象：草案镜像 90e9d0141026f332152de9c753445a178f5cb059；主干基线 6b25a7e9c46ca791c81db1362922497113f2aaf3。独审结论：当前草案不通过。越沿证明和反模型成立，乙的候选表漏掉结果直述与单对比较，并将项目的全局加强误写成原文所需。下述结论不代主控选择甲、乙、丙。

## R1 不支持草案的定理数及逐条核验声明

基线 git archive 私有副本从源码编译依赖，Lean 4.36.0，warningAsError=true、autoImplicit=false，三份提交的 Lean 文件重编成功，无告警。源码禁用标识符扫描无命中。由声明生成 PrintAll.lean，逐名打印且解析传递公理；37 条均在 propext、Classical.choice、Quot.sound 内。草案入口点名 35 条，漏掉 BridgeEvidence 第 249、500 行的 mem_observedC、mem_observedT，两条均使用三项白名单公理。源码和日志保留，私有重编目录清理前实占 85 MiB；Mac 上可用 bash recompile.sh 重建。完整可执行名单见 PrintAll.lean，结果见 logs/axioms37.log，重编见 logs/rebuild.log。

## R2 支持，两个加强均属接口推广

scalar_crossing 是 Nat、Rat 与 Finset 的标量引理，不涉及项目常量。raw 用 Chan.Defs.Limits.Liveness 的 InfPath、Chan.Defs.Alt.Basic 的 Dir、up/down，Chan.Defs.Order.Bar 的 Bar、lo/hi，以及 Chan.Hypotheses.Dynamics 的 ExhaustionHyp、PullbackHyp。budget 与固定版另用同模块的 DynamicsInputs、residual 和投影 price、side、onset、anchor、restore、minRestoringForce；固定版再用 thrustBudget。最后一条直接以同模块的 DivReturnsToCenterStmt 为结论，背驰参数的 History 来自 Chan.Defs.Path.History，Decomposition 来自 Chan.Defs.Signal.Phase。五条签名没有引入研究层的谓词。主干 Dynamics 第 111 至 114 行与固定版结论用相同变量、匹配分支和不等号；最后一条不是证明同名副本。对照 #2478 的 ChanExplore.B17.scalar_cross、drop_four（展开 Exhaust、Pull、Cross）及 original，三者分别同型。raw 去掉规则、读层、层数、惯性上限、活性步数五项构造义务。budget 放开当前记录的预算值，可用 {s with thrustBudget := budget} 从全称固定版取回，不能据此宣称新动力学规律。

## R3 支持

三式均为 Prop，且能非空真成立。B17Audit.active_agreement 的输入 yes = marketC 1 inwardC 1，取 signalC。盘整前缀与上例相同，最近枢配准，L、I、P 也真；尾价从 t=9 起为 1、7 交替，起于 8 的残余为 1、0、0……，固定预算 1 足够。B1、B2、B3 因此在各自前件成真时同真。ExhaustionHyp 定义第 33 行首个合取项就是 0 ≤ budget，B17Audit.nonneg_budget_iff 给显式非负版本的等价；负数不能充当见证，无需改 Lean。「非负有限预算」与两条存在式语义一致。前件真而预算不存在的模型见 R4。

## R4 支持但须加限定

重算直接使用主干定义（Dynamics.Divergence 的 ConsolDivEntry、TrendDiv、DivOnline；Dynamics.ForceSpec 的 evalForce；同一前缀的 recent；DynamicsInputs.residual）。盘整前缀 [5,2,4,1,7,2,5,3,8]，depth=0、since=3、向上，窗 [3,4]、[7,8]，力度 6、5，入枢盘背与在线判据为真，最近核 [3,5]。趋势前缀 [1,4,2,3,8,5,7,6,10]，depth=0、since=0、向上，力度 5、4，新高 10>8，两核 [2,3]、[6,7]，外缘 [1,4]、[5,8] 严格分离，趋势背驰与在线判据为真，最近核 [6,7]。Supplement.lean 的封闭输入直接 decide +kernel，不用候选定理回填布尔值。

两例 onset=8；此后分别 6/7 和 8/9 交替，都高于本核上沿。令 j=2⌊since/2⌋+10，读至 j+3；j 至 j+1 是严格跌，j+1 至 j+2 是严格涨，读层器收入两段，j+3 ≤ since+13。全价域宽度分别 7、9，故二阶差绝对值至多 14、18。两场在核外的向内力度都是距边加 12，故一致正回复（参数 1，取 12 也成立）、线性回复（斜率 1，误差 0）均真。直接用中间价计算：起点二阶差 3，后续为 −2、2 周期；两个被访外点的回复是 −13、−14。残余为 16，随后 12、15 交替，每项至少 12，前 n 项至少 12n，压倒任意有理预算。没有用有限几个点外推无限尾。

非退化指正宽核、严格价差与力度差、非恒值无限尾、真实双向段、非零回复。规则 sameLevelRule 0 noCapRule 是主干三段成核规则，不是常真；深度 0 不会走下层 noCapRule。readStage 按层及九点前缀认样例，给预构段表并添可观察尾段，其他前缀用 plainDecomp。analyse 仅在指定深度且历史恰等于九点样例时返回帧，其他为 none。盘整 marks=[0,3] 有一个已完成块；趋势 marks=[0]、completed=[]，合法切块义务空真，两个实际中枢仍非空。力度势忽略历史取当前价，按指名窗做端点差，非恒零，未验证行情或一般分解器。signalC 是段表相等且 DivOnline；signalT 是段表相等且 TrendDiv。不能写成 divNow 在语法上就是 ConsolDivEntry，也不能把这些见证称为实盘反例。

## R5 支持但须加限定

在任意输入及任意合法类型的背驰谓词下，exhaustion_implies_B1、B1_implies_B2、B2_implies_B3 分别给三个箭头。反向依次是 B1_not_implies_exhaustion（consolNoBudget，谓词恒假，第一道桥空真）、B2_not_implies_B1（实际预算 1，预设 0）、B3_not_implies_B2（accelNoPullModel，零回复使 B3 空真，二阶残余 2 无界累积）。事件及配准成真时，固定预算衰竭与 B1 等价；三条桥不是相互独立的命题。

任取 LivenessHyp、InertiaHyp、PullbackHyp、LinearPullbackHyp(1,0)，该项不能推出 B1：两条 countermodel_*_refutes_all_bridges 在同一轨道上同时保有这四项。反向 B1 不能推出活性、一致或线性回复，由 B1_not_implies_liveness_pullback_linear 的相应投影；不能推出惯性，由 B1_not_implies_inertia。四对八个方向俱有见证；不表示四个既有假设彼此独立，也不表示在配准恒真的子域上已作八项分离。常值、负三次模型均用恒真谓词，前缀无最近枢，且各自无条件满足固定预算衰竭。柱组是 List Rat，交易假设用 TaggedMarket（tradePrice 确有价格投影），B-31 是抽象回拉关系；不是已经证明的双向分离。B-15、16、18、19、20、21 也不能笼统归作 Divergence.lean 中的布尔函数；B-19 讲选段与力度接口，B-20 讲绑定目标时刻的区间套定位链。

## R6 不支持以三种衰竭桥穷尽候选

B0：(当下背驰 ∧ 最近枢配准) 推出严格后来有样本在离开侧核沿或其内侧半空间。精确 Lean 声明 B17Audit.B0 见本报告附录。它是把 098:16 按项目越沿口径操作化，额外引入了离散时间、显式配准与含等号的单侧核沿；没有在 onset 强制价格在核外，不等于每条路径都有从外向内的穿越动作，也不要求样本落入闭核。

(1) B0 不是从主干定义推出的定理，B17Audit.two_refute_b0 在盘整和趋势两个模型上分别否定它；同样事件可以真的回拉，B17Audit.active_agreement 在 t=9、价格 1 越过上沿 5（并跳过闭核）。
(2) B17Audit.b2_p 与 B17Audit.b3_lip：B2+P 推 B0；B1 或固定预算衰竭可代 B2；B3+L+I+P 推 B0。不能删光这些环境条件：B17Audit.finite_without_crossing 在 consolNoPull 的事件上同时有 E、B1、B2、B3，无 B0（错误方向的回复，尾价 6、7）。反向即使保留 L、I、P、线性回复也失败：B17Audit.crossed_without_budget，marketC 1 asym 1，t=9 价 1，已越沿；残余从 8 起为 10、2、9、2、9……，故任意预算失败，B3 在五个真前件下为假，从而 B2、B1、E 也假。B0 与 B1/B2/B3 在一般域不可比；在 P 域 B1/B2 蕴含 B0，在 L/I/P 域 B2 与 B3 等价且都蕴含 B0，反向仍不成立。B17Audit.b3_p_without_crossing 把盘整反例的惯性上限改成 0：事件、L、P、线性回复仍真，惯性失败使 B3 空真，故仅补 P 仍推不出 B0。B17Audit.b2_p_without_event 在原盘整反例取恒假背驰，B2 和 P 均真而价格不越沿：B2 加 P 推出的是条件命题 B0，不是无前件的实际越沿。B17Audit.vacuous 配 constZeroModel、quadZeroRestModel 说明 B0 本身亦不强制 L、I、P 或线性回复；R4 两模型给反向反例。
(3) 033:26 另有同一中枢同一对离开的局部候选：固定较强的 b、较弱的 c、配对和回拉口径；若 b 的回拉已出现且 c 力度较弱，则 c 也回拉。它谈比较和已观察到的前段回拉，不谈推力预算。主干 B31PairwiseLeaveCase 和 b31_localPairwiseArgumentUnforced 给无约束的可能反赋值，例如 (下力度,上力度,下回,上回)=(5,4,true,false)；M19bD0StrengthenedPullbackModel 是另一个载体上的充分模型，按时刻换移、方向等价、同向力度单调即可导出 m19bD0_strengthenedPullbackClosure 的结论。B17Audit.free_pair_fails 与 B17Audit.strengthened_pair_closes 对这两个主干命题分别给出零公理证明。抽象 pulledBack 与具体价格核沿并未配准。不能由此将局部、B0、B1 至 B3 排成一列。

候选按用途裁读：甲的两前件越沿可证；丙的原条件命题可证；乙如明记新增假设可行。B0、B1、B2、B3 作为无条件导出的规律均被反模型淘汰；作为限制模型类的显式假设均有非空真见证。B1 比 B2 强在预填预算；B2 比 B3 强在无需三项动态条件便承担预算承诺；B0 承诺结果但不承诺机制。局部比较作为自由关系上的定理被反赋值淘汰，作为局部假设仍可列；B-31 三条全局律是额外的充分条件。将六前件的越沿结论改作离散落核被 #2478 full_jump 排除。把预算当每次回拉的必要条件被 crossed_without_budget 排除。三种写法没有由此分出唯一胜者。

## R7 支持但须加限定

草案第 43、54、67、81、94 行的五段整行引文与固定博文逐字一致，均在署名（各第 12 行）之后、正文界之前。29/33/98 课界线为 90/52/48；五行均无行首或行内编注。详见 logs/five-quotes.txt。029:16 是趋势背驰后的三分支断言，非任意盘背；029:30 下跌例最弱反弹谈围绕中枢震荡的最低点 DD，不是核沿。033:24 先改看法、给结构边界，再用星球与交易力类比，不给公式。033:26 有限定的释义、上下相同回拉作用的明言及单对强弱比较，也说盘背适用；不等于全局不随时间或方向变化。033:34 除抛球类比外，还给特定案例的必要位置判断及「而c的力度不够，那就自然要回到B里」的断语。033:30 比较反转 c 与 a+A+b，不是原样重演 b/c 比较。098:16 直接断言两类背驰都回拉原枢，随后讨论分类和应对；没有规定离散采样、核沿或必须有样本落入。#2322 选越沿；若落核则也越沿，逆向有跳穿反例。029:52 的分类起点是背驰，098:16 的分类起点是回拉后；不能合读为 Lean 已证明回拉后的三类穷尽。

## R8 支持但须加限定

基线排除禁止目录，标识符命中四个文件的四行、共六次：Dynamics.lean:101 一次，HISTORY.md:21 两次，formalization.yaml:1193 两次，statement-lock.json:3428 一次。无其他 Lean 使用或直接导入该模块。两份台账、锁，以及后续受锁接口的维护并非零成本。

实调 precheck.py 的 shape_entry 和 allowed：假设、锁、两份台账归 decl；Proofs 新模块归 proof；ChanTest 可归 proof 或 audit，Chan/Audit/Separation 归 audit。权限规则未把普通声明删除当作受信面变更。runner README:75、run.py:3728 起是拿被审提交自身锁文件同编译环境对比：只删定义不删相应键报 LOCK_REMOVED，只删键则报 LOCK_UNLISTED；同步删除二者没有单独的旧键保留或逐键签注门。verification/garbage-signoffs.yaml 本身是受信文件，不是每次删键必须更新的表。票面仍要求逐条解释、两台账同步与七步 CI，macOS 局部检查不等于七步绿。

在私有副本用候选源码和主干 EnvGates 实算，六变体的删/改/增及相应摘要逐格符合第 443 至 455 行；基线总锁键 3560，其中 Chan.Hypotheses 前缀 122。以下均以 Chan.Hypotheses 为公共前缀，旧键 DivReturnsToCenterStmt 的摘要前八位 2d03d46f。

| 变体 | 删 | 改 | 增 | PR 与路径 |
|:--|:--|:--|:--|:--|
| 甲删旧 | 旧键 | 无 | 无 | decl + proof |
| 甲就地 | 无 | 旧键至 a83e8b6e | 无 | decl + proof |
| 乙 B1 | 旧键 | 无 | DivImpliesExhaustionHyp c218a579 | decl + proof |
| 乙 B2 | 旧键 | 无 | DivImpliesFiniteExhaustionHyp c0316716 | decl + proof |
| 乙 B3 | 旧键 | 无 | DivImpliesExhaustionUnderDynHyp aff784c8 | decl + proof |
| 丙 | 无 | 无 | 无 | 两份台账一张 decl；若落证明再一张 proof |

六组两文件实际编译成功。甲乙不动 Defs 或 Audit，丙连 Hypotheses 也不改。另选 Separation 回归才多一张 audit。就地甲同名签名少了 divNow 参数。试验没有替未来 PR 取得七步结果。详见 logs/trial-locks.json、logs/trials.log、logs/path-rules.txt。

## R9 支持但须加限定

gh 读回 #854 已关闭，正文和关图划出项 A 确认 NE_q 测试的桥未公开、进一步工作需新语料或新公理；NE_q 的结论是不再形成同向枢，不是本票的未来残余有界。基线 beichi.md 共 1024 行，第 41、47 行分别是编纂版及订正（098:16 少「走势」二字）；89 至 93、99 至 104、524 至 536、574 至 579、623 至 631、652 至 657、669 至 674 均有草案所指文字。652 至 657 的「中枢内」不能自动转换为离散落核，669 以下自标待验证。

#2322 裁定 7.2 给一致正回复加预算的越沿期限、线性回复的三个反例、与局部论证的建模解释、下界族及两种回复的分离。第 304 行构造针对 g(d) 在 d 趋零时趋零，不应写成任意下确界为零的函数。7.3 给过冲、有界作用半径与一致正回复不能同设、研究库落核反例；第三例另需 rho=1、critical=0。原纸证没有构造结构前件，六前件全真的离散反例出自 #2478。旁证不能选定 B2。

## R10 支持但须加限定

三稿共有的数学句可保留，需钉住量词：crossing_of_exhaustion_pullback、raw、budget 证两项足够；ChanExplore.B17.exhaustion_necessary、pullback_necessary 分别给删掉该项、另五项仍真而不越沿的具体轨道，不是对任何已越沿轨道的反推。ChanExplore.B17.full_jump 给六项成立而越沿不落核；bool_jump 对后缀 [1] 算出 DivCrossedCore=true、DivTouchedCore=false。两个布尔函数还查在线事件与整个确认后缀未刷新极值，不与裸价不等式逐字同义。丙的 divReturnsToCenter_of_exhaustion_pullback 结论正是旧命题。第 502、506、510 行描述的主干改动都是将来时，若丙不落证明，要把证据指向研究镜像。

以下按原句给出可直接采用的替换文字；方案的落地动作按拟议时态书写。

**第 502 行第 1 句**

改前：收窄动力学保证为两前件越沿定理，证明落于 Chan/Proofs/DynamicsCrossing.lean（Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback 及平铺参数版 crossing_of_exhaustion_pullback_raw），并从 Chan/Hypotheses/Dynamics.lean 删去旧六前件命题 Chan.Hypotheses.DivReturnsToCenterStmt：依 #2478 与 #2484，原六项前件中活性（LivenessHyp）、惯性（InertiaHyp）、当下背驰（divNow）与最近枢配准四项对越沿结论逻辑上可省略，仅由推力衰竭（ExhaustionHyp）与一致正回复（PullbackHyp）两项即可推出离开时刻之后存在严格更晚时刻越过或触及离开侧核沿（与 Chan/Defs/Dynamics/Divergence.lean 的 DivCrossedCore、DivTouchedCore 显式区分越沿与离散落核；若结论改为后续存在离散样本落入闭核，原六项合取仍存在反模型，见 #2478）；推力衰竭与一致正回复两项各自不可单删（反模型见 #2478）。

改后：甲删旧方案拟删除 Chan.Hypotheses.DivReturnsToCenterStmt，在 Chan/Proofs/DynamicsCrossing.lean 给出 crossing_of_exhaustion_pullback 及平铺版。越沿结论不变，充分前件从六项减为推力衰竭与一致正回复。任意单删一项均有保留其余五项而不越沿的反例（#2478 exhaustion_necessary、pullback_necessary）；六项齐备仍不保证离散落核（full_jump）。

**第 502 行第 2 句**

改前：本越沿定理不包含当下背驰谓词，背驰与未来推力衰竭之间在公开原文中无严格数学桥接（见 029:16、033:24、033:26、033:34、098:16 四步核对及 #854、#2322 旁证）；029:16 三种结局继续按回拉后完全分类处理，实盘样本待独立行情数据回归。

改后：越沿定理不读取背驰。所核原文没有给出未来残余推力预算。029:16 断言趋势背驰后的三种结局；098:16 要求对回拉后的情况分类。这里不证明三分支或其穷尽性，实盘样本待独立回归。

**第 506 行第 1 句**

改前：依 #2478 与 #2484，将原 B-17 六前件混合命题 Chan.Hypotheses.DivReturnsToCenterStmt 拆分为已证数学定理与显式经验桥接假设两部分，并从 Chan/Hypotheses/Dynamics.lean 删去旧混合声明：（1）越沿定理落于 Chan/Proofs/DynamicsCrossing.lean（Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback_budget、crossing_of_exhaustion_pullback 与 crossing_of_exhaustion_pullback_raw），证明仅由推力衰竭（ExhaustionHyp）与一致正回复（PullbackHyp）即可推出离开时刻之后存在严格更晚时刻越过或触及离开侧核沿（与 Chan/Defs/Dynamics/Divergence.lean 的 DivCrossedCore、DivTouchedCore 显式区分越沿与离散落核；若结论改为后续离散样本落入闭核则原六项合取仍有反模型，见 #2478；推力衰竭与一致正回复各自不可单删）；（2）在 Chan/Hypotheses/Dynamics.lean 新增显式背驰桥接假设 Chan.Hypotheses.DivImpliesFiniteExhaustionHyp，陈述当下背驰（divNow）且最近枢配准到 s.anchor 时存在某个非负有限预算使推力衰竭成立，并在 Chan/Proofs/DynamicsCrossing.lean 给出组合定理 crossing_of_div_bridge（由该桥接假设、一致正回复、当下背驰与最近枢配准推出越沿）。

改后：乙 B2 方案拟用两前件越沿定理替换旧命题，另增经验假设 DivImpliesFiniteExhaustionHyp。该假设不由旧命题推出：它要求背驰与最近枢配准成立时存在非负有限推力预算。预算再配合一致正回复即得越沿；组合定理 crossing_of_div_bridge 因而需要桥、回复、背驰和配准。定理保证一个后来样本越过或触及离开侧核沿，不保证其落入闭核。

**第 506 行第 2 句**

改前：该桥接假设属独立经验假设，原文 033:24/033:26/033:34 仅有定性物理比喻与局部比较说理、029:16/098:16 为直接断言，不可由主干现有定义推出：在严格在线盘整背驰（ConsolDivEntry = true）与两中枢严格趋势背驰（TrendDiv = true）两个非退化内核反模型上，活性、惯性、一致正回复、线性回复、当下背驰与最近枢配准同时成立而对任意有限预算推力衰竭均不成立，且该桥接假设与主干既有动力学假设均不重复（详见 #2484 证据）；029:16 三种结局继续按回拉后完全分类处理，实盘样本待独立行情数据回归。

改后：在两个人工构帧、使用端点差力度的合规模型中，指定前缀分别算得 ConsolDivEntry 与 TrendDiv 为真；活性、惯性、两种回复与配准均真，任意有限预算仍失败。B2 不由主干定义推出。033:24 用类比，033:26 对一对离开作比较，033:34 兼有实盘位置判断和回 B 断语；这些文字没有规定预算。与具名同域假设的蕴含和分离见证见 #2484，异类接口不作独立性定论。029:16 的趋势三分支与 098:16 的回拉后分类分列，行情回归待做。

**第 510 行第 1 句**

改前：维持 Chan.Hypotheses.DivReturnsToCenterStmt（Chan/Hypotheses/Dynamics.lean:101-114）原形不变，不动声明锁，仅要求后续存在时刻越过或触及离开侧核沿（与 Chan/Defs/Dynamics/Divergence.lean 的 DivCrossedCore、DivTouchedCore 显式区分越沿与离散落核），将 029:16 背驰转折定理三种结局改写为回拉后的完全分类（去无条件必然），实盘样本待独立行情数据回归。

改后：保留 Chan.Hypotheses.DivReturnsToCenterStmt 及其语句锁。结论是后来一个样本到达离开侧核沿的内侧闭半空间。DivCrossedCore 和 DivTouchedCore 在另行检验在线事件与后缀极值的接口中区分越沿和落核。029:16 的趋势背驰三分支不是这条结论；098:16 要求回拉后分类，实盘样本待独立回归。

**第 510 行第 2 句**

改前：依 #2478 与 #2484，原命题已由机器证明成立（Chan/Proofs/DynamicsCrossing.lean 的 divReturnsToCenter_of_exhaustion_pullback），且其六项前件中活性（LivenessHyp）、惯性（InertiaHyp）、当下背驰（divNow）与最近枢配准四项对越沿结论逻辑上可省略，仅由推力衰竭（ExhaustionHyp）与一致正回复（PullbackHyp）两项即可推出越沿（crossing_of_exhaustion_pullback 与 crossing_of_exhaustion_pullback_raw），该两项各自不可单删；若结论改为后续存在离散样本落入闭核则六项合取仍存在反模型（见 #2478）。

改后：研究镜像的 divReturnsToCenter_of_exhaustion_pullback 已证明现行命题；若合入 proof PR，再改引主干。越沿证明可略去活性、惯性、背驰与配准。推力衰竭和一致正回复构成一组充分条件；单删其中任一项，普遍保证便失效。#2478 的 exhaustion_necessary、pullback_necessary、full_jump 分别给出两个删项反例和六项齐备仍不落核的反例。

丙第 510 行第三句不需修改。乙第 504 行方案说明，改前：「若取 B1 或 B3，替换对应声明名与预算表述」；改后：「若取 B1，改用预设预算；若取 B3，桥与调用均要补入活性、惯性、一致正回复，不能沿用 B2 的调用条件。」

甲乙丙的「仅由……即可推出」作为充分性句子无误。乙「存在某个非负有限预算」原样保留。乙若选 B0，应换成事件及配准直接蕴含越沿，不再写存在预算或另需一致回复。新语句需同步写入 HISTORY 与 YAML，单审模板还没有产生两个相同的交付件。

## R11 不支持事实与取舍已完整分清

草案第七节为得失与倾向，未决清单实际在第八节。应补：B0 与局部比较两种选择；从「回拉」到核沿的解释以及外缘、核沿、离散落核的区别；是否改用或明确固定背驰读数与配对；在哪一输入域比较强弱；若选 B3，业务结论须保留哪几项；两版台账所指证明是否已合入；六变体之外的候选没有试锁。工程成本和语料贴近度不是定理。删除旧接口、选乙、在乙中用 B2 代 B1 或 B3 都是取舍；无锁预算、非蕴含和参数数目才是数学事实。申报的事实条目还含未加范围的「不重复」「不产生下游迁移成本」。

## 草案中不能照录的事实句

1. 第 11、12、216 至 218 行：「30 条定理」「35 条定理逐条核验」。实际 32 与 37，漏列两条 mem_observed。第 218 行称「全部 30 条定理」亦改。三份源码确实重编成功。
2. 第 73、105 行：「该论证省略了三项未证隐含公设」「依赖未公开证明的全局单调性、上下对称性与时间平移不变性」。三个全局公设是项目给的一组充分条件；上下同样的回拉作用在 033:26 明说，不是隐含；由 b/c 单对不能读出全时不变。105 行的「及 033:30」不可把反转 c 对 a+A+b 的案例当成同一对 b/c。
3. 第 141、533 行：「配合……同样推出越沿」「已足以与 PullbackHyp 推出越沿」。条件结论 B0 可以；无背驰和配准就直接断言价格必越沿则为假。反例见 B17Audit.b2_p_without_event。164、532 行的「独立命题／独立假设」若指相互独立，和已证单向链相冲突；应写各自不由定义推出。
4. 第 164、170、185、506 行：若将「divNow 实例化为……ConsolDivEntry」理解为给定反模型函数体，则不符。signalC 查段表及 DivOnline，另证 ConsolDivEntry 真；signalT 查段表及 TrendDiv。用单独的盘背判据同样可得反例，不能混同两个函数体。给定参数的真值不是一般算法或原典力度规律。
5. 第 210 至 214、506、532 行：「类型域不相交」「不重复」「与既有动力学假设均不重复」。只有列明的同域分离和严格链得到证明。第 212 行「均为因果形态或事后确认布尔定义」错误，至少 B-19、B-20 并非所述；B-20 的字面链在 Audit/Literal/DynamicsAndAudit。
6. 第 426 行「共命中 4 处」是四个文件行，按标识符出现次数为六；「无 Lean 调用方」在本基线受查范围成立。第 522 行「总键数不变，仍为 122 条」应写「Hypotheses 子集仍为 122，完整锁仍为 3560」。
7. 第 488 行「下确界趋零时可构造……」须保留原裁定第 304 行的条件「当距离 d 趋零时 g(d) 趋零」。第 498 行「仅登记有 Lean 定理或内核见证支撑的事实」不实，文中还有文献解读、拟议改动、后续行情工作；两份台账逐字同步尚未实施。
8. 第 502、504、506、510 行见上一节；「拆分」非逻辑等价，「收窄」不是同结论减少前件的数学方向，「回拉后完全分类」不是越沿定理，也不是 029:16 的原话。第 520、521、538 行以「数学结构诚实度」「原文缺证的『背驰推出推力衰竭』」「核心经验缺口」为依据偏好乙：预算是被选中的机制，不是文献指定要补的一环。
9. 第 535 行「删旧增新不产生下游迁移成本」应限为本基线没有待改的 Lean 调用方；声明锁、双台账乃至调用接口类型都涉及迁移。第 550 行「已完成等价的……试编」如指等价七步门禁则不实，macOS 编译、锁差及公理核验未执行 Linux 的预检全流程、头部、源码形状、沙箱等检查。
10. 第 75、98 行：「概念同构断言」须按定性释义读，不是给出数学同构；「029:16 将回拉后走势分为三类」不是该句逐字所说，趋势背驰与已回拉的起点不同。第 457 行「语义重叠」指接口重叠可以，不能把可证旧命题与反例可否定的新桥写成等价。
11. 补充源码 BridgeEvidence.lean:26 用「ExhaustionHyp ⊋ B1 ⊋ B2 ⊋ B3」，若符号指满足模型集合，包含方向正好相反。第 798 至 804 行称「残余恒零」「平方路径」，第二例实为负三次价，残余为 −(6i+6)，其同向正部才恒零。

内核类型直接引用的项目常量已从环境列到 logs/type-names.txt。raw、budget、固定版的 match 另外引用编译器生成的本地 raw.match_1，非手写研究谓词，也非主干常量。直接同形指源码结论及其定义等价，不指所有常量名的序列化逐字相同。

## 附录：内核补证的完整陈述

以下命名空间、记号及输入来自编译成功的同一份证据。B17Audit.Event 展开为背驰与最近枢配准，Cross 为同一方向半空间。

折叠记号与 B0：

```lean
namespace B17Audit
open Chan.Defs Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Limits
open Chan.Defs.Dynamics Chan.Hypotheses ChanResearch.B17Bridge

def B0 (s : DynamicsInputs)
    (q : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop) : Prop :=
  let h := prefixOf s.price (s.onset + 1)
  let d := (s.readStage s.depth h).val
  q h d s.side →
    (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = s.anchor) →
    ∃ t, s.onset < t ∧
      match s.side with
      | .up => s.price t ≤ s.anchor.hi
      | .down => s.anchor.lo ≤ s.price t

abbrev Event (s : DynamicsInputs) (q : DivPred) :=
  let h := prefixOf s.price (s.onset + 1)
  let d := (s.readStage s.depth h).val
  q h d s.side ∧ (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = s.anchor)
abbrev L (s : DynamicsInputs) := LivenessHyp s.rule s.readStage s.depth s.livenessBound s.price
abbrev I (s : DynamicsInputs) := InertiaHyp s.price s.accelerationCap
abbrev P (s : DynamicsInputs) := PullbackHyp s.anchor s.restore s.minRestoringForce
abbrev Lin (s : DynamicsInputs) := LinearPullbackHyp s.anchor s.restore 1 0
abbrev E (s : DynamicsInputs) := ExhaustionHyp s.residual s.side s.onset s.thrustBudget
abbrev B1 := DivImpliesExhaustionHyp
abbrev B2 := DivImpliesFiniteExhaustionHyp
abbrev B3 := DivImpliesExhaustionUnderDynHyp
end B17Audit
```

具体输入：

```lean
abbrev yes := marketC 1 inwardC 1
def asym (x : Rat) : Rat := if x < 3 then 3-x+1 else if 5 < x then -(x-5)-12 else 0
abbrev passed := marketC 1 asym 1
abbrev lowCap : DynamicsInputs := { consolNoBudget with accelerationCap := 0 }
```

```lean
theorem B17Audit.nonneg_budget_iff (s : DynamicsInputs) :
    (∃ b : Rat, ExhaustionHyp s.residual s.side s.onset b) ↔
    ∃ b : Rat, 0 ≤ b ∧ ExhaustionHyp s.residual s.side s.onset b
```

```lean
theorem B17Audit.b2_p (s : DynamicsInputs) (q : DivPred) :
    B2 s q → P s → B0 s q
```

```lean
theorem B17Audit.b3_lip (s : DynamicsInputs) (q : DivPred) :
    B3 s q → L s → I s → P s → B0 s q
```

```lean
theorem B17Audit.active_agreement :
    Event yes signalC ∧ L yes ∧ I yes ∧ P yes ∧ E yes ∧
    B1 yes signalC ∧ B2 yes signalC ∧ B3 yes signalC ∧ B0 yes signalC
```

```lean
theorem B17Audit.two_refute_b0 : ¬ B0 consolNoBudget signalC ∧ ¬ B0 trendNoBudget signalT
```

```lean
theorem B17Audit.crossed_without_budget :
    Event passed signalC ∧ L passed ∧ I passed ∧ P passed ∧ Lin passed ∧
    B0 passed signalC ∧ (∀ b : Rat, ¬ ExhaustionHyp passed.residual .up 8 b) ∧
    ¬ B3 passed signalC
```

```lean
theorem B17Audit.finite_without_crossing :
    Event consolNoPull signalC ∧ E consolNoPull ∧ B1 consolNoPull signalC ∧
    B2 consolNoPull signalC ∧ B3 consolNoPull signalC ∧ ¬ B0 consolNoPull signalC
```

```lean
theorem B17Audit.vacuous (s : DynamicsInputs) : B0 s (fun _ _ _ => False)
```

```lean
theorem B17Audit.free_pair_fails : Chan.Audit.Literal.b31_localPairwiseArgumentUnforced
```

```lean
theorem B17Audit.strengthened_pair_closes : Chan.Audit.Literal.m19bD0_strengthenedPullbackClosure
```

```lean
theorem B17Audit.b2_p_without_event :
    B2 consolNoBudget (fun _ _ _ => False) ∧ P consolNoBudget ∧
    ¬ ChanExplore.B17.Cross consolNoBudget
```

```lean
theorem B17Audit.b3_p_without_crossing :
    Event lowCap signalC ∧ L lowCap ∧ P lowCap ∧ Lin lowCap ∧
    B3 lowCap signalC ∧ ¬ B0 lowCap signalC
```

## 附录：草案的定理名单

```lean
#print axioms Chan.Proofs.DynamicsCrossing.scalar_crossing
#print axioms Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback_raw
#print axioms Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback_budget
#print axioms Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback
#print axioms Chan.Proofs.DynamicsCrossing.divReturnsToCenter_of_exhaustion_pullback
#print axioms ChanResearch.B17Bridge.exhaustion_implies_B1
#print axioms ChanResearch.B17Bridge.B1_implies_B2
#print axioms ChanResearch.B17Bridge.B2_implies_B3
#print axioms ChanResearch.B17Bridge.crossing_of_B1
#print axioms ChanResearch.B17Bridge.crossing_of_B2
#print axioms ChanResearch.B17Bridge.crossing_of_B3
#print axioms ChanResearch.B17Bridge.mem_observedC
#print axioms ChanResearch.B17Bridge.consol_event_online
#print axioms ChanResearch.B17Bridge.consol_signal_and_reg
#print axioms ChanResearch.B17Bridge.marketC_live
#print axioms ChanResearch.B17Bridge.marketC_inertia
#print axioms ChanResearch.B17Bridge.strongLinearInwardC_pull
#print axioms ChanResearch.B17Bridge.period_residualC
#print axioms ChanResearch.B17Bridge.consolNoBudget_no_finite_budget
#print axioms ChanResearch.B17Bridge.consol_stays_above
#print axioms ChanResearch.B17Bridge.countermodel_consol_refutes_all_bridges
#print axioms ChanResearch.B17Bridge.mem_observedT
#print axioms ChanResearch.B17Bridge.trend_event_data
#print axioms ChanResearch.B17Bridge.trend_signal_and_reg
#print axioms ChanResearch.B17Bridge.trendNoBudget_live
#print axioms ChanResearch.B17Bridge.trendNoBudget_inertia
#print axioms ChanResearch.B17Bridge.strongLinearInwardT_pull
#print axioms ChanResearch.B17Bridge.trendNoBudget_residual
#print axioms ChanResearch.B17Bridge.trendNoBudget_no_finite_budget
#print axioms ChanResearch.B17Bridge.trendNoBudget_stays_above
#print axioms ChanResearch.B17Bridge.countermodel_trend_refutes_all_bridges
#print axioms ChanResearch.B17Bridge.B1_not_implies_exhaustion
#print axioms ChanResearch.B17Bridge.matched_budgetC
#print axioms ChanResearch.B17Bridge.B2_not_implies_B1
#print axioms ChanResearch.B17Bridge.B3_not_implies_B2
#print axioms ChanResearch.B17Bridge.B1_not_implies_liveness_pullback_linear
#print axioms ChanResearch.B17Bridge.B1_not_implies_inertia
```
