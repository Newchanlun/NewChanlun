## W4 退出报告

主干 `1003df70fb14f6b63fd1eb06b862ffc1f16fc607`。各条结论以各票对账评论为准，本报告只作汇总与指针。

### 一、退出条件

总计划波次表 W4 行的退出条件：抽象核、基底线、动力线、极限线、审计线的票关闭。FM-52 并行推进，不计入退出条件。基础设施票 #2633、#2634 也不计入。

| 批次 | 票号与票键 | 入库 PR 与 squash 提交 | 对账评论 |
|---|---|---|---|
| 批 1 | #2622 FM-20、#2623 FM-30、#2624 FM-40a、#2625 FM-40b | #2635（`f8464b4779`，四票证明）、#2643（`285b25acc9`，补充陈述） | [#2622](https://github.com/Newchanlun/NewChanlun/issues/2622#issuecomment-7511561934)、[#2623](https://github.com/Newchanlun/NewChanlun/issues/2623#issuecomment-7511563321)、[#2624](https://github.com/Newchanlun/NewChanlun/issues/2624#issuecomment-7511564716)、[#2625](https://github.com/Newchanlun/NewChanlun/issues/2625#issuecomment-7511565936) |
| 审计线 | #2626 至 #2631（FM-80 至 FM-85） | #2636（`ce46b9dbd5`，B-1 至 B-14）、#2637（`dbb91e0dbb`，B-15 至 B-46）、#2646（`fc426d3098`，台账登记） | [#2626](https://github.com/Newchanlun/NewChanlun/issues/2626#issuecomment-7513066323)、[#2627](https://github.com/Newchanlun/NewChanlun/issues/2627#issuecomment-7513069587)、[#2628](https://github.com/Newchanlun/NewChanlun/issues/2628#issuecomment-7513072625)、[#2629](https://github.com/Newchanlun/NewChanlun/issues/2629#issuecomment-7513075475)、[#2630](https://github.com/Newchanlun/NewChanlun/issues/2630#issuecomment-7513078608)、[#2631](https://github.com/Newchanlun/NewChanlun/issues/2631#issuecomment-7513081853) |
| 批 2 | #2649 FM-21、#2650 FM-31、#2651 FM-40c | #2655（`93e86d5585`） | [#2649](https://github.com/Newchanlun/NewChanlun/issues/2649#issuecomment-7521345038)、[#2650](https://github.com/Newchanlun/NewChanlun/issues/2650#issuecomment-7521349151)、[#2651](https://github.com/Newchanlun/NewChanlun/issues/2651#issuecomment-7521353205) |
| 批 3 | #2667 FM-22、#2668 FM-23、#2669 FM-50、#2670 FM-32 | #2682（`df15b54b2f`） | [#2667](https://github.com/Newchanlun/NewChanlun/issues/2667#issuecomment-7535578015)、[#2668](https://github.com/Newchanlun/NewChanlun/issues/2668#issuecomment-7535581236)、[#2669](https://github.com/Newchanlun/NewChanlun/issues/2669#issuecomment-7535584370)、[#2670](https://github.com/Newchanlun/NewChanlun/issues/2670#issuecomment-7535587442) |
| 批 4 | #2695 FM-24、#2696 FM-33 | #2703（`8852fec33e`） | [#2695](https://github.com/Newchanlun/NewChanlun/issues/2695#issuecomment-7544845779)、[#2696](https://github.com/Newchanlun/NewChanlun/issues/2696#issuecomment-7544847023) |
| 批 5 | #2708 FM-25、#2709 FM-34 | #2726（`2663371682`） | [#2708](https://github.com/Newchanlun/NewChanlun/issues/2708#issuecomment-7564413269)、[#2709](https://github.com/Newchanlun/NewChanlun/issues/2709#issuecomment-7564414824) |
| 批 6 | #2718 FM-41 | #2734（`be33c71054`） | [#2718](https://github.com/Newchanlun/NewChanlun/issues/2718#issuecomment-7570333086) |
| 批 7 | #2730 FM-51 | #2745（`1003df70fb`）；阶梯读数：冻结的 27 条在第一级全部证出，都在第一轮，含第 3 项的三条惯性界，第二级与第三级没有可跑的陈述；22 条见证随冻结件入库（[第一级读数](https://github.com/Newchanlun/NewChanlun/issues/2730#issuecomment-7570891529)、[入库 PR](https://github.com/Newchanlun/NewChanlun/issues/2730#issuecomment-7571911809)） | 对账评论待发 |

上表 22 张票已关；#2730 的入库 PR 已合入，票未关，对账评论待发。

### 二、承重定理清单

方法：引用边从主干 Lean 环境里每个定理的证明项取，范围是 `Chan/Proofs/` 的 76 个模块。私有引理与编译器生成的辅助常量不单列，经它们传递的引用记到公开定理上；公开定义不作中转。只统计 `Chan/Proofs/` 内的引用，`ChanTest/` 与 `Chan/Audit/` 不计。计数是「引用它的其他模块的公开定理条数」。公开定理共 1699 条，其中被至少 5 条其他模块公开定理引用的有 99 条。下表是被引最多的前 20 条；第 19 至 25 条被引数同为 13，表按数据文件顺序截取。

| # | 定理 | 所在模块 | 其他模块公开定理引用条数 | 引用方模块数 |
|---:|---|---|---:|---:|
| 1 | `Chan.Proofs.InterfaceLaws.firstSeedFrom_info` | `Chan.Proofs.InterfaceLaws` | 38 | 10 |
| 2 | `Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem?` | `Chan.Proofs.PenInvariantsBase` | 32 | 6 |
| 3 | `Chan.Proofs.CanonicalTower.mem_ends` | `Chan.Proofs.CanonicalTowerBase` | 31 | 11 |
| 4 | `Chan.Proofs.InterfaceLaws.window?_le_len` | `Chan.Proofs.InterfaceLaws` | 30 | 7 |
| 5 | `Chan.Proofs.CanonicalTower.ranked_mem` | `Chan.Proofs.CanonicalTowerBase` | 19 | 7 |
| 6 | `Chan.Proofs.PenInvariantsBase.scanFractalsFrom_spec` | `Chan.Proofs.PenInvariantsBase` | 19 | 2 |
| 7 | `Chan.Proofs.KlineBasics.klineNormalize_eq_nil_iff` | `Chan.Proofs.KlineBasics` | 18 | 5 |
| 8 | `Chan.Proofs.KlineBasics.klineNormalize_snoc_of_inclusion` | `Chan.Proofs.KlineBasics` | 18 | 4 |
| 9 | `Chan.Proofs.KlineBasics.klineNormalize_getLast_source` | `Chan.Proofs.KlineBasics` | 17 | 4 |
| 10 | `Chan.Proofs.KlineBasics.klineNormalize_snoc_of_not_inclusion` | `Chan.Proofs.KlineBasics` | 16 | 4 |
| 11 | `Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule` | `Chan.Proofs.PenInvariantsUniqueness` | 16 | 2 |
| 12 | `Chan.Proofs.PenBridge.pen_dir_ne_of_link` | `Chan.Proofs.PenBridge` | 16 | 2 |
| 13 | `Chan.Proofs.CanonicalTower.win_fields` | `Chan.Proofs.CanonicalTowerBase` | 15 | 8 |
| 14 | `Chan.Proofs.InterfaceLaws.window?_prefix` | `Chan.Proofs.InterfaceLaws` | 14 | 5 |
| 15 | `Chan.Proofs.InterfaceLaws.dual_core` | `Chan.Proofs.InterfaceLaws` | 14 | 4 |
| 16 | `Chan.Proofs.PenInvariantsDecomp.inv1_validPenDecomp` | `Chan.Proofs.PenInvariantsDecomp` | 14 | 3 |
| 17 | `Chan.Proofs.HistoryBasics.delayedCausal_of_le` | `Chan.Proofs.HistoryBasics` | 14 | 2 |
| 18 | `Chan.Proofs.RhythmBasics.constructionOutcome?_eq_none_iff` | `Chan.Proofs.RhythmBasics` | 14 | 1 |
| 19 | `Chan.Proofs.CanonicalTower.emptyTower_unique` | `Chan.Proofs.CanonicalTowerBase` | 13 | 3 |
| 20 | `Chan.Proofs.SegLand.markFirstAbsorb_le` | `Chan.Proofs.SegLandBase` | 13 | 2 |

完整的 99 条在孤立分支 `pack/w4-stmts` 提交 `f8d80aeb48eec0ab4bf7ba97e035c77e5f1c056c` 的 `pack/w4-stmts/exit/loadbearing-final.tsv`；全部 1699 条公开定理的计数在同目录 `loadbearing-final.json`，导出程序与计算方法是同目录的 `W4Graph.lean`、`graph.py`，原始引用边是 `w4graph-final.tsv`。

### 三、开放障碍清单

下列条目从各票对账评论的「留给后续」「未决与转出」与类别为「部分完成」「未决」的条目收来，#2730 的照票上反例先行与复核合稿评论收。各条的完整限定以出处为准。

**甲、受锁定义上的现象**（均未裁是否改受锁声明）

| 条目 | 出处 | 承接或等待 |
|---|---|---|
| 现式规范塔 `Chan.Defs.Level.IsLocalCanonical` 锚在起点 0，起点 0 无候选而后续位置有候选的输入只得到空塔；是否需要允许跳过前导段的塔语义未裁（可对照 `formal_math/Chan/Proofs/SameLevelSearchLead.lean`）。 | [#2649](https://github.com/Newchanlun/NewChanlun/issues/2649#issuecomment-7521345038) | 本清单登记，未指定承接票 |
| 定理前提 `AllExtendInitialCore` 只覆盖首三段即成核、没有前导段的情形；带前导段的永久震荡没有一般陈述。是否修改同级别规则或不设上限规则的定义以改变空塔或四段不闭块行为，须走声明评审。 | [#2668](https://github.com/Newchanlun/NewChanlun/issues/2668#issuecomment-7535581236) 第 4、6 项 | 声明评审 |
| 默认九段进位参数档在手给带向上进入段的 8 段折线 `[0, 10, 6, 9, 7, 20, 16, 19, 17]` 上判为升级（`carryClass … 0 8 = some 1`），手给 `.requireEntry` 档在该输入上的块尾列表只有 `(5, 0)`；两条一般陈述只覆盖首段向下的 7 段标准上涨折线，带进入段情形的一般陈述（含 `.requireEntry` 档是否一般不判升级）尚无。 | [#2667](https://github.com/Newchanlun/NewChanlun/issues/2667#issuecomment-7535578015) 第 5 项 | 未指定承接票 |
| 在手给 28 根点价列 `erasureFull28` 上，延拓后声明式 `ValidPenDecomp` 仍允许保留前缀两笔再续一笔，而 `parsePens` 在新的全局低点处逐级退栈将其全部撤销（`ChanTest.PenBasicsWitnesses.fm32_witness_erasure_not_forced_by_validPenDecomp`）；在前提 `fm32HasSixOrdered P` 下，一般历史上笔读数（读 `parsePens` 或 `penPivots` 输出）的确认延迟无界。是否要求解析器在声明式语义允许时保留已报出的笔未裁。 | [#2670](https://github.com/Newchanlun/NewChanlun/issues/2670#issuecomment-7535587442) 第 7a 项与留给后续 | 本清单登记，未裁 |
| 一般历史上合并级与原始级时钟读数的延迟无界来自延拓后 `parsePens` 撤销前缀上的已确认段，与 #2670 的现象同源；原始级延迟为 1 的另一组读数 `fm33RawSettledConfirmedAtRightEnd`、`fm33RawSettledConfirmedCountUpToRightEnd` 尚无一般历史上的否定结论。 | [#2696](https://github.com/Newchanlun/NewChanlun/issues/2696#issuecomment-7544847023) 第 7c 项 | 等 #2670 这一条的走向 |
| FM-33 冻结的主配置「破坏当且仅当有后继段」不带每笔严格正宽时被含零长度笔的手给笔列 `cand5b` 证否（`ChanTest.SegmentBasicsMainRefutation.refute_fm33_segmentTrace_main_confirmed_iff_has_successor`），补充陈述 `Chan.Proofs.SegmentBasics.fm33_segmentTrace_main_confirmed_iff_has_successor_of_pos` 带每笔严格正宽前提 `hpos`（非主配置同题定理同样带 `hpos`）；`parsePens` 的输出是否总满足严格正宽没有写成陈述。 | [#2696](https://github.com/Newchanlun/NewChanlun/issues/2696#issuecomment-7544847023) | 未指定承接票 |
| `Chan.Defs.Level.classifyTrend` 承认两中枢首尾紧挨（`z1.stop = z2.start`）的趋势，而 `Chan.Defs.Signal.firstPoint` 要求中间至少一个连接段（`prev.stop < z.start`）；`Chan.Defs.Center.thirdAt` 的时序门 `z.start + 3 ≤ k` 排除离开段恰是成核第三段的形态，`Chan.Defs.Signal.thirdPoint` 的阶段门同源。 | [#2708](https://github.com/Newchanlun/NewChanlun/issues/2708#issuecomment-7564413269)，登记于[冻结评论](https://github.com/Newchanlun/NewChanlun/issues/2708#issuecomment-7547075000) | 本票不改定义，等开放障碍评估是否动声明 |
| 现行 `Finished` 允许零中枢完成块，外缘相触或方向混杂的带中枢完成块使 `classifyTrend` 为 `none`，且 `classifyTrend` 不检查成核三段方向（本票未作为声明问题登记）。 | [#2695](https://github.com/Newchanlun/NewChanlun/issues/2695#issuecomment-7544845779) | 是否收紧受锁声明未裁 |
| 现式 `DecompExistsSpec` 规格较宽，仅靠空塔或单块塔即对一切规则成立，小模型上试过的三个更强候选均有规则实例反例。 | [#2669](https://github.com/Newchanlun/NewChanlun/issues/2669#issuecomment-7535584370) | 若需有内容的完整分解存在规格，等声明评审 |

**乙、形状未定或缺接口的定理**

| 条目 | 出处 | 承接或等待 |
|---|---|---|
| 第 6a 项：分解定理一仅证有限段列上 `Chan.Proofs.TrendTypeBasics.IsClassifiedChain` 的存在充要条件，与具体规则产出的塔对齐的版本形状未定。第 6c 项：交替性仅证有限段列在后继可成核前提下的下一块存在性；无限路径上同级别完成块流的完整版形状未定，缺跨前缀的块身份，以及具体的读数器连同其所需的活性前提。 | [#2695](https://github.com/Newchanlun/NewChanlun/issues/2695#issuecomment-7544845779) | W5 P0，见第四节 |
| 第 6 项跨级别买卖点级别定理与第 8b 项跨级买点定律改正版本体，均缺塔上相邻两层 `StageLedger` 相容约束、跨层 `StrengthJudge` 对应契约与跨层信号接口；第 8b 项另等 #2597 冻结无本级一类点时的跨级替代锚接口。 | [#2708](https://github.com/Newchanlun/NewChanlun/issues/2708#issuecomment-7564413269) | W5 P0，见第四节 |
| 第 7 项：在 `StructuralCompletenessR1` 与 `StructuralCompletenessR2` 两种读法下的否定结论之外，更贴近票面且成立的读法未找到。 | #2708 同上 | 等甲组 #2708 两处现象的处置 |
| 第 11 项：U-3（`BreakoutRetest` 开关接入正式接口）仍留台账 B-11 待选；#2320 裁定四第 4.4 节三卖离开段与一买结构出核对齐尚无一般定理。第 10a 项带完成块的同规则反例须另寻段表；第 12 项若 FM-41 需更多夹具须另补。 | #2708 同上 | 台账 B-11；定口径（限定端价等于极值再证，或另开决策改受锁定义） |
| 第 8a 项「一类点与情形一的强双向等价」不成立（`ChanTest.DivergenceWitnesses.wit_sameHistory_firstSell_not_divergentExit`），一类点成立时终结标签取情形一的直接陈述未给出；第 8c 项「小转大必要条件的无预设版」在自由 `Chan.Defs.Dynamics.DivAnalysis` 下不成立（`ChanTest.DivergenceWitnesses.wit_smallToBig_separation_and_premise`）；第 8f 项「两可延拓」只有 `DivOnline = true` 前提下的价格层版本 `Chan.Proofs.DivergenceBasics.divOnline_two_way_extension`，「延拓出下一个中枢」须固定分析器。 | [#2718](https://github.com/Newchanlun/NewChanlun/issues/2718#issuecomment-7570333086) | 8a 等前缀完成块判定与延拓 `confirmedCase?` 的对齐接口及台账 B-18；8c 等跨层规范塔及大级完成块与次级中枢的覆盖耦合公理；8f 等规范分析器与跨前缀接口 |
| 第 10 项真值向量 `1101` 的见证建在手给抽象窗上，在锚覆盖（若有）落于 `[w.earlier.first, w.later.first]` 的窗口上由 `Chan.Proofs.DivergenceLimitsExtremeRef.c2_imp_c3_of_cover_within` 不可达；第 11 项 `formal_math/ChanTest/SignalWitnesses.lean` 未标 `@[expose]`，跨模块不能直接展开其两份 `DivFrame`。 | #2718 同上 | 调整参照集口径时评估；下游需要时另补 |
| 第 7b 项：把信号层区间套事件（如 `Chan.Defs.Dynamics.NestedDivChain`）对应到 `LevelTower` 的锁定父块最右链，缺所选父块约定与同一快照闭来源跨度到塔半开原始块的保序边界映射。（第 4 项未决部分已随 #2669 入库补齐，附切点行数至少为 1 的前提；第 10b 项转交 FM-22、FM-23。） | [#2649](https://github.com/Newchanlun/NewChanlun/issues/2649#issuecomment-7521345038) | 等补该约定与映射 |
| 第 4 项：换价后重新分解下的形态不变性未定陈述；第 5 项：跨代理实例（如 EMA、MACD 代理与三分量力度配方）之间的等价与不等价表未定陈述。 | [#2651](https://github.com/Newchanlun/NewChanlun/issues/2651#issuecomment-7521353205) | 第 4 项等分析器换价律或换价前后帧与账本之间的对应关系；第 5 项等统一代理适配接口与跨代理等价口径 |
| B-37 次级震荡中点越界的实际终结层：主干缺同级监控对象与实际终结次级震荡读取器。 | [#2622](https://github.com/Newchanlun/NewChanlun/issues/2622#issuecomment-7511561934) 第 7 项转 #2630；[#2630](https://github.com/Newchanlun/NewChanlun/issues/2630#issuecomment-7513078608)；[#2669](https://github.com/Newchanlun/NewChanlun/issues/2669#issuecomment-7535584370) 第 5（b）项 | 等主干补两项接口 |
| 第 6 项：未承担一般跨组合型不连续或回吐趋零的极限，带参数的两个全称式未入库，没有指定转出票；默认力度实例按票面留给 FM-42。 | [#2625](https://github.com/Newchanlun/NewChanlun/issues/2625#issuecomment-7511565936) | 极限部分无承接票；默认力度实例 FM-42 |
| 冻结评论记载了带来源字段的记录的更强写法与边界，不纳入本次冻结。 | [#2623](https://github.com/Newchanlun/NewChanlun/issues/2623#issuecomment-7511563321) | 未指定承接票 |
| 第 6 项稠密性（延伸目标）；`Chan.Proofs.LivenessBasics.not_uniform_boundedTermination_of_minThree_tower` 去掉「段数不超过历史长度」前提的反例只做了纸面构造，没有内核见证。 | [#2669](https://github.com/Newchanlun/NewChanlun/issues/2669#issuecomment-7535584370) | 稠密性等 `InfPath` 上的拓扑与稠密性定义定型后再立项 |
| 第 3b 项：把主干核心定理改写为以 `BaseInterface` 为前提的版本，还等受锁层补齐将 `History` 前缀流适配到异构 `b.Input` 的接口；第 5 项：任意播种的细周期 MACD 否证版本未写成陈述。 | [#2709](https://github.com/Newchanlun/NewChanlun/issues/2709#issuecomment-7564414824) | 第 3b 项另等丙组接口律 |
| 有限格 `Fin 8` 上的全局有界性需补首特征列转折相关的活性或结构前提；与第 3a 项有界定理同前提的稠密序否证未写成陈述；非主配置延拓稳定或按段终点定位的有限等待需另加前提；第 4 项周期族上起点相差 4 的倍数相遇等读数未写成陈述。 | [#2696](https://github.com/Newchanlun/NewChanlun/issues/2696#issuecomment-7544847023) | 若需要另行立项 |
| 第 6 项九段进位区间 `[4015, 4122]` 内核判例缺仓内行情与端点数据出处；第 9 项「连接段最完美」的第二准则缺受锁的偏好族定义。 | [#2667](https://github.com/Newchanlun/NewChanlun/issues/2667#issuecomment-7535578015) | 等可溯源输入数据；等声明评审定型 |
| 第三条惯性界按 DIF 读峰值的变体未证（复核在 `t ≤ 160` 上线性规划求得无绿柱时 `DIF_s` 最大约 `68.84a`，没有初等证法，维持按 DEA 读）；`Chan.Proofs.HypothesesBasics.core_hit_in_closed_window` 的联合前提还没有内核见证；`Chan.Proofs.HypothesesBasics.adversarial_extension_fixed_inertia` 的 `1 ≤ onset` 多余。 | [#2730 反例先行](https://github.com/Newchanlun/NewChanlun/issues/2730#issuecomment-7566519093)、[复核合稿](https://github.com/Newchanlun/NewChanlun/issues/2730#issuecomment-7566832518) | 留给后续，对账评论待发 |

**丙、只能按类型或按定义成立的项**

| 条目 | 出处 | 承接或等待 |
|---|---|---|
| `Chan.Defs.Base.BaseInterface` 只有 `Input` 与 `build` 两个字段、没有接口律字段，「满足基底接口」只在类型层成立。 | [#2709](https://github.com/Newchanlun/NewChanlun/issues/2709#issuecomment-7564414824)，[登记评论](https://github.com/Newchanlun/NewChanlun/issues/2709#issuecomment-7547838664) | 另立 `decl` 票加接口律（若考虑共端律，`segmentBase` 不满足 `Zigzag`） |
| 第 1 项：`Chan.Proofs.DivergenceBasics.divOnline_delayedCausal` 在自由 `DivAnalysis` 下仅按类型与截断幂等成立，不含动力学内容。 | [#2718](https://github.com/Newchanlun/NewChanlun/issues/2718#issuecomment-7570333086) | 等分析器约束到由同一底层路径提取的跨前缀一致规范塔 |
| 第 6 项：`Chan.Proofs.DivergenceBasics.trendEndClassify_disjoint` 由 `Option TrendEndCase` 单值按定义成立，不证三条件本身互斥；情形三与前两者的条件重叠，重叠标签的优先次序登记为部分待选。 | #2718 同上 | 台账 B-18 |
| `ChanTest.HypothesesWitnesses.wit_drop_divNow_separates_divReturnsToCenterHyp` 的「成立」一侧是真空成立；`ChanTest.HypothesesWitnesses.wit_efficientPriceMarket_violated` 只因估值取恒 0 而成立。 | [#2730 反例先行](https://github.com/Newchanlun/NewChanlun/issues/2730#issuecomment-7566519093) | 留给后续，对账评论待发 |

**丁、审计线与门禁**

| 条目 | 出处 | 承接或等待 |
|---|---|---|
| 三项台账问题：B-27、B-30、B-39 的 `target_audit_status`（保留 `已分离` 或改为空）；B-10 的验收口径（改指结构分离见证，或由 `decl` 新增不含均线字段的结构载体，旧陈述 `Chan.Audit.Literal.b10_v1AndV4Separated`）；七个已否证组的 `delivery_state` 写法。 | [#2598 补记](https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7508908486)；#2626 至 #2631 留给后续 | #2598，未裁 |
| 审计线仍留空的五组：B-6（历史逆势跳空两种读法的共同输入定义）、B-10、B-17（绑定同一价格路径、塔与切点的后继事件接口）、B-22（由实际可比较窗得到的非背驰读数）、B-37（见乙组）；第 54 课同图双分解复算与九例内核判例中的八例缺行情或图表数据，B-45 如做行情检验等独立历史行情数据。 | #2598 同上；[#2626](https://github.com/Newchanlun/NewChanlun/issues/2626#issuecomment-7513066323)、[#2631](https://github.com/Newchanlun/NewChanlun/issues/2631#issuecomment-7513081853) | 等相应接口或数据 |
| `formal_math/Chan/Proxy/` 的 35 个顶层声明不在声明锁里，受锁前缀不含 `Chan.Proxy`；是否加进受锁前缀并补锁。 | [#2598 补记](https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7501665518)；[#2624](https://github.com/Newchanlun/NewChanlun/issues/2624#issuecomment-7511564716) | #2598，只登记未改门禁 |
| #2598 清单七项：46 组机检反例与修复补齐、30 组目标为「已分离」的审核状态、字面层自由布尔或自由数值输入的对照、全节点蓝图与声明映射、`ChanChallenge` 业务清单、十六道机械门禁现状登记、`Chan.Proofs.DivergenceLimitsBoundedTerm.CarryCapBridge` 的去留。 | #2598 正文 | #2598（开着） |

**戊、研究库线承接的定义问题**

| 条目 | 出处 | 承接或等待 |
|---|---|---|
| 定义票 #2732：离开段是否计入前枢、首个后枢起扫点、单层一买不可达。第三问与 #2296 冻结收尾结论[第四节第 4 条](https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7488999637)相关。 | #2732 | 研究库线牵头 |
| 走势类型层：在中枢块之上按相邻中枢的 `zZone.hull` 同向分离归并成趋势。与 #2695 第 6a、6c 项的「规范塔对齐的分解定理一」「完成块流接口」是同一缺口。 | 初步结果在 draft PR #2752 | 研究库线先做候选定义与证伪；W5 P0，见第四节 |

### 四、W5 首要承接（P0）

1. 走势类型层与 #2695 第 6a、6c 项的欠账：W5 一开在 #2293 下建 M9 补票承接，研究库线 draft PR #2752 的候选定义与证伪作输入；与 FM-61 共用「完成块流接口」的声明评审。
2. #2732：研究库线牵头；第三问与 #2296 冻结收尾结论第四节第 4 条交叉引用。
3. FM-25（#2708）的未决项：乙组第 6、8b、7、11 项与甲组两处受锁声明现象。

W5 计划内的票：总计划波次表 W5 行的退出条件是 FM-60b、FM-42、FM-61、FM-62 关闭；#2296 计划附录批次表第 8 批是 FM-60b、FM-61，随后 FM-42、FM-62，进入条件为 W4 退出。
