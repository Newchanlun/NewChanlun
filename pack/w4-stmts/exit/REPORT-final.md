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
| 批 7 | #2730 FM-51 | #2745（`1003df70fb`）；阶梯读数：冻结的 27 条在第一级全部证出，都在第一轮，含第 3 项的三条惯性界，第二级与第三级没有可跑的陈述；22 条见证随冻结件入库（[第一级读数](https://github.com/Newchanlun/NewChanlun/issues/2730#issuecomment-7570891529)、[入库 PR](https://github.com/Newchanlun/NewChanlun/issues/2730#issuecomment-7571911809)） | [对账](https://github.com/Newchanlun/NewChanlun/issues/2730#issuecomment-7574709637) |

上表 23 张票都已关闭（#2730 于 2026-12-10 关票），W4 的退出条件已满足。

### 二、承重定理清单

方法：`W4Graph.lean` 从主干 Lean 环境中名字以 `Chan.Proofs.` 或 `_private.Chan.Proofs.` 开头的常量提取定理证明项与定义体的直接引用，导入 `Chan/Proofs/` 的 76 个模块，模块归属取环境的模块索引。`graph.py` 只以公开定理为计数端点；非公开定理与 `_private` 常量（含私有定义）可中转，编译器辅助常量不单列，公开定义和其他命名空间常量不中转。`ChanTest/` 与 `Chan/Audit/` 不计。计数是「引用它的其他模块公开定理条数」，另计引用方模块数。公开定理共 1699 条，其中被至少 5 条其他模块公开定理引用的有 99 条。下表按数据文件顺序取前 20 条；第 19 至 25 条被引数同为 13，截断处未穷尽同数条目。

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

以下来自各票对账评论的「留给后续」「未决与转出」及「部分完成」「未决」项，#2730 取自反例先行、复核合稿与对账评论。完整限定以出处为准；后续票已补足的事项不重复列为开放项。

**甲、受锁定义或现行实现上的现象**

- 现式规范塔 `Chan.Defs.Level.IsLocalCanonical` 锚在起点 0，起点 0 无候选而后续位置有候选时只得空塔；是否允许跳过前导段未裁（[#2649](https://github.com/Newchanlun/NewChanlun/issues/2649#issuecomment-7521345038)）。
- `AllExtendInitialCore` 只覆盖首三段即成核且无前导段，带前导段的永久震荡没有一般陈述；是否改同级别或不设上限规则以改变空塔或四段不闭块，须走声明评审。`sameLevel_zero_unseeded_head_with_later_seed_no_legacy` 的 `hi` 可由 `hlater` 推出（[#2668](https://github.com/Newchanlun/NewChanlun/issues/2668#issuecomment-7535581236) 第 4、6 项与留给后续）。
- 一般陈述只覆盖首段向下的 7 段标准上涨折线；手给带向上进入段的 8 段折线在默认档判升级，`.requireEntry` 档的块尾列表只有 `(5, 0)`，带进入段的一般陈述尚无（[#2667](https://github.com/Newchanlun/NewChanlun/issues/2667#issuecomment-7535578015) 第 5 项）。
- `erasureFull28` 上，声明式 `ValidPenDecomp` 允许保留前缀两笔再续一笔，`parsePens` 却在新的全局低点撤销；在 `fm32HasSixOrdered P` 下，一般历史的笔读数延迟无界。是否要求解析器保留已报出的笔未裁。第 8b 项经两轮封闸未找到弱于全相邻成笔的声明式唯一性条件，保留 `parsePens` 确定性与歧义见证，调整声明式分解定义时再重评（[#2670](https://github.com/Newchanlun/NewChanlun/issues/2670#issuecomment-7535587442)）。
- 在 `fm33HasInfiniteAsc P` 下，一般历史的合并级与原始级时钟读数延迟无界，源于 `parsePens` 撤销前缀已确认段，与 #2670 同源；全相邻成笔子类上原始级延迟为 1 的 `fm33RawSettledConfirmedAtRightEnd`、`fm33RawSettledConfirmedCountUpToRightEnd`，尚无一般历史上的否定结论。主配置「破坏当且仅当有后继段」不带每笔严格正宽时被含零长度笔的 `cand5b` 证否，主配置补充定理与非主配置同题定理均带 `hpos`，`parsePens` 输出是否总满足严格正宽未写成陈述（[#2696](https://github.com/Newchanlun/NewChanlun/issues/2696#issuecomment-7544847023)）。前者等 #2670 的走向。
- `Chan.Defs.Level.classifyTrend` 承认两中枢首尾紧挨的趋势，`Chan.Defs.Signal.firstPoint` 却要求中间至少一个连接段；`Chan.Defs.Center.thirdAt` 的 `z.start + 3 ≤ k` 排除离开段恰是成核第三段的形态，`Chan.Defs.Signal.thirdPoint` 的阶段门同源（[#2708](https://github.com/Newchanlun/NewChanlun/issues/2708#issuecomment-7564413269)，[冻结评论](https://github.com/Newchanlun/NewChanlun/issues/2708#issuecomment-7547075000)）。等开放障碍评估。
- `Finished` 允许零中枢完成块，外缘相触或方向混杂的带中枢完成块使 `classifyTrend` 为 `none`，且不检查成核三段方向；本票未作为声明问题登记，是否收紧未裁（[#2695](https://github.com/Newchanlun/NewChanlun/issues/2695#issuecomment-7544845779)）。
- `DecompExistsSpec` 仅靠空塔或单块塔即对一切规则成立，小模型上试过的三个更强候选均有规则实例反例；若需有内容的完整分解存在规格，等声明评审（[#2669](https://github.com/Newchanlun/NewChanlun/issues/2669#issuecomment-7535584370)）。

**乙、定义、定理、接口与见证的后续项**

- #2695 第 6a 项只证有限段列上 `Chan.Proofs.TrendTypeBasics.IsClassifiedChain` 的存在充要条件，与具体规则产出的塔对齐的版本形状未定；第 6c 项只证有限段列在后继可成核前提下的下一块存在性，无限路径完成块流缺跨前缀块身份、读数器及活性前提（[#2695](https://github.com/Newchanlun/NewChanlun/issues/2695#issuecomment-7544845779)）。W5 P0，见第四节。
- #2708 第 6、8b 项缺相邻两层 `StageLedger` 相容约束、跨层 `StrengthJudge` 契约与跨层信号接口，第 8b 项另等无本级一类点的跨级替代锚接口；第 7 项两种结构读法均否证，更贴近票面且成立的读法未找到；第 11 项 U-3 仍留 B-11，三卖离开段与一买结构出核对齐无一般定理；第 10a 项带完成块的同规则反例须另寻段表。第 12 项夹具缺口已由 #2718 第 11 项部分承接，余留见下条（[#2708](https://github.com/Newchanlun/NewChanlun/issues/2708#issuecomment-7564413269)）。第 6、8b 项为 W5 P0。
- #2718 第 8a 项强双向等价不成立，一类点成立时终结标签取情形一的直接陈述未给出；第 8c 项无预设必要条件在自由 `Chan.Defs.Dynamics.DivAnalysis` 下不成立；第 8f 项只有 `DivOnline = true` 的价格层版本，「延拓出下一个中枢」及无力度减弱前提版须固定分析器。第 10 项 `1101` 见证建在手给抽象窗上，在锚覆盖（若有）落于 `[w.earlier.first, w.later.first]` 的窗口上不可达；第 11 项 `SignalWitnesses.lean` 未标 `@[expose]`，两份 `DivFrame` 跨模块不能直接展开，且 `sellTrendH` 仍为段端点序列（[#2718](https://github.com/Newchanlun/NewChanlun/issues/2718#issuecomment-7570333086)）。分别等前缀完成块与延拓 `confirmedCase?` 对齐及 B-18、跨层规范塔与覆盖耦合公理、规范分析器与跨前缀接口；后两项在调整口径或下游需要时处理。
- #2649 第 7b 项把区间套事件对应到 `LevelTower` 的锁定父块最右链，缺父块约定与闭来源跨度到塔半开原始块的保序边界映射。第 4 项已由 #2669 补足，附切点行数至少为 1 的前提；第 10b 项已由 #2667 第 8 项与 #2668 第 7a、7b 项给出三个规则族的分类定理（[#2649](https://github.com/Newchanlun/NewChanlun/issues/2649#issuecomment-7521345038)、[#2669](https://github.com/Newchanlun/NewChanlun/issues/2669#issuecomment-7535584370)、[#2667](https://github.com/Newchanlun/NewChanlun/issues/2667#issuecomment-7535578015)、[#2668](https://github.com/Newchanlun/NewChanlun/issues/2668#issuecomment-7535581236)）。
- #2651 第 4 项换价后重新分解的形态不变性与第 5 项跨代理实例的等价、不等价表未定陈述，分别等分析器换价律或帧与账本对应关系、统一代理适配接口与等价口径。#2625 转出的跨组合型不连续对任意正回吐量的一般陈述与 `impulseIn`、`impulsePre` 正变差同号分片线性已由 #2651 第 6a、6b 项补足；#2625 原记的「回吐趋零的极限」没有另列极限定理，默认力度实例归 FM-42（[#2651](https://github.com/Newchanlun/NewChanlun/issues/2651#issuecomment-7521353205)、[#2625](https://github.com/Newchanlun/NewChanlun/issues/2625#issuecomment-7511565936)）。极限部分未指定承接票。
- B-37 实际终结层仍缺同级监控对象与实际终结次级震荡读取器（[#2622](https://github.com/Newchanlun/NewChanlun/issues/2622#issuecomment-7511561934) 第 7 项转 #2630；[#2630](https://github.com/Newchanlun/NewChanlun/issues/2630#issuecomment-7513078608)；[#2669](https://github.com/Newchanlun/NewChanlun/issues/2669#issuecomment-7535584370) 第 5b 项）。
- #2623 冻结评论记载的带来源字段记录的更强写法与边界不纳入本次冻结（[#2623](https://github.com/Newchanlun/NewChanlun/issues/2623#issuecomment-7511563321)）。
- #2669 第 6 项稠密性缺 `InfPath` 上的拓扑与稠密性定义；`not_uniform_boundedTermination_of_minThree_tower` 去掉「段数不超过历史长度」前提的反例只有纸面构造，没有内核见证（[#2669](https://github.com/Newchanlun/NewChanlun/issues/2669#issuecomment-7535584370)）。稠密性等定义定型后再立项。
- #2709 第 3b 项以 `BaseInterface` 改写核心定理，还等 `History` 前缀流适配异构 `b.Input` 的接口；第 5 项任意播种的细周期 MACD 否证版本未写成，复核所述换一对路径的任意播种否证也未成陈述（[#2709](https://github.com/Newchanlun/NewChanlun/issues/2709#issuecomment-7564414824)，[登记评论](https://github.com/Newchanlun/NewChanlun/issues/2709#issuecomment-7547838664)）。第 3b 项另等丙组接口律。
- #2696 的有限格 `Fin 8` 全局有界性需补首特征列转折相关的活性或结构前提；与第 3a 项有界定理同前提的稠密序否证未写成；非主配置延拓稳定或按段终点定位的有限等待需另加前提；周期族上起点相差 4 的倍数相遇等读数未写成（[#2696](https://github.com/Newchanlun/NewChanlun/issues/2696#issuecomment-7544847023)）。若需要另行立项。
- #2667 第 6 项九段进位区间 `[4015, 4122]` 内核判例缺仓内行情与端点数据出处；第 9 项「连接段最完美」的第二准则缺受锁偏好族定义（[#2667](https://github.com/Newchanlun/NewChanlun/issues/2667#issuecomment-7535578015)）。分别等可溯源输入数据、声明评审定型。
- #2730 第三条惯性界按 DIF 读峰值的变体未证，复核在 `t ≤ 160` 上线性规划求得无绿柱时 `DIF_s` 最大约 `68.84a`，没有初等证法，维持按 DEA 读；`core_hit_in_closed_window` 的联合前提还没有内核见证；`adversarial_extension_fixed_inertia` 的 `1 ≤ onset` 多余；第 6a 项落核与越沿各条的 `anchor` 是外部给定的，未配准为读层器读出的最后中枢；`Chan.Hypotheses.SymUnimodalBarGroupHyp` 只有正缩放等变，含平移的正仿射未交付（[反例先行](https://github.com/Newchanlun/NewChanlun/issues/2730#issuecomment-7566519093)、[复核合稿](https://github.com/Newchanlun/NewChanlun/issues/2730#issuecomment-7566832518)、[对账](https://github.com/Newchanlun/NewChanlun/issues/2730#issuecomment-7574709637)）。

**丙、只能按类型或按定义成立的项**

- `Chan.Defs.Base.BaseInterface` 只有 `Input` 与 `build` 两个字段，没有接口律字段，「满足基底接口」只在类型层成立（[#2709](https://github.com/Newchanlun/NewChanlun/issues/2709#issuecomment-7564414824)，[登记评论](https://github.com/Newchanlun/NewChanlun/issues/2709#issuecomment-7547838664)）。另立 `decl` 票加接口律；若考虑共端律，`segmentBase` 不满足 `Zigzag`。
- `Chan.Proofs.DivergenceBasics.divOnline_delayedCausal` 在自由 `DivAnalysis` 下仅按类型与截断幂等成立，不含动力学内容（[#2718](https://github.com/Newchanlun/NewChanlun/issues/2718#issuecomment-7570333086) 第 1 项）。等分析器约束到由同一底层路径提取的跨前缀一致规范塔。
- `Chan.Proofs.DivergenceBasics.trendEndClassify_disjoint` 由 `Option TrendEndCase` 单值按定义成立，不证三条件本身互斥；情形三与前两者重叠，重叠标签优先次序登记为部分待选（[#2718](https://github.com/Newchanlun/NewChanlun/issues/2718#issuecomment-7570333086) 第 6 项）。台账 B-18。
- `wit_drop_divNow_separates_divReturnsToCenterHyp` 的「成立」一侧是真空成立；`wit_efficientPriceMarket_violated` 只因估值取恒 0 而成立（[#2730 反例先行](https://github.com/Newchanlun/NewChanlun/issues/2730#issuecomment-7566519093)、[对账](https://github.com/Newchanlun/NewChanlun/issues/2730#issuecomment-7574709637)）。

**丁、审计线与门禁**

- 三项台账问题：B-27、B-30、B-39 的 `target_audit_status` 保留 `已分离` 或改为空；B-10 改指结构分离见证，或由 `decl` 新增不含均线字段的结构载体；七个已否证组的 `delivery_state` 写法未定（[#2598 补记](https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7508908486)；#2626 至 #2631 留给后续）。#2598，未裁。
- 审计线仍留空五组：B-6 缺两种读法的共同输入定义，B-10 见上条，B-17 缺绑定同一价格路径、塔与切点的后继事件接口，B-22 缺实际可比较窗的非背驰读数，B-37 见乙组。另有 B-8 历史 `FM60A-031` 的 0.08 点判例缺有来源的分钟行情；第 54 课同图双分解复算与九例内核判例中的八例缺行情或图表数据；B-45 如做行情检验等独立历史行情数据（[#2598](https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7508908486)、[#2626](https://github.com/Newchanlun/NewChanlun/issues/2626#issuecomment-7513066323)、[#2627](https://github.com/Newchanlun/NewChanlun/issues/2627#issuecomment-7513069587)、[#2631](https://github.com/Newchanlun/NewChanlun/issues/2631#issuecomment-7513081853)）。等相应接口或数据。
- `formal_math/Chan/Proxy/` 的 35 个顶层声明不在声明锁里，受锁前缀不含 `Chan.Proxy`；是否加锁未定。#2624 的跨周期读数分离只给代数判例，任意调参、任意指标或整张粗周期图的结论未承担，口径登记归审计线 B 组且未给具体票号（[#2598 补记](https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7501665518)；[#2624](https://github.com/Newchanlun/NewChanlun/issues/2624#issuecomment-7511564716)）。前者归 #2598，后者未指定承接票。
- #2598 清单七项：46 组机检反例与修复补齐、30 组目标为「已分离」的审核状态、字面层自由布尔或自由数值输入的对照、全节点蓝图与声明映射、`ChanChallenge` 业务清单、十六道机械门禁现状登记、`CarryCapBridge` 的去留。#2598 正文，票开着。

**戊、研究库线承接的定义问题**

- 定义票 #2732：离开段是否计入前枢、首个后枢起扫点、单层一买不可达。第三问与 #2296 冻结收尾结论[第四节第 4 条](https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7488999637)相关。研究库线牵头。
- 走势类型层在中枢块之上按相邻中枢的 `zZone.hull` 同向分离归并成趋势，与 #2695 第 6a、6c 项是同一缺口。初步结果在 draft PR #2752；研究库线先做候选定义与证伪，W5 P0 见第四节。

### 四、W5 首要承接（P0）

1. 走势类型层与 #2695 第 6a、6c 项的欠账：W5 一开在 #2293 下建 M9 补票承接，研究库线 draft PR #2752 的候选定义与证伪作输入；与 FM-61 共用「完成块流接口」的声明评审。
2. #2732：研究库线牵头；第三问与 #2296 冻结收尾结论第四节第 4 条交叉引用。
3. FM-25（#2708）的未决与余留项：乙组第 6、8b、7、11、10a 项与甲组两处受锁声明现象；第 12 项夹具缺口已由 #2718 第 11 项部分承接，余留限定见乙组 #2718 条目。

W5 计划内的票：总计划 v2（本机 `/home/workspace/fm/FM-MASTER-PLAN-v2.md`，SHA-256 `051c25e62759ac4a01204dec6e3d054d334dd08cc717e677989e67e54c48447b`）波次表 W5 行的退出条件是 FM-60b、FM-42、FM-61、FM-62 关闭；#2296 计划附录 r2（本机 `/home/workspace/fm/w2-2296-plan-appendix.md`，SHA-256 `881a1cc7673c7d9462ee6eb90cf8ab38b7f5e488a439140b05f2b5bff9633292`，规划稿）批次表第 8 批是 FM-60b、FM-61，随后 FM-42、FM-62，进入条件为 W4 退出。
