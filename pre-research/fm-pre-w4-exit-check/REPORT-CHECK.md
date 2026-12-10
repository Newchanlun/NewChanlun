# W4 退出报告非作者核对

## 结论

改后可发布。草稿 SHA-256 已核为 `955b0f686ce1ab055e427db2e3082e1205b4d50e8e3eed4a8256430cb9e22aa9`，与任务书一致。需要三项替换：第二节方法段、第三节全节、第四节第 3 条。机读替换见 `replacements.json`，替换后全文见 `applied-REPORT.md`。

总计划波次表与 #2296 计划附录第 8 批没有可访问的发布原件，原稿第 121 行的具体写法未能独立核实。该项不影响对其余条目给出判定，但本次结果标为 PARTIAL。

## 证据与机检范围

- 草稿与底稿：`pack/w4-stmts` 提交 `e8406c7b58517fde9994f2037229b48bfe97d138`。
- 引用图：提交 `f8d80aeb48eec0ab4bf7ba97e035c77e5f1c056c` 的 `W4Graph.lean`、`graph.py`、`loadbearing-final.tsv`、`loadbearing-final.json`。报告另指的 `w4graph-final.tsv` 在同一提交存在，GitHub 对象 SHA 为 `0abe010cb373052dc0e38e3e1499357f1a219013`。
- 票证：#2293 正文、`closeouts.txt` 的 22 条对账评论、#2730 的 6 条评论、相关 PR 的合并提交，以及报告直接引用的 #2598、#2708、#2709、#2296 评论、#2732 正文与 draft PR #2752 正文。
- 主干：OrbStack 稀疏克隆检出 `1003df70fb14f6b63fd1eb06b862ffc1f16fc607`，`git status --short` 为空。未启动 Lake，未编译 Lean。
- 全限定名：脚本从原稿提取并逐个核对 56 个名字，55 个为声明或模块，`Chan.Proxy` 为已有声明的命名空间前缀，缺失数为 0。替换后 41 个全限定名均是原稿已核名字的子集，新增数为 0。另核 `sameLevel_zero_unseeded_head_with_later_seed_no_legacy`、`sellTrendH`、`fm33HasInfiniteAsc` 均在主干。
- 票表：22 条对账链接与 `closeouts.txt` 完全一致；11 张入库 PR 的合并提交均与报告短哈希一致；22 张票为 closed，#2730 为 open。
- 承重表：前 20 行的定理、模块、其他模块引用数、引用方模块数与 TSV 逐字一致；JSON 共 1699 条，至少 5 条其他模块公开定理引用的共 99 条，TSV 共 99 个数据行，模块数为 76。至少 13 条的共 25 条，等于 13 条的共 7 条。
- 写法：原稿与替换稿均无破折号、装饰性表情符号、`课号:行号` 形式引文，未新增缠论原文句子，未写 W4 已退出。

## 封闭清单结果

### A. 退出条件与票表

通过。#2293 正文的票号、票键、批次、PR 与 squash 提交均一致；#2730 的 #2745 合并提交由 GitHub PR 数据核为 `1003df70fb14f6b63fd1eb06b862ffc1f16fc607`。报告保留「#2730 票未关，对账评论待发」，没有把 W4 写成已退出。

### B. 承重定理清单

数字通过。方法段有一处不完整：`graph.py` 的 `reach` 不仅经私有引理和编译器辅助定理中转，也经名字以 `_private` 开头的定义中转。原句只写私有引理与辅助常量，漏掉私有定义。替换段明确以下实际口径：

1. Lean 导出同时读取定理证明项与定义体的直接引用。
2. 名字前缀限 `Chan.Proofs.` 与 `_private.Chan.Proofs.`，模块归属取环境模块索引。
3. 公开定理是计数端点；非公开定理与 `_private` 常量可中转，公开定义和其他命名空间常量不中转。
4. 计数按不同的其他模块公开定理计，另计引用方模块数。
5. 截断处第 19 至 25 条同为 13，前 20 条不穷尽同数条目。

### C. 开放障碍清单

逐票核对后发现并在第三节替换中一并处理以下事项：

1. #2625 的旧状态已过时。#2651 第 6a、6b 项已补足跨组合型不连续对任意正回吐量的一般陈述，以及 `impulseIn`、`impulsePre` 正变差同号分片线性。原稿仍写「未承担」「两个全称式未入库」，不符合后续对账评论。原记的回吐趋零极限仍保留为未指定承接票的项，默认力度实例归 FM-42。
2. #2649 第 10b 项已由 #2667 第 8 项与 #2668 第 7a、7b 项给出 CarryNine、NoCap、SameLevel 三个规则族的分类，不应只写「转交 FM-22、FM-23」。第 4 项由 #2669 补足的限定，即切点行数至少为 1，保留。
3. #2668 留给后续还登记 `sameLevel_zero_unseeded_head_with_later_seed_no_legacy` 的 `hi` 可由 `hlater` 推出，原稿漏收。主干签名在第 2117、2118 行仍列这两个前提。
4. #2670 第 8b 项的两轮封闸结论漏收：未找到弱于全相邻成笔的声明式唯一性条件，保留 `parsePens` 确定性与歧义见证，调整声明式分解定义时再重评。
5. #2696 的无界结论补回 `fm33HasInfiniteAsc P` 前提；原始级延迟为 1 的另一组读数补回「全相邻成笔子类」限定。
6. #2696 的 `cand5b` 反例保留「含零长度笔」这一关键限定。
7. #2708 第 12 项不再按「若 FM-41 需要」写成未发生的条件事项。#2718 第 11 项已部分承接夹具缺口，余留限定放在 #2718 条目。
8. #2718 第 8f 项补回「无力度减弱前提版」；第 10 项保留锚覆盖「若有」；第 11 项补回 `sellTrendH` 仍为段端点序列，并保留两份 `DivFrame` 跨模块不能直接展开。
9. #2627 的 B-8 历史 `FM60A-031` 的 0.08 点判例缺有来源分钟行情，原稿漏收。
10. #2624 的跨周期说法口径登记漏收。其已交的是代数判例，任意调参、任意指标或整张粗周期图未承担，且票面未给具体审计票号。替换文字没有新增课号行号。
11. 甲组原标题的「均未裁是否改受锁声明」宽于组内条目，改为「受锁定义或现行实现上的现象」。乙组改为能覆盖定义、定理、接口与见证的标题。
12. #2623 的带来源字段更强写法保留。它虽不是「部分完成」或「未决」类别，却确实位于对账评论的「未决与转出」，属于任务书指定的收集范围。
13. #2730 的 DIF 变体、联合前提缺内核见证、多余 `1 ≤ onset`、两个真空或退化见证均保留，没有改写为已证或已关。

### D. W5 首要承接

第 6、8b、7、11 项与甲组两处现象保留。#2708 第 10a 项仍是明确余留，加入第 3 条。第 12 项不重复列为独立 P0，因为 #2718 已部分承接，余留已在 #2718 条目登记。未新增日期或承诺。#2732 与 draft PR #2752 的概括同其正文一致。

原稿最后一段的 W5 波次退出条件和计划附录第 8 批，因计划原件不可访问而未能核实，见「拿不准」第 2 项。

### E. 写法与篇幅

全限定名、格式和引文检查通过。原稿 121 行、23029 字节，明显超过三屏。第三节改成按票合并的分组条目，删去重复的第三列和「未指定承接票」，由 64 行压至 49 行；替换后全文 106 行、21446 字节。该替换是实际可写回的压缩方案，没有为追求行数删除上述开放项或其限定。

## 「拿不准」十二处判定

1. **#2730 的 squash 提交：保留。** PR #2745 的 `merge_commit_sha` 与报告主干完全相同，票表要求核对 squash 提交，不限于照抄票上评论。
2. **计划附录与波次表：未能核实。** #2296 正文与 18 条评论、#2293 正文与 8 条评论均未找到 `FM-60b` 批次表。任务书未提供 `/home/workspace/fm/FM-MASTER-PLAN-v2.md` 与 `/home/workspace/fm/w2-2296-plan-appendix.md` 的可访问副本，也未核 v3 草案。原稿第 121 行须由持有计划原件者最后确认。
3. **退出条件写法：通过。** 报告没有宣称 W4 已退出，且明确 #2730 未关。
4. **承重表截断并列：需要说明，原稿已基本说明。** 替换段进一步写成「截断处未穷尽同数条目」，不增列第 21 至 25 条。
5. **公开定义不中转：判断正确，但原方法句不完整。** 补入私有定义也可中转、定义体导出与模块归属口径。
6. **`BaseInterface` 全仓无引用句：删去正确。** 主干 `BaseInstanceBasics.lean` 与 `BaseInstanceWitnesses.lean` 已使用该类型，报告只保留两个字段与缺接口律的事实。
7. **#2730 去惯性反例说明：不列开放项。** 主干 `HypothesesWitnesses.lean` 第 898 至 903 行已写明 `i = 7` 的第二处违例与空区间失效，两个文件未检索到「零 `sorry`」过程句。
8. **#2649 第 10b 项：已全部承接。** 不再只写转交，替换为 #2667、#2668 的实际定理覆盖。
9. **甲组标题：原题过宽。** 改成「受锁定义或现行实现上的现象」，不把所有条目都说成未裁声明。
10. **#2623 一条：保留。** 出处属于「未决与转出」，符合收集口径。
11. **篇幅：需要压缩替换。** 已给出第三节全节替换并生成替换后全文，压缩同时保留开放项。
12. **W5 第 3 条：收第 10a 项，不重复单列第 12 项。** 第 10a 项是未完成的反例补充；第 12 项已由 #2718 部分承接，余留在 #2718 条目中。

## 清单外观察

- draft PR #2752 仍标记 `SettledRowAtomicProjection` 为 Open，与报告把「完成块流接口」列为 W5 缺口一致。PR 的 TT3 已否证归并后主线一类点可达，因此报告只把候选定义与证伪作为输入，没有写成已解决。
- #2296 冻结收尾第四节第 4 条与 #2732 第三问确有交叉，报告的指针方向正确。
- 替换后仍保留 #2730「对账评论待发」，发布时若对账评论已经补发，应另行更新状态；本次读取时该票只有 6 条评论，没有对账评论。

## 未能核实

仅总计划波次表 W4、W5 行与 #2296 计划附录第 8 批的具体文字。其余任务书指定项目均已核对。

## 完整替换清单

### 替换 1：第二节方法段

原句：

```text
方法：引用边从主干 Lean 环境里每个定理的证明项取，范围是 `Chan/Proofs/` 的 76 个模块。私有引理与编译器生成的辅助常量不单列，经它们传递的引用记到公开定理上；公开定义不作中转。只统计 `Chan/Proofs/` 内的引用，`ChanTest/` 与 `Chan/Audit/` 不计。计数是「引用它的其他模块的公开定理条数」。公开定理共 1699 条，其中被至少 5 条其他模块公开定理引用的有 99 条。下表是被引最多的前 20 条；第 19 至 25 条被引数同为 13，表按数据文件顺序截取。
```

替换句：

```text
方法：`W4Graph.lean` 从主干 Lean 环境中名字以 `Chan.Proofs.` 或 `_private.Chan.Proofs.` 开头的常量提取定理证明项与定义体的直接引用，导入 `Chan/Proofs/` 的 76 个模块，模块归属取环境的模块索引。`graph.py` 只以公开定理为计数端点；非公开定理与 `_private` 常量（含私有定义）可中转，编译器辅助常量不单列，公开定义和其他命名空间常量不中转。`ChanTest/` 与 `Chan/Audit/` 不计。计数是「引用它的其他模块公开定理条数」，另计引用方模块数。公开定理共 1699 条，其中被至少 5 条其他模块公开定理引用的有 99 条。下表按数据文件顺序取前 20 条；第 19 至 25 条被引数同为 13，截断处未穷尽同数条目。
```

### 替换 2：第三节全节

原句：

```text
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


```

替换句：

```text
### 三、开放障碍清单

以下来自各票对账评论的「留给后续」「未决与转出」及「部分完成」「未决」项，#2730 取自反例先行与复核合稿评论。完整限定以出处为准；后续票已补足的事项不重复列为开放项。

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
- #2730 第三条惯性界按 DIF 读峰值的变体未证，复核在 `t ≤ 160` 上线性规划求得无绿柱时 `DIF_s` 最大约 `68.84a`，没有初等证法，维持按 DEA 读；`core_hit_in_closed_window` 的联合前提还没有内核见证；`adversarial_extension_fixed_inertia` 的 `1 ≤ onset` 多余（[反例先行](https://github.com/Newchanlun/NewChanlun/issues/2730#issuecomment-7566519093)、[复核合稿](https://github.com/Newchanlun/NewChanlun/issues/2730#issuecomment-7566832518)）。对账评论待发。

**丙、只能按类型或按定义成立的项**

- `Chan.Defs.Base.BaseInterface` 只有 `Input` 与 `build` 两个字段，没有接口律字段，「满足基底接口」只在类型层成立（[#2709](https://github.com/Newchanlun/NewChanlun/issues/2709#issuecomment-7564414824)，[登记评论](https://github.com/Newchanlun/NewChanlun/issues/2709#issuecomment-7547838664)）。另立 `decl` 票加接口律；若考虑共端律，`segmentBase` 不满足 `Zigzag`。
- `Chan.Proofs.DivergenceBasics.divOnline_delayedCausal` 在自由 `DivAnalysis` 下仅按类型与截断幂等成立，不含动力学内容（[#2718](https://github.com/Newchanlun/NewChanlun/issues/2718#issuecomment-7570333086) 第 1 项）。等分析器约束到由同一底层路径提取的跨前缀一致规范塔。
- `Chan.Proofs.DivergenceBasics.trendEndClassify_disjoint` 由 `Option TrendEndCase` 单值按定义成立，不证三条件本身互斥；情形三与前两者重叠，重叠标签优先次序登记为部分待选（[#2718](https://github.com/Newchanlun/NewChanlun/issues/2718#issuecomment-7570333086) 第 6 项）。台账 B-18。
- `wit_drop_divNow_separates_divReturnsToCenterHyp` 的「成立」一侧是真空成立；`wit_efficientPriceMarket_violated` 只因估值取恒 0 而成立（[#2730 反例先行](https://github.com/Newchanlun/NewChanlun/issues/2730#issuecomment-7566519093)）。对账评论待发。

**丁、审计线与门禁**

- 三项台账问题：B-27、B-30、B-39 的 `target_audit_status` 保留 `已分离` 或改为空；B-10 改指结构分离见证，或由 `decl` 新增不含均线字段的结构载体；七个已否证组的 `delivery_state` 写法未定（[#2598 补记](https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7508908486)；#2626 至 #2631 留给后续）。#2598，未裁。
- 审计线仍留空五组：B-6 缺两种读法的共同输入定义，B-10 见上条，B-17 缺绑定同一价格路径、塔与切点的后继事件接口，B-22 缺实际可比较窗的非背驰读数，B-37 见乙组。另有 B-8 历史 `FM60A-031` 的 0.08 点判例缺有来源的分钟行情；第 54 课同图双分解复算与九例内核判例中的八例缺行情或图表数据；B-45 如做行情检验等独立历史行情数据（[#2598](https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7508908486)、[#2626](https://github.com/Newchanlun/NewChanlun/issues/2626#issuecomment-7513066323)、[#2627](https://github.com/Newchanlun/NewChanlun/issues/2627#issuecomment-7513069587)、[#2631](https://github.com/Newchanlun/NewChanlun/issues/2631#issuecomment-7513081853)）。等相应接口或数据。
- `formal_math/Chan/Proxy/` 的 35 个顶层声明不在声明锁里，受锁前缀不含 `Chan.Proxy`；是否加锁未定。#2624 的跨周期读数分离只给代数判例，任意调参、任意指标或整张粗周期图的结论未承担，口径登记归审计线 B 组且未给具体票号（[#2598 补记](https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7501665518)；[#2624](https://github.com/Newchanlun/NewChanlun/issues/2624#issuecomment-7511564716)）。前者归 #2598，后者未指定承接票。
- #2598 清单七项：46 组机检反例与修复补齐、30 组目标为「已分离」的审核状态、字面层自由布尔或自由数值输入的对照、全节点蓝图与声明映射、`ChanChallenge` 业务清单、十六道机械门禁现状登记、`CarryCapBridge` 的去留。#2598 正文，票开着。

**戊、研究库线承接的定义问题**

- 定义票 #2732：离开段是否计入前枢、首个后枢起扫点、单层一买不可达。第三问与 #2296 冻结收尾结论[第四节第 4 条](https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7488999637)相关。研究库线牵头。
- 走势类型层在中枢块之上按相邻中枢的 `zZone.hull` 同向分离归并成趋势，与 #2695 第 6a、6c 项是同一缺口。初步结果在 draft PR #2752；研究库线先做候选定义与证伪，W5 P0 见第四节。


```

### 替换 3：第四节第 3 条

原句：

```text
3. FM-25（#2708）的未决项：乙组第 6、8b、7、11 项与甲组两处受锁声明现象。
```

替换句：

```text
3. FM-25（#2708）的未决与余留项：乙组第 6、8b、7、11、10a 项与甲组两处受锁声明现象；第 12 项夹具缺口已由 #2718 第 11 项部分承接，余留限定见乙组 #2718 条目。
```
