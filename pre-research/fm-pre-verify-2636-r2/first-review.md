**BLOCK。** 非作者独审第一轮，核验者 `gpt-6.2-astra`，推理档位 `xhigh`。第 5 项发现四处公开文档与实现或数据不符，第 6 项发现 PR 正文的事实与范围限定需要更正。第 1、2、3、4、7 项未发现阻断。

| 绑定 | 实核值 |
|:--|:--|
| head_sha | `3d41ce2a727127a7068b85c2ec1b55c929cd5c78` |
| base_sha | `d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d` |
| base_branch | `main` |
| git patch-id --stable | `1f48f591f42de8588901ae0fa0f164028274d027` |

**两点裁定。** B-10「结构分离已证，旧字面陈述留给 decl」如实。`Chan/Audit/Literal/SignalsAndLevels.lean:91至102、128至132、146至150、162至164` 中，`isFemaleFirstKiss` 是构造载体必填字段，但不参与所比较的两个价格谓词。主干没有从本见证段表读出这个布尔量的接口。两条新增定理给出主干二买强弱和局部价格谓词，没有宣称旧字面存在命题已证；第 5 项关于读价器的订正不改变此裁定。

Cases 全部进入闸门。基线 `precheck/precheck.py:36至37` 明列三个审计目录；`runner/run.py:60至62、2733至2775` 将 Cases 归入 Chan.Audit 而非 ChanTest；`lakefile.toml:3、16至18` 的默认目标 Chan 使用 `Chan.*`。按受信 runner 的五个内容根和两个顶层文件列 Git 树，基线是 **153**（Chan/ 98、ChanTest/ 42、ChanChallenge/ 1、ChanDyn/ 5、ChanExplore/ 5、顶层 2），本头新增 19，合计 **172**。集合差恰好等于 PR 的 19 条路径。本地亦有三个 Cases 的 olean；托管第 6 步检齐 172 个产物，第 7 步核 172 个环境。**161 是另一头的实数**：[PR #2635 的作业](https://github.com/Newchanlun/NewChanlun/actions/runs/47972894422/job/147163120977) 在 `25f7bebb53895d491a4618eede89bb391db47676` 核 161 个环境，同一基线上加了 4 个 Proofs 和 4 个 ChanTest。172 与 161 相差 11，是 19 减 8，没有漏掉 8 份审计文件。

## 第 1 项：托管证据

[运行 47972904763，作业 147163157148](https://github.com/Newchanlun/NewChanlun/actions/runs/47972904763/job/147163157148)。按绑定头查询 check-runs：formal-math-pr 的 app.id=15368，completed/success；运行事件 pull_request_target。独立取基线 runner 的 Git 对象号与下列日志一致。旧头的运行 47972498356、作业 147161800187 才是 NOT_ANCESTOR。以下保留原始载荷：


```text
FM_CI PREFLIGHT_OK mode=pr base=d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d head=3d41ce2a727127a7068b85c2ec1b55c929cd5c78
FM MODE baseline trusted=d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d base=d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d head=3d41ce2a727127a7068b85c2ec1b55c929cd5c78 受信代码取自基线
FM RUNNER blob=ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0 from=d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d:formal_math/verification/runner/run.py
FM STEP 1 precheck GREEN 0.4s role=audit
FM STEP 2 fetch GREEN 1.8s 受信 840 个文件，内容 172 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树
FM STEP 3 auditor GREEN 7.4s binary=/home/runner/work/_temp/fm-gate-WsHHL9/run_workdir/trusted/verification/auditor/.lake/build/bin/fm_audit sha256=31cabd2b4d027225877da915ed56dcadc2028ef4f9e4b5c75245220589a026d8
FM STEP 4 headers GREEN 0.2s 172 个文件头
FM STEP 5 shape GREEN 255.7s 172 个文件分 38 组库导入，6760 条命令，134 个派生目标类节点；传递闭包 3428 个模块（含工具链）；1764 个外部模块通过 Lake 只读缓存核验
FM STEP 6 build GREEN 276.9s 172 个模块都有产物，.lake 全部目录项合乎形状表
FM STEP 7 env GREEN 9.1s 172 个模块，3664 条锁行
FM RESULT GREEN 七步全绿
FM_CI GREEN mode=pr base=d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d head=3d41ce2a727127a7068b85c2ec1b55c929cd5c78
```

## 阻断项与逐句替换

### 第 5 项：四处公开文档把具体读数或输入契约写错了

1. `Cases/SegmentStandardizationCase.lean:16`
   原句：「点价行情经主干老笔规则生成八笔；第六笔到达缩放价 44 时，第一段已可确认。」
   替换：「完整点价行情经主干老笔规则生成八笔。取已识别的前六笔时，第一段已确认；在原始行情刚到 44 的那根 K 线上，只识别出五笔，下一根到 53 后才识别出第六笔并确认第一段。」
   依据：第 22 行用的是 `pens.take 6`，不是原始 K 线前缀。独立对前 26、27 根 K 线各自重跑消包含、老笔、主线段：末价 44 时输出一条开放段；末价 53 时输出一条已确认段和一条开放段。

2. `Math/SegmentBoundaryRefutation.lean:21至22`
   原句：「首笔向上的测试行情：端点价放大四倍，相邻端点间插三根严格单调的点 K 线。左翼高于首底，右翼在末端极值的内侧。」
   替换：「将端点价放大四倍，在每对端点之间插入三根点 K 线。相邻端点不等时，插值严格单调；本文件的八笔见证从底向上起笔，两翼位于相应极值的内侧。」
   依据：公开函数的 `ends : List Int` 不要求相邻价不同。实算 `risingChainBars 0 [0]` 得 `[1,0,0,0,0,0,1]`，老笔数为 0。

3. `Separation/Fm80UpperScan.lean:24`
   原句：「用底层段表复现既有反例的上层价格区间。」
   替换：「用底层段表复现既有反例各价格区间的十倍缩放。」
   依据：第 27、28 行将区间两端乘 10。逐段对照主干 `ceS0_P1P2`，首区间由 [0,1] 变成 [0,10]，其余九个区间也都按十倍缩放；扫描器仍在位置 6 命中。

4. `Separation/Fm82SecondBuy.lean:100`
   原句：「先独立确认一买与反弹、回试的完成段，再读取三个实际末价；不调用版本四信号。」
   替换：「检查一买，从分解的已完成次级段表中取紧随其后的两段，检查方向依次为上、下，再读三个末价；不调用版本四信号。」
   依据：第 103 至 110 行调用 `isFirstBuy`、索引 `d.steps`、检查方向、读取端价。次级段已完成是主干 `Signal/Phase.lean:36` 附近的段表输入约定，读取器不独立认证这两段的完成时刻。

### 第 6 项：PR 正文应区分手构输入、适用深度与路径量词

以下行号按本轮绑定的 9462 字节正文计；标为补句的地方没有要删除的原句。

5. 第 37 行，替换第二句。
   原句：「构造例不顶替票面附录第 5 项「第 54 课同图双分解复算」，那一项仍未决（判例库里 `FM60A-026` 至 `FM60A-028` 依赖图片，仓内没有可复算的数据）。」
   替换：「构造例不顶替第 54 课同图双分解复算。判例库已有 026 至 028 的作者陈述、符号等式、两种分解及其对 g7 的不同判断；缺的是独立按原图重算的完整端点和末段内部走势，故这项仍未决。」
   依据：`inventory/classification.jsonl` 对三例同时记 `inventory_image_dependent=true`、`category=kernel_only`、`digitized_in_kernel=true`。`author-statements/kernel-cases.jsonl` 的三例明确内核义不依赖历史数据；其 `SCHEMA.md:5` 说明所存是作者陈述，不是整理者构造的数值回归。

6. 第 37 至 40 行，保留各句后补明手构部分。
   补句：「B-4 两座塔的切点由手工给定，塔顶账通过 `certifyTop` 认证；拆分塔合法但非局部规范，合并塔局部规范。附录 2 用含跳空的手构交替段表及给定切点建塔。附录 3 用构造的底层块和切点，塔合法但非局部规范；附录 4 的九段三分塔与七段整块塔也按给定切点建成，前者非局部规范，后者局部规范。」
   依据：`Fm80Decomp:21至55、69至73`，`Fm80Centers:33至52`，`Fm80UpperScan:24至51`，`Fm80FixedExpansion:36至51`；后三座所指附录 3、4 塔的 `IsLocalCanonical` 实算依次为 false、false、true。

7. 第 44 行，替换第一句。
   原句：「#2628 的 5 个文件（`Fm82ThirdPoints.lean`、`Fm82Lesson54.lean`、`Fm82SecondBuy.lean`、`Fm82WeakSafety.lean`、`Fm82BottomThirdSell.lean`）用的分解是手构的深度 1 分解，账本义务由内核检查，但不是从规范塔提取的；其中 `Fm82SecondBuy.lean` 与 `Fm82WeakSafety.lean` 用的是文件内的局部规则 `sampleRule`，不是现役主干规则。」
   替换：「这五个文件使用手构分解，账本义务由内核检查。ThirdPoints 和 Lesson54 同时用深度 1 的正式信号账、深度 0 的类三点账；SecondBuy 和 WeakSafety 使用 SecondBuy 定义的局部规则 sampleRule。BottomThirdSell 的两账同段表、同为深度 1，但旧视角用 noCapRule、切点 [0]、起点 0，新视角用 sampleRule、切点 [0,8]、起点 8。」
   依据：`Fm82ThirdPoints:35至59、110至111、135至140`，`Fm82Lesson54:19至26、36至37`，`Fm82SecondBuy:57至60、71至95`，`Fm82WeakSafety:25至38`，`Fm82BottomThirdSell:22至24`。旧、新视角比较的是同一段表，不是保持同一规则和账本的对照。

8. 第 44 行，替换第二句。
   原句：「`Fm82WeakSafety.lean` 只在具体路径的两个前缀上陈述，没有代入全路径的 `WeakSafetySpec`。」
   替换：「一买与成枢在同一路径的长度 9、12 两个前缀上核对；在指定的恒价 11 延续上，另证所有未来时刻都不严格获利。没有构造对任意路径取分解的 StageReader，也没有证明 WeakSafetySpec。」
   依据：`Fm82WeakSafety:20至22、42至51、55至74`。第三条定理量化所有自然数时刻 `t > 8`，不是只检查两个前缀，也不是量化所有行情。

9. 第 44 行之后补一段，说明不能把指定段表读作规范塔可达、也不能把手填账本读作自动发现。
   补句：「B-11 的首选不顶替例用了末两段同向的段表；固定首对反例方向交替但不共端；第 54 课例只复现价序。B-12 的买点前后连续两段向下。B-13 则是手选切点并证为规范的塔：深度 1 分解由塔提取，登记哪个枢由手构账本给出并校验，不是由规范性唯一决定。」
   依据：`Fm82ThirdPoints:61至75、92至101`，`Fm82Lesson54:5至10`，`Fm82WeakSafety:20至25` 与 `Fm82SecondBuy:24至32`，`Fm82Oscillation:23至51、56至63`。B-12 第 7、8 号段实算均向下；B-13 的 `certify` 只在指定段表和 `[0]` 切点表上返回含指定 `z` 的账本。

## 第 2、3 项：定理所证目标与输入来源

以下按三张票的逐组结论、台账的 exact_proposition 及现有字面声明对读。「是」判的是这一条所称的目标；同一组的辅助读数、具体分离与字面全称命题的否证分开列。路径相对 formal_math/Chan/Audit/，行号取此头。

| 文件与行 | 定理 | 所证是否相符；输入怎样得到 |
|:--|:--|:--|
| Separation/Fm80LevelRules:24 | threeMainlineRules | 是。12 个点价经 klineOverlapBase 得同一段表，起点 0 上 noCap、默认 carryNine、sameLevel 的合法首块尾依次为 10、9、3，比较了三条。 |
| 同文件:38 | threeLiteralReadouts | 是。主干窗口 [0,9) 算出覆盖数 9，三个字面函数的（级别，单元数）分别是 (0,1)、(1,1)、(0,3)。 |
| Math/Fm80LevelLiteral:14 | refuteLiteralLevelAgreement | 是。用上项覆盖数在级别 0 实例化所指全称命题，甲级别 0 不等于乙级别 1。 |
| 同文件:21 | literalThreeSeparate | 是。将同一 (0,9) 交给 b1_threeLevelRulesSeparated；其定义要求三个构造结果两两不等。 |
| Separation/Fm80Decomp:69 | sameRawThirdSellSeparates | 是。同一折线、规则和原始切点 15，两组手选切点通过 ValidDecomp，局部规范性一假一真；塔顶账由段表取首核，层内下标分别为 5、3，isThirdSell 一真一假。 |
| Separation/Fm80Base:32 | firstCentersFromOneFeed | 是。6 组各 4 笔成交共用点价；组内取凸包生成 K 线。四适配器首核依次为空、[4,9]、[2,9]、[0,1]。 |
| Separation/Fm80Centers:27 | fullHullVsZ | 是。同一段表的 [0,4)、[4,7) 两个中心交给 relPos，全包络判向下扩展，Z 包络判向下分离。 |
| 同文件:56 | directionVsParity | 是。手构含跳空的交替底表，经合法塔粗化、取同一个上层窗口；方向法取来源首下标 [0,4,8]，奇偶法取 [0,8]。 |
| Separation/Fm80UpperScan:55 | oldScannerOutsideCandidates | 是。由底表与切点粗化的同一上层输入，旧扫描器在 k=6 经扩展命中，允许位置是 2、3；该处 thirdAt 假，现行扫描为空。见证本身不依赖复现绝对价位。 |
| Math/Fm80FixedExpansion:56 | fixedWindowsSeparate | 是。9 段、7 段各自固定分解并验合法；九段三分是上层成核而波动不扩展，七段整块是波动扩展而上层仅一段。每个方向都在各自同一底表上比两种读数。 |
| 同文件:66 | refuteFixedCutEquivalence | 是。在文件定义的 upCore 与 waveExpansion 口径下，九段合法塔使双条件的一侧真、另一侧假，直接否定所列全称式。 |
| Math/SegmentBoundaryRefutation:47 | case1_boundary_results | 是。点价经消包含、老笔和特征提取得 8 笔；前 5 后 3 的合法分界按同一原始下标比较，跨界合并判顶，禁跨界不判顶。主线确认另列。 |
| 同文件:60 | refute_b6_case1IgnoreBoundaryBanEquivLiteral | 是。上述分界满足字面前件，代入锁定的等价命题，其同位真假直接矛盾。 |
| Separation/SegmentRuleSeparation:31 | w9_confirm_controls | 是。W9 重建笔表的同一三笔分界，严格与任三笔确认门在固定顶点配置下分别给 none 与 noGap；另列整表切分。 |
| 同文件:45 | w9pivot_same_confirmation_different_pivots | 是。W9Pivot 重建笔表，固定任三笔，只换顶点配置：笔 4 未创新高，逐转折点切开，极值配置留开放段。 |
| 同文件:53 | w9_start_changes_open_cut | 是。对同一六笔表分别从 0、3 调 segmentTrace，开放段末笔为 4、5。 |
| 同文件:68 | rollback_priority_on_same_pen | 是。点价生成的有缺口九笔例，八笔时无确认；第九笔到 128，越过 120，主线先判分型得 secondFractal，先撤回观察器得 none。 |
| 同文件:79 | locked_literal_keeps_breaking_pen | 是。用上述真实笔端点投影，字面截停保留第九笔；八笔不确认，九笔确认。此例没有声称主线与锁定字面谓词相反。 |
| 同文件:93 | plan_no_gap_third_pen_does_not_revive_mainline | 是。主线与字面版在同一无缺口越顶例上分别不确认、确认；另取第二笔仅到 8 的同价对照，两臂均确认。各自先从点价成笔。 |
| 同文件:117 | plan_p1_1_containment_direction | 是。反号点价经老笔取出三个向下特征，末两项低点相同；固定向上合并末项为 [0,8]，字面局部方向合并为 [0,4]，不要求这五笔已成向上线段。 |
| Separation/PenRuleSeparation:28 | mainline_old_new_pen | 是。同七根原始 K 线消包含后余六根，真实极值下标 1、5；新笔一条，老笔和六单位规则均零条。 |
| 同文件:38 | literal_old_new_pen | 是。由同一原始 K 线只投影高低价，字面新笔真且老笔假。 |
| 同文件:43 | b7_oldNewPenRuleSeparated_witness | 是。直接以该原始行情与上一结论构造字面存在命题。 |
| 同文件:48 | six_bar_carrier_difference | 是。同一七根原始输入通过字面整列六根条件；消包含后送主干六单位规则不成笔。 |
| 同文件:58 | plan_p1_2_six_raw_bars_not_six_between_extrema | 是。新给的六根点价消包含后仍六根；字面条件通过，主干六单位规则零笔。 |
| 同文件:68 | plan_p1_2_merged_six_new_not_old | 是。另一组七根合六根；极值 1、5，主干及字面均新真老假。没有把两个例子冒称同一输入。 |
| Math/PrecisionRefutation:28 | approxEq_three_quotes | 是。点价以百分之一点计，经恒等 Quantizer 读取；50 刻度容差下两邻差 40 均通过，首尾差 80 不通过。 |
| 同文件:35 | refute_b8_approxEqEquivalenceTransitivityRequirement | 是。上述三价直接代入容差 50 的字面传递性要求并导出矛盾。 |
| 同文件:42 | refute_b8_for_every_positive_tol | 是。对任意正整数 t，读取 0、t、2t，邻差 t 而首尾差 2t；t 是全称参数，不是手填的行情判断。 |
| 同文件:64 | precision_changes_pen_on_synthetic_quotes | 是。同七个合成点价分别经精确映射与除以 100 取整，再消包含、算老笔：7 根一笔变为 6 根零笔。 |
| Cases/SegmentStandardizationCase:21 | mainline_actual_joint_not_standardized_joint | 是。老笔经主线取出已确认上段和开放下段，真实接点 64；逐段标准化后的两端为 64、80。定理在笔前缀上成立，行情时钟另见第 5 项。 |
| Separation/Fm82SecondBuy:133 | v4WeakButV1Rejects | 是，限结构目标。lowerRetest 经段表、两枢、局部合法完成块与 divJudge 算得力度 10、5 和一买 14；反弹 17、回试 13，版本四弱二买成立，版本一价格门不成立。 |
| 同文件:149 | bothPassWhenLowHolds | 是。只把末价改成 15，重新生成段表、分解及价格；主干报次强，位置与不破低价条件同真。 |
| Separation/Fm82ThirdPoints:66 | firstShapeDoesNotFallThrough | 是。非交替段表的同一窗口，位置 2、3 几何都真；首选 2 不过时序门，两处正式事件皆假，离开位置为空。 |
| 同文件:84 | templateAndGeometry | 是。同段表、切点 6、端价读取及核 [4,8]；起价 3 在前序波动内但不在核内，正式几何真，固定核的模板四种配置皆假。 |
| 同文件:98 | fixedPairSeparates | 是。五段方向交替但不共端，窗口实算所得枢在位置 3 正式事件真、固定首对假，只判事件。 |
| 同文件:115 | destroyedButEntryOutside | 是。给定非共端段表，前序波动 [2,3] 而离开起价为 0；同一枢已破坏，切点 5 正式几何、第三类点与三买均假。 |
| 同文件:125 | destroyedButNotListed | 是。由五段折线算出的枢确已破坏，另明设合法空枢账，切点 5 查不到最近枢，不报三买。空账是对照条件，不是伪造的信号。 |
| 同文件:135 | destroyedButOnlyPseudo | 是。同一五段折线登记实算枢，手构深度 0 账，切点 5 第三类结构点真、正式三买假、类三买真。 |
| Math/Fm82ThirdPointRefutation:16 | refuteFixedPairUnderAlternating | 是。内核证出本组固定首对反例所用 fixedSteps 方向交替，以它实例化 B4Claim.{0}，两谓词在位置 3 不等。 |
| Cases/Fm82Lesson54:30 | counterfactualFourLegSell | 是。四段折线的末反弹为 10，小于 d1 的 12；位置 2 形态真而正式事件假，切点 4 的深度 1 正式三卖与深度 0 类三卖各为假。两者按各自接口设深度。 |
| 同文件:42 | equalBoundaryStillOscillates | 是。反弹终价改为 12 后同核触边，形态与正式事件均假，切点 4 的阶段读数为震荡。 |
| Separation/Fm82WeakSafety:42 | firstBuyAndBreakEvenByFormation | 是。由同一路径的长度 9、12 前缀核一买与成枢；切点 8 买价 14，时刻 10 回到 14，第三段完成于 11，届时价为 11。 |
| 同文件:55 | noStrictProfitByFormation | 是。在同一路径检查时刻 9、10、11，均不严格高于买价。 |
| 同文件:61 | noStrictProfitEvenWithoutDeadline | 是。在这一条指定路径上，有限部分逐值核算，其后恒为 11，故所有 t>8 都无严格价差。没有量化所有行情。 |
| Separation/Fm82Oscillation:56 | oscillationWithoutAnyClass | 是。15 段基底、手选切点验为规范塔，经认证账提取深度 1。切点 4 在线与后继确认震荡买均真，同一账与力度下六个一二三类信号及两侧类三点均假。 |
| Cases/Fm82BottomThirdSell:29 | thirdSellThenNonBreakingSecondBuy | 是。同一段表但不同观察账，旧核 [18,19]，切点 8 新视角一买、9 旧视角正式三卖、10 新视角次强二买；下一段 17 回至 15，整段未破 14。 |
| 同文件:54 | integerProjectionExact | 是。由同核和第 7、8、9 段读取的五个有理数就是整数 18、19、14、17、15；桥接取整没有改变价格。 |
| 同文件:64 | computedScenarioSeparates | 是。五价取整，底背驰标志来自同例 isFirstBuy；字面结构三卖与不破低回试真，破前低假。 |
| 同文件:71 | literalSeparationFromHistory | 是。将这个算出的情景和上一条三项结果交给所指的字面存在命题，不用自由布尔或虚构价格。 |

## 第 4、6、7 项的其余核对

* **构建和公理。** 在 Orb 独立稀疏检出，以已装的 Lean 4.36.0、预编译包独占副本、LEAN_NUM_THREADS=4 对 19 个指定模块一起执行 `lake build --wfail`，退出 0。50 个全限定名逐一 `#print axioms`：6 个只有 propext，35 个为 propext 与 Quot.sound，9 个再含 Classical.choice。19 个文件逐字扫描，任务列出的 10 个禁项均零命中，也无整包导入 Mathlib。
* **差分和来源。** Git 状态均为 A，19 个文件分属 Math 5、Separation 11、Cases 3。基线没有 Cases 文件；未改旧文件、锁与台账。逐文件的行数、行首 theorem 数与正文 19 行表均相等，合计 1360 行、50 条，三票分别 7/11、5/20、7/19。三份指定草稿树中 15 个文件与本头字节相等；SegmentBoundaryRefutation、SegmentRuleSeparation、SegmentStandardizationCase、Fm82Oscillation 分别只删 2、14、2、1 行 set_option。19 份直接及传递导入均按基线方向表核对；全部声明在各自新命名空间内，153 份基线内容源码中无这 19 个命名空间的末名。具体清单见镜像的 inventory.log 和 layers.log。
* **追平与历史记录。** #2632 合入于 02:29:27 UTC，#2636 开于 02:38:42 UTC；基线之间只有三项 Rust 路径和 .github/prod-banned-literals.txt 变化。两组 diff 的 --raw -z --no-renames --no-abbrev 输出逐字节相等，两个头的 formal_math 树对象相同；两个 patch-id 各自重算相同，绑定组的 merge-base 为上述 base_sha。本轮读到绑定头的 ci-ok 与 DevSkim 均 success。三条票面评论及六个草稿/报告提交的路径相符，报告原判依次 PASS+NOTES、BLOCK、BLOCK，后二者所列唯一阻断类别和去选项实测与正文转述相符。另查运行元数据，三份起草请求均为 gpt-6.2-sol/high，三份旧核验的提供方执行模型均报 gemini-4-neon-high；主控当时的 Wave1 执行记录显示 1881 个构建任务成功，公理输出分为 6、9、35 条。上述历史记录只核正文转述，不代替本轮定理与公理检查。
* **原文与未决项。** 19 个新文件没有课号加行号的直接引文。第 54 课第 12 行署名缠中说禅，第 24 行在第 76 行正文界线前，所取处无行首或行内编注。第 24 行「由于d1=g2，那么d2g2这段就属于[d1,g1]中枢的震荡」及「当然，如果前面d1>g2，那g2就是第三类卖点了。」与触边、反事实两个输入的次序相符。B-2、B-3 的旧否证和 B-9 的两个字面否证在基线 LiteralRefutations 中，未冒算入本次 50 条。B-6 的历史逆势跳空无两读法同输入的新定理；FM60A-031 有作者陈述中的两个价位，判例库没有该例的分钟行情窗口。

## 正文各项限定在 Lean 文档串的位置

| 限定 | 源码文档与定义的核对 |
|:--|:--|
| B-4、B-5 | Fm80Decomp:67至68 写两塔合法性与局部规范性，非默认 seeded 在定义第 21 行，不在该文档串；原图复算未写入。Fm80Base:29至31 明写一个无首核、三个有首核及比较量，未写字面接口差异；另实算 segmentBase 输出 0 段。 |
| 附录 2、3、4 | Fm80Centers:54至55 写取三段、两段和跳空；共同凸包没有写入，实算两者均 [0,20]。Fm80UpperScan:53至54 与 Fm80FixedExpansion:53至55 写各自的读数，没有写局部规范检查结果。后者的 waveWindow/waveExpansion 是文件内由主干取枢、离开和扩展谓词组装的扫描；否证限于所列双条件。 |
| B-6、B-8、B-9 | SegmentRuleSeparation:110、115至116 不把同侧特征列作已确认段，未明写五笔首向下；实算五笔首笔从 12 到 4。:51至52 对起点限定为具体读数，未明写长度，实算为 6。PrecisionRefutation:62至63 明写合成行情及成笔范围，未列历史判例编号。SegmentStandardizationCase:19至20 明写开放下段；原始 K 线可知时刻见更正 1。B-6 未决的历史跳空不在这几份文件的文档里。 |
| B-10 至 B-14 | Fm82ThirdPoints:10、Fm82SecondBuy:9至10 明分手构账与规范塔；前者 :133至134 明写深度零，Fm82Lesson54 的零深度在 :22 而非模块文档。局部规则用途见 Fm82SecondBuy:57至60，其余调用方没有都在文档串重写。Fm82WeakSafety:9至10、59至60 明写指定整条延续，未指名 WeakSafetySpec；Fm82BottomThirdSell:9至10 明写两个视角，但未写两视角规则不同。Fm82Oscillation:54至59 明写规范塔及其提取。B-10 未声称已证旧字面式。 |

**观察。** B-13 的核为 [150,165]，触核回落段实际从 165 到 148，后继为 148 到 156。「贴核回落」不表示终价恰等于核边界。W9 与 W9Pivot 以基线顶点作为生成器输入，重建的笔价按四倍计；例如 W9 第一笔末价为 40。

发评前读回：远端 main 为 d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d，PR 头与 9462 字节正文未变。[同步的核验记录](https://github.com/Newchanlun/NewChanlun/tree/398226019ead17df17dca3063e745a3314561e80/pre-research/fm-pre-verify-2636-r1)。

