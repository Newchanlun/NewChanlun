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
