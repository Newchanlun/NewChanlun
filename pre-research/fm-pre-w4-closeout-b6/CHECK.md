# FM-41（#2718）结论对账核对底稿

核对基线：主干 squash 提交 `be33c71054fd4473c18ef4f9968ebc760bcebbd5`（PR #2734）。

本票新增文件与公开定理现数：
- `formal_math/Chan/Proofs/DivergenceBasics.lean`：1250 行，24 条公开 `theorem`、0 个公开 `def`/`abbrev`（另有 23 条 `private theorem`、1 个 `private def`），全部 24 条均已在 `draft-2718.md` 列出。
- `formal_math/ChanTest/DivergenceWitnesses.lean`：1118 行，12 条公开 `theorem`、119 个公开 `def`（0 条私有声明），全部 12 条公开定理均已在 `draft-2718.md` 列出。

## 一、评论中全部全限定名核对表（共 101 条）

| 全限定名 | 文件路径:行号 | 声明关键字 |
|---|---|---|
| `Chan.Audit.Math.Fm83NestLiteral.b20_marketTraceChecks` | `formal_math/Chan/Audit/Math/Fm83NestLiteral.lean:203` | `theorem` |
| `Chan.Audit.Math.Fm83NestLiteral.refute_b20_everyValidNestChainHasAllSameLevelDivProposal` | `formal_math/Chan/Audit/Math/Fm83NestLiteral.lean:216` | `theorem` |
| `Chan.Audit.Math.Fm83Return.b17_trendNeedNotReturn` | `formal_math/Chan/Audit/Math/Fm83Return.lean:180` | `theorem` |
| `Chan.Audit.Separation.Fm83Consol.b15_singleCenterConsolNotTrend` | `formal_math/Chan/Audit/Separation/Fm83Consol.lean:126` | `theorem` |
| `Chan.Audit.Separation.Fm83Consol.b16_confirmationUsesOwnReturnGuard` | `formal_math/Chan/Audit/Separation/Fm83Consol.lean:155` | `theorem` |
| `Chan.Audit.Separation.Fm83Consol.b16_postHocCannotBePrefixSignal` | `formal_math/Chan/Audit/Separation/Fm83Consol.lean:147` | `theorem` |
| `Chan.Audit.Separation.Fm83Consol.b16_samePrefixDifferentConfirmation` | `formal_math/Chan/Audit/Separation/Fm83Consol.lean:139` | `theorem` |
| `Chan.Audit.Separation.Fm83Consol.b17_crossingNeedNotTouch` | `formal_math/Chan/Audit/Separation/Fm83Consol.lean:170` | `theorem` |
| `Chan.Audit.Separation.Fm83Nest.b20_mainAndStrictSeparate` | `formal_math/Chan/Audit/Separation/Fm83Nest.lean:179` | `theorem` |
| `Chan.Audit.Separation.Fm83Turn.analyseW3` | `formal_math/Chan/Audit/Separation/Fm83Turn.lean:440` | `def` |
| `Chan.Audit.Separation.Fm83Turn.b18_finishedTurnWithoutThreeLabels` | `formal_math/Chan/Audit/Separation/Fm83Turn.lean:494` | `theorem` |
| `Chan.Audit.Separation.Fm83Turn.b21_bigTurnWithoutSmallTrigger` | `formal_math/Chan/Audit/Separation/Fm83Turn.lean:521` | `theorem` |
| `Chan.Audit.Separation.Fm83Turn.b21_smallTriggerWithoutBigDivergence` | `formal_math/Chan/Audit/Separation/Fm83Turn.lean:509` | `theorem` |
| `Chan.Audit.Separation.Fm83Turn.wit_C3_reverseThird_not_implies_smallDiv` | `formal_math/Chan/Audit/Separation/Fm83Turn.lean:473` | `theorem` |
| `Chan.Audit.Separation.Fm83Turn.wit_C3_smallDiv_and_reverseThird_both_true` | `formal_math/Chan/Audit/Separation/Fm83Turn.lean:448` | `theorem` |
| `Chan.Audit.Separation.Fm83Turn.wit_C3_smallDiv_not_implies_reverseThird` | `formal_math/Chan/Audit/Separation/Fm83Turn.lean:286` | `theorem` |
| `Chan.Audit.Separation.Fm83Windows.b18_directReversalWithoutIndependentExit` | `formal_math/Chan/Audit/Separation/Fm83Windows.lean:347` | `theorem` |
| `Chan.Audit.Separation.Fm83Windows.b18_independentDivergentExit` | `formal_math/Chan/Audit/Separation/Fm83Windows.lean:148` | `theorem` |
| `Chan.Defs.Dynamics.DivAnalysis` | `formal_math/Chan/Defs/Dynamics/Divergence.lean:65` | `abbrev` |
| `Chan.Defs.Dynamics.DivConfirmed` | `formal_math/Chan/Defs/Dynamics/Divergence.lean:345` | `def` |
| `Chan.Defs.Dynamics.DivJudgeCausal` | `formal_math/Chan/Defs/Dynamics/Divergence.lean:255` | `def` |
| `Chan.Defs.Dynamics.DivJudgeIndepOfIndex` | `formal_math/Chan/Defs/Dynamics/Divergence.lean:264` | `def` |
| `Chan.Defs.Dynamics.DivJudgeMirrorEquiv` | `formal_math/Chan/Defs/Dynamics/Divergence.lean:240` | `def` |
| `Chan.Defs.Dynamics.DivOnline` | `formal_math/Chan/Defs/Dynamics/Divergence.lean:306` | `def` |
| `Chan.Defs.Dynamics.MakesNewExtreme` | `formal_math/Chan/Defs/Dynamics/Divergence.lean:37` | `def` |
| `Chan.Defs.Path.DelayedCausal` | `formal_math/Chan/Defs/Path/History.lean:49` | `def` |
| `Chan.Proofs.DivergenceBasics.confirmedCase_divergentExit_has_independent_exit` | `formal_math/Chan/Proofs/DivergenceBasics.lean:680` | `theorem` |
| `Chan.Proofs.DivergenceBasics.divConfirmed_return_by_projection` | `formal_math/Chan/Proofs/DivergenceBasics.lean:1222` | `theorem` |
| `Chan.Proofs.DivergenceBasics.divJudge_indepOfIndex` | `formal_math/Chan/Proofs/DivergenceBasics.lean:156` | `theorem` |
| `Chan.Proofs.DivergenceBasics.divJudge_mirrorEquiv` | `formal_math/Chan/Proofs/DivergenceBasics.lean:221` | `theorem` |
| `Chan.Proofs.DivergenceBasics.divOnline_delayedCausal` | `formal_math/Chan/Proofs/DivergenceBasics.lean:382` | `theorem` |
| `Chan.Proofs.DivergenceBasics.divOnline_two_way_extension` | `formal_math/Chan/Proofs/DivergenceBasics.lean:1141` | `theorem` |
| `Chan.Proofs.DivergenceBasics.divTouchedCore_return_by_projection` | `formal_math/Chan/Proofs/DivergenceBasics.lean:1237` | `theorem` |
| `Chan.Proofs.DivergenceBasics.divergentExit_internalReversal_gates_disjoint` | `formal_math/Chan/Proofs/DivergenceBasics.lean:562` | `theorem` |
| `Chan.Proofs.DivergenceBasics.evalForce_causal` | `formal_math/Chan/Proofs/DivergenceBasics.lean:119` | `theorem` |
| `Chan.Proofs.DivergenceBasics.forceWeaker_causal` | `formal_math/Chan/Proofs/DivergenceBasics.lean:130` | `theorem` |
| `Chan.Proofs.DivergenceBasics.nestedDivChain_pairwise_nested` | `formal_math/Chan/Proofs/DivergenceBasics.lean:884` | `theorem` |
| `Chan.Proofs.DivergenceBasics.nestedDivChain_singleton_iff` | `formal_math/Chan/Proofs/DivergenceBasics.lean:839` | `theorem` |
| `Chan.Proofs.DivergenceBasics.no_firstPoint_without_independent_exit` | `formal_math/Chan/Proofs/DivergenceBasics.lean:637` | `theorem` |
| `Chan.Proofs.DivergenceBasics.oldTrend?_implies_post_turn_classification` | `formal_math/Chan/Proofs/DivergenceBasics.lean:753` | `theorem` |
| `Chan.Proofs.DivergenceBasics.passes_causal` | `formal_math/Chan/Proofs/DivergenceBasics.lean:138` | `theorem` |
| `Chan.Proofs.DivergenceBasics.smallDivTriggersBigTurn_implies_sublevel_third` | `formal_math/Chan/Proofs/DivergenceBasics.lean:781` | `theorem` |
| `Chan.Proofs.DivergenceBasics.strictNestedDivChain_pairwise_strict` | `formal_math/Chan/Proofs/DivergenceBasics.lean:911` | `theorem` |
| `Chan.Proofs.DivergenceBasics.strictNestedDivChain_singleton_iff` | `formal_math/Chan/Proofs/DivergenceBasics.lean:847` | `theorem` |
| `Chan.Proofs.DivergenceBasics.trendDiv_consolDiv_disjoint` | `formal_math/Chan/Proofs/DivergenceBasics.lean:409` | `theorem` |
| `Chan.Proofs.DivergenceBasics.trendDiv_later_first_lt_last` | `formal_math/Chan/Proofs/DivergenceBasics.lean:539` | `theorem` |
| `Chan.Proofs.DivergenceBasics.trendEndClassify_disjoint` | `formal_math/Chan/Proofs/DivergenceBasics.lean:432` | `theorem` |
| `Chan.Proofs.DivergenceBasics.trendSide_eq_classifyTrend` | `formal_math/Chan/Proofs/DivergenceBasics.lean:581` | `theorem` |
| `Chan.Proofs.DivergenceBasics.trendSide_sameScope_eq_classifyTrend` | `formal_math/Chan/Proofs/DivergenceBasics.lean:627` | `theorem` |
| `Chan.Proofs.DivergenceBasics.trendWindow_consolWindows_disjoint` | `formal_math/Chan/Proofs/DivergenceBasics.lean:393` | `theorem` |
| `Chan.Proofs.DivergenceCloseout.divTouchedCore_imp_crossedCore` | `formal_math/Chan/Proofs/DivergenceCloseout.lean:113` | `theorem` |
| `Chan.Proofs.DivergenceCloseout.nestedDivChain_erase` | `formal_math/Chan/Proofs/DivergenceCloseout.lean:171` | `theorem` |
| `Chan.Proofs.DivergenceCloseout.nestedDivChain_of_strict` | `formal_math/Chan/Proofs/DivergenceCloseout.lean:131` | `theorem` |
| `Chan.Proofs.DivergenceLimitsExtremeRef.c2_imp_c1` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean:318` | `theorem` |
| `Chan.Proofs.DivergenceLimitsExtremeRef.c2_imp_c3_of_cover_within` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean:338` | `theorem` |
| `Chan.Proofs.DivergenceLimitsExtremeRef.c3_imp_c1` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean:310` | `theorem` |
| `Chan.Proofs.DivergenceLimitsExtremeRef.c4_imp_c2` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean:327` | `theorem` |
| `Chan.Proofs.DivergenceLimitsExtremeRef.makesNewExtremeWith_causal` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean:624` | `theorem` |
| `Chan.Proofs.DivergenceLimitsInternalBranch.consolWindowPair_of_length_ge_two` | `formal_math/Chan/Proofs/DivergenceLimitsInternalBranch.lean:229` | `theorem` |
| `Chan.Proofs.DivergenceLimitsNestedRightEnd.divSegment_last_eq_now` | `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean:270` | `theorem` |
| `Chan.Proofs.DivergenceLimitsNestedRightEnd.nested_n2_n3a_n3b_equiv` | `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean:447` | `theorem` |
| `Chan.Proofs.DivergenceLimitsNestedRightEnd.pinned_contains_now` | `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean:520` | `theorem` |
| `Chan.Proofs.DivergenceLimitsNestedRightEnd.strictPinned_left_strictly_increases` | `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean:543` | `theorem` |
| `Chan.Proofs.DivergenceLimitsNestedRightEnd.strict_nested_n2_n3a_n3b_equiv` | `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean:465` | `theorem` |
| `Chan.Proofs.DivergenceLimitsSmallToBig.s1_with_divJudge_causal` | `formal_math/Chan/Proofs/DivergenceLimitsSmallToBig.lean:142` | `theorem` |
| `Chan.Proofs.DivergenceLimitsSmallToBig.smallDivTriggersBigTurn_empty_tail_false` | `formal_math/Chan/Proofs/DivergenceLimitsSmallToBig.lean:108` | `theorem` |
| `Chan.Proofs.SecondPointCandidatesCausality.divJudge_prefix_causal` | `formal_math/Chan/Proofs/SecondPointCandidatesCausality.lean:52` | `theorem` |
| `Chan.Proofs.SignalBasics.firstPoint_implies_structure_and_judge` | `formal_math/Chan/Proofs/SignalBasics.lean:278` | `theorem` |
| `Chan.Proofs.TrendTypeBasics.classifyTrend_trichotomy_of_isSome` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:310` | `theorem` |
| `Chan.Proofs.TrendTypeBasics.trendKind_clauses_pairwise_disjoint` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:274` | `theorem` |
| `ChanTest.Closeout2322Regressions.Paper.w18a_literal` | `formal_math/ChanTest/Closeout2322Regressions.lean:1867` | `theorem` |
| `ChanTest.Closeout2322Regressions.Paper.w18b` | `formal_math/ChanTest/Closeout2322Regressions.lean:1848` | `theorem` |
| `ChanTest.Closeout2322Regressions.w15` | `formal_math/ChanTest/Closeout2322Regressions.lean:626` | `theorem` |
| `ChanTest.DivergenceWitnesses.multiBarDivFrame` | `formal_math/ChanTest/DivergenceWitnesses.lean:274` | `def` |
| `ChanTest.DivergenceWitnesses.multiBarLowFrame` | `formal_math/ChanTest/DivergenceWitnesses.lean:324` | `def` |
| `ChanTest.DivergenceWitnesses.multiBarNestAnalysis` | `formal_math/ChanTest/DivergenceWitnesses.lean:339` | `def` |
| `ChanTest.DivergenceWitnesses.sellTrendDivFrame` | `formal_math/ChanTest/DivergenceWitnesses.lean:87` | `def` |
| `ChanTest.DivergenceWitnesses.wit_divConfirmed_not_prefix_determined` | `formal_math/ChanTest/DivergenceWitnesses.lean:122` | `theorem` |
| `ChanTest.DivergenceWitnesses.wit_double_divergence_and_third_center_case` | `formal_math/ChanTest/DivergenceWitnesses.lean:1003` | `theorem` |
| `ChanTest.DivergenceWitnesses.wit_extremeRef_1101_c4_true_c3_false` | `formal_math/ChanTest/DivergenceWitnesses.lean:1028` | `theorem` |
| `ChanTest.DivergenceWitnesses.wit_extreme_force_four_combinations` | `formal_math/ChanTest/DivergenceWitnesses.lean:897` | `theorem` |
| `ChanTest.DivergenceWitnesses.wit_firstPoint_and_confirmedCase_boundaries` | `formal_math/ChanTest/DivergenceWitnesses.lean:554` | `theorem` |
| `ChanTest.DivergenceWitnesses.wit_fixture_multibar_nondegenerate_and_nested` | `formal_math/ChanTest/DivergenceWitnesses.lean:350` | `theorem` |
| `ChanTest.DivergenceWitnesses.wit_prefix_and_mirror_premises_satisfiable` | `formal_math/ChanTest/DivergenceWitnesses.lean:1087` | `theorem` |
| `ChanTest.DivergenceWitnesses.wit_sameHistory_firstSell_not_divergentExit` | `formal_math/ChanTest/DivergenceWitnesses.lean:628` | `theorem` |
| `ChanTest.DivergenceWitnesses.wit_sellTrend_divergentExit_and_firstSell` | `formal_math/ChanTest/DivergenceWitnesses.lean:233` | `theorem` |
| `ChanTest.DivergenceWitnesses.wit_smallToBig_separation_and_premise` | `formal_math/ChanTest/DivergenceWitnesses.lean:860` | `theorem` |
| `ChanTest.DivergenceWitnesses.wit_trendEndClassify_nonexhaustive` | `formal_math/ChanTest/DivergenceWitnesses.lean:502` | `theorem` |
| `ChanTest.DivergenceWitnesses.wit_trendSide_classifyTrend_alignment_and_counterexamples` | `formal_math/ChanTest/DivergenceWitnesses.lean:662` | `theorem` |
| `ChanTest.DynamicsCrossingWitnesses.wit_trend_refutes_divReturnsToCenterHyp` | `formal_math/ChanTest/DynamicsCrossingWitnesses.lean:589` | `theorem` |
| `ChanTest.Fm2556ExtremeRefWitnesses.case_027_32_vanke_all_true` | `formal_math/ChanTest/Fm2556ExtremeRefWitnesses.lean:127` | `theorem` |
| `ChanTest.Fm2556ExtremeRefWitnesses.case_061_28_at69_all_false_at70_all_true` | `formal_math/ChanTest/Fm2556ExtremeRefWitnesses.lean:148` | `theorem` |
| `ChanTest.Fm2556ExtremeRefWitnesses.wit_sep_c123_true_c4_false` | `formal_math/ChanTest/Fm2556ExtremeRefWitnesses.lean:110` | `theorem` |
| `ChanTest.Fm2556ExtremeRefWitnesses.wit_sep_c1_vs_c2_c3_c4` | `formal_math/ChanTest/Fm2556ExtremeRefWitnesses.lean:61` | `theorem` |
| `ChanTest.Fm2556ExtremeRefWitnesses.wit_sep_c2_true_c3_false` | `formal_math/ChanTest/Fm2556ExtremeRefWitnesses.lean:77` | `theorem` |
| `ChanTest.Fm2556ExtremeRefWitnesses.wit_sep_c3_true_c2_false` | `formal_math/ChanTest/Fm2556ExtremeRefWitnesses.lean:94` | `theorem` |
| `ChanTest.Fm2556InternalBranchWitnesses.wit_b4_internal_vs_b1235_reverseThird` | `formal_math/ChanTest/Fm2556InternalBranchWitnesses.lean:304` | `theorem` |
| `ChanTest.SignalWitnesses.fixtureDivFrameConsol` | `formal_math/ChanTest/SignalWitnesses.lean:588` | `def` |
| `ChanTest.SignalWitnesses.fixtureDivFrameTrend` | `formal_math/ChanTest/SignalWitnesses.lean:551` | `def` |
| `ChanTest.SignalWitnesses.fixture_divframe_consol_ok` | `formal_math/ChanTest/SignalWitnesses.lean:612` | `theorem` |
| `ChanTest.SignalWitnesses.fixture_divframe_trend_ok` | `formal_math/ChanTest/SignalWitnesses.lean:571` | `theorem` |

## 二、拿不准

1. **第 1 项结论类别（「部分完成」与「定理」之间）**：上游力度与过门层（`evalForce_causal`、`forceWeaker_causal`、`passes_causal`）以及主干 `divJudge_prefix_causal`、`makesNewExtremeWith_causal`、`divSegment_last_eq_now` 均已给出非空洞的前缀因果定理，`DivOnline` 本体也已按 `DelayedCausal` 延迟 0 证出 `divOnline_delayedCausal`。若按现行受锁接口下能证的部分已全部落库读，可标「定理」；但因自由 `DivAnalysis` 下 `divOnline_delayedCausal` 仅按类型与截断幂等成立、不含跨前缀动力学内容（参照 #2709 第 2 项因 `BaseInterface` 无接口律而标「部分完成」的体例），本稿从严标为「部分完成」并写明所缺。
2. **第 2 项结论类别（「定理，附反例」与「反例（内核见证）」之间）**：票面第 2 项要求「同一前缀、两个延拓尾段给出相反的 `DivConfirmed`」，若仅按反例见证读可标「反例（内核见证）」。本稿因主干已有对任意 `signal : List ℚ → Bool` 成立的否定定理 `b16_postHocCannotBePrefixSignal`，且本票 `divOnline_two_way_extension` 配合主干 `divTouchedCore_imp_crossedCore` 给出一般前提下的双延拓结论，故标「定理，附反例」；需注意 `divOnline_two_way_extension` 第一支陈述直接写的是 `DivTouchedCore = true` 而非 `DivConfirmed = true`（须经主干定理转一步）。
3. **第 6 项结论类别（「部分完成」与「定理，附反例」之间）**：若把票面「趋势终结三标签互斥，并给不穷尽的见证」按 `trendEndClassify` 的标签单值性读，则 `trendEndClassify_disjoint`、情形一与情形二位置门互斥定理 `divergentExit_internalReversal_gates_disjoint` 及两条不穷尽见证已覆盖票面字面，可标「定理，附反例」。本稿因 `trendEndClassify_disjoint` 仅靠 `Option` 单值按定义成立、且情形三（`.reverseThird`）与前两者的条件重叠仍在 `#2556` 登记未决，故从严标为「部分完成」。
4. **第 8e 项与第 10 项的结论类别（「反例（内核见证）」的边界）**：第 8e 项（创新极值与力度减弱四种布尔组合独立见证）与第 10 项（参照集四读法 7 个可达真值向量分离见证，主干 6 个加本票 1 个，外加主干 3 条无条件蕴含定理）均属独立性与分离性见证而非单一正面全称定理，在允许的类别集合里最贴近「反例（内核见证）」。第 10 项曾考虑「主干已有，附反例」，但主干原缺第 7 个可达向量 `1101`，未全部已有，故取「反例（内核见证）」并在正文中写明主干已有与本票新补，以及 `1101` 仅在手给抽象窗上可达。
5. **第 11 项结论类别（「部分完成」与「定理」之间）**：票面第 11 项所列三类缺口夹具（卖侧上涨趋势 `DivFrame`、21 点非退化多格 `DivFrame`、双层跨级别区间套夹具）均已入库并经内核验证定理核过，FM-25 夹具也已沿用。但允许类别集合里没有单独的「夹具」类，标成「定理」易被误读为一般命题；同时 `formal_math/ChanTest/SignalWitnesses.lean` 未标 `@[expose]` 致跨模块不能直接展开其两份 `DivFrame` 定义体，且本票 `sellTrendH` 仍为段端点序列（非退化由 `multiBarH` 承担），故参照 #2708 第 12 项体例标为「部分完成」并写明余留限定。
6. **模块规格义务（`divJudge_indepOfIndex` 与 `divJudge_mirrorEquiv`）的挂靠位置**：反例先行报告第十二节观察 2 指出这两条属 M17 模块规格义务（K-4、K-2），票面待证清单未单列，起草方暂挂在第 1 项下。本稿按反例先行报告建议在待证清单末尾单列「附（模块规格兑现，票面待证清单未单列）」，以保证 `DivergenceBasics.lean` 全部 24 条公开定理无一遗漏；若体例要求严格只留 1 至 11 编号，可并回第 1 项末尾。
7. **第 9e 项表述回避课行号**：票面第 9 项末子项原含一处课号加行号记号；为严格遵守不新写「课号:行号」形式引文的约束，本稿第 9e 项改写为「票面第 9 项末子项的第三中枢续跌判例记录」，未复写原数字记号；若复核认为照抄票面子项标题不算新写引文，可按需补回。
8. **第 8b 项结论类别（「定理」与「部分完成」之间）**：`oldTrend?_implies_post_turn_classification` 由 `oldTrend?` 内 `find?` 谓词投影与 `TrendKind` 三值分情形得出（主干另有 `classifyTrend_trichotomy_of_isSome` 覆盖任意已分类完成块），把「趋势终点」固定在 `oldTrend?` 定义上；因票面已注明「不带『必然』」，本稿标为「定理」并照实注明证明形态。
