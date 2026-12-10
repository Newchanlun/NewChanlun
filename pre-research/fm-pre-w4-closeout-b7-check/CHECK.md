# CHECK.md：#2730 结论对账评论草稿的核对底稿

- 草稿：`draft-2730.md`（同目录）。
- 事实来源（只读取得，副本在同目录）：`issue2730-body.txt`、`issue2730.txt`（票正文与全部评论）；`pr2745-body.txt`、`pr2745.txt`（PR #2745 正文与评论）；`draft-REPORT.md`（`cb09b3cd739b37ca45857d89a4f0cc393d7fe306:pre-research/fm-pre-w4-draft-fm51/REPORT.md`）；`rev-REPORT.md`（`97e1aa12ccbb01babc8eb33b5a8102de0a085678:pre-research/fm-pre-w4-rev-fm51/REPORT.md`）；`cex-REPORT.md`（`60ef700e31ab17f3a4d35cbab7a09c63ddd01024:pack/w4-stmts/cex-local/fm51/REPORT.md`）；`HB.lean`、`HW.lean`、`Dyn.lean`（squash 提交 `1003df70fb14f6b63fd1eb06b862ffc1f16fc607` 上的 `HypothesesBasics.lean`、`HypothesesWitnesses.lean`、`Chan/Hypotheses/Dynamics.lean`）；体例 `ref2718.txt`（#2718 的「结论对账」评论）。
- 全限定名核对：`scripts/check_names.py` 读提交 `1003df70fb` 上 `formal_math/` 下全部 `.lean`，按 `namespace`/`end` 栈拼出 `theorem`、`def`、`abbrev`、`structure` 的全名，与草稿中反引号内的带点名逐个比对。草稿中 86 个全限定名全部命中、无重名、无缺失（输出 `names.tsv`）。行号是该提交上的行号。
- 公开定理条数：在该提交上按行首 `theorem ` 计，`HypothesesBasics.lean` 27 条（另 `private theorem` 16 条），`HypothesesWitnesses.lean` 22 条（另 `private theorem` 3 条），与 PR 正文表一致。
- 评论链接：#2730 阶梯读数评论 `7570891529`、#2669 对账评论 `7535584370`、#2478 `7446443031`、#2484 `7466506911`、#2296 `7488999637` 均用 `gh api` 读回，存在且首行与引用内容相符；PR #2745 三条评论链接取自任务书，`pr2745.txt` 里三条评论内容与「第一轮 BLOCK、第二轮 PASS+NOTES、机械重绑定」相符。
- 未新写「课号:行号」引文，未引原文句子；全文无破折号。

## 全限定名对照（提交 `1003df70fb14f6b63fd1eb06b862ffc1f16fc607`，路径相对 `formal_math/`）

| 全限定名 | 文件路径:行号 | 声明关键字 |
|---|---|---|
| `Chan.Defs.Limits.UnboundedWeakSafetySpec` | `formal_math/Chan/Defs/Limits/Liveness.lean:88` | `def` |
| `Chan.Defs.Limits.WeakSafetySpec` | `formal_math/Chan/Defs/Limits/Liveness.lean:77` | `def` |
| `Chan.Hypotheses.DivReturnsToCenterHyp` | `formal_math/Chan/Hypotheses/Dynamics.lean:100` | `def` |
| `Chan.Hypotheses.EfficientPriceMarket` | `formal_math/Chan/Hypotheses/Dynamics.lean:144` | `def` |
| `Chan.Hypotheses.ExhaustionHyp` | `formal_math/Chan/Hypotheses/Dynamics.lean:32` | `def` |
| `Chan.Hypotheses.InertiaHyp` | `formal_math/Chan/Hypotheses/Dynamics.lean:26` | `def` |
| `Chan.Hypotheses.LinearPullbackHyp` | `formal_math/Chan/Hypotheses/Dynamics.lean:47` | `def` |
| `Chan.Hypotheses.LivenessHyp` | `formal_math/Chan/Hypotheses/Dynamics.lean:16` | `def` |
| `Chan.Hypotheses.NonIdenticalTrading` | `formal_math/Chan/Hypotheses/Dynamics.lean:151` | `def` |
| `Chan.Hypotheses.PullbackHyp` | `formal_math/Chan/Hypotheses/Dynamics.lean:40` | `def` |
| `Chan.Hypotheses.SymUnimodalBarGroupHyp` | `formal_math/Chan/Hypotheses/Dynamics.lean:55` | `abbrev` |
| `Chan.Proofs.DivergenceCloseout.third_leg_of_observed` | `formal_math/Chan/Proofs/DivergenceCloseout.lean:217` | `theorem` |
| `Chan.Proofs.DivergenceCloseout.weakSafety_exit_in_third_leg` | `formal_math/Chan/Proofs/DivergenceCloseout.lean:200` | `theorem` |
| `Chan.Proofs.DivergenceCloseout.weakSafety_imp_unbounded` | `formal_math/Chan/Proofs/DivergenceCloseout.lean:187` | `theorem` |
| `Chan.Proofs.DivergenceLimitsBoundedTerm.liveness_accumulates_K_disjoint_steps` | `formal_math/Chan/Proofs/DivergenceLimitsBoundedTerm.lean:239` | `theorem` |
| `Chan.Proofs.DivergenceLimitsBoundedTerm.t2_of_all_layer_liveness_and_cap_bridge` | `formal_math/Chan/Proofs/DivergenceLimitsBoundedTerm.lean:311` | `theorem` |
| `Chan.Proofs.DivergenceLimitsBoundedTerm.t3_of_liveness_and_cap_bridge` | `formal_math/Chan/Proofs/DivergenceLimitsBoundedTerm.lean:290` | `theorem` |
| `Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback` | `formal_math/Chan/Proofs/DynamicsCrossing.lean:144` | `theorem` |
| `Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback_budget` | `formal_math/Chan/Proofs/DynamicsCrossing.lean:127` | `theorem` |
| `Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback_raw` | `formal_math/Chan/Proofs/DynamicsCrossing.lean:78` | `theorem` |
| `Chan.Proofs.DynamicsCrossing.divReturnsToCenterHyp_of_exists_exhaustion_pullback` | `formal_math/Chan/Proofs/DynamicsCrossing.lean:161` | `theorem` |
| `Chan.Proofs.HypothesesBasics.adversarial_extension_avoids_crossing` | `formal_math/Chan/Proofs/HypothesesBasics.lean:1091` | `theorem` |
| `Chan.Proofs.HypothesesBasics.adversarial_extension_fixed_inertia` | `formal_math/Chan/Proofs/HypothesesBasics.lean:1161` | `theorem` |
| `Chan.Proofs.HypothesesBasics.adversarial_extension_refutes_divReturnsToCenterHyp` | `formal_math/Chan/Proofs/HypothesesBasics.lean:1128` | `theorem` |
| `Chan.Proofs.HypothesesBasics.closedWindow` | `formal_math/Chan/Proofs/HypothesesBasics.lean:83` | `def` |
| `Chan.Proofs.HypothesesBasics.core_hit_in_closed_window` | `formal_math/Chan/Proofs/HypothesesBasics.lean:767` | `theorem` |
| `Chan.Proofs.HypothesesBasics.core_hit_in_window_of_step_le_width` | `formal_math/Chan/Proofs/HypothesesBasics.lean:716` | `theorem` |
| `Chan.Proofs.HypothesesBasics.crossingWindowBound_satisfies_quadratic` | `formal_math/Chan/Proofs/HypothesesBasics.lean:660` | `theorem` |
| `Chan.Proofs.HypothesesBasics.crossing_in_closed_window` | `formal_math/Chan/Proofs/HypothesesBasics.lean:691` | `theorem` |
| `Chan.Proofs.HypothesesBasics.crossing_in_quadratic_window` | `formal_math/Chan/Proofs/HypothesesBasics.lean:608` | `theorem` |
| `Chan.Proofs.HypothesesBasics.divReturnsToCenterHyp_posAffine_iff` | `formal_math/Chan/Proofs/HypothesesBasics.lean:465` | `theorem` |
| `Chan.Proofs.HypothesesBasics.efficientPriceMarket_exists_value` | `formal_math/Chan/Proofs/HypothesesBasics.lean:186` | `theorem` |
| `Chan.Proofs.HypothesesBasics.efficientPriceMarket_posAffine_iff` | `formal_math/Chan/Proofs/HypothesesBasics.lean:527` | `theorem` |
| `Chan.Proofs.HypothesesBasics.exhaustionHyp_posScale_iff` | `formal_math/Chan/Proofs/HypothesesBasics.lean:245` | `theorem` |
| `Chan.Proofs.HypothesesBasics.exhaustionHyp_residual_posAffine_iff` | `formal_math/Chan/Proofs/HypothesesBasics.lean:282` | `theorem` |
| `Chan.Proofs.HypothesesBasics.exists_efficient_identical_market_for_path` | `formal_math/Chan/Proofs/HypothesesBasics.lean:155` | `theorem` |
| `Chan.Proofs.HypothesesBasics.exists_efficient_nonIdentical_market_for_path` | `formal_math/Chan/Proofs/HypothesesBasics.lean:115` | `theorem` |
| `Chan.Proofs.HypothesesBasics.green_bar_before_top_of_dea_gt_of_inertia` | `formal_math/Chan/Proofs/HypothesesBasics.lean:1055` | `theorem` |
| `Chan.Proofs.HypothesesBasics.halfPeakArea_scale` | `formal_math/Chan/Proofs/HypothesesBasics.lean:418` | `theorem` |
| `Chan.Proofs.HypothesesBasics.inertiaHyp_posAffine_iff` | `formal_math/Chan/Proofs/HypothesesBasics.lean:223` | `theorem` |
| `Chan.Proofs.HypothesesBasics.lastTradeValue` | `formal_math/Chan/Proofs/HypothesesBasics.lean:55` | `def` |
| `Chan.Proofs.HypothesesBasics.linearPullbackHyp_posAffine_iff` | `formal_math/Chan/Proofs/HypothesesBasics.lean:332` | `theorem` |
| `Chan.Proofs.HypothesesBasics.livenessHyp_posAffine_iff` | `formal_math/Chan/Proofs/HypothesesBasics.lean:196` | `theorem` |
| `Chan.Proofs.HypothesesBasics.macd_dif_dea_le_at_top_of_inertia` | `formal_math/Chan/Proofs/HypothesesBasics.lean:1009` | `theorem` |
| `Chan.Proofs.HypothesesBasics.nonIdenticalTrading_mapMarketAffine_iff` | `formal_math/Chan/Proofs/HypothesesBasics.lean:544` | `theorem` |
| `Chan.Proofs.HypothesesBasics.price_rises_of_dea_gt_of_inertia` | `formal_math/Chan/Proofs/HypothesesBasics.lean:1043` | `theorem` |
| `Chan.Proofs.HypothesesBasics.pullbackHyp_posAffine_iff` | `formal_math/Chan/Proofs/HypothesesBasics.lean:303` | `theorem` |
| `Chan.Proofs.HypothesesBasics.stdMacd` | `formal_math/Chan/Proofs/HypothesesBasics.lean:90` | `def` |
| `Chan.Proofs.HypothesesBasics.symUnimodalBarGroupHyp_posScale_iff` | `formal_math/Chan/Proofs/HypothesesBasics.lean:393` | `theorem` |
| `Chan.Proofs.HypothesesBasics.tradePrice_mapMarketAffine` | `formal_math/Chan/Proofs/HypothesesBasics.lean:511` | `theorem` |
| `Chan.Proofs.LivenessBasics.weakSafety_of_unbounded_of_immediate_registration` | `formal_math/Chan/Proofs/LivenessBasics.lean:304` | `theorem` |
| `ChanDyn.ReturnUnderBudgetStmt` | `formal_math/ChanDyn/Thrust.lean:48` | `def` |
| `ChanTest.Closeout2322Regressions.Paper.PullbackRegression.w26_incomparable_pullbacks` | `formal_math/ChanTest/Closeout2322Regressions.lean:1504` | `theorem` |
| `ChanTest.Closeout2322Regressions.Paper.w24_no_uniform_bound` | `formal_math/ChanTest/Closeout2322Regressions.lean:1485` | `theorem` |
| `ChanTest.Closeout2322Regressions.Paper.w28a` | `formal_math/ChanTest/Closeout2322Regressions.lean:1613` | `theorem` |
| `ChanTest.Closeout2322Regressions.w25` | `formal_math/ChanTest/Closeout2322Regressions.lean:642` | `theorem` |
| `ChanTest.Closeout2322Regressions.w27` | `formal_math/ChanTest/Closeout2322Regressions.lean:649` | `theorem` |
| `ChanTest.Closeout2322Regressions.w28b` | `formal_math/ChanTest/Closeout2322Regressions.lean:660` | `theorem` |
| `ChanTest.Closeout2322Witnesses.thm_returnUnderBudget_refuted_all_deadlines` | `formal_math/ChanTest/Closeout2322Witnesses.lean:511` | `theorem` |
| `ChanTest.DynamicsCrossingWitnesses.consolActiveAgreement` | `formal_math/ChanTest/DynamicsCrossingWitnesses.lean:234` | `abbrev` |
| `ChanTest.DynamicsCrossingWitnesses.consolNoBudget` | `formal_math/ChanTest/DynamicsCrossingWitnesses.lean:231` | `abbrev` |
| `ChanTest.DynamicsCrossingWitnesses.wit_active_agreement` | `formal_math/ChanTest/DynamicsCrossingWitnesses.lean:388` | `theorem` |
| `ChanTest.DynamicsCrossingWitnesses.wit_consol_refutes_divReturnsToCenterHyp` | `formal_math/ChanTest/DynamicsCrossingWitnesses.lean:344` | `theorem` |
| `ChanTest.DynamicsCrossingWitnesses.wit_crossed_without_budget` | `formal_math/ChanTest/DynamicsCrossingWitnesses.lean:439` | `theorem` |
| `ChanTest.DynamicsCrossingWitnesses.wit_trend_refutes_divReturnsToCenterHyp` | `formal_math/ChanTest/DynamicsCrossingWitnesses.lean:589` | `theorem` |
| `ChanTest.Fm2556NestedAndLimitsWitnesses.altPath_live_at_layer0` | `formal_math/ChanTest/Fm2556NestedAndLimitsWitnesses.lean:363` | `theorem` |
| `ChanTest.HypothesesWitnesses.wit_boundedTerm_drop_carryCapBridge` | `formal_math/ChanTest/HypothesesWitnesses.lean:563` | `theorem` |
| `ChanTest.HypothesesWitnesses.wit_boundedTerm_drop_liveness` | `formal_math/ChanTest/HypothesesWitnesses.lean:400` | `theorem` |
| `ChanTest.HypothesesWitnesses.wit_boundedTerm_drop_stepsMonotone` | `formal_math/ChanTest/HypothesesWitnesses.lean:478` | `theorem` |
| `ChanTest.HypothesesWitnesses.wit_drop_divNow_separates_divReturnsToCenterHyp` | `formal_math/ChanTest/HypothesesWitnesses.lean:373` | `theorem` |
| `ChanTest.HypothesesWitnesses.wit_drop_exhaustion_counterexample` | `formal_math/ChanTest/HypothesesWitnesses.lean:161` | `theorem` |
| `ChanTest.HypothesesWitnesses.wit_drop_pullback_full_model` | `formal_math/ChanTest/HypothesesWitnesses.lean:251` | `theorem` |
| `ChanTest.HypothesesWitnesses.wit_drop_pullback_zero_field` | `formal_math/ChanTest/HypothesesWitnesses.lean:190` | `theorem` |
| `ChanTest.HypothesesWitnesses.wit_dynamicsHypBundle_sat` | `formal_math/ChanTest/HypothesesWitnesses.lean:148` | `theorem` |
| `ChanTest.HypothesesWitnesses.wit_efficientPriceMarket_violated` | `formal_math/ChanTest/HypothesesWitnesses.lean:119` | `theorem` |
| `ChanTest.HypothesesWitnesses.wit_fixed_inertia_needs_outward_velocity` | `formal_math/ChanTest/HypothesesWitnesses.lean:665` | `theorem` |
| `ChanTest.HypothesesWitnesses.wit_halfPeakArea_nonsym_counterexample` | `formal_math/ChanTest/HypothesesWitnesses.lean:683` | `theorem` |
| `ChanTest.HypothesesWitnesses.wit_hypotheses_cross_without_core_hit` | `formal_math/ChanTest/HypothesesWitnesses.lean:642` | `theorem` |
| `ChanTest.HypothesesWitnesses.wit_inertiaHyp_violated` | `formal_math/ChanTest/HypothesesWitnesses.lean:70` | `theorem` |
| `ChanTest.HypothesesWitnesses.wit_inertia_bounds_fail_without_inertia` | `formal_math/ChanTest/HypothesesWitnesses.lean:904` | `theorem` |
| `ChanTest.HypothesesWitnesses.wit_inertia_constants_closed_form` | `formal_math/ChanTest/HypothesesWitnesses.lean:887` | `theorem` |
| `ChanTest.HypothesesWitnesses.wit_linearPullbackHyp_violated_all_params` | `formal_math/ChanTest/HypothesesWitnesses.lean:128` | `theorem` |
| `ChanTest.HypothesesWitnesses.wit_linear_pullback_insufficient_for_crossing` | `formal_math/ChanTest/HypothesesWitnesses.lean:315` | `theorem` |
| `ChanTest.HypothesesWitnesses.wit_nonIdenticalTrading_sat` | `formal_math/ChanTest/HypothesesWitnesses.lean:54` | `theorem` |
| `ChanTest.HypothesesWitnesses.wit_quadratic_window_tight` | `formal_math/ChanTest/HypothesesWitnesses.lean:598` | `theorem` |
| `ChanTest.HypothesesWitnesses.wit_symUnimodalBarGroupHyp_violated_and_odd_sat` | `formal_math/ChanTest/HypothesesWitnesses.lean:94` | `theorem` |

## 拿不准

1. 第 1 项的结论类别。票面第 1 项要的是满足见证与违反见证，类别表里没有「见证」一类，我取「反例（内核见证）」。九个假设现在两类见证都齐，但 `wit_efficientPriceMarket_violated` 只对恒零估值成立、`NonIdenticalTrading` 的违反见证本票只有以定理形式给出的 `exists_efficient_identical_market_for_path`（内核见证另有主干 `w28b`）。若主控认为恒零估值的违反见证太弱、不算交付，第 1 项应改为「部分完成」。
2. 第 2 项标「定理」。票面要求先定陈述形状，现行陈述把估值固定为本票新造的 `lastTradeValue`；估值任意时由 `efficientPriceMarket_exists_value` 说明前提本身无内容。我认为这已是票面所举形状的忠实版本，但「轨迹层无内容」依赖新造估值这一点，独审可能要求改标「定理」以外的类别或加限定。
3. 第 6a 项标「定理，附反例」。票面写「回到最后中枢」，本票各定理都相对 `DynamicsInputs` 或平铺参数里给定的 `anchor`，不读读层器的最近中枢；与最近中枢的配准只出现在 `DivReturnsToCenterHyp` 的前件里。若主控要求「最后中枢」由读层器读出，应改「部分完成」。另外 `core_hit_in_closed_window` 的四个前提没有内核联合见证，定理本身已证，我没有因此降类别。
4. 第 6c 项标「主干已有」。主干只有规格间蕴含与带几何前提的第三段引理，没有对具体读层器与买点谓词证出 `WeakSafetySpec`；票面对 6c 的要求是「核对后引用」，所以我标「主干已有」并写明前提与缺口。按「票面要的没全交付不得标主干已有」的严格读法，卡片原意若是对具体读层器的弱安全性，这一项应改「部分完成」或「未决」。
5. 第 8 项标「主干已有」。这一项是声明评审的状态，不是定理；类别表里没有更贴切的一类。我以主干上的 `DivReturnsToCenterHyp` 与 `divReturnsToCenterHyp_of_exists_exhaustion_pullback` 为承担声明。
6. 第 5b 项「5a 第一条（缺衰竭）与第三条（缺回复）的输入同时满足 `crossing_in_closed_window` 余下的那个前提而不越沿」是我按陈述推出的：两条见证分别在类型里断言了 `PullbackHyp`、`ExhaustionHyp`（预算取 `thrustBudget`）与「`onset` 之后不存在 `price t ≤ anchor.hi`」，`marketC` 的方向是 `.up`（`DynamicsCrossingWitnesses.lean:228`）。见证文档串只写对应主干 `crossing_of_exhaustion_pullback` 等，没有提本票窗口版。
7. 第 5b 项列为缺口的三处（`core_hit_in_*` 去 `hout`、`core_hit_in_closed_window` 在其余前提成立下去衰竭或去回复、`t2_of_all_layer_liveness_and_cap_bridge`）是我对照见证类型得出的：`hout` 的反例只在第一轮独审的本机草稿 `Scratch/r2745/Hout.lean` 里，不在仓内；见证文档串只把有界终结三条对应到 `liveness_accumulates_K_disjoint_steps` 与 `t3_of_liveness_and_cap_bridge`。本票等变引理的 `0 < a` 也没有去前提的内核反例（反例先行只做了脚本穷举），我没有写进评论，是否算「条件定理逐个去假设」的范围未决。
8. 第 6b 项 `wit_fixed_inertia_needs_outward_velocity` 我只照陈述写「任一满足 `InertiaHyp x 0` 的延拓都有 `x 2 ≤ 0`」，没有写成「末步速度条件不可省」的一般结论；它对 `cap = 0` 且上沿为 0 的锚定区间构成去末步速度条件的反例，这一读法来自文档串。
9. 第 4 项里「#2322 第 7.2 节纸面证明由二次不等式给出截止时刻」取自起草报告第 2.3、6 节与反例先行报告 1.2，我没有读 #2322 原评论核对。
10. 第 7 项「不是 `axiom` 由第 7 步 `ENV_AXIOM` 机检」：我在提交上核到 `formal_math/verification/auditor/Main.lean:139` 的 `ENV_AXIOM` 与 `runner/README.md` 第 7 步说明；起草报告还说第 5 步形状门排除 `axiom`，我没有逐行核 `Shape.lean`，评论里只写第 7 步。「依赖闭包」一句里两份脚本的口径与「未命中」读数来自起草报告 2.2、反例先行报告第 7 节。
11. 「留给后续」里的「等什么」：除门禁一项指向 #2598 第 6 项（该项写的是十六道门禁的现状登记，第 11 至 14、16 道部分承担）外，其余几项仓内与票上没有现成的承接票，我写「未排期，等主控决定是否补见证」。
12. 篇幅：草稿约 19.5 KB（UTF-8），主要是第 7 项的九行表。比 #2718 的体例短，但可能超过两屏；若要压缩，可把表里已在第 1、5 项出现过的全名改成「见第 n 项」。
