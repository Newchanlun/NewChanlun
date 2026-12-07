#!/usr/bin/env python3
"""Update formalization.yaml and HISTORY.md in sync for #2560, #2565, #2557."""
import pathlib
import re
import yaml

ROOT = pathlib.Path("/Volumes/AgentStorage/fm/work/fm-pre-decl-ledger-a/checkout/formal_math")
YAML_PATH = ROOT / "formalization.yaml"
HIST_PATH = ROOT / "HISTORY.md"

APPEND_TEXT = {
    "B-1": (
        "依 #2557 与 PR #2563，补充登记三项来自 #2320 的 (a) 类同一输入配置对照见证"
        "（均属现行定义回归，不作为双稿等价证明、分离路径最短性证明或原文矛盾）："
        "ChanTest.Closeout2320Regressions.w11c_core_break_without_retest（#2320 见证 W11c）与 "
        "ChanTest.Closeout2320Regressions.w13_nocap_continuous_vs_unretested（#2320 见证 W13），"
        "在同一单段脱核无回试输入上对比默认档 Chan.Defs.Level.carryNineRule "
        "Chan.Defs.Level.CarryNineParams.default（rank 为 some 0）与 Chan.Defs.Level.noCapRule（rank 为 none）；"
        "ChanTest.Closeout2320Regressions.w12_same_level_depth_dispatch（#2320 见证 W12），"
        "在同一上层输入上对比两种 Chan.Defs.Level.sameLevelRule 配置（层深 0 配 "
        "Chan.Defs.Level.noCapRule 返回 none，层深 1 配三段成核档 Chan.Defs.Level.carryNineRule "
        "返回 some 0；另在九段同区间输入上对第 0 层返回 some 2）。"
    ),
    "B-6": (
        "依 #2557 与 PR #2563，补充登记三项来自 #2321 的 (a) 类同一输入配置对照见证"
        "（均属现行定义回归，不作为双稿等价证明、分离路径最短性证明或原文矛盾）："
        "ChanTest.Closeout2321Regressions.w9_11_12_segment_forward_and_parse（#2321 见证 W9、W11、W12a/b/c）、"
        "ChanTest.Fm10dBaseRegressions.w9_parseSegments_strict_vs_relaxed（#2321 见证 W9）与 "
        "ChanTest.Fm10dBaseRegressions.w9Pivot_parseSegments_configs（#2321 见证 W9Pivot），"
        "在各自同一输入上对比多档 Chan.Defs.Base.SegRuleConfig 配置（三项依次使用 3、2、3 档，"
        "合集覆盖 Chan.Defs.Base.SegRuleConfig.main 与另三档非主配置，后者由 "
        "Chan.Defs.Base.BreakConfirmRule.anyThreePens、Chan.Defs.Base.BreakConfirmRule.thirdPenBreaksFirst、"
        "Chan.Defs.Base.PivotRule.eachTurningPoint、Chan.Defs.Base.PivotRule.extremeVertex 组合给出）。"
    ),
    "B-7": (
        "依 #2560 与 PR #2571，Chan.Defs.Base.penPivots 以 2n²+1 为燃料预算的充分性已证"
        "（见 Chan.Proofs.PenInvariantsBudget.r5_penPivots_budget_sufficient 与 "
        "Chan.Proofs.PenInvariantsBudget.r5_saturatePivots_reaches_fixpoint）：对任意线性序价格类型、"
        "笔规则、合并 K 线列与破平策略，设扫描到的局部分型数为 n，从解析器实际折栈得到的锚链出发，"
        "成功修补至多 2n² 次，以 2n²+1 为燃料返回的链从链首再调用 Chan.Defs.Base.penPivots.penRepair "
        "必得 none，因而满足 Chan.Defs.Base.penChoicesSaturated，无额外输入前提；从不动点到声明式饱和"
        "是单向的（反向有反例，见 ChanTest.PenInvariantsWitnesses.witness_choicesSaturated_not_fixpoint），"
        "上界 2n² 是否紧没有证。依 #2557 与 PR #2563，补充登记七组来自 #2321 的 (a) 类同一输入声明或配置对照见证"
        "（均属现行定义回归，不作为双稿等价证明、分离路径最短性证明或原文矛盾）："
        "ChanTest.Closeout2321Regressions.w4_disjointFractalPenRule_default（#2321 见证 W4），"
        "在同一输入上对比 Chan.Defs.Base.disjointFractalPenRule 作用于默认 Chan.Defs.Base.newPenRule（0 笔）"
        "与作用于规则三元组 ⟨3, 0, false⟩（1 笔）；"
        "ChanTest.Closeout2321Regressions.r9_internal_stack_tracking（#2321 留待项 R-9，"
        "采用独审另构的 23 根输入而非裁定 10 根 F9），固定规则 ⟨3, 0, false⟩ 在同一条边上对比打开与关闭 "
        "Chan.Defs.Base.disjointFractalPenRule 的拒绝与接受并核验在线栈不变；五条破平对照见证 "
        "ChanTest.Closeout2321Regressions.w7a_parsePens_tie_break（兼及历史原件对应项 "
        "ChanTest.Fm10dBaseRegressions.w7a_parsePens_tie_break，#2321 见证 W7a）、"
        "ChanTest.Fm10dBaseRegressionsB.f4_tie_changes_pen_count（#2321 留待项 R-4 见证 F4）、"
        "ChanTest.Fm10dBaseRegressionsB.f7_full_tie_diverges（#2321 见证 F7）、"
        "ChanTest.Fm10dBaseRegressionsB.interiorTie_oldPen_tie_break（#2321 历史原件第 345 行）与 "
        "ChanTest.Fm10dBaseRegressionsB.interiorTie_newPen_tie_break（#2321 历史原件第 391 行），"
        "分别在同一输入上对比 Chan.Defs.Base.PenTiePolicy.preferEarlier（取早）与 "
        "Chan.Defs.Base.PenTiePolicy.preferLater（取晚）。"
    ),
    "B-11": (
        "依 #2557 与 PR #2563，补充登记一项来自 #2320 的 (a) 类同一输入配置对照见证"
        "（属现行定义回归，不作为双稿等价证明、分离路径最短性证明或原文矛盾）："
        "ChanTest.Closeout2320Regressions.w16_breakout_retest_switches（#2320 见证 W16），"
        "在同一输入上对比独立几何模板 Chan.Defs.Signal.BreakoutRetest 的跳空离开开关与收束端点开关组合"
        "（在无触界跳空例上枚举四组合均为假，在带影线刺破例上固定允许跳空并对比两种端点读法；"
        "正式 Chan.Defs.Signal.thirdGeometry 不调用该模板，U-3 冻结取舍留给 #2296）。"
    ),
    "B-12": (
        "依 #2557 与 PR #2563，补充登记三项来自 #2322 的 (a) 类同一输入声明对照见证"
        "（均属现行定义回归，不作为双稿等价证明、分离路径最短性证明或原文矛盾）："
        "ChanTest.Closeout2322Regressions.Paper.w23_formation_deadline_separates、"
        "ChanTest.Closeout2322Regressions.Paper.w23_unbounded_on_path 与 "
        "ChanTest.Closeout2322Regressions.Paper.w23_global_unbounded_fails（均出自 #2322 见证 W23 / U-5），"
        "对比带成枢期限的弱安全规格 Chan.Defs.Limits.WeakSafetySpec 与无期限对照 "
        "Chan.Defs.Limits.UnboundedWeakSafetySpec，并区分单路径断言与全路径规格"
        "（指定见证路径上成立的是无期限退出后件，而两个全路径规格在同一读层器与买点谓词上均已证否）。"
    ),
    "B-13": (
        "依 #2557 与 PR #2563，补充登记四项来自 #2320 的见证（均属现行定义回归或存在见证，"
        "不作为双稿等价证明或分离路径最短性证明）：（1）(b) 类已分设两个观察谓词的已裁接口回归三条："
        "ChanTest.Closeout2320Regressions.w20a_oscillation_waits_for_reversal（#2320 见证 W20a / U-4）、"
        "ChanTest.Closeout2320Regressions.w20b_gap_reversal_confirmed（#2320 见证 W20b / U-4）与 "
        "ChanTest.Closeout2320Regressions.w20c_sell_touch_unconfirmed（#2320 见证 W20c / U-4），"
        "区分已分设的在线震荡观察谓词（Chan.Defs.Signal.isOscillationBuy、Chan.Defs.Signal.isOscillationSell）"
        "与确认震荡观察谓词（Chan.Defs.Signal.isConfirmedOscillationBuy、Chan.Defs.Signal.isConfirmedOscillationSell）；"
        "（2）(c) 类读法分歧见证一条（归 #2555 结论）：ChanTest.Closeout2320Witnesses.oscillationBuy_flip_reachable"
        "（#2320 独审可达性见证，F7），在调用 Chan.Defs.Level.sameLevelSearchLeadRule 的深度 1 规范塔上"
        "区分触边段读起笔方向与读收笔方向对震荡买点的影响；按 #2555 结论，触边段读法原文未定、并列登记，"
        "主干不改，在线版与确认版各读何种方向量及是否接受偶数块上确认版不可用留给 #2296 冻结时定。"
    ),
    "B-15": (
        "依 #2565（#2556 结论第一处）与 #2557（PR #2563），登记创新极值参照集的四种读法与盘整背驰窗口对照："
        "（1）创新极值参照集（#2556 第一处，#2322 L1/K-3）：正文 037:20 未规定创新极值的参照范围，"
        "四种读法原文未定、并列登记（不写淘汰），主干 Chan.Defs.Dynamics.MakesNewExtreme 与 "
        "Chan.Defs.Dynamics.DivGeometry.passes 不改：C1 仅比较前一比较段（主干现行，相等见 "
        "Chan.Proofs.DivergenceLimitsExtremeRef.makesNewExtremeWith_earlierOnly_eq、"
        "Chan.Proofs.DivergenceLimitsExtremeRef.passesWith_earlierOnly_eq），C2 比较两比较段之间的闭跨度，"
        "C3 比较前一比较段加中枢覆盖范围，C4 自本走势起点起（参数化候选读法见 "
        "Chan.Proofs.DivergenceLimitsExtremeRef.ExtremeRefKind、"
        "Chan.Proofs.DivergenceLimitsExtremeRef.makesNewExtremeWith、"
        "Chan.Proofs.DivergenceLimitsExtremeRef.passesWith）；已证关系与性质见 "
        "Chan.Proofs.DivergenceLimitsExtremeRef.c3_imp_c1、Chan.Proofs.DivergenceLimitsExtremeRef.c2_imp_c1、"
        "Chan.Proofs.DivergenceLimitsExtremeRef.c4_imp_c2、"
        "Chan.Proofs.DivergenceLimitsExtremeRef.c2_imp_c3_of_cover_within、"
        "Chan.Proofs.DivergenceLimitsExtremeRef.c4_imp_c3_of_cover_within、"
        "Chan.Proofs.DivergenceLimitsExtremeRef.makesNewExtremeWith_mirror、"
        "Chan.Proofs.DivergenceLimitsExtremeRef.makesNewExtremeWith_causal（C3 须中枢覆盖不越过后段右端，"
        "反例见 ChanTest.Fm2556ExtremeRefWitnesses.wit_c3_noncausal_future_cover）；"
        "(c) 类读法分歧见证为 ChanTest.Closeout2322Witnesses.wit_k3_reference_set_gap（#2322 L1/K-3，"
        "区分 C1 前窗与扩至覆盖或跨度的参照集），四档两两分离与真实趋势窗分离见 "
        "ChanTest.Fm2556ExtremeRefWitnesses.wit_sep_c1_vs_c2_c3_c4、"
        "ChanTest.Fm2556ExtremeRefWitnesses.wit_sep_c2_true_c3_false、"
        "ChanTest.Fm2556ExtremeRefWitnesses.wit_sep_c3_true_c2_false、"
        "ChanTest.Fm2556ExtremeRefWitnesses.wit_sep_c123_true_c4_false 与 "
        "ChanTest.Fm2556InternalBranchWitnesses.P25.realTrendSeparation；创新极值不无条件蕴含出核，"
        "交替共端折线反例见 ChanTest.Fm2556ExtremeRefWitnesses.Poly.alternatingJoined，"
        "四档均真而收束端价仍在核内（Chan.Defs.Signal.firstExit 为假）见 "
        "ChanTest.Fm2556ExtremeRefWitnesses.wit_all_four_not_implies_firstExit_endpoint，"
        "带前提的正向出核见 Chan.Proofs.DivergenceLimitsExtremeRef.c3_implies_window_exit、"
        "Chan.Proofs.DivergenceLimitsExtremeRef.c2_implies_window_exit、"
        "Chan.Proofs.DivergenceLimitsExtremeRef.c1_implies_window_exit_of_earlier_reaches_edge 与 "
        "Chan.Proofs.DivergenceLimitsExtremeRef.window_exit_implies_firstExit_of_extreme_at_end；"
        "是否把参照集做成显式参数留给 #2296 冻结时定。"
        "（2）(a) 类同一输入声明或窗口对照见证两条（#2322 见证 W13a/W13b / U-2，属现行定义回归，"
        "不作为双稿等价证明、分离路径最短性证明或原文矛盾）：ChanTest.Closeout2322Regressions.w13 "
        "分别核验入枢窗 Chan.Defs.Dynamics.ConsolDivEntry 与再离窗 Chan.Defs.Dynamics.ConsolDivRepeat，"
        "ChanTest.Closeout2322Regressions.w13_combined 核验统一入口 Chan.Defs.Dynamics.ConsolDiv "
        "在两指名窗上均为真（两者用两个不同帧，不是同一帧两窗并存的例三）。"
    ),
    "B-17": (
        "依 #2557 与 PR #2563，补充登记四项来自 #2322 的 (a) 类同一输入声明对照见证"
        "（均属现行定义回归，不作为双稿等价证明、分离路径最短性证明或原文矛盾）："
        "ChanTest.Closeout2322Regressions.w15（#2322 见证 W15 / U-3），在跳穿核输入上对比越沿确认 "
        "Chan.Defs.Dynamics.DivConfirmed（即 Chan.Defs.Dynamics.DivCrossedCore，为真）与落核确认 "
        "Chan.Defs.Dynamics.DivTouchedCore（为假）；"
        "ChanTest.Closeout2322Witnesses.thm_returnUnderBudget_refuted_all_deadlines 与 "
        "ChanTest.Closeout2322Witnesses.thm_overshoot_satisfies_crossing（#2322 留待项 L11），"
        "在同一 ChanDyn.ThrustModel 过冲模型上对比含落核 ChanDyn.BoundedReturn 的 "
        "ChanDyn.ReturnUnderBudgetStmt（对任意自然数期限证否）与越沿返回 ChanDyn.BoundedCrossingReturn"
        "（对任意正期限成立）；"
        "ChanTest.Closeout2322Regressions.Paper.PullbackRegression.w26_incomparable_pullbacks"
        "（#2322 见证 W26 / U-7），在核 [0, 1] 上对比一致正回复 Chan.Hypotheses.PullbackHyp 与线性回复 "
        "Chan.Hypotheses.LinearPullbackHyp 的互不可比（不是同一回复函数的一致正下界与有限作用范围互斥定理）。"
    ),
    "B-18": (
        "依 #2565（#2556 结论第二处）与 #2557（PR #2563），登记 Chan.Defs.Dynamics.DivGeometry.confirmedCase? "
        "内部反转支的现状、两种候选改法与 (c) 类见证（归 #2556 结论，#2322 L2，登记为未决，不写淘汰，主干不改）："
        "现行内部反转支以末枢起点 z.start 调用 Chan.Defs.Dynamics.ConsolDiv，此时末枢作用域为单元素 [z]"
        "（Chan.Proofs.DivergenceCloseout.last_scope_is_singleton、"
        "Chan.Proofs.DivergenceLimitsInternalBranch.sameScope_zStart_is_singleton），入枢窗恒为空"
        "（Chan.Proofs.DivergenceCloseout.second_branch_entry_always_none、"
        "Chan.Proofs.DivergenceLimitsInternalBranch.consolWindowPair_zStart_entry_none），"
        "整个分支与显式只调再离窗（B5）对所有输入逐点相等"
        "（Chan.Proofs.DivergenceLimitsInternalBranch.confirmedCaseWith_zStart_eq、"
        "Chan.Proofs.DivergenceLimitsInternalBranch.confirmedCaseWith_zStart_eq_repeatOnly），"
        "仍可经再离窗返回 Chan.Defs.Dynamics.TrendEndCase.internalReversal"
        "（正例见证见 ChanTest.Closeout2322Witnesses.internal_reversal_reachable 与 "
        "ChanTest.Fm2556InternalBranchWitnesses.wit_repeat_b145_internal_b23_none）；"
        "若将起点改为走势起点（B2）或前一枢起点（B3）则对任意输入均不再返回内部反转"
        "（Chan.Proofs.DivergenceLimitsInternalBranch.confirmedCaseWith_trendSince_never_internal、"
        "Chan.Proofs.DivergenceLimitsInternalBranch.confirmedCaseWith_prevStart_never_internal）；"
        "两种未落地候选改法并列登记：其一为改用前一枢结束点 prev.stop 的 B4"
        "（Chan.Proofs.DivergenceLimitsInternalBranch.InternalScopeMode.prevStop、"
        "Chan.Proofs.DivergenceLimitsInternalBranch.confirmedCaseWith），在两枢间有连接段时打开入枢窗"
        "并单调保留现行内部反转正例（Chan.Proofs.DivergenceLimitsInternalBranch.b1_internal_implies_b4_internal、"
        "ChanTest.Fm2556InternalBranchWitnesses.wit_b4_entry_internal_b1235_none、"
        "ChanTest.Fm2556InternalBranchWitnesses.wit_b4_internal_vs_b1235_reverseThird），"
        "其二为多段连接上以整段连接作进入段的候选改法（ChanTest.Fm2556InternalBranchWitnesses.confirmedWholeEntry），"
        "在合法三段连接例上与 B4 取紧邻末段分离（ChanTest.Fm2556InternalBranchWitnesses.P25.multiConnection、"
        "ChanTest.Fm2556InternalBranchWitnesses.P25.wholeEntryInternal），且固定 B4 后同一入枢窗仍与参照集读法耦合"
        "（ChanTest.Fm2556InternalBranchWitnesses.P21.entryRefChanges）；#2479 三个见证在现行与 B4 下重跑均通过"
        "（ChanTest.Fm2556Replay2479Witnesses.replayB4），不改变二者相交且互不蕴含的结论，"
        "但不意味着所有反向三类标签在 B4 下不变；首次进入的比较是否归入内部反转、多段连接取整段还是末段、"
        "入枢比较与反向第三类事件重叠时标签归谁三个未定点原文未定，留给 #2296 冻结时定。"
    ),
    "B-19": (
        "依 #2557 与 PR #2563，补充登记三项见证（均属现行定义回归或存在见证，不作为双稿等价证明或分离路径最短性证明）："
        "（1）(a) 类同一输入声明对照见证一条：ChanTest.Closeout2322Regressions.w5（#2322 见证 W5 / U-1），"
        "在同一输入上对比无向均线力度 Chan.Proxy.maAvgForce 与带号均线力度 Chan.Proxy.maSignedAvgForce"
        "（不写成原文矛盾）；（2）(c) 类读法分歧见证两条（归 #2555 结论）："
        "ChanTest.Closeout2320Witnesses.trendFirstBuy_flip_reachable（#2320 独审对 F3 的 86 段规范塔补证，"
        "调用 Chan.Defs.Level.carryNineRule）与 ChanTest.Closeout2322Witnesses.wit_firstPoint_connector_dir_asymmetry"
        "（#2322 留待项 L6，手构深度 1 合法分解），说明深度 1 上连接段读起笔方向与读收笔方向对一类买点的影响；"
        "按 #2555 结论，连接段方向条件加在哪个对象（逐段、整窗或不设）及读哪个方向量均原文未定、并列登记，"
        "主干 Chan.Defs.Signal.firstPoint 与 Chan.Defs.Dynamics.divJudge 不改，留给 #2296 冻结时定。"
    ),
    "B-20": (
        "依 #2565（#2556 结论第三处）与 #2557（PR #2563），登记区间套两档链对照与右端点界限："
        "（1）(a) 类同一输入声明对照见证一条（#2322 见证 W17a / U-4，属现行定义回归，不作为双稿等价证明、"
        "分离路径最短性证明或原文矛盾）：ChanTest.Closeout2322Regressions.Paper.w17a_rejects_unobserved_lower_span，"
        "验证下层可观察性并在有效下层分析器上对比主链 Chan.Defs.Dynamics.NestedDivChain（为真）与严格链 "
        "Chan.Defs.Dynamics.StrictNestedDivChain（为假）；"
        "（2）区间套右端点与 (c) 类读法分歧见证（归 #2556 第三处结论，#2322 L3）：主干现行 "
        "Chan.Defs.Dynamics.NestedDivChain 与 Chan.Defs.Dynamics.StrictNestedDivChain 不要求各层右端点等于当下"
        "（h.length - 1），不单独担保当下定位（下层右端早于当下时两现行谓词仍为真的见证见 "
        "ChanTest.Closeout2322Witnesses.wit_checkedChain_early_right_end 与 "
        "ChanTest.Fm2556NestedAndLimitsWitnesses.wit_n1_true_n23_false_early_end）；顶层 "
        "Chan.Defs.Dynamics.DivSegment 成立时其右端点即当下"
        "（Chan.Proofs.DivergenceLimitsNestedRightEnd.divSegment_last_eq_now），在主干链谓词成立的前提下，"
        "末项右端等于当下、各项右端等于当下与相邻右端对齐三种钉在当下的写法已证逐点等价"
        "（Chan.Proofs.DivergenceLimitsNestedRightEnd.nested_n2_n3a_n3b_equiv、"
        "Chan.Proofs.DivergenceLimitsNestedRightEnd.strict_nested_n2_n3a_n3b_equiv），"
        "钉在当下版无条件蕴含现行版（Chan.Proofs.DivergenceLimitsNestedRightEnd.pinned_implies_unconstrained），"
        "单层链上两者一致（Chan.Proofs.DivergenceLimitsNestedRightEnd.n1_eq_pinned_of_singleton）；"
        "按 #2556 结论，原文未要求一般嵌套链右端均在当下，保留现行两个谓词不改，并列登记钉在当下候选派生谓词"
        "（Chan.Proofs.DivergenceLimitsNestedRightEnd.PinnedNestedDivChain、"
        "Chan.Proofs.DivergenceLimitsNestedRightEnd.StrictPinnedNestedDivChain），"
        "是否在 Chan/Defs 中新增派生谓词留给 #2296 冻结时定。"
    ),
    "B-21": (
        "依 #2565（#2556 结论第五处）与 #2557（PR #2563），登记小转大不接进 Chan.Defs.Signal.firstPoint "
        "的结论与 (c) 类见证（#2322 见证 W18a、W18b）："
        "（1）ChanTest.Closeout2322Regressions.Paper.w18a_requires_sublevel_third_sell 与 "
        "ChanTest.Closeout2322Regressions.Paper.w18a_literal 核验 Chan.Defs.Dynamics.SmallDivTriggersBigTurn "
        "对大级别原趋势与最后次级中枢反向三类点的要求，ChanTest.Closeout2322Regressions.Paper.w18b 核验无本级背驰时 "
        "Chan.Defs.Dynamics.TurnWithoutSameLevelDiv 可成立；"
        "（2）依正文 053:28 末句「没有该级别的第一类买卖点」与 044:24、044:26、044:30（小转大只有必要条件没有充分条件），"
        "将 Chan.Defs.Dynamics.SmallDivTriggersBigTurn 或 Chan.Defs.Dynamics.TurnWithoutSameLevelDiv "
        "以布尔或接进 Chan.Defs.Signal.firstPoint 会在无本级背驰的小转大上判真且在同一当下前缀上随后缀不同而翻转"
        "（见 Chan.Proofs.DivergenceLimitsSmallToBig.firstPointWith_unwired_eq、"
        "Chan.Proofs.DivergenceLimitsSmallToBig.s1_with_divJudge_causal、"
        "ChanTest.Fm2556SmallToBigWitnesses.wit_s1_vs_s2_and_noncausal 与对齐同一当下帧后的 "
        "ChanTest.Fm2556SmallToBigWitnesses.sameFrameRetrospective），故小转大不接进 "
        "Chan.Defs.Signal.firstPoint，维持现行；正文 053:28、072:42 支持无本级一类点时仍可有本级二类机会，"
        "而现行 Chan.Defs.Signal.secondStrength? 以 Chan.Defs.Signal.firstPoint 为前置，二类点入口留给 #2296 冻结时定。"
    ),
    "B-24": (
        "依 #2565（#2556 结论第四处）与 #2557（PR #2563），登记有界终结三种规格并列、(c) 类见证（#2322 L4）"
        "与活性封顶命题状态：（1）Chan.Defs.Limits.BoundedTerminationSpec 的界量的是同一价格路径新增的底层样本数，"
        "跨层常数界 T1（主干现行，相等见 Chan.Proofs.DivergenceLimitsBoundedTerm.t1_eq_main）、"
        "按层给界 T2（Chan.Proofs.DivergenceLimitsBoundedTerm.BoundedTerminationPerLayer）与指定层陈述 T3"
        "（Chan.Proofs.DivergenceLimitsBoundedTerm.BoundedTerminationAtDepth）三种规格原文未定、并列登记"
        "（不写淘汰），主干现行定义不改；三者关系已证（Chan.Proofs.DivergenceLimitsBoundedTerm.t1_implies_t2、"
        "Chan.Proofs.DivergenceLimitsBoundedTerm.t2_iff_forall_t3、"
        "Chan.Proofs.DivergenceLimitsBoundedTerm.t1_iff_forall_t3_const、"
        "Chan.Proofs.DivergenceLimitsBoundedTerm.t1_t2_t3_equiv_on_single_depth、"
        "Chan.Proofs.DivergenceLimitsBoundedTerm.t2_implies_t1_of_bounded_depth），且两方向读数器并存："
        "#2322 L4 的 (c) 类见证 ChanTest.Closeout2322Regressions.Paper.per_layer 与 "
        "ChanTest.Closeout2322Regressions.Paper.no_uniform（按层线性界 k + 1 成立而任意常数界 T1 不成立）"
        "以及几何按层界见证 ChanTest.Fm2556NestedAndLimitsWitnesses.wit_geometric_t2_true_t1_false "
        "表明有的读数器不满足统一时限，反之 ChanTest.Fm2556NestedAndLimitsWitnesses.unboundedDepthUniform "
        "表明无界活跃层深亦可满足统一界为 1 的 T1；"
        "（2）关于「指定层有界活性加九段升级封顶推出有界终结」，原命题未证（单层 Chan.Hypotheses.LivenessHyp "
        "对应 T3 而不能单独推出 T2，见证见 ChanTest.Fm2556NestedAndLimitsWitnesses.wit_single_layer_liveness_t3_true_t2_false），"
        "已证的是补了两个桥接前提的版本（段表随前缀成员保留 Chan.Proofs.DivergenceLimitsBoundedTerm.StepsMonotone "
        "与段数足够即产生同一对象完成或升级的 Chan.Proofs.DivergenceLimitsBoundedTerm.CarryCapBridge，"
        "后者已将关键一步放进假设，见 Chan.Proofs.DivergenceLimitsBoundedTerm.t3_of_liveness_and_cap_bridge、"
        "Chan.Proofs.DivergenceLimitsBoundedTerm.t2_of_all_layer_liveness_and_cap_bridge）；"
        "冻结时在 Chan/Defs 中是仅保留 T1 并由 pending 限定层深还是同步暴露 T2、T3，留给 #2296 冻结时定。"
    ),
}

HIST_REV_TAGS = {
    "B-1": "#2323，#2296、#2557 修订",
    "B-6": "#2323，#2296、#2557 修订",
    "B-7": "#2323，#2559、#2558、#2560、#2557 修订",
    "B-11": "#2323，#2296、#2557 修订",
    "B-12": "#2323，#2557 修订",
    "B-13": "#2323，#2557 修订",
    "B-15": "#2323，#2296、#2565、#2557 修订",
    "B-17": "#2323，#2296、#2557 修订",
    "B-18": "#2323，#2296、#2565、#2557 修订",
    "B-19": "#2323，#2557 修订",
    "B-20": "#2323，#2565、#2557 修订",
    "B-21": "#2323，#2296、#2565、#2557 修订",
    "B-24": "#2323，#2296、#2565、#2557 修订",
}

# Sanity check no em-dash / en-dash / double-hyphen / unescaped quotes in APPEND_TEXT
for k, v in APPEND_TEXT.items():
    for bad in ("—", "–", "--", '"'):
        assert bad not in v, f"Disallowed token {bad!r} in {k}"

# 1. Update formalization.yaml preserving exact formatting
yaml_lines = YAML_PATH.read_text(encoding="utf-8").splitlines(keepends=True)
cur_id = None
updated_yaml = set()
new_yaml_lines = []
for line in yaml_lines:
    m = re.match(r'^- id:\s*"?(B-\d+)"?', line)
    if m:
        cur_id = m.group(1)
    if cur_id in APPEND_TEXT and line.startswith('  history_revision: "') and line.rstrip("\r\n").endswith('"'):
        eol = "\n" if line.endswith("\n") else ""
        body = line.rstrip("\r\n")[:-1]  # strip trailing quote
        new_line = f"{body}{APPEND_TEXT[cur_id]}\"{eol}"
        new_yaml_lines.append(new_line)
        updated_yaml.add(cur_id)
    else:
        new_yaml_lines.append(line)

assert updated_yaml == set(APPEND_TEXT), f"YAML mismatch: {set(APPEND_TEXT) - updated_yaml}"
YAML_PATH.write_text("".join(new_yaml_lines), encoding="utf-8")

# 2. Update HISTORY.md
hist_lines = HIST_PATH.read_text(encoding="utf-8").splitlines(keepends=True)
updated_hist = set()
new_hist_lines = []
for line in hist_lines:
    m = re.match(r'^- \*\*(B-\d+)\*\*（([^）]*)）：(.*)$', line.rstrip("\r\n"))
    if m and m.group(1) in APPEND_TEXT:
        bid = m.group(1)
        old_body = m.group(3)
        eol = "\n" if line.endswith("\n") else ""
        new_line = f"- **{bid}**（{HIST_REV_TAGS[bid]}）：{old_body}{APPEND_TEXT[bid]}{eol}"
        new_hist_lines.append(new_line)
        updated_hist.add(bid)
    else:
        new_hist_lines.append(line)

assert updated_hist == set(APPEND_TEXT), f"HIST mismatch: {set(APPEND_TEXT) - updated_hist}"
HIST_PATH.write_text("".join(new_hist_lines), encoding="utf-8")

# 3. Verify YAML parses and 35 history_revision match HISTORY.md
items = yaml.safe_load(YAML_PATH.read_text(encoding="utf-8"))
assert len(items) == 46
def norm(s):
    return s.replace("`", "").replace("**", "").strip()

hist_map = {}
for line in HIST_PATH.read_text(encoding="utf-8").splitlines():
    m = re.match(r'^- \*\*(B-\d+)\*\*（[^）]*）：(.*)$', line)
    if m:
        hist_map[m.group(1)] = m.group(2)

yaml_hr = {it["id"]: it["history_revision"] for it in items if it.get("history_revision") is not None}
assert set(yaml_hr) == set(hist_map) and len(yaml_hr) == 35
for k in sorted(yaml_hr, key=lambda x: int(x.split("-")[1])):
    assert norm(yaml_hr[k]) == norm(hist_map[k]), f"Mismatch on {k}"

print(f"OK: updated {len(updated_yaml)} entries, verified all {len(yaml_hr)}/35 history_revision rows match HISTORY.md.")
