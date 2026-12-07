#!/usr/bin/env python3
"""Update formalization.yaml and HISTORY.md in exact sync for #2570 (part 2) and #2558 (B-7 closeout)."""
import json
import pathlib
import re
import yaml

ROOT = pathlib.Path("/Volumes/AgentStorage/fm/work/fm-pre-decl-ledger-b/repo/formal_math")
YAML_PATH = ROOT / "formalization.yaml"
HIST_PATH = ROOT / "HISTORY.md"

B7_OLD_SENTENCE = (
    "本次只登记这两条字面命题。两条否定已在仓外验证，待独立的 audit PR 入库；"
    "B-7 整组仍以笔规则分离为目标，实际审核状态保持为空。"
)

B7_NEW_SENTENCE = (
    "两条字面命题的否定定理已由 PR #2573（合入提交 b29b1f92c761b6b19f1f810e37f245396ed0459d，"
    "模块 Chan.Audit.Math.MainlinePenRefutations）入主干："
    "Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral（经 W7c，两条分解首端不同）与 "
    "Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral_by_f6（经 F6，两条分解同首端）"
    "均证得 ¬ Chan.Audit.Literal.b7_penDecompUniqueLiteral，"
    "Chan.Audit.Math.MainlinePenRefutations.refute_b7_penOnlineStateAlwaysSomeLiteral"
    "（经 W8a；同一规则与破平策略下返回 some 的正向对照见证为 "
    "Chan.Audit.Math.MainlinePenRefutations.exW8c_penOnlineState_some）"
    "证得 ¬ Chan.Audit.Literal.b7_penOnlineStateAlwaysSomeLiteral；"
    "否定的是相对主干 Chan.Defs.Base.ValidPenDecomp 与 Chan.Defs.Base.penOnlineState 的字面读法（不否定原文），"
    "其中不唯一性否定与 #2560 带前提的唯一性（无包含且相邻局部分型均能成笔）不矛盾；"
    "B-7 整组仍以笔规则分离为目标，实际审核状态保持为空。"
)

APPEND_TEXT = {
    "B-1": (
        "依 #2555 结论与 #2570（PR #2576，合入提交 9e658f8ed2a578e534bd7bb80ae3526a41069411），"
        "补记四条与方向读取器无关的一类买卖点恒假定理，以及同级别起收恒等与四段前导折线定理"
        "（均在 Chan.Proofs.DirectionReadersReachability）："
        "（1）对任意宇宙 Type u 的线性序价格、任意子规则、任意离开与连接读取器、任意持证分解"
        "（Chan.Defs.Signal.Decomposition，不限从塔取出，也不限规范塔）、任意力度判定、买卖侧与切点，"
        "在深度 1 下，Chan.Proofs.DirectionReadersReachability.sameLevel0_firstPoint_false"
        "（规则为 Chan.Defs.Level.sameLevelRule 0 配任意子规则，该层 rank 恒为 none，无完成块）、"
        "Chan.Proofs.DirectionReadersReachability.sameLevelSearchLead0_firstPoint_false"
        "（规则为 Chan.Defs.Level.sameLevelSearchLeadRule 0 配任意子规则，该层 rank 恒为 none，无完成块）与 "
        "Chan.Proofs.DirectionReadersReachability.sameLevelSearchLead1_firstPoint_false"
        "（规则为 Chan.Defs.Level.sameLevelSearchLeadRule 1 配任意子规则，每个合法完成块止于最早种子 s 处的 s + 3，"
        "最多含一个中枢）均证得 Chan.Proofs.DirectionReadersDefs.firstPointWith 恒为 false；"
        "（2）对宇宙 Type（Type 0）中的线性序价格、任意深度、任意离开与连接读取器、任意持证分解"
        "（不限从塔取出，也不限规范塔）、任意力度判定、买卖侧与切点，当规则为 Chan.Defs.Level.noCapRule 时，"
        "Chan.Proofs.DirectionReadersReachability.noCap_firstPoint_false 证得 "
        "Chan.Proofs.DirectionReadersDefs.firstPointWith 恒为 false"
        "（零枢分类为 none，单枢为 some Chan.Defs.Level.TrendKind.consolidation，"
        "至少两枢时完成块内首对中枢的教义外缘 Chan.Defs.Center.zZone 不严格分离而使 "
        "Chan.Defs.Level.classifyTrend 返回 none，不陈述任意非首中枢外缘相交）；"
        "上述四条结合 Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq"
        "（取主干读取器组合为充分条件，不主张唯一性）均推出主干 Chan.Defs.Signal.firstPoint 在各自范围内恒为 false，"
        "其对规则选型的含义留给 #2296 冻结时考量；"
        "（3）Chan.Proofs.DirectionReadersReachability.sameLevel0_open_eq_close 证得对任意宇宙 Type u 的线性序价格、"
        "任意子规则、任意合法塔（Chan.Defs.Level.ValidDecomp 为 true，规则为 Chan.Defs.Level.sameLevelRule 0 配该子规则，"
        "方向策略 Chan.Defs.Level.CoarseDirPolicy.firstSegment）经 Chan.Defs.Signal.Decomposition.ofTowerStage? "
        "在深度 1 提取的分解，每一有效段上 Chan.Proofs.DirectionReadersDefs.readOpen 与 "
        "Chan.Proofs.DirectionReadersDefs.readClose 相等；"
        "（4）与 #2487 相关，Chan.Proofs.DirectionReadersReachability.searchLead_zigzag_len4_price_eq_close "
        "证得对任意宇宙 Type u 的线性序价格与共端折线 Chan.Defs.Alt.Zigzag，在起点后至少余 4 段、"
        "前三段不成核（Chan.Defs.Center.CanSeedCenter 为 false）、各段端价等于折线端点且包络严格非退化的前提下，"
        "经 Chan.Defs.Level.BlockRule.coarsen 按 Chan.Defs.Level.CoarseDirPolicy.firstSegment 得到的 4 段前导粗化段，"
        "其净价方向 Chan.Defs.Alt.Seg.priceDir? 等于这四个输入段中末段的方向且等于其起笔方向 "
        "Chan.Defs.Alt.Seg.dir 的反向。"
    ),
    "B-4": (
        "依 #2555 结论与 #2570（PR #2576，合入提交 9e658f8ed2a578e534bd7bb80ae3526a41069411），"
        "补记 F2 约定、衔接交替律与奇偶充要已证状态（回应 #2320 裁定一第 1.6 节）及方向读取结构定理："
        "（1）F2 约定：Chan.Defs.Signal.Decomposition.closingDir? 仅在深度 0 时由 "
        "Chan.Defs.Signal.Decomposition.closingAtBase 强制等于起笔方向"
        "（见 Chan.Proofs.DirectionReadersStructure.depth0_close_eq_open），深度至少为 1 时直接构造可以任填"
        "（如 Chan.Proofs.RealEndpoints.frame_iff 反向构造与 ChanTest 若干辅助构造在任意深度将收笔填成起笔，"
        "相关定理未声称高层收笔与塔一致，不能用来认证高层信号用了塔的真实收笔）；"
        "经 Chan.Defs.Signal.Decomposition.ofTowerStage? 从 Chan.Defs.Level.LevelTower 提取的分解，"
        "其收笔由塔决定（见 Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq）。"
        "结构体不改，此后凡声称塔上性质的新定理须在前提中带上 Chan.Defs.Signal.Decomposition.ofTowerStage? "
        "提取等式或所需衔接条件（注意衔接条件本身不约束没有后继的末段）；若日后将收笔下沉为段字段，"
        "粗化必须递归传递块内末子段的收笔而非末子段的起笔（在规范塔 "
        "ChanTest.Fm2555OscReachabilityWitnesses.tCN_sd_may_t 第二层两者不同的见证见 "
        "ChanTest.Fm2555MatrixAndExtraWitnesses.extra_f2Deep）；是否收紧该字段留给 #2296 冻结时定。"
        "（2）回应 #2320 裁定一第 1.6 节两条待证定理：其一，底层方向交替且经 Chan.Defs.Level.BlockRule.coarsen "
        "按 Chan.Defs.Level.CoarseDirPolicy.firstSegment 生成切行时，粗段严格交替当且仅当每个非末块长为奇数，"
        "已由 ChanTest.Fm10bParity.O1 证出；其二，衔接交替律与起收奇偶充要已对任意宇宙 Type u 的线性序价格、"
        "任意块规则、任意交替基底与任意采用 Chan.Defs.Level.CoarseDirPolicy.firstSegment 的 "
        "Chan.Defs.Level.LevelTower（不要求规范塔，也不要求价格共端）在正深度经 "
        "Chan.Defs.Signal.Decomposition.ofTowerStage? 成功提取的分解证出："
        "Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd 证得对每一有效段，"
        "起笔方向 Chan.Proofs.DirectionReadersDefs.readOpen 等于收笔方向 "
        "Chan.Proofs.DirectionReadersDefs.readClose 当且仅当对应切点行相邻两切点之差为奇数"
        "（奇数块上净价格方向仍可与起收不同，规范塔深度 1 分解见证见 "
        "ChanTest.Fm2555StructureWitnesses.odd3_zigzag_flat_price_ne_open 与 "
        "ChanTest.Fm2555StructureWitnesses.odd5_zigzag_lead_price_opp_open；"
        "另加净价与起笔同向前提则七个单段读取器相等，见 "
        "Chan.Proofs.DirectionReadersStructure.tower_all_seven_agree_on_odd_aligned），"
        "Chan.Proofs.DirectionReadersStructure.tower_seam_alternates 证得任意相邻两个有效上层段满足前段收笔等于后段起笔的反向，"
        "与块长奇偶无关。"
        "（3）其余方向读取一般性结构定理（均在 Chan.Proofs.DirectionReadersStructure）："
        "深度 0 一致定理 Chan.Proofs.DirectionReadersStructure.depth0_openClose_eq_open 与 "
        "Chan.Proofs.DirectionReadersStructure.depth0_all_seven_agree_of_aligned"
        "（深度 0 平端净价反例见 ChanTest.Fm2555StructureWitnesses.depth0_flat_price_ne_open）；"
        "七读取器逐对一致域表 Chan.Proofs.DirectionReadersStructure.agreement_exactRow；"
        "成对镜像分解 Chan.Proofs.DirectionReadersStructure.IsDualDecomp 下七个单段读取器的镜像等变"
        "（Chan.Proofs.DirectionReadersStructure.readOpen_mirror、"
        "Chan.Proofs.DirectionReadersStructure.readClose_mirror、"
        "Chan.Proofs.DirectionReadersStructure.readPrice_mirror、"
        "Chan.Proofs.DirectionReadersStructure.readOpenClose_mirror、"
        "Chan.Proofs.DirectionReadersStructure.readOpenPrice_mirror、"
        "Chan.Proofs.DirectionReadersStructure.readClosePrice_mirror、"
        "Chan.Proofs.DirectionReadersStructure.readAllThree_mirror；"
        "平端偏多约定破坏镜像的反例见 ChanTest.Fm2555StructureWitnesses.readPriceBiasUp_not_mirrorEquiv，"
        "被排除的是平端偏多约定而非 C1 至 C9）；"
        "以及深度 1 且首行相邻切点间距至少为 3（Chan.Proofs.DirectionReadersStructure.RowMin）下的四个底层段数下界"
        "（Chan.Proofs.DirectionReadersStructure.min_base_len_block_three、"
        "Chan.Proofs.DirectionReadersStructure.min_base_len_open_ne_close_block、"
        "Chan.Proofs.DirectionReadersStructure.min_base_len_oscillation_nine、"
        "Chan.Proofs.DirectionReadersStructure.min_base_len_oscillation_open_ne_close；"
        "4 段块见证见 ChanTest.Fm2555StructureWitnesses.shortest4_all_three_distinct 与 "
        "ChanTest.Fm2555StructureWitnesses.shortest4_open_eq_price_ne_close）。"
    ),
    "B-13": (
        "依 #2555 结论与 #2570（PR #2576，合入提交 9e658f8ed2a578e534bd7bb80ae3526a41069411），"
        "补记触边段与确认版后继段的并列读法、耦合定理与逐规则可达性见证"
        "（主干 Chan.Defs.Signal.oscillationPoint、Chan.Defs.Signal.isConfirmedOscillationBuy、"
        "Chan.Defs.Signal.isConfirmedOscillationSell 均不改；C1 至 C7 原文未定，并列登记）："
        "（1）未落地参数化定义与主干充分相等定理（在 Chan.Proofs.DirectionReadersDefs）："
        "单段读取器 C1 至 C7 为 Chan.Proofs.DirectionReadersDefs.readOpen、"
        "Chan.Proofs.DirectionReadersDefs.readClose、Chan.Proofs.DirectionReadersDefs.readPrice、"
        "Chan.Proofs.DirectionReadersDefs.readOpenClose、Chan.Proofs.DirectionReadersDefs.readOpenPrice、"
        "Chan.Proofs.DirectionReadersDefs.readClosePrice、Chan.Proofs.DirectionReadersDefs.readAllThree；"
        "参数化在线与确认谓词为 Chan.Proofs.DirectionReadersDefs.oscillationPointWith、"
        "Chan.Proofs.DirectionReadersDefs.confirmedOscBuyWith、"
        "Chan.Proofs.DirectionReadersDefs.confirmedOscSellWith，"
        "取 Chan.Proofs.DirectionReadersDefs.readOpen 或 "
        "(Chan.Proofs.DirectionReadersDefs.readOpen, Chan.Proofs.DirectionReadersDefs.readOpen) 时与主干逐点相等"
        "（Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq、"
        "Chan.Proofs.DirectionReadersDefs.confirmedOscBuyWith_main_eq、"
        "Chan.Proofs.DirectionReadersDefs.confirmedOscSellWith_main_eq，给出充分条件，不主张唯一性）；"
        "镜像等变见 Chan.Proofs.DirectionReadersStructure.oscillationPointWith_mirror"
        "（以读取器镜像等变 Chan.Proofs.DirectionReadersStructure.ReaderMirrorEquiv 为充分假设）；"
        "相位与买卖侧互斥见 Chan.Proofs.DirectionReadersCoupling.firstPoint_oscillation_disjoint 与 "
        "Chan.Proofs.DirectionReadersCoupling.oscillation_buy_sell_disjoint；"
        "（2）塔接缝耦合（在正深度经 Chan.Defs.Signal.Decomposition.ofTowerStage? 由采用 "
        "Chan.Defs.Level.CoarseDirPolicy.firstSegment 的 Chan.Defs.Level.LevelTower 取出的分解且存在后继段时）："
        "由 Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd、"
        "Chan.Proofs.DirectionReadersCoupling.tower_even_next_open_eq 与 "
        "Chan.Proofs.DirectionReadersCoupling.oscillation_open_blocks_confirmation_on_even，"
        "触边块为偶数长（起收不同）且在线起笔震荡点为真时，即时后继段起笔方向门必为假，故这一次现行确认版必为假"
        "（18 段规范塔深度 1 分解见证见 ChanTest.Fm2555CouplingWitnesses.osc_open_blocks_confirmed_witness）；"
        "该矛盾可从两头消除而原文未定：仅将确认版后继读法改为收笔或净价可在 23 段规范塔深度 1 分解上恢复确认"
        "（ChanTest.Fm2555CouplingWitnesses.osc_next_restore_23segs），反过来触边段改读收笔且存在后继段时，"
        "后继起笔方向门自动为真而不再独立筛选"
        "（Chan.Proofs.DirectionReadersCoupling.oscillation_close_guarantees_confirmation）；"
        "（3）主干五族块规则在规范塔深度 1 分解上的逐规则翻转见证与回归："
        "ChanTest.Fm2555OscReachabilityWitnesses.sameLevel0_osc_flat_9segs"
        "（Chan.Defs.Level.sameLevelRule 0 配 Chan.Defs.Level.noCapRule 的 9 段平端折线，"
        "起收相等而与净价翻转，配对 9 段下界）、"
        "ChanTest.Fm2555OscReachabilityWitnesses.noCap_osc_13segs"
        "（Chan.Defs.Level.noCapRule 的 13 段折线）、"
        "ChanTest.Fm2555OscReachabilityWitnesses.sameLevelSearchLead0_osc_10segs"
        "（Chan.Defs.Level.sameLevelSearchLeadRule 0 配 Chan.Defs.Level.noCapRule 的 10 段折线，配对 10 段下界）、"
        "ChanTest.Fm2555OscReachabilityWitnesses.carryNine_all8_and_cleanSplit_osc_reachable"
        "（Chan.Defs.Level.carryNineRule 全部八组参数与 Chan.Defs.Level.cleanSplitRule 逐组见证）、"
        "ChanTest.Fm2555OscReachabilityWitnesses.sameLevelSearchLead1_delegate_osc_11segs"
        "（Chan.Defs.Level.sameLevelSearchLeadRule 1 取具体子规则 Chan.Defs.Level.carryNineRule "
        "Chan.Defs.Level.CarryNineParams.default 的 11 段见证）、"
        "3x3 布尔矩阵 ChanTest.Fm2555MatrixAndExtraWitnesses.probe_osc_grids，"
        "以及数字化回归 ChanTest.Fm2555CasesWitnesses.case054_d0_all_agree 与 "
        "ChanTest.Fm2555CasesWitnesses.case054_d1_all_agree"
        "（数字是构造选择，不是原文实例的复算，反侧全假核验见 "
        "ChanTest.Fm2555MatrixAndExtraWitnesses.extra_negativeCases）；"
        "在线版触边段读法、确认版后继段读法及是否接受偶数块上确认版不可用三个未定点留给 #2296 冻结时定。"
    ),
    "B-19": (
        "依 #2555 结论与 #2570（PR #2576，合入提交 9e658f8ed2a578e534bd7bb80ae3526a41069411），"
        "补记离开段既有裁定与连接段 C1 至 C9 并列读法的定理与见证"
        "（主干 Chan.Defs.Signal.firstPoint 与 Chan.Defs.Dynamics.divJudge 均不改）："
        "（1）离开段保留收笔方向 Chan.Defs.Signal.Decomposition.closingDir?，系 #2320 裁定四既有裁定，#2555 未重开；"
        "正深度经 Chan.Defs.Signal.Decomposition.ofTowerStage? 由采用 "
        "Chan.Defs.Level.CoarseDirPolicy.firstSegment 的 Chan.Defs.Level.LevelTower 取出的分解在存在后继段时，"
        "离开段改读起笔在偶数块上会阻塞后继反弹段起笔方向门"
        "（Chan.Proofs.DirectionReadersCoupling.firstPoint_leave_open_blocks_rebound_on_even），"
        "按现行读收笔则保证后继反弹段起笔方向门为真"
        "（Chan.Proofs.DirectionReadersCoupling.firstPoint_leave_close_guarantees_rebound，"
        "不保证整套 Chan.Defs.Signal.secondStrength? 成立）；56 段函数输入极性错配见证见 "
        "ChanTest.Fm2555CouplingWitnesses.leave_open_vs_divJudge_polarity_witness"
        "（其价格表与粗段端价并非同一历史，核验见 ChanTest.Fm2555MatrixAndExtraWitnesses.extra_independentHistory）；"
        "（2）连接段现状为 Chan.Defs.Signal.firstPoint 逐段读起笔方向 Chan.Defs.Alt.Seg.dir、"
        "而 Chan.Defs.Dynamics.divJudge 比较两枢之间整段连接窗且与传入段下标无关"
        "（规格见 Chan.Defs.Dynamics.DivJudgeIndepOfIndex）；未落地参数化候选包含逐段 C1 至 C7"
        "（Chan.Proofs.DirectionReadersDefs.firstPointWith）、不设连接段方向门的 C8"
        "（Chan.Proofs.DirectionReadersDefs.firstPointNoConnDir、Chan.Proofs.DirectionReadersDefs.firstPoint_noConnDir）"
        "与整段连接窗净方向门 C9（Chan.Proofs.DirectionReadersDefs.net、Chan.Proofs.DirectionReadersDefs.c9），"
        "原文未定、并列登记；取 (Chan.Proofs.DirectionReadersDefs.readClose, Chan.Proofs.DirectionReadersDefs.readOpen) 时 "
        "Chan.Proofs.DirectionReadersDefs.firstPointWith 与主干 Chan.Defs.Signal.firstPoint 逐点相等"
        "（Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq，给出充分条件，不主张唯一性）；"
        "对宇宙 Type（Type 0）中的线性序价格，C9 蕴含 C8（Chan.Proofs.DirectionReadersDefs.c9_implies_c8），"
        "在各完成块末双枢满足整窗净方向与离开收笔一致时二者同真值（Chan.Proofs.DirectionReadersDefs.c9_eq_c8）；"
        "镜像等变见 Chan.Proofs.DirectionReadersStructure.firstPointWith_mirror、"
        "Chan.Proofs.DirectionReadersStructure.firstPointNoConnDir_mirror"
        "（均以读取器镜像等变 Chan.Proofs.DirectionReadersStructure.ReaderMirrorEquiv 为充分假设）与 "
        "Chan.Proofs.DirectionReadersStructure.c9_mirror（固定读法，无读取器等变前提）；"
        "一买一卖互斥见 Chan.Proofs.DirectionReadersCoupling.firstPoint_buy_sell_disjoint；"
        "（3）规范塔深度 1 分解上的逐规则翻转与真实力度见证（塔本身可含两行）："
        "恒真力度下覆盖 Chan.Defs.Level.cleanSplitRule 与 Chan.Defs.Level.carryNineRule 全部八组参数，见 "
        "ChanTest.Fm2555TrendReachabilityWitnesses.carryNine_default_and_cleanSplit_firstPoint_33segs"
        "（33 段，第 1、2 组与 Chan.Defs.Level.cleanSplitRule）、"
        "ChanTest.Fm2555TrendReachabilityWitnesses.carryNine_requireEntry_all4_firstPoint_41segs"
        "（41 段，第 3 至 6 组）、"
        "ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_t_firstPoint_37segs 与 "
        "ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_f_firstPoint_37segs"
        "（37 段含退化跳空例，第 7、8 组，兼分离 C8 为真而 C9 为假）、"
        "ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_t_joined_79segs 与 "
        "ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_f_joined_79segs"
        "（79 段非退化共端折线，第 7、8 组，历史核验见 "
        "ChanTest.Fm2555TrendReachabilityWitnesses.seeded_joined_79segs_history）、"
        "49 段反向分歧见证 ChanTest.Fm2555CouplingWitnesses.conn_open_price_vs_close_witness 以及 "
        "C1 至 C9 真值向量核对 ChanTest.Fm2555MatrixAndExtraWitnesses.probe_conn_twoWindows；"
        "同一历史绑定 Chan.Defs.Dynamics.DivFrame 并接主干真实 Chan.Defs.Dynamics.divJudge 的见证见 "
        "ChanTest.Fm2555BridgeFramesWitnesses.P33.verified_t"
        "（33 段默认档：起笔为假，收笔、净价、C8 与 C9 为真）、"
        "ChanTest.Fm2555BridgeFramesWitnesses.P49.verified_t"
        "（49 段默认档：起笔、净价、C8 与 C9 为真，收笔为假）以及 "
        "ChanTest.Fm2555JoinedFrameWitnesses.verified_t 与 ChanTest.Fm2555JoinedFrameWitnesses.verified_f"
        "（79 段第 7、8 组：起笔、净价、C8 与 C9 为真，收笔为假）；"
        "数字化回归 ChanTest.Fm2555CasesWitnesses.case033_d1_all_agree 的数字为构造选择、非原文实例复算，"
        "所用塔 ChanTest.Fm2555CasesWitnesses.tower033_cn 合法但非规范"
        "（核验见 ChanTest.Fm2555MatrixAndExtraWitnesses.extra_negativeCases）；"
        "另四条与读取器无关的一类买卖点恒假定理（三条深度 1 与 Chan.Defs.Level.noCapRule 任意深度）见 B-1；"
        "连接段方向条件加在逐段、整窗还是不设以及读何种方向量两个未定点留给 #2296 冻结时定。"
    ),
}

HEADER_TAG_ADD = {
    "B-1": "#2570",
    "B-4": "#2570",
    "B-13": "#2570",
    "B-19": "#2570",
}

def yaml_quote(s: str) -> str:
    return json.dumps(s, ensure_ascii=False)

# 1. Update formalization.yaml line-by-line preserving all formatting
yaml_lines = YAML_PATH.read_text(encoding="utf-8").splitlines(keepends=True)
cur_id = None
updated_yaml_ids = []
new_yaml_lines = []
for line in yaml_lines:
    m_id = re.match(r'^- id:\s*"([^"]+)"\s*$', line.strip())
    if m_id:
        cur_id = m_id.group(1)
    if line.startswith("  history_revision: ") and cur_id in (set(APPEND_TEXT) | {"B-7"}):
        old_val = yaml.safe_load(line.split("history_revision: ", 1)[1])
        assert isinstance(old_val, str), f"Expected str for {cur_id}"
        if cur_id == "B-7":
            assert B7_OLD_SENTENCE in old_val, "B-7 old sentence not found in YAML!"
            assert old_val.count(B7_OLD_SENTENCE) == 1
            new_val = old_val.replace(B7_OLD_SENTENCE, B7_NEW_SENTENCE, 1)
        else:
            new_val = old_val + APPEND_TEXT[cur_id]
        nl = "\n" if line.endswith("\n") else ""
        new_yaml_lines.append(f"  history_revision: {yaml_quote(new_val)}{nl}")
        updated_yaml_ids.append(cur_id)
    else:
        new_yaml_lines.append(line)

assert sorted(updated_yaml_ids) == ["B-1", "B-13", "B-19", "B-4", "B-7"], f"Unexpected updated YAML ids: {updated_yaml_ids}"
YAML_PATH.write_text("".join(new_yaml_lines), encoding="utf-8")

# 2. Update HISTORY.md line-by-line
hist_lines = HIST_PATH.read_text(encoding="utf-8").splitlines(keepends=True)
updated_hist_ids = []
new_hist_lines = []
for line in hist_lines:
    m = re.match(r'^(- \*\*(B-\d+)\*\*（)([^）]*)(）：)(.*)$', line.rstrip("\n"))
    if m and m.group(2) in (set(APPEND_TEXT) | {"B-7"}):
        prefix, bid, meta, sep, body = m.groups()
        nl = "\n" if line.endswith("\n") else ""
        if bid in HEADER_TAG_ADD:
            tag = HEADER_TAG_ADD[bid]
            if tag not in meta:
                if meta.endswith(" 修订"):
                    meta = meta[:-3] + f"、{tag} 修订"
                else:
                    meta = meta + f"，{tag} 修订"
        if bid == "B-7":
            assert B7_OLD_SENTENCE in body, "B-7 old sentence not found in HISTORY.md!"
            assert body.count(B7_OLD_SENTENCE) == 1
            body = body.replace(B7_OLD_SENTENCE, B7_NEW_SENTENCE, 1)
        else:
            body = body + APPEND_TEXT[bid]
        new_hist_lines.append(f"{prefix}{meta}{sep}{body}{nl}")
        updated_hist_ids.append(bid)
    else:
        new_hist_lines.append(line)

assert sorted(updated_hist_ids) == ["B-1", "B-13", "B-19", "B-4", "B-7"], f"Unexpected updated HISTORY ids: {updated_hist_ids}"
HIST_PATH.write_text("".join(new_hist_lines), encoding="utf-8")
print("Successfully updated formalization.yaml and HISTORY.md for:", updated_yaml_ids)
