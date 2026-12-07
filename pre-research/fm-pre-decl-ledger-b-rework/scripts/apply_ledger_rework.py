#!/usr/bin/env python3
"""Update B-1, B-4, B-13, B-19 history_revision sentences in formalization.yaml and HISTORY.md."""
from pathlib import Path
import subprocess

REPO = Path("/Volumes/AgentStorage/fm/work/fm-pre-decl-ledger-b-rework/checkout")
YAML_PATH = REPO / "formal_math/formalization.yaml"
HIST_PATH = REPO / "formal_math/HISTORY.md"

NEW_APPENDS = {
    "B-1": (
        "依 #2555 结论与 #2570（PR #2576，合入提交 9e658f8ed2a578e534bd7bb80ae3526a41069411），"
        "补记四条与方向读取器无关的一类买卖点恒假定理，以及同级别起收恒等与四段前导折线定理（均在 Chan.Proofs.DirectionReadersReachability）："
        "（1）对任意宇宙 Type u 的线性序价格、任意子规则、任意离开与连接读取器、任意持证分解（Chan.Defs.Signal.Decomposition，不限从塔取出，也不限规范塔）、"
        "任意力度判定、买卖侧与切点，在深度 1 下，Chan.Proofs.DirectionReadersReachability.sameLevel0_firstPoint_false"
        "（规则为 Chan.Defs.Level.sameLevelRule 0 配任意子规则，该层 rank 恒为 none，无完成块）、"
        "Chan.Proofs.DirectionReadersReachability.sameLevelSearchLead0_firstPoint_false"
        "（规则为 Chan.Defs.Level.sameLevelSearchLeadRule 0 配任意子规则，该层 rank 恒为 none，无完成块）与 "
        "Chan.Proofs.DirectionReadersReachability.sameLevelSearchLead1_firstPoint_false"
        "（规则为 Chan.Defs.Level.sameLevelSearchLeadRule 1 配任意子规则，每个合法完成块止于最早种子 s 处的 s + 3，最多含一个中枢）"
        "均证得 Chan.Proofs.DirectionReadersDefs.firstPointWith 恒为 false；"
        "（2）对宇宙 Type（Type 0）中的线性序价格、任意深度、任意离开与连接读取器、任意持证分解（不限从塔取出，也不限规范塔）、"
        "任意力度判定、买卖侧与切点，当规则为 Chan.Defs.Level.noCapRule 时，Chan.Proofs.DirectionReadersReachability.noCap_firstPoint_false "
        "证得 Chan.Proofs.DirectionReadersDefs.firstPointWith 恒为 false"
        "（零枢分类为 none，单枢为 some Chan.Defs.Level.TrendKind.consolidation，至少两枢时完成块内首对中枢教义外缘的 hull（即 z.zZone.hull，见 Chan.Defs.Center.zZone）"
        "不严格分离而使 Chan.Defs.Level.classifyTrend 返回 none，不陈述任意非首中枢外缘相交）；"
        "上述四条结合 Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq（取主干读取器组合为充分条件，不主张唯一性）"
        "均推出主干 Chan.Defs.Signal.firstPoint 在各自范围内恒为 false，其对规则选型的含义留给 #2296 冻结时考量；"
        "（3）Chan.Proofs.DirectionReadersReachability.sameLevel0_open_eq_close 证得对任意宇宙 Type u 的线性序价格、任意子规则、任意交替基底与任意合法塔"
        "（Chan.Defs.Level.ValidDecomp 为 true，规则为 Chan.Defs.Level.sameLevelRule 0 配该子规则，方向策略 Chan.Defs.Level.CoarseDirPolicy.firstSegment）"
        "经 Chan.Defs.Signal.Decomposition.ofTowerStage? 在深度 1 成功提取的分解，每一有效段上 Chan.Proofs.DirectionReadersDefs.readOpen 与 "
        "Chan.Proofs.DirectionReadersDefs.readClose 相等；"
        "（4）与 #2487 相关，Chan.Proofs.DirectionReadersReachability.searchLead_zigzag_len4_price_eq_close 证得对任意宇宙 Type u 的线性序价格与共端折线 "
        "Chan.Defs.Alt.Zigzag，在起点 i 后至少余 4 段（i + 4 ≤ z.val.items.length）、前三段不成核（Chan.Defs.Center.CanSeedCenter 为 false）、"
        "各段端价等于折线端点且包络严格非退化的前提下，由 Chan.Defs.Level.BlockRule.coarsen 按 Chan.Defs.Level.CoarseDirPolicy.firstSegment "
        "将 i 至 i + 4 成功粗化所得的粗段 u，其净价方向 Chan.Defs.Alt.Seg.priceDir? 等于 some（这四个输入段中末段的方向），"
        "且等于 some u.dir.flip（粗段起笔方向 Chan.Defs.Alt.Seg.dir 的反向）。"
    ),
    "B-4": (
        "依 #2555 结论与 #2570（PR #2576，合入提交 9e658f8ed2a578e534bd7bb80ae3526a41069411），"
        "补记 F2 约定、衔接交替律与奇偶充要已证状态（回应 #2320 裁定一第 1.6 节）及方向读取结构定理："
        "（1）F2 约定：Chan.Defs.Signal.Decomposition.closingDir? 仅在深度 0 时由 Chan.Defs.Signal.Decomposition.closingAtBase 强制等于起笔方向"
        "（见 Chan.Proofs.DirectionReadersStructure.depth0_close_eq_open），深度至少为 1 时直接构造可以任填"
        "（如 Chan.Proofs.RealEndpoints.frame_iff 反向构造与 ChanTest 若干辅助构造在任意深度将收笔填成起笔，相关定理未声称高层收笔与塔一致，不能用来认证高层信号用了塔的真实收笔）；"
        "经 Chan.Defs.Signal.Decomposition.ofTowerStage? 从 Chan.Defs.Level.LevelTower 成功提取的分解，其收笔由塔决定"
        "（见 Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq）。"
        "结构体不改，此后凡声称塔上性质的新定理须在前提中带上 Chan.Defs.Signal.Decomposition.ofTowerStage? 提取等式或所需衔接条件（注意衔接条件本身不约束没有后继的末段）；"
        "若日后将收笔下沉为段字段，粗化必须递归传递块内末子段的收笔而非末子段的起笔"
        "（在规范塔 ChanTest.Fm2555OscReachabilityWitnesses.tCN_sd_may_t 第二层两者不同的见证见 ChanTest.Fm2555MatrixAndExtraWitnesses.extra_f2Deep）；"
        "是否收紧该字段留给 #2296 冻结时定。"
        "（2）回应 #2320 裁定一第 1.6 节两条待证定理：其一，底层方向交替且经 Chan.Defs.Level.BlockRule.coarsen 按 Chan.Defs.Level.CoarseDirPolicy.firstSegment 生成切行时，"
        "粗段严格交替当且仅当每个非末块长为奇数，已由 ChanTest.Fm10bParity.O1 证出；"
        "其二，衔接交替律与起收奇偶充要已对任意宇宙 Type u 的线性序价格、任意块规则、任意交替基底与任意采用 Chan.Defs.Level.CoarseDirPolicy.firstSegment 的 "
        "Chan.Defs.Level.LevelTower（不要求规范塔，也不要求价格共端）在正深度经 Chan.Defs.Signal.Decomposition.ofTowerStage? 成功提取的分解证出："
        "Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd 证得对每一有效段，起笔方向 Chan.Proofs.DirectionReadersDefs.readOpen 等于收笔方向 "
        "Chan.Proofs.DirectionReadersDefs.readClose 当且仅当对应切点行相邻两切点之差为奇数"
        "（奇数块上净价格方向仍可与起收不同：两座具体规范塔的第一层均有奇数块起收同向，三段块净价无向，五段块净价反向，分别见 "
        "ChanTest.Fm2555StructureWitnesses.odd3_zigzag_flat_price_ne_open 与 ChanTest.Fm2555StructureWitnesses.odd5_zigzag_lead_price_opp_open；"
        "在该有效段为奇数块且净价与起笔同向前提下，七个单段读取器在该段相等，见 Chan.Proofs.DirectionReadersStructure.tower_all_seven_agree_on_odd_aligned），"
        "Chan.Proofs.DirectionReadersStructure.tower_seam_alternates 证得任意相邻两个有效上层段（i + 1 < d.steps.length）满足前段收笔等于后段起笔的反向，与块长奇偶无关。"
        "（3）其余方向读取一般性结构定理（均在 Chan.Proofs.DirectionReadersStructure）："
        "深度 0 一致定理 Chan.Proofs.DirectionReadersStructure.depth0_openClose_eq_open（无额外段前提）与 "
        "Chan.Proofs.DirectionReadersStructure.depth0_all_seven_agree_of_aligned（须 d.steps 中每段净价方向均等于起笔方向；"
        "深度 0 平端净价反例见 ChanTest.Fm2555StructureWitnesses.depth0_flat_price_ne_open）；"
        "七读取器逐对一致域表 Chan.Proofs.DirectionReadersStructure.agreement_exactRow（在该位置起笔与收笔均有值时）；"
        "成对镜像分解 Chan.Proofs.DirectionReadersStructure.IsDualDecomp 下七个单段读取器的镜像等变"
        "（Chan.Proofs.DirectionReadersStructure.readOpen_mirror、Chan.Proofs.DirectionReadersStructure.readClose_mirror、"
        "Chan.Proofs.DirectionReadersStructure.readPrice_mirror、Chan.Proofs.DirectionReadersStructure.readOpenClose_mirror、"
        "Chan.Proofs.DirectionReadersStructure.readOpenPrice_mirror、Chan.Proofs.DirectionReadersStructure.readClosePrice_mirror、"
        "Chan.Proofs.DirectionReadersStructure.readAllThree_mirror；平端偏多约定破坏镜像的反例见 "
        "ChanTest.Fm2555StructureWitnesses.readPriceBiasUp_not_mirrorEquiv，被排除的是平端偏多约定而非 C1 至 C9）；"
        "以及四个底层段数下界：从首段方向策略（Chan.Defs.Level.CoarseDirPolicy.firstSegment）塔经 Chan.Defs.Signal.Decomposition.ofTowerStage? 在深度 1 成功提取，"
        "且首行相邻切点间距至少为 3（Chan.Proofs.DirectionReadersStructure.RowMin）时，"
        "有有效粗段则底层至少 3 段（Chan.Proofs.DirectionReadersStructure.min_base_len_block_three）；"
        "有效粗段起收不同则至少 4 段（Chan.Proofs.DirectionReadersStructure.min_base_len_open_ne_close_block）；"
        "任一读取器在指定侧与切点判出在线震荡点则至少 9 段（Chan.Proofs.DirectionReadersStructure.min_base_len_oscillation_nine）；"
        "若 3 ≤ cut ≤ d.steps.length 且第 cut - 1 段起收不同，则至少 10 段（Chan.Proofs.DirectionReadersStructure.min_base_len_oscillation_open_ne_close）；"
        "两座具体规范塔第一层的 4 段块见证见 ChanTest.Fm2555StructureWitnesses.shortest4_all_three_distinct 与 "
        "ChanTest.Fm2555StructureWitnesses.shortest4_open_eq_price_ne_close。"
    ),
    "B-13": (
        "依 #2555 结论与 #2570（PR #2576，合入提交 9e658f8ed2a578e534bd7bb80ae3526a41069411），"
        "补记触边段与确认版后继段的并列读法、耦合定理与逐规则可达性见证"
        "（主干 Chan.Defs.Signal.oscillationPoint、Chan.Defs.Signal.isConfirmedOscillationBuy、Chan.Defs.Signal.isConfirmedOscillationSell 均不改；C1 至 C7 原文未定，并列登记）："
        "（1）未落地参数化定义与主干充分相等定理（在 Chan.Proofs.DirectionReadersDefs）："
        "单段读取器 C1 至 C7 为 Chan.Proofs.DirectionReadersDefs.readOpen、Chan.Proofs.DirectionReadersDefs.readClose、"
        "Chan.Proofs.DirectionReadersDefs.readPrice、Chan.Proofs.DirectionReadersDefs.readOpenClose、"
        "Chan.Proofs.DirectionReadersDefs.readOpenPrice、Chan.Proofs.DirectionReadersDefs.readClosePrice、"
        "Chan.Proofs.DirectionReadersDefs.readAllThree；"
        "参数化在线与确认谓词为 Chan.Proofs.DirectionReadersDefs.oscillationPointWith、Chan.Proofs.DirectionReadersDefs.confirmedOscBuyWith、"
        "Chan.Proofs.DirectionReadersDefs.confirmedOscSellWith，取 Chan.Proofs.DirectionReadersDefs.readOpen 或 "
        "(Chan.Proofs.DirectionReadersDefs.readOpen, Chan.Proofs.DirectionReadersDefs.readOpen) 时与主干逐点相等"
        "（Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq、Chan.Proofs.DirectionReadersDefs.confirmedOscBuyWith_main_eq、"
        "Chan.Proofs.DirectionReadersDefs.confirmedOscSellWith_main_eq，给出充分条件，不主张唯一性）；"
        "在满足 Chan.Proofs.DirectionReadersStructure.IsDualDecomp d d' 的成对镜像分解上，"
        "触边读取器满足 Chan.Proofs.DirectionReadersStructure.ReaderMirrorEquiv 足以推出震荡点在同一切点换侧后等变"
        "（Chan.Proofs.DirectionReadersStructure.oscillationPointWith_mirror）；"
        "同一分解与同一切点上的相位互斥见 Chan.Proofs.DirectionReadersCoupling.firstPoint_oscillation_disjoint，"
        "同一分解、同一触边读取器与同一切点上的买卖侧互斥见 Chan.Proofs.DirectionReadersCoupling.oscillation_buy_sell_disjoint；"
        "（2）塔接缝耦合（在正深度经 Chan.Defs.Signal.Decomposition.ofTowerStage? 由采用 Chan.Defs.Level.CoarseDirPolicy.firstSegment 的 "
        "Chan.Defs.Level.LevelTower 成功提取的分解上，当 0 < cut < d.steps.length 时）："
        "由 Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd、Chan.Proofs.DirectionReadersCoupling.tower_even_next_open_eq 与 "
        "Chan.Proofs.DirectionReadersCoupling.oscillation_open_blocks_confirmation_on_even，"
        "若触边段 cut - 1 对应底层块长为偶数（起收不同）且该侧在线起笔震荡点为真，则该侧即时后继段起笔方向门为假，故这一次同侧现行确认版为假"
        "（18 段规范塔深度 1 分解见证见 ChanTest.Fm2555CouplingWitnesses.osc_open_blocks_confirmed_witness）；"
        "该矛盾可从两头消除而原文未定：仅将确认版后继读法改为收笔或净价可在 23 段规范塔深度 1 分解上恢复确认"
        "（ChanTest.Fm2555CouplingWitnesses.osc_next_restore_23segs）；"
        "反过来，在上述正深度成功提取的分解上，若 0 < cut < d.steps.length，且改读收笔后的同侧在线震荡点（Chan.Proofs.DirectionReadersDefs.oscillationPoint_close）为真，"
        "则该侧的后继起笔方向门自动为真；此结论不要求偶数块（Chan.Proofs.DirectionReadersCoupling.oscillation_close_guarantees_confirmation）；"
        "（3）五族规则的翻转见证取具体规范塔的深度 1 分解："
        "ChanTest.Fm2555OscReachabilityWitnesses.sameLevel0_osc_flat_9segs（Chan.Defs.Level.sameLevelRule 0 配 Chan.Defs.Level.noCapRule 的 9 段平端折线，起收相等而与净价翻转，配对 9 段下界）、"
        "ChanTest.Fm2555OscReachabilityWitnesses.noCap_osc_13segs（Chan.Defs.Level.noCapRule 的 13 段折线）、"
        "ChanTest.Fm2555OscReachabilityWitnesses.sameLevelSearchLead0_osc_10segs（Chan.Defs.Level.sameLevelSearchLeadRule 0 配 Chan.Defs.Level.noCapRule 的 10 段折线，配对 10 段下界）、"
        "ChanTest.Fm2555OscReachabilityWitnesses.carryNine_all8_and_cleanSplit_osc_reachable（Chan.Defs.Level.carryNineRule 八组参数与 Chan.Defs.Level.cleanSplitRule 逐组见证）、"
        "ChanTest.Fm2555OscReachabilityWitnesses.sameLevelSearchLead1_delegate_osc_11segs（Chan.Defs.Level.sameLevelSearchLeadRule 1 取具体子规则 Chan.Defs.Level.carryNineRule Chan.Defs.Level.CarryNineParams.default 的 11 段见证），"
        "以及 3×3 读法组合表，每格依次记录在线买点与确认买点两个布尔值（ChanTest.Fm2555MatrixAndExtraWitnesses.probe_osc_grids）。"
        "另列两项数字化回归：ChanTest.Fm2555CasesWitnesses.case054_d0_all_agree 用手构深度 0 分解，"
        "ChanTest.Fm2555CasesWitnesses.case054_d1_all_agree 用规范塔的深度 1 分解"
        "（数字是构造选择，不是原文实例的复算，反侧七项全假核验见 ChanTest.Fm2555MatrixAndExtraWitnesses.extra_negativeCases）；"
        "在线版触边段读法、确认版后继段读法及是否接受偶数块上确认版不可用三个未定点留给 #2296 冻结时定。"
    ),
    "B-19": (
        "依 #2555 结论与 #2570（PR #2576，合入提交 9e658f8ed2a578e534bd7bb80ae3526a41069411），"
        "补记离开段既有裁定与连接段 C1 至 C9 并列读法的定理与见证（主干 Chan.Defs.Signal.firstPoint 与 Chan.Defs.Dynamics.divJudge 均不改）："
        "（1）离开段保留收笔方向 Chan.Defs.Signal.Decomposition.closingDir?，系 #2320 裁定四既有裁定，#2555 未重开；"
        "在正深度经 Chan.Defs.Signal.Decomposition.ofTowerStage? 由采用 Chan.Defs.Level.CoarseDirPolicy.firstSegment 的 Chan.Defs.Level.LevelTower 成功提取的分解上，"
        "当 0 < cut < d.steps.length 时，任取连接读取器和力度判定：若离开读起笔的一类点在该侧、该切点为真且离开块为偶数（起收不同），"
        "则同侧后继起笔门为假（Chan.Proofs.DirectionReadersCoupling.firstPoint_leave_open_blocks_rebound_on_even）；"
        "若离开读收笔的一类点在该侧、该切点为真，则该门为真（Chan.Proofs.DirectionReadersCoupling.firstPoint_leave_close_guarantees_rebound），"
        "不保证整套二类点（Chan.Defs.Signal.secondStrength?）成立；"
        "56 段函数输入极性错配见证见 ChanTest.Fm2555CouplingWitnesses.leave_open_vs_divJudge_polarity_witness"
        "（其价格表与粗段端价并非同一历史，核验见 ChanTest.Fm2555MatrixAndExtraWitnesses.extra_independentHistory）；"
        "（2）连接段现状为 Chan.Defs.Signal.firstPoint 的方向门逐段读取连接段起笔（Chan.Defs.Alt.Seg.dir）；"
        "主干 Chan.Defs.Dynamics.divJudge 用整个连接窗比较力度，不依赖传入的连接段下标 i，仍依赖离开段下标 j（规格见 Chan.Defs.Dynamics.DivJudgeIndepOfIndex）；"
        "未落地参数化候选包含逐段 C1 至 C7（Chan.Proofs.DirectionReadersDefs.firstPointWith）、"
        "不设连接段方向门的 C8（Chan.Proofs.DirectionReadersDefs.firstPointNoConnDir、Chan.Proofs.DirectionReadersDefs.firstPoint_noConnDir）与"
        "整段连接窗净方向门 C9（Chan.Proofs.DirectionReadersDefs.net、Chan.Proofs.DirectionReadersDefs.c9），原文未定、并列登记；"
        "取 (Chan.Proofs.DirectionReadersDefs.readClose, Chan.Proofs.DirectionReadersDefs.readOpen) 时 "
        "Chan.Proofs.DirectionReadersDefs.firstPointWith 与主干 Chan.Defs.Signal.firstPoint 逐点相等"
        "（Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq，给出充分条件，不主张唯一性）；"
        "对宇宙 Type（Type 0）中的线性序价格与同一分解、力度判定、侧别和切点，C9 为真蕴含 C8 为真（Chan.Proofs.DirectionReadersDefs.c9_implies_c8），"
        "在各完成块存在末两枢且离开收笔有值时整窗净方向与该离开收笔相等的前提下二者同真值（Chan.Proofs.DirectionReadersDefs.c9_eq_c8）；"
        "在满足 Chan.Proofs.DirectionReadersStructure.IsDualDecomp d d' 的成对镜像分解上，设两侧力度对所有 z,i,k 满足 jD d' z.dual i k = jP d z i k，"
        "逐段一类点另取离开与连接读取器均满足 Chan.Proofs.DirectionReadersStructure.ReaderMirrorEquiv（Chan.Proofs.DirectionReadersStructure.firstPointWith_mirror），"
        "C8 只取离开读取器满足 Chan.Proofs.DirectionReadersStructure.ReaderMirrorEquiv（Chan.Proofs.DirectionReadersStructure.firstPointNoConnDir_mirror），这些是充分假设；"
        "C9 固定离开收笔与整窗净向，对 P : Type 无读取器等变前提，仍有上述分解与力度前提（Chan.Proofs.DirectionReadersStructure.c9_mirror）；"
        "同一分解、同一组读取器、同一力度判定与同一切点下的一买一卖互斥见 Chan.Proofs.DirectionReadersCoupling.firstPoint_buy_sell_disjoint；"
        "（3）规范塔深度 1 分解上的逐规则翻转与真实力度见证（塔本身可含两行）："
        "恒真力度下覆盖 Chan.Defs.Level.cleanSplitRule 与 Chan.Defs.Level.carryNineRule 八组参数，"
        "见 ChanTest.Fm2555TrendReachabilityWitnesses.carryNine_default_and_cleanSplit_firstPoint_33segs（33 段，第 1、2 组与 Chan.Defs.Level.cleanSplitRule）、"
        "ChanTest.Fm2555TrendReachabilityWitnesses.carryNine_requireEntry_all4_firstPoint_41segs（41 段，第 3 至 6 组）、"
        "ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_t_firstPoint_37segs 与 "
        "ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_f_firstPoint_37segs（37 段含退化跳空例，第 7、8 组，兼分离 C8 为真而 C9 为假）、"
        "ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_t_joined_79segs 与 "
        "ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_f_joined_79segs（79 段非退化共端折线，第 7、8 组，历史核验见 ChanTest.Fm2555TrendReachabilityWitnesses.seeded_joined_79segs_history）、"
        "49 段反向分歧见证 ChanTest.Fm2555CouplingWitnesses.conn_open_price_vs_close_witness 以及 C1 至 C9 真值向量核对 ChanTest.Fm2555MatrixAndExtraWitnesses.probe_conn_twoWindows；"
        "在下列绑定 Chan.Defs.Dynamics.DivFrame 并接主干真实 Chan.Defs.Dynamics.divJudge 的同源真实帧上，依次用 C1、C2、C3、C8、C9 判定一买："
        "33 段默认档切点 9 为（假、真、真、真、真）（ChanTest.Fm2555BridgeFramesWitnesses.P33.verified_t）；"
        "49 段默认档切点 10 为（真、假、真、真、真）（ChanTest.Fm2555BridgeFramesWitnesses.P49.verified_t）；"
        "79 段第 7、8 组各自切点 9 同为（真、假、真、真、真）（ChanTest.Fm2555JoinedFrameWitnesses.verified_t 与 ChanTest.Fm2555JoinedFrameWitnesses.verified_f）；"
        "数字化回归 ChanTest.Fm2555CasesWitnesses.case033_d1_all_agree 的数字为构造选择、非原文实例复算，"
        "所用塔 ChanTest.Fm2555CasesWitnesses.tower033_cn 合法但非规范（反侧八项全假及非规范核验见 ChanTest.Fm2555MatrixAndExtraWitnesses.extra_negativeCases）；"
        "另四条与读取器无关的一类买卖点恒假定理（三条深度 1 与 Chan.Defs.Level.noCapRule 任意深度）见 B-1；"
        "连接段方向条件加在逐段、整窗还是不设以及读何种方向量两个未定点留给 #2296 冻结时定。"
    ),
}

MARKER = "依 #2555 结论与 #2570（PR #2576，合入提交 9e658f8ed2a578e534bd7bb80ae3526a41069411），"

def update_yaml():
    lines = YAML_PATH.read_text(encoding="utf-8").splitlines(True)
    cur_id = None
    updated = set()
    out = []
    for line in lines:
        if line.startswith("- id: "):
            cur_id = line.split(":", 1)[1].strip().strip('"')
        if cur_id in NEW_APPENDS and line.startswith("  history_revision: "):
            idx = line.find(MARKER)
            assert idx != -1, f"Marker not found in YAML {cur_id}"
            # Preserve prefix and trailing quote + newline
            # Check if line ends with '"\n' or '\n'
            assert line.endswith('"\n'), f"Unexpected YAML line ending for {cur_id}: {line[-10:]!r}"
            new_line = line[:idx] + NEW_APPENDS[cur_id] + '"\n'
            out.append(new_line)
            updated.add(cur_id)
        else:
            out.append(line)
    assert updated == set(NEW_APPENDS), f"Updated YAML mismatch: {updated}"
    YAML_PATH.write_text("".join(out), encoding="utf-8")

def update_hist():
    lines = HIST_PATH.read_text(encoding="utf-8").splitlines(True)
    updated = set()
    out = []
    for line in lines:
        matched_id = None
        for bid in NEW_APPENDS:
            if line.startswith(f"- **{bid}**（"):
                matched_id = bid
                break
        if matched_id:
            idx = line.find(MARKER)
            assert idx != -1, f"Marker not found in HISTORY {matched_id}"
            assert line.endswith("\n")
            new_line = line[:idx] + NEW_APPENDS[matched_id] + "\n"
            out.append(new_line)
            updated.add(matched_id)
        else:
            out.append(line)
    assert updated == set(NEW_APPENDS), f"Updated HISTORY mismatch: {updated}"
    HIST_PATH.write_text("".join(out), encoding="utf-8")

if __name__ == "__main__":
    update_yaml()
    update_hist()
    print("Updated B-1, B-4, B-13, B-19 in formalization.yaml and HISTORY.md successfully.")
