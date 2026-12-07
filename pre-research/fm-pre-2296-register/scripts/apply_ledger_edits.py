#!/usr/bin/env python3
"""Apply exact matched edits to formalization.yaml and HISTORY.md."""
from pathlib import Path

REPO = Path("/Volumes/AgentStorage/fm/work/fm-pre-2296-register/repo")

EDITS = [
    # B-1 (1): adjust wording on expansion-triggered upgrade representation
    (
        "扩展触发的升级在上一层的表示无候选通过，维持现行记成一块；",
        "扩展触发的升级在上一层的表示维持现行记成一块，新上层表示留待选（详见本条末补记）；",
    ),
    # B-1 (2): append item 12 registration
    (
        "其净价方向 Chan.Defs.Alt.Seg.priceDir? 等于 some（这四个输入段中末段的方向），且等于 some u.dir.flip（粗段起笔方向 Chan.Defs.Alt.Seg.dir 的反向）。",
        "其净价方向 Chan.Defs.Alt.Seg.priceDir? 等于 some（这四个输入段中末段的方向），且等于 some u.dir.flip（粗段起笔方向 Chan.Defs.Alt.Seg.dir 的反向）。"
        "依 #2296 封闸审计与声明封闸审阅补记（第 12 项九段表示，处置为普通九段并列、其余三项部分待选）：普通九段在主干已有两套受锁规则 Chan.Defs.Level.carryNineRule 与 Chan.Defs.Level.cleanSplitRule（后者仅在 Chan.Defs.Level.cleanNineAt 成立时三分），一致条件见 Chan.Proofs.CleanSplit.cleanSplit_eq_carry_of_not_cleanNine 与 Chan.Proofs.CleanSplit.cleanSplit_eq_carry_tower_iff，分离与退回见证见 ChanTest.CleanSplitWitnesses.witness_shortest_l0_diff9、ChanTest.CleanSplitWitnesses.witness_shortest_l1_diff13 与 ChanTest.CleanSplitWitnesses.witness_nonclean_last_fail9；但扩展触发的升级在上层的表示、途径二是否排除反向跳空、途径二能否使用超过九段的前枢三项尚未在主干完整实现，登记为待选，不得将普通九段双规则的结论一并套用于这三项：现行 Chan.Defs.Level.earlyTimingPullback 不自动排除跳空（回归见证见 ChanTest.Closeout2320Regressions.w11d_gap_pullback_upgrades）且前后枢各至多九段（单核连续延伸另受 Chan.Defs.Level.blockExtWithin 约束），Chan.Proofs.TowerCloseout.carryNine_ordinary_unconfirmed 与 Chan.Proofs.TowerCloseout.carryNine_beforeCap_unconfirmed 仅描述现行确认函数；在主干提交 cf482eae3b411769f6e7de4813453fdbf59e94ec 上遍历 formal_math/ 下 Chan/、ChanTest/、ChanDyn/、ChanExplore/、ChanChallenge/ 共 125 个 Lean 源码文件，未定位到扩展升级的新上层表示、排除反向跳空的参数化规则或放宽前枢上限的参数化规则及其全域一致定理（regroupRule 与 dropRule 对照亦仅存于 #2476 研究稿）；上述三项待选留给 #2296 冻结结论或后续票。",
    ),
    # B-4 (1): update item 3 (F2) disposition to maintain status quo
    (
        "（在规范塔 ChanTest.Fm2555OscReachabilityWitnesses.tCN_sd_may_t 第二层两者不同的见证见 ChanTest.Fm2555MatrixAndExtraWitnesses.extra_f2Deep）；是否收紧该字段留给 #2296 冻结时定。",
        "（在规范塔 ChanTest.Fm2555OscReachabilityWitnesses.tCN_sd_may_t 第二层两者不同的见证见 ChanTest.Fm2555MatrixAndExtraWitnesses.extra_f2Deep）；依 #2296 封闸审计与声明封闸审阅登记（第 3 项 F2），处置为维持现状：Chan.Defs.Signal.Decomposition 的收笔字段 Chan.Defs.Signal.Decomposition.closingDir? 不改，Chan.Defs.Alt.Seg 不改，声称塔上性质的定理自带 Chan.Defs.Signal.Decomposition.ofTowerStage? 提取等式或所需衔接条件（可引 Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq、Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd 与 Chan.Proofs.DirectionReadersStructure.tower_seam_alternates）；另两种处置登记为未采用的候选，若后续变更接口则另票处理：其一为将塔来源并入 Chan.Defs.Signal.Decomposition（须改 Chan.Defs.Signal.Decomposition 的构造器、消去器、投影或证明字段，并重接 Chan.Defs.Signal.Decomposition.ofTowerStage? 及直接构造帧的调用，不动 Chan.Defs.Alt.Seg 与 M4），其二为将收笔下沉为 Chan.Defs.Alt.Seg 的字段（须改 Chan.Defs.Alt.Seg.mk 及消去与判等族、Chan.Defs.Alt.Seg.ofBounds、Chan.Defs.Alt.Seg.mapEmb、Chan.Defs.Alt.dualSeg、基底适配族含 Chan.Defs.Base.Segment.toSeg、Chan.Defs.Base.alternateRanges 与 Chan.Defs.Base.parseSegments，并令 Chan.Defs.Level.BlockRule.coarsen 改传块内末子段的收笔，经 Chan.Defs.Level.Stage.ascend、Chan.Defs.Level.LevelTower.closingDir? 与 Chan.Defs.Signal.Decomposition.ofTowerStage? 单源读取，必动 M4；在主干提交 cf482eae3b411769f6e7de4813453fdbf59e94ec 上遍历 formal_math/ 下 Chan/、ChanTest/、ChanDyn/、ChanExplore/、ChanChallenge/ 共 125 个 Lean 源码文件，未定位到这两种未采用候选的结构体实现）。",
    ),
    # B-4 (2): append item 11 (12-seg single-level yield)
    (
        "两座具体规范塔第一层的 4 段块见证见 ChanTest.Fm2555StructureWitnesses.shortest4_all_three_distinct 与 ChanTest.Fm2555StructureWitnesses.shortest4_open_eq_price_ne_close。",
        "两座具体规范塔第一层的 4 段块见证见 ChanTest.Fm2555StructureWitnesses.shortest4_all_three_distinct 与 ChanTest.Fm2555StructureWitnesses.shortest4_open_eq_price_ne_close。"
        "依 #2296 封闸审计与声明封闸审阅补记（第 11 项裁定二第 2.5 节十二段例的单层让位，处置为未启用）：主干中 Chan.Defs.Level.IsCanonical 为 Chan.Defs.Level.IsLocalCanonical 的别名，在线确认采用逐层局部占优，Chan.Defs.Limits.CanonicalUniqueSpec 固定约束 Chan.Defs.Level.LocalCanonicalDecomp；离线全局偏好已由 Chan.Defs.Level.GlobalPref、Chan.Defs.Level.GlobalPrefLaws、Chan.Defs.Level.IsGlobalCanonical 与 Chan.Defs.Level.IsGlobalCanonicalBy 参数化，但仅作切点重组视图而不参与局部确认，且局部规范切点唯一性定理 Chan.Proofs.CanonicalTower.sameCuts_of_localCanonical 与 Chan.Proofs.CanonicalTower.run_of_localCanonical 不能移植为全局让位后的确认唯一性；在主干提交 cf482eae3b411769f6e7de4813453fdbf59e94ec 上遍历 formal_math/ 下 Chan/、ChanTest/、ChanDyn/、ChanExplore/、ChanChallenge/ 共 125 个 Lean 源码文件，未定位到该十二段例的专项单层让位规则、正式 Chan.Defs.Level.GlobalPref 偏好实例、与现行局部规范的相等定理或分离见证（ChanTest.CleanSplitWitnesses.witness_over_nine_restart 等其余 12 段输入见证不能替代该例）；本项登记为未启用，不称已有并列候选，是否另增规则或偏好实例留给 #2296 冻结结论或后续票。",
    ),
    # B-11: append item 10 (U-3)
    (
        "正式 Chan.Defs.Signal.thirdGeometry 不调用该模板，U-3 冻结取舍留给 #2296）。",
        "正式 Chan.Defs.Signal.thirdGeometry 不调用该模板，U-3 冻结取舍留给 #2296）。"
        "依 #2296 封闸审计与声明封闸审阅补记（第 10 项 U-3 出核用端点还是极值，处置为部分待选、保留现行）：主干中正式一买 Chan.Defs.Signal.firstPoint 调用 Chan.Defs.Signal.firstExit 比较离开段实际末价与核沿，正式三卖几何 Chan.Defs.Signal.thirdGeometry 经 Chan.Defs.Center.thirdAt（调用 Chan.Defs.Center.thirdShapeAt）并检验连续离开起价而不调用 Chan.Defs.Signal.BreakoutRetest；跳空离开开关 allowGapLeave 与收束端点开关 useExitEndpoint 仅在独立模板 Chan.Defs.Signal.BreakoutRetest 上；主干另有充分条件 Chan.Proofs.DivergenceLimitsExtremeRef.window_exit_implies_firstExit_of_extreme_at_end、端价仍在核内反例 ChanTest.Fm2556ExtremeRefWitnesses.wit_all_four_not_implies_firstExit_endpoint 与模板回归 ChanTest.Closeout2320Regressions.w16_breakout_retest_switches，但在主干提交 cf482eae3b411769f6e7de4813453fdbf59e94ec 上遍历 formal_math/ 下 Chan/、ChanTest/、ChanDyn/、ChanExplore/、ChanChallenge/ 共 125 个 Lean 源码文件，未定位到将端点与极值开关接入 Chan.Defs.Signal.firstPoint 与 Chan.Defs.Signal.thirdGeometry 的共同接口，也未定位到两者以同一参数切换并与现行逐点相等的定理；模板上的回归不能写成两条正式信号已支持切换，U-3 正式信号接口取舍留给 #2296 冻结结论或后续票。",
    ),
    # B-18: append item 6 (internal reversal)
    (
        "首次进入的比较是否归入内部反转、多段连接取整段还是末段、入枢比较与反向第三类事件重叠时标签归谁三个未定点原文未定，留给 #2296 冻结时定。",
        "首次进入的比较是否归入内部反转、多段连接取整段还是末段、入枢比较与反向第三类事件重叠时标签归谁三个未定点原文未定，留给 #2296 冻结时定。"
        "依 #2296 封闸审计与声明封闸审阅补记（第 6 项内部反转支，处置为部分待选、维持现行有限语义）：主干现行仅冻结 Chan.Defs.Dynamics.DivGeometry.confirmedCase?（经 Chan.Defs.Dynamics.ConsolDiv 与 Chan.Defs.Dynamics.DivGeometry.consolWindowPair 以末枢起点调用，入枢窗恒空、只经再离窗返回 Chan.Defs.Dynamics.TrendEndCase.internalReversal）与 Chan.Defs.Dynamics.trendEndClassify；三个未定点中，不同起点（Chan.Proofs.DivergenceLimitsInternalBranch.InternalScopeMode、Chan.Proofs.DivergenceLimitsInternalBranch.confirmedCaseWith）以及末连接段（Chan.Proofs.DivergenceLimitsInternalBranch.InternalScopeMode.prevStop）与整段连接（ChanTest.Fm2556InternalBranchWitnesses.confirmedWholeEntry）比较已在证明与测试层实现，但在主干提交 cf482eae3b411769f6e7de4813453fdbf59e94ec 上遍历 formal_math/ 下 Chan/、ChanTest/、ChanDyn/、ChanExplore/、ChanChallenge/ 共 125 个 Lean 源码文件，未定位到一般的重叠标签优先次序参数及其与 Chan.Defs.Dynamics.DivGeometry.confirmedCase? 的对齐定理（仅有重叠见证 ChanTest.Fm2556InternalBranchWitnesses.wit_b4_internal_vs_b1235_reverseThird），故「与反向第三类事件重叠时标签归谁」一项无候选实现，不能写成三项选择已并列实现；相关取舍与后续参数化留给 #2296 冻结结论或后续票。",
    ),
]

for rel in ("formal_math/formalization.yaml", "formal_math/HISTORY.md"):
    p = REPO / rel
    text = p.read_text(encoding="utf-8")
    for idx, (old, new) in enumerate(EDITS, 1):
        cnt = text.count(old)
        assert cnt == 1, f"{rel} edit #{idx}: expected 1 occurrence, found {cnt}"
        text = text.replace(old, new, 1)
    p.write_text(text, encoding="utf-8")
    print(f"Updated {rel} ({len(EDITS)} replacements)")
