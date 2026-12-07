#!/usr/bin/env python3
"""Generate and lint the PR body for decl/2296-register-open-choices."""
import pathlib
import re

WORK = pathlib.Path("/Volumes/AgentStorage/fm/work/fm-pre-2296-register")

BODY = """Refs #2296

本 PR 以 `decl` 角色处理 #2296 关票前的两件文字事项：第一件订正 `formal_math/Chan/Defs/Base/Segment.lean` 中 `Chan.Defs.Base.parseSegments` 文档串第 494 行的二级旁证引文归属；第二件在 `formal_math/formalization.yaml` 与 `formal_math/HISTORY.md` 的四个条目（B-1、B-4、B-11、B-18）中，依据两份非作者审阅报告与主干源码核对结果，如实登记冻结输入第一类第 3 项（`F2`）的维持现状处置及第 6、10、11、12 项待选或未启用现状。未修改任何声明的陈述、定义体或四个状态字段，`formal_math/statement-lock.json` 零差分。

## 依据来源

- 封闸审计：分支 `wip/fm-pre-research-mirror` 提交 `c0b5fc9289ed89dd1a59c8eb5ca220a1c1f244ae` 下 `pre-research/fm-pre-2296-seal-audit/审计.md`（「乙」第 3、6、10、11、12 条）与 `pre-research/fm-pre-2296-seal-audit/logs/12项声明.md`；票面照录见 https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7482176753 。
- 声明封闸审阅：分支 `wip/fm-pre-research-mirror` 提交 `3fe347463a765ac3c6c9ca6d3a2c469a3fecce8f` 下 `pre-research/fm-pre-2296-seal-review/封闸审阅.md`（阻 1 与「冻结输入：会改哪个接口」一节）。
- 范围记录：https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7483850385 。
- 冻结输入汇总：https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7471485952 。
- 引文核验规则：`docs/agents/doctrine-rules.md`。

## 甲、`Chan.Defs.Base.parseSegments` 文档串引文归属订正

- 文件与行号：`formal_math/Chan/Defs/Base/Segment.lean` 第 494 行（`Chan.Defs.Base.parseSegments` 文档串）。
- 依据：`封闸审阅.md` 阻 1（分支 `wip/fm-pre-research-mirror` 提交 `3fe347463a765ac3c6c9ca6d3a2c469a3fecce8f`）、正本 `docs/chanlun/text/blog/078-第78课.md` 第 64 行与第 206 行、台账 B-6 对 `078:206` 的摘引。
- 正本四步核对：`docs/chanlun/text/blog/078-第78课.md` 正文分界位于第 64 行，第 206 行处于分界之后的答疑区；第 206 行原文为「请问老大,上图分几段,怎样分?==如果前面还有走势，那这根本分不了，要看前面的走势。如果前面没有任何走势，那就是三段。」；分隔符 `==` 位于 0 基下标 15，其前为读者天眼问句，其后为作者回答；回答一侧长度为 42 字符，无行首注标记与行内注；改后摘句为第 206 行 `==` 之后回答一侧的完整连续子串，不跨过 `==`，保留 `[二级旁证 078:206]` 标注与原文档串结束标记，与台账 B-6 摘句逐字一致。文档串其余三行及函数体未改动。

改前（第 494 行）：

```text
[二级旁证 078:206] 请问老大,上图分几段,怎样分?==如果前面还有走势，那这根本分不了，要看前面的走势。如果前面没有任何走势，那就是三段。 -/
```

改后（第 494 行）：

```text
[二级旁证 078:206] 如果前面还有走势，那这根本分不了，要看前面的走势。如果前面没有任何走势，那就是三段。 -/
```

## 乙、五条口径的台账登记（`formal_math/formalization.yaml` 与 `formal_math/HISTORY.md` 同句）

四项待选口径与 `F2` 处置分别落在以下四个条目，其余 42 个条目与四个状态字段（`disposition`、`delivery_state`、`audit_status`、`target_audit_status`）未改动；无找不到归属条目的事项。其中第 11 项（十二段例单层让位）落于 B-4，不重复写入 B-1 与 B-32：B-4 承载 `Chan.Defs.Level.IsLocalCanonical` 与 `Chan.Defs.Level.GlobalPref`、`Chan.Defs.Level.IsGlobalCanonical`、`Chan.Defs.Level.IsGlobalCanonicalBy` 的分离口径，而 B-1 承载 `BlockRule` 升级规则族且不承载 `GlobalPref`；B-32 现文仅列 `Chan.Defs.Level.cleanSplitRule` 已入库结论并标明对照规则在研究稿，无失实表述故未重复写入。

### 1. B-1（第 12 项：九段表示）

- 位置：`formal_math/formalization.yaml` 条目 B-1 `history_revision`（第 87 行）；`formal_math/HISTORY.md` 条目 B-1（第 5 行）。
- 依据：`审计.md` 乙第 12 条与 `logs/12项声明.md` 第 12 节（镜像提交 `c0b5fc9289ed89dd1a59c8eb5ca220a1c1f244ae`）；`封闸审阅.md`「冻结输入：会改哪个接口」第 12 项（镜像提交 `3fe347463a765ac3c6c9ca6d3a2c469a3fecce8f`）；主干源码 `Chan/Defs/Level/CarryNine.lean`、`Chan/Defs/Level/CleanSplit.lean`、`Chan/Defs/Level/Rule.lean`、`Chan/Proofs/CleanSplitRelations.lean`、`Chan/Proofs/TowerCloseout.lean`、`ChanTest/CleanSplitWitnesses.lean`、`ChanTest/Closeout2320Regressions.lean`。
- 处 1 改前：

```text
扩展触发的升级在上一层的表示无候选通过，维持现行记成一块；
```

- 处 1 改后：

```text
扩展触发的升级在上一层的表示维持现行记成一块，新上层表示留待选（详见本条末补记）；
```

- 处 2 改前（段末）：

```text
其净价方向 Chan.Defs.Alt.Seg.priceDir? 等于 some（这四个输入段中末段的方向），且等于 some u.dir.flip（粗段起笔方向 Chan.Defs.Alt.Seg.dir 的反向）。
```

- 处 2 改后（段末追加）：

```text
其净价方向 Chan.Defs.Alt.Seg.priceDir? 等于 some（这四个输入段中末段的方向），且等于 some u.dir.flip（粗段起笔方向 Chan.Defs.Alt.Seg.dir 的反向）。依 #2296 封闸审计与声明封闸审阅补记（第 12 项九段表示，处置为普通九段并列、其余三项部分待选）：普通九段在主干已有两套受锁规则 Chan.Defs.Level.carryNineRule 与 Chan.Defs.Level.cleanSplitRule（后者仅在 Chan.Defs.Level.cleanNineAt 成立时三分），一致条件见 Chan.Proofs.CleanSplit.cleanSplit_eq_carry_of_not_cleanNine 与 Chan.Proofs.CleanSplit.cleanSplit_eq_carry_tower_iff，分离与退回见证见 ChanTest.CleanSplitWitnesses.witness_shortest_l0_diff9、ChanTest.CleanSplitWitnesses.witness_shortest_l1_diff13 与 ChanTest.CleanSplitWitnesses.witness_nonclean_last_fail9；但扩展触发的升级在上层的表示、途径二是否排除反向跳空、途径二能否使用超过九段的前枢三项尚未在主干完整实现，登记为待选，不得将普通九段双规则的结论一并套用于这三项：现行 Chan.Defs.Level.earlyTimingPullback 不自动排除跳空（回归见证见 ChanTest.Closeout2320Regressions.w11d_gap_pullback_upgrades）且前后枢各至多九段（单核连续延伸另受 Chan.Defs.Level.blockExtWithin 约束），Chan.Proofs.TowerCloseout.carryNine_ordinary_unconfirmed 与 Chan.Proofs.TowerCloseout.carryNine_beforeCap_unconfirmed 仅描述现行确认函数；在主干提交 cf482eae3b411769f6e7de4813453fdbf59e94ec 上遍历 formal_math/ 下 Chan/、ChanTest/、ChanDyn/、ChanExplore/、ChanChallenge/ 共 125 个 Lean 源码文件，未定位到扩展升级的新上层表示、排除反向跳空的参数化规则或放宽前枢上限的参数化规则及其全域一致定理（regroupRule 与 dropRule 对照亦仅存于 #2476 研究稿）；上述三项待选留给 #2296 冻结结论或后续票。
```

### 2. B-4（第 3 项：`F2` 维持现状处置；第 11 项：十二段例单层让位）

- 位置：`formal_math/formalization.yaml` 条目 B-4 `history_revision`（第 279 行）；`formal_math/HISTORY.md` 条目 B-4（第 8 行）。
- 依据：`审计.md` 乙第 3 条、第 11 条与 `logs/12项声明.md` 第 3 节、第 11 节（镜像提交 `c0b5fc9289ed89dd1a59c8eb5ca220a1c1f244ae`）；`封闸审阅.md`「冻结输入：会改哪个接口」第 3 项、第 11 项（镜像提交 `3fe347463a765ac3c6c9ca6d3a2c469a3fecce8f`）；主干源码 `Chan/Defs/Signal/Phase.lean`、`Chan/Defs/Alt/Basic.lean`、`Chan/Defs/Base/Segment.lean`、`Chan/Defs/Level/Rule.lean`、`Chan/Defs/Level/Tower.lean`、`Chan/Defs/Level/Canonical.lean`、`Chan/Defs/Limits/Liveness.lean`、`Chan/Proofs/TowerCloseout.lean`、`Chan/Proofs/DirectionReadersStructure.lean`、`Chan/Proofs/CanonicalTowerBase.lean`、`ChanTest/CleanSplitWitnesses.lean`。
- 处 1（第 3 项 `F2`）改前：

```text
（在规范塔 ChanTest.Fm2555OscReachabilityWitnesses.tCN_sd_may_t 第二层两者不同的见证见 ChanTest.Fm2555MatrixAndExtraWitnesses.extra_f2Deep）；是否收紧该字段留给 #2296 冻结时定。
```

- 处 1（第 3 项 `F2`）改后：

```text
（在规范塔 ChanTest.Fm2555OscReachabilityWitnesses.tCN_sd_may_t 第二层两者不同的见证见 ChanTest.Fm2555MatrixAndExtraWitnesses.extra_f2Deep）；依 #2296 封闸审计与声明封闸审阅登记（第 3 项 F2），处置为维持现状：Chan.Defs.Signal.Decomposition 的收笔字段 Chan.Defs.Signal.Decomposition.closingDir? 不改，Chan.Defs.Alt.Seg 不改，声称塔上性质的定理自带 Chan.Defs.Signal.Decomposition.ofTowerStage? 提取等式或所需衔接条件（可引 Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq、Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd 与 Chan.Proofs.DirectionReadersStructure.tower_seam_alternates）；另两种处置登记为未采用的候选，若后续变更接口则另票处理：其一为将塔来源并入 Chan.Defs.Signal.Decomposition（须改 Chan.Defs.Signal.Decomposition 的构造器、消去器、投影或证明字段，并重接 Chan.Defs.Signal.Decomposition.ofTowerStage? 及直接构造帧的调用，不动 Chan.Defs.Alt.Seg 与 M4），其二为将收笔下沉为 Chan.Defs.Alt.Seg 的字段（须改 Chan.Defs.Alt.Seg.mk 及消去与判等族、Chan.Defs.Alt.Seg.ofBounds、Chan.Defs.Alt.Seg.mapEmb、Chan.Defs.Alt.dualSeg、基底适配族含 Chan.Defs.Base.Segment.toSeg、Chan.Defs.Base.alternateRanges 与 Chan.Defs.Base.parseSegments，并令 Chan.Defs.Level.BlockRule.coarsen 改传块内末子段的收笔，经 Chan.Defs.Level.Stage.ascend、Chan.Defs.Level.LevelTower.closingDir? 与 Chan.Defs.Signal.Decomposition.ofTowerStage? 单源读取，必动 M4；在主干提交 cf482eae3b411769f6e7de4813453fdbf59e94ec 上遍历 formal_math/ 下 Chan/、ChanTest/、ChanDyn/、ChanExplore/、ChanChallenge/ 共 125 个 Lean 源码文件，未定位到这两种未采用候选的结构体实现）。
```

- 处 2（第 11 项十二段单层让位）改前（段末）：

```text
两座具体规范塔第一层的 4 段块见证见 ChanTest.Fm2555StructureWitnesses.shortest4_all_three_distinct 与 ChanTest.Fm2555StructureWitnesses.shortest4_open_eq_price_ne_close。
```

- 处 2（第 11 项十二段单层让位）改后（段末追加）：

```text
两座具体规范塔第一层的 4 段块见证见 ChanTest.Fm2555StructureWitnesses.shortest4_all_three_distinct 与 ChanTest.Fm2555StructureWitnesses.shortest4_open_eq_price_ne_close。依 #2296 封闸审计与声明封闸审阅补记（第 11 项裁定二第 2.5 节十二段例的单层让位，处置为未启用）：主干中 Chan.Defs.Level.IsCanonical 为 Chan.Defs.Level.IsLocalCanonical 的别名，在线确认采用逐层局部占优，Chan.Defs.Limits.CanonicalUniqueSpec 固定约束 Chan.Defs.Level.LocalCanonicalDecomp；离线全局偏好已由 Chan.Defs.Level.GlobalPref、Chan.Defs.Level.GlobalPrefLaws、Chan.Defs.Level.IsGlobalCanonical 与 Chan.Defs.Level.IsGlobalCanonicalBy 参数化，但仅作切点重组视图而不参与局部确认，且局部规范切点唯一性定理 Chan.Proofs.CanonicalTower.sameCuts_of_localCanonical 与 Chan.Proofs.CanonicalTower.run_of_localCanonical 不能移植为全局让位后的确认唯一性；在主干提交 cf482eae3b411769f6e7de4813453fdbf59e94ec 上遍历 formal_math/ 下 Chan/、ChanTest/、ChanDyn/、ChanExplore/、ChanChallenge/ 共 125 个 Lean 源码文件，未定位到该十二段例的专项单层让位规则、正式 Chan.Defs.Level.GlobalPref 偏好实例、与现行局部规范的相等定理或分离见证（ChanTest.CleanSplitWitnesses.witness_over_nine_restart 等其余 12 段输入见证不能替代该例）；本项登记为未启用，不称已有并列候选，是否另增规则或偏好实例留给 #2296 冻结结论或后续票。
```

### 3. B-11（第 10 项：U-3 出核用端点还是极值）

- 位置：`formal_math/formalization.yaml` 条目 B-11 `history_revision`（第 907 行）；`formal_math/HISTORY.md` 条目 B-11（第 15 行）。
- 依据：`审计.md` 乙第 10 条与 `logs/12项声明.md` 第 10 节（镜像提交 `c0b5fc9289ed89dd1a59c8eb5ca220a1c1f244ae`）；`封闸审阅.md`「冻结输入：会改哪个接口」第 10 项（镜像提交 `3fe347463a765ac3c6c9ca6d3a2c469a3fecce8f`）；主干源码 `Chan/Defs/Signal/Points.lean`、`Chan/Defs/Center/Center.lean`、`Chan/Proofs/DivergenceLimitsExtremeRef.lean`、`ChanTest/Fm2556ExtremeRefWitnesses.lean`、`ChanTest/Closeout2320Regressions.lean`。
- 改前（段末）：

```text
正式 Chan.Defs.Signal.thirdGeometry 不调用该模板，U-3 冻结取舍留给 #2296）。
```

- 改后（段末追加）：

```text
正式 Chan.Defs.Signal.thirdGeometry 不调用该模板，U-3 冻结取舍留给 #2296）。依 #2296 封闸审计与声明封闸审阅补记（第 10 项 U-3 出核用端点还是极值，处置为部分待选、保留现行）：主干中正式一买 Chan.Defs.Signal.firstPoint 调用 Chan.Defs.Signal.firstExit 比较离开段实际末价与核沿，正式三卖几何 Chan.Defs.Signal.thirdGeometry 经 Chan.Defs.Center.thirdAt（调用 Chan.Defs.Center.thirdShapeAt）并检验连续离开起价而不调用 Chan.Defs.Signal.BreakoutRetest；跳空离开开关 allowGapLeave 与收束端点开关 useExitEndpoint 仅在独立模板 Chan.Defs.Signal.BreakoutRetest 上；主干另有充分条件 Chan.Proofs.DivergenceLimitsExtremeRef.window_exit_implies_firstExit_of_extreme_at_end、端价仍在核内反例 ChanTest.Fm2556ExtremeRefWitnesses.wit_all_four_not_implies_firstExit_endpoint 与模板回归 ChanTest.Closeout2320Regressions.w16_breakout_retest_switches，但在主干提交 cf482eae3b411769f6e7de4813453fdbf59e94ec 上遍历 formal_math/ 下 Chan/、ChanTest/、ChanDyn/、ChanExplore/、ChanChallenge/ 共 125 个 Lean 源码文件，未定位到将端点与极值开关接入 Chan.Defs.Signal.firstPoint 与 Chan.Defs.Signal.thirdGeometry 的共同接口，也未定位到两者以同一参数切换并与现行逐点相等的定理；模板上的回归不能写成两条正式信号已支持切换，U-3 正式信号接口取舍留给 #2296 冻结结论或后续票。
```

### 4. B-18（第 6 项：内部反转支）

- 位置：`formal_math/formalization.yaml` 条目 B-18 `history_revision`（第 1260 行）；`formal_math/HISTORY.md` 条目 B-18（第 22 行）。
- 依据：`审计.md` 乙第 6 条与 `logs/12项声明.md` 第 6 节（镜像提交 `c0b5fc9289ed89dd1a59c8eb5ca220a1c1f244ae`）；`封闸审阅.md`「冻结输入：会改哪个接口」第 6 项（镜像提交 `3fe347463a765ac3c6c9ca6d3a2c469a3fecce8f`）；主干源码 `Chan/Defs/Dynamics/Divergence.lean`、`Chan/Proofs/DivergenceLimitsInternalBranch.lean`、`ChanTest/Fm2556InternalBranchWitnesses.lean`。
- 改前（段末）：

```text
首次进入的比较是否归入内部反转、多段连接取整段还是末段、入枢比较与反向第三类事件重叠时标签归谁三个未定点原文未定，留给 #2296 冻结时定。
```

- 改后（段末追加）：

```text
首次进入的比较是否归入内部反转、多段连接取整段还是末段、入枢比较与反向第三类事件重叠时标签归谁三个未定点原文未定，留给 #2296 冻结时定。依 #2296 封闸审计与声明封闸审阅补记（第 6 项内部反转支，处置为部分待选、维持现行有限语义）：主干现行仅冻结 Chan.Defs.Dynamics.DivGeometry.confirmedCase?（经 Chan.Defs.Dynamics.ConsolDiv 与 Chan.Defs.Dynamics.DivGeometry.consolWindowPair 以末枢起点调用，入枢窗恒空、只经再离窗返回 Chan.Defs.Dynamics.TrendEndCase.internalReversal）与 Chan.Defs.Dynamics.trendEndClassify；三个未定点中，不同起点（Chan.Proofs.DivergenceLimitsInternalBranch.InternalScopeMode、Chan.Proofs.DivergenceLimitsInternalBranch.confirmedCaseWith）以及末连接段（Chan.Proofs.DivergenceLimitsInternalBranch.InternalScopeMode.prevStop）与整段连接（ChanTest.Fm2556InternalBranchWitnesses.confirmedWholeEntry）比较已在证明与测试层实现，但在主干提交 cf482eae3b411769f6e7de4813453fdbf59e94ec 上遍历 formal_math/ 下 Chan/、ChanTest/、ChanDyn/、ChanExplore/、ChanChallenge/ 共 125 个 Lean 源码文件，未定位到一般的重叠标签优先次序参数及其与 Chan.Defs.Dynamics.DivGeometry.confirmedCase? 的对齐定理（仅有重叠见证 ChanTest.Fm2556InternalBranchWitnesses.wit_b4_internal_vs_b1235_reverseThird），故「与反向第三类事件重叠时标签归谁」一项无候选实现，不能写成三项选择已并列实现；相关取舍与后续参数化留给 #2296 冻结结论或后续票。
```

## 绑定与读数

以下读数在提交 `6b19dd4d8bb432b02abfa7053a1b18d7db622b29` 上相对基线 `cf482eae3b411769f6e7de4813453fdbf59e94ec` 运行测得：

- 分支：`decl/2296-register-open-choices`
- 基线提交：`cf482eae3b411769f6e7de4813453fdbf59e94ec`
- 头提交：`6b19dd4d8bb432b02abfa7053a1b18d7db622b29`
- 补丁标识（`git diff cf482eae3b411769f6e7de4813453fdbf59e94ec 6b19dd4d8bb432b02abfa7053a1b18d7db622b29 | git patch-id --stable`）：`a4056501d1a4de223faea4cfdc17bd8954d40a33`
- 改动文件（3 个）：`formal_math/Chan/Defs/Base/Segment.lean`、`formal_math/formalization.yaml`、`formal_math/HISTORY.md`；`formal_math/statement-lock.json` 零差分。
- 剥除注释逐字节核对（`formal_math/Chan/Defs/Base/Segment.lean`）：只剥除注释后基线 16279 字节、头提交 16279 字节，逐字节相等；剥除注释并删空行与规范化行尾空白后基线 16198 字节、头提交 16198 字节，逐字节相等。
- 台账与引文机械检查：46 条结构与四个状态字段未改动；仅 B-1、B-4、B-11、B-18 四条的 `history_revision` 变动；35 条 `history_revision` 与 `formal_math/HISTORY.md` 去掉反引号与加粗后逐条一致；`Segment.lean:494` 通过 078:206 四步核验且与 B-6 摘句一致；台账 380 条带课行引文与正本逐条匹配。
- Lean `#check` 名称核验（头提交 `6b19dd4d8bb432b02abfa7053a1b18d7db622b29`，Lean 4.36.0）：新增与改动文字中提取的 60 个不重复全限定声明及 4 条简称、字段与参数核验通过，退出码 0，0 错误。
- DevSkim 复核（头提交 `6b19dd4d8bb432b02abfa7053a1b18d7db622b29`，镜像 `devskim-scanner:1.0.90` 配合 `scripts/devskim_reviewed_false_positives.py` 与 `scripts/devskim_sarif_gate.sh`）：退出码 0，SARIF 发现 0 项，已审误报排除 0 项，相对基线零新增，未改动 `.github/devskim-reviewed-1488.json`。
- 七步闸门（头提交 `6b19dd4d8bb432b02abfa7053a1b18d7db622b29`，基线 `cf482eae3b411769f6e7de4813453fdbf59e94ec`，角色 `decl`，`formal_math/verification/runner/run.py`）：依赖副本从只读缓存复制到本次独占卷，未向原缓存写入（Orb 独占 ext4 挂载点 `/var/tmp/fm-pre-2296-register-volume`，文件系统类型 `ext4`）。总退出码 0，七步全绿：
  1. `precheck`：GREEN，0.5s（`role=decl`）
  2. `fetch`：GREEN，23.7s（受信 840 个文件，内容 127 个模块，9 个依赖缓存匹配清单且工作树干净，核验 1519 棵 Git 树）
  3. `auditor`：GREEN，6.4s（14 个构建任务）
  4. `headers`：GREEN，0.7s（127 个文件头）
  5. `shape`：GREEN，178.4s（127 个文件分 33 组库导入，5195 条命令，122 个派生目标类节点，传递闭包 3426 个模块，1762 个外部模块通过核验）
  6. `build`：GREEN，96.9s（3798 个构建任务，127 个模块都有产物）
  7. `env`：GREEN，6.2s（127 个模块，3564 条锁行，声明锁零差分）

作者模型：gemini-4-neon。
"""

# Lint checks (exclude CLI flag --stable from -- check)
body_no_flags = BODY.replace("--stable", "")
for bad in ("—", "–", "--", "淘汰", "现头", "最新主干", "未合入", "本工作目录"):
    assert bad not in body_no_flags, f"Forbidden token in PR body: {bad!r}"

emoji_re = re.compile(r"[\U0001F300-\U0001FAFF\u2600-\u27BF]")
assert not emoji_re.search(BODY), "Emoji found in PR body!"

# Check '全部', '均', '统一' occurrences
for w in ("全部", "均", "统一"):
    hits = [m.start() for m in re.finditer(w, BODY)]
    if hits:
        print(f"Notice: {w!r} found {len(hits)} times:")
        for pos in hits:
            print("  ", repr(BODY[max(0, pos-20):pos+30]))

assert BODY.startswith("Refs #2296\n"), "Must start with Refs #2296"
first_para = BODY.split("\n\n")[1]
for forbidden_in_first in ("6b19dd4d8b", "cf482eae3b", "a4056501d1"):
    assert forbidden_in_first not in first_para, f"Found {forbidden_in_first} in first paragraph!"
assert BODY.rstrip().endswith("作者模型：gemini-4-neon。"), "Must end with exact model line"

out = WORK / "logs/pr_body.md"
out.write_text(BODY, encoding="utf-8")
print(f"Wrote clean PR body to {out} ({len(BODY)} chars)")
