Part of #2604

本 PR 按角色 `proof` 将 #2597 研究稿（4 份 Lean 文件）与独审补证（5 份 Lean 文件）的定理与见证整理入库，新增 5 份 `formal_math/Chan/Proofs/` 模块与 4 份 `formal_math/ChanTest/` 模块，共 9 个文件、4404 行、78 条公开定理（其中一般性定理 47 条进入 `Chan/Proofs/`，见证与回归 31 条进入 `ChanTest/`）。本 PR 不修改 `formal_math/Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Audit/`、`statement-lock.json`、`formalization.yaml` 与 `HISTORY.md`，受锁声明零差分。候选入口按用途分层放置：仅供见证使用的无中阴门配置（`cfgC4b`、`cfgC5b`）置于 `ChanTest/Fm2597SmallToBigWitnesses.lean`；三个只报有无的未落地候选入口（`fromLeave`、`fromEvent`、`firstAtEnd`）及供 `fromEvent` 选择旧账事件的三值枚举 `Event` 置于 `ChanTest/Fm2597AuditCandidatesWitnesses.lean`；被一般性定理陈述直接依赖的参数族与具名配置置于 `Chan/Proofs/SecondPointCandidatesDefs.lean` 专属命名空间。各文档串按 #2597 结论与独审订正表口径撰写，准确区分二类入口与事后锚：主干现行二类分档入口为 `Chan.Defs.Signal.secondStrength?`（其买卖布尔投影分别为 `Chan.Defs.Signal.isSecondBuy`、`Chan.Defs.Signal.isSecondSell`）；`cfgC0` 是 #2597 对现行子入口的研究配置，与 `Chan.Defs.Signal.secondStrength?` 等值；`cfgC1a`、`cfgC1b` 是分别以主干事后小转大谓词 `Chan.Defs.Dynamics.SmallDivTriggersBigTurn`、`Chan.Defs.Dynamics.TurnWithoutSameLevelDiv` 为锚的未落地研究配置，淘汰仅针对在线用途；`cfgC4a` 作为单一全称定义已淘汰，保留为纯形态专项候选；`cfgC4b`、`cfgC5b` 作为同一观察级别、同一阶段的严格二类标签已淘汰，仅供见证。并列登记的是 `cfgC2a`、`cfgC2aPos`、`cfgC2b`、`cfgC3`、`cfgC5a`、`cfgC6` 与上述三个补入口，完整性未定。

## 新增文件与公开定理数

下表各行数与公开定理数可由 `git diff --numstat <基线> <头>` 与 `grep -c '^theorem ' <文件>` 复核：

| 文件路径 | 行数 | 公开定理数 | 命名空间 |
| --- | ---: | ---: | --- |
| `formal_math/Chan/Proofs/SecondPointCandidatesAgreement.lean` | 596 | 19 | `Chan.Proofs.SecondPointCandidatesAgreement` |
| `formal_math/Chan/Proofs/SecondPointCandidatesCausality.lean` | 278 | 8 | `Chan.Proofs.SecondPointCandidatesCausality` |
| `formal_math/Chan/Proofs/SecondPointCandidatesDefs.lean` | 471 | 4 | `Chan.Proofs.SecondPointCandidatesDefs` |
| `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean` | 605 | 8 | `Chan.Proofs.SecondPointCandidatesMirror` |
| `formal_math/Chan/Proofs/SecondPointCandidatesRules.lean` | 836 | 8 | `Chan.Proofs.SecondPointCandidatesRules` |
| `formal_math/ChanTest/Fm2597AuditCandidatesWitnesses.lean` | 331 | 14 | `ChanTest.Fm2597AuditCandidatesWitnesses` |
| `formal_math/ChanTest/Fm2597AuditPhaseAndCompatWitnesses.lean` | 97 | 2 | `ChanTest.Fm2597AuditPhaseAndCompatWitnesses` |
| `formal_math/ChanTest/Fm2597CasesAndReachWitnesses.lean` | 528 | 10 | `ChanTest.Fm2597CasesAndReachWitnesses` |
| `formal_math/ChanTest/Fm2597SmallToBigWitnesses.lean` | 662 | 5 | `ChanTest.Fm2597SmallToBigWitnesses` |
| 合计（9 个文件：5 份 `Chan/Proofs/` 共 2786 行、4 份 `ChanTest/` 共 1618 行） | 4404 | 78（`Chan/Proofs/` 47 条、`ChanTest/` 31 条） | |

## 与主干已有声明的重叠与复用对照

同题公开结果直接引用；下表另列来源模块未导出的同题私有辅助及其实际处置。

### 公开结果复用对照

| 本 PR 声明 | 主干已有公开声明 | 关系说明 |
| --- | --- | --- |
| `Chan.Proofs.SecondPointCandidatesMirror.firstPoint_mirror` | `Chan.Proofs.DirectionReadersStructure.firstPointWith_mirror` | 主干定理量化任意离开、连接方向读取器及其对偶读取器；本 PR 特化为主干现行 `firstPoint`，证明体直接调用主干 `firstPointWith_mirror` 与 `firstPointWith_main_eq` |
| `Chan.Proofs.SecondPointCandidatesMirror.dualCenter_zZone_hull`（私有辅助，第 113 行） | `Chan.Proofs.InterfaceLaws.zZone_dual` | 证明体直接引用主干公开导出投影 `zZone_dual` |
| `Chan.Proofs.SecondPointCandidatesMirror.gapUp_dualBar`（私有辅助，第 118 行） | `Chan.Proofs.SymmetryBasics.dualBar_gapUp` | 同题公开结果，证明体直接调用 `Chan.Proofs.SymmetryBasics.dualBar_gapUp a b` |
| `Chan.Proofs.SecondPointCandidatesMirror.gapDown_dualBar`（私有辅助，第 122 行） | `Chan.Proofs.SymmetryBasics.dualBar_gapDown` | 同题公开结果，证明体直接调用 `Chan.Proofs.SymmetryBasics.dualBar_gapDown a b` |
| `Chan.Proofs.SecondPointCandidatesCausality.divJudge_prefix_causal` | `Chan.Proofs.DivergenceLimitsSmallToBig.s1_with_divJudge_causal` | 主干定理证明 `firstPointWith .unwired` 的前缀因果性并内联了 `divJudge` 的等式；本 PR 将 `divJudge` 单独提出供 `secondStrengthWith_core_causal` 复用，二者不同题 |
| `Chan.Proofs.SecondPointCandidatesCausality.c1a_empty_tail_at_turn_none` | `Chan.Proofs.DivergenceLimitsSmallToBig.smallDivTriggersBigTurn_empty_tail_false` | 不同题；本 PR 证明体直接复用主干 `smallDivTriggersBigTurn_empty_tail_false` 导出 `cfgC1a` 返回 `none` |
| `Chan.Proofs.SecondPointCandidatesRules.noCap_no_trend` | `Chan.Proofs.DirectionReadersReachability.noCap_firstPoint_false` | 主干定理直接证 `firstPointWith = false`；本 PR 证 `noCapRule` 下每个完成块既非 `.uptrend` 亦非 `.downtrend`，供 `C1a`/`C1b` 的 `oldTrend? = none` 推导复用，二者不同题 |
| `Chan.Proofs.SecondPointCandidatesRules.sameLevel0_d1_c0_c3_c1_none` 等 4 条四规则合取定理 | `Chan.Proofs.DirectionReadersReachability` 的 4 条 `*_firstPoint_false` | 主干定理针对 `firstPointWith`；本 PR 在 `C0` 分量直接调用主干对应 `*_firstPoint_false`，并补齐 `C3`、`C1a`、`C1b` 在 `ℚ` 及同规则动力学前提 `hdyn` 下的合取结论 |
| `Chan.Proofs.SecondPointCandidatesRules.cannotExtract` | `Chan.Proofs.DirectionReadersStructure.tower_seam_alternates` | 不同题；本 PR 证明体直接引用主干 `tower_seam_alternates` 排除 `seamBad d = true` 的分解来自正深度 `firstSegment` 塔 |

### 来源模块未导出的 12 处同题私有辅助对照

下表行号由脚本在提交 `3a06aad51d54aea8056cec71028733f52b336a7a` 与基线 `dc21f39b075fdc0d91ebd3a45318b6e5c2104220` 上逐项提取：

| 本 PR 文件与行号（声明名） | 主干来源模块与行号（声明名） | 处置 |
| --- | --- | --- |
| `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean:41`（`ahead_dual`） | `formal_math/Chan/Proofs/DirectionReadersStructure.lean:187`（`ahead_dual`） | 来源未导出，本文件以私有声明重证，依据 #2604 的补充裁定 |
| `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean:45`（`edge_dual`） | `formal_math/Chan/Proofs/DirectionReadersStructure.lean:191`（`edge_dual`） | 来源未导出，本文件以私有声明重证，依据 #2604 的补充裁定 |
| `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean:49`（`dualCenter_extendsWith`） | `formal_math/Chan/Proofs/DirectionReadersStructure.lean:195`（`dualCenter_extendsWith`） | 来源未导出，本文件以私有声明重证，依据 #2604 的补充裁定 |
| `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean:55`（`decide_eq_of_iff`） | `formal_math/Chan/Proofs/DirectionReadersStructure.lean:201`（`decide_eq_of_iff`） | 来源未导出，本文件以私有声明重证，依据 #2604 的补充裁定 |
| `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean:61`（`dualDecomp_prices?`） | `formal_math/Chan/Proofs/DirectionReadersStructure.lean:207`（`dualDecomp_prices?`） | 来源未导出，本文件以私有声明重证，依据 #2604 的补充裁定 |
| `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean:78`（`dualDecomp_recent`） | `formal_math/Chan/Proofs/DirectionReadersStructure.lean:224`（`dualDecomp_recent`） | 来源未导出，本文件以私有声明重证，依据 #2604 的补充裁定 |
| `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean:88`（`dualDecomp_phaseAt`） | `formal_math/Chan/Proofs/DirectionReadersStructure.lean:234`（`dualDecomp_phaseAt`） | 来源未导出，本文件以私有声明重证，依据 #2604 的补充裁定 |
| `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean:126`（`classifyTrend_dual`） | `formal_math/Chan/Proofs/DirectionReadersStructure.lean:309`（`classifyTrend_dual`） | 来源未导出，本文件以私有声明重证，依据 #2604 的补充裁定 |
| `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean:180`（`any_eq_of_map_eq`） | `formal_math/Chan/Proofs/DirectionReadersStructure.lean:363`（`any_eq_of_map_eq`） | 来源未导出，本文件以私有声明重证，依据 #2604 的补充裁定 |
| `formal_math/Chan/Proofs/SecondPointCandidatesRules.lean:264`（`win_start_stop_aux`） | `formal_math/Chan/Proofs/DirectionReadersReachability.lean:348`（`win_start_stop`） | 来源未导出，本文件以私有声明重证，依据 #2604 的补充裁定 |
| `formal_math/Chan/Proofs/SecondPointCandidatesRules.lean:293`（`zZone_contains_a_aux`） | `formal_math/Chan/Proofs/DirectionReadersReachability.lean:417`（`zZone_contains_a`） | 来源未导出，本文件以私有声明重证，依据 #2604 的补充裁定 |
| `formal_math/Chan/Proofs/SecondPointCandidatesRules.lean:329`（`firstBreakOrExpand?_stop_le_aux`） | `formal_math/Chan/Proofs/DirectionReadersReachability.lean:421`（`firstBreakOrExpand?_stop_le`） | 来源未导出，本文件以私有声明重证，依据 #2604 的补充裁定 |

## 研究稿（4 份文件，56 条）与独审补证（5 份文件，22 条）去向表

下表列 78 条公开定理。材料另有 25 条私有辅助定理，23 条保留私有名；CasesAndWitnesses 的 rsSteps_observed、rsSteps_chronological 分别内联到 mkSubConsolFrame 的 observed、chronological 字段。另省略 AxiomsCheck 的 56 次公理打印及五份补证中合计 6 次类型检查、22 次公理打印。源提交为 `96436e0fb5ea131756ea1af9e655d1eba9536ae1` 与 `221bac0dc6ce93514daeecfd2c369ab62665fdee`。

| 来源 | 原文件 | 原声明或条目 | 去向路径或处置 | 入库声明名或不入库理由 |
| --- | --- | --- | --- | --- |
| 研究 | `Defs.lean` | `Research2597.secondStrengthWith_core_eq` | `formal_math/Chan/Proofs/SecondPointCandidatesDefs.lean` | `Chan.Proofs.SecondPointCandidatesDefs.secondStrengthWith_core_eq` |
| 研究 | `Defs.lean` | `Research2597.c0_eq_main` | `formal_math/Chan/Proofs/SecondPointCandidatesDefs.lean` | `Chan.Proofs.SecondPointCandidatesDefs.c0_eq_main` |
| 研究 | `Defs.lean` | `Research2597.main_none_of_not_firstPoint` | `formal_math/Chan/Proofs/SecondPointCandidatesDefs.lean` | `Chan.Proofs.SecondPointCandidatesDefs.main_none_of_not_firstPoint` |
| 研究 | `Structure.lean` | `Research2597.firstPoint_mirror` | `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean` | `Chan.Proofs.SecondPointCandidatesMirror.firstPoint_mirror` |
| 研究 | `Structure.lean` | `Research2597.completedTurnNoDiv_mirror` | `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean` | `Chan.Proofs.SecondPointCandidatesMirror.completedTurnNoDiv_mirror` |
| 研究 | `Structure.lean` | `Research2597.subFirstAnchor_mirror` | `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean` | `Chan.Proofs.SecondPointCandidatesMirror.subFirstAnchor_mirror` |
| 研究 | `Structure.lean` | `Research2597.morphPullbackAnchor_mirror` | `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean` | `Chan.Proofs.SecondPointCandidatesMirror.morphPullbackAnchor_mirror` |
| 研究 | `Structure.lean` | `Research2597.localTurnAnchor_mirror` | `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean` | `Chan.Proofs.SecondPointCandidatesMirror.localTurnAnchor_mirror` |
| 研究 | `Structure.lean` | `Research2597.secondStrengthCore_mirror` | `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean` | `Chan.Proofs.SecondPointCandidatesMirror.secondStrengthCore_mirror` |
| 研究 | `Structure.lean` | `Research2597.secondStrength_main_mirror` | `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean` | `Chan.Proofs.SecondPointCandidatesMirror.secondStrength_main_mirror` |
| 研究 | `Structure.lean` | `Research2597.secondStrengthWith_mirror_of_anchor` | `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean` | `Chan.Proofs.SecondPointCandidatesMirror.secondStrengthWith_mirror_of_anchor` |
| 研究 | `Structure.lean` | `Research2597.realConsolRetestJudge_causal` | `formal_math/Chan/Proofs/SecondPointCandidatesCausality.lean` | `Chan.Proofs.SecondPointCandidatesCausality.realConsolRetestJudge_causal` |
| 研究 | `Structure.lean` | `Research2597.divJudge_prefix_causal` | `formal_math/Chan/Proofs/SecondPointCandidatesCausality.lean` | `Chan.Proofs.SecondPointCandidatesCausality.divJudge_prefix_causal` |
| 研究 | `Structure.lean` | `Research2597.secondStrengthWith_core_causal` | `formal_math/Chan/Proofs/SecondPointCandidatesCausality.lean` | `Chan.Proofs.SecondPointCandidatesCausality.secondStrengthWith_core_causal` |
| 研究 | `Structure.lean` | `Research2597.c2b_prefix_causal` | `formal_math/Chan/Proofs/SecondPointCandidatesCausality.lean` | `Chan.Proofs.SecondPointCandidatesCausality.c2b_prefix_causal` |
| 研究 | `Structure.lean` | `Research2597.smallDivTriggersBigTurn_false_of_oldTrend_none` | `formal_math/Chan/Proofs/SecondPointCandidatesCausality.lean` | `Chan.Proofs.SecondPointCandidatesCausality.smallDivTriggersBigTurn_false_of_oldTrend_none` |
| 研究 | `Structure.lean` | `Research2597.turnWithoutSameLevelDiv_false_of_oldTrend_none` | `formal_math/Chan/Proofs/SecondPointCandidatesCausality.lean` | `Chan.Proofs.SecondPointCandidatesCausality.turnWithoutSameLevelDiv_false_of_oldTrend_none` |
| 研究 | `Structure.lean` | `Research2597.c1a_empty_tail_at_turn_none` | `formal_math/Chan/Proofs/SecondPointCandidatesCausality.lean` | `Chan.Proofs.SecondPointCandidatesCausality.c1a_empty_tail_at_turn_none` |
| 研究 | `Structure.lean` | `Research2597.c1a_c1b_no_post_turn_block_none` | `formal_math/Chan/Proofs/SecondPointCandidatesCausality.lean` | `Chan.Proofs.SecondPointCandidatesCausality.c1a_c1b_no_post_turn_block_none` |
| 研究 | `Structure.lean` | `Research2597.firstPoint_implies_completedTurnNoDiv` | `formal_math/Chan/Proofs/SecondPointCandidatesAgreement.lean` | `Chan.Proofs.SecondPointCandidatesAgreement.firstPoint_implies_completedTurnNoDiv` |
| 研究 | `Structure.lean` | `Research2597.firstPoint_implies_localTurnAnchor` | `formal_math/Chan/Proofs/SecondPointCandidatesAgreement.lean` | `Chan.Proofs.SecondPointCandidatesAgreement.firstPoint_implies_localTurnAnchor` |
| 研究 | `Structure.lean` | `Research2597.firstPoint_implies_recent_some` | `formal_math/Chan/Proofs/SecondPointCandidatesAgreement.lean` | `Chan.Proofs.SecondPointCandidatesAgreement.firstPoint_implies_recent_some` |
| 研究 | `Structure.lean` | `Research2597.c6_eq_main_of_firstPoint` | `formal_math/Chan/Proofs/SecondPointCandidatesAgreement.lean` | `Chan.Proofs.SecondPointCandidatesAgreement.c6_eq_main_of_firstPoint` |
| 研究 | `Structure.lean` | `Research2597.c5a_eq_main_of_firstPoint_and_retest` | `formal_math/Chan/Proofs/SecondPointCandidatesAgreement.lean` | `Chan.Proofs.SecondPointCandidatesAgreement.c5a_eq_main_of_firstPoint_and_retest` |
| 研究 | `Structure.lean` | `Research2597.c3_eq_main_of_firstPoint_and_retest` | `formal_math/Chan/Proofs/SecondPointCandidatesAgreement.lean` | `Chan.Proofs.SecondPointCandidatesAgreement.c3_eq_main_of_firstPoint_and_retest` |
| 研究 | `Structure.lean` | `Research2597.c4a_eq_main_of_firstPoint_and_pullback` | `formal_math/Chan/Proofs/SecondPointCandidatesAgreement.lean` | `Chan.Proofs.SecondPointCandidatesAgreement.c4a_eq_main_of_firstPoint_and_pullback` |
| 研究 | `Structure.lean` | `Research2597.c2aPos_eq_main_of_firstPoint_and_subFirst` | `formal_math/Chan/Proofs/SecondPointCandidatesAgreement.lean` | `Chan.Proofs.SecondPointCandidatesAgreement.c2aPos_eq_main_of_firstPoint_and_subFirst` |
| 研究 | `Structure.lean` | `Research2597.secondStrengthCombined_eq_main_of_some` | `formal_math/Chan/Proofs/SecondPointCandidatesAgreement.lean` | `Chan.Proofs.SecondPointCandidatesAgreement.secondStrengthCombined_eq_main_of_some` |
| 研究 | `Structure.lean` | `Research2597.secondPointCore_requireTransition_phase` | `formal_math/Chan/Proofs/SecondPointCandidatesAgreement.lean` | `Chan.Proofs.SecondPointCandidatesAgreement.secondPointCore_requireTransition_phase` |
| 研究 | `Structure.lean` | `Research2597.secondPointWith_requireTransition_phase` | `formal_math/Chan/Proofs/SecondPointCandidatesAgreement.lean` | `Chan.Proofs.SecondPointCandidatesAgreement.secondPointWith_requireTransition_phase` |
| 研究 | `Structure.lean` | `Research2597.secondPointCore_requireTransition_disjoint_thirdPoint` | `formal_math/Chan/Proofs/SecondPointCandidatesAgreement.lean` | `Chan.Proofs.SecondPointCandidatesAgreement.secondPointCore_requireTransition_disjoint_thirdPoint` |
| 研究 | `Structure.lean` | `Research2597.secondPointCore_requireTransition_disjoint_oscillationPoint` | `formal_math/Chan/Proofs/SecondPointCandidatesAgreement.lean` | `Chan.Proofs.SecondPointCandidatesAgreement.secondPointCore_requireTransition_disjoint_oscillationPoint` |
| 研究 | `Structure.lean` | `Research2597.secondPointWith_requireTransition_disjoint_third_and_osc` | `formal_math/Chan/Proofs/SecondPointCandidatesAgreement.lean` | `Chan.Proofs.SecondPointCandidatesAgreement.secondPointWith_requireTransition_disjoint_third_and_osc` |
| 研究 | `Structure.lean` | `Research2597.c2_depth0_none` | `formal_math/Chan/Proofs/SecondPointCandidatesAgreement.lean` | `Chan.Proofs.SecondPointCandidatesAgreement.c2_depth0_none` |
| 研究 | `Structure.lean` | `Research2597.completedTurnNoDiv_implies_firstPointWith_true` | `formal_math/Chan/Proofs/SecondPointCandidatesRules.lean` | `Chan.Proofs.SecondPointCandidatesRules.completedTurnNoDiv_implies_firstPointWith_true` |
| 研究 | `Structure.lean` | `Research2597.noCap_no_trend` | `formal_math/Chan/Proofs/SecondPointCandidatesRules.lean` | `Chan.Proofs.SecondPointCandidatesRules.noCap_no_trend` |
| 研究 | `Structure.lean` | `Research2597.sameLevel0_d1_c0_c3_c1_none` | `formal_math/Chan/Proofs/SecondPointCandidatesRules.lean` | `Chan.Proofs.SecondPointCandidatesRules.sameLevel0_d1_c0_c3_c1_none` |
| 研究 | `Structure.lean` | `Research2597.sameLevelSearchLead0_d1_c0_c3_c1_none` | `formal_math/Chan/Proofs/SecondPointCandidatesRules.lean` | `Chan.Proofs.SecondPointCandidatesRules.sameLevelSearchLead0_d1_c0_c3_c1_none` |
| 研究 | `Structure.lean` | `Research2597.sameLevelSearchLead1_d1_c0_c3_c1_none` | `formal_math/Chan/Proofs/SecondPointCandidatesRules.lean` | `Chan.Proofs.SecondPointCandidatesRules.sameLevelSearchLead1_d1_c0_c3_c1_none` |
| 研究 | `Structure.lean` | `Research2597.noCap_c0_c3_c1_none` | `formal_math/Chan/Proofs/SecondPointCandidatesRules.lean` | `Chan.Proofs.SecondPointCandidatesRules.noCap_c0_c3_c1_none` |
| 研究 | `Structure.lean` | `Research2597.sameRule_c2a_none_on_three_rules` | `formal_math/Chan/Proofs/SecondPointCandidatesRules.lean` | `Chan.Proofs.SecondPointCandidatesRules.sameRule_c2a_none_on_three_rules` |
| 研究 | `CasesAndWitnesses.lean` | `Research2597.eval_T1a_053_smallToBig_and_c1_flip` | `formal_math/ChanTest/Fm2597SmallToBigWitnesses.lean` | `ChanTest.Fm2597SmallToBigWitnesses.eval_T1a_053_smallToBig_and_c1_flip` |
| 研究 | `CasesAndWitnesses.lean` | `Research2597.eval_T1b_below_center` | `formal_math/ChanTest/Fm2597SmallToBigWitnesses.lean` | `ChanTest.Fm2597SmallToBigWitnesses.eval_T1b_below_center` |
| 研究 | `CasesAndWitnesses.lean` | `Research2597.eval_T2_break_with_consolDiv` | `formal_math/ChanTest/Fm2597SmallToBigWitnesses.lean` | `ChanTest.Fm2597SmallToBigWitnesses.eval_T2_break_with_consolDiv` |
| 研究 | `CasesAndWitnesses.lean` | `Research2597.eval_T5_break_without_consolDiv_split` | `formal_math/ChanTest/Fm2597SmallToBigWitnesses.lean` | `ChanTest.Fm2597SmallToBigWitnesses.eval_T5_break_without_consolDiv_split` |
| 研究 | `CasesAndWitnesses.lean` | `Research2597.eval_T6_strongest_and_third_relation` | `formal_math/ChanTest/Fm2597SmallToBigWitnesses.lean` | `ChanTest.Fm2597SmallToBigWitnesses.eval_T6_strongest_and_third_relation` |
| 研究 | `CasesAndWitnesses.lean` | `Research2597.eval_T3_072_pure_morphology` | `formal_math/ChanTest/Fm2597CasesAndReachWitnesses.lean` | `ChanTest.Fm2597CasesAndReachWitnesses.eval_T3_072_pure_morphology` |
| 研究 | `CasesAndWitnesses.lean` | `Research2597.eval_T4_101_oscillation_eliminates_noPhase` | `formal_math/ChanTest/Fm2597CasesAndReachWitnesses.lean` | `ChanTest.Fm2597CasesAndReachWitnesses.eval_T4_101_oscillation_eliminates_noPhase` |
| 研究 | `CasesAndWitnesses.lean` | `Research2597.eval_T7_054_depth0_no_prior_center` | `formal_math/ChanTest/Fm2597CasesAndReachWitnesses.lean` | `ChanTest.Fm2597CasesAndReachWitnesses.eval_T7_054_depth0_no_prior_center` |
| 研究 | `CasesAndWitnesses.lean` | `Research2597.wit_shortest_3seg_c5a_vs_c6` | `formal_math/ChanTest/Fm2597CasesAndReachWitnesses.lean` | `ChanTest.Fm2597CasesAndReachWitnesses.wit_shortest_3seg_c5a_vs_c6` |
| 研究 | `CasesAndWitnesses.lean` | `Research2597.wit_reach_four_rules_c2b_c4a_c5a_c6` | `formal_math/ChanTest/Fm2597CasesAndReachWitnesses.lean` | `ChanTest.Fm2597CasesAndReachWitnesses.wit_reach_four_rules_c2b_c4a_c5a_c6` |
| 研究 | `CasesAndWitnesses.lean` | `Research2597.wit_reach_sameLevelSearchLead1_c2a_sameRule` | `formal_math/ChanTest/Fm2597CasesAndReachWitnesses.lean` | `ChanTest.Fm2597CasesAndReachWitnesses.wit_reach_sameLevelSearchLead1_c2a_sameRule` |
| 研究 | `CasesAndWitnesses.lean` | `Research2597.wit_div_c2b_vs_c2a_single_center_sub` | `formal_math/ChanTest/Fm2597CasesAndReachWitnesses.lean` | `ChanTest.Fm2597CasesAndReachWitnesses.wit_div_c2b_vs_c2a_single_center_sub` |
| 研究 | `CasesAndWitnesses.lean` | `Research2597.wit_div_c3_vs_c2a_c5a` | `formal_math/ChanTest/Fm2597CasesAndReachWitnesses.lean` | `ChanTest.Fm2597CasesAndReachWitnesses.wit_div_c3_vs_c2a_c5a` |
| 研究 | `CasesAndWitnesses.lean` | `Research2597.wit_div_c3_vs_c2_no_sub` | `formal_math/ChanTest/Fm2597CasesAndReachWitnesses.lean` | `ChanTest.Fm2597CasesAndReachWitnesses.wit_div_c3_vs_c2_no_sub` |
| 研究 | `CasesAndWitnesses.lean` | `Research2597.wit_combined_c0_plus_c5a` | `formal_math/ChanTest/Fm2597CasesAndReachWitnesses.lean` | `ChanTest.Fm2597CasesAndReachWitnesses.wit_combined_c0_plus_c5a` |
| 研究 | `AxiomsCheck.lean` | 导入三个研究模块后打印全部 56 条公开定理的公理依赖，无公开定理 | 不入库 | 研究期公理抽查脚本；主干第 5 步源码形状门限制非白名单 `#print axioms`，第 7 步 `env` 检查已覆盖包内各模块公理闭包 |
| 独审 | `Audit2597.lean` | `Audit2597.startTwo` | `formal_math/ChanTest/Fm2597AuditCandidatesWitnesses.lean` | `ChanTest.Fm2597AuditCandidatesWitnesses.startTwo` |
| 独审 | `Audit2597.lean` | `Audit2597.allWith_needPrior` | `formal_math/Chan/Proofs/SecondPointCandidatesDefs.lean` | `Chan.Proofs.SecondPointCandidatesDefs.allWith_needPrior` |
| 独审 | `Audit2597.lean` | `Audit2597.independentAnchors` | `formal_math/ChanTest/Fm2597AuditCandidatesWitnesses.lean` | `ChanTest.Fm2597AuditCandidatesWitnesses.independentAnchors` |
| 独审 | `Audit2597.lean` | `Audit2597.gapAnchorChoice` | `formal_math/ChanTest/Fm2597AuditCandidatesWitnesses.lean` | `ChanTest.Fm2597AuditCandidatesWitnesses.gapAnchorChoice` |
| 独审 | `Audit2597.lean` | `Audit2597.originIsNotEnough` | `formal_math/ChanTest/Fm2597AuditCandidatesWitnesses.lean` | `ChanTest.Fm2597AuditCandidatesWitnesses.originIsNotEnough` |
| 独审 | `Audit2597.lean` | `Audit2597.hdynMatters` | `formal_math/ChanTest/Fm2597AuditCandidatesWitnesses.lean` | `ChanTest.Fm2597AuditCandidatesWitnesses.hdynMatters` |
| 独审 | `Audit2597.lean` | `Audit2597.localNotAtOrigin` | `formal_math/ChanTest/Fm2597AuditCandidatesWitnesses.lean` | `ChanTest.Fm2597AuditCandidatesWitnesses.localNotAtOrigin` |
| 独审 | `Audit2597.lean` | `Audit2597.firstTrueWeak` | `formal_math/ChanTest/Fm2597AuditCandidatesWitnesses.lean` | `ChanTest.Fm2597AuditCandidatesWitnesses.firstTrueWeak` |
| 独审 | `Audit2597.lean` | `Audit2597.badSeams` | `formal_math/ChanTest/Fm2597AuditCandidatesWitnesses.lean` | `ChanTest.Fm2597AuditCandidatesWitnesses.badSeams` |
| 独审 | `Audit2597.lean` | `Audit2597.cannotExtract` | `formal_math/Chan/Proofs/SecondPointCandidatesRules.lean` | `Chan.Proofs.SecondPointCandidatesRules.cannotExtract` |
| 独审 | `Compatibility2597.lean` | `Audit2597.existingInputs` | `formal_math/ChanTest/Fm2597AuditPhaseAndCompatWitnesses.lean` | `ChanTest.Fm2597AuditPhaseAndCompatWitnesses.existingInputs` |
| 独审 | `Compatibility2597.lean` | `Audit2597.combinedOnFirst` | `formal_math/Chan/Proofs/SecondPointCandidatesAgreement.lean` | `Chan.Proofs.SecondPointCandidatesAgreement.combinedOnFirst` |
| 独审 | `Compatibility2597.lean` | `Audit2597.combinedPartition` | `formal_math/Chan/Proofs/SecondPointCandidatesAgreement.lean` | `Chan.Proofs.SecondPointCandidatesAgreement.combinedPartition` |
| 独审 | `Gates2597.lean` | `Audit2597.c4aRejectsBreak` | `formal_math/Chan/Proofs/SecondPointCandidatesAgreement.lean` | `Chan.Proofs.SecondPointCandidatesAgreement.c4aRejectsBreak` |
| 独审 | `Gates2597.lean` | `Audit2597.c5aFiltersC6` | `formal_math/Chan/Proofs/SecondPointCandidatesAgreement.lean` | `Chan.Proofs.SecondPointCandidatesAgreement.c5aFiltersC6` |
| 独审 | `Gates2597.lean` | `Audit2597.nonemptyMirror` | `formal_math/ChanTest/Fm2597AuditCandidatesWitnesses.lean` | `ChanTest.Fm2597AuditCandidatesWitnesses.nonemptyMirror` |
| 独审 | `Matrix2597.lean` | `Audit2597.allRows` | `formal_math/ChanTest/Fm2597AuditCandidatesWitnesses.lean` | `ChanTest.Fm2597AuditCandidatesWitnesses.allRows` |
| 独审 | `Matrix2597.lean` | `Audit2597.smallerAtEnd` | `formal_math/ChanTest/Fm2597AuditCandidatesWitnesses.lean` | `ChanTest.Fm2597AuditCandidatesWitnesses.smallerAtEnd` |
| 独审 | `Matrix2597.lean` | `Audit2597.contextsAreIndependent` | `formal_math/ChanTest/Fm2597AuditCandidatesWitnesses.lean` | `ChanTest.Fm2597AuditCandidatesWitnesses.contextsAreIndependent` |
| 独审 | `Matrix2597.lean` | `Audit2597.noneEvenAfterFirst` | `formal_math/ChanTest/Fm2597AuditCandidatesWitnesses.lean` | `ChanTest.Fm2597AuditCandidatesWitnesses.noneEvenAfterFirst` |
| 独审 | `Matrix2597.lean` | `Audit2597.t1aPriceAndT4Phases` | `formal_math/ChanTest/Fm2597AuditCandidatesWitnesses.lean` | `ChanTest.Fm2597AuditCandidatesWitnesses.t1aPriceAndT4Phases` |
| 独审 | `Phase2597.lean` | `Audit2597.extractedPhase` | `formal_math/ChanTest/Fm2597AuditPhaseAndCompatWitnesses.lean` | `ChanTest.Fm2597AuditPhaseAndCompatWitnesses.extractedPhase` |
| 独审 | `Audit2597.lean` | 6 条 `#check` 与 10 条 `#print axioms` 调试命令 | 不入库 | 研究审计期类型与公理打印命令；主干第 5 步源码形状门限制非白名单 `#print axioms`，第 7 步 `env` 核验公理闭包 |
| 独审 | `Compatibility2597.lean` | 3 条 `#print axioms` 调试命令 | 不入库 | 同上，由主干第 7 步 `env` 核验公理闭包 |
| 独审 | `Gates2597.lean` | 3 条 `#print axioms` 调试命令 | 不入库 | 同上，由主干第 7 步 `env` 核验公理闭包 |
| 独审 | `Matrix2597.lean` | 5 条 `#print axioms` 调试命令（其中第 58 行 1 条位于后续 2 条定理之前） | 不入库 | 同上，由主干第 7 步 `env` 核验公理闭包 |
| 独审 | `Phase2597.lean` | 1 条 `#print axioms` 调试命令 | 不入库 | 同上，由主干第 7 步 `env` 核验公理闭包 |

### 25 条私有辅助定理去向表

下表对应第一轮核验 `私有定理去向.md`，去向行号已由脚本在提交 `3a06aad51d54aea8056cec71028733f52b336a7a` 上逐项复核（23 条保留私有名，2 条内联为字段证明，不计入 78 条公开定理）：

| 来源 | 去向 |
| --- | --- |
| `Compatibility2597.lean:18:stageAfterTwo` | `formal_math/Chan/Proofs/SecondPointCandidatesAgreement.lean:362:stageAfterTwo` |
| `Structure.lean:29:ahead_dual` | `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean:41:ahead_dual` |
| `Structure.lean:33:edge_dual` | `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean:45:edge_dual` |
| `Structure.lean:37:dualCenter_extendsWith` | `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean:49:dualCenter_extendsWith` |
| `Structure.lean:43:decide_eq_of_iff` | `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean:55:decide_eq_of_iff` |
| `Structure.lean:49:dualDecomp_prices?` | `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean:61:dualDecomp_prices?` |
| `Structure.lean:66:dualDecomp_recent` | `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean:78:dualDecomp_recent` |
| `Structure.lean:76:dualDecomp_phaseAt` | `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean:88:dualDecomp_phaseAt` |
| `Structure.lean:101:dualCenter_zZone_hull` | `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean:113:dualCenter_zZone_hull` |
| `Structure.lean:106:gapUp_dualBar` | `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean:118:gapUp_dualBar` |
| `Structure.lean:110:gapDown_dualBar` | `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean:122:gapDown_dualBar` |
| `Structure.lean:114:classifyTrend_dual` | `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean:126:classifyTrend_dual` |
| `Structure.lean:168:any_eq_of_map_eq` | `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean:180:any_eq_of_map_eq` |
| `Structure.lean:185:firstExit_dual` | `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean:197:firstExit_dual` |
| `Structure.lean:1245:rank_none_implies_completed_nil` | `formal_math/Chan/Proofs/SecondPointCandidatesRules.lean:56:rank_none_implies_completed_nil` |
| `Structure.lean:1265:no_trend_completed_implies_completedTurnNoDiv_false` | `formal_math/Chan/Proofs/SecondPointCandidatesRules.lean:76:no_trend_completed_implies_completedTurnNoDiv_false` |
| `Structure.lean:1287:no_trend_completed_implies_oldTrend_none` | `formal_math/Chan/Proofs/SecondPointCandidatesRules.lean:98:no_trend_completed_implies_oldTrend_none` |
| `Structure.lean:1362:sameLevel_atDepth_no_trend` | `formal_math/Chan/Proofs/SecondPointCandidatesRules.lean:174:sameLevel_atDepth_no_trend` |
| `Structure.lean:1397:sameLevelSearchLead_atDepth_no_trend` | `formal_math/Chan/Proofs/SecondPointCandidatesRules.lean:208:sameLevelSearchLead_atDepth_no_trend` |
| `Structure.lean:1453:win_start_stop_aux` | `formal_math/Chan/Proofs/SecondPointCandidatesRules.lean:264:win_start_stop_aux` |
| `Structure.lean:1482:zZone_contains_a_aux` | `formal_math/Chan/Proofs/SecondPointCandidatesRules.lean:293:zZone_contains_a_aux` |
| `Structure.lean:1518:firstBreakOrExpand?_stop_le_aux` | `formal_math/Chan/Proofs/SecondPointCandidatesRules.lean:329:firstBreakOrExpand?_stop_le_aux` |
| `Structure.lean:1800:c1_none_of_no_trend_at_depth` | `formal_math/Chan/Proofs/SecondPointCandidatesRules.lean:611:c1_none_of_no_trend_at_depth` |
| `CasesAndWitnesses.lean:926:rsSteps_observed` | `formal_math/ChanTest/Fm2597CasesAndReachWitnesses.lean:345:mkSubConsolFrame.observed`（字段内联证明） |
| `CasesAndWitnesses.lean:934:rsSteps_chronological` | `formal_math/ChanTest/Fm2597CasesAndReachWitnesses.lean:355:mkSubConsolFrame.chronological`（字段内联证明） |

## 历史记录：首次提交（`f91b3d5849d928479d208386f020ca1337db854e`）时的绑定与七步闸门读数

以下为第一次提交时的历史实测记录（在独立检出 `/Volumes/AgentStorage/fm/work/fm-pre-2604-land/repo` 与 Orb 原生 btrfs 独占依赖副本上执行 `formal_math/verification/runner/run.py`，角色 `proof`，验证完毕后已删除临时依赖副本）：

- 开工时主干提交：`dacdab9ead1f96e4abd55bf39a8cc9207fd17d37`
- 第一次提交时的基线提交：`922986af6a5e4fe707e261bd48fec89e9b8a0c7c`
- 第一次提交时的分支提交：`f91b3d5849d928479d208386f020ca1337db854e`（9 个文件，+4409/-0 行）
- `git diff 922986af6a5e4fe707e261bd48fec89e9b8a0c7c f91b3d5849d928479d208386f020ca1337db854e | git patch-id --stable`：`c7dc1715934cc1debc7b2d8c0e2c25e991b3fd15 0000000000000000000000000000000000000000`
- 声明锁差分：`git diff 922986af6a5e4fe707e261bd48fec89e9b8a0c7c f91b3d5849d928479d208386f020ca1337db854e -- formal_math/statement-lock.json` 为空（0 行变更）
- 七步闸门退出码：`0`

```text
FM MODE baseline trusted=922986af6a5e4fe707e261bd48fec89e9b8a0c7c base=922986af6a5e4fe707e261bd48fec89e9b8a0c7c head=f91b3d5849d928479d208386f020ca1337db854e 受信代码取自基线
FM RUNNER blob=ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0 from=922986af6a5e4fe707e261bd48fec89e9b8a0c7c:formal_math/verification/runner/run.py
FM STEP 1 precheck GREEN 0.6s role=proof
FM STEP 2 fetch GREEN 1.4s 受信 840 个文件，内容 141 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树
FM STEP 3 auditor GREEN 4.8s binary=/var/tmp/fm-2604-work-run5/trusted/verification/auditor/.lake/build/bin/fm_audit sha256=f77bbec2275b612ee38f98d91f4c0e1a9cfc9f928c9cad94a716202badb11369
FM STEP 4 headers GREEN 0.1s 141 个文件头
FM STEP 5 shape GREEN 141.3s 141 个文件分 36 组库导入，5888 条命令，130 个派生目标类节点；传递闭包 3428 个模块（含工具链）；1764 个外部模块通过 Lake 只读缓存核验
FM STEP 6 build GREEN 93.7s 141 个模块都有产物，.lake 全部目录项合乎形状表
FM STEP 7 env GREEN 6.0s 141 个模块，3564 条锁行
FM RESULT GREEN 七步全绿
```

## 第一轮核验与返修

### 第一轮非作者核验记录

- 核验绑定：`head_sha = f91b3d5849d928479d208386f020ca1337db854e`，`base_sha = 922986af6a5e4fe707e261bd48fec89e9b8a0c7c`，`base_branch = main`，`git patch-id --stable = c7dc1715934cc1debc7b2d8c0e2c25e991b3fd15`
- 核验裁定：`BLOCK`（阻塞项 7 处，备注 2 条）
- 报告镜像：分支 `wip/fm-pre-research-mirror`，提交 `3ffddf3df5ab860c52cc860cbdcd01e8acf6003f`，路径 `pre-research/fm-pre-verify-2610-r1/`

### 返修与追平合并提交

- 返修提交：`5dc844ce97fac1e413835bb1f2358823f597f49b`（改动 6 个文件，+56/-61 行；可由 `git show --numstat --format= 5dc844ce97fac1e413835bb1f2358823f597f49b` 复核）：
  - `formal_math/Chan/Proofs/SecondPointCandidatesCausality.lean`：+16/-17 行
  - `formal_math/Chan/Proofs/SecondPointCandidatesDefs.lean`：+5/-6 行
  - `formal_math/Chan/Proofs/SecondPointCandidatesMirror.lean`：+5/-4 行
  - `formal_math/Chan/Proofs/SecondPointCandidatesRules.lean`：+2/-2 行
  - `formal_math/ChanTest/Fm2597AuditCandidatesWitnesses.lean`：+26/-30 行
  - `formal_math/ChanTest/Fm2597SmallToBigWitnesses.lean`：+2/-2 行
- 追平合并提交：`3a06aad51d54aea8056cec71028733f52b336a7a`（`--no-ff` 合并 `origin/main`）
  - 第一父：`5dc844ce97fac1e413835bb1f2358823f597f49b`
  - 第二父：`dc21f39b075fdc0d91ebd3a45318b6e5c2104220`

### 返修后绑定与七步闸门实跑读数

以下读数在提交 `3a06aad51d54aea8056cec71028733f52b336a7a`（基线 `dc21f39b075fdc0d91ebd3a45318b6e5c2104220`）上于 Orb 原生 btrfs 独占依赖副本实跑获得，跑完已清理临时目录：

- `git diff dc21f39b075fdc0d91ebd3a45318b6e5c2104220 3a06aad51d54aea8056cec71028733f52b336a7a | git patch-id --stable`：`14593a383f6ef4d0ec6dcefacd25f8d3c249c734 0000000000000000000000000000000000000000`
- `git diff --shortstat dc21f39b075fdc0d91ebd3a45318b6e5c2104220 3a06aad51d54aea8056cec71028733f52b336a7a`：`9 files changed, 4404 insertions(+)`（0 行删除，最大单文件 836 行）
- `git diff dc21f39b075fdc0d91ebd3a45318b6e5c2104220 3a06aad51d54aea8056cec71028733f52b336a7a -- formal_math/statement-lock.json`：0 字节（0 行变更）
- 七步闸门退出码：`0`

```text
FM MODE baseline trusted=dc21f39b075fdc0d91ebd3a45318b6e5c2104220 base=dc21f39b075fdc0d91ebd3a45318b6e5c2104220 head=3a06aad51d54aea8056cec71028733f52b336a7a 受信代码取自基线
FM RUNNER blob=ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0 from=dc21f39b075fdc0d91ebd3a45318b6e5c2104220:formal_math/verification/runner/run.py
FM STEP 1 precheck GREEN 0.7s role=proof
FM STEP 2 fetch GREEN 1.4s 受信 840 个文件，内容 141 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树
FM STEP 3 auditor GREEN 4.8s binary=/var/tmp/fm-2604-r2-work/trusted/verification/auditor/.lake/build/bin/fm_audit sha256=f77bbec2275b612ee38f98d91f4c0e1a9cfc9f928c9cad94a716202badb11369
FM STEP 4 headers GREEN 0.1s 141 个文件头
FM STEP 5 shape GREEN 141.2s 141 个文件分 37 组库导入，5888 条命令，130 个派生目标类节点；传递闭包 3428 个模块（含工具链）；1764 个外部模块通过 Lake 只读缓存核验
FM STEP 6 build GREEN 96.1s 141 个模块都有产物，.lake 全部目录项合乎形状表
FM STEP 7 env GREEN 5.9s 141 个模块，3564 条锁行
FM RESULT GREEN 七步全绿
```

复核命令提示：可用 `git diff --numstat dc21f39b075fdc0d91ebd3a45318b6e5c2104220 3a06aad51d54aea8056cec71028733f52b336a7a` 核对 9 个文件与 4404 行；可用 `git diff --name-only dc21f39b075fdc0d91ebd3a45318b6e5c2104220 3a06aad51d54aea8056cec71028733f52b336a7a | xargs -I{} sh -c 'echo "$(grep -c "^theorem " {}) {}"'` 核对各文件公开定理数（合计 78 条）。

## 第二轮核验（主控 Claude Fable 5.2 补记）

- 第二轮非作者核验（`gpt-6.2-astra`）的对象：头 `3a06aad51d54aea8056cec71028733f52b336a7a`，基线 `dc21f39b075fdc0d91ebd3a45318b6e5c2104220`，`patch_id` `14593a383f6ef4d0ec6dcefacd25f8d3c249c734`。裁定 `BLOCK`，阻塞项一处，在本正文概述一段的末句（把 `cfgC4a`、`cfgC4b`、`cfgC5b` 也归进了并列候选，与 #2597 结论不符）；源码无阻塞项，七步闸门退出码 0。记录：分支 `wip/fm-pre-research-mirror` 提交 `9e213271a77e705cc6bfc524361462ea68ca55de` 的 `pre-research/fm-pre-verify-2610-r2/核验.md`。
- 该句已按核验给的文字替换，分支未再改动。

作者模型：gemini-4-neon（「第二轮核验」一节与概述末句的订正由主控 Claude Fable 5.2 所作）。
