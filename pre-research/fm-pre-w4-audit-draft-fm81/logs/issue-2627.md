[task] FM-81 审计线：基底构造（B-6 至 B-9）
Part of #2293

## 目标

审计线 FM-81：基底构造，清单 B 的 B-6 至 B-9。总计划第 2.4 节 MA 一行：审计线在所审对象的声明锁定之后全程并行。计划附录第二节：FM-80 至 FM-85 的反例搜索从批 1 起跑，入库随被审模块。本票把这几组里该有机检反例、分离见证或判例记录的条目补齐，并把各组在 `formal_math/formalization.yaml` 的审核状态登记到位。

总计划第 5.2 节给本票的例外：`081:30` 的数据要有来源，否则标不可回归。

## 范围

来源：总计划第 2.4、2.5、5.2 节（本机 `/home/workspace/fm/FM-MASTER-PLAN-v2.md`，SHA-256 `051c25e62759ac4a01204dec6e3d054d334dd08cc717e677989e67e54c48447b`）；#2296 计划附录 r2（本机 `/home/workspace/fm/w2-2296-plan-appendix.md`，SHA-256 `881a1cc7673c7d9462ee6eb90cf8ab38b7f5e488a439140b05f2b5bff9633292`，该附录自述是规划稿，待证对象是目标，不是已证事实）。

各组的主题与处置（总计划第 1.2 节），以及 #2296 封闸审计给的现状分类（照录 #2598 第 1 项；该票写明数字与分类出自审计报告，做之前逐项复核）：

| 组 | 主题 | 封闸审计的分类 |
|---|---|---|
| B-6 | 线段三处不闭合 | 只有修复 |
| B-7 | 笔的取舍与两套并行 | 反例与修复都有 |
| B-8 | 精度与数据 | 只有修复 |
| B-9 | 折线在端点非极值时断开 | 反例与修复都有 |

计划附录第七节列的本票条目（#2296 那一轮裁定带来的，是目标，不是已证事实）：

1. 两个字面命题之否定。
2. 主线与字面版在撤销次序上的分离。
3. P1-1 与 P1-2 的分离见证。

所审模块 M0、M4、M10、M12、M13（总计划第 1.2 节的落点栏）。

## 与 #2598 的关系

#2598（冻结差额清单）第 1 项「46 组的机检反例与修复补齐」与第 2 项「30 组实际审核状态为空、目标为已分离的登记」写明做的时候按项拆子票。本票承接这两项里落在本票各组的部分；#2598 的其余五项不在本票。

## 做法

1. **逐组对照主干。** 对每一组与附录的每个条目，查主干 `Chan/Audit/Literal`、`Chan/Audit/Math`、`Chan/Audit/Separation`、`ChanTest` 与两份台账里已有什么，给出逐条表：已有（全限定名）、缺、性质上不适用（写理由）。封闸审计报告在分支 `wip/fm-pre-research-mirror` 提交 `c0b5fc9289ed89dd1a59c8eb5ca220a1c1f244ae` 的 `pre-research/fm-pre-2296-seal-audit/`。
2. **补缺。** 缺的条目由主控写成 Lean 陈述：具体输入上的内核判例，或一般的否证定理。见证的输入要从构造出的行情或段表经主干定义算出，不用自由布尔或自由数值顶替（#2598 第 3 项点名的那类对照不算数）。
3. **非作者核验。** 封闭清单：见证能否编译；它说明的是否就是该条目所称的分离或否定；输入是否如第 2 步所要求；引文课行号是否逐字、归属是否正确。
4. **入库。** 见证进 `Chan/Audit/Math`、`Chan/Audit/Separation`、`Chan/Audit/Cases` 或 `ChanTest`，分支角色 `audit`；随被审模块的证明票合批送审。要新增或改动 `Chan/Audit/Literal` 的字面版声明时，走 `decl` 角色的 PR 与非作者声明评审，只增不改。
5. **登记。** `formalization.yaml` 的 `audit_status` 与 `HISTORY.md` 由 `decl` 角色的收尾 PR 更新。

## 验收

- 本票每一组与附录每个条目有结论：已入库（全限定名）、性质上不适用（理由）、或未决（写明缺什么）。
- 入库 PR 的七步闸门通过；非作者独立核验给出绑定 `head_sha`、`base_sha`、`base_branch` 与 `git patch-id --stable` 的 `PASS` 或 `PASS+NOTES` 后，由主控按 `.agents/playbooks/shipping.md` 合入。
- 关票前发结论对账评论（起草、非作者核对、发布）。

## 依赖

总计划第 5.2 节：依赖 #2296（已关闭）与所审模块的声明锁。条目的入库时点随被审模块所在批次。

## 第 1 步清点回报（Mac，`gemini-4-neon`，只读清点，未编译）

以下是清点工位的回报原文中与本票有关的部分（本票各组的逐组表、三张票合在一起的附录条目表、未核实、计数）。主控没有逐条复核；据此补缺立项时再逐项核。回报里说它读不到计划附录原文，因此 #2627 附录条目 1 记为疑似、条目 3 的 P1-1 与 P1-2 没有解出指代，这两处由主控对照附录与裁定书补。镜像提交 `42349b247f9c67d510421ed94202e91dc9cdefb7`（分支 `wip/fm-pre-research-mirror`，目录 `pre-research/fm-pre-w4-audit-survey-a/`）。

---

基线提交：`37cb70ab3d02c490e6c244e5d694de530c5bad6b`（`Newchanlun/NewChanlun`，仅只读解包 `formal_math/`，用完已删除临时源码目录）。
检索基数说明：`find formal_math/Chan formal_math/ChanTest formal_math/ChanExplore -name '*.lean' | sort | wc -l` 得 145 个 `.lean` 文件（其中 `Chan/Audit/` 含 8 个文件：Literal 5 个、Math 2 个、Separation 1 个）；正则 `^- id:\s*["']?(B-\d+)["']?\s*$` 扫描 `formalization.yaml` 得 46 组，本清点覆盖 B-1 至 B-14（14 组）与三张票计划附录第七节共 14 条。
本地报告已写入 `REPORT.md`（Mac 路径 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-survey-a/REPORT.md`） 并推送镜像分支 `wip/fm-pre-research-mirror`，提交 SHA：`42349b247f9c67d510421ed94202e91dc9cdefb7`。

## 票 #2627（FM-81，基底构造，B-6 至 B-9）

| 组 | 原典字面版声明（`Chan/Audit/Literal`） | 机检否证、分离见证或判例（`Chan/Audit/Math`、`Chan/Audit/Separation`、`ChanTest`）及一句话陈述 | 输入来源（构造行情或段表经主干定义 vs 自由布尔或自由数值） | 严格修复版在 `Chan/Defs` 落点 | 结论 | `formalization.yaml` 审核状态（`audit_status` / `target_audit_status`） |
|---|---|---|---|---|---|---|
| B-6 | `Chan.Audit.Literal.mergeTrackedDirectional`（`PenAndSegment.lean:155`）、`b6_containsTopFractal`（`:214`）、`b6_findIdxContainingRaw`（`:221`）、`b6_hasTopFractalAtRaw`（`:231`）、`b6_mergeCharSeqGlobalLiteral`（`:243`）、`b6_mergeCharSeqSplitAtBoundary`（`:249`）、`b6_validCase1Boundary`（`:259`）、`b6_validCase1BoundaryBool`（`:275`）、`b6_case1IgnoreBoundaryBanEquivLiteral`（`:294`） | `Chan/Audit/Math` 与 `Chan/Audit/Separation` 无 B-6 定理（`b6_case1IgnoreBoundaryBanEquivLiteral` 未证伪）。`ChanTest` 有配置对照与 26 组判例：`ChanTest.Closeout2321Regressions.w9_11_12_segment_forward_and_parse`（`Closeout2321Regressions.lean:208`，在 `w9` 上对比 `.main` 与 `⟨.anyThreePens, .eachTurningPoint⟩` 的段投影并在 `w11`/`w12a`/`w12b`/`w12c` 上锁定输出）、`ChanTest.Fm10dBaseRegressions.w9_parseSegments_strict_vs_relaxed`、`w9Pivot_parseSegments_configs`，以及 `ChanTest.SegLandCases.segland_main_all26_cases`（`SegLandCases.lean:152`，核验 9 个有原文依据格与 17 个派生回归格在 `segmentTrace .main` 下的切点与终结方式）。 | 上述 `ChanTest` 见证输入均为构造的 K 线或笔序列，经主干 `klineNormalize`、`parsePens`、`segmentTrace`/`parseSegments` 算出，无自由布尔占位。 | `Chan.Defs.Base.SegRuleConfig`（`Segment.lean:41`）、`SegRuleConfig.main`（`:51`）、`segmentTrace`（`:414`）、`parseSegments`（`:495`） | 缺（缺 `Chan/Audit/Math` 对 `b6_case1IgnoreBoundaryBanEquivLiteral` 的否证、缺 `Chan/Audit/Separation` 中各分段规则或主线与字面版的分离见证，及 `formalization.yaml` 的 `audit_status` 登记） | `null` / `"已分离"` |
| B-7 | `PenAndSegment.lean`：`TrackedKBar`（`:25`）、`b7_validPenFromBarsBool`（`:305`）、`b7_newPenGapFromBars`（`:321`）、`b7_oldPenFromBars`（`:331`）、`b7_newPenFromBars`（`:344`）、`b7_lesson106PenFromBars`（`:357`）、`b7_oldNewPenRuleSeparated`（`:372`）。`MainlinePen.lean`：`b7_penDecompUniqueLiteral`（`:24`）、`b7_penOnlineStateAlwaysSomeLiteral`（`:40`）。 | `Chan/Audit/Math` 已有 R-7 两条主干笔字面否证：`Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral`（`MainlinePenRefutations.lean:170`，用 `exW7c` 给首端不同的两条 `ValidPenDecomp` 否证唯一性）、`refute_b7_penDecompUniqueLiteral_by_f6`（`:181`，用 `exF6` 给同首端两条 `ValidPenDecomp` 独立否证）、`refute_b7_penOnlineStateAlwaysSomeLiteral`（`:254`，用 `exW8a` 证 `penOnlineState = none` 否证任何当下有状态，配正向对照 `exW8c_penOnlineState_some` `:236`）。`ChanTest` 另含 `w4_disjointFractalPenRule_default`（`Closeout2321Regressions.lean:148`）、`w7a_parsePens_tie_break`（`:173`）、`r9_internal_stack_tracking`（`:260`）、`ChanTest.PenInvariantsWitnesses.witness_r10_disjoint_switch_separation`（`PenInvariantsWitnesses.lean:216`）、`ChanTest.PenStateMachineWitnesses` 三条跳跃见证（`:28,33,38`）、`ChanTest.PenTransitionCounterexamples` 四条自由合并列反例（`:43,48,53,58`）与两条原始 K 线时钟反例 `tick_up_extending_cex`（`:83`）及 `tick_down_extending_cex`（`:88`）。未见 `b7_oldNewPenRuleSeparated` 证明或主干 `oldPenRule` 与 `newPenRule` 的同输入分离见证。 | `MainlinePenRefutations` 与 `tick_*_cex`、`PenStateMachineWitnesses`、`PenInvariantsWitnesses`、`Closeout2321Regressions` 均由构造原始 K 线经主干 `klineNormalize`、`scanLocalFractals`、`parsePens`/`penOnlineState` 算出；但 `PenTransitionCounterexamples.disproof_transition_*`（`:43,48,53,58`）使用手填极值下标的 `MergedBar`（源码 `:22` 自陈非 `klineNormalize` 输出），单独标出。无自由布尔。 | `Chan.Defs.Base.PenRule`（`Pen.lean:14`）、`oldPenRule`（`:22`）、`newPenRule`（`:27`）、`disjointFractalPenRule`（`:36`）、`ValidPenDecomp`（`:94`）、`parsePens`（`:290`）、`penOnlineState`（`:326`） | 缺（R-7 两条字面否证已入库，但整组目标为 `"已分离"`，仍缺 `b7_oldNewPenRuleSeparated` 证明或主干 `oldPenRule` 与 `newPenRule` 在同一原始 K 线输入上的分离见证，及 `formalization.yaml` 的 `audit_status` 登记） | `null` / `"已分离"` |
| B-8 | `Chan.Audit.Literal.intAbsDiff`（`OrderAndCenter.lean:764`）、`b8_approxEqLiteral`（`:771`）、`b8_approxEqEquivalenceTransitivityRequirement`（`:782`） | `Chan/Audit/Math` 与 `Chan/Audit/Separation` 无 B-8 定理（正容差下 `b8_approxEqEquivalenceTransitivityRequirement` 未证伪）。`ChanTest.OrderIntervalsWitnesses.flat_loses_gapUp`（`OrderIntervalsWitnesses.lean:33`）与 `flat_loses_gapDown`（`:38`）仅在 `Fin 4` 上证常值 `Quantizer` 映平后丧失严格缺口。检索 `sources/cases/fm60a/README.md:17` 与 `inventory/cases.jsonl:31`（`FM60A-031`）核实 `081:30`（0.08 点差）记录 `data_status = "仓内没有"`，按总计划第 5.2 节例外缺来源数据时应标不可回归。 | `OrderIntervalsWitnesses` 为构造的 `Fin 4` 区间经主干 `Quantizer.mapBar` 算出，无自由布尔。 | `Chan.Defs.Order.Quantizer`（`Bar.lean:31`）、`Quantizer.mapBar`（`:37`） | 缺（缺 `Chan/Audit/Math` 对 `b8_approxEqEquivalenceTransitivityRequirement` 的否证、缺 `081:30` 的不可回归判例登记或数据补录，及 `formalization.yaml` 的 `audit_status` 登记） | `null` / `"已分离"` |
| B-9 | `Chan.Audit.Literal.directedSegValid`（`OrderAndCenter.lean:79`）、`PenStroke`（`:109`）、`b9_segFromStrokes`（`:180`）、`segTakeThroughNewExtreme`（`:273`）、`segExtractOddPosElems`（`:286`）、`segPairConfirmsDestructionBool`（`:304`）、`segHasNoInternalDestructionBool`（`:362`）、`b9_validStrokeSegBool`（`:381`）、`b9_adjacentDestroyedSegPair`（`:819`）、`b9_adjacentValidConnectedSegs`（`:832`）、`b9_standardizeSegLiteral`（`:849`）、`b9_standardizedStrokeSegsAlwaysConnectedLiteral`（`:857`）、`b9_standardizedAlwaysConnectedLiteral`（`:867`） | `Chan.Audit.Math.LiteralRefutations.refute_b9_standardizedStrokeSegsAlwaysConnectedLiteral`（`LiteralRefutations.lean:171`，在两段 3 笔序列 `b9StrokesSeg1`/`b9StrokesSeg2` 上否证真实笔序列破坏载体独立标准化后恒连通）、`refute_b9_standardizedAlwaysConnectedLiteral`（`:195`，在抽象段 `b9AbstractSeg1`/`b9AbstractSeg2` 上否证独立标准化后恒连通）。`ChanTest.SegLandCases.segland_main_lesson79_actual_highs`（`SegLandCases.lean:162`）另核验第 79 课五格第二段经主干 `Segment.toSeg` 与 `parseSegments .main` 保持实际极值。 | 两条否证的输入为构造的笔序列或抽象段经独立字面模型算出（不经主干 `segmentTrace`），无自由布尔；`segland_main_lesson79_actual_highs` 由有理数点 K 线经主干 `klineNormalize`、`parsePens`、`segmentTrace`/`parseSegments` 算出。 | `Chan.Defs.Alt.Seg`（`Basic.lean:44`）、`AltSeq`（`:79`）、`Chan.Defs.Alt.Zigzag`（`Zigzag.lean:24`） | 已有（`refute_b9_standardizedStrokeSegsAlwaysConnectedLiteral`、`refute_b9_standardizedAlwaysConnectedLiteral`） | `"已否证"` / `"已否证"` |


## 计划附录第七节条目汇总表（#2626、#2627、#2628 共 14 条）

| 所属票与序号 | 附录条目 | 检索核实结果与相关既有声明 | 结论 |
|---|---|---|---|
| #2626 / 1 | `zone` 与 `zZone` 分类相反的见证入 `Separation` | 全仓正则 grep `\.zone\b\|def zone\b\|Center\.zone\b` 仅命中 `Chan/Defs/Center/Center.lean:59`（定义）与 `Chan/Proofs/RealEndpoints.lean:1053,1101,1102,1136`（方向值域不变性引理）。`Chan/Audit/Separation` 仅含 `CenterChoice.lean` 一份文件，无 `zone` 与 `zZone` 分类分离见证。 | 缺 |
| #2626 / 2 | 上级层方向筛选与奇偶筛选的分离见证 | 全仓 grep `zSegs` 仅命中定义 `Chan/Defs/Center/Center.lean:67` 及 `InterfaceLaws.lean`、`RealEndpoints.lean`、`DirectionReadersReachability.lean`、`SecondPointCandidatesRules.lean` 中的保序/对偶/包含引理。`ChanTest.Closeout2320Regressions.w10a_even_block_before_another`（`:228`）仅证升层后出现相邻同向段 `[.up, .up]`，未定义或对比上级层 `zSegs` 方向筛选与奇偶下标筛选的分离。 | 缺 |
| #2626 / 3 | 上级层非候选位置旧扫描器与 `thirdAt` 不一致的见证 | 仅在 `Chan/Proofs` 有底层手构折线反例：`Chan.Proofs.Fm10bExpandBranch.not_prop3_zigzag_S0`（`Fm10bExpandBranch.lean:1134`，在 8 段底层折线 `ceV39` 上证无门控旧扫描器 `scanHitS0?` 命中 `.viaExpand` 而 `departureIndex?` 返回 `none`，配合 `not_prop6_S0` `:1172` 知 `hit.k < z.start + 3`）；`Chan.Proofs.ScanLoopTight.scanHitS0_tight_ne`（`ScanLoopTight.lean:435`，在 10 段底层折线 `ceS0_P1P2` 上证 `scanHitS0?` 在 `k = 6 > z.stop = 3` 命中而收紧版为 `none`）；`not_prop3_B`（`Fm10bExpandBranch.lean:1162`，在 7 段非交替折线 `ceAll_P3P7` 上证生产版 `scanHitB?` 命中 `.viaExpand` 而 `departureIndex?` 为 `none`）。上述均非经塔粗化所得上级层段列上的见证，且不在 `Chan/Audit/`。 | 缺 |
| #2626 / 4 | `020:44` 的当且仅当在不重组分解下为假 | `formalization.yaml` B-1 修订句记「按定义构造（017:38）与按相邻两枢波动区间重叠（020:44）两种升级判据不等价（双向见证见 #2476）」，但全仓 grep `020:44\|expandsWith\|nineAt` 核实：`Chan/Audit/`、`Chan/Proofs/`、`ChanTest/`、`ChanExplore/` 均未合入该双向见证或「不重组分解下 `020:44` 当且仅当为假」的定理（`ChanTest.CleanSplitWitnesses.witness_upper_window9_not_nineAt` `:275` 仅证非共端上层九段同核但 `nineAt = false`）。 | 缺 |
| #2626 / 5 | 第 54 课折线的双分解 | `ChanTest.Fm2555CasesWitnesses.case054_d0_all_agree`（`Fm2555CasesWitnesses.lean:76`）与 `case054_d1_all_agree`（`:124`）在模块头明注仅为研究构造示意、非第 54 课 `d7g7` 原文折线复算，且均未对同一折线给出两种不同合法分解；`ChanTest.Fm2597CasesAndReachWitnesses.eval_T7_054_depth0_no_prior_center`（`:214`）为深度 0 无前枢构造回归。全仓无第 54 课折线双分解见证。 | 缺 |
| #2627 / 1 | 两个字面命题之否定 | `Chan/Audit/Literal/MainlinePen.lean` 收载 #2321 裁定 R-7 的两条字面命题 `b7_penDecompUniqueLiteral`（`:24`）与 `b7_penOnlineStateAlwaysSomeLiteral`（`:40`），两者已由 PR #2573 在 `Chan/Audit/Math/MainlinePenRefutations.lean` 证伪：`Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral`（`:170`，另含同首端独立否证 `refute_b7_penDecompUniqueLiteral_by_f6` `:181`）与 `refute_b7_penOnlineStateAlwaysSomeLiteral`（`:254`）。因本机无 `w2-2296-plan-appendix.md` 原文，无法排除附录是否另指 B-6 与 B-8 两个尚缺否证的字面命题，故按严谨口径记为疑似，未确认（总计中并入缺）。 | 疑似，未确认（若指 R-7 两条则已有 `MainlinePenRefutations.refute_b7_penDecompUniqueLiteral` `:170` 与 `refute_b7_penOnlineStateAlwaysSomeLiteral` `:254`） |
| #2627 / 2 | 主线与字面版在撤销次序上的分离 | 全仓未定位将主干 `Chan.Defs.Base.segmentTrace .main`（有缺口时先更新两栈判分型、未确认才因创新极值撤回）与字面版 `Chan.Audit.Literal.segPairConfirmsDestructionBool`（先以 `segTakeThroughNewExtreme` 截停再判分型）在同一笔列输入上作对照分离的定理或见证。 | 缺 |
| #2627 / 3 | P1-1 与 P1-2 的分离见证 | 全仓正则 grep `P1-1\|P1-2\|P1_1\|P1_2\|p1_1\|p1_2` 命中数为 0；未在 `Chan/Audit/`、`Chan/Proofs/`、`ChanTest/`、`ChanExplore/` 定位对应分离见证（P1-1 与 P1-2 的原定义需回查 `w2-2296-plan-appendix.md`）。 | 缺 |
| #2628 / 1 | 四段形态成立而正式判否，`054:24` 反事实的审计记录 | `ChanTest.Closeout2320Regressions.w19a_third_segment_is_leave_current`（`Closeout2320Regressions.lean:450`）与 `w19b_third_segment_leaves_up_current`（`:493`）已分别在四段卖例与买例上证 `thirdShapeAt = true` 而 `isThirdSell`/`isPseudoThirdSell` 或 `isThirdBuy`/`isPseudoThirdBuy` 为 `false`（未显式断言 `Center.thirdAt = false`），但全仓无 `054:24` 反事实的专门审计记录及 `Chan/Audit/` 归档。 | 缺（前一半在 `ChanTest` 已有 `w19a_third_segment_is_leave_current` `:450` 与 `w19b_third_segment_leaves_up_current` `:493`，缺 `054:24` 反事实专门审计记录与 `Chan/Audit/` 归档） |
| #2628 / 2 | 首个位置不顶替的见证 | `Chan.Audit.Separation.CenterChoice.S2_F0`（`CenterChoice.lean:273`）是一般性性质定理（若 `thirdAt` 在 `k` 为真则更小候选 `j < k` 的 `thirdShapeAt = false`）；全仓 grep `firstShapeIndex\?\|thirdShapeAt` 核实，无具体构造段列见证展示首个位置 `z.stop - 1` 满足 `thirdShapeAt` 且未过时序门时后一位置 `z.stop` 不顶替。 | 缺 |
| #2628 / 3 | `BreakoutRetest` 与 `thirdGeometry` 的分离 | 全仓 grep `thirdGeometry\|BreakoutRetest` 仅命中 11 处；`ChanTest.Closeout2320Regressions.w16_breakout_retest_switches`（`:730`）仅测试 `BreakoutRetest` 自身开关组合，未调用 `thirdGeometry`；全仓无同输入分离 `BreakoutRetest` 与 `thirdGeometry` 的定理或见证。 | 缺 |
| #2628 / 4 | 破坏为真而信号为假的见证 | `ChanTest.Fm10bChoiceCases.missingStart`（`Fm10bChoiceCases.lean:109`，`badEntryZ.thirdAt .up badEntryD.steps 3 = true` 而 `thirdPoint badEntryD .up 5 = false`）、`missingRecent`（`:139`，`goodZ.thirdAt .up absentD.steps 3 = true` 而 `thirdPoint absentD .up 5 = false`）、`missingDepth`（`:165`，`goodZ.thirdAt .up baseD.steps 3 = true` 且 `thirdPoint baseD .up 5 = true` 而深度 0 下 `isThirdBuy baseD 5 = false`）。已读签名，确认直接证得破坏为真而信号为假（位于 `ChanTest`，尚未移入 `Chan/Audit/`）。 | 已有（`ChanTest.Fm10bChoiceCases.missingStart` `Fm10bChoiceCases.lean:109`、`missingRecent` `:139`、`missingDepth` `:165`） |
| #2628 / 5 | 二买版本一与版本四的分离 | 全仓 grep `b10_\|v1AndV4\|NoBreak\|secondBuyNoBreak\|secondBuyV4` 核实：`Chan/Audit/Literal/SignalsAndLevels.lean:162` 仅定义 `b10_v1AndV4Separated`（载体 `SecondBuyCandidate` 含自由布尔），无证明；`ChanTest.Fm2597AuditCandidatesWitnesses.firstTrueWeak`（`:188`）使用恒真力度回调与非塔提取分解 `dT5` 对比主干 `secondStrength?` 与 #2597 候选 `cfgC4a`/`cfgC5a`，并非基于构造行情与真实力度计算的二买版本一与版本四分离见证。 | 缺 |
| #2628 / 6 | 底部误触发 | 全仓 grep `086:76\|086:28\|BottomThird\|b14_` 仅命中 `Chan/Audit/Literal/SignalsAndLevels.lean` 的声明定义，全仓无底部纯结构第三类卖点误触发见证或判例。 | 缺 |

## 未核实

1. **计划附录与总计划原文不在本机**：票面引用的 `/home/workspace/fm/w2-2296-plan-appendix.md`（SHA-256 `881a1cc7673c7d9462ee6eb90cf8ab38b7f5e488a439140b05f2b5bff9633292`）与 `/home/workspace/fm/FM-MASTER-PLAN-v2.md`（SHA-256 `051c25e62759ac4a01204dec6e3d054d334dd08cc717e677989e67e54c48447b`）位于远端 Linux 机器，本机未读取原文。由此带来两处未核实边界：
   - 票 #2627 附录条目 1「两个字面命题之否定」：最匹配对象为 `Chan/Audit/Literal/MainlinePen.lean` 收载的 #2321 裁定 R-7 两条主干笔字面命题（`b7_penDecompUniqueLiteral` 与 `b7_penOnlineStateAlwaysSomeLiteral`），二者已在 `Chan/Audit/Math/MainlinePenRefutations.lean` 证伪；但未见附录原文，无法排除该条目是否另指 B-6（`b6_case1IgnoreBoundaryBanEquivLiteral`）与 B-8（`b8_approxEqEquivalenceTransitivityRequirement`）两条未证字面命题，故记「疑似，未确认」，并在总计数中并入「缺」。
   - 票 #2627 附录条目 3「P1-1 与 P1-2 的分离见证」：全仓未检索到 `P1-1`/`P1-2` 标识，无法从源码确认这两个代号在计划附录中的确切指代，仅确认全仓无对应命名见证。
2. **未执行 Lean 编译与内核校验**：按纪律本任务为静态只读清点，未准备依赖副本，也未运行 `lake build` 或 `lake check`；全部名称、行号、签名与输入构造均由直接读取基线 `37cb70ab3d02c490e6c244e5d694de530c5bad6b` 源码核实。
3. **`081:30` 实盘分钟行情外部可得性未查**：仅核实 `formal_math/sources/cases/fm60a/inventory/cases.jsonl:31`（`FM60A-031`）与 `README.md:17` 记录仓内无 2007-09-17 10:16 至 10:17 上证 1 分钟数据，未查询外部数据源。

## 计数明细与镜像提交

- 逐组 14 项（B-1 至 B-14）：已有 3（B-2、B-3、B-9），缺 11（B-1、B-4、B-5、B-6、B-7、B-8、B-10、B-11、B-12、B-13、B-14），不适用 0。
- 计划附录第七节 14 条：已有 1（#2628 / 4），疑似未确认 1（#2627 / 1，总计并入缺），缺 12，不适用 0。
- 合计 28 项：已有 4，缺 24，不适用 0。
- 镜像分支 `wip/fm-pre-research-mirror` 新提交 SHA：`42349b247f9c67d510421ed94202e91dc9cdefb7`。

RESULT: 已有 4，缺 24，不适用 0，镜像 42349b247f9c67d510421ed94202e91dc9cdefb7

