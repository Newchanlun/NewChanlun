# Issue #2628: [task] FM-82 审计线：买卖点（B-10 至 B-14）
State: closed | Created: 2026-12-08T00:50:08Z | Updated: 2026-12-08T09:50:00Z
Labels: ['wayfinder:task']

## Body
Part of #2293

## 目标

审计线 FM-82：买卖点，清单 B 的 B-10 至 B-14。总计划第 2.4 节 MA 一行：审计线在所审对象的声明锁定之后全程并行。计划附录第二节：FM-80 至 FM-85 的反例搜索从批 1 起跑，入库随被审模块。本票把这几组里该有机检反例、分离见证或判例记录的条目补齐，并把各组在 `formal_math/formalization.yaml` 的审核状态登记到位。

总计划第 5.2 节给本票的例外：无。

## 范围

来源：总计划第 2.4、2.5、5.2 节（本机 `/home/workspace/fm/FM-MASTER-PLAN-v2.md`，SHA-256 `051c25e62759ac4a01204dec6e3d054d334dd08cc717e677989e67e54c48447b`）；#2296 计划附录 r2（本机 `/home/workspace/fm/w2-2296-plan-appendix.md`，SHA-256 `881a1cc7673c7d9462ee6eb90cf8ab38b7f5e488a439140b05f2b5bff9633292`，该附录自述是规划稿，待证对象是目标，不是已证事实）。

各组的主题与处置（总计划第 1.2 节），以及 #2296 封闸审计给的现状分类（照录 #2598 第 1 项；该票写明数字与分类出自审计报告，做之前逐项复核）：

| 组 | 主题 | 封闸审计的分类 |
|---|---|---|
| B-10 | 第二类买卖点四个版本 | 只有修复 |
| B-11 | 第三类买卖点要件分散 | 只有修复 |
| B-12 | 买卖点的保证 | 只有修复 |
| B-13 | 三类完备却有第四种 | 只有修复 |
| B-14 | 第三类卖点在底部误触发 | 只有修复 |

计划附录第七节列的本票条目（#2296 那一轮裁定带来的，是目标，不是已证事实）：

1. 四段形态成立而正式判否，`054:24` 反事实的审计记录。
2. 首个位置不顶替的见证。
3. `BreakoutRetest` 与 `thirdGeometry` 的分离。
4. 破坏为真而信号为假的见证。
5. 二买版本一与版本四的分离。
6. 底部误触发。

所审模块 M15、M19a（总计划第 1.2 节的落点栏）。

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


## Comments (4)

### Comment 1 (id=7501501356, url=https://github.com/Newchanlun/NewChanlun/issues/2628#issuecomment-7501501356, author=xy7365527-lang, created=2026-12-08T01:08:20Z)
## 第 1 步清点回报（Mac，`gemini-4-neon`，只读清点，未编译）

以下是清点工位的回报原文中与本票有关的部分（本票各组的逐组表、三张票合在一起的附录条目表、未核实、计数）。主控没有逐条复核；据此补缺立项时再逐项核。回报里说它读不到计划附录原文，因此 #2627 附录条目 1 记为疑似、条目 3 的 P1-1 与 P1-2 没有解出指代，这两处由主控对照附录与裁定书补。镜像提交 `42349b247f9c67d510421ed94202e91dc9cdefb7`（分支 `wip/fm-pre-research-mirror`，目录 `pre-research/fm-pre-w4-audit-survey-a/`）。

---

基线提交：`37cb70ab3d02c490e6c244e5d694de530c5bad6b`（`Newchanlun/NewChanlun`，仅只读解包 `formal_math/`，用完已删除临时源码目录）。
检索基数说明：`find formal_math/Chan formal_math/ChanTest formal_math/ChanExplore -name '*.lean' | sort | wc -l` 得 145 个 `.lean` 文件（其中 `Chan/Audit/` 含 8 个文件：Literal 5 个、Math 2 个、Separation 1 个）；正则 `^- id:\s*["']?(B-\d+)["']?\s*$` 扫描 `formalization.yaml` 得 46 组，本清点覆盖 B-1 至 B-14（14 组）与三张票计划附录第七节共 14 条。
本地报告已写入 `REPORT.md`（Mac 路径 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-survey-a/REPORT.md`） 并推送镜像分支 `wip/fm-pre-research-mirror`，提交 SHA：`42349b247f9c67d510421ed94202e91dc9cdefb7`。

## 票 #2628（FM-82，买卖点，B-10 至 B-14）

| 组 | 原典字面版声明（`Chan/Audit/Literal`） | 机检否证、分离见证或判例（`Chan/Audit/Math`、`Chan/Audit/Separation`、`ChanTest`）及一句话陈述 | 输入来源（构造行情或段表经主干定义 vs 自由布尔或自由数值） | 严格修复版在 `Chan/Defs` 落点 | 结论 | `formalization.yaml` 审核状态（`audit_status` / `target_audit_status`） |
|---|---|---|---|---|---|---|
| B-10 | `Chan.Audit.Literal.SecondBuyCandidate`（`SignalsAndLevels.lean:91`）、`b10_maSecondBuyDef`（`:106`）、`b10_maSecondBuyExitTrigger`（`:117`）、`b10_secondBuyNoBreakCriterion`（`:128`）、`b10_secondBuyV4PositionDef`（`:146`）、`b10_v1AndV4Separated`（`:162`） | `Chan/Audit/Math` 与 `Chan/Audit/Separation` 无 B-10 定理（`b10_v1AndV4Separated` 未证）。`ChanTest` 含一买后回归 `ChanTest.Closeout2320Regressions.w17a_core_vs_hull_buy`（`Closeout2320Regressions.lean:301`）、`w17a_core_vs_hull_sell`（`:328`）、`w18_touch_zg_is_not_merged`（`:355`）；PR #2610 新增 `ChanTest.Fm2597AuditCandidatesWitnesses.firstTrueWeak`（`Fm2597AuditCandidatesWitnesses.lean:188`，在 `dT5` 与恒真力度回调下证切点 8 `firstPoint = true`、切点 10 主干 `secondStrength? = some .weak` 而候选 `cfgC4a`/`cfgC5a` 为 `none`），以及无本级一买破锚低见证 `ChanTest.Fm2597SmallToBigWitnesses.eval_T2_break_with_consolDiv`（`:551`）与 `eval_T5_break_without_consolDiv_split`（`:581`）。 | 字面结构 `SecondBuyCandidate` 含自由布尔字段 `isFemaleFirstKiss` 与 `completedSubPair`（单独标出）；`w17a`/`w18`/`firstTrueWeak` 传入恒真力度回调 `alwaysTrueJudge`（自由布尔函数），且 `Fm2597AuditCandidatesWitnesses.badSeams`（`:198`）证 `dT5` 等 10 个构造分解不可由任意正深度 `firstSegment` 塔提取；`eval_T2`/`eval_T5` 使用真实力度 `divJudge`/`realConsolRetestJudge`，但非塔提取分解且无本级一买。 | `Chan.Defs.Signal.SecondStrength`（`Points.lean:106`）、`secondStrength?`（`:139`）、`isSecondBuy`（`:157`）、`isSecondSell`（`:165`） | 缺（缺 `Chan/Audit/Math` 或 `Chan/Audit/Separation` 中由构造行情与真实力度算出的版本一与版本四分离见证，也缺 `b10_v1AndV4Separated` 审计证明及 `formalization.yaml` 的 `audit_status` 登记） | `null` / `"已分离"` |
| B-11 | 无（`formalization.yaml` 的 `literal_lean_defs` 为空，`Chan/Audit/Literal` 无 B-11 声明） | `Chan/Audit/Separation` 有 `Chan.Audit.Separation.CenterChoice`（`CenterChoice.lean`）：定义对照读法 `fixedFirstPairThirdControl`（`:62`），证 `Alternating ∧ Joined` 下与 `Center.thirdAt` 相等（`B3` `:245`）、无条件 `fixed_implies_first`（`:335`）、分离需至少 5 段（`diff_requires_five` `:349`），并列待否证命题 `B4Claim`（`:367`，其否证 `B4Counter` 在 `ChanTest`）。`ChanTest` 含 `ChanTest.Fm10bChoiceCases.B4Witness`（`:57`）、`B4Counter`（`:63`，5 段交替不共端段列分离 `thirdAt` 与 `fixedFirstPairThirdControl`）、`missingStart`（`:109`）、`missingRecent`（`:139`）、`missingDepth`（`:165`）、`seam_not_necessary`（`:181`）、`gapExemption`（`:199`）、`S4_actual_A1_F1_counter`（`:210`）；`ChanTest.Closeout2320Regressions.w19a_third_segment_is_leave_current`（`:450`）、`w19b_third_segment_leaves_up_current`（`:493`）、`w19c_depth_zero_routes_to_pseudo`（`:536`）、`w16_breakout_retest_switches`（`:730`，仅测模板开关，未比 `thirdGeometry`）。 | 上述见证均由构造段列经主干 `Center.window?`/`thirdShapeAt`/`thirdAt`/`thirdPoint`/`isThirdBuy`/`BreakoutRetest` 算出，无自由布尔占位（注：`Fm10bChoiceCases` 与 `Closeout2320Regressions` 中部分分解为手构 `StageLedger`）。 | `Chan.Defs.Center.thirdShapeAt`（`Center.lean:122`）、`firstShapeIndex?`（`:134`）、`thirdAt`（`:138`）、`thirdBuyAt`（`:146`）、`thirdSellAt`（`:152`）、`Chan.Defs.Signal.BreakoutRetest`（`Points.lean:35`）、`thirdGeometry`（`:116`）、`thirdPoint`（`:173`）、`isThirdBuy`（`:181`）、`isThirdSell`（`:187`）、`isPseudoThirdBuy`（`:193`）、`isPseudoThirdSell`（`:199`） | 缺（`B4Counter` 仍在 `ChanTest` 未入 `Chan/Audit/Separation`；缺 `BreakoutRetest` 与 `thirdGeometry` 同输入分离见证、缺「首个位置不顶替」见证及 `formalization.yaml` 的 `audit_status` 登记） | `null` / `"已分离"` |
| B-12 | 无（`formalization.yaml` 的 `literal_lean_defs` 为空，`Chan/Audit/Literal` 无 B-12 声明） | `Chan/Audit/Math` 与 `Chan/Audit/Separation` 无 B-12 定理。`Chan/Proofs` 含 `Chan.Proofs.DivergenceCloseout.weakSafety_imp_unbounded`（`DivergenceCloseout.lean:189`，有期限弱安全推出无期限弱安全）与 `weakSafety_exit_in_third_leg`（`:200`，配准前提下证第三段内存在不低于买价时刻）。`ChanTest` 含 `ChanTest.Closeout2322Regressions.Paper.w23_formation_deadline_separates`（`Closeout2322Regressions.lean:1409`，证 `¬ WeakSafetySpec rule w23Read w23Buy` 而单路径时刻 5 可平价退出）、`w23_unbounded_on_path`（`:1433`，单路径无界退出成立）、`w23_global_unbounded_fails`（`:1872`，证 `¬ UnboundedWeakSafetySpec rule w23Read w23Buy`）。 | `w23` 系列见证的 `w23Read` 是按输入长度 `5 ≤ h.length` 切换的玩具读层器，`w23Buy` 是人为谓词 `d.steps.isEmpty = true`（非经主干买卖点定义从构造行情算出，单独标出）。 | `Chan.Defs.Limits.WeakSafetySpec`（`Liveness.lean:77`）、`UnboundedWeakSafetySpec`（`:88`） | 缺（缺 `Chan/Audit/Math` 或 `Chan/Audit/Separation` 中基于构造行情与主干买卖点定义分离强获利保证与弱结构安全的见证，及 `formalization.yaml` 的 `audit_status` 登记） | `null` / `"已分离"` |
| B-13 | 无（`formalization.yaml` 的 `literal_lean_defs` 为空，`Chan/Audit/Literal` 无 B-13 声明） | `Chan/Audit/Math` 与 `Chan/Audit/Separation` 无 B-13 定理。`ChanTest` 含阶段与震荡点回归 `ChanTest.Closeout2320Regressions.w20a_oscillation_waits_for_reversal`（`:614`）、`w20b_gap_reversal_confirmed`（`:622`）、`w20c_sell_touch_unconfirmed`（`:628`）、`w15_phase_at_boundaries`（`:712`），方向读取翻转见证 `ChanTest.Closeout2320Witnesses.oscillationBuy_flip_reachable`（`:104`）与 `Fm2555*` 震荡可达性见证，以及 PR #2617/#2621 新增三阶段读数见证 `ChanTest.RhythmWitnesses.handBoundaries`（`RhythmWitnesses.lean:72`）与 `ChanTest.RhythmTimelineWitnesses.overlap`（`RhythmTimelineWitnesses.lean:40`）等；但未见在同一分解切点证震荡买点为真而一二三类买卖点全假的完备性分离见证。 | 上述 `ChanTest` 见证均由构造段列或规范塔经主干 `phaseAt`/`oscillationPoint`/`firstPoint`/`thirdPoint` 算出（`RhythmWitnesses` 力度回调 `j` 为恒真函数），无自由布尔字段。 | `Chan.Defs.Signal.phaseAt`（`Phase.lean:144`）、`oscillationPoint`（`Points.lean:223`）、`isOscillationBuy`（`:234`）、`isOscillationSell`（`:240`）、`isConfirmedOscillationBuy`（`:256`）、`isConfirmedOscillationSell`（`:273`）、`thirdPoint`（`:173`） | 缺（缺 `Chan/Audit/Separation` 中将中枢震荡点与一二三类买卖点分离的见证，及 `formalization.yaml` 的 `audit_status` 登记） | `null` / `"已分离"` |
| B-14 | `Chan.Audit.Literal.BottomThirdSellScenario`（`SignalsAndLevels.lean:170`）、`b14_pureStructuralThirdSellLiteral`（`:187`）、`b14_nextLegFormsNonBreakingSecondBuy`（`:204`）、`b14_nextLegBreaksPriorLow`（`:219`）、`b14_bottomThirdSellSeparatesFromTrendBreak`（`:231`） | `Chan/Audit/Math`、`Chan/Audit/Separation`、`ChanTest`、`Chan/Proofs`、`ChanExplore` 均无 B-14 否证、分离见证或判例（全仓 grep `086:76\|086:28\|BottomThird\|b14_` 仅命中 `SignalsAndLevels.lean` 的声明定义）。 | 字面结构 `BottomThirdSellScenario` 含自由布尔字段 `hasBottomDivergence : Bool` 与 5 个自由整数价位（未从构造行情或段表经主干定义算出，单独标出）。 | `Chan.Defs.Signal.thirdGeometry`（`Points.lean:116`）、`thirdPoint`（`:173`）、`isThirdSell`（`:187`）、`isSecondBuy`（`:157`） | 缺（缺由构造行情或段表经主干定义与真实力度算出的底部纯结构三卖后走出不破前低二买而未破底续跌的机检分离见证，也缺 `b14_bottomThirdSellSeparatesFromTrendBreak` 审计证明及 `formalization.yaml` 的 `audit_status` 登记） | `null` / `"已分离"` |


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


### Comment 2 (id=7503798659, url=https://github.com/Newchanlun/NewChanlun/issues/2628#issuecomment-7503798659, author=xy7365527-lang, created=2026-12-08T02:40:31Z)
见证起草、非作者核验与返修（2026-12-08，W4 主控 Claude Fable 5.2）。

- 起草（Mac `gpt-6.2-sol` `high`）：7 个 Lean 文件、19 条定理，零 `sorry`。报告在 `wip/fm-pre-research-mirror` 提交 `f166def29868cd2c2c5ff03d04868f6b3bfb1ec8` 的 `pre-research/fm-pre-w4-audit-draft-fm82/`。起草工位说明：计划附录原件没能从票面路径读到，是按本票明列的六条对的账。
- 非作者核验（Mac `gemini-4-neon` `high`）：总结论 `BLOCK`，唯一阻塞项是 `Fm82Oscillation.lean` 第 22 行 `set_option maxRecDepth 32768`；其余 6 个文件为 `PASS` 或 `PASS+NOTES`，清单第 2 至 5 条全部通过。报告在同分支提交 `c16c5d9a2cd661aeec3c69fe44473f65f0206f37` 的 `pre-research/fm-pre-w4-audit-verify-fm82/REPORT.md`。
- 返修（主控，只删这一行）：返修后 19 个审计文件（含 #2626、#2627 的）本机一起 `lake build --wfail` 通过，50 条定理的 `#print axioms` 只有 `propext`、`Quot.sound`、`Classical.choice`。
- 各组结论：B-11 四段反事实形态成立而正式判否、首个候选不过时序门时后位不顶替、固定核模板与主干几何在同输入上分离，另否证仅有方向交替前提的固定首对等价命题（入库后记 `已分离`）；B-12 主干一买价 14，成枢前曾回到 14 而成枢时只值 11，指定常值延续上任何未来时刻都没有严格价差（入库后记 `已分离`）；B-13 深度 1 规范塔同一切点在线与确认震荡买均真而一、二、三类信号及类三点均假（入库后记 `已分离`）；B-14 同一段表旧视角报正式三卖、新视角随后报次强二买，紧接一段由 17 回落到 15 未破一买低点 14（入库后记 `已分离`）。
- 未决：B-10。结构上的版本一与版本四分离已由主干实算给出（`Fm82SecondBuy.lean`），但旧字面陈述 `Chan.Audit.Literal.b10_v1AndV4Separated` 的载体有必填的均线语境字段 `isFemaleFirstKiss`，主干没有从段表读它的接口；核验方认可不填自由布尔的处置。台账暂留空，怎么处置（改验收指针，或由 `decl` 增设无均线字段的结构载体）留给 `decl` 收尾时定。
- 核验方的限定，已写进 PR 正文：5 个文件用的是手构的深度 1 分解（账本义务由内核检查，但不是从规范塔提取），其中两个用的是文件内的局部规则 `sampleRule`；`Fm82WeakSafety.lean` 只在具体路径的两个前缀上陈述，没有代入全路径的 `WeakSafetySpec`。
- 入库：与 #2626、#2627 合成 PR #2636（分支 `audit/fm-w4-wave1`，头 `8c2aa9ef804b29e2f3faebb4b04f3bb21a6cff8c`）。正式的非作者独审绑定这个头提交，等托管检查跑完后派出。


### Comment 3 (id=7505920887, url=https://github.com/Newchanlun/NewChanlun/issues/2628#issuecomment-7505920887, author=xy7365527-lang, created=2026-12-08T04:27:48Z)
入库（2026-12-08，W4 主控 Claude Fable 5.2）：本票的审计线见证随 PR #2636 合入主干，squash 提交 `ce46b9dbd552095e368e2dd0253bb966b048b5d2`。合入前非作者独立核验三轮（`gpt-6.2-astra`）：第一轮逐条核过 50 条定理、输入来源、分层与七步闸门，阻断在四处源码文档与五处 PR 正文；第二轮确认返修照做、定理陈述与证明未动，阻断在正文三句；第三轮 `PASS`，绑定头 `dc50ea726ed52eeab5741b63b15dc9564ddc0634`、基线 `6ee0c9cdf6ba31283d94883f2830aa833cde8109`、`patch-id` `c1a62dbd8ad05348e9dd7ea086e6016152114eee`，记录在 https://github.com/Newchanlun/NewChanlun/pull/2636#issuecomment-7505889636 。读结论时带上 PR 正文「这些见证没有说的事」一节的范围限定。本票不因此关闭：台账 `audit_status` 的登记由 `decl` 收尾 PR 做，关票前另发结论对账评论。


### Comment 4 (id=7513072625, url=https://github.com/Newchanlun/NewChanlun/issues/2628#issuecomment-7513072625, author=xy7365527-lang, created=2026-12-08T09:49:57Z)
## 结论对账（FM-82，#2628）

台账登记见 PR #2646（合入提交：`fc426d3098a8e43f78fe426cdc813c283bee417e`）。下列状态取该 PR 合入时的内容。

### 各组

* **已入库** B-10：`Chan.Audit.Separation.Fm82SecondBuy.v4WeakButV1Rejects` 在手构分解和局部规则上，从已完成次级段表读得一买、反弹、回试端价，版本四弱二买成立而版本一价格门不成立；`Chan.Audit.Separation.Fm82SecondBuy.bothPassWhenLowHolds` 在较高回试的给定段表上，次强二买与版本一价格门同真。**未决**：旧字面命题 `Chan.Audit.Literal.b10_v1AndV4Separated` 要求存在版本四位置门为真、不破低点条件为假的候选，但其载体 `Chan.Audit.Literal.SecondBuyCandidate` 必填均线语境 `isFemaleFirstKiss`，主干没有从该段表读取此字段的接口。`audit_status`：`null`。
* **已入库** B-11：`Chan.Audit.Cases.Fm82Lesson54.counterfactualFourLegSell` 的四段反事实、`Chan.Audit.Separation.Fm82ThirdPoints.firstShapeDoesNotFallThrough` 的首位不顶替、`Chan.Audit.Separation.Fm82ThirdPoints.templateAndGeometry` 的模板与几何对照见附录第 1 至 3 项。`Chan.Audit.Math.Fm82ThirdPointRefutation.refuteFixedPairUnderAlternating` 用方向交替但不共端的手给段表，否定固定首对判法与正式判法在仅要求方向交替时处处等价。`audit_status`：`已分离`。
* **已入库** B-12：`Chan.Audit.Separation.Fm82WeakSafety.firstBuyAndBreakEvenByFormation` 在手给路径、分解和局部规则上核得一买价 14，成枢前回到 14，成枢时为 11；`Chan.Audit.Separation.Fm82WeakSafety.noStrictProfitEvenWithoutDeadline` 对这条成枢后恒为 11 的路径，否定买后任何时刻价格严格高于买价。`audit_status`：`已分离`。
* **已入库** B-13：`Chan.Audit.Separation.Fm82Oscillation.oscillationWithoutAnyClass` 在手给切点、经检验为规范的塔上，用手构账本认证后提取深度 1 分解；同一切点在线与确认震荡买均真，一、二、三类信号及类三点均假。`audit_status`：`已分离`。
* **已入库** B-14：`Chan.Audit.Cases.Fm82BottomThirdSell.thirdSellThenNonBreakingSecondBuy` 在同一手给段表的两份深度 1 手构账本上，旧视角用无上限规则在切点 9 报正式三卖，新视角用局部规则在切点 10 报次强二买；下一段从 17 回试到 15，未破新视角切点 8 的一买低点 14。`audit_status`：`已分离`。

### 计划附录条目

1. **已入库**：`Chan.Audit.Cases.Fm82Lesson54.counterfactualFourLegSell` 在只保留价序的手给四段及手构账上，卖点形态为真而正式第三类事件、深度 1 三卖与深度 0 类三卖均为假；`Chan.Audit.Cases.Fm82Lesson54.equalBoundaryStillOscillates` 在仅改回试末价为触边的构造对照上，形态和正式事件均假，仍属震荡。
2. **已入库**：`Chan.Audit.Separation.Fm82ThirdPoints.firstShapeDoesNotFallThrough` 在末两段同向的手给段表上，两候选均有形态，首位不过时序门；后位虽过门也未顶替，两处正式事件均假。
3. **已入库**：`Chan.Audit.Separation.Fm82ThirdPoints.templateAndGeometry` 在同一手给段表与账本上，`thirdGeometry` 为真，`BreakoutRetest` 固定核模板的四种开关组合均为假。
4. **已入库**：在手给段表与账本上，`Chan.Audit.Separation.Fm82ThirdPoints.destroyedButEntryOutside` 证破坏成立但入价在前序波动区间之外时几何与正式三买均假；`Chan.Audit.Separation.Fm82ThirdPoints.destroyedButNotListed` 证破坏成立但账上无可读最近枢时点位与正式三买均假；`Chan.Audit.Separation.Fm82ThirdPoints.destroyedButOnlyPseudo` 证破坏成立但深度 0 上只有类三买。
5. **已入库**：结构分离由 `Chan.Audit.Separation.Fm82SecondBuy.v4WeakButV1Rejects` 承担。**未决**：旧字面验收载体见 B-10。
6. **已入库**：`Chan.Audit.Cases.Fm82BottomThirdSell.thirdSellThenNonBreakingSecondBuy` 给出 B-14 的两视角构造；`Chan.Audit.Cases.Fm82BottomThirdSell.literalSeparationFromHistory` 将同一构造行情的核与端价投影到字面载体，见证字面纯结构三卖与不破前低的二买回落同真、紧接段破前低为假。

### 入库与核验

* PR #2636，squash 提交 `ce46b9dbd552095e368e2dd0253bb966b048b5d2`，[独审评论](https://github.com/Newchanlun/NewChanlun/pull/2636#issuecomment-7505889636)。

### 留给后续

* B-10 等 [#2598 第 2 项](https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7508908486) 选定验收口径：改指已入库的结构分离见证，或由 `decl` 新增无均线字段的结构载体与声明。
