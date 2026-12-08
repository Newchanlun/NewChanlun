author:	xy7365527-lang
association:	member
edited:	false
status:	none
--
## 第 1 步「逐组对照主干」的清点任务书（派 Mac，`gemini-4-neon`，`thought_level` 取 `high`）

以下是任务书原文，贴在这里备查。

你是缠论形式化（仓库 `Newchanlun/NewChanlun`，独立 Lean 包 `formal_math/`）审计线的清点工位。本任务只读：把审计票 #2626（FM-80）、#2627（FM-81）、#2628（FM-82） 的第 1 步「逐组对照主干」做出来，给出逐条表。不写 Lean 证明，不改仓库，不评论任何 issue 或 PR。

## 对象

- 票（先读票面，票面列了各组主题、封闸审计的分类、计划附录的条目）：https://github.com/Newchanlun/NewChanlun/issues/2626 、https://github.com/Newchanlun/NewChanlun/issues/2627 、https://github.com/Newchanlun/NewChanlun/issues/2628。取法：`gh issue view <号> --repo Newchanlun/NewChanlun --json body -q .body`。
- 基线：主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`。源码取法：`gh api repos/Newchanlun/NewChanlun/tarball/37cb70ab3d02c490e6c244e5d694de530c5bad6b > src.tar.gz` 后解包，只读其中的 `formal_math/`。
- 清单 B 各组的登记在 `formal_math/formalization.yaml`（46 条，每条有 `id`、`title`、`exact_proposition`、`disposition`、`literal_lean_defs`、`target_modules`、`audit_status`、`target_audit_status`、`history_revision`、`citations` 等字段）与 `formal_math/HISTORY.md`。这两份文件单行很长，检索时截断输出。
- #2296 封闸审计的逐组记录：`git fetch` 不要在 Mac 主检出里做；用 `gh api "repos/Newchanlun/NewChanlun/contents/pre-research/fm-pre-2296-seal-audit/logs/46组.md?ref=c0b5fc9289ed89dd1a59c8eb5ca220a1c1f244ae" -q .content | base64 -d` 取（同目录还有 `30组状态差额.md`、`审计.md`）。它的分类是 2026-12-07 的，之后主干又进了 PR #2600、#2601、#2606、#2607、#2610、#2617、#2620、#2621，你要按现在的主干重核，不照抄。

## 要做的事

对票面的每一组（B-x）与「计划附录第七节列的本票条目」的每一条，在基线源码的 `formal_math/Chan/Audit/Literal`、`Chan/Audit/Math`、`Chan/Audit/Separation`、`Chan/Defs`、`Chan/Hypotheses`、`Chan/Proofs`、`ChanTest`、`ChanExplore` 里查：

1. 该组的原典字面版声明（`Chan/Audit/Literal`）有哪些，给全限定名与文件行号。
2. 对它的机检否证、分离见证或判例（`Chan/Audit/Math`、`Chan/Audit/Separation`、`ChanTest`）有哪些，给全限定名与文件行号，并用一句话写它的陈述实际说了什么（照签名写，带前提的不写成无条件）。
3. 该见证的输入是从构造出的行情、段表经主干定义算出来的，还是直接填的自由布尔或自由数值（后者单独标出）。
4. 严格修复版在 `Chan/Defs` 的落点（全限定名）。
5. 结论三选一：已有（列名字）、缺（写明缺的是哪一种：字面版声明、否证、分离见证、判例记录、台账状态）、性质上不适用（写理由，例如该组只是登记或排除）。
6. `formalization.yaml` 里该组的 `audit_status` 与 `target_audit_status` 现值。

附录条目逐条单列一行，同样给：已有（全限定名与行号）或缺。判断「已有」的标准是你读过该定理的签名并确认它说的就是这一条；只是名字像的记为「疑似，未确认」。

## 环境与纪律（照做）

- 你在 Mac 上。Mac 主检出 `/Users/silencehan/Projects/NewChanlun` 与 `/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix` 只读，不得修改、不得在其中 `git fetch` 或建工作树。共享依赖缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages` 与只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 不得写入。严禁触碰仓库里的旧目录 `formal/`。本任务不需要编译 Lean，不要准备依赖副本。
- 先 `df -h` 看空间。任务目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-survey-a`（只放报告、脚本、日志）；源码压缩包与解包目录放 OrbStack 原生文件系统或 macOS 根卷的临时目录，用完删除，不放外置盘。
- 每条 shell 命令保持短、单一用途；多行脚本先写成文件再运行。后台任务没有结束之前不结束回合。
- 不要向主控提问后等待；拿不准的地方照你的判断做，在报告的「未核实」一节写明。
- 每做完一组就把结论追加进任务目录的 `REPORT.md`，不要攒到最后。
- 只写逐条核实过的事实，不写总括。计数要写明是用什么检索得到的。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-audit-survey-a"`，回报新提交的 SHA。这是唯一允许的推送。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。

## 交付

回复正文里直接给出完整的逐条表（每张票一张表，附录条目另一张表），以及「未核实」一节与镜像提交 SHA。不要只写「见报告」，主控跨机读不到 Mac 的路径。最后一行写 `RESULT: 已有 <数>，缺 <数>，不适用 <数>，镜像 <SHA>`。

--
author:	xy7365527-lang
association:	member
edited:	false
status:	none
--
## 第 1 步清点回报（Mac，`gemini-4-neon`，只读清点，未编译）

以下是清点工位的回报原文中与本票有关的部分（本票各组的逐组表、三张票合在一起的附录条目表、未核实、计数）。主控没有逐条复核；据此补缺立项时再逐项核。回报里说它读不到计划附录原文，因此 #2627 附录条目 1 记为疑似、条目 3 的 P1-1 与 P1-2 没有解出指代，这两处由主控对照附录与裁定书补。镜像提交 `42349b247f9c67d510421ed94202e91dc9cdefb7`（分支 `wip/fm-pre-research-mirror`，目录 `pre-research/fm-pre-w4-audit-survey-a/`）。

---

基线提交：`37cb70ab3d02c490e6c244e5d694de530c5bad6b`（`Newchanlun/NewChanlun`，仅只读解包 `formal_math/`，用完已删除临时源码目录）。
检索基数说明：`find formal_math/Chan formal_math/ChanTest formal_math/ChanExplore -name '*.lean' | sort | wc -l` 得 145 个 `.lean` 文件（其中 `Chan/Audit/` 含 8 个文件：Literal 5 个、Math 2 个、Separation 1 个）；正则 `^- id:\s*["']?(B-\d+)["']?\s*$` 扫描 `formalization.yaml` 得 46 组，本清点覆盖 B-1 至 B-14（14 组）与三张票计划附录第七节共 14 条。
本地报告已写入 `REPORT.md`（Mac 路径 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-survey-a/REPORT.md`） 并推送镜像分支 `wip/fm-pre-research-mirror`，提交 SHA：`42349b247f9c67d510421ed94202e91dc9cdefb7`。

## 票 #2626（FM-80，结构主线，B-1 至 B-5）

| 组 | 原典字面版声明（`Chan/Audit/Literal`） | 机检否证、分离见证或判例（`Chan/Audit/Math`、`Chan/Audit/Separation`、`ChanTest`）及一句话陈述 | 输入来源（构造行情或段表经主干定义 vs 自由布尔或自由数值） | 严格修复版在 `Chan/Defs` 落点 | 结论 | `formalization.yaml` 审核状态（`audit_status` / `target_audit_status`） |
|---|---|---|---|---|---|---|
| B-1 | `Chan.Audit.Literal.LevelRuleOutcome`（`SignalsAndLevels.lean:18`）、`b1_ruleA_unboundedExtLiteral`（`:32`）、`b1_ruleB_nineSegUpgradeLiteral`（`:39`）、`b1_ruleC_sameLevelDecompLiteral`（`:48`）、`b1_outcomeLevel`（`:53`）、`b1_outcomeUnitCount`（`:60`）、`b1_ruleAAndRuleBAgreeOnLevelLiteral`（`:69`）、`b1_threeLevelRulesSeparated`（`:79`） | `Chan/Audit/Math` 与 `Chan/Audit/Separation` 均无 B-1 定理。`ChanTest` 仅有分项配置回归：`ChanTest.Closeout2320Regressions.w11c_core_break_without_retest`（`Closeout2320Regressions.lean:258`，在单段脱核 4 段输入 `w11cSteps` 上证默认 `carryNineRule` 给 `some 0`）、`w13_nocap_continuous_vs_unretested`（`:688`，证 `noCapRule` 在 `w8bSteps` 给 `some 0`、在 `w11cSteps` 给 `none`）、`w12_same_level_depth_dispatch`（`:680`，证 `sameLevelRule` 目标层 0 与 1 的分派）；另有并行规则分歧见证 `ChanTest.CleanSplitWitnesses.witness_shortest_l0_diff9`（`CleanSplitWitnesses.lean:162`）、`witness_shortest_l1_diff13`（`:199`）与 `ChanTest.SameLevelSearchLeadWitnesses.witness_lead4_divergence`（`SameLevelSearchLeadWitnesses.lean:47`）。 | 字面版 `b1_ruleA/B/C` 仅接收自由数值 `baseLevel segCount : Nat`（未从行情或段表经主干定义算出，单独标出）；`ChanTest` 上述回归输入为显式构造的段列或折线，经主干 `BlockRule.rank` 与规范塔定义计算。 | `Chan.Defs.Level.carryNineRule`（`CarryNine.lean:181`）、`Chan.Defs.Level.noCapRule`（`NoCap.lean:25`）、`Chan.Defs.Level.sameLevelRule`（`SameLevel.lean:16`）、`Chan.Defs.Level.cleanSplitRule`（`CleanSplit.lean:158`）、`Chan.Defs.Level.sameLevelSearchLeadRule`（`SameLevelSearchLead.lean:21`） | 缺（缺 `Chan/Audit/Math` 或 `Chan/Audit/Separation` 中同一段表经主干三规则产出两两不同结果的机检分离见证、字面命题否证，及 `formalization.yaml` 的 `audit_status` 登记） | `null` / `"已分离"` |
| B-2 | `Chan.Audit.Literal.b2_isEndpointExtremumSeg`（`OrderAndCenter.lean:395`）、`b2_connectedAltTriple`（`:408`）、`b2_tripleCommonOverlap`（`:431`）、`b2_tripleStrictOverlap`（`:442`）、`b2_reply019ConnectedThreeAlwaysOverlapLiteral`（`:455`）、`b2_reply019NoBoundaryOnlyOverlapLiteral`（`:463`）、`b2_upTripleNoBreakPriorLow`（`:470`）、`b2_lesson67SameUpSegAdjacentPairBool`（`:492`）、`b2_lesson67SameUpSegAdjacentPair`（`:504`）、`b2_lesson67SameUpSegAlwaysOverlapsLiteral`（`:518`） | `Chan.Audit.Math.LiteralRefutations.refute_b2_reply019ConnectedThreeAlwaysOverlapLiteral`（`LiteralRefutations.lean:59`，否证相连交替三段必有非空闭交）、`refute_b2_reply019NoBoundaryOnlyOverlapLiteral`（`:79`，否证相连交替三段必有正宽公共交）、`refute_b2_lesson67SameUpSegAlwaysOverlapsLiteral`（`:108`，否证同向上线段内相邻向上笔必有公共交）。 | 构造出的三段折线 `b2OverlapSegA/B/C`、`b2StrictSegC` 与 7 笔序列 `b2Lesson67Strokes`，经独立字面模型谓词（非主干 `segmentTrace`/`Center`）算出，无自由布尔占位。 | `Chan.Defs.Center.CanSeedCenter`（`Center.lean:20`）、`Chan.Defs.Center.window?`（`Center.lean:82`） | 已有（`refute_b2_reply019ConnectedThreeAlwaysOverlapLiteral`、`refute_b2_reply019NoBoundaryOnlyOverlapLiteral`、`refute_b2_lesson67SameUpSegAlwaysOverlapsLiteral`） | `"已否证"` / `"已否证"` |
| B-3 | `Chan.Audit.Literal.CenterCore`（`OrderAndCenter.lean:530`）、`b3_priceNoBreakZg`（`:539`）、`b3_priceNoBreakZd`（`:549`）、`b3_touchesCenterOscillation`（`:559`）、`b3_validUpLeaveAndFirstRetest`（`:594`）、`b3_validDownLeaveAndFirstRetest`（`:621`）、`b3_isLiteralThirdAtLocalBool`（`:648`）、`b3_noPriorLiteralThirdBool`（`:654`）、`b3_validUpLeaveAndFirstRetestAt`（`:678`）、`b3_validDownLeaveAndFirstRetestAt`（`:701`）、`b3_thirdBuyAtLiteral`（`:720`）、`b3_thirdSellAtLiteral`（`:739`）、`b3_literalThirdDisjointFromOscillation`（`:752`） | `Chan.Audit.Math.LiteralRefutations.refute_b3_literalThirdDisjointFromOscillation`（`LiteralRefutations.lean:136`，以中枢核 `[10, 20]` 与连续离开回试两段 `15->30->20` 否证含等号字面第三类买卖点与触及即震荡互斥）。 | 构造出的中枢核 `b3CoreZ` 与两段相连段列 `b3Segs` 经独立字面模型算出（未调用主干 `Center.window?`/`thirdAt`），无自由布尔占位。 | `Chan.Defs.Center.thirdAt`（`Center.lean:138`）、`Chan.Defs.Order.overlaps`（`IntervalAlg.lean:14`）、`Chan.Defs.Base.hasInclusion`（`Kline.lean:35`）、`Chan.Defs.Dynamics.ForceCompareMode`（`ForceSpec.lean:103`）、`Chan.Defs.Dynamics.forceWeaker`（`ForceSpec.lean:110`） | 已有（`refute_b3_literalThirdDisjointFromOscillation`） | `"已否证"` / `"已否证"` |
| B-4 | 无（`formalization.yaml` 的 `literal_lean_defs` 为空，`Chan/Audit/Literal` 无 B-4 声明） | `Chan/Audit/Math` 与 `Chan/Audit/Separation` 无 B-4 见证。`ChanTest` 中有两条相关但未完全对题的构造：`ChanTest.Closeout2320Regressions.w10b_legal_nonpreferred_seed_split`（`Closeout2320Regressions.lean:234`，仅比 `seededRule` 在 3 段与 9 段上的 `rank`/`preferred`，未比买卖点信号）；`ChanTest.Fm2597SmallToBigWitnesses.eval_T6_strongest_and_third_relation`（`Fm2597SmallToBigWitnesses.lean:645`，在同段表 `dT6OldSteps` 上构造两份手构 `StageLedger` 的 `Decomposition`，证 `thirdPoint` 一假一真，但非同一折线的两座合法塔，且非第 54 课 `054:58` 折线）。 | `w10b` 由 9 段输入经主干 `seededRule` 计算；`eval_T6_strongest_and_third_relation` 由 10 段段表与两份手构 `StageLedger` 经主干 `thirdPoint` 与候选二买谓词计算，无自由布尔，但未由 `LevelTower` 生成双合法分解。 | `Chan.Defs.Level.ValidDecomp`（`Canonical.lean:15`）、`IsLocalCanonical`（`:33`）、`IsGlobalCanonical`（`:77`）、`IsGlobalCanonicalBy`（`:88`）、`Chan.Defs.Signal.firstPoint`（`Points.lean:73`） | 缺（缺 `Chan/Audit/Separation` 中同一折线经主干定义产生双合法分解并使同一切点买卖点不同的分离见证，及 `formalization.yaml` 的 `audit_status` 登记） | `null` / `"已分离"` |
| B-5 | 无（`formalization.yaml` 的 `literal_lean_defs` 为空，`Chan/Audit/Literal` 无 B-5 声明） | `Chan/Audit/Math` 与 `Chan/Audit/Separation` 无 B-5 见证。`ChanTest` 仅有四基底各自独立回归：`ChanTest.Closeout2321Regressions.w13_segmentBase_end_to_end`（`Closeout2321Regressions.lean:220`）、`w14_w15_fractalDirect_and_klineOverlap`（`:227`）、`w16_tickBase_flat_span`（`:236`）及 `ChanTest.Fm10dBaseRegressions` 的 `w13`/`w14`/`w15`/`w16` 回归，均未在同一 K 线输入上对比不同基底产出的最小中枢差异。 | 上述回归的输入均为构造的 K 线或成交序列经主干各基底构建器算出，无自由布尔。 | `Chan.Defs.Base.BaseInterface`（`Instance.lean:46`）、`segmentBase`（`:54`）、`fractalDirectBase`（`:73`）、`klineOverlapBase`（`:128`）、`tickBase`（`:135`） | 缺（缺 `Chan/Audit/Separation` 中同一 K 线输入在可比基底下产出不同最小中枢的分离见证，以及 `formalization.yaml` 的 `audit_status` 登记） | `null` / `"已分离"` |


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

--
