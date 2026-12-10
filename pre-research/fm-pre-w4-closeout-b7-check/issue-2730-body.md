Part of #2293

## 目标

总计划第 2.4 节把 M19a（`Chan/Hypotheses`，命名假设与条件定理）归 FM-51。模块的声明已随 #2296 的交付与 #2484 的改述进入主干并入声明锁（`formal_math/Chan/Hypotheses/Dynamics.lean`）。本票把模块卡片与计划附录列的定理证出来，把每个命名假设的满足见证、违反见证与去假设反例入库，并让本模块过门禁 14。主干上已有不少相关定理与判例（见「主干现状」），立项的第一件事是逐项对照，已有的直接引用，不另证；对照要读陈述本身，不只看名字。

## 待证清单

下列各项是目标，不是已证事实。来源：总计划第 2.4、5.2 节、M19a 卡片与门禁表第 14 条（本机 `/home/workspace/fm/FM-MASTER-PLAN-v2.md`，SHA-256 `051c25e62759ac4a01204dec6e3d054d334dd08cc717e677989e67e54c48447b`）；#2296 计划附录 r2 第六节（本机 `/home/workspace/fm/w2-2296-plan-appendix.md`，SHA-256 `881a1cc7673c7d9462ee6eb90cf8ab38b7f5e488a439140b05f2b5bff9633292`，该附录自述是规划稿，待证对象是目标，不是已证事实）。

1. 每个命名假设的满足见证与违反见证（附录第六节；M19a 卡片）。主干 `Chan/Hypotheses/Dynamics.lean` 现有 `LivenessHyp`、`InertiaHyp`、`ExhaustionHyp`、`PullbackHyp`、`LinearPullbackHyp`、`SymUnimodalBarGroupHyp`、`DivReturnsToCenterHyp`，以及极小市场模型上的 `EfficientPriceMarket`、`NonIdenticalTrading`。立项时先列哪些已有见证，缺的补。
2. 第 30 课两前提在轨迹层没有内容（附录第六节；M19a 卡片）。立项时先定「在轨迹层没有内容」在现行声明上的陈述形状（例如任一价格轨迹都能由同时满足两前提的带标签市场产生）。
3. 惯性下的三条界（附录第六节；M19a 卡片，卡片记常数 133 与 161 出自动力学复核线程，标【实测·前序】）。立项时先找到这三条界的原始表述与常数的来历；找不到的登记为形状未定并写明缺什么。
4. 越沿定理（附录第六节写作 `crossing_of_pullback_exhaustion`，即 #2322 第 7.2 节纸面证明的 Lean 版）。#2484 已把它写成主干定理（`Chan/Proofs/DynamicsCrossing.lean`，PR #2541），立项时核对陈述是否就是附录所指，是的话引用。
5. 去掉衰竭或去掉回复后的反例（附录第六节），以及 M19a 卡片的「每条条件定理逐个去假设的反例，去掉背驰前提的反例」。
6. M19a 卡片的其余定理：衰竭加回复推出在有时间上界的窗口内回到最后中枢；对抗延拓定理；弱安全性定理。弱安全性已由 #2669（FM-50）入库（见该票对账评论第 3a、3b 项），立项时核对后引用。「有时间上界的窗口内回到」与 D2 的落核式（主干 `ChanDyn/Well.lean` 的 `thm_returnUnderBudget_refuted_all_deadlines` 是否定结果）以及 B-17 的越沿式不是同一个命题，立项时写清各自是哪一个。
7. 门禁 14（总计划门禁表第 14 条）：对每个命名假设查五项：不是 `axiom`；有满足见证和违反见证；所在条件定理逐个去假设、去背驰前提都有反例；依赖闭包不含登记为结论谓词的常量；有正仿射等变引理。立项时逐个假设列表，缺的补成陈述或见证；门禁 14 在 `formal_math/verification/` 下现有哪些机检、哪些只能人工核，写清楚。
8. B-17 的声明评审（计划附录批次表第 7 批的进入条件）。附录写的是删除之前的状态：「纸面证明没有用 `divNow`、惯性、活性三个前件，开工前须先过声明评审决定三个前件的去留」。#2484（2026-12-06 关）已处理：旧命题 `DivReturnsToCenterStmt` 删去，新命题 `Chan.Hypotheses.DivReturnsToCenterHyp` 是不带推力或回复前件的经验假设，推力衰竭加一致正回复是越沿的一组充分条件、已是主干定理（[交付记录](https://github.com/Newchanlun/NewChanlun/issues/2484)）。立项时核对这一处理是否已满足附录的进入条件，满足的在本票记一句，不满足的写明还缺什么。

## 主干现状（`2663371682`，2026-12-10 检索）

- `Chan/Hypotheses/Dynamics.lean`：上面第 1 项列的命名假设，另有 `DynamicsInputs`、`DynamicsHypBundle`、`TaggedMarket` 等结构。
- `Chan/Proofs/`：`DynamicsCrossing.lean`（`scalar_crossing`、`crossing_of_exhaustion_pullback_raw`、`crossing_of_exhaustion_pullback_budget`、`crossing_of_exhaustion_pullback`、`divReturnsToCenterHyp_of_exists_exhaustion_pullback`）、`DivergenceLimitsBoundedTerm.lean`（活性与有界终结）、`DivergenceCloseout.lean`、`LivenessBasics.lean`（弱安全两读法）、`DirectionReadersDefs.lean`。
- `ChanTest/`：`DynamicsCrossingWitnesses.lean`（`wit_consol_refutes_divReturnsToCenterHyp`、`wit_trend_refutes_divReturnsToCenterHyp`、`wit_active_agreement`、`wit_crossed_without_budget`）、`Closeout2322Witnesses.lean`、`Closeout2322Regressions.lean`、`Fm2555StructureWitnesses.lean`、`Fm2556NestedAndLimitsWitnesses.lean`。
- `ChanDyn/Well.lean`（D2 的否定结果等）与审计线 `Chan/Audit/Math/Fm83Return.lean`。
- 这次检索只按声明名找，立项时逐项对照主干。

## 依赖

总计划第 5.2 节：FM-51 依赖 FM-25（#2708）、FM-41（#2718）、FM-50（#2669，已关）；第 5.2 节给本票的例外：过门禁 14。计划附录批次表把本票列为批 7，进入条件是 FM-25、FM-41、FM-50 关闭，且 B-17 的声明评审完成（见第 8 项）。本票的起草以主干为基线先做；冻结等 #2718 关票之后再做。FM-52 依赖本票。

## 做法

本票承接八步（总计划第 3.3 节）里的第 7、8 步，不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。走法沿用 W3（#2590 至 #2593、#2596）：

1. **立项。** 主控把待证清单每一项写成 Lean 陈述（`theorem … := by sorry`，本机过类型检查），贴在本票评论里。与主干已有定理同题的，直接引用主干定理，不另证。
2. **反例先行（总计划第 3.5 节）。** 非作者对每条陈述做有界穷举找反例、跑平凡战术探针、读陈述；穷举域要包含字段乱填但仍合法的输入。阻断清单封闭：有反例、前提不可满足、与票面对应项的意思不符、类型检查不过。搜到反例的陈述退回第 1 步，反例入 `ChanTest/`。
3. **冻结陈述。** 过了第 2 步的陈述文件进只放冻结件的孤立分支，SHA-256 贴在本票评论里。此后证不出不改陈述，交不可证报告（总计划第 3.8 节的模板）。
4. **证明。** 三级阶梯（用户 2026-12-07 在 W3 线程选定）：第一级 Mac 上 `gemini-4-neon`（`thought_level` 取 `high`）把冻结陈述跑一遍；第二级 Mac 上 `gpt-6.2-astra`（`reasoningEffort` 取 `xhigh`）只跑第一级失败的；第三级主控在本机串行；仍证不出交不可证报告。每一级至多试两次。各级尝试数与通过数记在本票。
5. **证明后审计。** 主控用脚本比对入库定理的签名与冻结件，本机编译，查 `#print axioms` 与禁用构造。
6. 证明进 `formal_math/Chan/Proofs/`，见证与反例进 `formal_math/ChanTest/`，分支角色 `proof`。发现受锁声明本身有问题时不改声明，在本票登记；确需新增受锁声明时从八步的第 1 步走，只增不改，开 `decl` 角色的 PR 之前在本票留评论。

## 验收

- 待证清单每一项有结论：定理（全限定名）、反例（内核见证），或未决（附不可证报告）。
- 入库 PR 的七步闸门通过；零 `sorry`、零 `native_decide`、零自定义公理。
- 非作者独立核验给出绑定 `head_sha`、`base_sha`、`base_branch` 与 `git patch-id --stable` 的 `PASS` 或 `PASS+NOTES` 后，由主控按 `.agents/playbooks/shipping.md` 合入。
- 各级尝试数与通过数贴在本票。
- 关票前发结论对账评论（起草、非作者核对、发布）。
- 需要动 `formalization.yaml` 或 `HISTORY.md` 的登记，由 `decl` 角色的收尾 PR 做，同批的票合成一批。

