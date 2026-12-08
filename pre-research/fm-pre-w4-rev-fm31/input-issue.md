Part of #2293

## 目标

总计划第 2.4 节把 M11（`Chan/Defs/Base/Fractal`）归 FM-31。模块的声明已随 #2296 的交付进入主干并入声明锁：主干 `10cd29857b1805699638177e05324c6cf152c2e5` 上，我用正则从 `formal_math/Chan/Defs/Base/Fractal.lean` 取出的 13 个顶层声明名（`def`、`abbrev`、`structure`、`inductive`）都在 `formal_math/statement-lock.json` 里。总计划第 2.6 节把 M11 的卡片记为不变，没有重写；本票的待证对象取计划附录第五节那一行，加一条 2026-12-08 追加的读数。

## 待证清单

下列各项是目标，不是已证事实。来源：总计划第 2.4、2.5、5.2 节（本机 `/home/workspace/fm/FM-MASTER-PLAN-v2.md`，SHA-256 `051c25e62759ac4a01204dec6e3d054d334dd08cc717e677989e67e54c48447b`）；#2296 计划附录 r2（本机 `/home/workspace/fm/w2-2296-plan-appendix.md`，SHA-256 `881a1cc7673c7d9462ee6eb90cf8ab38b7f5e488a439140b05f2b5bff9633292`，该附录自述是规划稿，待证对象是目标，不是已证事实）。

1. 无包含三元组上，`classifyTriple` 的分类互斥且穷尽（附录第五节）。
2. 分型极值落在值域内（附录第五节）。
3. 最小确认延迟读数（2026-12-08 追加，见 #2293 图正文 Decisions so far）：对分型扫描的输出，给出使 `Chan.Defs.Path.DelayedCausal` 成立的最小延迟与再少一步不行的见证，或延迟无界的见证。读哪个输出（分型的位置、种类、极值）在立项时分开定，各给读数；写法参照 FM-30（#2623）已入库的 `formal_math/Chan/Proofs/KlineBasicsDelay.lean` 与 `formal_math/Chan/Proofs/KlineBasicsSettled.lean`。

## 主干现状（`10cd29857b`，2026-12-08 检索）

- `formal_math/Chan/Proofs/PenInvariantsBase.lean` 有 `scanFractalsFrom_spec`（第 83 行）、`scanLocalFractals_pairwise_first`（127）、`scanLocalFractals_bars_getElem?`（134）。
- `formal_math/Chan/Proofs/PenInvariantsDual.lean` 有 `classifyTriple_dual`（78）、`dualLocalFractal_extreme`（139）、`scanLocalFractals_dual`（216）；`formal_math/Chan/Proofs/PenSublist.lean` 有 `penPivots_subset_scanLocalFractals`（213）。
- `formal_math/ChanTest/Closeout2321Regressions.lean` 与 `formal_math/ChanTest/Fm10dBaseRegressions.lean` 有具体输入上的回归，例如 `w2_classifyTriple_domain_and_dual`、`w2_classifyTriple_none_cases`、`w3_scanLocalFractals_and_mirror`。
- 用定理名检索 `Chan/Proofs`、`ChanTest`，没有命中第 1 至 3 项的同题一般定理。这次检索只按名字找，立项时逐项对照主干，检索不替代那一步。

## 依赖

总计划第 5.2 节：FM-31 依赖 FM-30（#2623），该票已关闭；第 5.2 节给本票的例外：无。计划附录批次表批 2 的进入条件是各自前驱关闭。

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

