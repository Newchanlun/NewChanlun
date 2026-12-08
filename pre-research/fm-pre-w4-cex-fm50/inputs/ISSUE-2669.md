[task] FM-50 M18 证明：柱集可观测与最终稳定、分解存在、弱安全两读法、有界终结的共用界
OPEN
Part of #2293

## 目标

总计划第 2.4 节把 M18（`Chan/Defs/Limits/Liveness`，无限走势与可观测性）归 FM-50。模块的声明已随 #2296 的交付进入主干并入声明锁：主干 `45472a75a0f72140f85ebdad99d4d9bc54fa38c6` 上，我用正则从 `formal_math/Chan/Defs/Limits/Liveness.lean` 取出的顶层声明名（`def`、`abbrev`、`structure`、`inductive`）是 10 个，都在 `formal_math/statement-lock.json` 里。总计划第 2.6 节把 M18 记为小改（活性改为命名假设）。本票把计划附录列的定理证出来，把反例与见证入库。主干上已有不少同题或相近的定理（见「主干现状」），立项的第一件事是逐项对照，已有的直接引用，不另证；FM-21（#2649）立项时按名字检索漏判过一处口径差，对照要读陈述本身。

## 待证清单

下列各项是目标，不是已证事实。来源：总计划第 2.4、2.5、5.2 节（本机 `/home/workspace/fm/FM-MASTER-PLAN-v2.md`，SHA-256 `051c25e62759ac4a01204dec6e3d054d334dd08cc717e677989e67e54c48447b`）；#2296 计划附录 r2（本机 `/home/workspace/fm/w2-2296-plan-appendix.md`，SHA-256 `881a1cc7673c7d9462ee6eb90cf8ab38b7f5e488a439140b05f2b5bff9633292`，该附录自述是规划稿，待证对象是目标，不是已证事实）。

1. 柱集可观测（`PrefixObservable`）与最终稳定（`EventuallyStable`）的基本引理（附录第四节）。立项时列出候选引理。
2. 新式 `DecompExistsSpec` 对一切规则成立（附录第四节）。
3. `weakSafety_imp_unbounded` 与 `weakSafety_exit_in_third_leg`（附录第四节；附录第九节「弱安全」一行：`WeakSafetySpec` 与 `UnboundedWeakSafetySpec` 两读法）。
4. 有界终结（附录第九节「有界终结」一行）：现式所有层深共用一个步数界，另一读法步数界随层深变化；给两读法的蕴含方向，以及共用界的反例或证明。附录难点栏写明共用界可能为假，允许以反例收口。
5. B-37 的否证证书入库（附录第四节）。审计线 #2630 的结论对账（https://github.com/Newchanlun/NewChanlun/issues/2630#issuecomment-7513078608 ）记了 B-37 已入库的部分与仍缺的部分，本项从那里接着做，缺的若仍缺主干接口，照实登记。
6. 稠密性：总计划第 5.2 节写明是延伸目标，做不到不阻塞关票。
7. 附录难点栏：同级别规则下的规范唯一不能整句列为待证，见 FM-21。本票不列。

## 主干现状（`45472a75a0`，2026-12-08 检索）

- `formal_math/Chan/Proofs/DivergenceCloseout.lean` 有 `weakSafety_imp_unbounded`（第 187 行）与 `weakSafety_exit_in_third_leg`（200），第 3 项很可能已有。
- 引用到 `DecompExistsSpec`、`WeakSafetySpec`、`BoundedTerminationSpec` 等的还有 `formal_math/Chan/Proofs/DivergenceLimitsBoundedTerm.lean`、`formal_math/Chan/Audit/Math/Fm84EmptyTower.lean`、`formal_math/Chan/Audit/Separation/Fm84TiedCuts.lean`、`formal_math/ChanTest/Fm2556NestedAndLimitsWitnesses.lean`、`formal_math/ChanTest/Closeout2322Regressions.lean`。
- 这次检索只按名字找，立项时逐项对照主干。

## 依赖

总计划第 5.2 节：FM-50 依赖 FM-21（#2649）。第 5.2 节给本票的例外：稠密性是延伸目标。FM-51 依赖本票。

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

