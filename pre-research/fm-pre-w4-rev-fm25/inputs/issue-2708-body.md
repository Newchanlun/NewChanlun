title:	[task] FM-25 M15 证明：买卖点谓词族的蕴含关系、三类点重合、级别定理、完备性结构版与阶段反例
state:	OPEN
author:	xy7365527-lang (逢亮)
labels:	wayfinder:task
comments:	2
assignees:	
projects:	
milestone:	
issue-type:	
parent:	Newchanlun/NewChanlun#2293
sub-issues:	
sub-issues-completed:	
blocked-by:	
blocking:	
number:	2708
--
Part of #2293

## 目标

总计划第 2.4 节把 M15（`Chan/Defs/Signal`，买卖点谓词族）归 FM-25。模块的声明已随 #2296 的交付进入主干并入声明锁：主干 `8852fec33e` 上，我用正则从 `formal_math/Chan/Defs/Signal/` 下四个文件（`Phase.lean`、`Points.lean`、`Rhythm.lean`、`RhythmTimeline.lean`）取出的 45 个顶层声明名（`def`、`abbrev`、`structure`、`inductive`）都在 `formal_math/statement-lock.json` 里。本票把模块卡片与计划附录列的定理证出来，把反例与见证入库。主干上已有不少相关定理与审计判例（见「主干现状」），立项的第一件事是逐项对照，已有的直接引用，不另证；对照要读陈述本身，不只看名字。

## 待证清单

下列各项是目标，不是已证事实。来源：总计划第 2.4、2.5、5.2 节（本机 `/home/workspace/fm/FM-MASTER-PLAN-v2.md`，SHA-256 `051c25e62759ac4a01204dec6e3d054d334dd08cc717e677989e67e54c48447b`）；#2296 计划附录 r2（本机 `/home/workspace/fm/w2-2296-plan-appendix.md`，SHA-256 `881a1cc7673c7d9462ee6eb90cf8ab38b7f5e488a439140b05f2b5bff9633292`，该附录自述是规划稿，待证对象是目标，不是已证事实）。

1. 正式三买蕴含 `thirdAt`（附录第四节）。
2. 一类点蕴含结构条件与 `judge` 为真（附录第四节）。
3. 二类点蕴含其前两段处有一类点（附录第四节）。
4. 最强档蕴含离开段下标不小于成核起点加 3（附录第四节）。
5. 三类点的重合关系（附录第四节；M15 卡片）。
6. 买卖点级别定理（附录第四节；M15 卡片）。立项时先定它在现行声明上的陈述形状。
7. 完备性的结构版：任何走势类型的起点和终点都落在谓词族之一上（附录第四节；M15 卡片）。立项时先定「走势类型」取哪一层的完成块、「落在」怎么读。
8. M15 卡片的其余定理：分解不变量；买点定律的改正版（补上卖点一侧）；底、中间、顶三阶段的状态机定理。W3 校准批 #2596 已做过三阶段节奏，主干有 `Chan/Proofs/RhythmBasics.lean` 与 `RhythmTimelineBasics.lean`，立项时逐条对照，已有的引用。定不出陈述形状的登记为未决并写明缺什么。
9. 附录第四节的已知负面结果：阶段单向推进为假（附录记的独审读数是 0→1→0→3→2→3→0，切点 3、4、6 依次是震荡、离开、震荡），不列为待证，只入反例；立项时先核主干是否已有这条反例。
10. M15 卡片的反例与审计：两种合法分解对同一点是否第三类卖点结论相反；版本一与版本四判定不同的最小例；第三类卖点在底部误触发。审计线 #2628（FM-82）已入库若干判例（见「主干现状」），立项时逐条对照，已有的引用，缺的补。
11. 附录第四节的两条待裁事项：破坏与信号是否应当同判；#2320 裁定四的论证重做。立项时先查 #2296、#2555、#2570 的结论是否已经处理（#2555 的结论记了「离开段保留收笔（#2320 裁定四的 S2）」），已处理的引用；仍未裁的按普通决策起草并经非作者独审，或登记为未决，不改受锁定义。
12. 附录第四节要求本票把账本夹具一次做好，供 FM-41 共用。立项时先核附录所说的账本是否就是 `Chan.Defs.Signal.StageLedger`，再定夹具覆盖哪些阶段形状；夹具进 `ChanTest/`。

## 主干现状（`8852fec33e`，2026-12-09 检索）

- `Chan/Proofs/`：`RhythmBasics.lean`（17 条公开定理）、`RhythmTimelineBasics.lean`（43 条）、`SecondPointCandidatesAgreement.lean`（19 条）、`SecondPointCandidatesCausality.lean`、`SecondPointCandidatesRules.lean`、`SecondPointCandidatesMirror.lean`（各 8 条）、`RealEndpoints.lean`（24 条）、`DirectionReaders*.lean` 与 `TowerCloseout.lean` 在陈述或证明里用到 `Chan/Defs/Signal` 的声明。
- 审计线 #2628（FM-82）的入库文件：`Chan/Audit/Cases/Fm82BottomThirdSell.lean`、`Fm82Lesson54.lean`，`Chan/Audit/Separation/Fm82Oscillation.lean`、`Fm82SecondBuy.lean`、`Fm82ThirdPoints.lean`、`Fm82WeakSafety.lean`。
- 这次检索只按名字找，立项时逐项对照主干。

## 依赖

总计划第 5.2 节：FM-25 依赖 FM-24（#2695）；第 5.2 节给本票的例外：无。FM-41 依赖本票并沿用本票的账本夹具。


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

