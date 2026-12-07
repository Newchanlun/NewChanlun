证明入库已合入（2026-12-07）：PR #2571，合入提交 `beca2bbd4b39f744ce1a535136cd449c97fa8a3f`。

七项各自的结论与主干定理（命名空间均在 `Chan.Proofs.PenInvariants*` 下）：

1. 预算充分（`R-5`）：成立。`PenInvariantsBudget.r5_penPivots_budget_sufficient`、`r5_saturatePivots_reaches_fixpoint`。对任意线性序价格类型、笔规则、合并 K 线列与破平策略，设扫描到的局部分型数为 n：从解析器实际折栈得到的锚链出发，成功修补至多 2n² 次；以 2n²+1 为燃料返回的链，再从链首调用 `penRepair` 必得 `none`，因而满足 `penChoicesSaturated`。无额外输入前提。从不动点到声明式饱和是单向的，反向有反例（已入 `ChanTest.PenInvariantsWitnesses`）。上界 2n² 是否紧没有证。
2. INV-1：成立，四个子项齐全（保序子列且相邻合法；同时满足旧 S 与强化的 S⁺；扫描非空则输出非空；连接不截断）。`PenInvariantsDecomp.inv1_validPenDecomp`、`inv1_validPenDecompOld`、`inv1_nonempty_of_scan_nonempty`，加主干已有的 `Chan.Proofs.PenSublist.penPivots_sublist`、`Chan.Proofs.PenBridge.penPivots_isChain_validPenPair`、`parsePens_length_eq`。
3. INV-2：成立。对偶是价格反序加顶底互换，时间顺序与破平策略不变。`PenInvariantsDual.inv2_penPivots_dual`、`inv2_parsePens_dual`、`inv2_penOnlineState_dual`、`inv2_validPenDecomp_dual`。
4. INV-P1 至 INV-P3：成立。`PenInvariantsPolarity.inv_p1_stack_bottom_kind`、`inv_p2_stack_bottom_monotone_replace`、`inv_p3_penPivots_has_global_extreme`。INV-P3 允许等值，不声称位置唯一。
5. T-U1-2 与 6. `R-10`：成立，是同一条任意规则定理 `PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule` 在不相交开关为假、为真时的两个特化（`item5_tu12_unique_decomp`、`item6_r10_unique_decomp_disjoint`）。前提是输入无包含、按位置相邻的局部分型都能在该规则下成笔；不是无条件唯一。
7. 状态判据：成立，三者两两等价。`PenInvariantsState.item7_penOnlineState_none_equiv`。

核验：三轮非作者核验（`gpt-6.2-astra`），第一轮逐项对照裁定原文确认七项陈述到位，阻塞项都是文档串与 PR 正文的文字；第三轮 `PASS+NOTES`。结论与绑定见 https://github.com/Newchanlun/NewChanlun/pull/2571#issuecomment-7471610916 。

还欠一件：验收最后一条「第 1 项的结论写回 `Pen.lean` 那段注释」。注释现在写的是待证义务（PR #2562），要改成指向上面的定理名；这是 `decl` 角色的改动，并入合并的 `decl` PR，见 https://github.com/Newchanlun/NewChanlun/issues/2557#issuecomment-7471033680 。本票在那之后关闭。

未处理并照实登记的一点：`PenInvariantsBase` 有几条辅助引理与 `PenBridge`、`PenSublist` 的私有引理同题重复，其中一条是独立证明的公开定理、一个是公开缩写。不影响结论，去重留作后续清理。

