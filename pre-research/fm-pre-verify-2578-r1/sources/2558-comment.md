两条 B-7 字面命题的否定已入库（2026-12-07）：PR #2573，合入提交 `b29b1f92c761b6b19f1f810e37f245396ed0459d`。

- 新模块 `Chan/Audit/Math/MainlinePenRefutations.lean`：
  - `Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral`（经 `W7c`，两条分解首端不同）与 `refute_b7_penDecompUniqueLiteral_by_f6`（经 `F6`，两条分解同首端），结论都是 `¬ Chan.Audit.Literal.b7_penDecompUniqueLiteral`。
  - `refute_b7_penOnlineStateAlwaysSomeLiteral`（经 `W8a`），结论是 `¬ Chan.Audit.Literal.b7_penOnlineStateAlwaysSomeLiteral`。
  - `exW8c_penOnlineState_some`：与 `W8a` 对照的正例，同一规则与破平策略下已有保留分型，返回向上延伸状态。
- 否定的是相对主干 `ValidPenDecomp`、`penOnlineState` 的字面读法，不是说原文错了。它与 #2560 带前提的唯一性不矛盾：`W7c`、`F6` 都满足无包含，但不满足「相邻局部分型均能成笔」（`W7c` 的中心 1 到 3 间距为 2，`F6` 的 9 到 10 间距为 1，老笔规则要求至少 4）。
- `LiteralRefutations.lean` 两条补充见证文档串的那处措辞已订正为「本见证满足该字面命题的前提，但不满足其结论」。
- 三轮非作者核验（`gpt-6.2-astra`），第三轮 `PASS`，结论与绑定见 https://github.com/Newchanlun/NewChanlun/pull/2573#issuecomment-7472145987 。

还欠一件：台账 B-7 的修订句现在写的是「两条否定已在仓外验证，待独立的 audit PR 入库」，要改成已入库并写上面的定理名；`decl` 角色，并入第二个合并的 `decl` PR（与 #2570 第二部分一起）。本票在那之后关闭。

