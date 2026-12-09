author:	xy7365527-lang
association:	member
edited:	false
status:	none
--
陈述起草完成（Mac `gemini-4-neon`，提供方回报实际运行 `gemini-4-neon-high`），未审：

- 草稿在孤立分支 `pack/w4-stmts` 提交 `640664c5af670eb257729f395e2e3a662a045a8e`：`draft/Fm25Stmts.lean`（33 条 `theorem … := by sorry` 与 1 个辅助定义，SHA-256 `68e8ea8cb7d64a3663727a159097da3ca9da312228ca4ea5579f744ff7e3ef75`）、`draft/Fm25Witnesses.lean`（16 条见证，SHA-256 `c3624b9f67bcfe9072529a49a346c9873b137b1280a3ea459d41ab9b29a8816d`）。
- 起草报告（含逐项对照主干的表、第 11 项待裁事项的现状与评论链接、第 12 项夹具与 FM-41 的接口需求）：分支 `wip/fm-pre-research-mirror` 提交 `92faea2562312d61798a23fc038602974b8a0d86` 的 `pre-research/fm-pre-w4-draft-fm25/REPORT.md`。
- 起草方的几个判断，待反例先行核：第 7 项（完备性的结构版）在它选的读法下为假；第 6 项的跨级别部分与第 8 项的跨级买点定律登记为形状未定；第 9 项按附录读数入反例见证。

反例先行已派本机 Claude Opus 5.5（非作者，另一家族）。

--
author:	xy7365527-lang
association:	member
edited:	false
status:	none
--
反例先行（本机 Claude Opus 5.5，非作者）读数：33 条陈述 0 反例，前提都可满足，没有一条被单个平凡战术一步证完；见证文件两处要改；建议追加 3 条陈述与 1 条见证。报告与修订件在孤立分支 `pack/w4-stmts` 提交 `2730543d281060f9e4cc16141b7da667499b8670`：`cex-local/fm25/REPORT.md`（SHA-256 `68eac2df326ef8a2b4b88f9ad35bd8e52d3a0d7446172337318d56cbda25cda3`）、`draft/Fm25Stmts.revised.lean`（36 条，SHA-256 `3ba678146afd720dd3d55554fd0f6da6a07ea901f0b25c330a43fc775f34a937`）、`draft/Fm25Witnesses.revised.lean`（18 条，SHA-256 `8ac31d04457cd3aaf3a75ca5edd040d0ffb80d55ab8ba5faedbe8df9534872ef`）。

- 第 7 项（完备性的结构版）：起草方「为假」的结论成立，但它给的两条反例只因读法取窄才成立（起点 0 处任何谓词都无信号是定义所致；非背驰趋势反例固定了力度与观察起点；盘整反例固定了账本）。反例先行另给两种读法 `StructuralCompletenessR1`（同一分解里有分类的完成块，去掉数据起点与分解首切点，观察起点任取，力度取存在，谓词族含中枢震荡点）与更宽的 `StructuralCompletenessR2`（同段表上任取合法分解），两种读法下都有反例。最小例段表 `[0, 1, 0, 3, 2]`：终点 4 处离开段是成核的第三段，过不了 `thirdAt` 的时序门。
- 第 5 项追加二类点最强档与三类点重合的一般形 `strongest_thirdPoint_on_extended_view`（在把旧枢延伸的另一视角上为三类点）。
- 建议登记的两处主干缝隙（不改声明）：`classifyTrend` 承认两中枢紧挨的趋势，`firstPoint` 却要求中间至少一个连接段；`thirdAt` 的时序门排除「离开段是成核第三段」的形态。

主控裁定采纳替换与追加。修订与追加出自 Claude，已派另一家族（Mac `gemini-4-neon`）复核合稿，过了再冻结；两处缝隙待复核实算后登记。

--
