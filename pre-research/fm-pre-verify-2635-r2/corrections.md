**正文第 65 行，第 6 项。** 冻结件与第一轮文件的 blob 都是 `1d5a21c49a5bdeeff7c7561bdd5e486cd73e9950`；本轮是 `4e396d7eb768de241c52ee9b92d131059e9bd4d6`。逐行比较只有 71、163、195 行不同。第 102 行给「已做的检查」中的旧说法补了时间限定，第 65 行在「证明的作者与阶梯读数」中，仍把整份文件写成逐字节相同。

原句：`StructImpulseWitnesses.lean` 与冻结件逐字节相同，它的证明体不是证明工位写的（见上）。

替换：返修前，`StructImpulseWitnesses.lean` 与冻结件逐字节相同；当前头只替换了三行注释，证明体仍与冻结件相同，不是证明工位写的。

**正文第 100 行，第 5 项。** 第一轮评论第 7 项点名 `PenStateMachine.normalized_free`、`RhythmBlindDraft.shapeOf` 和两处 `dualCenter_extendsWith` 为私有同题。基线中四处均用 `private theorem` 声明，本批对应证明没有直接引用它们。第一轮排除的是未引用的公开同陈述，不能转述为没有查到未引用的主干同题定理。

原句：八个模块构建通过，265 条公开定理在 Lean 里与冻结类型一致，公理未越出白名单，七步闸门全绿，没有查到未引用的主干同题定理；阻断在两项：十一处源码节标题或文档串说得比定理宽，PR 正文七处与实际不符。

替换：八个模块构建通过，265 条公开定理在 Lean 里与冻结类型一致，公理未越出白名单，七步闸门全绿。第一轮查到四个主干私有同题，但没有查到只改名字、未直接引用主干原定理的公开定理。阻断在十一处源码说明和七处 PR 正文。

**正文第 108 行，第 5 项。** GitHub 记载 2026 年 12 月 8 日（UTC）[#2638](https://github.com/Newchanlun/NewChanlun/pull/2638) 于 03:36:02 合入，第一轮阻断评论于 03:40:49 发布；返修提交时间为 03:43:25，追平提交为 03:43:27。第一轮评论发出前就已读到 `6ee0c9cd`。

原句：返修期间主干前进到 `6ee0c9cdf6ba31283d94883f2830aa833cde8109`（PR #2638，新增 `formal_lab/` 并改 `.github/devskim-reviewed-1488.json`，不碰 `formal_math/`）。

替换：第一轮独审发评前，主干已前进到 `6ee0c9cdf6ba31283d94883f2830aa833cde8109`（PR #2638，新增 `formal_lab/` 并改 `.github/devskim-reviewed-1488.json`，不碰 `formal_math/`）。
