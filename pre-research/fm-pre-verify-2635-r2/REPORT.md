# PR #2635 第二轮独立核验

核验者：gpt-6.2-astra，xhigh。开工时 PR 指向 9b1e4a171d8c430438e5b320117855f481cb56a3，目标为 main。任务书与正文的 SHA-256 分别为 dc3c3bd8bf02105e3daf9af23d677d1c1d756f757cc75d77e1704739cc3b6e1a、07f075a98f60ea1e03454700a7bcf427835f3d951eb78314d12c02b07569190f；正文 14661 字节。

开工 df -h 见 mac-space.log、orb-space.log，外置卷可用 19 GiB，Mac 数据卷 57 GiB，Orb 原生盘 55 GiB。

第 1 项：通过。本轮托管运行 47981048803，事件 pull_request_target，作业 147190169606，formal-math-pr 由 app.id=15368 发出，在指定头 completed/success。gate-lines.log 保留全部结果行。受信提交与基线相同，独立检出重算 runner blob 为 ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0。七步逐步 GREEN，第 1 步 role=proof，第 7 步 161 个模块与 3664 条锁行。

第 2 项：通过。返修提交只替换 6 个文件的 11 行注释。独立检出的两组 raw 二进制差分均 1156 字节，逐字节相同。当前增量限于 formal_math 的八个新文件，4224 行新增、0 行删除，patch-id 为 1b4ebbaa8eeb5c9d70eaab7a8422e3dfa186cb11。见 git-check.log 与 fix.log。

第 3 项：通过。逐条取第一轮评论替换句与第二轮相同行号比对，11 处只多保留三个原章节序号。逐句见 text-check.log。

第 4 项：通过。Orb 内 Lean 4.36.0 对 43 个本仓依赖模块作靶向编译，Mathlib 只加载独占副本中的预编译产物。Audit.lean 的具体验算与一般定理类型检查全部退出 0，见 probes.log。
第 5 项：第一轮要求的七处正文替换全部找到，见 text-check.log。新增章节有两处可以反证的事实：第 100 行漏掉第一轮同题核验只排除公开同陈述的限定，第 108 行把主干前进误写在返修期间。第 104 行的本机操作只作为主控自述，不据此认定签名脚本扫过六件。
  
第 6 项：八个文件的行数、声明数和课行号不变。第 65 行保留了本轮已不成立的整文件字节等同；第 102 行的历史限定指向第 74 行所在的「已做的检查」。本轮阻断只需改 PR 正文三句。
**正文第 65 行，第 6 项。** 冻结件与第一轮文件的 blob 都是 `1d5a21c49a5bdeeff7c7561bdd5e486cd73e9950`；本轮是 `4e396d7eb768de241c52ee9b92d131059e9bd4d6`。逐行比较只有 71、163、195 行不同。第 102 行给「已做的检查」中的旧说法补了时间限定，第 65 行在「证明的作者与阶梯读数」中，仍把整份文件写成逐字节相同。

原句：`StructImpulseWitnesses.lean` 与冻结件逐字节相同，它的证明体不是证明工位写的（见上）。

替换：返修前，`StructImpulseWitnesses.lean` 与冻结件逐字节相同；当前头只替换了三行注释，证明体仍与冻结件相同，不是证明工位写的。

**正文第 100 行，第 5 项。** 第一轮评论第 7 项点名 `PenStateMachine.normalized_free`、`RhythmBlindDraft.shapeOf` 和两处 `dualCenter_extendsWith` 为私有同题。基线中四处均用 `private theorem` 声明，本批对应证明没有直接引用它们。第一轮排除的是未引用的公开同陈述，不能转述为没有查到未引用的主干同题定理。

原句：八个模块构建通过，265 条公开定理在 Lean 里与冻结类型一致，公理未越出白名单，七步闸门全绿，没有查到未引用的主干同题定理；阻断在两项：十一处源码节标题或文档串说得比定理宽，PR 正文七处与实际不符。

替换：八个模块构建通过，265 条公开定理在 Lean 里与冻结类型一致，公理未越出白名单，七步闸门全绿。第一轮查到四个主干私有同题，但没有查到只改名字、未直接引用主干原定理的公开定理。阻断在十一处源码说明和七处 PR 正文。

**正文第 108 行，第 5 项。** GitHub 记载 2026 年 12 月 8 日（UTC）[#2638](https://github.com/Newchanlun/NewChanlun/pull/2638) 于 03:36:02 合入，第一轮阻断评论于 03:40:49 发布；返修提交时间为 03:43:25，追平提交为 03:43:27。第一轮评论发出前就已读到 `6ee0c9cd`。

原句：返修期间主干前进到 `6ee0c9cdf6ba31283d94883f2830aa833cde8109`（PR #2638，新增 `formal_lab/` 并改 `.github/devskim-reviewed-1488.json`，不碰 `formal_math/`）。

替换：第一轮独审发评前，主干已前进到 `6ee0c9cdf6ba31283d94883f2830aa833cde8109`（PR #2638，新增 `formal_lab/` 并改 `.github/devskim-reviewed-1488.json`，不碰 `formal_math/`）。
