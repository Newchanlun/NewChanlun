# PR #2635 第二轮独立核验

核验者：gpt-6.2-astra，xhigh。开工时 PR 指向 9b1e4a171d8c430438e5b320117855f481cb56a3，目标为 main。任务书与正文的 SHA-256 分别为 dc3c3bd8bf02105e3daf9af23d677d1c1d756f757cc75d77e1704739cc3b6e1a、07f075a98f60ea1e03454700a7bcf427835f3d951eb78314d12c02b07569190f；正文 14661 字节。

开工 df -h 见 mac-space.log、orb-space.log，外置卷可用 19 GiB，Mac 数据卷 57 GiB，Orb 原生盘 55 GiB。

第 1 项：通过。本轮托管运行 47981048803，事件 pull_request_target，作业 147190169606，formal-math-pr 由 app.id=15368 发出，在指定头 completed/success。gate-lines.log 保留全部结果行。受信提交与基线相同，独立检出重算 runner blob 为 ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0。七步逐步 GREEN，第 1 步 role=proof，第 7 步 161 个模块与 3664 条锁行。

第 2 项：通过。返修提交只替换 6 个文件的 11 行注释。独立检出的两组 raw 二进制差分均 1156 字节，逐字节相同。当前增量限于 formal_math 的八个新文件，4224 行新增、0 行删除，patch-id 为 1b4ebbaa8eeb5c9d70eaab7a8422e3dfa186cb11。见 git-check.log 与 fix.log。

第 3 项：通过。逐条取第一轮评论替换句与第二轮相同行号比对，11 处只多保留三个原章节序号。逐句见 text-check.log。

第 4 项：通过。Orb 内 Lean 4.36.0 对 43 个本仓依赖模块作靶向编译，Mathlib 只加载独占副本中的预编译产物。Audit.lean 的具体验算与一般定理类型检查全部退出 0，见 probes.log。
