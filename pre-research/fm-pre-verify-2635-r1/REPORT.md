# PR #2635 第一轮独立核验

核验者：gpt-6.2-astra，xhigh，非作者。角色 proof。head_sha `25f7bebb53895d491a4618eede89bb391db47676`，base_sha `d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d`，base_branch `main`。重算 patch-id 为 `7dda4b75a7b977b07fc206171da1387b6182479d`。任务书摘要匹配。初始正文 12102 字节，摘要匹配。起始可用容量：Mac 数据卷 39 GiB，外置盘 19 GiB，Orb 原生盘 38 GiB。证据见 space.log。

1. 托管运行 47972894422，作业 147163120977，事件 pull_request_target，check-run 的 app.id 为 15368，绑定的头上 completed/success。ci-steps.log 记录从预检到 FM_CI GREEN 的原始结果行。基线 run.py 对象号 ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0 与 FM RUNNER 相同。第 1 步 role=proof，第 7 步 161 模块、3664 锁行。
2. 八个目标在 Orb 的 Lean 4.36.0 构建成功，2213 个作业。另行精化冻结件同名声明副本，用 isDefEq 对比类型，265 条入库定理均通过。辅助定义比正文与冻结件，另在 Lean 内核以 rfl 核对非递归定义。两处冻结 evens 的递归方程均对应入库的同一份定义。冻结判例删重的 evens 是唯一不再独立公开的名字。
6. git.log 中列出的八条路径全部为 A，无删除行，共 4224 新增行。三个 Proxy 文件未改。追平前后两个 formal_math 树都是 f3aa40629a3db710eb5b6d8b497c2ef46995d469。两组完整 raw 差分经 cmp 相同。

3. 在八个源文件查十个指定禁项与整包 Mathlib 导入，均无匹配。对入库名字逐条 #print axioms，解析跨行输出，按唯一名字核满 265 条，仅有 propext、Classical.choice、Quot.sound。冻结副本的占位证明不属于被审命名空间。
4. 对照节文档、公开声明的文档串与其后签名或定义，另用 BaseNames.lean、ScopeChecks.lean、Bounds.lean 核了改写末项、丢失来源跨度、需要策略、非负峰与单零的边界。逐句见 corrections.md。
5. 原始正文与本轮记录中的差异见 corrections.md。对四个证明工位的回报，前三票有票评；#2625 的四条评论止于冻结，轮次由原证明报告补证。原稿、r1、r2、r3 与冻结件对账见 provenance.log。
7. 从三份反例先行报告出发，用基线源码比对候选，再对公开和私有候选在 Lean 核名。thirdBuyAt_dual 与 thirdSellAt_dual 直接引用主干通用定理的对应方向；私有 normalized_free、shapeOf、两处 dualCenter_extendsWith 不在阻断范围。公开 geom_loc 的结论是 k = stop - 1 或 k = stop，本批是 k + 1 = stop 或 k = stop，需自然数正下界改写，并非只换名字。S1_F0 的结论多一个合取项；B2 对段表另取 Alternating 前提；主干均线定理与本批的展开式及不等式不同。按封闭判据未查到未引用的公开同陈述。

最终结论：BLOCK，第 4 与第 5 项。复核裁定和完整逐句替换见同目录 COMMENT.md。第 54 课原文、数值见证与形式判据的差别列在其中。
