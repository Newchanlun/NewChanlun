# 重放甲重的价位退出

把首触 100 的获配量从一股改成两股，其他逐拍价格不动：甲重的整仓毛亏从 30 元变为 20 元。[判决](判决.md)列条件和反例；[来源](来源.md)分开原文、授权与撮合。

在本机或已配置好 mathlib v4.36.0 编译搜索路径的机器上，进入本目录：

```sh
./replay.zsh
./replay.zsh --run 甲 甲 220 2 110 110:2 100 0 102:2 100:1 90:2
./replay.zsh --run 甲 甲 220 2 110 110:2 100 0 102:2 100:2 90:2
```

实账入口依次接收：**重名、风险许可重名**（`-` 为未授权）、本金、申买股数、买限价、买价:分配量、G、卖限价、其后各拍的卖价:分配量。零基 `touch` 是第一次触发拍；`qtySold` 在底层原账，命令摘要标作 `soldShares`。具体买片在 `position.purchase`，卖片及逐片末账在 `sales.rows`，整本末账是 `sales.book`。不足量按实际股数入账，`realizedLoss = none` 表示没有一笔已清的整重损失可读。命令行取整数；不同整手、费表、分数价格或直接调用时，见[独立消费者](Consumer.lean)，按 `enter → execute → realized?` 取回同一份回执。

**可携源包。** 内附两份原库源码，源自 NewChanlun `eb5186921d68b154185e9fa62698b6c561083e36`；无需 NewChanlun worktree 或 formal_math。Lean 4.36.0，mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在其他机器，可将已编译 mathlib 及其依赖目录（各自的 `.lake/build/lib/lean`，冒号分隔）设为 `MATHLIB_SEARCH_PATH` 再运行同一脚本；也附标准 Lake 配置以安装固定依赖。核验走 `replay.zsh`，所有本包源码从头编译再跑独立消费者和 CLI；无需账户、网络行情或原作者的 olean。构建与实账输出见 [build.log](logs/build.log)、[execution.log](logs/execution.log)。
