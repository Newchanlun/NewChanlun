# 具名动态期权复制｜#2634、#2761 仓外研究

先读 [结论和两拍实账](结果.md)。复用冻结主干 `26020cdc763f342e9eaaa6cfab8a093f9b8bf024` 的树、定价和一次建仓，新增五个源码模块。**本件是作者科研交付，独审由 R2 另行安排。**

## 如何复验

把 `dynamic-named-option-source.tar.gz` 解到空目录，从解包目录运行：

```sh
zsh replay.zsh
```

使用 Lean 4.36.0、mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 及该版已构建的依赖。脚本在原机器直接引用现有包；在别处请将 `LEAN_BIN` 指向相应 Lean 可执行文件，`MATHLIB_SEARCH_PATH` 设置成各依赖的 `.lake/build/lib/lean` 路径，用冒号分隔。无需 NewChanlun checkout 或其缓存；`BUILD_DIR` 可指向独审自己的空构建目录。脚本以 warning-as-error 从源码编译 [88 个项目上游](upstream.list) 和以下 5 个新模块。单独加入消费件时，将其放在 `src/`，在已有构建上执行 `zsh replay.zsh MyConsumer.lean`。

| 想核什么 | 证明入口 |
|---|---|
| 每笔后的本账约束、不可少的单侧毛量、增减三笔构造及每笔自融资 | [Execution.lean](src/Dynamic/Execution.lean)：`Filled`、`parityCash`、`lowerBounds`、`build`、`tradeCapital` |
| 三支识别、局部与整树充要性 | [Policy.lean](src/Dynamic/Policy.lean)：`next_iff`、`local_iff`、`strategy_iff` |
| 原定价市场的 `Funds` 与原始价格历史，不止是合成价格相等 | [History.lean](src/Dynamic/History.lean)：`funded`、`treeReceipt`、`known` |
| 原具名正股撮合实收、充分盘口及少一张失败 | [Example.lean](src/Dynamic/Example.lean)：`stockReceipts`、`strategy`、`staticButBlocked` |
| 原件取得初仓、两次调仓的实际末账、早退与持续支、同侧共享不足 | [Ledger.lean](src/Dynamic/Ledger.lean)：`bootReceipt`、`match1`、`match2`、`balances`、`earlyOrLate`、`sharedSide` |

`X(u)` 是第 u 次报价**到达时、下新单以前**带来的股账；在 t 时刻已知报价上实成的末账记为 `X(t.succ)`，不是预读下一拍价格。对应的 `a(t.succ)` 必须由本拍 `Filled` 从 `a(t.castSucc)` 生成。交易后到下一跳之间仓不再变。吸收支用 `arrived` 锁住退出前最后成交的账；`treeReceipt` 在原市场所有时点及所有叶给出逐账现金与财富匹配。报表预设的四个外侧都是本批内可分的量；共享上限约束总毛量。增仓和减仓可用不同方向的量，不做内部抵消。

[上游编译记录](evidence/upstream.log) 与 [新增证明、实际回执、打印的公理依赖](evidence/kernel.log) 来自 Lean 4.36.0。本包只带项目源码、复验脚本、结果与日志，不带任何第三方包或编译缓存。[extract.py](extract.py) 仅用于从给定 Git 对象重新提取上游，不是独审复跑的前置。
