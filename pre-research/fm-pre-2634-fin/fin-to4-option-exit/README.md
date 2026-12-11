# R2 复核入口：单重期权与正股实退

先读[判决](判决.md)。已在 Lean 4.36.0 原库上编译全部新增命题；[9 份实际回执](logs/read.tsv)与独立有理数重算逐字段相同。这个源码包可直接交给非作者，复核阶段从解压后的目录运行：

```sh
./verify.zsh
```

脚本依次从源码编译五个主线模块、三个研究模块及公共导入消费者，执行两账读数，再与 Python 标准库 `Fraction` 的另一份计算比较。构建目录和输出均在本目录内。环境需有 zsh、Python 3、Lean 4.36.0 和编译好的 mathlib v4.36.0 依赖。当前机默认读取 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`；换机时，将 `MATHLIB_SEARCH_PATH` 指向锁版 mathlib 及其依赖的 `lib/lean` 目录列表（以冒号分隔）。也可用 `LEAN_BIN` 指定相同版本的 Lean 程序。

**原库基线**：[NewChanlun 主线 `eb5186921d68b154185e9fa62698b6c561083e36`](https://github.com/Newchanlun/NewChanlun/tree/eb5186921d68b154185e9fa62698b6c561083e36/formal_lab)。`ChanLab/` 下五份源码直接取该对象的 `formal_lab/ChanLab/`，并带原 `lean-toolchain` 与 `baseline-manifest.json`。外部 mathlib 锁版 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。有原仓时运行 `./check-origin.zsh /绝对路径/NewChanlun` 可逐份比较源文件；不改动该仓。问题合同为[冻结稿第 70–76 行](https://github.com/Newchanlun/NewChanlun/blob/1bd12311292960bc7e26a51d00e8499a534b8e72/tracks-batch1/rulings/ruling-2761-r2.md#L70-L76)。

| 原库入口 | 用到的对象 |
|---|---|
| `ChanLab/Proved/Fin/Portfolio/JointLoss.lean:25–31,46–59` | 单重取组合 `loss` 的单元素特例，复用 `lossBound`、`attainable`。 |
| `ChanLab/Proved/Fin/FundFills.lean:25–42,55–99` | 本重现金/库存、合法量、委托/深度内最大实成、按实成过账、逐片收费。 |
| `ChanLab/Proved/Fin/Prefix/Execution.lean:65–116,153–165,179–192` | 按张数与乘数计算成交额，普通成交以成交成功为门，到期单列，明确实账与试算何时相等。 |
| `ChanLab/Proved/Fin/Expiry/Renewal.lean:42–61,165–177` | 匹配到期事实、现金看涨内在值、清空旧张数、扣实际费用；零结算不是零价卖出。 |
| `ChanLab/Proved/Signal/AmericanCRR.lean:39–104` | 一棵树同时给出正股路径、期权报价和入场节点 Δ。 |

**可调用结果**：[一般比较与实账桥](TO4/Comparison.lean)、[原例与价格区间](TO4/Paths.lean)、[双亏两分支反例](TO4/TwoLoss.lean)、[导入示范](Consumer.lean)。[内核构建记录](logs/build.log)列出主要声明的公理依赖；[读数器](Read.lean)取实际期末账，[独立回算](independent.py)只读相同树和费用条款，不执行 Lean。这里的独立回算是作者提供的第二种数值算法；R2 的非作者裁定仍由总控另排。
