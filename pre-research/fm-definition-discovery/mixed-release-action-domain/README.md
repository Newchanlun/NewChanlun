# 混合研究：真实发布、持续挂单与可替换的账户

[结论与实账](结果.md)｜[内核与读数](evidence/kernel.log)。本包为交非作者复核的科研候选，没有更改项目定义或 W5。

**复验。** 解开 `mixed-release-action-source.tar.gz`。原机器已有 #2754 冻结价盘独审所得的库时运行：

```sh
BUILD_DIR="$PWD/my-mixed-build" zsh replay.zsh
```

异机仅需 Lean 4.36.0 和匹配 mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 的已编第三方 Lake 包。指定 `LEAN_BIN` 为该版 lean 的绝对路径，`PKGS` 为包含 `mathlib/`、`batteries/` 等已编包的父目录，`OUT` 为尚不存在的绝对目录，运行 `zsh rebuild.zsh`。它先从包内冻结源码安装原时钟进入私有构建目录，再编本件；不写主仓，不下载或复制缓存。若已有冻结时钟用 `CLOCK_LIB` 指向其中含 `new/`、`original/{new,base}/` 的构建根目录，直接运行 `replay.zsh`。作者此次使用的是上述现成独审底库，重新从包内源编译 FundFills、独审消费者和本题新增模块。

## 文件和承诺

- [Clock.lean](src/Clock.lean)：复用 `GPTBound.firstSnapshot`、`Case92.firstTwo`，将快照接入实收 stage；`actualIssue` 区分首次入档与此后留档。`commonPrefix` 给出只读过去的保证。`hedgeNoEvent` 和 `hedgeNoSnap` 从冻结的逐笔读数器证明对照篮子在**所有**前缀无结果。
- [Orders.lean](src/Orders.lean)：同一首单的数据正规形 `reconstruct`，完整账可交换当且仅当 Q、G、F 相等（`interchange_iff`）；输入可验的正成交交换律 `samePrint`。委托只发一次，结算仍用原 `FundFills.settle`。等待路径在发布前没有在场单，该段 settle 对账户恒等；市场行情本身并不停止。
- [View.lean](src/View.lean)：行动观察在原生 `command`、`settle` 下封闭；`future_iff` 对任意有限个部分指令规则给出充要性；`action_iff` 将发布拍后的这个等价精确约成 Q 与净现金流相等。共同未来规则可读当时行动状态、价格，或返回拒绝；不同实验可在每拍用不同规则。共同外部历史或程序参数可固定在规则中；若策略自身有不同的私有记忆，则需比较该记忆。
- [Mixed.lean](src/Mixed.lean)：`domains` 把两套许可合同分别接到同一命名成分实账。`rows149`、`rows150` 读原生反向指令与未成交余单；`tollCut` 分开两种观察。`samePositive` 在同一周期行情的 636 与 663 拍消去行动时差，但不消去成交时间。`spanQ` 包含中间每一笔，不用跳时点当成完整回放。
- [Readout.lean](src/Readout.lean)：输出成分与两篮子价格、各场景原生实账以及非零费对照的两份回执。所有数字源自有限模型，不是交易所记录或经纪商成交。
- [FundFills.lean](src/FundFills.lean) 按冻结项目对象 [a15fa645](https://github.com/Newchanlun/NewChanlun/blob/a15fa645518a2841d6d283756f8a522cc4cfcd91/pre-research/fm-pre-2760-r2-stock/real-fills/FundFills.lean) 携带，保留原生 `command.start/reverse` 与持续挂单；`settle` 定义逐字与 [780360ce 主干](https://github.com/Newchanlun/NewChanlun/blob/780360ced79df81aecdfca1b44531d6c8cb9c4ce/formal_lab/ChanLab/Proved/Fin/FundFills.lean) 相同。冻结时钟包来自 [97204ee3](https://github.com/Newchanlun/NewChanlun/tree/97204ee396f5d7f2a09f4d53bcb833636e02856b/pre-research/fm-pre-2754-r2-nondegenerate-depth/bounded-live-pair)；[Review.lean](src/Review.lean) 是其[既有独审消费者](https://github.com/Newchanlun/NewChanlun/issues/2754#issuecomment-7611164979)，不计作本件新独审。
