# 复算：第 1104 笔选甲，下跌后新选丁，原账回补甲

先读[研究结论](结果.md)。[逐笔报价](evidence/prices.tsv)中 `common` 是全树唯一公共干；接一行 `up` 或 `down` 才是一条完整行情，不要把两个第 1105 笔连起来。[逐重账本](evidence/books.tsv)分开列出两个首拍选择和低备付对照；每行是成交后的状态。

## 核验入口

- [Delivery.lean](src/Delivery.lean)：`Joint.consumer` 同时返回两个实收截面的具名地址、期权拒绝回执、原持仓证券名和两账的终值。`Joint.noArbitraryLast` 允许末拍策略读已到行情及此前实仓，分别给两重下任意原生命令，仍无快重保赚三元的共同策略。
- [Address.lean](src/Address.lean)、[Screen.lean](src/Screen.lean)、[Descent.lean](src/Descent.lean)：平移节点的两级真实发布，完全相同的首拍历史；查询读取同钟正价有限前缀，给出发布和比价的合取。依次看 `source`、`sources`、`levelsArrive`、`onlyPath`、`nextPaths`。这些是对原生有限读数器的等式或存在性定理，未对七份 1104 笔原始历史逐个运行昂贵的穷举读数器。
- [Policies.lean](src/Policies.lean)：`matchBook` 消费同标的共享毛深度；`firstActual` 只选一次首单，`finalActual` 从真实旧仓继续。底仓也是用原版现金、数量、撮合规则买来的。[Cut.lean](src/Cut.lean)：`branchwise` 与 `noCommon` 对比同一个请求的两个量词；`settleValue` 与 `noGuaranteedGain` 说明为什么换末拍命令也无助。`buffer_iff` 是对实际已卖一股的状态给出的现金边界。[Capital.lean](src/Capital.lean) 的 `policyBuffer` 从第 1 笔的真实买单推出：对任意非负备付 c，同一双时钟政策能在两叶都实际买回慢重一股，当且仅当 c ≥ 3。
- [Continuation.lean](src/Continuation.lean)：`twoStage` 的右侧先选一个实际首拍动作，再随第二拍实收的价选原生命令；`observableChoice` 处理不可区分的情形。`continuationInvariant` 保留证券地址和两账的资金、股数恒等式。
- [LotGate.lean](src/LotGate.lean)：`lotNecessary` 对本树任何整张、乘数 100、每股整元支付的有限头寸给出必要整除条件。`dispatch` 按同一历史、同一动作选择载体并执行正股。`dispatchStock` 把其成交部分接回上述具名入口。
- [Export.lean](src/Export.lean) 直接调用本件 `tape`、`seed`、`entry`、`unwind` 输出 TSV；选路已经由内核定理给出，表格不是对发布器的另一次实测。[kernel.log](evidence/kernel.log) 是相应源码的编译输出。

## 在已有匹配缓存的机器上运行

使用 Lean **4.36.0**。本机快捷入口复用已审时钟库和第三方包，只在当前目录的 `build/` 写入本件文件：

```sh
zsh replay.zsh
zsh replay.zsh export "$PWD/prices-new.tsv" "$PWD/books-new.tsv"
```

没有现成时钟库时，将源码包展开在个人目录中，使用与冻结 manifest 相符的已编译第三方包（mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 等）。`OUT` 必须是尚不存在的目录；脚本从包内冻结项目源码构建时钟与本件，不复制或下载第三方包。

```sh
export LEAN_BIN="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
export PKGS="/绝对路径/已有的第三方Lake包目录"
export OUT="$PWD/rebuilt"
zsh rebuild.zsh
```

本次实际验证复用匹配的上游 olean，编译继承的成交模块和本件研究源码，并实际导出两份 TSV。跨机从空目录重建上游的入口随包给出；本轮未重编已审时钟。

## 冻结来源与本件范围

[联合验收原题](https://github.com/Newchanlun/NewChanlun/issues/2753#issuecomment-7620607829)。时钟机关与两层真实子／父账取自 [#2754 已审有限价带](https://github.com/Newchanlun/NewChanlun/issues/2754#issuecomment-7611164979)；项目源包取自 [97204ee3](https://github.com/Newchanlun/NewChanlun/tree/97204ee396f5d7f2a09f4d53bcb833636e02856b/pre-research/fm-pre-2754-r2-nondegenerate-depth/bounded-live-pair)。[FundFills](https://github.com/Newchanlun/NewChanlun/blob/a15fa645518a2841d6d283756f8a522cc4cfcd91/pre-research/fm-pre-2760-r2-stock/real-fills/FundFills.lean) 的委托、持续挂单、限价、实成和记账沿用原件；[Voices / Priority](https://github.com/Newchanlun/NewChanlun/tree/73e806d4bd8b294e46f18ae9245154fecdc753f2/pre-research/fm-pre-2760-r2-stock/stock-voice-capacity) 给出同侧占量的既有扣减。新增的是同一具名分叉市场的证据接合、二拍策略判据、分账资金边界与同树整张拒绝。源码包不含 olean；R2 负责本候选的非作者独审。
