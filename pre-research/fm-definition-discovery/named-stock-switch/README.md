# 具名换股：先还甲，再买丁

[结果与判据](结果.md)给出 1105 为什么没有原许可、什么条件下能真换股，以及没成交时下一笔究竟操作哪只证券。[实收.tsv](evidence/实收.tsv) 按试验、笔号和快慢重列出原始挂单、轮到该重时的量、实成、余单、现金、持甲、持丁、资金流水与操作来源。量是可供**该方向委托**成交的股数，不是提前拨给各重的配额。[行情.tsv](evidence/行情.tsv) 是各试验共用的一条价带，从第 1 笔一直到 1111。

## 从读数走到成交

| 要核查什么 | 源码与切入点 |
|---|---|
| 原规则与抹名错误 | [Independent.lean](src/Independent.lean) 原样收录 [#2634 的独审消费者](https://github.com/Newchanlun/NewChanlun/issues/2634#issuecomment-7622465241)，看 `fromScreen`、`changed`、`guarded`、`erased`。底层是 [f945a89f 项目源包](frozen/joint-recursion-policy-source.tar.gz) 中的 指数、板块、个股的读数器、撮合与分账。 |
| 同一实际历史是否给许可 | [License.lean](src/License.lean)：`oldHist`、`unchanged`、`noOldLicense` 是对原发布的读数；`mandate` 是另设合同；`firstPermit`、`secondPermit` 把它分别接到两个实际筛选结果。 |
| 真实前仓与新旧证券名的交接 | [Origin.lean](src/Origin.lean) 的 `fromFirst` 从第 1104 笔原具名入口取回执；[Market.lean](src/Market.lean) 的 `beginActual` 把回执、1105 原挂单、可选许可及第一次结算接起来。[Rotate.lean](src/Rotate.lean) 给出 `accept → prepare → execute` 和两重共用深度的 `step`。 |
| 准许登记、实卖归零、再实买分别受什么限制 | [Criterion.lean](src/Criterion.lean)：`queueCommutes`、`fills_iff`、`acquire_iff`；[Window.lean](src/Window.lean)：`window_iff`；[Identity.lean](src/Identity.lean)：`retarget_iff`、两股同侧成交、原丁限价不被新甲信号冲掉。 |
| 成功、资金差一元、深度不足、接着再换回来 | [Experiments.lean](src/Experiments.lean)：`twoTicks`、`oneYuan`、`thin`；[Chain.lean](src/Chain.lean)：`preciseDepth`、`onPath`。后者从真实首仓出发，在两个新前缀分别取得许可，最后返回两重各一股甲。 |
| 哪些旧信息还影响撮合 | [Conservation.lean](src/Conservation.lean) 的 `separateBudgets`、`portfolioUnchangedUntilFill`；[Identity.lean](src/Identity.lean) 的 `stepTrail`。 |
| 数表怎么来的 | [TapeOut.lean](src/TapeOut.lean) 用同一 `prepare/execute/consume` 与成交器输出 TSV。导出器使用已核定的回执及许可值，以免逐行重跑筛选；它和直接取历史的入口在 `fromFirst`、`beginActual`、`secondPermit`、`onPath` 中连接。 |

## 复算

Lean **4.36.0**。本机复用冻结时钟、前件和匹配第三方包的已有构建：

```sh
zsh replay.zsh
zsh replay.zsh export "$PWD/实收-复算.tsv" "$PWD/行情-复算.tsv"
```

异机若仅有匹配的已编译第三方包（冻结版 mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 等），解开本件源码包，进入展开目录；设以下路径重建项目依赖，不复制第三方缓存：

```sh
export LEAN_BIN="/绝对路径/lean-4.36.0/bin/lean"
export PKGS="/绝对路径/已编译的Lake包目录"
export OUT="$PWD/rebuilt"  # 必须尚不存在
zsh rebuild.zsh
BASE_LIB="$OUT/base/joint" CLOCK_LIB="$OUT/base/clock" BUILD_DIR="$OUT/new" \
  zsh replay.zsh export "$PWD/实收-复算.tsv" "$PWD/行情-复算.tsv"
```

[内核编译记录](evidence/kernel.log) 合集来自本机实际通过的各模块调用，列出主结论的公理依赖；TSV 为实际运行导出器的读数。本次验证复用了匹配的上游 olean，没有异机冷建，也没有用导出数表替代发布定理。原 [f945a89f](https://github.com/Newchanlun/NewChanlun/tree/f945a89febc368525159d1af29225b2a6c4d034b/pre-research/fm-definition-discovery/joint-recursion-policy) 和既有独审结论不变；具名换股研究件交 R2 安排非作者审。
