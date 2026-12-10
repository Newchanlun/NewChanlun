# 非退化递归：同一条逐笔价格历史，所有有限深度都持续确认新块

**存在一条无限有理数价格序列和一个可执行的读数器，使每个有限观察层都能不断确认新的趋势块。** 任一层 k 的第 j 个块（均从 0 起）都在同一条路径的第 (j+1)·9^(k+1)+2 笔首次发布。例如前三层首块分别在第 11、83、731 笔出现。每个整块里程碑上，同一块身份有对应的真实涨跌分类证书；有限前缀仍只能在有限多层出现完成块。

见[构造、各层的精确时钟与边界](universal-stream/结果.md)、[总定理 oneMarket](universal-stream/Universal.lean#L6-L24)与[内核及逐笔实读](universal-stream/final-run.log)。这个见证使用默认九段规则、已封口的逐笔段和第一段方向粗化，价格范围向上无界；它是存在性结论，不对所有行情、所有选枢或有限价格精度作保证。

**有界价格也可以做到。** [有界通用流](bounded-stream/结果.md)把同一条行情严格保序地映到有理数开区间 (1,3)。各层实际封口、首发时刻和原始身份表均保持，整块里程碑上的实际趋势分类也保持。[总定理 `oneBoundedMarket`](bounded-stream/Bounded.lean#L67)用的仍是稠密有理报价，不是固定最小价差的有限价盘。

**有限价位数则有硬上界。** 若从实际封口逐笔段开始，整条历史只用 G 个允许价位，每一轮升层又要求所有输出块都是真趋势且最终行非空，那么 d 次升层须满足 **2^(d+1) ≤ G**。101 个价位最多允许 5 次，并不保证 5 次可达；“每层至少有一个趋势”也不足以套这个界。见[证明与计数口径](grid-depth/结果.md)及[逐行不可能性](grid-depth/WholeTower.lean)。

**等距价盘能保证多深？** [有限价盘正例](grid-realization/结果.md)调用[有界流的保序引理](bounded-stream/结果.md)，证明 **G ≥ 9^d+2** 档足以实现 d 次全覆盖真趋势升层。与上面的[格数必要界](grid-depth/结果.md)合看，可达最大深度按 Θ(log G) 增长：101 档保证能到 2 层，上界为 5 层，目前未定 3 到 5 层能否达到。 第三方文件用 `import GridConstruct.Realize`；[第二版可搬源包](grid-realization/grid-realization-proof-v2.tar.gz)附独立导入验例。

## 任意指定有限深度：有限历史已经足够

**给定任意 d≥1，可以造出一条严格共端的有理价格折线，使主线默认九段规则从 9^d 段实际升 d 层，终于一段 0→10。** 每层的每块在自己的右端首次确认；用同一对分块边界做完整枢账，真实分类为随粗段净价方向的上涨或下跌。研究库实际计算的 `confirmedCuts` 与 `canonicalCuts` 均逐行等于这座塔的切点。底层输入作任意合法延拓后，这些旧行仍逐行是两种新行的前缀。每个 d 可取不同输入；没有把任意行情、单条无限流或唯一枢账写进结论。

看[九段内的两份不同账：规则为什么确认，趋势为什么成立](canonical-depth/结果.md)、同一见证上的[总定理 finiteCanonicalConfirmed](canonical-depth/CanonicalDepth.lean)和[内核回执](canonical-depth/final-run.log)。以下两组实例分辨极大性与规则选点，两者均不由“确认为块”自动给出。

## 固定观察深度：同一条价格历史可不断确认新块

上面的有限塔是“给定深度，存在有限输入”。[无限流证书](stream-depth/结果.md)则给出同一个可执行读数器：任取固定行 k≥0，都能为它指定一条无限价格序列，使每个有限前缀都是**同一条**序列的开头。记 B=9^(k+1)，前 n 次价格输入恰发布 ⌊max(n−2,0)/B⌋ 个块；第 j 个块（从 0 编号）在前缀长 (j+1)B+2 首次发表。对任何价格延拓，已发的块身份仍在；在构造路径后续每个整块里程碑，这些块各有相同方向的分类证书。固定深度证书允许不同 k 用不同输入；上面的 oneMarket 才把同一条路径放到“对所有 k”之前。见[总定理与分类](stream-depth/Infinite.lean)、[B 修订接口上的可执行 reader](stream-depth/Stream.lean)及[内核与实读回执](stream-depth/final-run.log)。

## 如何逐笔更新，哪些量仍需批量重算

[逐笔基底的增量证书](incremental-ticks/结果.md)针对任意合法有理数逐笔历史：每一步最多封一段，已封段只追加，活动尾仍可延长或改变时间跨度。每个前缀的完整段表等于主线 `tickBase.build`；去掉活动尾再读指定层，结果逐项等于既有读数器。未封段时直接复用该层缓存，该包封段后仍批量重算塔行。见[基底等价与单步输出](incremental-ticks/Core.lean)、[读数接口](incremental-ticks/Interface.lean)与[逐笔实例](incremental-ticks/final-run.log)。

[第 0 确认行的增量证书](incremental-row0/结果.md)进一步免去这一行的批量重算。对于任意合法逐笔历史，封段后只试一个新端点，一笔最多追加一个已确认块身份；活动缓冲最多留 18 段，含新段的探测窗口最多 19 段。这是共端逐笔输入上的几何界，非任意跳空段列的期限，也非更高行或分类标签的增量证明。[单笔追加律](incremental-row0/Events.lean#L31) · [逐前缀等价](incremental-row0/Result.lean)。

[第 1 行逐笔续算（独审中）](incremental-row1/结果.md)：每一笔最多追加一个原始坐标块身份。但第 0 行的 19 段放弃规则不能上移：一条 293 笔的正价历史在上行收到 19 条粗段时仍无首核，到第 284 笔才确认 `[0,282)`。候选不涵盖第 2 行、走势分类或第 1 行的统一内存界。

[预选任意有限层的增量塔（研究候选）](incremental-tower/结果.md)：开始前选定行数 `d`，则每个 `k<d` 的全部前缀都与批量保持相同的原始切点和块身份。已有同一行情的第 731 笔同时向三行发布 `[720,729)`、`[648,729)`、`[0,729)`。这推广的是逐笔读数；它不保证一般行情持续出块，也不更新走势分类。

## 新母形：固定两层，比较 A、强制 B 与 C 三种取账

**默认九段规则能在一条严格共端的 81 段输入上，逐层选出 81→9→1 的规范塔。** 新母形 `[0,4,1,5,2,7,6,9,8,10]` 产生的九个底块和一个上块，到各自块尾时已按本层已见段列确认。[切点、确认与方向](canonical-motif/Aligned.lean)由主线定义核验。在同一规范塔取完整账时，A 与强制 B 均能得到底层五涨四跌、上层上涨；换 C 贪心账，十块的分类全为 `none`，不是盘整。见[两层规范实例](canonical-motif/结果.md)、[三条整账定理](canonical-motif/Ledgers.lean)及[块与塔](canonical-motif/aligned.log)、[取账](canonical-motif/ledger.log)的内核回执。这是新母形在深度 2 的完整取账对照；下述全称构造并未附加这些极大性条件。

## 旧母形：给定切点时，深度可以任意指定

**对每个自然数 d，都有一条严格共端的有理数折线，可以连续升 d 层，并且每一层的每个完成块都是真上涨或真下跌。** 这是一族随深度选择的事后见证。切点由构造给定，分类由原有 `Finished`、`classifyTrend` 计算；不要求默认九段规则选定这些切点，也不推出在线确认、唯一规范塔、任意输入成立或存在单一无限见证。

- [81→9→1 的整数实例](two-lift/结果.md)：模板 q = (0,3,1,3,2,8,6,8,7,10)。两层用了同一对相对窗口 [0,3)、[5,8)。九个底层块依次涨跌交替，上层为上涨；第二层的每段都确实是第一层 `Stage.ascend .firstSegment` 的输出。见 [TwoLift.lean](two-lift/TwoLift.lean) 与[七项回执](two-lift/two-lift.log)。
- [两层样例中的中枢选取](max-lift/Compare.lean)：下表专属旧母形；各行在底层九块和较高层一块上都取同样的偏移。A、B、Bx 来自 #2755 冻结分支的 `legalA`、`legalB`、`legalBx`；C 是与块内 `greedyCenters .maxExt` 精确相等。每行先构造合法账，再读形态与四个判据。[四项回执](max-lift/policy.log)。
- [手选切点与默认规则的同输入对照](rule-lift/Selection.lean)：在 81 段底层和由手选切点产生的 9 段上层，分别从起点 0 询问默认九段规则，8 都是占优且已确认的块尾（rank 2），9 虽合法（rank 1）但不占优、未确认。两层各自的九段切点表均不满足 `DeterministicBlocks`。[内核回执](rule-lift/Selection.log)。这是该模板的两次实际检查；不推广到别的模板，更不把手选的上层冒充默认规则产出的上层。
- [任意有限深度的证明](inflate-depth/结果.md)：将每条非零父边 a→b 均按价格 a+(b−a)t/10（t 依 q 取值）替换。每层都用原来的两窗 [0,3)、[5,8)；原始步长依次为 9、81、…、9^d，局部步长为 9。9^d 段实际粗化到一段 0→10。`arbitraryFiniteDepth` 给出全行的合法趋势证书；`realizedAllDepth` 直接核对主线 `realize` 的全部局部行与顶层；`decimalRestores` 桥接整数模板的十倍换价。[8 个模块的最终回执](inflate-depth/final-run.log)。此任意深度结论未附加 A、B、Bx 或 C 的极大性条件。

| 相对窗口 | 两层分类 | A | B | Bx | C |
|---|---|---|---|---|---|
| [0,3)、[5,8) | 保持各块趋势及方向 | 否 | 否 | 否 | 否 |
| [1,5)、[5,9) | 保持各块趋势及方向 | 是 | 是 | 否 | 否 |
| [1,4)、[6,9) | 保持各块趋势及方向 | 否 | 是 | 是 | 否 |
| [0,5)、[5,9) | 每一块均无分类值 | 是 | 是 | 否 | 是 |

## 在另一台机器复核

公开复现基线：[NewChanlun 051fc5053b](https://github.com/Newchanlun/NewChanlun/tree/051fc5053bef934a3c83dd6859a2079c8fce4f40)，Lean 4.36.0。两层／任意层作者使用的主线依赖是 3e405c318cab255d489c39f8c11a07b8232dd5b7 对应的 `formal_math/Chan/{Defs,Proofs}`；与 1003df70fb 的这两棵子树相同。比较三种极大性所用研究库依赖来自已构建的本地候选 60eb918e0a7ecde5502b04ce1334848bc82a7e7a。该次 `Compare` 与本专题主命题传递导入的 37 个项目模块，在公开复现点与本地候选的正文相同。直接对照 [#2755 判据定义](https://github.com/Newchanlun/NewChanlun/blob/051fc5053bef934a3c83dd6859a2079c8fce4f40/formal_lab/ChanLab/Proved/Maximality/Defs.lean)。

在该公开基线按 `formal_math`、`formal_lab` 的 README 准备依赖与构建产物（含 `ChanLab.Proved.Maximality.Defs`）。下载本专题，在当前目录运行：

```sh
bash replay.sh /path/to/NewChanlun
```

脚本使用该检出的 Lean 工具链和已有依赖。无第二参数时依次重放两层对照、任意深度和无限流证书；需在指定基线备好 `formal_math` 与 Mathlib 构建产物。复核任意预选层的增量塔及依赖用 `bash replay.sh /path/to/NewChanlun incremental-tower`；复核第 1 行及其依赖用 `bash replay.sh /path/to/NewChanlun incremental-row1`；只核第 0 行与其依赖用 `bash replay.sh /path/to/NewChanlun incremental-row0`，复核有限价盘构造用 `bash replay.sh /path/to/NewChanlun grid-realization`，复核有限价盘上界用 `bash replay.sh /path/to/NewChanlun grid-depth`，复核有界流及其上游依赖用 `bash replay.sh /path/to/NewChanlun bounded-stream`。只核逐笔增量及其固定流依赖时用 `bash replay.sh /path/to/NewChanlun incremental-ticks`，只核通用流及两层依赖时用 `bash replay.sh /path/to/NewChanlun universal-stream`，只核固定深度流及其规范深度依赖时用 `bash replay.sh /path/to/NewChanlun stream-depth`，只核任意深度规范塔时用 `bash replay.sh /path/to/NewChanlun canonical-depth`，两套不同九段模板的同名模块在独立目录编译。最终公理只含 `propext`、`Classical.choice`、`Quot.sound`。此前 13 模块的[重放](replay.log)及 [canonical-motif 回执](canonical-motif/ledger.log)仍保留；新构造的 18 个见证模块连同原研究库的 Evaluator 与 Prefix 全部重编通过，见[最终回执](canonical-depth/final-run.log)。本专题是 #2754／#2755 的研究证据，不是定义冻结或合入记录。
