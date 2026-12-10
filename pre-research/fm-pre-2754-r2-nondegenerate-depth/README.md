# 非退化递归：默认规则的两层实证与给定切点的任意有限深度

**默认九段规则能在一条严格共端的 81 段输入上，逐层选出 81→9→1 的规范塔。** 新母形 `[0,4,1,5,2,7,6,9,8,10]` 产生的九个底块和一个上块，到各自块尾时已按本层已见段列确认。[切点、确认与方向](canonical-motif/Aligned.lean)由主线定义核验。在同一规范塔取完整账时，A 与强制 B 均能得到底层五涨四跌、上层上涨；换 C 贪心账，十块的分类全为 `none`，不是盘整。见[两层规范实例](canonical-motif/结果.md)、[三条整账定理](canonical-motif/Ledgers.lean)及[块与塔](canonical-motif/aligned.log)、[取账](canonical-motif/ledger.log)的内核回执。这证明该输入上的两层可达，未把任意深度归给默认规则。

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

脚本使用该检出的 Lean 工具链和已有包，只在临时目录编译这 13 个证据模块。最终回执和两层判例的公理集合只含 `propext`、`Classical.choice`、`Quot.sound`。本专题是 #2754／#2755 的研究证据，不是定义冻结或合入记录。

最初 10 个专题模块已用此入口完整重放；补入的默认规则对照独立复用了同版 `TwoLift`，见[公理读回](replay.log)。新增规范塔两模块沿用同一 `Compare`，其七条内核回执在 `canonical-motif/`。
