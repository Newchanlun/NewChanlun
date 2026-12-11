# 固定两股原价：换权重后，还是等权时的那两个中枢吗？

把第一股的权重从 1/2 调到 3/5，两枢仍判向上扩展，前枢却从六段变成四段。再调到 19/25，四段的身份和分支都没变；略过 19/25，才转为上涨。

在已构建的 `formal_lab/` 中运行：

```sh
lake env lean --run tools/xidx/ReadWeights.lean 1/2 3/5 19/25 4/5
```

[公开模块](FixedWeights.lean)的 `ChanLab.Fin.Xidx.FixedWeights.read w` 返回中枢身份列表和可选分支。命令中 `0:6@-4:16,+16:52,…` 表示段号窗 [0,6)，首段从第 4 拍向下至 16，次段向上至 52；各段的源拍两端均含。末列 `E+` 是向上扩展，`U` 是上涨。加 `--raw` 可读出输入的 242 对原价。

## 三种“保持”各有一条边界

固定 [#2784 的甲例原带](Tape.lean)，篮子第 i 拍为 wPᵢ+(1−w)Qᵢ，0<w<1，w 为有理数。沿用 `Xidx.parse`（向上初始、旧笔、从 0 起主段规），在**含开放尾段的全段表**上从 0 作最大延伸选枢。身份比较段号窗及逐段方向、源拍，不比较价格数值。恰好两枢时，沿用 [Xidx.branch](TwoCenters.lean) 读两枢的 Z 段外缘和核；定义依据是[第 20 课第 52、54、58 行作者正文](../../../../../docs/chanlun/text/blog/020-第20课.md#L52-L58)。

| 第一股权重 w | 前枢、后枢段号窗 | 前枢自第 52 拍起的有向段 | 020:58 |
|---|---|---|---|
| (0, 1/3] | [0,4)、[4,8) | 52↓64↑144 | 上涨 |
| (1/3, 9/25] | [0,4)、[4,8) | 52↓72↑144 | 上涨 |
| (9/25, 3/5) | [0,6)、[6,10) | 52↓72↑96↓108↑144 | 向上扩展 |
| [3/5, 19/25] | [0,4)、[4,8) | 52↓108↑144 | 向上扩展 |
| (19/25, 1) | [0,4)、[4,8) | 52↓64↑144 | 上涨 |

前枢始终从 4↓16↑52 开始，后枢始终是 144↓180↑216↓228↑240。两枢总源窗不动，内部段界却会动。3/5 时第 96 拍仍在前枢的下降段 [52,108] 内，价 32 计入前 GG，后 DD=31，因此仍是扩展；4/5 时第 96 拍落在上升段内，前 GG 只到 30，后 DD>前 GG，转为上涨。

- **完整身份与等权相同**，当且仅当 9/25<w<3/5。
- **分支与等权相同**，当且仅当 9/25<w≤19/25。
- **带来源的比较轨迹逐项等于等权轨迹**，当且仅当 w=1/2。1/2 与 5/12 的输出相同，但第 3698 个比较已不同；等权的下一项确实要求第 72、8 拍同价，只可能在 1/2。反之，2/5 与 5/12 的原始全对弱序不同，实际走的 47,532 项比较却逐项相同。

## 如何复核

**内核层。** 公共 import 为 `ChanLab.Proved.Fin.Xidx.FixedWeights`，以下短名均在 `ChanLab.Fin.Xidx.FixedWeights` 下。`quoteGuards` 和 `equalQuote72_8` 从原带算报价阈值；`boundaryIdentities` 直接核证 1/2、3/5、19/25、4/5 的身份对照。[identitiesOnCell](WeightCells.lean) 则有明确前提：所有报价线对在开区间内没有非恒等交点，且两个权重都在该区间内。它把点 K 弱序传到实际中枢身份。

**全域层。** 242 拍共有 29,161 个无序对；逐对求仿射交点，得到 234 个不同内部根。各根单取，另在 235 个开区间内各取一个中点，逐一重跑裸有理解析。上表来自传递引理加这 469 个精确实算，不是台账中的无前提全称定理。分支传递、带标签读数与裸价读数相等、含分支的边界点证明均在[科研冻件](https://github.com/Newchanlun/NewChanlun/tree/2730e2e7c37bd12fe920872a7b76aaca4759be38/pre-research/fm-pre-2762-r2-ratio/sector-weight-cells)；这些陈述经 `relPos` 的两个输入取得 `zZone`，按 v3.1 §5.2 留在仓外，待 #2732 与走势类型层就绪再复审。库内复用既有分支读取程序。

下载冻件中的 [可携包](https://github.com/Newchanlun/NewChanlun/raw/2730e2e7c37bd12fe920872a7b76aaca4759be38/pre-research/fm-pre-2762-r2-ratio/sector-weight-cells/sector-weight-cells-R2.tar.gz)，解至空目录，令 `RUN` 为解出的 `sector-weight-cells` 绝对路径。在已构建的 `formal_lab/` 下，用本库入口重建输入、分区、每个单元的实际输出：

```sh
OUT=$(mktemp -d)
lake env lean --run tools/xidx/ReadWeights.lean --raw > "$OUT/stocks.tsv"
cmp "$OUT/stocks.tsv" "$RUN/evidence/stocks.tsv"
python3 "$RUN/cells.py" generate "$OUT"
awk '{print $1 "/" $2}' "$OUT/weights.tsv" | xargs lake env lean --run tools/xidx/ReadWeights.lean > "$OUT/official.tsv"
cmp "$OUT/official.tsv" "$RUN/evidence/official.tsv"
python3 "$RUN/cells.py" summarize "$OUT"
cat "$OUT/outputs.tsv"
```

**轨迹层。** [40 份轨迹的索引](https://github.com/Newchanlun/NewChanlun/blob/2730e2e7c37bd12fe920872a7b76aaca4759be38/pre-research/fm-pre-2762-r2-ratio/sector-weight-cells/evidence/trace-cells.tsv)给出每条的权重保持域、事件数和实际输出。包内的压缩流保留操作、左右源拍和真值的原顺序；同价不拿拍号打破平局。要重新采集，运行 `OUT="$OUT/traces" lake env "$RUN/replay.zsh"`。[独立科研复算](https://github.com/Newchanlun/NewChanlun/issues/2634#issuecomment-7616907496) 交换 P/Q、取互补权重，在开区间改用另一代表；471 次实跑、21,069,117 个顺序事件与原结果相符。逐事件比较是固定实现的运行证据。
