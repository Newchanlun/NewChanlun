# 同一棵树上，期限先改变力度，再改变分型

**#2634 / Fin 研究候选｜2026-12-11｜交总控冻结及非作者独审**

同一正股、同一行权价、同一段已观察行情，**只换到期日，就能让严格力度减弱从假变真，而无需先改变任何高低次序。** 在下面的四拍里，正股两次各涨 226 元；远月按分计两次各涨 112.71 元；尚未到期的近月分别涨 112.71、112.70 元。三列都创新高，两段的坐标也相同。反过来，若到期日再提前两拍，连正股已经确认的一个底分型都消失了。两个结果分别反驳力度读取和序结构读取的无条件传递，不等于完整的趋势背驰信号。

## 合约的区别只有到期日

沿用正式主线 `edb63712783654382e6508f15e56f6a5d7c4f1b2` 的 `FiniteCallMarket`：0–81 拍、244 叶、同一个全支撑定价测度。每个存续节点的下一拍以 1/200 概率延续主路径，其余概率进入三个吸收价格 0、900、6000。现金利率为零。远月到期日为 81；增加到期日为 5 和 3 的欧式看涨，三者行权价都为 900。第 t 拍的价格从截至该拍的**实际正股价格历史**求条件均值：

　　Cₘ(t) = E[(Sₘ − 900)⁺ | S₀,…,Sₜ]，t ≤ m。

到期后的同一变量表示已支付的现金，不是仍可交易的旧约报价。两张近月和远月同时放进原股票与现金的市场，任一已知历史可重新选持仓，但下一拍对全部相容后继必须使用同一持仓。`expandedNoArb` 证明：零初始财富且各叶期末财富非负时，不存在期末财富为正的叶。以下是这个市场的**定价**和报价结构，不是实盘或换仓收益。

### 固定状态的单调，不是跨日期保序

原库的 `greeks_call_strictMono_fixed` 固定剩余期限 τ、波动参数 σ，比较两个 S 输入；它没有把不同拍的 (S,τ) 当作同一函数的两个 S。本树上有更精确的逐拍判据。令 L(t)=C₈₁(t)，Vₘ=L(m)−(Sₘ−900)⁺，q=1/200。沿尚未进入吸收支路的历史，对任意 t≤m，

　　L(t) − Cₘ(t) = q^(m−t) Vₘ。

因为一旦提前进入吸收支路，早到期和晚到期的支付相同；两约之差只在继续存活时传到下一拍。记上述差额为 D(t)。对 i≤j≤m，**近月上涨当且仅当 L(j)−L(i) > D(j)−D(i)**；等号给近月持平，小于给下跌。即使不知道 Vₘ，也可用全树界 0≤Vₘ≤806：若远月两拍涨幅大于 806q^(m−j)，近月一定上涨。这是可直接调用的充分条件，不通过不代表必跌。代码：[Price.lean](ClockSeam/Price.lean) 的 `exactGap / rise_iff / tie_iff / safeRise`。

## 第 3 拍：四点全保序，严格力度门仍会翻转

下表单位为元。展示四舍五入到分的模型价；分以下的判断另用实数证明。第 3 拍到期的合约恰付 1238−900=338 元。

| 拍 t | 正股 | 远月 m=81 | 近月 m=5 | 近月 m=3 | 先 3 后 81 的原价拼接 |
|---:|---:|---:|---:|---:|---:|
| 0 | 1000 | 652.49 | 652.49 | 652.49 | 652.49 |
| 1 | 1226 | 765.20 | 765.20 | 765.19 | 765.19 |
| 2 | 1012 | 653.51 | 653.51 | 651.37 | 651.37 |
| 3 | 1238 | 766.22 | 766.21 | 338.00 | 338.00 |
| 4 | 1024 | 654.53 | 652.44 | 已到期 | 654.53 |

先只读 0–3 拍。正股、远月和 5 拍近月各自用原生 `decompAtDepth0?`（`.maxExt`、默认 `carryNineRule`）分解，再以 `ForceWindow.ofDecomp? d 0 2 none` 取同向的第 0、2 段。三次都实际返回 [0,1]、[2,3]，并非把正股取出的坐标冒作期权分解。正股与 5 拍近月不只方向相同：四点中**任两点**的弱序都相同，分型序列也相同。

力度口径固定为价格势、端点差、`.interiorOnly`、向上、严格减弱。三列各自传入原生 `DivGeometry.passes`：

| 0–3 拍的读取 | 前窗涨幅（元） | 后窗涨幅（元） | 后窗创新高 | 严格减弱／几何门 |
|---|---:|---:|:---:|:---:|
| 正股 | 226.00 | 226.00 | 是 | 否／否 |
| 远月 81 | 112.71 | 112.71 | 是 | 否／否 |
| 近月 5 | 112.71 | 112.70 | 是 | 是／是 |

对近月 5 的同一固定窗，从空前缀到只看到第 2 拍，几何门均未通过；第 3 拍是端点齐备且读数转真的第一拍。**这一分钱不是舍入制造的。** 未整分的 5 拍近月，前窗涨幅减后窗涨幅严格介于 0.009 和 0.012 元，独立逐叶复算为 0.010378585529 元；未整分的远月则后窗涨幅不小于前窗。见 [Reads.lean](ClockSeam/Reads.lean) 的 `windowReceipts / sameWindow` 及 [Raw.lean](ClockSeam/Raw.lean) 的 `rawWeakens / farDoesNotWeaken`。

这里取的是指定段号的无中枢锚点力度窗；几何门为真不是在线的趋势背驰或盘整背驰证书。原典第 61 课正文 [第 26 行](https://github.com/Newchanlun/NewChanlun/blob/edb63712783654382e6508f15e56f6a5d7c4f1b2/docs/chanlun/text/blog/061-第61课.md#L26)强调先确定比较哪两段，第 28 行正文区分创新高与当下可否行动。本包检验其中可分离的读取，不把所选端点差定为原典唯一力度。

## 到期和换月：首个缺失的底，与下一拍的反向分型

每拍只观察一个价格，作为高低同值的 K 线；分别输入原库 `klineNormalize`、`scanLocalFractals`。中心要等右邻出现才能确认。高低点含义据第 62 课[正文第 22 行](https://github.com/Newchanlun/NewChanlun/blob/edb63712783654382e6508f15e56f6a5d7c4f1b2/docs/chanlun/text/blog/062-第62课.md#L22)。

- **没有换约，在到期拍已破缺。** 看到第 2 拍为止，正股、3 拍近月都只确认中心 1 的顶；更短前缀也一致。看到第 3 拍时，正股与远月新确认中心 2 的底。3 拍近月却从 651.37 跌到 338.00，只保留中心 1 的顶。
- **第 4 拍才切换报价列，会把顶读成底。** 第 3 拍记旧约结算，第 4 拍起记同执行价远月。此时正股和始终使用远月的分型都是 [(1,顶),(2,底),(3,顶)]；拼接列是 [(1,顶),(3,底)]。中心 3 的左右报价是 651.37 和 654.53，中间是旧约的 338.00。这个底属于两张合约拼接的图，不是原近月在到期后反弹。此处不处理复权、展期执行、持仓或费用。

`firstBreak` 逐前缀确认了上述第一个差异。`observedAtom` 将结果从一条完整叶推广至所有已观察到相同 0–4 拍正股历史的叶；此信息集在本定价测度下质量为 (1/200)⁴ = **1/1,600,000,000**。这足以否定“每条可行路径都保持”的全称命题；不是市场发生率，也不要求事先知道第 81 拍落在哪个叶。

## 与已有结果的分界

[ADR 0076](https://github.com/Newchanlun/NewChanlun/blob/edb63712783654382e6508f15e56f6a5d7c4f1b2/docs/adr/0076-fin-option-replacement-research.md)区分结构、执行和含费损益；[原 Fin 题面第 3 行](https://github.com/Newchanlun/NewChanlun/blob/1bd12311292960bc7e26a51d00e8499a534b8e72/tracks-batch1/fin.md#L3)将 T-O2、Vega 假背驰和 Θ 错位列在首批之外。本包给的是期限比较的模型反例，不改首批裁定。

- [OptionGreeksModel](https://github.com/Newchanlun/NewChanlun/blob/edb63712783654382e6508f15e56f6a5d7c4f1b2/formal_lab/ChanLab/Proved/Signal/OptionGreeksModel.lean#L221-L289)已给固定参数严格单调及参数变化的裕量。[FiniteCallMarket.treeReads](https://github.com/Newchanlun/NewChanlun/blob/edb63712783654382e6508f15e56f6a5d7c4f1b2/formal_lab/ChanLab/Proved/Fin/Pricing/FiniteCallMarket.lean#L63-L73)已将同树条件均值接入规范塔和确认塔，第二行由正股 [0,72] 变为远月 [0,81]。这里不重证第二行；改为控制同树的**合约到期日**、定位首次低层读取差异。
- [OptionCounterexampleCases](https://github.com/Newchanlun/NewChanlun/blob/edb63712783654382e6508f15e56f6a5d7c4f1b2/formal_lab/ChanLab/Proved/Signal/OptionCounterexampleCases.lean#L17-L25)已有时间损耗和 CRR 报价反例。[ForceSpecWitnesses](https://github.com/Newchanlun/NewChanlun/blob/edb63712783654382e6508f15e56f6a5d7c4f1b2/formal_math/ChanTest/ForceSpecWitnesses.lean#L174-L196)已用严格保序的手给折线映射使严格几何门由真转假。这里的报价来自同一股票历史下的到期支付条件均值，并在三列经分解得到的同一双窗中发现**由假转真**，且在到期前、换月前已发生。
- 仍未裁定的是：带中枢锚点和在线确认的完整背驰何时在两个品种同真；对一般有限无套利树、任意期限族或真实 OHLC 是否存在统一的保持界；不同换月／复权规则何时保结构。当前精确阈值只适用于这棵树未吸收的主路径，分型反例只需一个合法观测前缀。没有引入波动率冲击来解释期限差。

## 重放

在本目录或解包根目录运行 `./replay.zsh`。它用 Lean **4.36.0** 逐一编译 [Price](ClockSeam/Price.lean)、[Market](ClockSeam/Market.lean)、[Quotes](ClockSeam/Quotes.lean)、[Reads](ClockSeam/Reads.lean)、[Raw](ClockSeam/Raw.lean)，再运行[导入消费者](Consumer.lean)及[独立逐叶复价](reprice.py)。只往本目录的 build 与 logs 写入。原始回执：[编译与导入](logs/replay.log)、[独立报价（TSV）](logs/receipts.tsv)、[原库导入闭包](logs/baseline.txt)。

默认复用本机现有只读构建及 mathlib 缓存；异机请将 `NEWCHANLUN_CACHE` 指向带有已构建 formal_lab 和 formal_math 的上述提交检出，将 `MATHLIB_SEARCH_PATH` 设为其 mathlib 及依赖的 Lean 库路径（冒号分隔）。本机实际比对了导入闭包内 81 个 Chan/ChanLab 源文件与指定主线提交的原文；非全仓重建。要重新取得这份比对，可在本目录运行 `python3 baseline.py <缓存旁检出目录> <含指定提交的Git仓>`。逐叶复算只用 Python 标准库，以 70 位十进制重建全部叶及其权重，按实际股票前缀筛叶，不用期限差公式倒推价格。
