# 第 74 笔读到正式三买，原报价还没有反弹

两条报价带都在第 74 笔首次读到几何点 **p=72、价 11.6** 的正式三买。校准带下一价是 13；反例带却是 11.5。这一笔都已用来读信号。要否定「指定原报价的正式三买首读 ⇒ 点后已经有更高报价」，只需一个导入：

```lean
import ChanLab.Refuted.Signal.NT16Price

open ChanLab.Signal.NT16Price

example : ¬ FirstReadForcesHigher := FirstReadForcesHigher_refuted
```

`FirstRead ps p` 在每个较短前缀重算，用**原报价下标**追踪同一个点。后件是 [`SeenHigher ps p`](../NT16Forward/Clock.lean)：存在已见下标 e，满足 p < e 且 ps[e] > ps[p]。对所有不受限制、共享前缀的报价延拓都保证出现更高价，依既有 `forcedPrice` 恰等价于这个后件。对另定的路径族 H，用 `admittedFailure H h`，其中 h 必须是 **H bad**。`bad` 从 t=74 开始逐笔交替报 11.40、11.45；连同 t=73，每一笔都为正、低于 11.6 且相邻变价。

## 信号、报价和封口分别在哪里？

n 是已知报价数，t 和 p 是从零起的原报价下标。两带前 64 笔相同，每笔都进入正式 `tickBase`，只剔除尚未封口的末底段。默认九段规则、首段定向、最大延伸中枢认证、起点零都相同。深度 1、切点 8 的两本账甚至返回**相等的最近枢**：核 [10,11]，离开段 t=54→63、10.5→12.5；回试段 t=63→72、12.5→11.6。

| 来自正式前缀的读数 | 74 笔反例 | 74 笔校准 |
|---|---:|---:|
| n=73 的全部正层命中 (深度, 切点, 底段界, p) | (1,8,68,69) | 无 |
| n=74 的全部正层命中 | (1,8,71,72) | (1,8,72,72) |
| 回试所占底段；最后已封段方向 | [63,71)；向上 | [63,72)；向下 |
| 原报价闭窗 [63,72] 的最低价 | 11.35（t=69） | 11.6 |
| p 之后唯一已见价（t=73） | 11.5 | 13 |

反例中 t=63、64、65 的 12.5→12→11.4 只形成一个下降底段。故层切点 8 映回的底段右开界是 **71**；取它左侧第 70 号底段的 `source.last` 才是 **72**。取报价 71 或窗底 69 都会错判点后反弹。`candidateRows`、`samePointBooks` 核对上表。`confirmed74` 读出两带所选首行八个块均获确认，反例末回试命中提前规则，rank 为 2。

**若问全塔第一次出现任何三买，换用 75 笔的 `shortBlock`。** `firstAnywhere` 对 n=0…75 的每个前缀、每个实际正层及切点 0…段数直接查 `isThirdBuy`，不按 p 或底段界过滤。唯一返回真的是 n=75，命中 (1,8,67,72)。从 p 起的三价为 11.6、11.4、11.5；四底段回试 [63,67) 的 `rule.confirmed` 为假（`shortPoint`）。74 笔反例给出「同一点首读且回试块确认」；75 笔给出「全塔首读但回试块未确认」。

[独立消费者](../../../../ChanLabTools/NT16PriceCases.lean)绕过 `hits` 与底段界，直接从认证分解的左段读 `source.last`。保留反例前 73 笔、将第 74 笔换成 13，仍只读到旧 p=69；保留已发出 p=72 的完整 74 笔、将**第 75 笔**换成 13，却可以回升。信号不保证反弹，也不排除反弹。这里比较的是几何点的原报价；成交收益、跨层转折和原典的一般安全命题是另外的问题。

## 来源与复算

[冻结研究件 b14bd5d6](https://github.com/Newchanlun/NewChanlun/tree/b14bd5d65c6aefcfdc601b283a3fb20a69c1f287/pre-research/fm-pre-2763-r2-nt/nt16-positive-depth) · [#2763 原科研独审及其消费者源码](https://github.com/Newchanlun/NewChanlun/issues/2763#issuecomment-7608871630)。

| 冻结件 | 本库采用 |
|---|---|
| `Path / Reachable / DepthClock` 的报价、`candidateRows / firstRead / samePointBooks / confirmedBlock / windowLow` | [Read.lean](Read.lean) 只取三带所需报价，复用 `NT16Forward.extract`、`canonicalTower?`、`certifyStage`、`rawAt`；两条 74 笔带的全窗最低直接在原报价闭窗取值。 |
| `Clock.forced_iff_seen`、`QuotePaths.strictlyBelowSamePoint / split / refutation` | [价格见证](../NT16Price.lean)调用已有 `NT16Forward.forcedPrice`；[否证入口](../../../Refuted/Signal/NT16Price.lean)将 74 笔反例应用于全称陈述。 |
| `FirstEver.firstAnywhere / shortPoint / shortNoHigher` | 同一[价格见证](../NT16Price.lean)保留 75 笔另带的全前缀内核证明。 |
| 独审的 `singleTickIntervention / oppositeFutures` | 原两组断言迁到工具消费者，均为内核定理，不计研究台账。 |

使用 [Lean 4.36.0 的正式包环境](../../../../README.md#依赖与首次构建)，从仓根运行：

```sh
(cd formal_lab && lake build --wfail ChanLabTools.NT16PriceCases)
python3 -I formal_lab/tools/lab.py admit --check
python3 -I formal_lab/tools/lab.py status --topic Signal --kind refuted \
  --decl ChanLab.Signal.NT16Price.FirstRead
```
