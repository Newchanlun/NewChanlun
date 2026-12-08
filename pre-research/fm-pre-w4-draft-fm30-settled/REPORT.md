# FM-30 补充起草：按来源末端计算确认延迟

**首选陈述：在至少有两个不同价位的线性序中，按原始下标读取「恰在该处结束且已落定的合并项值域」，最小 `DelayedCausal` 延迟为 1 根。** 同时给出按输出下标观察同一落定事件的时间窗，以及逐项稳定陈述。两份 Lean 草稿通过类型检查，四条具体见证通过 `decide +kernel`。四条一般陈述按任务约定保留 `sorry`。

## 核验方比较的两边

[反例先行报告「观察」](https://github.com/Newchanlun/NewChanlun/blob/eaef956aa20d8ae80aba2ddb742bf93362c201ce/pre-research/fm-pre-w4-cex-fm30-delay/REPORT.md#观察末项何时落定)与同提交的 `Enumerate.lean` 把观察下标分成两种。设 `S(h) := (klineNormalize policy h).dropLast`。核验方枚举完整历史 `h` 的 `S(h).zipIdx`，从中取项 `a` 及其输出下标 `j`，再令原始下标 `i := a.source.last`。比较如下：

| 时点 | 左侧 | 右侧 |
| :-- | :-- | :-- |
| 零步，刚读到原始下标 `i` | `S(h.take (i+1))[j]?` 投影为可选低、高价 | `some (a.range.lo, a.range.hi)` |
| 一步，多读下标 `i+1` | `S(h.take (i+2))[j]?` 投影为可选低、高价 | 同上 |

三次读输出均用同一个 **输出下标 `j`**。只有截断长度用 **原始下标 `i`**。原实验不是遍历所有原始下标，也不是从项首次出现起算。核验方枚举长度 0 到 6；在 `Fin 4` 上每种策略做了 2,359,498 组按项比较，零步皆不同，一步皆相同。零步的差异是尚未有落定值，不是已落定项被改写。

## 复现与额外检查

独立脚本 `enumerate.py` 按基线的闭区间包含、方向合并、极值同价取早重写状态机。再用 `enumerate-lean.sh` 直接运行基线的 `klineNormalize` 和本轮读数，得到相同的按项和固定下标计数。两者均穷举 `Fin 0` 到 `Fin 4` 上所有合法闭 K 线（分别 0、1、3、6、10 种）组成的长度 0 到 5 的全部历史，分别跑初始向上和初始向下。下表是**每种策略**的计数，两种策略一致。

| 价格域 | 历史数 | 按项比较数 | 按项零步差异 | 按项一步差异 | 全原始下标零步比较数 | 全原始下标一步比较数 | 一步时全史读数无值 | 一步差异 |
| :-- | --: | --: | --: | --: | --: | --: | --: | --: |
| Fin 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| Fin 1 | 6 | 0 | 0 | 0 | 15 | 10 | 10 | 0 |
| Fin 2 | 364 | 304 | 304 | 0 | 1,641 | 1,278 | 974 | 0 |
| Fin 3 | 9,331 | 12,688 | 12,688 | 0 | 44,790 | 35,460 | 22,772 | 0 |
| Fin 4 | 111,111 | 184,498 | 184,498 | 0 | 543,210 | 432,100 | 247,602 | 0 |

固定下标零步差异数与按项零步差异数相同。固定下标一步比较还包含全历史读数为 `none` 的实例，以及截短恰好等于全历史的实例。`Fin 4` 的 432,100 次一步比较中，321,000 次的前缀确实短于全历史。Lean 直接枚举也检查了时间窗内同一 `j` 的全部合并项字段。独立脚本另枚举每个历史的全部前缀和其中各落定项，在 `Fin 4` 每种策略得到 443,898 次逐项稳定比较；另对每个非空且还能追加的前缀做 432,100 次新增项边界比较，两项均无差异。

## 为何能写成 DelayedCausal

定义 `fm30SettledRangeAtEnd policy h i`：在 `S(h)` 中找 `source.last = i` 的项，投影低、高价；不存在就返回 `none`。`i` 对所有原始下标取值，前缀计算与全历史计算各自找项，**不把全历史中的 `a` 或 `j` 传给前缀**。虽然事后才知道某个 `i` 是否是末端，仍可在固定 `i` 上比较：若某项恰在 `i` 结束，则它恰在 `i+1` 到来时落定；若到 `i+1` 时仍无值，以后不会出现末端恰好等于 `i` 的新落定项。公式是：

```lean
∀ h i, i + 1 < h.length →
  fm30SettledRangeAtEnd policy (h.take (i + 1 + 1)) i =
    fm30SettledRangeAtEnd policy h i
```

这是最贴近票面的读数。按输出下标的落定陈述则直接对应核验方的比较，且把一致性从值域加强到整个 `MergedBar`。

**不能替换成按归属或按输出下标的无条件读数。** 在 `Fin 2` 上令 `h = [[0,0],[0,0],[1,1]]`、`i = 0`。一步前缀只有一个待定项，去尾后两种读法都是 `none`；全历史中覆盖原始下标 0 的项就是落定的第 0 项，两种读法都为 `some (0,0)`。内核见证覆盖两种初始策略。任取 `k`，把前缀替换为 `k+1` 根 `[0,0]`，同一个下标 0 给出两种读数的无界反例族；这是从无值变为有值，而非稳定值被改写。

## 陈述与已有定理的关系

下列旧定理均来自基线 [KlineBasics.lean](https://github.com/Newchanlun/NewChanlun/blob/6f8fc4e49a3e7c6f7fbe2ec6d66be443786643f8/formal_math/Chan/Proofs/KlineBasics.lean)，全限定前缀是 `Chan.Proofs.KlineBasics`。

| 陈述 | 检查与前提 | 已有定理及推导思路 |
| :-- | :-- | :-- |
| `fm30SettledRangeAtEnd_causal_one` | 两种策略的全下标一步比较无差异；只需 `LinearOrder P` | 是追加一根定理与 `klineNormalize_getLast_source` 的推论：包含时已落定列不变，非包含时只新增旧末项，其来源末端是追加前长度减一；从长度 `i+2` 起追加时，新落定项的末端总大于 `i`。空前缀加第一根由 `klineNormalize_snoc_nil` 处理。 |
| `fm30SettledRangeAtEnd_not_causal_zero` | 两种策略的零步均有反例；需要 `Nontrivial P` | 取 `a < b`，从单点 `[a,a]` 追加 `[b,b]`。由 `klineNormalize_snoc_nil` 和 `klineNormalize_snoc_of_not_inclusion` 得第 0 个原始下标的读数由 `none` 变为 `some (a,a)`。 |
| `fm30Settled_getElem_append` | 逐项稳定比较无差异；满足前提的具体例是四根见证的三根前缀再追加一根 | 是 `klineNormalize_dropLast_prefix` 与 `klineNormalize_length_mono` 的直接推论：前者保住项与下标，后者保证它延拓后仍非末项。 |
| `fm30Settled_getElem_end_window` | 同一输出位置在零步为 `none`，一步为同一整个项；四根见证给出满足前提的实例 | 是两条 `klineNormalize_snoc_of_*`、`klineNormalize_getLast_source` 与前缀稳定的推论：取 `j` 首次进入去尾列的最短前缀。该步必为互不包含，移入的旧末项由稳定性等于 `a`。旧末项来源末端加一等于前一步前缀长度，故最短前缀长度正是 `i+2`。 |

已有 `klineNormalize_append_last_source_first` 只固定此前末项后继的来源**起点**，并给出末端不减，不能替代落定值域陈述。它与本结论相容：待定期可能改写端点和延长跨度；一旦该项非末项，就由去尾前缀稳定管辖。`Chan.Proofs.HistoryBasics.delayedCausal_succ` 和 `delayedCausal_of_le` 提供更大延迟的单调性，不用它们证明一步上界。零不成立、一步成立已足以定出最小自然数延迟。

## 内核见证

| 见证 | 两种策略的实测结果 |
| :-- | :-- |
| `fm30Settled_end_delay_witness` | `[[0,0],[0,0],[1,1],[1,1]]` 在原始下标 1 的零步、一步、全史读数依次为 `none`、`some (0,0)`、`some (0,0)`。一步前缀比全史少一根，且满足有效下标条件。 |
| `fm30Settled_index_window_witness` | 同一历史在输出下标 0，读 2 根无值；读 3 根与读 4 根时均为同一整项，值域 `[0,0]`，闭跨度 `[0,1]`，两个极值下标均为 0。 |
| `fm30Settled_pending_rewrite_witness` | 从 `[0,1]` 起，向上追加 `[1,1]` 改写为 `[1,1]`，向下追加 `[0,0]` 改写为 `[0,0]`；仍只有一项，末端由 0 延到 1。 |
| `fm30Settled_other_index_one_counterexample` | 三根历史的两种替代读数在一步前缀均为 `none`，全史均为 `some (0,0)`，且前提 `i+1 < h.length` 成立。 |

## 观察

1. 一根是实际来源末端到下一项出现的距离，不是从合并项的首根起保证在一根内结束。追加的根有包含时，不会新增合并项；持续相同的单点 K 线可以任意久保持待定。见证区分了「末项值可能改写」与「落定状态从无到有」。
2. 单点价格域中所有非空历史只有一个待定项，空价格域只有空历史。二者的来源末端读数都满足零延迟，故一般的一步上界不用额外前提，最小值等于 1 才需要至少两个价位。
3. 四条已冻结读数保持原义。本稿的来源末端读数与已有归属、值域、跨度、根数定义都不同，不需导入 `Chan.Proofs.KlineBasicsDelay`。

## 环境与交付

- 票 #2623 及全部六条评论已读。任务书钉在 `9df919752e05f6b4fb8375391d0c2ac240eb76d9`，原冻结陈述钉在 `52d11a5c4f5a09d74bf3814d62913ed932c5b9e0`，证明基线钉在 `6f8fc4e49a3e7c6f7fbe2ec6d66be443786643f8`。
- 开工 `df -h`：Mac 数据卷可用 61 GiB，AgentStorage 可用 19 GiB，Orb 原生盘可用 58 G。详见 `space-mac.log`、`space-orb.log`。
- OrbStack Linux arm64 无 blob 稀疏克隆，只检出 `formal_math`、`scripts`。首次取 blob 遇 TLS 握手中断，经 HTTP/1.1 在同一独占检出续跑成功。依赖采用 Orb 原生盘独占副本；`packages` 与 `mathlib` 均解析到副本，唯一内部链接也未离开副本。由基线 `scripts/fm_env.sh` 解析 Lean 4.36.0、Lake 5.0.0-src+611c117。只编译所需仓内模块，外部模块只读取缓存产物。未运行七步闸门。
- `compile.log` 显示基线模块及陈述编译成功和四条预期的 `sorry` 警告。初次见证检查发现公有签名不能引用私有夹具，改为同命名空间的专名定义。最终 `verify-witnesses.log` 显示四条见证编译退出 0，并核对陈述文件与先前检查的版本一致。两种穷举日志均完成。
- 独占依赖副本保留了金源的只读目录权限，首次清理遇权限错误。只为任务目录内确认属己的副本子目录加写权限后，独占检出、依赖副本和构建产物全部清理，见 `cleanup.log`。未修改金源、旧缓存或共享主检出。未推业务分支，未改 issue 或 PR。

| 文件 | SHA-256 |
| :-- | :-- |
| `Fm30SettledStmts.lean` | `2ae6643bd40e403b815bd04c9b42ef6e6c437ec01ce58777b3a64f1e6f7a57dc` |
| `Fm30SettledWitnesses.lean` | `b5451b9f87f3c39ed45abe186b9cc5a2fde988b419090c06d3cd6962b006e5de` |
