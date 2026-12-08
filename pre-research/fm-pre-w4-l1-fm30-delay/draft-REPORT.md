# FM-30 最小确认延迟：陈述草稿与内核见证

原始 K 线一到达，就能确定它属于第几根合并 K 线。这个下标不再改写。合并项的值域和来源跨度则可能改写得任意晚；整列输出的根数也可能任意晚才增加。四条一般陈述均已通过类型检查，待非作者反例核验；四条具体见证由内核检查通过。

## 延迟按哪只时钟算

证明分支头 `25f7bebb53895d491a4618eede89bb391db47676` 的 `formal_math/Chan/Defs/Path/History.lean:49` 定义：

```lean
∀ h i, i + k < h.length → f (h.take (i+k+1)) i = f h i
```

观察下标从零开始。输入截至原始下标 `i+k`，共读 `i+k+1` 根，再与同一个下标在完整历史上的读数比较。只有 `i+k < h.length` 才检查；如果截短历史就是原历史，此次比较自动相等。对归属读数，`i` 是原始下标。对值域和跨度，`i` 是合并输出下标，但前缀仍按同一个数值下标截取**原始输入**，不是从该合并项出现时向后数 `k` 根。尚未出现的输出项取 `none`。整列根数读数忽略 `i`，检验的是当前整列根数与继续追加后的整列根数是否相等。

`DelayedCausalOn` 用 `List.range (h.length - k)` 在给定样本上检查同一个条件。一般谓词的可判定性实例需要覆盖所有可达读数对的精确有限像；本次不把有限样本当成那个精确像。

## 起草前的穷举

[enumerate.sh](enumerate.sh) 调用当前基线的 Lean 规范化器。价格域 `Fin 4` 上有 10 根合法闭区间 K 线，枚举长度 0 至 5 的全部 111,111 条历史，含单价、相等和连续包含。初始向上、向下分别扫描；各做 1,606,310 个有效的历史、下标、延迟组合，四种读数在同一组合上比较。两种策略的各列统计恰好相同，原始输出见 [enumeration.log](enumeration.log)。

| 延迟 k | 每策略比较数 | 归属不同 | 值域不同 | 其中已有值域改写 | 跨度不同 | 其中已有跨度改写 | 根数不同 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 543,210 | 0 | 169,261 | 63,741 | 211,442 | 105,922 | 302,362 |
| 1 | 432,100 | 0 | 84,944 | 41,544 | 126,860 | 83,460 | 207,338 |
| 2 | 321,000 | 0 | 28,095 | 18,679 | 54,272 | 44,856 | 119,378 |
| 3 | 210,000 | 0 | 4,704 | 4,704 | 13,364 | 13,364 | 45,638 |
| 4 | 100,000 | 0 | 0 | 0 | 0 | 0 | 0 |

已有项改写要求截短和完整历史均读到 `some`，排除了仅因输出项从无到有而产生的差异。穷举中的 `k=4` 只有长度 5、下标 0 的自比，不提供上界。见证另造长度 `k+2` 的历史，在 `k=4`、`k=16` 仍有真正的延拓反例。

## 逐条陈述与见证

草稿位于 `Chan.Proofs.KlineBasics`，见证位于 `ChanTest.KlineBasicsWitnesses`。四条草稿都量化整个 `InitIncludePolicy`，同时覆盖初始向上和向下。见证逐一计算这两种策略。

| 草稿 | 读数与拟议界 | 内核见证及前提实例 |
|---|---|---|
| `fm30DelayOwnerAt_causal_zero` | 原始下标所落的输出下标；最小延迟 0，自然数没有更小的延迟 | `fm30Delay_owner_zero_witness`，`Fin 2`，历史为两根 `[0,0]` 接两根 `[1,1]`；四个归属下标是 0、0、1、1，整条样本满足零延迟 |
| `fm30DelayRangeAt_unbounded` | 输出下标的闭值域；价格域至少两价时无界 | `fm30Delay_range_rewrite_witness`，`Fin 2`，首项从 `[0,1]` 变为初始向上的 `[1,1]` 或初始向下的 `[0,0]` |
| `fm30DelaySpanAt_unbounded` | 输出下标的闭来源跨度；价格域非空即无界 | `fm30Delay_span_rewrite_witness`，`Fin 1`，首项跨度从 `[0,k]` 变为 `[0,k+1]` |
| `fm30DelayOutputCount_unbounded` | 整列输出根数；价格域至少两价时无界 | `fm30Delay_count_growth_witness`，`Fin 2`，整列由 1 根变为 2 根 |

三条无界见证都在 `i=0` 核对 `k < h.length`、精确读数和 `¬ DelayedCausalOn [h] f k`，覆盖 `k ∈ {0, 1, 4, 16}`。见证历史定义接受任意 `k`，一般量化的定理仍保留 `by sorry`。`Fin 2` 的 `LinearOrder`、`Nontrivial`，以及 `Fin 1` 的 `LinearOrder`、`Nonempty` 均由 [check-drafts.sh](check-drafts.sh) 当场合成核验。见 [check-drafts.log](check-drafts.log)：一般文件只有四条预期的占位警告；具体见证用 `decide +kernel`，公理依赖仅 `propext`、`Classical.choice`、`Quot.sound`。

## 观察

* 四种读数全保留。归属回答原始输入能否即时入组；跨度回答组边界何时稳定；值域回答图上价格区间何时不再改变；根数回答累计输出会不会继续增加。把它们合成一个延迟会丢掉可用的零延迟结果，也会把后续新增混同于改写。
* 归属陈述的可用依据是既有定理 `klineNormalize_getLast_source`、`klineNormalize_dropLast_prefix`、`klineNormalize_append_last_source_first`。截至原始下标 `i` 时，最后一项的来源右端点是 `i`；延拓只可能拉长该项，或从它之后再开新项。左端点与该项之前的输出不变。值域、跨度的内核见证都在已有的首项上改写，因而即使改用从此项首次出现起算的时钟，同一族历史也能分辨有限前瞻的局限。
* 无界见证的共同结构是先读 `k+1` 根等价 K 线，再追加一根。改值域时用两个有序价格和对应方向的单价线；改跨度时继续追加完全一样的单价线；改根数时追加严格在上方的单价线。上界不存在的草稿并未要求四个价位。若价格域只有一个值，值域与根数不再随合法延拓变化，但只要能输入一根 K 线，跨度仍可增长。空价格域没有非空历史。
* 业务上的确认事件是另起一个非包含合并项，此前的末项随即成为稳定前缀。事件触发不等于保证还有固定根数就会触发。根数无界仅表示整列还可能增长，不意味着已落定的项会被删除或改写。

## 环境与文件

开工 `df -h`：Mac 数据卷可用 39 GiB，AgentStorage 可用 19 GiB；Orb 原生文件系统可用 38 G。工作中再采样的完整输出在 [df-mac.log](df-mac.log) 和 [df-orb.log](df-orb.log)。

任务书取自孤立分支 `pack/w4-stmts` 的 `3af85fc98b5d891f94efc41432832e5804534963`，按指定 SHA-256 核对一致。已读 [#2623](https://github.com/Newchanlun/NewChanlun/issues/2623) 的票面与全部评论，追加项是 [评论 7502982497](https://github.com/Newchanlun/NewChanlun/issues/2623#issuecomment-7502982497)。

OrbStack Ubuntu arm64，Lean 4.36.0，Lake 5.0.0-src+611c117，从基线 `scripts/fm_env.sh` 解析。无 blob 稀疏克隆只检出 `formal_math` 和 `scripts`，分离检出指定的证明头。按照普通构建流程，在 Orb 原生卷为 `.lake/packages` 复制 7.3 G 独占依赖；验证入口及内部链接不指回金源。用 [prepare-lean.sh](prepare-lean.sh) 按导入顺序编译仓内所需模块，Mathlib 只加载预编译产物，未从源码构建；未跑七步闸门。主检出未写入，任务创建的 Orb 临时目录在收尾删除。

| 文件 | SHA-256 |
|---|---|
| [Fm30DelayStmts.lean](Fm30DelayStmts.lean) | `df3c838f6b95c91353d074db38aac66edfe1c4e6c8e69ed0f0cd7d3a0125febc` |
| [Fm30DelayWitnesses.lean](Fm30DelayWitnesses.lean) | `cbb72769e487d2563d8196e92c953db28d6fb60b3889e0d1c257a59b2ec67c18` |
