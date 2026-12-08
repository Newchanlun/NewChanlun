## 结论对账（FM-31，#2650）

### 待证清单

1. **定理。** 无包含三元组上 `Chan.Defs.Base.classifyTriple` 的互斥与穷尽：`Chan.Proofs.FractalBasics.fm31_classifyTriple_eq_some_iff_shape` 证明 `Chan.Defs.Base.classifyTriple a b c = some kind` 当且仅当三根 K 线满足对应形状 `Chan.Proofs.FractalBasics.tripleShape a b c kind`（两对相邻 K 线各自严格升或降，不另比首尾）；`Chan.Proofs.FractalBasics.fm31_classifyTriple_adjacent_unique_shape` 在仅要求相邻两对无包含（`¬ hasInclusion a b` 与 `¬ hasInclusion b c`，首尾无包含不是前提）下，证明四种方向形状恰有一种成立。具体输入判例见 `ChanTest.FractalBasicsWitnesses.fm31_four_shapes_pairwise_examples`（手给四组两两无包含三元组分别返回上升、下降、顶、底）与 `ChanTest.FractalBasicsWitnesses.fm31_adjacent_not_pairwise`（手给三元组 `low`、`high`、`low` 相邻无包含但首尾包含，仍分类为 `.top`）。

2. **定理。** 分型极值落在值域内：`Chan.Proofs.FractalBasics.fm31_localFractal_extreme_in_range` 对任意 `Chan.Defs.Base.LocalFractal P` 证明极值价格 `f.extreme` 落在三根价格包络闭区间 `[f.range.lo, f.range.hi]` 内；`Chan.Proofs.FractalBasics.fm31_localFractal_extreme_eq_endpoint` 进一步证明顶分型的极值价格等于 `f.range.hi`，底分型的极值价格等于 `f.range.lo`。具体判例 `ChanTest.FractalBasicsWitnesses.fm31_loose_fractal_extreme_examples` 在手填极值下标超出中心合并项来源末端的两个 `LocalFractal` 上见证两式成立。

3a. **定理，附反例。** 合并 K 线历史上的最小确认延迟读数（此处合并 K 线历史为任意列表 `History (MergedBar P)`，不要求是规范化归并输出）：按中心合并下标 `i` 读取整个局部分型、有无分型、种类、极值价格以及中心下标不大于 `i` 的累计计数，分别由 `Chan.Proofs.FractalBasics.fm31_merged_center_causal_one`、`Chan.Proofs.FractalBasics.fm31_merged_hasCenter_causal_one`、`Chan.Proofs.FractalBasics.fm31_merged_kind_causal_one`、`Chan.Proofs.FractalBasics.fm31_merged_extreme_causal_one`、`Chan.Proofs.FractalBasics.fm31_merged_countUpTo_causal_one` 证明满足 `Chan.Defs.Path.DelayedCausal _ 1`（对含合并下标 `i + 1` 的任意合并 K 线列表，截至 `i + 1` 的前缀与全列读数相同）。结构补充 `Chan.Proofs.FractalBasics.fm31_merged_scan_append_prefix` 证明追加延拓后扫描结果保持前缀关系，`Chan.Proofs.FractalBasics.fm31_merged_output_append` 证明已产出的从零起算输出序号 `j` 处的整个分型对象在延拓后不变。在手给合并 K 线历史 `topHistory` 上，`ChanTest.FractalBasicsWitnesses.fm31_merged_center_zero_counterexample`（存在性、种类、极值）与 `ChanTest.FractalBasicsWitnesses.fm31_merged_full_count_zero_counterexample`（完整对象、累计计数）见证上述五项在中心下标 1 处均不满足延迟 0，否证延迟 0 读法；`ChanTest.FractalBasicsWitnesses.fm31_merged_append_prefix_example` 在手给 `topHistory` 追加 `mhigh` 上见证单向前缀与输出序号 0 不变。

3b. **定理，附反例。** 原始 K 线历史上按原始来源末端定位的最小确认延迟读数：对任意初始包含策略 `p : InitIncludePolicy`，扫描完整归并结果（不去末项）并按中心合并项的原始来源末端 `i` 读取有无分型、种类、极值价格与累计计数，分别由 `Chan.Proofs.FractalBasics.fm31_raw_settled_hasCenter_causal_one`、`Chan.Proofs.FractalBasics.fm31_raw_settled_kind_causal_one`、`Chan.Proofs.FractalBasics.fm31_raw_settled_extreme_causal_one`、`Chan.Proofs.FractalBasics.fm31_raw_settled_countUpToEnd_causal_one` 证明满足 `Chan.Defs.Path.DelayedCausal _ 1`；归并并去掉归并末项再扫描、按右根合并项的原始来源末端 `i` 读取整个局部分型，由 `Chan.Proofs.FractalBasics.fm31_raw_settled_fractal_at_rightEnd_causal_one` 证明满足 `Chan.Defs.Path.DelayedCausal _ 1`；`Chan.Proofs.FractalBasics.fm31_raw_settled_scan_append_prefix` 证明归并去末项再扫描在追加延拓下保持前缀关系。在手给原始 K 线历史与向上、向下两种初始包含策略上，`ChanTest.FractalBasicsWitnesses.fm31_raw_center_count_zero_counterexample`（`rawTopHistory`，原始下标 1）与 `ChanTest.FractalBasicsWitnesses.fm31_raw_rightEnd_zero_counterexample`（`rawFour`，原始下标 2）见证上述五项均不满足延迟 0，否证延迟 0 读法；`ChanTest.FractalBasicsWitnesses.fm31_raw_settled_prefix_dropLast_example` 与 `ChanTest.FractalBasicsWitnesses.fm31_raw_settled_dropLast_before_scan_example` 在手给原始历史上见证去末项不可省且须在扫描之前执行。

3c. **定理，附反例。** 原始 K 线历史上按输出序号读完整分型对象的延迟无界：在前提 `[Nontrivial P]`（价格类型至少有两个不同值）下，`Chan.Proofs.FractalBasics.fm31_raw_output_unbounded` 证明对任意初始包含策略 `p` 与任意自然数 `k`，扫描完整归并结果并按从零起算输出序号 `j` 读取整个局部分型的 `Chan.Proofs.FractalBasics.fm31RawOutputAt` 不满足 `Chan.Defs.Path.DelayedCausal _ k`。手给原始 K 线历史与向上、向下两种初始包含策略上的内核见证：`ChanTest.FractalBasicsWitnesses.fm31_raw_output_span_rewrite_example` 在手给历史族 `rewriteFamily` 上见证输出序号 0 在小延迟下由无值变有值，且在 `rewriteFamily 2` 上延迟 2 与全历史读出对象不等（右根原始来源跨度由 `(2, 2)` 改写为 `(2, 3)`）；`ChanTest.FractalBasicsWitnesses.fm31_raw_output_rewrites_while_projections_stay` 在手给 `rewriteRaw` 及其延拓 `rewriteRawNext` 上见证输出序号 0 的右根低价与包络下端由 1 改写为 0，而按中心来源末端 1 读取的种类与极值价格保持不变。

### 阶梯读数

第一级（`gemini-4-neon`，`thought_level: high`）：尝试 18 条，证出 18 条，都在第一轮；第二级与第三级各尝试 0 条。12 条见证文件定理随冻结件入库，不计入证明阶梯。出处：https://github.com/Newchanlun/NewChanlun/issues/2650#issuecomment-7513976030 。

### 入库与核验

PR #2655，squash 提交 `{{SQUASH_2655}}`；独审评论：{{REVIEW_2655}}。本票新增文件：`formal_math/Chan/Proofs/FractalBasics.lean`（18 条公开定理、14 个公开定义与缩写）与 `formal_math/ChanTest/FractalBasicsWitnesses.lean`（12 条公开定理）。

### 留给后续

- 本票待证清单三项均已闭合，无未决项或票面登记的开放问题；若需更新 `formalization.yaml` 或 `HISTORY.md`，按票面验收口径交同批 `decl` 收尾 PR 处理。
