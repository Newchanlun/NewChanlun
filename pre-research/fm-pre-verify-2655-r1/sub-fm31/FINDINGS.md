# PR #2655（fm31 / #2650）文档串审读：FractalBasics.lean 与 FractalBasicsWitnesses.lean

被审副本：`/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2655-r1/head/`（PR 头 4c6eaaad）。定义取自同提交 `src/Chan/Defs/Base/{Fractal,Kline}.lean`、`src/Chan/Defs/Path/History.lean`、`src/Chan/Defs/Order/Bar.lean`。

## 1. 阻断项清单

无。逐句核对了两个文件全部公开声明的文档串，没有找到哪一句与签名、定义体或判例数据有具体不符。

## 2. 观察清单（不阻断）

1. **两个文件都没有模块文档（`/-! -/`），也没有节标题。** 两处 `@[expose] public section` 和 `public section` 都是无名节。按封闭标准，缺少文档不算与实现不符，所以只记观察。
2. **FractalBasicsWitnesses.lean:45** `fm31_loose_fractal_extreme_examples` 原句「手填的 `looseTop` 和 `looseBottom` 的极值下标字段均大于各自中心合并项的原始来源末端」。`LocalFractal.extremeAt` 是派生定义（`def LocalFractal.extremeAt ... match f.kind with | .top => f.middle.highAt | .bottom => f.middle.lowAt`），不是结构字段。它读出的值确实是手填字段 `highAt = 91`、`lowAt = 55`，分别大于 `7` 和 `9`，实算一致，数据上没有错。如需精确，可改为「手填的 `looseTop` 和 `looseBottom` 的极值下标 `extremeAt` 均大于各自中心合并项的原始来源末端」。
3. **FractalBasicsWitnesses.lean:146** `fm31_raw_settled_prefix_dropLast_example` 原句「归并去末项后再扫描则是」。实算两边都是空列表（`rawSettledScan p (rewriteFamily 1)` 和 `rawSettledScan p (rewriteFamily 2)` 的长度都是 0），前缀关系是平凡成立的。文档串没有说大，只是信息量弱。
4. **FractalBasicsWitnesses.lean:106** `fm31_merged_append_prefix_example` 追加的 `mhigh` 来源下标是 `1`，不是 `3`，所以 `topHistory ++ [mhigh]` 不是任何原始历史的归并结果。文档串已写明「手给的 `mhigh`」，定理也只要求任意合并列表，不构成不符。同理，`looseTop` 和 `looseBottom` 的 `first = 19/21` 与左右根来源不自洽，文档串已写明「手填」。
5. **命名与行为**：`fm31RawSettledCenterAtEnd`、`HasCenterAtEnd`、`KindAtEnd`、`ExtremeAtEnd`、`CountUpToEnd` 名字里带 Settled，但都扫描完整归并结果，不去掉末项。文档串照实写了「不去掉归并末项」和「它扫描完整归并结果」，与定义体一致。名字可能让读者以为去掉了末项，这是命名问题，不是文档串问题。
6. **下标 0 的边界**：`fm31MergedCenterAt h 0` 永远是 `none`，因为 `center = first + 1 ≥ 1`。原始侧 `fm31RawSettledCenterAtEnd p h 0` 也永远是 `none`，因为中心合并项的来源下标至少是 1。两处文档串的「无匹配则返回 `none`」已经覆盖这种情况，实算一致。
7. 见证文件里 19 个公开定义（`low` 到 `rewriteRawNext`，含 `abbrev allThreeFree`）都没有文档串，没有可审的句子。

## 3. 已核无误的声明

模块文档：两个文件都没有。节标题：两个文件都没有（只有无名 `public section`）。两项都已核。

**FractalBasics.lean**

14 个公开定义：tripleShape, fm31MergedCenterAt, fm31MergedHasCenterAt, fm31MergedKindAt, fm31MergedExtremeAt, fm31MergedCountUpTo, fm31RawSettledCenterAtEnd, fm31RawSettledHasCenterAtEnd, fm31RawSettledKindAtEnd, fm31RawSettledExtremeAtEnd, fm31MergedOutputAt, fm31RawOutputAt, fm31RawSettledCountUpToEnd, fm31RawSettledFractalAtRightEnd

18 条公开定理：fm31_classifyTriple_eq_some_iff_shape, fm31_classifyTriple_adjacent_unique_shape, fm31_localFractal_extreme_eq_endpoint, fm31_localFractal_extreme_in_range, fm31_merged_scan_append_prefix, fm31_merged_output_append, fm31_merged_center_causal_one, fm31_merged_hasCenter_causal_one, fm31_merged_kind_causal_one, fm31_merged_extreme_causal_one, fm31_merged_countUpTo_causal_one, fm31_raw_settled_scan_append_prefix, fm31_raw_settled_fractal_at_rightEnd_causal_one, fm31_raw_settled_hasCenter_causal_one, fm31_raw_settled_kind_causal_one, fm31_raw_settled_extreme_causal_one, fm31_raw_settled_countUpToEnd_causal_one, fm31_raw_output_unbounded

16 个 private 声明不审。

逐项要点（对应主控点名的核查项）：

- **延迟 1 定理怎样定位下标。** `DelayedCausal f 1` 展开为 `∀ h i, i + 1 < h.length → f (h.take (i+2)) i = f h i`。
  - 合并侧五条写「含有合并下标 `i + 1`」「截至 `i + 1` 的前缀」，按合并中心下标 `i` 读，与定义一致。
  - 原始侧四条写「含有原始下标 `i + 1`」「它扫描完整归并结果」「按中心合并项的原始来源末端 `i`」，与 `f.middle.source.last == i`（计数用 `≤ i`）一致。
  - rightEnd 一条写「两边均先归并并去掉末项再扫描，按右根合并项的原始来源末端 `i`」，与 `(klineNormalize p h).dropLast` 和 `f.right.source.last == i` 一致。
  - 前提方面：原始侧都写了「固定任一初始包含策略」，对应参数 `p`。合并侧写了「任意合并 K 线列表」，与签名一致，签名不要求列表经过规范化。没有漏写前提，也没有加签名里没有的量词。
- **`fm31_raw_output_unbounded`**：「若价格类型至少有两个不同值」对应 `[Nontrivial P]`。「对每种初始包含策略和每个自然数 `k`」对应参数 `p k`。「按分型输出序号 `j` 读取整个局部分型」对应 `fm31RawOutputAt` 的定义 `(scanLocalFractals (klineNormalize p h))[j]?`。「存在原始 K 线历史和输出序号 `j`，使原始下标 `j + k` 存在，但截至该原始下标的前缀与全历史在输出序号 `j` 的读数不同」就是 `¬ DelayedCausal` 的展开。三处都一致。
- **读数辅助定义的边界行为**：空历史、下标 0、越界下标、长度不足 3、中心合并项跨两根原始 K 线、末根原始 K 线并入右根、去掉末项后不足三项，这些情形都实算过，结果与文档串一致。数据见第 4 节。

**FractalBasicsWitnesses.lean**

12 条公开定理：fm31_four_shapes_pairwise_examples, fm31_adjacent_not_pairwise, fm31_loose_fractal_extreme_examples（措辞见观察 2）, fm31_merged_center_zero_counterexample, fm31_merged_full_count_zero_counterexample, fm31_raw_center_count_zero_counterexample, fm31_raw_rightEnd_zero_counterexample, fm31_merged_append_prefix_example, fm31_raw_output_span_rewrite_example, fm31_raw_settled_prefix_dropLast_example, fm31_raw_settled_dropLast_before_scan_example, fm31_raw_output_rewrites_while_projections_stay

- 每条文档串都写明了具体输入（「手给的」或「手列的」，以及具体历史名和策略列表 `[⟨.up⟩, ⟨.down⟩]`）。
- 数值逐个对照过定义数据，并实算复核。
- 「截至原始下标 x」与 `take (x+1)` 一一对应：W4、W6 是 `take 2`，W7 是 `take 3`，W9 是 `take 1/2/3`。
- 两个文件都没有引用任何课号或行号，所以不需要核博文。

## 4. 实算命令与关键输出

草稿文件：`/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2655-r1/sub-fm31/Edge.lean`，完整输出存在同目录的 `Edge.out`。

命令：

```
orb -m ubuntu bash -c 'cd /var/tmp/fm-pre-verify-2655-r1/repo && source scripts/fm_env.sh >/dev/null && cd formal_math && lake env lean /Volumes/AgentStorage/fm/tmp/fm-pre-verify-2655-r1/sub-fm31/Edge.lean'
```

退出码 0。文件中三条 `example ... := by decide +kernel` 全部通过。各 `#eval` 结果如下（原始侧 up、down 两种策略结果完全相同）。

**合并侧**

| 读数 | 输入 | 结果 |
|---|---|---|
| `fm31MergedCenterAt`（取 `.first`） | `[]` 0；`topHistory` 0、1、2、9；`[mlow,mhigh]` 1 | `none, none, some 0, none, none, none` |
| `fm31MergedHasCenterAt` | `[]` 0；`topHistory` 0、1、2、9 | `false, false, true, false, false` |
| `fm31MergedExtremeAt` | `[]` 0；`topHistory` 0、1、2；`topHistory++[mhigh]` 2 | `none, none, some 1, none, some 0` |
| `fm31MergedCountUpTo` | `[]` 5；`topHistory` 0、1、100；`topHistory++[mhigh]` 1、2 | `0, 0, 1, 1, 1, 2` |
| `fm31MergedOutputAt` | `[]` 0；`topHistory` 0、1；`++[mhigh]` 1 | `none, some 0, none, some 1` |

**辅助构造的归并来源**

- `wideMid = [low, high, high, low]` 归并后来源为 `[(0,0),(1,2),(3,3)]`。
- `tailMerge = [low, high, low, low]` 归并后来源为 `[(0,0),(1,1),(2,3)]`。

**原始侧**

| 读数 | 输入 | 结果 |
|---|---|---|
| `fm31RawSettledCenterAtEnd` | `[]` 0；`rawTopHistory` 0、1、2、99；`wideMid` 1、2；`[low,high]` 1 | `none, none, some 0, none, none, none, some 0, none` |
| `fm31RawSettledHasCenterAtEnd` / `ExtremeAtEnd` | Has：`[]` 0、`rawTopHistory` 1、`wideMid` 1、`wideMid` 2；Extreme：`wideMid` 2、`rawTopHistory` 0、`tailMerge` 1 | `false, true, false, true, some 1, none, some 1` |
| `fm31RawOutputAt` | `[]`、`[low]`、`[low,high]`、`rawTopHistory` 在 0；`rawTopHistory` 1；`tailMerge` 0 右根来源 | `none, none, none, some 0, none, some (2,3)` |
| `fm31RawSettledCountUpToEnd` | `[]` 0；`rawTopHistory` 0、1、50；`rawFour` 1、2；`wideMid` 1、2 | `0, 0, 1, 1, 1, 2, 0, 1` |
| `fm31RawSettledFractalAtRightEnd` | `[]` 0；`rawTopHistory` 2；`rawFour` 1、2、3；`tailMerge` 2、3；`tailMerge++[high]` 3 | `none, none, none, some 0, none, none, none, some 0` |

**见证数据复核**

- `looseTop.extremeAt = 91`，`middle.source.last = 7`；`looseBottom.extremeAt = 55`，`middle.source.last = 9`。顶的 extreme、lo、hi 为 `1, 0, 1`，底的为 `0, 0, 1`。
- `scanLocalFractals` 的长度：`topHistory` 为 1，`++[mhigh]` 为 2，`topHistory.dropLast` 为 0。
- `rawBeforeDrop` 在 `rewriteFamily 1`、`rewriteFamily 2` 上长度为 `1, 1`；`rawSettledScan` 在这两者上为 `0, 0`，在 `rawFour`、`rawFour++[low]` 上为 `1, 2`。
- `settledPlacementInput` 归并后长 5，完整扫描的 first 为 `[0,1]`，去末项后扫描的 first 为 `[0,1]`。所以两种做法分别得到 2 个和 1 个。
- `rewriteRaw` 与 `rewriteRawNext` 在输出 0 处，右根 (lo,hi) 与包络 (lo,hi) 分别为 `(1,1,1,2)` 和 `(0,1,0,2)`；按来源末端 1 读出的极值都是 `some 2`。
- `rewriteFamily 2` 的右根来源：`take 3` 为 `(2,2)`，全历史为 `(2,3)`。`fm31RawSettledFractalAtRightEnd` 在 `rawFour.take 3` 上为 `none`，在 `rawFour` 上为 `some 0`。
