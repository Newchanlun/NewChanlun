# NEW4 线段终结判据：闭式、前提与延拓反例

**结论：T1、T3、T4 成立；T2 在反向笔的端点价格与笔方向相符时成立；T5 的无包含保证止于分界；T6 即使使用主线配置与合法交替折线也不成立。** 本报告以当前 NEW4 的 Lean 定义为准。下方各节列出最终声明；辅助引理及其准确位置见 [全部声明](STATEMENTS.md)，逐定理公理见 [AXIOMS.log](AXIOMS.log)。

## 对拍的分母

直接构造有 `shape` 证明的三根合并 K 线分型（中心价 x，左右翼为 x±1，顶底对偶），中心间隔四个下标，用原 `connectPivots` 建出 `RetainedFractal.separated`、`Pen.linked`。对全部价格表逐笔核对值域、方向、两端极值及交替共端。枚举 0…4 上所有严格交替折线（含首笔向下），每笔都可取作 f，末笔作 f 时尾表为空。T1/T2 测直接观察器入口，不预筛是否通过旧段的候选准入。T6 则调用完整 segmentTrace，不复写解析器。

| 笔数 | 折线 | 分界（T1/T2 各自） | T3 有效命中 | T4 满足前提 | T6 配置×前缀 |
|---:|---:|---:|---:|---:|---:|
|4|492|1,968|76|1,374|9,840|
|5|1,414|7,070|318|4,192|33,936|
|6|4,074|24,444|1,208|12,978|114,072|
|7|11,728|82,096|4,102|38,472|375,296|
|8|33,772|270,176|13,404|114,688|1,215,792|
|**总数**|**51,480**|**385,754**|**19,108**|**171,704**|**1,748,936**|

本表每列对应的不一致数均为 0；51,480 条折线的构造核对也全部通过。[原始计数](eval.log)；[构造器](NEW4/ChanTest/ClosedFixtures.lean)；[枚举器](NEW4/ChanTest/ClosedEval.lean)。针对被撤前提、分界行为和延拓的反例另用内核证明，见各节。

## T1｜已证：真实主线没有额外的价格方向前提

对**方向交替、相邻共分型、首笔反向**的原生笔列成立。`follows p q` 就是 `p.dir ≠ q.dir ∧ p.stop.pivot = q.start.pivot`。不要求笔价按笔方向严格进退；也不用缺口、三笔共交、`leftTip` 或 `before` 作为额外前提。栈内下标 `j` 与游标 `i` 任意，真实入口取 `j=before.length, i=j+1`。`Pen.range` 按定义等于两端极值的 min/max 包，供所有原生笔使用。

证明分为两种状态：一旦 `firstTurn` 已置真，它一直为真，后续仅需检查撤销与破首笔终点；此前，同侧栈一直只有一个元素，其两端沿合并方向均不弱于首笔包络。出现突破时，若反向笔不起于 tip，它与栈内元素已形成严格的右半分型；若起于 tip，原定义另一支直接成立。**385,754 个分界，0 不一致**。

[T1](NEW4/ChanExplore/RawMain.lean#L71)

```lean
theorem T1 (d : Dir) (f : Pen P) (xs : List (Pen P)) (i j : Nat)
    (hc : (f::xs).IsChain follows) (hr : f.dir ≠ d) :
    observeBreak d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs =
      scanMain d f.start.pivot.extreme f.stop.pivot.extreme xs
```

## T2｜已证修正版；只用裸 Pen 结构的版本被反例推翻

本地 `observeBreakFractal` 复制 NEW4 的整个观察器，仅将 noGap 条件替为 `p.dir ≠ d && turned`；第二列、撤销和 secondFractal 分支均保留。`geometry d xs` 只检查反向笔的两个价位：对上段，其起点等于自身区间高端、终点等于低端；对下段对偶。允许等值，不约束顺向笔。`links` 只要求相邻共分型，不再要求整列方向交替。首笔反向仍显式列出。

归纳不变量：首次出现右半分型前，同侧栈恰有一个元素；靠 d 一端是 tip，另一端是包括首笔在内的历次反向笔终点沿 d 的最大推进值 L。当前笔未被撤销时，若不能与它合并，就严格走低（对下段为走高），恰好对应“不平 tip 且越过 L”。**385,754 个分界，0 不一致**。

**为什么必须区分类型与价格几何。** `Pen.lean:102–118` 的 `linked`、`Fractal.lean` 的 `separated` 只保证前驱、异性、间隔；`connectPivots`（Pen.lean:264–270）不检查顶底谁更高。实际反例由它生成，价格 `0,3,1,4,2,4,0,1,2`，前三笔是旧段，tip=4、base=2。首笔 4→2 与左邻 [1,3] 无缺口。末笔的方向字段为向下，价格却从 1 升至 2；纯观察器看到 [1,2] 严格低于合并中心 [2,4]，返回 some noGap；闭式比较 2 与 L=2，返回 none。仅凭首笔反向、整列交替共端推出 T2 的原命题因此不成立。

**正常取笔为什么满足。** `ValidPenPair`（Pen.lean:43 起）的中心严格同向条件推出两端极值严格按笔方向推进（`valid_forward`），进而得到几何条件（`forward_fits`）；合法分型链经 `connectPivots` 后的逐笔结论也已形式化（`connected_valid_forward`）。对 `parsePens` 的来源判断来自源码：`penPivots` 在 :148 用 `ValidPenPair` 定义 edge，:172–178 建链时过滤该边，:225–247 的延伸、替换、插入都校验新邻边或保留旧边，最后 :279 起连接所选链。这里没有把整个取笔算法的正确性当作裸 `Pen` 的字段，也没有声称另行证明了全解析器定理。

[T2](NEW4/ChanExplore/Closed.lean#L133)

```lean
theorem T2 (d : Dir) (f : Pen P) (xs : List (Pen P)) (i j : Nat)
    (hc : (f :: xs).IsChain links) (hg : geometry d (f :: xs)) (hr : f.dir ≠ d) :
    observeBreakFractal d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs =
      scanFractal d f.start.pivot.extreme f.stop.pivot.extreme xs
```

[raw_T2_failure](NEW4/ChanTest/ClosedWitnesses.lean#L25)

```lean
theorem raw_T2_failure :
    (match rawTail with
    | f::ys =>
      decide ((f::ys).IsChain (fun p q => p.dir ≠ q.dir ∧ p.stop.pivot = q.start.pivot) ∧
      f.dir ≠ .up ∧ f.start.pivot.extreme = 4 ∧ f.stop.pivot.extreme = 2 ∧
      observeBreakFractal .up .noGap 4 2 4 [elem f 3] [] false false ys = some .noGap ∧
      scanFractal .up 4 2 ys = none)
    | [] => false) = true
```

## T3｜已证：无并列时，纯分型至迟同笔命中

下标从 f 之后第一笔算起（零基）；命中前先越 tip 一律返回 none。`noTie` 只管 xs 内反向笔的起点，不管 f 本身，否则前提不可能满足。除此以外不用交替、共端或价格几何。L 只向 d 侧移动，所以越过 base 也越过 L；纯分型或已先命中，或就在本笔命中。两个索引扫描投影到 noGap 后严格等于原闭式（`mainIdx_spec`、`fracIdx_spec`）。

**19,108 个无并列且主线命中的分界，0 次违反 j≤k。** 无并列不是构造保证。给定见证 `0,2,1,2,0`（分界为第一个 2），反向笔 2→0 平 tip 后破 base=1；主线命中 xs[1]，纯分型不命中。

[T3](NEW4/ChanExplore/Compare.lean#L67)

```lean
theorem T3 (d : Dir) (tip base : P) (xs : List (Pen P)) (k : Nat)
    (nt : noTie d tip xs) (h : mainIdx d tip base 0 xs = some k) :
    ∃ j ≤ k, fracIdx d tip base 0 xs = some j
```

[tied_witness](NEW4/ChanTest/ClosedWitnesses.lean#L14)

```lean
theorem tied_witness : compareAt [0,2,1,2,0] 1 = (some 1,none)
```

## T4｜已证：命中下标也相等

`beforeHit` 取主线命中下标**之前**的前缀；不存在命中时取整列。`noInner` 只排除该前缀内反向笔的终点严格位于 base 的 d 侧，等于 base 允许。`noTie` 与 T3 相同。这两项是行情条件，不是合法笔列的不变量。在此前缀里 L 始终等于 base，两扫描按同一下标撤销、确认或继续。**171,704 个满足两项前提的分界，0 次结果或下标差异**。

不限制并列时，最小差异切片是 `2,1,2,0`（含 f 共三笔），再短就没有第二根反向笔。在保留无并列、单独去掉 noInner 时，最小差异切片为 `3,0,2,1,2,0`（含 f 共五笔）：2→1 把 L 从 0 提到 1，末笔 2→0 越过 1 但未严格越过 0，纯分型命中 xs[3]，主线不命中。为什么不能更短：f 后至多三笔时交替序列至多有一根反向笔；`one_opposite` 给出在该条件下的索引相等定理。

[T4](NEW4/ChanExplore/Compare.lean#L107)

```lean
theorem T4 (d : Dir) (tip base : P) (xs : List (Pen P))
    (nt : noTie d tip xs) (ni : noInner d base (beforeHit d tip base 0 xs)) :
    mainIdx d tip base 0 xs = fracIdx d tip base 0 xs ∧
    scanMain d tip base xs = scanFractal d tip base xs
```

[inner_witness](NEW4/ChanTest/ClosedWitnesses.lean#L20)

```lean
theorem inner_witness : compareAt [3,0,2,1,2,0] 0 = (none,some 3)
```

[one_opposite](NEW4/ChanExplore/Compare.lean#L130)

```lean
theorem one_opposite (d : Dir) (t b : P) (i : Nat) (xs : List (Pen P))
    (nt : noTie d t xs) (one : (xs.filter (fun p => p.dir ≠ d)).length ≤ 1) :
    mainIdx d t b i xs = fracIdx d t b i xs
```

## T5｜值域格、K 线尾部稳定已证；特征列须分侧

`barOp` 是 mergePair 在 range 上的投影。两坐标逐分量 max/min，因而各自满足结合、交换、幂等。对于合法闭区间，等端点落入包含；非包含恰为两端都严格升或都严格降。`along .up` 为 strictUp、`along .down` 为 strictDown；顺向合并只能加强已严格成立的两组不等式。**整条 MergedBar 不能当作交换算子**：相同单价、不同来源下标时，lowAt/highAt 平手留左，交换输入会换归属。以上均是全称证明或内核核对的见证，不用有限样本代替。

`lastEdit z old new` 精确指 `new = old ++ [z] ∨ ∃ pre a d, old = pre ++ [a] ∧ new = pre ++ [mergePair d a z]`，其中 z 的来源下标固定为原输入长度。K 线归纳维持“已落定逆栈无包含、最末落定根至活动根严格沿当前 d 推进”，所以合并后也不向前传播。

标准特征列则回溯。向上依次送入 A=[2,3]、B=[0,1]、C=[0,4]：原输出 A,B，C 先与 B 合成 [0,4]，再与 A 合成 [2,4]；最后的 span 是 [0,2] 而不是 A 的 [0,0]。因此原输出去末项并非新输出的前缀（连长度也可从 2 变 1）。这是最少的三元素输入，`backtrack_minimal` 证明更短原列的去末前缀必稳定。默认 none 的整列无相邻包含；对 some i，只能保证**分界两侧分别**无包含。若把原命题理解为“任意 boundary 的整个输出无包含”，两个同值 [0,1]（下标 0/1，分界 1）即反例。

[merge_range](NEW4/ChanExplore/Lattice.lean#L7)

```lean
theorem merge_range (d : Dir) (a b : MergedBar P) :
    (mergePair d a b).range = barOp d a.range b.range
```

[join_coords](NEW4/ChanExplore/Lattice.lean#L11)

```lean
theorem join_coords (a b : Bar P) :
    ((barOp .up a b).lo,(barOp .up a b).hi) = (max a.lo b.lo,max a.hi b.hi) := rfl
#print axioms join_coords
theorem meet_coords (a b : Bar P) :
    ((barOp .down a b).lo,(barOp .down a b).hi) = (min a.lo b.lo,min a.hi b.hi) := rfl
#print axioms meet_coords
theorem barOp_assoc (d : Dir) (a b c : Bar P) :
    barOp d (barOp d a b) c = barOp d a (barOp d b c)
```

[meet_coords](NEW4/ChanExplore/Lattice.lean#L14)

```lean
theorem meet_coords (a b : Bar P) :
    ((barOp .down a b).lo,(barOp .down a b).hi) = (min a.lo b.lo,min a.hi b.hi) := rfl
#print axioms meet_coords
theorem barOp_assoc (d : Dir) (a b c : Bar P) :
    barOp d (barOp d a b) c = barOp d a (barOp d b c)
```

[barOp_assoc](NEW4/ChanExplore/Lattice.lean#L17)

```lean
theorem barOp_assoc (d : Dir) (a b c : Bar P) :
    barOp d (barOp d a b) c = barOp d a (barOp d b c)
```

[barOp_comm](NEW4/ChanExplore/Lattice.lean#L21)

```lean
theorem barOp_comm (d : Dir) (a b : Bar P) : barOp d a b = barOp d b a
```

[barOp_idem](NEW4/ChanExplore/Lattice.lean#L24)

```lean
theorem barOp_idem (d : Dir) (a : Bar P) : barOp d a a = a
```

[inclusion_iff](NEW4/ChanExplore/Lattice.lean#L32)

```lean
theorem inclusion_iff (a b : Bar P) :
    hasInclusion a b ↔ ¬a.strictUp b ∧ ¬a.strictDown b
```

[along_merge](NEW4/ChanExplore/Lattice.lean#L38)

```lean
theorem along_merge (d : Dir) (a b c : Bar P) (h : along d a b) : along d a (barOp d b c)
```

[normalize_free](NEW4/ChanExplore/Lattice.lean#L79)

```lean
theorem normalize_free (cfg : InitIncludePolicy) (xs : List (Bar P)) :
    IsInclusionFree (klineNormalize cfg xs)
```

[normalize_snoc](NEW4/ChanExplore/Lattice.lean#L105)

```lean
theorem normalize_snoc (cfg : InitIncludePolicy) (xs : List (Bar P)) (b : Bar P) :
    lastEdit (.singleton b xs.length) (klineNormalize cfg xs) (klineNormalize cfg (xs++[b]))
```

[normalize_prefix](NEW4/ChanExplore/Lattice.lean#L155)

```lean
theorem normalize_prefix (cfg : InitIncludePolicy) (xs : List (Bar P)) (b : Bar P) :
    (klineNormalize cfg xs).dropLast <+: klineNormalize cfg (xs ++ [b])
```

[std_free](NEW4/ChanExplore/Lattice.lean#L132)

```lean
theorem std_free (d : Dir) (xs : List (FeatureElem P)) : FeatFree (stdFeatureSeq d xs none)
```

[std_split_free](NEW4/ChanExplore/Lattice.lean#L137)

```lean
theorem std_split_free (d : Dir) (xs : List (FeatureElem P)) (i : Nat) :
    ∃ l r, stdFeatureSeq d xs (some i) = l ++ r ∧ FeatFree l ∧ FeatFree r
```

[std_backtracks](NEW4/ChanExplore/Lattice.lean#L143)

```lean
theorem std_backtracks :
    let a := fi 2 3 (by decide) 0; let b := fi 0 1 (by decide) 1; let c := fi 0 4 (by decide) 2
    ¬(stdFeatureSeq .up [a,b]).dropLast <+: stdFeatureSeq .up [a,b,c]
```

[split_not_free](NEW4/ChanExplore/Lattice.lean#L147)

```lean
theorem split_not_free :
    ¬FeatFree (stdFeatureSeq .up [fi 0 1 (by decide) 0, fi 0 1 (by decide) 1] (some 1))
```

## T6｜原猜想被实际主线反例推翻；固定候选的稳定性已证

原猜想是所有 cfg、pens、k 的 `closed cfg (pens.take k) <+: closed cfg pens`，其中 closed 是原 `segmentTrace cfg … 0` 按 endedBy.isSome 过滤，比较完整 Segment。`0,3,1,10,6,8,4,9,5,7,4,8,2,6,3,7` 是方向、端点、共端及包络均通过内核验证的交替折线。取 10 笔：已确认段为 [(起笔0,长7)]；取全 15 笔：[(0,3),(3,9)]。固定候选 7 的 noGap 并没有失效；候选 3 原为 none，后获 secondFractal。NEW4 `nextSegment`（Segment.lean:225 起）按递增候选长度 findSome?，并非按确认到达时间排序。正是这条优先级推翻了“较晚分界确认时，更早候选已定”的辅助猜想。

**4–8 笔、四种 cfg、所有 k=0…n：1,748,936 次前缀比较，0 次不一致；15 笔定向反例：1 次明确推翻全称。** 正确的保证是固定候选一旦返回 some，追加任意笔都不改变该值。`observe_append` 对两种 kind、任意栈及锁存状态成立；`segmentBreak_append` 对整个固定 before 的入口和全部 cfg 成立。

[trace_not_prefix](NEW4/ChanTest/ClosedWitnesses.lean#L45)

```lean
theorem trace_not_prefix :
    let ps := pens laterPrices
    ¬(closed .main (ps.take 10) <+: closed .main ps)
```

[candidate_race](NEW4/ChanTest/ClosedWitnesses.lean#L37)

```lean
theorem candidate_race : candidate 3 10 = none ∧ candidate 7 10 = some .noGap ∧
    candidate 3 15 = some .secondFractal ∧ candidate 7 15 = some .noGap
```

[observe_append](NEW4/ChanExplore/Stability.lean#L14)

```lean
theorem observe_append (d : Dir) (kind k : SegTermKind) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (a b : Bool) (xs ys : List (Pen P))
    (h : observeBreak d kind tip base i u v a b xs = some k) :
    observeBreak d kind tip base i u v a b (xs ++ ys) = some k
```

[segmentBreak_append](NEW4/ChanExplore/Stability.lean#L29)

```lean
theorem segmentBreak_append (cfg : SegRuleConfig) (d : Dir) (before xs ys : List (Pen P))
    (k : SegTermKind) (h : segmentBreak cfg d before xs = some k) :
    segmentBreak cfg d before (xs++ys) = some k
```

## 构建、边界与校验

在本报告目录执行：

```sh
./run lake build
./run lake env lean --run ChanTest/ClosedEval.lean
shasum -a 256 -c Sources.sha256
cmp Defs.original.sha256 Defs.copy.sha256
```

[完整构建日志](build.log)：默认目标构建成功（3646 个调度作业，包含复用），无警告/错误。新增的 **56 条**定理（含私有引理、具体反例）都执行了 `#print axioms`；逐行解析未出现 `propext`、`Classical.choice`、`Quot.sound` 以外的公理。没有改写 `Chan/Defs`：原件和副本分别用 `shasum -a 256` 生成的 27 条“路径＋摘要”清单完全一致（[原件](Defs.original.sha256)、[副本](Defs.copy.sha256)）。开工可用空间 16 GiB，含本地构建约 50 MiB；共享 Mathlib 只读复用，构建命令由 `run` 禁止写入本任务目录之外的 fm 树。

**新增 Lean 源文件 SHA-256**（其余交付文件见 [DELIVERY.sha256](DELIVERY.sha256)）：

```
9a7709c240e51a79a7c3296af31b194f83e9cd9fa9b5adb9808c9ac89aa0e052  NEW4/ChanExplore/Scans.lean
56060a37f3e7651d42c7aa9f1eb229cd65eafe8a1b57fc0de685cf2506c2084f  NEW4/ChanExplore/Closed.lean
433e31176731ae2e32d55781e402997003b7438e185d6f2d581394a8e6997408  NEW4/ChanExplore/RawMain.lean
af481593823e7c32658ef87b44f7744b1c664087b78ad8f5778b2336bb19e44a  NEW4/ChanExplore/Compare.lean
89835618c0828809bfa1dd23f5093ec10db85720cc15713cc0ea61f70b24669e  NEW4/ChanExplore/Lattice.lean
9bb889c6ba7ea0119ed8086e145f032ee0752c1e97585e979312e3f0ba3b71b2  NEW4/ChanExplore/Stability.lean
2dbbc469600e68f914dda28992ea6dbfb6267415537cc2b2e3aa17da4f466ef9  NEW4/ChanTest/ClosedFixtures.lean
6617d53158c8171a9342629c87a1cf4a56eeb4bc5308e27e9fb7c60b6bda12ac  NEW4/ChanTest/ClosedEval.lean
91027f4aa0da73c7871a2a2f392043ba7d679fa77cbf07648cd9d68114509b8b  NEW4/ChanTest/ClosedWitnesses.lean
```
