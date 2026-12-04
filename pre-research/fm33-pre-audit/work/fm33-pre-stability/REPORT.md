# NEW4 已确认段为何会改写

**固定候选的确认没有被撤回；改写发生在选赢家时。** 位置靠后的候选先确认，取得一个真实闭段；如果同一起点更靠前的合法候选后来确认，原选择器就换回靠前者。按确认时刻选和只准段内新极值参选，都能保证整条已确认轨迹随笔列延长而保持前缀。两个结论已在真实 Lean 定义上证明，适用于任意线序价格、任意笔表、任意起笔下标。

若目的是**保留主线候选，只消除重画**，建议按确认时刻选：在同一批 44,000 条折线上，它改变了 19 条的最终轨迹，极值臂改变了 2,477 条。极值臂改变的是哪些分界能当选，不只是确认的先后顺序。

记 M 为原 `.main`，T 为按时刻选且仍用 `.main`，E 为原选择器配 `⟨.thirdPenBreaksFirst,.extremeVertex⟩`。段记作 **(零基起笔，笔数，理由)**；N = `.noGap`，F = `.secondFractal`，O = 开放末段。定理中的 `confirmed` 只按 `endedBy.isSome` 过滤，比较**完整 Segment 对象**。

## S1｜按确认时刻选：已证

```lean
theorem idx_project (cfg : SegRuleConfig) (d : Dir) (before after : List (Pen P)) :
    (segmentBreakIdx cfg d before after).map Prod.snd = segmentBreak cfg d before after
```

```lean
theorem S1 (cfg : SegRuleConfig) (pens : List (Pen P)) (k start : Nat) :
    confirmed (segmentTraceByTime cfg (pens.take k) start) <+:
      confirmed (segmentTraceByTime cfg pens start)
```

**时钟**从分界后开始数已经输入的笔，返回 `(笔数, 理由)`；是有资格判定的最早时刻，包含 `segmentBreak` 的三笔入口门，不把内部观察器可能提前读到的事件回填为更早的确认。不同候选比较的是同一起点上的 **块长 n + 后缀确认笔数**，不是各候选的后缀笔数。`idx_project` 用已有 `segmentBreak_append`；`idx_first_iff` 证明在返回的时刻确实确认，所有更短的后缀均为 none。

[时间选择器](NEW4/ChanExplore/ByTime.lean) 的可执行定义按总时刻从小到大枚举前缀，在首个有闭段的前缀调用原选择器；它在同一时刻按块长从小到大取成功构成的段。[两层最小性的证明](NEW4/ChanExplore/ClockSpec.lean)：`time_winner_iff` 给出最早时刻，`pos_at_time` 给出该时刻最早合法位置。`segmentOfPens` 失败的候选不参选。如果一直没有闭段，沿用原函数的最长合法开放段；开放段没有后继，也不进入稳定性声明。[独立的按索引实现](NEW4/ChanTest/StabilityEval.lean) 则逐候选调用 `segmentBreakIdx`，直接比较总时刻，同刻不覆盖先遇到的位置。两种实现完整轨迹在 44,000 条输入上 **0 差异**。

**显式前提**只有 `[LinearOrder P]`。不要求输入已成链，不要求两次调用用相同燃料。旧剩余表长度不大于新剩余表长度；递归扔掉同一闭段的笔数后，剩余表仍是前缀。这给出任意 `k,start` 的结论，包括超界、空表和开放尾段。

## S2｜极值臂：两种确认规则均已证

```lean
theorem freeze_at_vertex (bc : BreakConfirmRule) (i : Nat) (d : Dir) (xs ys : List (Pen P))
    (u v : Nat) (huv : u+1 < v) (hv : v < xs.length)
    (he : isExtremeVertex d (xs.take (v+1)) = true)
    (hc : (xs.take (v+1)).IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot)) :
    cand ⟨bc,.extremeVertex⟩ i d (xs++ys) (u+1) =
      cand ⟨bc,.extremeVertex⟩ i d xs (u+1)
```

```lean
theorem S2 (bc : BreakConfirmRule) (pens : List (Pen P)) (k start : Nat) :
    confirmed (segmentTrace ⟨bc,.extremeVertex⟩ (pens.take k) start) <+:
      confirmed (segmentTrace ⟨bc,.extremeVertex⟩ pens start)
```

[顶点锁定引理](NEW4/ChanExplore/Extreme.lean) 比「下一个极值候选已经确认」更早生效：**刚到达**较晚极值笔 v 的终点，只要到此为止的块方向交替且相邻共端，较早位置 u 的候选值就不再因追加任何 ys 而变化。u、v 是零基末笔下标；候选块长分别为 u+1、v+1，奇数块长的不同位置至少相差二。它既锁住 some，也锁住 none。证明不要求较早候选本身已经通过资格检查。

- **thirdPenBreaksFirst**：若较早分界后的首笔方向不对，入口永远失败；否则，共端和交替把其起点价格等同于前一根同向笔的终点。新极值严格越过该价格。`observeBreak` 先查越界，后查确认，所以先前已确认的不变，尚未确认的永远不能再确认。第一、第二种情况走同一道越界检查。
- **anyThreePens**：有缺口仍走同一观察器。无缺口则完全由分界后三笔决定；如果新极值出现在其中第二笔或第三笔，显式越界判据否决；如果更晚才出现，三笔结果早已固定。刚到新极值时若只够两笔，也不能在第三笔补到时翻案。

[原轨迹定理](NEW4/ChanExplore/Position.lean) 对任意笔表成立：证明只在获选的较晚**段内**取链和极值条件，它们分别来自 `segmentOfPens` 和极值门。**无需全局共端或价格方向前提**。

原猜想若理解成「任意笔表只需两个 `isExtremeVertex=true` 就严格推进」则**被反例推翻**。`bareGates` 的终点价格为 `[2,1,9,1,5]`，首方向向上；第 3、5 笔的两个门均为真，末价却从 9 降到 5。第 3 笔自身向下，后面的极值门只和之前向上的笔比较。[内核反例 two_gates_alone](NEW4/ChanTest/StabilityWitnesses.lean)。这不是两个合格闭段，因此不推翻 S2。

## S3｜精确条件是可达赢家被抢位：修正后的充要条件已证

```lean
theorem S3 (cfg : SegRuleConfig) (pens : List (Pen P)) (k : Nat) :
    (¬ confirmed (segmentTrace cfg (pens.take k) 0) <+: confirmed (segmentTrace cfg pens 0)) ↔
      racesAlong cfg 0 (pens.take k) pens (pens.take k).length
```

[定义和证明](NEW4/ChanExplore/Race.lean)。对给定旧前缀与新输入，`racesAlong` 只沿**旧轨迹**的闭段依次检查：设本段起点 i、旧赢家长 m；在新输入的同一起点，是否存在奇数长 n（3 ≤ n < m），通过顶点门、`segmentBreak` 和 `segmentOfPens`？若某一步有这样的 n，返回真。在共同起点上的后续枚举不需要事先知道新轨迹，也不比较新旧轨迹是否相同。若更早的一步已分歧，它本身已是见证。

为什么是时间竞争：m 在旧时刻已确认，且固定块的确认会持续；n 若当时已有资格，就不可能让 m 当选，因此它只能在旧前缀之后确认。这既说明必要性，也说明新出现的靠前候选为何足以改写。定理适用于全部 cfg 和任意笔表，主线是其特例。

**两个反例界定原猜想：**

1. 「存在任意一对位置与确认时刻逆序就会改写」**不充分**。`shadow = [3,7,5,6,5,8,4,6,4,8,2,6,2,8,6,8,3,6,1]`。从 0 起，位置 13 在时刻 16 确认，位置 9 到 18 才确认，两者都是可构造的 N；位置 5 已在时刻 10 确认并胜出。三个候选真实，一处改写也没有，已对全部前缀用内核核定。M、T、E 最终同为 `[(0,5,N),(5,5,N),(10,3,N),(13,5,O)]`。
2. 「较早候选必是第二种情况」**不成立**。`short = [4,5,4,6,1,4,3,5,2,5,1,5,0]`。位置 7 在时刻 10 确认 N，位置 3 在时刻 12 确认 N。前十笔 M 取 7，补两笔后改取 3。较早候选的首反向笔止于 1，第十笔止于 1，只是触及；第十二笔止于 0，才是严格突破。此前的 15 笔第二种情况反例仍成立，但不是唯一机制。

```lean
theorem first_first : clockAt short 3 = some (12,.noGap) ∧
    clockAt short 7 = some (10,.noGap) ∧ loyal short (pens short) = true
```

```lean
theorem shadowed : clockAt shadow 5 = some (10,.noGap) ∧ clockAt shadow 9 = some (18,.noGap) ∧
    clockAt shadow 13 = some (16,.noGap) ∧
    ([5,9,13].all fun n => (eligible .main 0 n (pens shadow)).isSome) = true ∧
    anyRewrite shadow = false
```

## S4｜三种口径：真实 Pen ℤ 的抽样与最短见证

**状态：已计算；具体见证已证。** [抽样程序](NEW4/ChanTest/StabilityEval.lean) 的测量入口是 `def assess (st : Stats) (x : List Int) : Stats`；每个笔数 4,000 条，共 44,000 条，按有放回抽样的条数计，不当作不同折线的计数。价格为 0…8，首笔向上，严格交替。初始种子 12192026，Park–Miller 更新 `s ← 48271*s mod 2147483647`，先以 `s mod 8` 选起价，再对下一严格可达价格的个数取模。种子跨样本、跨长度连续使用。不同折线并非等概率。全部经旧任务的 `pens` 构造真实原生笔，`loyal` 核对方向、价格、包络及交替共端，失败数 0。

「M 改写」指有至少一个前缀的闭段序列不是最终闭段序列的前缀，每条输入最多记一次。后三列比较最终**完整轨迹，含开放末段**；另行过滤开放段，本批三列得到相同计数。[原始输出](sample.log)。

| 笔数 | 条数 | M 改写 | T ≠ M | E ≠ M | T ≠ E |
|---:|---:|---:|---:|---:|---:|
| 6 | 4000 | 0 | 0 | 0 | 0 |
| 7 | 4000 | 0 | 0 | 0 | 0 |
| 8 | 4000 | 0 | 0 | 44 | 44 |
| 9 | 4000 | 0 | 0 | 35 | 35 |
| 10 | 4000 | 0 | 0 | 137 | 137 |
| 11 | 4000 | 0 | 0 | 136 | 136 |
| 12 | 4000 | 0 | 0 | 268 | 268 |
| 13 | 4000 | 1 | 1 | 306 | 307 |
| 14 | 4000 | 3 | 3 | 468 | 471 |
| 15 | 4000 | 5 | 5 | 449 | 454 |
| 16 | 4000 | 10 | 10 | 634 | 643 |
| **合计** | **44,000** | **19** | **19** | **2,477** | **2,495** |

S3 的候选条件与实际改写、E 的两个确认臂的前缀违规、两种 T 实现的最终输出，这四项各为 0 不一致或 0 违规。

**四类差异只需两条严格折线见证**（另外列出样本内的最短者）：

| 见证与用途 | M | T | E |
|---|---|---|---|
| 12 笔 short：M 改写；T ≠ M | (0,3,N) (3,9,O) | (0,7,N) (7,5,O) | (0,3,N) (3,9,O) |
| 8 笔 `[6,8,4,6,0,8,2,5,0]`：E ≠ M；T ≠ E | (0,5,N) (5,3,O) | (0,5,N) (5,3,O) | (0,5,O) |
| 随机样本内最短改写、T ≠ M：13 笔 `[5,6,2,7,1,5,1,7,4,6,2,5,0,3]` | (0,3,N) (3,9,O) | (0,7,N) (7,5,O) | (0,3,N) (3,9,O) |

13 笔样本的第 10、11 笔前缀均只确认 (0,7,N)。8 笔见证的末候选顶点与第一笔顶点同价 8，E 要求**严格**创极值，因而只留下开放段。严格折线上 8 笔以前，能被确认的候选只有长 3；其旧侧只有第 2 笔这一个特征，`leftTip` 门已要求末顶点严格越过第一笔同向终点，E 不会额外拒绝。12 笔的最短性依据见 S5；若 T 与 M 不同，在同一局部起点必然存在逆序候选，同一搜索下界适用。

```lean
theorem short_views : views (pens short) =
    ([(0,3,"N"),(3,9,"O")],[(0,7,"N"),(7,5,"O")],[(0,3,"N"),(3,9,"O")]) ∧
    fmt (closed .main ((pens short).take 10)) = [(0,7,"N")] ∧ anyRewrite short = true
```

```lean
theorem diff8_views : views (pens diff8) =
    ([(0,5,"N"),(5,3,"O")],[(0,5,"N"),(5,3,"O")],[(0,5,"O")])
```

## S5｜最短长度取决于是否要求相邻笔共端

**裸 `List (Pen ℤ)`：恰为 9 笔，Lean 已证上下界。** 全局下界适用于任意 cfg、任意线序 P：旧赢家之前必须至少还能放一个合法奇数位置，故旧赢家长至少 5；旧输入还需至少三笔确认，再延长至少一笔才可能改写，即 5+3+1=9。

```lean
theorem S5_lower (cfg : SegRuleConfig) (pens : List (Pen P)) (k : Nat)
    (h : ¬ confirmed (segmentTrace cfg (pens.take k) 0) <+: confirmed (segmentTrace cfg pens 0)) :
    9 ≤ pens.length
```

```lean
theorem S5_bare_min :
    IsLeast {n : Nat | ∃ ps : List (Pen Int), ps.length = n ∧
      ∃ k, ¬ closed .main (ps.take k) <+: closed .main ps} 9
```

见证 `loose = pens [0,5,1,10,3,7] ++ pens [12,5,8,4] ++ pens [10,2]`。每一项是真实 Pen，但组与组之间不共端，不能把它写成一条连续价格链。第 8 笔 M 确认 (0,5,N)；第 9 笔 M 为 `[(0,3,N)]`，T 为 `[(0,5,N),(5,3,O)]`，E 为 `[(0,3,N)]`。不要拿这个 9 代替交替折线的答案。

**真实、共端、价格严格按方向交替的折线：最短为 12 笔。** 上界是上节 short，已由 Lean 内核证明。11 笔及以下的排除证据是有限符号穷举，**不是同强度的 Lean 下界定理**。

```lean
theorem S5_line_witness : (pens short).length = 12 ∧ loyal short (pens short) = true ∧
    ¬ closed .main ((pens short).take 10) <+: closed .main (pens short)
```

[符号枚举器](NEW4/ChanTest/ShortSearch.py) 检查发生分歧的局部起点。若分歧在更后的段，删掉此前公共闭段即可；`firstPen` 的偏移不影响准入。严格折线在起笔向下时反号化成向上。长度 L 的 L+1 个价格最多有 L+1 个不同秩；所有有关判据只用比较、等号及 min/max，保留相等关系后可无损压缩到 **0…L**。对每个 n<m、旧时刻 k<L，求是否同时满足：m 在 k 已确认、n 在 k 尚未确认、n 在 L 已确认。这里刻意**不过滤遮蔽**：搜索是必要条件的超集，UNSAT 足以排除改写，SAT 则须回 Lean 看谁实际获胜。

符号版按原方向在包含时递归合并区间，保留两个分型锁存、越界先撤回、三笔入口和构段判定。各长度的 (n,m,k) 数与结果为：6/7/8 笔各 0 组；9 笔 1 组、10 笔 2 组、11 笔 5 组，**全部 UNSAT**；12 笔 8 组，**SAT**，给出 short（k=10 或 11）。少于 6 笔不可能有闭段。[Z3 5.1.0 输出](solver.log)。[Lean 与符号谓词的对拍](cross.log)：1,344 条严格交替折线（两种起始方向），3,072 个候选中 288 真，0 差异。

独立的[真实 Lean 小网格穷举](enum.log)：在 0…3 四个价位上逐一生成 1…12 笔、首笔向上的所有严格交替折线，共 **81,848** 条，逐条检查全部前缀，改写数 **0**。12 笔单档 45,425 条仍没有见证；只穷举这个窄网格会错过更丰富价位上的最短反例。

## 构建、逐定理公理与来源

工作树从同级 `fm33-pre-closed-form/NEW4` 复制。开工磁盘可用 15 GiB；工作目录约 58 MiB。Lean v4.36.0 的[默认 lake build](build.log) 成功（3,662 个调度作业，含已有结果及缓存复用）；未更新依赖、未重建 Mathlib。新增 **39 条**定理全部执行 `#print axioms`，逐条结果只含 `propext`、`Classical.choice`、`Quot.sound` 的子集：[公理输出](AXIOMS.log)、[全部 Lean 声明](STATEMENTS.md)。所有证明与见证均无 `sorry`、自定义 `axiom` 或 `native_decide`。

对 `../2296-new4/NEW4/Chan/Defs` 原件和本工作树的同目录，一次分别生成 27 项「相对路径＋SHA-256」清单，两份逐字节一致，也与上次已交付的原件清单一致：[原件](Defs.original.sha256)、[副本](Defs.copy.sha256)。以下为新增源文件的 `shasum -a 256`；报告、包装脚本和证据文件的校验见 [DELIVERY.sha256](DELIVERY.sha256)。

```
0552ab7a829f7cd3f372f864b37e55aeb1450f05bfa8bf48e039ab28a9bc9e13  NEW4/ChanExplore/ByTime.lean
684051a0f785cb4be4b18b0ec86ecd75ff5f857394609640946198bf950db505  NEW4/ChanExplore/ClockSpec.lean
6f57851a44e16fd8707c4d34e139a4274a54fe075e2d986e0c224d6da87783cc  NEW4/ChanExplore/Extreme.lean
95ab0485150d49adfe9043e09b66a13c143fe4a98aa67d1fe2c7747fe90b8274  NEW4/ChanExplore/Position.lean
63167b889b749e4cecd623e0d9a515fa527385a270e5ce1e1c1f5a85efcea8d7  NEW4/ChanExplore/Race.lean
9ed1897f30fbd8b89a036a62edfcf1440cf089aafc7fbde780ff24a491d40f96  NEW4/ChanExplore/Minimum.lean
49a88f2a3ef8ebafb5fef4f5497b0d7b4bfe48a481d6bc481f49d3f8c522b95d  NEW4/ChanTest/StabilityEval.lean
31423e48329c96638fede5a9b09ae234e4293b22823b515f775ef410ea50885b  NEW4/ChanTest/StabilityWitnesses.lean
2c0bd9ebc33acff4e8cef68025c20f09403c0c21855919713f90d71e8b9d7360  NEW4/ChanTest/ShortSearch.py
```

从本目录复现：

```sh
./run lake build
./run lake env lean --run ChanTest/StabilityEval.lean 4000
./run lake env lean --run ChanTest/StabilityEval.lean enum
./run lake env lean --run ChanTest/StabilityEval.lean cross >cross.txt
python3 -B NEW4/ChanTest/ShortSearch.py cross.txt
python3 -B NEW4/ChanTest/ShortSearch.py
shasum -a 256 -c Sources.sha256
cmp Defs.original.sha256 Defs.copy.sha256
```
