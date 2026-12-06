# 票 #2474 取笔到线段的桥：非作者独审

| 项 | 结果 | 要点 |
| :--- | :--- | :--- |
| R1 | 支持 | 两模块从空产物编成；163 个定理常量的传递公理均在三项白名单内。 |
| R2 | 支持 | 任意宇宙、线性序、规则、破平与合并列；两个 FM33 谓词与第六步同名同物。 |
| R3 | 支持 | 任意布尔边指参数化保链；不截断限于合法分型链。 |
| R4 | 支持 | 241,140 次运行，共端与几何各零失败；7,811 次至少两笔，100 组内核对拍。 |
| R5 | 支持 | 任意自然数起点；手造笔表仍须共端、双向几何，燃料另有下界。 |
| R6 | 支持但须加限定 | 取笔是真实主干；线段是第六步补丁模型。已用同一组 K 线核出两入口分别输出 1、3 段。 |
| R7 | 支持 | 追加把顶 4 替换为顶 5；手造合法 Pen 的上行极值可从 10 到 2。 |
| R8 | 支持但须加限定 | Core 在固定基线可单放；同文件套第六步补丁后有一条越界证明不能原样编过。 |
| R9 | 支持但须加限定 | S1、S3 支持；S2 按真实入口原句不支持；S4 只适用于纯取笔桥。 |

**审计对象：** [作者报告](../fm33-pre-2474-bridge/REPORT.md)、[纯取笔桥](../fm33-pre-2474-bridge/research/ChanExplore/PenBridgeCore.lean)、[线段包装器](../fm33-pre-2474-bridge/research/ChanExplore/PenBridgeSegLand.lean)。本文的 Lean 相对路径从作者的 `research/` 起算；`scripts/`、`logs/` 指本独审目录。此前的缺口见[第六步独审 R3](../fm33-pre-2474-audit6/AUDIT.md)。

## R1 清编、来源与证明卫生

**支持。** 固定主干提交 `56f70b38e3fe81603b9c17deff0d778587386483`。审计目录中从空 `build/lib` 开始，仅复制作者源码、不复制任何构建物，用 Lean 4.36.0 依本地导入顺序编译 44 个项目模块；每次显式传入 `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`。Mathlib 和包依赖只读现成 olean。两个新增模块均成功。命令和完整输出见 `scripts/build.py`、`scripts/env.sh`、`logs/build.log`。

`scripts/Scan.lean` 遍历当前环境，以登记的**归属模块**而非命名空间或文本中的 theorem 筛选全部 `thmInfo`，逐个运行 `Lean.collectAxioms`，对非白名单项立即报错。Core 86、SegLand 77，共 163；两组均含私有辅助证明和自动生成的定理。例如 Core 登记了名为 `Chan.Defs.Base.connectPivots.eq_2` 的生成常量，只扫 `ChanExplore` 名前缀会漏掉。没有依赖超出 `propext`、`Classical.choice`、`Quot.sound` 的定理。逐名结果：`logs/axioms.log`。

`scripts/identity.py` 从 Git 对象读基线文件，与作者副本按字节比较。作者复制范围内 67 个主干文件全部相同，含 `statement-lock.json` 和包配置；作者未复制的 `sources/`、`verification/` 不计入分母。其余 33 个参考模块逐字节等于第六步来源，剩下的正是本次两份受审文件。两新文件全文（含注释）按词界扫描 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern`、`partial`、`opaque`，均为零。清单见 `logs/identity.log`。Core 唯一直接导入是 `public import Chan.Defs.Base.Instance`，先编成其九个主干依赖再编 Core，当时没有任何研究 olean 可用。

## R2 定理确实量化主干取笔对象

**支持。** 独立用 `#check @常量` 打开全名与宇宙，并用环境查询常量归属（`scripts/Types.lean`、`logs/types.log`）。`parsePens`、`penPivots`、`connectPivots`、`PenRule`、`PenTiePolicy`、`ValidPenPair` 都属主干模块 `Chan.Defs.Base.Pen`；`klineNormalize` 属 `Chan.Defs.Base.Kline`，`segmentBase` 属 `Chan.Defs.Base.Instance`。八个名字在环境中的全名均以 `Chan.Defs.Base.` 开头。下列七条陈述并不都直接写入八个常量：取笔由 `Pen.lean:279 至 283` 对分型列调用主干 `connectPivots`，原始 K 线特例用主干 `klineNormalize` 代入，现行 `segmentBase` 只在 Core 越界定理等地方直接出现。R6 的 `patchedSegmentBase` 是另一个常量。

下列为两文件的陈述原文，省去赋值与证明体。共同的节变量是 `universe u`、`variable {P : Type u} [LinearOrder P]`。默认 `.preferEarlier` 是可覆盖的实参，非约束。未要求额外的 `Decidable`、`Nonempty`、长度下界、输入无包含或价位互异。比较与 `decide (ValidPenPair …)` 的判定实例由线性序和既有类型提供。并非任意无序价格类型。结论内部的 `p ∈ …`、`p.dir ≠ d'` 是限定所检查的笔，不是对输入的前置条件。

`ChanExplore/PenBridgeCore.lean:111`

```lean
theorem parsePens_isChain_links (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    (parsePens r bars tie).IsChain (fun p q => p.stop.pivot = q.start.pivot)
```

`ChanExplore/PenBridgeCore.lean:120`

```lean
theorem parsePens_isChain_dir_links (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    (parsePens r bars tie).IsChain (fun p q => p.dir ≠ q.dir ∧ p.stop.pivot = q.start.pivot)
```

`ChanExplore/PenBridgeSegLand.lean:39`

```lean
theorem parsePens_isChain_fm33_links (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    (parsePens r bars tie).IsChain FM33.links
```

`ChanExplore/PenBridgeCore.lean:473`

```lean
theorem penPivots_isChain_validPenPair (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    (penPivots r bars tie).IsChain (ValidPenPair r bars)
```

`ChanExplore/PenBridgeCore.lean:550`

```lean
theorem parsePens_advances (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    ∀ p ∈ parsePens r bars tie, advances p.dir p.start.pivot.extreme p.stop.pivot.extreme = true
```

`ChanExplore/PenBridgeCore.lean:591`

```lean
theorem parsePens_bidirectional_fits (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    ∀ (d' : Dir), ∀ p ∈ parsePens r bars tie, p.dir ≠ d' →
      (if d' = .up then p.range.hi else p.range.lo) = p.start.pivot.extreme ∧
      (if d' = .up then p.range.lo else p.range.hi) = p.stop.pivot.extreme
```

`ChanExplore/PenBridgeSegLand.lean:60`

```lean
theorem parsePens_fm33_geometry (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    ∀ d', FM33.geometry d' (parsePens r bars tie)
```

`Closed.lean:6 至 14、31 至 34` 的 `FM33.links` 就是相邻笔前止分型等于后起分型（不是只比价）；`FM33.geometry d ps` 要求每一反向笔 `fits d p`：近端等于起点极值、远端等于终点极值。包装器直接返回这些既有常量，不是同义新定义。第六步 `SegLand.lean:688、1577` 及 `SegLandBase.lean:1455` 使用它们，两个源文件已逐字节对齐。确定性 `SegLandBase.lean:1258` 本来就不使用这两个前提。

## R3 每条新边由建栈或修补的同一判据检查

**支持。** 主干算法在 `Chan/Defs/Base/Pen.lean:145 至 260`；证明在 `ChanExplore/PenBridgeCore.lean:133 至 494`。这里的量词不是「固定一次运行，其输出满足所有关系」。它是「把同一布尔函数 `edge` 同时传给算法并用于链判据，输入链满足它，输出仍满足它」。无需传递性、对称性或黑箱删点原则。栈不变量逐簇、逐成员检查 `(m.1 :: m.2).reverse.IsChain (fun a b => edge a b = true)`；并非直接把栈内各簇首元素连起来。

| 主干步骤 | 可能改变的连接与检查者 |
| :--- | :--- |
| `linkPivot`，172 至 178 | 无前驱时给单点；有前驱时只从 `filter (edge m x)` 后的成员中取一个，沿该成员自带的合法前缀加边 `m → x`。 |
| `rewindPivots`，183 至 194 | 打败当前同性极值才试 `linkPivot edge rest.head? x`。删去中间帧时不继承跨帧边；若失败，跳过一对帧向更早的前驱重试；成功才用新成员的前缀，否则返回 `none`。 |
| `stepPivots`，199 至 213 | 空栈起单点；等值替身也要连到前簇，成功才加入 `laterRev`；同性择优走回溯，异性先试连到当前簇。失败回退原栈。折叠从空栈起，最终取栈头首成员自带的链。 |
| `penRepair`，217 至 247 | 头扩展要求无前邻，查新前端到替身及替身到旧后邻；尾扩展要求无后邻，查旧前邻到替身及替身到新后端。中间用 `x` 替 `a` 时同时查 `prior.all (edge · x)` 和 `next.all (edge x ·)`；细分 `a → b` 时逐一查 `a → x`、`x → y`、`y → b`。递归修后缀把 `some a` 传作前邻；归纳结论同时保后缀内部和前邻到新表头，才可把 `a` 接回。 |
| `saturatePivots`，254 至 260 | 燃料为零或不能修补就返回已有链；能修补，沿上一步的两项结论对剩余燃料归纳。链合法性不要求燃料足以达到饱和，不等于证明完整 `ValidPenDecomp`。 |

实际调用以 `edge a b := decide (ValidPenPair r bars a b)` 特化，布尔真还原为命题。主干关系原文（`Pen.lean:43 至 52`）：

```lean
abbrev ValidPenPair (r : PenRule) (bars : List (MergedBar P)) (a b : LocalFractal P) : Prop :=
  a.kind ≠ b.kind ∧ a.first + 3 ≤ b.first ∧
  a.center + r.minMergedSpan ≤ b.center ∧
  a.extremeAt + 1 + r.minRawSpan ≤ b.extremeAt ∧
  (if a.kind = .bottom then a.middle.range.strictUp b.middle.range
   else b.middle.range.strictUp a.middle.range) ∧
  (r.requireDisjointFractal = true →
    (if a.kind = .bottom then a.range.strictUp b.range else b.range.strictUp a.range)) ∧
  ((bars.drop a.center).take (b.center - a.center + 1)).all (fun k =>
    min a.extreme b.extreme ≤ k.range.lo && k.range.hi ≤ max a.extreme b.extreme) = true
```

严格推进用第 1 项异性和第 5 项中根区间严格上移：底的中根低价严格小于顶的中根低价，后者不高于顶的中根高价（`Bar.ordered`）。所以底到顶严格上行，顶到底严格下行。证明实际仅用 `strictUp` 的低端不等式。第 3、4、6、7 项不用于此推导。再展开 `Pen.range = [min 两端, max 两端]`，按反向观察方向选择近端与远端，直接得到两式，不借用第 7 项的中间 K 线包络。

不截断另用第 1、2 项，恰好通过 `connectPivots` 每一步的异性和不共根检查。归纳每接一个后续分型就产一笔，尾链继续满足同一关系。任意手交的分型列仍可能在第一条坏边处截断（`Pen.lean:264 至 270`）；由 `penPivots` 供给时才无需调用者提供链证书。分型数为 0、1 时自然数减一都给 0。原文：

`ChanExplore/PenBridgeCore.lean:530`

```lean
theorem connectPivots_advances_and_length (r : PenRule) (bars : List (MergedBar P))
    (a : RetainedFractal P) (xs : List (LocalFractal P))
    (h : (a.pivot :: xs).IsChain (ValidPenPair r bars)) :
    (∀ p ∈ connectPivots a xs, advances p.dir p.start.pivot.extreme p.stop.pivot.extreme = true) ∧
    (connectPivots a xs).length = xs.length
```

`ChanExplore/PenBridgeCore.lean:562`

```lean
theorem parsePens_length_eq (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    (parsePens r bars tie).length = (penPivots r bars tie).length - 1
```

## R4 独立实现搜反例

**支持。** 独立编写 `scripts/search.py`，从主干 Kline、Fractal、Pen 定义重写包含处理（含等价取早的原始极值下标）、分型扫描、七项边判据、等值簇建栈与回溯、四种修补及有限燃料迭代、遇坏边截断的连笔。簇按时间正序存储完整前缀，修补以数组切片实现，并非调用作者枚举。对结果分别检查相邻分型对象相等及两个观察方向下反向笔的近远端等式。一个分型记录含中心位置，在同一根表内唯一确定其三根和分型。共端检查没有只比端点价格。

每条输入跑五个规则值：旧、新、六根、`disjointFractalPenRule newPenRule`、`disjointFractalPenRule oldPenRule`，各跑取早、取晚。每组分别用向上初向规范化、向下初向规范化、直接用带原下标的 `MergedBar.singleton` 列。直接模式不经过包含处理，不把同一运行重复算作两个初向。合计每条输入 30 次。

| 输入构造 | 条数 | 运行数 | 至少两笔 | 共端失败 | 几何失败 |
| :--- | ---: | ---: | ---: | ---: | ---: |
| 点价 {0,1,2}，长度 8，穷举 | 6,561 | 196,830 | 0 | 0 | 0 |
| 区间 [0,2]、[1,1]、[2,3]，长度 6，穷举 | 729 | 21,870 | 0 | 0 | 0 |
| 从 {0,1,2} 取五个折线顶点，穷举；按五步插值并加首尾翼，23 根，价格 −1 至 11 | 243 | 7,290 | 1,880 | 0 | 0 |
| 整数区间，低点 −4 至 7，宽 0 至 4，长 12 至 36，固定种子 247413 抽样 | 500 | 15,000 | 5,901 | 0 | 0 |
| 改写、等高双顶、往返和首对包含的定向输入，长 7 至 16 | 5 | 150 | 30 | 0 | 0 |
| 合计（按构造计） | 8,038 | 241,140 | 7,811 | 0 | 0 |

31,440 次非空，合计 43,357 笔。短区间穷举全部空，不能用它单独支持几何；折线与较长区间补足了相邻两笔乃至多笔。逐模式分母见 `logs/search.log`。为检出独立模型与 Lean 的转录偏差，取按模式、规则、破平分层的多笔样本和定向边界，共 100 组。以主干 `parsePens` 作对手，`scripts/samples.py` 生成 `scripts/Samples.lean`，对每组的整笔列逐项用 `decide +kernel` 核两端分型首下标、极值、原始极值下标的六元组，全部相等（`logs/samples.log`）。这是有限反例搜索；任意输入上的结论由 R2、R3 的一般证明给出。

## R5 等于表长也返回空；界证书可以去掉

**支持。** 对 `pens.length ≤ start`，`pens.drop start = []`。现行主干的 trace、parse 及实际基底分别得到空段表、空交替列、包裹空交替列的基底值；第六步补丁的任意 cfg 也如此，工作行及其投影均为空。这里包括等号；严格大于只是推论。`default_start_le` 是自然数事实，不能拿它代替任意起点的证明。

原一般定理若要求 `start ≤ pens.length`，界内用原定理，界外以空表消去全称量词、证明空链或空前缀。延拓时只需旧侧为空，新侧即使非空也成立。工作行级的 `segLand_stable_append`（`SegLand.lean:688`）和燃料确定性原来就没有起点上界；剩余表长对燃料的下界仍在。以下是源码陈述，省略证明体；隐含价格参数同 R2。

`ChanExplore/PenBridgeCore.lean:610`

```lean
theorem segmentTrace_eq_nil_of_le (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat)
    (hle : pens.length ≤ start) :
    segmentTrace cfg pens start = []
```

`ChanExplore/PenBridgeCore.lean:618`

```lean
theorem parseSegments_eq_nil_of_le (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat)
    (hle : pens.length ≤ start) :
    parseSegments cfg pens start = ⟨[], .nil⟩
```

`ChanExplore/PenBridgeCore.lean:626`

```lean
theorem segmentBase_eq_nil_of_le (policy : InitIncludePolicy) (r : PenRule) (start : Nat)
    (cfg : SegRuleConfig) (xs : List (Bar P))
    (hle : (parsePens r (klineNormalize policy xs)).length ≤ start) :
    (segmentBase policy r start cfg).build xs = ⟨⟨[], .nil⟩⟩
```

`ChanExplore/PenBridgeCore.lean:634`

```lean
theorem default_start_le (pens : List (Pen P)) : 0 ≤ pens.length
```

`ChanExplore/PenBridgeSegLand.lean:106`

```lean
theorem patched_walkMain_nil (orig : List (Pen P)) (pos : Nat → Nat) (fuel : Nat) :
    FM33.SegLand.Patched.segmentTrace.walkMain orig pos [] fuel = []
```

`ChanExplore/PenBridgeSegLand.lean:114`

```lean
theorem patched_segmentTrace_eq_nil_of_le (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat)
    (hle : pens.length ≤ start) :
    FM33.SegLand.Patched.segmentTrace cfg pens start = []
```

`ChanExplore/PenBridgeSegLand.lean:124`

```lean
theorem patched_segmentTrace_main_eq_nil_of_gt (pens : List (Pen P)) (start : Nat)
    (hgt : pens.length < start) :
    FM33.SegLand.Patched.segmentTrace .main pens start = []
```

`ChanExplore/PenBridgeSegLand.lean:130`

```lean
theorem patched_parseSegments_eq_nil_of_le (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat)
    (hle : pens.length ≤ start) :
    FM33.SegLand.Patched.parseSegments cfg pens start = ⟨[], .nil⟩
```

`ChanExplore/PenBridgeSegLand.lean:138`

```lean
theorem traceSegLand_eq_nil_of_le (pens : List (Pen P)) (start : Nat)
    (hle : pens.length ≤ start) :
    traceSegLand pens start = []
```

`ChanExplore/PenBridgeSegLand.lean:145`

```lean
theorem runSegLand_eq_nil_of_le (pens : List (Pen P)) (start : Nat)
    (hle : pens.length ≤ start) :
    runSegLand pens start = []
```

`ChanExplore/PenBridgeSegLand.lean:153`

```lean
theorem segLand_rawValidAll_any_start (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain FM33.links) (hg : ∀ d', FM33.geometry d' pens) :
    RawValidAll pens (runSegLand pens start)
```

`ChanExplore/PenBridgeSegLand.lean:164`

```lean
theorem segLand_wellformed_any_start (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain FM33.links) (hg : ∀ d', FM33.geometry d' pens) :
    let rs := traceSegLand pens start
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      start ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧
      (r.endVertex - r.seg.firstPen) % 2 = 1 ∧ r.endVertex ≤ pens.length) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen ∧ r₁.seg.a.dir ≠ r₂.seg.a.dir) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = start) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome)
```

`ChanExplore/PenBridgeSegLand.lean:179`

```lean
theorem patched_main_segment_fields_any_start (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain FM33.links) (hg : ∀ d', FM33.geometry d' pens) :
    ∀ s ∈ FM33.SegLand.Patched.segmentTrace .main pens start,
      let slice := rawSlice pens s.firstPen (s.firstPen + 3 + s.more.length)
      s.a :: s.b :: s.c :: s.more = slice ∧
      s.firstPen + 3 + s.more.length ≤ pens.length ∧
      s.penSpan.first = s.firstPen ∧
      s.penSpan.last = s.firstPen + 2 + s.more.length ∧
      overlapsList s.a.range [s.b.range, s.c.range] ∧
      s.more.length % 2 = 0 ∧
      slice.IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ∧
      advances s.a.dir s.a.start.pivot.extreme ((s.c :: s.more).getLast (by simp)).stop.pivot.extreme = true
```

`ChanExplore/PenBridgeSegLand.lean:198`

```lean
theorem patched_main_toSeg_extrema_any_start (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain FM33.links) (hg : ∀ d', FM33.geometry d' pens) :
    ∀ s ∈ FM33.SegLand.Patched.segmentTrace .main pens start,
      let slice := rawSlice pens s.firstPen (s.firstPen + 3 + s.more.length)
      FM33.ComboHull.hullOfPens slice = some (s.toSeg.range, s.toSeg.source) ∧
      (∀ p ∈ slice, s.toSeg.range.lo ≤ p.range.lo) ∧
      (∃ p ∈ slice, p.range.lo = s.toSeg.range.lo) ∧
      (∀ p ∈ slice, p.range.hi ≤ s.toSeg.range.hi) ∧
      (∃ p ∈ slice, p.range.hi = s.toSeg.range.hi)
```

`ChanExplore/PenBridgeSegLand.lean:214`

```lean
theorem patched_main_wellformed_any_start (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain FM33.links) (hg : ∀ d', FM33.geometry d' pens) :
    let ss := FM33.SegLand.Patched.segmentTrace .main pens start
    (∀ s ∈ ss.head?, s.firstPen = start) ∧
    ss.IsChain (fun s₁ s₂ => s₁.firstPen + 3 + s₁.more.length = s₂.firstPen ∧ s₁.a.dir ≠ s₂.a.dir) ∧
    (∀ s ∈ ss, s.firstPen + 3 + s.more.length ≤ pens.length) ∧
    (∀ s ∈ ss.dropLast, s.endedBy.isSome = true)
```

`ChanExplore/PenBridgeSegLand.lean:228`

```lean
theorem patched_main_confirmed_stable_any_start (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain FM33.links)
    (hg : ∀ d', FM33.geometry d' (pens ++ extra)) :
    ((FM33.SegLand.Patched.segmentTrace .main pens start).filter fun s => s.endedBy.isSome) <+:
      ((FM33.SegLand.Patched.segmentTrace .main (pens ++ extra) start).filter fun s => s.endedBy.isSome)
```

## R6 五条管线定理的对象和前提

**支持但须加限定。** **五条陈述都已编成；将它们署在固定基线的真实 `segmentBase` 名下不成立。** 主干 `Instance.lean:54 至 57` 和 `PenBridgeSegLand.lean:241 至 244` 输入、规范化、取笔（默认取早）、起点及包裹方式一致，进入线段层时前者调用 `Chan.Defs.Base.parseSegments`，后者调用 `FM33.SegLand.Patched.parseSegments`。作者报告 E.2 的主干拼法是迁移草稿，不是这五条定理在环境里的类型。以下逐条说明，随后附原文。

1. **原始切片与极值。** 给定任意 `policy,r,xs,start,tie`，自动取得共端与双向几何。第一项是 `runSegLand` 的每一行（包括开放末行）对应的原切片均合法；另两项是补丁 trace 的段字段和包络。最小值、最大值不只界住各笔，还各由切片内某笔取得；`hullOfPens` 也保存来源跨度。不是在现行主干 trace 上量化。
2. **良构与 M4。** 结论比较补丁基底的 `.seq.items` 与同一补丁 trace 的 `ss.map Segment.toSeg`，不是比较工作行或仅比较包络。这是固定基线 `Seg` 的**全记录相等**，即方向、区间、来源（`Chan/Defs/Alt/Basic.lean:39 至 43`）。只用 `.preferEarlier`，这里没有 `tie` 参数；与真实 `segmentBase` 的选项一致。证明先用段良构得到补丁 trace 的方向本已交替，再由首段方向起调用 `alternateRanges_exact`，故方向不被改写。
3. **确定性。** 只针对补丁 `walkMain`。任意起点，但燃料有显式下界 `fuel ≥ (pens.drop start).length`；不是对任意燃料都相等。该性质原来就不需要合法笔表。它不是物理时间上的「不重绘」。
4. **笔前缀。** 先从一份 K 线列得到一条 `pens`，比较任意 `pens.take k` 与同一条 `pens`。不要求 `k ≤ pens.length`，双方使用同一 `start`；只过滤 `endedBy.isSome` 为真的完整 `Segment` 后比较列表前缀，不承诺开放尾段不动。前缀关系由取 `take` 的构造给定，不是比较两次独立取笔。
5. **K 线追加。** 在同一 `policy,r,tie,start` 下，旧输入为 `xs`，新输入为 `xs ++ ys`。需另给 `hpref : parsePens r (klineNormalize policy xs) tie <+: parsePens r (klineNormalize policy (xs ++ ys)) tie`。这是整条旧笔表逐笔保留的充分条件，不是仅要求笔数不减、价位前缀相同，亦未证其必要性。结论同样只比较已确认的段。

**身份桥的两端。** 第六步 `SegLandPatchEquiv.lean:595、602` 分别给出 `Patched.segmentTrace .main = Main.segLandTrace` 和 `Patched.parseSegments .main = Main.segLandParseSegments` 的逐输入等式，任意笔表、起点均可。与现行主干直接比较的两条（同文件 262、270）却要求 `cfg ≠ .main`，不能实例化为主配置。补丁到未来主干靠搬入相同定义正文并在那里重编或另证目标等式，不是已有定理另一端指向未来提交。本次在固定基线副本应用原补丁，所得 `Segment.lean` 与第六步整文件逐字节相同（`scripts/patchcheck.sh`、`logs/patchcheck.log` 首两行）；研究命名空间与该补丁九个定义的上次逐项比对只见 `segmentTrace` 局部注释不同（第六步独审 `logs/identity.log`）。这使迁移有明确目标，但没有产生真实入口的五条定理。

**入口可区分，不只是名字不同。** 在作者 `sample79Bars` 上两个基底的 M4 投影相同（`scripts/Entry.lean`、`logs/entry.log`）。取第六步独审 `scripts/Grid.lean` 的 `81_2g`，顶点 [0,3,1,8,5,7,3,6,5,9]、四步插值、两端加翼，统一乘 4 得精确整数点 K 线。都用向上初向、旧笔、取早、起点 0，在固定基线分别调用两个基底：**主干 1 段，补丁模型 3 段**。计数由本审计 `scripts/EntryCompare.lean` 中的 `decide +kernel` 复核，见 `logs/entry-compare.log`。这反驳两入口恒等，不单凭计数推断主干的四项性质各自真假。

**与 #2500 没有矛盾。** `../fm-pre-2500-design-audit/AUDIT.md:136` 及其 `scripts/TraceCounter.lean` 给的是联合副本、任意笔表域内的反例：移动下标 4 笔的起分型，打断相邻共端，trace 两段为下、下，出口强制为下、上。R2 已证这种不共端输入不可能由主干取笔得到；R6 的 M4 又只指固定版本、补丁主配置和默认破平。它既不恢复 #2500 的任意笔表全称式，也不涵盖其后来拟加的 `entry/exit` 字段。

**五条源码陈述**（`logs/types.log` 可查限定名和隐含参数）：

`ChanExplore/PenBridgeSegLand.lean:279`

```lean
theorem pipeline_main_rawValid_and_extrema (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (start : Nat := 0) (tie : PenTiePolicy := .preferEarlier) :
    let pens := parsePens r (klineNormalize policy xs) tie
    RawValidAll pens (runSegLand pens start) ∧
    (∀ s ∈ FM33.SegLand.Patched.segmentTrace .main pens start,
      let slice := rawSlice pens s.firstPen (s.firstPen + 3 + s.more.length)
      s.a :: s.b :: s.c :: s.more = slice ∧
      s.firstPen + 3 + s.more.length ≤ pens.length ∧
      s.penSpan.first = s.firstPen ∧
      s.penSpan.last = s.firstPen + 2 + s.more.length ∧
      overlapsList s.a.range [s.b.range, s.c.range] ∧
      s.more.length % 2 = 0 ∧
      slice.IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ∧
      advances s.a.dir s.a.start.pivot.extreme ((s.c :: s.more).getLast (by simp)).stop.pivot.extreme = true) ∧
    (∀ s ∈ FM33.SegLand.Patched.segmentTrace .main pens start,
      let slice := rawSlice pens s.firstPen (s.firstPen + 3 + s.more.length)
      FM33.ComboHull.hullOfPens slice = some (s.toSeg.range, s.toSeg.source) ∧
      (∀ p ∈ slice, s.toSeg.range.lo ≤ p.range.lo) ∧
      (∃ p ∈ slice, p.range.lo = s.toSeg.range.lo) ∧
      (∀ p ∈ slice, p.range.hi ≤ s.toSeg.range.hi) ∧
      (∃ p ∈ slice, p.range.hi = s.toSeg.range.hi))
```

`ChanExplore/PenBridgeSegLand.lean:310`

```lean
theorem pipeline_main_wellformed_and_m4_exact (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (start : Nat := 0) :
    let pens := parsePens r (klineNormalize policy xs)
    let ss := FM33.SegLand.Patched.segmentTrace .main pens start
    (∀ s ∈ ss.head?, s.firstPen = start) ∧
    ss.IsChain (fun s₁ s₂ => s₁.firstPen + 3 + s₁.more.length = s₂.firstPen ∧ s₁.a.dir ≠ s₂.a.dir) ∧
    (∀ s ∈ ss, s.firstPen + 3 + s.more.length ≤ pens.length) ∧
    (∀ s ∈ ss.dropLast, s.endedBy.isSome = true) ∧
    ((patchedSegmentBase policy r start .main).build xs).seq.items = ss.map Segment.toSeg
```

`ChanExplore/PenBridgeSegLand.lean:336`

```lean
theorem pipeline_main_deterministic (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (start : Nat := 0) (tie : PenTiePolicy := .preferEarlier) :
    let pens := parsePens r (klineNormalize policy xs) tie
    ∀ fuel ≥ (pens.drop start).length,
      FM33.SegLand.Patched.segmentTrace.walkMain pens (start + ·) (pens.drop start) fuel =
        FM33.SegLand.Patched.segmentTrace .main pens start
```

`ChanExplore/PenBridgeSegLand.lean:347`

```lean
theorem pipeline_main_confirmed_stable_pen_prefix (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (k : Nat) (start : Nat := 0) (tie : PenTiePolicy := .preferEarlier) :
    let pens := parsePens r (klineNormalize policy xs) tie
    ((FM33.SegLand.Patched.segmentTrace .main (pens.take k) start).filter fun s => s.endedBy.isSome) <+:
      ((FM33.SegLand.Patched.segmentTrace .main pens start).filter fun s => s.endedBy.isSome)
```

`ChanExplore/PenBridgeSegLand.lean:366`

```lean
theorem pipeline_main_confirmed_stable_kline_of_pen_prefix (policy : InitIncludePolicy)
    (r : PenRule) (xs ys : List (Bar P)) (start : Nat := 0)
    (tie : PenTiePolicy := .preferEarlier)
    (hpref : parsePens r (klineNormalize policy xs) tie <+:
      parsePens r (klineNormalize policy (xs ++ ys)) tie) :
    ((FM33.SegLand.Patched.segmentTrace .main (parsePens r (klineNormalize policy xs) tie) start).filter
        fun s => s.endedBy.isSome) <+:
      ((FM33.SegLand.Patched.segmentTrace .main (parsePens r (klineNormalize policy (xs ++ ys)) tie) start).filter
        fun s => s.endedBy.isSome)
```

## R7 独立复算两个边界见证

**支持。** 重新构造点 K 线，只调用主干取笔，参数为旧笔、包含初向向上、取早。下标从零算。独立 `rfl` 检查整条输出投影，不是仅检查两边长度或调用作者的存在性定理。见 `scripts/Witness.lean`、`logs/witness.log`。

| 输入 | 唯一一笔 | 起点分型（左根，极值原下标） | 终点分型（左根，极值原下标） |
| :--- | :--- | :--- | :--- |
| [1,0,1,2,3,4,3] | 向上，0 到 4 | 底 (0,1) | 顶 (4,5) |
| 同列追加 [5,4] | 向上，0 到 5 | 底 (0,1) | 顶 (6,7) |

新高的顶分型替换了原末笔的终点；原来的底没变。长度均为一但两笔不相等，故旧笔表不是新笔表的前缀。反驳的是「追加原始 K 线重新取笔总能保住整条旧笔表」；这两份输入都不足以形成一段，不能用它声称已确认段实际发生回写。

类型见证由独审脚本用两个三根窗口从零构造：底 [11,10,11]、顶 [1,2,1]，两个左根下标 0、3，异性且不共根，满足 `RetainedFractal`、`Pen.linked`。该对象与作者 `syntheticBackwardPen` 由 `rfl` 相等。按起点种类方向为上，但价格 10 到 2，包络 [2,10]，`advances .up 10 2 = false`。观察方向向下时近端是 2 而非起点 10；假设 `geometry .down` 即得到 `(2 : Int) = 10`。独立内核反证通过。它说明笔类型不自带几何，不是 `parsePens` 反例。

## R8 纯证明模块能单放，线段接线不能随它落地

**支持但须加限定。** **固定基线上，Core 可以单独放进证明层。** 全文件实际为 637 行，含 30 个源码 theorem（含私有）、4 个私有 abbrev。后四个只是 R3 的边、成员、簇、栈的证明谓词；没有新增笔规则、算法分支、交易或线段定义，也没有要给受锁定义模块反向导入的新接口。以原文件内容改放 `Chan/Proofs/PenBridge.lean`，仍保留原 namespace，在独审副本独立编译通过（`scripts/patchcheck.sh`、`logs/patchcheck.log:1`）。这证明文件可放，并非声称这是最少行数或最少定理。作者报告摘要估 250 至 320 行，E.1 又估 480 至 560 行，均非实编精简稿；E.1 所列可选的 `alternateRanges_exact` 实在 `PenBridgeSegLand.lean:246`，并不在这 637 行内。

**锁的边界按模块，不按生成常量的名字。** 固定基线 `verification/auditor/Auditor/EnvGates.lean:31 至 35、257 至 270` 的锁范围只含 `Chan.Defs`、`Chan.Hypotheses`、`Chan.Audit.Literal` 和 `ChanChallenge`，不含 `Chan.Proofs`（取证 `logs/lock-scope.log`）。只新增下游证明模块、受锁模块不反向引用它，不要求更改既有锁项。整个线段补丁则改动受锁的 `Chan.Defs.Base.Segment`；第六步独审 R9 在其自身基线上实测 5 个旧锁值变、增 31 个，这不是对本轮基线重算后的计数。

**一个可复现的移植差异。** 同一固定基线副本，实际套第六步 `segland-main-only.patch.txt`，再编 `Chan.Defs.Base.Segment`、`Chan.Defs.Base.Instance` 均成功。原样编上面同一份 Core 时，`segmentTrace_eq_nil_of_le`（声明 610，报错 612）留下目标：`cfg = SegRuleConfig.main → segmentTrace.walkMain pens (fun x => start + x) [] 0 = []`。旧证明只化简旧 `segmentTrace.walk`；新主臂走 `walkMain`。这是原样迁移的**证明失配**，不是命题反例；研究模块已在 `PenBridgeSegLand.lean:106、114` 证明补丁命名空间的对应空输入事实。复现见 `scripts/patchcheck.sh`，补齐本地依赖路径后的实际编译诊断在 `logs/patch-core.log`。因此，核心取笔桥可先入，若合并线段改动，需要同步适配这个边界证明。

**包装器须等的不是一个 import 名，而是这些对象与定理：**

| 包装层 | 直接或实质依赖 |
| :--- | :--- |
| 共端与几何的 FM33 包装 | Core 的 `parsePens_isChain_links`、`parsePens_advances`；`Closed.lean` 的 `links/geometry/forward_fits`。纯主干分量可用 Core 的内联谓词陈述。 |
| 工作行与原始切片 | `SegLandBase` 依赖 `Step5Variants`、`D3RawValid`、`ClockSpec`；`SegLand` 在其上给 `segLand_rawValidAll`、`segLand_stable_append`；`RawValidAll/rawSlice` 来自 `FM33.Step4`。 |
| 候选行到段记录 | `SegLandMain` 导入 `SegLand` 与 `ComboHull`，用原切片重建段，给字段、极值、良构、稳定定理。 |
| 补丁的 .main | `SegLandPatchEquiv` 导入 `SegLandMain`；由 R6 的身份桥导出字段、极值、良构、稳定和燃料独立性。 |
| 五个最终陈述 | `PenBridgeSegLand` 同时导入 Core 和 `SegLandPatchEquiv`。切片与极值调用任意起点包装；M4 还用 `patchedSegmentBase` 及 `alternateRanges_exact`；确定性用 `patched_main_deterministic`；两个稳定性包装用 `patched_main_confirmed_stable_any_start` 并分别以 `take_append_drop` 或 `hpref` 接上输出。 |

这些依赖已在研究环境实编；只移 Core 得不到它们。要署为主干入口定理，须有落地的线段定义及其证明，并在真实目标上建立对应陈述。

## R9 四句结论逐句判读

**支持但须加限定。**

| 句 | 结果 | 可采用的表述与依据 |
| :--- | :--- | :--- |
| S1 | 支持 | 对任意线性序价格类型及任意宇宙，主干 `parsePens` 对任意规则、破平与合并 K 线列输出共端、双向几何。R2 的全称定理及 R3 的保链证明。 |
| S2 | 不支持 | 可改为：在第六步补丁模型的主配置上，主干取笔输出自动提供共端和双向几何，任意起点均可用；燃料定理保留足量燃料条件，原始 K 线追加的稳定定理保留笔前缀条件。固定基线的真实 `segmentBase` 不是该模型，见 R6 的 1 段与 3 段。 |
| S3 | 支持 | 比较的是同起点下已确认段列表；笔前缀版取同一已解析笔表的任意前缀。K 线重算版以旧笔表仍为前缀为充分条件，R7 给出此前提失败的具体追加。 |
| S4 | 支持但须加限定 | **替换句：在固定基线上，仅落取笔共端与双向几何的核心证明可只新增一个证明模块，不改定义和既有锁；把四项定理落到真实线段入口还需第六步补丁、相应锁变更及目标基线上的接线证明。** R8 的独立迁移试编也检出了补丁后的越界证明失配。 |

## 审计人没有核的

未做教义或合入裁定，未验证生产引擎、真实市场数据、远端 CI 或全包门禁。未重算本基线落整份线段补丁后的语句锁，未修改越界证明，未将研究包装器搬成主干定理。第六步与 #2500 的结论只用于辨别定理对象、量化域及历史锁差；没有重新审计两票全部成果。有限枚举不覆盖所有价域、所有元数据或所有自定义规则。

## 镜像提交 SHA

`8bf9b8f2ed9598b34d44532c2e7c24c3af6aaace`（`wip/fm-pre-research-mirror`，审计正文及证据的镜像提交；本行按约定在推送后写入）。
