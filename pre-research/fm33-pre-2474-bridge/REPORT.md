# 票 #2474 取笔到线段前提桥接研究报告

## 基线与工作环境

- 主干基线提交：`56f70b38e3fe81603b9c17deff0d778587386483`（开工时 `origin/main` 与远端 `refs/heads/main` 一致，`decl(formal_math): #2500 段与端点证书的构造助手 (#2512)`）。
- 产出目录：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-bridge/`。
- 开工磁盘检查：内置盘 `/` 可用 21 GiB（门限 1.5 GiB），外置盘 `/Volumes/AgentStorage` 可用 78 GiB（门限 6 GiB）。
- 编译与隔离方式：从 `origin/main` 归档提取 `formal_math` 核心目录到 `research/`（全部 67 个主干文件经脚本逐字节校验 0 差异），从第六步只读研究区复制 33 个无冲突的 `ChanExplore` 参考模块（经脚本校验 0 差异），`.lake/packages` 软链至只读 Mathlib 缓存，未重编 Mathlib 源码、未复制第二份 `.lake`。新增证明全部放入两个新文件：`research/ChanExplore/PenBridgeCore.lean`（637 行，仅导入主干 `Chan.Defs.Base.Instance`，零研究依赖）与 `research/ChanExplore/PenBridgeSegLand.lean`（523 行，桥接第六步 `FM33.links`、`FM33.geometry`、`SegLand` 与补丁 `.main`）。所有构建均经 `sandbox.sh` 限制写入边界，并在空 `.lake/build` 下以 `lake build --wfail` 完成冷编。

## 总结论

- **A（共端）**：**无条件定理**。主干 `parsePens r bars tie` 对任意宇宙 `P : Type u`、任意 `[LinearOrder P]`、任意取笔规则 `r : PenRule`、任意破平策略 `tie : PenTiePolicy` 及任意合并 K 线列 `bars : List (MergedBar P)`（包括任意 `policy : InitIncludePolicy` 经 `klineNormalize policy xs` 所得序列），输出恒满足第六步共端链 `FM33.links` 及相邻方向交替。
- **B（双向几何）**：**无条件定理（无反例）**。关键缺口已补齐：对任意 `r`、`bars`、`tie`（**无需** `IsInclusionFree bars`、**无需** 经过 `klineNormalize`、**无需** 价位互异或限定某档规则），`penPivots r bars tie` 恒满足 `IsChain (ValidPenPair r bars)`。由此推出 `connectPivots` 永不截断，且 `parsePens r bars tie` 中每一笔均满足严格顺向推进与双向几何 `∀ d', FM33.geometry d' (parsePens r bars tie)`。两种 `InitIncludePolicy`（`⟨.up⟩` 与 `⟨.down⟩`）均无条件成立。
- **C（反例与新主配置表现）**：由于 B 是全称内核定理，经 `parsePens` 产出的笔表不存在任何违反双向几何的反例（占比恒为 `0 / N`）。脚本在 6,561 条小价域全量点 K 线（131,220 次规则/策略运行）、2,000 条带包含与等端的区间 K 线（12,000 次运行）及 1,000 条未做包含处理的原始 `MergedBar`（6,000 次运行）上交叉实测，共端违规、几何违规、补丁 `.main` 跳行或同向相邻段全部为 `0`。须区分：若调用方绕过 `parsePens` 直接手造 `List (Pen P)`，`Pen` 结构本身不含价格方向证书（内核见证 `witness_raw_pen_type_violates_geometry` 已证实单笔可反向）。
- **D（起点）**：`start ≥ pens.length`（特别含 `start > pens.length`）时，主干与补丁 `.main` 的 `segmentTrace` 均返回 `[]`，`parseSegments` 返回 `⟨[], .nil⟩`，`traceSegLand` 与 `runSegLand` 亦返回 `[]`。默认 `start = 0` 自动满足 `0 ≤ pens.length`（`Nat.zero_le _`）；进一步地，由于越界时空输出自动满足全称性质与空前缀 `[] <+: rhs`，四项一般定理中的 `start ≤ pens.length` 前提均可完全消去，对任意 `start : Nat` 成立。
- **E（落到主干需要什么）**：已给出可直接迁入主干 `Chan/Proofs/` 的最小无研究依赖声明集（约 250 至 320 行精简版，完整对照即 `PenBridgeCore.lean`），并给出将四项定理与 M4 方向精确性直接接到 `segmentBase` 上的无前提最终陈述草稿，同时以内核见证 `witness_kline_append_not_pen_prefix` 明确区分「笔表前缀稳定（对任意 K 线无条件成立）」与「原始 K 线末尾追加（因笔端可被后续 K 线反证改写，不自动保持笔表前缀）」。

---

## A. 共端

### A.1 主干取笔入口、规则与选项清点

在主干 `Chan/Defs/Base/Pen.lean` 与 `Chan/Defs/Base/Instance.lean` 中，取笔主入口唯一为 `Chan.Defs.Base.parsePens`（`Pen.lean:282-286`）：

```lean
def parsePens (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) : List (Pen P) :=
  match penPivots r bars tie with
  | [] => []
  | f :: fs => connectPivots ⟨f, none, by simp⟩ fs
```

其全部参数维度如下：

1. **取笔规则 `r : PenRule`**（三字段结构：`minMergedSpan : Nat`、`minRawSpan : Nat`、`requireDisjointFractal : Bool`），主干给出四套命名规则：
   - 老笔 `oldPenRule := ⟨4, 0, false⟩`（`segmentBase` 默认值）
   - 新笔 `newPenRule := ⟨3, 3, false⟩`
   - 六根笔 `sixBarPenRule := ⟨3, 4, false⟩`
   - 分型严格分离笔 `disjointFractalPenRule (rule := newPenRule) := { rule with requireDisjointFractal := true }`
   - 以及调用方任意自定义的 `PenRule` 值。
2. **破平策略 `tie : PenTiePolicy`**（双构造器枚举）：
   - `.preferEarlier`（`parsePens` 默认值，亦为 `segmentBase` 实际传参）
   - `.preferLater`
3. **上游输入 `bars : List (MergedBar P)`**：
   - 未经包含处理的任意 `List (MergedBar P)`；
   - `segmentBase` 实际传入的 `klineNormalize policy xs`，其中 `policy : InitIncludePolicy` 有两档：`⟨.up⟩` 与 `⟨.down⟩`。

上述所有规则、破平策略与包含初向组合下，结论完全一致：**无条件满足共端链 `FM33.links`**（定义于 `ChanExplore/Closed.lean:34`，即 `p.stop.pivot = q.start.pivot`），且相邻两笔同时必方向相反（`p.dir ≠ q.dir`）。原因在于 `connectPivots` 在每一步用 `⟨a, next, rfl⟩` 生成笔，再将同一个 `next`（其 `.pivot = b`）作为下一次递归的首分型传入；这不依赖 `penPivots` 的内部实现、也不依赖任何规则或输入前提。

### A.2 完整定理陈述原文与所在文件

1. `research/ChanExplore/PenBridgeCore.lean:84`（纯主干，任意宇宙 `P : Type u`）：
```lean
theorem connectPivots_isChain_links (a : RetainedFractal P) (xs : List (LocalFractal P)) :
    (connectPivots a xs).IsChain (fun p q => p.stop.pivot = q.start.pivot)
```

2. `research/ChanExplore/PenBridgeCore.lean:102`（共端推出方向交替）：
```lean
theorem pen_dir_ne_of_link {p q : Pen P} (hlink : p.stop.pivot = q.start.pivot) :
    p.dir ≠ q.dir
```

3. `research/ChanExplore/PenBridgeCore.lean:111`、`120`、`126`：
```lean
theorem parsePens_isChain_links (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    (parsePens r bars tie).IsChain (fun p q => p.stop.pivot = q.start.pivot)

theorem parsePens_isChain_dir_links (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    (parsePens r bars tie).IsChain (fun p q => p.dir ≠ q.dir ∧ p.stop.pivot = q.start.pivot)

theorem parsePens_klineNormalize_isChain_links (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (tie : PenTiePolicy := .preferEarlier) :
    (parsePens r (klineNormalize policy xs) tie).IsChain (fun p q => p.stop.pivot = q.start.pivot)
```

4. 直接使用第六步 `FM33.links` 的陈述（`research/ChanExplore/PenBridgeSegLand.lean:39`、`45`、`75`）：
```lean
theorem parsePens_isChain_fm33_links (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    (parsePens r bars tie).IsChain FM33.links

theorem parsePens_klineNormalize_isChain_fm33_links (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (tie : PenTiePolicy := .preferEarlier) :
    (parsePens r (klineNormalize policy xs) tie).IsChain FM33.links

theorem parsePens_named_rules_and_policies_bridge (r : PenRule) (xs : List (Bar P))
    (bars : List (MergedBar P)) :
    let ok (ps : List (Pen P)) := ps.IsChain FM33.links ∧ ∀ d', FM33.geometry d' ps
    ok (parsePens oldPenRule bars .preferEarlier) ∧
    ok (parsePens oldPenRule bars .preferLater) ∧
    ok (parsePens newPenRule bars .preferEarlier) ∧
    ok (parsePens newPenRule bars .preferLater) ∧
    ok (parsePens sixBarPenRule bars .preferEarlier) ∧
    ok (parsePens sixBarPenRule bars .preferLater) ∧
    ok (parsePens (disjointFractalPenRule r) bars .preferEarlier) ∧
    ok (parsePens (disjointFractalPenRule r) bars .preferLater) ∧
    ok (parsePens r (klineNormalize ⟨.up⟩ xs) .preferEarlier) ∧
    ok (parsePens r (klineNormalize ⟨.up⟩ xs) .preferLater) ∧
    ok (parsePens r (klineNormalize ⟨.down⟩ xs) .preferEarlier) ∧
    ok (parsePens r (klineNormalize ⟨.down⟩ xs) .preferLater)
```

---

## B. 双向几何

### B.1 核心结论

**结论：是无条件定理，无反例。**

对任意宇宙 `P : Type u`、任意 `[LinearOrder P]`、任意取笔规则 `r : PenRule`、任意破平策略 `tie : PenTiePolicy`、以及任意合并 K 线列 `bars : List (MergedBar P)`（无论是否经过 `klineNormalize`、无论是否满足 `IsInclusionFree`、无论价位是否含相等或包含），均有：

1. `(penPivots r bars tie).IsChain (ValidPenPair r bars)`；
2. `(parsePens r bars tie).length = (penPivots r bars tie).length - 1`（`connectPivots` 永不截断）；
3. `∀ p ∈ parsePens r bars tie, advances p.dir p.start.pivot.extreme p.stop.pivot.extreme = true`；
4. `∀ d', FM33.geometry d' (parsePens r bars tie)`。

针对 `segmentBase` 实际传入的 `klineNormalize policy xs`，对两种 `InitIncludePolicy` 分别回答如下：
- **`policy = ⟨.up⟩`**：`parsePens r (klineNormalize ⟨.up⟩ xs) tie` 无条件满足 `∀ d', FM33.geometry d' ...`；
- **`policy = ⟨.down⟩`**：`parsePens r (klineNormalize ⟨.down⟩ xs) tie` 无条件满足 `∀ d', FM33.geometry d' ...`。

两者并非依赖 `klineNormalize` 的无包含性质，而是 `parsePens` 对任意 `List (MergedBar P)` 均成立的特例（内核见证 `witness_non_inclusion_free_nonvacuous` 证实含相邻包含对、不满足 `IsInclusionFree` 的原始 `MergedBar` 列也能产出非空有效笔；见证 `witness_init_policy_split_nonvacuous` 证实 `⟨.up⟩` 与 `⟨.down⟩` 在同一条含初始包含的 K 线列上产出不同的合并列与不同的笔，但均满足桥接定理）。

### B.2 证明机理与所依赖的精确性质

本证明将缺口拆为两层：

**第一层：`penPivots` 对任意布尔边谓词 `edge` 保持 `IsChain (fun a b => edge a b = true)`。**
在 `Chan/Defs/Base/Pen.lean:148-263` 中，`penPivots r bars tie` 取 `edge := fun a b => decide (ValidPenPair r bars a b)`，经两阶段构造分型链：
1. **在线建栈阶段（`allPivots.foldl (stepPivots edge) []`）**：维护栈不变式 `StackChain edge stack`，即栈中每个等值簇 `c` 的每一成员 `(m, pref)` 均满足 `(m :: pref).reverse.IsChain (EdgeRel edge)`。
   - `linkPivot`（`linkPivot_preserves`）：若前驱为空，返回 `(x, [])`（单元素链）；若前驱为 `some a`，只从 `a.first :: a.laterRev` 过滤满足 `edge u x = true` 的成员 `(u, pref)` 并返回 `(x, u :: pref)`，反转后是在已证 `edge`-链尾部追加 `x` 且末边 `edge u x = true`，故仍为 `edge`-链。
   - `rewindPivots`（`rewindPivots_preserves`，按栈长强归纳）：仅在弹出后能由 `linkPivot edge rest.head? x` 接通新成员时入栈，否则继续回溯后缀，故始终保持 `StackChain`。
   - `stepPivots`（`stepPivots_preserves`）：空栈建单元素簇；等值入簇、同类回溯、异类续接或回溯四条分支均调用 `linkPivot` 或 `rewindPivots`，全部保持 `StackChain`。
   - 因此锚链 `(stack.head?.map (fun c => (c.first.1 :: c.first.2).reverse)).getD []` 必为 `edge`-链。
2. **饱和修补阶段（`saturatePivots` 反复调用 `penRepair`）**：对 `penRepair tie edge allPivots prior xs` 按 `xs` 结构归纳，维护双重不变式 `xs.IsChain (EdgeRel edge)` 与前驱衔接 `∀ p ∈ prior, ∀ h ∈ xs.head?, EdgeRel edge p h`（`penRepair_preserves`）。逐查 `penRepair` 五个返回分支：
   - 首端扩展 `prepend`：要求 `prior = none`、`rest.head?.all (edge y ·)` 且由 `find? (edge · y)` 得 `edge x y = true`，返回 `x :: y :: rest` 保持 `edge`-链。
   - 尾端扩展 `append`：要求 `rest.head?.isNone`、`prior.all (edge · x)` 且由 `find? (edge x ·)` 得 `edge x y = true`，返回 `[x, y]` 同时保持链与前驱衔接。
   - 择优替换 `preferPivot`：过滤条件显式含 `prior.all (edge · x) && next.all (edge x ·)`，替换 `a` 为 `x` 后两端边均成立。
   - 区间细分 `insertions`：条件显式检验 `edge a x`、`edge x y`、`edge y b`，插入 `x, y` 保持四段相邻边及与 `prior` 的旧边 `edge p a`。
   - 递归修补尾表：向 `rest` 传入 `prior := some a`，归纳假设保证新尾表首项满足 `edge a h`，故 `a :: rest'` 保持链与前驱衔接。
   - 对燃料 `fuel` 归纳即得 `saturatePivots_preserves`。最后代入 `edge := decide (ValidPenPair r bars · ·)` 即证 `penPivots_isChain_validPenPair`。

**第二层：由 `ValidPenPair` 到双向几何究竟依赖哪几条性质。**
`ValidPenPair r bars a b`（`Pen.lean:46-55`）有 7 条合取项，逐项核查实际依赖如下：

| `ValidPenPair` 合取项 | 内容 | 是否被双向几何 `geometry` 依赖 | 作用说明 |
|:--|:--|:--|:--|
| 第 1 项 | `a.kind ≠ b.kind`（相邻分型异类） | **是** | 确定一顶一底及 `p.dir` 与两极值归属 |
| 第 2 项 | `a.first + 3 ≤ b.first`（窗口不共根） | 仅用于 `connectPivots` 不截断 | 若不满足，`connectPivots` 截断为空，几何反而空真；具备本项保证笔数等于分型数减一 |
| 第 3 项 | `a.center + r.minMergedSpan ≤ b.center` | 否 | 间距规则，不参与价格方向证明 |
| 第 4 项 | `a.extremeAt + 1 + r.minRawSpan ≤ b.extremeAt` | 否 | 原始极值跨度规则，不参与价格方向证明 |
| 第 5 项 | 底到顶 `a.middle.range.strictUp b.middle.range`；顶到底 `b.middle.range.strictUp a.middle.range` | **是（核心）** | 结合 `Bar.ordered`（`lo ≤ hi`）直接推出底低严小于顶高：`a.middle.range.lo < b.middle.range.lo ≤ b.middle.range.hi`（底到顶）或 `b.middle.range.lo < a.middle.range.lo ≤ a.middle.range.hi`（顶到底），即 `advances p.dir a.extreme b.extreme = true` |
| 第 6 项 | `r.requireDisjointFractal = true → strictUp`（整分型区间） | 否 | 可选加强条件，不参与价格方向证明 |
| 第 7 项 | 中心间合并 K 线值域落在 `[min, max]` 内 | 否 | 极值包络约束，不参与两极值大小比较 |

引理 `advances_of_kind_ne_middle_strictUp`（`PenBridgeCore.lean:505`）单独写明了这一最小依赖：只要相邻分型异类且顶中根区间 `strictUp` 于底中根区间，即得严格顺向推进 `advances p.dir p.start.pivot.extreme p.stop.pivot.extreme = true`，进而由 `Pen.range` 的 `min`/`max` 定义导出两方向 `FM33.fits`（`bidirectional_fits_of_advances`、`FM33.forward_fits`）。

### B.3 完整定理陈述原文与所在文件

1. `research/ChanExplore/PenBridgeCore.lean:473`、`496`：
```lean
theorem penPivots_isChain_validPenPair (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    (penPivots r bars tie).IsChain (ValidPenPair r bars)

theorem penPivots_klineNormalize_isChain_validPenPair (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (tie : PenTiePolicy := .preferEarlier) :
    (penPivots r (klineNormalize policy xs) tie).IsChain (ValidPenPair r (klineNormalize policy xs))
```

2. `research/ChanExplore/PenBridgeCore.lean:505`、`524`、`530`、`550`、`562`、`575`、`591`、`600`：
```lean
theorem advances_of_kind_ne_middle_strictUp (p : Pen P)
    (hkind : p.start.pivot.kind ≠ p.stop.pivot.kind)
    (hmid : if p.start.pivot.kind = .bottom
      then p.start.pivot.middle.range.strictUp p.stop.pivot.middle.range
      else p.stop.pivot.middle.range.strictUp p.start.pivot.middle.range) :
    advances p.dir p.start.pivot.extreme p.stop.pivot.extreme = true

theorem validPenPair_advances (r : PenRule) (bars : List (MergedBar P)) (p : Pen P)
    (h : ValidPenPair r bars p.start.pivot p.stop.pivot) :
    advances p.dir p.start.pivot.extreme p.stop.pivot.extreme = true

theorem connectPivots_advances_and_length (r : PenRule) (bars : List (MergedBar P))
    (a : RetainedFractal P) (xs : List (LocalFractal P))
    (h : (a.pivot :: xs).IsChain (ValidPenPair r bars)) :
    (∀ p ∈ connectPivots a xs, advances p.dir p.start.pivot.extreme p.stop.pivot.extreme = true) ∧
    (connectPivots a xs).length = xs.length

theorem parsePens_advances (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    ∀ p ∈ parsePens r bars tie, advances p.dir p.start.pivot.extreme p.stop.pivot.extreme = true

theorem parsePens_length_eq (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    (parsePens r bars tie).length = (penPivots r bars tie).length - 1

theorem bidirectional_fits_of_advances (d' : Dir) (p : Pen P) (hd : p.dir ≠ d')
    (hadv : advances p.dir p.start.pivot.extreme p.stop.pivot.extreme = true) :
    (if d' = .up then p.range.hi else p.range.lo) = p.start.pivot.extreme ∧
    (if d' = .up then p.range.lo else p.range.hi) = p.stop.pivot.extreme

theorem parsePens_bidirectional_fits (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    ∀ (d' : Dir), ∀ p ∈ parsePens r bars tie, p.dir ≠ d' →
      (if d' = .up then p.range.hi else p.range.lo) = p.start.pivot.extreme ∧
      (if d' = .up then p.range.lo else p.range.hi) = p.stop.pivot.extreme

theorem parsePens_klineNormalize_bidirectional_fits (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (tie : PenTiePolicy := .preferEarlier) :
    ∀ (d' : Dir), ∀ p ∈ parsePens r (klineNormalize policy xs) tie, p.dir ≠ d' →
      (if d' = .up then p.range.hi else p.range.lo) = p.start.pivot.extreme ∧
      (if d' = .up then p.range.lo else p.range.hi) = p.stop.pivot.extreme
```

3. 直接使用第六步 `FM33.geometry` 的陈述（`research/ChanExplore/PenBridgeSegLand.lean:51`、`60`、`68`）：
```lean
theorem connectPivots_fm33_geometry (r : PenRule) (bars : List (MergedBar P))
    (a : RetainedFractal P) (xs : List (LocalFractal P))
    (h : (a.pivot :: xs).IsChain (ValidPenPair r bars)) :
    ∀ d', FM33.geometry d' (connectPivots a xs)

theorem parsePens_fm33_geometry (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    ∀ d', FM33.geometry d' (parsePens r bars tie)

theorem parsePens_klineNormalize_fm33_geometry (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (tie : PenTiePolicy := .preferEarlier) :
    ∀ d', FM33.geometry d' (parsePens r (klineNormalize policy xs) tie)
```

---

## C. 反例与新主配置表现

### C.1 结论：管线内零反例

由于 B 项已作为无前提内核定理在任意宇宙 `P : Type u`、任意 `[LinearOrder P]` 上证毕，**经 `parsePens` 产出的笔表不存在违反双向几何的反例**。因此，在任何枚举范围与任何 K 线输入上：
- `parsePens` 输出不满足双向几何的 K 线占比恒为 `0 / N`；
- 经该路径喂给第六步补丁主配置（`Segment.patched.lean` / `FM33.SegLand.Patched.segmentTrace .main`）时，出现跳行、相邻同向段、原切片非法或已确认段追加改写的占比同样恒为 `0 / N`（由 E 项管线定理与 B 项定理共同保证）。

### C.2 经验交叉验证与非空真核对

为排除「定理是否因 `parsePens` 恒返回空而空真」，并做独立数值交叉检验，本任务做了两部分验证：

1. **脚本交叉实测**（`scripts/SanityEnum.lean`，日志 `logs/sanity-enum.log`，不作为定理依赖）：

| 枚举或抽样范围 | 序列数 | 运行配置数（分母） | 产出非空笔数 | 产出至少 3 笔或非空段 | 共端失败 | 双向几何失败 | 补丁 `.main` 跳行或同向 |
|:--|:--|--:|--:|--:|--:|--:|--:|
| 全量点 K 线，价域 `{0,1,2}`，长 8（`3^8`）× 2 初向 × 5 规则 × 2 破平 | 6,561 | 131,220 | 9,488 / 131,220 | 0 / 131,220 | 0 / 131,220 | 0 / 131,220 | 0 / 131,220 |
| 区间 K 线（10 种闭区间，含包含与等端），价域 `{0,1,2,3}`，长 16 至 28，固定种子 `24740001` 抽样 × 2 初向 × 3 规则 | 2,000 | 12,000 | 7,334 / 12,000 | 720 / 12,000（720 段非空） | 0 / 12,000 | 0 / 12,000 | 0 / 12,000 |
| 未做包含处理原始 `MergedBar`（1,000/1,000 非无包含），价域 `{0,1,2,3}`，长 12 至 20 × 3 规则（含自定义 `⟨0,0,false⟩`）× 2 破平 | 1,000 | 6,000 | 1,940 / 6,000 | 不单列 | 0 / 6,000 | 0 / 6,000 | 0 / 6,000 |

2. **内核可判定见证**（全部位于 `research/ChanExplore/PenBridgeSegLand.lean`，以 `decide +kernel` 或内核证明固化）：

- **非空真多段见证（`witness_nonvacuous_all_rules_and_policies`，`PenBridgeSegLand.lean:407`）**：
  - 输入：`sample79Bars`（第 79 课上图折线顶点 `[0, 10, 4, 12, 8, 10, 6, 8, 2, 6, 4, 8]` 按每笔 5 步插值并加首尾翼的点 K 线列）。
  - 求值结果：在 `oldPenRule`（`.preferEarlier` / `.preferLater`、`⟨.up⟩` / `⟨.down⟩`）、`newPenRule`、`sixBarPenRule`、`disjointFractalPenRule oldPenRule`、`disjointFractalPenRule newPenRule` 七组配置下，均产出 `(笔数, 总段数, 已确认段数) = (11, 3, 2)`。
- **双包含初向分离非空见证（`witness_init_policy_split_nonvacuous`，`PenBridgeSegLand.lean:482`）**：
  - 输入：`policySplitBars = [[2,4], [3,3], [1,1], [2,2], [3,3], [4,4], [5,5], [4,4]]`。
  - 求值结果：`klineNormalize ⟨.up⟩` 与 `klineNormalize ⟨.down⟩` 产出不同合并列（首根分别为 `[3,4]` 与 `[2,3]`），经 `parsePens oldPenRule` 均产出 1 笔且互不相同，二者皆满足共端与双向几何。
- **非无包含输入非空见证（`witness_non_inclusion_free_nonvacuous`，`PenBridgeSegLand.lean:497`）**：
  - 输入：`nonInclFreeBars`（8 根直接构造的 `MergedBar Int`，其中下标 3 与 4 均为 `[2,2]`，构成包含对）。
  - 求值结果：`¬ IsInclusionFree nonInclFreeBars` 成立且 `(parsePens oldPenRule nonInclFreeBars).length = 1`。
- **双破平策略分离非空见证（`witness_tie_policy_split_nonvacuous`，`PenBridgeSegLand.lean:514`）**：
  - 输入：`tieSplitBars = [1, 0, 1, 2, 3, 4, 3, 4, 3]`（点 K 线）。
  - 求值结果：`.preferEarlier` 与 `.preferLater` 均产出 1 笔，终点分型左根下标分别为 `[4]` 与 `[6]`。

### C.3 绕过 `parsePens` 的边界说明

主干 `Pen P` 结构（`Pen.lean:105-109`）仅经 `RetainedFractal.separated` 携带 `a.kind ≠ b.kind ∧ a.first + 3 ≤ b.first`，**不携带** 顶高于底的价格证书。内核见证 `witness_raw_pen_type_violates_geometry`（`PenBridgeSegLand.lean:445`）显式构造了合法 `Pen Int` 实例 `syntheticBackwardPen`（`dir = .up`，底极值 `10`，顶极值 `2`），并证出：
- `advances syntheticBackwardPen.dir 10 2 = false`
- `¬ FM33.geometry .down [syntheticBackwardPen]`

这说明：
1. 若直接向 `segmentTrace .main` 或 `parseSegments .main` 传入绕过 `parsePens` 手造的任意 `List (Pen P)`，双向几何并不是类型自动附赠的，四项定理仍需显式保留 `ch` 与 `hg`（与第六步独审 R10 在非法笔表上检出同向相邻段的观察一致）；
2. 只要笔表来自主干 `parsePens`（从而涵盖 `segmentBase` 全部路径），`penPivots_isChain_validPenPair` 就完全封堵了上述缺口。

---

## D. 起点

### D.1 越界起点（`start > pens.length` 与 `start = pens.length`）的行为

核查主干 `Chan/Defs/Base/Segment.lean` 与第六步补丁 `drafts/Segment.patched.lean:366-412`：

```lean
def segmentTrace (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat) : List (Segment P) :=
  let remaining := pens.drop start
  if cfg = .main then
    walkMain pens (start + ·) remaining remaining.length
  else
    walk cfg start remaining remaining.length
```

当 `pens.length ≤ start`（涵盖 `start = pens.length` 与 `start > pens.length`）：
1. `remaining := pens.drop start = []`，从而 `remaining.length = 0`。
2. 补丁主配置调用 `walkMain pens (start + ·) [] 0 = []`；并且即便传入任意正燃料 `fuel + 1`，`[].inits = [[]]`、`atTimeMain [] = none`、`sizes = []`，仍恒返回 `[]`（定理 `patched_walkMain_nil`）。
3. 其余三条非主配置亦返回 `[]`；因此 `parseSegments cfg pens start = ⟨[], .nil⟩`，`segmentBase` 返回 `⟨⟨[], .nil⟩⟩`。
4. 研究侧 `traceSegLand pens start = []`、`runSegLand pens start = []`。

具体内核见证 `witness_start_oob_empty`（`PenBridgeSegLand.lean:422`）在 `sample79Bars`（11 笔）上以 `decide +kernel` 验证：`start = 11` 与 `start = 12` 均产出 `segmentTrace .main = []` 及 `(parseSegments .main).items = []`。

### D.2 默认 `start = 0` 与四项定理起点前提的完全消去

1. **默认调用下自动满足**：`segmentBase` 默认 `start = 0`，`0 ≤ pens.length` 由 `Nat.zero_le _`（`PenBridgeCore.default_start_le`）无条件自动满足。
2. **显式起点同样无需界证书**：对四项一般定理按 `start ≤ pens.length` 与 `pens.length < start` 分情况讨论：
   - **原始切片有效与极值保真**：越界时输出为空列 `[]`，全称量词 `∀ r ∈ []` / `∀ s ∈ []` 自动成立（`segLand_rawValidAll_any_start`、`patched_main_segment_fields_any_start`、`patched_main_toSeg_extrema_any_start`）。
   - **完整良构**：越界时输出为空列 `[]`，全称界、空链 `List.IsChain.nil`、空表头 `head? = none`、空 `dropLast` 全部自动成立（`segLand_wellformed_any_start`、`patched_main_wellformed_any_start`）。
   - **确定性**：原定理 `segLand_deterministic` / `patched_main_deterministic` 本就不要求 `start ≤ pens.length`，只要求 `fuel ≥ (pens.drop start).length`（越界时为 `fuel ≥ 0`，对任意 `fuel` 成立）。
   - **延拓稳定**：工作行版 `segLand_stable_append` 本就不要求 `start ≤ pens.length`；`Segment` 版 `patched_main_confirmed_stable` 虽原带 `hs : start ≤ pens.length`，但在 `start > pens.length` 时左侧 `(segmentTrace .main pens start).filter ... = []`，空表恒为任意列表的前缀（`List.nil_prefix`），故亦可彻底去掉 `hs`（`patched_main_confirmed_stable_any_start`）。

### D.3 D 项定理陈述原文与所在文件

1. 主干版（`research/ChanExplore/PenBridgeCore.lean:610`、`618`、`626`、`634`）：
```lean
theorem segmentTrace_eq_nil_of_le (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat)
    (hle : pens.length ≤ start) :
    segmentTrace cfg pens start = []

theorem parseSegments_eq_nil_of_le (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat)
    (hle : pens.length ≤ start) :
    parseSegments cfg pens start = ⟨[], .nil⟩

theorem segmentBase_eq_nil_of_le (policy : InitIncludePolicy) (r : PenRule) (start : Nat)
    (cfg : SegRuleConfig) (xs : List (Bar P))
    (hle : (parsePens r (klineNormalize policy xs)).length ≤ start) :
    (segmentBase policy r start cfg).build xs = ⟨⟨[], .nil⟩⟩

theorem default_start_le (pens : List (Pen P)) : 0 ≤ pens.length
```

2. 补丁 `.main` 与去起点界版（`research/ChanExplore/PenBridgeSegLand.lean:106`、`114`、`124`、`130`、`153`、`164`、`179`、`198`、`214`、`228`）：
```lean
theorem patched_walkMain_nil (orig : List (Pen P)) (pos : Nat → Nat) (fuel : Nat) :
    FM33.SegLand.Patched.segmentTrace.walkMain orig pos [] fuel = []

theorem patched_segmentTrace_eq_nil_of_le (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat)
    (hle : pens.length ≤ start) :
    FM33.SegLand.Patched.segmentTrace cfg pens start = []

theorem patched_segmentTrace_main_eq_nil_of_gt (pens : List (Pen P)) (start : Nat)
    (hgt : pens.length < start) :
    FM33.SegLand.Patched.segmentTrace .main pens start = []

theorem patched_parseSegments_eq_nil_of_le (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat)
    (hle : pens.length ≤ start) :
    FM33.SegLand.Patched.parseSegments cfg pens start = ⟨[], .nil⟩

theorem segLand_rawValidAll_any_start (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain FM33.links) (hg : ∀ d', FM33.geometry d' pens) :
    RawValidAll pens (runSegLand pens start)

theorem segLand_wellformed_any_start (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain FM33.links) (hg : ∀ d', FM33.geometry d' pens) :
    let rs := traceSegLand pens start
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      start ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧
      (r.endVertex - r.seg.firstPen) % 2 = 1 ∧ r.endVertex ≤ pens.length) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen ∧ r₁.seg.a.dir ≠ r₂.seg.a.dir) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = start) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome)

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

theorem patched_main_toSeg_extrema_any_start (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain FM33.links) (hg : ∀ d', FM33.geometry d' pens) :
    ∀ s ∈ FM33.SegLand.Patched.segmentTrace .main pens start,
      let slice := rawSlice pens s.firstPen (s.firstPen + 3 + s.more.length)
      FM33.ComboHull.hullOfPens slice = some (s.toSeg.range, s.toSeg.source) ∧
      (∀ p ∈ slice, s.toSeg.range.lo ≤ p.range.lo) ∧
      (∃ p ∈ slice, p.range.lo = s.toSeg.range.lo) ∧
      (∀ p ∈ slice, p.range.hi ≤ s.toSeg.range.hi) ∧
      (∃ p ∈ slice, p.range.hi = s.toSeg.range.hi)

theorem patched_main_wellformed_any_start (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain FM33.links) (hg : ∀ d', FM33.geometry d' pens) :
    let ss := FM33.SegLand.Patched.segmentTrace .main pens start
    (∀ s ∈ ss.head?, s.firstPen = start) ∧
    ss.IsChain (fun s₁ s₂ => s₁.firstPen + 3 + s₁.more.length = s₂.firstPen ∧ s₁.a.dir ≠ s₂.a.dir) ∧
    (∀ s ∈ ss, s.firstPen + 3 + s.more.length ≤ pens.length) ∧
    (∀ s ∈ ss.dropLast, s.endedBy.isSome = true)

theorem patched_main_confirmed_stable_any_start (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain FM33.links)
    (hg : ∀ d', FM33.geometry d' (pens ++ extra)) :
    ((FM33.SegLand.Patched.segmentTrace .main pens start).filter fun s => s.endedBy.isSome) <+:
      ((FM33.SegLand.Patched.segmentTrace .main (pens ++ extra) start).filter fun s => s.endedBy.isSome)
```

---

## E. 落到主干需要什么

### E.1 搬入主干 `Chan/Proofs/` 的最小声明集

本桥接的纯主干部分（`research/ChanExplore/PenBridgeCore.lean`）已采用主干标准 `module` 格式且仅导入 `Chan.Defs.Base.Instance`，不修改主干 `Chan/Defs/` 任何代码，亦不改任何既有语句锁。若以精简形式搬入主干（建议新建 `Chan/Proofs/PenBridge.lean`，与 `#2474` 线段定理模块并列或作为其前置），最小声明集如下表（总计约 480 至 560 行，完整含推论与越界引理即本轮 `PenBridgeCore.lean` 的 637 行）：

| 层次 | 声明名 | 依赖引理 | 大致行数 | 角色 |
|:--|:--|:--|--:|:--|
| 私有通用辅助 | `isChain_append_singleton`、`isChain_cons_of_head`、`head_rel_of_isChain_cons`、`isChain_tail_of_cons`、`option_all_eq_true_iff` | 仅 Lean/Mathlib `List.IsChain` 与 `Option` | 约 50 行 | 链与 `Option.all` 基础桥 |
| 共端（A 项） | `connectPivots_isChain_links`、`parsePens_isChain_links`（可选附加 `pen_dir_ne_of_link`、`parsePens_isChain_dir_links`） | 仅 `connectPivots`、`parsePens` | 约 40 行 | 无条件共端与交替 |
| 私有 `penPivots` 链不变式 | `EdgeRel`、`MemberChain`、`ClusterChain`、`StackChain`、`linkPivot_preserves`、`rewindPivots_preserves`、`stepPivots_preserves`、`foldl_stepPivots_preserves`、`penRepair_preserves`、`saturatePivots_preserves` | 仅上述链辅助与 `penPivots.*` 内部定义 | 约 340 行 | 证明 `penPivots` 保持任意 `edge`-链 |
| 双向几何（B 项） | `penPivots_isChain_validPenPair`、`advances_of_kind_ne_middle_strictUp`、`validPenPair_advances`、`connectPivots_advances_and_length`、`parsePens_advances`、`bidirectional_fits_of_advances`、`parsePens_bidirectional_fits` | 依赖 `penPivots` 链不变式与 `Bar.ordered` | 约 130 行 | 核心无前提几何桥及不截断 |
| 起点边界（D 项） | `segmentTrace_eq_nil_of_le`、`parseSegments_eq_nil_of_le`、`default_start_le`（及接补丁后 `walkMain_nil`） | 仅 `segmentTrace`、`parseSegments` | 约 35 行 | 越界返空与默认起点自动合法 |
| M4 方向精确性（可选衔接 `#2500`） | `alternateRanges_exact` | 仅 `alternateRanges` 与方向交替链 | 约 30 行 | 证明 `parseSegments` 出口逐项等于 `map Segment.toSeg` |

若进一步将第六步的四项线段一般定理正式迁入主干 `Chan/Proofs/`（如 `Chan/Proofs/SegmentMain.lean`），只需让该模块导入 `Chan.Proofs.PenBridge`，再加约 80 至 110 行包装定理即可直接消除 `ch`、`hg`、`hstart` 全部前提。

### E.2 接到 `segmentBase` 上的最终陈述草稿（全部已在 `PenBridgeSegLand.lean` 实证）

在补丁 `Segment.patched.lean` 正式合入主干 `Chan/Defs/Base/Segment.lean` 后，下列四组定理可直接以主干 `segmentTrace`、`parseSegments`、`segmentBase` 写出（此处列出已在 `research/ChanExplore/PenBridgeSegLand.lean:279-378` 内核证毕的完整版本，对任意宇宙 `P : Type u`、任意 `[LinearOrder P]`、任意 `policy`、`r`、`xs` 与任意 `start`，默认 `start = 0` 即为其特例）：

1. **原始切片有效与真实极值保真**（对应 `PenBridgeSegLand.lean:279` `pipeline_main_rawValid_and_extrema`）：
```lean
theorem segmentBase_main_rawValid_and_extrema (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (start : Nat := 0) :
    let pens := parsePens r (klineNormalize policy xs)
    ∀ s ∈ segmentTrace .main pens start,
      let slice := (pens.drop s.firstPen).take (3 + s.more.length)
      s.a :: s.b :: s.c :: s.more = slice ∧
      s.firstPen + 3 + s.more.length ≤ pens.length ∧
      s.penSpan.first = s.firstPen ∧
      s.penSpan.last = s.firstPen + 2 + s.more.length ∧
      overlapsList s.a.range [s.b.range, s.c.range] ∧
      s.more.length % 2 = 0 ∧
      slice.IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ∧
      advances s.a.dir s.a.start.pivot.extreme ((s.c :: s.more).getLast (by simp)).stop.pivot.extreme = true ∧
      (∀ p ∈ slice, s.toSeg.range.lo ≤ p.range.lo) ∧
      (∃ p ∈ slice, p.range.lo = s.toSeg.range.lo) ∧
      (∀ p ∈ slice, p.range.hi ≤ s.toSeg.range.hi) ∧
      (∃ p ∈ slice, p.range.hi = s.toSeg.range.hi)
```

2. **完整良构与 `segmentBase` M4 出口精确一致**（对应 `PenBridgeSegLand.lean:310` `pipeline_main_wellformed_and_m4_exact`）：
```lean
theorem segmentBase_main_wellformed_and_m4_exact (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (start : Nat := 0) :
    let pens := parsePens r (klineNormalize policy xs)
    let ss := segmentTrace .main pens start
    (∀ s ∈ ss.head?, s.firstPen = start) ∧
    ss.IsChain (fun s₁ s₂ => s₁.firstPen + 3 + s₁.more.length = s₂.firstPen ∧ s₁.a.dir ≠ s₂.a.dir) ∧
    (∀ s ∈ ss, s.firstPen + 3 + s.more.length ≤ pens.length) ∧
    (∀ s ∈ ss.dropLast, s.endedBy.isSome = true) ∧
    ((segmentBase policy r start .main).build xs).seq.items = ss.map Segment.toSeg
```

3. **确定性（燃料无关）**（对应 `PenBridgeSegLand.lean:336` `pipeline_main_deterministic`）：
```lean
theorem segmentBase_main_deterministic (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (start : Nat := 0) :
    let pens := parsePens r (klineNormalize policy xs)
    ∀ fuel ≥ (pens.drop start).length,
      segmentTrace.walkMain pens (start + ·) (pens.drop start) fuel =
        segmentTrace .main pens start
```

4. **已确认段延拓稳定（须明确区分笔表前缀与 K 线追加）**（对应 `PenBridgeSegLand.lean:347` `pipeline_main_confirmed_stable_pen_prefix` 与 `366` `pipeline_main_confirmed_stable_kline_of_pen_prefix`）：
```lean
-- 4a. 任意 K 线序列的笔表前缀稳定（无任何附加前提）
theorem segmentBase_main_confirmed_stable_pen_prefix (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (k : Nat) (start : Nat := 0) :
    let pens := parsePens r (klineNormalize policy xs)
    ((segmentTrace .main (pens.take k) start).filter fun s => s.endedBy.isSome) <+:
      ((segmentTrace .main pens start).filter fun s => s.endedBy.isSome)

-- 4b. K 线追加条件稳定（仅当追加 K 线不改写旧笔前缀时自动推出段前缀稳定）
theorem segmentBase_main_confirmed_stable_kline_of_pen_prefix (policy : InitIncludePolicy)
    (r : PenRule) (xs ys : List (Bar P)) (start : Nat := 0)
    (hpref : parsePens r (klineNormalize policy xs) <+:
      parsePens r (klineNormalize policy (xs ++ ys))) :
    ((segmentTrace .main (parsePens r (klineNormalize policy xs)) start).filter fun s => s.endedBy.isSome) <+:
      ((segmentTrace .main (parsePens r (klineNormalize policy (xs ++ ys))) start).filter fun s => s.endedBy.isSome)
```

**关于稳定性的边界提醒（内核见证 `witness_kline_append_not_pen_prefix`，`PenBridgeSegLand.lean:470`）**：
- 输入：`klinePrefixBase = [1, 0, 1, 2, 3, 4, 3]`（`oldPenRule`、`⟨.up⟩` 产出 1 笔 `0 → 4`），追加 `klinePrefixExtra = [5, 4]` 后新高顶分型 `5` 反证替换旧顶 `4`，新笔表变为 1 笔 `0 → 5`，`p1.isPrefixOf p2 = false`。
- 因此，落入主干文档串时应如实写明：主配置 `.main` 在 `segmentBase` 管线上对**任意 K 线序列与任意起点**无条件继承「原始切片有效与极值保真」「完整良构与 M4 精确性」「燃料无关确定性」以及「已解析笔列上的前缀延拓稳定」；对于「原始 K 线末尾追加后重新取笔」，需以笔列前缀未被后续 K 线反证改写为前提，不可混淆为无条件 K 线级稳定。同时，若绕过 `parsePens` 直接向 `segmentTrace .main` 喂入任意手造 `List (Pen P)`，仍需保留共端与双向几何前提。

---

## 没做完或证不出的

本任务 A 至 E 五项要求的定理、见证与分析均已闭环完成，无未证出的目标。按范围明确未做且不属本任务交付的项如下：
1. 未修改主干文件、未创建分支、未开 PR、未在 GitHub 发评论，亦未实跑主干 `fm_audit` 语句锁重算（留待正式落主干实施票）。
2. 未证明「原始 K 线末尾追加 `xs ++ ys` 时，已有确认笔在什么 K 线条件下不被 `klineNormalize` 与 `penPivots` 回溯改写」（已以内核见证 `witness_kline_append_not_pen_prefix` 说明无前提版不成立；K 线级笔锁死条件属取笔在线稳定性专题，非本次桥接范围）。
3. 未运行 `cargo`、`rustc` 或核实生产引擎。

---

## 公理清单、静态卫生与清编日志

- **清编验证**：清空 `research/.lake/build`（保留只读 `.lake/packages` 软链）后，在 `sandbox.sh` 写入隔离下执行 `lake build --wfail ChanExplore.PenBridgeCore ChanExplore.PenBridgeSegLand`，全量 1,373 个任务耗时 54 秒，**零错误、零告警**，未编任何 Mathlib 源文件。完整日志：`logs/clean-build.log`。
- **全量传递公理核查**：以 `scripts/ScanAxioms.lean` 按模块登记遍历两个新模块全部 `thmInfo`（含全部公开、私有及编译器生成的等式与证明项），逐条调用 `Lean.collectAxioms`：
  - `ChanExplore.PenBridgeCore`：共 86 条定理常量（公开 44，私有或内部 42），越界公理 **0 条**；
  - `ChanExplore.PenBridgeSegLand`：共 77 条定理常量（公开 42，私有或内部 35），越界公理 **0 条**；
  - 合计 **163 条**，全部传递公理均落在 `{propext, Classical.choice, Quot.sound}` 子集内，全部一般定理保留宇宙多态参数 `levels=[u]`。完整逐条日志：`logs/axioms.log`。
- **主干只读核验与静态卫生**：`scripts/CheckHygiene.py` 对照 `git archive 56f70b38e3fe81603b9c17deff0d778587386483 formal_math` 逐字节核验 `research/` 中全部 67 个主干文件，结果 `checked=67 missing=0 mismatches=0`；核验 33 个第六步参考模块与只读源 0 差异；对两份新增模块扫描 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern`、`partial`，全部 **0 命中**。完整日志：`logs/hygiene.log`。
- **经验交叉核对日志**：`logs/sanity-enum.log`。
- **新增模块校验和**：
  - `research/ChanExplore/PenBridgeCore.lean`（637 行）：`75adb892adf518bf45beddbc46cd06aa61430f0c6920e7a1880bbf6a8ea706f2`
  - `research/ChanExplore/PenBridgeSegLand.lean`（523 行）：`17d213ab6a934d554492183c0a77956ac1c7c802a9b7a257e99092c21b209a6a`

---

## 镜像同步

镜像分支为 `wip/fm-pre-research-mirror`（`build/` 与 `.lake/` 不随镜像同步；同步提交内容本身不含自身 SHA，以下提交 SHA 系推送并读回核对后写入本地本节）。

镜像提交 SHA：`dea1c8daf3948e37cb5c9d00ab013c775488c8df`（提交消息：`mirror(pre-research): 2474-bridge`）。
