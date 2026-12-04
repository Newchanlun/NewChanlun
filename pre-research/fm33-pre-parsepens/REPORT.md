# `parsePens` 自动满足 T2 和 T1 的结构前提

**结论：Lean 已证明，任意 `PenRule`、任一破平策略、任意 `List (MergedBar P)` 输入所生成的笔列都满足 T2 的共端与双向几何前提，也满足 T1 的交替共端前提；两条闭式均可用于首笔反向的任意非空连续切片。**

## 输入与规则

`parsePens` 直接接收 `List (MergedBar P)`，不接收原始 `List (Bar P)`，也不在内部执行 `klineNormalize`。源码注释描述从无包含历史取笔；证明覆盖任意合并 K 线列表，**不需要**额外的无包含或来源顺序前提。现实管线从原始 K 线出发时，仍先调用 `klineNormalize`；`Pre079Input.pensOf` 就是这样调用 `parsePens oldPenRule` 的。

定理量化所有 `r : PenRule`，覆盖 `oldPenRule`、`newPenRule`、`sixBarPenRule`、任意 `disjointFractalPenRule r` 及自定义字段组合；也覆盖 `.preferEarlier`（默认）和 `.preferLater`。价格类型只要求 `LinearOrder P`。切片使用 `List.IsInfix`（`<:+:`），须连续；首笔反向 `f.dir ≠ d` 仍是观察器的输入条件。定理在 `.noGap` 观察器层成立，不改变 `segmentBreak` 的入口筛选。

## 证明如何闭合审计 B2

1. 在线阶段：每个栈簇的每个候选都保有自己的合法逆序前缀。连边、回溯、原样返回都保持不变量，因此从栈头抽出的正序链合法。
2. 收尾修补：前插、后接、替换、细分分别在原有左右邻点处验证新边；递归右移保留原左邻边。任意燃料步数都保持合法，不依赖修补是否已饱和。
3. `penPivots_chain` 将布尔边检查还原成 `ValidPenPair`；`connectPivots` 独立保证共端。再用原有 `connected_valid_forward` 和 `forward_fits` 得出双向几何。裸 `connectPivots` 的反例不否定这条解析器定理：它缺少这里已证明的合法分型链。
4. 共端加 `Pen.stop.separated` 保证方向交替，得出 `follows`。对连续切片继承链和几何后，直接调用 T2、T1。

## 验证与交付状态

- `./run lake env lean ChanExplore/ParsePens.lean`：通过，输出 [AXIOMS.log](AXIOMS.log)。
- `./run lake build`：默认目标通过，3648 jobs，日志确认构建了 `ChanExplore.ParsePens`。日志无警告，见 [build.log](build.log)。
- **时限**：UTC 12:10 是截止时刻。启动收集公理与默认构建的命令读到 `date -u` 为 UTC 12:13:41；这两项检查实际在截止后完成。发现超时后只做交付收尾，**未运行 `lake build --wfail`**。未证的定理：无。
- **公理**：20 条新定理均运行了 `#print axioms`，包含 5 条公开定理和 15 条私有引理。公开定理均仅依赖 `propext`、`Classical.choice`、`Quot.sound`；私有引理也都只依赖此集合的子集。新增文件无 `sorry`、自定义公理、`native_decide` 或 `partial def`。
- **`Chan/Defs`**：相对于 `2296-new4/NEW4/Chan/Defs`，27 个文件的相对路径及 SHA-256 完全一致，`diff -qr` 也无输出。见 [原件清单](Defs.original.sha256)、[副本清单](Defs.copy.sha256)。
- 工作树用 `cp -cRP` 从闭式工作树复制，`.lake/packages` 复用原有外部符号链接；本地构建由 `run` 限制写入工作目录。开工前卷可用 15 GiB；收尾时新目录 `du -sh` 为 51 MiB（不跟随依赖符号链接）。

## 全部新增定理

以下从 [ParsePens.lean](NEW4/ChanExplore/ParsePens.lean) 提取陈述；均已证。

### [head_mem_of_some](NEW4/ChanExplore/ParsePens.lean#L21) — 已证

```lean
private theorem head_mem_of_some {α : Type _} {xs : List α} {x : α}
    (h : xs.head? = some x) : x ∈ xs
```

### [stack_head_ok](NEW4/ChanExplore/ParsePens.lean#L26) — 已证

```lean
private theorem stack_head_ok {edge : Edge P} {stack : List (PenPivotCluster P)}
    (h : stackOK edge stack) :
    ∀ c, stack.head? = some c → clusterOK edge c
```

### [stack_cons_ok](NEW4/ChanExplore/ParsePens.lean#L31) — 已证

```lean
private theorem stack_cons_ok {edge : Edge P} {m : LocalFractal P × List (LocalFractal P)}
    {stack : List (PenPivotCluster P)} (hm : prefixOK edge m) (hs : stackOK edge stack) :
    stackOK edge (⟨m, []⟩ :: stack)
```

### [linkPivot_ok](NEW4/ChanExplore/ParsePens.lean#L36) — 已证

```lean
private theorem linkPivot_ok (edge : Edge P) (prior : Option (PenPivotCluster P))
    (x : LocalFractal P) (hp : ∀ c, prior = some c → clusterOK edge c)
    {m : LocalFractal P × List (LocalFractal P)}
    (h : penPivots.linkPivot edge prior x = some m) : prefixOK edge m
```

### [rewindPivots_ok](NEW4/ChanExplore/ParsePens.lean#L51) — 已证

```lean
private theorem rewindPivots_ok (edge : Edge P) (x : LocalFractal P)
    (stack : List (PenPivotCluster P)) (hs : stackOK edge stack)
    {res : List (PenPivotCluster P)} (h : penPivots.rewindPivots edge x stack = some res) :
    stackOK edge res
```

### [getD_ok](NEW4/ChanExplore/ParsePens.lean#L76) — 已证

```lean
private theorem getD_ok {α : Type _} {ok : α → Prop} (o : Option α) (fallback : α)
    (hf : ok fallback) (ho : ∀ x, o = some x → ok x) : ok (o.getD fallback)
```

### [stepPivots_ok](NEW4/ChanExplore/ParsePens.lean#L82) — 已证

```lean
private theorem stepPivots_ok (edge : Edge P) (stack : List (PenPivotCluster P))
    (x : LocalFractal P) (hs : stackOK edge stack) :
    stackOK edge (penPivots.stepPivots edge stack x)
```

### [online_chain](NEW4/ChanExplore/ParsePens.lean#L111) — 已证

```lean
private theorem online_chain (edge : Edge P) (candidates : List (LocalFractal P)) :
    Chain edge
      (((candidates.foldl (penPivots.stepPivots edge) []).head?.map
        (fun c => (c.first.1 :: c.first.2).reverse)).getD [])
```

### [chainFrom_cons](NEW4/ChanExplore/ParsePens.lean#L128) — 已证

```lean
private theorem chainFrom_cons (edge : Edge P) (prior : Option (LocalFractal P))
    (a : LocalFractal P) (rest : List (LocalFractal P)) :
    chainFrom edge prior (a :: rest) ↔
      prior.all (edge · a) = true ∧ rest.head?.all (edge a) = true ∧ Chain edge rest
```

### [findSomeIf_ok](NEW4/ChanExplore/ParsePens.lean#L134) — 已证

```lean
private theorem findSomeIf_ok {α β γ : Type _}
    {xs : List α} {ys : List β} {test : α → Bool} {edge : α → β → Bool}
    {emit : α → β → γ} {z : γ}
    (h : xs.findSome? (fun x =>
      if test x then (ys.find? (edge x)).map (emit x) else none) = some z) :
    ∃ x y, test x = true ∧ edge x y = true ∧ emit x y = z
```

### [penRepair_ok](NEW4/ChanExplore/ParsePens.lean#L147) — 已证

```lean
private theorem penRepair_ok (tie : PenTiePolicy) (edge : Edge P)
    (allPivots : List (LocalFractal P)) (prior : Option (LocalFractal P))
    (xs : List (LocalFractal P)) (hc : chainFrom edge prior xs)
    {ys : List (LocalFractal P)} (hr : penPivots.penRepair tie edge allPivots prior xs = some ys) :
    chainFrom edge prior ys
```

### [saturatePivots_ok](NEW4/ChanExplore/ParsePens.lean#L204) — 已证

```lean
private theorem saturatePivots_ok (tie : PenTiePolicy) (edge : Edge P)
    (allPivots : List (LocalFractal P)) (fuel : Nat)
    (xs : List (LocalFractal P)) (hc : Chain edge xs) :
    Chain edge (penPivots.saturatePivots tie edge allPivots fuel xs)
```

### [penPivots_chain](NEW4/ChanExplore/ParsePens.lean#L217) — 已证

```lean
theorem penPivots_chain (r : PenRule) (bars : List (MergedBar P)) (tie : PenTiePolicy) :
    (penPivots r bars tie).IsChain (ValidPenPair r bars)
```

### [connectPivots_head](NEW4/ChanExplore/ParsePens.lean#L224) — 已证

```lean
private theorem connectPivots_head (a : RetainedFractal P) (xs : List (LocalFractal P))
    (p : Pen P) (h : (connectPivots a xs).head? = some p) : p.start = a
```

### [connectPivots_links](NEW4/ChanExplore/ParsePens.lean#L235) — 已证

```lean
private theorem connectPivots_links (a : RetainedFractal P) (xs : List (LocalFractal P)) :
    (connectPivots a xs).IsChain links
```

### [parsePens_T2_preconditions](NEW4/ChanExplore/ParsePens.lean#L251) — 已证

```lean
theorem parsePens_T2_preconditions (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy) :
    (parsePens r bars tie).IsChain links ∧ ∀ d : Dir, geometry d (parsePens r bars tie)
```

### [parsePens_T2](NEW4/ChanExplore/ParsePens.lean#L262) — 已证

```lean
theorem parsePens_T2 (r : PenRule) (bars : List (MergedBar P)) (tie : PenTiePolicy)
    (d : Dir) (f : Pen P) (xs : List (Pen P)) (i j : Nat)
    (hs : (f :: xs) <:+: parsePens r bars tie) (hr : f.dir ≠ d) :
    observeBreakFractal d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs =
      scanFractal d f.start.pivot.extreme f.stop.pivot.extreme xs
```

### [follows_of_links](NEW4/ChanExplore/ParsePens.lean#L270) — 已证

```lean
private theorem follows_of_links {p q : Pen P} (h : links p q) : follows p q
```

### [parsePens_follows](NEW4/ChanExplore/ParsePens.lean#L277) — 已证

```lean
theorem parsePens_follows (r : PenRule) (bars : List (MergedBar P)) (tie : PenTiePolicy) :
    (parsePens r bars tie).IsChain follows
```

### [parsePens_T1](NEW4/ChanExplore/ParsePens.lean#L281) — 已证

```lean
theorem parsePens_T1 (r : PenRule) (bars : List (MergedBar P)) (tie : PenTiePolicy)
    (d : Dir) (f : Pen P) (xs : List (Pen P)) (i j : Nat)
    (hs : (f :: xs) <:+: parsePens r bars tie) (hr : f.dir ≠ d) :
    observeBreak d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs =
      scanMain d f.start.pivot.extreme f.stop.pivot.extreme xs
```
