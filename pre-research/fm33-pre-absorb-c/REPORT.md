# FM-33 前置预研：M4a/M4b 审计三改与延拓稳定（`fm33-pre-absorb-c`）

## 结论一句话

三处审计整改（并列笔处置 `mark`、A1 无并列前提放宽与第 79 课上图推论、`lake build --wfail` 零警告）与新定理 **C1**、**B3**（无并列）、**B3′**（允许任意并列）全部经 Lean 内核证毕，且在新 `mark` 下 **A2 / A3 / A4 / B1 均不再需要无并列前提**，第 79 课五组求值在 M4a/M4b 下均保持不变。

---

## 1. 改动前后的定义对照

### 1.1 改一：`ChanExplore/Absorb.lean` 中 `mark` 的并列笔处置

**改动前**（`fm33-pre-absorb-b/NEW4/ChanExplore/Absorb.lean:17-23`）：

```lean
def mark (d : Dir) (tip L : P) (i last : Nat) : List (Pen P) → Nat
  | [] => last
  | p :: ps =>
    if p.dir ≠ d ∧ p.start.pivot.extreme ≠ tip then
      if advances d.flip L p.stop.pivot.extreme then last
      else mark d tip p.stop.pivot.extreme (i+1) i ps
    else mark d tip L (i+1) last ps
```

**改动后**（`fm33-pre-absorb-c/NEW4/ChanExplore/Absorb.lean:17-25`）：

```lean
def mark (d : Dir) (tip L : P) (i last : Nat) : List (Pen P) → Nat
  | [] => last
  | p :: ps =>
    if p.dir ≠ d then
      if p.start.pivot.extreme ≠ tip ∧ advances d.flip L p.stop.pivot.extreme then last
      else if advances d L p.stop.pivot.extreme ∨ p.stop.pivot.extreme = L then
        mark d tip p.stop.pivot.extreme (i+1) i ps
      else mark d tip L (i+1) last ps
    else mark d tip L (i+1) last ps
```

**语义变化**：遇到 `p.dir ≠ d` 且起于 `tip` 的并列笔时，仍不算命中；若其终点被当前基准 `L` 包住（`advances d L e ∨ e = L`），照样并入并抬高 `L`、推进 `last`（与 `fracIdx` 基准演进完全对齐）；若其终点越过 `L`（`advances d.flip L e`），则原样留下、不改 `L` 与 `last`。`cutAt`、`reduce`、`breakPure`、`atTime`、`winner`、`walk`、`trace` 与 `AbsorbB.lean` 全部定义均未改动。

### 1.2 改三：清除 `--wfail` 三处警告

1. `ChanExplore/ByTime.lean`：新增 `module` 桥接文件 `ChanExplore/ListInfix.lean`（`module` + `public import Mathlib.Data.List.Infix`），`ByTime.lean` 改为 `import ChanExplore.ListInfix`，消除非 `module` 文件直接导入 Mathlib 的警告。
2. `ChanTest/AbsorbEval.lean`：新增 `module` 桥接文件 `ChanTest/RatOrder.lean`（`module` + `public import Mathlib.Algebra.Order.Ring.Rat`），`AbsorbEval.lean` 改为 `import ChanTest.RatOrder`，消除同类警告。
3. `ChanExplore/Position.lean:70`：`simp only [gate,ite_false]` 改为 `simp only [gate]`，消除未使用 `simp` 参数警告。

---

## 2. 定理总表、陈述原文与相对底本变化

全部 **86** 条公开定理（含辅助引理与内核见证）均已证，无 `sorry`、无未证定理、无被否定目标。下表汇总核心定理与见证；标 **【新】** 为新增，**【变】** 为陈述相对底本变化，**【同】** 为陈述与底本逐字相同。

| 编号 / 名称 | 所在模块 | 状态 | 相对底本 | 说明 |
|---|---|---|---|---|
| **C1** | `ChanExplore.AbsorbProof` | 已证 | 【新】 | 无 `noTie` 前提，证 `c.extra + 2 ≤ k` 且确认笔保留于 `(c.apply xs)[k - c.extra]?` |
| `cutAt_exists` / `reduce_exists` | `ChanExplore.AbsorbProof` | 已证 | 【新】 | 仅凭 `links` 与 `f.dir ≠ d`（无 `noTie`）即证 `cutAt` 与 `reduce` 必为 `some` |
| **A1_forward** | `ChanExplore.AbsorbProof` | 已证 | 【变】 | `noTie` 放宽为仅管命中前（含命中笔）：`noTie d f.start.pivot.extreme (xs.take k)` |
| **A1_reverse** | `ChanExplore.AbsorbProof` | 已证 | 【变】 | `noTie` 放宽为 `noTie d f.start.pivot.extreme (xs.take (c.extra + j))`，存在性由 `reduce_exists` 单独保底，结论补齐同一原始笔 `(c.apply xs)[2]? = (f::xs)[c.extra+j]?` |
| **A2** | `ChanExplore.AbsorbProof` | 已证 | 【变】 | **去掉 `noTie` 前提**（严格加强） |
| **A3** | `ChanExplore.AbsorbProof` | 已证 | 【变】 | **去掉 `noTie` 前提**（严格加强；仍保留 `geometry d`） |
| **A4** | `ChanExplore.AbsorbProof` | 已证 | 【变】 | **去掉 `noTie` 前提**（新 `mark` 下幂等性对含并列链无条件成立；旧反例 `10,4,10,6,8,5,9,7,8,4` 现已幂等） |
| **A5** | `ChanExplore.AbsorbProof` | 已证 | 【同】 | M4a 延拓稳定，新定义下原样编过 |
| **B1** | `ChanExplore.AbsorbBProof` | 已证 | 【变】 | **去掉 `noTie` 前提**（随 A2 严格加强） |
| **B2** | `ChanExplore.AbsorbBProof` | 已证 | 【同】 | 确认笔特征合并区间等式，原样编过 |
| `stable_of_anchored` / `observed_anchor` / `L1` / `L2` | `ChanExplore.AbsorbBStable` | 已证 | 【同】 | 全部原样编过 |
| **B3**（无并列） | `ChanExplore.AbsorbBStable` | 已证 | 【新】 | 去掉 `anchored` 前提，仅需 `IsChain links`、`∀ d, geometry d`、`(starts pens).Nodup` |
| **B3′**（`B3_ties`，允许并列） | `ChanExplore.AbsorbBStableTies` | 已证 | 【新】 | **完全去掉无并列前提**，仅需 `IsChain links` 与 `∀ d, geometry d`；核心由 `rewrite_tail_no_winner` 证明每次 `sweep` 改写时旧约化列必无已确认段（`winner 0 0 qsX = none`） |
| `tied_three` / `skew_three` / `short_impossible` | `ChanTest.AbsorbBoundary` | 已证 | 【同】 | 两条边界见证与短链引理在新定义下原样通过 |
| **B4** / `lower_edges` / `retraction` | `ChanTest.AbsorbBWitness` | 已证 | 【同】 | 下图端点非极值与回缩见证原样通过 |
| `tiedPath_old_absorbed` / `tied_L1_fails` / `tied_L1_fails_no_second_winner` | `ChanTest.AbsorbBWitness` | 已证 | 【变】 | 旧 `tiedPath` 因并列笔被包含而被吸收，长度变为 `4→3`（不再违背 L1 的 `≤4` 界）；改用越过 `L` 的未吸收并列例 `tiedPathOut = [11,3,6,2,10,2,11,2,12,3,13,4,12]` 重证 L1 失效（`8→7`），并内核见证其仍满足 `winner = none` 与 B3′ 稳定 |
| `a5_min_regression` / `a5_real_exact` / `a5_real_regression` / `a5_real_chain_regression` | `ChanTest.AbsorbRegression` | 已证 | 【新】 | 审计 A5 两例的内核回归见证（最小例 + 真实 `klineNormalize`/`parsePens` 例） |
| `a4_old_counterexample_now_idem` | `ChanTest.AbsorbRegression` | 已证 | 【新】 | 审计 A4 旧反例在新 `mark` 下变为幂等（`extra: 2→0`, `stop: 6→6`） |
| `upper79_exact` / `lesson79_upper_A1` | `ChanTest.AbsorbRegression` | 已证 | 【新】 | 第 79 课上图真实笔列在 `drop 3` 处满足放宽后的 `noTie (xs.take 4)`（且 `¬ noTie xs`），并直接套用 `A1_forward` 得到结论（内核验证） |

### 2.1 核心定理 Lean 陈述原文

#### `ChanExplore/AbsorbProof.lean`

```lean
theorem cutAt_exists (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat)
    (ch : (f::xs).IsChain links) (hr : f.dir ≠ d) :
    ∃ c, cutAt d f xs k = some c
```

```lean
theorem reduce_exists (d : Dir) (f : Pen P) (xs : List (Pen P))
    (ch : (f::xs).IsChain links) (hr : f.dir ≠ d) :
    ∃ c, reduce d f xs = some c
```

```lean
theorem C1 (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat)
    (ch : (f::xs).IsChain links) (hr : f.dir ≠ d)
    (hit : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs = some k) :
    ∃ c, reduce d f xs = some c ∧ c.extra + 2 ≤ k ∧
      ∃ t, (c.apply xs)[k - c.extra]? = some t ∧ (f::xs)[k]? = some t
```

```lean
theorem A1_forward (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat)
    (ch : (f::xs).IsChain links) (hr : f.dir ≠ d)
    (nt : noTie d f.start.pivot.extreme (xs.take k))
    (hit : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs = some k) :
    ∃ c, reduce d f xs = some c ∧ k = c.extra+2 ∧
      mainIdx d c.head.start.pivot.extreme c.head.stop.pivot.extreme 1 (xs.drop c.extra) = some 2 ∧
      ∃ t, (c.apply xs)[2]? = some t ∧ (f::xs)[k]? = some t
```

```lean
theorem A1_reverse (d : Dir) (f : Pen P) (xs : List (Pen P)) (c : Cut P) (j : Nat)
    (ch : (f::xs).IsChain links) (hr : f.dir ≠ d)
    (rc : reduce d f xs = some c)
    (nt : noTie d f.start.pivot.extreme (xs.take (c.extra + j)))
    (main : mainIdx d c.head.start.pivot.extreme c.head.stop.pivot.extreme 1 (xs.drop c.extra) = some j) :
    j = 2 ∧ fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs = some (c.extra+j) ∧
      ∃ t, (c.apply xs)[2]? = some t ∧ (f::xs)[c.extra+j]? = some t
```

```lean
theorem A2 (d : Dir) (f : Pen P) (xs : List (Pen P)) (c : Cut P)
    (ch : (f::xs).IsChain links) (hg : geometry d (f::xs)) (hr : f.dir ≠ d)
    (rc : reduce d f xs = some c) :
    (c.apply xs).IsChain links ∧ geometry d (c.apply xs) ∧ c.head.dir = f.dir
```

```lean
theorem A3 (d : Dir) (f : Pen P) (xs : List (Pen P)) (c : Cut P)
    (ch : (f::xs).IsChain links) (hg : geometry d (f::xs)) (hr : f.dir ≠ d)
    (rc : reduce d f xs = some c) :
    ∃ n, pushPens d 1 [elem f 0] (xs.take c.extra) = [n] ∧ n.range = c.head.range
```

```lean
theorem A4 (d : Dir) (f : Pen P) (xs : List (Pen P)) (c : Cut P)
    (ch : (f::xs).IsChain links) (hr : f.dir ≠ d)
    (rc : reduce d f xs = some c) :
    reduce d c.head (xs.drop c.extra) = some ⟨c.head,0⟩
```

```lean
theorem A5 (pens : List (Pen P)) (k start : Nat) :
    confirmedRows (trace (pens.take k) start) <+: confirmedRows (trace pens start)
```

#### `ChanExplore/AbsorbBProof.lean`

```lean
theorem B1 (d : Dir) (f : Pen P) (xs : List (Pen P)) (c : Cut P) (k : Nat)
    (ch : (f::xs).IsChain links) (hg : geometry d (f::xs)) (hr : f.dir ≠ d)
    (rc : reduce d f xs = some c) :
    let qs := (reduceB c (some .noGap) k xs).1
    qs.IsChain links ∧ geometry d qs ∧ qs.head?.map Pen.dir = some f.dir
```

```lean
theorem B2 (d : Dir) (a : Pen P) (xs : List (Pen P)) (i : Nat)
    (ch : (a::xs).IsChain links) (hg : geometry d (a::xs)) (hr : a.dir ≠ d) :
    ∃ n, pushPens d (i+1) [elem a i] (xs.take (sweep a xs).extra) = [n] ∧
      n.range = (sweep a xs).head.range
```

#### `ChanExplore/AbsorbBStable.lean`

```lean
theorem anchored_of_good (ps : List (Pen P)) (fuel : Nat)
    (ch : ps.IsChain links) (hg : ∀ d, geometry d ps) (nd : (starts ps).Nodup) :
    anchored ps fuel
```

```lean
theorem B3 (pens : List (Pen P)) (k start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d, geometry d pens) (nd : (starts pens).Nodup) :
    confirmedRows (traceB (pens.take k) start) <+: confirmedRows (traceB pens start)
```

#### `ChanExplore/AbsorbBStableTies.lean`

```lean
theorem sweep_dichotomy (a : Pen P) (xs z : List (Pen P)) :
    sweep a (xs ++ z) = sweep a xs ∨
      let c := sweep a xs
      let rem := xs.drop c.extra
      rem = [] ∨ ∃ x y z', rem = [x] ∧ z = y :: z' ∧ c.head.range.contains y.range
```

```lean
theorem rewrite_tail_no_winner (d : Dir) (tip : P) (u0 : Pen P) (mid : List (Pen P))
    (s cX : Pen P) (rem : List (Pen P))
    (hu : u0.dir ≠ d) (hs : s.dir = d) (hcX : cX.dir ≠ d)
    (hs_stop : s.stop.pivot = cX.start.pivot)
    (hs_not : advances d tip s.stop.pivot.extreme = false)
    (hs_ne : cX.start.pivot.extreme ≠ tip)
    (hsk : skips d tip u0.stop.pivot.extreme mid)
    (hrem : rem = [] ∨ ∃ x, rem = [x] ∧ x.dir = d ∧ advances d cX.start.pivot.extreme x.stop.pivot.extreme = false)
    (ch : (u0 :: (mid ++ s :: cX :: rem)).IsChain links)
    (hg : ∀ d', geometry d' (u0 :: (mid ++ s :: cX :: rem))) :
    winner 0 0 (u0 :: (mid ++ s :: cX :: rem)) = none
```

```lean
theorem walkB_stable (pos : Nat → Nat) {xs ys : List (Pen P)} (f g : Nat)
    (hp : xs <+: ys) (hf : f ≤ g)
    (chY : ys.IsChain links) (hgY : ∀ d, geometry d ys) :
    confirmedRows (walkB pos xs f) <+: confirmedRows (walkB pos ys g)
```

```lean
theorem B3_ties (pens : List (Pen P)) (k start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d, geometry d pens) :
    confirmedRows (traceB (pens.take k) start) <+: confirmedRows (traceB pens start)
```

#### `ChanTest/AbsorbBoundary.lean`、`ChanTest/AbsorbBWitness.lean`、`ChanTest/AbsorbRegression.lean`

```lean
theorem tied_three : inspect [2,1,2,0] = some (none,none,some 2,true,true,false) := by decide
theorem skew_three : inspect [4,2,1,3] = some (some .noGap,none,none,true,false,true) := by decide
theorem B4 : endpoint = some (3,10,none,Dir.up,some 8,8,9) ∧ (8 : Int) < 9 := by exact ⟨rfl,by decide⟩
theorem tiedPath_old_absorbed :
    (nextPens (tiedPath.take 11)).length = 4 ∧ (nextPens tiedPath).length = 3 ∧
    ¬ nextPens (tiedPath.take 11) <+: nextPens tiedPath := by decide
theorem tied_L1_fails :
    (nextPens (tiedPathOut.take 11)).length = 8 ∧ (nextPens tiedPathOut).length = 7 ∧
    ¬ nextPens (tiedPathOut.take 11) <+: nextPens tiedPathOut := by decide
theorem tied_L1_fails_no_second_winner :
    winner 0 0 (nextPens (tiedPathOut.take 11)) = none ∧
    confirmedRows (traceB (tiedPathOut.take 11) 0) <+: confirmedRows (traceB tiedPathOut 0) := by decide
theorem a5_min_regression :
    winInfo a5Min = some (3, some 4, 2, 3, 1, true) := by decide
theorem a5_real_exact :
    (rawBarsInt [0,6,2,10,4,10,6,8,5,7,3]).length = 43 ∧
    penSummary a5Real = expectedSummary .up [0,6,2,10,4,10,6,8,5,7,3] := by decide
theorem a5_real_regression :
    winInfo a5Real = some (3, some 4, 2, 40, 24, true) := by decide
theorem a5_real_chain_regression :
    winInfo a5RealChain = some (3, some 4, 2, 10, 6, true) := by decide
theorem a4_old_counterexample_now_idem :
    reduceTwice .up a4Old = some (2, 6, 0, 6) := by decide
theorem upper79_exact :
    (rawBarsInt [9,5,8,4,12,5,9,7,11,4,6,1]).length = 47 ∧
    penSummary upper79 = expectedSummary .down [9,5,8,4,12,5,9,7,11,4,6,1] := by decide
theorem lesson79_upper_A1 :
    ∃ f xs, upper79.drop 3 = f :: xs ∧
      (f :: xs).IsChain links ∧
      f.dir ≠ .down ∧
      fracIdx .down f.start.pivot.extreme f.stop.pivot.extreme 1 xs = some 4 ∧
      noTie .down f.start.pivot.extreme (xs.take 4) ∧
      ¬ noTie .down f.start.pivot.extreme xs ∧
      (∃ c, reduce .down f xs = some c ∧ 4 = c.extra + 2 ∧
        mainIdx .down c.head.start.pivot.extreme c.head.stop.pivot.extreme 1 (xs.drop c.extra) = some 2 ∧
        ∃ t, (c.apply xs)[2]? = some t ∧ (f :: xs)[4]? = some t)
```

> 注：Mathlib 的 `LinearOrder ℚ` 依赖 `Classical.choice`，无法在 Lean 内核中归约 `decide`。`ChanTest/AbsorbRegression.lean` 的 `rawBarsInt` 将 `AbsorbEval.rawBars` 全部有理点 K 线同乘 4（严格保序消去 `/4`、`/2` 分母），直接送入受检 `klineNormalize ⟨.up⟩` 与 `parsePens oldPenRule` 生成真实笔列，经 Lean 内核 `decide` 认证全部解析顶点与定理前提；并在 `drafts/RatSanity.lean` 中对原 `ℚ` 管线做了对照复核，结果完全一致。

---

## 3. 回归见证与五组求值实际输出

### 3.1 第 79 课五组输入求值（结果与要求完全一致）

**M4a**（`./run lake env lean ChanTest/AbsorbEval.lean`，见 `eval-m4a.log`）：

```text
上图 raw=47 pens=11 exact=true rows=[(0, 3, some 4, 3), (3, 8, some 2, 3), (8, 11, none, 3)]
下图 raw=47 pens=11 exact=true rows=[(0, 3, some 4, 3), (3, 8, some 2, 3), (8, 11, none, 3)]
下图改 raw=47 pens=11 exact=true rows=[(0, 3, some 4, 3), (3, 8, some 2, 3), (8, 11, none, 3)]
上图去并列甲 raw=47 pens=11 exact=true rows=[(0, 3, some 4, 3), (3, 8, some 2, 3), (8, 11, none, 3)]
上图去并列乙 raw=47 pens=11 exact=true rows=[(0, 3, some 4, 3), (3, 8, some 2, 3), (8, 11, none, 3)]
```

**M4b**（`./run lake env lean ChanTest/AbsorbBEval.lean`，见 `eval-m4b.log`）：

```text
上图 raw=47 pens=11 exact=true rows=[(0, 3, some 4, 3), (3, 8, some 2, 3), (8, 11, none, 3)]
下图 raw=47 pens=11 exact=true rows=[(0, 3, some 4, 3), (3, 10, none, 3)]
下图改 raw=47 pens=11 exact=true rows=[(0, 3, some 4, 3), (3, 8, some 2, 3), (8, 11, none, 3)]
上图去并列甲 raw=47 pens=11 exact=true rows=[(0, 3, some 4, 3), (3, 8, some 2, 3), (8, 11, none, 3)]
上图去并列乙 raw=47 pens=11 exact=true rows=[(0, 3, some 4, 3), (3, 8, some 2, 3), (8, 11, none, 3)]
```

### 3.2 `ℚ` 对照复核（`./run lake env lean ../drafts/RatSanity.lean`，见 `rat-sanity.log`）

```text
a5Real (Rat) pens=10 winInfo=some (3, some 4, 2, 10, 6, true)
upper79 (Rat) drop3 hit=some 4 reduce=some (2, 4, 9) noTie4=true noTieAll=false
```

### 3.3 B3′ 探索搜索（`./run lake env lean --run ../drafts/SearchB3Ties.lean`）

在证明 `B3_ties` 前先运行小价位穷举与定向搜索：

```text
Exhaustive maxP=3 numPens=10: checked=8997 counterexample=none
Exhaustive maxP=4 numPens=9: checked=48620 counterexample=none
Random samples=3000 maxP=4 len=16: multiSeg=19 l1Breaks=58 confOnRewrite=0 counterexample=none
Random samples=3000 maxP=5 len=18: multiSeg=135 l1Breaks=87 confOnRewrite=0 counterexample=none
Targeted samples=5000: l1Breaks=3218 confOnRewrite=0 counterexample=none
```

全部 3,218 例定向触发 `sweep` 重写且旧约化长 `> 4` 的样本中，`confOnRewrite = 0`（无一例在旧约化列上产生第二段已确认段），直接指向了 `rewrite_tail_no_winner` 的严格证明路线。

---

## 4. 构建、公理检查与 `Chan/Defs` 摘要比对

### 4.1 构建命令与结果（删除全部新增/修改模块产物后冷编译）

| 命令 | 退出码 | 结果摘要 |
|---|---|---|
| `./run lake build --wfail --no-ansi` | 0 | 3,688 jobs，**0 警告**（见 `build-wfail.log`） |
| `./run lake build --no-ansi` | 0 | 3,688 jobs，**0 警告**（见 `build.log`） |
| `./run lake env lean ../drafts/CheckAxioms.lean` | 0 | 86 条公开定理逐条 `#print axioms` 写入 `AXIOMS.log` |
| `./run lake env lean ChanTest/AbsorbEval.lean` | 0 | M4a 五组输出见 `eval-m4a.log` |
| `./run lake env lean ChanTest/AbsorbBEval.lean` | 0 | M4b 五组输出见 `eval-m4b.log` |
| `./run lake env lean ../drafts/RatSanity.lean` | 0 | `ℚ` 管线对照见 `rat-sanity.log` |

### 4.2 `AXIOMS.log` 摘要与关键词卫生

- `AXIOMS.log` 共 **86** 条公开定理（`AbsorbProof` 30 条、`AbsorbBProof` 10 条、`AbsorbBStable` 24 条、`AbsorbBStableTies` 6 条、`AbsorbBoundary` 3 条、`AbsorbBWitness` 6 条、`AbsorbRegression` 7 条）。
- 全部 86 条公理均为 `{propext, Classical.choice, Quot.sound}` 的子集，无任何 `sorryAx`、自定义公理或 `Lean.ofReduceBool`。
- 对全部 12 个新增/修改文件（`ListInfix`, `ByTime`, `Position`, `Absorb`, `AbsorbProof`, `AbsorbBProof`, `AbsorbBStable`, `AbsorbBStableTies`, `RatOrder`, `AbsorbEval`, `AbsorbBWitness`, `AbsorbRegression`）检索 `sorry|admit|axiom|native_decide|partial|unsafe|implemented_by|extern|opaque|ofReduceBool|trustCompiler`：**0 命中**。

### 4.3 `Chan/Defs` 摘要比对与工作树增量

- 对 `/Volumes/AgentStorage/fm/tmp/2296-new4/NEW4/Chan/Defs` 与本树 `NEW4/Chan/Defs` 各自按相对路径排序逐文件取 SHA-256（各 **27** 个文件）：`cmp Defs.original.sha256 Defs.copy.sha256` 退出码 0，`diff -rq` 无输出，**零字节改动**。
- 相对底本 `fm33-pre-absorb-b/NEW4` 的全部变更仅限 `ChanExplore/` 与 `ChanTest/`（8 个修改文件 + 4 个新增文件）：
  - 修改：`ChanExplore/{Absorb,AbsorbProof,AbsorbBProof,AbsorbBStable,ByTime,Position}.lean`、`ChanTest/{AbsorbEval,AbsorbBWitness}.lean`
  - 新增：`ChanExplore/{ListInfix,AbsorbBStableTies}.lean`、`ChanTest/{RatOrder,AbsorbRegression}.lean`
- 开工前 `df -h /Volumes/AgentStorage` 可用 13 GiB（≥ 6 GiB）；交付目录 `du -sh /Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c` 为 **79 MiB**（复用只读 `.lake/packages` 符号链接 + APFS 克隆，远低于 3 GiB 上限）。未触碰任何 Git 分支、远端、PR、票或其他并行目录。

---

## 5. 收尾时刻与接续指引

- **收尾核对时刻（`date -u`）**：`Fri Dec  4 00:09:19 UTC 2026`（远早于硬性截止 `UTC 2026-12-04 02:30`）。
- **未完成事项**：无。改一（含 C1 与两例回归见证）、改二（含 `reduce_exists` 与第 79 课上图内核推论）、其余定理重编与 A4 去无并列重核、改三（`--wfail` 零警告）、B3、B3′ 全部完成且通过冷编译与公理审计。
- **接续指引**：
  1. 若后续要将本树探索结论对接回 `parsePens`（例如与 `fm33-pre-parsepens` 的 `ParsePens.lean` 合并），`parsePens_T2_preconditions` 已直接提供 `IsChain links ∧ ∀ d, geometry d`，可**无附加前提**直接调用 `B3_ties` 推出真实 `parsePens` 输出上 M4b 的延拓稳定性。
  2. 独立审计复核可直接在本树外只读克隆后运行 `./run lake build --wfail`、`./run lake env lean ../drafts/CheckAxioms.lean` 及 `Chan/Defs` SHA-256 比对。
