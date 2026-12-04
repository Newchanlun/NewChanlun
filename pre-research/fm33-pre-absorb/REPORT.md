# FM-33 第三问：收缩首笔

**五组真实 K 线输入都给出 0→3、3→8、8→11；无并列时，原列纯分型闭式和约化列主线闭式命中同一根原笔。A1 至 A5 已证，新增的边界反例尚未通过内核。**

## 实际模型与结论

- 受检方向为旧段方向 d。after = f::xs；f 的下标为 0，fracIdx 和 mainIdx 在 xs 上从 1 开始数。所以确认下标 4、2 对应读入分界后 5、3 根笔，不是只读取 4、2 根。extra 是净减少的笔数，不是被选中的反向笔的根数。
- Pen 自带 stop.previous = some start.pivot。不能原封不动拼接两个 RetainedFractal：splice? 保留首笔完整 start 与末笔完整 stop.pivot，重接 previous 并验证异型、位置至少隔 3；splice_ready 及 cut_located 证明在定理使用的链上构造成功。不是重新对合成笔做 parsePens/ValidPenPair 认证。
- 对并列选择题面文字：起于 tip 的反向笔既不并入也不命中。所给 Python 第二个 if 未排除并列，内包或等端并列时可能并入；此处没有把两种约定当作同一模型。闭式 fracIdx 仍原样使用，包括它自己的并列时基准更新；因此无并列前提有实质作用。
- 划分用实际 observeBreakFractal，保留 segmentBreak 的入口门；按 ByTime 的前缀先后和同刻最短合格块选赢家。有缺口时不收缩。只用当时前缀冻结处方，再把处方作用于整段剩余输入。首笔收缩造成的坐标差只计入下一段一次。Row.seg 是约化段；要查原始顶点须用 seg.firstPen 和 endVertex，不能使用 Segment.penSpan 的右端代替原终点。
- A1 正向给出 reduce 成功、k = extra + 2、约化主线恰中 2，以及两个 getElem? 都返回同一个完整 Pen。逆向也涵盖原列未确认时 reduce 不改输入的分支。**两个闭式的 A1 不需要 geometry**：交替性已由 links 和 Pen 的构造保证。要把此结论移到真实分型观察器，使用旧 T2 的 geometry；约化主线侧可用 A2、dir_next 与旧 T1。此处未另立这条观察器组合定理。
- A2 在题定前提下证明共端链、反向笔的端点几何以及首方向均保留。A3 比较的是区间，不要求 FeatureElem 的来源跨度等于 Pen：在收缩前缀上顺序调用真实 pushFeature，最终栈中恰一项且区间相等。A4 的第二份处方保留同一完整首笔、extra=0。A5 对任意笔列与起点比较整条已确认 Row 前缀（含段、原终点与时钟）；confirmIdx 仅在闭段分支赋 some。

## 第 79 课求值（eval.log 原样）

各行四元组是（原起点、原终点、分界后零基确认下标、约化段笔数）。exact 逐笔比较真实解析的方向和两端价格。乙组按本次输入第六个顶点 11，而不是旧夹具的 12。
```
上图 raw=47 pens=11 exact=true rows=[(0, 3, some 4, 3), (3, 8, some 2, 3), (8, 11, none, 3)]
下图 raw=47 pens=11 exact=true rows=[(0, 3, some 4, 3), (3, 8, some 2, 3), (8, 11, none, 3)]
下图改 raw=47 pens=11 exact=true rows=[(0, 3, some 4, 3), (3, 8, some 2, 3), (8, 11, none, 3)]
上图去并列甲 raw=47 pens=11 exact=true rows=[(0, 3, some 4, 3), (3, 8, some 2, 3), (8, 11, none, 3)]
上图去并列乙 raw=47 pens=11 exact=true rows=[(0, 3, some 4, 3), (3, 8, some 2, 3), (8, 11, none, 3)]

```

## 边界与交接

有并列：底本已证 tied_minimal_slice，在 [2,1,2,0] 原闭式主线命中、分型不命中；本模型不命中时是恒等约化。去掉 geometry：已证闭式 A1 不会失效，需检查的是实际观察器。新增草稿以 [4,2,1,3]（分型方向依次下、上、下）检验分型观察器与闭式的分离。两条新见证 inspect 的字段类型推断未通过，不能报告为内核反例；下一步给 lambda 形参加 Pen Int 注解，重跑两条 decide 与最短性引理 short_impossible，再移回 ChanTest。草稿 drafts/AbsorbBoundary.lean 与失败日志 drafts/boundary-build.log 均保留。到时停止证明，收尾只隔离未通过的草稿、核对默认构建及制作交付。未运行其他穷举。

## 构建与溯源

工作目录由 fm33-pre-stability/NEW4 经 APFS 克隆得到，复用只读 packages；开始可用 14 GiB，收尾目录约 63 MiB。命令 `./run lake build`，默认构建成功（3668 jobs，含缓存）。独立求值：`./run lake env lean ChanTest/AbsorbEval.lean`。最终警告三类：原 ByTime 的 Mathlib 模块导入提示、原 Position:70 的 unused simp argument、新 AbsorbEval 的 Rat 模块导入提示。AXIOMS.log 是 19 条新定理逐条 #print axioms 的输出，均为 propext、Classical.choice、Quot.sound 的子集。分别在 2296-new4/NEW4 与本 NEW4 枚举 Chan/Defs 全部文件生成相对路径 SHA-256 清单（Defs.original.sha256、Defs.copy.sha256），cmp 成功，27 项相同。

## 定义原文（ChanExplore/Absorb.lean）

```lean
import ChanExplore.ByTime
import ChanExplore.Compare
import ChanExplore.RawMain

namespace FM33.Absorb
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type _} [LinearOrder P]

/-- 用原首笔的起分型和末笔的止分型重接 previous；保留两端原 K 线出处。 -/
def splice? (f p : Pen P) : Option (Pen P) :=
  if h : f.start.pivot.kind ≠ p.stop.pivot.kind ∧
      f.start.pivot.first + 3 ≤ p.stop.pivot.first then
    some ⟨f.start, ⟨p.stop.pivot, some f.start.pivot, by simpa using h⟩, rfl⟩
  else none

/-- 扫描已见的确认前缀。i 是下一笔在 f::xs 中的零基位置；0 表示没有并入。 -/
def mark (d : Dir) (tip L : P) (i last : Nat) : List (Pen P) → Nat
  | [] => last
  | p :: ps =>
    if p.dir ≠ d ∧ p.start.pivot.extreme ≠ tip then
      if advances d.flip L p.stop.pivot.extreme then last
      else mark d tip p.stop.pivot.extreme (i+1) i ps
    else mark d tip L (i+1) last ps

/-- 冻结并入处方。extra 是删掉的净笔数；一份处方也能作用在同前缀的更长输入上。 -/
structure Cut (P : Type _) [LinearOrder P] where
  head : Pen P
  extra : Nat
  deriving DecidableEq

def Cut.apply (c : Cut P) (xs : List (Pen P)) := c.head :: xs.drop c.extra

def cutAt (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat) : Option (Cut P) := do
  let j := mark d f.start.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k)
  if j = 0 then return ⟨f,0⟩
  let p ← (f::xs)[j]?
  let g ← splice? f p
  return ⟨g,j⟩

/-- k 以 after = f::xs 为零基，xs.take k 包含命中笔；未确认时不改写。 -/
def reduce (d : Dir) (f : Pen P) (xs : List (Pen P)) : Option (Cut P) :=
  match fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs with
  | none => some ⟨f,0⟩
  | some k => cutAt d f xs k

/-- 判候选走实际分型观察器，而非假定所有输入都满足闭式所需的 geometry。 -/
def breakPure (d : Dir) (before after : List (Pen P)) : Option SegTermKind :=
  match (stdFeatureSeq d (featureSeq d before)).getLast?, after with
  | some l, f::s::t::rest =>
    if f.dir = d || s.dir ≠ d || t.dir = d || !decide (overlapsList f.range [s.range,t.range])
      then none
    else
      let tip := f.start.pivot.extreme
      if !advances d (if d = .up then l.range.hi else l.range.lo) tip then none
      else
        let m := elem f before.length
        let mode := if hasFeatureGap l m then SegTermKind.secondFractal else SegTermKind.noGap
        observeBreakFractal d mode tip f.stop.pivot.extreme (before.length+1) [m] [] false false (s::t::rest)
  | _, _ => none

/-- firstPen 为原笔下标；段内笔记录是约化后的，原终点需读 endVertex。 -/
structure Row (P : Type _) [LinearOrder P] where
  seg : Segment P
  endVertex : Nat
  confirmIdx : Option Nat
  deriving DecidableEq

structure Win (P : Type _) [LinearOrder P] where
  row : Row P
  size : Nat
  cut : Cut P

def sizes (n : Nat) := (List.range ((n-1)/2)).map (fun j => 3+2*j)

def atTime (i carry : Nat) (ps : List (Pen P)) : Option (Win P) := do
  let a ← ps.head?
  (sizes ps.length).findSome? fun n => do
    let chunk := ps.take n
    let after := ps.drop n
    let r ← breakPure a.dir chunk after
    let s ← segmentOfPens i (some r) chunk
    let f ← after.head?
    let k := after.length - 1
    let c ← if r = .noGap then cutAt a.dir f after.tail k else some ⟨f,0⟩
    return ⟨⟨s,i+carry+n,some k⟩,n,c⟩

def winner (i carry : Nat) (ps : List (Pen P)) :=
  ps.inits.findSome? (atTime i carry)

def openRow (i carry : Nat) (ps : List (Pen P)) : Option (Row P) :=
  (sizes ps.length).reverse.findSome? fun n =>
    (segmentOfPens i none (ps.take n)).map (fun s => ⟨s,i+carry+n,none⟩)

def walk (i carry : Nat) (ps : List (Pen P)) : Nat → List (Row P)
  | 0 => []
  | fuel+1 =>
    match winner i carry ps with
    | none => (openRow i carry ps).toList
    | some w => w.row :: walk w.row.endVertex w.cut.extra
        (w.cut.apply (ps.drop (w.size+1))) fuel

def trace (pens : List (Pen P)) (start : Nat) :=
  let ps := pens.drop start
  walk start 0 ps ps.length

end FM33.Absorb

```

## 全部新定理陈述原文（以下 19 条均已证）


```lean
theorem pen_sep (p : Pen P) :
    p.start.pivot.kind ≠ p.stop.pivot.kind ∧ p.start.pivot.first+3 ≤ p.stop.pivot.first :=
  p.stop.separated p.start.pivot (by simp [p.linked])
#print axioms pen_sep

theorem dir_next {a b : Pen P} (h : links a b) : a.dir ≠ b.dir
```

```lean
theorem other_dir {a b d : Dir} (h : a ≠ b) (hd : a ≠ d) : b = d
```

```lean
theorem lift_stop (d : Dir) (a b : P) (h : advances d.flip a b ≠ true) :
    (if advances d a b then b else a) = b
```

```lean
theorem locate (d : Dir) (tip : P) (a : Pen P) (xs : List (Pen P)) (i k : Nat)
    (ch : (a::xs).IsChain links) (ha : a.dir ≠ d) (nt : noTie d tip xs)
    (hit : fracIdx d tip a.stop.pivot.extreme (i+1) xs = some k) :
    ∃ (pre : List (Pen P)) (b s t : Pen P) (tail : List (Pen P)),
      a::xs = pre ++ b::s::t::tail ∧ k = i+pre.length+2 ∧
      mark d tip a.stop.pivot.extreme (i+1) i (xs.take (k-i)) = i+pre.length ∧
      a.start.pivot.first ≤ b.start.pivot.first ∧ b.dir = a.dir ∧
      (b = a ∨ advances d tip b.stop.pivot.extreme = false) ∧
      mainIdx d tip b.stop.pivot.extreme 1 (s::t::tail) = some 2
```

```lean
theorem splice_ready (f b : Pen P) (hd : b.dir = f.dir)
    (le : f.start.pivot.first ≤ b.start.pivot.first) :
    ∃ g, splice? f b = some g ∧ g.start = f.start ∧ g.stop.pivot = b.stop.pivot
```

```lean
theorem cut_located (d : Dir) (f b s t : Pen P) (xs pre tail : List (Pen P)) (k : Nat)
    (eq : f::xs = pre ++ b::s::t::tail)
    (hm : mark d f.start.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k) = pre.length)
    (le : f.start.pivot.first ≤ b.start.pivot.first) (hd : b.dir = f.dir) :
    ∃ c, cutAt d f xs k = some c ∧ c.extra = pre.length ∧
      c.head.start = f.start ∧ c.head.stop.pivot = b.stop.pivot
```

```lean
theorem A1_forward (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat)
    (ch : (f::xs).IsChain links) (hr : f.dir ≠ d) (nt : noTie d f.start.pivot.extreme xs)
    (hit : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs = some k) :
    ∃ c, reduce d f xs = some c ∧ k = c.extra+2 ∧
      mainIdx d c.head.start.pivot.extreme c.head.stop.pivot.extreme 1 (xs.drop c.extra) = some 2 ∧
      ∃ t, (c.apply xs)[2]? = some t ∧ (f::xs)[k]? = some t
```

```lean
theorem idx_shift (d : Dir) (t b : P) (xs : List (Pen P)) (i : Nat) :
    mainIdx d t b (i+1) xs = (mainIdx d t b i xs).map Nat.succ ∧
    fracIdx d t b (i+1) xs = (fracIdx d t b i xs).map Nat.succ
```

```lean
theorem A1_reverse (d : Dir) (f : Pen P) (xs : List (Pen P)) (c : Cut P) (j : Nat)
    (ch : (f::xs).IsChain links) (hr : f.dir ≠ d) (nt : noTie d f.start.pivot.extreme xs)
    (rc : reduce d f xs = some c)
    (main : mainIdx d c.head.start.pivot.extreme c.head.stop.pivot.extreme 1 (xs.drop c.extra) = some j) :
    j = 2 ∧ fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs = some (c.extra+j)
```

```lean
theorem cap_fits (d : Dir) (p : Pen P) :
    fits d p ↔ advances d p.start.pivot.extreme p.stop.pivot.extreme = false
```

```lean
theorem A2 (d : Dir) (f : Pen P) (xs : List (Pen P)) (c : Cut P)
    (ch : (f::xs).IsChain links) (hg : geometry d (f::xs)) (hr : f.dir ≠ d)
    (nt : noTie d f.start.pivot.extreme xs) (rc : reduce d f xs = some c) :
    (c.apply xs).IsChain links ∧ geometry d (c.apply xs) ∧ c.head.dir = f.dir
```

```lean
theorem fold_before (d : Dir) (tip : P) (a : Pen P) (xs : List (Pen P)) (i k : Nat)
    (m : FeatureElem P) (hn : near d m.range = tip) (hf : far d m.range = a.stop.pivot.extreme)
    (ch : (a::xs).IsChain links) (ha : a.dir ≠ d) (nt : noTie d tip xs)
    (hg : geometry d xs) (hit : fracIdx d tip a.stop.pivot.extreme (i+1) xs = some k) :
    ∃ n, pushPens d (i+1) [m] (xs.take (k-(i+2))) = [n] ∧ near d n.range = tip ∧
      ((a::xs)[k-(i+2)]?).map (fun b => b.stop.pivot.extreme) = some (far d n.range)
```

```lean
theorem A3 (d : Dir) (f : Pen P) (xs : List (Pen P)) (c : Cut P)
    (ch : (f::xs).IsChain links) (hg : geometry d (f::xs)) (hr : f.dir ≠ d)
    (nt : noTie d f.start.pivot.extreme xs) (rc : reduce d f xs = some c) :
    ∃ n, pushPens d 1 [elem f 0] (xs.take c.extra) = [n] ∧ n.range = c.head.range
```

```lean
theorem third_fixed (d : Dir) (f s t : Pen P) (z : List (Pen P))
    (hs : s.dir = d) (ht : t.dir ≠ d) (nt : t.start.pivot.extreme ≠ f.start.pivot.extreme)
    (h : mainIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 (s::t::z) = some 2) :
    reduce d f (s::t::z) = some ⟨f,0⟩
```

```lean
theorem A4 (d : Dir) (f : Pen P) (xs : List (Pen P)) (c : Cut P)
    (ch : (f::xs).IsChain links) (hr : f.dir ≠ d) (nt : noTie d f.start.pivot.extreme xs)
    (rc : reduce d f xs = some c) :
    reduce d c.head (xs.drop c.extra) = some ⟨c.head,0⟩
```

```lean
theorem open_empty (i carry : Nat) (ps : List (Pen P)) :
    confirmedRows (openRow i carry ps).toList = []
```

```lean
theorem walk_stable (i carry f g : Nat) {xs ys : List (Pen P)}
    (hp : xs <+: ys) (fg : f ≤ g) :
    confirmedRows (walk i carry xs f) <+: confirmedRows (walk i carry ys g)
```

```lean
theorem A5 (pens : List (Pen P)) (k start : Nat) :
    confirmedRows (trace (pens.take k) start) <+: confirmedRows (trace pens start)
```

## 边界草稿陈述原文（未计入已证结果）

```lean
theorem tied_three : inspect [2,1,2,0] = some (none,none,some 2,true,true,false)
```

```lean
theorem skew_three : inspect [4,2,1,3] = some (some .noGap,none,none,true,false,true)
```

```lean
theorem short_impossible {P : Type _} [LinearOrder P] (d : Dir) (f : Pen P) (xs : List (Pen P))
    (ch : (f::xs).IsChain links) (hr : f.dir ≠ d) (h : xs.length ≤ 1) :
    let tip := f.start.pivot.extreme; let b := f.stop.pivot.extreme
    fracIdx d tip b 1 xs = none ∧ mainIdx d tip b 1 xs = none ∧
    observeBreakFractal d .noGap tip b 1 [elem f 0] [] false false xs = none
```
