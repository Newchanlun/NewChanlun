module

public import Chan.Proofs.PenBridge
public import Mathlib.Data.List.Infix

/-!
# 线段主配置证明模型与共享基础引理（#2517）

本模块为 `Chan.Defs.Base.segmentTrace .main` 的一般定理证明提供工作行对照模型与共享基础引理。

说明：
1. 本模块中的 `WorkCut`、`WorkRow`、`WorkWin`、`modelCutAt`、`modelAtTime`、`modelWinner`、`modelWalk`、
   `modelRowTrace`、`modelRunRows`、`modelSegmentTrace`：这些结构和函数组成证明模型。`modelAtTime` 调用主干
   `segmentBreak .main` 和 `segmentOfPens`，`modelCutAt` 调用 `markFirstAbsorb` 与 `splicePen?`，
   `modelReduceB1` 在无缺口分支调用 `editConfirmOnce`；`observeBreakMain` 由 `segmentBreak .main` 在对应分支调用。
   该模型轨迹与主干 `Chan.Defs.Base.segmentTrace .main` 的无前提逐项相等关系由
   `Chan.Proofs.SegLand.segmentTrace_main_eq_modelSegmentTrace` 给出。
2. 笔表前提谓词直接复用 `Chan.Proofs.PenBridge` 的 `penNear`、`penFar`、`penFits`、`penLinks`、
   `penGeometry`。
3. 涉及价格载体的定义与定理保持宇宙多态（`P : Type u`、`[LinearOrder P]`）。
-/

@[expose] public section

namespace Chan.Proofs.SegLand

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open Chan.Proofs.PenBridge

universe u
variable {P : Type u} [LinearOrder P]

/-! ## 一、证明模型的数据结构与定义 -/

/-- 证明模型用的单笔特征元素封装：以工作列下标 `i` 构造单点跨度特征元素。 -/
def modelElem (p : Pen P) (i : Nat) : FeatureElem P :=
  ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩

/-- 证明模型用的中心远端更新：在方向 `d` 上若 `e` 严格推进超过 `L` 则取 `e`，否则保留 `L`。 -/
def liftL (d : Dir) (L e : P) : P :=
  if advances d L e then e else L

/-- 证明模型用的同侧标准列右转判定：栈反序前两元素按方向 `d` 严格反向移动时为真。 -/
def rightTurn (d : Dir) (xs : List (FeatureElem P)) : Bool :=
  match xs.reverse with
  | a :: b :: _ => if d = .up then a.range.strictDown b.range else a.range.strictUp b.range
  | _ => false

/-- 证明模型用的首笔并入处方：记录约化后的工作列首笔 `head` 与净删笔数 `extra`。 -/
structure WorkCut (P : Type u) [LinearOrder P] where
  head : Pen P
  extra : Nat
  deriving DecidableEq

/-- 将证明模型首笔处方作用在后侧余列上。 -/
def WorkCut.apply (c : WorkCut P) (xs : List (Pen P)) : List (Pen P) :=
  c.head :: xs.drop c.extra

/-- `WorkRow` 保存工作段、半开右端 `endVertex` 和可选的后侧末笔下标 `confirmIdx`。`rowAt` 负责把起止坐标投回原笔列。`modelAtTime` 写入当前前缀的后侧末笔下标；在 `modelWinner` 选中的首次命中前缀上，它才表示确认位置。 -/
structure WorkRow (P : Type u) [LinearOrder P] where
  seg : Segment P
  endVertex : Nat
  confirmIdx : Option Nat
  deriving DecidableEq

/-- 证明模型用的单步胜出候选：记录工作行、工作段笔数 `size` 与冻结的首笔处方 `cut`。 -/
structure WorkWin (P : Type u) [LinearOrder P] where
  row : WorkRow P
  size : Nat
  cut : WorkCut P

/-- 段切点与终结方式三元组摘要 `(起笔下标, 止笔半开下标, 终结方式)`。 -/
abbrev SegRow := Nat × Nat × Option SegTermKind

/-- 由主干 `Segment` 列投影切点与终结方式摘要。 -/
def projSegs (ss : List (Segment P)) : List SegRow :=
  ss.map fun s => (s.firstPen, s.firstPen + 3 + s.more.length, s.endedBy)

/-- 由证明模型工作行 `WorkRow` 列投影切点与终结方式摘要。 -/
def projRows (rs : List (WorkRow P)) : List SegRow :=
  rs.map fun r => (r.seg.firstPen, r.endVertex, r.seg.endedBy)

/-- 保留证明模型工作行中带确认下标的已确认行。 -/
def confirmedRows (rows : List (WorkRow P)) : List (WorkRow P) :=
  rows.filter fun r => r.confirmIdx.isSome

/-- 给定长度 `n` 下的合法奇数候选长度序列 `3, 5, ...`。 -/
def sizes (n : Nat) : List Nat :=
  (List.range ((n - 1) / 2)).map fun j => 3 + 2 * j

/-- 证明模型用的开放尾段选择：按 `sizes ps.length` 反序查找第一个可经 `segmentOfPens` 构造的奇数开放尾段。 -/
def openRow (i carry : Nat) (ps : List (Pen P)) : Option (WorkRow P) :=
  (sizes ps.length).reverse.findSome? fun n =>
    (segmentOfPens i none (ps.take n)).map fun s => ⟨s, i + carry + n, none⟩

/-- 证明模型用的工作坐标回填映射：越过首笔收缩处加 `e`，越过确认笔收缩处加 `h`。 -/
def shift (pos : Nat → Nat) (n e j h : Nat) (v : Nat) : Nat :=
  pos (n + v + (if 0 < v then e else 0) + (if j < v then h else 0))

/-- 用坐标映射 `pos` 将证明模型工作行的起止下标投回原始笔列坐标。 -/
def rowAt (pos : Nat → Nat) (r : WorkRow P) : WorkRow P :=
  { r with seg := { r.seg with firstPen := pos 0 }, endVertex := pos r.endVertex }

/-- 证明模型用的确认笔单次闭包含约化步骤，对应 `Chan.Defs.Base.editConfirmOnce 0`。 -/
def modelSweep1 (a : Pen P) : List (Pen P) → WorkCut P
  | _ :: b :: _ =>
    if a.range.contains b.range then
      match splicePen? a b with
      | some g => ⟨g, 2⟩
      | none => ⟨a, 0⟩
    else ⟨a, 0⟩
  | _ => ⟨a, 0⟩

/-- 证明模型用的单步余列约化算子：在 `.noGap` 确认时调用主干 `editConfirmOnce`，否则保留 `c.apply xs`。 -/
def modelReduceB1 (c : WorkCut P) (kind : Option SegTermKind) (k : Nat) (xs : List (Pen P)) :
    List (Pen P) × Nat :=
  if kind = some .noGap then editConfirmOnce (k - c.extra) (c.apply xs)
  else (c.apply xs, 0)

/-- 证明模型用的首笔并入处方构造：直接调用主干 `markFirstAbsorb` 与 `splicePen?`。
显式匹配保持价格载体宇宙多态。 -/
def modelCutAt (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat) : Option (WorkCut P) :=
  let j := markFirstAbsorb d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k)
  if j = 0 then some ⟨f, 0⟩
  else
    match (f :: xs)[j]? with
    | none => none
    | some p =>
      match splicePen? f p with
      | none => none
      | some g => some ⟨g, j⟩

/-- 证明模型用的单前缀候选选择器：调用主干 `segmentBreak .main` 与 `segmentOfPens`。
与主干 `atTimeMain` 的对应关系由 `Chan.Proofs.SegLandMain` 中的身份桥给出。 -/
def modelAtTime (i carry : Nat) (ps : List (Pen P)) : Option (WorkWin P) :=
  match ps with
  | [] => none
  | a :: _ =>
    (sizes ps.length).findSome? fun n =>
      let chunk := ps.take n
      let after := ps.drop n
      match segmentBreak .main a.dir chunk after with
      | none => none
      | some r =>
        match segmentOfPens i (some r) chunk, after with
        | some s, f :: rest =>
          let k := rest.length
          let cut? := if r = .noGap then modelCutAt a.dir f rest k else some ⟨f, 0⟩
          match cut? with
          | none => none
          | some c => some ⟨⟨s, i + carry + n, some k⟩, n, c⟩
        | _, _ => none

/-- 证明模型用的赢家选择函数：沿 `ps.inits` 依次调用 `modelAtTime`，取首个返回 `some` 的候选项。 -/
def modelWinner (i carry : Nat) (ps : List (Pen P)) : Option (WorkWin P) :=
  ps.inits.findSome? (modelAtTime i carry)

/-- 证明模型用的工作行递归推进循环。与主干 `segmentTrace.walkMain` 的逐项对应由
`Chan.Proofs.SegLand.segmentTrace_walkMain_eq_filterMap_modelWalk` 给出。 -/
def modelWalk (pos : Nat → Nat) (ps : List (Pen P)) : Nat → List (WorkRow P)
  | 0 => []
  | fuel + 1 =>
    match modelWinner 0 0 ps with
    | none => (openRow 0 0 ps).toList.map (rowAt pos)
    | some w =>
      let k := w.row.confirmIdx.getD 0
      let (qs, h) := modelReduceB1 w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
      rowAt pos w.row :: modelWalk (shift pos w.size w.cut.extra (k - w.cut.extra) h) qs fuel

/-- 证明模型用的工作行轨迹入口。 -/
def modelRowTrace (pens : List (Pen P)) (start : Nat) : List (WorkRow P) :=
  let ps := pens.drop start
  modelWalk (start + ·) ps ps.length

/-- 证明模型用的切点与终结方式摘要入口。 -/
def modelRunRows (pens : List (Pen P)) (start : Nat := 0) : List SegRow :=
  projRows (modelRowTrace pens start)

/-- 原始笔列上的半开切片 `[s, e)`。 -/
def rawSlice (pens : List (Pen P)) (s e : Nat) : List (Pen P) :=
  (pens.drop s).take (e - s)

/-- 单条摘要的原始笔切片在界内且能由主干 `segmentOfPens` 重建。 -/
def RawSegValid (pens : List (Pen P)) (r : SegRow) : Prop :=
  r.1 < r.2.1 ∧ r.2.1 ≤ pens.length ∧
    (segmentOfPens r.1 r.2.2 (rawSlice pens r.1 r.2.1)).isSome = true

instance (pens : List (Pen P)) (r : SegRow) : Decidable (RawSegValid pens r) := by
  unfold RawSegValid
  infer_instance

/-- 已确认段原始切片有效性质。 -/
def RawValid (pens : List (Pen P)) (rs : List SegRow) : Prop :=
  ∀ r ∈ rs, r.2.2.isSome = true → RawSegValid pens r

/-- 每一输出段（含未完成末段）的原始切片有效性质。 -/
def RawValidAll (pens : List (Pen P)) (rs : List SegRow) : Prop :=
  ∀ r ∈ rs, RawSegValid pens r

/-- 原始笔列从下标 `i` 起存在至少三笔且前三笔区间有公共交。 -/
def RawStartOverlap (pens : List (Pen P)) (i : Nat) : Prop :=
  ∃ a b c rest, pens.drop i = a :: b :: c :: rest ∧ overlapsList a.range [b.range, c.range]

/-- 由非空笔列表计算全包络区间与原始 K 线来源跨度（对应 `Segment.toSeg` 的包络与来源）。 -/
def hullOfPens : List (Pen P) → Option (Bar P × Span)
  | [] => none
  | p :: ps =>
    some (hullInterval p.range (ps.map Pen.range),
      ps.foldl (fun sp q => sp.join q.source) p.source)

/-- 由证明模型单条工作行从原始笔列经主干 `segmentOfPens` 重建 `Segment P`。 -/
def rawSegmentOfRow (pens : List (Pen P)) (r : WorkRow P) : Option (Segment P) :=
  segmentOfPens r.seg.firstPen r.seg.endedBy (rawSlice pens r.seg.firstPen r.endVertex)

/-- 证明模型用的 `Segment P` 轨迹入口：对每条工作行按原切片调用 `segmentOfPens`。
与主干 `Chan.Defs.Base.segmentTrace .main` 的无前提相等定理见
`Chan.Proofs.SegLand.segmentTrace_main_eq_modelSegmentTrace`。 -/
def modelSegmentTrace (pens : List (Pen P)) (start : Nat) : List (Segment P) :=
  (modelRowTrace pens start).filterMap (rawSegmentOfRow pens)

/-! ## 二、坐标与笔端映射不变式结构 -/

/-- 坐标映射 `pos` 在当前工作列长度 `psLen` 下的单调步进与上界不变式。 -/
structure PosInvBase (pensLen : Nat) (pos : Nat → Nat) (psLen : Nat) : Prop where
  step : ∀ u v, u ≤ v → v ≤ psLen → pos u + (v - u) ≤ pos v
  bound : ∀ v, v ≤ psLen → pos v ≤ pensLen

/-- 在 `PosInvBase` 基础上增加奇偶差保持的完整坐标不变式。 -/
structure PosInv (pensLen : Nat) (pos : Nat → Nat) (psLen : Nat) : Prop
    extends PosInvBase pensLen pos psLen where
  parity : ∀ v, v ≤ psLen → (pos v - pos 0) % 2 = v % 2

/-- 工作笔列 `ps` 与原始笔列 `origPens` 经映射 `pos` 之间的逐笔端点对应不变式。 -/
structure PenMapInv (origPens : List (Pen P)) (pos : Nat → Nat) (ps : List (Pen P)) : Prop
    extends PosInv origPens.length pos ps.length where
  mapStart : ∀ i p, ps[i]? = some p → ∀ q, origPens[pos i]? = some q → p.start = q.start
  mapStop : ∀ i p, ps[i]? = some p → ∀ q, origPens[pos (i + 1) - 1]? = some q →
    p.stop.pivot = q.stop.pivot

/-! ## 三、特征推进、顺序与笔链基础引理 -/

/-- 在新元素近端未沿 `d` 严格越过旧近端时，刻画向单元素栈压栈后的右转和合并结果。 -/
theorem single_step (d : Dir) (m e : FeatureElem P)
    (cap : advances d (penNear d m.range) (penNear d e.range) = false) :
    let u := pushFeature d e [m]
    (rightTurn d u = true ↔ penNear d e.range ≠ penNear d m.range ∧
      advances d.flip (penFar d m.range) (penFar d e.range) = true) ∧
    (rightTurn d u = false → ∃ n, u = [n] ∧ penNear d n.range = penNear d m.range ∧
      penFar d n.range = liftL d (penFar d m.range) (penFar d e.range)) := by
  dsimp only
  cases d <;> by_cases inc : hasInclusion m.range e.range <;>
    simp [pushFeature, inc, rightTurn, mergePair, penNear, penFar, liftL, advances, Dir.flip,
      Bar.strictUp, Bar.strictDown] at cap ⊢ <;>
    simp only [hasInclusion, Bar.contains] at inc <;> grind

/-- 任意主干 `Pen` 的起止分型异类且在合并 K 线列上的首下标间距至少为 3。 -/
theorem pen_sep (p : Pen P) :
    p.start.pivot.kind ≠ p.stop.pivot.kind ∧ p.start.pivot.first + 3 ≤ p.stop.pivot.first :=
  p.stop.separated p.start.pivot (by simp [p.linked])

/-- 相邻共端（`penLinks`）的两笔起笔方向相异。 -/
theorem dir_next {a b : Pen P} (h : penLinks a b) : a.dir ≠ b.dir :=
  Chan.Proofs.PenBridge.pen_dir_ne_of_link h

/-- 在二值方向上，若 `a ≠ b` 且 `a ≠ d`，则 `b = d`。 -/
theorem other_dir {a b d : Dir} (h : a ≠ b) (hd : a ≠ d) : b = d := by
  cases a <;> cases b <;> cases d <;> simp_all

/-- 未沿反方向严格突破等价于沿原方向严格推进或相等。 -/
theorem not_adv_flip_iff (d : Dir) (a b : P) :
    (advances d a b = true ∨ b = a) ↔ advances d.flip a b ≠ true := by
  cases d <;> simp [advances, Dir.flip] <;> grind

/-- 沿反方向严格推进则沿原方向不推进。 -/
theorem adv_flip_not_adv (d : Dir) (a b : P) (h : advances d.flip a b = true) :
    advances d a b = false := by
  cases d <;> simp_all [advances, Dir.flip] <;> grind

/-- 单笔 `penFits d p` 等价于其起止极值不沿 `d` 严格推进。 -/
theorem cap_fits (d : Dir) (p : Pen P) :
    penFits d p ↔ advances d p.start.pivot.extreme p.stop.pivot.extreme = false := by
  cases d <;> simp [penFits, penNear, penFar, Pen.range, advances]

/-- 共端链中列表内各笔的起分型首下标均不小于首笔。 -/
theorem chain_first_le {a : Pen P} {xs : List (Pen P)} (ch : (a :: xs).IsChain penLinks) :
    ∀ p ∈ xs, a.start.pivot.first ≤ p.start.pivot.first := by
  induction xs generalizing a with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨ab, tail⟩ := List.isChain_cons_cons.mp ch
    have le : a.start.pivot.first ≤ b.start.pivot.first := by
      have e := (pen_sep a).2
      change a.stop.pivot = b.start.pivot at ab
      rw [ab] at e; omega
    intro p hp
    rcases List.mem_cons.mp hp with rfl | mem
    · exact le
    · exact le.trans (ih tail p mem)

/-- 位于当前并入笔之后、命中笔之前的未并入段谓词：不破 `tip`，反向笔起于 `tip` 且止价反破 `L`。 -/
def skips (d : Dir) (tip L : P) (ms : List (Pen P)) : Prop :=
  ∀ p ∈ ms, advances d tip p.stop.pivot.extreme = false ∧
    (p.dir ≠ d → p.start.pivot.extreme = tip ∧ advances d.flip L p.stop.pivot.extreme = true)

/-- 同向且后笔起分型不早于前笔时，`splicePen?` 必成功并保留前起后止。 -/
theorem splice_ready (f b : Pen P) (hd : b.dir = f.dir)
    (le : f.start.pivot.first ≤ b.start.pivot.first) :
    ∃ g, splicePen? f b = some g ∧ g.start = f.start ∧ g.stop.pivot = b.stop.pivot := by
  have hk : f.start.pivot.kind = b.start.pivot.kind := by
    cases e : f.start.pivot.kind <;> cases j : b.start.pivot.kind <;> simp_all [Pen.dir]
  obtain ⟨hne, hsep⟩ := pen_sep b
  have h : f.start.pivot.kind ≠ b.stop.pivot.kind ∧ f.start.pivot.first + 3 ≤ b.stop.pivot.first :=
    ⟨hk ▸ hne, by omega⟩
  simp [splicePen?, h]

/-- `splicePen?` 成功时保留前笔起分型与后笔止分型枢轴。 -/
theorem splice_ends {a b g : Pen P} (h : splicePen? a b = some g) :
    g.start = a.start ∧ g.stop.pivot = b.stop.pivot := by
  unfold splicePen? at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · contradiction

private theorem splice_fits (d : Dir) {a b g : Pen P} (inc : a.range.contains b.range)
    (h : splicePen? a b = some g) (fit : penFits d a) : penFits d g := by
  obtain ⟨s, t⟩ := splice_ends h
  rw [cap_fits] at fit ⊢
  cases d <;> simp_all [advances, Bar.contains, Pen.range] <;> grind

/-- 单次闭包含拼接保持相邻共端链与单向几何。 -/
theorem step_good (d : Dir) {a x b g : Pen P} {bs : List (Pen P)}
    (ch : (a :: x :: b :: bs).IsChain penLinks) (hg : penGeometry d (a :: x :: b :: bs))
    (inc : a.range.contains b.range) (sp : splicePen? a b = some g) :
    (g :: bs).IsChain penLinks ∧ penGeometry d (g :: bs) := by
  obtain ⟨hs, he⟩ := splice_ends sp
  have cg : (g :: bs).IsChain penLinks := by
    cases bs with
    | nil => simp
    | cons u us =>
      obtain ⟨bu, hu⟩ := List.isChain_cons_cons.mp ch.tail.tail
      exact List.isChain_cons_cons.mpr ⟨by simpa only [penLinks, he] using bu, hu⟩
  have gg : penGeometry d (g :: bs) := by
    intro p hp rev
    rcases List.mem_cons.mp hp with rfl | mem
    · apply splice_fits d inc sp
      exact hg a (by simp) (by simpa only [Pen.dir, hs] using rev)
    · exact hg p (by simp [mem]) rev
  exact ⟨cg, gg⟩

/-- `segmentOfPens` 构造出的段与输入笔列、首笔下标和终结方式逐项一致。 -/
theorem segmentOfPens_spec {i : Nat} {r : Option SegTermKind} {xs : List (Pen P)} {s : Segment P}
    (h : segmentOfPens i r xs = some s) :
    xs = s.a :: s.b :: s.c :: s.more ∧ s.firstPen = i ∧ s.endedBy = r := by
  cases xs with
  | nil => simp [segmentOfPens] at h
  | cons a xs =>
    cases xs with
    | nil => simp [segmentOfPens] at h
    | cons b xs =>
      cases xs with
      | nil => simp [segmentOfPens] at h
      | cons c more =>
        simp only [segmentOfPens] at h
        split at h
        · cases h; exact ⟨rfl, rfl, rfl⟩
        · simp at h

/-- `segmentOfPens` 成功时其终结方式等于入参 `reason`。 -/
theorem segmentOfPens_endedBy (i : Nat) (reason : Option SegTermKind) (xs : List (Pen P)) (s : Segment P)
    (h : segmentOfPens i reason xs = some s) : s.endedBy = reason :=
  (segmentOfPens_spec h).2.2

/-- 开放尾行经 `confirmedRows` 过滤后为空列。 -/
theorem open_empty (pos : Nat → Nat) (xs : List (Pen P)) :
    confirmedRows ((openRow 0 0 xs).toList.map (rowAt pos)) = [] := by
  cases h : openRow 0 0 xs with
  | none => rfl
  | some r =>
    obtain ⟨n, _, hr⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨s, _, e⟩ := Option.map_eq_some_iff.mp hr
    subst r; rfl

/-! ## 四、前缀时钟与首个胜出下标刻画 -/

/-- `List.range m` 上 `findSome?` 返回 `some s` 当且仅当存在下标 `j < m` 使 `f j = some s` 且各更小下标 `k < j` 均返回 `none`。 -/
theorem range_winner {α : Type _} (f : Nat → Option α) (m : Nat) (s : α) :
    (List.range m).findSome? f = some s ↔
      ∃ j < m, f j = some s ∧ ∀ l < j, f l = none := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.findSome?_append]
    cases h : (List.range m).findSome? f with
    | none =>
      have hn := List.findSome?_eq_none_iff.mp h
      simp only [Option.none_or, List.findSome?_singleton]
      constructor
      · intro hs; exact ⟨m, by omega, hs, fun l hl => hn _ (List.mem_range.mpr hl)⟩
      · rintro ⟨j, hj, hf, _⟩
        by_cases hm : j < m
        · simp [hn _ (List.mem_range.mpr hm)] at hf
        · rwa [show m = j by omega]
    | some r =>
      simp only [Option.some_or]
      constructor
      · intro eq
        obtain ⟨j, hj, a, b⟩ := ih.mp (h.trans eq)
        exact ⟨j, by omega, a, b⟩
      · rintro ⟨j, hj, hf, hn⟩
        by_cases hm : j < m
        · exact h.symm.trans (ih.mpr ⟨_, hm, hf, hn⟩)
        · have hjm : j = m := by omega
          have : (List.range m).findSome? f = none := List.findSome?_eq_none_iff.mpr fun x hx =>
            hn x (by have := List.mem_range.mp hx; omega)
          simp_all

/-- `xs.inits.findSome? f` 命中 `some b` 当且仅当存在长度 `t ≤ xs.length` 使 `f (xs.take t) = some b` 且各更短长度 `u < t` 均返回 `none`。 -/
theorem inits_clock {α β : Type _} (xs : List α) (f : List α → Option β) (b : β) :
    xs.inits.findSome? f = some b ↔
      ∃ t ≤ xs.length, f (xs.take t) = some b ∧ ∀ j < t, f (xs.take j) = none := by
  have h : xs.inits = (List.range (xs.length + 1)).map (fun t => xs.take t) := by
    apply List.ext_getElem <;> simp [List.length_inits, List.getElem_inits]
  rw [h, List.findSome?_map, range_winner]
  simp [Nat.lt_succ_iff]

/-! ## 五、原始切片有效、包络极值与单次确认笔并入基础引理 -/

/-- `RawValidAll` 蕴含已确认段版 `RawValid`。 -/
theorem rawValid_of_rawValidAll {pens : List (Pen P)} {rs : List SegRow}
    (h : RawValidAll pens rs) : RawValid pens rs :=
  fun r hr _ => h r hr

/-- 原笔表共端、`s + 3 ≤ e ≤ pens.length`、`e - s` 为奇数、原前三笔共交且首尾顺向推进时，该原切片通过 `segmentOfPens`。 -/
theorem segmentOfPens_raw_of_parts {pens : List (Pen P)} {s e : Nat}
    {reason : Option SegTermKind}
    (ch : pens.IsChain penLinks)
    (hge3 : s + 3 ≤ e)
    (hle : e ≤ pens.length)
    (hodd : (e - s) % 2 = 1)
    (hov : RawStartOverlap pens s)
    (hfwd : ∀ p0 pLast, pens[s]? = some p0 → pens[e - 1]? = some pLast →
      advances p0.dir p0.start.pivot.extreme pLast.stop.pivot.extreme = true) :
    RawSegValid pens (s, e, reason) := by
  obtain ⟨a, b, c, rest, hdrop, hcomm⟩ := hov
  have hlen_slice : (rawSlice pens s e).length = e - s := by
    unfold rawSlice
    simp only [List.length_take, List.length_drop]
    omega
  have hslice_eq : rawSlice pens s e = a :: b :: c :: rest.take (e - s - 3) := by
    unfold rawSlice
    rw [hdrop]
    have h1 : e - s = ((e - s - 3) + 2) + 1 := by omega
    have h2 : (e - s - 3) + 2 = ((e - s - 3) + 1) + 1 := by omega
    conv_lhs => rw [h1, List.take_succ_cons, h2, List.take_succ_cons, List.take_succ_cons]
  have hmore_len : (rest.take (e - s - 3)).length = e - s - 3 := by
    have := congrArg List.length hslice_eq
    simp only [List.length_cons, hlen_slice] at this
    omega
  have heven : (rest.take (e - s - 3)).length % 2 = 0 := by omega
  have hchain : (a :: b :: c :: rest.take (e - s - 3)).IsChain
      (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) := by
    have hch_slice : (rawSlice pens s e).IsChain penLinks := (ch.drop s).take (e - s)
    rw [hslice_eq] at hch_slice
    exact hch_slice.imp fun {x y} hxy => ⟨dir_next hxy, hxy⟩
  have hp0 : pens[s]? = some a := by
    have hlt : s < pens.length := by omega
    have hd : pens.drop s = pens[s] :: pens.drop (s + 1) := List.drop_eq_getElem_cons hlt
    rw [hdrop] at hd
    have ha : a = pens[s] := (List.cons.inj hd).1
    rw [ha, List.getElem?_eq_getElem hlt]
  have hlast_opt : pens[e - 1]? = some ((c :: rest.take (e - s - 3)).getLast (by simp)) := by
    have h1 : (a :: b :: c :: rest.take (e - s - 3)).getLast (by simp) =
        (c :: rest.take (e - s - 3)).getLast (by simp) := rfl
    rw [← h1, List.getLast_eq_getElem]
    have hidx : (a :: b :: c :: rest.take (e - s - 3)).length - 1 = e - s - 1 := by
      simp only [List.length_cons, hmore_len]; omega
    have hget_raw : (rawSlice pens s e)[e - s - 1]? =
        some ((a :: b :: c :: rest.take (e - s - 3))[(a :: b :: c :: rest.take (e - s - 3)).length - 1]'(by simp)) := by
      rw [hslice_eq, ← hidx]
      exact List.getElem?_eq_getElem (by simp)
    rw [← hget_raw]
    unfold rawSlice
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    congr 1; omega
  have hf : advances a.dir a.start.pivot.extreme
      ((c :: rest.take (e - s - 3)).getLast (by simp)).stop.pivot.extreme = true :=
    hfwd a _ hp0 hlast_opt
  refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
  dsimp only
  rw [hslice_eq]
  simp only [segmentOfPens]
  rw [dite_eq_left ⟨hcomm, heven, hchain, hf⟩]
  rfl

/-- `hullInterval` 的低端是列表内各区间低价的下界且在列表内取得，高端是各区间高价的上界且在列表内取得。 -/
theorem hullInterval_extrema (a : Bar P) (bs : List (Bar P)) :
    let h := hullInterval a bs
    (∀ b ∈ a :: bs, h.lo ≤ b.lo) ∧
    (∃ b ∈ a :: bs, b.lo = h.lo) ∧
    (∀ b ∈ a :: bs, b.hi ≤ h.hi) ∧
    (∃ b ∈ a :: bs, b.hi = h.hi) := by
  induction bs generalizing a with
  | nil =>
    refine ⟨?_, ⟨a, by simp, rfl⟩, ?_, ⟨a, by simp, rfl⟩⟩
    · intro b hb; simp at hb; subst hb; exact le_rfl
    · intro b hb; simp at hb; subst hb; exact le_rfl
  | cons b bs ih =>
    let a' : Bar P := ⟨min a.lo b.lo, max a.hi b.hi,
      le_trans (min_le_left _ _) (le_trans a.ordered (le_max_left _ _))⟩
    have hstep : hullInterval a (b :: bs) = hullInterval a' bs := rfl
    obtain ⟨hlo_le, ⟨x, hx_mem, hx_eq⟩, hhi_le, ⟨y, hy_mem, hy_eq⟩⟩ := ih a'
    rw [hstep]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | hmem
      · exact le_trans (hlo_le a' (by simp)) (min_le_left _ _)
      · exact le_trans (hlo_le a' (by simp)) (min_le_right _ _)
      · exact hlo_le c (List.mem_cons_of_mem _ hmem)
    · simp only [List.mem_cons] at hx_mem
      rcases hx_mem with rfl | hmem
      · rcases le_total a.lo b.lo with hab | hba
        · exact ⟨a, by simp, by simpa [a', min_eq_left hab] using hx_eq⟩
        · exact ⟨b, by simp, by simpa [a', min_eq_right hba] using hx_eq⟩
      · exact ⟨x, by simp [hmem], hx_eq⟩
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | hmem
      · exact le_trans (le_max_left _ _) (hhi_le a' (by simp))
      · exact le_trans (le_max_right _ _) (hhi_le a' (by simp))
      · exact hhi_le c (List.mem_cons_of_mem _ hmem)
    · simp only [List.mem_cons] at hy_mem
      rcases hy_mem with rfl | hmem
      · rcases le_total a.hi b.hi with hab | hba
        · exact ⟨b, by simp, by simpa [a', max_eq_right hab] using hy_eq⟩
        · exact ⟨a, by simp, by simpa [a', max_eq_left hba] using hy_eq⟩
      · exact ⟨y, by simp [hmem], hy_eq⟩

/-- `hullOfPens` 所得包络区间的低端是笔列各笔低价的下界且在某笔上取得，高端是各笔高价的上界且在某笔上取得。 -/
theorem hullOfPens_extrema {ps : List (Pen P)} {r : Bar P} {sp : Span}
    (h : hullOfPens ps = some (r, sp)) :
    (∀ q ∈ ps, r.lo ≤ q.range.lo) ∧
    (∃ q ∈ ps, q.range.lo = r.lo) ∧
    (∀ q ∈ ps, q.range.hi ≤ r.hi) ∧
    (∃ q ∈ ps, q.range.hi = r.hi) := by
  cases ps with
  | nil => simp [hullOfPens] at h
  | cons p qs =>
    simp only [hullOfPens, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hr, _⟩ := h
    subst hr
    obtain ⟨hlo, ⟨x, hx_mem, hx_eq⟩, hhi, ⟨y, hy_mem, hy_eq⟩⟩ :=
      hullInterval_extrema p.range (qs.map Pen.range)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact hlo q.range (by simp)
      · exact hlo q.range (List.mem_cons_of_mem _ (List.mem_map_of_mem hmem))
    · rcases List.mem_cons.mp hx_mem with rfl | hmem
      · exact ⟨p, by simp, hx_eq⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
        exact ⟨q, List.mem_cons_of_mem _ hq, hx_eq⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact hhi q.range (by simp)
      · exact hhi q.range (List.mem_cons_of_mem _ (List.mem_map_of_mem hmem))
    · rcases List.mem_cons.mp hy_mem with rfl | hmem
      · exact ⟨p, by simp, hy_eq⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
        exact ⟨q, List.mem_cons_of_mem _ hq, hy_eq⟩

/-- 令 `c := modelSweep1 a as`，则 `editConfirmOnce 0 (a :: as) = (c.apply as, c.extra)`。 -/
theorem editConfirmOnce_zero_cons (a : Pen P) (as : List (Pen P)) :
    editConfirmOnce 0 (a :: as) = ((modelSweep1 a as).apply as, (modelSweep1 a as).extra) := by
  cases as with
  | nil => rfl
  | cons x rest =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      simp only [editConfirmOnce, modelSweep1, WorkCut.apply]
      split
      · cases splicePen? a b <;> rfl
      · rfl

/-- `modelSweep1` 的净删笔数不超过余列长度。 -/
theorem modelSweep1_bound (a : Pen P) (xs : List (Pen P)) :
    (modelSweep1 a xs).extra ≤ xs.length := by
  cases xs with
  | nil => simp [modelSweep1]
  | cons x rest =>
    cases rest with
    | nil => simp [modelSweep1]
    | cons b bs =>
      simp only [modelSweep1]
      by_cases inc : a.range.contains b.range
      · rw [ite_eq_left inc]; cases splicePen? a b <;> simp
      · rw [ite_eq_right inc]; simp

/-- `modelSweep1` 的净删笔数为偶数（0 或 2）。 -/
theorem modelSweep1_even (a : Pen P) (xs : List (Pen P)) :
    (modelSweep1 a xs).extra % 2 = 0 := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      simp only [modelSweep1]
      by_cases inc : a.range.contains b.range
      · rw [ite_eq_left inc]; cases splicePen? a b <;> simp
      · rw [ite_eq_right inc]; simp

/-- `modelSweep1` 保留首笔起分型。 -/
theorem modelSweep1_start (a : Pen P) (xs : List (Pen P)) :
    (modelSweep1 a xs).head.start = a.start := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      simp only [modelSweep1]
      by_cases inc : a.range.contains b.range
      · rw [ite_eq_left inc]
        cases hsp : splicePen? a b with
        | none => rfl
        | some g => exact (splice_ends hsp).1
      · rw [ite_eq_right inc]

/-- `modelSweep1` 所得首笔的止分型枢轴等于原列下标 `extra` 处笔的止分型枢轴。 -/
theorem modelSweep1_stop_pivot (a : Pen P) (xs : List (Pen P)) :
    ∃ p, (a :: xs)[(modelSweep1 a xs).extra]? = some p ∧ (modelSweep1 a xs).head.stop.pivot = p.stop.pivot := by
  cases xs with
  | nil => exact ⟨a, rfl, rfl⟩
  | cons x rest =>
    cases rest with
    | nil => exact ⟨a, rfl, rfl⟩
    | cons b bs =>
      simp only [modelSweep1]
      by_cases inc : a.range.contains b.range
      · rw [ite_eq_left inc]
        cases hsp : splicePen? a b with
        | none => exact ⟨a, rfl, rfl⟩
        | some g => exact ⟨b, rfl, (splice_ends hsp).2⟩
      · rw [ite_eq_right inc]; exact ⟨a, rfl, rfl⟩

/-- `modelSweep1` 的二分支分拆：不合并（净删 0），或单次闭包含拼接成功（净删 2）。 -/
theorem modelSweep1_cases (a : Pen P) (xs : List (Pen P)) :
    modelSweep1 a xs = ⟨a, 0⟩ ∨
    ∃ x b bs g, xs = x :: b :: bs ∧ a.range.contains b.range ∧ splicePen? a b = some g ∧
      modelSweep1 a xs = ⟨g, 2⟩ := by
  cases xs with
  | nil => exact Or.inl rfl
  | cons x rest =>
    cases rest with
    | nil => exact Or.inl rfl
    | cons b bs =>
      simp only [modelSweep1]
      by_cases inc : a.range.contains b.range
      · rw [ite_eq_left inc]
        cases hsp : splicePen? a b with
        | none => exact Or.inl rfl
        | some g => exact Or.inr ⟨x, b, bs, g, rfl, inc, hsp, rfl⟩
      · rw [ite_eq_right inc]; exact Or.inl rfl

/-- `modelSweep1` 保持相邻共端链与单向几何。 -/
theorem modelSweep1_good (d : Dir) (a : Pen P) (xs : List (Pen P))
    (ch : (a :: xs).IsChain penLinks) (hg : penGeometry d (a :: xs)) :
    ((modelSweep1 a xs).apply xs).IsChain penLinks ∧ penGeometry d ((modelSweep1 a xs).apply xs) := by
  rcases modelSweep1_cases a xs with h0 | ⟨x, b, bs, g, rfl, inc, hsp, h2⟩
  · simpa [h0, WorkCut.apply] using And.intro ch hg
  · rw [h2]
    simpa [WorkCut.apply] using step_good d ch hg inc hsp

/-- 主干 `editConfirmOnce` 保持输出长度与净删笔数之和等于原长。 -/
theorem editConfirmOnce_len (j : Nat) (ps : List (Pen P)) :
    (editConfirmOnce j ps).1.length + (editConfirmOnce j ps).2 = ps.length := by
  induction j generalizing ps with
  | zero =>
    cases ps with
    | nil => rfl
    | cons a as =>
      rw [editConfirmOnce_zero_cons]
      simp only [WorkCut.apply, List.length_cons, List.length_drop]
      have := modelSweep1_bound a as
      omega
  | succ j ih =>
    cases ps with
    | nil => rfl
    | cons a as =>
      simp only [editConfirmOnce, List.length_cons]
      have := ih as
      omega

/-- 主干 `editConfirmOnce` 的净删笔数为偶数。 -/
theorem editConfirmOnce_even (j : Nat) (ps : List (Pen P)) :
    (editConfirmOnce j ps).2 % 2 = 0 := by
  induction j generalizing ps with
  | zero =>
    cases ps with
    | nil => rfl
    | cons a as => rw [editConfirmOnce_zero_cons]; exact modelSweep1_even a as
  | succ j ih =>
    cases ps with
    | nil => rfl
    | cons a as => exact ih as

/-- 主干 `editConfirmOnce` 保持相邻共端链、单向几何与表头起分型。 -/
theorem editConfirmOnce_good (d : Dir) (j : Nat) (ps : List (Pen P))
    (ch : ps.IsChain penLinks) (hg : penGeometry d ps) :
    (editConfirmOnce j ps).1.IsChain penLinks ∧ penGeometry d (editConfirmOnce j ps).1 ∧
    (editConfirmOnce j ps).1.head?.map Pen.start = ps.head?.map Pen.start := by
  induction j generalizing ps with
  | zero =>
    cases ps with
    | nil => exact ⟨ch, hg, rfl⟩
    | cons a xs =>
      rw [editConfirmOnce_zero_cons]
      obtain ⟨c, g⟩ := modelSweep1_good d a xs ch hg
      exact ⟨c, g, congrArg some (modelSweep1_start a xs)⟩
  | succ j ih =>
    cases ps with
    | nil => exact ⟨ch, hg, rfl⟩
    | cons a xs =>
      obtain ⟨c, g, s⟩ := ih xs ch.tail (fun p hp => hg p (by simp [hp]))
      simp only [editConfirmOnce]
      refine ⟨?_, ?_, rfl⟩
      · cases hh : (editConfirmOnce j xs).1 with
        | nil => simp
        | cons b bs =>
          cases xs with
          | nil => simp [editConfirmOnce] at hh
          | cons x xs =>
            simp [hh] at s
            exact List.isChain_cons_cons.mpr ⟨by simpa only [penLinks, s] using (List.isChain_cons_cons.mp ch).1, hh ▸ c⟩
      · intro p hp r
        rcases List.mem_cons.mp hp with rfl | mem
        · exact hg p (by simp) r
        · exact g p mem r

/-- `a` 位于 `pre` 之后，下标为 `pre.length`；输出为 `(pre ++ (modelSweep1 a rest).apply rest, (modelSweep1 a rest).extra)`。 -/
theorem editConfirmOnce_append (pre : List (Pen P)) (a : Pen P) (rest : List (Pen P)) :
    editConfirmOnce pre.length (pre ++ a :: rest) =
      (pre ++ (modelSweep1 a rest).apply rest, (modelSweep1 a rest).extra) := by
  induction pre with
  | nil => exact editConfirmOnce_zero_cons a rest
  | cons p ps ih =>
    simp only [List.length_cons, List.cons_append, editConfirmOnce, ih]

/-- 连续四笔满足共端链与双向几何、且前三笔无公共交时，将第 2 与第 4 笔经 `splicePen?` 拼接后的止价
沿 `s.dir.flip` 严格越过首笔 `s` 的起价。 -/
theorem advances_of_no_overlap_sweep1 {s a x b cX : Pen P}
    (ch : ([s, a, x, b]).IsChain penLinks)
    (hg : ∀ d', penGeometry d' [s, a, x, b])
    (hno : ¬ overlapsList s.range [a.range, x.range])
    (hsp : splicePen? a b = some cX) :
    advances s.dir.flip s.start.pivot.extreme cX.stop.pivot.extreme = true := by
  obtain ⟨hsa, hch1⟩ := List.isChain_cons_cons.mp ch
  obtain ⟨hax, hch2⟩ := List.isChain_cons_cons.mp hch1
  obtain ⟨hxb, _⟩ := List.isChain_cons_cons.mp hch2
  have ha_dir : a.dir = s.dir.flip := by
    have hne := dir_next hsa
    cases hs : s.dir <;> cases ha : a.dir <;> simp_all [Dir.flip]
  have hx_dir : x.dir = s.dir := by
    have hne := dir_next hax
    cases hs : s.dir <;> cases ha : a.dir <;> cases hx : x.dir <;> simp_all [Dir.flip]
  have hb_dir : b.dir = s.dir.flip := by
    have hne := dir_next hxb
    cases hs : s.dir <;> cases hx : x.dir <;> cases hb : b.dir <;> simp_all [Dir.flip]
  have hfit_s : penFits s.dir.flip s := hg s.dir.flip s (by simp) (by cases s.dir <;> decide)
  have hfit_a : penFits s.dir a := hg s.dir a (by simp) (by rw [ha_dir]; cases s.dir <;> decide)
  have hfit_x : penFits s.dir.flip x := hg s.dir.flip x (by simp) (by rw [hx_dir]; cases s.dir <;> decide)
  have hfit_b : penFits s.dir b := hg s.dir b (by simp) (by rw [hb_dir]; cases s.dir <;> decide)
  have hcX_stop : cX.stop.pivot = b.stop.pivot := (splice_ends hsp).2
  change s.stop.pivot = a.start.pivot at hsa
  change a.stop.pivot = x.start.pivot at hax
  change x.stop.pivot = b.start.pivot at hxb
  rw [hcX_stop]
  have hs_ord := s.range.ordered
  have ha_ord := a.range.ordered
  have hx_ord := x.range.ordered
  have hb_ord := b.range.ordered
  cases hd : s.dir with
  | up =>
    have hs1 : s.range.lo = s.start.pivot.extreme ∧ s.range.hi = s.stop.pivot.extreme := by
      simpa [penFits, penNear, penFar, hd, Dir.flip] using hfit_s
    have ha1 : a.range.hi = a.start.pivot.extreme ∧ a.range.lo = a.stop.pivot.extreme := by
      simpa [penFits, penNear, penFar, hd] using hfit_a
    have hx1 : x.range.lo = x.start.pivot.extreme ∧ x.range.hi = x.stop.pivot.extreme := by
      simpa [penFits, penNear, penFar, hd, Dir.flip] using hfit_x
    have hb1 : b.range.hi = b.start.pivot.extreme ∧ b.range.lo = b.stop.pivot.extreme := by
      simpa [penFits, penNear, penFar, hd] using hfit_b
    have hno' : ¬ (max s.range.lo (max a.range.lo x.range.lo) ≤ min s.range.hi (min a.range.hi x.range.hi)) := by
      simpa [overlapsList, List.foldl] using hno
    simp only [advances, Dir.flip]
    grind
  | down =>
    have hs1 : s.range.hi = s.start.pivot.extreme ∧ s.range.lo = s.stop.pivot.extreme := by
      simpa [penFits, penNear, penFar, hd, Dir.flip] using hfit_s
    have ha1 : a.range.lo = a.start.pivot.extreme ∧ a.range.hi = a.stop.pivot.extreme := by
      simpa [penFits, penNear, penFar, hd] using hfit_a
    have hx1 : x.range.hi = x.start.pivot.extreme ∧ x.range.lo = x.stop.pivot.extreme := by
      simpa [penFits, penNear, penFar, hd, Dir.flip] using hfit_x
    have hb1 : b.range.lo = b.start.pivot.extreme ∧ b.range.hi = b.stop.pivot.extreme := by
      simpa [penFits, penNear, penFar, hd] using hfit_b
    have hno' : ¬ (max s.range.lo (max a.range.lo x.range.lo) ≤ min s.range.hi (min a.range.hi x.range.hi)) := by
      simpa [overlapsList, List.foldl] using hno
    simp only [advances, Dir.flip]
    grind

end Chan.Proofs.SegLand
