import ChanExplore.Combo

namespace FM33.Combo.Variants

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33.Absorb (Cut Row Win sizes cutAt openRow splice?)
open FM33.Absorb.B (sweep edit reduceB shift rowAt)
open FM33.Combo (observeBreakFractal81 breakPure81 atTime81 winner81)
open FM33 (elem)
variable {P : Type _} [LinearOrder P]

/-!
# 组合候选的三处原文未讲分歧变体

每处变体仅修改一项，其余与 `FM33.Combo.traceB81` 保持逐行一致：
- D1：分界前特征序列包含处理改用 K 线式动态方向、顺序不回溯（`klineFeatureSeq`）；
- D2：有无缺口按首笔并入之后形成的中心特征元素判，而非按原始首笔判；
- D3：确认笔并入范围改用只并紧邻一根被包住的同向笔（`sweep1`）。
-/

/-- 通用骨架：给定分界破坏判定 `brk` 与确认笔约化算子 `red`，构造完整的 M4b + 按确认时刻轨迹。 -/
def atTimeWith (brk : Dir → List (Pen P) → List (Pen P) → Option SegTermKind)
    (i carry : Nat) (ps : List (Pen P)) : Option (Win P) := do
  let a ← ps.head?
  (sizes ps.length).findSome? fun n => do
    let chunk := ps.take n
    let after := ps.drop n
    let r ← brk a.dir chunk after
    let s ← segmentOfPens i (some r) chunk
    let f ← after.head?
    let k := after.length - 1
    let c ← if r = .noGap then cutAt a.dir f after.tail k else some ⟨f, 0⟩
    return ⟨⟨s, i + carry + n, some k⟩, n, c⟩

def winnerWith (brk : Dir → List (Pen P) → List (Pen P) → Option SegTermKind)
    (i carry : Nat) (ps : List (Pen P)) : Option (Win P) :=
  ps.inits.findSome? (atTimeWith brk i carry)

def walkBWith (brk : Dir → List (Pen P) → List (Pen P) → Option SegTermKind)
    (red : Cut P → Option SegTermKind → Nat → List (Pen P) → List (Pen P) × Nat)
    (pos : Nat → Nat) (ps : List (Pen P)) : Nat → List (Row P)
  | 0 => []
  | fuel + 1 =>
    match winnerWith brk 0 0 ps with
    | none => (openRow 0 0 ps).toList.map (rowAt pos)
    | some w =>
      let k := w.row.confirmIdx.getD 0
      let (qs, h) := red w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
      rowAt pos w.row :: walkBWith brk red (shift pos w.size w.cut.extra (k - w.cut.extra) h) qs fuel

def traceBWith (brk : Dir → List (Pen P) → List (Pen P) → Option SegTermKind)
    (red : Cut P → Option SegTermKind → Nat → List (Pen P) → List (Pen P) × Nat)
    (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  let ps := pens.drop start
  walkBWith brk red (start + ·) ps ps.length

theorem atTimeWith_combo (i carry : Nat) (ps : List (Pen P)) :
    atTimeWith breakPure81 i carry ps = atTime81 i carry ps := rfl

theorem winnerWith_combo (i carry : Nat) (ps : List (Pen P)) :
    winnerWith breakPure81 i carry ps = winner81 i carry ps := rfl

theorem walkBWith_combo (pos : Nat → Nat) (ps : List (Pen P)) (fuel : Nat) :
    walkBWith breakPure81 reduceB pos ps fuel = FM33.Combo.walkB81 pos ps fuel := by
  induction fuel generalizing pos ps with
  | zero => rfl
  | succ f ih =>
    simp only [walkBWith, FM33.Combo.walkB81, winnerWith_combo]
    cases winner81 0 0 ps with
    | none => rfl
    | some w => simp only [ih]

theorem traceBWith_combo (pens : List (Pen P)) (start : Nat) :
    traceBWith breakPure81 reduceB pens start = FM33.Combo.traceB81 pens start :=
  walkBWith_combo _ _ _

/-! ## 变体 D1：分界之前特征序列按 K 线式方向处理（无回溯） -/

def mergeFeaturePair (dir : Dir) (a b : FeatureElem P) : FeatureElem P :=
  let toBar := fun (x : FeatureElem P) =>
    MergedBar.mk x.range x.penSpan x.penSpan.first x.penSpan.first
  let m := mergePair dir (toBar a) (toBar b)
  ⟨m.range, m.source⟩

/-- K 线式特征序列标准化：与 `Chan.Defs.Base.klineNormalize ⟨d⟩` 同口径，
首对包含取段方向 `d`，每遇非包含对按实际高低更新方向，合并后不向前栈回溯。 -/
def klineFeatureSeq (d : Dir) : List (FeatureElem P) → List (FeatureElem P)
  | [] => []
  | x :: xs => loop d [] x xs
where
  loop (dir : Dir) (doneRev : List (FeatureElem P)) (a : FeatureElem P) :
      List (FeatureElem P) → List (FeatureElem P)
    | [] => (a :: doneRev).reverse
    | b :: bs =>
      if hasInclusion a.range b.range then
        loop dir doneRev (mergeFeaturePair dir a b) bs
      else
        loop (if a.range.hi < b.range.hi then .up else .down) (a :: doneRev) b bs

def breakPure81_D1 (d : Dir) (before after : List (Pen P)) : Option SegTermKind :=
  match (klineFeatureSeq d (featureSeq d before)).getLast?, after with
  | some l, f :: s :: t :: rest =>
    if f.dir = d || s.dir ≠ d || t.dir = d || !decide (overlapsList f.range [s.range, t.range])
      then none
    else
      let tip := f.start.pivot.extreme
      if !advances d (if d = .up then l.range.hi else l.range.lo) tip then none
      else
        let m := elem f before.length
        let mode := if hasFeatureGap l m then SegTermKind.secondFractal else SegTermKind.noGap
        observeBreakFractal81 d mode tip f.stop.pivot.extreme (before.length + 1) [m] [] false false (s :: t :: rest)
  | _, _ => none

def traceD1 (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  traceBWith breakPure81_D1 reduceB pens start

/-! ## 变体 D2：有无缺口按首笔并入之后的元素判 -/

/-- 在线判定缺口：分界后首笔与后续同侧元素合并，待第一分型右转首次形成时，
按该时刻标准特征序列的中心元素 `m`（即并入后的元素）与分界前末元素 `l` 判定有无缺口。
若无缺口按第一种情况立即确认；若有缺口转入第二种情况（沿用第 81 课先认分型后查新极值顺序）。 -/
def observeBreakFractal81_D2 (d : Dir) (l : FeatureElem P) (tip base : P) (i : Nat)
    (sameSide second : List (FeatureElem P)) (modeLocked : Option SegTermKind) (secondTurn : Bool) :
    List (Pen P) → Option SegTermKind
  | [] => none
  | p :: ps =>
    let price := p.stop.pivot.extreme
    let e : FeatureElem P := ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩
    match modeLocked with
    | some .secondFractal =>
      let u := if p.dir ≠ d then pushFeature d e sameSide else sameSide
      let v := if p.dir = d then pushFeature d.flip e second else second
      let counter := secondTurn || recentFeatureTurn d.flip v
      if counter then some .secondFractal
      else if advances d tip price then none
      else observeBreakFractal81_D2 d l tip base (i + 1) u v (some .secondFractal) counter ps
    | some .noGap =>
      if advances d tip price then none
      else
        let u := if p.dir ≠ d then pushFeature d e sameSide else sameSide
        let v := if p.dir = d then pushFeature d.flip e second else second
        let counter := secondTurn || recentFeatureTurn d.flip v
        if p.dir ≠ d then some .noGap
        else observeBreakFractal81_D2 d l tip base (i + 1) u v (some .noGap) counter ps
    | none =>
      let u := if p.dir ≠ d then pushFeature d e sameSide else sameSide
      let v := if p.dir = d then pushFeature d.flip e second else second
      let counter := secondTurn || recentFeatureTurn d.flip v
      let rightCenter : Option (FeatureElem P) :=
        match u.reverse with
        | m :: r :: _ =>
          if (if d = .up then m.range.strictDown r.range else m.range.strictUp r.range)
          then some m else none
        | _ => none
      match rightCenter with
      | some m =>
        if hasFeatureGap l m then
          if counter then some .secondFractal
          else if advances d tip price then none
          else observeBreakFractal81_D2 d l tip base (i + 1) u v (some .secondFractal) counter ps
        else
          if advances d tip price then none
          else if p.dir ≠ d then some .noGap
          else observeBreakFractal81_D2 d l tip base (i + 1) u v (some .noGap) counter ps
      | none =>
        if advances d tip price then none
        else observeBreakFractal81_D2 d l tip base (i + 1) u v none counter ps

def breakPure81_D2 (d : Dir) (before after : List (Pen P)) : Option SegTermKind :=
  match (stdFeatureSeq d (featureSeq d before)).getLast?, after with
  | some l, f :: s :: t :: rest =>
    if f.dir = d || s.dir ≠ d || t.dir = d || !decide (overlapsList f.range [s.range, t.range])
      then none
    else
      let tip := f.start.pivot.extreme
      if !advances d (if d = .up then l.range.hi else l.range.lo) tip then none
      else
        let m := elem f before.length
        observeBreakFractal81_D2 d l tip f.stop.pivot.extreme (before.length + 1) [m] [] none false (s :: t :: rest)
  | _, _ => none

def traceD2 (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  traceBWith breakPure81_D2 reduceB pens start

/-! ## 变体 D3：确认笔只并紧邻的一根同向笔 -/

/-- 只检查确认笔之后紧邻的一根同向笔：被包住则并入后即止，不继续向后吞并。 -/
def sweep1 (a : Pen P) : List (Pen P) → Cut P
  | _ :: b :: _ =>
    if a.range.contains b.range then
      match splice? a b with
      | some g => ⟨g, 2⟩
      | none => ⟨a, 0⟩
    else ⟨a, 0⟩
  | _ => ⟨a, 0⟩

def edit1 : Nat → List (Pen P) → List (Pen P) × Nat
  | _, [] => ([], 0)
  | 0, a :: as => let c := sweep1 a as; (c.apply as, c.extra)
  | j + 1, a :: as => let (bs, e) := edit1 j as; (a :: bs, e)

def reduceB1 (c : Cut P) (kind : Option SegTermKind) (k : Nat) (xs : List (Pen P)) :=
  if kind = some .noGap then edit1 (k - c.extra) (c.apply xs)
  else (c.apply xs, 0)

def traceD3 (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  traceBWith breakPure81 reduceB1 pens start

end FM33.Combo.Variants
