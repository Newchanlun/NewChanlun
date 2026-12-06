import ChanExplore.ComboVariants
import ChanExplore.Closed
import ChanExplore.Candidates2474

namespace FM33.Step5

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33 (elem far)
open FM33.Absorb (Cut Row Win sizes cutAt openRow splice?)
open FM33.Absorb.B (sweep edit reduceB shift rowAt)
open FM33.Combo (observeBreakFractal81 breakPure81)
open FM33.Combo.Variants (traceBWith sweep1 edit1 reduceB1 traceD3)
open FM33.Table2474 (SegRow projRows)

variable {P : Type _} [LinearOrder P]

/-!
# 第五步：D3 相对主干现行差异的逐项恢复变体

全部变体均以 `D3`（`FM33.Combo.Variants.traceD3`）为底，每次仅将一项恢复为主干现行行为，
不改动既有候选定义，也不修改 `Chan/Defs`。
-/

/-! ## 变体 V2：恢复项 2（第一种情况要求突破原始首笔终点 `base`） -/

def observeV2 (d : Dir) (kind : SegTermKind) (tip base : P) (i : Nat)
    (sameSide second : List (FeatureElem P)) (firstTurn secondTurn : Bool) :
    List (Pen P) → Option SegTermKind
  | [] => none
  | p :: ps =>
    let price := p.stop.pivot.extreme
    let e : FeatureElem P := ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩
    if kind = .noGap && advances d tip price then none
    else
      let u := if p.dir ≠ d then pushFeature d e sameSide else sameSide
      let v := if p.dir = d then pushFeature d.flip e second else second
      let turned := firstTurn || (match u.reverse with
        | m :: r :: _ => if d = .up then m.range.strictDown r.range else m.range.strictUp r.range
        | _ => false)
      let counter := secondTurn || recentFeatureTurn d.flip v
      match kind with
      | .noGap =>
        if p.dir ≠ d && advances d.flip base price && turned then some .noGap
        else observeV2 d kind tip base (i + 1) u v turned counter ps
      | .secondFractal =>
        if turned && counter then some .secondFractal
        else if advances d tip price then none
        else observeV2 d kind tip base (i + 1) u v turned counter ps

def breakV2 (d : Dir) (before after : List (Pen P)) : Option SegTermKind :=
  match (stdFeatureSeq d (featureSeq d before)).getLast?, after with
  | some l, f :: s :: t :: rest =>
    if f.dir = d || s.dir ≠ d || t.dir = d || !decide (overlapsList f.range [s.range, t.range])
      then none
    else
      let tip := f.start.pivot.extreme
      if !advances d (if d = .up then l.range.hi else l.range.lo) tip then none
      else
        let m := elem f before.length
        let mode := if hasFeatureGap l m then SegTermKind.secondFractal else SegTermKind.noGap
        observeV2 d mode tip f.stop.pivot.extreme (before.length + 1) [m] [] false false (s :: t :: rest)
  | _, _ => none

def traceV2 (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  traceBWith breakV2 reduceB1 pens start

def runV2 (pens : List (Pen P)) (start : Nat := 0) : List SegRow :=
  projRows (traceV2 pens start)

/-! ## 变体 V4：恢复项 4（第二种情况先查原方向新极值撤回，再认分型） -/

def traceV4 (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  traceBWith FM33.Absorb.breakPure reduceB1 pens start

def runV4 (pens : List (Pen P)) (start : Nat := 0) : List SegRow :=
  projRows (traceV4 pens start)

/-! ## 变体 V10：恢复项 10（取消首笔并入，保留其余 D3 机制） -/

def atTimeNoFirst (i carry : Nat) (ps : List (Pen P)) : Option (Win P) := do
  let a ← ps.head?
  (sizes ps.length).findSome? fun n => do
    let chunk := ps.take n
    let after := ps.drop n
    let r ← breakPure81 a.dir chunk after
    let s ← segmentOfPens i (some r) chunk
    let f ← after.head?
    let k := after.length - 1
    return ⟨⟨s, i + carry + n, some k⟩, n, ⟨f, 0⟩⟩

def walkV10 (pos : Nat → Nat) (ps : List (Pen P)) : Nat → List (Row P)
  | 0 => []
  | fuel + 1 =>
    match ps.inits.findSome? (atTimeNoFirst 0 0) with
    | none => (openRow 0 0 ps).toList.map (rowAt pos)
    | some w =>
      let k := w.row.confirmIdx.getD 0
      let (qs, h) := reduceB1 w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
      rowAt pos w.row :: walkV10 (shift pos w.size 0 k h) qs fuel

def traceV10 (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  let ps := pens.drop start
  walkV10 (start + ·) ps ps.length

def runV10 (pens : List (Pen P)) (start : Nat := 0) : List SegRow :=
  projRows (traceV10 pens start)

/-! ## 变体 V12a：恢复项 12（允许起价与转折点并列，破当前合并中心远端 `L` 即确认） -/

def observeTieL (d : Dir) (kind : SegTermKind) (tip base : P) (i : Nat)
    (sameSide second : List (FeatureElem P)) (firstTurn secondTurn : Bool) :
    List (Pen P) → Option SegTermKind
  | [] => none
  | p :: ps =>
    let price := p.stop.pivot.extreme
    let e : FeatureElem P := ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩
    if kind = .noGap && advances d tip price then none
    else
      let curFar := match sameSide with
        | m :: _ => far d m.range
        | [] => base
      let u := if p.dir ≠ d then pushFeature d e sameSide else sameSide
      let v := if p.dir = d then pushFeature d.flip e second else second
      let turned := firstTurn || (match u.reverse with
        | m :: r :: _ => if d = .up then m.range.strictDown r.range else m.range.strictUp r.range
        | _ => false)
      let counter := secondTurn || recentFeatureTurn d.flip v
      match kind with
      | .noGap =>
        if p.dir ≠ d && (turned || (p.start.pivot.extreme = tip && advances d.flip curFar price))
        then some .noGap
        else observeTieL d kind tip base (i + 1) u v turned counter ps
      | .secondFractal =>
        if turned && counter then some .secondFractal
        else if advances d tip price then none
        else observeTieL d kind tip base (i + 1) u v turned counter ps

def breakTieL (d : Dir) (before after : List (Pen P)) : Option SegTermKind :=
  match (stdFeatureSeq d (featureSeq d before)).getLast?, after with
  | some l, f :: s :: t :: rest =>
    if f.dir = d || s.dir ≠ d || t.dir = d || !decide (overlapsList f.range [s.range, t.range])
      then none
    else
      let tip := f.start.pivot.extreme
      if !advances d (if d = .up then l.range.hi else l.range.lo) tip then none
      else
        let m := elem f before.length
        let mode := if hasFeatureGap l m then SegTermKind.secondFractal else SegTermKind.noGap
        observeTieL d mode tip f.stop.pivot.extreme (before.length + 1) [m] [] false false (s :: t :: rest)
  | _, _ => none

def markTieL (d : Dir) (L : P) (i last : Nat) : List (Pen P) → Nat
  | [] => last
  | p :: ps =>
    if p.dir ≠ d then
      if advances d.flip L p.stop.pivot.extreme then last
      else if advances d L p.stop.pivot.extreme ∨ p.stop.pivot.extreme = L then
        markTieL d p.stop.pivot.extreme (i + 1) i ps
      else markTieL d L (i + 1) last ps
    else markTieL d L (i + 1) last ps

def cutAtTieL (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat) : Option (Cut P) := do
  let j := markTieL d f.stop.pivot.extreme 1 0 (xs.take k)
  if j = 0 then return ⟨f, 0⟩
  let p ← (f :: xs)[j]?
  let g ← splice? f p
  return ⟨g, j⟩

def atTimeTieL (i carry : Nat) (ps : List (Pen P)) : Option (Win P) := do
  let a ← ps.head?
  (sizes ps.length).findSome? fun n => do
    let chunk := ps.take n
    let after := ps.drop n
    let r ← breakTieL a.dir chunk after
    let s ← segmentOfPens i (some r) chunk
    let f ← after.head?
    let k := after.length - 1
    let c ← if r = .noGap then cutAtTieL a.dir f after.tail k else some ⟨f, 0⟩
    return ⟨⟨s, i + carry + n, some k⟩, n, c⟩

def winnerTieL (i carry : Nat) (ps : List (Pen P)) : Option (Win P) :=
  ps.inits.findSome? (atTimeTieL i carry)

def walkTieL (red : Cut P → Option SegTermKind → Nat → List (Pen P) → List (Pen P) × Nat)
    (pos : Nat → Nat) (ps : List (Pen P)) : Nat → List (Row P)
  | 0 => []
  | fuel + 1 =>
    match winnerTieL 0 0 ps with
    | none => (openRow 0 0 ps).toList.map (rowAt pos)
    | some w =>
      let k := w.row.confirmIdx.getD 0
      let (qs, h) := red w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
      rowAt pos w.row :: walkTieL red (shift pos w.size w.cut.extra (k - w.cut.extra) h) qs fuel

def traceV12a (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  let ps := pens.drop start
  walkTieL reduceB1 (start + ·) ps ps.length

def runV12a (pens : List (Pen P)) (start : Nat := 0) : List SegRow :=
  projRows (traceV12a pens start)

/-- 附加对照：V12a 配递归确认笔并入（`reduceB`）。 -/
def traceV12aSweep (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  let ps := pens.drop start
  walkTieL reduceB (start + ·) ps ps.length

def runV12aSweep (pens : List (Pen P)) (start : Nat := 0) : List SegRow :=
  projRows (traceV12aSweep pens start)

/-! ## 变体 V12b：恢复项 12（主干字面：起价并列且破原始 `base` 才确认，未破 `base` 仅破 `L` 时不算） -/

def observeTieBase (d : Dir) (kind : SegTermKind) (tip base : P) (i : Nat)
    (sameSide second : List (FeatureElem P)) (firstTurn secondTurn : Bool) :
    List (Pen P) → Option SegTermKind
  | [] => none
  | p :: ps =>
    let price := p.stop.pivot.extreme
    let e : FeatureElem P := ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩
    if kind = .noGap && advances d tip price then none
    else
      let u := if p.dir ≠ d then pushFeature d e sameSide else sameSide
      let v := if p.dir = d then pushFeature d.flip e second else second
      let turned := firstTurn || (match u.reverse with
        | m :: r :: _ => if d = .up then m.range.strictDown r.range else m.range.strictUp r.range
        | _ => false)
      let counter := secondTurn || recentFeatureTurn d.flip v
      match kind with
      | .noGap =>
        if p.dir ≠ d && (turned || (p.start.pivot.extreme = tip && advances d.flip base price))
        then some .noGap
        else observeTieBase d kind tip base (i + 1) u v turned counter ps
      | .secondFractal =>
        if turned && counter then some .secondFractal
        else if advances d tip price then none
        else observeTieBase d kind tip base (i + 1) u v turned counter ps

def breakTieBase (d : Dir) (before after : List (Pen P)) : Option SegTermKind :=
  match (stdFeatureSeq d (featureSeq d before)).getLast?, after with
  | some l, f :: s :: t :: rest =>
    if f.dir = d || s.dir ≠ d || t.dir = d || !decide (overlapsList f.range [s.range, t.range])
      then none
    else
      let tip := f.start.pivot.extreme
      if !advances d (if d = .up then l.range.hi else l.range.lo) tip then none
      else
        let m := elem f before.length
        let mode := if hasFeatureGap l m then SegTermKind.secondFractal else SegTermKind.noGap
        observeTieBase d mode tip f.stop.pivot.extreme (before.length + 1) [m] [] false false (s :: t :: rest)
  | _, _ => none

def markTieBase (d : Dir) (tip base L : P) (i last : Nat) : List (Pen P) → Nat
  | [] => last
  | p :: ps =>
    if p.dir ≠ d then
      if (p.start.pivot.extreme ≠ tip ∧ advances d.flip L p.stop.pivot.extreme) ∨
         (p.start.pivot.extreme = tip ∧ advances d.flip base p.stop.pivot.extreme) then last
      else if advances d L p.stop.pivot.extreme ∨ p.stop.pivot.extreme = L then
        markTieBase d tip base p.stop.pivot.extreme (i + 1) i ps
      else markTieBase d tip base L (i + 1) last ps
    else markTieBase d tip base L (i + 1) last ps

def cutAtTieBase (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat) : Option (Cut P) := do
  let j := markTieBase d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k)
  if j = 0 then return ⟨f, 0⟩
  let p ← (f :: xs)[j]?
  let g ← splice? f p
  return ⟨g, j⟩

def atTimeTieBase (i carry : Nat) (ps : List (Pen P)) : Option (Win P) := do
  let a ← ps.head?
  (sizes ps.length).findSome? fun n => do
    let chunk := ps.take n
    let after := ps.drop n
    let r ← breakTieBase a.dir chunk after
    let s ← segmentOfPens i (some r) chunk
    let f ← after.head?
    let k := after.length - 1
    let c ← if r = .noGap then cutAtTieBase a.dir f after.tail k else some ⟨f, 0⟩
    return ⟨⟨s, i + carry + n, some k⟩, n, c⟩

def walkTieBase (pos : Nat → Nat) (ps : List (Pen P)) : Nat → List (Row P)
  | 0 => []
  | fuel + 1 =>
    match ps.inits.findSome? (atTimeTieBase 0 0) with
    | none => (openRow 0 0 ps).toList.map (rowAt pos)
    | some w =>
      let k := w.row.confirmIdx.getD 0
      let (qs, h) := reduceB1 w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
      rowAt pos w.row :: walkTieBase (shift pos w.size w.cut.extra (k - w.cut.extra) h) qs fuel

def traceV12b (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  let ps := pens.drop start
  walkTieBase (start + ·) ps ps.length

def runV12b (pens : List (Pen P)) (start : Nat := 0) : List SegRow :=
  projRows (traceV12b pens start)

/-! ## 变体 V13：恢复项 13（取消确认笔并入，其余同 D3） -/

def reduceNoSweep (c : Cut P) (_ : Option SegTermKind) (_ : Nat) (xs : List (Pen P)) : List (Pen P) × Nat :=
  (c.apply xs, 0)

def traceV13 (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  traceBWith breakPure81 reduceNoSweep pens start

def runV13 (pens : List (Pen P)) (start : Nat := 0) : List SegRow :=
  projRows (traceV13 pens start)

/-! ## 变体 V17：恢复项 17（按切点位置优先选候选而非按确认时刻，其余同 D3） -/

def winnerByPos (i carry : Nat) (ps : List (Pen P)) : Option (Win P) := do
  let a ← ps.head?
  (sizes ps.length).findSome? fun n => do
    let chunk := ps.take n
    let after := ps.drop n
    let r ← breakPure81 a.dir chunk after
    let s ← segmentOfPens i (some r) chunk
    let f ← after.head?
    let k ← after.inits.findSome? fun pref =>
      match breakPure81 a.dir chunk pref with
      | some _ => some (pref.length - 1)
      | none => none
    let c ← if r = .noGap then cutAt a.dir f after.tail k else some ⟨f, 0⟩
    return ⟨⟨s, i + carry + n, some k⟩, n, c⟩

def walkV17 (pos : Nat → Nat) (ps : List (Pen P)) : Nat → List (Row P)
  | 0 => []
  | fuel + 1 =>
    match winnerByPos 0 0 ps with
    | none => (openRow 0 0 ps).toList.map (rowAt pos)
    | some w =>
      let k := w.row.confirmIdx.getD 0
      let (qs, h) := reduceB1 w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
      rowAt pos w.row :: walkV17 (shift pos w.size w.cut.extra (k - w.cut.extra) h) qs fuel

def traceV17 (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  let ps := pens.drop start
  walkV17 (start + ·) ps ps.length

def runV17 (pens : List (Pen P)) (start : Nat := 0) : List SegRow :=
  projRows (traceV17 pens start)

/-! ## 附加消融 V14Strict：确认笔单次并入改为严格包含（不含端点相等） -/

def sweep1Strict (a : Pen P) : List (Pen P) → Cut P
  | _ :: b :: _ =>
    if a.range.lo < b.range.lo ∧ b.range.hi < a.range.hi then
      match splice? a b with
      | some g => ⟨g, 2⟩
      | none => ⟨a, 0⟩
    else ⟨a, 0⟩
  | _ => ⟨a, 0⟩

def edit1Strict : Nat → List (Pen P) → List (Pen P) × Nat
  | _, [] => ([], 0)
  | 0, a :: as => let c := sweep1Strict a as; (c.apply as, c.extra)
  | j + 1, a :: as => let (bs, e) := edit1Strict j as; (a :: bs, e)

def reduceB1Strict (c : Cut P) (kind : Option SegTermKind) (k : Nat) (xs : List (Pen P)) :=
  if kind = some .noGap then edit1Strict (k - c.extra) (c.apply xs)
  else (c.apply xs, 0)

def traceV14Strict (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  traceBWith breakPure81 reduceB1Strict pens start

def runV14Strict (pens : List (Pen P)) (start : Nat := 0) : List SegRow :=
  projRows (traceV14Strict pens start)

end FM33.Step5
