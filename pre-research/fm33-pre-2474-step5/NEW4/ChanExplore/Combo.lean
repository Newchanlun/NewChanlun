import ChanExplore.AbsorbB
import ChanExplore.Lesson81

namespace FM33.Combo

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33.Absorb (Cut Row Win sizes cutAt openRow)
open FM33.Absorb.B (reduceB shift rowAt)
open FM33 (elem)
variable {P : Type _} [LinearOrder P]

/-- 组合观察器：第一种情况沿用纯分型（`FM33.observeBreakFractal`），第二种情况改用第 81 课顺序
（先更新两列特征序列并认分型，分型未成才查是否创出原方向新极值）。 -/
def observeBreakFractal81 (d : Dir) (kind : SegTermKind) (tip base : P) (i : Nat)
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
        if p.dir ≠ d && turned then some .noGap
        else observeBreakFractal81 d kind tip base (i + 1) u v turned counter ps
      | .secondFractal =>
        if turned && counter then some .secondFractal
        else if advances d tip price then none
        else observeBreakFractal81 d kind tip base (i + 1) u v turned counter ps

/-- 组合候选的破坏判定：入口门与 `FM33.Absorb.breakPure` 相同，观察器换为 `observeBreakFractal81`。 -/
def breakPure81 (d : Dir) (before after : List (Pen P)) : Option SegTermKind :=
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
        observeBreakFractal81 d mode tip f.stop.pivot.extreme (before.length + 1) [m] [] false false (s :: t :: rest)
  | _, _ => none

/-- 同一时刻候选选择：沿用 `FM33.Absorb.atTime`，仅将 `breakPure` 替换为 `breakPure81`。
有缺口（`.secondFractal`）时首笔处方恒为恒等 `⟨f, 0⟩`，不做并入。 -/
def atTime81 (i carry : Nat) (ps : List (Pen P)) : Option (Win P) := do
  let a ← ps.head?
  (sizes ps.length).findSome? fun n => do
    let chunk := ps.take n
    let after := ps.drop n
    let r ← breakPure81 a.dir chunk after
    let s ← segmentOfPens i (some r) chunk
    let f ← after.head?
    let k := after.length - 1
    let c ← if r = .noGap then cutAt a.dir f after.tail k else some ⟨f, 0⟩
    return ⟨⟨s, i + carry + n, some k⟩, n, c⟩

/-- 按确认时刻取最早确认的候选（`ps.inits.findSome?`）。 -/
def winner81 (i carry : Nat) (ps : List (Pen P)) : Option (Win P) :=
  ps.inits.findSome? (atTime81 i carry)

/-- 组合候选（候选 7）：M4b（首笔与确认笔并入）+ 按确认时刻取候选 + 第二种情况先认分型。 -/
def walkB81 (pos : Nat → Nat) (ps : List (Pen P)) : Nat → List (Row P)
  | 0 => []
  | fuel + 1 =>
    match winner81 0 0 ps with
    | none => (openRow 0 0 ps).toList.map (rowAt pos)
    | some w =>
      let k := w.row.confirmIdx.getD 0
      let (qs, h) := reduceB w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
      rowAt pos w.row :: walkB81 (shift pos w.size w.cut.extra (k - w.cut.extra) h) qs fuel

def traceB81 (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  let ps := pens.drop start
  walkB81 (start + ·) ps ps.length

end FM33.Combo
