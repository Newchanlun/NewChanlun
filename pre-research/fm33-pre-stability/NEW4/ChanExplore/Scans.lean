import Chan.Defs.Base.Segment

namespace FM33
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type _} [LinearOrder P]

def observeBreakFractal (d : Dir) (kind : SegTermKind) (tip base : P) (i : Nat)
    (sameSide second : List (FeatureElem P)) (firstTurn secondTurn : Bool) :
    List (Pen P) → Option SegTermKind
  | [] => none
  | p :: ps =>
    let price := p.stop.pivot.extreme
    let e : FeatureElem P := ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩
    if advances d tip price then none
    else
      let u := if p.dir ≠ d then pushFeature d e sameSide else sameSide
      let v := if p.dir = d then pushFeature d.flip e second else second
      -- 跨界的左邻已经单独检验。右邻及中心只使用转折点后同侧的标准化结果。
      let turned := firstTurn || (match u.reverse with
        | m :: r :: _ => if d = .up then m.range.strictDown r.range else m.range.strictUp r.range
        | _ => false)
      let counter := secondTurn || recentFeatureTurn d.flip v
      match kind with
      | .noGap =>
        if p.dir ≠ d && turned
        then some .noGap else observeBreakFractal d kind tip base (i+1) u v turned counter ps
      | .secondFractal =>
        if turned && counter then some .secondFractal
        else observeBreakFractal d kind tip base (i+1) u v turned counter ps

def scanMain (d : Dir) (tip base : P) : List (Pen P) → Option SegTermKind
  | [] => none
  | p :: ps =>
    let e := p.stop.pivot.extreme
    if advances d tip e then none
    else if p.dir ≠ d ∧ advances d.flip base e then some .noGap
    else scanMain d tip base ps

def scanFractal (d : Dir) (tip : P) : P → List (Pen P) → Option SegTermKind
  | _, [] => none
  | L, p :: ps =>
    let e := p.stop.pivot.extreme
    if advances d tip e then none
    else if p.dir ≠ d then
      if p.start.pivot.extreme ≠ tip ∧ advances d.flip L e then some .noGap
      else scanFractal d tip (if advances d L e then e else L) ps
    else scanFractal d tip L ps

def mainIdx (d : Dir) (tip base : P) (i : Nat) : List (Pen P) → Option Nat
  | [] => none
  | p :: ps =>
    if advances d tip p.stop.pivot.extreme then none
    else if p.dir ≠ d ∧ advances d.flip base p.stop.pivot.extreme then some i
    else mainIdx d tip base (i+1) ps

def fracIdx (d : Dir) (tip L : P) (i : Nat) : List (Pen P) → Option Nat
  | [] => none
  | p :: ps =>
    let e := p.stop.pivot.extreme
    if advances d tip e then none
    else if p.dir ≠ d then
      if p.start.pivot.extreme ≠ tip ∧ advances d.flip L e then some i
      else fracIdx d tip (if advances d L e then e else L) (i+1) ps
    else fracIdx d tip L (i+1) ps

def elem (p : Pen P) (i : Nat) : FeatureElem P := ⟨p.range, ⟨i,i,le_rfl⟩⟩
end FM33
