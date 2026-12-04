import ChanTest.Pre079Input
import Chan.Defs.Base.Segment

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Pre079

def pre079ObserveBreakFractal {P : Type _} [LinearOrder P]
    (d : Dir) (kind : SegTermKind) (tip base : P) (i : Nat)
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
      let turned := firstTurn || (match u.reverse with
        | m :: r :: _ => if d = .up then m.range.strictDown r.range else m.range.strictUp r.range
        | _ => false)
      let counter := secondTurn || recentFeatureTurn d.flip v
      match kind with
      | .noGap =>
        if p.dir ≠ d && (turned || p.start.pivot.extreme = tip)
        then some .noGap else pre079ObserveBreakFractal d kind tip base (i+1) u v turned counter ps
      | .secondFractal =>
        if turned && counter then some .secondFractal
        else pre079ObserveBreakFractal d kind tip base (i+1) u v turned counter ps

def fm33ObserveBreakFractal {P : Type _} [LinearOrder P]
    (d : Dir) (kind : SegTermKind) (tip base : P) (i : Nat)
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
      let turned := firstTurn || (match u.reverse with
        | m :: r :: _ => if d = .up then m.range.strictDown r.range else m.range.strictUp r.range
        | _ => false)
      let counter := secondTurn || recentFeatureTurn d.flip v
      match kind with
      | .noGap =>
        if p.dir ≠ d && turned
        then some .noGap else fm33ObserveBreakFractal d kind tip base (i+1) u v turned counter ps
      | .secondFractal =>
        if turned && counter then some .secondFractal
        else fm33ObserveBreakFractal d kind tip base (i+1) u v turned counter ps

def showKind : Option SegTermKind → String
  | none => "none"
  | some .noGap => "some .noGap"
  | some .secondFractal => "some .secondFractal"

def checkPenRanges (label : String) (first : Dir) (vs : List ℚ) : IO Unit := do
  let raw := rawBars vs
  let merged := klineNormalize ⟨.up⟩ raw
  let pens := pensOf vs
  let mut ok := pens.length + 1 == vs.length
  let mut rangeOk := true
  let chainOk := decide (pens.IsChain (fun p q => p.dir ≠ q.dir ∧ p.stop.pivot = q.start.pivot))
  let mut validOk := true
  for (p, idx) in pens.zipIdx do
    let a := vs[idx]!
    let b := vs[idx+1]!
    let expDir := if idx % 2 == 0 then first else first.flip
    if p.dir != expDir || p.start.pivot.extreme != a || p.stop.pivot.extreme != b then ok := false
    if p.range.lo != min a b || p.range.hi != max a b then rangeOk := false
    if !decide (ValidPenPair oldPenRule merged p.start.pivot p.stop.pivot) then validOk := false
  IO.println s!"[AUDIT-INPUT {label}] pens={pens.length} endpoints+dir={ok} range={rangeOk} chain={chainOk} ValidPenPair={validOk}"

def closedSpans (ps : List (Pen ℚ)) : List (Nat × Nat) :=
  ((segmentTrace .main ps 0).filter (·.endedBy.isSome)).map fun s => (s.firstPen, 3 + s.more.length)

def main : IO Unit := do
  checkPenRanges "上图" .down [9,5,8,4,12,5,9,7,11,4,6,1]
  checkPenRanges "下图" .down [11,3,6,2,10,3,7,5,9,6,8,1]
  checkPenRanges "W" .up [0,12,8,40,30,36,26,34,28,44,35,42,32,50]
  let later : List ℚ := [0,3,1,10,6,8,4,9,5,7,4,8,2,6,3,7]
  let short : List ℚ := [4,5,4,6,1,4,3,5,2,5,1,5,0]
  let tied  : List ℚ := [0,2,1,2,0]
  checkPenRanges "laterPrices(realParsePens)" .up later
  checkPenRanges "short(realParsePens)" .up short
  checkPenRanges "tied(realParsePens)" .up tied
  let pLater := pensOf later
  let pShort := pensOf short
  IO.println s!"[AUDIT-REAL-TRACE later] take10={closedSpans (pLater.take 10)} full15={closedSpans pLater}"
  IO.println s!"[AUDIT-REAL-TRACE short] take10={closedSpans (pShort.take 10)} full12={closedSpans pShort}"
  let pTied := pensOf tied
  match pTied.drop 1 with
  | f :: ys =>
    let tip := f.start.pivot.extreme
    let base := f.stop.pivot.extreme
    let m : FeatureElem ℚ := ⟨f.range, ⟨1,1,le_rfl⟩⟩
    let rPre079 := pre079ObserveBreakFractal .up .noGap tip base 2 [m] [] false false ys
    let rFM33   := fm33ObserveBreakFractal .up .noGap tip base 2 [m] [] false false ys
    let rProd   := observeBreak .up .noGap tip base 2 [m] [] false false ys
    IO.println s!"[AUDIT-DIFF tied@1] prod={showKind rProd} Pre079.observeBreakFractal={showKind rPre079} FM33.observeBreakFractal={showKind rFM33}"
  | _ => IO.println "unexpected"
  for (label, first, vs) in cases do
    if first == .down then
      let ps := pensOf vs
      let after := ps.drop 3
      match after with
      | f :: ys =>
        let tip := f.start.pivot.extreme
        let base := f.stop.pivot.extreme
        let m : FeatureElem ℚ := ⟨f.range, ⟨3,3,le_rfl⟩⟩
        let firstHit (obs : Dir → SegTermKind → ℚ → ℚ → Nat → List (FeatureElem ℚ) → List (FeatureElem ℚ) → Bool → Bool → List (Pen ℚ) → Option SegTermKind) : Option Nat :=
          ((List.range (ys.length - 1)).map (· + 2)).findSome? fun n =>
            if (obs .down .noGap tip base 4 [m] [] false false (ys.take n)).isSome then some (3 + n) else none
        IO.println s!"[AUDIT-079-CMP {label}] Pre079_hit={firstHit pre079ObserveBreakFractal} FM33_hit={firstHit fm33ObserveBreakFractal}"
      | _ => pure ()
