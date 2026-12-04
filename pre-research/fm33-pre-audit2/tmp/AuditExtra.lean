import ChanExplore.AbsorbProof
import ChanTest.ClosedFixtures

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order FM33 FM33.Absorb

namespace AuditExtra

def genAlt (maxP : Nat) : Nat → Dir → List (List Int)
  | 0, _ => (List.range (maxP + 1)).map fun x => [Int.ofNat x]
  | n + 1, d =>
    (genAlt maxP n d.flip).flatMap fun tail =>
      match tail with
      | [] => []
      | next :: _ =>
        (List.range (maxP + 1)).filterMap fun x =>
          let xi := Int.ofNat x
          let ok := if d == .down then xi > next else xi < next
          if ok then some (xi :: tail) else none

-- All sequences of length k+1 over 0..maxP (NOT requiring alternating prices -> exercises non-geometry!)
def genAll (maxP : Nat) : Nat → List (List Int)
  | 0 => (List.range (maxP + 1)).map fun x => [Int.ofNat x]
  | n + 1 =>
    (genAll maxP n).flatMap fun tail =>
      (List.range (maxP + 1)).map fun x => Int.ofNat x :: tail

def fitsB (d : Dir) (q : Pen Int) : Bool :=
  decide (near d q.range = q.start.pivot.extreme ∧ far d q.range = q.stop.pivot.extreme)

def pre079Obs (d : Dir) (kind : SegTermKind) (tip base : Int) (i : Nat)
    (sameSide second : List (FeatureElem Int)) (firstTurn secondTurn : Bool) :
    List (Pen Int) → Option SegTermKind
  | [] => none
  | p :: ps =>
    let price := p.stop.pivot.extreme
    let e : FeatureElem Int := ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩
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
        then some .noGap else pre079Obs d kind tip base (i+1) u v turned counter ps
      | .secondFractal =>
        if turned && counter then some .secondFractal
        else pre079Obs d kind tip base (i+1) u v turned counter ps

def checkNonGeo (maxP len : Nat) : IO Unit := do
  let seqs := genAll maxP len
  let mut total := 0
  let mut ntNoGeo := 0
  let mut ntNoGeoHit := 0
  let mut errA1 := 0
  let mut errA4 := 0
  let mut obsDiffNoGeo := 0
  let mut a3FailNoGeo := 0
  let mut firstObsDiff : Option (List Int) := none
  let mut firstA3Fail : Option (List Int) := none
  for vs in seqs do
    total := total + 1
    match FM33.Eval.fromDir .down vs with
    | [] => pure ()
    | f :: xs =>
      let tip := f.start.pivot.extreme
      let base := f.stop.pivot.extreme
      let nt := xs.all fun p => decide (p.dir = Dir.up) || decide (p.start.pivot.extreme ≠ tip)
      let geo := (f :: xs).all fun p => decide (p.dir = Dir.up) || fitsB Dir.up p
      if nt && !geo then
        ntNoGeo := ntNoGeo + 1
        let fi := fracIdx .up tip base 1 xs
        match reduce .up f xs with
        | none => errA1 := errA1 + 1
        | some c =>
          let mi := mainIdx .up c.head.start.pivot.extreme c.head.stop.pivot.extreme 1 (xs.drop c.extra)
          let r2 := reduce .up c.head (xs.drop c.extra)
          if r2 != some ⟨c.head, 0⟩ then errA4 := errA4 + 1
          match fi, mi with
          | some k, some j =>
            ntNoGeoHit := ntNoGeoHit + 1
            if !(k == c.extra + 2 && j == 2 && (c.apply xs)[2]? == (f :: xs)[k]?) then
              errA1 := errA1 + 1
          | none, none => pure ()
          | _, _ => errA1 := errA1 + 1
          let obsOrig := observeBreakFractal .up .noGap tip base 1 [elem f 0] [] false false xs
          let scanOrig := scanFractal .up tip base xs
          if obsOrig != scanOrig then
            obsDiffNoGeo := obsDiffNoGeo + 1
            if firstObsDiff.isNone then firstObsDiff := some vs
          let pushed := pushPens .up 1 [elem f 0] (xs.take c.extra)
          let a3ok := match pushed with | [n] => n.range == c.head.range | _ => false
          if !a3ok then
            a3FailNoGeo := a3FailNoGeo + 1
            if firstA3Fail.isNone then firstA3Fail := some vs
  IO.println s!"[nonGeo 0..{maxP} len={len}] total={total} nt&!geo={ntNoGeo} (hit={ntNoGeoHit}) | errA1={errA1} errA4={errA4} | obs!=scan={obsDiffNoGeo} (first={repr firstObsDiff}) | A3fail={a3FailNoGeo} (first={repr firstA3Fail})"

def checkTrace8 : IO Unit := do
  let chains := genAlt 4 8 .up
  let mut total := 0
  let mut hasClosed := 0
  let mut multiSeg := 0
  let mut absorbed := 0
  let mut swallow := 0
  let mut a5Err := 0
  let mut firstAbs : Option (List Int) := none
  let mut firstSwallow : Option (List Int) := none
  for vs in chains do
    total := total + 1
    let ps := FM33.Eval.fromDir .up vs
    let full := confirmedRows (trace ps 0)
    if !full.isEmpty then hasClosed := hasClosed + 1
    if full.length ≥ 2 then multiSeg := multiSeg + 1
    match winner 0 0 ps with
    | some w =>
      if w.cut.extra > 0 then
        absorbed := absorbed + 1
        if firstAbs.isNone then firstAbs := some vs
      match w.row.confirmIdx with
      | some k =>
        if w.row.seg.endedBy == some .noGap && w.cut.extra == k then
          swallow := swallow + 1
          if firstSwallow.isNone then firstSwallow := some vs
      | none => pure ()
    | none => pure ()
    for k in List.range 9 do
      let pref := confirmedRows (trace (ps.take k) 0)
      if !(pref.isPrefixOf full) then a5Err := a5Err + 1
  IO.println s!"[trace 0..4 len=8] total={total} hasClosed={hasClosed} multiSeg={multiSeg} absorbed={absorbed} swallowConfirmPen={swallow} a5Err={a5Err}"
  IO.println s!"  firstAbs={repr firstAbs} firstSwallow={repr firstSwallow}"

def checkPre079VsFM33 : IO Unit := do
  let mut ntTotal := 0
  let mut ntDiff := 0
  let mut tiedTotal := 0
  let mut tiedDiff := 0
  for len in [3, 4, 5, 6] do
    for vs in genAlt 5 len .down do
      match FM33.Eval.fromDir .down vs with
      | [] => pure ()
      | f :: xs =>
        let tip := f.start.pivot.extreme; let base := f.stop.pivot.extreme
        let nt := xs.all fun p => decide (p.dir = Dir.up) || decide (p.start.pivot.extreme ≠ tip)
        let oFM := observeBreakFractal .up .noGap tip base 1 [elem f 0] [] false false xs
        let o079 := pre079Obs .up .noGap tip base 1 [elem f 0] [] false false xs
        if nt then
          ntTotal := ntTotal + 1
          if oFM != o079 then ntDiff := ntDiff + 1
        else
          tiedTotal := tiedTotal + 1
          if oFM != o079 then tiedDiff := tiedDiff + 1
  IO.println s!"[FM33 vs Pre079 observeBreakFractal 0..5 len=3..6] noTie: {ntTotal} (diff={ntDiff}) | tied: {tiedTotal} (diff={tiedDiff})"

end AuditExtra

def main : IO Unit := do
  AuditExtra.checkNonGeo 3 3
  AuditExtra.checkNonGeo 3 4
  AuditExtra.checkNonGeo 3 5
  AuditExtra.checkPre079VsFM33
  AuditExtra.checkTrace8
