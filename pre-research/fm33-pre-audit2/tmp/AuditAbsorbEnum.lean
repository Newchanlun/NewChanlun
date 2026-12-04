import ChanExplore.AbsorbProof
import ChanTest.ClosedFixtures

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order FM33 FM33.Absorb

namespace AuditEnum

-- Generate all strictly alternating vertex sequences of `n` pens (n+1 vertices)
-- with values in `0..maxP`, first pen direction `firstDir`.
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

structure Stats where
  total : Nat := 0
  noTieCount : Nat := 0
  noTieFracHit : Nat := 0
  noTieAbsorbed : Nat := 0   -- c.extra > 0
  -- Errors when noTie holds (all MUST be 0!)
  errReduceNone : Nat := 0
  errA1Fwd : Nat := 0
  errA1Rev : Nat := 0
  errA1None : Nat := 0
  errA2 : Nat := 0
  errA3 : Nat := 0
  errA4 : Nat := 0
  errObsEq : Nat := 0        -- FM33.observeBreakFractal vs prod observeBreak on reduced
  -- Tied behavior counts (when noTie is FALSE)
  tiedCount : Nat := 0
  tiedA1Fail : Nat := 0
  tiedA1FwdFail : Nat := 0   -- fracIdx = some k, yet A1_forward conclusion fails
  tiedA1RevFail : Nat := 0   -- fracIdx = none, yet mainIdx = some _
  tiedSwallow : Nat := 0     -- fracIdx = some k and c.extra = k (swallowed confirming pen!)
  tiedA4Fail : Nat := 0
  firstTiedA1Rev : Option (List Int) := none
  firstTiedA1Fwd : Option (List Int) := none
  firstTiedA4Fail : Option (List Int) := none

def fitsB (d : Dir) (q : Pen Int) : Bool :=
  decide (near d q.range = q.start.pivot.extreme ∧ far d q.range = q.stop.pivot.extreme)

def checkChain (d : Dir) (vs : List Int) (st : Stats) : Stats :=
  match FM33.Eval.fromDir d.flip vs with
  | [] => st
  | f :: xs =>
    let tip := f.start.pivot.extreme
    let base := f.stop.pivot.extreme
    let nt := xs.all fun p => decide (p.dir = d) || decide (p.start.pivot.extreme ≠ tip)
    let fi := fracIdx d tip base 1 xs
    let st := { st with total := st.total + 1 }
    match reduce d f xs with
    | none =>
      if nt then { st with noTieCount := st.noTieCount + 1, errReduceNone := st.errReduceNone + 1 }
      else { st with tiedCount := st.tiedCount + 1 }
    | some c =>
      let mi := mainIdx d c.head.start.pivot.extreme c.head.stop.pivot.extreme 1 (xs.drop c.extra)
      let r2 := reduce d c.head (xs.drop c.extra)
      let a4ok := r2 == some ⟨c.head, 0⟩
      if nt then
        let st := { st with
          noTieCount := st.noTieCount + 1
          noTieFracHit := st.noTieFracHit + (if fi.isSome then 1 else 0)
          noTieAbsorbed := st.noTieAbsorbed + (if c.extra > 0 then 1 else 0) }
        let (eFwd, eRev, eNone) := match fi, mi with
          | some k, some j =>
            let fwdOk := k == c.extra + 2 && j == 2 && (c.apply xs)[2]? == (f :: xs)[k]?
            (if fwdOk then 0 else 1, if j == 2 && k == c.extra + j then 0 else 1, 0)
          | some _, none => (1, 0, 1)
          | none, some _ => (0, 1, 1)
          | none, none => (0, 0, 0)
        let red := c.apply xs
        let a2ok := decide (red.IsChain (fun a b => a.stop.pivot = b.start.pivot)) &&
          red.all (fun p => decide (p.dir = d) || fitsB d p) &&
          decide (c.head.dir = f.dir)
        let pushed := pushPens d 1 [elem f 0] (xs.take c.extra)
        let a3ok := match pushed with
          | [n] => n.range == c.head.range
          | _ => false
        let obsOrig := observeBreakFractal d .noGap tip base 1 [elem f 0] [] false false xs
        let obsRed := observeBreak d .noGap c.head.start.pivot.extreme c.head.stop.pivot.extreme 1 [elem c.head 0] [] false false (xs.drop c.extra)
        let obsOk := obsOrig == obsRed
        { st with
          errA1Fwd := st.errA1Fwd + eFwd
          errA1Rev := st.errA1Rev + eRev
          errA1None := st.errA1None + eNone
          errA2 := st.errA2 + (if a2ok then 0 else 1)
          errA3 := st.errA3 + (if a3ok then 0 else 1)
          errA4 := st.errA4 + (if a4ok then 0 else 1)
          errObsEq := st.errObsEq + (if obsOk then 0 else 1) }
      else
        let (fwdFail, revFail, swallow) := match fi, mi with
          | some k, some j =>
            let ok := k == c.extra + 2 && j == 2 && (c.apply xs)[2]? == (f :: xs)[k]?
            (!ok, false, c.extra == k)
          | some k, none => (true, false, c.extra == k)
          | none, some _ => (false, true, false)
          | none, none => (false, false, false)
        let anyFail := fwdFail || revFail
        { st with
          tiedCount := st.tiedCount + 1
          tiedA1Fail := st.tiedA1Fail + (if anyFail then 1 else 0)
          tiedA1FwdFail := st.tiedA1FwdFail + (if fwdFail then 1 else 0)
          tiedA1RevFail := st.tiedA1RevFail + (if revFail then 1 else 0)
          tiedSwallow := st.tiedSwallow + (if swallow then 1 else 0)
          tiedA4Fail := st.tiedA4Fail + (if a4ok then 0 else 1)
          firstTiedA1Rev := if revFail && st.firstTiedA1Rev.isNone then some vs else st.firstTiedA1Rev
          firstTiedA1Fwd := if fwdFail && st.firstTiedA1Fwd.isNone then some vs else st.firstTiedA1Fwd
          firstTiedA4Fail := if !a4ok && st.firstTiedA4Fail.isNone then some vs else st.firstTiedA4Fail }

def runLen (maxP len : Nat) (d : Dir) : IO Stats := do
  let chains := genAlt maxP len d.flip
  let st := chains.foldl (fun acc vs => checkChain d vs acc) {}
  IO.println s!"len={len} dir={if d == .up then "up" else "down"} total={st.total} noTie={st.noTieCount} (hit={st.noTieFracHit}, absorbed={st.noTieAbsorbed}) | noTieErrs=(redNone:{st.errReduceNone}, fwd:{st.errA1Fwd}, rev:{st.errA1Rev}, none:{st.errA1None}, A2:{st.errA2}, A3:{st.errA3}, A4:{st.errA4}, obsEq:{st.errObsEq}) | tied={st.tiedCount} (A1fail:{st.tiedA1Fail} [fwd:{st.tiedA1FwdFail}, rev:{st.tiedA1RevFail}], swallow:{st.tiedSwallow}, A4fail:{st.tiedA4Fail})"
  if st.firstTiedA1Rev.isSome || st.firstTiedA1Fwd.isSome || st.firstTiedA4Fail.isSome then
    IO.println s!"  witnesses: rev={repr st.firstTiedA1Rev} fwd={repr st.firstTiedA1Fwd} A4={repr st.firstTiedA4Fail}"
  return st

-- Also check A5 & trace behavior on 0..4, len=6..7 (and 0..5, len=6)
def checkTrace (maxP len : Nat) : IO Unit := do
  let chains := genAlt maxP len .up
  let mut total := 0
  let mut closedCount := 0
  let mut absorbedCount := 0
  let mut swallowCount := 0
  let mut a5Err := 0
  let mut firstSwallow : Option (List Int) := none
  for vs in chains do
    total := total + 1
    let ps := FM33.Eval.fromDir .up vs
    let full := confirmedRows (trace ps 0)
    if !full.isEmpty then closedCount := closedCount + 1
    match winner 0 0 ps with
    | some w =>
      if w.cut.extra > 0 then absorbedCount := absorbedCount + 1
      match w.row.confirmIdx with
      | some k =>
        if w.row.seg.endedBy == some .noGap && w.cut.extra == k then
          swallowCount := swallowCount + 1
          if firstSwallow.isNone then firstSwallow := some vs
      | none => pure ()
    | none => pure ()
    for k in List.range (len + 1) do
      let pref := confirmedRows (trace (ps.take k) 0)
      if !(pref.isPrefixOf full) then a5Err := a5Err + 1
  IO.println s!"[trace 0..{maxP} len={len}] total={total} hasClosed={closedCount} absorbed={absorbedCount} swallowConfirmPen={swallowCount} a5Err={a5Err} firstSwallow={repr firstSwallow}"

end AuditEnum

def main : IO Unit := do
  IO.println "=== Exhaustive enumeration: prices 0..5, lengths 2..8 pens (d = .up, f = .down) ==="
  for len in [2, 3, 4, 5, 6, 7, 8] do
    let _ ← AuditEnum.runLen 5 len .up
  IO.println "\n=== Dual direction spot check: prices 0..5, lengths 2..6 pens (d = .down, f = .up) ==="
  for len in [2, 3, 4, 5, 6] do
    let _ ← AuditEnum.runLen 5 len .down
  IO.println "\n=== Trace & A5 exhaustive check ==="
  AuditEnum.checkTrace 4 6
  AuditEnum.checkTrace 4 7
  AuditEnum.checkTrace 5 6
