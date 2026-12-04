import ChanExplore.AbsorbProof
import ChanTest.ClosedFixtures
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order FM33 FM33.Absorb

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

def main : IO Unit := do
  let mut swNoTie := 0
  let mut swTied := 0
  let mut absNoTie := 0
  let mut absTied := 0
  for vs in genAlt 4 8 .up do
    let ps := FM33.Eval.fromDir .up vs
    match winner 0 0 ps with
    | some w =>
      if w.row.seg.endedBy == some .noGap then
        match w.row.confirmIdx, ps.drop w.size with
        | some k, f :: rest =>
          let d := f.dir.flip
          let tip := f.start.pivot.extreme
          let ntPref := (rest.take k).all fun p => decide (p.dir = d) || decide (p.start.pivot.extreme ≠ tip)
          if w.cut.extra > 0 then
            if ntPref then absNoTie := absNoTie + 1 else absTied := absTied + 1
          if w.cut.extra == k then
            if ntPref then swNoTie := swNoTie + 1 else swTied := swTied + 1
        | _, _ => pure ()
    | none => pure ()
  IO.println s!"[trace 0..4 len=8 noGap] absNoTie={absNoTie} absTied={absTied} swNoTie={swNoTie} swTied={swTied}"
