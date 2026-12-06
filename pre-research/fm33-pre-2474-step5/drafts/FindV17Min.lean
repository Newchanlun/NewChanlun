import ChanExplore.Step5Variants
import ChanTest.ClosedFixtures

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33.Table2474 (SegRow projSegs projRows runC1)
open FM33.Absorb (Row confirmedRows)
open FM33.Step5 (traceV17)

def isPrefix {α} [BEq α] (xs ys : List α) : Bool := xs == ys.take xs.length
def fmtK : Option SegTermKind → String | none => "O" | some .noGap => "N" | some .secondFractal => "F"
def fmtRows (rs : List SegRow) : String :=
  "[" ++ String.intercalate "," (rs.map fun (a,b,k) => s!"({a}->{b},{fmtK k})") ++ "]"

def confMain (ps : List (Pen Int)) : List SegRow :=
  (runC1 ps 0).filter (fun r => r.2.2.isSome)

def confV17 (ps : List (Pen Int)) : List SegRow :=
  projRows (confirmedRows (traceV17 ps 0))

partial def searchLen (maxP targetLen : Nat) (dir : Dir) (up : Bool) (depth : Nat) (x : Nat)
    (vs : Array Int) (chk : List (Pen Int) → List SegRow) : Option (List Int × Nat × List SegRow × List SegRow) := Id.run do
  if depth == targetLen then
    let xs := vs.toList
    let ps := FM33.Eval.fromDir dir xs
    let full := chk ps
    for k in [6:ps.length] do
      let pre := chk (ps.take k)
      if !isPrefix pre full then
        return some (xs, k, pre, full)
    return none
  for y in [:maxP+1] do
    if (if up then x < y else y < x) then
      if let some r := searchLen maxP targetLen dir (!up) (depth + 1) y (vs.push (.ofNat y)) chk then
        return some r
  return none

def main : IO Unit := do
  for (lbl, chk) in [("Main_C1", confMain), ("V17_ByPos", confV17)] do
    let mut found := false
    for len in [8:13] do
      if found then break
      let tasks := (List.range 6).map fun x =>
        Task.spawn fun _ => searchLen 5 len .up true 0 x #[.ofNat x] chk
      for t in tasks do
        if let some (xs, k, pre, full) := t.get then
          IO.println s!"[{lbl}] shortest(maxP=5) n={len} UP v={xs} k={k}: pre={fmtRows pre} full={fmtRows full}"
          found := true; break
      if !found then
        IO.println s!"[{lbl}] n={len} maxP=5: 0 rewrites"
      (← IO.getStdout).flush
