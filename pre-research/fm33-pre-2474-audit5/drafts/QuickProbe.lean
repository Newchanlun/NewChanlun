import ChanExplore.Step5Variants
import ChanExplore.ComboGate
import ChanExplore.RawValid
import ChanTest.ClosedFixtures

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33.Table2474 (SegRow projRows runC1)
open FM33.Absorb (Row confirmedRows)
open FM33.Combo.Variants (traceD3)
open FM33.ComboGate (traceGateNext)
open FM33.Step4 (RawSegValid)
open FM33.Step5

def fmtDir (d : Dir) : String := if d = .up then "UP" else "DN"
def fmtK : Option SegTermKind → String | none => "O" | some .noGap => "N" | some .secondFractal => "F"
def fmtRows (rs : List SegRow) : String :=
  "[" ++ String.intercalate "," (rs.map fun (a,b,k) => s!"({a}->{b},{fmtK k})") ++ "]"
def isPrefix {α} [BEq α] (xs ys : List α) : Bool := xs == ys.take xs.length

def nextSeed (s : Nat) : Nat := (48271 * s) % 2147483647
def genRandom (seed : Nat) (n : Nat) (maxP : Nat) (firstUp : Bool) : Nat × List Int := Id.run do
  let mut s := nextSeed seed
  let mut x := if firstUp then s % maxP else 1 + (s % maxP)
  let mut rev : List Int := [Int.ofNat x]
  let mut up := firstUp
  for _ in [:n] do
    s := nextSeed s
    let y := if up then x + 1 + (s % (maxP - x)) else s % x
    x := y; up := !up; rev := Int.ofNat x :: rev
  return (s, rev.reverse)

structure Res where
  total : Nat := 0
  badC : Nat := 0
  badO : Nat := 0
  rw : Nat := 0
  diffM : Nat := 0
  diffD3 : Nat := 0
  diffGN : Nat := 0
  wBadC : Option String := none
  wBadO : Option String := none
  wRw : Option String := none
  wDiffD3 : Option String := none
  deriving Inhabited

def chk (tr : List (Pen Int) → Nat → List (Row Int)) (dir : Dir) (xs : List Int) (st : Res) : Res := Id.run do
  let ps := FM33.Eval.fromDir dir xs
  let rows := tr ps 0
  let srows := projRows rows
  let mut bc := false; let mut bo := false
  for r in srows do
    if !decide (RawSegValid ps r) then
      if r.2.2.isSome then bc := true else bo := true
  let mut rw := false; let mut rwK := 0
  let fullConf := projRows (confirmedRows rows)
  for k in [3:ps.length] do
    let preConf := projRows (confirmedRows (tr (ps.take k) 0))
    if !isPrefix preConf fullConf then rw := true; rwK := k; break
  let mrows := runC1 ps 0
  let d3rows := projRows (traceD3 ps 0)
  let nrows := projRows (traceGateNext ps 0)
  return {
    total := st.total + 1
    badC := st.badC + bc.toNat
    badO := st.badO + bo.toNat
    rw := st.rw + rw.toNat
    diffM := st.diffM + (srows != mrows).toNat
    diffD3 := st.diffD3 + (srows != d3rows).toNat
    diffGN := st.diffGN + (srows != nrows).toNat
    wBadC := if bc && st.wBadC.isNone then some s!"{fmtDir dir} {xs} => {fmtRows srows}" else st.wBadC
    wBadO := if bo && st.wBadO.isNone then some s!"{fmtDir dir} {xs} => {fmtRows srows}" else st.wBadO
    wRw := if rw && st.wRw.isNone then
      some s!"{fmtDir dir} {xs} k={rwK}: pre={fmtRows (projRows (confirmedRows (tr (ps.take rwK) 0)))} full={fmtRows fullConf}"
      else st.wRw
    wDiffD3 := if srows != d3rows && st.wDiffD3.isNone then
      some s!"{fmtDir dir} {xs}: var={fmtRows srows} D3={fmtRows d3rows}"
      else st.wDiffD3
  }

partial def dfs (p lim : Nat) (tr : List (Pen Int) → Nat → List (Row Int)) (dir : Dir) (up : Bool)
    (depth : Nat) (x : Nat) (vs : Array Int) (st : Res) : Res := Id.run do
  let mut st := st
  if depth ≥ 6 then st := chk tr dir vs.toList st
  if depth < lim then
    for y in [:p+1] do
      if (if up then x < y else y < x) then
        st := dfs p lim tr dir (!up) (depth + 1) y (vs.push (.ofNat y)) st
  return st

def runOneStr (name : String) (tr : List (Pen Int) → Nat → List (Row Int)) : String := Id.run do
  let mut stE : Res := {}
  for d in [Dir.up, .down] do
    for x in [:4] do
      stE := dfs 3 8 tr d (d == .up) 0 x #[.ofNat x] stE
  let mut stR : Res := {}
  for (base, p) in [(20261205, 8), (20269999, 16)] do
    for n in [12:25] do
      let mut seed := (base + n * 1000003) % 2147483647
      for dir in [Dir.up, .down] do
        for _ in [:40] do
          let (next, xs) := genRandom seed n p (dir == .up)
          seed := next
          stR := chk tr dir xs stR
  let mut out : List String := [
    s!"[{name}]",
    s!"  ENUM(0..3,6..8): tot={stE.total} badC={stE.badC} badO={stE.badO} rw={stE.rw} dMain={stE.diffM} dD3={stE.diffD3} dGN={stE.diffGN}"
  ]
  if let some w := stE.wBadC then out := out ++ [s!"    E.badC: {w}"]
  if let some w := stE.wBadO then out := out ++ [s!"    E.badO: {w}"]
  if let some w := stE.wRw then out := out ++ [s!"    E.rw:   {w}"]
  if let some w := stE.wDiffD3 then out := out ++ [s!"    E.dD3:  {w}"]
  out := out ++ [s!"  RAND(12..24):    tot={stR.total} badC={stR.badC} badO={stR.badO} rw={stR.rw} dMain={stR.diffM} dD3={stR.diffD3} dGN={stR.diffGN}"]
  if let some w := stR.wBadC then out := out ++ [s!"    R.badC: {w}"]
  if let some w := stR.wBadO then out := out ++ [s!"    R.badO: {w}"]
  if let some w := stR.wRw then out := out ++ [s!"    R.rw:   {w}"]
  if let some w := stR.wDiffD3 then out := out ++ [s!"    R.dD3:  {w}"]
  return String.intercalate "\n" out

def main : IO Unit := do
  let list : List (String × (List (Pen Int) → Nat → List (Row Int))) :=
    [("D3", traceD3),
     ("V2_OrigBase", traceV2),
     ("V4_AbortFirst", traceV4),
     ("V10_NoFirstAbsorb", traceV10),
     ("V12a_TieAtL", traceV12a),
     ("V12a_FullSweep", traceV12aSweep),
     ("V12b_TieAtBase", traceV12b),
     ("V13_NoConfirmAbsorb", traceV13),
     ("V17_ByPosition", traceV17),
     ("V14_StrictSweep1", traceV14Strict)]
  let tasks := list.map fun (name, tr) =>
    Task.spawn fun _ => runOneStr name tr
  for t in tasks do
    IO.println t.get
    (← IO.getStdout).flush
