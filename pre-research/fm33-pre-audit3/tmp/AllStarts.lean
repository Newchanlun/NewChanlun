import ChanExplore.AbsorbB
import ChanTest.ClosedFixtures
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order FM33 FM33.Absorb FM33.Absorb.B

namespace Independent
abbrev Ps := List (Pen Int)
abbrev Rs := List (Row Int)
def both (ps : Ps) (start : Nat) : Rs × Rs :=
  (confirmedRows (trace ps start), confirmedRows (traceB ps start))
def coords (rs : Rs) := rs.map fun r => (r.seg.firstPen,r.endVertex,r.confirmIdx)
def gp (d : Dir) (ps : Ps) : Bool :=
  ps.all fun p => decide (p.dir = d) ||
    (decide (near d p.range = p.start.pivot.extreme) && decide (far d p.range = p.stop.pivot.extreme))

structure NS where
  n : Nat := 0
  checks : Nat := 0
  badA : Nat := 0
  badB : Nat := 0
  deriving Inhabited, Repr
abbrev Hist := List (Array (Rs × Rs))
-- Cache nonzero-start rows; excess starts are exactly empty by drop and zero fuel.
def extra (ps : Ps) := (Array.range ps.length).map fun j => both ps (j+1)
def fetch (a : Array (Rs × Rs)) (j : Nat) := a[j]?.getD ([],[])
def verify (vs : List Int) (curr : Array (Rs × Rs)) (hist : Hist) (s : NS)
    (skip : Nat) : IO NS := do
  let mut st := {s with n := s.n+1}
  for j in [:curr.size] do
    if j+1 == skip then continue
    let (a,b) := curr[j]!
    for (h,k) in hist.zipIdx do
      let (a',b') := fetch h j
      let ea := !a'.isPrefixOf a; let eb := !b'.isPrefixOf b
      if ea || eb then IO.println s!"FAIL input={vs}, start={j+1}, reverse-prefix-idx={k}"
      st := {st with checks := st.checks+1, badA := st.badA+ea.toNat, badB := st.badB+eb.toNat}
  return st

def exdfs (left n : Nat) (first : Dir) (up : Bool) (rev : List Int) (hist : Hist) (cs : Array NS) :
    IO (Array NS) := do
  match left with
  | 0 => return cs
  | f+1 =>
    let mut cs := cs
    for i in [:5] do
      let y := Int.ofNat i
      if (if up then rev.head! < y else y < rev.head!) then
        let w := y::rev; let vs := w.reverse
        let ps := FM33.Eval.fromDir first vs
        let arr := extra ps
        let hs := arr::hist
        if n+1 ≥ 3 then
          let t ← verify vs arr hs cs[n+1]! 0
          cs := cs.set! (n+1) t
        cs ← exdfs f (n+1) first (!up) w hs cs
    return cs

def runEX (d : Dir) (x n : Nat) : IO Unit := do
  let cs ← exdfs n 0 d (decide (d = .up)) [x] [#[]] (Array.replicate (n+1) {})
  for (q,i) in cs.toList.zipIdx do
    if q.n>0 then IO.println s!"n={i} chains={q.n} newlyChecked={q.checks} badA={q.badA} badB={q.badB}"
def rnd (s : Nat) := 48271*s % 2147483647
def sample (n s : Nat) : List Int × Nat := Id.run do
  let mut s := rnd s
  let mut up := s % 2 == 0
  s := rnd s
  let mut x := (if up then s%6 else 1+s%6)
  let mut vs := [Int.ofNat x]
  for _ in [:n] do
    s := rnd s
    x := if up then x+1+s%(6-x) else s%x
    vs := Int.ofNat x :: vs
    up := !up
  return (vs.reverse,s)


def randomRemaining (n seed : Nat) : IO Unit := do
  let mut s := seed
  let mut seen : Std.HashSet (List Int) := {}
  let mut counts : NS := {}
  while seen.size < 2300 do
    let (vs,s') := sample n s; s := s'
    if seen.contains vs then continue
    seen := seen.insert vs
    let ps := FM33.Eval.pens vs
    let hist := ps.inits.map extra
    counts ← verify vs (hist.getLast?.getD #[]) hist counts (1+s%(n-1))
  IO.println s!"n={n} chains={counts.n} newlyChecked={counts.checks} badA={counts.badA} badB={counts.badB}"
end Independent
def allStarts : IO Unit := do
  let val ← IO.getEnv "AUDIT_MODE"
  let x := ((← IO.getEnv "AUDIT_X").bind String.toNat?).getD 0
  let n := ((← IO.getEnv "AUDIT_N").bind String.toNat?).getD 5
  if val == some "random" then Independent.randomRemaining n (134155+n*971)
  else Independent.runEX (if val == some "down" then .down else .up) x n
#eval allStarts
