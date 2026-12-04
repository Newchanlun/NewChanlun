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
structure S where
  chains : Nat := 0
  checks : Nat := 0
  hit : Nat := 0
  boundBad : Nat := 0
  lost : Nat := 0
  strict : Nat := 0
  multiA : Nat := 0
  multiB : Nat := 0
  ex : List (List Int × Nat × Nat) := []
  badA : Nat := 0
  badB : Nat := 0
  deriving Inhabited, Repr

def account (st : S) (vs : List Int) (ps : Ps) (rs : Rs × Rs)
    (parents : List (Rs × Rs)) (withC : Bool := true) : IO S := do
  unless gp .up ps && gp .down ps && FM33.Eval.loyal vs ps do
    throw <| IO.userError s!"chain/geo/fixture mismatch {vs}"
  let mut s := {st with
    chains := st.chains+1, checks := st.checks+parents.length,
    multiA := st.multiA + (rs.1.length ≥ 2 : Bool).toNat, multiB := st.multiB + (rs.2.length ≥ 2 : Bool).toNat}
  for ((a,b),i) in parents.zipIdx do
    let ea := !a.isPrefixOf rs.1
    let eb := !b.isPrefixOf rs.2
    if ea || eb then
      IO.println s!"FAIL vs={vs} prefixOrderIndex={i} A_old_new={repr (coords a, coords rs.1)} B_old_new={repr (coords b, coords rs.2)}"
      s := {s with badA := s.badA+ea.toNat, badB := s.badB+eb.toNat}
  if withC then
    if let f::xs := ps then
      let d := f.dir.flip
      if let some k := fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs then
        s := {s with hit := s.hit+1}
        if let some c := reduce d f xs then
          let err := c.extra+2 > k
          let gap := c.extra+2 < k
          let got := (c.apply xs)[k-c.extra]?
          let ok := got.isSome && got == ps[k]?
          s := {s with
            boundBad := s.boundBad+(decide err).toNat, lost := s.lost+(!ok).toNat,
            strict := s.strict+(decide gap).toNat, ex := if gap && s.ex.length < 2 then (vs,k,c.extra)::s.ex else s.ex}
          if err || !ok then IO.println s!"C1 FAIL {vs} k={k} extra={c.extra}"
        else throw <| IO.userError s!"reduce=none on hit {vs}"
  return s

-- All prefixes' actual rows are cached down the DFS path. Verify the parent pen list really is
-- the immediate prefix (including pivot provenance); no comparison on row summaries.
def dfs (left n : Nat) (first : Dir) (up : Bool) (rev : List Int) (old : Ps)
    (history : List (Rs × Rs)) (counts : Array S) : IO (Array S) := do
  match left with
  | 0 => return counts
  | fuel+1 =>
    let mut counts := counts
    for y in [:5] do
      let v := Int.ofNat y
      if (if up then rev.head! < v else v < rev.head!) then
        let nv := v::rev
        let vs := nv.reverse
        let ps := FM33.Eval.fromDir first vs
        unless ps.take n == old && ps.length == n+1 do throw <| IO.userError "non-prefix fixture"
        let rs := both ps 0
        let h := rs::history
        if n+1 ≥ 3 then
          let st ← account counts[n+1]! vs ps rs h
          counts := counts.set! (n+1) st
        counts ← dfs fuel (n+1) first (!up) nv ps h counts
    return counts

def exhaustive (first : Dir) (x fuel : Nat) : IO Unit := do
  let cs ← dfs fuel 0 first (decide (first = .up)) [x] [] [both [] 0] (Array.replicate (fuel+1) {})
  for (s,i) in cs.toList.zipIdx do
    if s.chains > 0 then
      IO.println s!"n={i} chains={s.chains} comparisonsPerModel={s.checks} hit={s.hit} boundBad={s.boundBad} missingOrWrongPen={s.lost} strict={s.strict} multiA={s.multiA} multiB={s.multiB} badA={s.badA} badB={s.badB} examples={repr s.ex.reverse}"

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

def randomCheck (n seed target : Nat) : IO Unit := do
  let mut s := seed
  let mut seen : Std.HashSet (List Int) := {}
  let mut sums : S := {}
  let mut other := 0
  let mut err := 0
  while seen.size < target do
    let (vs,s') := sample n s
    s := s'
    if seen.contains vs then continue
    seen := seen.insert vs
    let ps := FM33.Eval.pens vs
    let full := both ps 0
    let inits := ps.inits
    sums ← account sums vs ps full (inits.map (both · 0))
    -- An additional nonzero start on every random input.
    let start := 1+s%(n-1)
    let r := both ps start
    for (q,k) in inits.zipIdx do
      let (a,b) := both q start
      other := other+1
      if !(a.isPrefixOf r.1 && b.isPrefixOf r.2) then
        err := err+1; IO.println s!"FAIL random start={start} k={k} vs={vs}"
  IO.println s!"n={n} distinct={seen.size} seed={seed} checkStart0={sums.checks} checkNonzero={other} badA={sums.badA} badB={sums.badB} badNonzero={err} multiA={sums.multiA} multiB={sums.multiB} C1hits={sums.hit} boundBad={sums.boundBad} lost={sums.lost}"
end Independent

def runAudit : IO Unit := do
  let val ← IO.getEnv "AUDIT_MODE"
  let x := ((← IO.getEnv "AUDIT_X").bind String.toNat?).getD 0
  let n := ((← IO.getEnv "AUDIT_N").bind String.toNat?).getD 5
  if val == some "random" then
    Independent.randomCheck n (134155+n*971) 2300
  else Independent.exhaustive (if val == some "down" then .down else .up) x n

#eval runAudit
