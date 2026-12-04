import ChanExplore.AbsorbBStableTies
import ChanTest.ClosedFixtures
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order FM33 FM33.Absorb FM33.Absorb.B
namespace Outside
abbrev Ps := List (Pen Int)
def rows (ps : Ps) := confirmedRows (traceB ps 0)
def coords (ps : Ps) := (rows ps).map fun r => (r.seg.firstPen,r.endVertex,r.confirmIdx)
def geo (d : Dir) (ps : Ps) := ps.all fun p => decide (p.dir = d) ||
    (decide (near d p.range = p.start.pivot.extreme) && decide (far d p.range = p.stop.pivot.extreme))
def rnd (s : Nat) := s*48271%2147483647
def makeVals (n s ty : Nat) : List Int × Nat := Id.run do
  let mut s := s
  let mut vs : List Int := [0,6,2,9]
  for i in [:n] do
    s := rnd s
    let v := if i=0 then 3+s%7 else
      if ty=1 then (if i%2==0 then 3+s%6 else 1+s%5)
      else if ty=2 then (if i<4 then s%9 else if i%2==0 then 3+s%6 else 1+s%5)
      else s%10
    vs := Int.ofNat v :: vs
  return (vs.reverse,s)
def sample (nTrials init kind : Nat) : IO Unit := do
  let mut s := init
  let mut prim := 0
  let mut long := 0
  let mut retract := 0
  let mut multi := 0
  let mut violations := 0
  for t in [:nTrials] do
    s := rnd s
    let (vs,s') := makeVals (8+2*(s%4)) s (t%3); s := s'
    let vs := if kind=1 then vs.zipIdx.map fun (v,i) => 100*v+i else vs
    let ps := FM33.Eval.fromDir .down vs
    unless !(geo .up ps && geo .down ps) do continue
    let some w := winner 0 0 ps | continue
    if w.row.seg.endedBy != some .noGap then continue
    prim := prim+1
    let k := w.row.confirmIdx.getD 0
    if k - w.cut.extra < 4 then continue
    long := long+1
    let red := fun (q : Ps) => (reduceB w.cut w.row.seg.endedBy k (q.drop (w.size+1))).1
    let fullRed := red ps
    -- Only first-level late sweep can change the current reduced prefix here.
    for i in [w.size+k+1:ps.length] do
      let old := ps.take i
      let q := red old
      if q.isPrefixOf fullRed then continue
      retract := retract+1
      let some _ := winner 0 0 q | continue
      multi := multi+1
      if multi ≤ 2 then IO.println s!"SAMPLE trial={t} k={i} vs={vs} old={repr (coords old)} full={repr (coords ps)}"
      if !(rows old).isPrefixOf (rows ps) then
        IO.println s!"FAIL trial={t} k={i} vs={vs} nodup={decide (starts ps).Nodup} geo={geo .up ps},{geo .down ps} old={repr (coords old)} full={repr (coords ps)}"
        violations := violations+1
        break
    if violations≥3 then break
  IO.println s!"targeted init={init} kind={kind} trialsLimit={nTrials} noGap={prim} jGe4={long} rewrites={retract} winnerOnRewrite={multi} violations={violations}"
end Outside
def geoTask : IO Unit := do
  let which := ((← IO.getEnv "AUDIT_K").bind String.toNat?).getD 0
  let count := ((← IO.getEnv "AUDIT_Q").bind String.toNat?).getD 2000
  Outside.sample count (32219053+which*17049) which
#eval geoTask
