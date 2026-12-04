import ChanExplore.AbsorbBStableTies
import ChanTest.AbsorbRegression
import ChanTest.AbsorbBWitness
import ChanTest.AbsorbEval

namespace Check
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order FM33 FM33.Absorb FM33.Absorb.B
abbrev Ps := List (Pen Int)
def gp (d : Dir) (ps : Ps) : Bool := ps.all fun p => decide (p.dir = d) ||
  (decide (near d p.range = p.start.pivot.extreme) && decide (far d p.range = p.stop.pivot.extreme))
def linksOK (ps : Ps) := decide (ps.IsChain (fun a b => a.stop.pivot = b.start.pivot))
def info (rs : List (Row Int)) := rs.map fun r => (r.seg.firstPen,r.endVertex,r.confirmIdx)
def line (ps : Ps) := ps.map fun p => (p.start.pivot.extreme,p.stop.pivot.extreme)
def edges (ps : Ps) := ps.map fun p => (p.start.pivot.first/4,p.stop.pivot.first/4)
def path : Nat → Ps → List Ps
  | 0,_ => []
  | n+1,ps => match winner 0 0 ps with
    | none => []
    | some w =>
      let qs := (reduceB w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size+1))).1
      qs :: path n qs

def boundary (ps : Ps) := Id.run do
  let some w := winner 0 0 ps | return none
  let some a := ps.head? | return none
  let f::xs := ps.drop w.size | return none
  let d := a.dir
  let tip := f.start.pivot.extreme; let base := f.stop.pivot.extreme
  let some k := fracIdx d tip base 1 xs | return none
  let some c := reduce d f xs | return none
  let j := mainIdx d c.head.start.pivot.extreme c.head.stop.pivot.extreme 1 (xs.drop c.extra)
  let nt := fun (l : Nat) => (xs.take l).all fun p => decide (p.dir=d) || decide (p.start.pivot.extreme ≠ tip)
  let old := (f::xs)[k]?
  let new := (c.apply xs)[k-c.extra]?
  return some (w.size, decide (f.dir ≠ d),linksOK (f::xs),k,c.extra,j,nt k,nt (c.extra+j.getD 0),
    old.isSome && new == old,old.map fun p => (p.start.pivot.extreme,p.stop.pivot.extreme))

def stats (vs : List Int) : IO Unit := do
  let ps := FM33.Eval.pens vs
  let full := confirmedRows (traceB ps 0)
  IO.println s!"vs={vs} chain={linksOK ps} geometryUp={gp .up ps} geometryDn={gp .down ps} nodup={decide (starts ps).Nodup} boundary={repr (boundary ps)} fullB={repr (info full)} A={repr (info (confirmedRows (trace ps 0)))}"
  for k in [1:ps.length+1] do
    let x := ps.take (k-1); let y := ps.take k
    let left := confirmedRows (traceB x 0)
    for ((q,r),i) in ((path ps.length x).zip (path ps.length y)).zipIdx do
      if !(q.isPrefixOf r) then IO.println s!"  rewrite step {k-1}->{k} level={i+1} before={repr (edges q)} after={repr (edges r)} BprefixOld={repr (info left)} BprefixNew={repr (info (confirmedRows (traceB y 0)))} allRowsPrefix={left.isPrefixOf full}"

def rank (vs : List Int) := vs.zipIdx.map fun (v,i) => 100*v+i

def trial : IO Unit := do
  let v := [5,1,3,0,1,0,2,1,3,1,8,3,10,6,9,5,7,4,8,3,7,1,10,3,7,5,9,6,8,1,8,3,10,4,8,2]
  stats v
  for n in [20,24,30] do
    let v' := v.take n
    stats v'
end Check
#eval Check.trial
