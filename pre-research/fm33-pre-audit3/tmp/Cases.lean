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

def v : List Int := [9,5,8,4,12,5,9,7,11,4,6,1,8,3,10,6,9]
def tiedDrop : List Int := [0,2,0,3,1,2,1,3]
def checks : IO Unit := do
  for vs in [v,rank v] do
    stats vs
    let ps := FM33.Eval.pens vs
    let a := confirmedRows (traceB (ps.take 11) 0)
    let b := confirmedRows (traceB ps 0)
    IO.println s!"k11: {repr (info a)} <+: {repr (info b)}? {a.isPrefixOf b} strict={decide (a.length < b.length)}"
  let ps := FM33.Eval.pens tiedDrop
  if let f::xs := ps then
    let d := f.dir.flip; let tip := f.start.pivot.extreme; let L := f.stop.pivot.extreme
    if let some c := reduce d f xs then
      let flags := (List.range (xs.length+1)).map fun i => mark d tip L 1 0 (xs.take i)
      IO.println s!"R1 chain={linksOK ps} geoUp={gp .up ps} geoDown={gp .down ps} vertices={tiedDrop} fracIdx={repr (fracIdx d tip L 1 xs)} lastByPrefix={flags} extra={c.extra} result={repr (line (c.apply xs))} old_i2_survives={(ps[2]?).any (fun p => decide (p ∈ c.apply xs))}"
  let vs' : List Int := [5,1,3,0,2,0,3,1,2,1,3]
  let ps' := FM33.Eval.pens vs'
  if let some w := winner 0 0 ps' then
    IO.println s!"R1 in trace: {vs'} size={w.size} k={repr w.row.confirmIdx} noGap={w.row.seg.endedBy == some .noGap} extra={w.cut.extra}"
  for (name,vs,ps) in [("min", ([0,1,0,3,0,3,1,2,0] : List Int), Regression.a5Min),
      ("real",[0,6,2,10,4,10,6,8,5,7,3],Regression.a5Real)] do
    let some w := winner 0 0 ps | throw (IO.userError "missing winner")
    let fxs := ps.drop w.size
    let k := w.row.confirmIdx.getD 0
    let raw := fxs[k]?
    let reduced := (w.cut.apply fxs.tail)[k-w.cut.extra]?
    IO.println s!"R3 {name} vs={vs} winner={w.size} k={k} extra={w.cut.extra} reducedIdx={k-w.cut.extra} rawHit={repr (line raw.toList)} reducedHit={repr (line reduced.toList)} samePen={(raw.isSome && raw == reduced)}"
  IO.println s!"R6 A4 twice={repr (Regression.reduceTwice .up Regression.a4Old)}"
  let us := Regression.upper79
  let bars := klineNormalize ⟨.up⟩ (Regression.rawBarsInt [9,5,8,4,12,5,9,7,11,4,6,1])
  if let some w := winner 0 0 us then
    let some f := (us.drop w.size).head? | throw (IO.userError "missing first")
    let h := w.cut.head
    let st := (bars.drop h.start.pivot.center).take (h.stop.pivot.center-h.start.pivot.center+1)
    let ranges := (pushPens Dir.down 1 [elem f 0] ((us.drop (w.size+1)).take w.cut.extra)).map (fun n => (n.range.lo,n.range.hi))
    IO.println s!"R5/A3 upper: winner={w.size}, k={repr w.row.confirmIdx} extra={w.cut.extra} f={repr (line [f])}; cut={repr (line [h])}; pushFeatureRanges={repr ranges}, validF={decide (ValidPenPair oldPenRule bars f.start.pivot f.stop.pivot)} validCut={decide (ValidPenPair oldPenRule bars h.start.pivot h.stop.pivot)}, maxIntermediate={repr ((st.map fun x => x.range.hi).max?)}"
  for (nm,vs) in FM33.Absorb.Eval.inputs do
    let ps := FM33.Absorb.Eval.pensOf vs
    let vv := (ps.head?.map fun p => p.start.pivot.extreme).toList ++ ps.map fun p => p.stop.pivot.extreme
    IO.println s!"R10 {nm}: {repr vv}"
#eval checks

#check @B3
#check @B3_ties
-- Check the exact (elaborated) weaker interface with the stronger theorem, without publishing a theorem.
#check (fun {P : Type} [LinearOrder P] (ps : List (Pen P)) (k start : Nat)
   (ch : ps.IsChain links) (hg : ∀ d, geometry d ps) (_ : (starts ps).Nodup) =>
   (B3_ties ps k start ch hg : confirmedRows (traceB (ps.take k) start) <+: confirmedRows (traceB ps start)))

end Check
