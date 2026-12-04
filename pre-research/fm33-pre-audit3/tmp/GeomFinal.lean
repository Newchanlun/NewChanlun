import ChanExplore.AbsorbBStableTies
import ChanTest.ClosedFixtures
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order FM33 FM33.Absorb FM33.Absorb.B
namespace Shr
def g (d : Dir) (ps : List (Pen Int)) := ps.all fun p => decide (p.dir = d) ||
    (decide (near d p.range = p.start.pivot.extreme) && decide (far d p.range = p.stop.pivot.extreme))
def probe (vs : List Int) (d : Dir := .down) := Id.run do
  let ps := FM33.Eval.fromDir d vs
  let b := fun q => confirmedRows (traceB q 0)
  let display := fun (rs : List (Row Int)) => rs.map (fun r => (r.seg.firstPen,r.endVertex,r.confirmIdx))
  let full := b ps
  for i in [:ps.length] do
    let old := b (ps.take i)
    if !old.isPrefixOf full then
      return some (i, decide (ps.IsChain (fun a b => a.stop.pivot = b.start.pivot)),g .up ps,g .down ps,decide (starts ps).Nodup,display old,display full)
  return none

def rnd (s : Nat) := s*48271%2147483647
def uniq (vs : List Int) (s : Nat) := Id.run do
  let mut s := s
  let mut xs : List Int := []
  for (v,i) in vs.zipIdx do
    s := rnd s
    xs := (100000*v+50*(s%1000)+i)::xs
  let seq := xs.reverse
  let sorted := seq.mergeSort
  return (seq.map fun x => Int.ofNat (sorted.idxOf x),s)
def compress (qs : List Int) := qs.map fun p => (qs.eraseDups.mergeSort.idxOf p : Int)
def smaller (vs : List Int) (d : Dir) : Nat → List Int
  | 0 => vs
  | f+1 => Id.run do
    for i in [:vs.length-1] do
      let q := compress (vs.take i ++ vs.drop (i+2))
      if let some (_,true,true,false,_,_,_) := probe q d then
        return smaller q d f
    return vs
def run : IO Unit := do
  let tied : List Int := [9,2,6,0,9,7,2,2,7,5,7,1,4,3,6,4,3]
  let unique : List Int := [17,3,11,0,16,15,5,4,14,10,13,1,8,6,12,9,7]
  for vs in [tied,unique] do
    let q := smaller (compress vs) .down 10
    let m := q.map fun x => (q.length : Int)-x
    IO.println s!"d=down V={q} probe(k,links,gUp,gDown,nodup,old,new)={repr (probe q)}"
    IO.println s!"d=up V={m} probe={repr (probe m .up)}"
end Shr
#eval Shr.run
