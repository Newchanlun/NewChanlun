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
def run : IO Unit := do
  let inputs : List (List Int) := [[9,2,6,0,9,7,2,2,7,5,7,1,4,3,6,4,3,2],
    [9,2,6,0,9,8,5,5,8,4,4,8,3,3,8,5]]
  let mut seed := 2007145
  for vs in inputs do
    for q in vs.inits do
      if let some info := probe q then IO.println s!"BASE {q} {repr info}"
    for i in [:25000] do
      let (q,s) := uniq vs seed; seed := s
      let mut found := false
      for q' in [q.take (q.length-1),q] do
        if let some info := probe q' then
          IO.println s!"UNIQUE i={i} {q'} {repr info}"
          found := true; break
      if found then break
end Shr
#eval Shr.run
