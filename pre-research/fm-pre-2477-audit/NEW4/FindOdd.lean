import ChanExplore.NoCapUpperWitnesses
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.Fm10bExpandBranch ChanExplore.NoCapUpper
def row (r : BlockRule.{0}) (xs : List (Seg Int)) : List Nat := Id.run do
  let mut ms := [0]
  for _ in [:xs.length] do
    let i := ms.head!
    let es := (r.ends 0 xs ms.tail i).filter (fun p => r.preferred 0 xs ms.tail i p.1)
    if let [(j,_)] := es then ms := j::ms else break
  return ms.reverse
#eval [29,30,31,32,33,34,35,44,46].map fun e =>
  let xs := polyI (ps_C9_b2_some.extract 11 (e+1))
  let m := row rCarryNine xs
  let ys := (m.zip m.tail).filterMap fun (i,j) => BlockRule.coarsen xs i j .firstSegment
  (e-11,m, row rCarryNine ys, ys.map (fun s => (s.dir == .up,s.range.lo,s.range.hi)))
