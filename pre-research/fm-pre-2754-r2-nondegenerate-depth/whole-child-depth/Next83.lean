import Refitted
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Tower
open R2.Whole R2.CanonDeep R2.UniversalStream R2.StreamDepth
def next83 (count:Nat) :=
  let s:=Stage.bottom (base count)
  let next:=lift rule 0 s .any
  ((confirmedCuts rule .firstSegment (base count)).take 2,next.map (fun v=>(v.raw,R2.Whole.marks rule 1 v.items)),
   (next.bind fun v=>lift rule 1 v .any).map Stage.raw)
#eval next83 83
