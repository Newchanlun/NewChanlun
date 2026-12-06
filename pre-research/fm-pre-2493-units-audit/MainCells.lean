import ChanExplore.Units2493.WitnessEval
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level ChanExplore.Units2493
open ChanExplore.Units2493.WitnessEval ChanExplore.Units2493.Design1 ChanExplore.Units2493.ShapeAndRelation
def auditMain (a : AltSeq Nat) (cuts : List Nat) : Option (Nat × Nat) := do
  let ys ← (cuts.zip cuts.tail).mapM fun (i,j) => BlockRule.coarsen a.items i j .firstSegment
  let s ← firstSeedFrom ys 0
  layer1CoreAt ys s
#eval [(dExpOnly7,"dExpOnly7"),(dPath2FailGe9,"dPath2FailGe9"),(exp9Doctrine,"exp9Doctrine"),
  (exp10Strict,"exp10Strict"),(lead1Witness,"lead1Witness"),(lead1Closed6,"lead1Closed6"),
  (lead2RevAlt5,"lead2RevAlt5"),(lead2ClosedAlt7,"lead2ClosedAlt7"),(twoConnZigzag10,"twoConnZigzag10"),
  (k6Pure9,"k6Pure9"),(k6LastFail9,"k6LastFail9")].map fun (a,n) =>
    let m := evalMainTriple a
    (n,[m.1,m.2.1,m.2.2].map (auditMain a))
