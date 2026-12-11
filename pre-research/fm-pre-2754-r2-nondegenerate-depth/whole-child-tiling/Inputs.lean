import WholeRead
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Signal ChanLab.Tower
namespace R2.Whole.Cases
def family (n : Nat) := prices [12,10,12,10,12,10,12,10,12,10,n,11,15,12,20,18,22,17,20,17,20,17,20,17,20,17,20]
def dd := prices [100,102,94,99,97,99,97,98,91,93,91,94,86,88,86,90,85,86,83,85,79,83]
def twelve := prices [20,10,18,12,30,25,29,26,40,35,37,22,30]
def code : Option TrendKind→Int | none=> -1 | some .uptrend=>1 | some .downtrend=>2 | some .consolidation=>0
def obs (xs : List (Seg Nat)) (s : Source) :=
    (read nine 0 xs s).map fun (_,ws)=>(marksOut ws,(kindsOut ws).map code)
structure Observed where
  ends : List Nat
  refit : Option (List Nat × List Int)
  maxBook : Option (List Nat × List Int)
  minBook : Option (List Nat × List Int)
  deriving DecidableEq
def data (xs : List (Seg Nat)) : Observed := ⟨marks nine 0 xs,obs xs .any,obs xs (.greedy .maxExt),obs xs (.greedy .minSeed)⟩
end R2.Whole.Cases
