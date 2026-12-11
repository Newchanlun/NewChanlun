import WholeBooks
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Signal ChanLab.Tower
namespace R2.Whole
variable {P : Type _} [LinearOrder P]
inductive Source where | any | greedy (p : CenterPolicy) | stored
def read (sub : BlockRule) (k : Nat) (xs : List (Seg P)) (s : Source) :=
  let ms:=marks sub k xs
  let zss:=match s with
    | .any=>none
    | .greedy p=>some (ownBook p xs ms)
    | .stored=>some ((ms.zip ms.tail).map fun (a,b)=>
        ((free xs a b).map Finished.centers).getD (greedyCenters .maxExt xs a b))
  decompose (bookOracle xs ms zss) (ms.length-1)
def marksOut {xs : List (Seg P)} (ws : List (Finished xs)) := 0::ws.map Finished.stop
def kindsOut {xs : List (Seg P)} (ws : List (Finished xs)) := ws.map classifyTrend
def lift (sub : BlockRule) (k : Nat) (s : Stage P) (src : Source) : Option (Stage P) := do
  let (_,ws) ← read sub k s.items src
  let cut := (marksOut ws).map (fun i=>s.raw[i]?.getD 0)
  (s.ascend .firstSegment cut).map Prod.snd
def nine : BlockRule := carryNineRule CarryNineParams.default
end R2.Whole
