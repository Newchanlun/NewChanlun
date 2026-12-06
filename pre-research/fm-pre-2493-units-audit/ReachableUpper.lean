import ChanExplore.Units2493.WitnessEval
open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level
open ChanExplore.Units2493 ChanExplore.Units2493.Design1 ChanExplore.Units2493.Design2
open ChanExplore.Units2493.ShapeAndRelation ChanExplore.Units2493.WitnessEval
namespace UnitsAudit
def base10 : AltSeq Nat := ⟨segsOfPrices [6,7,4,5,4,5,2,3,0,1,0], by decide⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
example : joinedBool base10.items = true ∧
    (evalD2Summary d2CarryRule base10).layer1Seed = some 2 ∧
    (evalD2Summary d2CarryRule base10).layer1Core = some (2,3) ∧
    (evalD2Summary d2CarryRule base10).layer1Segs =
      [(.up,6,7),(.down,4,7),(.down,2,5),(.up,2,3),(.down,0,3)] := by
  decide +kernel
end UnitsAudit
