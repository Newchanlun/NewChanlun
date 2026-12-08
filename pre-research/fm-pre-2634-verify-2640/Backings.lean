import Chan.Proofs.InterfaceLaws
import Chan.Proofs.CleanSplitBase
import Chan.Proofs.SymmetryBasics
#check Chan.Proofs.CleanSplit.canSeedCenter_mapEmb
#check Chan.Proofs.InterfaceLaws.extRun_mapEmb
#check Chan.Proofs.InterfaceLaws.firstSeedFrom_mapEmb
#check Chan.Proofs.InterfaceLaws.window?_mapEmb
#check Chan.Proofs.InterfaceLaws.thirdAt_mapEmb
#check Chan.Proofs.InterfaceLaws.relPos_mapEmb
#check Chan.Proofs.InterfaceLaws.nineAt_mapEmb
#check Chan.Proofs.SymmetryBasics.sameOrderType_overlapsList?
open Chan.Defs Chan.Defs.Order
example (a b c : Bar Nat) : overlapsList? [a,b,c] ↔ overlapsList a [b,c] := Iff.rfl
