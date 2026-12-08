import Chan.Proofs.AltBasics
import Chan.Proofs.InterfaceLaws
open Chan.Defs Chan.Defs.Path Chan.Defs.Alt Chan.Proofs.SymmetryBasics Chan.Proofs.InterfaceLaws
variable {P Q : Type _} [LinearOrder P] [LinearOrder Q]
namespace MissingShapes
example (f : OrderEmb P Q) (z : Center P) (xs : List (Seg P)) (k : Nat) :
    (centerMapEmb f z).thirdBuyAt (xs.map (Seg.mapEmb f)) k = z.thirdBuyAt xs k :=
  thirdAt_mapEmb f z .up xs k
example (f : OrderEmb P Q) (z : Center P) (xs : List (Seg P)) (k : Nat) :
    (centerMapEmb f z).thirdSellAt (xs.map (Seg.mapEmb f)) k = z.thirdSellAt xs k :=
  thirdAt_mapEmb f z .down xs k
example (z : Center P) (xs : List (Seg P)) (k : Nat) :
    z.dual.thirdBuyAt (xs.map dualSeg) k = z.thirdSellAt xs k := thirdAt_dual z .up xs k
example (z : Center P) (xs : List (Seg P)) (k : Nat) :
    z.dual.thirdSellAt (xs.map dualSeg) k = z.thirdBuyAt xs k := thirdAt_dual z .down xs k
#check fun (f : OrderEmb P Q) (z : Center P) =>
  (centerMapEmb f z).dual = centerMapEmb (embDual f) z.dual
#check fun (z : Center P) =>
  centerMapEmb embUndual z.dual.dual = z
end MissingShapes
