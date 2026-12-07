import Chan.Proofs.PenInvariantsBase
open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base
#check @Chan.Defs.Base.LocalFractal.first
#check @LocalFractal.first
#check @penPivots.preferPivot
#check @penPivots.penRepair
#check @MergedBar.lowAt
#check @MergedBar.highAt
#check @List.foldl
#check @penPivots.rewindPivots
#check @penPivots.stepPivots
#check @PenRule.requireDisjointFractal
example {P : Type} [LinearOrder P] (c : PenPivotCluster P) : List (LocalFractal P) := (let m := c.first; m.2)
#check @Chan.Proofs.PenInvariantsBase.EdgeRel
#check @Chan.Proofs.PenInvariantsBase.sublist_of_pairwise_lt_subset
