module

public import Chan.Proofs.CenterBasics
public import Chan.Proofs.SymmetryBasics

public section

namespace Chan.Proofs.CenterBasics

open Chan.Defs Chan.Defs.Path
open Chan.Proofs.InterfaceLaws (centerMapEmb)
open Chan.Proofs.SymmetryBasics (embDual embUndual)

/-- 中枢先换价再取对偶，等于先取对偶再用两端均反序的同一嵌入换价。 -/
theorem centerMapEmb_dual {P Q : Type _} [LinearOrder P] [LinearOrder Q]
    (f : OrderEmb P Q) (z : Center P) :
    (centerMapEmb f z).dual = centerMapEmb (embDual f) z.dual := by
  sorry

/-- 中枢两次取对偶，再用双反序的恒等嵌入运回原价格类型，得到原中枢。 -/
theorem centerMapEmb_undual_dual_dual {P : Type _} [LinearOrder P] (z : Center P) :
    centerMapEmb embUndual z.dual.dual = z := by
  sorry

end Chan.Proofs.CenterBasics
