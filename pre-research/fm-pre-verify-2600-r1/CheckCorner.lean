import Lean
import Chan.Proofs.OrderIntervals
import Chan.Proofs.SymmetryBasics
open Chan.Defs.Order Chan.Defs.Path Chan.Proofs.SymmetryBasics
universe u
variable {P : Type u} [LinearOrder P]
axiom refAx {n : Nat}
    (Φ : List (Bar P) → Prop) (φ : List (Bar (Fin (2 * n + 1))) → Prop)
    (hΦ : ∀ xs ys, xs.length = n → SameOrderType xs ys → (Φ xs ↔ φ ys))
    (hsmall : ∀ ys, ys.length = n → φ ys) :
    ∀ xs, xs.length = n → Φ xs
theorem refTh {n : Nat}
    (Φ : List (Bar P) → Prop) (φ : List (Bar (Fin (2 * n + 1))) → Prop)
    (hΦ : ∀ xs ys, xs.length = n → SameOrderType xs ys → (Φ xs ↔ φ ys))
    (hsmall : ∀ ys, ys.length = n → φ ys) :
    ∀ xs, xs.length = n → Φ xs := by sorry
set_option pp.universes true
#check @refAx
#check @refTh
#check @small_model_reduction
#check Chan.Defs.Order.Bar.ordered
#check Chan.Proofs.InterfaceLaws.dualBar_overlaps
#check Chan.Defs.Path.mapBarEmb.eq_1
#print Chan.Proofs.OrderIntervals.overlapsList_nil
#print Chan.Proofs.OrderIntervals.overlapsList_singleton
#print Chan.Proofs.SymmetryBasics.mapBarEmb_eq_mapBar

