import Chan.Defs.Base.Instance
import Mathlib.Algebra.Order.Field.Rat

namespace WeightCells
-- Tick is a provenance label, not a tie breaker. Quotient by equality of the quoted price.
abbrev Mark := ℚ × Nat
def samePrice : Setoid Mark := ⟨fun a b => a.1 = b.1, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩
def Tagged := Quotient samePrice
def tag (v : ℚ) (i : Nat) : Tagged := Quotient.mk samePrice (v,i)
def price (x : Tagged) : ℚ := Quotient.liftOn x Prod.fst (fun _ _ h => h)
theorem price_inj : Function.Injective price := by
  intro x y
  induction x using Quotient.inductionOn with | _ a =>
    induction y using Quotient.inductionOn with | _ b =>
      intro h; exact @Quotient.sound Mark samePrice a b h

-- dbgTrace is the identity in the kernel. Its compiled implementation writes the
-- actual operands of a called order method; no all-pairs comparisons are made here.
@[noinline] def observed {p : Prop} (s : String) (x y : Tagged) (d : Decidable p) : Decidable p :=
  Quotient.liftOn₂ x y (fun a b =>
    dbgTrace s!"CMP\t{s}\t{a.2}\t{b.2}\t{if @decide p d then 1 else 0}" fun _ => d)
    (by intros; rfl)

instance : LinearOrder Tagged where
  le x y := price x ≤ price y
  lt x y := price x < price y
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h k := price_inj (le_antisymm h k)
  le_total _ _ := le_total _ _
  toDecidableLE x y := observed "le" x y (inferInstanceAs (Decidable (price x ≤ price y)))
  toDecidableLT x y := observed "lt" x y (inferInstanceAs (Decidable (price x < price y)))
  toDecidableEq x y := observed "eq" x y (decidable_of_iff (price x = price y) price_inj.eq_iff)
end WeightCells
