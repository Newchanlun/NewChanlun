module

public import Chan.Defs.Alt.Zigzag

namespace ChanLabTools.DropSamples

open Chan.Defs.Alt

public section

universe u
variable {P : Type u} [LinearOrder P]

theorem unused (_z : Zigzag P) (_h : False) : 0 = 0 := rfl

theorem essential (_z : Zigzag P) (i : Nat) (h : i = 0) : i = 0 := h

theorem indirect (_z : Zigzag P) (i : Nat) (h : i = 0) : i = i := h.trans h.symm

theorem both (_z : Zigzag P) (i j : Nat) (hi : i = 0) (hj : j = 0) :
    i = 0 ∧ j = 0 := ⟨hi, hj⟩

theorem noDecision (_z : Zigzag P) (i : Nat) (h : i = 0) :
    (∀ n : Nat, n = n) ∨ i = 0 := Or.inr h

theorem wrongShape (p : Prop) (h : p) : p := h

private theorem invisible (_h : False) : True := True.intro

theorem dependent (_z : Zigzag P) (h : True) (_k : @Eq True h h) : True := True.intro

theorem classBinder (_z : Zigzag P) [Subsingleton P] (_h : True) : True := True.intro

end

end ChanLabTools.DropSamples
