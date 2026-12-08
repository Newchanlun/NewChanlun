
namespace ChanLabTools.DropSamples.Review2644
open Chan.Defs.Alt
universe u
variable {P : Type u} [LinearOrder P]

public theorem leftBranch (_z : Zigzag P) (i j : Nat) (h : i < j) :
    i < j ∨ i = i := Or.inl h

example (i j : Nat) : i < j ∨ i = i := Or.inr rfl

public theorem rightBranch (_z : Zigzag P) (i j : Nat) (_h : i < j) :
    i < j ∨ i = i := Or.inr rfl

end ChanLabTools.DropSamples.Review2644
