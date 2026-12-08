
namespace ChanLabTools.DropSamples.ReviewR2

open Chan.Defs.Alt

public section

variable {P : Type} [LinearOrder P]

theorem zAnchor (_z : Zigzag P) (i : Nat) (_limit : i = 0) : (0 : Nat) = 0 := rfl

theorem mHop (z : Zigzag P) (i : Nat) (hi : i = 0) : (0 : Nat) = 0 := zAnchor z i hi

theorem aLeaf (z : Zigzag P) (i : Nat) (hi : i = 0) : (0 : Nat) = 0 := mHop z i hi

theorem mixed (z : Zigzag P) (i : Nat) (hi : i = 0) : i = 0 :=
  hi.trans (zAnchor z i hi)

theorem transformed (z : Zigzag P) (i : Nat) (hi : 0 = i) : (0 : Nat) = 0 := by
  have reversed : i = 0 := Eq.symm hi
  exact zAnchor z i reversed

end

end ChanLabTools.DropSamples.ReviewR2

