module

public import Chan.Defs.Center.Center

public section

namespace ChanLab

open Chan.Defs Chan.Defs.Alt

theorem seedBounds_same (s : Seg Nat) :
    Center.seedBounds s s s = (s.range.lo, s.range.hi) := by
  simp [Center.seedBounds]

def segment : Seg Nat :=
  ⟨.up, ⟨0, 2, by decide⟩, ⟨0, 1, by decide⟩, 0, 2, by decide, by decide⟩

theorem seed_three :
    Center.CanSeedCenter [segment, segment, segment] 0 = true := by decide

#print axioms seedBounds_same
#print axioms seed_three

end ChanLab
