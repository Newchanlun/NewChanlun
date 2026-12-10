import CellRank
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
namespace R2.CanonDeep
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
abbrev specimen := nine (0,10) 0 1
def inspect (i j:Nat) := (Center.window? specimen i j).map fun z =>
  (z.core.lo,z.core.hi,z.zZone.hull.lo,z.zZone.hull.hi,z.departureIndex? .up specimen)
theorem referenceMechanism :
  nineAt specimen 0 = false ∧ earlyTimingPullback specimen 0 9 = true ∧
  inspect 0 5 = some (1,4,0,7,some 4) ∧ firstSeedFrom specimen 5 = some 6 ∧
  inspect 6 9 = some (8,9,6,10,none) ∧ inspect 0 3 = some (1,4,0,5,none) := by
  repeat' apply And.intro
  all_goals decide +kernel
#print axioms referenceMechanism
end R2.CanonDeep
