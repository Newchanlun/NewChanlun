import TwoLift
import Chan.Defs.Level.CarryNine
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level R2.TwoLift
namespace R2.RuleLift
abbrev actual := carryNineRule CarryNineParams.default
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
def firstChoice (xs : List (Seg Nat)) (k j : Nat) :=
  (actual.rank k xs [] 0 j, actual.preferred k xs [] 0 j, actual.confirmed k xs [] 0 j)
theorem sameInputEightWins :
  firstChoice base.items 0 8 = (some 2,true,true) ∧
  firstChoice base.items 0 9 = (some 1,false,false) ∧
  firstChoice level1.items 1 8 = (some 2,true,true) ∧
  firstChoice level1.items 1 9 = (some 1,false,false) := by decide +kernel
theorem nineGridNotCanonical :
  DeterministicBlocks actual 0 base.items raw0 = false ∧
  DeterministicBlocks actual 1 level1.items [0,9] = false := by decide +kernel
#print axioms sameInputEightWins
#print axioms nineGridNotCanonical
end R2.RuleLift
