import ChanExplore.RegroupLaws
import ChanExplore.Trichotomy
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open ChanExplore.Nine ChanExplore.NineK6 ChanExplore.Regroup PreTower.TopZero
namespace Boundary
def pureCert : LevelTower regroupRule.{0} .firstSegment k6Pure9.val :=
  ⟨⟨[⟨[0,3,6,9], by decide, by decide, by decide⟩],by decide⟩,by decide,by decide⟩
def deeperCert : LevelTower regroupRule.{0} .firstSegment depth2Witness13.val :=
  ⟨⟨[⟨[0,3,6,9,12],by decide,by decide,by decide⟩,⟨[0,9],by decide,by decide,by decide⟩],by decide⟩,by decide,by decide⟩
#eval (pureCert.cuts,ValidDecomp pureCert,IsTopZeroCanonical pureCert)
#eval (deeperCert.cuts,ValidDecomp deeperCert,IsTopZeroCanonical deeperCert)
#eval let t := emptyTower regroupRule .firstSegment k3dWitness.val
      (t.cuts,ValidDecomp t,IsTopZeroCanonical t,IsLocalCanonical t)
#eval let xs := g5K3dShiftBreak11.val.items
      (extRun xs 0,regroupRule.rank 0 xs [] 0 10,blockExtWithin 9 (xs.extract 0 10),
       CarryBounded regroupRule 9 0 xs [] 0)
#eval let xs := nonZigzagWitnessItems
      (carryClass CarryNineParams.default xs [] 0 9,carryDef.confirmed 0 xs [] 0 9,
       regroupClass xs [] 0 9,regroupConfirmed xs [] 0 9)
def d12 : Zigzag Nat := ⟨⟨segsOfPrices [0,1,0,3,2,3,0,2,0,2,0,2,0],by decide⟩,by decide⟩
#eval ("12 premise", (Center.window? d12.val.items 3 12).map fun z => (z.core.lo,z.core.hi),
  firstRegroupSplit? d12.val.items 3,evalTower regroupRule d12.val)
#eval let xs := segsOfPrices [1,0,3,2]
      (Center.CanSeedCenter xs 0,Center.CanSeedCenter xs 1)
#eval let xs := k6General9.val.items
      ((Center.window? xs 0 9).isSome,Center.CanSeedCenter xs 6,upgradeLenOddInner? xs 0)
end Boundary
