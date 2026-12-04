import ChanExplore.RegroupLaws
import ChanExplore.Trichotomy
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open ChanExplore.Nine ChanExplore.NineK6 ChanExplore.Regroup ChanExplore.Trichotomy
namespace Inspect
def cut (xs : List (Seg Nat)) (p : List Nat) (i j : Nat) :=
  (regroupClass xs p i j, regroupRule.rank 0 xs p i j, regroupRule.preferred 0 xs p i j, regroupRule.confirmed 0 xs p i j)
def q (xs : List (Seg Nat)) := [cut xs [] 0 3, cut xs [0] 3 6, cut xs [3,0] 6 9]
def zs (xs : List (Seg Nat)) (i j : Nat) := (Center.window? xs i j).map fun z =>
  ((z.core.lo,z.core.hi),(z.zZone.hull.lo,z.zZone.hull.hi))
def ranges (xs : List (Seg Nat)) := xs.map fun s =>
  ((s.dir==.up),s.range.lo,s.range.hi,s.source.first,s.source.last)
#eval ("pure towers",evalTower regroupRule k6Pure9.val,evalTower carryDef k6Pure9.val)
#eval ("pure bottom",ranges k6Pure9.val.items)
#eval ("pure carry top",((Stage.bottom k6Pure9.val).ascend .firstSegment [0,9]).map (ranges ·.2.items))
#eval ("13 towers",evalTower regroupRule depth2Witness13.val,evalTower carryDef depth2Witness13.val)
#eval ("history/reversed",regroupRule.ends 0 k6Pure9.val.items [3,0] 6,regroupRule.ends 0 k6Pure9.val.items [0,3] 6)
#eval ("t=8,9,13",([8,9,13]:List Nat).map fun t => q (depth2Witness13.val.items.take t))
#eval ("confirm any end t<9", (List.range 9).map fun t =>
  let x := depth2Witness13.val.items.take t
  [(0,([]:List Nat)),(3,[0]),(6,[3,0])].map fun (i,p) =>
    (List.range (t+1)).any (regroupRule.confirmed 0 x p i))
def fall := segsOfPrices [0,1,0,1,0,3,2,3,0,1]
#eval ("ordinary to path2",cut (fall.take 6) [] 0 5, cut (fall.take 8) [] 0 5,
    cut (fall.take 8) [] 0 8,cut fall [] 0 8,earlyTimingPullback (fall.take 8) 0 8,
    firstRegroupSplit? fall 0,blockExtWithin 9 (fall.take 8))
#eval ("three internal seeds",([0,3,6]:List Nat).map (Center.CanSeedCenter depth2Witness13.val.items ·),
    [hasSeedIn g2Regroup11.val.items 0 3,hasSeedIn g2Regroup11.val.items 3 6,
     hasSeedIn g2Regroup11.val.items 6 11,Center.CanSeedCenter g2Regroup11.val.items 6,Center.CanSeedCenter g2Regroup11.val.items 7])
#eval ("N2 gap", (Center.window? nonZigzagWitnessItems 0 9).isSome,nineAt nonZigzagWitnessItems 0)
#eval ("k3d / N5", [k3dWitness.val.items,g2Regroup11.val.items,k6Pure9.val.items].map fun xs =>
    (nineAt xs 0,Center.CanSeedCenter xs 3,Center.CanSeedCenter xs 6,upgradeLenOddInner? xs 0,firstRegroupSplit? xs 0))
#eval ("k3d carry vs fresh",carryClass CarryNineParams.default k3dWitness.val.items [] 0 9,cut k3dWitness.val.items [] 0 9,
       evalTower regroupRule k3dWitness.val,regroupRule.ends 0 k3dWitness.val.items [] 3)
#eval ("beyond cap before break",carryDef.ends 0 g5K3dShiftBreak11.val.items [] 0,regroupRule.ends 0 g5K3dShiftBreak11.val.items [] 0)
#eval ("G2 fixed hulls and intersection", ((Stage.bottom depth2Witness13.val).ascend .firstSegment [0,3,6,9]).map fun (_,u) => (ranges u.items,zs u.items 0 3))
def uniform10 : AltSeq Nat := ⟨segsOfPrices [0,1,0,1,0,1,0,1,0,1,0],by decide⟩
#eval ("G2 off walk",zs uniform10.items 1 10,Center.CanSeedCenter uniform10.items 7,
   ((Stage.bottom uniform10).ascend .firstSegment [1,4,7,10]).map (zs ·.2.items 0 3),evalTower regroupRule uniform10)
#eval ("G1 constructive without single core",hasOddTriInnerSplit k6General9.val.items 0 9,
    zs k6General9.val.items 0 9,firstRegroupSplit? k6General9.val.items 0,evalTower regroupRule k6General9.val)
#eval ("lead first actual block",firstSeedFrom g2Lead1Pure9.val.items 0,firstRegroupSplit? g2Lead1Pure9.val.items 1,
  evalTower regroupRule g2Lead1Pure9.val)
#eval ("P1d fourth", [zs p1dFourthSegWitness.val.items 0 3,zs p1dFourthSegWitness.val.items 3 7,
  zs p1dFourthSegWitness.val.items 0 6,zs p1dFourthSegWitness.val.items 0 7])
end Inspect
