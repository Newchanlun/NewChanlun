import Direct
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level ChanExplore.Nine ChanExplore.NineK6 ChanExplore.Regroup ChanExplore.SplitNine
open Audit
def twoSeeds : AltSeq Nat := ⟨segsOfPrices [0,1,0,1,0,1,0,1,0,3,2,3,0,1],by decide⟩
#eval show IO Unit from do
  let s := Stage.bottom twoSeeds
  let (rs,_,top) := evalTower splitNineRule twoSeeds
  let some (_,up) := s.ascend .firstSegment rs[0]! | throw (IO.userError "invalid")
  IO.println s!"twoSeeds L0={rs} L1SeedPositions={(List.range up.items.length).filter (Center.CanSeedCenter up.items ·)} topNonZero={top}"
  let xs := depth2Witness13.val.items
  IO.println s!"afterSplit i=9,j=12 fresh={evalSplitNineState xs [6,3,0] 9 == SplitNineState.fresh} upgrade={isNineUpgradeAt xs 9} carry={(carryDef.rank 0 xs [0] 9 12,carryDef.confirmed 0 xs [0] 9 12)} split={(splitNineRule.rank 0 xs [6,3,0] 9 12,splitNineRule.confirmed 0 xs [6,3,0] 9 12)}"
  for (label,x) in [("open",k3dWitness.val),("lateCut",g5K3dShiftBreak11.val),("long",g2Regroup11.val),("nonGlued",nonZigzagWitness),("lead",g2Lead1Pure9.val)] do
    IO.println s!"{label} carry={(evalTower carryDef x).1} split={(evalTower splitNineRule x).1} regroup={(evalTower regroupRule x).1}"
  for n in [8,9,10] do
    let pre := (segsOfPrices [0,2,0,2,0,3,2,3,0,1,0]).take n
    let flags := [([],0,3),([0],3,6),([3,0],6,9)].map (fun (p,i,j) => splitNineRule.confirmed 0 pre p i j)
    IO.println s!"prefix={n} confirmed={flags}"
