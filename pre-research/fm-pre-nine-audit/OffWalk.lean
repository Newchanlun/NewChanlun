import ChanExplore.Regroup
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open ChanExplore.Nine ChanExplore.NineK6 ChanExplore.Regroup
namespace Off
def z : Zigzag Nat := ⟨⟨segsOfPrices [0,2,0,2,0,3,2,3,0,1,0],by decide⟩,by decide⟩
#eval ("s=1", (Center.window? z.val.items 1 10).isSome,Center.CanSeedCenter z.val.items 7,
       firstRegroupSplit? z.val.items 1, firstRegroupSplit? z.val.items 0)
#eval ("forced", ((Stage.bottom z.val).ascend .firstSegment [1,4,7,10]).bind fun (_,u) =>
   (Center.window? u.items 0 3).map fun c => (c.core.lo,c.core.hi))
#eval ("actual",evalTower regroupRule z.val,regroupRule.ends 0 z.val.items [] 0)
end Off
