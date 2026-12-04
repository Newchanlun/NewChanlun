import ChanExplore.RegroupLaws
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open ChanExplore.Nine ChanExplore.NineK6 ChanExplore.Regroup
namespace Supplement
def xs := segsOfPrices [0,1,0,1,0,3,2]
#eval ("forged 0->1 after a break",regroupRule.rank 0 xs [] 0 1, stepRegroupState xs .fresh 0 1 == .fresh)
#eval ("seed+6 alone",Center.CanSeedCenter k6General9.val.items 6,nineAt k6General9.val.items 0,upgradeLenOddInner? k6General9.val.items 0)
def flatSeg (dir : Dir) : Seg Nat := ⟨dir,⟨2,2,by decide⟩,⟨0,1,by decide⟩⟩
def flat : Zigzag Nat := ⟨⟨[flatSeg .up,flatSeg .down,flatSeg .up],by decide⟩,by decide⟩
#eval ("zero-price-range admitted",Center.CanSeedCenter flat.val.items 0)
end Supplement
