import Chan.Proofs.CanonicalTowerHistory
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower

namespace FM21Review.Lift
def point (n : Nat) (d : Dir) : Seg Nat :=
 Seg.ofBounds d ⟨n,n,le_rfl⟩ ⟨0,0,le_rfl⟩ n n ⟨le_rfl,le_rfl⟩ ⟨le_rfl,le_rfl⟩
def inflate (s : Seg Nat) := [point s.exit s.dir, point s.exit s.dir.flip, s]
def xs := (prices [0,2,0,1,0,3,2,4]).flatMap inflate
def b : AltSeq Nat := ⟨xs, by decide +kernel⟩
def r1 := [0,3,6,9,12,15,18]
def r2 := [0,15]
def readEnds (s : Stage Nat) := (List.range (s.items.length+1)).map fun i =>
  (firstSeedFrom s.items i).bind fun seed => (firstOnlineBreakOrExpand? s.items seed false).map Prod.fst
#eval readEnds (Stage.bottom b)
#eval ((Stage.bottom b).ascend .firstSegment r1).map (fun q => readEnds q.2)
end FM21Review.Lift
namespace FM21Review.Lift
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
def lo : CutChain b.items.length := ⟨r1, by decide, by decide, by decide +kernel⟩
def hi : CutChain b.items.length := ⟨r2, by decide, by decide, by decide +kernel⟩
def tower : LevelTower noCapRule .firstSegment b :=
 ⟨⟨[lo,hi],by decide +kernel⟩,by decide +kernel,by decide +kernel⟩
example : IsLocalCanonical tower = true ∧ ValidDecomp tower = true ∧
 tower.cuts.drop 1 = [[0,15]] := by decide +kernel
end FM21Review.Lift
