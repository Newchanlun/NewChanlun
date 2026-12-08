import Chan.Proofs.CanonicalTowerHistory
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower
namespace FM21Review.Joined
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
def ps : List Nat := [617,616,621,612,623,621,624,607,621,614,619,608,622,612,636,621,641,629,645,643,662,658,659,639,644]
def b : AltSeq Nat := ⟨prices ps, by decide +kernel⟩
def r1 := [0,4,9,14,18,23]
def r2 := [0,18]
def lo : CutChain b.items.length := ⟨r1, by decide, by decide, by decide +kernel⟩
def hi : CutChain b.items.length := ⟨r2, by decide, by decide, by decide +kernel⟩
def tower : LevelTower noCapRule .firstSegment b :=
 ⟨⟨[lo,hi],by decide +kernel⟩,by decide +kernel,by decide +kernel⟩
theorem verified : IsLocalCanonical tower = true ∧ ValidDecomp tower = true ∧
 tower.cuts.drop 1 = [[0,18]] ∧
 (((Stage.bottom b).ascend .firstSegment r1).any fun (_,s) =>
   DeterministicBlocks noCapRule 0 s.items [0,4] &&
   (((Stage.mk s.items (List.range (s.items.length+1))).ascend .firstSegment [0,4]).any
     fun (_,u) => (noCapRule.ends 1 u.items [] 0).isEmpty)) = true := by decide +kernel
#print axioms verified
end FM21Review.Joined
