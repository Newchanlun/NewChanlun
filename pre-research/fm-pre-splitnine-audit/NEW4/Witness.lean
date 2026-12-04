import Direct
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path
open ChanExplore.Nine ChanExplore.NineK6 ChanExplore.Regroup ChanExplore.SplitNine
open Audit
namespace Probe
def tag (xs : X) (p : List Nat) (i : Nat) : String :=
  match evalSplitNineState xs p i with
  | .fresh => "fresh" | .invalid => "invalid" | .mid e f => s!"mid({e},{f})" | .last e => s!"last({e})"
def point (xs : X) (p : List Nat) (i j : Nat) := (tag xs p i,isNineUpgradeAt xs i,
  (carryDef.rank 0 xs p i j,carryDef.confirmed 0 xs p i j),
  (splitNineRule.rank 0 xs p i j,splitNineRule.confirmed 0 xs p i j))
def up7 : AltSeq Nat := ⟨segsOfPrices [0,4,0,4,2,3,0,1],by decide⟩
#eval ("seven",evalTower splitNineRule up7,point up7.items [0] 3 6, point up7.items [] 3 6)
def fromRanges (v : List (Nat × Nat)) : X := v.zipIdx.map fun ((a,b),i) =>
  ⟨if i%2==0 then .up else .down,⟨min a b,max a b,le_trans (min_le_left _ _) (le_max_left _ _)⟩,⟨i,i+1,by omega⟩⟩
def cap10 : AltSeq Nat := ⟨fromRanges ([(20,21)] ++ List.replicate 3 (0,10) ++ List.replicate 3 (0,1) ++ List.replicate 3 (9,10)),by decide⟩
def disjoint : AltSeq Nat := ⟨fromRanges [(0,1),(0,1),(0,1),(4,5),(5,6),(4,7),(10,12)],by decide⟩
def groupGap : AltSeq Nat := ⟨fromRanges (List.replicate 3 (0,10) ++ [(0,1),(8,9),(4,5)] ++ List.replicate 3 (0,10)),by decide⟩
#eval ("ordinaryCap",firstSeedFrom cap10.items 0,(List.range 11).any (isNineUpgradeAt cap10.items),
      point cap10.items [] 0 10,point cap10.items [0] 1 10,atCarryCap CarryNineParams.default cap10.items 1 10)
#eval ("freshCanHaveIllegalPast",tag disjoint.items [0] 1,splitNineRule.rank 0 disjoint.items [] 0 1)
def pure9 := k6Pure9.val.items
#eval ("reachable",([([],0,3),([0],3,6),([3,0],6,9),([6,3,0],9,10)] : List (List Nat × Nat × Nat)).map (fun (p,i,j) => point pure9 p i j))
def pure12 := segsOfPrices [0,1,0,1,0,1,0,1,0,1,0,1,0]
#eval ("overlapping",point pure12 [0] 3 6,point pure12 [0] 3 12,tag pure12 [3,0] 6,tag pure12 [6,3,0] 9)
def fields (r : BlockRule.{0}) (xs : X) (p : List Nat) (i j : Nat) : List Bool :=
  let sc := r.rank 0 xs p i j
  let cf := r.confirmed 0 xs p i j
  let emb : OrderEmb Nat Nat := ⟨id,fun _ _ => Iff.rfl⟩
  let mapX := xs.map (Seg.mapEmb emb)
  let mir := xs.map dualSeg
  [!sc.isSome || (i<j && j≤xs.length), !sc.isSome || hasSeedIn xs i j,
   r.rank 0 mapX p i j == sc && r.confirmed 0 mapX p i j == cf,
   r.rank 0 mir p i j == sc && r.confirmed 0 mir p i j == cf,
   !cf || (sc.isSome && r.preferred 0 xs p i j && cf),
   checkStageInterfaceLaws r 0 xs xs emb p i j]
#eval ("seedWitness", evalTower splitNineRule k3dWitness.val,point k3dWitness.val.items [3,0] 6 9,
   fields splitNineRule k3dWitness.val.items [3,0] 6 9, fields carryDef k3dWitness.val.items [] 0 9,
   (List.range 7).filter (Center.CanSeedCenter k3dWitness.val.items ·))
-- Universal check on the named finite sequence: each strictly increasing historical subset below i,
-- including non-anchored histories; pCarry need not be varied since its parameter is erased by carryClass.
def pasts : Nat → List (List Nat)
  | 0 => [[]]
  | i+1 => let ps := pasts i; ps ++ ps.map (i::·)
def nonglued (b : AltSeq Nat) := Id.run do
  let xs := b.items
  let mut checked := 0
  let mut bad := 0
  for i in [:xs.length+1] do
    for p in pasts i do
      if evalSplitNineState xs p i == .fresh && !isNineUpgradeAt xs i then
        for j in [:xs.length+3] do
          checked := checked+1
          if splitNineRule.rank 0 xs p i j != carryDef.rank 0 xs [] i j ||
            splitNineRule.confirmed 0 xs p i j != carryDef.confirmed 0 xs [] i j then bad := bad+1
  let rc := (tower carryDef false xs).rows
  let rs := (tower splitNineRule true xs).rows
  let eq1 := expandNineSplits xs (rc[0]?.getD []) == rs[0]?.getD []
  let eq2 := collapseNineSplits xs (rs[0]?.getD []) == rc[0]?.getD []
  return ((xs.zip xs.tail).any (fun (a,b) => a.zigEnd != b.zigStart),checked,bad,rc,rs,eq1,eq2)
#eval ("nonGlued", [cap10,disjoint,groupGap].map nonglued)
#eval ("nonGluedMid",hasSeedIn groupGap.items 3 6,point groupGap.items [0] 3 6)
#eval ("outsideGrid4",evalTower carryDef depth2Witness13.val, evalTower splitNineRule depth2Witness13.val)
def flat : Zigzag Nat := ⟨⟨fromRanges (List.replicate 9 (0,0)),by decide⟩,by decide⟩
#eval ("inZigzagNotInGridWalk",evalTower splitNineRule flat.val)
end Probe
