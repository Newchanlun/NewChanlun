import ChanExplore.Greedy
import ChanExplore.Oracle
open Chan.Defs Chan.Defs.Level Chan.Defs.Order Chan.Defs.Alt Oracle
namespace Casebook
def pipe (ps : List Nat) : List (Seg Nat) :=
  (ps.zip ps.tail).zipIdx.map (fun ((a,b),i) =>
    ⟨if a<b then .up else .down,⟨min a b,max a b,(min_le_left _ _).trans (le_max_left _ _)⟩,⟨i,i+1,by omega⟩⟩)
def level1 (sub : BlockRule) (ps raw : List Nat) := Id.run do
  let xs := pipe ps
  let r := sameLevelRule 1 sub
  let s : Stage Nat := ⟨xs,List.range (xs.length+1)⟩
  let some (lc,up) := s.ascend .firstSegment raw | return (false,[],[],[],[])
  return (DeterministicBlocks r 0 xs lc,up.items.map (fun v => (v.range.lo,v.range.hi)),
    r.ends 1 up.items [] 0,r.ends 1 up.items [] 1,checkTower r 0 s 10)
#eval level1 (carryNineRule CarryNineParams.default) [13,17,14,27,18,20,0,1,0,10,6,15,1,2] [0,3,6,9,12]
#eval level1 noCapRule [40,50,42,48,32,36,33,35,24,29,25,28,16,20,17,27,8,12] [0,4,8,12,16]

def detail (cs : List Nat) (fat : Bool) (k : Nat) := Id.run do
  let xs := cs.zipIdx.map (fun (p,i) =>
    let l:=p%100/10; let h:=p%10
    decSeg (if fat then (if p>=100 then 100 else 0)+(2*l)*10+2*h+1 else p) i)
  let s := (firstSeedFrom xs 0).getD 99
  let some z := Center.window? xs s (s+extRun xs s) | return none
  let n := firstSeedFrom xs (k+1)
  let dep := z.departureIndex? .up xs <|> z.departureIndex? .down xs
  return some (z.stop,k,(Center.window? xs k (k+3)).isSome,n,dep,firstBreakOrExpand? xs s false,
    [0,1,2,3].map (fun f => (runner xs 0 f true).map Prod.fst),
    (List.range (xs.length+1)).filter (earlyTimingPullback xs s))
def probes := [[2,2,100,111,2,111,122,2,2], [2,2,100,111,2,2,111], [2,2,111,2,122,2,2]]
#eval probes.map (detail · false 3)
#eval probes.map (detail · true 3)
end Casebook
