import ChanExplore.Regroup
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open ChanExplore.Nine ChanExplore.NineK6 ChanExplore.Regroup
namespace Review20
def zs (z : Center Nat) := (z.core.lo,z.core.hi,z.zZone.hull.lo,z.zZone.hull.hi)
def reasons (xs : List (Seg Nat)) (s j : Nat) := (List.range 7).filterMap fun h => do
  let ys := xs.take j
  let e := s+3+h
  let z ← Center.window? ys s e
  let k ← (z.departureIndex? .up ys <|> z.departureIndex? .down ys)
  let t ← firstSeedFrom ys (k+1)
  let b ← Center.window? ys t j
  if b.cover.length ≤ 9 && expandsWith z b then return (e,k,t,zs z,zs b) else none
def masks (xs : List (Seg Nat)) (i j : Nat) := (List.range (j-i+1)).flatMap fun d =>
  let l := i+d
  (List.range (j-l+1)).flatMap fun n => (validTriSplits n).map fun (a,b,c) =>
    let bit (v : Bool) := if v then 1 else 0
    (l,n,a,b,8*bit (hasSeedIn xs l (l+a))+4*bit (hasSeedIn xs (l+a) (l+a+b))+
      2*bit (hasSeedIn xs (l+a+b) (l+n))+bit (triHullsOverlap xs l a b c))
def check (ps : List Nat) (i j : Nat) := Id.run do
  let xs := segsOfPrices ps
  let some s := firstSeedFrom xs i | return "missing seed"
  let e := reasons xs s j
  let m := masks xs i j
  let ranks := carryDef.ends 0 xs [] i
  let won := ranks.any (fun (t,k) => t==j && k==2)
  let cap := s+9≤j && (Center.window? xs s (s+9)).isSome
  return s!"ps={ps} block={i}:{j} first={s} wins={won} cap={cap} bound={blockExtWithin 9 (xs.extract i j)} path2={earlyTimingPullback xs s j} proof={e} candidates={m}"
end Review20
#eval IO.println (Review20.check [1,5,2,3,0,1,0,3,0,4,2] 0 7)
#eval IO.println (Review20.check [3,0,5,4,5,2,3,0,1,0,2,1,4] 0 9)
#eval IO.println (Review20.check [1,3,0,1,0,4,2,3,2,4,1,3,2] 0 8)
#eval IO.println (Review20.check [3,4,2,4,1,2,1,2,0,1,0] 0 7)
#eval IO.println (Review20.check [5,0,2,1,4,3,4,2,3,0] 0 7)
#eval IO.println (Review20.check [4,0,1,0,4,3,5,3,5,0] 0 7)
#eval IO.println (Review20.check [3,5,3,4,2,3,0,2,1,2] 0 9)
#eval IO.println (Review20.check [1,0,1,0,2,1,4,3,4,2,3,1] 0 9)
#eval IO.println (Review20.check [2,0,1,0,4,1,4,3,4,3,4,2] 0 9)
#eval IO.println (Review20.check [1,0,2,1,3,0,4,3,4,3,4,3] 0 9)
#eval IO.println (Review20.check [1,0,3,0,1,0,3,2,5,4,5,2] 0 10)
#eval IO.println (Review20.check [1,0,5,0,1,0,3,2,5,4,5] 0 10)
#eval IO.println (Review20.check [5,0,1,0,1,0,3,2,5,4,5,1,2] 0 10)
#eval IO.println (Review20.check [1,5,4,5,4,5,2,3,0,1,0,5,4] 0 10)
#eval IO.println (Review20.check [4,5,0,1,0,1,0,3,2,5,4,5,1] 0 11)
#eval IO.println (Review20.check [3,2,5,4,5,1,5,0,1,0,1,0] 0 10)
#eval IO.println (Review20.check [3,1,5,4,5,4,5,2,3,0,1,0] 0 11)
#eval IO.println (Review20.check [2,3,0,1,0,1,0,3,2,5,4,5,3] 0 11)
#eval IO.println (Review20.check [2,5,0,1,0,1,0,3,2,5,4,5] 0 11)
#eval IO.println (Review20.check [2,1,5,4,5,4,5,2,3,0,1,0,3] 0 11)
