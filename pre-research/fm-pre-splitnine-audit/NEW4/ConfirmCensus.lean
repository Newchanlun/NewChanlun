import Direct
open Chan.Defs Chan.Defs.Level ChanExplore.SplitNine ChanExplore.Nine Audit
namespace ConfirmCensus
-- Query every semantic state, not only the canonical path. The score and confirmation
-- predicates here are the audited original functions. A non-invalid prior history
-- remains in the same semantic state upon extension (SplitNine:908-912).
def facts (xs : X) : List Fact × Nat := Id.run do
  let mut cs := []
  let mut invalid := 0
  for i in [:xs.length-2] do
    if let some s := firstSeedFrom xs i then
      let mut best := 0
      let mut fs := []
      for j in [s+3:xs.length+1] do
        let sc := splitNineRule.rank 0 xs [] i j
        if let some score := sc then best := max best score
        if splitNineRule.confirmed 0 xs [] i j then
          if sc.isNone then invalid := invalid+1
          fs := (([],i,j,sc.getD 99) : Fact)::fs
      for f in fs do
        if f.2.2.2 != best then invalid := invalid+1
        cs := f::cs
    -- Each actual split may have leading segments, but only s enters mid/last endpoints.
    if nineAt xs i then
      for (p,l,r) in [([i],i+3,i+6),([i+3,i],i+6,i+9)] do
        if splitNineRule.confirmed 0 xs p l r then
          let sc := splitNineRule.rank 0 xs p l r
          if sc.isNone || !splitNineRule.preferred 0 xs p l r then invalid := invalid+1
          cs := (p,l,r,sc.getD 99)::cs
  return (cs,invalid)

def descend (v stop : Nat) (p : List Nat) (wasUp : Bool) (n : Nat)
    (old : List Fact) (bins : Array (Array Nat)) : Nat → Array (Array Nat)
  | 0 => bins
  | fuel+1 => Id.run do
    let xs := segsOfPrices p.reverse
    let (now,bad) := facts xs
    let mut ans := bins
    if n ≥ 9 then
      let misses := old.countP (fun f => !now.contains f)
      ans := ans.modify n (fun row => row.zipWith (·+·) #[1,old.length,misses,bad,now.length])
    if n < stop then
      let old' := now++old
      for x in [:v+1] do
        if (wasUp && x<p.head!) || (!wasUp && x>p.head!) then
          ans := descend v stop (x::p) (!wasUp) (n+1) old' ans fuel
    return ans
def run : IO Unit := do
  let arg (k : String) (d : Nat) : IO Nat := do return (← IO.getEnv k).bind String.toNat? |>.getD d
  let v ← arg "V" 4
  let stop ← arg "STOP" 12
  let a ← arg "A" 0
  let b ← arg "B" 1
  let d ← arg "D" 0
  if !(a<b && d<b || a>b && d>b) then throw (IO.userError "not a zigzag")
  let out := descend v stop [d,b,a] (b<d) 2 [] (Array.replicate (stop+1) (Array.replicate 5 0)) stop
  for n in [9:stop+1] do IO.println s!"ROW {v} {a} {b} {d} {n} {out[n]!}"
end ConfirmCensus
