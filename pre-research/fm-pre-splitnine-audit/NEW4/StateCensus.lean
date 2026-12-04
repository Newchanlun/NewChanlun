import Direct
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center ChanExplore.Nine ChanExplore.SplitNine
open Audit
namespace StateCensus
-- All distinct non-invalid query states at i. In a mid state i=s+3; in a last
-- state i=s+6. Each such state can be realised using the seed s itself as the
-- initial fresh block start. Other histories with that state give the same rank.
-- Count only legal queries WITHOUT a seed; testing is performed even on losing ends.
def bad (xs : X) : Nat × Nat × Nat := Id.run do
  let mut f := 0
  let mut m := 0
  let mut l := 0
  for i in [:xs.length-2] do
    let mid := i ≥ 3 && nineAt xs (i-3)
    let last := i ≥ 6 && nineAt xs (i-6)
    for j in [i+3:xs.length+1] do
      if hasSeedIn xs i j then break -- any longer right-open block contains the same seed
      if (splitNineRule.rank 0 xs [] i j).isSome then f := f+1
      if mid && (splitNineRule.rank 0 xs [i-3] i j).isSome then m := m+1
      if last && (splitNineRule.rank 0 xs [i-3,i-6] i j).isSome then l := l+1
  return (f,m,l)
def descend (v stop : Nat) (p : List Nat) (wasUp : Bool) (n : Nat)
    (bins : Array (Array Nat)) : Nat → Array (Array Nat)
  | 0 => bins
  | fuel+1 => Id.run do
    let mut ans := bins
    if n ≥ 9 then
      let (f,m,l) := bad (segsOfPrices p.reverse)
      ans := ans.modify n (fun row => row.zipWith (·+·) #[1,f,m,l])
    if n < stop then
      for t in [:v+1] do
        if (wasUp && t<p.head!) || (!wasUp && t>p.head!) then
          ans := descend v stop (t::p) (!wasUp) (n+1) ans fuel
    return ans
def run : IO Unit := do
  let arg (k : String) (d : Nat) : IO Nat := do return (← IO.getEnv k).bind String.toNat? |>.getD d
  let v ← arg "V" 4
  let stop ← arg "STOP" 12
  let a ← arg "A" 0
  let b ← arg "B" 1
  let d ← arg "D" 0
  if !(a<b && d<b || a>b && d>b) then throw (IO.userError "not a zigzag")
  let out := descend v stop [d,b,a] (b<d) 2 (Array.replicate (stop+1) (Array.replicate 4 0)) stop
  for n in [9:stop+1] do IO.println s!"ROW {v} {a} {b} {d} {n} {out[n]!}"
end StateCensus
#eval StateCensus.run
