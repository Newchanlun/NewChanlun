import ChanExplore.Regroup
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open ChanExplore.Nine
namespace Windows
def inner (xs : List (Seg Nat)) (c : Nat) :=
  hasSeedIn xs 0 3 && hasSeedIn xs 3 6 && hasSeedIn xs 6 (6+c) && triHullsOverlap xs 0 3 3 c
def visit (n : Nat) (ps : List Nat) : IO (Nat × Nat × Nat) := do
  let xs := segsOfPrices ps
  let w := (Center.window? xs 0 n).isSome
  let fails := w && (if n==6 then !Center.CanSeedCenter xs 3 else !(inner xs 3 || inner xs 5))
  if fails then IO.println s!"WINDOW_COUNTER n={n} ps={ps}"
  return (1,if w then 1 else 0,if fails then 1 else 0)
def sum (a b : Nat × Nat × Nat) := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)
def recWindows (n a b : Nat) (r : List Nat) : Nat → IO (Nat × Nat × Nat)
  | 0 => visit n r.reverse
  | f+1 => do
    let mut z := (0,0,0)
    for x in [:5] do
      if (b<a && x<a) || (a<b && x>a) then z := sum z (← recWindows n x a (x::r) f)
    return z
def run (n : Nat) : IO Unit := do
  let mut t := (0,0,0)
  for i in [:5] do
    for j in [:5] do
      if i != j then t := sum t (← recWindows n j i [j,i] (n-1))
  IO.println s!"{n}: (windows, single-core holds, failures)={t}"
#eval run 6
#eval run 11
end Windows
