import ChanExplore.Trichotomy
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open ChanExplore.Nine ChanExplore.Trichotomy
def contact (ps : List Nat) (a b c d : Nat) := do
  let x := segsOfPrices ps
  let u ← Center.window? x a b
  let v ← Center.window? x c d
  let rp := match relPos u.zZone v.zZone with
    | .coresOverlap => "coresOverlap"
    | .expansionUp => "expansionUp"
    | .expansionDown => "expansionDown"
    | .separatedUp => "separatedUp"
    | .separatedDown => "separatedDown"
  return (rp,expandsWith u v)
#eval contact [1,0,1,0,2,1,3,2] 0 3 3 7
#eval contact [3,5,3,4,2,3,0,2,1,2] 0 6 6 9
#eval contact [1,0,1,0,2,1,4,3,4,2,3,1] 0 6 6 9
