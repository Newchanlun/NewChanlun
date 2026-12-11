import Locate
namespace QSC
open Chan.Defs Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order ChanLab.Fin.Xidx
open QCert.Selected

def pKey (p : Pen ℚ) := (p.start.pivot.extremeAt,p.stop.pivot.extremeAt)
def stepWork (rest : List (Pen ℚ)) : Option (List (Pen ℚ) × (Nat × Nat × Nat × Nat × Nat)) := do
  let (n,_,k,head,extra) ← rest.inits.findSome? atTimeMain
  let tail := head :: (rest.drop (n+1)).drop extra
  let (qs,h) := match rest.inits.findSome? atTimeMain with
    | some (_, .noGap, _, _, _) => editConfirmOnce (k-extra) tail
    | _ => (tail,0)
  return (qs,(n,k,extra,h,head.start.pivot.extremeAt))
def walkWork (ps : List (Pen ℚ)) : Nat → List (List (Nat × Nat) × Option (Nat × Nat × Nat × Nat × Nat))
  | 0 => []
  | f+1 => (ps.map pKey,(stepWork ps).map Prod.snd) :: ((stepWork ps).map (fun v => walkWork v.1 f)).getD []
def walkBoth (n : Nat) : IO Unit := do
  for w in [mA,mB] do IO.println (repr (walkWork ((pens w).take n) 10))
#eval walkBoth 24
end QSC
