import Observe
import Worklog
namespace QSC
open Chan.Defs Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order ChanLab.Fin.Xidx
open QCert.Selected

def cutView (xs : List ℚ) := (segmentTrace .main (pens xs) 0).map segInfo
def fedit (x : List ℚ) (n : Nat) := (((pens x).take n).drop 18)
def editKey (ps : List (Pen ℚ)) := let v := editConfirmOnce 2 ps; (v.1.map pKey,v.2)
def counterfactual (v : ℚ) := mA.set 89 v
#eval ([531,532,533] : List ℚ).map fun v =>
  let x := counterfactual v
  (v,editKey (fedit x 23),cutView x,(fullBranch x).map branchName,signature .main 0 (pens x) == signature .main 0 (pens mB))
#eval (List.range 112).find? (fun n => cutView (mA.take n) != cutView (mB.take n))
#eval [(97,cutView (mA.take 97),cutView (mB.take 97)),(98,cutView (mA.take 98),cutView (mB.take 98)),(99,cutView (mA.take 99),cutView (mB.take 99))]
def firstWorkSplit := (List.range 28).find? fun n =>
    walkWork ((pens mA).take n) 28 != walkWork ((pens mB).take n) 28
#eval firstWorkSplit
end QSC
