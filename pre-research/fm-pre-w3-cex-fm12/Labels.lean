module
import FiniteBase
meta import FiniteBase
open FM12 Chan.Defs.Order
def counts : List Nat := Id.run do
  let cs := cores (bars (List.finRange 4))
  return labels.map fun k => cs.foldl (fun n a => n + cs.countP (fun b => decide (k.Holds a b))) 0
#eval counts

