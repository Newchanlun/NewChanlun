import Fm15AStmts
open Chan.Defs.Alt Chan.Proofs.CutChainBasics

#check Chan.Defs.Alt.CutChain.increasing
#check Chan.Defs.Alt.CutChain.bounded
#check Chan.Defs.Alt.NestedCuts.nested
#check Chan.Defs.Alt.Laminar
#check Chan.Defs.Alt.MultiAddress
#check List.length_zip
#check List.length_tail
#check List.length_map
#check List.getElem?_map
#check List.findIdx?_eq_none_iff
#check List.findIdx?_eq_some_iff_getElem
#check Nat.le_div_iff_mul_le

-- 与通用定理同题的地址长度无需重证。
example {n : Nat} (cuts : NestedCuts n) (i : Fin n) :
    (MultiAddress cuts i).length = cuts.rows.length := List.length_map _
