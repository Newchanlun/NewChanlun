import TowerExit.Block
import TowerExit.Case
import TowerExit.Gate

/-! 用户侧消费：由真实提取和正式三卖调用一般定理，而不是直接计算出核结论。 -/
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Signal Chan.Defs.Level
open R2.TowerExit R2.TowerExit.Gate
example : ∃ l back : Seg Int, (d false).steps[9]? = some l ∧ (d false).steps[10]? = some back ∧
    l.exit = back.entry ∧ (d false).prices? 9 = some (l.entry,l.exit) ∧
    firstExit (z false) .down l.exit = true := by
  let b := (d false).ledger.completed[0]'(by decide +kernel)
  have t := finished_exit (tower false) 1 (cert false) (d:=d false) (s2_blocks false).1
    (Option.some_get _).symm b (List.getElem_mem _) (z false) (by decide +kernel)
    (by decide +kernel) .down (by decide +kernel)
  exact t.2
