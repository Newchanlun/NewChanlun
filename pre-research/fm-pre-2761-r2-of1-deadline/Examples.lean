import Deadline
open Chan.Defs.Limits R2.StreamDepth R2.UniversalStream
open FinOF1
/-- 两条路共享第 11 笔时的确切价格史。十笔后到期：原路已发新块，延拓未发；第 30 笔才追到。 -/
example : prefixOf (witness 0 1 10) 11=prefixOf x 11 := started 0 1 10
example : row 0 x 21=[(0,9),(9,18)] ∧ row 0 (witness 0 1 10) 21=[(0,9)] ∧
    row 0 (witness 0 1 10) 30=[(0,9),(9,18)] := by
  constructor
  · rw [row,tableEveryPrefix];decide +kernel
  constructor
  · exact quiet 0 1 10 10 (by decide) (by decide)
  · change row 0 (delayed 9 10) 30=_
    rw [after _ _ _ _ (by decide),row,tableEveryPrefix];decide +kernel
#eval ([11,20,21,29,30] : List Nat).map fun n => (n,row 0 x n,row 0 (witness 0 1 10) n)
#print axioms FinOF1.deadline
#print axioms FinOF1.after
