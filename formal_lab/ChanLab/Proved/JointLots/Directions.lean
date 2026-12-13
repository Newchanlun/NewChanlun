module

public import ChanLab.Proved.JointLots.Rows
public import ChanLab.Proved.JointLots.Projection

/-! 整数分配的公开入口。拒绝时可读取全部不足方向；通过时可取回一张逐重合手的矩阵。 -/

@[expose] public section

namespace ChanLab.JointLots.Ten
open Face

def directions : List Face :=
  [f001,f011,f012,f023,f034,f112,f122,f123,f134,f234]

/-- 只列二、三、四股手计分不足的方向，单位手可能另使总量超限。 -/
def refused (ss : List Nat) (b c d : Nat) : List Face :=
  directions.filter fun i => decide (budget ss i < bill b c d i)

/-- 先检查总股数，再确认没有任何方向被拒。 -/
def check (ss : List Nat) (a b c d : Nat) : Bool :=
  decide (a+2*b+3*c+4*d ≤ ss.sum) && decide (refused ss b c d = [])

theorem rejection (ss : List Nat) (b c d : Nat) (i : Face) :
    i ∈ refused ss b c d ↔ budget ss i < bill b c d i := by
  have mem : i ∈ directions := by cases i <;> decide
  simp [refused,mem]

/-- 总股数与十方向全部通过，恰好等价于存在共同分配。 -/
theorem check_iff (ss : List Nat) (a b c d : Nat) :
    check ss a b c d = true ↔ Pack ss a b c d := by
  rw [exact_ten]
  simp only [check,Fits,Bool.and_eq_true,decide_eq_true_eq]
  apply and_congr_right
  intro _
  constructor
  · intro no i
    by_contra fail
    have hi := (rejection ss b c d i).mpr (Nat.lt_of_not_ge fail)
    simp [no] at hi
  · intro ok
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    exact Nat.not_lt_of_ge (ok i) ((rejection ss b c d i).mp hi)

/-- 每个方向各有一例单独超限。元组是容量列和二、三、四股的需求手数。 -/
def sample : Face → List Nat × Nat × Nat × Nat
  | f001 => ([0,3,3],0,0,1)
  | f011 => ([0,5,8],0,4,0)
  | f012 => ([0,6,6],0,1,2)
  | f023 => ([2,9,9],0,2,3)
  | f034 => ([0,2,12],0,3,1)
  | f112 => ([0,3,3],3,0,0)
  | f122 => ([0,4,4],1,2,0)
  | f123 => ([5,6,9],1,2,3)
  | f134 => ([5,5,12],1,4,2)
  | f234 => ([0,1,6],2,1,0)

/-- 删任何指定方向，哪怕保留总股数和其他九个方向，也会误接。 -/
theorem sharp (i : Face) :
    ∃ ss b c d, 2*b+3*c+4*d ≤ List.sum ss ∧
      (∀ j, j ≠ i → bill b c d j ≤ budget ss j) ∧ ¬ Pack ss 0 b c d := by
  have only : let (ss,b,c,d) := sample i
              2*b+3*c+4*d ≤ ss.sum ∧ refused ss b c d = [i] := by
    cases i <;> decide +kernel
  obtain ⟨ss,b,c,d,h⟩ : ∃ ss b c d, sample i = (ss,b,c,d) :=
    ⟨_,_,_,_,rfl⟩
  rw [h] at only
  obtain ⟨vol,no⟩ := only
  refine ⟨ss,b,c,d,vol,?_,?_⟩
  · intro j hj
    apply Nat.le_of_not_lt
    rw [← rejection,no]
    simpa using hj
  · intro pack
    apply Nat.not_lt_of_ge (pass_of_pack pack i)
    rw [← rejection,no]
    simp

theorem units : Pass [1] 0 0 0 ∧ ¬ Pack [1] 2 0 0 0 := by
  constructor
  · intro i; simp [bill]
  · intro pack
    have h := ((exact_ten ..).mp pack).1
    exact (by decide : ¬(2+2*0+3*0+4*0 ≤ [1].sum)) h

end ChanLab.JointLots.Ten
