import CellsFacts
namespace Multi.Fast
attribute [local irreducible] explicitU explicitE tall short
theorem gridValid : GridOK := by
  intro i hi j hj
  have high : tall = explicitU := by unfold tall; exact s2565_2565
  have low : short = explicitE := by unfold short; exact s2555_2570
  unfold correct; apply beq_iff_eq.mpr
  rw [high,low]
  simp only [ints,List.mem_cons,List.not_mem_nil,or_false] at hi hj
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl|rfl
  all_goals norm_num only [Int.reduceLT, and_true, and_false, false_and, true_and, ite_true, ite_false]
  exacts [s2550_2550,s2550_2555,s2550_2560,s2550_2565,s2550_2570,s2555_2550,s2555_2555,s2555_2560,s2555_2565,s2555_2570,s2560_2550,s2560_2555,s2560_2560,s2560_2565,s2560_2570,s2565_2550,s2565_2555,s2565_2560,s2565_2565,s2565_2570,s2570_2550,s2570_2555,s2570_2560,s2570_2565,s2570_2570]
end Multi.Fast
