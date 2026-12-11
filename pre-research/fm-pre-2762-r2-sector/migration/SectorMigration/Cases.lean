import SectorMigration.Build

namespace R2.Move

theorem anyLabelling {t X Y : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) {r₁ r₂ : List Role}
    (p : r₁.Perm r₂) : history t r₁ X Y ↔ history t r₂ X Y := by
  rw [history_iff ht,history_iff ht,total_counted,total_counted]
  simp only [p.count_eq]

/-- 四股由总分 20 变为 21，只能新晋零或一只。 -/
theorem twenty (c : ℕ) : Observed 7 4 c 20 21 ↔ c ≤ 1 := by
  rw [exactRange (by decide) _ _ _ _ (by decide) (by decide)]; norm_num [low,high]

theorem forced (c : ℕ) : Observed 7 4 c 4 31 ↔ c=3 ∨ c=4 := by
  rw [exactRange (by decide) _ _ _ _ (by decide) (by decide)]; norm_num [low,high]; omega

/-- 同一旧表：不跨、甲跨、乙跨。初末总分相同；数量与身份是两层不同的不确定性。 -/
theorem threeTables :
    Scored 4 0 7 20 21 [(6,6),(6,6),(4,5),(4,4)] ∧
    Scored 4 1 7 20 21 [(6,7),(6,6),(4,4),(4,4)] ∧
    Scored 4 1 7 20 21 [(6,6),(6,7),(4,4),(4,4)] := by
  simp [Scored,valid,role]

/-- 单期边际能容纳 0→2 强股，任何保留股名的不降类匹配都做不到。 -/
theorem marginalsAreNotEnough :
    (low 4 7 20 ≤ 0 ∧ 0 ≤ high 4 7 20) ∧ (low 4 7 21 ≤ 2 ∧ 2 ≤ high 4 7 21) ∧
    ¬ Observed 7 4 2 20 21 := by
  rw [twenty]; decide

theorem forcedTables :
    Scored 4 3 7 4 31 [(1,9),(1,9),(1,9),(1,4)] ∧
    Scored 4 4 7 4 31 [(1,8),(1,8),(1,8),(1,7)] := by
  simp [Scored,valid,role]

/-- 在先前攻克过八条线的窗口，下一拍可以没有一条新的突破事件。
    把窗口起点换到下一拍，所得读数骤降。 -/
theorem resetAndNoRepeat (hit : Hits) (h : hit = fun _ j => decide (j=2)) :
   grade hit 0 2 = 9 ∧ grade hit 0 3 = 9 ∧ (∀ i, hit i 3 = false) ∧ grade hit 3 3 = 1 := by
  subst hit; exact ⟨by decide,by decide,fun _ => rfl,by decide⟩

/-- 长周期单独攻克不越过前面未攻克的周期。 -/
example : grade (fun i j => decide (i=7 ∧ j=0)) 0 0 = 1 := by decide

#eval witness 4 2 7 20 21
#eval witness 4 1 7 20 21
#eval witness 4 3 7 4 31
#eval witness 4 4 7 4 31
#print axioms realRows
#print axioms history_iff
#print axioms anyLabelling
#print axioms bothEnds
#print axioms exactRange
#print axioms witness_ok
#print axioms sourceRange
#print axioms marginalsAreNotEnough
#print axioms forcedTables
end R2.Move
