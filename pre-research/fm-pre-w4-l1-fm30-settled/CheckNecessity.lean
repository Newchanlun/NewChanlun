module

public import Chan.Proofs.Fm30SettledStmts

@[expose] public section

namespace NecessityCheck

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path Chan.Proofs.KlineBasics

/-- 空价格域 Fin 0 上，对延迟 0 满足 DelayedCausal（空洞成立，说明 Nontrivial P 不可删）。 -/
theorem fin0_causal_zero (policy : InitIncludePolicy) :
    DelayedCausal (fm30SettledRangeAtEnd (P := Fin 0) policy) 0 := by
  intro h i hi
  cases h with
  | nil => simp at hi
  | cons b _ => exact Fin.elim0 b.lo

/-- 单点价格域 Fin 1 上，任意非空历史的规范化输出长度恒为 1，故 dropLast 为空。 -/
private theorem fin1_loop_len (i : Nat) (dir : Dir) (doneRev : List (MergedBar (Fin 1)))
    (a : MergedBar (Fin 1)) (xs : List (Bar (Fin 1))) :
    (klineNormalize.loop i dir doneRev a xs).length = doneRev.length + 1 := by
  induction xs generalizing i dir a with
  | nil => simp [klineNormalize.loop]
  | cons b bs ih =>
    have hinc : hasInclusion a.range b := by
      left
      constructor <;> exact le_of_eq (Subsingleton.elim _ _)
    simp only [klineNormalize.loop, hinc, ↓reduceIte]
    exact ih (i + 1) dir (mergePair dir a (.singleton b i))

theorem fin1_dropLast_nil (policy : InitIncludePolicy) (h : History (Bar (Fin 1))) :
    (klineNormalize policy h).dropLast = [] := by
  cases h with
  | nil => rfl
  | cons x xs =>
    have hlen : (klineNormalize policy (x :: xs)).length = 1 := by
      simpa [klineNormalize] using fin1_loop_len 1 policy.initial [] (.singleton x 0) xs
    exact List.eq_nil_of_length_eq_zero (by simp [hlen])

/-- 单点价格域 Fin 1 上，对延迟 0 仍满足 DelayedCausal（说明 [Nonempty P] 不够，必须 [Nontrivial P]）。 -/
theorem fin1_causal_zero (policy : InitIncludePolicy) :
    DelayedCausal (fm30SettledRangeAtEnd (P := Fin 1) policy) 0 := by
  intro h i _
  simp [fm30SettledRangeAtEnd, fin1_dropLast_nil]

/-- 核对第 3 条确实可由已证的 klineNormalize_dropLast_prefix 与 klineNormalize_length_mono 直接推出。 -/
theorem check_s3_direct {P : Type*} [LinearOrder P]
    (policy : InitIncludePolicy) (xs ys : History (Bar P))
    (j : Nat) (a : MergedBar P)
    (ha : (klineNormalize policy xs).dropLast[j]? = some a) :
    (klineNormalize policy (xs ++ ys)).dropLast[j]? = some a := by
  have hpre := klineNormalize_dropLast_prefix policy xs ys
  have hlen := klineNormalize_length_mono policy xs ys
  have hj_xs : j < (klineNormalize policy xs).dropLast.length := by
    by_contra h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at ha
    cases ha
  have hj_xy : j < (klineNormalize policy (xs ++ ys)).dropLast.length := by
    simp only [List.length_dropLast] at hj_xs ⊢
    omega
  have hget_full : (klineNormalize policy (xs ++ ys))[j]? = some a := by
    rcases hpre with ⟨t, ht⟩
    rw [← ht, List.getElem?_append_left hj_xs, ha]
  rw [List.getElem?_eq_getElem hj_xy, List.getElem_dropLast]
  have hj_full : j < (klineNormalize policy (xs ++ ys)).length := by
    simp only [List.length_dropLast] at hj_xy; omega
  rw [List.getElem?_eq_getElem hj_full] at hget_full
  exact hget_full

/-- 专门构造：新项落定前项后又被后续 K 线并入，且合并方向由更早的已落定项决定。 -/
def bar4 (lo hi : Fin 4) (h : lo ≤ hi) : Bar (Fin 4) := ⟨lo, hi, h⟩

theorem targeted_new_item_reabsorbed_up :
    let h : History (Bar (Fin 4)) :=
      [bar4 0 1 (by decide), bar4 1 3 (by decide), bar4 2 3 (by decide),
       bar4 0 2 (by decide), bar4 1 2 (by decide), bar4 2 3 (by decide)]
    let p : InitIncludePolicy := ⟨.up⟩
    fm30SettledRangeAtEnd p (h.take 2) 0 = fm30SettledRangeAtEnd p h 0 ∧
    fm30SettledRangeAtEnd p h 0 = some (0, 1) ∧
    fm30SettledRangeAtEnd p (h.take 4) 2 = fm30SettledRangeAtEnd p h 2 ∧
    fm30SettledRangeAtEnd p h 2 = some (2, 3) ∧
    fm30SettledRangeAtEnd p (h.take 3) 2 = none := by
  decide +kernel

/-- 若第 4 条去掉 dropLast，改对整列末项应用，则支 1 与支 3 均失败。 -/
theorem s4_without_dropLast_fails :
    let h : History (Bar (Fin 2)) := [⟨0, 0, by decide⟩, ⟨1, 1, by decide⟩]
    let p : InitIncludePolicy := ⟨.up⟩
    let a : MergedBar (Fin 2) := ⟨⟨1, 1, by decide⟩, ⟨1, 1, by decide⟩, 1, 1⟩
    (klineNormalize p h)[1]? = some a ∧
      ¬ (a.source.last + 1 < h.length) ∧
      (klineNormalize p (h.take (a.source.last + 2))).dropLast[1]? = none := by
  decide +kernel

#print axioms fin0_causal_zero
#print axioms fin1_causal_zero
#print axioms check_s3_direct
#print axioms targeted_new_item_reabsorbed_up
#print axioms s4_without_dropLast_fails

end NecessityCheck
