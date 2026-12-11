import Mathlib.Tactic

namespace R2.SectorIndex
open scoped BigOperators
variable {I T : Type} [Fintype I]

def Positive (w : I → ℚ) := ∀ i, 0 < w i
def basket (w : I → ℚ) (p : I → T → ℚ) (s : T) := ∑ i, w i * p i s
def Same (r b : T → ℚ) := ∀ s t, r s ≤ r t ↔ b s ≤ b t
/-- 参考单调对要求逐股弱单调，严格对另需至少一只严格。并列因此自动逐股相等。 -/
def Aligned (r : T → ℚ) (p : I → T → ℚ) : Prop :=
    (∀ s t, r s ≤ r t → ∀ i, p i s ≤ p i t) ∧
    ∀ s t, r s < r t → ∃ i, p i s < p i t

/-- 一个分量反向即可用严格正权将它放大；其余权全部为 1。 -/
theorem separating (d : I → ℚ) {a : I} (ha : d a < 0) :
    ∃ w : I → ℚ, Positive w ∧ ∑ i, w i*d i < 0 := by
  classical
  let D := ∑ i, d i
  let c := (|D|+1)/(-d a)
  have hc : 0 < c := div_pos (by positivity) (by linarith)
  let w := fun i : I => 1+(if i=a then c else 0)
  refine ⟨w,?_,?_⟩
  · intro i; by_cases h : i=a <;> simp [w,h]; linarith
  · have sumEq : (∑ i, w i*d i) = D+c*d a := by
      simp only [w,add_mul,one_mul,Finset.sum_add_distrib,ite_mul,zero_mul]
      simp [D]
    have prod : c*(-d a) = |D|+1 := by dsimp [c]; exact div_mul_cancel₀ _ (neg_ne_zero.mpr ha.ne)
    rw [sumEq]; linarith only [le_abs_self D,prod]

theorem dot_nonneg_iff (d : I → ℚ) :
    (∀ w : I → ℚ, Positive w → 0 ≤ ∑ i, w i*d i) ↔ ∀ i, 0≤d i := by
  constructor
  · intro h i; by_contra! hi; obtain ⟨w,p,v⟩ := separating d hi; exact (not_lt_of_ge (h w p)) v
  · intro h w p; exact Finset.sum_nonneg fun i _ => mul_nonneg (p i).le (h i)

theorem dot_pos_iff (d : I → ℚ) :
    (∀ w : I → ℚ, Positive w → 0 < ∑ i, w i*d i) ↔ (∀ i, 0≤d i) ∧ ∃ i, 0<d i := by
  constructor
  · intro h
    have nn := (dot_nonneg_iff d).1 (fun w p => (h w p).le)
    refine ⟨nn,?_⟩
    by_contra! hz
    have zero : ∀ i, d i=0 := fun i => le_antisymm (hz i) (nn i)
    have u := h (fun _ => 1) (fun _ => by norm_num); simp [zero] at u
  · rintro ⟨nn,i,hi⟩ w p
    exact Finset.sum_pos' (fun j _ => mul_nonneg (p j).le (nn j)) ⟨i,Finset.mem_univ _,mul_pos (p i) hi⟩

theorem diff (w : I → ℚ) (p : I → T → ℚ) (s t : T) :
  basket w p t - basket w p s = ∑ i, w i*(p i t-p i s) := by simp [basket,mul_sub,Finset.sum_sub_distrib]

/-- 必要且充分；全称针对同一个窗口上固定的整组权，不准随时间变。 -/
theorem universal (r : T → ℚ) (p : I → T → ℚ) :
    (∀ w : I → ℚ, Positive w → Same r (basket w p)) ↔ Aligned r p := by
  constructor
  · intro h; constructor
    · intro s t st i
      have nn := (dot_nonneg_iff fun j => p j t-p j s).1 (by
        intro w pw; rw [← diff]; exact sub_nonneg.mpr ((h w pw s t).1 st))
      exact sub_nonneg.mp (nn i)
    · intro s t st
      have hit := (dot_pos_iff fun j => p j t-p j s).1 (by
        intro w pw; rw [← diff]; apply sub_pos.mpr
        exact lt_of_not_ge (fun h' => (not_le_of_gt st) ((h w pw t s).2 h')))
      obtain ⟨i,hi⟩ := hit.2; exact ⟨i,sub_pos.mp hi⟩
  · rintro ⟨weak,strict⟩ w pw s t; constructor
    · intro h; apply sub_nonneg.mp; rw [diff]
      exact (dot_nonneg_iff _).2 (fun i => sub_nonneg.mpr (weak s t h i)) w pw
    · intro h; by_contra! rev
      obtain ⟨i,hi⟩ := strict t s rev
      have pos := (dot_pos_iff fun j => p j s-p j t).2
        ⟨fun j => sub_nonneg.mpr (weak t s rev.le j),i,sub_pos.mpr hi⟩ w pw
      rw [← diff] at pos; linarith

omit [Fintype I] in
theorem ties {r : T → ℚ} {p : I → T → ℚ} (ha : Aligned r p) {s t : T} (h : r s = r t) :
    ∀ i, p i s=p i t := fun i => le_antisymm (ha.1 s t h.le i) (ha.1 t s h.ge i)

theorem allMembers [Nonempty I] {r : T → ℚ} {p : I → T → ℚ} (h : ∀ i, Same r (p i)) :
    ∀ w : I → ℚ, Positive w → Same r (basket w p) := by
  apply (universal r p).2
  exact ⟨fun s t hst i => (h i s t).1 hst, fun s t hst =>
    ⟨Classical.choice ‹Nonempty I›,lt_of_not_ge (fun v => (not_le_of_gt hst) ((h _ t s).2 v))⟩⟩

end R2.SectorIndex
