import SectorIndex.Arithmetic
namespace R2.SectorIndex
open scoped BigOperators
variable {I T : Type} [Fintype I]

theorem fixed (r : T → ℚ) (p : I → T → ℚ) (w : I → ℚ) :
   Same r (basket w p) ↔
   (∀ s t, r s = r t → ∑ i, w i*(p i t-p i s) = 0) ∧
   (∀ s t, r s < r t → 0 < ∑ i, w i*(p i t-p i s)) := by
  simp_rw [← diff]
  constructor
  · intro h; exact
     ⟨fun s t he => sub_eq_zero.mpr (le_antisymm ((h t s).1 he.ge) ((h s t).1 he.le)),
       fun s t he => sub_pos.mpr (lt_of_not_ge fun rev => he.not_ge ((h t s).2 rev))⟩
  · rintro ⟨eq,lt⟩ s t
    rcases lt_trichotomy (r s) (r t) with h|h|h
    · exact iff_of_true h.le (sub_pos.mp (lt s t h)).le
    · exact iff_of_true h.le (sub_eq_zero.mp (eq s t h)).ge
    · exact iff_of_false h.not_ge (sub_pos.mp (lt t s h)).not_ge

/-- 固定权重之和归一不改变弱序；因此全称的充要条件不依赖于这项书写约定。 -/
theorem normalized [Nonempty I] (r : T → ℚ) (p : I → T → ℚ) :
    (∀ w : I → ℚ, Positive w → (∑ i,w i)=1 → Same r (basket w p)) ↔ Aligned r p := by
  rw [← universal]; constructor
  · intro h w hw
    let Z := ∑ i,w i
    have hz : 0<Z := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
    let wn := fun i => w i/Z
    have hn : Positive wn := fun i => div_pos (hw i) hz
    have h1 : (∑ i, wn i)=1 := by simp only [wn,← Finset.sum_div]; exact div_self hz.ne'
    have e : ∀ s, basket wn p s = basket w p s/Z := by
      intro s; simp only [basket,wn,Finset.sum_div]; apply Finset.sum_congr rfl
      intro i _; ring
    intro s t; have q := h _ hn h1 s t
    rwa [e,e,div_le_div_iff_of_pos_right hz] at q
  · exact fun h w hw _ => h w hw

end R2.SectorIndex
