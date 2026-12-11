module
public import ClockSeam.Raw
namespace FinTrend
open ChanLab.Fin.FiniteCallMarket ChanLab.Fin.GreeksTwoRows ClockSeam
@[expose] public section
noncomputable section

def cut (m : Time) (v : Leaf) := min m.val (match v with | none => 82 | some (j,_) => j.val+1)
def tick (m t : Time) (v : Leaf) : ℚ := (cents (nearPrice m t v) : ℚ)
def pay (m : Time) (v : Leaf) : ℚ := (cents (claim m v) : ℚ)
def tape (m t : Time) (v : Leaf) : List ℚ :=
  List.ofFn (fun i : Fin (t.val+1) => tick m ⟨i.val,by have := t.isLt; omega⟩ v)

theorem beforeCut {m t : Time} {v : Leaf} (h : t.val < cut m v) :
    t.val < m.val ∧ seen t v = none := by
  cases v with
  | none => exact ⟨(lt_min_iff.mp h).1,rfl⟩
  | some a =>
    rcases a with ⟨j,z⟩
    change t.val < min m.val (j.val+1) at h
    have b := lt_min_iff.mp h
    exact ⟨b.1,ite_eq_right (by omega)⟩

theorem onSpine (m t : Time) (v : Leaf) (h : seen t v = none) :
    nearPrice m t v = nearPrice m t none := by
  simp only [nearPrice,historyMean_eq_cond,ChanLab.Fin.FiniteCallMarket.cond,atomSum,h,show seen t none = none from rfl]

theorem afterCut (m t : Time) (v : Leaf) (h : cut m v ≤ t.val) : tick m t v = pay m v := by
  suffices e : nearPrice m t v = claim m v by simp only [tick,pay,e]
  by_cases hm : m ≤ t
  · exact settled _ _ _ hm
  cases v with
  | none =>
    change min m.val 82 ≤ t.val at h
    have := m.isLt; change ¬m.val ≤ t.val at hm; omega
  | some a =>
    rcases a with ⟨j,z⟩
    change min m.val (j.val+1) ≤ t.val at h
    have e : seen t (some (j,z)) = some (j,z) := ite_eq_left (by change ¬ m.val ≤ t.val at hm; omega)
    rw [nearPrice,historyMean_eq_cond,ChanLab.Fin.FiniteCallMarket.cond,sideAtom e,sideAtom e,mul_one,
      mul_div_cancel_left₀ _ (massPos _).ne']

/-- 未到期的每一拍，缩期期限溢价相对远月的折减不超过 4.03 元。 -/
theorem debitBound (m t : Time) (h : t < m) :
    0 ≤ farPrice t - nearPrice m t none ∧ farPrice t - nearPrice m t none ≤ 403/100 := by
  rw [exactGap _ _ h.le]
  have hn : 1 ≤ m.val-t.val := by change t.val<m.val at h; omega
  have hs : 0 ≤ stay := by norm_num [stay]
  have hp : stay^(m.val-t.val) ≤ stay^1 := pow_le_pow_of_le_one hs (by norm_num [stay]) hn
  constructor
  · exact mul_nonneg (pow_nonneg hs _) (tv_bounds m).1
  · calc
      _ ≤ stay^1 * 806 := mul_le_mul hp (tv_bounds m).2 (tv_bounds m).1 (pow_nonneg hs _)
      _ = _ := by norm_num [stay]

/-- 按实际条件均值取到分：偶数拍不超过 693.29 元，奇数拍不低于 761.17 元。 -/
theorem parityBand (m t : Time) (v : Leaf) (h : t.val < cut m v) :
    (t.val % 2 = 0 → tick m t v ≤ 69329) ∧ (t.val % 2 = 1 → 76117 ≤ tick m t v) := by
  have ht := beforeCut h
  have he : ∀ i : Time, (500:ℚ) ≤ codeQ i := by decide +kernel
  have hr : ∀ i : Time, (i.val%2=0 → farRef i ≤ 69329/100) ∧
      (i.val%2=1 → 76520/100 ≤ farRef i) := by decide +kernel
  have band := abs_lt.mp (priceBand t (he t))
  have ref : (farRef t : ℝ) = affineRef (codeQ t) := by unfold farRef affineRef; push_cast; rfl
  rw [←ref] at band
  have debit := debitBound m t ht.1
  unfold tick cents
  rw [onSpine _ _ _ ht.2]
  constructor
  · intro k
    have u : (farRef t : ℝ) ≤ ((69329/100:ℚ):ℝ) := Rat.cast_le.mpr ((hr t).1 k)
    norm_num at u
    exact_mod_cast (Int.floor_le_iff.mpr (show 100*nearPrice m t none+1/2 < (69329:ℤ)+1 by push_cast; linarith) : ⌊100*nearPrice m t none+1/2⌋ ≤ 69329)
  · intro k
    have u : ((76520/100:ℚ):ℝ) ≤ (farRef t : ℝ) := Rat.cast_le.mpr ((hr t).2 k)
    norm_num at u
    exact_mod_cast (Int.le_floor.mpr (show (76117:ℤ) ≤ 100*nearPrice m t none+1/2 by push_cast; linarith) : 76117 ≤ ⌊100*nearPrice m t none+1/2⌋)

end
end
end FinTrend
