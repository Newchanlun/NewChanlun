module
public import ClockSeam.Price

/-! # 把同一测度的实价锁进报盘刻度；刻度用于有理数动力读取器，实价证书另保留。 -/
namespace ClockSeam
open ChanLab.Fin.FiniteCallMarket ChanLab.Fin.GreeksTwoRows
@[expose] public section
noncomputable section

private theorem logError (x : ℝ) (hx : 500 ≤ x) :
    0 ≤ Real.log (1+Real.exp x) - x ∧ Real.log (1+Real.exp x) - x ≤ 1/500 := by
  have e : 1+Real.exp x = Real.exp x * (1+Real.exp (-x)) := by
    rw [Real.exp_neg]; field_simp; ring
  rw [e,Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp,add_sub_cancel_left]
  constructor
  · apply Real.log_nonneg; linarith [Real.exp_pos (-x)]
  · have he : (500:ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hk : Real.exp (-x) ≤ 1/500 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) he
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+Real.exp (-x) by positivity)]

def affineRef (x : ℝ) := 806 + (51/100)*(x-806)
theorem priceBand (t : Time) (h : 500 ≤ codeQ t) :
    |farPrice t - affineRef (codeQ t)| < 1/10000 := by
  have a := logError (codeQ t) (by exact_mod_cast h)
  have b := logError 806 (by norm_num)
  rw [farPrice,recovered,codeToPrice]
  change |806-phi 806 + phi (codeQ t)-_| < _
  unfold phi affineRef
  rw [abs_lt]; constructor <;> linarith

def farRef (t : Time) : ℚ := 806 + (51/100)*(codeQ t-806)
def shortRef (m t : Time) : ℚ :=
  farRef t - (1/200:ℚ)^(m.val-t.val)*(farRef m-max (stockQ m-900) 0)

theorem shortBand (m t : Time) (h : t ≤ m) (ht : 500 ≤ codeQ t) (hm : 500 ≤ codeQ m) :
    |nearPrice m t none - (shortRef m t : ℝ)| < 1/5000 := by
  have e := exactGap m t h
  have a := priceBand t ht
  have b := priceBand m hm
  have hs : 0 ≤ stay^(m.val-t.val) := pow_nonneg (by norm_num [stay]) _
  have hl : stay^(m.val-t.val) ≤ 1 := pow_le_one₀ (by norm_num [stay]) (by norm_num [stay])
  have cs (u : Time) : (farRef u : ℝ) = affineRef (codeQ u) := by
    unfold farRef affineRef; push_cast; rfl
  have cr : (shortRef m t : ℝ) =
      affineRef (codeQ t) - stay^(m.val-t.val)*(affineRef (codeQ m) - claim m none) := by
    unfold shortRef claim stay payoff
    push_cast
    rw [cs,cs]
    rfl
  rw [cr]
  have diff : nearPrice m t none -
      (affineRef (codeQ t) - stay^(m.val-t.val)*(affineRef (codeQ m) - claim m none)) =
      (farPrice t - affineRef (codeQ t)) -
        stay^(m.val-t.val)*(farPrice m - affineRef (codeQ m)) := by
    unfold timeValue at e; linarith
  rw [diff]
  calc _ ≤ |farPrice t - affineRef (codeQ t)| +
             |stay^(m.val-t.val)*(farPrice m-affineRef (codeQ m))| := abs_sub _ _
       _ < _ := by
         rw [abs_mul,abs_of_nonneg hs]
         have le := mul_le_mul_of_nonneg_right hl (abs_nonneg (farPrice m-affineRef (codeQ m)))
         linarith

/-- 实价按最近一分钱（半分向上）读成整数分。 -/
def cents (x : ℝ) : ℤ := ⌊100*x+1/2⌋

theorem tickCertified {x ref : ℝ} {n : ℤ} (hx : |x-ref| < 1/5000)
    (lo : n ≤ 100*(ref-1/5000)+1/2) (hi : 100*(ref+1/5000)+1/2 ≤ (n:ℝ)+1) :
    cents x = n := by
  apply Int.floor_eq_iff.mpr
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hx
  constructor <;> linarith

end
end
end ClockSeam
