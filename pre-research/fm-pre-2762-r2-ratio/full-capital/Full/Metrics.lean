import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Cap
/-- 同货币，无成本、无容量限制、全额再投资。a,b 是两笔净价格收益率，t,u 是持有时长。 -/
theorem fullAmount {c a b t u : ℚ} (hc : 0<c) (ht : 0<t) (hu : 0<u) :
    c*b/u > (c*(1+a)*(1+b)-c)/(t+u) ↔ t*b > u*a*(1+b) := by
  rw [gt_iff_lt, div_lt_div_iff₀ (by linarith) hu]
  constructor <;> intro h
  · apply (mul_lt_mul_iff_right₀ hc).mp
    linarith only [show (u*a*(1+b))*c - (t*b)*c = (c*(1+a)*(1+b)-c)*u - (c*b)*(t+u) by ring,h]
  · have hh := mul_lt_mul_of_pos_right h hc
    linarith only [show (u*a*(1+b))*c - (t*b)*c = (c*(1+a)*(1+b)-c)*u - (c*b)*(t+u) by ring,hh]

theorem fullPrice {a b t u : ℚ} (ht : 0<t) (hu : 0<u) :
    b/u > (a+b)/(t+u) ↔ t*b > u*a := by
  rw [gt_iff_lt, div_lt_div_iff₀ (by linarith) hu]
  constructor <;> intro h <;> nlinarith only [h]

theorem fullTerminal {c a b : ℚ} (hc : 0<c) (hb : 0 < 1+b) :
    c*(1+a)*(1+b) > c*(1+b) ↔ a>0 := by
  rw [gt_iff_lt, mul_lt_mul_iff_left₀ hb]
  constructor
  · intro h
    have hz := (mul_lt_mul_iff_right₀ hc).mp (show c*1 < c*(1+a) by simpa using h)
    linarith
  · intro h
    nlinarith [mul_pos h hc]

#print axioms fullAmount
#print axioms fullPrice
#print axioms fullTerminal
end Cap
