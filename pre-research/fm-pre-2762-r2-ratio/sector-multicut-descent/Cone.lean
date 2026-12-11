import Criterion
import Link
open SectorTree QSC
namespace Multi.Patch
set_option maxRecDepth 150000
open Fast Criterion
/-- The homogeneous region: all samples have arbitrary positive scale, not a fixed total. -/
def Cone (v : Tape) : Prop := ∃ r : ℚ, 0<r ∧ ∃ a b : ℚ, near a ∧ near b ∧ v = fun i => r*boxTape a b i
theorem weightedNear {n} (w : Fin (n+1) → ℚ) (hw : ∀i,0<w i) (x : Fin (n+1) → ℚ) (hx : ∀i,near (x i)) :
    near ((∑ i,w i*x i)/(∑ i,w i)) := by
  have hm := Finset.sum_pos (fun i (_ : i ∈ Finset.univ) => hw i) Finset.univ_nonempty
  constructor
  · apply (lt_div_iff₀ hm).2
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => by
      rw [mul_comm (127/4 : ℚ)]; exact mul_lt_mul_of_pos_left (hx i).1 (hw i))
  · apply (div_lt_iff₀ hm).2
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => by
      rw [mul_comm (129/4 : ℚ)]; exact mul_lt_mul_of_pos_left (hx i).2 (hw i))
theorem coneClosed : Closed Cone := by
  intro n w hw f hf
  choose r hr a b ha hb h using hf
  let u := fun i => w i*r i
  have hu (i) : 0 < u i := mul_pos (hw i) (hr i)
  let m := ∑ i,u i
  have hm : 0<m := Finset.sum_pos (fun i (_ : i ∈ Finset.univ) => hu i) Finset.univ_nonempty
  refine ⟨m,hm,_,_,weightedNear u hu a ha,weightedNear u hu b hb,?_⟩
  funext i
  simp only [basket,h,← mul_assoc]
  change (∑ j,u j*boxTape (a j) (b j) i) = m*boxTape _ _ i
  have cancel (z : ℚ) : m*(z/(∑ j,u j))=z := by change m*(z/m)=z; field_simp
  by_cases e : i=180
  · simp [boxTape,quote,e,cancel]
  · by_cases z : i=228
    · simp [boxTape,quote,z,cancel]
    · simp only [boxTape,quote,ite_eq_right e,ite_eq_right z]
      exact (Finset.sum_mul ..).symm

theorem val96 : tape (1/2) 96 = 32 := by rw [←halfEq]; decide +kernel
def strict (v : Tape) := v 96 < v 180 ∧ v 96 < v 228
instance (v : Tape) : Decidable (strict v) := inferInstanceAs (Decidable (_ ∧ _))
end Multi.Patch
