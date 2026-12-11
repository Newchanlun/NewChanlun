import Region
import Bind
import IntTest
open QSC QCert
namespace Multi.Fast
set_option maxRecDepth 180000
theorem patchEq {xs : List ℤ} {w : ℚ} (h : ∀ i, money (src xs i)=tape w i) (a b : ℤ) (i : Tick) :
    money (patched xs a b i) = quote w (money a) (money b) i := by
  by_cases e : i=180 <;> by_cases d : i=228 <;> simp [patched,quote,e,d,h]
theorem modelAt (a b : ℤ) : sig (boxTape (money a) (money b)) = gener times (small a b) :=
  model (patchEq halfEq a b)
theorem fullGap : fixedGap := by
  have all : half.all (fun z => decide (money z ≤ 127/4 ∨ money z = 32 ∨ 129/4 ≤ money z)) = true := by decide +kernel
  intro i _ _
  rw [← halfEq]
  have hi : i.val < half.length := i.isLt
  have mem : src half i ∈ half := by
    simp only [src,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem _
  unfold gap
  exact of_decide_eq_true (List.all_eq_true.mp all _ mem)
theorem intGrid : grid = ints.map money := by decide +kernel
theorem cutAt (a b : ℤ) : cls (money a) (money b) = decide (2560<a ∧ 2560<b) := by
  have pos : (0:ℚ)<80 := by decide +kernel
  have h (z : ℤ) : (32:ℚ)<money z ↔ (2560:ℤ)<z := by
    unfold money; rw [lt_div_iff₀ pos]; norm_num; exact_mod_cast Iff.rfl
  unfold cls; simp only [h]
theorem classOfOrder {a b c d} (o : order3 a b c d) : cls a b = cls c d := by
  rcases o with ⟨p,_,q,_⟩
  apply decide_eq_decide.mpr
  exact and_congr (by simpa only [not_le] using p.not) (by simpa only [not_le] using q.not)

def GridOK := ∀ a ∈ ints, ∀ b ∈ ints, correct a b = true
theorem classify (ok : GridOK) {a b : ℚ} (ha : near a) (hb : near b) :
    sig (boxTape a b) = if cls a b then tall else short := by
  obtain ⟨c,hc,d,hd,o⟩ := reps a b
  have weak := boxWeak fullGap ha hb (gridNear hc) (gridNear hd) o
  have eq := classOfOrder o
  rw [intGrid,List.mem_map] at hc hd
  obtain ⟨u,hu,rfl⟩ := hc
  obtain ⟨v,hv,rfl⟩ := hd
  rw [sigOfWeak weak,modelAt,eq,cutAt]
  have hx := ok u hu v hv
  unfold correct at hx
  simpa only [beq_iff_eq,decide_eq_true_eq] using hx
end Multi.Fast
