import Readout
import Mathlib.Tactic.Linarith
open ChanLab.Fin.Xidx
namespace WeightCells
theorem tapeLength (w : ℚ) : (tape w).length = 242 := by
  simp [tape, mix, (sync .a).1, (sync .a).2.1]
def quote (w : ℚ) (i : Fin 242) : ℚ :=
  (tape w)[i.val]'(by rw [tapeLength]; exact i.isLt)

private theorem evalAt (w : ℚ) (i : Fin 242) (a b : ℚ)
    (hp : (P .a)[i.val]? = some a) (hq : (Q .a)[i.val]? = some b) :
    quote w i = w*a+(1-w)*b := by
  have ht : (tape w)[i.val]? = some (w*a+(1-w)*b) := by
    simp [tape, mix, List.getElem?_zipWith, hp, hq]
  rw [List.getElem?_eq_getElem (by rw [tapeLength]; exact i.isLt)] at ht
  exact Option.some.inj ht
set_option maxRecDepth 200000

theorem quoteGuards (w : ℚ) :
    (quote w 100 < quote w 92 ↔ 9/25 < w) ∧
    (quote w 72 < quote w 56 ↔ w < 3/5) ∧
    (quote w 68 ≤ quote w 60 ↔ w ≤ 19/25) ∧
    (quote w 68 ≤ quote w 69 ↔ w ≤ 1/3) := by
  rw [evalAt w 100 (118/5) (118/5) (by decide +kernel) (by decide +kernel),
      evalAt w 92 30 20 (by decide +kernel) (by decide +kernel),
      evalAt w 72 20 16 (by decide +kernel) (by decide +kernel),
      evalAt w 56 (92/5) (92/5) (by decide +kernel) (by decide +kernel),
      evalAt w 68 24 14 (by decide +kernel) (by decide +kernel),
      evalAt w 60 (108/5) (108/5) (by decide +kernel) (by decide +kernel),
      evalAt w 69 23 (29/2) (by decide +kernel) (by decide +kernel)]
  constructor <;> [skip; constructor <;> [skip; constructor]] <;> constructor <;> intro h <;> linarith
#print axioms quoteGuards
end WeightCells
