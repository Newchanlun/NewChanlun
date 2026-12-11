import Bridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Basic

namespace WeightCells
abbrev Line := ℚ × ℚ
def valAt (p : Line) (w : ℚ) := p.1*w + p.2
def clears (l r : ℚ) (x y : Line) : Prop :=
  x.1 = y.1 ∨ ¬ (l < (y.2-x.2)/(x.1-y.1) ∧ (y.2-x.2)/(x.1-y.1) < r)

private theorem affineOrder {l r u v : ℚ} {x y : Line} (h : clears l r x y)
    (hu : l < u ∧ u < r) (hv : l < v ∧ v < r) :
    valAt x u ≤ valAt y u ↔ valAt x v ≤ valAt y v := by
  rcases x with ⟨a,b⟩; rcases y with ⟨c,d⟩
  change a = c ∨ ¬ (l < (d-b)/(a-c) ∧ (d-b)/(a-c) < r) at h
  change a*u+b ≤ c*u+d ↔ a*v+b ≤ c*v+d
  rcases h with h | hn
  · subst c; constructor <;> intro e <;> linarith
  by_cases e : a=c
  · subst c; constructor <;> intro e <;> linarith
  let t := (d-b)/(a-c)
  have outside : t ≤ l ∨ r ≤ t := by
    by_cases h1 : t ≤ l
    · exact Or.inl h1
    · exact Or.inr (le_of_not_gt fun h2 => hn ⟨lt_of_not_ge h1,h2⟩)
  have algebra (w : ℚ) : a*w+b ≤ c*w+d ↔ w*(a-c) ≤ d-b := by constructor <;> intro h <;> linarith
  rw [algebra,algebra]
  rcases lt_or_gt_of_ne e with h | h
  · have hneg : a-c < 0 := sub_neg.mpr h
    rw [← div_le_iff_of_neg hneg, ← div_le_iff_of_neg hneg]
    change t ≤ u ↔ t ≤ v
    rcases outside with h1 | h1 <;> constructor <;> intro h2 <;> linarith [hu.1,hu.2,hv.1,hv.2]
  · have hpos : 0 < a-c := sub_pos.mpr h
    rw [← le_div_iff₀ hpos, ← le_div_iff₀ hpos]
    change u ≤ t ↔ v ≤ t
    rcases outside with h1 | h1 <;> constructor <;> intro h2 <;> linarith [hu.1,hu.2,hv.1,hv.2]

def tapeOf (xs : List Line) (w : ℚ) := xs.map (valAt · w)
/-- Same open cell of the *actual affine quotes*, same parser output. Singleton
    roots are evaluated separately rather than silently inheriting a neighbour. -/
theorem cellOutput {xs : List Line} {l r u v : ℚ}
    (hc : ∀ x ∈ xs, ∀ y ∈ xs, clears l r x y)
    (hu : l < u ∧ u < r) (hv : l < v ∧ v < r) :
    observedPair (parseGeneric (tapeOf xs u)) = observedPair (parseGeneric (tapeOf xs v)) := by
  apply outputOfOrder
  constructor
  · simp [inputBars, tapeOf]
  intro i j s t a b hi hj ha hb
  simp only [inputBars, tapeOf, List.getElem?_map] at hi hj ha hb
  cases ix : xs[i]? with
  | none => simp [ix] at hi
  | some x =>
    cases jy : xs[j]? with
    | none => simp [jy] at hj
    | some y =>
      simp only [ix,jy,Option.map_some,Option.some.injEq] at hi hj ha hb
      subst s; subst t; subst a; subst b
      have e := affineOrder (hc x (List.mem_of_getElem? ix) y (List.mem_of_getElem? jy)) hu hv
      exact ⟨e,e,e,e⟩
def stockLines : List Line := (ChanLab.Fin.Xidx.P .a).zipWith (fun p q => (p-q,q)) (ChanLab.Fin.Xidx.Q .a)
theorem inputsAgree (w : ℚ) : tapeOf stockLines w = tape w := by
  simp only [tapeOf,stockLines,tape,ChanLab.Fin.Xidx.mix,List.map_zipWith]
  congr 1
  funext p q
  change (p-q)*w+q = w*p+(1-w)*q
  ring

/-- Genuine #2784 fixed-price basket, not an abstract decision tree. -/
theorem officialOnCell {l r u v : ℚ}
    (hc : ∀ x ∈ stockLines, ∀ y ∈ stockLines, clears l r x y)
    (hu : l < u ∧ u < r) (hv : l < v ∧ v < r) : official u = official v := by
  have h := cellOutput hc hu hv
  simpa only [inputsAgree,officialEntry,official] using h
#print axioms officialOnCell
#print axioms cellOutput
end WeightCells
