import Equiv
import Box
import Mathlib.Tactic.NormNum
namespace Multi
def near (a : ℚ) := 127/4<a ∧ a<129/4
def gap (t : ℚ) := t ≤ 127/4 ∨ t = 32 ∨ 129/4 ≤ t
def order3 (a b c d : ℚ) := (a≤32 ↔ c≤32) ∧ (32≤a ↔ 32≤c) ∧
  (b≤32 ↔ d≤32) ∧ (32≤b ↔ 32≤d) ∧ (a≤b ↔ c≤d) ∧ (b≤a ↔ d≤c)
theorem toFixed {a c t : ℚ} (ha : near a) (hc : near c) (g : gap t)
    (le : a≤32 ↔ c≤32) (ge : 32≤a ↔ 32≤c) : (a≤t ↔ c≤t) ∧ (t≤a ↔ t≤c) := by
  rcases ha with ⟨_,_⟩; rcases hc with ⟨_,_⟩
  rcases g with g|rfl|g
  · constructor <;> constructor <;> intro <;> linarith
  · exact ⟨le,ge⟩
  · constructor <;> constructor <;> intro <;> linarith

def fixedGap := ∀ i : Tick, i≠180 → i≠228 → gap (tape (1/2) i)
theorem boxWeak (G : fixedGap) {a b c d : ℚ} (ha : near a) (hb : near b) (hc : near c) (hd : near d)
    (hcells : order3 a b c d) : Weak (boxTape a b) (boxTape c d) := by
  rcases hcells with ⟨u,U,v,V,j,k⟩
  intro i l
  by_cases i1 : i=180 <;> by_cases i2 : i=228 <;> by_cases l1 : l=180 <;> by_cases l2 : l=228 <;>
    simp only [boxTape,quote, i1,i2,l1,l2,ite_true,ite_false]
  all_goals first | exact j | exact k | exact (toFixed ha hc (G _ l1 l2) u U).1 |
    exact (toFixed hb hd (G _ l1 l2) v V).1 | exact (toFixed ha hc (G _ i1 i2) u U).2 |
    exact (toFixed hb hd (G _ i1 i2) v V).2 | simp
theorem gridNear {x : ℚ} (hx : x ∈ grid) : near x := by
  simp only [grid,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> norm_num [near]

set_option linter.unusedTactic false in
theorem reps (a b : ℚ) : ∃ c ∈ grid, ∃ d ∈ grid, order3 a b c d := by
  rcases lt_trichotomy a 32 with A|A|A <;> rcases lt_trichotomy b 32 with B|B|B <;> rcases lt_trichotomy a b with C|C|C
  · refine ⟨(32+(-2:ℚ)/16),by decide +kernel,(32+(-1:ℚ)/16),by decide +kernel,?_⟩
    norm_num [order3]
    repeat' apply And.intro
    all_goals linarith
  · refine ⟨(32+(-2:ℚ)/16),by decide +kernel,(32+(-2:ℚ)/16),by decide +kernel,?_⟩
    norm_num [order3]
    repeat' apply And.intro
    all_goals linarith
  · refine ⟨(32+(-1:ℚ)/16),by decide +kernel,(32+(-2:ℚ)/16),by decide +kernel,?_⟩
    norm_num [order3]
    repeat' apply And.intro
    all_goals linarith
  · refine ⟨(32+(-2:ℚ)/16),by decide +kernel,(32+(0:ℚ)/16),by decide +kernel,?_⟩
    norm_num [order3]
    repeat' apply And.intro
    all_goals linarith
  · exfalso; linarith
  · exfalso; linarith
  · refine ⟨(32+(-2:ℚ)/16),by decide +kernel,(32+(1:ℚ)/16),by decide +kernel,?_⟩
    norm_num [order3]
    repeat' apply And.intro
    all_goals linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · refine ⟨(32+(0:ℚ)/16),by decide +kernel,(32+(-2:ℚ)/16),by decide +kernel,?_⟩
    norm_num [order3]
    repeat' apply And.intro
    all_goals linarith
  · exfalso; linarith
  · refine ⟨(32+(0:ℚ)/16),by decide +kernel,(32+(0:ℚ)/16),by decide +kernel,?_⟩
    norm_num [order3]
    repeat' apply And.intro
    all_goals linarith
  · exfalso; linarith
  · refine ⟨(32+(0:ℚ)/16),by decide +kernel,(32+(1:ℚ)/16),by decide +kernel,?_⟩
    norm_num [order3]
    repeat' apply And.intro
    all_goals linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · refine ⟨(32+(1:ℚ)/16),by decide +kernel,(32+(-2:ℚ)/16),by decide +kernel,?_⟩
    norm_num [order3]
    repeat' apply And.intro
    all_goals linarith
  · exfalso; linarith
  · exfalso; linarith
  · refine ⟨(32+(1:ℚ)/16),by decide +kernel,(32+(0:ℚ)/16),by decide +kernel,?_⟩
    norm_num [order3]
    repeat' apply And.intro
    all_goals linarith
  · refine ⟨(32+(1:ℚ)/16),by decide +kernel,(32+(2:ℚ)/16),by decide +kernel,?_⟩
    norm_num [order3]
    repeat' apply And.intro
    all_goals linarith
  · refine ⟨(32+(1:ℚ)/16),by decide +kernel,(32+(1:ℚ)/16),by decide +kernel,?_⟩
    norm_num [order3]
    repeat' apply And.intro
    all_goals linarith
  · refine ⟨(32+(2:ℚ)/16),by decide +kernel,(32+(1:ℚ)/16),by decide +kernel,?_⟩
    norm_num [order3]
    repeat' apply And.intro
    all_goals linarith
end Multi
