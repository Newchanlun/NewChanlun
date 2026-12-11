module
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

namespace NewClockTree
@[expose] public section
abbrev Time := Fin 19
abbrev Leaf := Fin 19
abbrev Pre := Fin 18

/-- 首次离开主路径的拍号；18 表示一直走完。每个未吸收节点等概率二分。 -/
def weight (w : Leaf) : ℚ := (1/2:ℚ)^(min (w.val+1) 18)
def node (t : Time) (w : Leaf) : Nat := min t.val w.val
def other (i : Pre) (w : Leaf) : Leaf :=
  if w.val < i.val then w else if w = i.castSucc then 18 else i.castSucc
def tail (t : Time) (F : Leaf → ℚ) : ℚ :=
  ∑ w : Leaf, if t.val ≤ w.val then weight w * F w else 0
def amount (t : Time) := (1/2:ℚ)^t.val
def price (F : Leaf → ℚ) (t : Time) (w : Leaf) : ℚ :=
  if w.val < t.val then F w else tail t F / amount t

theorem fullMass : (∀ w, 0 < weight w) ∧ (∑ w : Leaf, weight w) = 1 := by decide +kernel
theorem tailMass (t : Time) : tail t (fun _ => 1) = amount t := by
  revert t; decide +kernel

def weighted (t : Time) (w : Leaf) (F : Leaf → ℚ) : ℚ :=
  ∑ v : Leaf, if node t v = node t w then weight v * F v else 0

theorem price_is_cond (t : Time) (w : Leaf) (F : Leaf → ℚ) :
    price F t w = weighted t w F / weighted t w (fun _ => 1) := by
  by_cases e : w.val < t.val
  · have singleton (v : Leaf) : node t v = node t w ↔ v=w := by
      constructor
      · intro q; apply Fin.ext; change min t.val v.val = min t.val w.val at q; omega
      · rintro rfl; rfl
    simp [price,e,weighted,singleton,(fullMass.1 w).ne']
  · have live (v : Leaf) : node t v = node t w ↔ t.val ≤ v.val := by
      unfold node; omega
    have mass := tailMass t
    simp only [price,ite_eq_right e,weighted,live]
    change tail t F / amount t = tail t F / tail t (fun _ => 1)
    exact
      (congrArg (fun x => tail t F / x) mass.symm)

theorem tailSplit (i : Pre) (F : Leaf → ℚ) :
    tail i.castSucc F = weight i.castSucc * F i.castSucc + tail i.succ F := by
  have split (v : Leaf) :
      (if i.val ≤ v.val then weight v*F v else 0) =
        (if v=i.castSucc then weight v*F v else 0) +
        (if i.val+1 ≤ v.val then weight v*F v else 0) := by
    by_cases h : v=i.castSucc
    · subst v; simp
    · have ne : v.val ≠ i.val := fun q => h (Fin.ext q)
      simp [h,show i.val+1 ≤ v.val ↔ i.val ≤ v.val by omega]
  unfold tail
  change (∑ v : Leaf, if i.val ≤ v.val then _ else _) = _ + _
  simp_rw [split,Finset.sum_add_distrib]; simp

def Fair (X : Time → Leaf → ℚ) := ∀ i : Pre, ∀ w : Leaf,
  X i.castSucc w = (X i.succ w + X i.succ (other i w))/2

theorem fairPrice (F : Leaf → ℚ) : Fair (price F) := by
  intro i w
  have hs := tailSplit i F
  have wt : weight i.castSucc = amount i.castSucc/2 := by
    unfold weight amount; have hi:=i.isLt; simp [pow_succ]; ring
  have at1 : amount i.succ = amount i.castSucc/2 := by
    unfold amount; simp [pow_succ]; ring
  have nz : amount i.castSucc ≠ 0 := by unfold amount; positivity
  by_cases h : w.val < i.val
  · simp [price,other,h,show w.val ≤ i.val by omega]
  · by_cases e : w=i.castSucc
    · subst w
      simp [price,other,show ¬ (18 : Nat) ≤ i.val by omega,
        hs,wt,at1]; field_simp
    · have ne : w.val ≠ i.val := fun x => e (Fin.ext x)
      simp [price,other,h,e,show ¬w.val ≤ i.val by omega,hs,wt,at1]; field_simp; ring

/-- 输入的是正股，不是期权报价。最后一次二分的正股冲击大小由参数 D 控制。 -/
def width : ℚ := 3003/25
def stockGrid : List ℚ := [152,162,161,153,154,160,150,130,118,126,125,117,119,123,122006/1000,102002/1000,121,122]
def live (D : ℚ) (t : Nat) : ℚ := if t=18 then 122+D else stockGrid[t]!
def frozen (D : ℚ) (i : Nat) : ℚ := 2*live D i-live D (i+1)
def stock (D : ℚ) (t : Time) (w : Leaf) : ℚ :=
  if w.val < t.val then frozen D w.val else live D t.val

theorem fairStock (D : ℚ) : Fair (stock D) := by
  intro i w
  by_cases h : w.val < i.val
  · simp [stock,other,h,show w.val ≤ i.val by omega]
  · by_cases e : w=i.castSucc
    · subst w
      simp [stock,other,frozen,show ¬ (18 : Nat) ≤ i.val by omega]
    · have ne : w.val ≠ i.val := fun x => e (Fin.ext x)
      simp [stock,other,h,e,frozen,show ¬w.val ≤ i.val by omega]

def claim (D : ℚ) (m : Time) (w : Leaf) : ℚ := max (stock D m w-2) 0
def call (D : ℚ) (m : Time) := price (claim D m)
def history (D : ℚ) (t : Time) (w : Leaf) := List.ofFn (fun i : Fin (t.val+1) =>
  stock D ⟨i.val,by have := t.isLt; omega⟩ w)
def observe (D : ℚ) (t : Time) (w : Leaf) (F : Leaf → ℚ) :=
  ∑ v : Leaf, if history D t v = history D t w then weight v*F v else 0

end
end NewClockTree
