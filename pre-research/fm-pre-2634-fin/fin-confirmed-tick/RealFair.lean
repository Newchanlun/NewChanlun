module
public import Pricing
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
namespace NewClockTree
@[expose] public section
noncomputable section

def realBook (D : ℚ) (c s a b : ℝ) (t : Time) (w : Leaf) :=
  c+s*(stock D t w : ℝ)+a*(call D 17 t w : ℝ)+b*(call D 18 t w : ℝ)

def RealFinanced (D : ℚ) (W : Time → Leaf → ℝ) := ∀ i : Pre, ∀ w : Leaf,
  ∃ c s a b : ℝ, W i.castSucc w=realBook D c s a b i.castSucc w ∧
    ∀ v : Leaf, node i.castSucc v=node i.castSucc w → W i.succ v=realBook D c s a b i.succ v

theorem noArbitrageReal {D W} (h : RealFinanced D W) (init : ∀ w, W 0 w=0)
    (noLoss : ∀ w, 0 ≤ W 18 w) : ∀ w, W 18 w=0 := by
  have fair (i : Pre) (w : Leaf) : W i.castSucc w=(W i.succ w+W i.succ (other i w))/2 := by
    obtain ⟨c,s,a,b,now,nxt⟩ := h i w
    rw [now,nxt w rfl,nxt _ (other_current i w)]
    unfold realBook call; rw [fairStock D i w,fairPrice (claim D 17) i w,fairPrice (claim D 18) i w]
    push_cast; ring
  have allNN (t : Time) : ∀ w, 0 ≤ W t w := by
    induction t using Fin.reverseInduction with
    | last => exact noLoss
    | cast i ih => intro w; rw [fair i w]; exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)
  have stays (t : Time) (w : Leaf) : W t w = 0 := by
    induction t using Fin.induction with
    | zero => exact init w
    | succ i ih =>
      have e:=fair i w; have lhs:=allNN i.succ w; have rhs:=allNN i.succ (other i w)
      linarith
  exact stays 18
end
end
end NewClockTree
