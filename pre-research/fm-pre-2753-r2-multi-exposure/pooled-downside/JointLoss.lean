import ChanLab.Proved.Signal.AmericanCRR
import Mathlib.Tactic
open scoped BigOperators
open ChanLab.Signal.AmericanCRR
namespace R2.JointLoss
variable {J Ω : Type*}
/-- 正数表示损失。inCost 是每重实际买款加买费；net 是同一情景下该重全部净退出所得。 -/
def loss (js : Finset J) (inCost : J → ℚ) (net : J → Ω → ℚ) (w : Ω) : ℚ :=
  (∑ j ∈ js, inCost j) - ∑ j ∈ js, net j w

theorem lossBound (js : Finset J) (a : J → ℚ) (r : J → Ω → ℚ) (w : Ω)
    (nonneg : ∀ j∈js, 0 ≤ r j w) : loss js a r w ≤ ∑ j ∈ js, a j := by
  unfold loss; exact sub_le_self _ (Finset.sum_nonneg nonneg)

theorem exactAt (js : Finset J) (a : J → ℚ) (r : J → Ω → ℚ) (w : Ω)
    (nonneg : ∀ j ∈ js, 0 ≤ r j w) :
    loss js a r w = (∑ j ∈ js, a j) ↔ ∀ j ∈ js, r j w = 0 := by
  unfold loss
  rw [sub_eq_self, Finset.sum_eq_zero_iff_of_nonneg nonneg]

theorem attainable (js : Finset J) (a : J → ℚ) (r : J → Ω → ℚ)
    (nonneg : ∀ w j, j ∈ js → 0 ≤ r j w) :
    (∃ w, loss js a r w = ∑ j ∈ js, a j) ↔ ∃ w, ∀ j ∈ js, r j w = 0 := by
  exact exists_congr fun w => exactAt js a r w (nonneg w)

def receipt (u K : J → ℚ) (spot : Ω → ℚ) (j : J) (w : Ω) : ℚ :=
  u j * callIntrinsic (K j) (spot w)
theorem receiptZero (u K : J → ℚ) (spot : Ω → ℚ) (j : J) (w : Ω) (hu : 0 < u j) :
  receipt u K spot j w = 0 ↔ spot w ≤ K j := by
  simp [receipt, callIntrinsic, ne_of_gt hu]
/-- 同标的、同一终止价、无单独退出费用且正单位数：最小行权价那腿归零就够。 -/
theorem callsSynchronized [DecidableEq J] (js : Finset J) (hn : js.Nonempty)
    (u K a : J → ℚ) (spot : Ω → ℚ) (hu : ∀ j ∈ js, 0 < u j) :
    (∃ w, loss js a (receipt u K spot) w = ∑ j ∈ js, a j) ↔
      ∀ j ∈ js, ∃ w, receipt u K spot j w = 0 := by
  rw [attainable js a (receipt u K spot) (fun w j hj => mul_nonneg (hu j hj).le (le_max_right _ _))]
  constructor
  · rintro ⟨w,hw⟩ j hj; exact ⟨w,hw j hj⟩
  · intro each
    obtain ⟨j,hj,hmin⟩ := js.exists_min_image K hn
    obtain ⟨w,hw⟩ := each j hj
    have hp := (receiptZero u K spot j w (hu j hj)).mp hw
    exact ⟨w,fun i hi => (receiptZero u K spot i w (hu i hi)).mpr (hp.trans (hmin _ hi))⟩
/-- 两个到期时点共用同一条行情，两个可行情景分别取 (9,13) 和 (13,9)。 -/
def later (j w : Bool) : ℚ := callIntrinsic 10 (if j = w then 9 else 13)
theorem twoExpiries :
    (∀ j : Bool, ∃ w, later j w = 0) ∧
    (∀ w : Bool, loss Finset.univ (fun _ => 2) later w = 1) := by
  constructor
  · intro j; exact ⟨j,by simp [later,callIntrinsic]; norm_num⟩
  · intro w; cases w <;> decide +kernel
/-- S=K+q，q 为严格正有理数。上界为 2，但没有情景恰亏 2。 -/
theorem sharpButNotMaximum :
    (∀ q : ℚ, 0 < q → 2-callIntrinsic 10 (10+q) < 2) ∧
    ∀ ε : ℚ, 0 < ε → ∃ q : ℚ, 0 < q ∧ 2-ε < 2-callIntrinsic 10 (10+q) := by
  constructor
  · intro q hq; simp [callIntrinsic, max_eq_left hq.le]; linarith
  · intro e he; refine ⟨e/2,by positivity,?_⟩
    have h : 0 ≤ e/2 := by positivity
    simp [callIntrinsic,max_eq_left h]; linarith
#print axioms lossBound
#print axioms attainable
#print axioms callsSynchronized
#print axioms twoExpiries
#print axioms sharpButNotMaximum
end R2.JointLoss
