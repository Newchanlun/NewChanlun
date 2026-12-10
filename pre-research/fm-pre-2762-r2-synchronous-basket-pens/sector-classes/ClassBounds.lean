import Mathlib.Tactic
namespace R2.Sector
/-- 指定 n 个整数类别都在闭区间 [lo,hi]；能取得的总和没有空档。 -/
theorem totals (n lo hi S : ℕ) (hl : lo ≤ hi) :
    (∃ a : List ℕ, a.length = n ∧ a.sum = S ∧ ∀ c ∈ a, lo ≤ c ∧ c ≤ hi) ↔
    n*lo ≤ S ∧ S ≤ n*hi := by
  induction n generalizing S with
  | zero => simp; omega
  | succ n ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    constructor
    · rintro ⟨a,hn,hs,ha⟩
      cases a with
      | nil => simp at hn
      | cons c a =>
        simp only [List.length_cons, Nat.add_right_cancel_iff, List.sum_cons] at hn hs
        have hc := ha c (by simp)
        have h := (ih a.sum).mp ⟨a, hn, rfl, fun x hx => ha x (by simp [hx])⟩
        omega
    · rintro ⟨h₁,h₂⟩
      let s := min (n*hi) (S-lo)
      have hm := Nat.mul_le_mul_left n hl
      have hs : n*lo ≤ s ∧ s ≤ n*hi := by dsimp [s]; omega
      obtain ⟨a,hn,ha,Hall⟩ := (ih s).mpr hs
      have hc : lo ≤ S-s ∧ S-s ≤ hi := by dsimp [s]; omega
      refine ⟨(S-s)::a, by simp [hn], ?_, ?_⟩
      · simp only [List.sum_cons,ha]; dsimp [s]; omega
      · intro x hx; rcases List.mem_cons.mp hx with rfl|h; exact hc; exact Hall _ h
/-- w 只未达 t，h 只至少 t；合计类别分数 S 的可行域，含端点且每一整数值均达。 -/
theorem exactCounts (w h t S : ℕ) (ht : 2 ≤ t) (ht' : t ≤ 9) :
    (∃ low high : List ℕ, low.length = w ∧ high.length = h ∧ low.sum + high.sum = S ∧
       (∀ c ∈ low, 1 ≤ c ∧ c ≤ t-1) ∧ (∀ c ∈ high, t ≤ c ∧ c ≤ 9)) ↔
    w + h*t ≤ S ∧ S ≤ w*(t-1) + h*9 := by
  constructor
  · rintro ⟨a,b,ha,hb,hs,hA,hB⟩
    have u := (totals w 1 (t-1) a.sum (by omega)).mp ⟨a,ha,rfl,hA⟩
    have v := (totals h t 9 b.sum ht').mp ⟨b,hb,rfl,hB⟩
    simp only [Nat.mul_one] at u
    omega
  · rintro ⟨hlo,hhi⟩
    let z := min (w*(t-1)) (S-h*t)
    have hw : w ≤ w*(t-1) := by simpa using Nat.mul_le_mul_left w (show 1 ≤ t-1 by omega)
    have hh : h*t ≤ h*9 := Nat.mul_le_mul_left _ ht'
    have hu : w*1 ≤ z ∧ z ≤ w*(t-1) := by simp only [Nat.mul_one]; dsimp [z]; omega
    have hv : h*t ≤ S-z ∧ S-z ≤ h*9 := by dsimp [z]; omega
    obtain ⟨a,ha,hA,ca⟩ := (totals w 1 (t-1) z (by omega)).mpr hu
    obtain ⟨b,hb,hB,cb⟩ := (totals h t 9 (S-z) ht').mpr hv
    exact ⟨a,b,ha,hb, by rw [hA,hB]; dsimp [z]; omega, ca, cb⟩

example : ([5,5,5,5] : List ℕ).sum = ([1,1,9,9] : List ℕ).sum ∧
    ([5,5,5,5] : List ℕ).countP (7 ≤ ·) = 0 ∧
    ([1,1,9,9] : List ℕ).countP (7 ≤ ·) = 2 := by decide
/-- 每只股票恰被编入一个子板块；直接合并 (只数, 类别总和)，不平均各子板块均值。 -/
def tally (xs : List ℕ) : ℕ × ℕ := (xs.length, xs.sum)
theorem nested (groups : List (List ℕ)) :
    tally groups.flatten =
      ((groups.map List.length).sum, (groups.map List.sum).sum) := by
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    change (gs.flatten.length, gs.flatten.sum) = _ at ih
    simp only [tally, List.flatten_cons, List.length_append, List.sum_append,
      List.map_cons, List.sum_cons]
    rcases Prod.mk.inj ih with ⟨h₁,h₂⟩; rw [h₁,h₂]
theorem fourBounds (h : ℕ) (hh : h ≤ 4) :
  (∃ low high : List ℕ, low.length = 4-h ∧ high.length = h ∧ low.sum + high.sum = 20 ∧
       (∀ c ∈ low, 1 ≤ c ∧ c ≤ 7-1) ∧ (∀ c ∈ high, 7 ≤ c ∧ c ≤ 9)) ↔ h ≤ 2 := by
  rw [exactCounts _ _ _ _ (by decide) (by decide)]; omega
#print axioms nested
#print axioms fourBounds
#print axioms totals
#print axioms exactCounts
end R2.Sector
