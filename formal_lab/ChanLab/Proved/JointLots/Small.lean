module

public import ChanLab.Proved.JointLots.Tariff

/-! 当四股需求为零，用四个方向在二股手与三股手之间选出可放的一手。 -/

@[expose] public section

namespace ChanLab.JointLots.Ten

open Face

/-- 没有四股手时，十个方向只需查四个。 -/
def Small (ss : List Nat) (b c : Nat) : Prop :=
  c ≤ budget ss f011 ∧ b+c ≤ budget ss f112 ∧
  b+2*c ≤ budget ss f122 ∧ 2*b+3*c ≤ budget ss f234

theorem only_three {ss c} (hc : c ≤ budget ss f011) : Pass ss 0 c 0 := by
  induction ss generalizing c with
  | nil =>
    simp [budget] at hc
    intro i
    simp [hc,bill]
  | cons s ss ih =>
    rw [more, rate] at hc
    let n := min c (s/3)
    have tail : c-n ≤ budget ss f011 := by unfold n; omega
    intro i
    have step : bill 0 n 0 i ≤ rate s i := upper (by unfold n; omega) i
    have h := Nat.add_le_add step (ih tail i)
    rw [← bill_add, show n + (c-n) = c by unfold n; omega] at h
    rw [more]
    exact h

theorem small_iff (ss : List Nat) (b c : Nat) : Pass ss b c 0 ↔ Small ss b c := by
  constructor
  · intro h
    exact ⟨by simpa [bill,weight] using h f011,by simpa [bill,weight] using h f112,
           by simpa [bill,weight] using h f122,by simpa [bill,weight] using h f234⟩
  rintro ⟨a,u,v,w⟩
  have first := only_three a
  have extra : budget ss f122 ≤ budget ss f123 ∧
      budget ss f011 + budget ss f122 ≤ budget ss f134 := by
    clear a u v w first
    induction ss with
    | nil => simp [budget]
    | cons s ss ih =>
      simp only [more,rate]
      split_ifs <;> omega
  intro i
  cases i
  · simp [bill,weight]
  · simpa [bill,weight] using first f011
  · simpa [bill,weight] using first f012
  · simpa [bill,weight] using first f023
  · simpa [bill,weight] using first f034
  all_goals simp [bill,weight]; omega

private theorem triangle (ss : List Nat) :
    budget ss f122 ≤ budget ss f112 + budget ss f011 ∧
    budget ss f234 ≤ budget ss f112 + budget ss f122 ∧
    2*budget ss f122 ≤ budget ss f234 + budget ss f011 := by
  induction ss with
  | nil => simp [budget]
  | cons s ss ih =>
    simp only [more,rate]
    split_ifs <;> omega

/-- 两种小手都需要时，任点一拍能放其中一种。 -/
theorem place_small {s b c : Nat} {ss : List Nat} (hs : 3 ≤ s)
    (h : Pass (s::ss) (b+1) (c+1) 0) :
    Pass ((s-3)::ss) (b+1) c 0 ∨ Pass ((s-2)::ss) b (c+1) 0 := by
  rw [small_iff] at h
  rw [small_iff,small_iff]
  have tri := triangle ss
  simp only [Small,more,rate] at h ⊢
  split_ifs at * <;> omega

theorem place_three {s c : Nat} {ss : List Nat} (hs : 3 ≤ s)
    (h : Pass (s::ss) 0 (c+1) 0) : Pass ((s-3)::ss) 0 c 0 := by
  have bound := ((small_iff _ _ _).mp h).1
  apply only_three
  simp only [more,rate] at bound ⊢
  omega

end ChanLab.JointLots.Ten
