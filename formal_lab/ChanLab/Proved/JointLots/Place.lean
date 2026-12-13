module

public import ChanLab.Proved.JointLots.Tariff

/-! 三股手和四股手都还有需求。若两种放法各被一个方向拒绝，按表中系数相加并改写方向。
需求总分不变，其他拍的上界不增加，指定拍的降幅足以排除两种放法同时被拒绝。 -/

@[expose] public section

namespace ChanLab.JointLots.Ten

open Face

/-- (p,L) 把 p 份 i 加一份 j 改写成 L。未列出者不会同时造成损失。 -/
private def rewritePair : Face → Face → Nat × List Face
  | f001, f011 => (1, [f012])
  | f001, f023 => (1, [f012,f012])
  | f001, f034 => (2, [f012,f012,f012])
  | f001, f122 => (1, [f123])
  | f001, f134 => (1, [f012,f123])
  | f001, f234 => (1, [f112,f123])
  | f012, f011 => (1, [f023])
  | f012, f034 => (1, [f023,f023])
  | f012, f122 => (1, [f134])
  | f012, f134 => (1, [f023,f123])
  | f012, f234 => (1, [f123,f123])
  | f023, f011 => (1, [f034])
  | f023, f122 => (1, [f011,f134])
  | f023, f234 => (1, [f123,f134])
  | f034, f122 => (1, [f011,f011,f134])
  | f034, f234 => (1, [f134,f134])
  | f112, f011 => (1, [f123])
  | f112, f023 => (1, [f012,f123])
  | f112, f034 => (2, [f012,f123,f123])
  | f112, f122 => (1, [f234])
  | f112, f134 => (1, [f123,f123])
  | f123, f011 => (1, [f134])
  | f123, f122 => (1, [f011,f234])
  | f134, f122 => (1, [f011,f011,f234])
  | i, j => (1, [i,j])

private def p (i j : Face) := (rewritePair i j).1
private def tally (i j : Face) (x : Face → Nat) := ((rewritePair i j).2.map x).sum

private theorem plus (i j : Face) (x y : Face → Nat) :
    tally i j (fun k => x k + y k) = tally i j x + tally i j y := by
  unfold tally
  induction (rewritePair i j).2 with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem mono (i j : Face) {x y : Face → Nat} (le : ∀ k, x k ≤ y k) :
    tally i j x ≤ tally i j y := by
  unfold tally
  induction (rewritePair i j).2 with
  | nil => exact Nat.le_refl _
  | cons k l ih => simp only [List.map_cons,List.sum_cons]; exact Nat.add_le_add (le k) ih

private theorem same (i j : Face) (b c d : Nat) :
    tally i j (bill b c d) = p i j * bill b c d i + bill b c d j := by
  cases i <;> cases j <;> simp [tally, p, rewritePair, bill, weight] <;> omega

private abbrev Cheap (i j : Face) (s : Nat) :=
  tally i j (rate s) ≤ p i j * rate s i + rate s j

/-- 双拒时两边至少各多用一分。 -/
private abbrev Gap (i j : Face) (s : Nat) :=
  rate (s-3) i + bill 0 1 0 i < rate s i →
  rate (s-4) j + bill 0 0 1 j < rate s j →
  tally i j (rate s) <
    p i j * (rate (s-3) i + bill 0 1 0 i + 1) + (rate (s-4) j + bill 0 0 1 j + 1)

/-- 对所有方向对，检查其他拍容量 0…17 以及指定拍容量 4…21。再由 12 股周期延拓。 -/
private theorem residues (i j : Face) :
    ∀ r : Fin 18, Cheap i j r.val ∧ Gap i j (r.val+4) := by
  cases i <;> cases j <;> decide +kernel

private theorem tally_step (i j : Face) (s : Nat) (hs : 6 ≤ s) :
    tally i j (rate (s+12)) = tally i j (rate s) + tally i j (rate 12) := by
  rw [funext (period hs)]
  exact plus i j _ _

private theorem cheap (i j : Face) (s : Nat) : Cheap i j s := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases hs : s < 18
    · exact (residues i j ⟨s,hs⟩).1
    obtain ⟨t,ht,rfl⟩ : ∃ t : Nat, 6 ≤ t ∧ s = t+12 := ⟨s-12,by omega,by omega⟩
    have ht' := ih t (by omega)
    have h12 : Cheap i j 12 := (residues i j ⟨12,by decide⟩).1
    unfold Cheap at *
    rw [tally_step i j t ht, period ht i, period ht j, Nat.mul_add]
    omega

private theorem gap (i j : Face) (s : Nat) (hs : 4 ≤ s) : Gap i j s := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases short : s < 22
    · obtain ⟨r,hr,rfl⟩ : ∃ r : Nat, r < 18 ∧ s = r+4 := ⟨s-4,by omega,by omega⟩
      exact (residues i j ⟨r,hr⟩).2
    obtain ⟨t,ht,rfl⟩ : ∃ t : Nat, 10 ≤ t ∧ s = t+12 := ⟨s-12,by omega,by omega⟩
    have prev := ih t (by omega) (by omega)
    have h12 := cheap i j 12
    unfold Cheap at h12
    unfold Gap at prev ⊢
    have h6 : 6 ≤ t := by omega
    rw [show t+12-3 = t-3+12 by omega, show t+12-4 = t-4+12 by omega,
        tally_step i j t h6, period h6 i, period h6 j,
        period (s:=t-3) (by omega) i, period (s:=t-4) (by omega) j]
    intro a b
    have h := prev (by omega) (by omega)
    rw [show rate (t-3) i + rate 12 i + bill 0 1 0 i + 1 =
             rate (t-3) i + bill 0 1 0 i + 1 + rate 12 i by omega, Nat.mul_add]
    omega

private theorem rebate (i j : Face) (ss : List Nat) :
    tally i j (budget ss) ≤ p i j * budget ss i + budget ss j := by
  induction ss with
  | nil =>
    unfold tally
    induction (rewritePair i j).2 <;> simp_all [budget]
  | cons s ss ih =>
    have h := cheap i j s
    unfold Cheap at h
    rw [more s ss i, more s ss j, funext (more s ss), plus, Nat.mul_add]
    omega

/-- 点中任一至少三股的拍。若放一手 3 会破坏余题，放一手 4 就能保住它。 -/
theorem place {s b c d : Nat} {ss : List Nat} (hs : 3 ≤ s)
    (h : Pass (s::ss) b (c+1) (d+1)) :
    Pass ((s-3)::ss) b c (d+1) ∨
    4 ≤ s ∧ Pass ((s-4)::ss) b (c+1) d := by
  by_cases ok : Pass ((s-3)::ss) b c (d+1)
  · exact .inl ok
  obtain ⟨i,hi⟩ := not_forall.mp ok
  have ui := h i
  rw [more] at hi ui
  have m : rate (s-3) i + bill 0 1 0 i + 1 + budget ss i ≤ bill b (c+1) (d+1) i := by
    have e := bill_add b c (d+1) 0 1 0 i
    simp only [Nat.add_zero] at e
    omega
  have loss : rate (s-3) i + bill 0 1 0 i < rate s i := by omega
  have hs' : 4 ≤ s := by
    by_contra small
    have eq : rate 3 i = bill 0 1 0 i := by cases i <;> decide
    rw [show s = 3 by omega] at loss
    omega
  refine .inr ⟨hs', ?_⟩
  intro j
  by_contra fail
  have uj := h j
  rw [more] at fail uj
  have n : rate (s-4) j + bill 0 0 1 j + 1 + budget ss j ≤ bill b (c+1) (d+1) j := by
    have e := bill_add b (c+1) d 0 0 1 j
    simp only [Nat.add_zero] at e
    omega
  have cut := gap i j s hs' loss (by omega)
  have total := mono i j h
  rw [same, funext (more s ss), plus] at total
  have rest := rebate i j ss
  have weighted := Nat.mul_le_mul_left (p i j) m
  rw [Nat.mul_add] at weighted
  omega

end ChanLab.JointLots.Ten
