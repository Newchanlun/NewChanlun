import Screen
open Chan.Defs.Limits R2.AllDepth
namespace Joint
theorem accrued (x : Tape) {q r k i : Nat} (le : q≤r) (h : Saved x q k i) : Saved x r k i := by
  unfold Saved at h ⊢
  rw [finiteBook] at h ⊢
  exact lt_of_lt_of_le h (runExt k (growing x le k)).1.length_le

theorem nextScreen (z : Bool) (s : Stock) : Eligible z 1105 s ↔ s=(if z then .a else .d) := by
  have high (n : Node) : Saved (tape z n) 1105 1 1 := accrued _ (q:=1104) (by decide)
    ((saved_iff z n (by decide) (by decide)).mpr (by decide))
  have low (n : Node) : Saved (tape z n) 1105 0 51 := accrued _ (q:=1104) (by decide)
    ((saved_iff z n (by decide) (by decide)).mpr (by decide))
  cases z <;> cases s <;> norm_num [Eligible,rises,ratio,compilePrice,sector,shift,spine,ticks.2.1] at high low ⊢ <;>
    simp_all
theorem nextPaths (z : Bool) : paths (history z 1105) = [if z then .a else .d] := by
  have h (s : Stock) := (eligible_obs z (by decide : 2≤1105) s).trans (nextScreen z s)
  cases z <;> simp_all [paths]

theorem levelsArrive (z : Bool) (n : Node) :
    (¬Saved (tape z n) 1103 1 1 ∧ Saved (tape z n) 1104 1 1) ∧
    (¬Saved (tape z n) 1103 0 51 ∧ Saved (tape z n) 1104 0 51) := by
  simp only [saved_iff z n (by decide : 1103≤1104) (by decide : 1<2),
    saved_iff z n (by decide : 1103≤1104) (by decide : 0<2),
    saved_iff z n (by decide : 1104≤1104) (by decide : 1<2),
    saved_iff z n (by decide : 1104≤1104) (by decide : 0<2)]
  decide +kernel
#print axioms nextPaths
#print axioms levelsArrive
end Joint
