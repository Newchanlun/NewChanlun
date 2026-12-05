import ChanExplore.B17Models

namespace ChanExplore.B17
open Chan.Defs.Dynamics Chan.Defs.Limits

/-- 后缀从时刻九开始，不把离开当刻算成回拉。 -/
def future (low : ℚ) (n : ℕ) := prefixOf (fun i => price low (9+i)) n

theorem event_data :
    (stage []).steps.length = 7 ∧ (stage []).marks = [0,3] ∧
    (stage []).ledger.completed.length = 1 ∧ (stage []).ledger.centers = [oldZ,newZ] ∧
    newZ.core.lo = 3 ∧ newZ.core.hi = 5 ∧
    evalForce spec obs .up .earlier = some 6 ∧ evalForce spec obs .up .later = some 5 ∧
    jumping.residual 8 = 1 ∧ noPull.residual 8 = 1 ∧ noBudget.residual 8 = 15 ∧
    future 1 1 = [1] := by decide +kernel

theorem touch_variants_fail :
    let s := jumping
    (¬ (Live s → Inertia s → Exhaust s → Pull s → Now s signal → Registered s → Touch s)) ∧
    (¬ (Inertia s → Exhaust s → Pull s → Now s signal → Registered s → Touch s)) ∧
    (¬ (Live s → Exhaust s → Pull s → Now s signal → Registered s → Touch s)) ∧
    (¬ (Live s → Inertia s → Exhaust s → Pull s → Registered s → Touch s)) ∧
    (¬ (Live s → Inertia s → Exhaust s → Pull s → Now s signal → Touch s)) ∧
    (¬ (Exhaust s → Pull s → Touch s)) := by
  obtain ⟨l,i,e,p,q,z,_,miss⟩ := full_jump
  exact ⟨fun h => miss (h l i e p q z), fun h => miss (h i e p q z),
    fun h => miss (h l e p q z), fun h => miss (h l i e p z),
    fun h => miss (h l i e p q), fun h => miss (h e p)⟩

theorem all_jump_suffixes_miss (n : ℕ) :
    DivTouchedCore rule analyse 0 3 obs (future 1 n) .up spec .strict = false := by
  have missed (p : ℚ) (hp : p ∈ future 1 n) : DivGeometry.touches newZ p = false := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    change decide ((3 : ℚ) ≤ price 1 (9+i.val) ∧ price 1 (9+i.val) ≤ 5) = false
    simp only [price,ite_eq_right (show ¬ 9+i.val ≤ 8 by omega)]
    split <;> decide
  have ha : (future 1 n).any (DivGeometry.touches newZ) = false :=
    List.any_eq_false.mpr (fun p hp => by simp [missed p hp])
  generalize h : future 1 n = tail at *
  unfold DivTouchedCore DivGeometry.confirmedBy
  rw [show analyse 0 obs = some eventFrame by rfl, show DivGeometry.bounds? obs spec.window.later = some (3,8) by decide +kernel]
  change (_ && (tail.any (DivGeometry.touches newZ) && tail.all _)) = false
  simp [ha]

theorem all_high_suffixes_miss (n : ℕ) :
    DivCrossedCore rule analyse 0 3 obs (future 6 n) .up spec .strict = false := by
  have missed (p : ℚ) (hp : p ∈ future 6 n) : (!Chan.Defs.Signal.ahead .up p newZ.core.hi) = false := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    change (!decide ((5 : ℚ) < price 6 (9+i.val))) = false
    simp only [price,ite_eq_right (show ¬ 9+i.val ≤ 8 by omega)]
    split <;> decide
  have ha : (future 6 n).any (fun p => !Chan.Defs.Signal.ahead .up p newZ.core.hi) = false :=
    List.any_eq_false.mpr (fun p hp => by simpa only [Bool.not_eq_true] using missed p hp)
  generalize h : future 6 n = tail at *
  unfold DivCrossedCore DivGeometry.confirmedBy
  rw [show analyse 0 obs = some eventFrame by rfl, show DivGeometry.bounds? obs spec.window.later = some (3,8) by decide +kernel]
  change (_ && (tail.any (fun p => !Chan.Defs.Signal.ahead .up p newZ.core.hi) && tail.all _)) = false
  simp [ha]

end ChanExplore.B17
