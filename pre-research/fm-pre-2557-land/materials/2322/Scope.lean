import Chan.Defs.Dynamics.Divergence
import Mathlib.Tactic
namespace Audit2322
open Chan.Defs Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry
private theorem start_lt_stop (z : Center ℚ) : z.start < z.stop := by
  simp [Center.stop,Center.cover]
theorem last_scope_is_singleton (d : Decomposition ℚ) (s n : Nat) (z : Center ℚ)
    (hz : (sameScope d s n).getLast? = some z) : sameScope d z.start n = [z] := by
  unfold sameScope at hz ⊢
  split at hz
  · simp at hz
  rename_i hno
  let zs := d.ledger.centers.filter (fun v => decide (s ≤ v.start))
  change zs.getLast? = some z at hz
  obtain ⟨pre,hpre⟩ := List.getLast?_eq_some_iff.mp hz
  have zin : z ∈ zs := hpre ▸ List.mem_append_right _ List.mem_cons_self
  have hsz : s ≤ z.start := of_decide_eq_true (List.mem_filter.mp zin).2
  have no' : d.marks.any (fun j => z.start < j && d.steps[j-1]?.any (fun seg => seg.source.last+1 < n)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨j,hj,ha⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ha
    obtain ⟨hlt,hseg⟩ := ha
    apply hno
    apply List.any_eq_true.mpr
    exact ⟨j,hj,by simp [lt_of_le_of_lt hsz hlt,hseg]⟩
  rw [no']
  simp only [Bool.false_eq_true,ite_false]
  have eq : d.ledger.centers.filter (fun v => decide (z.start ≤ v.start)) =
      zs.filter (fun v => decide (z.start ≤ v.start)) := by
    dsimp [zs]
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases h : z.start ≤ x.start
    · simp [h,le_trans hsz h]
    · simp [h]
  rw [eq,hpre,List.filter_append]
  have ordered := d.ledger.chronological.filter (fun v => decide (s ≤ v.start))
  change zs.Pairwise _ at ordered
  rw [hpre,List.pairwise_append] at ordered
  have gone : pre.filter (fun v => decide (z.start ≤ v.start)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    have hs := ordered.2.2 a ha z List.mem_cons_self
    simp [not_le.mpr (lt_of_lt_of_le (start_lt_stop a) hs)]
  simp [gone]
#print axioms last_scope_is_singleton
end Audit2322
