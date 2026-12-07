import Probe
namespace Audit2555.Bounds
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Research2555 Research2555.Structure
universe u
variable {P : Type u} [LinearOrder P] {r : BlockRule.{u}} {b : AltSeq P}
abbrev RowMin (t : LevelTower r .firstSegment b) := ∀ row, t.cuts[0]? = some row →
  ∀ k (hk : k+1 < row.length), row[k]'(by omega) + 3 ≤ row[k+1]'hk
theorem three (t : LevelTower r .firstSegment b) (cert) (d : Decomposition P)
    (h : Decomposition.ofTowerStage? t 1 cert = some d) (hm : RowMin t)
    {i : Nat} (hi : i < d.steps.length) : 3 ≤ b.items.length := by
  obtain ⟨row,hr,hi0,hi1,h0,h1,ht,_⟩ := tower_open_close_iff_odd t 0 cert d h hi
  have := hm row hr i hi1
  omega
theorem oscBounds (reader : DirReader P) (d : Decomposition P) (side : Dir) (cut : Nat)
    (h : oscillationPointWith reader d side cut = true) : 3 ≤ cut ∧ cut ≤ d.steps.length := by
  unfold oscillationPointWith at h
  have hphase := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).2
  unfold phaseAt at hphase
  split at hphase
  · contradiction
  rename_i hg
  have hcut : cut ≤ d.steps.length := by simpa using (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hg)).2
  cases hr : d.recent d.origin cut with
  | none => simp [hr] at h
  | some z =>
    unfold Decomposition.recent at hr
    obtain ⟨ys,hy⟩ := List.getLast?_eq_some_iff.mp hr
    have hz : z ∈ d.ledger.centers.filter (fun w => decide (d.origin ≤ w.start ∧ w.start+3 ≤ cut)) := by rw [hy]; simp
    have hz2 := (of_decide_eq_true (List.mem_filter.mp hz).2).2
    exact ⟨by omega,hcut⟩
theorem nine (t : LevelTower r .firstSegment b) (cert) (d : Decomposition P)
    (h : Decomposition.ofTowerStage? t 1 cert = some d) (hm : RowMin t)
    (reader : DirReader P) (side : Dir) (cut : Nat) (hs : oscillationPointWith reader d side cut = true) :
    9 ≤ b.items.length := by
  have hb := oscBounds reader d side cut hs
  obtain ⟨row,hr,_,hi3,_,h1,_,_⟩ := tower_open_close_iff_odd t 0 cert d h (by omega : 2 < d.steps.length)
  have ha := hm row hr 0 (by omega)
  have hc := hm row hr 1 (by omega)
  have he := hm row hr 2 hi3
  simp only [Nat.reduceAdd] at ha hc he h1
  omega
#print axioms three
#print axioms oscBounds
#print axioms nine
end Audit2555.Bounds
