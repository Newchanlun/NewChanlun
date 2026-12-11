import Bounds
namespace Policies
open TO43 Chan.Defs Chan.Defs.Order Chan.Defs.Level Chan.Defs.Signal
/-- 第49课专项所读的两个枢均是本前缀已认证的实际窗口；不是“两枢早晚”的布尔输入。 -/
theorem named_old_and_new (e : Entry) (d : Decomposition Int) (i j : Nat)
    (yes : (read e d).next = some (i,j)) :
    ∃ z u : Center Int, z ∈ d.ledger.centers ∧ u ∈ d.ledger.centers ∧
      X46.key z = e.sig.key ∧ e.sig.key.b ≤ u.start ∧ u.start = i ∧ u.stop = j ∧
      Center.window? d.steps i j = some u := by
  change (if (d.ledger.centers.find? _).isSome then
    (d.ledger.centers.find? _).map (fun z => (z.start,z.stop)) else none) = some (i,j) at yes
  cases ho : d.ledger.centers.find? (fun z => X46.key z == e.sig.key) with
  | none => simp [ho] at yes
  | some z =>
    cases hn : d.ledger.centers.find? (fun u => e.sig.key.b ≤ u.start) with
    | none => simp [ho,hn] at yes
    | some u =>
      have h : u.start = i ∧ u.stop = j := by simpa [ho,hn] using yes
      obtain ⟨rfl,rfl⟩ := h
      have y := List.find?_some ho
      have hz : X46.key z = e.sig.key := beq_iff_eq.mp y
      have yn := List.find?_some hn
      have hu : e.sig.key.b ≤ u.start := of_decide_eq_true yn
      exact ⟨z,u,List.mem_of_find?_eq_some ho,List.mem_of_find?_eq_some hn,hz,hu,rfl,rfl,
        Chan.Exec.ledgerWindow d u (List.mem_of_find?_eq_some hn)⟩
end Policies
