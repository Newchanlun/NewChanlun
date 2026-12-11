import SepClock
namespace SepClock
open TO43 Policies Chan.Defs Chan.Defs.Signal
/-- 已审无条件在册许可没有触发的任何前缀，也绝不会漏掉一个几何合格窗。反向不成立。 -/
theorem needs_formed {e : Entry} {d : Decomposition Int} {o z : Center Int}
    (yes : pair? e d = some (o,z)) : (Policies.read e d).next.isSome = true := by
  obtain ⟨hold,key,_,hz,later,_,_⟩ := pair_source yes
  have bnd := congrArg X46.Key.b key
  change o.stop = e.sig.key.b at bnd
  have hz' : e.sig.key.b ≤ z.start := bnd ▸ later
  change (if (d.ledger.centers.find? (fun u => X46.key u == e.sig.key)).isSome then
    (d.ledger.centers.find? (fun u => e.sig.key.b ≤ u.start)).map (fun u => (u.start,u.stop))
    else none).isSome = true
  cases ho : d.ledger.centers.find? (fun u => X46.key u == e.sig.key) with
  | none =>
    have neg := List.find?_eq_none.mp ho o hold
    simp [key] at neg
  | some w =>
    cases hn : d.ledger.centers.find? (fun u => decide (e.sig.key.b ≤ u.start)) with
    | none =>
      have neg := List.find?_eq_none.mp hn z hz
      simp [hz'] at neg
    | some y => rfl
end SepClock
