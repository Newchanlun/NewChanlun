import WholeRoute
namespace R2.Whole
def latest (E : Nat→Nat→Bool) : Nat → Nat
| 0=>0
| n+1=> if (solve E (n+1)).isSome then n+1 else latest E n

theorem latest_exact (E n) : latest E n≤n ∧ (∃ ps,Route E (latest E n) 0 ps) ∧
    ∀ t≤n, (∃ ps,Route E t 0 ps) → t≤latest E n := by
  induction n with
  | zero=> exact ⟨by rfl,⟨[],.done⟩,fun _ h _=>h⟩
  | succ n ih=>
    change (if _ then _ else _) ≤ _ ∧ _
    by_cases h : (solve E (n+1)).isSome=true
    · simp only [latest,h,ite_true]
      exact ⟨by rfl,(solve_iff E _).1 h,fun _ t _=>t⟩
    · simp only [latest,h,Bool.false_eq_true,ite_false]
      refine ⟨by omega,ih.2.1,?_⟩
      intro t le p;by_cases e : t=n+1
      · subst t;exact False.elim (h ((solve_iff E _).2 p))
      · exact ih.2.2 _ (by omega) p

/-- 当旧边仍可用时，最后可铺端点不倒退；不把内部的最优切点当成未来承诺。 -/
theorem Route.mono {E F n i ps} (p : Route E n i ps)
    (keep : ∀ a b, a<b → b≤n → E a b=true → F a b=true) : Route F n i ps := by
  induction p with
  | done=>exact .done
  | step lt e p ih=>exact .step lt (keep _ _ lt p.le e) ih

theorem latest_mono {E F m n} (le : m≤n)
    (keep : ∀ a b, a<b→b≤m→E a b=true→F a b=true) : latest E m≤latest F n := by
  obtain ⟨bound,⟨ps,path⟩,_⟩:=latest_exact E m
  exact (latest_exact F n).2.2 _ (Nat.le_trans bound le) ⟨ps,path.mono fun a b lt hb=>keep a b lt (Nat.le_trans hb bound)⟩
#print axioms latest_exact
#print axioms latest_mono
end R2.Whole
