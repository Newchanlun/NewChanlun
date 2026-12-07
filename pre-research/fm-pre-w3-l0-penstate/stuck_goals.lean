import Chan.Defs.Base.Pen
import Chan.Proofs.PenStateMachine

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order

variable {P : Type _} [LinearOrder P]

theorem probe_up_extending_not_down_forming (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P) (hfree : IsInclusionFree (bars ++ [b]))
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.down, .forming⟩ := by
  intro heq
  subst heq
  cases hf : (penPivots r bars tie).getLast? with
  | none =>
    simp [penOnlineState, hf] at hs
  | some f =>
    cases hg : (penPivots r (bars ++ [b]) tie).getLast? with
    | none =>
      simp [penOnlineState, hg] at ht
    | some g =>
      by_cases hsame : f.center = g.center
      · sorry
      · by_cases hnew : g.center + 1 = bars.length
        · sorry
        · trace_state
          sorry

theorem probe_up_forming (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P) (hfree : IsInclusionFree (bars ++ [b]))
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .forming⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.down, .forming⟩ := by
  intro heq
  subst heq
  cases hf : (penPivots r bars tie).getLast? with
  | none =>
    simp [penOnlineState, hf] at hs
  | some f =>
    cases hg : (penPivots r (bars ++ [b]) tie).getLast? with
    | none =>
      simp [penOnlineState, hg] at ht
    | some g =>
      by_cases hsame : f.center = g.center
      · sorry
      · by_cases hnew : g.center + 1 = bars.length
        · sorry
        · trace_state
          sorry
