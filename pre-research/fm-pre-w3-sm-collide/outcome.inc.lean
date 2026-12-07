namespace Collision
open Chan.Defs Chan.Defs.Signal Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
universe u
variable {P : Type u} [LinearOrder P]

private theorem noEvents (d : Decomposition P) (s : Dir)
    (hz : F.Decomposition.inducedCenter? d = none) (xs : List Nat) :
    xs.findSome? (event d s) = none := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    simp [event, F.inducedThird, hz] at ih ⊢

private theorem scanBounds (d : Decomposition P) (s : Dir) (cut : Nat)
    (h : d.origin ≤ cut) :
    ((List.range (cut + 1 - d.origin)).findSome? (fun off => event d s (d.origin + off))) =
    (((List.range (cut - d.origin)).map (· + d.origin + 1)).findSome? (event d s)) := by
  have hc : cut + 1 - d.origin = (cut - d.origin) + 1 := by omega
  rw [hc, List.range_succ_eq_map]
  simp only [List.findSome?_cons, Nat.add_zero, eventOrigin, List.findSome?_map, Function.comp_def]
  simp [Nat.add_left_comm, Nat.add_assoc]

theorem outcomeEq (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (k : Nat) :
    (F.constructionOutcome? d j s k).map outF = N.constructionOutcome? d j s k := by
  unfold F.constructionOutcome? N.constructionOutcome?
  by_cases hf : firstPoint d j s d.origin = true
  · by_cases he : k < d.origin
    · simp [hf, he]
    · by_cases hl : d.steps.length < k
      · simp [hf, he, hl]
      · simp only [hf, he, hl, Bool.not_true, decide_false, Bool.or_false,
          Bool.false_eq_true, ite_false, scanF]
        change _ = (match F.Decomposition.inducedCenter? d with | none => _ | some _ => _)
        cases hz : F.Decomposition.inducedCenter? d with
        | none => simp [noEvents d s hz]
        | some z =>
          simp only [rawIf]
          rw [← scanBounds d s k (by omega)]
          apply congrArg (fun x : Option N.ConstructionOutcome => some (x.getD .forming))
          apply congrArg (fun f => (List.range (k + 1 - d.origin)).findSome? f)
          funext off
          exact (nEvent d s z hz (d.origin + off)).symm
  · simp [Bool.eq_false_iff.mpr hf]
end Collision

