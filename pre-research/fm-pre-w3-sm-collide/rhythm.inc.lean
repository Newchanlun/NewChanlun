namespace Collision
open Chan.Defs.Signal Chan.Defs.Alt Chan.Proofs.DirectionReadersDefs Chan.Proofs.DirectionReadersCoupling
universe u
variable {P : Type u} [LinearOrder P]
private theorem firstExclusive (d : Decomposition P) (j : StrengthJudge P) (o : Nat)
    (h : firstPoint d j .up o = true) : firstPoint d j .down o = false := by
  rw [← firstPointWith_main_eq] at h ⊢
  exact firstPoint_buy_sell_disjoint _ _ d j o h

theorem rhythmEq (d : Decomposition P) (j : StrengthJudge P) (k : Nat) :
    (F.rhythmAt? d j k).map rhF = N.rhythmAt? d j k := by
  unfold F.rhythmAt? N.rhythmAt?
  simp only [← outcomeEq]
  cases h : firstPoint d j .up d.origin with
  | false =>
    have hb : F.constructionOutcome? d j .up k = none := by simp [F.constructionOutcome?, h]
    rw [hb]
    cases F.constructionOutcome? d j .down k with
    | none => rfl
    | some a => cases a <;> rfl
  | true =>
    have hs := firstExclusive d j _ h
    have hd : F.constructionOutcome? d j .down k = none := by simp [F.constructionOutcome?, hs]
    rw [hd]
    cases F.constructionOutcome? d j .up k with
    | none => rfl
    | some a => cases a <;> rfl
end Collision
