import Chan.Proofs.DirectionReadersCoupling
import Chan.Defs.Signal.Rhythm
#check Chan.Proofs.DirectionReadersCoupling.firstPoint_buy_sell_disjoint
#check Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq
open Chan.Defs.Signal Chan.Defs.Alt Chan.Proofs.DirectionReadersDefs Chan.Proofs.DirectionReadersCoupling
example {P : Type u} [LinearOrder P] (d : Decomposition P) (j : StrengthJudge P) (k : Nat)
    (h : firstPoint d j .up k = true) : firstPoint d j .down k = false := by
  rw [← firstPointWith_main_eq] at h ⊢
  exact firstPoint_buy_sell_disjoint _ _ d j k h
#synth DecidableEq ConstructionOutcome
#synth DecidableEq Rhythm
#check constructionOutcome?
#check inConstruction
#check rhythmAt?
