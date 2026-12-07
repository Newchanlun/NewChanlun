import ChanTest.Fm2555CouplingWitnesses
import ChanTest.Fm2555MatrixAndExtraWitnesses
import Chan.Proofs.DirectionReadersReachability
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Signal Chan.Defs.Dynamics
open Chan.Proofs.DirectionReadersDefs Chan.Proofs.DirectionReadersReachability
open ChanTest.Fm2555CouplingWitnesses
#check @Chan.Defs.Alt.Zigzag
#check fun {P : Type} [LinearOrder P] (z : Center P) => z.zZone.hull
#check fun {P : Type} [LinearOrder P] (d : Decomposition P) (i : Nat) => d.steps[i]?.map Seg.dir
#check @none
#check @Finished
#check @isFirstBuy
#check @isFirstSell
open Chan.Defs.Dynamics.DivGeometry in
#check @progresses
example (r : ForceRecipe) (m : ForceCompareMode) : DivJudgeIndepOfIndex r m := by
  intro h d z i i' j
  rfl
example : oscillationPoint_close dOscBlock .up 3 = false ∧
    (dOscBlock.steps[3]?).any (fun s => s.dir == .up) = false ∧
    (dOscBlock.steps[3]?).any (fun s => s.dir == .down) = true := by decide +kernel
example : firstPointWith readClose readOpen dOscBlock (fun _ _ _ _ => true) .up 3 = false ∧
    (dOscBlock.steps[3]?).any (fun s => s.dir == .up) = false := by decide +kernel
def independentClose : Decomposition Int :=
  { dOscBlock with closingDir? := fun i => dOscBlock.steps[i]?.map Seg.dir
                   closingAtBase := fun _ _ => rfl }
example : independentClose.depth = 1 ∧ rowOscBlock.marks[3]! - rowOscBlock.marks[2]! = 8 ∧
    readOpen independentClose 2 = some .down ∧ readClose independentClose 2 = some .down := by decide +kernel
example {P : Type u} [LinearOrder P] (sub : BlockRule.{u}) (d : Decomposition P)
    (j : StrengthJudge P) (s : Dir) (c : Nat) (h : d.depth = 1)
    (r : d.rule = sameLevelRule 0 sub) : firstPoint d j s c = false := by
  rw [← firstPointWith_main_eq]
  exact sameLevel0_firstPoint_false sub _ _ d j s c r h
example {P : Type u} [LinearOrder P] (sub : BlockRule.{u}) (d : Decomposition P)
    (j : StrengthJudge P) (s : Dir) (c : Nat) (h : d.depth = 1)
    (r : d.rule = sameLevelSearchLeadRule 0 sub) : firstPoint d j s c = false := by
  rw [← firstPointWith_main_eq]
  exact sameLevelSearchLead0_firstPoint_false sub _ _ d j s c r h
example {P : Type u} [LinearOrder P] (sub : BlockRule.{u}) (d : Decomposition P)
    (j : StrengthJudge P) (s : Dir) (c : Nat) (h : d.depth = 1)
    (r : d.rule = sameLevelSearchLeadRule 1 sub) : firstPoint d j s c = false := by
  rw [← firstPointWith_main_eq]
  exact sameLevelSearchLead1_firstPoint_false sub _ _ d j s c r h
example {P : Type} [LinearOrder P] (d : Decomposition P)
    (j : StrengthJudge P) (s : Dir) (c : Nat)
    (r : d.rule = noCapRule) : firstPoint d j s c = false := by
  rw [← firstPointWith_main_eq]
  exact noCap_firstPoint_false _ _ d j s c r
