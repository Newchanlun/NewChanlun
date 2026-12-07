import ChanTest.Fm2555StructureWitnesses
import ChanTest.Closeout2320Witnesses
open Chan.Defs Chan.Defs.Alt Chan.Defs.Signal Chan.Proofs.DirectionReadersDefs
open ChanTest.Closeout2320Witnesses ChanTest.Fm2555StructureWitnesses
example : mkStepSeg = mkSegInt := rfl
example (r : Nat → Option Dir) (d : Decomposition Int) (side : Dir) (cut : Nat) :
  oscillationWithDir r d side cut = oscillationPointWith (fun _ => r) d side cut := by
  unfold oscillationWithDir oscillationPointWith
  split <;> simp_all
example (r : Nat → Option Dir) (d : Decomposition Int) (j : StrengthJudge Int) (side : Dir) (cut : Nat) :
  firstPointWithConnectorDir r d j side cut = firstPointWith readClose (fun _ => r) d j side cut := by
  unfold firstPointWithConnectorDir firstPointWith readClose
  dsimp only
  congr 1
  apply congrArg
  funext b
  congr 1
  split <;> simp_all
