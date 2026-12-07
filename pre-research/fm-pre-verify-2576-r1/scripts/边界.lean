import ChanTest.Fm2555StructureWitnesses
import ChanTest.Fm2555TrendReachabilityWitnesses
import ChanTest.Fm2555MatrixAndExtraWitnesses
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Signal Chan.Defs.Level
open Chan.Proofs.DirectionReadersDefs
open ChanTest.Fm2555StructureWitnesses ChanTest.Fm2555TrendReachabilityWitnesses
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
-- 此读取器只改变无段的下标。在任意输入上，在线震荡判定只在有段时才读取方向。
def outsideUp : DirReader Int := fun d i => some ((readOpen d i).getD .up)
example : outsideUp ≠ readOpen := by
  intro he
  have h := congrFun (congrFun he d0FlatDecomp) 3
  exact (by decide : outsideUp d0FlatDecomp 3 ≠ readOpen d0FlatDecomp 3) h
example (d : Decomposition Int) (s : Dir) (cut : Nat) :
    oscillationPointWith outsideUp d s cut = oscillationPoint d s cut := by
  rw [← oscillationPointWith_main_eq]
  unfold oscillationPointWith outsideUp readOpen
  cases h : d.steps[cut-1]? with
  | none => simp [h]
  | some a => simp [h]
example :
  let d := smallDecomp Int flatSeg
  flatSeg.entry = flatSeg.exit ∧ readPrice d 0 = none ∧ readOpen d 0 = some .up ∧
    oscillationPointWith readOpen d .down 1 = false ∧ oscillationPointWith readPrice d .down 1 = false := by decide
example : firstPoint_noConnDir dFP33_nolead trueJudge .up 9 = true := by decide +kernel
-- 声明名与局部字段按实际语境核对。
#check @Seg.exit
#check @StageLedger.completed
#check fun (u : Seg Int) => u.dir
#check @Chan.Proofs.DirectionReadersStructure.dir_flip_inj
#check @Chan.Proofs.InterfaceLaws.dir_flip_inj
