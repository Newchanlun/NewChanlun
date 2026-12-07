import ChanTest.Fm2555JoinedFrameWitnesses
import ChanTest.Fm2555MatrixAndExtraWitnesses
open Chan.Defs Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Level
open Chan.Proofs.DirectionReadersDefs Chan.Proofs.DirectionReadersStructure
open ChanTest.Fm2555StructureWitnesses
-- 界内按起笔读，界外无论原序或对偶序一律返回向上。
def outside {P : Type} [LinearOrder P] : DirReader P :=
  fun d i => some ((readOpen d i).getD .up)
theorem observed {P : Type} [LinearOrder P] (d : Decomposition P) (s : Dir) (cut : Nat) :
    oscillationPointWith outside d s cut = oscillationPointWith readOpen d s cut := by
  unfold oscillationPointWith outside readOpen
  cases h : d.steps[cut-1]? with
  | none => simp
  | some a => simp
example {d : Decomposition Int} {dd : Decomposition (OrderDual Int)} (h : IsDualDecomp d dd) (s : Dir) (cut : Nat) :
    oscillationPointWith outside dd s.flip cut = oscillationPointWith outside d s cut := by
  rw [observed, observed]
  exact oscillationPointWith_mirror readOpen_mirror h s cut
example : ¬ ReaderMirrorEquiv (outside (P := Int)) (outside (P := OrderDual Int)) := by
  let a := smallDecomp Int flatSeg
  let b := smallDecomp (OrderDual Int) (Chan.Defs.Alt.dualSeg flatSeg)
  have h : IsDualDecomp a b := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro i; cases i <;> rfl
  intro hr
  exact (by decide : outside b 1 ≠ (outside a 1).map Dir.flip) (hr a b h 1)
open ChanTest.Fm2555JoinedFrameWitnesses
example : towert.cuts.length = 2 ∧ towerf.cuts.length = 2 ∧ dec_t.depth = 1 ∧ dec_f.depth = 1 := ⟨rfl, rfl, frame_t.atDepth, frame_f.atDepth⟩
