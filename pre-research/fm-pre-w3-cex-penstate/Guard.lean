module
public import Relation
@[expose] public section
namespace Chan.Proofs.PenStateMachine
open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
variable {P : Type _} [LinearOrder P]

def oneEvent091 (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P) (s : PenOnlineState) : Bool :=
  match (penPivots r bars tie).getLast?, (penPivots r (bars ++ [b]) tie).getLast? with
  | some f, some g =>
    let within := match s.dir, f.kind with
      | .up, .bottom => decide (f.extreme ≤ b.range.lo)
      | .down, .top => decide (b.range.hi ≤ f.extreme)
      | _, _ => true
    (f.center == g.center && (s.phase == .forming || within)) ||
      (s.phase == .forming && g.center + 1 == bars.length)
  | _, _ => false
end Chan.Proofs.PenStateMachine
