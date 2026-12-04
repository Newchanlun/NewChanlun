import ChanExplore.AbsorbBStable

namespace FM33.Absorb.B.Target
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type _} [LinearOrder P]

/-- 两向几何都要求，供递归换段换向使用。只看起端无重复已足以排除 noTie 中的并列。 -/
def B3Goal (pens : List (Pen P)) (k start : Nat) : Prop :=
  pens.IsChain links → (∀ d, geometry d pens) → (starts pens).Nodup →
  confirmedRows (traceB (pens.take k) start) <+: confirmedRows (traceB pens start)

def B3TiesGoal (pens : List (Pen P)) (k start : Nat) : Prop :=
  pens.IsChain links → (∀ d, geometry d pens) →
  confirmedRows (traceB (pens.take k) start) <+: confirmedRows (traceB pens start)

end FM33.Absorb.B.Target
