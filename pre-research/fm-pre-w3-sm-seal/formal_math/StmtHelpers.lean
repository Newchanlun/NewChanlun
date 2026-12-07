module

public import Chan.Defs.Signal.Rhythm

@[expose] public section

namespace Chan.Proofs.RhythmBasics

open Chan.Defs.Signal Chan.Defs.Alt

universe u
variable {P : Type u} [LinearOrder P]

/-! ## 辅助定义 -/

/-- 固定分解与力度判定、观察切点前进一格时允许的阶段变化：
底可以保持或转入中间，顶可以保持或转入中间，中间只能保持。 -/
def rhythmStep : Rhythm → Rhythm → Bool
  | .bottom, .bottom => true
  | .bottom, .middle => true
  | .top, .top => true
  | .top, .middle => true
  | .middle, .middle => true
  | _, _ => false

/-- 该侧的第三类买卖点判定：上侧读第三类买点或类第三类买点，下侧读第三类卖点或类第三类卖点。 -/
def thirdOn (d : Decomposition P) (side : Dir) (k : Nat) : Bool :=
  match side with
  | .up => isThirdBuy d k || isPseudoThirdBuy d k
  | .down => isThirdSell d k || isPseudoThirdSell d k

end Chan.Proofs.RhythmBasics
