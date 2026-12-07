module

public import Chan.Defs.Signal.Points

@[expose] public section

namespace Chan.Defs.Signal

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
universe u
variable {P : Type u} [LinearOrder P]

/-- 一次底部或顶部构造在观察时刻的结局：仍在构造中、失败、完成。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。 -/
inductive ConstructionOutcome where
  | constructing | failed | completed
  deriving DecidableEq

/-- 第一类买卖点所引发的中枢：观察起点以来按时间次序确立的第一个同级枢。
原文没有说怎样取；这里取首个，不取最近一个。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。 -/
def Decomposition.inducedCenter? (d : Decomposition P) : Option (Center P) :=
  (d.ledger.centers.filter fun z => decide (d.origin ≤ z.start)).head?

/-- 所引发的中枢在该切点走出该侧的第三类买卖点。
正深度读正式的第三类买卖点，深度零读类第三类买卖点；并要求该切点处的最近同级枢就是所引发的中枢。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。 -/
def inducedThird (d : Decomposition P) (side : Dir) (cut : Nat) : Bool :=
  (match side with
    | .up => isThirdBuy d cut || isPseudoThirdBuy d cut
    | .down => isThirdSell d cut || isPseudoThirdSell d cut) &&
    decide (d.inducedCenter?.isSome ∧ d.recent d.origin cut = d.inducedCenter?)

/-- 以分解的观察起点为该侧第一类买卖点的那次构造，在观察切点处的结局。
上侧是底部构造（起点为第一类买点），下侧是顶部构造（起点为第一类卖点）。
起点不是该侧的第一类买卖点，或观察切点早于起点、超出段表时无值。
在起点之后、观察切点及以前，取所引发的中枢第一次走出第三类买卖点的切点：没有则在构造中；
该切点是同侧的第三类点则完成，否则失败。第三类买卖点出现的切点本身已有结局，不算在构造中。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。 -/
def constructionOutcome? (d : Decomposition P) (judge : StrengthJudge P) (side : Dir)
    (cut : Nat) : Option ConstructionOutcome :=
  if !firstPoint d judge side d.origin then none
  else if cut < d.origin || d.steps.length < cut then none
  else
    match ((List.range (cut - d.origin)).map (· + d.origin + 1)).find?
        (fun c => inducedThird d .up c || inducedThird d .down c) with
    | none => some .constructing
    | some c => if inducedThird d side c then some .completed else some .failed

/-- 观察切点落在该次构造的过程之内：结局仍是在构造中。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。 -/
def inConstruction (d : Decomposition P) (judge : StrengthJudge P) (side : Dir)
    (cut : Nat) : Bool :=
  constructionOutcome? d judge side cut = some .constructing

/-- 三阶段：底、中间、顶。
[108:36] 操作其实很简单，一个基本的原则就是，任何走势，无论怎么折腾，都逃不出这个节奏，就是底、顶以及连接两者的中间过程，因此，在两头的操作节奏就是中枢震荡，只是底的时候要先买后卖，顶的时候要先卖后买，这样更安全点。至于中间的连接部分，就是持有，当然，对于空头走势，小板凳就是一个最好的持有，一直持有到底部构造完成。 -/
inductive Rhythm where
  | bottom | middle | top
  deriving DecidableEq

/-- 观察切点所处的阶段。处在底部构造过程之内为底，处在顶部构造过程之内为顶；
起点是第一类买卖点而构造已失败或完成，为中间；起点不是任何一侧的第一类买卖点，或切点不可读，无值。
[108:36] 操作其实很简单，一个基本的原则就是，任何走势，无论怎么折腾，都逃不出这个节奏，就是底、顶以及连接两者的中间过程，因此，在两头的操作节奏就是中枢震荡，只是底的时候要先买后卖，顶的时候要先卖后买，这样更安全点。至于中间的连接部分，就是持有，当然，对于空头走势，小板凳就是一个最好的持有，一直持有到底部构造完成。 -/
def rhythmAt? (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) : Option Rhythm :=
  match constructionOutcome? d judge .up cut, constructionOutcome? d judge .down cut with
  | some .constructing, _ => some .bottom
  | _, some .constructing => some .top
  | some _, _ => some .middle
  | _, some _ => some .middle
  | none, none => none

end Chan.Defs.Signal
