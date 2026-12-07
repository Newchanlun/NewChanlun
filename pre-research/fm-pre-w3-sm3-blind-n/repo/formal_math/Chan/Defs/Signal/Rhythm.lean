module

public import Chan.Defs.Signal.Points

@[expose] public section

namespace Chan.Defs.Signal

open Chan.Defs.Alt
universe u
variable {P : Type u} [LinearOrder P]

/-- 走势类型版底部或顶部构造的三种结局（与 `Chan.Defs.Base` 的分型版区分）：
`forming` 表示仍在构造过程之内，`failed` 表示反侧第三类买卖点先出现而构造失败，
`completed` 表示同侧第三类买卖点先出现而构造完成。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。 -/
inductive ConstructionOutcome where
  | forming | failed | completed
  deriving DecidableEq

/-- 给定分解、力度判定、多空侧与观察切点，读出以观察起点 `d.origin` 为该侧第一类买卖点的走势类型版构造在 `cut` 处的结局。
买侧（`Dir.up`）对应底部构造，卖侧（`Dir.down`）对应顶部构造；若 `cut` 不在 `[d.origin, d.steps.length]` 内，或 `d.origin` 不是该侧的第一类买卖点，则返回 `none`。
对原文未明说处的取法：
1. 「该买点所引发的中枢」取 `d.ledger.centers` 中满足 `d.origin ≤ z.start` 的首个同级中枢；仅承认 `d.recent d.origin k = some z` 处针对该中枢的三类买卖点。该中枢尚未出现时处于 `forming`。
2. 构造过程取左闭右开区间：含起点 `d.origin`，不含首次第三类买卖点出现的切点本身；自该切点起结局即转入 `completed` 或 `failed`。
3. 正深度（`0 < d.depth`）读主干正式三类买卖点 `isThirdBuy` 与 `isThirdSell`；零深度（`d.depth = 0`，基底不可再分）按深度分派读主干类三类买卖点 `isPseudoThirdBuy` 与 `isPseudoThirdSell`，两档按深度互斥且不互相兜底。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。 -/
def constructionOutcome? (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) : Option ConstructionOutcome :=
  if cut < d.origin || d.steps.length < cut || !firstPoint d judge side d.origin then
    none
  else
    match (d.ledger.centers.filter fun z => decide (d.origin ≤ z.start)).head? with
    | none => some .forming
    | some z =>
      let hasThird (s : Dir) (k : Nat) : Bool :=
        if 0 < d.depth then
          match s with
          | .up => isThirdBuy d k
          | .down => isThirdSell d k
        else
          match s with
          | .up => isPseudoThirdBuy d k
          | .down => isPseudoThirdSell d k
      let hit := (List.range (cut + 1 - d.origin)).findSome? fun offset =>
        let k := d.origin + offset
        if decide (d.recent d.origin k = some z) then
          match hasThird side k, hasThird side.flip k with
          | true, false => some ConstructionOutcome.completed
          | false, true => some ConstructionOutcome.failed
          | _, _ => none
        else none
      some (hit.getD .forming)

/-- 判断观察切点 `cut` 是否落在以 `d.origin` 为该侧第一类买卖点的走势类型版构造过程之内。
`inConstruction d judge side cut = true` 当且仅当 `constructionOutcome? d judge side cut = some .forming`。若 `d.origin` 是该侧第一类买卖点，则起点本身在构造过程中，所引发中枢首次出现第三类买卖点的切点及其后不在其中；若起点不是该侧第一类买卖点，则对所有切点均返回 `false`。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。 -/
def inConstruction (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) : Bool :=
  constructionOutcome? d judge side cut == some .forming

/-- 走势三阶段节奏：`bottom` 为底（处在底部构造过程之内），`middle` 为连接底与顶的中间过程，`top` 为顶（处在顶部构造过程之内）。
命名避开主干已占用的 `Chan.Defs.Level.Stage`，且对应走势类型版底部与顶部构造。
[108:36] 操作其实很简单，一个基本的原则就是，任何走势，无论怎么折腾，都逃不出这个节奏，就是底、顶以及连接两者的中间过程，因此，在两头的操作节奏就是中枢震荡，只是底的时候要先买后卖，顶的时候要先卖后买，这样更安全点。至于中间的连接部分，就是持有，当然，对于空头走势，小板凳就是一个最好的持有，一直持有到底部构造完成。 -/
inductive Rhythm where
  | bottom | middle | top
  deriving DecidableEq

/-- 给定分解、力度判定与观察切点，读出该观察切点在走势类型版构造下所处的三阶段节奏。
对原文未明说处的取法：
1. 观察切点越界，或观察起点 `d.origin` 既不是第一类买点也不是第一类卖点时，返回 `none`（无阶段）。本函数只读以 `d.origin` 为起点的那一次构造，不在段表里寻找别的第一类买卖点。
2. 买侧构造仍在进行（`some .forming`）时返回 `some .bottom`，卖侧构造仍在进行时返回 `some .top`。
3. 恰有一侧有值且该侧的构造已经完成（`some .completed`）或已经失败（`some .failed`）时返回 `some .middle`。要读之后的另一次构造，由调用方传入以那次构造的第一类买卖点为观察起点的分解。
4. 两侧同时有值时返回 `none`。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。
[108:36] 操作其实很简单，一个基本的原则就是，任何走势，无论怎么折腾，都逃不出这个节奏，就是底、顶以及连接两者的中间过程，因此，在两头的操作节奏就是中枢震荡，只是底的时候要先买后卖，顶的时候要先卖后买，这样更安全点。至于中间的连接部分，就是持有，当然，对于空头走势，小板凳就是一个最好的持有，一直持有到底部构造完成。 -/
def rhythmAt? (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) : Option Rhythm :=
  match constructionOutcome? d judge .up cut, constructionOutcome? d judge .down cut with
  | some .forming, none => some .bottom
  | none, some .forming => some .top
  | some _, none => some .middle
  | none, some _ => some .middle
  | _, _ => none

end Chan.Defs.Signal
