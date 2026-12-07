module

public import Chan.Defs.Signal.Rhythm

@[expose] public section

namespace Chan.Defs.Signal.N

open Chan.Defs.Alt
universe u
variable {P : Type u} [LinearOrder P]

/-- 整段走势上选择决定阶段起点的策略，恰有两个构造子：
`latestPoint`（最近点策略）在不晚于观察切点的第一类买卖点中选最晚的一个；
`latestActive`（最近活动策略）先筛选其中所开启构造在观察切点仍在进行的第一类买卖点，有则选其中最晚的一个，否则退回选全部第一类买卖点里最晚的一个。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。
[108:36] 操作其实很简单，一个基本的原则就是，任何走势，无论怎么折腾，都逃不出这个节奏，就是底、顶以及连接两者的中间过程，因此，在两头的操作节奏就是中枢震荡，只是底的时候要先买后卖，顶的时候要先卖后买，这样更安全点。至于中间的连接部分，就是持有，当然，对于空头走势，小板凳就是一个最好的持有，一直持有到底部构造完成。 -/
inductive RhythmPolicy where
  | latestPoint | latestActive
  deriving DecidableEq

/-- 给定分解 `d` 与切点 `cut`，只将账本中的观察起点 `d.ledger.origin` 换为 `cut` 并更新界内证据 `originBounded`，其余字段保持不变；若 `cut` 超出段表长度（`d.steps.length < cut`），则返回 `none`。
[108:36] 操作其实很简单，一个基本的原则就是，任何走势，无论怎么折腾，都逃不出这个节奏，就是底、顶以及连接两者的中间过程，因此，在两头的操作节奏就是中枢震荡，只是底的时候要先买后卖，顶的时候要先卖后买，这样更安全点。至于中间的连接部分，就是持有，当然，对于空头走势，小板凳就是一个最好的持有，一直持有到底部构造完成。 -/
def Decomposition.reorigin? (d : Decomposition P) (cut : Nat) : Option (Decomposition P) :=
  if h : cut ≤ d.steps.length then
    some { d with ledger := { d.ledger with origin := cut, originBounded := h } }
  else
    none

/-- 给定分解、力度判定、多空侧与切点 `cut`，经 `Decomposition.reorigin? d cut` 将观察起点换到 `cut` 后，调用主干现行判定 `firstPoint` 判定 `cut` 是否为该侧的第一类买卖点（买侧 `Dir.up` 为第一类买点，卖侧 `Dir.down` 为第一类卖点）；`cut` 超出段表长度时返回 `false`。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。 -/
def firstPointAt (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) : Bool :=
  match Decomposition.reorigin? d cut with
  | none => false
  | some d' => firstPoint d' judge side cut

/-- 给定策略、分解、力度判定与观察切点 `cut`，在不晚于 `cut` 的切点（`0 ≤ k ≤ cut`）中筛选买侧或卖侧第一类买卖点，按策略选出决定阶段的起点切点。
若 `cut` 超出段表长度（`d.steps.length < cut`），或不晚于 `cut` 没有任何第一类买卖点，则返回 `none`。
`latestPoint` 选全部第一类买卖点中最晚的一个；`latestActive` 先在其中筛选把观察起点换到该点后主干 `inConstruction` 在买侧或卖侧于 `cut` 为真的第一类买卖点，有则选其中最晚的一个，否则退回选全部第一类买卖点里最晚的一个。
本函数仅经 `Decomposition.reorigin?` 换起点后读取主干判定，结果不依赖分解上预设的 `d.origin`。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。
[108:36] 操作其实很简单，一个基本的原则就是，任何走势，无论怎么折腾，都逃不出这个节奏，就是底、顶以及连接两者的中间过程，因此，在两头的操作节奏就是中枢震荡，只是底的时候要先买后卖，顶的时候要先卖后买，这样更安全点。至于中间的连接部分，就是持有，当然，对于空头走势，小板凳就是一个最好的持有，一直持有到底部构造完成。 -/
def rhythmAnchor? (policy : RhythmPolicy) (d : Decomposition P)
    (judge : StrengthJudge P) (cut : Nat) : Option Nat :=
  if d.steps.length < cut then
    none
  else
    let isFirst (k : Nat) : Bool :=
      firstPointAt d judge .up k || firstPointAt d judge .down k
    let isActive (k : Nat) : Bool :=
      match Decomposition.reorigin? d k with
      | none => false
      | some d' => inConstruction d' judge .up cut || inConstruction d' judge .down cut
    let points := (List.range (cut + 1)).filter isFirst
    match policy with
    | .latestPoint => points.getLast?
    | .latestActive =>
      match (points.filter isActive).getLast? with
      | some k => some k
      | none => points.getLast?

/-- 给定策略、分解、力度判定与观察切点 `cut`，先以 `rhythmAnchor?` 选出决定阶段的起点 `anchor`，再经 `Decomposition.reorigin? d anchor` 将观察起点换到 `anchor` 后调用主干 `rhythmAt?` 读出 `cut` 在整段走势上所处的三阶段节奏。
当 `rhythmAnchor?` 无值、换起点无值或 `rhythmAt?` 无值时返回 `none`。本函数不依赖分解上预设的 `d.origin`。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。
[108:36] 操作其实很简单，一个基本的原则就是，任何走势，无论怎么折腾，都逃不出这个节奏，就是底、顶以及连接两者的中间过程，因此，在两头的操作节奏就是中枢震荡，只是底的时候要先买后卖，顶的时候要先卖后买，这样更安全点。至于中间的连接部分，就是持有，当然，对于空头走势，小板凳就是一个最好的持有，一直持有到底部构造完成。 -/
def rhythmTimeline? (policy : RhythmPolicy) (d : Decomposition P)
    (judge : StrengthJudge P) (cut : Nat) : Option Rhythm :=
  match rhythmAnchor? policy d judge cut with
  | none => none
  | some anchor =>
    match Decomposition.reorigin? d anchor with
    | none => none
    | some d' => rhythmAt? d' judge cut

end Chan.Defs.Signal.N
