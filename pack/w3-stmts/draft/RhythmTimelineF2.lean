module

public import Chan.Defs.Signal.Rhythm

@[expose] public section

namespace Chan.Defs.Signal

open Chan.Defs.Alt
universe u
variable {P : Type u} [LinearOrder P]

/-- 两次不同起点的构造都与观察切点有关时，由哪个第一类买卖点决定阶段的策略。
`latestPoint`（最近点策略）取不晚于观察切点的第一类买卖点里最晚的一个。
`latestActive`（最近活动策略）先在这些第一类买卖点里找所开启的构造在观察切点仍在进行的，取其中最晚的一个；
一个都没有时取全部第一类买卖点里最晚的一个。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。
[108:36] 操作其实很简单，一个基本的原则就是，任何走势，无论怎么折腾，都逃不出这个节奏，就是底、顶以及连接两者的中间过程，因此，在两头的操作节奏就是中枢震荡，只是底的时候要先买后卖，顶的时候要先卖后买，这样更安全点。至于中间的连接部分，就是持有，当然，对于空头走势，小板凳就是一个最好的持有，一直持有到底部构造完成。 -/
inductive RhythmPolicy where
  | latestPoint | latestActive
  deriving DecidableEq

/-- 把分解的观察起点换成切点 `o`，其余字段不变；`o` 超出段表长度时返回 `none`。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。 -/
def Decomposition.reorigin? (d : Decomposition P) (o : Nat) : Option (Decomposition P) :=
  if h : o ≤ d.steps.length then
    some { d with ledger := { d.ledger with origin := o, originBounded := h } }
  else none

/-- 切点 `k` 是不是该侧的第一类买卖点：把观察起点换到 `k` 后按主干 `firstPoint` 在 `k` 处判定。
买侧（`Dir.up`）读第一类买点，卖侧（`Dir.down`）读第一类卖点；`k` 超出段表长度时为 `false`。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。 -/
def firstPointAt (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (k : Nat) : Bool :=
  (d.reorigin? k).any fun e => firstPoint e judge side k

/-- 按策略选出决定观察切点 `cut` 处阶段的起点。
只在不晚于 `cut` 的切点里找；`cut` 超出段表长度时返回 `none`。
`latestPoint`：返回其中最晚的第一类买卖点（买侧或卖侧），没有则 `none`。
`latestActive`：先找其中最晚的、满足「把观察起点换到它上面后，主干 `inConstruction` 在买侧或卖侧于 `cut` 处为真」的切点；
找到就返回它，找不到就返回最晚的第一类买卖点，仍没有则 `none`。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。
[108:36] 操作其实很简单，一个基本的原则就是，任何走势，无论怎么折腾，都逃不出这个节奏，就是底、顶以及连接两者的中间过程，因此，在两头的操作节奏就是中枢震荡，只是底的时候要先买后卖，顶的时候要先卖后买，这样更安全点。至于中间的连接部分，就是持有，当然，对于空头走势，小板凳就是一个最好的持有，一直持有到底部构造完成。 -/
def rhythmAnchor? (policy : RhythmPolicy) (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) : Option Nat :=
  if d.steps.length < cut then none
  else
    let candidates := (List.range (cut + 1)).reverse
    let latest := candidates.find? fun k =>
      firstPointAt d judge .up k || firstPointAt d judge .down k
    match policy with
    | .latestPoint => latest
    | .latestActive =>
      (candidates.find? fun k => (d.reorigin? k).any fun e =>
        inConstruction e judge .up cut || inConstruction e judge .down cut).or latest

/-- 按策略读出整段走势上观察切点 `cut` 处的阶段：把观察起点换到 `rhythmAnchor? policy d judge cut` 给出的起点后，
读主干 `rhythmAt?` 在 `cut` 处的值；`rhythmAnchor?` 无值时返回 `none`。
本函数不读分解上预设的观察起点 `d.origin`。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。
[108:36] 操作其实很简单，一个基本的原则就是，任何走势，无论怎么折腾，都逃不出这个节奏，就是底、顶以及连接两者的中间过程，因此，在两头的操作节奏就是中枢震荡，只是底的时候要先买后卖，顶的时候要先卖后买，这样更安全点。至于中间的连接部分，就是持有，当然，对于空头走势，小板凳就是一个最好的持有，一直持有到底部构造完成。 -/
def rhythmTimeline? (policy : RhythmPolicy) (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) : Option Rhythm :=
  (rhythmAnchor? policy d judge cut).bind fun o =>
    (d.reorigin? o).bind fun e => rhythmAt? e judge cut

end Chan.Defs.Signal
