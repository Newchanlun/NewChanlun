module
public import Chan.Defs.Signal.RhythmTimeline
@[expose] public section
namespace Chan.Defs.Signal
open Chan.Defs.Alt
variable {P : Type _} [LinearOrder P]
def oldAnchor? (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) : Option Nat :=
  if d.steps.length < cut then none
  else (List.range (cut + 1)).reverse.find? fun k =>
    firstPointAt d judge .up k || firstPointAt d judge .down k

/-- 整段走势上观察切点 `cut` 处的阶段：把观察起点换到 `oldAnchor? d judge cut` 给出的起点后，读主干 `rhythmAt?` 在 `cut` 处的值。
对原文未明说处的取法：`oldAnchor? d judge cut` 无值时（不晚于 `cut` 没有任何第一类买卖点，或 `cut` 越界）返回 `none`，即首个第一类买卖点之前没有阶段；其余两点见 `oldAnchor?`。
本函数不读分解上预设的观察起点 `d.origin`。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。
[108:36] 操作其实很简单，一个基本的原则就是，任何走势，无论怎么折腾，都逃不出这个节奏，就是底、顶以及连接两者的中间过程，因此，在两头的操作节奏就是中枢震荡，只是底的时候要先买后卖，顶的时候要先卖后买，这样更安全点。至于中间的连接部分，就是持有，当然，对于空头走势，小板凳就是一个最好的持有，一直持有到底部构造完成。 -/
def oldLine? (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) : Option Rhythm :=
  (oldAnchor? d judge cut).bind fun o =>
    (d.reorigin? o).bind fun e => rhythmAt? e judge cut

inductive OldPolicy where
  | latestPoint | latestActive
  deriving DecidableEq

def old3Anchor? (policy : OldPolicy) (d : Decomposition P) (judge : StrengthJudge P)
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

/-- 按策略读出整段走势上观察切点 `cut` 处的阶段：把观察起点换到 `old3Anchor? policy d judge cut` 给出的起点后，
读主干 `rhythmAt?` 在 `cut` 处的值；`old3Anchor?` 无值时返回 `none`。
本函数不读分解上预设的观察起点 `d.origin`。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。
[108:36] 操作其实很简单，一个基本的原则就是，任何走势，无论怎么折腾，都逃不出这个节奏，就是底、顶以及连接两者的中间过程，因此，在两头的操作节奏就是中枢震荡，只是底的时候要先买后卖，顶的时候要先卖后买，这样更安全点。至于中间的连接部分，就是持有，当然，对于空头走势，小板凳就是一个最好的持有，一直持有到底部构造完成。 -/
def old3Line? (policy : OldPolicy) (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) : Option Rhythm :=
  (old3Anchor? policy d judge cut).bind fun o =>
    (d.reorigin? o).bind fun e => rhythmAt? e judge cut

end Chan.Defs.Signal

