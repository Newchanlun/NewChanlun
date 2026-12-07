module

public import Chan.Defs.Signal.Rhythm

@[expose] public section

namespace Chan.Defs.Signal

open Chan.Defs.Alt
universe u
variable {P : Type u} [LinearOrder P]

/-- 给定分解与一个切点，返回仅把观察起点换成 `origin`、其余字段（深度、规则、段表、切点表、账本其余项与收笔方向）保持不变的分解；
若 `origin` 超出段表长度（`d.steps.length < origin`），则返回 `none`。
[108:36] 操作其实很简单，一个基本的原则就是，任何走势，无论怎么折腾，都逃不出这个节奏，就是底、顶以及连接两者的中间过程，因此，在两头的操作节奏就是中枢震荡，只是底的时候要先买后卖，顶的时候要先卖后买，这样更安全点。至于中间的连接部分，就是持有，当然，对于空头走势，小板凳就是一个最好的持有，一直持有到底部构造完成。 -/
def Decomposition.reorigin? (d : Decomposition P) (origin : Nat) : Option (Decomposition P) :=
  if h : origin ≤ d.steps.length then
    some { d with ledger := { d.ledger with origin := origin, originBounded := h } }
  else
    none

/-- 给定分解、力度判定、多空侧与一个切点，判定该切点是不是该侧的第一类买卖点：
先把分解的观察起点换到 `cut`（经 `Decomposition.reorigin?`），再按主干现行判定 `firstPoint` 读取；
若 `cut` 超出段表长度，则返回 `false`。结果不依赖分解上预设的观察起点 `d.origin`。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。 -/
def firstPointAt (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) : Bool :=
  match d.reorigin? cut with
  | none => false
  | some d' => firstPoint d' judge side cut

/-- 给定分解、力度判定与观察切点 `cut`，读出 `cut` 处所处阶段由哪一次底部或顶部构造决定，返回该次构造的起点切点；
若 `cut` 超出段表长度，或截至 `cut` 尚无可见的第一类买卖点，则返回 `none`。结果不依赖分解上预设的观察起点 `d.origin`。
对原文未明说处的取法：
1. 段表里第一个第一类买卖点出现之前的时刻：截至 `cut` 不存在任何第一类买卖点，返回 `none`（无锚定构造）。
2. 一次构造尚未出现结局（仍处 `ConstructionOutcome.forming`）时，若之后（且不晚于 `cut`）又出现新的第一类买卖点（无论同侧或反侧）：取最新出现的那个第一类买卖点作为此后时刻的构造起点，新构造接管，避免旧构造因所引发的首个中枢未触发第三类买卖点而被后续中枢永久锁死。
3. 观察切点 `cut` 之后（`cut < k`）才出现的第一类买卖点不影响 `cut` 处的判定，仅考察 `k ≤ cut` 的切点（因果性）。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。
[108:36] 操作其实很简单，一个基本的原则就是，任何走势，无论怎么折腾，都逃不出这个节奏，就是底、顶以及连接两者的中间过程，因此，在两头的操作节奏就是中枢震荡，只是底的时候要先买后卖，顶的时候要先卖后买，这样更安全点。至于中间的连接部分，就是持有，当然，对于空头走势，小板凳就是一个最好的持有，一直持有到底部构造完成。 -/
def rhythmAnchor? (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) : Option Nat :=
  if d.steps.length < cut then
    none
  else
    ((List.range (cut + 1)).filter fun k =>
      firstPointAt d judge .up k || firstPointAt d judge .down k).getLast?

/-- 给定分解、力度判定与观察切点 `cut`，不依赖分解上预设的观察起点 `d.origin`，读出整段走势上 `cut` 所处的三阶段节奏：
先经 `rhythmAnchor?` 找出决定 `cut` 的构造起点 `anchor`，再经 `Decomposition.reorigin?` 把观察起点换到 `anchor`，
并交由主干 `rhythmAt?`（其内部经由 `constructionOutcome?`）读出 `Rhythm.bottom`、`Rhythm.top` 或 `Rhythm.middle`；
沿用主干 `Rhythm.lean` 的左闭右开构造区间、结局后归中间与深度零读类三类买卖点口径。读不出时返回 `none`。
对原文未明说处的取法：
1. 段表里第一个第一类买卖点出现之前的时刻：因截断段表内尚未出现可锚定的第一类买卖点，`rhythmAnchor?` 为 `none`，故本函数返回 `none`（无阶段）。
2. 一次构造尚未有结局时后面又出现新的第一类买卖点（同侧或反侧）：由 `rhythmAnchor?` 切到新的第一类买卖点，此后的时刻归新的那次构造。
3. 观察时刻 `cut` 之后才出现的第一类买卖点不影响 `cut` 处的阶段。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。
[108:36] 操作其实很简单，一个基本的原则就是，任何走势，无论怎么折腾，都逃不出这个节奏，就是底、顶以及连接两者的中间过程，因此，在两头的操作节奏就是中枢震荡，只是底的时候要先买后卖，顶的时候要先卖后买，这样更安全点。至于中间的连接部分，就是持有，当然，对于空头走势，小板凳就是一个最好的持有，一直持有到底部构造完成。 -/
def rhythmTimeline? (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) : Option Rhythm :=
  match rhythmAnchor? d judge cut with
  | none => none
  | some anchor =>
    match d.reorigin? anchor with
    | none => none
    | some d' => rhythmAt? d' judge cut

end Chan.Defs.Signal
