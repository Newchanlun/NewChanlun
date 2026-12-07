module
public import Chan.Defs.Signal.RhythmTimeline
@[expose] public section
namespace Chan.Defs.Signal.N

open Chan.Defs.Alt
universe u
variable {P : Type u} [LinearOrder P]

/-- 整段走势三阶段节奏读取所用的起点选择策略，以价格类型 `P` 为参数。
`latestPoint` 为最近点策略，取不晚于观察切点的最晚第一类买卖点；
`active choose` 为活动策略，当观察切点自身不是第一类买卖点且存在仍在进行的切点时，把归零的分解、力度判定与观察切点交给调用方传入的选择函数 `choose`，再在无值或所给切点不满足不晚于观察切点且仍在进行时回退到仍在进行的切点里最晚的一个。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。
[108:36] 操作其实很简单，一个基本的原则就是，任何走势，无论怎么折腾，都逃不出这个节奏，就是底、顶以及连接两者的中间过程，因此，在两头的操作节奏就是中枢震荡，只是底的时候要先买后卖，顶的时候要先卖后买，这样更安全点。至于中间的连接部分，就是持有，当然，对于空头走势，小板凳就是一个最好的持有，一直持有到底部构造完成。 -/
inductive RhythmPolicy (P : Type u) [LinearOrder P] where
  | latestPoint
  | active (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)

/-- 最近活动策略：活动策略中选择函数恒返回 `none` 的实例。
在观察切点自身不是第一类买卖点且存在仍在进行的切点时，始终取仍在进行的切点里最晚的一个。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。
[108:36] 操作其实很简单，一个基本的原则就是，任何走势，无论怎么折腾，都逃不出这个节奏，就是底、顶以及连接两者的中间过程，因此，在两头的操作节奏就是中枢震荡，只是底的时候要先买后卖，顶的时候要先卖后买，这样更安全点。至于中间的连接部分，就是持有，当然，对于空头走势，小板凳就是一个最好的持有，一直持有到底部构造完成。 -/
def RhythmPolicy.latestActive : RhythmPolicy P :=
  .active fun _ _ _ => none

/-- 给定分解 `d` 与切点 `cut`，构造仅把 `d.ledger.origin` 换为 `cut`（并更新界内证明 `originBounded`）、其余所有字段保持不变的分解；若 `cut` 超出段表长度 `d.steps.length`，返回 `none`。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。 -/
def Decomposition.reorigin? (d : Decomposition P) (cut : Nat) : Option (Decomposition P) :=
  if h : cut ≤ d.steps.length then
    some { d with ledger := { d.ledger with origin := cut, originBounded := h } }
  else
    none

/-- 给定分解 `d`、力度判定 `judge`、多空侧 `side` 与切点 `cut`，先经 `N.Decomposition.reorigin? d cut` 把观察起点换到 `cut`，再调用主干 `firstPoint` 判定 `cut` 是否为该侧的第一类买卖点；若 `cut` 超出段表长度 `d.steps.length`，返回 `false`。结果不依赖 `d.origin`。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。 -/
def firstPointAt (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) : Bool :=
  match N.Decomposition.reorigin? d cut with
  | none => false
  | some d' => firstPoint d' judge side cut

/-- 给定策略 `policy`、分解 `d`、力度判定 `judge` 与观察切点 `cut`，按策略在不晚于 `cut` 的切点中选出决定阶段的起点；若 `cut` 超出段表长度 `d.steps.length` 或不存在可选起点，返回 `none`。
1. 对 `RhythmPolicy.latestPoint`，返回 `0..cut` 中使买侧或卖侧 `firstPointAt` 为真的最晚切点。
2. 对 `RhythmPolicy.active choose`，依次按三步决定：
   （1）若 `cut` 自身在买侧或卖侧满足 `firstPointAt`，返回 `some cut`；
   （2）否则，在 `0..cut` 中筛选把观察起点换到该切点后 `inConstruction` 在买侧或卖侧于 `cut` 为真的切点；若存在，记其最晚者为回退项，并把观察起点归零为 `0` 的分解与 `judge`、`cut` 交给 `choose`，当 `choose` 返回 `some k` 且 `k ≤ cut` 且 `k` 仍在进行时取 `some k`，否则取回退项；
   （3）若不存在仍在进行的切点，返回 `0..cut` 中最晚的第一类买卖点，没有则返回 `none`。
本函数不依赖 `d.origin`。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。
[108:36] 操作其实很简单，一个基本的原则就是，任何走势，无论怎么折腾，都逃不出这个节奏，就是底、顶以及连接两者的中间过程，因此，在两头的操作节奏就是中枢震荡，只是底的时候要先买后卖，顶的时候要先卖后买，这样更安全点。至于中间的连接部分，就是持有，当然，对于空头走势，小板凳就是一个最好的持有，一直持有到底部构造完成。 -/
def rhythmAnchor? (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (cut : Nat) : Option Nat :=
  if d.steps.length < cut then
    none
  else
    let isFirst (k : Nat) : Bool :=
      firstPointAt d judge .up k || firstPointAt d judge .down k
    match policy with
    | .latestPoint =>
      ((List.range (cut + 1)).filter isFirst).getLast?
    | .active choose =>
      if isFirst cut then
        some cut
      else
        let isActive (k : Nat) : Bool :=
          match N.Decomposition.reorigin? d k with
          | none => false
          | some d' => inConstruction d' judge .up cut || inConstruction d' judge .down cut
        match ((List.range (cut + 1)).filter isActive).getLast? with
        | some fallback =>
          let d0 : Decomposition P :=
            { d with ledger := { d.ledger with origin := 0, originBounded := Nat.zero_le _ } }
          match choose d0 judge cut with
          | some k =>
            if decide (k ≤ cut) && isActive k then some k else some fallback
          | none => some fallback
        | none =>
          ((List.range (cut + 1)).filter isFirst).getLast?

/-- 给定策略 `policy`、分解 `d`、力度判定 `judge` 与观察切点 `cut`，读出整段走势在 `cut` 处所处的三阶段节奏。
先调用 `rhythmAnchor? policy d judge cut` 选出起点 `anchor`，再经 `N.Decomposition.reorigin? d anchor` 将观察起点换到 `anchor` 后调用主干 `rhythmAt?` 读出阶段；无起点或换起点无值或 `rhythmAt?` 无值时返回 `none`。结果不依赖 `d.origin`。
[108:14] 何谓底部？这里给出精确的定义，以后就不会糊涂一片了。底部都是分级别的，如果站在精确走势类型的角度，那么第一类买点出现后一直到该买点所引发的中枢第一次走出第三类买卖点前，都可以看成底部构造的过程。只不过如果是第三类卖点先出现，就意味着这底部构造失败了，反之，第三类买点意味着底部构造的最终完成并展开新的行情。当然，顶部的情况，反过来定义就是。
[108:36] 操作其实很简单，一个基本的原则就是，任何走势，无论怎么折腾，都逃不出这个节奏，就是底、顶以及连接两者的中间过程，因此，在两头的操作节奏就是中枢震荡，只是底的时候要先买后卖，顶的时候要先卖后买，这样更安全点。至于中间的连接部分，就是持有，当然，对于空头走势，小板凳就是一个最好的持有，一直持有到底部构造完成。 -/
def rhythmTimeline? (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (cut : Nat) : Option Rhythm :=
  match rhythmAnchor? policy d judge cut with
  | none => none
  | some anchor =>
    match N.Decomposition.reorigin? d anchor with
    | none => none
    | some d' => rhythmAt? d' judge cut

end Chan.Defs.Signal.N

namespace Compare
open Chan.Defs.Signal Chan.Defs.Alt
variable {P : Type _} [LinearOrder P]
def toN : RhythmPolicy P → N.RhythmPolicy P
  | .latestPoint => .latestPoint | .active f => .active f
def toF : N.RhythmPolicy P → RhythmPolicy P
  | .latestPoint => .latestPoint | .active f => .active f
theorem invF (p : RhythmPolicy P) : toF (toN p) = p := by cases p <;> rfl
theorem invN (p : N.RhythmPolicy P) : toN (toF p) = p := by cases p <;> rfl
theorem defaultMap : toN (RhythmPolicy.latestActive (P := P)) = .latestActive := rfl
variable (d : Decomposition P) (j : StrengthJudge P)
theorem reset (k) : Decomposition.reorigin? d k = N.Decomposition.reorigin? d k := rfl
theorem point (s k) : N.firstPointAt d j s k = firstPointAt d j s k := by
  unfold firstPointAt N.firstPointAt
  rw [reset]
  cases N.Decomposition.reorigin? d k <;> rfl
theorem oa (k c) :
    (match N.Decomposition.reorigin? d k with
    | none => false | some e => inConstruction e j .up c || inConstruction e j .down c) =
    ((d.reorigin? k).any fun e => inConstruction e j .up c || inConstruction e j .down c) := by
  rw [reset]; cases N.Decomposition.reorigin? d k <;> rfl
end Compare
