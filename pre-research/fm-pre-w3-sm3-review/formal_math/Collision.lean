module
public import Chan.Proofs.RhythmBasics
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

namespace Standalone
open Chan.Defs.Signal Chan.Defs.Alt Chan.Proofs.RhythmBasics
variable {P : Type _} [LinearOrder P]
def originActive (d : Decomposition P) (j : StrengthJudge P) (o c : Nat) :=
  (d.reorigin? o).any fun e => inConstruction e j .up c || inConstruction e j .down c
theorem liveHit (d : Decomposition P) (j : StrengthJudge P) {k c : Nat} (h : originActive d j k c = true) :
    firstPointAt d j .up k = true ∨ firstPointAt d j .down k = true := by
  cases he : d.reorigin? k with
  | none => simp [originActive,he] at h
  | some e =>
    have hor : e.origin = k := by
      unfold Decomposition.reorigin? at he; split at he <;> cases he; rfl
    have side (s : Dir) (hi : inConstruction e j s c = true) : firstPointAt d j s k = true := by
      have hh := (inConstruction_iff _ _ _ _).mp hi
      have hn := mt (constructionOutcome?_eq_none_iff e j s c).mpr (show constructionOutcome? e j s c ≠ none by simp [hh])
      simp [firstPointAt,he]; grind
    simp [originActive,he] at h
    rcases h with h|h
    · exact Or.inl (side _ h)
    · exact Or.inr (side _ h)
end Standalone
namespace Compare
open Chan.Defs.Signal Chan.Defs.Alt Standalone
variable {P : Type _} [LinearOrder P]
def toN : RhythmPolicy → N.RhythmPolicy
  | .latestPoint => .latestPoint | .latestActive => .latestActive
def toF : N.RhythmPolicy → RhythmPolicy
  | .latestPoint => .latestPoint | .latestActive => .latestActive
theorem invF (p) : toF (toN p) = p := by cases p <;> rfl
theorem invN (p) : toN (toF p) = p := by cases p <;> rfl
variable (d : Decomposition P) (j : StrengthJudge P)
theorem reset (k) : Decomposition.reorigin? d k = N.Decomposition.reorigin? d k := rfl
theorem point (s k) : N.firstPointAt d j s k = firstPointAt d j s k := by
  unfold firstPointAt N.firstPointAt
  rw [reset]
  cases N.Decomposition.reorigin? d k <;> rfl
theorem oa (k c) :
    (match N.Decomposition.reorigin? d k with
    | none => false | some e => inConstruction e j .up c || inConstruction e j .down c) = originActive d j k c := by
  unfold originActive
  rw [reset]; cases N.Decomposition.reorigin? d k <;> rfl
theorem anchors (p c) : rhythmAnchor? p d j c = N.rhythmAnchor? (toN p) d j c := by
  by_cases hc : d.steps.length < c
  · simp [rhythmAnchor?,N.rhythmAnchor?,hc]
  cases p
  · simp [rhythmAnchor?,N.rhythmAnchor?,hc,toN,point,List.getLast?_filter]
  let xs := List.range (c+1)
  let act := fun k => originActive d j k c
  let pt := fun k => firstPointAt d j .up k || firstPointAt d j .down k
  have hf : (xs.filter pt).filter act = xs.filter act := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro k _
    cases hk : act k with
    | false => simp [hk]
    | true =>
      have hh := Standalone.liveHit d j hk
      simp_all [pt]
  simp only [rhythmAnchor?,N.rhythmAnchor?,hc,ite_false,point,toN]
  let na := fun k => match N.Decomposition.reorigin? d k with
    | none => false | some e => inConstruction e j .up c || inConstruction e j .down c
  have same : na = act := funext (fun k => oa d j k c)
  change (xs.reverse.find? act).or (xs.reverse.find? pt) = (match ((xs.filter pt).filter na).getLast? with | some k => some k | none => (xs.filter pt).getLast?)
  rw [same,hf]; simp only [List.getLast?_filter]
  cases xs.reverse.find? act <;> rfl
theorem stages (p c) : rhythmTimeline? p d j c = N.rhythmTimeline? (toN p) d j c := by
  unfold rhythmTimeline? N.rhythmTimeline?
  rw [anchors]
  cases N.rhythmAnchor? (toN p) d j c with
  | none => rfl
  | some k => simp only [Option.bind_some,reset]; cases N.Decomposition.reorigin? d k <;> rfl
end Compare
