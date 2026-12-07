module
public import Chan.Proofs.DirectionReadersCoupling
public import Chan.Defs.Signal.Points
@[expose] public section

namespace Chan.Defs.Signal.F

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
    decide ((Decomposition.inducedCenter? d).isSome ∧ d.recent d.origin cut = (Decomposition.inducedCenter? d))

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

end Chan.Defs.Signal.F

namespace Chan.Defs.Signal.N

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
按左闭右开口径：起点 `d.origin` 落在构造过程之内，引发中枢首次出现第三类买卖点的切点本身及之后不再落在构造过程之内，等价于 `constructionOutcome? d judge side cut = some .forming`。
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
1. 观察切点越界，或观察起点 `d.origin` 既不是第一类买点也不是第一类卖点（尚未出现第一类买卖点）时，返回 `none`（无阶段）。
2. 买侧构造仍在进行（`some .forming`）时返回 `some .bottom`，卖侧构造仍在进行时返回 `some .top`。
3. 任一侧的构造已经完成（`some .completed`）或已经失败（`some .failed`）后，在观察到下一次第一类买卖点之前的切点均返回 `some .middle`。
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

end Chan.Defs.Signal.N

namespace Collision
open Chan.Defs.Signal Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
universe u
variable {P : Type u} [LinearOrder P]
def outF : F.ConstructionOutcome → N.ConstructionOutcome
  | .constructing => .forming | .failed => .failed | .completed => .completed
def outN : N.ConstructionOutcome → F.ConstructionOutcome
  | .forming => .constructing | .failed => .failed | .completed => .completed
theorem outLeft (x) : outN (outF x) = x := by cases x <;> rfl
theorem outRight (x) : outF (outN x) = x := by cases x <;> rfl
def rhF : F.Rhythm → N.Rhythm
  | .bottom => .bottom | .middle => .middle | .top => .top
def rhN : N.Rhythm → F.Rhythm
  | .bottom => .bottom | .middle => .middle | .top => .top
theorem rhLeft (x) : rhN (rhF x) = x := by cases x <;> rfl
theorem rhRight (x) : rhF (rhN x) = x := by cases x <;> rfl
end Collision

namespace Collision
open Chan.Defs Chan.Defs.Signal Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
universe u
variable {P : Type u} [LinearOrder P]

private theorem shapeOf {z : Center P} {xs : List (Seg P)} {s : Dir} {i : Nat}
    (h : z.thirdAt s xs i = true) : z.thirdShapeAt s xs i = true := by
  unfold Center.thirdAt Center.firstShapeIndex? at h
  exact List.find?_some (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2)

private theorem thirdAtDisjoint {z : Center P} {xs : List (Seg P)} {i : Nat}
    (hu : z.thirdAt .up xs i = true) (hd : z.thirdAt .down xs i = true) : False := by
  have a := shapeOf hu
  have b := shapeOf hd
  unfold Center.thirdShapeAt at a b
  cases he : xs[i]? <;> cases hb : xs[i+1]? <;>
    simp [he, hb, Center.thirdBuyEvent, Center.thirdSellEvent] at a b
  grind

private theorem thirdDisjoint (d : Decomposition P) (k : Nat)
    (hu : thirdPoint d .up k = true) (hd : thirdPoint d .down k = true) : False := by
  have a := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hu).1).1
  have b := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hd).1).1
  unfold thirdGeometry at a b
  split at a
  · contradiction
  · rename_i h
    simp only [h, ite_false] at b
    cases hz : d.recent d.origin k <;> cases hp : d.prices? (k-2) <;>
      simp only [hz, hp, Bool.false_eq_true, Bool.and_eq_true] at a b
    exact thirdAtDisjoint a.1 b.1

private theorem recentOrigin (d : Decomposition P) : d.recent d.origin d.origin = none := by
  unfold Decomposition.recent
  suffices h : (d.ledger.centers.filter fun z => decide (d.origin ≤ z.start ∧ z.start+3 ≤ d.origin)) = [] by
    rw [h]; rfl
  apply List.filter_eq_nil_iff.mpr
  intro z _
  simp; omega

private theorem rawOr (d : Decomposition P) (s : Dir) (k : Nat) :
    (match s with
    | .up => isThirdBuy d k || isPseudoThirdBuy d k
    | .down => isThirdSell d k || isPseudoThirdSell d k) = thirdPoint d s k := by
  cases s <;> cases h : d.depth <;>
    simp [isThirdBuy, isThirdSell, isPseudoThirdBuy, isPseudoThirdSell, h]

private theorem rawIf (d : Decomposition P) (s : Dir) (k : Nat) :
    (if 0 < d.depth then
      match s with | .up => isThirdBuy d k | .down => isThirdSell d k
    else match s with | .up => isPseudoThirdBuy d k | .down => isPseudoThirdSell d k)
    = thirdPoint d s k := by
  cases s <;> cases h : d.depth <;>
    simp [isThirdBuy, isThirdSell, isPseudoThirdBuy, isPseudoThirdSell, h]

private def event (d : Decomposition P) (s : Dir) (k : Nat) : Option N.ConstructionOutcome :=
  if F.inducedThird d s k then some .completed
  else if F.inducedThird d s.flip k then some .failed else none

private theorem eventOrigin (d : Decomposition P) (s : Dir) : event d s d.origin = none := by
  cases hz : F.Decomposition.inducedCenter? d <;>
    simp [event, F.inducedThird, hz, recentOrigin]

private theorem nEvent (d : Decomposition P) (s : Dir) (z : Center P)
    (hz : F.Decomposition.inducedCenter? d = some z) (k : Nat) :
    (if decide (d.recent d.origin k = some z) then
      match thirdPoint d s k, thirdPoint d s.flip k with
      | true, false => some N.ConstructionOutcome.completed
      | false, true => some N.ConstructionOutcome.failed
      | _, _ => none
    else none) = event d s k := by
  unfold event F.inducedThird
  simp only [rawOr, hz]
  by_cases hr : d.recent d.origin k = some z
  · cases s <;> cases hu : thirdPoint d .up k <;> cases hd : thirdPoint d .down k <;>
      simp [hr, Dir.flip, hu, hd] <;> exact False.elim (thirdDisjoint d k hu hd)
  · simp [hr]

private theorem scanF (d : Decomposition P) (s : Dir) (xs : List Nat) :
    Option.map outF (match xs.find? (fun k => F.inducedThird d .up k || F.inducedThird d .down k) with
    | none => some F.ConstructionOutcome.constructing
    | some k => if F.inducedThird d s k then some .completed else some .failed) =
    some ((xs.findSome? (event d s)).getD .forming) := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    cases s <;> cases hu : F.inducedThird d .up k <;> cases hd : F.inducedThird d .down k <;>
      simp [event, Dir.flip, hu, hd, outF] at ih ⊢ <;>
      exact ih
end Collision


namespace Collision
open Chan.Defs Chan.Defs.Signal Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
universe u
variable {P : Type u} [LinearOrder P]

private theorem noEvents (d : Decomposition P) (s : Dir)
    (hz : F.Decomposition.inducedCenter? d = none) (xs : List Nat) :
    xs.findSome? (event d s) = none := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    simp [event, F.inducedThird, hz] at ih ⊢

private theorem scanBounds (d : Decomposition P) (s : Dir) (cut : Nat)
    (h : d.origin ≤ cut) :
    ((List.range (cut + 1 - d.origin)).findSome? (fun off => event d s (d.origin + off))) =
    (((List.range (cut - d.origin)).map (· + d.origin + 1)).findSome? (event d s)) := by
  have hc : cut + 1 - d.origin = (cut - d.origin) + 1 := by omega
  rw [hc, List.range_succ_eq_map]
  simp only [List.findSome?_cons, Nat.add_zero, eventOrigin, List.findSome?_map, Function.comp_def]
  simp [Nat.add_left_comm, Nat.add_assoc]

theorem outcomeEq (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (k : Nat) :
    (F.constructionOutcome? d j s k).map outF = N.constructionOutcome? d j s k := by
  unfold F.constructionOutcome? N.constructionOutcome?
  by_cases hf : firstPoint d j s d.origin = true
  · by_cases he : k < d.origin
    · simp [hf, he]
    · by_cases hl : d.steps.length < k
      · simp [hf, he, hl]
      · simp only [hf, he, hl, Bool.not_true, decide_false, Bool.or_false,
          Bool.false_eq_true, ite_false, scanF]
        change _ = (match F.Decomposition.inducedCenter? d with | none => _ | some _ => _)
        cases hz : F.Decomposition.inducedCenter? d with
        | none => simp [noEvents d s hz]
        | some z =>
          simp only [rawIf]
          rw [← scanBounds d s k (by omega)]
          apply congrArg (fun x : Option N.ConstructionOutcome => some (x.getD .forming))
          apply congrArg (fun f => (List.range (k + 1 - d.origin)).findSome? f)
          funext off
          exact (nEvent d s z hz (d.origin + off)).symm
  · simp [Bool.eq_false_iff.mpr hf]
end Collision


namespace Collision
open Chan.Defs.Signal Chan.Defs.Alt
universe u
variable {P : Type u} [LinearOrder P]
theorem insideEq (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (k : Nat) :
    F.inConstruction d j s k = N.inConstruction d j s k := by
  unfold F.inConstruction N.inConstruction
  rw [← outcomeEq]
  cases F.constructionOutcome? d j s k with
  | none => rfl
  | some a => cases a <;> rfl
end Collision

namespace Collision
open Chan.Defs.Signal Chan.Defs.Alt Chan.Proofs.DirectionReadersDefs Chan.Proofs.DirectionReadersCoupling
universe u
variable {P : Type u} [LinearOrder P]
private theorem firstExclusive (d : Decomposition P) (j : StrengthJudge P) (o : Nat)
    (h : firstPoint d j .up o = true) : firstPoint d j .down o = false := by
  rw [← firstPointWith_main_eq] at h ⊢
  exact firstPoint_buy_sell_disjoint _ _ d j o h

theorem rhythmEq (d : Decomposition P) (j : StrengthJudge P) (k : Nat) :
    (F.rhythmAt? d j k).map rhF = N.rhythmAt? d j k := by
  unfold F.rhythmAt? N.rhythmAt?
  simp only [← outcomeEq]
  cases h : firstPoint d j .up d.origin with
  | false =>
    have hb : F.constructionOutcome? d j .up k = none := by simp [F.constructionOutcome?, h]
    rw [hb]
    cases F.constructionOutcome? d j .down k with
    | none => rfl
    | some a => cases a <;> rfl
  | true =>
    have hs := firstExclusive d j _ h
    have hd : F.constructionOutcome? d j .down k = none := by simp [F.constructionOutcome?, hs]
    rw [hd]
    cases F.constructionOutcome? d j .up k with
    | none => rfl
    | some a => cases a <;> rfl
end Collision
