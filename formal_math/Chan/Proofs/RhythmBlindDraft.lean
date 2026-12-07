module

public import Chan.Defs.Signal.Rhythm
import Chan.Proofs.DirectionReadersCoupling

namespace Chan.Proofs.RhythmBlindDraft

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal (Decomposition StrengthJudge firstPoint thirdPoint thirdGeometry
  isThirdBuy isThirdSell isPseudoThirdBuy isPseudoThirdSell)

universe u
variable {P : Type u} [LinearOrder P]

@[expose] public section

/-! ## 甲方稿定义 -/

/-- 盲写对撞的甲方稿：一次底部或顶部构造在观察时刻的结局（`constructing`、`failed`、`completed`）。
与主干声明 `Chan.Defs.Signal.ConstructionOutcome` 经 `outF`、`outN` 互逆对应（见下文 `outLeft`、`outRight`），主干采用 `Chan.Defs.Signal.ConstructionOutcome`。 -/
inductive ConstructionOutcome where
  | constructing | failed | completed
  deriving DecidableEq

/-- 盲写对撞的甲方稿：观察起点以来按时间次序确立的首个同级中枢。
作为甲方稿内部辅助，主干采用 `Chan.Defs.Signal.constructionOutcome?` 中的同类筛选，两者经 `outcomeEq` 等价。 -/
def Decomposition.inducedCenter? (d : Decomposition P) : Option (Center P) :=
  (d.ledger.centers.filter fun z => decide (d.origin ≤ z.start)).head?

/-- 盲写对撞的甲方稿：所引发的中枢在给定切点走出指定侧的第三类买卖点。
作为甲方稿内部辅助，主干采用 `Chan.Defs.Signal.constructionOutcome?` 中的按深度分派读法，两者经 `outcomeEq` 等价。 -/
def inducedThird (d : Decomposition P) (side : Dir) (cut : Nat) : Bool :=
  (match side with
    | .up => isThirdBuy d cut || isPseudoThirdBuy d cut
    | .down => isThirdSell d cut || isPseudoThirdSell d cut) &&
    decide ((Decomposition.inducedCenter? d).isSome ∧ d.recent d.origin cut = (Decomposition.inducedCenter? d))

/-- 盲写对撞的甲方稿：以分解观察起点为该侧第一类买卖点时，在给定观察切点读出的构造结局。
经 `outF` 映射后与主干声明 `Chan.Defs.Signal.constructionOutcome?` 相等（见下文 `outcomeEq`），主干采用 `Chan.Defs.Signal.constructionOutcome?`。 -/
def constructionOutcome? (d : Decomposition P) (judge : StrengthJudge P) (side : Dir)
    (cut : Nat) : Option ConstructionOutcome :=
  if !firstPoint d judge side d.origin then none
  else if cut < d.origin || d.steps.length < cut then none
  else
    match ((List.range (cut - d.origin)).map (· + d.origin + 1)).find?
        (fun c => inducedThird d .up c || inducedThird d .down c) with
    | none => some .constructing
    | some c => if inducedThird d side c then some .completed else some .failed

/-- 盲写对撞的甲方稿：判断观察切点处甲方稿构造结局是否为 `some .constructing`。
与主干声明 `Chan.Defs.Signal.inConstruction` 逐点相等（见下文 `insideEq`），主干采用 `Chan.Defs.Signal.inConstruction`。 -/
def inConstruction (d : Decomposition P) (judge : StrengthJudge P) (side : Dir)
    (cut : Nat) : Bool :=
  constructionOutcome? d judge side cut = some .constructing

/-- 盲写对撞的甲方稿：三阶段节奏枚举（`bottom`、`middle`、`top`）。
与主干声明 `Chan.Defs.Signal.Rhythm` 经 `rhF`、`rhN` 互逆对应（见下文 `rhLeft`、`rhRight`），主干采用 `Chan.Defs.Signal.Rhythm`。 -/
inductive Rhythm where
  | bottom | middle | top
  deriving DecidableEq

/-- 盲写对撞的甲方稿：在给定观察切点读出三阶段节奏。
经 `rhF` 映射后与主干声明 `Chan.Defs.Signal.rhythmAt?` 相等（见下文 `rhythmEq`），主干采用 `Chan.Defs.Signal.rhythmAt?`。 -/
def rhythmAt? (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) : Option Rhythm :=
  match constructionOutcome? d judge .up cut, constructionOutcome? d judge .down cut with
  | some .constructing, _ => some .bottom
  | _, some .constructing => some .top
  | some _, _ => some .middle
  | _, some _ => some .middle
  | none, none => none

/-! ## 对应映射 -/

/-- 将甲方稿 `ConstructionOutcome` 映到主干 `Chan.Defs.Signal.ConstructionOutcome`。 -/
def outF : ConstructionOutcome → Chan.Defs.Signal.ConstructionOutcome
  | .constructing => .forming | .failed => .failed | .completed => .completed

/-- 将主干 `Chan.Defs.Signal.ConstructionOutcome` 映到甲方稿 `ConstructionOutcome`。 -/
def outN : Chan.Defs.Signal.ConstructionOutcome → ConstructionOutcome
  | .forming => .constructing | .failed => .failed | .completed => .completed

/-- 将甲方稿 `Rhythm` 映到主干 `Chan.Defs.Signal.Rhythm`。 -/
def rhF : Rhythm → Chan.Defs.Signal.Rhythm
  | .bottom => .bottom | .middle => .middle | .top => .top

/-- 将主干 `Chan.Defs.Signal.Rhythm` 映到甲方稿 `Rhythm`。 -/
def rhN : Chan.Defs.Signal.Rhythm → Rhythm
  | .bottom => .bottom | .middle => .middle | .top => .top

end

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

private def event (d : Decomposition P) (s : Dir) (k : Nat) :
    Option Chan.Defs.Signal.ConstructionOutcome :=
  if inducedThird d s k then some .completed
  else if inducedThird d s.flip k then some .failed else none

private theorem eventOrigin (d : Decomposition P) (s : Dir) : event d s d.origin = none := by
  cases hz : Decomposition.inducedCenter? d <;>
    simp [event, inducedThird, hz, recentOrigin]

private theorem nEvent (d : Decomposition P) (s : Dir) (z : Center P)
    (hz : Decomposition.inducedCenter? d = some z) (k : Nat) :
    (if decide (d.recent d.origin k = some z) then
      match thirdPoint d s k, thirdPoint d s.flip k with
      | true, false => some Chan.Defs.Signal.ConstructionOutcome.completed
      | false, true => some Chan.Defs.Signal.ConstructionOutcome.failed
      | _, _ => none
    else none) = event d s k := by
  unfold event inducedThird
  simp only [rawOr, hz]
  by_cases hr : d.recent d.origin k = some z
  · cases s <;> cases hu : thirdPoint d .up k <;> cases hd : thirdPoint d .down k <;>
      simp [hr, Dir.flip, hu, hd] <;> exact False.elim (thirdDisjoint d k hu hd)
  · simp [hr]

private theorem scanF (d : Decomposition P) (s : Dir) (xs : List Nat) :
    Option.map outF (match xs.find? (fun k => inducedThird d .up k || inducedThird d .down k) with
    | none => some ConstructionOutcome.constructing
    | some k => if inducedThird d s k then some .completed else some .failed) =
    some ((xs.findSome? (event d s)).getD .forming) := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    cases s <;> cases hu : inducedThird d .up k <;> cases hd : inducedThird d .down k <;>
      simp [event, Dir.flip, hu, hd, outF] at ih ⊢ <;>
      exact ih

private theorem noEvents (d : Decomposition P) (s : Dir)
    (hz : Decomposition.inducedCenter? d = none) (xs : List Nat) :
    xs.findSome? (event d s) = none := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    simp [event, inducedThird, hz] at ih ⊢

private theorem scanBounds (d : Decomposition P) (s : Dir) (cut : Nat)
    (h : d.origin ≤ cut) :
    ((List.range (cut + 1 - d.origin)).findSome? (fun off => event d s (d.origin + off))) =
    (((List.range (cut - d.origin)).map (· + d.origin + 1)).findSome? (event d s)) := by
  have hc : cut + 1 - d.origin = (cut - d.origin) + 1 := by omega
  rw [hc, List.range_succ_eq_map]
  simp only [List.findSome?_cons, Nat.add_zero, eventOrigin, List.findSome?_map, Function.comp_def]
  simp [Nat.add_left_comm, Nat.add_assoc]

private theorem firstExclusive (d : Decomposition P) (j : StrengthJudge P) (o : Nat)
    (h : firstPoint d j .up o = true) : firstPoint d j .down o = false := by
  rw [← Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq] at h ⊢
  exact Chan.Proofs.DirectionReadersCoupling.firstPoint_buy_sell_disjoint _ _ d j o h

public section

/-! ## 等价定理 -/

/-- `outN` 是 `outF` 的左逆。 -/
theorem outLeft (x) : outN (outF x) = x := by cases x <;> rfl

/-- `outF` 是 `outN` 的左逆。 -/
theorem outRight (x) : outF (outN x) = x := by cases x <;> rfl

/-- `rhN` 是 `rhF` 的左逆。 -/
theorem rhLeft (x) : rhN (rhF x) = x := by cases x <;> rfl

/-- `rhF` 是 `rhN` 的左逆。 -/
theorem rhRight (x) : rhF (rhN x) = x := by cases x <;> rfl

/-- 对任意分解、力度判定、侧与观察切点，甲方稿构造结局经 `outF` 映射后等于主干 `Chan.Defs.Signal.constructionOutcome?`。 -/
theorem outcomeEq (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (k : Nat) :
    (constructionOutcome? d j s k).map outF = Chan.Defs.Signal.constructionOutcome? d j s k := by
  unfold constructionOutcome? Chan.Defs.Signal.constructionOutcome?
  by_cases hf : firstPoint d j s d.origin = true
  · by_cases he : k < d.origin
    · simp [hf, he]
    · by_cases hl : d.steps.length < k
      · simp [hf, he, hl]
      · simp only [hf, he, hl, Bool.not_true, decide_false, Bool.or_false,
          Bool.false_eq_true, ite_false, scanF]
        change _ = (match Decomposition.inducedCenter? d with | none => _ | some _ => _)
        cases hz : Decomposition.inducedCenter? d with
        | none => simp [noEvents d s hz]
        | some z =>
          rw [← scanBounds d s k (by omega)]
          apply congrArg (fun x : Option Chan.Defs.Signal.ConstructionOutcome => some (x.getD .forming))
          apply congrArg (fun f => (List.range (k + 1 - d.origin)).findSome? f)
          funext off
          rw [← nEvent d s z hz (d.origin + off)]
          by_cases hr : d.recent d.origin (d.origin + off) = some z
          · simp only [hr, decide_true, ite_true]
            rw [← rawIf d s (d.origin + off), ← rawIf d s.flip (d.origin + off)]
            cases s <;> rfl
          · simp [hr]
  · simp [Bool.eq_false_iff.mpr hf]

/-- 对任意分解、力度判定、侧与观察切点，甲方稿 `inConstruction` 等于主干 `Chan.Defs.Signal.inConstruction`。 -/
theorem insideEq (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (k : Nat) :
    inConstruction d j s k = Chan.Defs.Signal.inConstruction d j s k := by
  unfold inConstruction Chan.Defs.Signal.inConstruction
  rw [← outcomeEq]
  cases constructionOutcome? d j s k with
  | none => rfl
  | some a => cases a <;> rfl

/-- 对任意分解、力度判定与观察切点，甲方稿三阶段经 `rhF` 映射后等于主干 `Chan.Defs.Signal.rhythmAt?`。 -/
theorem rhythmEq (d : Decomposition P) (j : StrengthJudge P) (k : Nat) :
    (rhythmAt? d j k).map rhF = Chan.Defs.Signal.rhythmAt? d j k := by
  unfold rhythmAt? Chan.Defs.Signal.rhythmAt?
  simp only [← outcomeEq]
  cases h : firstPoint d j .up d.origin with
  | false =>
    have hb : constructionOutcome? d j .up k = none := by simp [constructionOutcome?, h]
    rw [hb]
    cases constructionOutcome? d j .down k with
    | none => rfl
    | some a => cases a <;> rfl
  | true =>
    have hs := firstExclusive d j _ h
    have hd : constructionOutcome? d j .down k = none := by simp [constructionOutcome?, hs]
    rw [hd]
    cases constructionOutcome? d j .up k with
    | none => rfl
    | some a => cases a <;> rfl

end

end Chan.Proofs.RhythmBlindDraft
