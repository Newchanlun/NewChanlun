module

import ChanTest.Pre079Input
meta import ChanTest.Pre079Input
import Chan.Defs.Base.Segment
meta import Chan.Defs.Base.Segment
import Mathlib.Algebra.Order.Ring.Rat
meta import Mathlib.Algebra.Order.Ring.Rat

namespace Pre079

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base
variable {P : Type _} [LinearOrder P]

def observeBreakFractal (d : Dir) (kind : SegTermKind) (tip base : P) (i : Nat)
    (sameSide second : List (FeatureElem P)) (firstTurn secondTurn : Bool) :
    List (Pen P) → Option SegTermKind
  | [] => none
  | p :: ps =>
    let price := p.stop.pivot.extreme
    let e : FeatureElem P := ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩
    if advances d tip price then none
    else
      let u := if p.dir ≠ d then pushFeature d e sameSide else sameSide
      let v := if p.dir = d then pushFeature d.flip e second else second
      -- 跨界的左邻已经单独检验。右邻及中心只使用转折点后同侧的标准化结果。
      let turned := firstTurn || (match u.reverse with
        | m :: r :: _ => if d = .up then m.range.strictDown r.range else m.range.strictUp r.range
        | _ => false)
      let counter := secondTurn || recentFeatureTurn d.flip v
      match kind with
      | .noGap =>
        if p.dir ≠ d && (turned || p.start.pivot.extreme = tip)
        then some .noGap else observeBreakFractal d kind tip base (i+1) u v turned counter ps
      | .secondFractal =>
        if turned && counter then some .secondFractal
        else observeBreakFractal d kind tip base (i+1) u v turned counter ps

def segmentBreakFractal (cfg : SegRuleConfig) (d : Dir) (before after : List (Pen P)) : Option SegTermKind :=
  match (stdFeatureSeq d (featureSeq d before)).getLast?, after with
  | some l, f :: s :: t :: rest =>
    if f.dir = d || s.dir ≠ d || t.dir = d || !decide (overlapsList f.range [s.range, t.range])
      then none
    else
      let tip := f.start.pivot.extreme
      let base := f.stop.pivot.extreme
      let leftTip := if d = .up then l.range.hi else l.range.lo
      if !advances d leftTip tip then none
      else
        let i := before.length
        let m : FeatureElem P := ⟨f.range, ⟨i, i, Nat.le_refl _⟩⟩
        let mode := if hasFeatureGap l m then SegTermKind.secondFractal else SegTermKind.noGap
        if mode = .noGap && cfg.breakConfirm = .anyThreePens then
          if advances d tip s.stop.pivot.extreme || advances d tip t.stop.pivot.extreme
          then none else some .noGap
        else observeBreakFractal d mode tip base (i+1) [m] [] false false (s :: t :: rest)
  | _, _ => none

private def klineFeatures (d : Dir) (pens : List (Pen P)) : List (FeatureElem P) :=
  (klineNormalize ⟨d⟩ ((featureSeq d pens).map (·.range))).map fun b =>
    ⟨b.range, b.source⟩

def segmentBreakK (cfg : SegRuleConfig) (d : Dir) (before after : List (Pen P)) : Option SegTermKind :=
  match (klineFeatures d before).getLast?, after with
  | some l, f :: s :: t :: rest =>
    if f.dir = d || s.dir ≠ d || t.dir = d || !decide (overlapsList f.range [s.range, t.range])
      then none
    else
      let tip := f.start.pivot.extreme
      let base := f.stop.pivot.extreme
      let leftTip := if d = .up then l.range.hi else l.range.lo
      if !advances d leftTip tip then none
      else
        let i := before.length
        let m : FeatureElem P := ⟨f.range, ⟨i, i, Nat.le_refl _⟩⟩
        let mode := if hasFeatureGap l m then SegTermKind.secondFractal else SegTermKind.noGap
        if mode = .noGap && cfg.breakConfirm = .anyThreePens then
          if advances d tip s.stop.pivot.extreme || advances d tip t.stop.pivot.extreme
          then none else some .noGap
        else observeBreak d mode tip base (i+1) [m] [] false false (s :: t :: rest)
  | _, _ => none

private def showRange (b : Bar ℚ) : String := s!"[{b.lo},{b.hi}]"

private def showRanges (bars : List (Bar ℚ)) : String :=
  "[" ++ String.intercalate ", " (bars.map showRange) ++ "]"

private def showKind : Option SegTermKind → String
  | none => "none"
  | some .noGap => "some .noGap"
  | some .secondFractal => "some .secondFractal"

private def showTrace (xs : List (Segment ℚ)) : String :=
  let spans := xs.map fun s => s!"([{s.penSpan.first},{s.penSpan.last}], {showKind s.endedBy})"
  s!"{xs.length} 段 [" ++ String.intercalate ", " spans ++ "]"

-- 首三笔门槛保持相同；随后逐一添加笔，定位原版对照函数首次返回 some 的位置。
private def firstFractalHit (cfg : SegRuleConfig) (d : Dir)
    (before after : List (Pen ℚ)) : Option Nat :=
  ((List.range (after.length - 2)).map (· + 3)).findSome? fun n =>
    if (segmentBreakFractal cfg d before (after.take n)).isSome
    then some (before.length + n - 1) else none

private def showHit (i : Option Nat) : String :=
  match i with
  | none => "无"
  | some n => s!"{n}→{n+1}（第 {n+1} 笔）"

private def checkFigure (label : String) (pens : List (Pen ℚ)) : IO Unit := do
  let main := SegRuleConfig.main
  let anyThree : SegRuleConfig := ⟨.anyThreePens, .eachTurningPoint⟩
  let before := pens.take 3
  let after := pens.drop 3
  let chosen := (featureSeq .down pens).filter (fun e => e.penSpan.first = 3 || e.penSpan.first = 5)
  let pushed := chosen.foldl (fun stack x => pushFeature .down x stack) []
  let mid := after.take 5
  let tail := after.drop 5
  IO.println s!"[{label}] 1 main: {showTrace (segmentTrace main pens 0)}"
  IO.println s!"[{label}] 1 anyThreePens: {showTrace (segmentTrace anyThree pens 0)}"
  IO.println s!"[{label}] 2 segmentBreak .down @3: {showKind (segmentBreak main .down before after)}"
  IO.println s!"[{label}] 3 pushFeature .down (34,56): {showRanges (pushed.map (·.range))}"
  IO.println s!"[{label}] 4 segmentBreakFractal .down @3: {showKind (segmentBreakFractal main .down before after)}；首次返回: {showHit (firstFractalHit main .down before after)}"
  IO.println s!"[{label}] 5 stdFeatureSeq .up (34..78): {showRanges ((stdFeatureSeq .up (featureSeq .up mid)).map (·.range))}"
  IO.println s!"[{label}] 5 segmentBreak / segmentBreakFractal .up @8: {showKind (segmentBreak main .up mid tail)} / {showKind (segmentBreakFractal main .up mid tail)}"

private def showLast (xs : List (FeatureElem ℚ)) : String :=
  (xs.getLast?.map (fun f => showRange f.range)).getD "none"

private def checkW (pens : List (Pen ℚ)) : IO Unit := do
  let before := pens.take 9
  let after := pens.drop 9
  let fs := featureSeq .up before
  IO.println s!"[W] 6 segmentBreak .up @9: {showKind (segmentBreak .main .up before after)}"
  IO.println s!"[W] 6 stdFeatureSeq .up 末元素: {showLast (stdFeatureSeq .up fs)}"
  IO.println s!"[W] 7 klineNormalize ⟨.up⟩ 末元素: {showLast (klineFeatures .up before)}"
  IO.println s!"[W] 7 segmentBreakK .up @9: {showKind (segmentBreakK .main .up before after)}"

#eval cases.forM fun (label, first, vertices) => do
  let pens := pensOf vertices
  if penData pens ≠ expectedPens first vertices then
    throw (IO.userError s!"{label}: 笔列未通过逐项核对")
  if first = Dir.down then checkFigure label pens else checkW pens

private def pushUpWithoutRewind (e : FeatureElem ℚ) : List (FeatureElem ℚ) → List (FeatureElem ℚ)
  | [] => [e]
  | a :: rest =>
    if hasInclusion a.range e.range then
      let toBar := fun (x : FeatureElem ℚ) =>
        MergedBar.mk x.range x.penSpan x.penSpan.first x.penSpan.first
      let m := mergePair .up (toBar a) (toBar e)
      ⟨m.range, m.source⟩ :: rest
    else e :: a :: rest

#eval show IO Unit from do
  let bars : List (Bar ℚ) := [⟨5,10,by decide⟩, ⟨3,8,by decide⟩, ⟨2,11,by decide⟩]
  let fs : List (FeatureElem ℚ) := bars.zipIdx.map fun (b,i) => ⟨b,⟨i,i,Nat.le_refl i⟩⟩
  let noRewind := ((fs.foldl (fun stack e => pushUpWithoutRewind e stack) []).reverse).map (·.range)
  IO.println s!"[独立例] 8 stdFeatureSeq .up: {showRanges ((stdFeatureSeq .up fs).map (·.range))}"
  IO.println s!"[独立例] 8 klineNormalize ⟨.up⟩: {showRanges ((klineNormalize ⟨.up⟩ bars).map (·.range))}"
  IO.println s!"[独立例] 8 .up 不回溯: {showRanges noRewind}；后一项包含前一项: {match noRewind with | [a,b] => decide (b.contains a) | _ => false}"

-- 两个定理均不需要 b、c 相互包含；合并的端点极值已经足够。
theorem strictUp_mergePair (a b c : MergedBar P) (h : a.range.strictUp b.range) :
    a.range.strictUp (mergePair .up b c).range := by
  change a.range.lo < max b.range.lo c.range.lo ∧ a.range.hi < max b.range.hi c.range.hi
  exact ⟨h.1.trans_le (le_max_left _ _), h.2.trans_le (le_max_left _ _)⟩

theorem strictDown_mergePair (a b c : MergedBar P) (h : a.range.strictDown b.range) :
    a.range.strictDown (mergePair .down b c).range := by
  change min b.range.lo c.range.lo < a.range.lo ∧ min b.range.hi c.range.hi < a.range.hi
  exact ⟨(min_le_left _ _).trans_lt h.1, (min_le_left _ _).trans_lt h.2⟩

#print axioms strictUp_mergePair
#print axioms strictDown_mergePair

end Pre079
