module

public import ChanLab.Proved.Base.TernaryResidual
public import Lean.Data.Json
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases

@[expose] public section

open Lean Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order ChanLab.Base.TernaryResidual

namespace TernaryIO

def rational (j : Json) : Except String ℚ := do
  let s ← match j with
    | .str x => pure x
    | _ => pure (toString (← j.getInt?))
  match s.splitOn "/" with
  | [a] =>
    let some n := a.toInt? | throw "价格须为整数或精确分数字符串"
    return n
  | [a,b] =>
    let some n := a.toInt? | throw "分子须为整数"
    let some d := b.toNat? | throw "分母须为正整数"
    if d == 0 then throw "分母须为正整数"
    return (n : ℚ) / d
  | _ => throw "价格须为整数或精确分数字符串"

structure Ladder where
  lo : ℚ
  mid : ℚ
  hi : ℚ
  loLt : lo < mid
  hiLt : mid < hi

def ladder (j : Json) : Except String Ladder := do
  let [a,b,c] := (← (← j.getObjVal? "levels").getArr?).toList | throw "levels 须给三个递增价档"
  let a ← rational a; let b ← rational b; let c ← rational c
  if h : a < b ∧ b < c then return ⟨a,b,c,h.1,h.2⟩ else throw "三个价档必须严格递增"

def Ladder.price (d : Ladder) : Fin 3 → ℚ | 0 => d.lo | 1 => d.mid | _ => d.hi

def Ladder.embedding (d : Ladder) : Chan.Defs.Path.OrderEmb (Fin 3) ℚ :=
  Chan.Defs.Path.OrderEmb.strict d.price (by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | exact d.loLt | exact d.hiLt | exact d.loLt.trans d.hiLt | exfalso; revert h; decide)

def rank (d : Ladder) (v : Json) : Except String (Fin 3) := do
  let x ← rational v
  if x = d.lo then return 0
  if x = d.mid then return 1
  if x = d.hi then return 2
  throw "棒端点不在所给三档内"

def ranked (d : Ladder) (xs : Json) : Except String (List RawBar) := do
  (← xs.getArr?).toList.mapM fun r => do
    let [l,h] := (← r.getArr?).toList | throw "每根棒须为 [低价,高价]"
    let l ← rank d l; let h ← rank d h
    if ok : l ≤ h then return ⟨l,h,ok⟩ else throw "原始棒的低价不能高于高价"

def input (j : Json) : Except String (List (Bar ℚ)) := do
  let d ← ladder j
  return (← ranked d (← j.getObjVal? "bars")).map (Chan.Defs.Path.mapBarEmb d.embedding)

def reportAt {P : Type} [LinearOrder P] [ToString P] (p : InitIncludePolicy) (tie : PenTiePolicy) (bars : List (Bar P)) : Json := Id.run do
  let pivots := penPivots oldPenRule (klineNormalize p bars) tie
  let ss := rows p tie bars
  let row := fun (s : Segment P) => Json.mkObj [
    ("direction",toJson (if s.a.dir == .up then "向上" else "向下")),
    ("penSpan",toJson [s.penSpan.first,s.penSpan.last]),
    ("source",toJson [s.toSeg.source.first,s.toSeg.source.last]),
    ("termination",toJson (match s.endedBy with | none => "开放" | some .noGap => "无缺口" | some .secondFractal => "第二分型"))]
  return Json.mkObj [("bars",toJson bars.length),("empty",toJson ss.isEmpty),
    ("pivots",toJson (pivots.map fun p => Json.mkObj [("center",toJson p.center),("price",toJson (toString p.extreme))])),
    ("segments",toJson (ss.map row))]

def report {P : Type} [LinearOrder P] [ToString P] (tie : PenTiePolicy) (bars : List (Bar P)) :=
  reportAt ⟨.up⟩ tie bars

end TernaryIO
