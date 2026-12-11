import ChanLab.Proved.Base.TernaryResidual
import Lean.Data.Json
import Mathlib.Data.Rat.Cast.Order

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

def input (j : Json) : Except String (List (Bar ℚ)) := do
  let [a,b,c] := (← (← j.getObjVal? "levels").getArr?).toList | throw "levels 须给三个递增价档"
  let a ← rational a; let b ← rational b; let c ← rational c
  unless a < b && b < c do throw "三个价档必须严格递增"
  (← (← j.getObjVal? "bars").getArr?).toList.mapM fun r => do
    let [l,h] := (← r.getArr?).toList | throw "每根棒须为 [低价,高价]"
    let l ← rational l; let h ← rational h
    unless [a,b,c].contains l && [a,b,c].contains h do throw "棒端点不在所给三档内"
    if ok : l ≤ h then return ⟨l,h,ok⟩ else throw "原始棒的低价不能高于高价"

def report {P : Type} [LinearOrder P] [ToString P] (tie : PenTiePolicy) (bars : List (Bar P)) : Json := Id.run do
  let pivots := penPivots oldPenRule (klineNormalize ⟨.up⟩ bars) tie
  let ss := rows ⟨.up⟩ tie bars
  let row := fun (s : Segment P) => Json.mkObj [
    ("direction",toJson (if s.a.dir == .up then "向上" else "向下")),
    ("penSpan",toJson [s.penSpan.first,s.penSpan.last]),
    ("source",toJson [s.toSeg.source.first,s.toSeg.source.last]),
    ("termination",toJson (match s.endedBy with | none => "开放" | some .noGap => "无缺口" | some .secondFractal => "第二分型"))]
  return Json.mkObj [("bars",toJson bars.length),("empty",toJson ss.isEmpty),
    ("pivots",toJson (pivots.map fun p => Json.mkObj [("center",toJson p.center),("price",toJson (toString p.extreme))])),
    ("segments",toJson (ss.map row))]

end TernaryIO

def main (args : List String) : IO Unit := do
  let tie := if args.head? == some "--late" then PenTiePolicy.preferLater else .preferEarlier
  let args := if tie == .preferLater then args.drop 1 else args
  let [path] := args | throw (IO.userError "用法：Read.lean [--late] 原始区间窗.json")
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let bars ← IO.ofExcept (TernaryIO.input json)
  IO.println (TernaryIO.report tie bars).compress
