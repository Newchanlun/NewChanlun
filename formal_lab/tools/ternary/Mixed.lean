import ChanLab.Proved.Base.MixedEntry
import ChanLabTools.TernaryIO

open Lean Chan.Defs Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path
open ChanLab.Base.TernaryResidual
open MixedEntry

namespace MixedIO

def label : Q → String
  | .zero => "零" | .one => "一" | .upper => "上宽" | .two => "二" | .live => "已有段"

def fromLabel (s : String) : Except String Q :=
  match s with
  | "零" => .ok .zero | "一" => .ok .one | "上宽" => .ok .upper
  | "二" => .ok .two | "已有段" => .ok .live
  | _ => .error "相位须为：零、一、上宽、二、已有段"

def code (s : String) : Except String Index := do
  let some n := s.toNat? | throw "代表编号须为 0 至 135"
  if h : n < 135 then return some ⟨n,h⟩
  if n = 135 then return none
  throw "代表编号须为 0 至 135"

def word (xs : List RawBar) : Json := toJson (xs.map fun b => [b.lo.val,b.hi.val])

def compareRaw (a b : List RawBar) (u : Option (List RawBar)) : Json := Id.run do
  let some z := u | return Json.mkObj [("separated",toJson false),("suffix",Json.null)]
  let side := fun h => Json.mkObj [("history",word h),
    ("before",TernaryIO.report .preferEarlier h),("after",TernaryIO.report .preferEarlier (h ++ z))]
  return Json.mkObj [("separated",toJson true),("suffix",word z),("left",side a),("right",side b)]

def runWindow (p : InitIncludePolicy) (j : Json) : Except String Json := do
  let d ← TernaryIO.ladder j
  let h ← TernaryIO.ranked d (← j.getObjVal? "bars")
  let z ← TernaryIO.ranked d (← j.getObjVal? "suffix")
  let actual := TernaryIO.reportAt p .preferEarlier ((h ++ z).map (mapBarEmb d.embedding))
  let (phase,trace) := match MixedEntry.admit p h with
    | none => (Json.null, Json.null)
    | some q => (toJson (label q), toJson ((z.scanl next q).map fun s =>
        Json.mkObj [("phase",toJson (label s)),("empty",toJson (out s))]))
  return Json.mkObj [("entry",phase),("trace",trace),("native",actual),
    ("certifiedBreak",toJson (exitB p h z))]

end MixedIO

def main (args : List String) : IO Unit := do
  let answer ← match args with
  | ["--pair",a,b] => do
    let i ← IO.ofExcept (MixedIO.code a); let j ← IO.ofExcept (MixedIO.code b)
    pure (MixedIO.compareRaw (rawPrefix i) (rawPrefix j) (witness i j))
  | ["--phases",a,b] => do
    let q ← IO.ofExcept (MixedIO.fromLabel a); let t ← IO.ofExcept (MixedIO.fromLabel b)
    pure (MixedIO.compareRaw (seed 10 ++ representatives q) (seed 10 ++ representatives t) (phaseProbe q t))
  | [file] | ["--down",file] => do
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    IO.ofExcept (MixedIO.runWindow ⟨if args.length = 2 then .down else .up⟩ j)
  | _ => throw (IO.userError "用法：Mixed.lean [--down] 行情.json | --phases 相位 相位 | --pair 编号 编号")
  IO.println answer.compress
