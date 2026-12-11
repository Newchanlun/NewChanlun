import ChanLab.Proved.Base.QuietPrefix
import ChanLabTools.TernaryIO

open Lean Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Path
open ChanLab.Base.TernaryResidual MixedEntry QuietPrefix

namespace QuietIO
def label : Q → String
  | .zero => "零" | .one => "一" | .upper => "上宽" | .two => "二" | .live => "已有段"

def natOption (j : Json) (k : String) (d : Nat) : Except String Nat := do
  match (← j.getObj?).get? k with
  | none => return d
  | some v => v.getNat?

def readSide (d : TernaryIO.Ladder) (p : InitIncludePolicy) (tie : PenTiePolicy)
    (h u : List RawBar) (width budget : Nat) : Json := Id.run do
  let actual := TernaryIO.reportAt p tie ((h ++ u).map (mapBarEmb d.embedding))
  let cert := transfer p tie h width budget
  let trace := cert.map fun q => (u.scanl next q).map fun s =>
    Json.mkObj [("phase",toJson (label s)),("empty",toJson (out s))]
  return Json.mkObj [("entry",toJson (cert.map label)),("trace",toJson trace),("native",actual)]

def graphView (d : TernaryIO.Ladder) (p : InitIncludePolicy) (h u : List RawBar) : Json := Id.run do
  let some k := Graph.key? p h u | return Json.null
  let price := fun (b : RawBar) => [toString (d.price b.lo),toString (d.price b.hi)]
  let g := Graph.graph ((Guard.stableBars p h).map MergedBar.range ++ Graph.restore k)
  return Json.mkObj [("count",toJson k.count),("initial",toJson (k.initial.map price)),
    ("pending",toJson (k.last.map price)),("nodes",toJson (g.map fun (n,edges) =>
      Json.mkObj [("center",toJson (n.first+1)),("kind",toJson (if n.kind == FractalKind.top then "顶" else "底")),
        ("range",toJson (price n.mid)),("edges",toJson edges)]))]

def window (j : Json) (down graph : Bool) : Except String Json := do
  let p : InitIncludePolicy := ⟨if down then .down else .up⟩
  let d ← TernaryIO.ladder j
  let h ← TernaryIO.ranked d (← j.getObjVal? "bars")
  let u ← TernaryIO.ranked d (← j.getObjVal? "suffix")
  let w ← natOption j "width" 3; let b ← natOption j "budget" 6
  let fields := [("earlier",readSide d p .preferEarlier h u w b),("later",readSide d p .preferLater h u w b)]
  return Json.mkObj (if graph then ("quietGraph",graphView d p h u)::fields else fields)

def witness : Json := Id.run do
  let side := fun (w : List RawBar) => Json.mkObj [
    ("bars",toJson (w.map fun x => [x.lo.val,x.hi.val])),("frames",toJson (Guard.base ⟨.up⟩ w).length),
    ("normalized",toJson (Witness.normalized w).length),("room",toJson (Witness.room w)),
    ("anchor",toJson ((Witness.anchor w).map (·.center))),
    ("startCenters",toJson ((Witness.table w).map fun s => s.a.start.pivot.center)),
    ("current",TernaryIO.report .preferLater w),("afterPoint0",TernaryIO.report .preferLater (w++[point 0]))]
  let path := fun w => Witness.trail w (Witness.anchor w) 13
  return Json.mkObj [("left",side Witness.left42),("right",side Witness.right42),
    ("beforeRepairs",toJson (path Witness.beforeShift)),("afterRepairs",toJson (path Witness.afterShift))]
end QuietIO

def main (args : List String) : IO Unit := do
  if args == ["--witness"] then IO.println QuietIO.witness.compress; return
  let (flags,files) := args.span (·.startsWith "--")
  let [file] := files | throw (IO.userError "用法：Quiet.lean [--down] [--graph] 行情.json | --witness")
  unless flags.all (fun s => s == "--down" || s == "--graph") do throw (IO.userError "不识别的选项")
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  IO.println (← IO.ofExcept (QuietIO.window j (flags.contains "--down") (flags.contains "--graph"))).compress
