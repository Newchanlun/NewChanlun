import Books
import Many
open CutBridge Chan.Defs Chan.Defs.Center Chan.Defs.Order Chan.Defs.Level Chan.Defs.Signal
open Chan.Audit.Separation.Fm82SecondBuy (sampleRule)
private def kind (o : Option TrendKind) : String :=
  match o with | none => "无分类" | some .uptrend => "上涨" | some .downtrend => "下跌" | some .consolidation => "盘整"
private def label : World → String | .touch => "touch" | .gap => "gap" | .wide => "wide"
private def rt : Route → String | .split => "split" | .join => "join"
private def cutString (vs : List Nat) := String.intercalate "," (vs.map toString)

def main (args : List String) : IO Unit := do
  if args == ["quotes"] then
    IO.println "world\ttick\tlow=high"
    for w in [World.touch,.gap,.wide] do
      for (v,i) in (quotes w).zipIdx do
        IO.println s!"{label w}\t{i}\t{v}"
    return
  IO.println "world\troute\tlevel1_marks\tblocks\tselected(start,stop,DD,GG)\traw_end\tconfirmation\tforce(b0,b1,c0,c1,b,c,newExtreme,J)\tfirstBuy"
  for w in [World.touch,.gap,.wide] do
    for r in [Route.split,.join] do
      let b := book w r
      let bs := String.intercalate "+" (b.ledger.completed.map fun x => kind (classifyTrend x))
      let t := (quotes w).length - 2
      IO.println s!"{label w}\t{rt r}\t{cutString b.marks}\t{bs}\t{repr (hulls w)}\t{t}\t{t+1}\t{repr (forceRead w r)}\t{answer w r}"
