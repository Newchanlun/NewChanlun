import Worlds
import Walk
open SectorTree SectorTree.Native SectorTree.Worlds QSC QSC.Markets QCert
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Center Chan.Defs.Order ChanLab.Signal ChanLab.Fin.Xidx
def stockName : Stock → String | .a=>"甲" | .b=>"乙" | .c=>"丙" | .d=>"丁"
def checkIO (b : Bool) (msg : String) : IO Unit := unless b do throw (IO.userError msg)
def branchTag (r : Option RelPos) := (r.map Selected.branchName).getD "无两枢分支"
def sid (d : Dir) (s : Span) := (if d == .up then "+" else "-") ++ s!"{s.first}:{s.last}"
def zoneText (r : CenterRow) :=
  s!"[{r.start},{r.stop})@{r.firstTick}:{r.lastTick.getD 0};Z={r.zStarts};核={r.zd}:{r.zg};外={r.dd}:{r.gg}"
def dump (market : String) (f : Stock → Quotes) (nativeLog : Bool) : IO Unit := do
  let some c := boundary? | throw (IO.userError "冻结分界票未就绪")
  -- Signing occurs here on the leaves only. Walk uses two price coordinates.
  for name in [Stock.a,.b,.c,.d] do
    checkIO (times.all fun i => 0 < f name i) s!"非正价：{stockName name}"
    checkIO (select (f name)).isSome s!"叶 {stockName name} 不满足共同笔词及背景：拒绝认证下钻"
  let (path,name) := Tree.walk (spec c) f root
  IO.println s!"路径\t{market}\t{path}\t{stockName name}"
  if nativeLog then
    for (label,t) in nodes do
      let v := t.quote f
      let xs := times.map v
      let ss := parse xs
      let ps := pens xs
      let ts := trace xs
      let nf := ss.length
      let ne := stop xs .ended
      let full := book ss nf; let ended := book ss ne
      let sig := signature .main 0 ps
      let some signedS := select v | throw (IO.userError s!"独立对拍：中间节点拒签 {label}")
      let expected := if v 81 ≤ v 89 then other else wanted
      checkIO (signedS == sig && signedS == expected && actual v == view signedS) s!"签名或 Xidx 实账不符 {label}"
      let key (s : Segment ℚ) := sid s.toSeg.dir s.toSeg.source ++
        (match s.endedBy with | none => ":open" | some .noGap => ":noGap" | some .secondFractal => ":second")
      IO.println (String.intercalate "\t" [market,label,toString (v 81),toString (v 89),
        toString ((spec c).delta v),toString ps.length,toString nf,String.intercalate "," (ts.map key),
        String.intercalate "|" (full.map zoneText),branchTag (fullBranch xs),
        String.intercalate "|" (ended.map zoneText),branchTag (branch ss ne)])
def num (s : String) : IO ℚ := do
  match s.splitOn "/" with
  | [a] =>
    let some x := a.toInt? | throw (IO.userError s!"不是整数：{s}")
    return x
  | [a,b] =>
    let some x := a.toInt? | throw (IO.userError s!"不是分数：{s}")
    let some y := b.toNat? | throw (IO.userError s!"分母须正：{s}")
    if y=0 then throw (IO.userError s!"分母须正：{s}")
    return (x:ℚ)/(y:ℚ)
  | _ => throw (IO.userError s!"不是分数：{s}")
def fromFile (path : String) : IO (Stock → Quotes) := do
  let lines := ((← IO.FS.readFile path).trimAscii.toString.splitOn "\n")
  let header::body := lines | throw (IO.userError "缺行情")
  checkIO (header=="tick\tA\tB\tC\tD") "需要表头 tick A B C D（制表符）"
  let rows ← body.zipIdx.mapM fun (ln,i) => do
    let [id,a,b,c,d] := ln.splitOn "\t" | throw (IO.userError s!"第{i}拍列数错误")
    checkIO (id.toNat? == some i) s!"时钟不对：应为 {i}"
    return four (← num a) (← num b) (← num c) (← num d)
  if h : rows.length=111 then return fun name i => (rows.get (i.cast h.symm)) name
  else throw (IO.userError s!"需要111个同步报价；实有{rows.length}")
def worldCases : List (String × Worlds.World) := [("mixed",.mixed),("swap",.swap),("uniform",.uniform),("edge",.edge)]
def main (args : List String) : IO Unit := do
  match args with
  | ["demo",out] =>
    IO.println "市场\t节点\tB81\tB89\t差(89-81)\t笔数\t段数\t段界与终止\t全窗枢\t全窗关系\t去尾枢\t去尾关系"
    for (label,w) in worldCases do
      let f := feed w
      let rows := times.map fun i => s!"{i.val}\t{f .a i}\t{f .b i}\t{f .c i}\t{f .d i}"
      IO.FS.writeFile (out++"/"++label++".tsv") ("tick\tA\tB\tC\tD\n"++String.intercalate "\n" rows++"\n")
      dump label f true
  | ["path",file] => dump "输入" (← fromFile file) false
  | ["book",file] => dump "输入" (← fromFile file) true
  | _ => throw (IO.userError "demo 输出目录 | path 四叶报价.tsv | book 四叶报价.tsv")
