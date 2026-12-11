import Chart
open Multi QSC QCert Chan.Defs.Order ChanLab.Fin.Xidx
namespace Multi.Ledger
open Permit Result Patch Scene Chart
def ensure (b : Bool) (s : String) : IO Unit := unless b do throw (IO.userError s)
def sign (v : Tape) := times.all (fun i => 0<v i) && background v &&
  (Prog.verify (orc v) program Logged.log == some (some piv))
def brTxt (b : Option RelPos) := (b.map Selected.branchName).getD "无两枢"
def segTxt (s : SegId) := (if s.dir==.up then "+" else "-")++s!"{s.source.first}:{s.source.last}"
def centerTxt (r : CenterRow) := s!"[{r.start},{r.stop})@{r.firstTick}:{r.lastTick};Z={r.zStarts};核={r.zd}:{r.zg};外={r.dd}:{r.gg}"
def dump (case tag : String) (v : Tape) : IO Unit := do
  let xs := times.map v; let s := sig v; let ss := parse xs
  let full := book ss ss.length; let ended := book ss (stop xs .ended)
  let right? := read? v
  ensure (sign v) s!"{tag} 未通过共同原生笔回执、背景或正价门"
  ensure ((full.map fromRow == s.full.rows.map fromId) && (ended.map fromRow == s.ended.rows.map fromId) &&
    (fullBranch xs == s.full.branch) && (branch ss (stop xs .ended) == s.ended.branch)) "原生签名与账本不符"
  ensure (right?.all (· == s)) "区内两问读数与原生账不符"
  let tr := s.trace.map fun t => segTxt t.segment ++ s!"#笔{t.firstPen}:{t.lastPen}:" ++
    (match t.endedBy with | some .noGap=>"noGap" | some .secondFractal=>"second" | none=>"open")
  IO.println (String.intercalate "\t" [case,tag,toString (v 96),toString (v 180),toString (v 228),toString (v 180-v 96),
    toString (v 228-v 96),toString (fits v),toString (pens xs).length,toString ss.length,String.intercalate "|" tr,
    String.intercalate "|" (full.map centerTxt),brTxt (fullBranch xs),String.intercalate "|" (ended.map centerTxt),brTxt s.ended.branch])
def header := "案例\t节点\t96拍\t180拍\t228拍\t180−96\t228−96\t双切锥域\t笔数\t段数\t段界/笔界/终结\t全窗实枢\t全窗分支\t去尾实枢\t去尾分支"
def pairCases : List (String × Tape × Tape) := [("outer",p₁,q₁),("box",a₀,b₀),("signature",p₁,ctrl)]
def emitPair (world : String) (a b : Tape) (wa wb : ℚ) : IO Unit := do
  ensure (0<wa && 0<wb) "权重必须严格为正"
  let parent := fun i => wa*a i+wb*b i
  for (k,v) in [("甲",a),("乙",b),("父",parent)] do dump world k v
  let s:=sig parent; let r:=br parent
  IO.println s!"命中\t{world}\t完整签名(甲,乙)={(sig a==s,sig b==s)}\t全窗分支(甲,乙)={(br a==r,br b==r)}"
def number (s : String) : IO ℚ := do
  match s.splitOn "/" with
  | [a] =>
    let some i := a.toInt? | throw (IO.userError "期望整数")
    return i
  | [a,b] =>
    let some i:=a.toInt? | throw (IO.userError "分子须为整数")
    let some j:=b.toNat? | throw (IO.userError "分母须为正整数")
    if j=0 then throw (IO.userError "分母不能为零")
    return (i:ℚ)/(j:ℚ)
  | _ => throw (IO.userError "期望整数或精确分数")
def file (path : String) : IO (Tape × Tape) := do
  let ls := ((← IO.FS.readFile path).trimAscii.toString.splitOn "\n")
  let "tick\tA\tB"::rs := ls | throw (IO.userError "表头必须为 tick、A、B（制表符分隔）")
  let vs ← rs.zipIdx.mapM fun (r,i) => do
    let [s,a,b] := r.splitOn "\t" | throw (IO.userError "报价应有三列")
    ensure (s.toNat?==some i) s!"同步拍不合：期望 {i}"
    return (← number a,← number b)
  if h : vs.length=242 then
    return (fun i => (vs.get (i.cast h.symm)).1,fun i => (vs.get (i.cast h.symm)).2)
  else throw (IO.userError "必须有 242 个同步点价")
end Multi.Ledger
open Multi.Ledger Multi.Scene
def main (args : List String) : IO Unit := do
  match args with
  | ["demo",out] =>
    IO.println header
    for (world,a,b) in pairCases do
      let rs := Multi.times.map fun i => s!"{i.val}\t{a i}\t{b i}"
      IO.FS.writeFile (out++"/"++world++".tsv") ("tick\tA\tB\n"++String.intercalate "\n" rs++"\n")
      emitPair world a b (1/2) (1/2)
    let fs := Multi.times.map fun i => s!"{i.val}\t{f 0 i}\t{f 1 i}\t{f 2 i}\t{f 3 i}"
    IO.FS.writeFile (out++"/tree.tsv") ("tick\tA\tB\tC\tD\n"++String.intercalate "\n" fs++"\n")
    for tr in [false,true] do
      let tag := if tr then "三倍左" else "等权树"
      for (name,t) in [("根",root tr),("左",left tr),("右",right),("甲",leaf 0),("乙",leaf 1),("丙",leaf 2),("丁",leaf 3)] do
        dump tag name (t.quote f)
  | ["book",p,x,y] =>
    let (a,b) ← file p
    IO.println header
    emitPair "输入" a b (←number x) (←number y)
  | _ => throw (IO.userError "demo 输出目录 | book 两股.tsv 正权甲 正权乙")
