import Witness
open Multi QSC QCert Chan.Defs.Order ChanLab.Fin.Xidx
namespace CQ.Read
-- Fixed input protocol from the reviewed Multi.Ledger: finite, synchronous, exact point prices.
def ensure (ok : Bool) (msg : String) : IO Unit := unless ok do throw (IO.userError msg)
def number (s : String) : IO ℚ := do
  match s.splitOn "/" with
  | [a] =>
    let some n := a.toInt? | throw (IO.userError "期望整数")
    return n
  | [a,b] =>
    let some n := a.toInt? | throw (IO.userError "分子须为整数")
    let some d := b.toNat? | throw (IO.userError "分母须为正整数")
    if d=0 then throw (IO.userError "零分母")
    return (n:ℚ)/(d:ℚ)
  | _ => throw (IO.userError "期望整数或精确分数")
def admit (name : String) (v : Tape) : IO Hist := do
  if hv : Multi.Chart.fits v = true then return ⟨v,(Multi.Chart.fitsIff v).mp hv⟩
  else throw (IO.userError s!"{name} 未过整带双切域，不判语境等价")
def readPair (path : String) : IO (Hist × Hist) := do
  let ls := ((← IO.FS.readFile path).trimAscii.toString.splitOn "\n")
  let "tick\tA\tB"::rs := ls | throw (IO.userError "表头应为 tick A B（制表符隔开）")
  let vs ← rs.zipIdx.mapM fun (r,i) => do
    let [t,a,b] := r.splitOn "\t" | throw (IO.userError "报价需要三列")
    ensure (t.toNat?==some i) s!"期望同步拍 {i}"
    return (←number a,←number b)
  if hh : vs.length=242 then
    return (←admit "A" (fun i => (vs.get (i.cast hh.symm)).1),←admit "B" (fun i => (vs.get (i.cast hh.symm)).2))
  else throw (IO.userError "需要 242 拍")
def branchName (r : Option RelPos) := (r.map Selected.branchName).getD "未选出两枢"
def segTxt (s : SegId) := (if s.dir==.up then "+" else "-")++s!"{s.source.first}:{s.source.last}"
def centerTxt (r : CenterRow) := s!"[{r.start},{r.stop})@{r.firstTick}:{r.lastTick};Z={r.zStarts};核={r.zd}:{r.zg};外={r.dd}:{r.gg}"
def header := "行\tp96\tp180\tp228\tm1\tm2\t正价\t笔数\t段数\t完整签名\t段界/笔界/终结\t全窗实枢\t全窗分支\t去尾实枢\t去尾分支"
def dump (scope : String) (h : Hist) : IO Unit := do
  let v := h.val; let xs := times.map v
  let bookSig := sig v; let ss := parse xs
  let fs := book ss ss.length; let cutN := stop xs .ended; let es := book ss cutN
  let fb := fullBranch xs; let eb := branch ss cutN
  ensure ((fs.map fromRow == bookSig.full.rows.map fromId) && (es.map fromRow == bookSig.ended.rows.map fromId)
    && (fb==bookSig.full.branch) && (eb==bookSig.ended.branch)) s!"{scope} 原生账未对应完整签名"
  let bit := up (code h)
  let predicted := if bit then Fast.tall else Fast.short
  ensure ((bookSig==predicted) && fb==tag bit && eb==tag bit) s!"{scope} 原生读数和差对恢复不合"
  let traces := bookSig.trace.map fun t => segTxt t.segment ++ s!"#笔{t.firstPen}:{t.lastPen}:" ++
    (match t.endedBy with | some .noGap=>"noGap" | some .secondFractal=>"second" | none=>"open")
  IO.println (String.intercalate "\t" [scope,toString (v 96),toString (v 180),toString (v 228),toString (code h).1,toString (code h).2,
    toString (xs.all (0<·)),toString (pens xs).length,toString ss.length,(if bookSig==Fast.tall then "U" else "E"),
    String.intercalate "|" traces,String.intercalate "|" (fs.map centerTxt),branchName fb,String.intercalate "|" (es.map centerTxt),branchName eb])
def compare (h k : Hist) (out : String) : IO Unit := do
  IO.println header; dump "A" h; dump "B" k
  if code h = code k then
    IO.println "判决\t等价\t全部有限成分语境不可区分"
  else
    let j := pick (code h) (code k)
    let s := sibling j (code h) (code k)
    let ra := half h s; let rb := half k s
    dump "S" s; dump "A+S 等权" ra; dump "B+S 等权" rb
    let same := native h == native k
    ensure (native ra != native rb) "同一观察者未分开两股"
    let values := times.map fun i => s!"{i.val}\t{h.val i}\t{k.val i}\t{s.val i}\t{ra.val i}\t{rb.val i}"
    IO.FS.writeFile out ("tick\tA\tB\tS\tAS\tBS\n"++String.intercalate "\n" values++"\n")
    IO.println s!"判决\t不等价\t分离拍={match j with | .first=>180 | .second=>228}\t替换前两叶同完整签名={same}"
def demo (out : String) : IO Unit := do
  IO.FS.createDirAll out
  for (name,h,k) in [("scale",Sample.a,Sample.b),("alias",Sample.a,Sample.aliasA),("second",Sample.a,Sample.c)] do
    let rows := times.map fun i => s!"{i.val}\t{h.val i}\t{k.val i}"
    IO.FS.writeFile (out++"/"++name++".tsv") ("tick\tA\tB\n"++String.intercalate "\n" rows++"\n")
end CQ.Read
def main (args : List String) : IO Unit := do
  match args with
  | ["demo",dir] => CQ.Read.demo dir
  | ["compare",file,out] => let (h,k) ← CQ.Read.readPair file; CQ.Read.compare h k out
  | _ => throw (IO.userError "demo 输出目录 | compare 两股.tsv 分离证人.tsv（仅不等价时写出）")
