import ChanLab.Proved.Fin.SectorDescent.Twins

/-! 读取真实返回的索引串，逐边重算 Xidx 全窗与去尾原账。可直接传入四股逐拍报价。
    从 formal_lab/ 运行；行情与有序背景表来自冻结科研件。 -/
namespace DescentReader
open ChanLab.Fin ChanLab.Fin.SectorDescent ChanLab.Base.QueryCertificate ChanLab.Base.SegmentCut
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open ChanLab.Fin.SectorDescent.Twins
abbrev times := List.finRange 111
set_option maxRecDepth 20000
def checkIO (b : Bool) (msg : String) : IO Unit := unless b do throw (IO.userError msg)

def stockName : Fin 4 → String := fun i => #v["甲","乙","丙","丁"][i]
def pair (a b : Tree Stock) : Tree Stock :=
  .node (n:=1) (fun _ => 1/2) (fun _ => by decide +kernel) (fun i => if i=0 then a else b)
def left := pair (.leaf 0) (.leaf 1)
def right := pair (.leaf 2) (.leaf 3)
def root := pair left right
def nodes := [("根",root),("左",left),("右",right),("甲",.leaf 0),("乙",.leaf 1),("丙",.leaf 2),("丁",.leaf 3)]
def sub : Tree Stock := .node (n:=1) (fun i => if i=0 then 1 else 2)
  (fun i => by split <;> decide) (fun i => if i=0 then .leaf 2 else .leaf 3)
def tri (bump : Bool) : Tree Stock :=
  .node (n:=2) (fun i => if i=2 then 3 else if i=0 && bump then 3 else 2)
    (fun i => by split; · decide
                 split <;> decide)
    (fun i => if i=0 then .leaf 0 else if i=1 then .leaf 1 else sub)

def uniform (a : Quotes) := feed a (four (531+9/16) (531+11/16) (531+13/16) (531+15/16)) (fun _ => 0)
def edge (a : Quotes) := feed a (four 531 533 (1061/2) (1067/2)) (fun _ => 0)

abbrev BookId := Nat × Nat × Option Nat × Option Nat × List Nat
def fromRow (r : Xidx.CenterRow) : BookId := (r.start,r.stop,some r.firstTick,r.lastTick,r.zStarts)
def fromId (r : CenterId) : BookId := (r.start,r.stop,r.cover.head?.map (·.source.first),
  r.cover.getLast?.map (·.source.last),r.zSegs.map (·.source.first))
def actual (v : Quotes) :=
  let xs := times.map v
  let ss := Xidx.parse xs
  let read := fun hi => ((Xidx.book ss hi).map fromRow, Xidx.branch ss hi)
  (read (Xidx.stop xs .full),read (Xidx.stop xs .ended))

/-- 从计算返回的每个索引取相应孩子；同时校验串尾确实是返回的名字。 -/
def visited : Tree Stock → List Nat → Stock → Option (List (Tree Stock))
  | t@(.leaf n), [], nm => if n=nm then some [t] else none
  | t@(.node (n:=n) _ _ ks), k::rs,nm =>
    if h : k < n+1 then (visited (ks ⟨k,h⟩) rs nm).map (t::·) else none
  | _,_,_ => none

/-- 穷举本例的有限路径，逐节点以原生双账身份及两窗分支判同；不只比较股名或端点。 -/
def eligible (good : Tree Stock → Bool) : Tree Stock → List (List Nat × Stock)
  | t@(.leaf n) => if good t then [([],n)] else []
  | t@(.node _ _ ks) => if good t then (List.finRange _).flatMap fun i =>
      (eligible good (ks i)).map fun (r,n) => (i.val::r,n) else []

def branchTag : Option RelPos → String
  | none => "无两枢分支"
  | some .expansionUp => "向上扩展" | some .expansionDown => "向下扩展"
  | some .separatedUp => "上涨" | some .separatedDown => "下跌" | some .coresOverlap => "核重叠"

def zoneText (r : Xidx.CenterRow) :=
  s!"[{r.start},{r.stop})@{r.firstTick}:{r.lastTick.getD 0};Z={r.zStarts};核={r.zd}:{r.zg};外={r.dd}:{r.gg}"
def dumpRow (market label : String) (v : Quotes) := do
  let xs := times.map v
  let ss := Xidx.parse xs
  let ne := Xidx.stop xs .ended
  let key (z : Segment ℚ) := (if z.toSeg.dir == Dir.up then "+" else "-") ++ s!"{z.toSeg.source.first}:{z.toSeg.source.last}:" ++
    (match z.endedBy with | none => "open" | some .noGap => "noGap" | some .secondFractal => "second")
  IO.println (String.intercalate "\t" [market,label,toString (v 81),toString (v 89),toString (v 89-v 81),
    toString (Xidx.pens xs).length,toString ss.length,String.intercalate "," ((Xidx.trace xs).map key),
    String.intercalate "|" ((Xidx.book ss ss.length).map zoneText),branchTag (Xidx.fullBranch xs),
    String.intercalate "|" ((Xidx.book ss ne).map zoneText),branchTag (Xidx.branch ss ne)])

def inspect (s : PassSpec 111) (label : String) (t : Tree Stock) (f : Stock → Quotes) : IO (List Nat × Stock) := do
  checkIO (Tree.checkLeaves (fun a => times.all (fun i => 0 < f a i)) t) "成员股必须逐拍报正价"
  let some (p,n) := Tree.walk? s f t | throw (IO.userError "成员不满足共同来源票与背景，不能认证下钻")
  let some us := visited t p n | throw (IO.userError "索引串与名字不符")
  let ref := actual (t.quote f)
  for u in us do
    let v := u.quote f
    let sig := s.nativeSig v
    let real := actual v
    checkIO (real == ref && sig == s.nativeSig (t.quote f) && sig == s.pick v &&
      sig.full.map fromId == real.1.1 && sig.ended.map fromId == real.2.1) "实际路径的原生读数不符"
  IO.println s!"路径\t{label}\t{p}\t{stockName n}"
  return (p,n)

def guardRow : Atom Tick → String
  | .lt a b => s!"lt\t{a.val}\t{b.val}" | .eq a b => s!"eq\t{a.val}\t{b.val}"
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

def run (args : List String) : IO Unit := do
  let a := seed
  let some s := plan? | throw (IO.userError "参考行情不能编译三臂票")
  checkIO (s.cert.guards == observedGuards) "编译的有序守卫与科研冻件不符"
  if args == ["--guards"] then
    for g in s.cert.guards do IO.println (guardRow g)
    return
  if let [file] := args then
    let f ← fromFile file
    let _ ← inspect s "输入" root f
    for (k,t) in nodes do dumpRow "输入" k (t.quote f)
    return
  unless args.isEmpty do throw (IO.userError "用法：ReadTree.lean [四股逐拍报价.tsv]")
  checkIO (s.log.length == 1281 && s.cert.guards.length == 84 && s.lo != s.hi) "参考票规格不符"
  let o := oracle (pointBar a)
  let prog := readyQ s.init s.rule times
  let (q,b)::tail := s.log | throw (IO.userError "空票")
  let wrong := ({q with side := if q.side == .lo then .hi else .lo},b)::tail
  let extra := s.log ++ [(q,b)]
  checkIO (Prog.holds o wrong && Prog.holds o extra && (Prog.verify o prog wrong).isNone &&
    (Prog.verify o prog extra).isNone && (Prog.verify o prog s.log.dropLast).isNone) "错侧、漏问或多问被误收"
  let rejected := fun (n : Stock) => if n=0 then at89 a 530 else mixed a n
  checkIO (Prog.verify (oracle (pointBar (rejected 0))) prog s.log == some (some s.keys) &&
    (Tree.walk? s rejected root).isNone) "单独笔票不够认证结构"
  for (id,f,expected) in ([("mixed",mixed a,([1,0],2)),("swap",swapped a,([1,1],3)),
      ("uniform",uniform a,([0,0],0)),("edge",edge a,([0,1],1))] : List (String × (Stock → Quotes) × List Nat × Stock)) do
    checkIO ((← inspect s id root f) == expected) "路径与冻结样例不符"
    for (k,t) in nodes do dumpRow id k (t.quote f)
  for t in [root,left,right] do
    checkIO (times.all fun i => t.quote (mixed a) i == t.quote (swapped a) i) "两市场上两层整带应相同"
  let paths (t : Tree Stock) (f : Stock → Quotes) := eligible (fun u => actual (u.quote f) == actual (t.quote f)) t
  checkIO (paths root (mixed a) == [([1,0],2)] && paths root (swapped a) == [([1,1],3)]) "逐层可达名字应不相交"
  let cross : Stock → Quotes := fun n => mixed a (if n=1 then 3 else if n=3 then 1 else n)
  checkIO ((← inspect s "乙丁互换" root cross) == ([0,0],0) &&
    paths root cross == [([0,0],0),([1,0],2)] &&
    times.all (fun i => root.quote cross i == root.quote (mixed a) i && cross 0 i == mixed a 0 i))
    "同根同甲整带也不能决定到甲的路是否成立"
  let twice := pair left (.leaf 0)
  checkIO (actual ((mixed a) 0) == actual (twice.quote (mixed a)) && paths twice (mixed a) == [([1],0)] &&
    (← inspect s "重名" twice (mixed a)) == ([1],0)) "不能用同名叶代替指定索引"
  let px := feed a (four 531 (2123/4) (1063/2) 533) (fun _ => 0)
  for bump in [false,true] do
    let t := tri bump
    let p ← inspect s (if bump then "三叉改权" else "三叉等号") t px
    checkIO (p == (if bump then ([0],0) else ([2,1],3)) && s.delta (t.quote px) == (if bump then -1 else 0)) "三叉或等号归侧错误"
    let some us := visited t p.1 p.2 | throw (IO.userError "索引越界")
    let zds := us.map fun u => ((Xidx.book (Xidx.parse (times.map (u.quote px))) (Xidx.stop (times.map (u.quote px)) .full)).head?.map (·.zd))
    if !bump then checkIO (zds == [some 1664,some 384,some 128]) "身份相同不要求核价相同"
    IO.println s!"根差={s.delta (t.quote px)}；沿途首枢 ZD={zds}"
  IO.println "1281 问；84 个守卫逐项同序；错侧、截词、添词和仅过笔票均拒。"
end DescentReader

def main := DescentReader.run
