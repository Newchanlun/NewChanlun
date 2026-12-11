import ChanLab.Proved.Base.QueryCertificate

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order ChanLab.Base.QueryCertificate

private def err {α : Type} (s : String) : IO α := throw (IO.userError s)
private def need {α : Type} (m : Option α) (s : String) : IO α :=
  match m with | none => err s | some x => pure x
private def receiptLines (s : String) := (s.trimAscii.toString.splitOn "\n").filter (· != "")

-- 每条报价记录占一拍；只去掉最后一个行终止符产生的分隔项。
private def barLines (s : String) : List String :=
  if s.isEmpty then [] else
    let rows := (s.replace "\r\n" "\n").splitOn "\n"
    if s.endsWith "\n" then rows.dropLast else rows

private def readBar (s : String) (lineNo : Nat) : IO (Bar Int) := do
  let [a,b] := s.splitOn "\t" | err s!"报价第 {lineNo} 行须有两列：低价、高价"
  let l ← need a.toInt? s!"报价第 {lineNo} 行：低价不是整数"
  let h ← need b.toInt? s!"报价第 {lineNo} 行：高价不是整数"
  if ok : l ≤ h then return ⟨l,h,ok⟩ else err s!"报价第 {lineNo} 行：低价大于高价"
private def emit {n : Nat} (a : Query (Fin n) × Bool) : String :=
  let (q,b) := a
  String.intercalate "\t" [if q.side == .lo then "lo" else "hi",if q.op == .lt then "<" else "<=",
    toString q.lhs.val,toString q.rhs.val,if b then "1" else "0"]
private def idx (n : Nat) (s : String) : IO (Fin n) := do
  let i ← need s.toNat? "下标不是自然数"
  if h : i < n then return ⟨i,h⟩ else err "下标越过当前已见窗口"
private def readGuard (n : Nat) (s : String) : IO (Query (Fin n) × Bool) := do
  let [side,op,i,j,b] := s.splitOn "\t" | err "守卫应有五列"
  let side ← match side with | "hi" => pure Side.hi | "lo" => pure .lo | _ => err "端点须为 lo/hi"
  let op ← match op with | "<" => pure Test.lt | "<=" => pure .le | _ => err "比较须为 < 或 <="
  let ans ← match b with | "1" => pure true | "0" => pure false | _ => err "答案须为 0/1"
  return (⟨side,op,← idx n i,← idx n j⟩,ans)

private def readPenRule (r : String) : IO PenRule := do
  match r with
  | "old" => pure oldPenRule
  | "new" => pure newPenRule
  | "six" => pure sixBarPenRule
  | "old-disjoint" => pure (disjointFractalPenRule oldPenRule)
  | _ => err "笔规须为 old、new、six 或 old-disjoint"

def main (args : List String) : IO UInt32 := do
  let (mode,d,r,f,receipt) ← match args with
    | ["issue-fractals",d,f] => pure ("issue-fractals",d,"fractals",f,"")
    | ["check-fractals",d,f,g] => pure ("check-fractals",d,"fractals",f,g)
    | ["issue",d,r,f] => pure ("issue",d,r,f,"")
    | ["check",d,r,f,g] => pure ("check",d,r,f,g)
    | _ => err "用法：issue up|down old|new|six|old-disjoint 带.tsv，或 check 同参数 带.tsv 回执.tsv"
  let dir ← match d with | "up" => pure Dir.up | "down" => pure .down | _ => err "方向须为 up/down"
  let p : InitIncludePolicy := ⟨dir⟩
  let xs ← (barLines (← IO.FS.readFile f)).zipIdx.mapM fun (s,i) => readBar s (i+1)
  let hdr := String.intercalate "\t" ["QCert-1",toString xs.length,d,r]
  if mode = "issue-fractals" then
    IO.println hdr
    for e in issueFractals p xs do IO.println (emit e)
  else if mode = "issue" then
    let rule ← readPenRule r
    let some log := issuePens p rule xs |
      IO.eprintln "不适用：有相邻候选不成笔，须由原生选笔器处理"; return 3
    IO.println hdr
    for e in log do IO.println (emit e)
  else
    let hd::xslog := receiptLines (← IO.FS.readFile receipt) | err "缺回执头"
    if hd != hdr then IO.eprintln "拒收：版本、长度、初始方向或笔规不同"; return 2
    let log ← xslog.mapM (readGuard xs.length)
    if mode = "check-fractals" then
      let some fs := consumeFractals p xs log | IO.eprintln "拒收：分型回执不符"; return 2
      IO.println "极性\t三根窗起拍\t三根窗止拍\t极值拍"
      for pivot in fs do
        IO.println (String.intercalate "\t" [if pivot.kind == .top then "top" else "bottom",
          toString pivot.source.first,toString pivot.source.last,toString pivot.extremeAt])
      return 0
    let rule ← readPenRule r
    match consumePens p rule xs log with
    | none => IO.eprintln "拒收：源比较、回执路径或相邻成笔条件不符"; return 2
    | some ps =>
      IO.println "方向\t原始起拍\t原始止拍"
      for pen in ps do
        IO.println (String.intercalate "\t" [if pen.dir == .up then "up" else "down",
          toString pen.source.first,toString pen.source.last])
  return 0
