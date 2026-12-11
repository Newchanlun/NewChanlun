import Boundary

open QSC QSC.Markets QCert QCert.Selected
private def err (s : String) : IO α := throw (IO.userError s)
private def getNum (s : String) : IO ℚ := do
  match s.trimAscii.toString.splitOn "/" with
  | [n] =>
    let some x := n.toInt? | err "报价不是整数或分数"
    return x
  | [n,d] =>
    let some x := n.toInt? | err "分子不是整数"
    let some den := d.toNat? | err "分母须为正整数"
    if den == 0 then err "分母须为正整数" else return (x : ℚ) / den
  | _ => err "每行只能有一个报价"
private def display (s : Signature) : IO Unit := do
  IO.println "段：方向、源闭跨度、原笔闭跨度、结束方式"
  for r in s.trace do
    let t := match r.endedBy with | none => "开放" | some .noGap => "noGap" | some .secondFractal => "secondFractal"
    IO.println s!"{if r.segment.dir == .up then "上" else "下"}\t{r.segment.source.first}..{r.segment.source.last}\t{r.firstPen}..{r.lastPen}\t{t}"
  for (name,h) in [("全窗",s.full),("限已确认前缀",s.ended)] do
    let idir (x : SegId) := s!"{if x.dir == .up then "上" else "下"}:{x.source.first}..{x.source.last}"
    IO.println s!"{name}：{h.rows.length} 枢；{(h.branch.map branchName).getD "无恰两枢分支"}"
    for c in h.rows do
      IO.println s!"  [{c.start},{c.stop}) 覆盖 {String.intercalate "," (c.cover.map idir)}；Z段 {String.intercalate "," (c.zSegs.map idir)}"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["fixture","free"] =>
    for j in times do IO.println (variant 309 j)
    return 0
  | ["fixture",tag] =>
    let q ← getNum tag
    for j in times do IO.println (at89 q j)
    return 0
  | [mode,path] =>
    let text ← IO.FS.readFile path
    let xs ← (text.trimAscii.toString.splitOn "\n").mapM getNum
    if h : xs.length = 111 then
      let v : Quotes := fun i => xs.get (i.cast h.symm)
      let out ← match mode with
        | "threshold" => pure (select v)
        | "invariant" => pure (if check v then some wanted else none)
        | _ => err "用法：threshold | invariant 报价文件；或 fixture 第89拍价格"
      match out with
      | some s => display s; return 0
      | none => IO.eprintln "拒签：目标不在本补票的核准域内"; return 2
    else IO.eprintln s!"拒签：窗口要求恰有 111 拍，实际 {xs.length}"; return 2
  | _ => err "用法：threshold | invariant 报价文件；或 fixture 第89拍价格"
