import ChanLab.Proved.Base.SegmentCertificate

/-! 用同一张笔票比较两个等长目标；直接对照原生编辑和完整原生段表。 -/
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open ChanLab.Base.QueryCertificate ChanLab.Base.SegmentCertificate
set_option maxRecDepth 10000

private abbrev Quotes := Fin 111 → Int
-- 科研冻件 fixtures/531.txt 的逐拍点价。之后的改价不改变拍号。
private def seed : Vector Int 111 := #v[
  81,80,134,188,242,296,260,224,188,152,206,260,314,368,323,278,233,188,218,248,278,308,
  263,218,173,128,185,242,299,356,318,280,242,204,261,318,375,432,378,324,270,216,252,288,
  324,360,306,252,198,144,237,330,423,516,454,392,330,268,361,454,547,640,607,574,541,508,
  530,552,574,596,563,530,497,464,515,566,617,668,634,600,566,532,583,634,685,736,682,628,
  574,531,556,592,628,664,610,556,502,448,511,574,637,700,658,616,574,532,595,658,721,784,783]
private def bars (v : Quotes) := (List.finRange 111).map fun i => (⟨v i,v i,le_rfl⟩ : Bar Int)
private def pol : InitIncludePolicy := ⟨.up⟩
private def need {α : Type} (x : Option α) (why : String) : IO α :=
  match x with | some a => pure a | none => throw (IO.userError why)
private def check (b : Bool) (why : String) : IO Unit :=
  unless b do throw (IO.userError why)
private def display (d : Dir) := if d == .up then "↑" else "↓"
private def readOne (tag : String) (v : Quotes) (pen : Receipt 111) (word : EditWord 111)
    (ranks : RankTicket (Fin 111)) (expectedDrop expectedSegments : Nat) : IO Unit := do
  let xs := bars v
  let ps := parsePens oldPenRule (klineNormalize pol xs)
  let (after,drop) := editConfirmOnce 2 ((ps.drop 18).take 5)
  let (rows,n) ← need (consumeEdit pol oldPenRule xs pen 18 5 2 word) "局部词被拒"
  check (rows == after.map nativeRow && n == drop && drop == expectedDrop) "工作笔身份或净删数不符"
  let ss ← need (consumeTrace pol oldPenRule xs pen ranks .main 0) "价档票被拒"
  check (ss == segmentTrace .main ps 0 && ss.length == expectedSegments) "与目标整张原生段表不符"
  let showRows := rows.map fun (d,s) => s!"{display d}[{s.first},{s.last}]"
  IO.println s!"{tag}：价81={v 81}，价89={v 89}；{String.intercalate " " showRows}，净删 {n}；{ss.length} 段"
  for s in ss do
    let t := s.toSeg
    let mode := match s.endedBy with | none => "开放" | some .noGap => "无缺口" | some .secondFractal => "第二分型"
    IO.println s!"  {display t.dir}[{t.source.first},{t.source.last}] 笔[{s.penSpan.first},{s.penSpan.last}] {mode}"

set_option maxHeartbeats 1500000 in
def main : IO Unit := do
  let a : Quotes := seed.get
  let b : Quotes := fun i => if i == 89 then 532 else a i
  let pen ← need (issuePens pol oldPenRule (bars a)) "参考带不在原笔出票域"
  let wa ← need (issueEdit pol oldPenRule (bars a) pen 18 5 2) "缺左侧词"
  let wb ← need (issueEdit pol oldPenRule (bars b) pen 18 5 2) "缺等号词"
  let orderEnds : EditWord 111 := [(((.lo,81),(.hi,85)),true),(((.lo,89),(.hi,93)),true)]
  let lows : BoundQ (Fin 111) := ((.lo,81),(.lo,89))
  let highs : BoundQ (Fin 111) := ((.hi,93),(.hi,85))
  check (wa == orderEnds ++ [(lows,false)] && wb == orderEnds ++ [(lows,true),(highs,true)])
    "低端未含应在第三问停止；等低价还须核高端"
  let za ← need (issueRanks pol oldPenRule (bars a) pen) "缺左侧价档"
  let zb ← need (issueRanks pol oldPenRule (bars b) pen) "缺等号价档"
  -- 两条目标第 89 拍同为 535；核准的词和价档均来自平移前的带。
  let left : Quotes := fun i => a i + 4
  let tied : Quotes := fun i => b i + 3
  readOne "低端未含" left pen wa za 0 7
  readOne "低端相等" tied pen wb zb 2 5
  let accept := fun (v : Quotes) (w : EditWord 111) => consumeEdit pol oldPenRule (bars v) pen 18 5 2 w
  check ((accept left wb).isNone && (accept tied wa).isNone) "误收另一条短路路径"
  check ((accept tied wb.dropLast).isNone) "误收漏掉高端的一问"
  let wrongSide : EditWord 111 := wb.map fun (((s,i),y),ans) =>
    (((if s == .lo then .hi else .lo,i),y),ans)
  check (Prog.holds (leOracle (bars tied).get) wrongSide && (accept tied wrongSide).isNone)
    "点价各题真值虽对，仍须拒收错侧的问题"
  check ((consumeEdit pol oldPenRule (bars tied) pen.dropLast 18 5 2 wb).isNone) "误收缺题的原笔票"
  check ((consumeTrace pol oldPenRule (bars tied) pen za .main 0).isNone) "误收左侧价档模型"
  let high : Quotes := fun i => if i == 93 then 737 else b i
  let wh ← need (issueEdit pol oldPenRule (bars high) pen 18 5 2) "高端对照应在原笔域"
  let zh ← need (issueRanks pol oldPenRule (bars high) pen) "缺高端对照价档"
  check (wh == orderEnds ++ [(lows,true),(highs,false)]) "未区分高端溢出"
  check ((accept high wb).isNone) "低端相等但高端溢出，误签并入"
  readOne "高端溢出" high pen wh zh 0 5
  IO.println "交叉词、漏问、错侧、错误笔票和不合的价档均拒收。"
