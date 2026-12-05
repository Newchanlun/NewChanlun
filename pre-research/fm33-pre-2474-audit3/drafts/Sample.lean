import ChanTest.ComboHullEnum
open Chan.Defs.Base Chan.Defs.Alt FM33.Table2474.ComboHullEnum

def compareSample (args : List String) : IO Unit := do
  let data ← IO.FS.readFile (args.headD "")
  for d in [Dir.up, Dir.down] do
    let mut stats : Stats := {}
    let mut total := 0
    let mut mism := 0
    let mut rawReject := 0
    let mut rows := 0
    for ln in data.splitOn "\n" do
      if ln.isEmpty then continue
      let v := (ln.splitOn " ").map fun s => s.toInt!
      let v := if d == .up then v else v.map (5 - ·)
      let ps := FM33.Eval.fromDir d v
      let mut n := 0
      let mut m := 0
      for r in FM33.Combo.traceB81 ps 0 do
        let a := r.seg.firstPen
        let b := r.endVertex
        let vs := (v.drop a).take (b-a+1)
        rows := rows+1
        if (segmentOfPens a r.seg.endedBy ((ps.drop a).take (b-a))).isNone then rawReject := rawReject+1
        if r.seg.endedBy.isSome then
          n := n+1
          if vs.min? != some r.seg.toSeg.range.lo || vs.max? != some r.seg.toSeg.range.hi then m := m+1
      let s := assess d {} v
      unless s.totalChains == 1 && s.invalid == 0 && s.noneActual == 0 && s.confirmedSegs == n && s.mismatchConfSegs == m do
        throw (IO.userError s!"计数不同 {v}")
      total := total+n
      mism := mism+m
      stats := stats.merge s
    IO.println s!"起笔向上={d == .up} 链={stats.totalChains} 已确认段={total} 差异={mism} 第一种={stats.mismatchConfNoGap} 第二种={stats.mismatchConfSecondFrac} 原切片构造失败={rawReject}/{rows}"

#eval compareSample ["../tmp/sample.txt"]
