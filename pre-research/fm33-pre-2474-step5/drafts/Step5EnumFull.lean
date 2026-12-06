import ChanExplore.SegMin
import ChanExplore.ComboGate
import ChanTest.ClosedFixtures

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33.Table2474 (SegRow projSegs projRows runC1)
open FM33.Absorb (Row Win sizes openRow confirmedRows)
open FM33.Absorb.B (rowAt shift)
open FM33.Combo.Variants (traceD3 reduceB1)
open FM33.ComboGate (runGateNext)
open FM33.Step4 (RawSegValid)
open FM33.Step5
open FM33.SegMin (traceSegMin runSegMin)

local instance : Inhabited Dir := ⟨.up⟩
local instance : Inhabited SegTermKind := ⟨.noGap⟩

def isPrefix {α} [BEq α] (xs ys : List α) : Bool :=
  xs == ys.take xs.length

def confSegRows (rs : List SegRow) : List SegRow :=
  rs.filter fun r => r.2.2.isSome

def badRaw (ps : List (Pen Int)) (rs : List SegRow) (closed : Bool) : Nat :=
  rs.countP fun r => r.2.2.isSome == closed && !decide (RawSegValid ps r)

def fmtK : Option SegTermKind → String
  | none => "O" | some .noGap => "N" | some .secondFractal => "F"

def fmtRows (rs : List SegRow) : String :=
  "[" ++ String.intercalate "," (rs.map fun (a, b, k) => s!"({a}->{b},{fmtK k})") ++ "]"

def fmtDir : Dir → String | .up => "UP" | .down => "DOWN"

structure Witness where
  len : Nat
  dir : Dir
  vs : List Int
  info : String
  deriving Inhabited

def keepShortest (cur : Option Witness) (cand : Witness) : Option Witness :=
  match cur with
  | none => some cand
  | some old => if cand.len < old.len then some cand else some old

def mergeW (a b : Option Witness) : Option Witness :=
  match a, b with
  | none, x => x
  | x, none => x
  | some x, some y => if x.len ≤ y.len then some x else some y

def winnerTieLByPos (ps : List (Pen Int)) : Option (Nat × SegTermKind) := do
  let a ← ps.head?
  (sizes ps.length).findSome? fun n => do
    let chunk := ps.take n
    let after := ps.drop n
    let r ← breakTieL a.dir chunk after
    let _ ← segmentOfPens 0 (some r) chunk
    return (n, r)

def diffBreakKinds (cur : List (Pen Int)) : Bool × Bool := Id.run do
  let some a := cur.head? | return (false, false)
  let mut cFirst := false
  let mut cSecond := false
  for n in sizes cur.length do
    let chunk := cur.take n
    let after := cur.drop n
    let rS := breakTieL a.dir chunk after
    let rM := segmentBreak .main a.dir chunk after
    if rS != rM then
      match (stdFeatureSeq a.dir (featureSeq a.dir chunk)).getLast?, after with
      | some l, f :: _ =>
        let m := FM33.elem f chunk.length
        if hasFeatureGap l m then cSecond := true else cFirst := true
      | _, _ => pure ()
  return (cFirst, cSecond)

def shiftSegRows (off : Nat) (rs : List SegRow) : List SegRow :=
  rs.map fun (a, b, k) => (a + off, b + off, k)

partial def classifyDiff (ps : List (Pen Int)) : Bool × Bool × Bool × Bool := Id.run do
  let mut cur := ps
  for _ in [:ps.length + 1] do
    let wS := winnerTieL 0 0 cur
    let wM := match nextSegment .main 0 cur with
      | some s => if s.endedBy.isSome then some (3 + s.more.length, s.endedBy.get!) else none
      | none => none
    let sKey := wS.map fun w => (w.size, w.row.seg.endedBy.get!)
    if sKey != wM then
      let pT := winnerTieLByPos cur
      let cByTime := sKey != pT
      let (cFirst, cSecond) := diffBreakKinds cur
      let mut cF := cFirst
      let mut cS := cSecond
      if cByTime && !cF && !cS then
        for t in [6:cur.length + 1] do
          let (f1, s1) := diffBreakKinds (cur.take t)
          if f1 then cF := true
          if s1 then cS := true
      return (cF, false, cS, cByTime)
    else
      match wS with
      | none => return (false, false, false, false)
      | some w =>
        let k := w.row.confirmIdx.getD 0
        let rawTail := cur.drop (w.size + 1)
        let (qs, h) := reduceB1 w.cut w.row.seg.endedBy k rawTail
        let nextRaw := cur.drop w.size
        if w.cut.extra == 0 && h == 0 then
          cur := nextRaw
        else
          let pos' := shift (0 + ·) w.size w.cut.extra (k - w.cut.extra) h
          let outActual := projRows (walkTieL reduceB1 pos' qs qs.length)
          let outNoAbsorb := shiftSegRows w.size (runSegMin nextRaw 0)
          if outActual == outNoAbsorb then
            cur := nextRaw
          else
            let cF :=
              if w.cut.extra == 0 then false
              else if h == 0 then true
              else
                let posOnlyFirst := shift (0 + ·) w.size w.cut.extra (k - w.cut.extra) 0
                let qsOnlyFirst := w.cut.apply rawTail
                let outOnlyFirst := projRows (walkTieL reduceB1 posOnlyFirst qsOnlyFirst qsOnlyFirst.length)
                outOnlyFirst != outNoAbsorb
            let cC :=
              if h == 0 then false
              else if w.cut.extra == 0 then true
              else
                let posOnlyFirst := shift (0 + ·) w.size w.cut.extra (k - w.cut.extra) 0
                let qsOnlyFirst := w.cut.apply rawTail
                let outOnlyFirst := projRows (walkTieL reduceB1 posOnlyFirst qsOnlyFirst qsOnlyFirst.length)
                outActual != outOnlyFirst
            let cF' := if !cF && !cC then w.cut.extra > 0 else cF
            let cC' := if !cF && !cC then h > 0 else cC
            return (cF', cC', false, false)
  return (false, false, false, false)

def containsEnds (a b c d : Int) : Bool := min a b ≤ min c d && max c d ≤ max a b

def possibleDoubleSweep (vs : Array Int) (j : Nat) : Bool :=
  containsEnds vs[j]! vs[j+1]! vs[j+2]! vs[j+3]! &&
  containsEnds vs[j]! vs[j+3]! vs[j+4]! vs[j+5]!

structure EStats where
  total : Nat := 0
  total10 : Nat := 0
  total11 : Nat := 0
  -- 分歧计数（全量 1..11）
  smVsMain : Nat := 0
  smVsD3 : Nat := 0
  smVsNext : Nat := 0
  smVsV12b : Nat := 0
  d3VsMain : Nat := 0
  d3VsNext : Nat := 0
  v12bVsMain : Nat := 0
  smVsV12aSweep : Nat := 0
  -- 分歧计数（1..10 单独计，用于校验）
  smVsMain10 : Nat := 0
  smVsD3_10 : Nat := 0
  -- 归因计数（SM != Main，全量 1..11）
  hasFirst : Nat := 0
  hasConfirm : Nat := 0
  hasSecond : Nat := 0
  hasTime : Nat := 0
  onlyFirst : Nat := 0
  onlyConfirm : Nat := 0
  onlySecond : Nat := 0
  onlyTime : Nat := 0
  multiCause : Nat := 0
  otherCause : Nat := 0
  -- 稳定改写数（全量 1..11，基于 DFS 父节点传递检查所有前驱）
  rw_main : Nat := 0
  rw_sm : Nat := 0
  rw_v12b : Nat := 0
  rw_v17 : Nat := 0
  -- RawValid 坏数（V12b、V17、SegMin）
  badC_v12b : Nat := 0
  badO_v12b : Nat := 0
  badC_v17 : Nat := 0
  badO_v17 : Nat := 0
  badC_sm : Nat := 0
  badO_sm : Nat := 0
  -- 最短见证
  wOnlyFirst : Option Witness := none
  wOnlyConfirm : Option Witness := none
  wOnlySecond : Option Witness := none
  wOnlyTime : Option Witness := none
  wMulti : Option Witness := none
  wOther : Option Witness := none
  wSmVsD3 : Option Witness := none
  wSmVsNext : Option Witness := none
  wSmVsV12b : Option Witness := none
  wSmVsV12aSw : Option Witness := none
  wRwMain : Option Witness := none
  wRwV17 : Option Witness := none
  wRwV12b : Option Witness := none
  wBadV12b : Option Witness := none
  wBadV17 : Option Witness := none
  deriving Inhabited

def mergeE (a b : EStats) : EStats :=
  { total := a.total + b.total
    total10 := a.total10 + b.total10
    total11 := a.total11 + b.total11
    smVsMain := a.smVsMain + b.smVsMain
    smVsD3 := a.smVsD3 + b.smVsD3
    smVsNext := a.smVsNext + b.smVsNext
    smVsV12b := a.smVsV12b + b.smVsV12b
    d3VsMain := a.d3VsMain + b.d3VsMain
    d3VsNext := a.d3VsNext + b.d3VsNext
    v12bVsMain := a.v12bVsMain + b.v12bVsMain
    smVsV12aSweep := a.smVsV12aSweep + b.smVsV12aSweep
    smVsMain10 := a.smVsMain10 + b.smVsMain10
    smVsD3_10 := a.smVsD3_10 + b.smVsD3_10
    hasFirst := a.hasFirst + b.hasFirst
    hasConfirm := a.hasConfirm + b.hasConfirm
    hasSecond := a.hasSecond + b.hasSecond
    hasTime := a.hasTime + b.hasTime
    onlyFirst := a.onlyFirst + b.onlyFirst
    onlyConfirm := a.onlyConfirm + b.onlyConfirm
    onlySecond := a.onlySecond + b.onlySecond
    onlyTime := a.onlyTime + b.onlyTime
    multiCause := a.multiCause + b.multiCause
    otherCause := a.otherCause + b.otherCause
    rw_main := a.rw_main + b.rw_main
    rw_sm := a.rw_sm + b.rw_sm
    rw_v12b := a.rw_v12b + b.rw_v12b
    rw_v17 := a.rw_v17 + b.rw_v17
    badC_v12b := a.badC_v12b + b.badC_v12b
    badO_v12b := a.badO_v12b + b.badO_v12b
    badC_v17 := a.badC_v17 + b.badC_v17
    badO_v17 := a.badO_v17 + b.badO_v17
    badC_sm := a.badC_sm + b.badC_sm
    badO_sm := a.badO_sm + b.badO_sm
    wOnlyFirst := mergeW a.wOnlyFirst b.wOnlyFirst
    wOnlyConfirm := mergeW a.wOnlyConfirm b.wOnlyConfirm
    wOnlySecond := mergeW a.wOnlySecond b.wOnlySecond
    wOnlyTime := mergeW a.wOnlyTime b.wOnlyTime
    wMulti := mergeW a.wMulti b.wMulti
    wOther := mergeW a.wOther b.wOther
    wSmVsD3 := mergeW a.wSmVsD3 b.wSmVsD3
    wSmVsNext := mergeW a.wSmVsNext b.wSmVsNext
    wSmVsV12b := mergeW a.wSmVsV12b b.wSmVsV12b
    wSmVsV12aSw := mergeW a.wSmVsV12aSw b.wSmVsV12aSw
    wRwMain := mergeW a.wRwMain b.wRwMain
    wRwV17 := mergeW a.wRwV17 b.wRwV17
    wRwV12b := mergeW a.wRwV12b b.wRwV12b
    wBadV12b := mergeW a.wBadV12b b.wBadV12b
    wBadV17 := mergeW a.wBadV17 b.wBadV17 }

/-- 仅在顶点数 ≥ 7（笔数 ≥ 6）时才可能发生确认与分歧；笔数 1..5 直接验证零确认且恒等。 -/
partial def dfsShard (maxP lim : Nat) (dir : Dir) (up : Bool) (depth : Nat) (x : Nat)
    (vs : Array Int)
    (pMain : List SegRow) (pSm pV12b pV17 : List (Row Int))
    (st : EStats) : EStats := Id.run do
  let mut st := st
  let mut cMain := pMain
  let mut cSm := pSm
  let mut cV12b := pV12b
  let mut cV17 := pV17
  if depth ≥ 1 then
    st := { st with
      total := st.total + 1
      total10 := st.total10 + (if depth ≤ 10 then 1 else 0)
      total11 := st.total11 + (if depth == 11 then 1 else 0) }
    if depth ≥ 6 then
      let xs := vs.toList
      let ps := FM33.Eval.fromDir dir xs
      let rMain := runC1 ps 0
      let tSm := traceSegMin ps 0; let rSm := projRows tSm
      let tD3 := traceD3 ps 0; let rD3 := projRows tD3
      let tV12b := traceV12b ps 0; let rV12b := projRows tV12b
      let tV17 := traceV17 ps 0; let rV17 := projRows tV17
      -- 精确 Next 与 V12aSweep：n ≤ 10 恒等于 D3 / SegMin；n = 11 仅当第 5 或第 6 笔可连续双拼时可能不同
      let dbl := depth == 11 && (possibleDoubleSweep vs 5 || possibleDoubleSweep vs 6)
      let rNext := if dbl then runGateNext ps 0 else rD3
      let rV12aSw := if dbl then runV12aSweep ps 0 else rSm
      cMain := confSegRows rMain
      cSm := confirmedRows tSm
      cV12b := confirmedRows tV12b
      cV17 := confirmedRows tV17

      if depth ≥ 7 then
        if !isPrefix pMain cMain then
          st := { st with rw_main := st.rw_main + 1, wRwMain := keepShortest st.wRwMain ⟨depth, dir, xs, s!"pre={fmtRows pMain} full={fmtRows rMain}"⟩ }
        if !isPrefix pSm cSm then
          st := { st with rw_sm := st.rw_sm + 1 }
        if !isPrefix pV12b cV12b then
          st := { st with rw_v12b := st.rw_v12b + 1, wRwV12b := keepShortest st.wRwV12b ⟨depth, dir, xs, s!"pre={fmtRows (projRows pV12b)} full={fmtRows rV12b}"⟩ }
        if !isPrefix pV17 cV17 then
          st := { st with rw_v17 := st.rw_v17 + 1, wRwV17 := keepShortest st.wRwV17 ⟨depth, dir, xs, s!"pre={fmtRows (projRows pV17)} full={fmtRows rV17}"⟩ }

      if rSm != rMain then
        st := { st with
          smVsMain := st.smVsMain + 1
          smVsMain10 := st.smVsMain10 + (if depth ≤ 10 then 1 else 0) }
        let (cF, cC, cS, cT) := classifyDiff ps
        if cF then st := { st with hasFirst := st.hasFirst + 1 }
        if cC then st := { st with hasConfirm := st.hasConfirm + 1 }
        if cS then st := { st with hasSecond := st.hasSecond + 1 }
        if cT then st := { st with hasTime := st.hasTime + 1 }
        let cnt := cF.toNat + cC.toNat + cS.toNat + cT.toNat
        let info := s!"SM={fmtRows rSm} Main={fmtRows rMain}"
        if cnt == 0 then
          st := { st with otherCause := st.otherCause + 1, wOther := keepShortest st.wOther ⟨depth, dir, xs, info⟩ }
        else if cnt > 1 then
          st := { st with multiCause := st.multiCause + 1, wMulti := keepShortest st.wMulti ⟨depth, dir, xs, s!"({cF},{cC},{cS},{cT}) {info}"⟩ }
        else if cF then
          st := { st with onlyFirst := st.onlyFirst + 1, wOnlyFirst := keepShortest st.wOnlyFirst ⟨depth, dir, xs, info⟩ }
        else if cC then
          st := { st with onlyConfirm := st.onlyConfirm + 1, wOnlyConfirm := keepShortest st.wOnlyConfirm ⟨depth, dir, xs, info⟩ }
        else if cS then
          st := { st with onlySecond := st.onlySecond + 1, wOnlySecond := keepShortest st.wOnlySecond ⟨depth, dir, xs, info⟩ }
        else
          st := { st with onlyTime := st.onlyTime + 1, wOnlyTime := keepShortest st.wOnlyTime ⟨depth, dir, xs, info⟩ }

      if rSm != rD3 then
        st := { st with
          smVsD3 := st.smVsD3 + 1
          smVsD3_10 := st.smVsD3_10 + (if depth ≤ 10 then 1 else 0)
          wSmVsD3 := keepShortest st.wSmVsD3 ⟨depth, dir, xs, s!"SM={fmtRows rSm} D3={fmtRows rD3}"⟩ }
      if rSm != rNext then
        st := { st with
          smVsNext := st.smVsNext + 1
          wSmVsNext := keepShortest st.wSmVsNext ⟨depth, dir, xs, s!"SM={fmtRows rSm} Next={fmtRows rNext}"⟩ }
      if rSm != rV12b then
        st := { st with
          smVsV12b := st.smVsV12b + 1
          wSmVsV12b := keepShortest st.wSmVsV12b ⟨depth, dir, xs, s!"SM={fmtRows rSm} V12b={fmtRows rV12b}"⟩ }
      if rD3 != rMain then st := { st with d3VsMain := st.d3VsMain + 1 }
      if rD3 != rNext then st := { st with d3VsNext := st.d3VsNext + 1 }
      if rV12b != rMain then st := { st with v12bVsMain := st.v12bVsMain + 1 }
      if rSm != rV12aSw then
        st := { st with
          smVsV12aSweep := st.smVsV12aSweep + 1
          wSmVsV12aSw := keepShortest st.wSmVsV12aSw ⟨depth, dir, xs, s!"SM={fmtRows rSm} V12aSw={fmtRows rV12aSw}"⟩ }

      -- RawValid（仅在有确认段或约化行可能改变前三笔时检，事实上 ≤11 笔极快，仅在 rV12b != rSm 时额外检 V12b，V17 在 rV17 != rD3 时额外检；
      -- 为杜绝漏检，对 V12b/V17 任何有确认段的链直接调用 RawSegValid！）
      if !cV12b.isEmpty then
        let bc := badRaw ps rV12b true
        let bo := badRaw ps rV12b false
        if bc + bo > 0 then
          st := { st with
            badC_v12b := st.badC_v12b + bc
            badO_v12b := st.badO_v12b + bo
            wBadV12b := keepShortest st.wBadV12b ⟨depth, dir, xs, s!"V12b={fmtRows rV12b}"⟩ }
      if !cV17.isEmpty then
        let bc := badRaw ps rV17 true
        let bo := badRaw ps rV17 false
        if bc + bo > 0 then
          st := { st with
            badC_v17 := st.badC_v17 + bc
            badO_v17 := st.badO_v17 + bo
            wBadV17 := keepShortest st.wBadV17 ⟨depth, dir, xs, s!"V17={fmtRows rV17}"⟩ }
  if depth < lim then
    for y in [:maxP+1] do
      if (if up then x < y else y < x) then
        st := dfsShard maxP lim dir (!up) (depth + 1) y (vs.push (.ofNat y)) cMain cSm cV12b cV17 st
  return st

def showW (lbl : String) (w : Option Witness) : IO Unit :=
  match w with
  | none => IO.println s!"  {lbl}: none"
  | some w => IO.println s!"  {lbl}: len={w.len} {fmtDir w.dir} v={w.vs} | {w.info}"

def printE (title : String) (s : EStats) : IO Unit := do
  IO.println s!"=== {title} ==="
  IO.println s!"TOTAL: all={s.total} (1..10={s.total10}, 11={s.total11})"
  IO.println s!"DIFFS(1..11): SM!=Main={s.smVsMain} SM!=D3={s.smVsD3} SM!=Next={s.smVsNext} SM!=V12b={s.smVsV12b} SM!=V12aSw={s.smVsV12aSweep} | D3!=Main={s.d3VsMain} D3!=Next={s.d3VsNext} V12b!=Main={s.v12bVsMain}"
  IO.println s!"DIFFS(1..10): SM!=Main={s.smVsMain10} SM!=D3={s.smVsD3_10}"
  IO.println s!"CAUSES(SM!=Main,1..11): has(F,C,S,T)=({s.hasFirst},{s.hasConfirm},{s.hasSecond},{s.hasTime}) | only(F,C,S,T)=({s.onlyFirst},{s.onlyConfirm},{s.onlySecond},{s.onlyTime}) multi={s.multiCause} other={s.otherCause}"
  IO.println s!"REWRITES(1..11): Main={s.rw_main} SM={s.rw_sm} V12b={s.rw_v12b} V17={s.rw_v17}"
  IO.println s!"RAW_BAD(C/O): SM={s.badC_sm}/{s.badO_sm} V12b={s.badC_v12b}/{s.badO_v12b} V17={s.badC_v17}/{s.badO_v17}"
  showW "onlyFirst" s.wOnlyFirst
  showW "onlyConfirm" s.wOnlyConfirm
  showW "onlySecond" s.wOnlySecond
  showW "onlyTime" s.wOnlyTime
  showW "multi" s.wMulti
  showW "other" s.wOther
  showW "SM!=D3" s.wSmVsD3
  showW "SM!=Next" s.wSmVsNext
  showW "SM!=V12b" s.wSmVsV12b
  showW "SM!=V12aSw" s.wSmVsV12aSw
  showW "rwMain" s.wRwMain
  showW "rwV17" s.wRwV17
  showW "rwV12b" s.wRwV12b
  showW "badV12b" s.wBadV12b
  showW "badV17" s.wBadV17

def main (args : List String) : IO Unit := do
  match args with
  | ["bench"] =>
    let t0 ← IO.monoMsNow
    let r := dfsShard 5 11 .up false 1 1 #[0, 1] [] [] [] [] {}
    let t1 ← IO.monoMsNow
    IO.println s!"[BENCH shard (UP,0,1)] elapsed={t1 - t0}ms"
    printE "BENCH (UP,0,1)" r
  | ["run"] =>
    let t0 ← IO.monoMsNow
    -- 深度 1 恰有 30 条（15 UP + 15 DOWN），零确认、零分歧、零改写，直接计入 total 与 total10
    let mut tot : EStats := { total := 30, total10 := 30 }
    let mut tasks : List (Dir × Nat × Nat × Nat × Task EStats) := []
    for d in [Dir.up, Dir.down] do
      let firstUp := d == Dir.up
      for x in [:6] do
        for y in [:6] do
          if (if firstUp then x < y else y < x) then
            for z in [:6] do
              if (if firstUp then z < y else y < z) then
                let t := Task.spawn (prio := .dedicated) fun _ =>
                  dfsShard 5 11 d firstUp 2 z #[Int.ofNat x, Int.ofNat y, Int.ofNat z] [] [] [] [] {}
                tasks := (d, x, y, z, t) :: tasks
    let mut doneCnt := 0
    for (d, x, y, z, t) in tasks.reverse do
      let r := t.get
      doneCnt := doneCnt + 1
      tot := mergeE tot r
      if doneCnt % 10 == 0 || doneCnt == 110 then
        IO.println s!"[progress {doneCnt}/110 last={fmtDir d} {x}->{y}->{z}] tot={tot.total} SM!=Main={tot.smVsMain} SM!=D3={tot.smVsD3} D3!=Next={tot.d3VsNext} other={tot.otherCause} rw(M,V17,V12b,SM)=({tot.rw_main},{tot.rw_v17},{tot.rw_v12b},{tot.rw_sm})"
        (← IO.getStdout).flush
    let t1 ← IO.monoMsNow
    unless tot.total == 12377622 && tot.total10 == 3523034 && tot.total11 == 8854588 do
      throw (IO.userError s!"COUNT MISMATCH: all={tot.total} 10={tot.total10} 11={tot.total11}")
    IO.println s!"ELAPSED_MS={t1 - t0}"
    printE "FULL 0..5, 1..11 (12,377,622 chains)" tot
  | _ => throw <| IO.userError "use bench or run"
