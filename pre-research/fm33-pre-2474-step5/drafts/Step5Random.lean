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

local instance : Inhabited Dir := ⟨.up⟩
local instance : Inhabited SegTermKind := ⟨.noGap⟩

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

/-- 按位置选候选但用 `breakTieL`（用于拆分成因 4 与成因 1/3）。 -/
def winnerTieLByPos (ps : List (Pen Int)) : Option (Nat × SegTermKind) := do
  let a ← ps.head?
  (sizes ps.length).findSome? fun n => do
    let chunk := ps.take n
    let after := ps.drop n
    let r ← breakTieL a.dir chunk after
    let _ ← segmentOfPens 0 (some r) chunk
    return (n, r)

/-- 单步检查 `cur` 上 `breakTieL` 与 `segmentBreak .main` 的分歧归因（分 `.noGap` 与 `.secondFractal`）。 -/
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

/-- 精确归因：对任意 `runSegMin ps 0 ≠ runC1 ps 0`，定位首处因果分离步，返回
`(cFirst, cConfirm, cSecondOrder, cByTime)` 四位因果标志。 -/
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
      -- 若仅在严格前缀上因成因 1/3 改变了确认时刻从而让 byTime 不同，此处也会被 cByTime 标出；
      -- 进一步检查 byTime(segmentBreak .main) 以防漏标前缀上的 cFirst/cSecond
      let mut cF := cFirst
      let mut cS := cSecond
      if cByTime && !cF && !cS then
        -- 检查在各前缀上是否存在 breakTieL != segmentBreak .main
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
          -- 反事实因果检验：检查该步的约化是否真的改变了最终输出
          let pos' := shift (0 + ·) w.size w.cut.extra (k - w.cut.extra) h
          let outActual := FM33.Table2474.projRows (walkTieL reduceB1 pos' qs qs.length)
          let outNoAbsorb := shiftSegRows w.size (runSegMin nextRaw 0)
          if outActual == outNoAbsorb then
            -- 该步约化未改变后续划分（无害），继续往后找真正因果分离步
            cur := nextRaw
          else
            let cF :=
              if w.cut.extra == 0 then false
              else if h == 0 then true
              else
                -- 同时发生首笔并入与确认笔并入：分别反事实检验
                let posOnlyFirst := shift (0 + ·) w.size w.cut.extra (k - w.cut.extra) 0
                let qsOnlyFirst := w.cut.apply rawTail
                let outOnlyFirst := FM33.Table2474.projRows (walkTieL reduceB1 posOnlyFirst qsOnlyFirst qsOnlyFirst.length)
                outOnlyFirst != outNoAbsorb
            let cC :=
              if h == 0 then false
              else if w.cut.extra == 0 then true
              else
                let posOnlyFirst := shift (0 + ·) w.size w.cut.extra (k - w.cut.extra) 0
                let qsOnlyFirst := w.cut.apply rawTail
                let outOnlyFirst := FM33.Table2474.projRows (walkTieL reduceB1 posOnlyFirst qsOnlyFirst qsOnlyFirst.length)
                outActual != outOnlyFirst
            -- 兜底防止罕见对称抵消导致两者都假
            let cF' := if !cF && !cC then w.cut.extra > 0 else cF
            let cC' := if !cF && !cC then h > 0 else cC
            return (cF', cC', false, false)
  return (false, false, false, false)

structure RStats where
  total : Nat := 0
  -- 分歧计数
  smVsMain : Nat := 0
  smVsD3 : Nat := 0
  smVsNext : Nat := 0
  smVsV12b : Nat := 0
  d3VsMain : Nat := 0
  d3VsNext : Nat := 0
  v12bVsMain : Nat := 0
  smVsV12aSweep : Nat := 0
  -- 归因计数（对 SegMin ≠ Main_C1）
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
  -- B 项：RawValid（已确认/开放）坏数
  badC_sm : Nat := 0
  badO_sm : Nat := 0
  badC_v12b : Nat := 0
  badO_v12b : Nat := 0
  badC_v12aSw : Nat := 0
  badO_v12aSw : Nat := 0
  badC_v2 : Nat := 0
  badO_v2 : Nat := 0
  badC_v4 : Nat := 0
  badO_v4 : Nat := 0
  badC_v10 : Nat := 0
  badO_v10 : Nat := 0
  badC_v13 : Nat := 0
  badO_v13 : Nat := 0
  badC_v17 : Nat := 0
  badO_v17 : Nat := 0
  badC_v14s : Nat := 0
  badO_v14s : Nat := 0
  -- B 项：延拓稳定改写数（n-1 → n）
  rw_main : Nat := 0
  rw_sm : Nat := 0
  rw_v12b : Nat := 0
  rw_v12aSw : Nat := 0
  rw_v2 : Nat := 0
  rw_v4 : Nat := 0
  rw_v10 : Nat := 0
  rw_v13 : Nat := 0
  rw_v17 : Nat := 0
  rw_v14s : Nat := 0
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
  wBadV2 : Option Witness := none
  wBadV4 : Option Witness := none
  wBadV10 : Option Witness := none
  wBadV17 : Option Witness := none
  deriving Inhabited

def mergeW (a b : Option Witness) : Option Witness :=
  match a, b with
  | none, x => x
  | x, none => x
  | some x, some y => if x.len ≤ y.len then some x else some y

def mergeS (a b : RStats) : RStats :=
  { total := a.total + b.total
    smVsMain := a.smVsMain + b.smVsMain
    smVsD3 := a.smVsD3 + b.smVsD3
    smVsNext := a.smVsNext + b.smVsNext
    smVsV12b := a.smVsV12b + b.smVsV12b
    d3VsMain := a.d3VsMain + b.d3VsMain
    d3VsNext := a.d3VsNext + b.d3VsNext
    v12bVsMain := a.v12bVsMain + b.v12bVsMain
    smVsV12aSweep := a.smVsV12aSweep + b.smVsV12aSweep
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
    badC_sm := a.badC_sm + b.badC_sm, badO_sm := a.badO_sm + b.badO_sm
    badC_v12b := a.badC_v12b + b.badC_v12b, badO_v12b := a.badO_v12b + b.badO_v12b
    badC_v12aSw := a.badC_v12aSw + b.badC_v12aSw, badO_v12aSw := a.badO_v12aSw + b.badO_v12aSw
    badC_v2 := a.badC_v2 + b.badC_v2, badO_v2 := a.badO_v2 + b.badO_v2
    badC_v4 := a.badC_v4 + b.badC_v4, badO_v4 := a.badO_v4 + b.badO_v4
    badC_v10 := a.badC_v10 + b.badC_v10, badO_v10 := a.badO_v10 + b.badO_v10
    badC_v13 := a.badC_v13 + b.badC_v13, badO_v13 := a.badO_v13 + b.badO_v13
    badC_v17 := a.badC_v17 + b.badC_v17, badO_v17 := a.badO_v17 + b.badO_v17
    badC_v14s := a.badC_v14s + b.badC_v14s, badO_v14s := a.badO_v14s + b.badO_v14s
    rw_main := a.rw_main + b.rw_main
    rw_sm := a.rw_sm + b.rw_sm
    rw_v12b := a.rw_v12b + b.rw_v12b
    rw_v12aSw := a.rw_v12aSw + b.rw_v12aSw
    rw_v2 := a.rw_v2 + b.rw_v2
    rw_v4 := a.rw_v4 + b.rw_v4
    rw_v10 := a.rw_v10 + b.rw_v10
    rw_v13 := a.rw_v13 + b.rw_v13
    rw_v17 := a.rw_v17 + b.rw_v17
    rw_v14s := a.rw_v14s + b.rw_v14s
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
    wBadV2 := mergeW a.wBadV2 b.wBadV2
    wBadV4 := mergeW a.wBadV4 b.wBadV4
    wBadV10 := mergeW a.wBadV10 b.wBadV10
    wBadV17 := mergeW a.wBadV17 b.wBadV17 }

def nextSeed (s : Nat) : Nat := (48271 * s) % 2147483647

def genRandom (seed : Nat) (n : Nat) (maxP : Nat) (firstUp : Bool) : Nat × List Int := Id.run do
  let mut s := nextSeed seed
  let mut x := if firstUp then s % maxP else 1 + (s % maxP)
  let mut rev : List Int := [Int.ofNat x]
  let mut up := firstUp
  for _ in [:n] do
    s := nextSeed s
    let y :=
      if up then
        let span := maxP - x
        x + 1 + (s % span)
      else
        s % x
    x := y
    up := !up
    rev := Int.ofNat x :: rev
  return (s, rev.reverse)

def evalChain (dir : Dir) (xs : List Int) (st : RStats) : RStats := Id.run do
  let ps := FM33.Eval.fromDir dir xs
  let pp := ps.take (ps.length - 1)
  let n := ps.length
  let mut st := { st with total := st.total + 1 }

  let rMain := runC1 ps 0
  let rD3 := projRows (traceD3 ps 0)
  let rNext := runGateNext ps 0
  let tSm := traceSegMin ps 0; let rSm := projRows tSm
  let tV12b := traceV12b ps 0; let rV12b := projRows tV12b
  let tV12aSw := traceV12aSweep ps 0; let rV12aSw := projRows tV12aSw
  let tV2 := traceV2 ps 0; let rV2 := projRows tV2
  let tV4 := traceV4 ps 0; let rV4 := projRows tV4
  let tV10 := traceV10 ps 0; let rV10 := projRows tV10
  let tV13 := traceV13 ps 0; let rV13 := projRows tV13
  let tV17 := traceV17 ps 0; let rV17 := projRows tV17
  let tV14s := traceV14Strict ps 0; let rV14s := projRows tV14s

  -- 分歧计数与见证
  if rSm != rMain then
    st := { st with smVsMain := st.smVsMain + 1 }
    let (cF, cC, cS, cT) := classifyDiff ps
    if cF then st := { st with hasFirst := st.hasFirst + 1 }
    if cC then st := { st with hasConfirm := st.hasConfirm + 1 }
    if cS then st := { st with hasSecond := st.hasSecond + 1 }
    if cT then st := { st with hasTime := st.hasTime + 1 }
    let cnt := cF.toNat + cC.toNat + cS.toNat + cT.toNat
    let info := s!"SM={fmtRows rSm} Main={fmtRows rMain}"
    if cnt == 0 then
      st := { st with otherCause := st.otherCause + 1, wOther := keepShortest st.wOther ⟨n, dir, xs, info⟩ }
    else if cnt > 1 then
      st := { st with multiCause := st.multiCause + 1, wMulti := keepShortest st.wMulti ⟨n, dir, xs, s!"({cF},{cC},{cS},{cT}) {info}"⟩ }
    else if cF then
      st := { st with onlyFirst := st.onlyFirst + 1, wOnlyFirst := keepShortest st.wOnlyFirst ⟨n, dir, xs, info⟩ }
    else if cC then
      st := { st with onlyConfirm := st.onlyConfirm + 1, wOnlyConfirm := keepShortest st.wOnlyConfirm ⟨n, dir, xs, info⟩ }
    else if cS then
      st := { st with onlySecond := st.onlySecond + 1, wOnlySecond := keepShortest st.wOnlySecond ⟨n, dir, xs, info⟩ }
    else
      st := { st with onlyTime := st.onlyTime + 1, wOnlyTime := keepShortest st.wOnlyTime ⟨n, dir, xs, info⟩ }

  if rSm != rD3 then
    st := { st with smVsD3 := st.smVsD3 + 1, wSmVsD3 := keepShortest st.wSmVsD3 ⟨n, dir, xs, s!"SM={fmtRows rSm} D3={fmtRows rD3}"⟩ }
  if rSm != rNext then
    st := { st with smVsNext := st.smVsNext + 1, wSmVsNext := keepShortest st.wSmVsNext ⟨n, dir, xs, s!"SM={fmtRows rSm} Next={fmtRows rNext}"⟩ }
  if rSm != rV12b then
    st := { st with smVsV12b := st.smVsV12b + 1, wSmVsV12b := keepShortest st.wSmVsV12b ⟨n, dir, xs, s!"SM={fmtRows rSm} V12b={fmtRows rV12b}"⟩ }
  if rSm != rV12aSw then
    st := { st with smVsV12aSweep := st.smVsV12aSweep + 1, wSmVsV12aSw := keepShortest st.wSmVsV12aSw ⟨n, dir, xs, s!"SM={fmtRows rSm} V12aSw={fmtRows rV12aSw}"⟩ }
  if rD3 != rMain then st := { st with d3VsMain := st.d3VsMain + 1 }
  if rD3 != rNext then st := { st with d3VsNext := st.d3VsNext + 1 }
  if rV12b != rMain then st := { st with v12bVsMain := st.v12bVsMain + 1 }

  -- RawValid
  let bcSm := badRaw ps rSm true; let boSm := badRaw ps rSm false
  let bc12b := badRaw ps rV12b true; let bo12b := badRaw ps rV12b false
  let bc12s := badRaw ps rV12aSw true; let bo12s := badRaw ps rV12aSw false
  let bc2 := badRaw ps rV2 true; let bo2 := badRaw ps rV2 false
  let bc4 := badRaw ps rV4 true; let bo4 := badRaw ps rV4 false
  let bc10 := badRaw ps rV10 true; let bo10 := badRaw ps rV10 false
  let bc13 := badRaw ps rV13 true; let bo13 := badRaw ps rV13 false
  let bc17 := badRaw ps rV17 true; let bo17 := badRaw ps rV17 false
  let bc14 := badRaw ps rV14s true; let bo14 := badRaw ps rV14s false
  st := { st with
    badC_sm := st.badC_sm + bcSm, badO_sm := st.badO_sm + boSm
    badC_v12b := st.badC_v12b + bc12b, badO_v12b := st.badO_v12b + bo12b
    badC_v12aSw := st.badC_v12aSw + bc12s, badO_v12aSw := st.badO_v12aSw + bo12s
    badC_v2 := st.badC_v2 + bc2, badO_v2 := st.badO_v2 + bo2
    badC_v4 := st.badC_v4 + bc4, badO_v4 := st.badO_v4 + bo4
    badC_v10 := st.badC_v10 + bc10, badO_v10 := st.badO_v10 + bo10
    badC_v13 := st.badC_v13 + bc13, badO_v13 := st.badO_v13 + bo13
    badC_v17 := st.badC_v17 + bc17, badO_v17 := st.badO_v17 + bo17
    badC_v14s := st.badC_v14s + bc14, badO_v14s := st.badO_v14s + bo14 }
  if bc12b + bo12b > 0 then st := { st with wBadV12b := keepShortest st.wBadV12b ⟨n, dir, xs, s!"V12b={fmtRows rV12b}"⟩ }
  if bc2 + bo2 > 0 then st := { st with wBadV2 := keepShortest st.wBadV2 ⟨n, dir, xs, s!"V2={fmtRows rV2}"⟩ }
  if bc4 + bo4 > 0 then st := { st with wBadV4 := keepShortest st.wBadV4 ⟨n, dir, xs, s!"V4={fmtRows rV4}"⟩ }
  if bc10 + bo10 > 0 then st := { st with wBadV10 := keepShortest st.wBadV10 ⟨n, dir, xs, s!"V10={fmtRows rV10}"⟩ }
  if bc17 + bo17 > 0 then st := { st with wBadV17 := keepShortest st.wBadV17 ⟨n, dir, xs, s!"V17={fmtRows rV17}"⟩ }

  -- 延拓稳定（n-1 → n）
  let rMainPre := runC1 pp 0
  if !isPrefix (confSegRows rMainPre) (confSegRows rMain) then
    st := { st with rw_main := st.rw_main + 1, wRwMain := keepShortest st.wRwMain ⟨n, dir, xs, s!"pre={fmtRows rMainPre} full={fmtRows rMain}"⟩ }
  if !isPrefix (confirmedRows (traceSegMin pp 0)) (confirmedRows tSm) then
    st := { st with rw_sm := st.rw_sm + 1 }
  if !isPrefix (confirmedRows (traceV12b pp 0)) (confirmedRows tV12b) then
    st := { st with rw_v12b := st.rw_v12b + 1, wRwV12b := keepShortest st.wRwV12b ⟨n, dir, xs, s!"pre={fmtRows (projRows (traceV12b pp 0))} full={fmtRows rV12b}"⟩ }
  if !isPrefix (confirmedRows (traceV12aSweep pp 0)) (confirmedRows tV12aSw) then
    st := { st with rw_v12aSw := st.rw_v12aSw + 1 }
  if !isPrefix (confirmedRows (traceV2 pp 0)) (confirmedRows tV2) then
    st := { st with rw_v2 := st.rw_v2 + 1 }
  if !isPrefix (confirmedRows (traceV4 pp 0)) (confirmedRows tV4) then
    st := { st with rw_v4 := st.rw_v4 + 1 }
  if !isPrefix (confirmedRows (traceV10 pp 0)) (confirmedRows tV10) then
    st := { st with rw_v10 := st.rw_v10 + 1 }
  if !isPrefix (confirmedRows (traceV13 pp 0)) (confirmedRows tV13) then
    st := { st with rw_v13 := st.rw_v13 + 1 }
  let tV17Pre := traceV17 pp 0
  if !isPrefix (confirmedRows tV17Pre) (confirmedRows tV17) then
    st := { st with rw_v17 := st.rw_v17 + 1, wRwV17 := keepShortest st.wRwV17 ⟨n, dir, xs, s!"pre={fmtRows (projRows tV17Pre)} full={fmtRows rV17}"⟩ }
  if !isPrefix (confirmedRows (traceV14Strict pp 0)) (confirmedRows tV14s) then
    st := { st with rw_v14s := st.rw_v14s + 1 }
  return st

def runBatch (base p n : Nat) : RStats := Id.run do
  let mut st : RStats := {}
  let mut seed := (base + n * 1000003) % 2147483647
  for dir in [Dir.up, .down] do
    for _ in [:4000] do
      let (next, xs) := genRandom seed n p (dir == .up)
      seed := next
      st := evalChain dir xs st
  return st

def showW (lbl : String) (w : Option Witness) : IO Unit :=
  match w with
  | none => IO.println s!"  {lbl}: none"
  | some w => IO.println s!"  {lbl}: len={w.len} {fmtDir w.dir} v={w.vs} | {w.info}"

def printReport (title : String) (s : RStats) : IO Unit := do
  IO.println s!"=== {title} (total={s.total}) ==="
  IO.println s!"DIFFS: SM!=Main={s.smVsMain} SM!=D3={s.smVsD3} SM!=Next={s.smVsNext} SM!=V12b={s.smVsV12b} SM!=V12aSw={s.smVsV12aSweep} | D3!=Main={s.d3VsMain} D3!=Next={s.d3VsNext} V12b!=Main={s.v12bVsMain}"
  IO.println s!"CAUSES(SM!=Main): has(F,C,S,T)=({s.hasFirst},{s.hasConfirm},{s.hasSecond},{s.hasTime}) | only(F,C,S,T)=({s.onlyFirst},{s.onlyConfirm},{s.onlySecond},{s.onlyTime}) multi={s.multiCause} other={s.otherCause}"
  IO.println s!"RAW_BAD(C/O): SM={s.badC_sm}/{s.badO_sm} V12b={s.badC_v12b}/{s.badO_v12b} V12aSw={s.badC_v12aSw}/{s.badO_v12aSw} V2={s.badC_v2}/{s.badO_v2} V4={s.badC_v4}/{s.badO_v4} V10={s.badC_v10}/{s.badO_v10} V13={s.badC_v13}/{s.badO_v13} V17={s.badC_v17}/{s.badO_v17} V14s={s.badC_v14s}/{s.badO_v14s}"
  IO.println s!"REWRITES(n-1->n): Main={s.rw_main} SM={s.rw_sm} V12b={s.rw_v12b} V12aSw={s.rw_v12aSw} V2={s.rw_v2} V4={s.rw_v4} V10={s.rw_v10} V13={s.rw_v13} V17={s.rw_v17} V14s={s.rw_v14s}"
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
  showW "badV2" s.wBadV2
  showW "badV4" s.wBadV4
  showW "badV10" s.wBadV10
  showW "badV17" s.wBadV17

def main : IO Unit := do
  let jobs := [(20261205, 8), (20269999, 16)].flatMap fun (base, p) =>
    (List.range 13).map fun k => (base, p, k + 12)
  let tasks := jobs.map fun (base, p, n) =>
    (p, n, Task.spawn fun _ => runBatch base p n)
  let mut p8 : RStats := {}
  let mut p16 : RStats := {}
  for (p, n, t) in tasks do
    let r := t.get
    IO.println s!"[P{p}:n={n}] tot={r.total} SM!=Main={r.smVsMain} SM!=D3={r.smVsD3} SM!=Next={r.smVsNext} D3!=Next={r.d3VsNext} other={r.otherCause} rw(Main,V17,V12b,SM)=({r.rw_main},{r.rw_v17},{r.rw_v12b},{r.rw_sm})"
    (← IO.getStdout).flush
    if p == 8 then p8 := mergeS p8 r else p16 := mergeS p16 r
  printReport "P8 (12..24)" p8
  printReport "P16 (12..24)" p16
  printReport "TOTAL RANDOM (P8+P16, 12..24)" (mergeS p8 p16)
