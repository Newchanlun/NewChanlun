import ChanExplore.SegLandMain
import ChanExplore.SegMin
import ChanExplore.ComboGate
import ChanTest.ClosedFixtures

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33.Table2474 (SegRow projSegs projRows runC1)
open FM33.Absorb (Row Win sizes openRow confirmedRows)
open FM33.Absorb.B (rowAt shift reduceB)
open FM33.Combo.Variants (traceD3 reduceB1)
open FM33.ComboGate (runGateNext)
open FM33.Step4 (RawSegValid)
open FM33.Step5 (breakTieBase reduceB1Strict)
open FM33.SegMin (traceSegMin runSegMin)
open FM33.SegLand (winnerLand walkLand walkLandWith traceSegLand runSegLand
  traceSegLandStrict runSegLandStrict traceSegLandSweep runSegLandSweep)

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

def winnerLandByPos (ps : List (Pen Int)) : Option (Nat × SegTermKind) :=
  match ps with
  | [] => none
  | a :: _ =>
    (sizes ps.length).findSome? fun n =>
      let chunk := ps.take n
      let after := ps.drop n
      match breakTieBase a.dir chunk after with
      | none => none
      | some r =>
        match segmentOfPens 0 (some r) chunk with
        | none => none
        | some _ => some (n, r)

def diffBreakKindsLand (cur : List (Pen Int)) : Bool × Bool := Id.run do
  let some a := cur.head? | return (false, false)
  let mut cFirst := false
  let mut cSecond := false
  for n in sizes cur.length do
    let chunk := cur.take n
    let after := cur.drop n
    let rS := breakTieBase a.dir chunk after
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

structure CauseFlags where
  fScan : Bool := false
  fAbsorb : Bool := false
  cStrict : Bool := false
  cBndEq : Bool := false
  sOrder : Bool := false
  tTime : Bool := false
  bothCancelFallback : Bool := false
  deriving Inhabited

partial def classifyDiffLand (ps : List (Pen Int)) : CauseFlags := Id.run do
  let mut cur := ps
  for _ in [:ps.length + 1] do
    let wS := winnerLand 0 0 cur
    let wM := match nextSegment .main 0 cur with
      | some s => if s.endedBy.isSome then some (3 + s.more.length, s.endedBy.get!) else none
      | none => none
    let sKey := wS.map fun w => (w.size, w.row.seg.endedBy.get!)
    if sKey != wM then
      let pT := winnerLandByPos cur
      let cByTime := sKey != pT
      let (cFirst, cSecond) := diffBreakKindsLand cur
      let mut cF := cFirst
      let mut cS := cSecond
      if cByTime && !cF && !cS then
        for t in [6:cur.length + 1] do
          let (f1, s1) := diffBreakKindsLand (cur.take t)
          if f1 then cF := true
          if s1 then cS := true
      return { fScan := cF, sOrder := cS, tTime := cByTime }
    else
      match wS with
      | none => return {}
      | some w =>
        let k := w.row.confirmIdx.getD 0
        let rawTail := cur.drop (w.size + 1)
        let (qs, h) := reduceB1 w.cut w.row.seg.endedBy k rawTail
        let nextRaw := cur.drop w.size
        if w.cut.extra == 0 && h == 0 then
          cur := nextRaw
        else
          let posActual := shift (0 + ·) w.size w.cut.extra (k - w.cut.extra) h
          let outActual := projRows (walkLand posActual qs qs.length)
          let outNoAbsorb := shiftSegRows w.size (runSegLand nextRaw 0)
          if outActual == outNoAbsorb then
            cur := nextRaw
          else
            let cF : Bool :=
              if w.cut.extra == 0 then false
              else if h == 0 then true
              else
                let posOnlyF := shift (0 + ·) w.size w.cut.extra (k - w.cut.extra) 0
                let qsOnlyF := w.cut.apply rawTail
                let outOnlyF := projRows (walkLand posOnlyF qsOnlyF qsOnlyF.length)
                let (qsOnlyC, hOnlyC) :=
                  match nextRaw with
                  | f0 :: tl0 => reduceB1 ⟨f0, 0⟩ w.row.seg.endedBy k tl0
                  | [] => ([], 0)
                let posOnlyC := shift (0 + ·) w.size 0 k hOnlyC
                let outOnlyC := projRows (walkLand posOnlyC qsOnlyC qsOnlyC.length)
                (outOnlyF != outNoAbsorb) || (outActual != outOnlyC)
            let cC : Bool :=
              if h == 0 then false
              else if w.cut.extra == 0 then true
              else
                let posOnlyF := shift (0 + ·) w.size w.cut.extra (k - w.cut.extra) 0
                let qsOnlyF := w.cut.apply rawTail
                let outOnlyF := projRows (walkLand posOnlyF qsOnlyF qsOnlyF.length)
                let (qsOnlyC, hOnlyC) :=
                  match nextRaw with
                  | f0 :: tl0 => reduceB1 ⟨f0, 0⟩ w.row.seg.endedBy k tl0
                  | [] => ([], 0)
                let posOnlyC := shift (0 + ·) w.size 0 k hOnlyC
                let outOnlyC := projRows (walkLand posOnlyC qsOnlyC qsOnlyC.length)
                (outOnlyC != outNoAbsorb) || (outActual != outOnlyF)
            let fallback := !cF && !cC
            let cF' := if fallback then w.cut.extra > 0 else cF
            let cC' := if fallback then h > 0 else cC
            let (_, hStrict) := reduceB1Strict w.cut w.row.seg.endedBy k rawTail
            let cStrict := cC' && (hStrict > 0)
            let cBndEq := cC' && (hStrict == 0)
            return { fAbsorb := cF', cStrict := cStrict, cBndEq := cBndEq, bothCancelFallback := fallback }
  return {}

def containsEnds (a b c d : Int) : Bool := min a b ≤ min c d && max c d ≤ max a b

def possibleDoubleSweep (vs : Array Int) (j : Nat) : Bool :=
  j + 5 < vs.size &&
  containsEnds vs[j]! vs[j+1]! vs[j+2]! vs[j+3]! &&
  containsEnds vs[j]! vs[j+3]! vs[j+4]! vs[j+5]!

structure EStats where
  total : Nat := 0
  total10 : Nat := 0
  total11 : Nat := 0
  -- 核心配对分歧（1..11）
  landVsMain : Nat := 0
  landVsSm : Nat := 0
  landVsD3 : Nat := 0
  landVsStrict : Nat := 0
  landVsSweep : Nat := 0
  strictVsMain : Nat := 0
  sweepVsMain : Nat := 0
  -- 交叉校验
  smVsMain : Nat := 0
  d3VsNext : Nat := 0
  -- SegLand != Main 四类与子因
  hasF : Nat := 0
  hasFScan : Nat := 0
  hasFAbsorb : Nat := 0
  hasC : Nat := 0
  hasCStrict : Nat := 0
  hasCBndEq : Nat := 0
  hasS : Nat := 0
  hasT : Nat := 0
  onlyF : Nat := 0
  onlyFScan : Nat := 0
  onlyFAbsorb : Nat := 0
  onlyC : Nat := 0
  onlyCStrict : Nat := 0
  onlyCBndEq : Nat := 0
  onlyS : Nat := 0
  onlyT : Nat := 0
  multiCause : Nat := 0
  otherCause : Nat := 0
  fallbackCnt : Nat := 0
  -- 延拓稳定与 RawValid 坏数
  rw_land : Nat := 0
  rw_strict : Nat := 0
  rw_sweep : Nat := 0
  badC_land : Nat := 0
  badO_land : Nat := 0
  badC_strict : Nat := 0
  badO_strict : Nat := 0
  badC_sweep : Nat := 0
  badO_sweep : Nat := 0
  -- 最短见证
  wOnlyFScan : Option Witness := none
  wOnlyFAbsorb : Option Witness := none
  wOnlyCStrict : Option Witness := none
  wOnlyCBndEq : Option Witness := none
  wOnlyS : Option Witness := none
  wOnlyT : Option Witness := none
  wMulti : Option Witness := none
  wOther : Option Witness := none
  wLandVsSm : Option Witness := none
  wLandVsD3 : Option Witness := none
  wLandVsStrict : Option Witness := none
  wLandVsSweep : Option Witness := none
  wBadLand : Option Witness := none
  wBadStrict : Option Witness := none
  wBadSweep : Option Witness := none
  wRwLand : Option Witness := none
  wRwStrict : Option Witness := none
  wRwSweep : Option Witness := none
  deriving Inhabited

def mergeE (a b : EStats) : EStats :=
  { total := a.total + b.total
    total10 := a.total10 + b.total10
    total11 := a.total11 + b.total11
    landVsMain := a.landVsMain + b.landVsMain
    landVsSm := a.landVsSm + b.landVsSm
    landVsD3 := a.landVsD3 + b.landVsD3
    landVsStrict := a.landVsStrict + b.landVsStrict
    landVsSweep := a.landVsSweep + b.landVsSweep
    strictVsMain := a.strictVsMain + b.strictVsMain
    sweepVsMain := a.sweepVsMain + b.sweepVsMain
    smVsMain := a.smVsMain + b.smVsMain
    d3VsNext := a.d3VsNext + b.d3VsNext
    hasF := a.hasF + b.hasF
    hasFScan := a.hasFScan + b.hasFScan
    hasFAbsorb := a.hasFAbsorb + b.hasFAbsorb
    hasC := a.hasC + b.hasC
    hasCStrict := a.hasCStrict + b.hasCStrict
    hasCBndEq := a.hasCBndEq + b.hasCBndEq
    hasS := a.hasS + b.hasS
    hasT := a.hasT + b.hasT
    onlyF := a.onlyF + b.onlyF
    onlyFScan := a.onlyFScan + b.onlyFScan
    onlyFAbsorb := a.onlyFAbsorb + b.onlyFAbsorb
    onlyC := a.onlyC + b.onlyC
    onlyCStrict := a.onlyCStrict + b.onlyCStrict
    onlyCBndEq := a.onlyCBndEq + b.onlyCBndEq
    onlyS := a.onlyS + b.onlyS
    onlyT := a.onlyT + b.onlyT
    multiCause := a.multiCause + b.multiCause
    otherCause := a.otherCause + b.otherCause
    fallbackCnt := a.fallbackCnt + b.fallbackCnt
    rw_land := a.rw_land + b.rw_land
    rw_strict := a.rw_strict + b.rw_strict
    rw_sweep := a.rw_sweep + b.rw_sweep
    badC_land := a.badC_land + b.badC_land
    badO_land := a.badO_land + b.badO_land
    badC_strict := a.badC_strict + b.badC_strict
    badO_strict := a.badO_strict + b.badO_strict
    badC_sweep := a.badC_sweep + b.badC_sweep
    badO_sweep := a.badO_sweep + b.badO_sweep
    wOnlyFScan := mergeW a.wOnlyFScan b.wOnlyFScan
    wOnlyFAbsorb := mergeW a.wOnlyFAbsorb b.wOnlyFAbsorb
    wOnlyCStrict := mergeW a.wOnlyCStrict b.wOnlyCStrict
    wOnlyCBndEq := mergeW a.wOnlyCBndEq b.wOnlyCBndEq
    wOnlyS := mergeW a.wOnlyS b.wOnlyS
    wOnlyT := mergeW a.wOnlyT b.wOnlyT
    wMulti := mergeW a.wMulti b.wMulti
    wOther := mergeW a.wOther b.wOther
    wLandVsSm := mergeW a.wLandVsSm b.wLandVsSm
    wLandVsD3 := mergeW a.wLandVsD3 b.wLandVsD3
    wLandVsStrict := mergeW a.wLandVsStrict b.wLandVsStrict
    wLandVsSweep := mergeW a.wLandVsSweep b.wLandVsSweep
    wBadLand := mergeW a.wBadLand b.wBadLand
    wBadStrict := mergeW a.wBadStrict b.wBadStrict
    wBadSweep := mergeW a.wBadSweep b.wBadSweep
    wRwLand := mergeW a.wRwLand b.wRwLand
    wRwStrict := mergeW a.wRwStrict b.wRwStrict
    wRwSweep := mergeW a.wRwSweep b.wRwSweep }

partial def dfsShard (maxP lim : Nat) (dir : Dir) (up : Bool) (depth : Nat) (x : Nat)
    (vs : Array Int)
    (pLand pStrict pSweep : List (Row Int))
    (st : EStats) : EStats := Id.run do
  let mut st := st
  let mut cLand := pLand
  let mut cStrict := pStrict
  let mut cSweep := pSweep
  if depth ≥ 1 then
    st := { st with
      total := st.total + 1
      total10 := st.total10 + (if depth ≤ 10 then 1 else 0)
      total11 := st.total11 + (if depth == 11 then 1 else 0) }
    if depth ≥ 6 then
      let xs := vs.toList
      let ps := FM33.Eval.fromDir dir xs
      let rMain := runC1 ps 0
      let rSm := runSegMin ps 0
      let rD3 := projRows (traceD3 ps 0)
      let tLand := traceSegLand ps 0; let rLand := projRows tLand
      cLand := confirmedRows tLand
      let (tStrict, rStrict, tSweep, rSweep) :=
        if cLand.isEmpty then
          (tLand, rLand, tLand, rLand)
        else
          let ts := traceSegLandStrict ps 0
          let tw := if depth ≥ 10 then traceSegLandSweep ps 0 else tLand
          (ts, projRows ts, tw, projRows tw)
      cStrict := confirmedRows tStrict
      cSweep := confirmedRows tSweep

      let dbl := depth == 11 && (possibleDoubleSweep vs 5 || possibleDoubleSweep vs 6)
      let rNext := if dbl then runGateNext ps 0 else rD3

      if depth ≥ 7 then
        if !isPrefix pLand cLand then
          st := { st with rw_land := st.rw_land + 1, wRwLand := keepShortest st.wRwLand ⟨depth, dir, xs, s!"Land={fmtRows rLand}"⟩ }
        if !isPrefix pStrict cStrict then
          st := { st with rw_strict := st.rw_strict + 1, wRwStrict := keepShortest st.wRwStrict ⟨depth, dir, xs, s!"Strict={fmtRows rStrict}"⟩ }
        if !isPrefix pSweep cSweep then
          st := { st with rw_sweep := st.rw_sweep + 1, wRwSweep := keepShortest st.wRwSweep ⟨depth, dir, xs, s!"Sweep={fmtRows rSweep}"⟩ }

      if rSm != rMain then st := { st with smVsMain := st.smVsMain + 1 }
      if rD3 != rNext then st := { st with d3VsNext := st.d3VsNext + 1 }
      if rStrict != rMain then st := { st with strictVsMain := st.strictVsMain + 1 }
      if rSweep != rMain then st := { st with sweepVsMain := st.sweepVsMain + 1 }

      if rLand != rMain then
        st := { st with landVsMain := st.landVsMain + 1 }
        let cf := classifyDiffLand ps
        let cF := cf.fScan || cf.fAbsorb
        let cC := cf.cStrict || cf.cBndEq
        if cF then st := { st with hasF := st.hasF + 1 }
        if cf.fScan then st := { st with hasFScan := st.hasFScan + 1 }
        if cf.fAbsorb then st := { st with hasFAbsorb := st.hasFAbsorb + 1 }
        if cC then st := { st with hasC := st.hasC + 1 }
        if cf.cStrict then st := { st with hasCStrict := st.hasCStrict + 1 }
        if cf.cBndEq then st := { st with hasCBndEq := st.hasCBndEq + 1 }
        if cf.sOrder then st := { st with hasS := st.hasS + 1 }
        if cf.tTime then st := { st with hasT := st.hasT + 1 }
        if cf.bothCancelFallback then st := { st with fallbackCnt := st.fallbackCnt + 1 }
        let cnt := cF.toNat + cC.toNat + cf.sOrder.toNat + cf.tTime.toNat
        let info := s!"Land={fmtRows rLand} Main={fmtRows rMain}"
        if cnt == 0 then
          st := { st with otherCause := st.otherCause + 1, wOther := keepShortest st.wOther ⟨depth, dir, xs, info⟩ }
        else if cnt > 1 then
          st := { st with multiCause := st.multiCause + 1, wMulti := keepShortest st.wMulti ⟨depth, dir, xs, s!"(F={cf.fScan}/{cf.fAbsorb},C={cf.cStrict}/{cf.cBndEq},S={cf.sOrder},T={cf.tTime}) {info}"⟩ }
        else if cF then
          st := { st with onlyF := st.onlyF + 1 }
          if cf.fScan then
            st := { st with onlyFScan := st.onlyFScan + 1, wOnlyFScan := keepShortest st.wOnlyFScan ⟨depth, dir, xs, info⟩ }
          if cf.fAbsorb then
            st := { st with onlyFAbsorb := st.onlyFAbsorb + 1, wOnlyFAbsorb := keepShortest st.wOnlyFAbsorb ⟨depth, dir, xs, info⟩ }
        else if cC then
          st := { st with onlyC := st.onlyC + 1 }
          if cf.cStrict then
            st := { st with onlyCStrict := st.onlyCStrict + 1, wOnlyCStrict := keepShortest st.wOnlyCStrict ⟨depth, dir, xs, info⟩ }
          if cf.cBndEq then
            st := { st with onlyCBndEq := st.onlyCBndEq + 1, wOnlyCBndEq := keepShortest st.wOnlyCBndEq ⟨depth, dir, xs, info⟩ }
        else if cf.sOrder then
          st := { st with onlyS := st.onlyS + 1, wOnlyS := keepShortest st.wOnlyS ⟨depth, dir, xs, info⟩ }
        else
          st := { st with onlyT := st.onlyT + 1, wOnlyT := keepShortest st.wOnlyT ⟨depth, dir, xs, info⟩ }

      if rLand != rSm then
        st := { st with landVsSm := st.landVsSm + 1, wLandVsSm := keepShortest st.wLandVsSm ⟨depth, dir, xs, s!"Land={fmtRows rLand} SM={fmtRows rSm}"⟩ }
      if rLand != rD3 then
        st := { st with landVsD3 := st.landVsD3 + 1, wLandVsD3 := keepShortest st.wLandVsD3 ⟨depth, dir, xs, s!"Land={fmtRows rLand} D3={fmtRows rD3}"⟩ }
      if rLand != rStrict then
        st := { st with landVsStrict := st.landVsStrict + 1, wLandVsStrict := keepShortest st.wLandVsStrict ⟨depth, dir, xs, s!"Land={fmtRows rLand} Strict={fmtRows rStrict}"⟩ }
      if rLand != rSweep then
        st := { st with landVsSweep := st.landVsSweep + 1, wLandVsSweep := keepShortest st.wLandVsSweep ⟨depth, dir, xs, s!"Land={fmtRows rLand} Sweep={fmtRows rSweep}"⟩ }

      if !cLand.isEmpty then
        let bcL := badRaw ps rLand true; let boL := badRaw ps rLand false
        if bcL + boL > 0 then
          st := { st with badC_land := st.badC_land + bcL, badO_land := st.badO_land + boL, wBadLand := keepShortest st.wBadLand ⟨depth, dir, xs, s!"Land={fmtRows rLand}"⟩ }
        if rStrict != rLand then
          let bcSt := badRaw ps rStrict true; let boSt := badRaw ps rStrict false
          if bcSt + boSt > 0 then
            st := { st with badC_strict := st.badC_strict + bcSt, badO_strict := st.badO_strict + boSt, wBadStrict := keepShortest st.wBadStrict ⟨depth, dir, xs, s!"Strict={fmtRows rStrict}"⟩ }
        if rSweep != rLand then
          let bcSw := badRaw ps rSweep true; let boSw := badRaw ps rSweep false
          if bcSw + boSw > 0 then
            st := { st with badC_sweep := st.badC_sweep + bcSw, badO_sweep := st.badO_sweep + boSw, wBadSweep := keepShortest st.wBadSweep ⟨depth, dir, xs, s!"Sweep={fmtRows rSweep}"⟩ }
  if depth < lim then
    for y in [:maxP+1] do
      if (if up then x < y else y < x) then
        st := dfsShard maxP lim dir (!up) (depth + 1) y (vs.push (.ofNat y)) cLand cStrict cSweep st
  return st

def showW (lbl : String) (w : Option Witness) : IO Unit :=
  match w with
  | none => IO.println s!"  {lbl}: none"
  | some w => IO.println s!"  {lbl}: len={w.len} {fmtDir w.dir} v={w.vs} | {w.info}"

def printE (title : String) (s : EStats) : IO Unit := do
  IO.println s!"=== {title} ==="
  IO.println s!"TOTAL: all={s.total} (1..10={s.total10}, 11={s.total11})"
  IO.println s!"DIFFS(1..11): Land!=Main={s.landVsMain} Land!=SM={s.landVsSm} Land!=D3={s.landVsD3} Land!=Strict={s.landVsStrict} Land!=Sweep={s.landVsSweep} | Strict!=Main={s.strictVsMain} Sweep!=Main={s.sweepVsMain} | XCHK SM!=Main={s.smVsMain} D3!=Next={s.d3VsNext}"
  IO.println s!"CAUSES(Land!=Main,1..11): has(F,C,S,T)=({s.hasF},{s.hasC},{s.hasS},{s.hasT}) | only(F,C,S,T)=({s.onlyF},{s.onlyC},{s.onlyS},{s.onlyT}) multi={s.multiCause} other={s.otherCause} fallback={s.fallbackCnt}"
  IO.println s!"SUBCAUSES(Land!=Main,1..11): has(F_scan,F_absorb,C_strict,C_bndEq)=({s.hasFScan},{s.hasFAbsorb},{s.hasCStrict},{s.hasCBndEq}) | only(F_scan,F_absorb,C_strict,C_bndEq)=({s.onlyFScan},{s.onlyFAbsorb},{s.onlyCStrict},{s.onlyCBndEq})"
  IO.println s!"REWRITES(1..11): Land={s.rw_land} Strict={s.rw_strict} Sweep={s.rw_sweep}"
  IO.println s!"RAW_BAD(C/O): Land={s.badC_land}/{s.badO_land} Strict={s.badC_strict}/{s.badO_strict} Sweep={s.badC_sweep}/{s.badO_sweep}"
  showW "onlyFScan" s.wOnlyFScan
  showW "onlyFAbsorb" s.wOnlyFAbsorb
  showW "onlyCStrict" s.wOnlyCStrict
  showW "onlyCBndEq" s.wOnlyCBndEq
  showW "onlyS" s.wOnlyS
  showW "onlyT" s.wOnlyT
  showW "multi" s.wMulti
  showW "other" s.wOther
  showW "Land!=SM" s.wLandVsSm
  showW "Land!=D3" s.wLandVsD3
  showW "Land!=Strict" s.wLandVsStrict
  showW "Land!=Sweep" s.wLandVsSweep
  showW "badLand" s.wBadLand
  showW "badStrict" s.wBadStrict
  showW "badSweep" s.wBadSweep
  showW "rwLand" s.wRwLand
  showW "rwStrict" s.wRwStrict
  showW "rwSweep" s.wRwSweep

def main (args : List String) : IO Unit := do
  match args with
  | ["bench"] =>
    let t0 ← IO.monoMsNow
    let r := dfsShard 5 11 .up false 1 1 #[0, 1] [] [] [] {}
    let t1 ← IO.monoMsNow
    IO.println s!"[BENCH shard (UP,0,1)] elapsed={t1 - t0}ms"
    printE "BENCH (UP,0,1)" r
  | ["run"] =>
    let t0 ← IO.monoMsNow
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
                  dfsShard 5 11 d firstUp 2 z #[Int.ofNat x, Int.ofNat y, Int.ofNat z] [] [] [] {}
                tasks := (d, x, y, z, t) :: tasks
    let mut doneCnt := 0
    for (d, x, y, z, t) in tasks.reverse do
      let r := t.get
      doneCnt := doneCnt + 1
      tot := mergeE tot r
      if doneCnt % 10 == 0 || doneCnt == 110 then
        IO.println s!"[progress {doneCnt}/110 last={fmtDir d} {x}->{y}->{z}] tot={tot.total} Land!=Main={tot.landVsMain} Land!=SM={tot.landVsSm} Land!=Strict={tot.landVsStrict} Land!=Sweep={tot.landVsSweep} other={tot.otherCause} D3!=Next={tot.d3VsNext}"
        (← IO.getStdout).flush
    let t1 ← IO.monoMsNow
    unless tot.total == 12377622 && tot.total10 == 3523034 && tot.total11 == 8854588 do
      throw (IO.userError s!"COUNT MISMATCH: all={tot.total} 10={tot.total10} 11={tot.total11}")
    IO.println s!"ELAPSED_MS={t1 - t0}"
    printE "FULL 0..5, 1..11 (12,377,622 chains)" tot
  | _ => throw <| IO.userError "use bench or run"
