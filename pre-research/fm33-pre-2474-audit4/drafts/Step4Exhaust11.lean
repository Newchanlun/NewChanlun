import ChanExplore.ComboGate
import ChanExplore.ComboVariants
import ChanExplore.Candidates2474
import ChanTest.ClosedFixtures

namespace FM33.Step4.Exhaust11

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open FM33.Table2474 (SegRow projRows runC1 runC3 runC4 runC7 runC8b)
open FM33.Absorb (Row confirmedRows)
open FM33.Combo.Variants (traceD1 traceD2 traceD3)
open FM33.ComboGate (traceGateNext traceGateBoth traceGateCur)
open FM33.Step4 (rawSlice)

def fmtDir (d : Dir) : String :=
  if d = .up then "UP" else "DN"

def fmtKind : Option SegTermKind → String
  | none => "O"
  | some .noGap => "N"
  | some .secondFractal => "F"

def fmtSegRows (rs : List SegRow) : String :=
  "[" ++ String.intercalate ", " (rs.map fun (a, b, k) => s!"({a}→{b} {fmtKind k})") ++ "]"

def checkRawSeg (ps : List (Pen Int)) (r : SegRow) : Bool × Bool × Bool × Bool × Bool :=
  let (s, e, reason) := r
  if s >= e || e > ps.length then
    (false, false, false, false, true)
  else
    let sl := rawSlice ps s e
    match sl with
    | a :: b :: c :: more =>
      let okCommon := decide (overlapsList a.range [b.range, c.range])
      let okEven := more.length % 2 == 0
      let okChain := decide ((a :: b :: c :: more).IsChain
        (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot))
      let okFwd := advances a.dir a.start.pivot.extreme ((c :: more).getLast (by simp)).stop.pivot.extreme
      let okAll := (segmentOfPens s reason sl).isSome
      (okAll, !okCommon, !okEven, !okFwd, !okChain)
    | _ =>
      (false, false, false, false, true)

structure BucketStat where
  chainsWithSeg : Nat := 0
  totalSegs : Nat := 0
  violChains : Nat := 0
  violSegs : Nat := 0
  failCommon : Nat := 0
  failEven : Nat := 0
  failForward : Nat := 0
  failOther : Nat := 0
  firstViol : Option String := none
  deriving Inhabited

def BucketStat.merge (a b : BucketStat) : BucketStat :=
  { chainsWithSeg := a.chainsWithSeg + b.chainsWithSeg
    totalSegs := a.totalSegs + b.totalSegs
    violChains := a.violChains + b.violChains
    violSegs := a.violSegs + b.violSegs
    failCommon := a.failCommon + b.failCommon
    failEven := a.failEven + b.failEven
    failForward := a.failForward + b.failForward
    failOther := a.failOther + b.failOther
    firstViol := a.firstViol.orElse fun () => b.firstViol }

structure AlgoStat where
  conf : BucketStat := {}
  openSeg : BucketStat := {}
  deriving Inhabited

def AlgoStat.merge (a b : AlgoStat) : AlgoStat :=
  { conf := a.conf.merge b.conf
    openSeg := a.openSeg.merge b.openSeg }

def recordAlgo (st : AlgoStat) (dir : Dir) (xs : List Int) (ps : List (Pen Int))
    (rows : List SegRow) : AlgoStat × Bool × Bool := Id.run do
  let mut hasConf := false
  let mut hasOpen := false
  let mut confViolChain := false
  let mut openViolChain := false
  let mut c := st.conf
  let mut o := st.openSeg
  for r in rows do
    let (ok, fComm, fEven, fFwd, fOth) := checkRawSeg ps r
    if r.2.2.isSome then
      hasConf := true
      c := { c with totalSegs := c.totalSegs + 1 }
      if !ok then
        confViolChain := true
        c := { c with
          violSegs := c.violSegs + 1
          failCommon := c.failCommon + fComm.toNat
          failEven := c.failEven + fEven.toNat
          failForward := c.failForward + fFwd.toNat
          failOther := c.failOther + fOth.toNat
          firstViol := c.firstViol.orElse fun () =>
            some s!"dir={fmtDir dir} v={xs} bad={fmtSegRows [r]} trace={fmtSegRows rows}" }
    else
      hasOpen := true
      o := { o with totalSegs := o.totalSegs + 1 }
      if !ok then
        openViolChain := true
        o := { o with
          violSegs := o.violSegs + 1
          failCommon := o.failCommon + fComm.toNat
          failEven := o.failEven + fEven.toNat
          failForward := o.failForward + fFwd.toNat
          failOther := o.failOther + fOth.toNat
          firstViol := o.firstViol.orElse fun () =>
            some s!"dir={fmtDir dir} v={xs} bad={fmtSegRows [r]} trace={fmtSegRows rows}" }
  if hasConf then c := { c with chainsWithSeg := c.chainsWithSeg + 1 }
  if confViolChain then c := { c with violChains := c.violChains + 1 }
  if hasOpen then o := { o with chainsWithSeg := o.chainsWithSeg + 1 }
  if openViolChain then o := { o with violChains := o.violChains + 1 }
  return ({ conf := c, openSeg := o }, !confViolChain, !confViolChain && !openViolChain)

structure GateDiffStat where
  diffFull : Nat := 0
  diffConf : Nat := 0
  diffWhenC7RawValid : Nat := 0
  diffWhenC7RawValidAll : Nat := 0
  rewrites : Nat := 0
  firstDiff : Option String := none
  deriving Inhabited

def GateDiffStat.merge (a b : GateDiffStat) : GateDiffStat :=
  { diffFull := a.diffFull + b.diffFull
    diffConf := a.diffConf + b.diffConf
    diffWhenC7RawValid := a.diffWhenC7RawValid + b.diffWhenC7RawValid
    diffWhenC7RawValidAll := a.diffWhenC7RawValidAll + b.diffWhenC7RawValidAll
    rewrites := a.rewrites + b.rewrites
    firstDiff := a.firstDiff.orElse fun () => b.firstDiff }

def isPrefixList {α : Type _} [BEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && isPrefixList as bs

def toConf (rs : List SegRow) : List SegRow :=
  rs.filter fun (_, _, k) => k.isSome

def recordGateDiff (st : GateDiffStat) (dir : Dir) (xs : List Int)
    (c7Rows gRows : List SegRow) (c7RV c7RVA : Bool)
    (parentConf curConf : List (Row Int)) : GateDiffStat :=
  let dFull := c7Rows != gRows
  let dConf := toConf c7Rows != toConf gRows
  let dRV := dFull && c7RV
  let dRVA := dFull && c7RVA
  let rw := !isPrefixList parentConf curConf
  { diffFull := st.diffFull + dFull.toNat
    diffConf := st.diffConf + dConf.toNat
    diffWhenC7RawValid := st.diffWhenC7RawValid + dRV.toNat
    diffWhenC7RawValidAll := st.diffWhenC7RawValidAll + dRVA.toNat
    rewrites := st.rewrites + rw.toNat
    firstDiff := if dFull then st.firstDiff.orElse fun () =>
      some s!"dir={fmtDir dir} v={xs} C7={fmtSegRows c7Rows} Gate={fmtSegRows gRows}" else st.firstDiff }

structure AllStat where
  total : Nat := 0
  invalid : Nat := 0
  c1 : AlgoStat := {}
  c8b : AlgoStat := {}
  c3 : AlgoStat := {}
  c4 : AlgoStat := {}
  c7 : AlgoStat := {}
  d1 : AlgoStat := {}
  d2 : AlgoStat := {}
  d3 : AlgoStat := {}
  gNext : AlgoStat := {}
  gBoth : AlgoStat := {}
  gCur : AlgoStat := {}
  diffNext : GateDiffStat := {}
  diffBoth : GateDiffStat := {}
  diffCur : GateDiffStat := {}
  nextVsBothDiff : Nat := 0
  deriving Inhabited

def AllStat.merge (a b : AllStat) : AllStat :=
  { total := a.total + b.total
    invalid := a.invalid + b.invalid
    c1 := a.c1.merge b.c1
    c8b := a.c8b.merge b.c8b
    c3 := a.c3.merge b.c3
    c4 := a.c4.merge b.c4
    c7 := a.c7.merge b.c7
    d1 := a.d1.merge b.d1
    d2 := a.d2.merge b.d2
    d3 := a.d3.merge b.d3
    gNext := a.gNext.merge b.gNext
    gBoth := a.gBoth.merge b.gBoth
    gCur := a.gCur.merge b.gCur
    diffNext := a.diffNext.merge b.diffNext
    diffBoth := a.diffBoth.merge b.diffBoth
    diffCur := a.diffCur.merge b.diffCur
    nextVsBothDiff := a.nextVsBothDiff + b.nextVsBothDiff }

structure ParentConfs where
  gNext : List (Row Int) := []
  gBoth : List (Row Int) := []
  gCur : List (Row Int) := []

def eval11 (dir : Dir) (xs : List Int) (pConfs : ParentConfs) (st : AllStat) : AllStat := Id.run do
  let ps := FM33.Eval.fromDir dir xs
  if !FM33.Eval.loyal xs ps then
    return { st with total := st.total + 1, invalid := st.invalid + 1 }
  let rC1 := runC1 ps 0
  let rC8b := runC8b ps 0
  let rC3 := runC3 ps 0
  let rC4 := runC4 ps 0
  let rC7 := runC7 ps 0
  let rD1 := projRows (traceD1 ps 0)
  let rD2 := projRows (traceD2 ps 0)
  let rD3 := projRows (traceD3 ps 0)
  let rowsNext := traceGateNext ps 0
  let rowsBoth := traceGateBoth ps 0
  let rowsCur := traceGateCur ps 0
  let rNext := projRows rowsNext
  let rBoth := projRows rowsBoth
  let rCur := projRows rowsCur
  let confNext := confirmedRows rowsNext
  let confBoth := confirmedRows rowsBoth
  let confCur := confirmedRows rowsCur
  let (stC1, _, _) := recordAlgo st.c1 dir xs ps rC1
  let (stC8b, _, _) := recordAlgo st.c8b dir xs ps rC8b
  let (stC3, _, _) := recordAlgo st.c3 dir xs ps rC3
  let (stC4, _, _) := recordAlgo st.c4 dir xs ps rC4
  let (stC7, c7RV, c7RVA) := recordAlgo st.c7 dir xs ps rC7
  let (stD1, _, _) := recordAlgo st.d1 dir xs ps rD1
  let (stD2, _, _) := recordAlgo st.d2 dir xs ps rD2
  let (stD3, _, _) := recordAlgo st.d3 dir xs ps rD3
  let (stGN, _, _) := recordAlgo st.gNext dir xs ps rNext
  let (stGB, _, _) := recordAlgo st.gBoth dir xs ps rBoth
  let (stGC, _, _) := recordAlgo st.gCur dir xs ps rCur
  let dN := recordGateDiff st.diffNext dir xs rC7 rNext c7RV c7RVA pConfs.gNext confNext
  let dB := recordGateDiff st.diffBoth dir xs rC7 rBoth c7RV c7RVA pConfs.gBoth confBoth
  let dC := recordGateDiff st.diffCur dir xs rC7 rCur c7RV c7RVA pConfs.gCur confCur
  let nbDiff := if rNext != rBoth then 1 else 0
  return {
    total := st.total + 1
    invalid := st.invalid
    c1 := stC1, c8b := stC8b, c3 := stC3, c4 := stC4, c7 := stC7
    d1 := stD1, d2 := stD2, d3 := stD3
    gNext := stGN, gBoth := stGB, gCur := stGC
    diffNext := dN, diffBoth := dB, diffCur := dC
    nextVsBothDiff := st.nextVsBothDiff + nbDiff }

/-- 仅在深度 10 计算三门父节点已确认段，在深度 11 执行全部 11 算法评估，跳过深度 1..9 的重复计算。 -/
partial def dfs11 (dir : Dir) (depth : Nat) (x : Nat) (up : Bool)
    (rev : List Int) (pConfs : ParentConfs) (st : AllStat) : AllStat := Id.run do
  if depth == 11 then
    return eval11 dir rev.reverse pConfs st
  else if depth == 10 then
    let xs := rev.reverse
    let ps := FM33.Eval.fromDir dir xs
    let cN := confirmedRows (traceGateNext ps 0)
    let cB := confirmedRows (traceGateBoth ps 0)
    let cC := confirmedRows (traceGateCur ps 0)
    let pC : ParentConfs := ⟨cN, cB, cC⟩
    let mut acc := st
    for y in [:6] do
      if (if up then x < y else y < x) then
        acc := dfs11 dir 11 y (!up) (Int.ofNat y :: rev) pC acc
    return acc
  else
    let mut acc := st
    for y in [:6] do
      if (if up then x < y else y < x) then
        acc := dfs11 dir (depth + 1) y (!up) (Int.ofNat y :: rev) pConfs acc
    return acc

def totalByDP (firstUp : Bool) (n : Nat) : Nat := Id.run do
  let mut counts := Array.replicate 6 1
  for i in [:n] do
    let stepUp := if i % 2 = 0 then firstUp else !firstUp
    counts := (List.range 6).toArray.map fun y =>
      (List.range 6).foldl (fun sum x =>
        if (if stepUp then x < y else y < x) then sum + counts[x]! else sum) 0
  return counts.foldl (· + ·) 0

def runDir11 (dir : Dir) : IO AllStat := do
  let firstUp := dir == .up
  let mut tasks : List (Task AllStat) := []
  for x in [:6] do
    for y in [:6] do
      if (if firstUp then x < y else y < x) then
        for z in [:6] do
          if (if firstUp then z < y else y < z) then
            let t := Task.spawn (prio := .dedicated) fun () =>
              dfs11 dir 2 z firstUp [Int.ofNat z, Int.ofNat y, Int.ofNat x] {} {}
            tasks := t :: tasks
  let mut merged : AllStat := {}
  for t in tasks.reverse do
    merged := merged.merge t.get
  let dp := totalByDP firstUp 11
  unless merged.total == dp && merged.invalid == 0 do
    throw (IO.userError s!"ENUM 11 CHECK FAILED dir={fmtDir dir} total={merged.total} dp={dp} invalid={merged.invalid}")
  return merged

def showAlgo (name : String) (a : AlgoStat) : IO Unit := do
  let c := a.conf
  let o := a.openSeg
  IO.println s!"  {name} | CONF: violSegs={c.violSegs}/{c.totalSegs} violChains={c.violChains}/{c.chainsWithSeg} (comm={c.failCommon},even={c.failEven},fwd={c.failForward},oth={c.failOther}) | OPEN: violSegs={o.violSegs}/{o.totalSegs} violChains={o.violChains}/{o.chainsWithSeg} (comm={o.failCommon},even={o.failEven},fwd={o.failForward},oth={o.failOther})"
  if let some w := c.firstViol then IO.println s!"    firstConfViol: {w}"
  if let some w := o.firstViol then IO.println s!"    firstOpenViol: {w}"

def showGateDiff (name : String) (g : GateDiffStat) : IO Unit := do
  IO.println s!"  {name}: rewrites={g.rewrites} diffFull={g.diffFull} diffConf={g.diffConf} diffWhenC7RV={g.diffWhenC7RawValid} diffWhenC7RVA={g.diffWhenC7RawValidAll}"
  if let some w := g.firstDiff then IO.println s!"    firstDiff: {w}"

def showSummary (title : String) (s : AllStat) : IO Unit := do
  IO.println s!"=== {title} (total={s.total}, invalid={s.invalid}, nextVsBothDiff={s.nextVsBothDiff}) ==="
  showAlgo "C1  (main) " s.c1
  showAlgo "C8b (old8b)" s.c8b
  showAlgo "C3  (M4a)  " s.c3
  showAlgo "C4  (M4b)  " s.c4
  showAlgo "C7  (Combo)" s.c7
  showAlgo "D1         " s.d1
  showAlgo "D2         " s.d2
  showAlgo "D3         " s.d3
  showAlgo "GateNext   " s.gNext
  showAlgo "GateBoth   " s.gBoth
  showAlgo "GateCur    " s.gCur
  showGateDiff "Diff GateNext vs C7" s.diffNext
  showGateDiff "Diff GateBoth vs C7" s.diffBoth
  showGateDiff "Diff GateCur  vs C7" s.diffCur
  (← IO.getStdout).flush

end FM33.Step4.Exhaust11

def main : IO Unit := do
  let up ← FM33.Step4.Exhaust11.runDir11 .up
  FM33.Step4.Exhaust11.showSummary "EXHAUSTIVE n=11 UP (prices 0..5)" up
  let dn ← FM33.Step4.Exhaust11.runDir11 .down
  FM33.Step4.Exhaust11.showSummary "EXHAUSTIVE n=11 DN (prices 0..5)" dn
  FM33.Step4.Exhaust11.showSummary "EXHAUSTIVE n=11 BOTH (prices 0..5)" (up.merge dn)
