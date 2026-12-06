import ChanExplore.ComboGate
import ChanExplore.ComboVariants
import ChanExplore.Candidates2474
import ChanTest.ClosedFixtures

namespace FM33.Step4.Enum

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open FM33.Table2474 (SegRow projSegs projRows runC1 runC3 runC4 runC7 runC8b)
open FM33.Absorb (Row confirmedRows)
open FM33.Combo (traceB81)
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

/-- 单段原始切片检查细粒度结果：`(ok, failCommon, failEven, failForward, failOther)`。 -/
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

structure ViolWitness where
  dir : Dir
  xs : List Int
  badSeg : SegRow
  trace : List SegRow
  failCommon : Bool
  failEven : Bool
  failForward : Bool
  failOther : Bool

def fmtViolWitness (w : ViolWitness) : String :=
  s!"dir={fmtDir w.dir} n={w.xs.length - 1} v={w.xs} bad={fmtSegRows [w.badSeg]} flags=(comm:{w.failCommon},even:{w.failEven},fwd:{w.failForward},oth:{w.failOther}) trace={fmtSegRows w.trace}"

structure BucketStat where
  chainsWithSeg : Nat := 0
  totalSegs : Nat := 0
  violChains : Nat := 0
  violSegs : Nat := 0
  failCommon : Nat := 0
  failEven : Nat := 0
  failForward : Nat := 0
  failOther : Nat := 0
  shortest : Option ViolWitness := none
  deriving Inhabited

def pickShorter (a b : Option ViolWitness) : Option ViolWitness :=
  match a, b with
  | none, y => y
  | x, none => x
  | some wa, some wb => if wa.xs.length ≤ wb.xs.length then some wa else some wb

def BucketStat.merge (a b : BucketStat) : BucketStat :=
  { chainsWithSeg := a.chainsWithSeg + b.chainsWithSeg
    totalSegs := a.totalSegs + b.totalSegs
    violChains := a.violChains + b.violChains
    violSegs := a.violSegs + b.violSegs
    failCommon := a.failCommon + b.failCommon
    failEven := a.failEven + b.failEven
    failForward := a.failForward + b.failForward
    failOther := a.failOther + b.failOther
    shortest := pickShorter a.shortest b.shortest }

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
          shortest := pickShorter c.shortest (some ⟨dir, xs, r, rows, fComm, fEven, fFwd, fOth⟩) }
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
          shortest := pickShorter o.shortest (some ⟨dir, xs, r, rows, fComm, fEven, fFwd, fOth⟩) }
  if hasConf then c := { c with chainsWithSeg := c.chainsWithSeg + 1 }
  if confViolChain then c := { c with violChains := c.violChains + 1 }
  if hasOpen then o := { o with chainsWithSeg := o.chainsWithSeg + 1 }
  if openViolChain then o := { o with violChains := o.violChains + 1 }
  return ({ conf := c, openSeg := o }, !confViolChain, !confViolChain && !openViolChain)

structure DiffWitness where
  dir : Dir
  xs : List Int
  baseRows : List SegRow
  varRows : List SegRow

def fmtDiffWitness (w : DiffWitness) : String :=
  s!"dir={fmtDir w.dir} n={w.xs.length - 1} v={w.xs} C7={fmtSegRows w.baseRows} Gate={fmtSegRows w.varRows}"

def pickShorterDiff (a b : Option DiffWitness) : Option DiffWitness :=
  match a, b with
  | none, y => y
  | x, none => x
  | some wa, some wb => if wa.xs.length ≤ wb.xs.length then some wa else some wb

structure GateDiffStat where
  diffFull : Nat := 0
  diffConf : Nat := 0
  diffWhenC7RawValid : Nat := 0
  diffWhenC7RawValidAll : Nat := 0
  rewrites : Nat := 0
  shortestFull : Option DiffWitness := none
  shortestConf : Option DiffWitness := none
  shortestWhenRawValid : Option DiffWitness := none
  shortestWhenRawValidAll : Option DiffWitness := none
  shortestRewrite : Option DiffWitness := none
  deriving Inhabited

def GateDiffStat.merge (a b : GateDiffStat) : GateDiffStat :=
  { diffFull := a.diffFull + b.diffFull
    diffConf := a.diffConf + b.diffConf
    diffWhenC7RawValid := a.diffWhenC7RawValid + b.diffWhenC7RawValid
    diffWhenC7RawValidAll := a.diffWhenC7RawValidAll + b.diffWhenC7RawValidAll
    rewrites := a.rewrites + b.rewrites
    shortestFull := pickShorterDiff a.shortestFull b.shortestFull
    shortestConf := pickShorterDiff a.shortestConf b.shortestConf
    shortestWhenRawValid := pickShorterDiff a.shortestWhenRawValid b.shortestWhenRawValid
    shortestWhenRawValidAll := pickShorterDiff a.shortestWhenRawValidAll b.shortestWhenRawValidAll
    shortestRewrite := pickShorterDiff a.shortestRewrite b.shortestRewrite }

def isPrefixList {α : Type _} [BEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && isPrefixList as bs

def toConf (rs : List SegRow) : List SegRow :=
  rs.filter fun (_, _, k) => k.isSome

def recordGateDiff (st : GateDiffStat) (dir : Dir) (xs : List Int)
    (c7Rows gRows : List SegRow) (c7RawValid c7RawValidAll : Bool)
    (parentConf curConf : List (Row Int)) : GateDiffStat :=
  let dFull := c7Rows != gRows
  let dConf := toConf c7Rows != toConf gRows
  let dRV := dFull && c7RawValid
  let dRVA := dFull && c7RawValidAll
  let rw := !isPrefixList parentConf curConf
  let w : DiffWitness := ⟨dir, xs, c7Rows, gRows⟩
  { diffFull := st.diffFull + dFull.toNat
    diffConf := st.diffConf + dConf.toNat
    diffWhenC7RawValid := st.diffWhenC7RawValid + dRV.toNat
    diffWhenC7RawValidAll := st.diffWhenC7RawValidAll + dRVA.toNat
    rewrites := st.rewrites + rw.toNat
    shortestFull := if dFull then pickShorterDiff st.shortestFull (some w) else st.shortestFull
    shortestConf := if dConf then pickShorterDiff st.shortestConf (some w) else st.shortestConf
    shortestWhenRawValid := if dRV then pickShorterDiff st.shortestWhenRawValid (some w) else st.shortestWhenRawValid
    shortestWhenRawValidAll := if dRVA then pickShorterDiff st.shortestWhenRawValidAll (some w) else st.shortestWhenRawValidAll
    shortestRewrite := if rw then pickShorterDiff st.shortestRewrite
      (some ⟨dir, xs, projRows parentConf, projRows curConf⟩) else st.shortestRewrite }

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

def evalChain (dir : Dir) (xs : List Int) (pConfs : ParentConfs) (st : AllStat)
    (checkAllPrefixes : Bool := false) : AllStat × ParentConfs := Id.run do
  let ps := FM33.Eval.fromDir dir xs
  if !FM33.Eval.loyal xs ps then
    return ({ st with total := st.total + 1, invalid := st.invalid + 1 }, pConfs)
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
  let mut dN := recordGateDiff st.diffNext dir xs rC7 rNext c7RV c7RVA pConfs.gNext confNext
  let mut dB := recordGateDiff st.diffBoth dir xs rC7 rBoth c7RV c7RVA pConfs.gBoth confBoth
  let mut dC := recordGateDiff st.diffCur dir xs rC7 rCur c7RV c7RVA pConfs.gCur confCur
  if checkAllPrefixes then
    let mut rwN := false
    let mut badPreN : List (Row Int) := []
    let mut rwB := false
    let mut badPreB : List (Row Int) := []
    let mut rwC := false
    let mut badPreC : List (Row Int) := []
    for k in [1 : ps.length] do
      let sub := ps.take k
      if !rwN then
        let pre := confirmedRows (traceGateNext sub 0)
        if !isPrefixList pre confNext then rwN := true; badPreN := pre
      if !rwB then
        let pre := confirmedRows (traceGateBoth sub 0)
        if !isPrefixList pre confBoth then rwB := true; badPreB := pre
      if !rwC then
        let pre := confirmedRows (traceGateCur sub 0)
        if !isPrefixList pre confCur then rwC := true; badPreC := pre
    if rwN then
      dN := { dN with rewrites := dN.rewrites + 1
                      shortestRewrite := pickShorterDiff dN.shortestRewrite
                        (some ⟨dir, xs, projRows badPreN, projRows confNext⟩) }
    if rwB then
      dB := { dB with rewrites := dB.rewrites + 1
                      shortestRewrite := pickShorterDiff dB.shortestRewrite
                        (some ⟨dir, xs, projRows badPreB, projRows confBoth⟩) }
    if rwC then
      dC := { dC with rewrites := dC.rewrites + 1
                      shortestRewrite := pickShorterDiff dC.shortestRewrite
                        (some ⟨dir, xs, projRows badPreC, projRows confCur⟩) }
  let nbDiff := if rNext != rBoth then 1 else 0
  return ({
    total := st.total + 1
    invalid := st.invalid
    c1 := stC1, c8b := stC8b, c3 := stC3, c4 := stC4, c7 := stC7
    d1 := stD1, d2 := stD2, d3 := stD3
    gNext := stGN, gBoth := stGB, gCur := stGC
    diffNext := dN, diffBoth := dB, diffCur := dC
    nextVsBothDiff := st.nextVsBothDiff + nbDiff }, ⟨confNext, confBoth, confCur⟩)

partial def dfs (dir : Dir) (maxN : Nat) (depth : Nat) (x : Nat) (up : Bool)
    (rev : List Int) (pConfs : ParentConfs) (arr : Array AllStat) : Array AllStat := Id.run do
  let mut arr := arr
  let mut curConfs := pConfs
  if depth > 0 then
    let xs := rev.reverse
    let (st', confs') := evalChain dir xs pConfs arr[depth]! false
    arr := arr.set! depth st'
    curConfs := confs'
  if depth < maxN then
    for y in [:6] do
      if (if up then x < y else y < x) then
        arr := dfs dir maxN (depth + 1) y (!up) (Int.ofNat y :: rev) curConfs arr
  return arr

def totalByDP (firstUp : Bool) (n : Nat) : Nat := Id.run do
  let mut counts := Array.replicate 6 1
  for i in [:n] do
    let stepUp := if i % 2 = 0 then firstUp else !firstUp
    counts := (List.range 6).toArray.map fun y =>
      (List.range 6).foldl (fun sum x =>
        if (if stepUp then x < y else y < x) then sum + counts[x]! else sum) 0
  return counts.foldl (· + ·) 0

def spawnDirEnum (dir : Dir) (maxN : Nat) : IO (AllStat × List (Task (Array AllStat))) := do
  let firstUp := dir == .up
  let mut st1 : AllStat := {}
  let mut tasks : List (Task (Array AllStat)) := []
  for x in [:6] do
    for y in [:6] do
      if (if firstUp then x < y else y < x) then
        let (st1', conf1) := evalChain dir [Int.ofNat x, Int.ofNat y] {} st1 false
        st1 := st1'
        if maxN >= 2 then
          for z in [:6] do
            if (if firstUp then z < y else y < z) then
              let t := Task.spawn (prio := .dedicated) fun () =>
                let init := Array.replicate (maxN + 1) ({} : AllStat)
                dfs dir maxN 2 z firstUp [Int.ofNat z, Int.ofNat y, Int.ofNat x] conf1 init
              tasks := t :: tasks
  return (st1, tasks.reverse)

def collectDirEnum (dir : Dir) (maxN : Nat) (st1 : AllStat)
    (tasks : List (Task (Array AllStat))) : IO (Array AllStat) := do
  let firstUp := dir == .up
  let mut merged := Array.replicate (maxN + 1) ({} : AllStat)
  if maxN >= 1 then
    merged := merged.set! 1 st1
  for t in tasks do
    let res := t.get
    for n in [2 : maxN + 1] do
      merged := merged.set! n (merged[n]!.merge res[n]!)
  for n in [1 : maxN + 1] do
    let dp := totalByDP firstUp n
    let s := merged[n]!
    unless s.total == dp && s.invalid == 0 do
      throw (IO.userError s!"ENUM CHECK FAILED dir={fmtDir dir} n={n} total={s.total} dp={dp} invalid={s.invalid}")
  return merged

def showAlgo (name : String) (a : AlgoStat) : IO Unit := do
  let c := a.conf
  let o := a.openSeg
  IO.println s!"  {name} | CONF: violSegs={c.violSegs}/{c.totalSegs} violChains={c.violChains}/{c.chainsWithSeg} (comm={c.failCommon},even={c.failEven},fwd={c.failForward},oth={c.failOther}) | OPEN: violSegs={o.violSegs}/{o.totalSegs} violChains={o.violChains}/{o.chainsWithSeg} (comm={o.failCommon},even={o.failEven},fwd={o.failForward},oth={o.failOther})"
  if let some w := c.shortest then
    IO.println s!"    shortestConfViol: {fmtViolWitness w}"
  if let some w := o.shortest then
    IO.println s!"    shortestOpenViol: {fmtViolWitness w}"

def showGateDiff (name : String) (g : GateDiffStat) : IO Unit := do
  IO.println s!"  {name}: rewrites={g.rewrites} diffFull={g.diffFull} diffConf={g.diffConf} diffWhenC7RV={g.diffWhenC7RawValid} diffWhenC7RVA={g.diffWhenC7RawValidAll}"
  if let some w := g.shortestFull then
    IO.println s!"    shortestFullDiff: {fmtDiffWitness w}"
  if let some w := g.shortestConf then
    IO.println s!"    shortestConfDiff: {fmtDiffWitness w}"
  if let some w := g.shortestWhenRawValid then
    IO.println s!"    shortestWhenC7RV: {fmtDiffWitness w}"
  if let some w := g.shortestWhenRawValidAll then
    IO.println s!"    shortestWhenC7RVA: {fmtDiffWitness w}"
  if let some w := g.shortestRewrite then
    IO.println s!"    shortestRewrite: {fmtDiffWitness w}"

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

def runOneRandomLen (baseSeed : Nat) (perLen : Nat) (maxP : Nat) (n : Nat) : AllStat := Id.run do
  let mut seed := baseSeed
  let mut stN : AllStat := {}
  for dir in [Dir.up, Dir.down] do
    let firstUp := dir == .up
    for _ in [:perLen] do
      let (s', xs) := genRandom seed n maxP firstUp
      seed := s'
      let (st', _) := evalChain dir xs {} stN true
      stN := st'
  return stN

def runRandomBatch (label : String) (seedBase : Nat) (perLen : Nat) (maxP : Nat) (minN maxN : Nat) : IO Unit := do
  IO.println s!"\n=== RANDOM BATCH {label} (n={minN}..{maxN}, prices 0..{maxP}, {perLen}/len/dir) ==="
  (← IO.getStdout).flush
  let lens := (List.range (maxN - minN + 1)).map (minN + ·)
  let tasks := lens.map fun n =>
    Task.spawn (prio := .dedicated) fun () =>
      let seed := (seedBase + n * 1000003) % 2147483647
      (n, runOneRandomLen seed perLen maxP n)
  let mut grand : AllStat := {}
  for t in tasks do
    let (n, stN) := t.get
    grand := grand.merge stN
    IO.println s!"[RND {label} n={n}] total={stN.total} C4={stN.c4.conf.violSegs}/{stN.c4.conf.totalSegs}(o:{stN.c4.openSeg.violSegs}) C7={stN.c7.conf.violSegs}/{stN.c7.conf.totalSegs}(o:{stN.c7.openSeg.violSegs}) D1={stN.d1.conf.violSegs}/{stN.d1.conf.totalSegs} D2={stN.d2.conf.violSegs}/{stN.d2.conf.totalSegs} D3={stN.d3.conf.violSegs}/{stN.d3.conf.totalSegs} GN_rw={stN.diffNext.rewrites} GB_rw={stN.diffBoth.rewrites} GC_rw={stN.diffCur.rewrites} diffN={stN.diffNext.diffFull}"
    (← IO.getStdout).flush
  showSummary s!"RANDOM {label} TOTAL (n={minN}..{maxN}, prices 0..{maxP})" grand

def runExhaustive (maxN : Nat) : IO Unit := do
  let (up1, upTasks) ← spawnDirEnum .up maxN
  let (dn1, dnTasks) ← spawnDirEnum .down maxN
  let upArr ← collectDirEnum .up maxN up1 upTasks
  let dnArr ← collectDirEnum .down maxN dn1 dnTasks
  let mut grand10 : AllStat := {}
  let mut grandAll : AllStat := {}
  IO.println s!"=== EXHAUSTIVE ENUM (prices 0..5, n=1..{maxN}, both dirs) ==="
  for n in [1 : maxN + 1] do
    let b := upArr[n]!.merge dnArr[n]!
    if n ≤ 10 then grand10 := grand10.merge b
    grandAll := grandAll.merge b
    IO.println s!"[n={n}] total={b.total} C4_conf={b.c4.conf.violSegs}/{b.c4.conf.totalSegs}(o:{b.c4.openSeg.violSegs}) C7_conf={b.c7.conf.violSegs}/{b.c7.conf.totalSegs}(o:{b.c7.openSeg.violSegs}) D1={b.d1.conf.violSegs}(o:{b.d1.openSeg.violSegs}) D2={b.d2.conf.violSegs}(o:{b.d2.openSeg.violSegs}) D3={b.d3.conf.violSegs}(o:{b.d3.openSeg.violSegs}) GN_rw={b.diffNext.rewrites} GB_rw={b.diffBoth.rewrites} GC_rw={b.diffCur.rewrites} diffN={b.diffNext.diffFull} diffC={b.diffCur.diffFull}"
    (← IO.getStdout).flush
  if maxN ≥ 10 then
    showSummary "EXHAUSTIVE n=1..10 (prices 0..5, both dirs)" grand10
  showSummary s!"EXHAUSTIVE n=1..{maxN} (prices 0..5, both dirs)" grandAll

end FM33.Step4.Enum

def main (args : List String) : IO Unit := do
  match args with
  | ["exhaust", maxStr] =>
    FM33.Step4.Enum.runExhaustive (maxStr.toNat?.getD 11)
  | ["random"] =>
    FM33.Step4.Enum.runRandomBatch "P8" 20261205 4000 8 12 24
    FM33.Step4.Enum.runRandomBatch "P16" 20269999 4000 16 12 24
  | ["all"] =>
    FM33.Step4.Enum.runExhaustive 11
    FM33.Step4.Enum.runRandomBatch "P8" 20261205 4000 8 12 24
    FM33.Step4.Enum.runRandomBatch "P16" 20269999 4000 16 12 24
  | _ =>
    FM33.Step4.Enum.runExhaustive 8
