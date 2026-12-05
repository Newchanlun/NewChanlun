import ChanExplore.ComboVariants
import ChanTest.Table2474Input
import ChanTest.ClosedFixtures

namespace FM33.Combo.Enum

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open FM33.Table2474 (SegRow projRows allCases pensOfInt)
open FM33.Absorb (Row confirmedRows)
open FM33.Combo (traceB81)
open FM33.Combo.Variants (traceD1 traceD2 traceD3)

def fmtDir (d : Dir) : String :=
  if d = .up then "up" else "down"

def fmtKind : Option SegTermKind → String
  | none => "O"
  | some .noGap => "N"
  | some .secondFractal => "F"

def fmtSegRows (rs : List SegRow) : String :=
  "[" ++ String.intercalate ", " (rs.map fun (a, b, k) => s!"({a}→{b} {fmtKind k})") ++ "]"

def toConf (rs : List SegRow) : List SegRow :=
  rs.filter fun (_, _, k) => k.isSome

/-- 检查单段的两端是否为其覆盖原始笔区间的实际极值。返回 `(startOk, endOk)`。 -/
def checkSegExtrema (ps : Array (Pen Int)) (r : Row Int) : Bool × Bool := Id.run do
  let loIdx := r.seg.firstPen
  let hiIdx := r.endVertex
  if loIdx >= hiIdx || hiIdx > ps.size then
    return (false, false)
  let some pFirst := ps[loIdx]? | return (false, false)
  let some pLast := ps[hiIdx - 1]? | return (false, false)
  let vStart := pFirst.start.pivot.extreme
  let vEnd := pLast.stop.pivot.extreme
  let mut minV := pFirst.range.lo
  let mut maxV := pFirst.range.hi
  for idx in [loIdx + 1 : hiIdx] do
    if let some p := ps[idx]? then
      let rng := p.range
      if rng.lo < minV then minV := rng.lo
      if rng.hi > maxV then maxV := rng.hi
  if r.seg.a.dir == .up then
    return (vStart == minV, vEnd == maxV)
  else
    return (vStart == maxV, vEnd == minV)

structure VarStat where
  diffSegFull : Nat := 0
  diffSegConf : Nat := 0
  diffRowFull : Nat := 0
  firstSegFull : Option (Dir × List Int × List SegRow × List SegRow) := none
  firstSegConf : Option (Dir × List Int × List SegRow × List SegRow) := none
  firstRowFull : Option (Dir × List Int × List SegRow × List SegRow) := none
  deriving Inhabited

def VarStat.record (st : VarStat) (dir : Dir) (xs : List Int)
    (rc rv : List (Row Int)) (sc sv : List SegRow) : VarStat :=
  let dSF := sc != sv
  let dSC := toConf sc != toConf sv
  let dRF := rc != rv
  { diffSegFull := st.diffSegFull + dSF.toNat
    diffSegConf := st.diffSegConf + dSC.toNat
    diffRowFull := st.diffRowFull + dRF.toNat
    firstSegFull := if dSF && st.firstSegFull.isNone then some (dir, xs, sc, sv) else st.firstSegFull
    firstSegConf := if dSC && st.firstSegConf.isNone then some (dir, xs, sc, sv) else st.firstSegConf
    firstRowFull := if dRF && st.firstRowFull.isNone then some (dir, xs, sc, sv) else st.firstRowFull }

def VarStat.merge (a b : VarStat) : VarStat :=
  { diffSegFull := a.diffSegFull + b.diffSegFull
    diffSegConf := a.diffSegConf + b.diffSegConf
    diffRowFull := a.diffRowFull + b.diffRowFull
    firstSegFull := a.firstSegFull.orElse (fun _ => b.firstSegFull)
    firstSegConf := a.firstSegConf.orElse (fun _ => b.firstSegConf)
    firstRowFull := a.firstRowFull.orElse (fun _ => b.firstRowFull) }

structure ExtremaStat where
  chainsWithSeg : Nat := 0
  totalSegs : Nat := 0
  violChains : Nat := 0
  violSegs : Nat := 0
  violStartSegs : Nat := 0
  violEndSegs : Nat := 0
  violBothSegs : Nat := 0
  firstViol : Option (Dir × List Int × SegRow × Bool × Bool) := none
  firstStartViol : Option (Dir × List Int × SegRow) := none
  firstEndViol : Option (Dir × List Int × SegRow) := none
  deriving Inhabited

def ExtremaStat.merge (a b : ExtremaStat) : ExtremaStat :=
  { chainsWithSeg := a.chainsWithSeg + b.chainsWithSeg
    totalSegs := a.totalSegs + b.totalSegs
    violChains := a.violChains + b.violChains
    violSegs := a.violSegs + b.violSegs
    violStartSegs := a.violStartSegs + b.violStartSegs
    violEndSegs := a.violEndSegs + b.violEndSegs
    violBothSegs := a.violBothSegs + b.violBothSegs
    firstViol := a.firstViol.orElse (fun _ => b.firstViol)
    firstStartViol := a.firstStartViol.orElse (fun _ => b.firstStartViol)
    firstEndViol := a.firstEndViol.orElse (fun _ => b.firstEndViol) }

abbrev Hit := List Int × Nat × Nat
structure Ends where
  total : Nat := 0
  bad : Nat := 0
  start : Nat := 0
  stop : Nat := 0
  both : Nat := 0
  fstStart : Option Hit := none
  fstStop : Option Hit := none
  fstBoth : Option Hit := none
  deriving Inhabited, Repr

def Ends.merge (a b : Ends) : Ends :=
  ⟨a.total + b.total, a.bad + b.bad, a.start + b.start, a.stop + b.stop, a.both + b.both,
   a.fstStart <|> b.fstStart, a.fstStop <|> b.fstStop, a.fstBoth <|> b.fstBoth⟩

def recordVertices (xs : List Int) (rows : List SegRow) (base : Nat) (counts : Array Ends) : Array Ends := Id.run do
  let mut out := counts
  for ((i, j, k), ix) in rows.zipIdx do
    if k.isNone then continue
    let span := (xs.drop i).take (j+1-i)
    if !(i < j && j < xs.length) then panic! "无效原始跨度"
    let up := xs[i]! < xs[i+1]!
    let a := span.any fun v => if up then v < xs[i]! else xs[i]! < v
    let b := span.any fun v => if up then xs[j]! < v else v < xs[j]!
    let slot := base + (if ix == 0 then 0 else 1)
    let h := out[slot]!
    let w := some (xs,i,j)
    out := out.set! slot ⟨h.total+1, h.bad+(a||b).toNat, h.start+a.toNat, h.stop+b.toNat,
      h.both+(a&&b).toNat, h.fstStart <|> (if a then w else none),
      h.fstStop <|> (if b then w else none), h.fstBoth <|> (if a && b then w else none)⟩
  return out

abbrev Rows := List (Row Int)
abbrev RwHit := List Int × Nat
structure LenStat where
  corners : Array Ends := Array.replicate 6 {}
  rws : Array Nat := #[0,0,0,0]
  exs : Array (Option RwHit) := Array.replicate 4 none
  total : Nat := 0
  invalid : Nat := 0
  rewrites : Nat := 0
  firstRewrite : Option (Dir × List Int × List SegRow × List SegRow) := none
  confExt : ExtremaStat := {}
  openExt : ExtremaStat := {}
  d1 : VarStat := {}
  d2 : VarStat := {}
  d3 : VarStat := {}
  deriving Inhabited

def LenStat.merge (a b : LenStat) : LenStat :=
  { corners := Array.zipWith Ends.merge a.corners b.corners
    rws := Array.zipWith (· + ·) a.rws b.rws
    exs := Array.zipWith (fun x y => x <|> y) a.exs b.exs
    total := a.total + b.total
    invalid := a.invalid + b.invalid
    rewrites := a.rewrites + b.rewrites
    firstRewrite := a.firstRewrite.orElse (fun _ => b.firstRewrite)
    confExt := a.confExt.merge b.confExt
    openExt := a.openExt.merge b.openExt
    d1 := a.d1.merge b.d1
    d2 := a.d2.merge b.d2
    d3 := a.d3.merge b.d3 }

def isPrefixList {α : Type _} [BEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && isPrefixList as bs

def recordExtrema (st : ExtremaStat) (dir : Dir) (xs : List Int) (psArr : Array (Pen Int))
    (rows : List (Row Int)) : ExtremaStat := Id.run do
  if rows.isEmpty then return st
  let mut s := { st with chainsWithSeg := st.chainsWithSeg + 1 }
  let mut anyViol := false
  for r in rows do
    let (sOk, eOk) := checkSegExtrema psArr r
    s := { s with totalSegs := s.totalSegs + 1 }
    if !sOk || !eOk then
      anyViol := true
      let sr : SegRow := (r.seg.firstPen, r.endVertex, r.seg.endedBy)
      s := { s with
        violSegs := s.violSegs + 1
        violStartSegs := s.violStartSegs + (!sOk).toNat
        violEndSegs := s.violEndSegs + (!eOk).toNat
        violBothSegs := s.violBothSegs + (!sOk && !eOk).toNat
        firstViol := if s.firstViol.isNone then some (dir, xs, sr, sOk, eOk) else s.firstViol
        firstStartViol := if !sOk && s.firstStartViol.isNone then some (dir, xs, sr) else s.firstStartViol
        firstEndViol := if !eOk && s.firstEndViol.isNone then some (dir, xs, sr) else s.firstEndViol }
  if anyViol then
    s := { s with violChains := s.violChains + 1 }
  return s

def evalNode (dir : Dir) (xs : List Int) (parentConf : Array Rows) (st : LenStat) :
    LenStat × Array Rows := Id.run do
  let ps := FM33.Eval.fromDir dir xs
  if !FM33.Eval.loyal xs ps then
    return ({ st with total := st.total + 1, invalid := st.invalid + 1 }, parentConf)
  let rc := traceB81 ps 0
  let confC := confirmedRows rc
  let sc := projRows rc
  let mut st' := { st with total := st.total + 1 }
  if !isPrefixList parentConf[0]! confC then
    st' := { st' with
      rewrites := st'.rewrites + 1
      firstRewrite := if st'.firstRewrite.isNone then
        some (dir, xs, projRows parentConf[0]!, projRows confC) else st'.firstRewrite }
  let psArr := ps.toArray
  let openRows := rc.filter fun r => r.seg.endedBy.isNone
  st' := { st' with
    confExt := recordExtrema st'.confExt dir xs psArr confC
    openExt := recordExtrema st'.openExt dir xs psArr openRows }
  let r1 := traceD1 ps 0
  let r2 := traceD2 ps 0
  let r3 := traceD3 ps 0
  st' := { st' with
    d1 := st'.d1.record dir xs rc r1 sc (projRows r1)
    d2 := st'.d2.record dir xs rc r2 sc (projRows r2)
    d3 := st'.d3.record dir xs rc r3 sc (projRows r3) }
  let confs := #[confC,confirmedRows r1,confirmedRows r2,confirmedRows r3]
  let cs := recordVertices xs sc 0 st'.corners
  let cs := recordVertices xs (FM33.Table2474.runC1 ps 0) 2 cs
  let cs := recordVertices xs (FM33.Table2474.runC8b ps 0) 4 cs
  let mut cnt := st'.rws
  let mut ex := st'.exs
  for i in [:4] do
    if !isPrefixList parentConf[i]! confs[i]! then
      cnt := cnt.set! i (cnt[i]!+1)
      ex := ex.set! i (ex[i]! <|> some (xs, xs.length-2))
  return ({st' with corners := cs, rws := cnt, exs := ex}, confs)

/-- 一次深度优先遍历同时采集所有长度 `1..maxN` 的节点，并把父节点已确认段传给子节点核查延拓稳定。 -/
partial def dfs (dir : Dir) (maxN : Nat) (depth : Nat) (x : Nat) (up : Bool)
    (rev : List Int) (parentConf : Array Rows) (arr : Array LenStat) : Array LenStat := Id.run do
  let mut arr := arr
  let mut curConf := parentConf
  if depth > 0 then
    let xs := rev.reverse
    let (st', conf') := evalNode dir xs parentConf arr[depth]!
    arr := arr.set! depth st'
    curConf := conf'
  if depth < maxN then
    for y in [:6] do
      if (if up then x < y else y < x) then
        arr := dfs dir maxN (depth + 1) y (!up) (Int.ofNat y :: rev) curConf arr
  return arr

def totalByDP (firstUp : Bool) (n : Nat) : Nat := Id.run do
  let mut counts := Array.replicate 6 1
  for i in [:n] do
    let stepUp := if i % 2 = 0 then firstUp else !firstUp
    counts := (List.range 6).toArray.map fun y =>
      (List.range 6).foldl (fun sum x =>
        if (if stepUp then x < y else y < x) then sum + counts[x]! else sum) 0
  return counts.foldl (· + ·) 0

def run26Cases : IO Unit := do
  IO.println "=== 26 CASES CHECK (Combo vs D1, D2, D3) ==="
  let mut mC := 0; let mut m1 := 0; let mut m2 := 0; let mut m3 := 0
  for (name, _, vs, exp) in allCases do
    let ps := pensOfInt vs
    let rc := projRows (traceB81 ps 0)
    let r1 := projRows (traceD1 ps 0)
    let r2 := projRows (traceD2 ps 0)
    let r3 := projRows (traceD3 ps 0)
    if rc == exp then mC := mC + 1
    if r1 == exp then m1 := m1 + 1
    if r2 == exp then m2 := m2 + 1
    if r3 == exp then m3 := m3 + 1
    if rc != exp || r1 != rc || r2 != rc || r3 != rc then
      IO.println s!"  DIFF {name}: exp={fmtSegRows exp} C={fmtSegRows rc} D1={fmtSegRows r1} D2={fmtSegRows r2} D3={fmtSegRows r3}"
  IO.println s!"26-case match counts: Combo={mC}/26 D1={m1}/26 D2={m2}/26 D3={m3}/26"

def showVar (label : String) (v : VarStat) : IO Unit := do
  IO.println s!"  {label}: diffSegFull={v.diffSegFull} diffSegConf={v.diffSegConf} diffRowFull={v.diffRowFull}"
  if let some (d, xs, sc, sv) := v.firstSegFull then
    IO.println s!"    shortestSegFull (dir={fmtDir d}, n={xs.length - 1}): {xs} Combo={fmtSegRows sc} Var={fmtSegRows sv}"
  if let some (d, xs, sc, sv) := v.firstSegConf then
    IO.println s!"    shortestSegConf (dir={fmtDir d}, n={xs.length - 1}): {xs} Combo={fmtSegRows sc} Var={fmtSegRows sv}"
  if let some (d, xs, sc, sv) := v.firstRowFull then
    IO.println s!"    shortestRowFull (dir={fmtDir d}, n={xs.length - 1}): {xs} Combo={fmtSegRows sc} Var={fmtSegRows sv}"

def showExt (label : String) (e : ExtremaStat) : IO Unit := do
  IO.println s!"  {label}: chainsWithSeg={e.chainsWithSeg} violChains={e.violChains} totalSegs={e.totalSegs} violSegs={e.violSegs} (start={e.violStartSegs}, end={e.violEndSegs}, both={e.violBothSegs})"
  if let some (d, xs, sr, sOk, eOk) := e.firstViol then
    IO.println s!"    firstViol (dir={fmtDir d}, n={xs.length - 1}, startOk={sOk}, endOk={eOk}): {xs} seg={fmtSegRows [sr]}"
  if let some (d, xs, sr) := e.firstStartViol then
    IO.println s!"    firstStartViol (dir={fmtDir d}, n={xs.length - 1}): {xs} seg={fmtSegRows [sr]}"
  if let some (d, xs, sr) := e.firstEndViol then
    IO.println s!"    firstEndViol (dir={fmtDir d}, n={xs.length - 1}): {xs} seg={fmtSegRows [sr]}"

def spawnDirEnum (dir : Dir) (maxN : Nat) :
    IO (LenStat × List (Task (Array LenStat))) := do
  let firstUp := dir == .up
  let mut st1 : LenStat := {}
  let mut tasks : List (Task (Array LenStat)) := []
  for x in [:6] do
    for y in [:6] do
      if (if firstUp then x < y else y < x) then
        let (st1', conf1) := evalNode dir [Int.ofNat x, Int.ofNat y] (Array.replicate 4 []) st1
        st1 := st1'
        if maxN >= 2 then
          for z in [:6] do
            if (if firstUp then z < y else y < z) then
              let t := Task.spawn (prio := .default) fun () =>
                let init := Array.replicate (maxN + 1) ({} : LenStat)
                dfs dir maxN 2 z firstUp [Int.ofNat z, Int.ofNat y, Int.ofNat x] conf1 init
              tasks := t :: tasks
  return (st1, tasks.reverse)

def collectDirEnum (dir : Dir) (maxN : Nat) (st1 : LenStat)
    (tasks : List (Task (Array LenStat))) : IO (Array LenStat) := do
  let firstUp := dir == .up
  let mut merged := Array.replicate (maxN + 1) ({} : LenStat)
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

def runOneRandomLen (baseSeed : Nat) (perLen : Nat) (maxP : Nat) (n : Nat) : LenStat := Id.run do
  let mut seed := baseSeed
  let mut stN : LenStat := {}
  for dir in [Dir.up, Dir.down] do
    let firstUp := dir == .up
    for _ in [:perLen] do
      let (s', xs) := genRandom seed n maxP firstUp
      seed := s'
      let ps := FM33.Eval.fromDir dir xs
      if !FM33.Eval.loyal xs ps then
        stN := { stN with total := stN.total + 1, invalid := stN.invalid + 1 }
        continue
      let rc := traceB81 ps 0
      let confFull := confirmedRows rc
      let sc := projRows rc
      let ds := #[traceB81 (P := Int), traceD1, traceD2, traceD3]
      let full := ds.map fun tr => confirmedRows (tr ps 0)
      let mut rw := stN.rws
      let mut ex := stN.exs
      for j in [:4] do
        let mut bad := false
        for k in [1 : ps.length] do
          let old := confirmedRows (ds[j]! (ps.take k) 0)
          if !isPrefixList old full[j]! then
            if !bad then rw := rw.set! j (rw[j]!+1)
            bad := true
            ex := ex.set! j (ex[j]! <|> some (xs,k))
      stN := {stN with total := stN.total+1, rws := rw, exs := ex, rewrites := rw[0]!}
      let psArr := ps.toArray
      let openRows := rc.filter fun r => r.seg.endedBy.isNone
      stN := { stN with
        confExt := recordExtrema stN.confExt dir xs psArr confFull
        openExt := recordExtrema stN.openExt dir xs psArr openRows }
      let r1 := traceD1 ps 0
      let r2 := traceD2 ps 0
      let r3 := traceD3 ps 0
      stN := { stN with
        d1 := stN.d1.record dir xs rc r1 sc (projRows r1)
        d2 := stN.d2.record dir xs rc r2 sc (projRows r2)
        d3 := stN.d3.record dir xs rc r3 sc (projRows r3) }
  return stN

def runRandomSamples (perLen : Nat) (maxP : Nat) (minN maxN : Nat) : IO Unit := do
  IO.println s!"=== RANDOM SAMPLES (n={minN}..{maxN}, prices 0..{maxP}, {perLen} per len per dir) ==="
  (← IO.getStdout).flush
  let lens := (List.range (maxN - minN + 1)).map (minN + ·)
  let tasks := lens.map fun n =>
    Task.spawn (prio := .default) fun () =>
      let seed := (20261205 + n * 1000003) % 2147483647
      (n, runOneRandomLen seed perLen maxP n)
  let mut grand : LenStat := {}
  for t in tasks do
    let (n, stN) := t.get
    grand := grand.merge stN
    IO.println s!"长样本 {n} 改写 {repr stN.rws} 见证 {repr stN.exs}"
    IO.println s!"[RND n={n}] total={stN.total} invalid={stN.invalid} rewrites={stN.rewrites} confViol={stN.confExt.violSegs}/{stN.confExt.totalSegs}(s:{stN.confExt.violStartSegs},e:{stN.confExt.violEndSegs}) openViol={stN.openExt.violSegs}/{stN.openExt.totalSegs} D1={stN.d1.diffSegFull} D2={stN.d2.diffSegFull} D3={stN.d3.diffSegFull}/{stN.d3.diffRowFull}"
    (← IO.getStdout).flush
  IO.println s!"=== RANDOM GRAND TOTAL total={grand.total} invalid={grand.invalid} rewrites={grand.rewrites} ==="
  IO.println s!"改写合计 {repr grand.rws} 见证 {repr grand.exs}"
  for i in [:6] do
    IO.println s!"端点合计 {i}: {repr grand.corners[i]!}"
  showExt "Confirmed" grand.confExt
  showExt "OpenTail" grand.openExt
  showVar "D1 (kline before)" grand.d1
  showVar "D2 (gap after merge)" grand.d2
  showVar "D3 (sweep1)" grand.d3
  (← IO.getStdout).flush

def runAll (maxN : Nat) : IO Unit := do
  run26Cases
  (← IO.getStdout).flush
  let (up1, upTasks) ← spawnDirEnum .up maxN
  let (dn1, dnTasks) ← spawnDirEnum .down maxN
  let upArr ← collectDirEnum .up maxN up1 upTasks
  let dnArr ← collectDirEnum .down maxN dn1 dnTasks
  let mut grandUp : LenStat := {}
  let mut grandDn : LenStat := {}
  IO.println s!"=== EXHAUSTIVE ENUM (prices 0..5, n=1..{maxN}, both dirs) ==="
  for n in [1 : maxN + 1] do
    let u := upArr[n]!
    let d := dnArr[n]!
    grandUp := grandUp.merge u
    grandDn := grandDn.merge d
    let b := u.merge d
    IO.println s!"长度 {n} 改写 {repr b.rws} 见证 {repr b.exs}"
    for i in [:6] do
      IO.println s!"端点 {n} {i}: {repr b.corners[i]!}"
    IO.println s!"[n={n}] total={b.total} (up={u.total},dn={d.total}) rw={b.rewrites} confViol={b.confExt.violSegs}/{b.confExt.totalSegs}(c:{b.confExt.violChains}/{b.confExt.chainsWithSeg},s:{b.confExt.violStartSegs},e:{b.confExt.violEndSegs}) openViol={b.openExt.violSegs}/{b.openExt.totalSegs}(s:{b.openExt.violStartSegs},e:{b.openExt.violEndSegs}) D1={b.d1.diffSegFull}/{b.d1.diffSegConf} D2={b.d2.diffSegFull}/{b.d2.diffSegConf} D3={b.d3.diffSegFull}/{b.d3.diffSegConf}/{b.d3.diffRowFull}"
  let grand := grandUp.merge grandDn
  IO.println s!"=== EXHAUSTIVE GRAND TOTAL (n=1..{maxN}, both dirs) total={grand.total} rewrites={grand.rewrites} ==="
  IO.println s!"改写合计 {repr grand.rws} 见证 {repr grand.exs}"
  for i in [:6] do
    IO.println s!"端点合计 {i}: {repr grand.corners[i]!}"
  showExt "Confirmed" grand.confExt
  showExt "OpenTail" grand.openExt
  showVar "D1 (kline before)" grand.d1
  showVar "D2 (gap after merge)" grand.d2
  showVar "D3 (sweep1)" grand.d3
  (← IO.getStdout).flush
  if maxN == 10 then runRandomSamples 2500 8 11 18

end FM33.Combo.Enum

def main (args : List String) : IO Unit :=
  match args with
  | [nStr] => FM33.Combo.Enum.runAll (nStr.toNat?.getD 10)
  | _ => FM33.Combo.Enum.runAll 10
