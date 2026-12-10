module

public import Chan.Defs.Level.CarryNine
public import Chan.Defs.Level.NoCap
public import Chan.Defs.Level.CleanSplit
public import Chan.Defs.Level.SameLevel
public import ChanLab.Proved.Tower.Evaluator
public import ChanLab.Proved.Tower.RewriteDynamics
public import ChanLabTools.SmallModel
public import ChanLabTools.TowerRewrite
public import ChanLabTools.TowerSettled

/-!
# 跨规则比较证伪与共识切点读数工具（#2634 猜想第二批丁）

本模块提供第 14 条猜想五问的可求值证伪与统计读数入口，不入研究库台账：
1. 四条规则的快口径求值器（`R`、`NC`、`CS`、`SL`）并与主线 `walkRow` 逐位对拍；
2. (a) `R` 与 `NC`、`CS`、`SL` 两行一致的精确充要条件证伪；
3. (b) `R` 与 `NC` 首个不同位置的三分律与先后关系证伪；
4. (c)(d) `NC`、`SL`、`CS` 的终局延迟与改写次数证伪；
5. (e) 共识切点（8、9 段全量与 15、17 段各 5000 条随机样本）改写率读数。
-/

@[expose] public section

namespace ChanLabTools.TowerRuleComparison

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Proofs.CanonicalTower
open ChanLab.Tower ChanLabTools.SmallModel ChanLabTools.TowerRewrite ChanLabTools.TowerSettled

/-- 四条比较规则。 -/
def ruleR : BlockRule.{0} := carryNineRule CarryNineParams.default
def ruleNC : BlockRule.{0} := noCapRule
def ruleCS : BlockRule.{0} := cleanSplitRule
def ruleSL : BlockRule.{0} := sameLevelRule 0 noCapRule

/-- `Zigzag` 上 `noCapRule` 的快口径单步。 -/
def fastFirstNC (xs : List (Seg Nat)) (i : Nat) : Option Nat :=
  match firstSeedFrom xs i with
  | none => none
  | some s =>
    let e := extRun xs s
    if 4 ≤ e && s + e < xs.length then some (s + e) else none

/-- `Zigzag` 上 `noCapRule` 的快口径整行。 -/
def fastRowNC (xs : List (Seg Nat)) : List Nat := Id.run do
  let n := xs.length
  let mut i := 0
  let mut out : Array Nat := #[]
  for _ in [0 : n] do
    match fastFirstNC xs i with
    | none => break
    | some j =>
      out := out.push j
      i := j
  return out.toList

/-- `cleanSplitRule` 的快口径整行（通过 `expandCleanNineSplits` 由 `R` 展开）。 -/
def fastRowCS (xs : List (Seg Nat)) (rRow : List Nat) : List Nat := Id.run do
  let mut out : Array Nat := #[]
  let mut cur := 0
  for j in rRow do
    match firstSeedFrom xs cur with
    | some s =>
      if cleanNineAt xs s && j == s + 9 then
        out := out.push (s + 3)
        out := out.push (s + 6)
        out := out.push (s + 9)
      else
        out := out.push j
    | none => out := out.push j
    cur := j
  return out.toList

/-- `sameLevelRule 0 noCapRule` 的快口径整行。 -/
def fastRowSL (xs : List (Seg Nat)) : List Nat := Id.run do
  let n := xs.length
  let mut i := 0
  let mut out : Array Nat := #[]
  for _ in [0 : n] do
    if Center.CanSeedCenter xs i then
      i := i + 3
      out := out.push i
    else
      break
  return out.toList

/-- 沿切点行枚举所有块 `(start, stop)`。 -/
def rowBlocks (row : List Nat) : List (Nat × Nat) :=
  go 0 row
where
  go (cur : Nat) : List Nat → List (Nat × Nat)
    | [] => []
    | j :: rest => (cur, j) :: go j rest

/-- (a1) `R = NC` 的精确可判定充要条件（沿 `R` 的每一块检查）。 -/
def condEqNC (xs : List (Seg Nat)) (rRow : List Nat) : Bool :=
  (rowBlocks rRow).all fun (p, j) =>
    match firstSeedFrom xs p with
    | none => false
    | some s =>
      let e := extRun xs s
      4 ≤ e && e ≤ 9 && s + e < xs.length && j == s + e

/-- (a1) 主控原猜想（含 3 段脱核且无途径二，不含 9 段封顶）：检查反例用。 -/
def condEqNCNaive (xs : List (Seg Nat)) (rRow : List Nat) : Bool :=
  (rowBlocks rRow).all fun (p, j) =>
    match firstSeedFrom xs p with
    | none => false
    | some s =>
      let e := extRun xs s
      3 ≤ e && e ≤ 8 && s + e < xs.length && j == s + e

/-- (a2) `R = CS` 的精确可判定充要条件。 -/
def condEqCS (xs : List (Seg Nat)) (rRow : List Nat) : Bool :=
  ((0 :: rRow).dropLast).all fun p => !isCleanNineUpgradeAt xs p

/-- (a3) `R = SL` 的精确可判定充要条件（`Zigzag` 几何形式）。 -/
def condEqSL (xs : List (Seg Nat)) (slRow : List Nat) : Bool :=
  let blocksOk := ((0 :: slRow).dropLast).all fun p =>
    extRun xs p == 3 && p + 3 < xs.length
  let last := slRow.getLastD 0
  let tailOk :=
    if last + 4 > xs.length then true
    else
      let e := extRun xs (last + 1)
      last + 1 + e == xs.length && e < 9
  blocksOk && tailOk

/-- 寻找两行首个不同位置 `(idx, start, optA, optB)`。 -/
def firstDiffBlock (a b : List Nat) : Option (Nat × Nat × Option Nat × Option Nat) :=
  go 0 0 a b
where
  go (idx start : Nat) : List Nat → List Nat → Option (Nat × Nat × Option Nat × Option Nat)
    | [], [] => none
    | x :: _, [] => some (idx, start, some x, none)
    | [], y :: _ => some (idx, start, none, some y)
    | x :: xs, y :: ys =>
      if x == y then go (idx + 1) x xs ys
      else some (idx, start, some x, some y)

/-- 综合证伪统计。 -/
structure RuleStats where
  seqs : Nat := 0
  slowMismatch : Nat := 0
  aNCFail : Nat := 0
  aNCNaiveFail : Nat := 0
  aCSFail : Nat := 0
  aSLFail : Nat := 0
  eqNC : Nat := 0
  eqCS : Nat := 0
  eqSL : Nat := 0
  bROnly : Nat := 0
  bNCOnly : Nat := 0
  bRLtNC : Nat := 0
  bNCLtR : Nat := 0
  bTriFail : Nat := 0
  ncMonoFail : Nat := 0
  slMonoFail : Nat := 0
  csDropLastFail : Nat := 0
  csN10Fail : Nat := 0
  csRewriteGt1Fail : Nat := 0
  csMaxDelay : Nat := 0
  csMaxRewrites : Nat := 0
  e1HeadFail : Nat := 0
  firstANCNaive : Option (Array Nat × List Nat × List Nat) := none
  firstNCLtR : Option (Array Nat × List Nat × List Nat) := none
  firstRLtNC : Option (Array Nat × List Nat × List Nat) := none
  firstCSDelay9 : Option (Array Nat × Nat × Nat × List Nat × List Nat) := none
  firstCSDiff : Option (Array Nat × List Nat × List Nat) := none

/-- 检查单条段列在全部问题 (a)-(d) 上的性质。 -/
def checkOne (st : RuleStats) (key : Array Nat) (xs : List (Seg Nat))
    (checkSlow : Bool) (checkPrefixes : Bool) : RuleStats := Id.run do
  let n := xs.length
  let mut s := { st with seqs := st.seqs + 1 }
  let rRow := fastRow xs
  let ncRow := fastRowNC xs
  let csRow := fastRowCS xs rRow
  let slRow := fastRowSL xs
  if checkSlow then
    if walkRow ruleR 0 xs [] 0 != rRow ||
       walkRow ruleNC 0 xs [] 0 != ncRow ||
       walkRow ruleCS 0 xs [] 0 != csRow ||
       walkRow ruleSL 0 xs [] 0 != slRow then
      s := { s with slowMismatch := s.slowMismatch + 1 }
  let isEqNC := (rRow == ncRow)
  let isEqCS := (rRow == csRow)
  let isEqSL := (rRow == slRow)
  if isEqNC then s := { s with eqNC := s.eqNC + 1 }
  if isEqCS then s := { s with eqCS := s.eqCS + 1 }
  if isEqSL then s := { s with eqSL := s.eqSL + 1 }
  if !isEqCS && s.firstCSDiff.isNone then
    s := { s with firstCSDiff := some (key, rRow, csRow) }
  if isEqNC != condEqNC xs rRow then
    s := { s with aNCFail := s.aNCFail + 1 }
  if isEqNC != condEqNCNaive xs rRow then
    s := { s with aNCNaiveFail := s.aNCNaiveFail + 1 }
    if s.firstANCNaive.isNone then
      s := { s with firstANCNaive := some (key, rRow, ncRow) }
  if isEqCS != condEqCS xs rRow then
    s := { s with aCSFail := s.aCSFail + 1 }
  if isEqSL != condEqSL xs slRow then
    s := { s with aSLFail := s.aSLFail + 1 }
  match firstDiffBlock rRow ncRow with
  | none => pure ()
  | some (_, p, optR, optNC) =>
    match optR, optNC with
    | some jR, none =>
      s := { s with bROnly := s.bROnly + 1 }
      let ok := match firstSeedFrom xs p with
        | none => false
        | some sd =>
          let e := extRun xs sd
          (e == 3 && sd + 3 < n && jR == sd + 3) || (9 ≤ e && sd + e == n && jR == sd + 9)
      if !ok then s := { s with bTriFail := s.bTriFail + 1 }
    | none, some _ =>
      s := { s with bNCOnly := s.bNCOnly + 1, bTriFail := s.bTriFail + 1 }
    | some jR, some jNC =>
      if jR < jNC then
        s := { s with bRLtNC := s.bRLtNC + 1 }
        if s.firstRLtNC.isNone then s := { s with firstRLtNC := some (key, rRow, ncRow) }
        let ok := match firstSeedFrom xs p with
          | none => false
          | some sd =>
            let e := extRun xs sd
            10 ≤ e && sd + e < n && jR == sd + 9 && jNC == sd + e
        if !ok then s := { s with bTriFail := s.bTriFail + 1 }
      else
        s := { s with bNCLtR := s.bNCLtR + 1 }
        if s.firstNCLtR.isNone then s := { s with firstNCLtR := some (key, rRow, ncRow) }
        let ok := match firstSeedFrom xs p with
          | none => false
          | some sd =>
            let e := extRun xs sd
            4 ≤ e && e ≤ 8 && sd + e < n && jNC == sd + e &&
              earlyTimingPullback xs sd jR && blockExtWithin 9 (xs.extract p jR)
        if !ok then s := { s with bTriFail := s.bTriFail + 1 }
    | none, none => pure ()
  if checkPrefixes then
    let mut rArr : Array (List Nat) := Array.mkEmpty (n + 1)
    let mut ncArr : Array (List Nat) := Array.mkEmpty (n + 1)
    let mut csArr : Array (List Nat) := Array.mkEmpty (n + 1)
    let mut slArr : Array (List Nat) := Array.mkEmpty (n + 1)
    for L in [0 : n + 1] do
      if L < 3 then
        rArr := rArr.push []
        ncArr := ncArr.push []
        csArr := csArr.push []
        slArr := slArr.push []
      else
        let pref := xs.take L
        let rr := if L == n then rRow else fastRow pref
        let ncr := if L == n then ncRow else fastRowNC pref
        let csr := if L == n then csRow else fastRowCS pref rr
        let slr := if L == n then slRow else fastRowSL pref
        rArr := rArr.push rr
        ncArr := ncArr.push ncr
        csArr := csArr.push csr
        slArr := slArr.push slr
    for L in [3 : n] do
      let ncL := ncArr[L]!
      let slL := slArr[L]!
      let csL := csArr[L]!
      let rL := rArr[L]!
      if !ncL.isPrefixOf ncRow then s := { s with ncMonoFail := s.ncMonoFail + 1 }
      if !slL.isPrefixOf slRow then s := { s with slMonoFail := s.slMonoFail + 1 }
      if !csL.dropLast.isPrefixOf csRow then s := { s with csDropLastFail := s.csDropLastFail + 1 }
      if !(csL.takeWhile (fun c => c + 10 ≤ L)).isPrefixOf csRow then
        s := { s with csN10Fail := s.csN10Fail + 1 }
      match rL.head?, ncL.head? with
      | some j, optNC =>
        if optNC != some j then
          if rRow.head? != some j then
            s := { s with e1HeadFail := s.e1HeadFail + 1 }
      | none, _ => pure ()
      match csL.getLast? with
      | none => pure ()
      | some c =>
        let idx := csL.length - 1
        if csRow[idx]? != some c then
          let d := L - c
          if d > s.csMaxDelay then
            s := { s with csMaxDelay := d }
          if d ≥ 9 && s.firstCSDelay9.isNone then
            s := { s with firstCSDelay9 := some (key, L, c, csL, csRow) }
    let maxIdx := csRow.length
    for idx in [0 : maxIdx] do
      let mut prev : Option Nat := none
      let mut rws := 0
      for L in [3 : n + 1] do
        match (csArr[L]!)[idx]? with
        | none => pure ()
        | some v =>
          match prev with
          | none => prev := some v
          | some pv =>
            if pv != v then
              rws := rws + 1
              prev := some v
      if rws > s.csMaxRewrites then s := { s with csMaxRewrites := rws }
      if rws > 1 then s := { s with csRewriteGt1Fail := s.csRewriteGt1Fail + 1 }
  return s

def formatRuleStats (tag : String) (s : RuleStats) (ms : Nat) : String :=
  s!"{tag} seqs={s.seqs} slowMis={s.slowMismatch} eqNC={s.eqNC} eqCS={s.eqCS} eqSL={s.eqSL} aFail=({s.aNCFail},{s.aCSFail},{s.aSLFail}) aNCNaiveFail={s.aNCNaiveFail} b=(rOnly={s.bROnly},ncOnly={s.bNCOnly},r<nc={s.bRLtNC},nc<r={s.bNCLtR},triFail={s.bTriFail}) dyn=(ncMono={s.ncMonoFail},slMono={s.slMonoFail},csDrop={s.csDropLastFail},csN10={s.csN10Fail},csRwGt1={s.csRewriteGt1Fail},csMaxD={s.csMaxDelay},csMaxRw={s.csMaxRewrites}) e1Fail={s.e1HeadFail} ms={ms}"

/-- 3 到 hi 段全量（首段向上；镜像对称，所有规则镜像不变）证伪。 -/
def runExact (lo hi slowMaxLen : Nat) : IO Unit := do
  for n in [lo : hi + 1] do
    let t0 ← IO.monoMsNow
    let ref ← IO.mkRef ({} : RuleStats)
    let doSlow := n ≤ slowMaxLen
    visitZigzag n fun key isUp => do
      if isUp then
        let xs := prices key.toList
        ref.modify fun s => checkOne s key xs doSlow true
    let s ← ref.get
    let t1 ← IO.monoMsNow
    IO.println (formatRuleStats s!"exact len={n}" s (t1 - t0))
    if s.firstANCNaive.isSome then IO.println s!"  firstANCNaive={repr s.firstANCNaive}"
    if s.firstNCLtR.isSome then IO.println s!"  firstNCLtR={repr s.firstNCLtR}"
    if s.firstRLtNC.isSome then IO.println s!"  firstRLtNC={repr s.firstRLtNC}"
    if s.firstCSDiff.isSome then IO.println s!"  firstCSDiff={repr s.firstCSDiff}"
    (← IO.getStdout).flush

/-- 10 段按首值分片（供 4 进程并行枚举）。 -/
def runShard (n shardIdx shardCount : Nat) (checkPrefixes : Bool) : IO Unit := do
  let t0 ← IO.monoMsNow
  let ref ← IO.mkRef ({} : RuleStats)
  let totalFirst := n + 1
  let lo := (totalFirst * shardIdx) / shardCount
  let hi := (totalFirst * (shardIdx + 1)) / shardCount
  if lo < hi then
    visitZigzagRange n lo hi fun key isUp => do
      if isUp then
        let xs := prices key.toList
        ref.modify fun s => checkOne s key xs false checkPrefixes
  let s ← ref.get
  let t1 ← IO.monoMsNow
  IO.println (formatRuleStats s!"shard len={n} [{shardIdx}/{shardCount}]" s (t1 - t0))
  if s.firstRLtNC.isSome then IO.println s!"  firstRLtNC={repr s.firstRLtNC}"
  (← IO.getStdout).flush

/-- 12 到 17 段随机样本证伪（一半普通随机，一半紧幅随机）。 -/
def runRandom (lens : List Nat) (samples : Nat) (seed0 : UInt64) : IO Unit := do
  let mut rng := seed0
  for n in lens do
    let t0 ← IO.monoMsNow
    let mut s : RuleStats := {}
    for idx in [0 : samples] do
      let (ps, rng') :=
        if idx % 2 == 0 then genRandomZigzag n rng
        else genBoundedZigzag n rng
      rng := rng'
      let xs := prices ps.toList
      s := checkOne s ps xs (idx < 200) true
    let t1 ← IO.monoMsNow
    IO.println (formatRuleStats s!"random len={n} seed={seed0}" s (t1 - t0))
    if s.firstRLtNC.isSome then IO.println s!"  firstRLtNC={repr s.firstRLtNC}"
    if s.firstCSDelay9.isSome then IO.println s!"  firstCSDelay9={repr s.firstCSDelay9}"
    (← IO.getStdout).flush

/-- (e) 共识切点读数统计结构。 -/
structure ConsensusStats where
  seqs : Nat := 0
  rBoth : Nat := 0
  rBothRw : Nat := 0
  rOnly : Nat := 0
  rOnlyRw : Nat := 0
  rSameStartBoth : Nat := 0
  rSameStartBothRw : Nat := 0
  rSameStartOnly : Nat := 0
  rSameStartOnlyRw : Nat := 0
  rBothLast : Nat := 0
  rBothLastRw : Nat := 0
  rOnlyLast : Nat := 0
  rOnlyLastRw : Nat := 0
  rBothHead : Nat := 0
  rBothHeadRw : Nat := 0
  rOnlyHead : Nat := 0
  rOnlyHeadRw : Nat := 0
  rOnlyCat : Array Nat := #[0, 0, 0, 0]
  rOnlyCatRw : Array Nat := #[0, 0, 0, 0]
  ncBoth : Nat := 0
  ncBothRw : Nat := 0
  ncOnly : Nat := 0
  ncOnlyRw : Nat := 0
  bothAndDep : Nat := 0
  bothAndDepRw : Nat := 0
  firstBothAndDepRw : Option (Array Nat × Nat × Array Nat) := none

/-- 检查末块切点在 `R` 下是否可被延长改写。 -/
def probeRewriteR (ps : Array Nat) (xs : List (Seg Nat)) (start c : Nat)
    (trials : Nat) (rng0 : UInt64) : Bool × Option (Array Nat) × UInt64 := Id.run do
  let n := xs.length
  if c + 10 ≤ n then return (false, none, rng0)
  match firstSeedFrom xs start with
  | none => return (false, none, rng0)
  | some s =>
    if c == s + 3 then return (false, none, rng0)
    if (Center.window? xs s (s + 9)).isSome then return (false, none, rng0)
    if earlyTimingPullback xs s c && blockExtWithin 9 (xs.extract start c) then
      return (false, none, rng0)
  let addLen := c + 10 - n
  let mut rng := rng0
  for t in [0 : trials] do
    let (extPs, rng') := extendZigzag ps addLen rng (t % 2 == 1)
    rng := rng'
    let extXs := prices extPs.toList
    if fastFirstWinner extXs start != some c then
      return (true, some extPs, rng)
  return (false, none, rng)

/-- 单条序列纳入共识读数统计。 -/
def accumConsensus (cs : ConsensusStats) (ps : Array Nat) (xs : List (Seg Nat))
    (trials : Nat) (rng0 : UInt64) : ConsensusStats × UInt64 := Id.run do
  let rRow := fastRow xs
  let ncRow := fastRowNC xs
  let mut g := { cs with seqs := cs.seqs + 1 }
  let mut rng := rng0
  let blocks := rowBlocks rRow
  let numBlocks := blocks.length
  let mut idx := 0
  for (start, c) in blocks do
    let isLast := idx + 1 == numBlocks
    let isHead := idx == 0
    let inNC := ncRow.contains c
    let sameStartNC := fastFirstNC xs start == some c
    let (rw, extOpt, rng') :=
      if isLast then probeRewriteR ps xs start c trials rng
      else (false, none, rng)
    rng := rng'
    if inNC then
      g := { g with rBoth := g.rBoth + 1, rBothRw := g.rBothRw + (if rw then 1 else 0) }
      if isLast then
        g := { g with rBothLast := g.rBothLast + 1, rBothLastRw := g.rBothLastRw + (if rw then 1 else 0) }
      if isHead then
        g := { g with rBothHead := g.rBothHead + 1, rBothHeadRw := g.rBothHeadRw + (if rw then 1 else 0) }
      let hasDep := match firstSeedFrom xs start with
        | none => false
        | some s =>
          match Center.window? xs s c with
          | none => false
          | some z => ((z.departureIndex? .up xs) <|> (z.departureIndex? .down xs)).isSome
      if hasDep then
        g := { g with bothAndDep := g.bothAndDep + 1, bothAndDepRw := g.bothAndDepRw + (if rw then 1 else 0) }
        if rw && g.firstBothAndDepRw.isNone then
          match extOpt with
          | some extPs => g := { g with firstBothAndDepRw := some (ps, c, extPs) }
          | none => pure ()
    else
      g := { g with rOnly := g.rOnly + 1, rOnlyRw := g.rOnlyRw + (if rw then 1 else 0) }
      if isLast then
        g := { g with rOnlyLast := g.rOnlyLast + 1, rOnlyLastRw := g.rOnlyLastRw + (if rw then 1 else 0) }
      if isHead then
        g := { g with rOnlyHead := g.rOnlyHead + 1, rOnlyHeadRw := g.rOnlyHeadRw + (if rw then 1 else 0) }
      let cat := match firstSeedFrom xs start with
        | none => 3
        | some s =>
          if c == s + 3 then 0
          else if c == s + 9 && (Center.window? xs s (s + 9)).isSome then 1
          else if earlyTimingPullback xs s c && blockExtWithin 9 (xs.extract start c) then 2
          else 3
      g := { g with
        rOnlyCat := g.rOnlyCat.modify cat (· + 1)
        rOnlyCatRw := if rw then g.rOnlyCatRw.modify cat (· + 1) else g.rOnlyCatRw }
    if sameStartNC then
      g := { g with
        rSameStartBoth := g.rSameStartBoth + 1
        rSameStartBothRw := g.rSameStartBothRw + (if rw then 1 else 0) }
    else
      g := { g with
        rSameStartOnly := g.rSameStartOnly + 1
        rSameStartOnlyRw := g.rSameStartOnlyRw + (if rw then 1 else 0) }
    idx := idx + 1
  for c in ncRow do
    if rRow.contains c then
      g := { g with ncBoth := g.ncBoth + 1 }
    else
      g := { g with ncOnly := g.ncOnly + 1 }
  if !ncRow.isEmpty && trials > 0 then
    let (extPs, rng') := extendZigzag ps 3 rng false
    rng := rng'
    let extNC := fastRowNC (prices extPs.toList)
    if !ncRow.isPrefixOf extNC then
      g := { g with ncBothRw := g.ncBothRw + 1, ncOnlyRw := g.ncOnlyRw + 1 }
  return (g, rng)

def formatConsensus (tag : String) (g : ConsensusStats) (ms : Nat) : String :=
  s!"{tag} seqs={g.seqs} rBoth={g.rBothRw}/{g.rBoth} rOnly={g.rOnlyRw}/{g.rOnly} rSameBoth={g.rSameStartBothRw}/{g.rSameStartBoth} rSameOnly={g.rSameStartOnlyRw}/{g.rSameStartOnly} rBothLast={g.rBothLastRw}/{g.rBothLast} rOnlyLast={g.rOnlyLastRw}/{g.rOnlyLast} rBothHead={g.rBothHeadRw}/{g.rBothHead} rOnlyHead={g.rOnlyHeadRw}/{g.rOnlyHead} rOnlyCat={g.rOnlyCat} rOnlyCatRw={g.rOnlyCatRw} ncBoth={g.ncBothRw}/{g.ncBoth} ncOnly={g.ncOnlyRw}/{g.ncOnly} bothAndDep={g.bothAndDepRw}/{g.bothAndDep} ms={ms}"

/-- (e) 全量读数入口（支持 8、9 段全量；双向总数为单向的两倍）。 -/
def censusConsensusExact (n trials : Nat) (seed0 : UInt64) : IO Unit := do
  let t0 ← IO.monoMsNow
  let ref ← IO.mkRef (({} : ConsensusStats), seed0)
  visitZigzag n fun key isUp => do
    if isUp then
      let xs := prices key.toList
      ref.modify fun (g, rng) => accumConsensus g key xs trials rng
  let (g, _) ← ref.get
  let t1 ← IO.monoMsNow
  IO.println (formatConsensus s!"consensus_exact_up len={n} trials={trials} seed={seed0}" g (t1 - t0))
  if g.firstBothAndDepRw.isSome then
    IO.println s!"  firstBothAndDepRw={repr g.firstBothAndDepRw}"
  (← IO.getStdout).flush

/-- (e) 9 段分片全量读数（供 4 进程并行）。 -/
def censusConsensusShard (n shardIdx shardCount trials : Nat) (seed0 : UInt64) : IO Unit := do
  let t0 ← IO.monoMsNow
  let ref ← IO.mkRef (({} : ConsensusStats), seed0 + shardIdx.toUInt64 * 1000003)
  let totalFirst := n + 1
  let lo := (totalFirst * shardIdx) / shardCount
  let hi := (totalFirst * (shardIdx + 1)) / shardCount
  if lo < hi then
    visitZigzagRange n lo hi fun key isUp => do
      if isUp then
        let xs := prices key.toList
        ref.modify fun (g, rng) => accumConsensus g key xs trials rng
  let (g, _) ← ref.get
  let t1 ← IO.monoMsNow
  IO.println (formatConsensus s!"consensus_shard_up len={n} [{shardIdx}/{shardCount}] trials={trials} seed={seed0}" g (t1 - t0))
  (← IO.getStdout).flush

/-- (e) 随机样本读数入口（15、17 段各至少 5000 条）。 -/
def censusConsensusRandom (lens : List Nat) (samples trials : Nat) (seed0 : UInt64) : IO Unit := do
  let mut rng := seed0
  for n in lens do
    let t0 ← IO.monoMsNow
    let mut g : ConsensusStats := {}
    for idx in [0 : samples] do
      let (ps, rng1) :=
        if idx % 2 == 0 then genRandomZigzag n rng
        else genBoundedZigzag n rng
      let xs := prices ps.toList
      let (g', rng2) := accumConsensus g ps xs trials rng1
      g := g'
      rng := rng2
    let t1 ← IO.monoMsNow
    IO.println (formatConsensus s!"consensus_random len={n} samples={samples} trials={trials} seed={seed0}" g (t1 - t0))
    if g.firstBothAndDepRw.isSome then
      IO.println s!"  firstBothAndDepRw={repr g.firstBothAndDepRw}"
    (← IO.getStdout).flush

end ChanLabTools.TowerRuleComparison
