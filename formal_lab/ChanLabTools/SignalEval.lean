module

public import ChanLab.Proved.Signal.Certifier
public import ChanLabTools.SmallModel
public import ChanLabTools.TowerSettled
public import ChanLabTools.TowerRewrite

/-!
# 信号求值入口与 #2634 猜想第二批丙证伪与读数工具

本模块不入研究库台账，提供：
1. 单条折线信号求值与打印入口（支持深度 0 与深度 1、两种中枢口径 `.maxExt` / `.minSeed`）；
2. 前置对照：`.maxExt` 与 `.minSeed` 在 3..9 段上的信号分离扫描；
3. 猜想 11：主线 `firstPoint` 在 `R`、`noCapRule`、`sameLevelRule 0 noCapRule`（深度 0/1、两种口径）上的可达性穷举与随机扫描；
   跨块一买代理在 3..10 段穷举与 12..17 段随机样本上的 11(a) 与 11(b) 证伪扫描；
4. 猜想 12：跨块一买、二买（按 `strongest` / `intermediate` / `weak` 分级）、三买（`isPseudoThirdBuy`）依次抬高的证伪扫描与三强度样例搜索；
5. 猜想 13：单核生存期内、首个成核点起算、全序列的最长信号空窗穷举、反例/极值搜索，以及 15、17 段各 5000 条随机样本分布读数。
-/

@[expose] public section

namespace ChanLabTools.SignalEval

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower ChanLab.Tower ChanLab.Signal
open ChanLabTools.SmallModel ChanLabTools.TowerSettled ChanLabTools.TowerRewrite

/-- 默认九段规则 `R`。 -/
def R : BlockRule.{0} := carryNineRule CarryNineParams.default

/-- 0 级同级别规则（子规则取 `noCapRule`）。 -/
def S0 : BlockRule.{0} := sameLevelRule 0 noCapRule

/-- 恒真力度判据，用于测试主线 `firstPoint` 几何结构可达性上界。 -/
def alwaysWeakJudge : StrengthJudge Nat := fun _ _ _ _ => true

def dirStr : Dir → String | .up => "up" | .down => "down"

def strengthStr : SecondStrength → String
  | .strongest => "strongest"
  | .intermediate => "intermediate"
  | .weak => "weak"

/-- 用 `fastRow` 快速构造默认九段规则 `R` 的深度 0 分解（仍由主线 `certifyStage` 完整认证 `StageLedger`）。 -/
def fastDecomp0R (pol : CenterPolicy) (origin : Nat) (xs : List (Seg Nat)) :
    Option (Decomposition Nat) :=
  let marks := 0 :: fastRow xs
  match certifyStage pol R 0 origin xs marks with
  | none => none
  | some ledger =>
    some ⟨0, R, xs, marks, ledger, fun i => xs[i]?.map Seg.dir, fun _ _ => rfl⟩

/-- 切点 `cut` 处主线常规信号汇总。 -/
def hasMainSignal (d : Decomposition Nat) (cut : Nat) : Bool :=
  isPseudoThirdBuy d cut || isPseudoThirdSell d cut ||
  isThirdBuy d cut || isThirdSell d cut ||
  isConfirmedOscillationBuy d cut || isConfirmedOscillationSell d cut ||
  isFirstBuy d ampStrengthNat cut || isFirstSell d ampStrengthNat cut ||
  isSecondBuy d ampStrengthNat cut || isSecondSell d ampStrengthNat cut

/-- 切点 `cut` 的阶段简写。 -/
def phaseStr : Option Phase → String
  | none => "-"
  | some .transition => "T"
  | some .oscillation => "O"
  | some .departure => "D"

/-- 格式化单条折线在指定规则、口径、深度与 `origin` 下的逐切点信号。 -/
def formatSignals (ruleName : String) (pol : CenterPolicy) (depth origin : Nat)
    (ps : List Nat) : String :=
  let r? : Option BlockRule.{0} := match ruleName with
    | "carry" | "R" => some R
    | "nocap" => some noCapRule
    | "same0" => some S0
    | _ => none
  match r?, zigzag? ps with
  | none, _ => s!"未知规则：{ruleName}"
  | _, none => s!"非法交替折线：{ps}"
  | some r, some z =>
    let d? :=
      if depth == 0 then decompAtDepth0? pol r origin z.toAltSeq.items
      else decompAtDepth? pol r .firstSegment depth origin z.toAltSeq
    match d? with
    | none => s!"规则={ruleName} 深度={depth} 无法提取分解（可能无该层）"
    | some d =>
      let cs := d.ledger.centers.map fun c => s!"[{c.start},{c.stop})@{c.core.lo}..{c.core.hi}"
      let rows := (List.range (d.steps.length + 1)).map fun cut =>
        let tags :=
          (if isFirstBuy d ampStrengthNat cut then ["1B"] else []) ++
          (if isFirstSell d ampStrengthNat cut then ["1S"] else []) ++
          (if isSecondBuy d ampStrengthNat cut then ["2B"] else []) ++
          (if isSecondSell d ampStrengthNat cut then ["2S"] else []) ++
          (if isPseudoThirdBuy d cut then ["p3B"] else []) ++
          (if isPseudoThirdSell d cut then ["p3S"] else []) ++
          (if isThirdBuy d cut then ["3B"] else []) ++
          (if isThirdSell d cut then ["3S"] else []) ++
          (if isConfirmedOscillationBuy d cut then ["cOB"] else []) ++
          (if isConfirmedOscillationSell d cut then ["cOS"] else [])
        s!"  cut={cut} phase={phaseStr (phaseAt d cut)} sigs={tags}"
      s!"规则={ruleName} 深度={depth} origin={origin} marks={d.marks} centers={cs}\n" ++
        String.intercalate "\n" rows

/-- 打印单条折线信号。 -/
def printSignals (ruleName : String) (pol : CenterPolicy) (depth origin : Nat)
    (ps : List Nat) : IO Unit :=
  IO.println (formatSignals ruleName pol depth origin ps)

/-- 实验 0：比较 `.maxExt` 与 `.minSeed` 两种中枢口径在深度 0（`R`，`origin = 0`）下信号差异。 -/
def scanPolicyDiff (lo hi : Nat) : IO Unit := do
  for n in [lo : hi + 1] do
    let totalRef ← IO.mkRef 0
    let diffPhaseRef ← IO.mkRef 0
    let diffP3Ref ← IO.mkRef 0
    let diffOscRef ← IO.mkRef 0
    let slowMismatchRef ← IO.mkRef 0
    let firstDiffRef ← IO.mkRef (none : Option (Array Nat × Nat))
    let firstPhaseDiffRef ← IO.mkRef (none : Option (Array Nat × Nat))
    let firstOscDiffRef ← IO.mkRef (none : Option (Array Nat × Nat))
    visitZigzag n fun key _ => do
      let xs := Chan.Proofs.CanonicalTower.prices key.toList
      match fastDecomp0R .maxExt 0 xs, fastDecomp0R .minSeed 0 xs with
      | some d1, some d2 =>
        if n ≤ 6 then
          match decompAtDepth0? .maxExt R 0 xs with
          | some d1s =>
            if d1s.marks != d1.marks || d1s.ledger.centers != d1.ledger.centers then
              slowMismatchRef.modify (· + 1)
          | none => slowMismatchRef.modify (· + 1)
        totalRef.modify (· + 1)
        let mut dp := false
        let mut d3 := false
        let mut dOsc := false
        let mut firstCut : Option Nat := none
        for cut in [0 : xs.length + 1] do
          if phaseAt d1 cut != phaseAt d2 cut then
            dp := true
            if firstCut.isNone then firstCut := some cut
            if (← firstPhaseDiffRef.get).isNone then
              firstPhaseDiffRef.set (some (key, cut))
          if isPseudoThirdBuy d1 cut != isPseudoThirdBuy d2 cut ||
             isPseudoThirdSell d1 cut != isPseudoThirdSell d2 cut then
            d3 := true
            if firstCut.isNone then firstCut := some cut
          if isConfirmedOscillationBuy d1 cut != isConfirmedOscillationBuy d2 cut ||
             isConfirmedOscillationSell d1 cut != isConfirmedOscillationSell d2 cut then
            dOsc := true
            if firstCut.isNone then firstCut := some cut
            if (← firstOscDiffRef.get).isNone then
              firstOscDiffRef.set (some (key, cut))
        if dp then diffPhaseRef.modify (· + 1)
        if d3 then diffP3Ref.modify (· + 1)
        if dOsc then diffOscRef.modify (· + 1)
        if let some c := firstCut then
          if (← firstDiffRef.get).isNone then
            firstDiffRef.set (some (key, c))
      | _, _ => pure ()
    IO.println s!"policyDiff len={n} total={← totalRef.get} slowMis={← slowMismatchRef.get} diffPhase={← diffPhaseRef.get} diffP3={← diffP3Ref.get} diffOsc={← diffOscRef.get} first={repr (← firstDiffRef.get)} firstPhase={repr (← firstPhaseDiffRef.get)} firstOsc={repr (← firstOscDiffRef.get)}"
    (← IO.getStdout).flush

/-- 检查在已有分解 `d0`（通过 `withOrigin?` O(1) 切换 `origin`）的任意切点 `cut` 上能否触发 `firstPoint`。 -/
def checkFirstPointOnDecomp (d0 : Decomposition Nat) (judge : StrengthJudge Nat) :
    Option (Nat × Dir) := Id.run do
  for b in d0.ledger.completed do
    if b.centers.length ≥ 2 then
      let cut := b.stop
      if let some d := withOrigin? d0 cut then
        if firstPoint d judge .up cut then return some (cut, .up)
        if firstPoint d judge .down cut then return some (cut, .down)
  return none

/-- 给定配置，只构造一次分解后同时检验恒真力度与幅度力度下的 `firstPoint`。 -/
def checkBothFirstPoint (tag : String) (r : BlockRule.{0}) (pol : CenterPolicy) (depth : Nat)
    (z : Zigzag Nat) : Option (Nat × Dir) × Option (Nat × Dir) :=
  let d0? :=
    if depth == 0 && tag.startsWith "R-" then fastDecomp0R pol 0 z.toAltSeq.items
    else if depth == 0 then decompAtDepth0? pol r 0 z.toAltSeq.items
    else decompAtDepth? pol r .firstSegment depth 0 z.toAltSeq
  match d0? with
  | none => (none, none)
  | some d0 => (checkFirstPointOnDecomp d0 alwaysWeakJudge, checkFirstPointOnDecomp d0 ampStrengthNat)

/-- 实验 11-0：扫描主线 `firstPoint` 在 `R`、`noCapRule`、`S0`、深度 0/1、`.maxExt`/`.minSeed` 下的可达性。 -/
def scanFirstPointReach (lo hi : Nat) (randLens : List Nat) (samples : Nat) (seed0 : UInt64) : IO Unit := do
  let configs : Array (String × BlockRule.{0} × CenterPolicy × Nat) := #[
    ("R-maxExt-d0", R, .maxExt, 0),
    ("R-minSeed-d0", R, .minSeed, 0),
    ("R-maxExt-d1", R, .maxExt, 1),
    ("R-minSeed-d1", R, .minSeed, 1),
    ("noCap-maxExt-d0", noCapRule, .maxExt, 0),
    ("noCap-minSeed-d0", noCapRule, .minSeed, 0),
    ("same0-maxExt-d0", S0, .maxExt, 0),
    ("same0-minSeed-d0", S0, .minSeed, 0),
    ("same0-maxExt-d1", S0, .maxExt, 1)
  ]
  for (label, r, pol, depth) in configs do
    let t0 ← IO.monoMsNow
    let hitsAlways ← IO.mkRef 0
    let hitsAmp ← IO.mkRef 0
    let witAlways ← IO.mkRef (none : Option (Array Nat × Nat × String))
    let witAmp ← IO.mkRef (none : Option (Array Nat × Nat × String))
    for n in [lo : hi + 1] do
      visitZigzag n fun key _ => do
        if let some z := zigzag? key.toList then
          let (rA, rM) := checkBothFirstPoint label r pol depth z
          if let some (cut, dir) := rA then
            hitsAlways.modify (· + 1)
            if (← witAlways.get).isNone then
              witAlways.set (some (key, cut, dirStr dir))
          if let some (cut, dir) := rM then
            hitsAmp.modify (· + 1)
            if (← witAmp.get).isNone then
              witAmp.set (some (key, cut, dirStr dir))
    let mut st := seed0
    for n in randLens do
      for idx in [0 : samples] do
        let (ps, st') := if idx % 2 == 0 then genRandomZigzag n st else genBoundedZigzag n st
        st := st'
        if let some z := zigzag? ps.toList then
          let (rA, rM) := checkBothFirstPoint label r pol depth z
          if let some (cut, dir) := rA then
            hitsAlways.modify (· + 1)
            if (← witAlways.get).isNone then
              witAlways.set (some (ps, cut, dirStr dir))
          if let some (cut, dir) := rM then
            hitsAmp.modify (· + 1)
            if (← witAmp.get).isNone then
              witAmp.set (some (ps, cut, dirStr dir))
    let t1 ← IO.monoMsNow
    IO.println s!"firstPointReach cfg={label} exact={lo}..{hi} rand={randLens}x{samples} hitsAlways={← hitsAlways.get} hitsAmp={← hitsAmp.get} witAlways={repr (← witAlways.get)} witAmp={repr (← witAmp.get)} ms={t1 - t0}"
    (← IO.getStdout).flush

/-- 从已算好的深度 0 分解 `d` 检查切点 `cut` 处跨块一买代理详情：
- 存在相邻两已完成块 `(b1, b2)`，`b2.stop = cut`；
- 前块末枢 `z1` 与末块首枢 `z2` 满足教义外缘严格下移 `gapDown z1.zZone.hull z2.zZone.hull`；
- 末块离开段 `leaveIdx = cut - 1` 满足 `z2.start + 3 ≤ leaveIdx`、`leave.dir = .down`、`firstExit z2 .down leave.exit`；
- 连接段下标 `i` 落在 `[max (z1.start + 3) (z1.stop - 1), z2.start)`（即前枢末覆盖离开段或两枢间独立段），
  满足 `conn.dir = .down` 且幅度代理 `ampStrengthNat d z2 i leaveIdx = true`。 -/
def crossBlockFirstBuyOnDecomp? (d : Decomposition Nat) (cut : Nat) :
    Option (Center Nat × Center Nat × Nat × Nat) :=
  if cut < 1 then none else
  let blocks := d.ledger.completed
  match (blocks.zip blocks.tail).find? fun p => p.2.stop == cut with
  | none => none
  | some (b1, b2) =>
    match b1.centers.getLast?, b2.centers.head? with
    | some z1, some z2 =>
      if !(decide (gapDown z1.zZone.hull z2.zZone.hull)) then none else
      let leaveIdx := cut - 1
      let connLo := max (z1.start + 3) (z1.stop - 1)
      if leaveIdx < z2.start + 3 || !(connLo < z2.start) then none else
      match d.steps[leaveIdx]? with
      | none => none
      | some leave =>
        if !(leave.dir == .down && firstExit z2 .down leave.exit) then none else
        match ((List.range (z2.start - connLo)).map (connLo + ·)).find? fun i =>
            match d.steps[i]? with
            | some conn => conn.dir == .down && ampStrengthNat d z2 i leaveIdx
            | none => false with
        | none => none
        | some connIdx => some (z1, z2, connIdx, leaveIdx)
    | _, _ => none

/-- 跨块二买强弱分级（直接复用已有分解 `d0`，用 `withOrigin?` 切到 `cut - 2`）。 -/
def crossBlockSecondStrengthOnDecomp? (d0 : Decomposition Nat) (cut : Nat) :
    Option SecondStrength :=
  if cut < 3 then none else
  match crossBlockFirstBuyOnDecomp? d0 (cut - 2), withOrigin? d0 (cut - 2) with
  | some (_, z2, _, _), some dOrg =>
    if phaseAt dOrg cut != some .transition then none else
    match dOrg.steps[cut - 2]?, dOrg.steps[cut - 1]?, dOrg.prices? (cut - 3), dOrg.prices? (cut - 1) with
    | some rebound, some test, some (_, firstPrice), some (_, secondPrice) =>
      if rebound.dir != .up || test.dir != .down then none
      else if ahead .up (edge .down test.range) (edge .up z2.core) then some .strongest
      else if ahead .up secondPrice firstPrice then some .intermediate
      else some .weak
    | _, _, _, _ => none
  | _, _ => none

/-- 实验 11(a)、11(b) 与 12：支持全量小长度与 12..17 段随机样本高速证伪。 -/
def scanConj11And12 (exactLens : List Nat) (randLens : List Nat) (samples : Nat) (seed0 : UInt64) : IO Unit := do
  let t0 ← IO.monoMsNow
  let firstBuyHits ← IO.mkRef 0
  let firstBuyWit ← IO.mkRef (none : Option (Array Nat × Nat))
  let c11aRevNoBreak ← IO.mkRef 0
  let c11aBreakNoRev ← IO.mkRef 0
  let wit11aRevNoBreak ← IO.mkRef (none : Option (Array Nat × Array Nat × Nat))
  let wit11aBreakNoRev ← IO.mkRef (none : Option (Array Nat × Array Nat × Nat))
  let c11bCoreFail ← IO.mkRef 0
  let c11bHullFail ← IO.mkRef 0
  let wit11bCore ← IO.mkRef (none : Option (Array Nat × Nat × Nat))
  let wit11bHull ← IO.mkRef (none : Option (Array Nat × Nat × Nat))
  let c12Counts ← IO.mkRef (#[0, 0, 0] : Array Nat)
  let c12FailP12 ← IO.mkRef (#[0, 0, 0] : Array Nat)
  let c12FailP23 ← IO.mkRef (#[0, 0, 0] : Array Nat)
  let c12FailP23WithZ2In ← IO.mkRef (#[0, 0, 0] : Array Nat)
  let wit12Samples ← IO.mkRef (#[none, none, none] : Array (Option (Array Nat × Nat × Nat × Nat)))
  let wit12FailP23 ← IO.mkRef (none : Option (Array Nat × Nat × Nat × Nat × String))
  let checkSeq (ps : Array Nat) (xs : List (Seg Nat)) (checkPrefixes : Bool) : IO Unit := do
    let n := xs.length
    let some dFull := fastDecomp0R .maxExt 0 xs | return ()
    let mut prefFirstBuys : Array (List Nat) := #[]
    if checkPrefixes then
      prefFirstBuys := Array.mkEmpty (n + 1)
      for L in [0 : n + 1] do
        if L < 8 then prefFirstBuys := prefFirstBuys.push []
        else if L == n then
          let cuts := dFull.ledger.completed.filterMap fun b =>
            if (crossBlockFirstBuyOnDecomp? dFull b.stop).isSome then some b.stop else none
          prefFirstBuys := prefFirstBuys.push cuts
        else
          match fastDecomp0R .maxExt 0 (xs.take L) with
          | none => prefFirstBuys := prefFirstBuys.push []
          | some dL =>
            let cuts := dL.ledger.completed.filterMap fun b =>
              if (crossBlockFirstBuyOnDecomp? dL b.stop).isSome then some b.stop else none
            prefFirstBuys := prefFirstBuys.push cuts
    -- 检查当前完整序列上的跨块一买（只需遍历 dFull.ledger.completed 里的块尾！）
    for b in dFull.ledger.completed do
      let cut := b.stop
      if let some (_, z2, _, _) := crossBlockFirstBuyOnDecomp? dFull cut then
        firstBuyHits.modify (· + 1)
        if (← firstBuyWit.get).isNone then
          firstBuyWit.set (some (ps, cut))
        let some leaveSeg := xs[cut - 1]? | pure ()
        let p1 := leaveSeg.exit
        if checkPrefixes then
          for L in [8 : n] do
            if cut ≤ L && prefFirstBuys[L]!.contains cut then
              let mut brokeAfter := false
              for idx in [L : n] do
                if let some s := xs[idx]? then
                  if s.range.lo < p1 then brokeAfter := true
              if brokeAfter then
                c11aBreakNoRev.modify (· + 1)
                if (← wit11aBreakNoRev.get).isNone then
                  wit11aBreakNoRev.set (some (ps.extract 0 (L + 1), ps, cut))
              break
        if let some dOrg := withOrigin? dFull cut then
          if let some zNew := dOrg.ledger.centers.find? (fun c => cut ≤ c.start) then
            let mut hitCore := false
            let mut hitHull := false
            let mut brokeBefore := false
            for idx in [cut : zNew.start + 3] do
              if let some seg := xs[idx]? then
                if seg.range.lo < p1 then brokeBefore := true
                if overlaps z2.core seg.range then hitCore := true
                if overlaps z2.zZone.hull seg.range then hitHull := true
            if !brokeBefore then
              if !hitCore then
                c11bCoreFail.modify (· + 1)
                if (← wit11bCore.get).isNone then
                  wit11bCore.set (some (ps, cut, zNew.start))
              if !hitHull then
                c11bHullFail.modify (· + 1)
                if (← wit11bHull.get).isNone then
                  wit11bHull.set (some (ps, cut, zNew.start))
          if cut + 2 ≤ n then
            if let some st2 := crossBlockSecondStrengthOnDecomp? dFull (cut + 2) then
              if let some testSeg := xs[cut + 1]? then
                let p2 := testSeg.exit
                let sIdx := match st2 with | .strongest => 0 | .intermediate => 1 | .weak => 2
                for c3 in [cut + 4 : n + 1] do
                  if isPseudoThirdBuy dOrg c3 then
                    if let some seg3 := xs[c3 - 1]? then
                      let p3 := seg3.exit
                      c12Counts.modify fun a => a.modify sIdx (· + 1)
                      if (← wit12Samples.get)[sIdx]!.isNone then
                        wit12Samples.modify fun a => a.set! sIdx (some (ps, cut, cut + 2, c3))
                      if !(p1 < p2) then
                        c12FailP12.modify fun a => a.modify sIdx (· + 1)
                      if !(p2 < p3) then
                        c12FailP23.modify fun a => a.modify sIdx (· + 1)
                        if (← wit12FailP23.get).isNone && st2 != .weak then
                          wit12FailP23.set (some (ps, cut, cut + 2, c3, strengthStr st2))
                        if let some zNew := dOrg.recent cut c3 then
                          if p2 ≤ zNew.core.hi then
                            c12FailP23WithZ2In.modify fun a => a.modify sIdx (· + 1)
    -- 检查前缀成立但完整序列撤销且未跌破（11a 方向 1）
    if checkPrefixes then
      let fullCuts := prefFirstBuys[n]!
      for L in [8 : n] do
        for cut in prefFirstBuys[L]! do
          if !fullCuts.contains cut then
            if let some leaveSeg := xs[cut - 1]? then
              let p1 := leaveSeg.exit
              let mut broke := false
              for idx in [cut : n] do
                if let some s := xs[idx]? then
                  if s.range.lo < p1 then broke := true
              if !broke then
                c11aRevNoBreak.modify (· + 1)
                if (← wit11aRevNoBreak.get).isNone then
                  wit11aRevNoBreak.set (some (ps.extract 0 (L + 1), ps, cut))
  for n in exactLens do
    visitZigzag n fun key _ => do
      let xs := Chan.Proofs.CanonicalTower.prices key.toList
      checkSeq key xs (n ≥ 9)
  let mut st := seed0
  for n in randLens do
    for idx in [0 : samples] do
      let (ps, st') := if idx % 2 == 0 then genRandomZigzag n st else genBoundedZigzag n st
      st := st'
      let xs := Chan.Proofs.CanonicalTower.prices ps.toList
      checkSeq ps xs true
  let t1 ← IO.monoMsNow
  IO.println s!"conj11_12 exact={exactLens} rand={randLens}x{samples} seed={seed0} ms={t1 - t0}"
  IO.println s!"  firstBuyHits={← firstBuyHits.get} wit={repr (← firstBuyWit.get)}"
  IO.println s!"  11a revNoBreak={← c11aRevNoBreak.get} wit={repr (← wit11aRevNoBreak.get)}"
  IO.println s!"  11a breakNoRev={← c11aBreakNoRev.get} wit={repr (← wit11aBreakNoRev.get)}"
  IO.println s!"  11b coreFail={← c11bCoreFail.get} wit={repr (← wit11bCore.get)}"
  IO.println s!"  11b hullFail={← c11bHullFail.get} wit={repr (← wit11bHull.get)}"
  IO.println s!"  12 counts(S/I/W)={← c12Counts.get} failP12={← c12FailP12.get} failP23={← c12FailP23.get} failP23_cond={← c12FailP23WithZ2In.get}"
  IO.println s!"  12 samples(S/I/W)={repr (← wit12Samples.get)}"
  IO.println s!"  12 failP23Wit={repr (← wit12FailP23.get)}"
  (← IO.getStdout).flush

/-- 单条折线信号空窗读数。 -/
structure GapMeasure where
  maxGapAll : Nat := 0
  maxGapFromFirstSeed : Nat := 0
  maxGapInCenter : Nat := 0
  maxGapInCenterPostSeed : Nat := 0
  seedMissing : Bool := false
  hasCenter : Bool := false

def measureGaps (xs : List (Seg Nat)) : GapMeasure := Id.run do
  let n := xs.length
  let some d := fastDecomp0R .maxExt 0 xs | return {}
  let sigs := (Array.range (n + 1)).map fun cut => hasMainSignal d cut
  let mut maxAll := 0
  let mut cur := 0
  for cut in [1 : n] do
    if sigs[cut]! then cur := 0
    else
      cur := cur + 1
      if cur > maxAll then maxAll := cur
  let cs := d.ledger.centers
  let some c0 := cs.head? | return { maxGapAll := maxAll }
  let s0 := c0.start
  let mut maxFromSeed := 0
  let mut curS := 0
  for cut in [s0 + 3 : n] do
    if sigs[cut]! then curS := 0
    else
      curS := curS + 1
      if curS > maxFromSeed then maxFromSeed := curS
  let mut maxInC := 0
  let mut maxInCPost := 0
  let mut miss := false
  for z in cs do
    if z.start + 3 < n then
      if !(isConfirmedOscillationBuy d (z.start + 3) || isConfirmedOscillationSell d (z.start + 3)) then
        miss := true
    let hi := min z.stop (n - 1)
    let mut c1 := 0
    for cut in [z.start + 1 : hi + 1] do
      if sigs[cut]! then c1 := 0
      else
        c1 := c1 + 1
        if c1 > maxInC then maxInC := c1
    let mut c2 := 0
    for cut in [z.start + 3 : hi + 1] do
      if sigs[cut]! then c2 := 0
      else
        c2 := c2 + 1
        if c2 > maxInCPost then maxInCPost := c2
  return {
    maxGapAll := maxAll
    maxGapFromFirstSeed := maxFromSeed
    maxGapInCenter := maxInC
    maxGapInCenterPostSeed := maxInCPost
    seedMissing := miss
    hasCenter := true
  }

/-- 实验 13：穷举 `exactLo..exactHi` 段 + `randLens` 各 `samples` 条随机样本的信号最长空窗分布。 -/
def scanGaps (exactLo exactHi : Nat) (randLens : List Nat) (samples : Nat) (seed0 : UInt64) : IO Unit := do
  for n in [exactLo : exactHi + 1] do
    let t0 ← IO.monoMsNow
    let maxInC ← IO.mkRef 0
    let maxFromS ← IO.mkRef 0
    let missCount ← IO.mkRef 0
    let witInC ← IO.mkRef (none : Option (Array Nat))
    visitZigzag n fun key _ => do
      let xs := Chan.Proofs.CanonicalTower.prices key.toList
      let m := measureGaps xs
      if m.seedMissing then missCount.modify (· + 1)
      if m.maxGapInCenter > (← maxInC.get) then
        maxInC.set m.maxGapInCenter
        witInC.set (some key)
      if m.maxGapFromFirstSeed > (← maxFromS.get) then
        maxFromS.set m.maxGapFromFirstSeed
    let t1 ← IO.monoMsNow
    IO.println s!"gapExact len={n} maxInCenter={← maxInC.get} maxFromSeed={← maxFromS.get} seedMiss={← missCount.get} witInCenter={repr (← witInC.get)} ms={t1 - t0}"
    (← IO.getStdout).flush
  let mut st := seed0
  for n in randLens do
    let t0 ← IO.monoMsNow
    let mut histAll : Array Nat := Array.replicate (n + 1) 0
    let mut histFromSeed : Array Nat := Array.replicate (n + 1) 0
    let mut histInC : Array Nat := Array.replicate (n + 1) 0
    let mut hasCenterCount := 0
    let mut missCount := 0
    let mut witMaxInC : Option (Array Nat) := none
    let mut maxInCVal := 0
    for idx in [0 : samples] do
      let (ps, st') := if idx % 2 == 0 then genRandomZigzag n st else genBoundedZigzag n st
      st := st'
      let xs := Chan.Proofs.CanonicalTower.prices ps.toList
      let m := measureGaps xs
      histAll := histAll.modify m.maxGapAll (· + 1)
      if m.hasCenter then
        hasCenterCount := hasCenterCount + 1
        histFromSeed := histFromSeed.modify m.maxGapFromFirstSeed (· + 1)
        histInC := histInC.modify m.maxGapInCenter (· + 1)
      if m.seedMissing then missCount := missCount + 1
      if m.maxGapInCenter > maxInCVal then
        maxInCVal := m.maxGapInCenter
        witMaxInC := some ps
    let t1 ← IO.monoMsNow
    IO.println s!"gapRand len={n} samples={samples} seed={seed0} hasCenter={hasCenterCount} seedMiss={missCount} maxInCenter={maxInCVal} ms={t1 - t0}"
    IO.println s!"  histAll={histAll}"
    IO.println s!"  histFromSeed={histFromSeed}"
    IO.println s!"  histInCenter={histInC}"
    IO.println s!"  witMaxInCenter={repr witMaxInC}"
    (← IO.getStdout).flush

end ChanLabTools.SignalEval
