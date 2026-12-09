module

public import ChanLab.Proved.Tower.SettledConfirm
public import ChanLabTools.SmallModel
public import ChanLabTools.TowerSettled

/-!
# 切点改写动力学证伪与缺口读数工具（#2634 猜想第一批甲）

本模块提供四条猜想的可求值核验与统计入口，不入研究库台账：
1. 猜想 1（改写只往后推）：单步 `head?` 推进与整行首个不同位置严格增大，并附带核验 `dropLast` 冻结性；
2. 猜想 2（至多改写一次）：单步至多改写一次、改写后即首个升级块且 `R.confirmed = true`，以及整行按切点下标版；
3. 猜想 3（确认延迟有上界）：记录最大 `L - j` 与最大 `j' - j`（最小可行 `N`），核验整行 `c + N ≤ xs.length` 前缀稳定；
4. 猜想 4（现有充分条件缺口）：在 15、17 段随机样本上统计终局切点（`c + N ≤ xs.length`）的 `settledConfirmedRow` 覆盖率、
   未覆盖切点的结构分类，以及近端切点（`c + N > xs.length`）在 200 次随机延长下的不可改写比例。
-/

@[expose] public section

namespace ChanLabTools.TowerRewrite

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Proofs.CanonicalTower
open ChanLab.Tower ChanLabTools.SmallModel ChanLabTools.TowerSettled

/-- 默认九段规则。 -/
def R : BlockRule.{0} := carryNineRule CarryNineParams.default

/-- 快口径单起点求唯一占优块尾及是否原确认、评分。 -/
def fastFirstDetail (xs : List (Seg Nat)) (i : Nat) : Option (Nat × Nat × Bool) :=
  let p := CarryNineParams.default
  let n := xs.length
  let cls := ((List.range (n + 1)).map fun t => carryClass p xs [] i t).toArray
  let rv := (List.range (n + 1)).toArray.map fun j =>
    match cls[j]! with
    | some 1 => some (if (cls.extract 0 j).any (· == some 1) then 1 else 2)
    | some 0 => some 0
    | _ => none
  let ends := (List.range (n + 1)).filterMap fun j =>
    if i < j then (rv[j]!).map (fun sc => (j, sc)) else none
  match ends with
  | [] => none
  | _ =>
    let m := ends.foldl (fun acc q => max acc q.2) 0
    match ends.filter (fun q => q.2 == m) with
    | [(j, sc)] =>
      let conf := (sc == 2) ||
        (atCarryCap p xs i j && !(cls.extract 0 j).any (· == some 1))
      some (j, sc, conf)
    | _ => none

/-- 快口径整行切点（仅块尾列表）。 -/
def fastRow (xs : List (Seg Nat)) : List Nat :=
  (fastSettledWalk xs).map (·.stop)

/-- 检验整行猜想 1：要么 `r1` 是 `r2` 的前缀，要么在首个不同位置上两行皆有元素且 `a < b`。 -/
def rowMonotone (r1 r2 : List Nat) : Bool :=
  match r1, r2 with
  | [], _ => true
  | _ :: _, [] => false
  | a :: t1, b :: t2 =>
    if a == b then rowMonotone t1 t2
    else a < b

/-- 检验整行 `dropLast` 是长序列整行的前缀。 -/
def dropLastPrefix (r1 r2 : List Nat) : Bool :=
  r1.dropLast.isPrefixOf r2

/-- 检验整行 `c + bound ≤ len1` 的前缀是长序列整行的前缀。 -/
def boundPrefix (bound len1 : Nat) (r1 r2 : List Nat) : Bool :=
  (r1.takeWhile (fun c => c + bound ≤ len1)).isPrefixOf r2

/-- 证伪统计记录。 -/
structure FalsifyStats where
  seqs : Nat := 0
  c1HeadFail : Nat := 0
  c1RowFail : Nat := 0
  dropLastFail : Nat := 0
  c2HeadFail : Nat := 0
  c2StrongFail : Nat := 0
  c2RowIdxFail : Nat := 0
  c3N10HeadFail : Nat := 0
  c3N10RowFail : Nat := 0
  slowMismatch : Nat := 0
  headRewrites : Nat := 0
  maxJump : Nat := 0
  maxDelay : Nat := 0
  maxJumpWitness : Option (Array Nat × Nat × Nat × Nat × Nat) := none
  firstC1HeadFail : Option (Array Nat × Nat × Nat) := none
  firstC1RowFail : Option (Array Nat × Nat × Nat) := none
  firstDropLastFail : Option (Array Nat × Nat × Nat) := none
  firstC2HeadFail : Option (Array Nat × Nat × Nat × Nat) := none
  firstC2StrongFail : Option (Array Nat × Nat × Nat) := none
  firstC2RowIdxFail : Option (Array Nat × Nat × Nat) := none
  firstC3N10Fail : Option (Array Nat × Nat × Nat) := none

/-- 对单条段列检查所有前缀 `L ∈ [3..n]` 上的四项动力学性质（可选慢口径对拍）。 -/
def checkSequence (st : FalsifyStats) (key : Array Nat) (xs : List (Seg Nat))
    (checkSlow : Bool) : FalsifyStats := Id.run do
  let n := xs.length
  let mut s := { st with seqs := st.seqs + 1 }
  -- 预计算所有前缀 `L = 0..n` 的整行与首块详情
  let mut rows : Array (List Nat) := Array.mkEmpty (n + 1)
  let mut heads : Array (Option (Nat × Nat × Bool)) := Array.mkEmpty (n + 1)
  for L in [0 : n + 1] do
    if L < 4 then
      rows := rows.push []
      heads := heads.push none
    else
      let pref := xs.take L
      let r := fastRow pref
      let hd := fastFirstDetail pref 0
      if checkSlow then
        let wSlow := walkRow R 0 pref [] 0
        if wSlow != r then
          s := { s with slowMismatch := s.slowMismatch + 1 }
        match hd, wSlow.head? with
        | some (j, _, conf), some j' =>
          if j != j' || R.confirmed 0 pref [] 0 j != conf then
            s := { s with slowMismatch := s.slowMismatch + 1 }
        | none, none => pure ()
        | _, _ =>
          s := { s with slowMismatch := s.slowMismatch + 1 }
      rows := rows.push r
      heads := heads.push hd
  -- 检查猜想 1、猜想 3 以及相邻/任意前缀对
  for L1 in [4 : n + 1] do
    let r1 := rows[L1]!
    let h1 := heads[L1]!
    for L2 in [L1 + 1 : n + 1] do
      let r2 := rows[L2]!
      let h2 := heads[L2]!
      match h1 with
      | none => pure ()
      | some (j, _, _) =>
        match h2 with
        | none =>
          s := { s with c1HeadFail := s.c1HeadFail + 1 }
          if s.firstC1HeadFail.isNone then
            s := { s with firstC1HeadFail := some (key, L1, L2) }
        | some (j', sc', conf') =>
          if j' < j then
            s := { s with c1HeadFail := s.c1HeadFail + 1 }
            if s.firstC1HeadFail.isNone then
              s := { s with firstC1HeadFail := some (key, L1, L2) }
          else if j' != j then
            let jump := j' - j
            let delay := L1 - j
            if jump > s.maxJump then
              s := { s with maxJump := jump, maxJumpWitness := some (key, L1, L2, j, j') }
            if delay > s.maxDelay then
              s := { s with maxDelay := delay }
            if !conf' || sc' != 2 then
              s := { s with c2StrongFail := s.c2StrongFail + 1 }
              if s.firstC2StrongFail.isNone then
                s := { s with firstC2StrongFail := some (key, L1, L2) }
            if j + 10 ≤ L1 then
              s := { s with c3N10HeadFail := s.c3N10HeadFail + 1 }
              if s.firstC3N10Fail.isNone then
                s := { s with firstC3N10Fail := some (key, L1, L2) }
      if !rowMonotone r1 r2 then
        s := { s with c1RowFail := s.c1RowFail + 1 }
        if s.firstC1RowFail.isNone then
          s := { s with firstC1RowFail := some (key, L1, L2) }
      if !dropLastPrefix r1 r2 then
        s := { s with dropLastFail := s.dropLastFail + 1 }
        if s.firstDropLastFail.isNone then
          s := { s with firstDropLastFail := some (key, L1, L2) }
      if !boundPrefix 10 L1 r1 r2 then
        s := { s with c3N10RowFail := s.c3N10RowFail + 1 }
  -- 检查猜想 2（首块改写次数）
  let mut prevHead : Option Nat := none
  let mut changes := 0
  let mut firstChangeL := 0
  for L in [4 : n + 1] do
    match heads[L]! with
    | none => pure ()
    | some (j, _, _) =>
      match prevHead with
      | none => prevHead := some j
      | some p =>
        if p != j then
          changes := changes + 1
          s := { s with headRewrites := s.headRewrites + 1 }
          if changes == 1 then firstChangeL := L
          else if changes == 2 then
            s := { s with c2HeadFail := s.c2HeadFail + 1 }
            if s.firstC2HeadFail.isNone then
              s := { s with firstC2HeadFail := some (key, firstChangeL, L, j) }
          prevHead := some j
  -- 检查猜想 2（整行按切点下标版：每个下标 m 在前缀链上至多变一次）
  let mut maxIdx := 0
  for L in [4 : n + 1] do
    if rows[L]!.length > maxIdx then maxIdx := rows[L]!.length
  for m in [0 : maxIdx] do
    let mut prevVal : Option Nat := none
    let mut mChanges := 0
    for L in [4 : n + 1] do
      match rows[L]![m]? with
      | none => pure ()
      | some v =>
        match prevVal with
        | none => prevVal := some v
        | some p =>
          if p != v then
            mChanges := mChanges + 1
            if mChanges == 2 then
              s := { s with c2RowIdxFail := s.c2RowIdxFail + 1 }
              if s.firstC2RowIdxFail.isNone then
                s := { s with firstC2RowIdxFail := some (key, m, L) }
            prevVal := some v
  return s

def formatStats (tag : String) (s : FalsifyStats) (ms : Nat) : String :=
  s!"{tag} seqs={s.seqs} c1HeadFail={s.c1HeadFail} c1RowFail={s.c1RowFail} dropLastFail={s.dropLastFail} c2HeadFail={s.c2HeadFail} c2StrongFail={s.c2StrongFail} c2RowIdxFail={s.c2RowIdxFail} c3N10HeadFail={s.c3N10HeadFail} c3N10RowFail={s.c3N10RowFail} slowMismatch={s.slowMismatch} headRewrites={s.headRewrites} maxJump={s.maxJump} maxDelay={s.maxDelay} maxJumpWit={repr s.maxJumpWitness} ms={ms}"

/-- 3 到 `hi` 段全量穷举证伪（前 `slowLimit` 长度与慢口径逐条对拍）。 -/
def falsifyExact (lo hi slowLimit : Nat) : IO Unit := do
  for n in [lo : hi + 1] do
    let t0 ← IO.monoMsNow
    let ref ← IO.mkRef ({} : FalsifyStats)
    visitZigzag n fun key _ => do
      let xs := Chan.Proofs.CanonicalTower.prices key.toList
      ref.modify fun st => checkSequence st key xs (n ≤ slowLimit)
    let st ← ref.get
    let t1 ← IO.monoMsNow
    IO.println (formatStats s!"exact len={n}" st (t1 - t0))
    (← IO.getStdout).flush

/-- 分片全量穷举证伪（按 `key[0]! % shardCount == shardIdx`）。 -/
def falsifyShard (n shardIdx shardCount : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let ref ← IO.mkRef ({} : FalsifyStats)
  visitZigzag n fun key _ => do
    if key[0]! % shardCount == shardIdx then
      let xs := Chan.Proofs.CanonicalTower.prices key.toList
      ref.modify fun st => checkSequence st key xs false
  let st ← ref.get
  let t1 ← IO.monoMsNow
  IO.println (formatStats s!"shard len={n} {shardIdx}/{shardCount}" st (t1 - t0))
  (← IO.getStdout).flush

/-- 12 到 17 段随机样本证伪（每长度 `samples` 条，支持两类分布混合：偶数号为游走，奇数号为有界均匀）。 -/
def genBoundedZigzag (n : Nat) (st0 : UInt64) : Array Nat × UInt64 := Id.run do
  let mut st := st0
  let mut arr : Array Nat := Array.mkEmpty (n + 1)
  let bound : Nat := 16
  st := nextRand st
  let p0 := (st % bound.toUInt64).toNat
  arr := arr.push p0
  st := nextRand st
  let mut up := (st % 2) == 0
  let mut prev := p0
  for _ in [0 : n] do
    st := nextRand st
    let nxt ←
      if up then
        if prev + 1 < bound then
          let span := bound - (prev + 1)
          pure (prev + 1 + (st % span.toUInt64).toNat)
        else
          let step := (st % 4).toNat + 1
          pure (prev + step)
      else
        if prev > 0 then
          pure ((st % prev.toUInt64).toNat)
        else
          let step := (st % 4).toNat + 1
          arr := arr.map (· + step)
          pure 0
    arr := arr.push nxt
    prev := nxt
    up := !up
  return (arr, st)

/-- 随机样本证伪入口（12..17 段，前 100 条与慢口径对拍）。 -/
def falsifyRandom (lens : List Nat) (samples : Nat) (seed0 : UInt64) : IO Unit := do
  let mut st := seed0
  for n in lens do
    let t0 ← IO.monoMsNow
    let mut fs : FalsifyStats := {}
    for idx in [0 : samples] do
      let (ps, st') :=
        if idx % 2 == 0 then genRandomZigzag n st else genBoundedZigzag n st
      st := st'
      let xs := Chan.Proofs.CanonicalTower.prices ps.toList
      fs := checkSequence fs ps xs (idx < 100)
    let t1 ← IO.monoMsNow
    IO.println (formatStats s!"random len={n} samples={samples} seed={seed0}" fs (t1 - t0))
    (← IO.getStdout).flush

/-- 随机延长已有共端交替价位序列 `addLen` 段（保持严格升降交替）。 -/
def extendZigzag (ps : Array Nat) (addLen : Nat) (st0 : UInt64) (bounded : Bool) : Array Nat × UInt64 := Id.run do
  let mut st := st0
  let mut arr := ps
  if arr.size < 2 then return (arr, st)
  let mut prev := arr[arr.size - 1]!
  let prev2 := arr[arr.size - 2]!
  -- 若最后一段向上（prev2 < prev），下一段必须向下
  let mut up := !(prev2 < prev)
  let hiBound : Nat := arr.foldl max 16
  for _ in [0 : addLen] do
    st := nextRand st
    let nxt ←
      if !bounded then
        let step := (st % 8).toNat + 1
        if up then pure (prev + step)
        else if prev >= step then pure (prev - step)
        else do
          let shift := step - prev
          arr := arr.map (· + shift)
          pure 0
      else
        if up then
          let span := if prev + 1 < hiBound + 4 then hiBound + 4 - (prev + 1) else 6
          pure (prev + 1 + (st % span.toUInt64).toNat)
        else
          if prev > 0 then
            pure ((st % prev.toUInt64).toNat)
          else
            let step := (st % 4).toNat + 1
            arr := arr.map (· + step)
            pure 0
    arr := arr.push nxt
    prev := nxt
    up := !up
  return (arr, st)

/-- 终局未覆盖切点（自身 `settledConfirmed = false`）的结构分类。
0 = 前导段 + 3 段脱核块（`stop = seed + 3` 且 `seed > start`）
1 = 后枢延伸满 9 段未停延（`extRun xs n ≥ 9`）
2 = 前后枢有扩张但被 `blockExtWithin 9` 拦截
3 = 后枢已停延且无扩张但无第三类离开（Zigzag 上理论为 0）
4 = 其他 -/
def classifyUncoveredTerminal (xs : List (Seg Nat)) (step : StepInfo) : Nat :=
  let i := step.start
  let j := step.stop
  let seed := step.seed
  if j == seed + 3 && seed > i then 0
  else
    match Center.window? xs seed j with
    | none => 4
    | some zMax =>
      match zMax.departureIndex? .up xs <|> zMax.departureIndex? .down xs with
      | none => 3
      | some k =>
        match firstSeedFrom xs (k + 1) with
        | none => 4
        | some n =>
          let er := extRun xs n
          let hasExp := (List.range (min (er - 2) 7)).any fun extra2 =>
            match Center.window? xs n (n + 3 + extra2) with
            | none => false
            | some next => expandsWith zMax next
          if hasExp then 2
          else if er ≥ 9 then 1
          else 4

/-- 猜想 4 读数统计（终局覆盖率、结构分类与近端 200 次随机延长探针）。 -/
structure GapStats where
  samples : Nat := 0
  totalCuts : Nat := 0
  termCuts : Nat := 0
  termCoveredRow : Nat := 0
  termCoveredStep : Nat := 0
  -- 终局切点未被 `settledConfirmedRow` 覆盖的细分类：
  -- blockedByEarlier: 自身已确认，仅因前面有未确认切点阻断 `settledConfirmedRow`
  -- cat0..cat4: 自身未确认的结构分类
  termBlockedEarlier : Nat := 0
  termCat : Array Nat := #[0, 0, 0, 0, 0]
  termCatSample : Array (Option (Array Nat × Nat × Nat × Nat × List Nat × List Nat)) :=
    #[none, none, none, none, none]
  termBlockedSample : Option (Array Nat × Nat × Nat × Nat × List Nat × List Nat) := none
  -- 近端切点（`stop + N > len`）统计
  nearCuts : Nat := 0
  nearSettledStep : Nat := 0
  nearUnconf : Nat := 0
  nearUnconfNoRewrite : Nat := 0
  nearUnconfRewritten : Nat := 0
  -- 近端未确认且 200 次延长未见改写的子分类：
  -- 0 = 非末块（后面已有切点）
  -- 1 = 前导段 3 段脱核块（`stop = seed + 3, seed > start`）
  -- 2 = 后枢已成核且满 9 段未停（无扩张）
  -- 3 = 有扩张但被 `blockExtWithin 9` 拦截
  -- 4 = 其它末块（如后枢尚未成核/未停延，可能存在低概率改写）
  nearNoRwCat : Array Nat := #[0, 0, 0, 0, 0]
  -- 核验：终局切点做延长测试确认 0 改写
  termRewriteSanityFail : Nat := 0

/-- 猜想 4 主读数入口：在 `lens` 上各抽 `samples` 条随机折线，对近端未确认切点各试 `extTrials` 次随机延长。 -/
def censusGap (lens : List Nat) (samples extTrials : Nat) (boundN : Nat) (seed0 : UInt64) : IO Unit := do
  let mut st := seed0
  for n in lens do
    let t0 ← IO.monoMsNow
    let mut g : GapStats := {}
    for _ in [0 : samples] do
      let (ps, st') := genRandomZigzag n st
      st := st'
      let xs := Chan.Proofs.CanonicalTower.prices ps.toList
      let fw := fastSettledWalk xs
      let wList := fw.map (·.stop)
      let sRow := (fw.takeWhile (·.settledC)).map (·.stop)
      let sRowLen := sRow.length
      g := { g with samples := g.samples + 1, totalCuts := g.totalCuts + fw.length }
      let mut stepIdx := 0
      for step in fw do
        let inRow := stepIdx < sRowLen
        if step.stop + boundN ≤ n then
          g := { g with termCuts := g.termCuts + 1 }
          if inRow then
            g := { g with termCoveredRow := g.termCoveredRow + 1 }
          if step.settledC then
            g := { g with termCoveredStep := g.termCoveredStep + 1 }
            if !inRow then
              g := { g with termBlockedEarlier := g.termBlockedEarlier + 1 }
              if g.termBlockedSample.isNone then
                g := { g with termBlockedSample := some (ps, step.start, step.seed, step.stop, wList, sRow) }
          else
            let cat := classifyUncoveredTerminal xs step
            let arr := g.termCat.modify cat (· + 1)
            let smps :=
              if g.termCatSample[cat]!.isNone then
                g.termCatSample.set! cat (some (ps, step.start, step.seed, step.stop, wList, sRow))
              else g.termCatSample
            g := { g with termCat := arr, termCatSample := smps }
        else
          g := { g with nearCuts := g.nearCuts + 1 }
          if step.settledC then
            g := { g with nearSettledStep := g.nearSettledStep + 1 }
          else
            g := { g with nearUnconf := g.nearUnconf + 1 }
            let addLen := step.stop + boundN - n
            let mut foundRewrite := false
            for t in [0 : extTrials] do
              let (extPs, st2) := extendZigzag ps addLen st (t % 2 == 1)
              st := st2
              let extXs := Chan.Proofs.CanonicalTower.prices extPs.toList
              if fastFirstWinner extXs step.start != some step.stop then
                foundRewrite := true
                break
            if foundRewrite then
              g := { g with nearUnconfRewritten := g.nearUnconfRewritten + 1 }
            else
              g := { g with nearUnconfNoRewrite := g.nearUnconfNoRewrite + 1 }
              let isLast := stepIdx + 1 == fw.length
              let ncat :=
                if !isLast then 0
                else if step.stop == step.seed + 3 && step.seed > step.start then 1
                else
                  let c := classifyUncoveredTerminal xs step
                  if c == 1 then 2
                  else if c == 2 then 3
                  else 4
              g := { g with nearNoRwCat := g.nearNoRwCat.modify ncat (· + 1) }
        stepIdx := stepIdx + 1
    let t1 ← IO.monoMsNow
    IO.println s!"gap len={n} samples={g.samples} seed={seed0} N={boundN} totalCuts={g.totalCuts} termCuts={g.termCuts} termCoveredRow={g.termCoveredRow} termCoveredStep={g.termCoveredStep} termBlockedEarlier={g.termBlockedEarlier} termCat={g.termCat} nearCuts={g.nearCuts} nearSettledStep={g.nearSettledStep} nearUnconf={g.nearUnconf} nearUnconfNoRewrite={g.nearUnconfNoRewrite} nearUnconfRewritten={g.nearUnconfRewritten} nearNoRwCat={g.nearNoRwCat} ms={t1 - t0}"
    IO.println s!"gap_samples len={n} blocked={repr g.termBlockedSample}"
    for cat in [0 : 5] do
      IO.println s!"gap_sample len={n} cat={cat} sample={repr g.termCatSample[cat]!}"
    (← IO.getStdout).flush

end ChanLabTools.TowerRewrite
