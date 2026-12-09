module

public import ChanLab.Proved.Tower.SettledConfirm
public import ChanLabTools.SmallModel
public import ChanLabTools.TowerWider

/-!
# 默认九段规则后枢停延普通块确认条件读数与穷举工具（#2634）

用法（在 `formal_lab/` 下，先 `lake build --wfail ChanLabTools`）：
1. 4 到 7 段慢快对拍与全量统计：
   `printf 'import ChanLabTools.TowerSettled\n#eval ChanLabTools.TowerSettled.censusExact 4 7\n' | lake env lean --stdin`
2. 任意长度分片统计（供 8、9 段多进程并行，按首价位 `key[0]! % shardCount == shardIdx` 分片）：
   `printf 'import ChanLabTools.TowerSettled\n#eval ChanLabTools.TowerSettled.censusShard 9 0 4\n' | lake env lean --stdin`
3. 任意长度分片稳定性核对（核对所有满足 `isSettledOrdinary` 的前缀在全长上唯一占优块尾不变且条件保持）：
   `printf 'import ChanLabTools.TowerSettled\n#eval ChanLabTools.TowerSettled.verifyStabilityShard 9 0 4\n' | lake env lean --stdin`
4. 随机样本读数与稳定性核对（供 12、15、17 段等长序列）：
   `printf 'import ChanLabTools.TowerSettled\n#eval ChanLabTools.TowerSettled.censusRandom [12, 15, 17] 5000 263420261209\n' | lake env lean --stdin`
-/

@[expose] public section

namespace ChanLabTools.TowerSettled

open Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower
open ChanLab.Tower ChanLabTools.SmallModel

/-- 默认九段规则。 -/
def carryDefault : BlockRule.{0} := carryNineRule CarryNineParams.default

/-- 单个长度或分片的统计计数（含三列对照与块长分布）。 -/
structure SettledTally where
  seqs : Nat := 0
  cuts : Nat := 0
  oldConfirmed : Nat := 0
  widerConfirmed : Nat := 0
  settledConfirmed : Nat := 0
  oldAllSeqs : Nat := 0
  widerAllSeqs : Nat := 0
  settledAllSeqs : Nat := 0
  strictlySettledSeqs : Nat := 0
  -- 统计 `settledConfirmedWalk` 上由 `isSettledOrdinary` 触发且未被 `widerConfirmed` 覆盖的步的块长分布
  -- 下标 0..5 对应中心长 `j - seed` = 3, 4, 5, 6, 7, 8
  newByCenterLen : Array Nat := #[0, 0, 0, 0, 0, 0]
  -- 下标 0..5 对应块长 `j - i` = 4, 5, 6, 7, 8, >=9
  newByBlockLen : Array Nat := #[0, 0, 0, 0, 0, 0]
  -- 统计 `settledConfirmedWalk` 上全部满足 `isSettledOrdinary` 的步的块长分布（含已被原条件覆盖者）
  allByCenterLen : Array Nat := #[0, 0, 0, 0, 0, 0]
  allByBlockLen : Array Nat := #[0, 0, 0, 0, 0, 0]
  firstStrict : Option (Array Nat × List Nat × List Nat × List Nat) := none
  mismatches : Nat := 0

/-- 单步结果：`(起点, 块尾, 原确认, 更宽确认, 扩展确认, 后枢停延标志, 首次成核位置)`。 -/
structure StepInfo where
  start : Nat
  stop : Nat
  oldC : Bool
  widerC : Bool
  settledC : Bool
  settledOrd : Bool
  seed : Nat

/-- 快口径行走：单步共用 `carryClass` 缓存，返回每步切点与三档确认标志。 -/
def fastSettledWalk (xs : List (Seg Nat)) : List StepInfo :=
  go xs.length [] 0
where
  go : Nat → List Nat → Nat → List StepInfo
    | 0, _, _ => []
    | fuel + 1, past, i =>
      let p := CarryNineParams.default
      let cls := ((List.range (xs.length + 1)).map fun t => carryClass p xs past i t).toArray
      let rv := (List.range (xs.length + 1)).toArray.map fun j =>
        match cls[j]! with
        | some 1 => some (if (cls.extract 0 j).any (· == some 1) then 1 else 2)
        | some 0 => some 0
        | _ => none
      let ends := (List.range (xs.length + 1)).filterMap fun j =>
        if i < j then (rv[j]!).map (fun sc => (j, sc)) else none
      match ends with
      | [] => []
      | _ =>
        let m := ends.foldl (fun acc q => max acc q.2) 0
        match ends.filter (fun q => q.2 == m) with
        | [(j, sc)] =>
          let oldC := (sc == 2) ||
            (atCarryCap p xs i j && !(cls.extract 0 j).any (· == some 1))
          let widerC := oldC || isShortThreeBreak xs i j
          let settledOrd := isSettledOrdinary xs i j
          let settledC := widerC || settledOrd
          let seed := (firstSeedFrom xs i).getD i
          ⟨i, j, oldC, widerC, settledC, settledOrd, seed⟩ :: go fuel (i :: past) j
        | _ => []

/-- 快口径单起点唯一占优块尾。 -/
def fastFirstWinner (xs : List (Seg Nat)) (i : Nat) : Option Nat :=
  let p := CarryNineParams.default
  let cls := ((List.range (xs.length + 1)).map fun t => carryClass p xs [] i t).toArray
  let rv := (List.range (xs.length + 1)).toArray.map fun j =>
    match cls[j]! with
    | some 1 => some (if (cls.extract 0 j).any (· == some 1) then 1 else 2)
    | some 0 => some 0
    | _ => none
  let ends := (List.range (xs.length + 1)).filterMap fun j =>
    if i < j then (rv[j]!).map (fun sc => (j, sc)) else none
  match ends with
  | [] => none
  | _ =>
    let m := ends.foldl (fun acc q => max acc q.2) 0
    match ends.filter (fun q => q.2 == m) with
    | [(j, _)] => some j
    | _ => none

/-- 候选普通块尾：首成核后连续延伸停在 3 到 8 段内。 -/
def candidateOrdinaryEnd (xs : List (Seg Nat)) (i : Nat) : Option Nat := do
  let seed ← firstSeedFrom xs i
  let j := seed + extRun xs seed
  if seed + 3 ≤ j && j < seed + 9 then some j else none

def incCenterLen (arr : Array Nat) (clen : Nat) : Array Nat :=
  if 3 ≤ clen && clen ≤ 8 then arr.modify (clen - 3) (· + 1) else arr

def incBlockLen (arr : Array Nat) (blen : Nat) : Array Nat :=
  if 4 ≤ blen && blen ≤ 8 then arr.modify (blen - 4) (· + 1)
  else if 9 ≤ blen then arr.modify 5 (· + 1)
  else arr

def updateTally (t : SettledTally) (key : Array Nat) (fw : List StepInfo)
    (mis : Bool) : SettledTally :=
  let wLen := fw.length
  let oLen := (fw.takeWhile (·.oldC)).length
  let wiLen := (fw.takeWhile (·.widerC)).length
  let sSteps := fw.takeWhile (·.settledC)
  let sLen := sSteps.length
  let (nC, nB, aC, aB) := sSteps.foldl (init := (t.newByCenterLen, t.newByBlockLen,
      t.allByCenterLen, t.allByBlockLen)) fun (nc, nb, ac, ab) st =>
    if st.settledOrd then
      let clen := st.stop - st.seed
      let blen := st.stop - st.start
      let ac' := incCenterLen ac clen
      let ab' := incBlockLen ab blen
      if !st.widerC then
        (incCenterLen nc clen, incBlockLen nb blen, ac', ab')
      else
        (nc, nb, ac', ab')
    else (nc, nb, ac, ab)
  let firstStrict :=
    if sLen > wiLen && t.firstStrict.isNone then
      some (key, fw.map (·.stop), (fw.takeWhile (·.widerC)).map (·.stop), sSteps.map (·.stop))
    else t.firstStrict
  { t with
    seqs := t.seqs + 1
    cuts := t.cuts + wLen
    oldConfirmed := t.oldConfirmed + oLen
    widerConfirmed := t.widerConfirmed + wiLen
    settledConfirmed := t.settledConfirmed + sLen
    oldAllSeqs := t.oldAllSeqs + (if oLen == wLen then 1 else 0)
    widerAllSeqs := t.widerAllSeqs + (if wiLen == wLen then 1 else 0)
    settledAllSeqs := t.settledAllSeqs + (if sLen == wLen then 1 else 0)
    strictlySettledSeqs := t.strictlySettledSeqs + (if sLen > wiLen then 1 else 0)
    newByCenterLen := nC
    newByBlockLen := nB
    allByCenterLen := aC
    allByBlockLen := aB
    firstStrict := firstStrict
    mismatches := t.mismatches + (if mis then 1 else 0) }

/-- 慢口径与快口径逐条对拍并统计长度 `lo` 到 `hi`。 -/
def censusExact (lo hi : Nat) : IO Unit := do
  for n in [lo : hi + 1] do
    let t0 ← IO.monoMsNow
    let ref ← IO.mkRef ({} : SettledTally)
    visitZigzag n fun key _ => do
      let xs := Chan.Proofs.CanonicalTower.prices key.toList
      let w := walkRow carryDefault 0 xs [] 0
      let oc := confirmedRow carryDefault 0 xs
      let wc := widerConfirmedRow 0 xs
      let sc := settledConfirmedRow 0 xs
      let fw := fastSettledWalk xs
      let fwW := fw.map (·.stop)
      let fwO := (fw.takeWhile (·.oldC)).map (·.stop)
      let fwWi := (fw.takeWhile (·.widerC)).map (·.stop)
      let fwS := (fw.takeWhile (·.settledC)).map (·.stop)
      let mis := fwW != w || fwO != oc || fwWi != wc || fwS != sc
      ref.modify fun t => updateTally t key fw mis
    let t ← ref.get
    let t1 ← IO.monoMsNow
    IO.println s!"exact len={n} seqs={t.seqs} cuts={t.cuts} old={t.oldConfirmed} wider={t.widerConfirmed} settled={t.settledConfirmed} oldAll={t.oldAllSeqs} widerAll={t.widerAllSeqs} settledAll={t.settledAllSeqs} strictlySettled={t.strictlySettledSeqs} newCenter={t.newByCenterLen} newBlock={t.newByBlockLen} allCenter={t.allByCenterLen} allBlock={t.allByBlockLen} mismatches={t.mismatches} firstStrict={repr t.firstStrict} ms={t1 - t0}"
    (← IO.getStdout).flush

/-- 快口径分片统计：按首价位 `key[0]! % shardCount == shardIdx` 划分长度 `n` 的全部 `zigzag` 序型。 -/
def censusShard (n shardIdx shardCount : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let ref ← IO.mkRef ({} : SettledTally)
  visitZigzag n fun key _ => do
    if key[0]! % shardCount == shardIdx then
      let xs := Chan.Proofs.CanonicalTower.prices key.toList
      let fw := fastSettledWalk xs
      let wLen := fw.length
      let oLen := (fw.takeWhile (·.oldC)).length
      let wiLen := (fw.takeWhile (·.widerC)).length
      let sLen := (fw.takeWhile (·.settledC)).length
      let bad := oLen > wiLen || wiLen > sLen || sLen > wLen
      ref.modify fun t => updateTally t key fw bad
  let t ← ref.get
  let t1 ← IO.monoMsNow
  IO.println s!"shard len={n} shard={shardIdx}/{shardCount} seqs={t.seqs} cuts={t.cuts} old={t.oldConfirmed} wider={t.widerConfirmed} settled={t.settledConfirmed} oldAll={t.oldAllSeqs} widerAll={t.widerAllSeqs} settledAll={t.settledAllSeqs} strictlySettled={t.strictlySettledSeqs} newCenter={t.newByCenterLen} newBlock={t.newByBlockLen} allCenter={t.allByCenterLen} allBlock={t.allByBlockLen} bad={t.mismatches} firstStrict={repr t.firstStrict} ms={t1 - t0}"
  (← IO.getStdout).flush

/-- 分片稳定性核对：对长度 `n` 分片内全部 `zigzag` 序型、所有起点 `i` 与前缀长度 `L ∈ [i+8..n]`，
凡满足 `isSettledOrdinary (xs.take L) i j = true`，核对在全长 `xs` 上 `winners = [j]` 且
`isSettledOrdinary xs i j = true`。 -/
def verifyStabilityShard (n shardIdx shardCount : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let seqs ← IO.mkRef 0
  let hits ← IO.mkRef 0
  let checks ← IO.mkRef 0
  let bad ← IO.mkRef 0
  visitZigzag n fun key _ => do
    if key[0]! % shardCount == shardIdx then
      seqs.modify (· + 1)
      let xs := Chan.Proofs.CanonicalTower.prices key.toList
      for i in [0 : n] do
        if i + 8 ≤ n then
          for L in [i + 8 : n + 1] do
            let pref := xs.take L
            match candidateOrdinaryEnd pref i with
            | none => pure ()
            | some j =>
              if isSettledOrdinary pref i j then
                hits.modify (· + 1)
                checks.modify (· + 1)
                let w := fastFirstWinner xs i
                let mono := isSettledOrdinary xs i j
                if w != some j || !mono then
                  bad.modify (· + 1)
                  if (← bad.get) ≤ 3 then
                    IO.println s!"COUNTEREXAMPLE n={n} key={key} i={i} L={L} j={j} w={w} mono={mono}"
  let t1 ← IO.monoMsNow
  IO.println s!"stability len={n} shard={shardIdx}/{shardCount} seqs={← seqs.get} hits={← hits.get} checks={← checks.get} bad={← bad.get} ms={t1 - t0}"
  (← IO.getStdout).flush

/-- 确定性 xorshift64 伪随机步进。 -/
def nextRand (st : UInt64) : UInt64 :=
  let s1 := st ^^^ (st <<< 13)
  let s2 := s1 ^^^ (s1 >>> 7)
  s2 ^^^ (s2 <<< 17)

/-- 生成长度为 `n` 段的随机共端交替折线价位序列（步长在 1..8 之间，保证非负自然数）。 -/
def genRandomZigzag (n : Nat) (st0 : UInt64) : Array Nat × UInt64 := Id.run do
  let mut st := st0
  let mut arr : Array Nat := Array.mkEmpty (n + 1)
  let range := 2 * n + 5
  st := nextRand st
  let p0 := (st % range.toUInt64).toNat
  arr := arr.push p0
  st := nextRand st
  let mut up := (st % 2) == 0
  let mut prev := p0
  for _ in [0 : n] do
    st := nextRand st
    let step := (st % 8).toNat + 1
    let nxt ←
      if up then pure (prev + step)
      else if prev >= step then pure (prev - step)
      else do
        let shift := step - prev
        arr := arr.map (· + shift)
        pure 0
    arr := arr.push nxt
    prev := nxt
    up := !up
  return (arr, st)

/-- 随机样本三列对照读数、块长分布与全前缀稳定性核对（每长度抽取 `samples` 条随机折线）。 -/
def censusRandom (lens : List Nat) (samples : Nat) (seed0 : UInt64) : IO Unit := do
  let mut st := seed0
  for n in lens do
    let t0 ← IO.monoMsNow
    let mut tally : SettledTally := {}
    let mut stabHits := 0
    let mut stabChecks := 0
    let mut stabBad := 0
    let mut rowStabBad := 0
    let mut slowCheckBad := 0
    for idx in [0 : samples] do
      let (ps, st') := genRandomZigzag n st
      st := st'
      let xs := Chan.Proofs.CanonicalTower.prices ps.toList
      let fw := fastSettledWalk xs
      let mut mis := false
      -- 前 200 条与慢口径逐条对拍
      if idx < 200 then
        let w := walkRow carryDefault 0 xs [] 0
        let oc := confirmedRow carryDefault 0 xs
        let wc := widerConfirmedRow 0 xs
        let sc := settledConfirmedRow 0 xs
        let fwW := fw.map (·.stop)
        let fwO := (fw.takeWhile (·.oldC)).map (·.stop)
        let fwWi := (fw.takeWhile (·.widerC)).map (·.stop)
        let fwS := (fw.takeWhile (·.settledC)).map (·.stop)
        if fwW != w || fwO != oc || fwWi != wc || fwS != sc then
          mis := true
          slowCheckBad := slowCheckBad + 1
      tally := updateTally tally ps fw mis
      -- 核对去末段后新确认行仍是全长规范行与新确认行的前缀
      let fwShort := fastSettledWalk xs.dropLast
      let sShort := (fwShort.takeWhile (·.settledC)).map (·.stop)
      let wFull := fw.map (·.stop)
      let sFull := (fw.takeWhile (·.settledC)).map (·.stop)
      if !(sShort.isPrefixOf wFull) || !(sShort.isPrefixOf sFull) then
        rowStabBad := rowStabBad + 1
      -- 核对任意起点 `i` 与前缀长度 `L` 上的 `isSettledOrdinary` 稳定性
      for i in [0 : n] do
        if i + 8 ≤ n then
          for L in [i + 8 : n + 1] do
            let pref := xs.take L
            match candidateOrdinaryEnd pref i with
            | none => pure ()
            | some j =>
              if isSettledOrdinary pref i j then
                stabHits := stabHits + 1
                for L' in [L : n + 1] do
                  let ext := xs.take L'
                  stabChecks := stabChecks + 1
                  let w := fastFirstWinner ext i
                  let mono := isSettledOrdinary ext i j
                  if w != some j || !mono then
                    stabBad := stabBad + 1
                break
    let t1 ← IO.monoMsNow
    IO.println s!"random len={n} samples={samples} seed={seed0} cuts={tally.cuts} old={tally.oldConfirmed} wider={tally.widerConfirmed} settled={tally.settledConfirmed} oldAll={tally.oldAllSeqs} widerAll={tally.widerAllSeqs} settledAll={tally.settledAllSeqs} strictlySettled={tally.strictlySettledSeqs} newCenter={tally.newByCenterLen} newBlock={tally.newByBlockLen} allCenter={tally.allByCenterLen} allBlock={tally.allByBlockLen} slowBad={slowCheckBad} rowStabBad={rowStabBad} stabHits={stabHits} stabChecks={stabChecks} stabBad={stabBad} ms={t1 - t0}"
    (← IO.getStdout).flush

end ChanLabTools.TowerSettled
