module

public import Chan.Defs.Level.TrendType
public import Chan.Defs.Level.CarryNine
public import ChanLabTools.SmallModel
public import ChanLabTools.TowerSettled

/-!
# 第 107 课趋势形成判据（#2634 猜想第二批戊）证伪与读数工具

本模块不入研究库台账，提供：
1. (a)、(b)、(c) 全项可判定证伪检查：3 到 10 段全量（支持分片并行）与 12 到 17 段随机样本，
   同时检验上涨与下跌双方向、任意 `Center.window?` 前枢与首块前枢、任意后枢窗口与最大延伸窗口、
   `zZone` 教义外缘与 `zone` 全覆盖凸包、以及去新高子句对照；
2. (d) 序型延长结局读数：8、9 段全量与 15、17 段随机样本（各至少 5000 条），
   在 `TrendFormingProspect` 为真后延长至多 10 段，统计三种结局（趋势确立、合成更大中枢、尚未成后枢）
   在近端全量序型延长（1 至 2 步精确枚举）与远端均匀序型抽样（1 至 10 步逐长统计）下的比例，
   并同步给出去掉新高子句及按前枢奇偶长度分层的对照读数。
-/

@[expose] public section

namespace ChanLabTools.TrendFormingCheck

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower ChanLabTools.SmallModel ChanLabTools.TowerSettled

/-- 去掉「创出离开段新高」子句的趋势形成前瞻（保留三类离开与回试以来不回核）。 -/
def trendFormingNoNewHigh {P : Type _} [LinearOrder P]
    (xs : List (Seg P)) (z : Center P) (d : Dir) (atCut : Nat) : Bool :=
  match z.departureIndex? d (xs.take atCut) with
  | none => false
  | some k =>
    let follow := xs.extract (k + 2) atCut
    decide (atCut ≤ xs.length) &&
      (follow.all fun x => match d with
        | .up => decide (z.leavesUp x)
        | .down => decide (z.leavesDown x))

/-- 检查 `ys[startIdx .. ys.length)` 全部段是否严格高于 `thresh`（上涨）或严格低于 `thresh`（下跌）。 -/
def allFromStrict (ys : List (Seg Nat)) (startIdx : Nat) (d : Dir) (thresh : Nat) : Bool :=
  (ys.drop startIdx).all fun s =>
    match d with
    | .up => decide (thresh < s.range.lo)
    | .down => decide (s.range.hi < thresh)

/-- 检查 `ys[startIdx .. ys.length)` 全部段是否不低于 `thresh`（上涨）或不高于 `thresh`（下跌）。 -/
def allFromWeak (ys : List (Seg Nat)) (startIdx : Nat) (d : Dir) (thresh : Nat) : Bool :=
  (ys.drop startIdx).all fun s =>
    match d with
    | .up => decide (thresh ≤ s.range.lo)
    | .down => decide (s.range.hi ≤ thresh)

/-- 检查 `ys[startIdx .. stopIdx)` 内是否存在段触及或越过 `thresh`。 -/
def anyInSliceTouches (ys : List (Seg Nat)) (startIdx stopIdx : Nat) (d : Dir) (thresh : Nat) : Bool :=
  (ys.extract startIdx stopIdx).any fun s =>
    match d with
    | .up => decide (s.range.lo ≤ thresh)
    | .down => decide (thresh ≤ s.range.hi)

/-- 方向对应的教义外缘保护价位（上涨取 GG = `zZone.hull.hi`，下跌取 DD = `zZone.hull.lo`）。 -/
def guardPriceZZone (z : Center Nat) (d : Dir) : Nat :=
  match d with
  | .up => z.zZone.hull.hi
  | .down => z.zZone.hull.lo

/-- 相对位置是否属于顺向两结局（`separatedUp`/`expansionUp` 或 `separatedDown`/`expansionDown`）。 -/
def isForwardTwo (d : Dir) (rp : RelPos) : Bool :=
  match d with
  | .up => rp == .separatedUp || rp == .expansionUp
  | .down => rp == .separatedDown || rp == .expansionDown

/-- 相对位置是否属于顺向分离（趋势确立）。 -/
def isForwardSep (d : Dir) (rp : RelPos) : Bool :=
  match d with
  | .up => rp == .separatedUp
  | .down => rp == .separatedDown

/-- 相对位置是否属于顺向扩张（合成更大中枢）。 -/
def isForwardExp (d : Dir) (rp : RelPos) : Bool :=
  match d with
  | .up => rp == .expansionUp
  | .down => rp == .expansionDown

/-- 反例/见证记录。 -/
structure WitnessInfo where
  key : Array Nat
  dir : String
  seed : Nat
  zStop : Nat
  k : Nat
  atCut : Nat
  n0 : Nat
  m : Nat
  ggOrDd : Nat
  rel : Nat
  deriving Repr

/-- 证伪统计汇总。 -/
structure FalsifySummary where
  seqs : Nat := 0
  tfpChecks : Nat := 0
  noNHChecks : Nat := 0
  depOnlyChecks : Nat := 0
  -- (a) 失败计数
  aFailZZone : Nat := 0
  aFailZone : Nat := 0
  cAFailZZone : Nat := 0
  depOnlyFailZZone : Nat := 0
  -- (b) 原陈述（仅 atCut 之后严于 GG/DD）失败计数
  bLitAtCutFail : Nat := 0
  bLitAtCutFirstCenterMaxFail : Nat := 0
  bLitNoNHFail : Nat := 0
  -- (b) 修正陈述（从 k + 1 起严于 GG/DD）失败计数
  bFixedFail : Nat := 0
  cBFixedFail : Nat := 0
  -- (b) 锐度：放宽为 ≥ GG / ≤ DD（允许相触）的失败计数
  bWeakTouchFail : Nat := 0
  bWeakTouchFirstCenterMaxFail : Nat := 0
  -- 结构规律核验：
  -- 1. zone 全凸包在 Zigzag 上永不分离
  zoneSepHits : Nat := 0
  -- 2. 奇数长前枢永不分离（必扩张）
  oddLenSepFail : Nat := 0
  -- 3. 回试段触及或穿入 GG/DD 时永不分离（必扩张）
  backTouchSepFail : Nat := 0
  -- 4. 非 Z 段触及 GG/DD 却仍保持 zZone 分离的见证数
  nonZDipStillSepHits : Nat := 0
  -- 5. 无新高与有新高的分离见证：无新高真、有新高假却仍趋势确立
  noNHOnlySepHits : Nat := 0
  -- 首个见证记录
  firstAFail : Option WitnessInfo := none
  firstBLitFail : Option WitnessInfo := none
  firstBLitFirstCenterMax : Option WitnessInfo := none
  firstBFixedFail : Option WitnessInfo := none
  firstBWeakTouch : Option WitnessInfo := none
  firstBWeakTouchFirstCenterMax : Option WitnessInfo := none
  firstNonZDipStillSep : Option WitnessInfo := none
  firstNoNHOnlySep : Option WitnessInfo := none
  firstZoneSep : Option WitnessInfo := none
  firstOddLenSep : Option WitnessInfo := none

/-- 在单条段列上检验所有前枢 `seed`、双方向 `d`、所有切点 `atCut` 与全部后枢窗口 `m`。 -/
def checkSequence (st0 : FalsifySummary) (key : Array Nat) (ys : List (Seg Nat)) : FalsifySummary := Id.run do
  let n := ys.length
  let mut st := { st0 with seqs := st0.seqs + 1 }
  let firstSeed := firstSeedFrom ys 0
  for seed in [0 : n] do
    if seed + 3 ≤ n then
      let er := extRun ys seed
      if er ≥ 3 then
        let j := seed + er
        match Center.window? ys seed j with
        | none => pure ()
        | some z =>
          let isFirstCenter := (firstSeed == some seed)
          for d in [Dir.up, Dir.down] do
            match z.departureIndex? d ys with
            | none => pure ()
            | some k =>
              match firstSeedFrom ys (k + 1) with
              | none => pure ()
              | some n0 =>
                let erNext := extRun ys n0
                if erNext ≥ 3 then
                  let guard := guardPriceZZone z d
                  let backTouches : Bool :=
                    match ys[k + 1]? with
                    | none => false
                    | some bk =>
                      match d with
                      | .up => decide (bk.range.lo ≤ guard)
                      | .down => decide (guard ≤ bk.range.hi)
                  let allFromK1Strict := allFromStrict ys (k + 1) d guard
                  let allFromK1Weak := allFromWeak ys (k + 1) d guard
                  let dStr := match d with | .up => "up" | .down => "down"
                  for atCut in [k + 2 : n + 1] do
                    let depAt := z.departureIndex? d (ys.take atCut) == some k
                    if depAt then
                      let tfp := TrendFormingProspect ys [z] d atCut
                      let noNH := trendFormingNoNewHigh ys z d atCut
                      let allAfterAtCutStrict := allFromStrict ys atCut d guard
                      for extra in [0 : erNext - 2] do
                        let m := n0 + 3 + extra
                        let isMaxNext := (m == n0 + erNext)
                        match Center.window? ys n0 m with
                        | none => pure ()
                        | some next =>
                          let rp := relPos z.zZone next.zZone
                          let rpZone := relPos z.zone next.zone
                          let fwdTwo := isForwardTwo d rp
                          let fwdTwoZone := isForwardTwo d rpZone
                          let fwdSep := isForwardSep d rp
                          let fwdSepZone := isForwardSep d rpZone
                          let mkWit : WitnessInfo :=
                            ⟨key, dStr, seed, j, k, atCut, n0, m, guard, relCode rp⟩
                          st := { st with depOnlyChecks := st.depOnlyChecks + 1 }
                          if !fwdTwo then
                            st := { st with depOnlyFailZZone := st.depOnlyFailZZone + 1 }
                          if noNH then
                            st := { st with noNHChecks := st.noNHChecks + 1 }
                            if !fwdTwo then
                              st := { st with cAFailZZone := st.cAFailZZone + 1 }
                            if allAfterAtCutStrict && !fwdSep then
                              st := { st with bLitNoNHFail := st.bLitNoNHFail + 1 }
                            if allFromK1Strict && !fwdSep then
                              st := { st with cBFixedFail := st.cBFixedFail + 1 }
                            if !tfp && fwdSep && isFirstCenter && isMaxNext && k + 2 < atCut then
                              st := { st with noNHOnlySepHits := st.noNHOnlySepHits + 1 }
                              if st.firstNoNHOnlySep.isNone then
                                st := { st with firstNoNHOnlySep := some mkWit }
                          if tfp then
                            st := { st with tfpChecks := st.tfpChecks + 1 }
                            if !fwdTwo then
                              st := { st with aFailZZone := st.aFailZZone + 1 }
                              if st.firstAFail.isNone then
                                st := { st with firstAFail := some mkWit }
                            if !fwdTwoZone then
                              st := { st with aFailZone := st.aFailZone + 1 }
                            if allAfterAtCutStrict && !fwdSep then
                              st := { st with bLitAtCutFail := st.bLitAtCutFail + 1 }
                              if st.firstBLitFail.isNone then
                                st := { st with firstBLitFail := some mkWit }
                              if isFirstCenter && isMaxNext then
                                st := { st with bLitAtCutFirstCenterMaxFail := st.bLitAtCutFirstCenterMaxFail + 1 }
                                if st.firstBLitFirstCenterMax.isNone then
                                  st := { st with firstBLitFirstCenterMax := some mkWit }
                            if allFromK1Strict && !fwdSep then
                              st := { st with bFixedFail := st.bFixedFail + 1 }
                              if st.firstBFixedFail.isNone then
                                st := { st with firstBFixedFail := some mkWit }
                            if allFromK1Weak && !fwdSep then
                              st := { st with bWeakTouchFail := st.bWeakTouchFail + 1 }
                              if st.firstBWeakTouch.isNone then
                                st := { st with firstBWeakTouch := some mkWit }
                              if isFirstCenter && isMaxNext then
                                st := { st with bWeakTouchFirstCenterMaxFail := st.bWeakTouchFirstCenterMaxFail + 1 }
                                if st.firstBWeakTouchFirstCenterMax.isNone then
                                  st := { st with firstBWeakTouchFirstCenterMax := some mkWit }
                            if fwdSepZone then
                              st := { st with zoneSepHits := st.zoneSepHits + 1 }
                              if st.firstZoneSep.isNone then
                                st := { st with firstZoneSep := some mkWit }
                            if (j - seed) % 2 == 1 && fwdSep then
                              st := { st with oddLenSepFail := st.oddLenSepFail + 1 }
                              if st.firstOddLenSep.isNone then
                                st := { st with firstOddLenSep := some mkWit }
                            if backTouches && fwdSep then
                              st := { st with backTouchSepFail := st.backTouchSepFail + 1 }
                            if fwdSep && anyInSliceTouches ys n0 m d guard then
                              st := { st with nonZDipStillSepHits := st.nonZDipStillSepHits + 1 }
                              if st.firstNonZDipStillSep.isNone then
                                st := { st with firstNonZDipStillSep := some mkWit }
  return st

def formatFalsify (tag : String) (s : FalsifySummary) (ms : Nat) : String :=
  s!"{tag} seqs={s.seqs} tfpChecks={s.tfpChecks} noNHChecks={s.noNHChecks} depOnlyChecks={s.depOnlyChecks} aFailZZone={s.aFailZZone} aFailZone={s.aFailZone} cAFailZZone={s.cAFailZZone} depOnlyFailZZone={s.depOnlyFailZZone} bLitAtCutFail={s.bLitAtCutFail} bLitFirstMaxFail={s.bLitAtCutFirstCenterMaxFail} bLitNoNHFail={s.bLitNoNHFail} bFixedFail={s.bFixedFail} cBFixedFail={s.cBFixedFail} bWeakTouchFail={s.bWeakTouchFail} bWeakTouchFirstMaxFail={s.bWeakTouchFirstCenterMaxFail} zoneSepHits={s.zoneSepHits} oddLenSepFail={s.oddLenSepFail} backTouchSepFail={s.backTouchSepFail} nonZDipStillSep={s.nonZDipStillSepHits} noNHOnlySep={s.noNHOnlySepHits} ms={ms}"

/-- 3 到 `hi` 段全量穷举证伪。 -/
def falsifyExact (lo hi : Nat) : IO Unit := do
  for n in [lo : hi + 1] do
    let t0 ← IO.monoMsNow
    let ref ← IO.mkRef ({} : FalsifySummary)
    visitZigzag n fun key _ => do
      let xs := prices key.toList
      ref.modify fun st => checkSequence st key xs
    let st ← ref.get
    let t1 ← IO.monoMsNow
    IO.println (formatFalsify s!"exact len={n}" st (t1 - t0))
    if st.firstBLitFirstCenterMax.isSome then
      IO.println s!"  wit bLitFirstMax len={n}: {repr st.firstBLitFirstCenterMax}"
    if st.firstBWeakTouchFirstCenterMax.isSome then
      IO.println s!"  wit bWeakTouchFirstMax len={n}: {repr st.firstBWeakTouchFirstCenterMax}"
    if st.firstNonZDipStillSep.isSome then
      IO.println s!"  wit nonZDipStillSep len={n}: {repr st.firstNonZDipStillSep}"
    if st.firstNoNHOnlySep.isSome then
      IO.println s!"  wit noNHOnlySep len={n}: {repr st.firstNoNHOnlySep}"
    (← IO.getStdout).flush

/-- 分片全量穷举证伪（用于 9、10 段并行）。 -/
def falsifyShard (n shardIdx shardCount : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let ref ← IO.mkRef ({} : FalsifySummary)
  visitZigzag n fun key _ => do
    if key[0]! % shardCount == shardIdx then
      let xs := prices key.toList
      ref.modify fun st => checkSequence st key xs
  let st ← ref.get
  let t1 ← IO.monoMsNow
  IO.println (formatFalsify s!"shard len={n} {shardIdx}/{shardCount}" st (t1 - t0))
  if st.firstBLitFirstCenterMax.isSome then
    IO.println s!"  wit bLitFirstMax: {repr st.firstBLitFirstCenterMax}"
  if st.firstBWeakTouchFirstCenterMax.isSome then
    IO.println s!"  wit bWeakTouchFirstMax: {repr st.firstBWeakTouchFirstCenterMax}"
  if st.firstNonZDipStillSep.isSome then
    IO.println s!"  wit nonZDipStillSep: {repr st.firstNonZDipStillSep}"
  (← IO.getStdout).flush

/-- 将任意价位数组压缩为稠密排名 `0..r`（保序压缩）。 -/
def compressRanks (ps : Array Nat) : Array Nat := Id.run do
  let sorted := ps.qsort (· < ·)
  let mut uniq : Array Nat := #[]
  for v in sorted do
    if uniq.isEmpty || uniq[uniq.size - 1]! != v then
      uniq := uniq.push v
  let mut out : Array Nat := Array.mkEmpty ps.size
  for v in ps do
    let mut idx := 0
    for i in [0 : uniq.size] do
      if uniq[i]! == v then
        idx := i
        break
    out := out.push idx
  return out

/-- 稠密序型单步全部合法延长（复用旧秩 + 插入新秩）。 -/
def nextOrderTypes (ps : Array Nat) : Array (Array Nat) := Id.run do
  let sz := ps.size
  if sz < 2 then return #[]
  let a := ps[sz - 2]!
  let b := ps[sz - 1]!
  let nextUp := !(a < b)
  let top := ps.foldl max 0
  let mut res : Array (Array Nat) := #[]
  if nextUp then
    -- 复用已有秩 x ∈ [b + 1 .. top]
    for x in [b + 1 : top + 1] do
      res := res.push (ps.push x)
    -- 插入新秩 g ∈ [b + 1 .. top + 1]
    for g in [b + 1 : top + 2] do
      let shifted := ps.map fun v => if g ≤ v then v + 1 else v
      res := res.push (shifted.push g)
  else
    -- 复用已有秩 x ∈ [0 .. b - 1]
    for x in [0 : b] do
      res := res.push (ps.push x)
    -- 插入新秩 g ∈ [0 .. b]
    for g in [0 : b + 1] do
      let shifted := ps.map fun v => if g ≤ v then v + 1 else v
      res := res.push (shifted.push g)
  return res

/-- 10 段精确前件过滤证伪（分片并行）：枚举 8 段全量序型，筛选首块前枢已完成第三类离开（`k ≤ 6`）
且在 `atCut ≤ 8` 上已满足 `TrendFormingProspect` 或至第 8 段尚未回核（`TrendFormingNoNewHigh ... 8 = true`，
覆盖 `atCut = 9, 10` 才首次创新高的全部情形）的前缀，再精确枚举其全部 2 步序型延长至 10 段。
这是 10 段折线上「首块前枢满足 `TrendFormingProspect` 且 10 段内成首个后枢」的无损必要过滤。 -/
def falsifyLen10FilteredShard (shardIdx shardCount : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let ref ← IO.mkRef ({} : FalsifySummary)
  let prefTotal ← IO.mkRef 0
  let prefKept ← IO.mkRef 0
  visitZigzag 8 fun key8 _ => do
    if key8[0]! % shardCount == shardIdx then
      prefTotal.modify (· + 1)
      let xs8 := prices key8.toList
      let mut keep := false
      match firstSeedFrom xs8 0 with
      | some seed =>
        let er := extRun xs8 seed
        if er ≥ 4 && seed + er < 8 then
          match Center.window? xs8 seed (seed + er) with
          | some z =>
            for d in [Dir.up, Dir.down] do
              match z.departureIndex? d xs8 with
              | some k =>
                if k ≤ 6 then
                  if trendFormingNoNewHigh xs8 z d 8 then
                    keep := true
                  else
                    for atCut in [k + 3 : 9] do
                      if TrendFormingProspect xs8 [z] d atCut then
                        keep := true
                        break
              | none => pure ()
          | none => pure ()
      | none => pure ()
      if keep then
        prefKept.modify (· + 1)
        for key9 in nextOrderTypes key8 do
          for key10 in nextOrderTypes key9 do
            let xs10 := prices key10.toList
            ref.modify fun st => checkSequence st key10 xs10
  let st ← ref.get
  let t1 ← IO.monoMsNow
  IO.println s!"{formatFalsify s!"len10_from8 {shardIdx}/{shardCount}" st (t1 - t0)} pref8Total={← prefTotal.get} pref8Kept={← prefKept.get}"
  if st.firstNonZDipStillSep.isSome then
    IO.println s!"  wit nonZDipStillSep len=10: {repr st.firstNonZDipStillSep}"
  (← IO.getStdout).flush

/-- 有界均匀随机折线生成器（与 `TowerRewrite` 对齐）。 -/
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

/-- 12 到 17 段随机样本证伪（每长度 `samples` 条，偶游走奇有界混合）。 -/
def falsifyRandom (lens : List Nat) (samples : Nat) (seed0 : UInt64) : IO Unit := do
  let mut st := seed0
  for n in lens do
    let t0 ← IO.monoMsNow
    let mut fs : FalsifySummary := {}
    for idx in [0 : samples] do
      let (ps, st') :=
        if idx % 2 == 0 then genRandomZigzag n st else genBoundedZigzag n st
      st := st'
      let xs := prices ps.toList
      fs := checkSequence fs ps xs
    let t1 ← IO.monoMsNow
    IO.println (formatFalsify s!"random len={n} samples={samples} seed={seed0}" fs (t1 - t0))
    (← IO.getStdout).flush

/-! ## (d) 序型空间延长结局读数 -/

/-- 稠密序型均匀随机单步延长（直接在全部合法单步序型延长中等概率抽取）。 -/
def stepRandomOrderType (ps : Array Nat) (st0 : UInt64) : Array Nat × UInt64 := Id.run do
  let sz := ps.size
  if sz < 2 then return (ps, st0)
  let a := ps[sz - 2]!
  let b := ps[sz - 1]!
  let nextUp := !(a < b)
  let top := ps.foldl max 0
  let st := nextRand st0
  if nextUp then
    let reuseCnt := top - b
    let freshCnt := top + 1 - b
    let total := reuseCnt + freshCnt
    let choice := (st % total.toUInt64).toNat
    if choice < reuseCnt then
      return (ps.push (b + 1 + choice), st)
    else
      let g := b + 1 + (choice - reuseCnt)
      let shifted := ps.map fun v => if g ≤ v then v + 1 else v
      return (shifted.push g, st)
  else
    let reuseCnt := b
    let freshCnt := b + 1
    let total := reuseCnt + freshCnt
    let choice := (st % total.toUInt64).toNat
    if choice < reuseCnt then
      return (ps.push choice, st)
    else
      let g := choice - reuseCnt
      let shifted := ps.map fun v => if g ≤ v then v + 1 else v
      return (shifted.push g, st)

/-- 单步合法序型延长的精确个数（与 `(nextOrderTypes ps).size` 恒等）。 -/
def countNextOrderTypes (ps : Array Nat) : Nat := Id.run do
  let sz := ps.size
  if sz < 2 then return 0
  let a := ps[sz - 2]!
  let b := ps[sz - 1]!
  let nextUp := !(a < b)
  let top := ps.foldl max 0
  if nextUp then return 2 * (top - b) + 1
  else return 2 * b + 1

/-- 两步合法序型延长的精确个数（O(top) 纯整数算术，与双层 `nextOrderTypes` 遍历总数恒等）。 -/
def countTwoStepOrderTypes (ps : Array Nat) : Nat := Id.run do
  let sz := ps.size
  if sz < 2 then return 0
  let a := ps[sz - 2]!
  let b := ps[sz - 1]!
  let nextUp := !(a < b)
  let top := ps.foldl max 0
  let mut total := 0
  if nextUp then
    -- 复用 x ∈ [b+1..top]：下一步向下，有 2*x + 1 种
    for x in [b + 1 : top + 1] do
      total := total + (2 * x + 1)
    -- 插入新秩 g ∈ [b+1..top+1]：下一步向下，有 2*g + 1 种
    for g in [b + 1 : top + 2] do
      total := total + (2 * g + 1)
  else
    -- 复用 x ∈ [0..b-1]：下一步向上，top 不变，有 2*(top - x) + 1 种
    for x in [0 : b] do
      total := total + (2 * (top - x) + 1)
    -- 插入新秩 g ∈ [0..b]：下一步向上，新 top' = top + 1，有 2*(top + 1 - g) + 1 种
    for g in [0 : b + 1] do
      total := total + (2 * (top + 1 - g) + 1)
  return total

/-- 给定前枢窗口 `(seed, zStop)`、方向 `d`、离开下标 `k`，返回 `(cat, frozen)`：
`cat`：0 = 趋势确立，1 = 合成更大中枢，2 = 尚未成后枢，3 = 异常其他；
`frozen = true` 当且仅当在一切前缀延长下 `cat` 恒定不变（已扩张，或已分离且后枢已脱核停延）。 -/
def classifyOutcomeFrozen (ys : List (Seg Nat)) (seed zStop : Nat) (d : Dir) (k : Nat) : Nat × Bool :=
  match Center.window? ys seed zStop with
  | none => (3, true)
  | some z =>
    match firstSeedFrom ys (k + 1) with
    | none => (2, false)
    | some n0 =>
      let m := n0 + extRun ys n0
      match Center.window? ys n0 m with
      | none => (2, false)
      | some nextMax =>
        let rp := relPos z.zZone nextMax.zZone
        if isForwardSep d rp then (0, m < ys.length)
        else if isForwardExp d rp then (1, true)
        else (3, true)

/-- (d) 读数计数器：按延长步数 `e = 1..10` 分别统计 4 类结局（0 确立、1 扩张、2 未成、3 异常）。 -/
structure OutcomeCounts where
  baseSeqs : Nat := 0
  hits : Nat := 0
  hitsEvenZ : Nat := 0
  hitsOddZ : Nat := 0
  -- 精确全量延长（e = 1, e = 2）：各 4 槽
  exact1 : Array Nat := #[0, 0, 0, 0]
  exact2 : Array Nat := #[0, 0, 0, 0]
  -- 随机序型延长（e = 1..10，下标 0..9 对应 e = 1..10）：每步 4 槽
  randByStep : Array (Array Nat) := Array.replicate 10 #[0, 0, 0, 0]
  randEvenByStep : Array (Array Nat) := Array.replicate 10 #[0, 0, 0, 0]
  randOddByStep : Array (Array Nat) := Array.replicate 10 #[0, 0, 0, 0]

def addOutcomeN (arr : Array Nat) (cat delta : Nat) : Array Nat :=
  arr.modify cat (· + delta)

/-- 对单条命中前缀 `basePs`（已压缩稠密序型）执行：1-2 步精确全量延长 + `trials` 条 10 步均匀序型随机延长
（利用已证冻结性做等价加速：结果与逐点展开完全一致）。 -/
def recordExtensions (oc0 : OutcomeCounts) (basePs : Array Nat) (seed zStop : Nat)
    (d : Dir) (k : Nat) (isEvenZ : Bool) (trials : Nat) (st0 : UInt64) : OutcomeCounts × UInt64 := Id.run do
  let mut oc := { oc0 with
    hits := oc0.hits + 1
    hitsEvenZ := oc0.hitsEvenZ + (if isEvenZ then 1 else 0)
    hitsOddZ := oc0.hitsOddZ + (if isEvenZ then 0 else 1) }
  let (c0, f0) := classifyOutcomeFrozen (prices basePs.toList) seed zStop d k
  if f0 then
    let n1 := countNextOrderTypes basePs
    let n2 := countTwoStepOrderTypes basePs
    oc := { oc with
      exact1 := addOutcomeN oc.exact1 c0 n1
      exact2 := addOutcomeN oc.exact2 c0 n2 }
    for step in [0 : 10] do
      oc := { oc with
        randByStep := oc.randByStep.modify step (addOutcomeN · c0 trials)
        randEvenByStep := if isEvenZ then oc.randEvenByStep.modify step (addOutcomeN · c0 trials) else oc.randEvenByStep
        randOddByStep := if !isEvenZ then oc.randOddByStep.modify step (addOutcomeN · c0 trials) else oc.randOddByStep }
    return (oc, st0)
  -- 1 步和 2 步精确全量序型延长
  let exts1 := nextOrderTypes basePs
  for p1 in exts1 do
    let (c1, f1) := classifyOutcomeFrozen (prices p1.toList) seed zStop d k
    oc := { oc with exact1 := addOutcomeN oc.exact1 c1 1 }
    if f1 then
      oc := { oc with exact2 := addOutcomeN oc.exact2 c1 (countNextOrderTypes p1) }
    else
      let exts2 := nextOrderTypes p1
      for p2 in exts2 do
        let (c2, _) := classifyOutcomeFrozen (prices p2.toList) seed zStop d k
        oc := { oc with exact2 := addOutcomeN oc.exact2 c2 1 }
  -- `trials` 条 10 步均匀序型随机延长
  let mut st := st0
  for _ in [0 : trials] do
    let mut cur := basePs
    for step in [0 : 10] do
      let (nxt, st') := stepRandomOrderType cur st
      st := st'
      cur := nxt
      let (cat, frozen) := classifyOutcomeFrozen (prices cur.toList) seed zStop d k
      if frozen then
        for s2 in [step : 10] do
          oc := { oc with
            randByStep := oc.randByStep.modify s2 (addOutcomeN · cat 1)
            randEvenByStep := if isEvenZ then oc.randEvenByStep.modify s2 (addOutcomeN · cat 1) else oc.randEvenByStep
            randOddByStep := if !isEvenZ then oc.randOddByStep.modify s2 (addOutcomeN · cat 1) else oc.randOddByStep }
        break
      else
        oc := { oc with
          randByStep := oc.randByStep.modify step (addOutcomeN · cat 1)
          randEvenByStep := if isEvenZ then oc.randEvenByStep.modify step (addOutcomeN · cat 1) else oc.randEvenByStep
          randOddByStep := if !isEvenZ then oc.randOddByStep.modify step (addOutcomeN · cat 1) else oc.randOddByStep }
  return (oc, st)

/-- 在一段列 `xs` 上找首枢 `z`（`firstSeedFrom xs 0` 最大窗口），
返回 `(seed, zStop, d, k, firstAtCut, endValid, isEvenZ)`（若存在满足 `TrendFormingProspect` 或去新高版的前瞻）。 -/
def findFirstCenterProspect (xs : List (Seg Nat)) (requireNewHigh : Bool) :
    Option (Nat × Nat × Dir × Nat × Nat × Bool × Bool) := Id.run do
  let n := xs.length
  match firstSeedFrom xs 0 with
  | none => return none
  | some seed =>
    let er := extRun xs seed
    if er < 4 then return none
    let j := seed + er
    match Center.window? xs seed j with
    | none => return none
    | some z =>
      let isEvenZ := ((j - seed) % 2 == 0)
      for d in [Dir.up, Dir.down] do
        match z.departureIndex? d xs with
        | none => pure ()
        | some k =>
          let checkAt (cut : Nat) : Bool :=
            if requireNewHigh then TrendFormingProspect xs [z] d cut
            else trendFormingNoNewHigh xs z d cut && (k + 2 < cut)
          let mut firstCut : Option Nat := none
          for cut in [k + 3 : n + 1] do
            if checkAt cut then
              firstCut := some cut
              break
          match firstCut with
          | none => pure ()
          | some fc =>
            return some (seed, j, d, k, fc, checkAt n, isEvenZ)
      return none

def formatCounts (tag : String) (oc : OutcomeCounts) (ms : Nat) : String := Id.run do
  let mut sumAll : Array Nat := #[0, 0, 0, 0]
  let mut sumEven : Array Nat := #[0, 0, 0, 0]
  let mut sumOdd : Array Nat := #[0, 0, 0, 0]
  for s in [0 : 10] do
    for c in [0 : 4] do
      sumAll := sumAll.modify c (· + oc.randByStep[s]![c]!)
      sumEven := sumEven.modify c (· + oc.randEvenByStep[s]![c]!)
      sumOdd := sumOdd.modify c (· + oc.randOddByStep[s]![c]!)
  return s!"{tag} baseSeqs={oc.baseSeqs} hits={oc.hits} evenZ={oc.hitsEvenZ} oddZ={oc.hitsOddZ} exact1={oc.exact1} exact2={oc.exact2} randSum1to10={sumAll} randEven1to10={sumEven} randOdd1to10={sumOdd} randByStep={oc.randByStep} ms={ms}"

/-- (d) 8、9 段全量分片读数（同时产出：口径 A = 末端 `atCut = n` 仍为真；口径 B = 首次触发 `firstCut` 处延拓；
以及去掉新高子句的对照）。 -/
def censusExactShard (n shardIdx shardCount trials : Nat) (seed0 : UInt64) : IO Unit := do
  let t0 ← IO.monoMsNow
  let st := seed0 + shardIdx.toUInt64 * 1000003
  let refEnd ← IO.mkRef ({} : OutcomeCounts)
  let refFirst ← IO.mkRef ({} : OutcomeCounts)
  let refEndNoNH ← IO.mkRef ({} : OutcomeCounts)
  let refSt ← IO.mkRef st
  visitZigzag n fun key _ => do
    if key[0]! % shardCount == shardIdx then
      let xs := prices key.toList
      refEnd.modify fun o => { o with baseSeqs := o.baseSeqs + 1 }
      refFirst.modify fun o => { o with baseSeqs := o.baseSeqs + 1 }
      refEndNoNH.modify fun o => { o with baseSeqs := o.baseSeqs + 1 }
      match findFirstCenterProspect xs true with
      | none => pure ()
      | some (seed, j, d, k, fc, endOk, isEvenZ) =>
        let curSt ← refSt.get
        let prefPs := compressRanks (key.extract 0 (fc + 1))
        let (oF', st1) := recordExtensions (← refFirst.get) prefPs seed j d k isEvenZ trials curSt
        refFirst.set oF'
        if endOk then
          let (oE', st2) := recordExtensions (← refEnd.get) key seed j d k isEvenZ trials st1
          refEnd.set oE'
          refSt.set st2
        else
          refSt.set st1
      match findFirstCenterProspect xs false with
      | none => pure ()
      | some (seed, j, d, k, _, endOk, isEvenZ) =>
        if endOk then
          let curSt ← refSt.get
          let (oN', st2) := recordExtensions (← refEndNoNH.get) key seed j d k isEvenZ trials curSt
          refEndNoNH.set oN'
          refSt.set st2
  let t1 ← IO.monoMsNow
  IO.println (formatCounts s!"census_end len={n} {shardIdx}/{shardCount} trials={trials} seed={seed0}" (← refEnd.get) (t1 - t0))
  IO.println (formatCounts s!"census_first len={n} {shardIdx}/{shardCount} trials={trials} seed={seed0}" (← refFirst.get) (t1 - t0))
  IO.println (formatCounts s!"census_end_noNH len={n} {shardIdx}/{shardCount} trials={trials} seed={seed0}" (← refEndNoNH.get) (t1 - t0))
  (← IO.getStdout).flush

/-- (d) 15、17 段随机样本读数（每长度抽 `samples` 条随机折线，对每条命中做近端 1-2 步全量 + 远端 `trials` 条 10 步均匀序型抽样）。 -/
def censusRandom (lens : List Nat) (samples trials : Nat) (seed0 : UInt64) : IO Unit := do
  let mut st := seed0
  for n in lens do
    let t0 ← IO.monoMsNow
    let mut ocEnd : OutcomeCounts := {}
    let mut ocFirst : OutcomeCounts := {}
    let mut ocEndNoNH : OutcomeCounts := {}
    for idx in [0 : samples] do
      let (rawPs, st1) :=
        if idx % 2 == 0 then genRandomZigzag n st else genBoundedZigzag n st
      st := st1
      let key := compressRanks rawPs
      let xs := prices key.toList
      ocEnd := { ocEnd with baseSeqs := ocEnd.baseSeqs + 1 }
      ocFirst := { ocFirst with baseSeqs := ocFirst.baseSeqs + 1 }
      ocEndNoNH := { ocEndNoNH with baseSeqs := ocEndNoNH.baseSeqs + 1 }
      match findFirstCenterProspect xs true with
      | none => pure ()
      | some (seed, j, d, k, fc, endOk, isEvenZ) =>
        let prefPs := compressRanks (key.extract 0 (fc + 1))
        let (oF', st2) := recordExtensions ocFirst prefPs seed j d k isEvenZ trials st
        ocFirst := oF'
        if endOk then
          let (oE', st3) := recordExtensions ocEnd key seed j d k isEvenZ trials st2
          ocEnd := oE'
          st := st3
        else
          st := st2
      match findFirstCenterProspect xs false with
      | none => pure ()
      | some (seed, j, d, k, _, endOk, isEvenZ) =>
        if endOk then
          let (oN', st2) := recordExtensions ocEndNoNH key seed j d k isEvenZ trials st
          ocEndNoNH := oN'
          st := st2
    let t1 ← IO.monoMsNow
    IO.println (formatCounts s!"rand_end len={n} samples={samples} trials={trials} seed={seed0}" ocEnd (t1 - t0))
    IO.println (formatCounts s!"rand_first len={n} samples={samples} trials={trials} seed={seed0}" ocFirst (t1 - t0))
    IO.println (formatCounts s!"rand_end_noNH len={n} samples={samples} trials={trials} seed={seed0}" ocEndNoNH (t1 - t0))
    (← IO.getStdout).flush

end ChanLabTools.TrendFormingCheck
