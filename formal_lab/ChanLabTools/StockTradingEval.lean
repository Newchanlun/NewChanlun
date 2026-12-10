module

public import ChanLab.Proved.Tower.LiveTail
public import ChanLab.Proved.Signal.SignalGapBound
public import ChanLabTools.SignalEval

/-!
# #2634 猜想第三批己证伪与读数工具（S1 回测有效性、S2 区间套入场、S3 高抛低吸次数）

本模块不入研究库台账，提供三条猜想在序型空间上的穷举证伪、随机抽样核对与读数统计入口：
1. S1（回测无前视、不重画与反面占比）：核对 `onlineConfirmedRow` 的前缀单调、块型不变与下单依据切点不消失；
   统计改用 `walkRow` 末切点下单时的「依据切点后来消失」占比，并记录最短反例；
2. S2（区间套入场）：核对第 1 层块尾与第 1 层三买卖点对应的底层下标上，第 0 层切点、确认版震荡买卖点、
   类三买卖点的成立情况，搜最短反例并核对可判定充分条件；
3. S3（中枢内高抛低吸次数与买点价格单调性）：统计覆盖生存期 `[z.start + 1, z.stop]` 与归属生存期
   `{cut | d.recent 0 cut = some z}` 内确认版震荡买卖点的最大出现次数与达到上界的样例，
   并证伪买点/卖点价格的单调性。
-/

@[expose] public section

namespace ChanLabTools.StockTradingEval

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower ChanLab.Tower ChanLab.Signal
open ChanLabTools.SmallModel ChanLabTools.TowerSettled ChanLabTools.TowerRewrite ChanLabTools.SignalEval

def R0 : BlockRule.{0} := carryNineRule CarryNineParams.default

/-- 现行在线取法（慢口径，直接调用研究库定义）：
取 `(walkRow R0 k xs.dropLast [] 0).dropLast` 与 `liveConfirmedRow k xs` 中较长者。 -/
def onlineConfirmedRowSlow (k : Nat) (xs : List (Seg Nat)) : List Nat :=
  let r1 := (walkRow R0 k xs.dropLast [] 0).dropLast
  let r2 := liveConfirmedRow k xs
  if r2.length > r1.length then r2 else r1

/-- 快口径计算 `settledConfirmedRow 0 xs`。 -/
def fastSettledRow (xs : List (Seg Nat)) : List Nat :=
  let fw := fastSettledWalk xs
  (fw.takeWhile (·.settledC)).map (·.stop)

/-- 快口径计算 `liveConfirmedRow 0 xs`。 -/
def fastLiveConfirmedRow (xs : List (Seg Nat)) : List Nat :=
  let base := fastSettledRow xs.dropLast
  let lastStart := base.getLastD 0
  if isLiveSafeExtra xs lastStart xs.length then base ++ [xs.length] else base

/-- 现行在线取法（快口径）。 -/
def fastOnlineConfirmedRow (xs : List (Seg Nat)) : List Nat :=
  let r1 := (fastRow xs.dropLast).dropLast
  let r2 := fastLiveConfirmedRow xs
  if r2.length > r1.length then r2 else r1

/-- 块 `(i, c)` 是否为「向下脱核离开后的普通块尾」。 -/
def isDownBreakBlock (xs : List (Seg Nat)) (i c : Nat) : Bool :=
  match firstSeedFrom xs i with
  | none => false
  | some seed =>
    carryClass CarryNineParams.default xs [] i c == some 0 &&
    match Center.window? xs seed c, xs[c]? with
    | some z, some leave => decide (z.leavesDown leave)
    | _, _ => false

/-- 块 `(i, c)` 的首枢最大连续延伸窗口是否已在 `xs` 中确立第三类离开（任一方向）。 -/
def isThirdDepBlock (xs : List (Seg Nat)) (i c : Nat) : Bool :=
  match firstSeedFrom xs i with
  | none => false
  | some seed =>
    let stop := min c (seed + extRun xs seed)
    match Center.window? xs seed stop with
    | some z => z.destroyed xs
    | none => false

/-- 块 `(i, c)` 是否满足 S1 的下单条件（向下离开后的块尾，或第三类离开确立）。 -/
def isS1OrderTrigger (xs : List (Seg Nat)) (i c : Nat) : Bool :=
  isDownBreakBlock xs i c || isThirdDepBlock xs i c

/-- 取 `row` 中每个切点对应的 `(块首, 块尾)` 对列表。 -/
def rowBlocks (row : List Nat) : List (Nat × Nat) :=
  (0 :: row).zip row

/-! ## S1 证伪与读数统计 -/

structure S1Stats where
  seqs : Nat := 0
  slowMismatch : Nat := 0
  monoFail : Nat := 0
  prefixFail : Nat := 0
  classFail : Nat := 0
  triggerPersistFail : Nat := 0
  onlineOrders : Nat := 0
  onlinePhantom : Nat := 0
  naiveAllOrders : Nat := 0
  naiveAllPhantom : Nat := 0
  naiveTrigOrders : Nat := 0
  naiveTrigPhantom : Nat := 0
  naiveDownOrders : Nat := 0
  naiveDownPhantom : Nat := 0
  naiveThirdOrders : Nat := 0
  naiveThirdPhantom : Nat := 0
  seqsWithNaiveTrig : Nat := 0
  seqsWithNaiveTrigPhantom : Nat := 0
  seqsWithNaiveAllPhantom : Nat := 0
  firstNaiveTrigWit : Option (Array Nat × Nat × Nat × Nat) := none
  firstNaiveDownWit : Option (Array Nat × Nat × Nat × Nat) := none
  firstNaiveThirdWit : Option (Array Nat × Nat × Nat × Nat) := none
  firstNaiveAllWit : Option (Array Nat × Nat × Nat × Nat) := none

def checkS1Seq (st0 : S1Stats) (key : Array Nat) (xs : List (Seg Nat)) (checkSlow : Bool) :
    S1Stats := Id.run do
  let mut s := { st0 with seqs := st0.seqs + 1 }
  let n := xs.length
  let finalWalk := fastSettledWalk xs
  let finalRow := finalWalk.map (·.stop)
  if checkSlow then
    let slowFinal := walkRow R0 0 xs [] 0
    if finalRow != slowFinal then
      s := { s with slowMismatch := s.slowMismatch + 1 }
  let mut prevWalk : List StepInfo := []
  let mut prevOnline : List Nat := []
  let mut prevNaiveLast : Option (Nat × Nat) := none
  let mut seqHasTrig := false
  let mut seqHasTrigPh := false
  let mut seqHasAllPh := false
  for t in [1 : n + 1] do
    let pref := if t == n then xs else xs.take t
    let curWalk := if t == n then finalWalk else fastSettledWalk pref
    let r1 := (prevWalk.map (·.stop)).dropLast
    let base := (prevWalk.takeWhile (·.settledC)).map (·.stop)
    let r2 := if isLiveSafeExtra pref (base.getLastD 0) t then base ++ [t] else base
    let onl := if r2.length > r1.length then r2 else r1
    if checkSlow then
      if onl != onlineConfirmedRowSlow 0 pref then
        s := { s with slowMismatch := s.slowMismatch + 1 }
    if !prevOnline.isPrefixOf onl then
      s := { s with monoFail := s.monoFail + 1 }
    if !onl.isPrefixOf finalRow then
      s := { s with prefixFail := s.prefixFail + 1 }
    let onlBlocks := rowBlocks onl
    let newBlocks := onlBlocks.drop prevOnline.length
    for (i, c) in newBlocks do
      let clsPref := carryClass CarryNineParams.default pref [] i c
      let clsFull := carryClass CarryNineParams.default xs [] i c
      if clsPref != clsFull then
        s := { s with classFail := s.classFail + 1 }
      if isS1OrderTrigger pref i c then
        s := { s with onlineOrders := s.onlineOrders + 1 }
        if !finalRow.contains c then
          s := { s with onlinePhantom := s.onlinePhantom + 1 }
        if !isS1OrderTrigger xs i c then
          s := { s with triggerPersistFail := s.triggerPersistFail + 1 }
    prevOnline := onl
    prevWalk := curWalk
    -- 反面：改用 walkRow 末切点下单
    let rPref := curWalk.map (·.stop)
    let rBlocks := rowBlocks rPref
    match rBlocks.getLast? with
    | none => pure ()
    | some (i, c) =>
      if prevNaiveLast != some (i, c) then
        prevNaiveLast := some (i, c)
        let disappeared := !finalRow.contains c
        s := { s with naiveAllOrders := s.naiveAllOrders + 1 }
        if disappeared then
          s := { s with naiveAllPhantom := s.naiveAllPhantom + 1 }
          seqHasAllPh := true
          if s.firstNaiveAllWit.isNone then
            s := { s with firstNaiveAllWit := some (key, t, i, c) }
        let isDn := isDownBreakBlock pref i c
        let isTh := isThirdDepBlock pref i c
        if isDn then
          s := { s with naiveDownOrders := s.naiveDownOrders + 1 }
          if disappeared then
            s := { s with naiveDownPhantom := s.naiveDownPhantom + 1 }
            if s.firstNaiveDownWit.isNone then
              s := { s with firstNaiveDownWit := some (key, t, i, c) }
        if isTh then
          s := { s with naiveThirdOrders := s.naiveThirdOrders + 1 }
          if disappeared then
            s := { s with naiveThirdPhantom := s.naiveThirdPhantom + 1 }
            if s.firstNaiveThirdWit.isNone then
              s := { s with firstNaiveThirdWit := some (key, t, i, c) }
        if isDn || isTh then
          seqHasTrig := true
          s := { s with naiveTrigOrders := s.naiveTrigOrders + 1 }
          if disappeared then
            seqHasTrigPh := true
            s := { s with naiveTrigPhantom := s.naiveTrigPhantom + 1 }
            if s.firstNaiveTrigWit.isNone then
              s := { s with firstNaiveTrigWit := some (key, t, i, c) }
  if seqHasTrig then s := { s with seqsWithNaiveTrig := s.seqsWithNaiveTrig + 1 }
  if seqHasTrigPh then s := { s with seqsWithNaiveTrigPhantom := s.seqsWithNaiveTrigPhantom + 1 }
  if seqHasAllPh then s := { s with seqsWithNaiveAllPhantom := s.seqsWithNaiveAllPhantom + 1 }
  return s

def formatS1 (tag : String) (s : S1Stats) (ms : Nat) : String :=
  s!"{tag} seqs={s.seqs} slowMis={s.slowMismatch} monoFail={s.monoFail} preFail={s.prefixFail} clsFail={s.classFail} trigPersFail={s.triggerPersistFail} " ++
  s!"onlOrd={s.onlineOrders} onlPh={s.onlinePhantom} " ++
  s!"naiveAll={s.naiveAllPhantom}/{s.naiveAllOrders} naiveTrig={s.naiveTrigPhantom}/{s.naiveTrigOrders} " ++
  s!"naiveDn={s.naiveDownPhantom}/{s.naiveDownOrders} naiveTh={s.naiveThirdPhantom}/{s.naiveThirdOrders} " ++
  s!"seqTrigPh={s.seqsWithNaiveTrigPhantom}/{s.seqsWithNaiveTrig} seqAllPh={s.seqsWithNaiveAllPhantom}/{s.seqs} " ++
  s!"witTrig={repr s.firstNaiveTrigWit} witDn={repr s.firstNaiveDownWit} ms={ms}"

def scanS1Exact (lo hi slowLimit : Nat) : IO Unit := do
  for n in [lo : hi + 1] do
    let t0 ← IO.monoMsNow
    let ref ← IO.mkRef ({} : S1Stats)
    visitZigzag n fun key _ => do
      let xs := Chan.Proofs.CanonicalTower.prices key.toList
      ref.modify fun st => checkS1Seq st key xs (n ≤ slowLimit)
    let st ← ref.get
    let t1 ← IO.monoMsNow
    IO.println (formatS1 s!"S1Exact len={n}" st (t1 - t0))
    (← IO.getStdout).flush

def scanS1Shard (n shardIdx shardCount : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let ref ← IO.mkRef ({} : S1Stats)
  visitZigzag n fun key _ => do
    if key[0]! % shardCount == shardIdx then
      let xs := Chan.Proofs.CanonicalTower.prices key.toList
      ref.modify fun st => checkS1Seq st key xs false
  let st ← ref.get
  let t1 ← IO.monoMsNow
  IO.println (formatS1 s!"S1Shard len={n} {shardIdx}/{shardCount}" st (t1 - t0))
  (← IO.getStdout).flush

def scanS1Random (lens : List Nat) (samples : Nat) (seed0 : UInt64) : IO Unit := do
  let mut st := seed0
  for n in lens do
    let t0 ← IO.monoMsNow
    let mut acc : S1Stats := {}
    for idx in [0 : samples] do
      let (ps, st') := if idx % 2 == 0 then genRandomZigzag n st else genBoundedZigzag n st
      st := st'
      let xs := Chan.Proofs.CanonicalTower.prices ps.toList
      acc := checkS1Seq acc ps xs (idx < 50)
    let t1 ← IO.monoMsNow
    IO.println (formatS1 s!"S1Rand len={n} samples={samples} seed={seed0}" acc (t1 - t0))
    (← IO.getStdout).flush

/-! ## S2 区间套入场证伪与充分条件核对 -/

/-- 第 0 层给定切点 `c` 处是否存在交易信号（类三买卖点或确认版震荡买卖点）。 -/
def hasL0SignalAt (d0 : Decomposition Nat) (c : Nat) : Bool :=
  isPseudoThirdBuy d0 c || isPseudoThirdSell d0 c ||
  isConfirmedOscillationBuy d0 c || isConfirmedOscillationSell d0 c

/-- 第 0 层给定切点 `c` 处是否存在确认版震荡买卖点。 -/
def hasL0OscAt (d0 : Decomposition Nat) (c : Nat) : Bool :=
  isConfirmedOscillationBuy d0 c || isConfirmedOscillationSell d0 c

/-- 第 0 层给定切点 `c` 处是否存在类三买卖点。 -/
def hasL0PseudoThirdAt (d0 : Decomposition Nat) (c : Nat) : Bool :=
  isPseudoThirdBuy d0 c || isPseudoThirdSell d0 c

structure S2Stats where
  seqs : Nat := 0
  hasL1Row : Nat := 0
  l1BlocksTotal : Nat := 0
  l1BlockNotL0Cut : Nat := 0
  l1BlockHasL0Sig : Nat := 0
  l1BlockNoL0Sig : Nat := 0
  l1BlockOrdTotal : Nat := 0
  l1BlockOrdNoL0Osc : Nat := 0
  l1BlockOrdGe4Total : Nat := 0
  l1BlockOrdGe4NoP3Next : Nat := 0
  l1ThirdTotal : Nat := 0
  l1ThirdNotL0Cut : Nat := 0
  l1ThirdHasL0Sig : Nat := 0
  l1ThirdNoL0Sig : Nat := 0
  l1ThirdOrdTotal : Nat := 0
  l1ThirdOrdNoL0Osc : Nat := 0
  l1ThirdOrdGe4Total : Nat := 0
  l1ThirdOrdGe4NoP3Next : Nat := 0
  firstBlockNoSigWit : Option (Array Nat × Nat × Nat) := none
  firstThirdNoSigWit : Option (Array Nat × Nat × Nat) := none
  firstOrdNoOscWit : Option (Array Nat × Nat × Nat) := none
  firstOrdGe4NoP3Wit : Option (Array Nat × Nat × Nat) := none

/-- 检查单条折线的 S2（支持直接从 `fastRow` 构建 0/1 层并可选与主线 `decompAtDepth1?` 对拍）。 -/
def checkS2Seq (st0 : S2Stats) (key : Array Nat) (z : Zigzag Nat) (dir : CoarseDirPolicy) :
    S2Stats := Id.run do
  let mut s := { st0 with seqs := st0.seqs + 1 }
  let xs := z.toAltSeq.items
  let row0 := fastRow xs
  if row0.isEmpty then return s
  let raw0 := 0 :: row0
  let some d0 := fastDecomp0R .maxExt 0 xs | return s
  let s0 := Stage.bottom z.toAltSeq
  let some (_, stage1) := s0.ascend dir raw0 | return s
  let row1 := walkRow R0 1 stage1.items [] 0
  if !row1.isEmpty then
    s := { s with hasL1Row := s.hasL1Row + 1 }
  let l0Blocks := rowBlocks row0
  -- 检查第 1 层块尾
  for u in row1 do
    let c := raw0[u]?.getD 0
    s := { s with l1BlocksTotal := s.l1BlocksTotal + 1 }
    if !row0.contains c then
      s := { s with l1BlockNotL0Cut := s.l1BlockNotL0Cut + 1 }
    if hasL0SignalAt d0 c then
      s := { s with l1BlockHasL0Sig := s.l1BlockHasL0Sig + 1 }
    else
      s := { s with l1BlockNoL0Sig := s.l1BlockNoL0Sig + 1 }
      if s.firstBlockNoSigWit.isNone then
        s := { s with firstBlockNoSigWit := some (key, u, c) }
    match l0Blocks[u - 1]? with
    | some (prev, cur) =>
      if cur == c && carryClass CarryNineParams.default xs [] prev c == some 0 then
        s := { s with l1BlockOrdTotal := s.l1BlockOrdTotal + 1 }
        if !hasL0OscAt d0 c then
          s := { s with l1BlockOrdNoL0Osc := s.l1BlockOrdNoL0Osc + 1 }
          if s.firstOrdNoOscWit.isNone then
            s := { s with firstOrdNoOscWit := some (key, u, c) }
        match firstSeedFrom xs prev with
        | some seed =>
          if seed + 4 ≤ c then
            s := { s with l1BlockOrdGe4Total := s.l1BlockOrdGe4Total + 1 }
            if !hasL0PseudoThirdAt d0 (c + 1) then
              s := { s with l1BlockOrdGe4NoP3Next := s.l1BlockOrdGe4NoP3Next + 1 }
              if s.firstOrdGe4NoP3Wit.isNone then
                s := { s with firstOrdGe4NoP3Wit := some (key, u, c) }
        | none => pure ()
    | none => pure ()
  -- 检查第 1 层第三类离开（通过主线 `decompAtDepth1?` 或直接 `certifyStage`）
  if stage1.items.length ≥ 4 then
    match decompAtDepth1? .maxExt R0 dir 0 z.toAltSeq with
    | none => pure ()
    | some d1 =>
      for cut1 in [1 : d1.steps.length + 1] do
        if isThirdBuy d1 cut1 || isThirdSell d1 cut1 then
          let c := raw0[cut1]?.getD 0
          s := { s with l1ThirdTotal := s.l1ThirdTotal + 1 }
          if !row0.contains c then
            s := { s with l1ThirdNotL0Cut := s.l1ThirdNotL0Cut + 1 }
          if hasL0SignalAt d0 c then
            s := { s with l1ThirdHasL0Sig := s.l1ThirdHasL0Sig + 1 }
          else
            s := { s with l1ThirdNoL0Sig := s.l1ThirdNoL0Sig + 1 }
            if s.firstThirdNoSigWit.isNone then
              s := { s with firstThirdNoSigWit := some (key, cut1, c) }
          match l0Blocks[cut1 - 1]? with
          | some (prev, cur) =>
            if cur == c && carryClass CarryNineParams.default xs [] prev c == some 0 then
              s := { s with l1ThirdOrdTotal := s.l1ThirdOrdTotal + 1 }
              if !hasL0OscAt d0 c then
                s := { s with l1ThirdOrdNoL0Osc := s.l1ThirdOrdNoL0Osc + 1 }
              match firstSeedFrom xs prev with
              | some seed =>
                if seed + 4 ≤ c then
                  s := { s with l1ThirdOrdGe4Total := s.l1ThirdOrdGe4Total + 1 }
                  if !hasL0PseudoThirdAt d0 (c + 1) then
                    s := { s with l1ThirdOrdGe4NoP3Next := s.l1ThirdOrdGe4NoP3Next + 1 }
              | none => pure ()
          | none => pure ()
  return s

def formatS2 (tag : String) (s : S2Stats) (ms : Nat) : String :=
  s!"{tag} seqs={s.seqs} hasL1={s.hasL1Row} " ++
  s!"blk={s.l1BlocksTotal}(notCut={s.l1BlockNotL0Cut},hasSig={s.l1BlockHasL0Sig},noSig={s.l1BlockNoL0Sig},ord={s.l1BlockOrdTotal}/noOsc={s.l1BlockOrdNoL0Osc},ordGe4={s.l1BlockOrdGe4Total}/noP3N={s.l1BlockOrdGe4NoP3Next}) " ++
  s!"th3={s.l1ThirdTotal}(notCut={s.l1ThirdNotL0Cut},hasSig={s.l1ThirdHasL0Sig},noSig={s.l1ThirdNoL0Sig},ord={s.l1ThirdOrdTotal}/noOsc={s.l1ThirdOrdNoL0Osc},ordGe4={s.l1ThirdOrdGe4Total}/noP3N={s.l1ThirdOrdGe4NoP3Next}) " ++
  s!"witBlk={repr s.firstBlockNoSigWit} witTh3={repr s.firstThirdNoSigWit} ms={ms}"

def scanS2Exact (lo hi : Nat) : IO Unit := do
  for n in [lo : hi + 1] do
    let t0 ← IO.monoMsNow
    let ref ← IO.mkRef ({} : S2Stats)
    visitZigzag n fun key _ => do
      let some z := zigzag? key.toList | return
      ref.modify fun st => checkS2Seq st key z .firstSegment
    let st ← ref.get
    let t1 ← IO.monoMsNow
    IO.println (formatS2 s!"S2Exact len={n}" st (t1 - t0))
    (← IO.getStdout).flush

def scanS2Random (lens : List Nat) (samples : Nat) (seed0 : UInt64) : IO Unit := do
  let mut st := seed0
  for n in lens do
    let t0 ← IO.monoMsNow
    let mut acc : S2Stats := {}
    for idx in [0 : samples] do
      let (ps, st') := if idx % 2 == 0 then genRandomZigzag n st else genBoundedZigzag n st
      st := st'
      let some z := zigzag? ps.toList | continue
      acc := checkS2Seq acc ps z .firstSegment
    let t1 ← IO.monoMsNow
    IO.println (formatS2 s!"S2Rand len={n} samples={samples} seed={seed0}" acc (t1 - t0))
    (← IO.getStdout).flush

/-! ## S3 中枢内高抛低吸次数与价格单调性证伪 -/

structure S3Stats where
  seqs : Nat := 0
  centers : Nat := 0
  maxBuyCov : Nat := 0
  maxSellCov : Nat := 0
  maxTotCov : Nat := 0
  maxBuyAttr : Nat := 0
  maxSellAttr : Nat := 0
  maxTotAttr : Nat := 0
  buyNonDecFail : Nat := 0
  buyNonIncFail : Nat := 0
  sellNonDecFail : Nat := 0
  sellNonIncFail : Nat := 0
  witMaxBuyCov : Option (Array Nat × Nat × Nat) := none
  witMaxSellCov : Option (Array Nat × Nat × Nat) := none
  witMaxBuyAttr : Option (Array Nat × Nat × Nat) := none
  witMaxSellAttr : Option (Array Nat × Nat × Nat) := none
  witBuyNonDecFail : Option (Array Nat × List Nat) := none
  witBuyNonIncFail : Option (Array Nat × List Nat) := none

def checkS3Seq (st0 : S3Stats) (key : Array Nat) (xs : List (Seg Nat)) : S3Stats := Id.run do
  let mut s := { st0 with seqs := st0.seqs + 1 }
  let some d0 := fastDecomp0R .maxExt 0 xs | return s
  let n := xs.length
  let cs := d0.ledger.centers
  if cs.isEmpty then return s
  -- 预计算每个 cut 的 recent、cOB、cOS
  let mut recOf : Array (Option (Center Nat)) := Array.mkEmpty (n + 1)
  let mut isBuy : Array Bool := Array.mkEmpty (n + 1)
  let mut isSell : Array Bool := Array.mkEmpty (n + 1)
  for cut in [0 : n + 1] do
    recOf := recOf.push (d0.recent 0 cut)
    isBuy := isBuy.push (isConfirmedOscillationBuy d0 cut)
    isSell := isSell.push (isConfirmedOscillationSell d0 cut)
  for z in cs do
    s := { s with centers := s.centers + 1 }
    let mut bCov := 0
    let mut sCov := 0
    let mut buyPricesCov : List Nat := []
    let mut sellPricesCov : List Nat := []
    for cut in [z.start + 3 : z.stop + 1] do
      if cut ≤ n then
        if isBuy[cut]! then
          bCov := bCov + 1
          let p := (d0.prices? (cut - 1)).map Prod.snd |>.getD 0
          buyPricesCov := buyPricesCov ++ [p]
        if isSell[cut]! then
          sCov := sCov + 1
          let p := (d0.prices? (cut - 1)).map Prod.snd |>.getD 0
          sellPricesCov := sellPricesCov ++ [p]
    let mut bAttr := 0
    let mut sAttr := 0
    for cut in [z.start + 3 : n + 1] do
      if recOf[cut]! == some z then
        if isBuy[cut]! then bAttr := bAttr + 1
        if isSell[cut]! then sAttr := sAttr + 1
    if bCov > s.maxBuyCov then
      s := { s with maxBuyCov := bCov, witMaxBuyCov := some (key, z.start, z.stop) }
    if sCov > s.maxSellCov then
      s := { s with maxSellCov := sCov, witMaxSellCov := some (key, z.start, z.stop) }
    if bCov + sCov > s.maxTotCov then
      s := { s with maxTotCov := bCov + sCov }
    if bAttr > s.maxBuyAttr then
      s := { s with maxBuyAttr := bAttr, witMaxBuyAttr := some (key, z.start, z.stop) }
    if sAttr > s.maxSellAttr then
      s := { s with maxSellAttr := sAttr, witMaxSellAttr := some (key, z.start, z.stop) }
    if bAttr + sAttr > s.maxTotAttr then
      s := { s with maxTotAttr := bAttr + sAttr }
    -- 检查价格单调性（覆盖生存期内）
    let mut decFail := false
    let mut incFail := false
    for (p1, p2) in buyPricesCov.zip buyPricesCov.tail do
      if p2 < p1 then decFail := true
      if p2 > p1 then incFail := true
    if decFail then
      s := { s with buyNonDecFail := s.buyNonDecFail + 1 }
      if s.witBuyNonDecFail.isNone then
        s := { s with witBuyNonDecFail := some (key, buyPricesCov) }
    if incFail then
      s := { s with buyNonIncFail := s.buyNonIncFail + 1 }
      if s.witBuyNonIncFail.isNone then
        s := { s with witBuyNonIncFail := some (key, buyPricesCov) }
    let mut sDecFail := false
    let mut sIncFail := false
    for (p1, p2) in sellPricesCov.zip sellPricesCov.tail do
      if p2 < p1 then sDecFail := true
      if p2 > p1 then sIncFail := true
    if sDecFail then s := { s with sellNonDecFail := s.sellNonDecFail + 1 }
    if sIncFail then s := { s with sellNonIncFail := s.sellNonIncFail + 1 }
  return s

def formatS3 (tag : String) (s : S3Stats) (ms : Nat) : String :=
  s!"{tag} seqs={s.seqs} centers={s.centers} " ++
  s!"cov(maxB={s.maxBuyCov},maxS={s.maxSellCov},maxTot={s.maxTotCov}) " ++
  s!"attr(maxB={s.maxBuyAttr},maxS={s.maxSellAttr},maxTot={s.maxTotAttr}) " ++
  s!"buyMonoFail(nonDec={s.buyNonDecFail},nonInc={s.buyNonIncFail}) " ++
  s!"sellMonoFail(nonDec={s.sellNonDecFail},nonInc={s.sellNonIncFail}) " ++
  s!"witBCov={repr s.witMaxBuyCov} witBAttr={repr s.witMaxBuyAttr} " ++
  s!"witNonDec={repr s.witBuyNonDecFail} witNonInc={repr s.witBuyNonIncFail} ms={ms}"

def scanS3Exact (lo hi : Nat) : IO Unit := do
  for n in [lo : hi + 1] do
    let t0 ← IO.monoMsNow
    let ref ← IO.mkRef ({} : S3Stats)
    visitZigzag n fun key _ => do
      let xs := Chan.Proofs.CanonicalTower.prices key.toList
      ref.modify fun st => checkS3Seq st key xs
    let st ← ref.get
    let t1 ← IO.monoMsNow
    IO.println (formatS3 s!"S3Exact len={n}" st (t1 - t0))
    (← IO.getStdout).flush

def scanS3Random (lens : List Nat) (samples : Nat) (seed0 : UInt64) : IO Unit := do
  let mut st := seed0
  for n in lens do
    let t0 ← IO.monoMsNow
    let mut acc : S3Stats := {}
    for idx in [0 : samples] do
      let (ps, st') := if idx % 2 == 0 then genRandomZigzag n st else genBoundedZigzag n st
      st := st'
      let xs := Chan.Proofs.CanonicalTower.prices ps.toList
      acc := checkS3Seq acc ps xs
    let t1 ← IO.monoMsNow
    IO.println (formatS3 s!"S3Rand len={n} samples={samples} seed={seed0}" acc (t1 - t0))
    (← IO.getStdout).flush

end ChanLabTools.StockTradingEval
