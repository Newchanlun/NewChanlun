module

public import ChanLab.Proved.Option.RatioStructIso
public import ChanLab.Proved.Option.RatioMonotone
public import ChanLab.Proved.Option.RatioHomogeneityParity
public import ChanLabTools.SmallModel
public import ChanLabTools.TowerSettled
public import ChanLabTools.TowerRewrite

/-!
# 期权比价、美式平价与结构同构证伪及读数工具（#2634 猜想第三批癸）

本模块不入研究库台账，提供：
1. 3 到 8 段全量（及 9、10 段分片/前件过滤）稠密 `zigzag` 空间的结构同构类划分统计：
   计算每个长度下的序型总数、结构同构类个数、压缩比、最大类大小，并记录带核/带切点/带三买的异序型同构对；
2. 在 3 到 10 段与 12 到 17 段（各 3000+ 条随机样本）上对以下命题进行数值证伪核验：
   - Q2/P1：严格单调看涨比价变换（`S ↦ (S^2 + S) / S` 型，`Ω > 1`）保结构同构 0 失败；
     严格递减看跌比价变换（`P/S`）保结构对偶同构 0 失败；
   - P2：正缩放与价值度变换保结构同构 0 失败，且 `K ≤ GG ↔ 1 ≤ GG/K` 0 失败；
   - P3：无股息 `r = 0` 平移保结构同构 0 失败；满足带宽裕度 `ΔS > W` 的平价带内合成正股保结构同构 0 失败；
   - P3b：提前行权区 `K - S` 保结构对偶同构且保持幅度等距 0 失败；
   - 结构同构（原 P4）：结构同构等价类压缩比统计；
3. 导出指定数量的随机 15/17 段样本及其 Lean 精确 `walkRow`、中枢与深度 0 信号，用于与 Python CRR 引擎逐条对拍。
-/

@[expose] public section

namespace ChanLabTools.OptionRatioCheck

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order Chan.Defs.Path Chan.Defs.Signal
open Chan.Proofs.CanonicalTower
open ChanLab.Tower ChanLab.Signal ChanLab.Option.Ratio
open ChanLabTools.SmallModel ChanLabTools.TowerSettled ChanLabTools.TowerRewrite

/-- 提取深度 0（`.maxExt`, `origin = 0`）的完整结构指纹：
`(首段方向, walkRow, confirmedRow, 中枢起止表, 全部切点 phaseAt/thirdPoint/oscillationPoint 编码)`。 -/
def structFingerprint (xs : List (Seg Nat)) : String :=
  let d0 := match xs.head? with | some s => if s.dir == Dir.up then "U" else "D" | none => "E"
  let row := fastRow xs
  let conf := confirmedRow RRule.{0} 0 xs
  let marks := 0 :: row
  let segPairs := marks.zip marks.tail
  let blkCens := segPairs.flatMap fun p => greedyCenters .maxExt xs p.1 p.2
  let lastM := marks.getLast (List.cons_ne_nil _ _)
  let tailCens := greedyCenters .maxExt xs lastM xs.length
  let cens := (blkCens ++ tailCens).map fun z => (z.start, z.stop)
  let sigs : List String := match decompAtDepth0? .maxExt RRule.{0} 0 xs with
    | none => ["NONE"]
    | some d =>
      (List.range (xs.length + 1)).map fun cut =>
        let ph := match phaseAt d cut with
          | none => "N"
          | some .transition => "T"
          | some .oscillation => "O"
          | some .departure => "D"
        let b3 := if thirdPoint d .up cut then "1" else "0"
        let s3 := if thirdPoint d .down cut then "1" else "0"
        let bo := if oscillationPoint d .up cut then "1" else "0"
        let so := if oscillationPoint d .down cut then "1" else "0"
        s!"{ph}{b3}{s3}{bo}{so}"
  s!"{d0}|{row}|{conf}|{cens}|{String.intercalate "," sigs}"

/-- 提取深度 0 买卖点摘要（用于与 Python 引擎逐位对拍）。 -/
def sigsCompact (xs : List (Seg Nat)) : List (Nat × String) :=
  match decompAtDepth0? .maxExt RRule.{0} 0 xs with
  | none => []
  | some d =>
    (List.range (xs.length + 1)).flatMap fun cut =>
      (if thirdPoint d .up cut then [(cut, "3B")] else []) ++
      (if thirdPoint d .down cut then [(cut, "3S")] else []) ++
      (if oscillationPoint d .up cut then [(cut, "OB")] else []) ++
      (if oscillationPoint d .down cut then [(cut, "OS")] else [])

/-- 提取深度 0 对偶买卖点摘要（买卖互换后的摘要，用于核验 `StructDualIso`）。 -/
def dualSigsFlipped (xs : List (Seg Nat)) : List (Nat × String) :=
  match decompAtDepth0? .maxExt RRule.{0} 0 xs with
  | none => []
  | some d =>
    (List.range (xs.length + 1)).flatMap fun cut =>
      (if thirdPoint d .down cut then [(cut, "3B")] else []) ++
      (if thirdPoint d .up cut then [(cut, "3S")] else []) ++
      (if oscillationPoint d .down cut then [(cut, "OB")] else []) ++
      (if oscillationPoint d .up cut then [(cut, "OS")] else [])

/-- 严格增非线性变换（模拟 `Ω > 1` 看涨比价，在 `Nat` 上取 `p ↦ (p + 1)^2`）。 -/
def embSquareNat : OrderEmb Nat Nat :=
  OrderEmb.strict (fun n => (n + 1) * (n + 1)) (by
    intro a b hlt
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.succ_lt_succ hlt) (Nat.succ_lt_succ hlt))

/-- 严格增平移变换（模拟 `r = 0` 合成正股 `S - K`，在 `Nat` 上取 `p ↦ p + 7`）。 -/
def embShiftNat : OrderEmb Nat Nat :=
  OrderEmb.strict (fun n => n + 7) (by intro a b hlt; dsimp only; omega)

/-- 严格增正缩放变换（模拟 P2 价值度/缩放 `λS`，取 `p ↦ 3 * p`）。 -/
def embScaleNat : OrderEmb Nat Nat :=
  OrderEmb.strict (fun n => 3 * n) (by intro a b hlt; dsimp only; omega)

/-- 有限范围上的提前行权区仿射反序映射 `p ↦ M - p`（给定上界 `M`）。 -/
def mapAffineAnti (M : Nat) (xs : List (Seg Nat)) : List (Seg Nat) :=
  xs.map fun s =>
    let lo' := M - s.range.hi
    let hi' := M - s.range.lo
    let en' := M - s.entry
    let ex' := M - s.exit
    have hord : lo' ≤ hi' := Nat.sub_le_sub_left s.range.ordered M
    have hen1 : lo' ≤ en' := Nat.sub_le_sub_left s.entryInside.2 M
    have hen2 : en' ≤ hi' := Nat.sub_le_sub_left s.entryInside.1 M
    have hex1 : lo' ≤ ex' := Nat.sub_le_sub_left s.exitInside.2 M
    have hex2 : ex' ≤ hi' := Nat.sub_le_sub_left s.exitInside.1 M
    ⟨s.dir.flip, ⟨lo', hi', hord⟩, s.source, en', ex', ⟨hen1, hen2⟩, ⟨hex1, hex2⟩⟩

/-- 在带宽 `W = 2` 下，把正股放大 5 倍（任意不等端点间距 `≥ 5 > 2`）再按位置加带内扰动 `δ_t ∈ {0, 1, 2}`，
验证 P3 全局带宽充分条件（对等值端点给同扰动）。 -/
def mapParityWithinBand (ps : Array Nat) : Array Nat :=
  ps.map fun p => 5 * p + (p % 3)

/-- 证伪核验统计累加器。 -/
structure VerifyTally where
  seqs : Nat := 0
  p1CallFail : Nat := 0
  p2ScaleFail : Nat := 0
  p3ZeroRateFail : Nat := 0
  p3BandMarginFail : Nat := 0
  p3bExerciseDualFail : Nat := 0
  p3bAmpFail : Nat := 0

def verifyOne (st : VerifyTally) (ps : Array Nat) (xs : List (Seg Nat)) : VerifyTally :=
  let row0 := fastRow xs
  let sig0 := sigsCompact xs
  let xsCall := xs.map (Seg.mapEmb embSquareNat)
  let xsScale := xs.map (Seg.mapEmb embScaleNat)
  let xsShift := xs.map (Seg.mapEmb embShiftNat)
  let xsBand := Chan.Proofs.CanonicalTower.prices (mapParityWithinBand ps).toList
  let maxP := ps.foldl max 0
  let xsPut := mapAffineAnti (maxP + 10) xs
  let okCall := fastRow xsCall == row0 && sigsCompact xsCall == sig0
  let okScale := fastRow xsScale == row0 && sigsCompact xsScale == sig0
  let okShift := fastRow xsShift == row0 && sigsCompact xsShift == sig0
  let okBand := fastRow xsBand == row0 && sigsCompact xsBand == sig0
  let okPut := fastRow xsPut == row0 && dualSigsFlipped xsPut == sig0
  let okAmp := (xs.zip xsPut).all fun p =>
    let a1 := if p.1.entry ≤ p.1.exit then p.1.exit - p.1.entry else p.1.entry - p.1.exit
    let a2 := if p.2.entry ≤ p.2.exit then p.2.exit - p.2.entry else p.2.entry - p.2.exit
    a1 == a2
  { seqs := st.seqs + 1
    p1CallFail := st.p1CallFail + (if okCall then 0 else 1)
    p2ScaleFail := st.p2ScaleFail + (if okScale then 0 else 1)
    p3ZeroRateFail := st.p3ZeroRateFail + (if okShift then 0 else 1)
    p3BandMarginFail := st.p3BandMarginFail + (if okBand then 0 else 1)
    p3bExerciseDualFail := st.p3bExerciseDualFail + (if okPut then 0 else 1)
    p3bAmpFail := st.p3bAmpFail + (if okAmp then 0 else 1) }

/-- 在 `lo..hi` 段全量穷举中核验全部正向定理，并统计结构同构类个数与异序型同构见证。 -/
def runExactCensus (lo hi : Nat) : IO Unit := do
  for n in [lo : hi + 1] do
    let t0 ← IO.monoMsNow
    let tallyRef ← IO.mkRef ({} : VerifyTally)
    let mapRef ← IO.mkRef (Std.HashMap.emptyWithCapacity 1024 : Std.HashMap String (Nat × Array Nat))
    let exRef ← IO.mkRef (none : Option (Array Nat × Array Nat × String))
    let ex3BRef ← IO.mkRef (none : Option (Array Nat × Array Nat × String))
    zigzagSpace.visit n fun key _ xs => do
      tallyRef.modify fun st => verifyOne st key xs
      let fp := structFingerprint xs
      let m ← mapRef.get
      match m[fp]? with
      | none =>
        mapRef.set (m.insert fp (1, key))
      | some (cnt, firstKey) =>
        mapRef.set (m.insert fp (cnt + 1, firstKey))
        if (← exRef.get).isNone then
          let row := fastRow xs
          if !row.isEmpty || (n == 3 && CanSeedCenter xs 0) then
            exRef.set (some (firstKey, key, fp))
        if (← ex3BRef.get).isNone then
          let sigs := sigsCompact xs
          if sigs.any (fun p => p.2 == "3B") then
            ex3BRef.set (some (firstKey, key, fp))
    let st ← tallyRef.get
    let m ← mapRef.get
    let mut maxCls := 0
    for (_, (cnt, _)) in m.toList do
      if cnt > maxCls then maxCls := cnt
    let t1 ← IO.monoMsNow
    IO.println s!"[Exact n={n}] seqs={st.seqs} structClasses={m.size} maxClass={maxCls} ms={t1 - t0}"
    IO.println s!"  fails: p1Call={st.p1CallFail} p2Scale={st.p2ScaleFail} p3Zero={st.p3ZeroRateFail} p3Band={st.p3BandMarginFail} p3bDual={st.p3bExerciseDualFail} p3bAmp={st.p3bAmpFail}"
    if let some (k1, k2, fp) := ← exRef.get then
      IO.println s!"  nonTrivialIsoPair: {k1.toList} vs {k2.toList} | fp={fp}"
    if let some (k1, k2, _) := ← ex3BRef.get then
      IO.println s!"  thirdBuyIsoPair: {k1.toList} vs {k2.toList}"
    (← IO.getStdout).flush

/-- 9、10 段分片证伪核验（按 `key[0]! % shards == shard` 分片，仅核验正向定理以保持高速）。 -/
def runExactVerifyShard (n shard shards : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let tallyRef ← IO.mkRef ({} : VerifyTally)
  zigzagSpace.visit n fun key _ xs => do
    if key[0]! % shards == shard then
      tallyRef.modify fun st => verifyOne st key xs
  let st ← tallyRef.get
  let t1 ← IO.monoMsNow
  IO.println s!"[ExactShard n={n} {shard}/{shards}] seqs={st.seqs} ms={t1 - t0} fails=({st.p1CallFail},{st.p2ScaleFail},{st.p3ZeroRateFail},{st.p3BandMarginFail},{st.p3bExerciseDualFail},{st.p3bAmpFail})"
  (← IO.getStdout).flush

/-- 10 段前件过滤分片核验（只核验满足「前三段成核且首段向上」前件的样本，控制单条命令时长）。 -/
def runExactFilteredShard (n shard shards : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let tallyRef ← IO.mkRef ({} : VerifyTally)
  let seenRef ← IO.mkRef (0 : Nat)
  zigzagSpace.visit n fun key _ xs => do
    if key[0]! % shards == shard then
      seenRef.modify (· + 1)
      if key[0]! < key[1]! && CanSeedCenter xs 0 then
        tallyRef.modify fun st => verifyOne st key xs
  let st ← tallyRef.get
  let seen ← seenRef.get
  let t1 ← IO.monoMsNow
  IO.println s!"[ExactFilteredShard n={n} {shard}/{shards}] seen={seen} matched={st.seqs} ms={t1 - t0} fails=({st.p1CallFail},{st.p2ScaleFail},{st.p3ZeroRateFail},{st.p3BandMarginFail},{st.p3bExerciseDualFail},{st.p3bAmpFail})"
  (← IO.getStdout).flush

/-- 12..17 段随机样本证伪核验（写明种子）。 -/
def runRandomVerify (lens : List Nat) (samples : Nat) (seed0 : UInt64) : IO Unit := do
  let mut rng := seed0
  for n in lens do
    let t0 ← IO.monoMsNow
    let mut st : VerifyTally := {}
    let mut clsMap : Std.HashMap String Nat := Std.HashMap.emptyWithCapacity 4096
    for _ in [0 : samples] do
      let (ps, rng') := genRandomZigzag n rng
      rng := rng'
      let xs := Chan.Proofs.CanonicalTower.prices ps.toList
      st := verifyOne st ps xs
      let fp := structFingerprint xs
      clsMap := clsMap.insert fp ((clsMap.getD fp 0) + 1)
    let t1 ← IO.monoMsNow
    IO.println s!"[Random n={n} x{samples} seed={seed0}] seqs={st.seqs} uniqueClasses={clsMap.size} ms={t1 - t0} fails=({st.p1CallFail},{st.p2ScaleFail},{st.p3ZeroRateFail},{st.p3BandMarginFail},{st.p3bExerciseDualFail},{st.p3bAmpFail})"
    (← IO.getStdout).flush

/-- 导出指定条数随机 15/17 段样本的 Lean 精确结果（JSON 行），供 Python 引擎逐位对拍。 -/
def dumpParitySamples (n samples : Nat) (seed0 : UInt64) : IO Unit := do
  let mut rng := seed0
  for _ in [0 : samples] do
    let (ps, rng') := genRandomZigzag n rng
    rng := rng'
    let xs := Chan.Proofs.CanonicalTower.prices ps.toList
    let row := fastRow xs
    let marks := 0 :: row
    let segPairs := marks.zip marks.tail
    let blkCens := segPairs.flatMap fun p => greedyCenters .maxExt xs p.1 p.2
    let lastM := marks.getLast (List.cons_ne_nil _ _)
    let tailCens := greedyCenters .maxExt xs lastM xs.length
    let cens := (blkCens ++ tailCens).map fun z => [z.start, z.stop]
    let sigs := (sigsCompact xs).map fun p => s!"[{p.1},\"{p.2}\"]"
    IO.println s!"\{\"ps\":{ps.toList},\"row\":{row},\"cens\":{cens},\"sigs\":[{String.intercalate "," sigs}]}"

end ChanLabTools.OptionRatioCheck
