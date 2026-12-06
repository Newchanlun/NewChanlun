import ChanExplore.PenBridgeSegLand

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33.SegLand (traceSegLand)
open FM33.SegLand.Patched

/-- 构造价域 `[0..vMax-1]` 内的全部闭区间 `Bar Int`。 -/
def allBars (vMax : Nat) : List (Bar Int) :=
  (List.range vMax).flatMap fun lo =>
    (List.range (vMax - lo)).map fun d =>
      let hi := lo + d
      ⟨(lo : Int), (hi : Int), by omega⟩

/-- 检查单条笔列是否满足共端与双向几何（可执行版，仅用于脚本交叉核对）。 -/
def checkLinks (ps : List (Pen Int)) : Bool :=
  match ps with
  | [] => true
  | [_] => true
  | p :: q :: rest => decide (p.stop.pivot = q.start.pivot) && checkLinks (q :: rest)

def checkGeom (ps : List (Pen Int)) : Bool :=
  ps.all fun p => advances p.dir p.start.pivot.extreme p.stop.pivot.extreme

def checkSegTrace (ps : List (Pen Int)) (ss : List (Segment Int)) : Bool :=
  let rec altChain : List (Segment Int) → Bool
    | [] => true
    | [_] => true
    | s1 :: s2 :: rest =>
      decide (s1.firstPen + 3 + s1.more.length = s2.firstPen ∧ s1.a.dir ≠ s2.a.dir) &&
      altChain (s2 :: rest)
  let rowCount := (traceSegLand ps 0).length
  decide (ss.length = rowCount) && altChain ss

def checkInclFree : List (MergedBar Int) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => !decide (hasInclusion a.range b.range) && checkInclFree (b :: rest)

def main : IO Unit := do
  -- 1. 小价域 [0,1,2] 全量 7 根点 K 线（3^7 = 2,187 条）覆盖全部规则、破平与包含初向
  let pts3 : List (Bar Int) := (List.range 3).map fun v => ⟨(v : Int), (v : Int), le_rfl⟩
  let rules : List (String × PenRule) := [
    ("old", oldPenRule),
    ("new", newPenRule),
    ("six", sixBarPenRule),
    ("disjoint_old", disjointFractalPenRule oldPenRule),
    ("disjoint_new", disjointFractalPenRule newPenRule)
  ]
  let policies : List (String × InitIncludePolicy) := [("up", ⟨.up⟩), ("down", ⟨.down⟩)]
  let ties : List (String × PenTiePolicy) := [("earlier", .preferEarlier), ("later", .preferLater)]

  -- 生成长度 len 的全部点 K 线路径
  let rec genSeqs (pool : List (Bar Int)) : Nat → List (List (Bar Int))
    | 0 => [[]]
    | n + 1 =>
      let prev := genSeqs pool n
      pool.flatMap fun b => prev.map (b :: ·)

  -- A) 点 K 线全量枚举：价域 {0,1,2}，长度 8（3^8 = 6,561 条）
  let seqsPt8 := genSeqs pts3 8
  let mut totalRuns := 0
  let mut nonEmptyPens := 0
  let mut multiPens := 0
  let mut badLinks := 0
  let mut badGeom := 0
  let mut badSeg := 0
  for xs in seqsPt8 do
    for (_, pol) in policies do
      let nb := klineNormalize pol xs
      for (_, r) in rules do
        for (_, t) in ties do
          let ps := parsePens r nb t
          totalRuns := totalRuns + 1
          if ps.length > 0 then nonEmptyPens := nonEmptyPens + 1
          if ps.length ≥ 3 then multiPens := multiPens + 1
          if !checkLinks ps then badLinks := badLinks + 1
          if !checkGeom ps then badGeom := badGeom + 1
          let ss := FM33.SegLand.Patched.segmentTrace .main ps 0
          if !checkSegTrace ps ss then badSeg := badSeg + 1
  IO.println s!"ENUM_PT3_LEN8 seqs={seqsPt8.length} runs={totalRuns} nonEmptyPens={nonEmptyPens} ge3Pens={multiPens} badLinks={badLinks} badGeom={badGeom} badSeg={badSeg}"

  -- B) 含真实上下影闭区间 K 线（带包含与等端）确定性抽样：价域 {0,1,2,3}（10 种区间），长度 16 至 28，共 2,000 条
  let bars4 := (allBars 4).toArray
  let mut seed : UInt64 := 24740001
  let nextRand := fun (s : UInt64) => s * 6364136223846793005 + 1442695040888963407
  let mut rRuns := 0
  let mut rNonEmptyPens := 0
  let mut rGe3Pens := 0
  let mut rNonEmptySegs := 0
  let mut rGe2Segs := 0
  let mut rBadLinks := 0
  let mut rBadGeom := 0
  let mut rBadSeg := 0
  let mut rSeqCount := 0
  for i in [:2000] do
    rSeqCount := rSeqCount + 1
    let len := 16 + (i % 13)
    let mut xs : List (Bar Int) := []
    for _ in [:len] do
      seed := nextRand seed
      let idx := ((seed >>> 33).toNat) % bars4.size
      let b := bars4[idx]?.getD ⟨0, 0, le_rfl⟩
      xs := b :: xs
    for (_, pol) in policies do
      let nb := klineNormalize pol xs
      for (_, r) in [("old", oldPenRule), ("new", newPenRule), ("disjoint_new", disjointFractalPenRule newPenRule)] do
        let ps := parsePens r nb .preferEarlier
        rRuns := rRuns + 1
        if ps.length > 0 then rNonEmptyPens := rNonEmptyPens + 1
        if ps.length ≥ 3 then rGe3Pens := rGe3Pens + 1
        if !checkLinks ps then rBadLinks := rBadLinks + 1
        if !checkGeom ps then rBadGeom := rBadGeom + 1
        let ss := FM33.SegLand.Patched.segmentTrace .main ps 0
        if ss.length > 0 then rNonEmptySegs := rNonEmptySegs + 1
        if ss.length ≥ 2 then rGe2Segs := rGe2Segs + 1
        if !checkSegTrace ps ss then rBadSeg := rBadSeg + 1
  IO.println s!"RAND_BAR4_LEN16_28 seqs={rSeqCount} runs={rRuns} nonEmptyPens={rNonEmptyPens} ge3Pens={rGe3Pens} nonEmptySegs={rNonEmptySegs} ge2Segs={rGe2Segs} badLinks={rBadLinks} badGeom={rBadGeom} badSeg={rBadSeg}"

  -- C) 未经包含处理的原始 MergedBar 列（含直接包含对）确定性抽样：价域 {0,1,2,3}，长度 12 至 20，共 1,000 条
  let mut uRuns := 0
  let mut uNonEmptyPens := 0
  let mut uNotInclFree := 0
  let mut uBadLinks := 0
  let mut uBadGeom := 0
  let mut uBadSeg := 0
  for i in [:1000] do
    let len := 12 + (i % 9)
    let mut bs : List (MergedBar Int) := []
    for k in [:len] do
      seed := nextRand seed
      let idx := ((seed >>> 33).toNat) % bars4.size
      let b := bars4[idx]?.getD ⟨0, 0, le_rfl⟩
      bs := bs ++ [MergedBar.singleton b k]
    let inclFree := checkInclFree bs
    if !inclFree then uNotInclFree := uNotInclFree + 1
    for (_, r) in [("old", oldPenRule), ("new", newPenRule), ("custom_zero", ⟨0, 0, false⟩)] do
      for (_, t) in ties do
        let ps := parsePens r bs t
        uRuns := uRuns + 1
        if ps.length > 0 then uNonEmptyPens := uNonEmptyPens + 1
        if !checkLinks ps then uBadLinks := uBadLinks + 1
        if !checkGeom ps then uBadGeom := uBadGeom + 1
        let ss := FM33.SegLand.Patched.segmentTrace .main ps 0
        if !checkSegTrace ps ss then uBadSeg := uBadSeg + 1
  IO.println s!"RAND_RAW_MERGED_LEN12_20 seqs=1000 notInclFree={uNotInclFree} runs={uRuns} nonEmptyPens={uNonEmptyPens} badLinks={uBadLinks} badGeom={uBadGeom} badSeg={uBadSeg}"
