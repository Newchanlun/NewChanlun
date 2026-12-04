import ChanExplore.AbsorbBStable
import ChanTest.ClosedFixtures

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order FM33.Absorb FM33.Absorb.B

def isPrefix [BEq α] (xs ys : List α) : Bool :=
  xs.length ≤ ys.length && (ys.take xs.length == xs)

def checkAllPrefixes (ps : List (Pen Int)) : Option (Nat × List (Row Int) × List (Row Int)) := Id.run do
  let full := confirmedRows (traceB ps 0)
  for k in [6:ps.length] do
    let pref := confirmedRows (traceB (ps.take k) 0)
    if !isPrefix pref full then
      return some (k, pref, full)
  return none

def goExh (maxP : Nat) : Nat → List Int → Bool → Nat × Option (List Int × Nat) → Nat × Option (List Int × Nat)
  | 0, rev, _, (tot, fnd) =>
    if fnd.isSome then (tot, fnd)
    else
      let prices := rev.reverse
      let ps := FM33.Eval.fromDir .down prices
      match checkAllPrefixes ps with
      | some (k, _, _) => (tot + 1, some (prices, k))
      | none => (tot + 1, none)
  | rem + 1, rev, nextDown, st => Id.run do
    let mut cur := st
    if cur.2.isSome then return cur
    let prev := rev.head!
    for v in [0:maxP+1] do
      let vi : Int := v
      let ok := if nextDown then vi < prev else prev < vi
      if ok then
        cur := goExh maxP rem (vi :: rev) (!nextDown) cur
        if cur.2.isSome then break
    return cur

def searchExhaustive (maxP numPens : Nat) : IO Unit := do
  let mut st : Nat × Option (List Int × Nat) := (0, none)
  for v0 in [1:maxP+1] do
    st := goExh maxP numPens [Int.ofNat v0] true st
  IO.println s!"Exhaustive maxP={maxP} numPens={numPens}: checked={st.1} counterexample={repr st.2}"

def searchRandom (seed0 samples maxP len : Nat) : IO Unit := do
  let mut seed : UInt64 := seed0.toUInt64
  let nextRand (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407
  let mut found : Option (List Int × Nat) := none
  let mut l1Breaks : Nat := 0
  let mut multiSeg : Nat := 0
  let mut confirmedOnRewrite : Nat := 0
  for _ in [0:samples] do
    seed := nextRand seed
    let mut prev : Nat := (seed.toNat % maxP) + 1
    let mut prices : List Int := [Int.ofNat prev]
    let mut nextDown := true
    for _ in [1:len+1] do
      seed := nextRand seed
      let nxt :=
        if nextDown then
          seed.toNat % prev
        else
          prev + 1 + (seed.toNat % (maxP - prev))
      prices := Int.ofNat nxt :: prices
      prev := nxt
      nextDown := !nextDown
    let ps := FM33.Eval.fromDir .down prices.reverse
    let full := confirmedRows (traceB ps 0)
    if full.length ≥ 2 then multiSeg := multiSeg + 1
    match checkAllPrefixes ps with
    | some (k, _, _) =>
      found := some (prices.reverse, k)
      break
    | none => pure ()
    for k in [8:ps.length] do
      match winner 0 0 (ps.take k) with
      | none => pure ()
      | some w =>
        if w.row.seg.endedBy == some .noGap && w.row.confirmIdx.getD 0 - w.cut.extra ≥ 4 then
          let q1 := (reduceB w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) ((ps.take k).drop (w.size+1))).1
          let q2 := (reduceB w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size+1))).1
          if q1.length > 4 && !isPrefix q1 q2 then
            l1Breaks := l1Breaks + 1
            if (confirmedRows (traceB (ps.take k) 0)).length ≥ 2 then
              confirmedOnRewrite := confirmedOnRewrite + 1
            break
  IO.println s!"Random samples={samples} maxP={maxP} len={len}: multiSeg={multiSeg} l1Breaks={l1Breaks} confOnRewrite={confirmedOnRewrite} counterexample={repr found}"

/-- 定向搜索：固定前段 [11,3,6,2, 10,2, ...] 强迫大量未吸收并列笔 + 触发 sweep 重写，测试 2 段/3 段是否发生已确认改写。 -/
def searchTargeted (seed0 samples : Nat) : IO Unit := do
  let mut seed : UInt64 := seed0.toUInt64
  let nextRand (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407
  let mut found : Option (List Int × Nat) := none
  let mut l1Breaks : Nat := 0
  let mut confOnRewrite : Nat := 0
  for _ in [0:samples] do
    -- 前段: 11, 3, 6, 2, 5 (L1=5, tip1=2)
    -- 接着 1..4 次未吸收并列: 2, h_i (>5)
    seed := nextRand seed
    let nTies := 1 + (seed.toNat % 4)
    let mut prices : List Int := [5, 2, 6, 3, 11]
    for _ in [0:nTies] do
      seed := nextRand seed
      let h := 6 + (seed.toNat % 15) -- 6..20 (> L1=5)
      prices := Int.ofNat h :: 2 :: prices
    -- 现在上一顶 h ≥ 6，接一个不等于 tip1=2 的底 b ∈ [3..h-1]
    let lastH := prices.head!.toNat
    seed := nextRand seed
    let b := 3 + (seed.toNat % (lastH - 3))
    prices := Int.ofNat b :: prices
    -- 确认笔向上到 c > max(5, b)
    let cMin := max 6 (b + 1)
    seed := nextRand seed
    let c := cMin + (seed.toNat % (25 - cMin))
    prices := Int.ofNat c :: prices
    -- 后面在 [b, c] 内外随机走 6 步，刻意高概率在 [b, c] 内触发 sweep
    let mut prev := c
    let mut nextDown := true
    for _ in [0:6] do
      seed := nextRand seed
      let nxt :=
        if nextDown then
          if seed.toNat % 3 ≠ 0 && b < prev then
            b + (seed.toNat % (prev - b))
          else
            seed.toNat % prev
        else
          if seed.toNat % 3 ≠ 0 && prev < c then
            prev + 1 + (seed.toNat % (c - prev))
          else
            prev + 1 + (seed.toNat % (25 - prev))
      prices := Int.ofNat nxt :: prices
      prev := nxt
      nextDown := !nextDown
    let ps := FM33.Eval.fromDir .down prices.reverse
    match checkAllPrefixes ps with
    | some (k, _, _) =>
      found := some (prices.reverse, k)
      break
    | none => pure ()
    for k in [8:ps.length] do
      match winner 0 0 (ps.take k) with
      | none => pure ()
      | some w =>
        if w.row.seg.endedBy == some .noGap && w.row.confirmIdx.getD 0 - w.cut.extra ≥ 4 then
          let q1 := (reduceB w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) ((ps.take k).drop (w.size+1))).1
          let q2 := (reduceB w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size+1))).1
          if q1.length > 4 && !isPrefix q1 q2 then
            l1Breaks := l1Breaks + 1
            if (confirmedRows (traceB (ps.take k) 0)).length ≥ 2 then
              confOnRewrite := confOnRewrite + 1
            break
  IO.println s!"Targeted samples={samples}: l1Breaks={l1Breaks} confOnRewrite={confOnRewrite} counterexample={repr found}"

def main : IO Unit := do
  searchExhaustive 3 10
  searchExhaustive 4 9
  searchRandom 42 3000 4 16
  searchRandom 1337 3000 5 18
  searchTargeted 777 5000
