import Chan.Defs.Base.Instance
import Chan.Defs.Alt.Zigzag
import Chan.Defs.Level.CarryNine
import Chan.Defs.Level.CleanSplit
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.CanonicalTowerHistory
import Chan.Proxy.Macd

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Defs.Path Chan.Proxy

def showSeg (s : Seg Int) : String :=
  let d := match s.dir with | .up => "U" | .down => "D"
  s!"({d},r=[{s.range.lo},{s.range.hi}],en={s.entry},ex={s.exit},zS={s.zigStart},zE={s.zigEnd},sp={s.source.first}..{s.source.last})"

-- Helper: linear interpolation between key points to create pen-forming point bars
def interpStep (a b : Int) (steps : Nat) : List Int :=
  if steps == 0 then []
  else (List.range steps).map fun i =>
    a + ((b - a) * (i + 1 : Int)) / (steps : Int)

def buildZigPath (pts : List Int) (steps : Nat := 4) : List (Bar Int) :=
  match pts with
  | [] => []
  | p0 :: rest =>
    let rec go (cur : Int) : List Int → List Int
      | [] => []
      | nxt :: tl => interpStep cur nxt steps ++ go nxt tl
    (p0 :: go p0 rest).map fun x => ⟨x, x, le_rfl⟩

-- Test 1: segmentBase with 2+ segments, where seg 1 has internal extreme higher than its exit!
-- Up segment: 0 -> 100 -> 20 -> 120 -> 40 -> 80 (ends at 80, internal hi = 120, exit = 80)
-- Then down segment breaks down: 80 -> 30 -> 60 -> 10 -> 40 -> 0
def segZigBreakPts : List Int :=
  [0, 100, 20, 120, 40, 80, 30, 60, 10, 40, 0]

def segZigBreakBars : List (Bar Int) := buildZigPath segZigBreakPts 4

-- Also try classic two-segment with gap / non-extreme end:
-- Up: 0 -> 50 -> 20 -> 100 -> 40 -> 60 (pen3 ends at 100, pen4 down to 40, pen5 up to 60 < 100; then down breaks!)
-- Wait: for up seg to end at 60 (pen 5), pen 5 must be broken by down seg starting at 60: 60 -> 30 -> 50 -> 10 -> 25 -> 0
def segNonExtPts1 : List Int := [0, 50, 20, 100, 40, 60, 30, 50, 10, 25, 0]
def segNonExtPts2 : List Int := [0, 50, 20, 100, 40, 70, 30, 50, 10, 25, 0]
-- Wait: in .main, if pen 5 ends at 70 < 100, does up seg end at 100 (3 pens) instead of 70 (5 pens)?
-- Yes! Because after 100, 100->40->70->30 already breaks 40 (pen 1 from 100)!
-- To have an up segment whose internal max is NOT its exit:
-- Use a 2nd-case (gap) or a lower-high reversal where pen 1 from 100 doesn't break!
-- E.g., 0 -> 80 -> 10 -> 100 -> 60 -> 90 -> 50 -> 70 -> 20 -> 40 -> 0?
-- No, 100->60->90->50 breaks 60 -> seg 1 ends at 100!
-- What about: pen1: 0->100, pen2: 100->20, pen3: 20->80!
-- Wait: does pen1 (0..100), pen2 (100..20), pen3 (20..80) form an UP segment?!
-- Check `segmentOfPens`:
--   a = (0->100), b = (100->20), c = (20->80)
--   overlapsList [0,100] [[20,100],[20,80]] = [20,80] (non-empty!)
--   advances .up 0 80 = (0 < 80) = TRUE!!
--   AND its hull range is [0, 100], so zigEnd = 100, while exit = 80!!
--   Then if next down segment starts at 80: 80 -> 10 -> 50 -> 0,
--   its range is [0, 80], so zigStart = 80 ≠ 100 = seg1.zigEnd!!
def segNonExtPts3 : List Int := [0, 100, 20, 80, 10, 50, 0]

def inspectSeg (label : String) (pts : List Int) : IO Unit := do
  let bs := buildZigPath pts 4
  let pens := parsePens oldPenRule (klineNormalize ⟨.up⟩ bs)
  let segsM := ((segmentBase (P := Int) ⟨.up⟩ oldPenRule 0 .main).build bs).seq.items
  let segsA := ((segmentBase (P := Int) ⟨.up⟩ oldPenRule 0 ⟨.anyThreePens, .eachTurningPoint⟩).build bs).seq.items
  IO.println s!"[{label}] bars={bs.length}, pens={pens.length}"
  IO.println s!"  main ({segsM.length}): {segsM.map showSeg}"
  IO.println s!"  any3 ({segsA.length}): {segsA.map showSeg}"

#eval inspectSeg "segNonExtPts3" segNonExtPts3
#eval inspectSeg "segNonExtPts1" segNonExtPts1
#eval inspectSeg "segZigBreakPts" segZigBreakPts

-- Test Item 4: greedy canonical tower depth calculator
def greedyCuts (r : BlockRule.{0}) (dir : CoarseDirPolicy) (base : AltSeq Int) : List (List Nat) :=
  let rec buildStage (k : Nat) (st : Stage Int) (fuel : Nat) : List (List Nat) :=
    match fuel with
    | 0 => []
    | fuel + 1 =>
      let rec walk (i : Nat) (past : List Nat) (acc : List Nat) (wfuel : Nat) : List Nat :=
        match wfuel with
        | 0 => acc.reverse
        | wfuel + 1 =>
          let cands := r.ends k st.items past i
          let pref := cands.filter fun p => r.preferred k st.items past i p.1
          match pref with
          | (j, _) :: _ => walk j (i :: past) (j :: acc) wfuel
          | _ => acc.reverse
      let localCuts := walk 0 [] [0] (st.items.length + 1)
      if localCuts.length < 2 then []
      else
        let rawCuts := localCuts.filterMap fun idx => st.raw[idx]?
        match st.ascend dir rawCuts with
        | some (_, upper) => rawCuts :: buildStage (k + 1) upper fuel
        | none => []
  buildStage 0 (Stage.bottom base) 10

def testItem4 : IO Unit := do
  -- Feed 1: simple oscillation that gives >= 1 segment AND >= 9 fractalDirect segments
  -- 3 pens make 1 segment; 9 pens = 3 segments; let's try 5-point oscillation with step 4
  let pts1 : List Int := [0, 10, 2, 12, 4, 14, 6, 16]
  let bs1 := buildZigPath pts1 4
  let s1 := ((segmentBase (P := Int) ⟨.up⟩).build bs1).seq
  let f1 := ((fractalDirectBase (P := Int) ⟨.up⟩).build bs1).seq
  let k1 := ((klineOverlapBase (P := Int) ⟨.up⟩).build bs1).seq
  let carry := carryNineRule CarryNineParams.default
  let clean := cleanSplitRule
  IO.println s!"Feed1 (bars={bs1.length}): seg={s1.items.length}, fd={f1.items.length}, ko={k1.items.length}"
  IO.println s!"  carry: seg={greedyCuts carry .firstSegment s1}, fd={greedyCuts carry .firstSegment f1}, ko={greedyCuts carry .firstSegment k1}"
  IO.println s!"  clean: seg={greedyCuts clean .firstSegment s1}, fd={greedyCuts clean .firstSegment f1}, ko={greedyCuts clean .firstSegment k1}"

  -- Feed 2: oscillating bars with 3-4 bars per leg, so segBase gets >= 1 seg, fractalDirect/klineOverlap get >= 9 segs
  let pts2 : List Int := [0, 20, 4, 20, 4, 20, 4, 20, 4, 20, 4, 20]
  let bs2 := buildZigPath pts2 4
  let s2 := ((segmentBase (P := Int) ⟨.up⟩).build bs2).seq
  let f2 := ((fractalDirectBase (P := Int) ⟨.up⟩).build bs2).seq
  let k2 := ((klineOverlapBase (P := Int) ⟨.up⟩).build bs2).seq
  IO.println s!"Feed2 (bars={bs2.length}): seg={s2.items.length}, fd={f2.items.length}, ko={k2.items.length}"
  IO.println s!"  carry: seg={greedyCuts carry .firstSegment s2}, fd={greedyCuts carry .firstSegment f2}, ko={greedyCuts carry .firstSegment k2}"
  IO.println s!"  clean: seg={greedyCuts clean .firstSegment s2}, fd={greedyCuts clean .firstSegment f2}, ko={greedyCuts clean .firstSegment k2}"

  -- Feed 3: Same tick feed aggregated into bars (like Fm80Base, 4 ticks per bar)
  -- Suppose each bar packet has internal oscillation [p, p+1, p, p+1] so tickBase has many runs!
  let prices3 : List Int := [0, 10, 2, 10, 2, 10, 2, 10, 2, 10]
  let pkts3 : List (List Int) := prices3.map fun p => [p, p+1, p, p+1]
  let ticks3 : List (Tick Int) := pkts3.flatten.zipIdx.map fun (p, t) => ⟨t, p⟩
  let bars3 : List (Bar Int) := pkts3.filterMap fun
    | [] => none
    | p :: ps => some (hullInterval ⟨p, p, le_rfl⟩ (ps.map fun q => ⟨q, q, le_rfl⟩))
  let s3 := ((segmentBase (P := Int) ⟨.up⟩).build bars3).seq
  let f3 := ((fractalDirectBase (P := Int) ⟨.up⟩).build bars3).seq
  let k3 := ((klineOverlapBase (P := Int) ⟨.up⟩).build bars3).seq
  let t3 := ((tickBase (P := Int)).build ⟨ticks3, by decide⟩).seq
  IO.println s!"Feed3 (bars={bars3.length}, ticks={ticks3.length}): seg={s3.items.length}, fd={f3.items.length}, ko={k3.items.length}, tk={t3.items.length}"
  IO.println s!"  carry: seg={greedyCuts carry .firstSegment s3}, fd={greedyCuts carry .firstSegment f3}, ko={greedyCuts carry .firstSegment k3}, tk={greedyCuts carry .firstSegment t3}"
  IO.println s!"  clean: seg={greedyCuts clean .firstSegment s3}, fd={greedyCuts clean .firstSegment f3}, ko={greedyCuts clean .firstSegment k3}, tk={greedyCuts clean .firstSegment t3}"

#eval testItem4

-- Test Item 5: Chan.Proxy.macdSeq on gA (const 0) vs gB_k (1 for t < k-1, else 0)
def gA (_ : Nat) : ℚ := 0
def gB (k : Nat) (t : Nat) : ℚ := if t < k - 1 then 1 else 0

def testItem5 : IO Unit := do
  for k in [2, 3, 5] do
    let p1 := MacdParams.firstValue 1 2 2 (by decide)
    let p2 := MacdParams.firstValue 12 26 9 (by decide)
    let p3 := MacdParams.firstValue 2 5 2 (by decide)
    for (name, p) in [("1,2,2", p1), ("12,26,9", p2), ("2,5,2", p3)] do
      let a := macdSeq p gA (k - 1)
      let b := macdSeq p (gB k) (k - 1)
      IO.println s!"k={k}, params=({name}): gA dif={a.dif} hist={a.hist} | gB dif={b.dif} hist={b.hist}"

#eval testItem5
