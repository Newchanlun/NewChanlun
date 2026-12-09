import Chan.Defs.Base.Instance
import Chan.Defs.Alt.Zigzag
import Chan.Proofs.AltBasics

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base

def showSeg (s : Seg Int) : String :=
  let d := match s.dir with | .up => "U" | .down => "D"
  s!"({d},r=[{s.range.lo},{s.range.hi}],en={s.entry},ex={s.exit},zS={s.zigStart},zE={s.zigEnd},sp={s.source.first}..{s.source.last})"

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

-- Pattern 1: Clean 2-segment up then down, where down segment starts at 100,
-- goes 100->40, bounces to 120 (>100!), then drops 120->10->30->0.
-- First build UP segment: [10, 0, 50, 20, 80, 40, 100] (3 up-down-up pens, ends at 100),
-- wait: to confirm end of seg 0 at 100, next down pens must break 40 (last low of up seg):
-- pen 1 of seg 1: 100 -> 30 (breaks 40! so 100 is confirmed end of up seg? Wait: need 3 pens after 100!)
-- pen 2 of seg 1: 30 -> 120 (overshoots 100! Will seg 0 absorb 120 instead of ending at 100? Let's test!)
-- Wait: in Chanlun, if pen 2 overshoots 100 to 120, does seg 0 end at 100 (1st case, no gap) or 120?
-- In 1st case (no gap): feat seq of up seg is down pens.
-- Suppose up seg has pens: 0->60, 60->20, 20->100.
-- Down pens in up seg: [20, 60].
-- Next down pen: 100->30 (overlap with [20,60], no gap!).
-- Next up pen: 30->120 (breaks 100? Let's test both: overshoot 120 AND undershoot!)
-- Actually even simpler: what if seg 0 is UP 0->100 (ends at 100 with NO overshoot, say 100->30->70->10),
-- and seg 0 ITSELF had a lower start or higher internal peak?
-- Wait: seg 0 = [10, 0, 100, 30, 80, 10, 50, 0] -> earlier only had 6 pens total.
-- Why did ptsA only produce 1 seg? Because 0->100->20->80->10->50->0 only had 3 pens for seg 0 + 3 pens for seg 1,
-- and after 0 there was only 1 pen (0->10)! A segment isn't finalized until either broken OR flushed at end!
-- Wait: in segmentTrace, why wasn't seg 1 flushed? Let's inspect pens!

def pts1 : List Int := [10, 0, 60, 20, 100, 30, 120, 10, 40, -10, 20]
def pts2 : List Int := [10, 0, 60, 20, 100, 30, 80, 10, 50, 0, 40, 20, 60, 40, 80, 60, 100]
def pts3 : List Int := [10, 0, 100, 20, 80, 10, 50, 0, 40, 20, 70, 50, 90, 70, 110, 90]
def pts4 : List Int := [10, 0, 50, 20, 100, 40, 80, 30, 110, 20, 60, 10, 40, 0, 30, 10, 50, 20, 70]
-- What about: seg0 DOWN [50->100->0], then seg1 UP [0->80->(-10)->90], then seg2 DOWN?
def pts5 : List Int := [50, 100, 40, 80, 20, 60, 0, 50, 20, 80, -10, 90, 40, 70, 20, 50, 0, 30]

def inspect (name : String) (pts : List Int) : IO Unit := do
  let bs := buildZigPath pts 4
  let pens := parsePens oldPenRule (klineNormalize ⟨.up⟩ bs)
  IO.println s!"=== {name}: bars={bs.length}, pens={pens.length} ==="
  for (cname, cfg) in [
    ("main", SegRuleConfig.main),
    ("any3+each", ⟨.anyThreePens, .eachTurningPoint⟩),
    ("third+ext", ⟨.thirdPenBreaksFirst, .extremeVertex⟩),
    ("any3+ext", ⟨.anyThreePens, .extremeVertex⟩)
  ] do
    let segs := ((segmentBase (P := Int) ⟨.up⟩ oldPenRule 0 cfg).build bs).seq.items
    let priceOk := segs.all fun s => decide (s.priceDir? = some s.dir)
    let endOk := (segs.zip segs.tail).all fun p => decide (p.1.exit = p.2.entry)
    let zigOk := (segs.zip segs.tail).all fun p => decide (p.1.zigEnd = p.2.zigStart)
    IO.println s!"  {cname} (n={segs.length}, priceOk={priceOk}, endOk={endOk}, zigOk={zigOk}): {segs.map showSeg}"

#eval inspect "pts1" pts1
#eval inspect "pts2" pts2
#eval inspect "pts3" pts3
#eval inspect "pts4" pts4
#eval inspect "pts5" pts5
