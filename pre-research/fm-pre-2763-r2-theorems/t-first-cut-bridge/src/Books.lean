module
public import Tape
public import JoinLaw

@[expose] public section
namespace CutBridge
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Base Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics
open Chan.Audit.Separation.Fm82SecondBuy (sampleRule amplitude)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 4096

/-- 同一全局选枢法：三段成核；其后首次向下收出核时，将之前仍触核的段收入，
离开段独立，下一段重新起核。无核或扩展不合规即停，不据块界或一买改选。 -/
def gather (xs : List (Seg ℚ)) : Nat → Nat → List (Center ℚ)
  | 0, _ => []
  | fuel+1, i => Id.run do
    let some seed := Center.window? xs i (i+3) | return []
    let some (_,j) := (xs.zipIdx.drop (i+3)).find? (fun (s,_) =>
      s.dir == .down && firstExit seed .down s.exit) | return []
    let some z := Center.window? xs i j | return []
    return z :: gather xs fuel (j+1)
def centers (w : World) := gather (steps w) (steps w).length 0
inductive Part where | left | right | all
def bounds (w : World) : Part → Nat × Nat | .left => (0,8) | .right => (8,lastMark w) | .all => (0,lastMark w)
def block (w : World) (p : Part) : Finished (steps w) where
  first := (bounds w p).1
  stop := (bounds w p).2
  bounded := by cases w <;> cases p <;> decide +kernel
  centers := (centers w).filter fun z => decide ((bounds w p).1 ≤ z.start ∧ z.stop ≤ (bounds w p).2)
  inside := by cases w <;> cases p <;> decide +kernel
  ordered := by cases w <;> cases p <;> decide +kernel
  accounted := by cases w <;> cases p <;> decide +kernel

def blocks (w : World) : Route → List (Finished (steps w))
  | .split => [block w .left,block w .right]
  | .join => [block w .all]

def ledger (w : World) (r : Route) : StageLedger sampleRule 1 (steps w) (marks w r) where
  validMarks := by cases w <;> cases r <;> decide +kernel
  price := fun i => DirectedEndpoints.fromSeg (steps w)[i.val]
  legal := by cases w <;> cases r <;> decide +kernel
  completed := blocks w r
  aligned := by cases w <;> cases r <;> rfl
  centers := centers w
  chronological := by cases w <;> decide +kernel
  actual := by cases w <;> decide +kernel
  respectsCuts := by cases w <;> cases r <;> decide +kernel
  accounts := by cases w <;> cases r <;> decide +kernel
  origin := lastMark w
  originBounded := by cases w <;> decide +kernel

/-- 只在塔真实还原的段表、切点逐项匹配时返回证书；收笔与原价由正式塔读取。 -/
def certify (w : World) (r : Route) (xs : List (Seg ℚ)) (cs : List Nat) :
    Option (StageLedger sampleRule 1 xs cs) :=
  if h : steps w = xs ∧ marks w r = cs then some (h.2 ▸ (h.1 ▸ ledger w r)) else none

def read? (w : World) (r : Route) := Decomposition.ofTowerStage? (tower w r) 1 (certify w r)
def book (w : World) (r : Route) := (read? w r).get (by cases w <;> cases r <;> decide +kernel)

def answer (w : World) (r : Route) :=
  isFirstBuy (book w r) (divJudge amplitude .strict (quotes w)) (lastMark w)

def forceRead (w : World) (r : Route) : Option (Nat × Nat × Nat × Nat × ℚ × ℚ × Bool × Bool) := do
  let d := book w r
  let z :: prev :: _ := d.ledger.centers.reverse | none
  let leave ← d.steps[lastMark w - 1]?
  let win ← DivGeometry.trendWindowOfDecomp? d prev z leave.source
  let sp := amplitude.atWindow win
  let early ← evalForce sp (quotes w) .down .earlier
  let late ← evalForce sp (quotes w) .down .later
  return (win.earlier.first,win.earlier.last,win.later.first,win.later.last,early,late,
    MakesNewExtreme (quotes w) .down win.earlier win.later, divJudge amplitude .strict (quotes w) d z prev.stop (lastMark w-1))

def expectedWindow : World → Nat × Nat × Nat × Nat × ℚ × ℚ × Bool × Bool
  | .wide => (63,72,171,180,18,5,true,true)
  | _ => (99,108,135,144,10,5,true,true)

def hulls (w : World) := (centers w).map (fun z => (z.start,z.stop,z.zZone.hull.lo,z.zZone.hull.hi))
theorem selection (w : World) : hulls w = (match w with
    | .touch => [(0,3,45,52),(4,7,28,32),(8,11,21,28),(12,15,16,20)]
    | .gap => [(0,3,45,52),(4,7,30,34),(8,11,21,28),(12,15,16,20)]
    | .wide => [(0,3,45,52),(4,7,30,34),(8,19,29/2,28)]) := by cases w <;> decide +kernel

theorem consumed (w : World) (r : Route) :
    read? w r = some (book w r) ∧ (book w r).steps = steps w ∧ (book w r).marks = marks w r ∧
    (book w r).origin = lastMark w ∧ (book w r).ledger.centers = centers w ∧
    (book w r).closingDir? (lastMark w-1) = some .down ∧ (book w r).prices? (lastMark w-1) = some (19,14) ∧
    (book w r).ledger.completed.map (fun b => (b.first,b.stop)) = (marks w r).zip (marks w r).tail ∧
    forceRead w r = some (expectedWindow w) := by
  constructor
  · exact (Option.some_get _).symm
  · cases w <;> cases r <;> decide +kernel

theorem splitBoth (w : World) (short : w ≠ .wide) :
    (book w .split).ledger.completed.map classifyTrend = [some .downtrend,some .downtrend] ∧
    answer w .split = true := by cases w <;> first | contradiction | decide +kernel
theorem touchDisables :
    (book .touch .join).ledger.completed.map classifyTrend = [none] ∧ answer .touch .join = false := by
  decide +kernel
theorem gapPreserves :
    (book .gap .join).ledger.completed.map classifyTrend = [some .downtrend] ∧ answer .gap .join = true := by
  decide +kernel
theorem typedCounter :
    (book .wide .split).ledger.completed.map classifyTrend = [some .downtrend,some .consolidation] ∧
    (book .wide .join).ledger.completed.map classifyTrend = [some .downtrend] ∧
    answer .wide .split = false ∧ answer .wide .join = true := by decide +kernel
end CutBridge
