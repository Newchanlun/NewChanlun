module
public import Tape
public import TargetLaw
public import ChanLab.Proved.Tower.Prefix
public import ChanLab.Proved.Signal.Certifier

@[expose] public section
namespace Target038
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics
open ChanLab.Signal ChanLab.Tower CutBridge
open Chan.Audit.Separation.Fm82SecondBuy (sampleRule amplitude)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def B := base .wide
def prices := quotes .wide
def sub : BlockRule.{0} := carryNineRule CarryNineParams.default
def emitRows : List (List Nat) := [[0,8,17,28],[0,28]]
def settled (p : Policy) : LevelTower (rule p 1 sub) .firstSegment B :=
  ⟨⟨[⟨[0,8,17,28],by decide +kernel,by decide +kernel,by decide +kernel⟩,
      ⟨[0,28],by decide +kernel,by decide +kernel,by decide +kernel⟩],by decide +kernel⟩,
    by decide +kernel,by decide +kernel⟩
def J := divJudge amplitude .strict prices

/-- 取塔实际层坐标。只有原 K 界真在目标层行内才取账；不把未映射的原 K 拍号传给信号函数。 -/
def localAt? {r : BlockRule.{0}} {b : AltSeq ℚ} (t : LevelTower r .firstSegment b)
    (raw : Nat) : Option Nat := do
  let (stages,_) ← t.stages?
  let (stage,marks) ← stages[1]?
  let localCut := stage.raw.idxOf raw
  guard (stage.raw[localCut]? = some raw ∧ localCut ∈ marks.tail)
  return localCut

def atRaw? {r : BlockRule.{0}} {b : AltSeq ℚ} (t : LevelTower r .firstSegment b)
    (raw : Nat) (pol : CenterPolicy := .maxExt) : Option (Decomposition ℚ) :=
  match localAt? t raw with
  | none => none
  | some i => Decomposition.ofTowerStage? t 1 (certifyStage pol r 1 i)

def brief {r : BlockRule.{0}} {b : AltSeq ℚ} (t : LevelTower r .firstSegment b)
    (raw : Nat) : Option (Nat × List (Nat × Nat × List (Nat × Nat)) × ℚ × Bool) :=
  match atRaw? t raw with
  | none => none
  | some d => do
    let (_,px) ← d.prices? (d.origin-1)
    let blocks := (d.ledger.completed.filter fun b => b.stop == d.origin).map fun k => (k.first,k.stop,k.centers.map fun z => (z.start,z.stop))
    return (d.origin,blocks,px,isFirstBuy d J d.origin)

theorem hasSettledBook (p : Policy) :
    ValidDecomp (settled p) = true ∧
    (atRaw? (settled p) 28).isSome = true ∧ (atRaw? (settled p) 180).isSome = false ∧
    (atRaw? (settled p) 28).any (fun d =>
      decide (d.depth = 1 ∧ d.origin = 3 ∧ d.marks = [0,3] ∧
        d.ledger.completed.map classifyTrend = [some .consolidation] ∧ isFirstBuy d J 3 = false)) = true := by
  cases p <;> decide +kernel

/-- 同源上次提交的力度为真，列入比较时保持原来的后一段与历史，不拿新塔的三个局部段充作旧比较窗。 -/
def oldPriceWindows : Option (ℚ × ℚ × ℚ × ℚ) := do
  return (← prices[63]?,← prices[72]?,← prices[171]?,← prices[180]?)
theorem sameQuotes : oldPriceWindows = some (33,15,19,14) ∧ prices[181]? = some 15 := by decide +kernel

end Target038
