import ChanExplore.Lesson81
import Chan.Defs.Base.Instance

namespace FM33.Lesson81
open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
variable {P : Type _} [LinearOrder P]

structure ProbeState (P : Type _) [LinearOrder P] where
  u : List (FeatureElem P)
  v : List (FeatureElem P)
  turned : Bool
  counter : Bool

structure ProbeStep (P : Type _) [LinearOrder P] where
  i : Nat
  price : P
  input : ProbeState P
  updated : ProbeState P
  crossed : Bool
  formed : Bool
  oldAtStep : Option SegTermKind
  newAtStep : Option SegTermKind

structure Probe (P : Type _) [LinearOrder P] where
  left : FeatureElem P
  first : FeatureElem P
  tip : P
  base : P
  steps : List (ProbeStep P)

-- Replay the active observer states through the first terminal event.
-- The singleton calls run the actual two observers on the journal's state at each pen.
def probeSteps (d : Dir) (tip base : P) (i : Nat) (prev : ProbeState P) :
    List (Pen P) → List (ProbeStep P)
  | [] => []
  | p :: tail =>
    let price := p.stop.pivot.extreme
    let e : FeatureElem P := ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩
    let u := if p.dir ≠ d then pushFeature d e prev.u else prev.u
    let v := if p.dir = d then pushFeature d.flip e prev.v else prev.v
    let turned := prev.turned || (match u.reverse with
      | m :: r :: _ => if d = .up then m.range.strictDown r.range else m.range.strictUp r.range
      | _ => false)
    let formed := recentFeatureTurn d.flip v
    let counter := prev.counter || formed
    let crossed := advances d tip price
    let oldAtStep := observeBreak d .secondFractal tip base i prev.u prev.v prev.turned prev.counter [p]
    let newAtStep := observeBreak81 d .secondFractal tip base i prev.u prev.v prev.turned prev.counter [p]
    let next := ⟨u,v,turned,counter⟩
    let step : ProbeStep P := ⟨i,price,prev,next,crossed,formed,oldAtStep,newAtStep⟩
    step :: (if crossed || newAtStep.isSome then [] else probeSteps d tip base (i+1) next tail)

-- Use just the second-kind gate and seed from segmentBreak; no continuation for noGap.
def probeSecond (d : Dir) (before after : List (Pen P)) : Option (Probe P) := do
  let l ← (stdFeatureSeq d (featureSeq d before)).getLast?
  let f :: s :: t :: rest := after | none
  guard (!decide (f.dir = d || s.dir ≠ d || t.dir = d || !decide (overlapsList f.range [s.range,t.range])))
  let tip := f.start.pivot.extreme
  let base := f.stop.pivot.extreme
  let leftTip := if d = .up then l.range.hi else l.range.lo
  guard (advances d leftTip tip)
  let i := before.length
  let m : FeatureElem P := ⟨f.range, ⟨i,i,Nat.le_refl _⟩⟩
  guard (decide (hasFeatureGap l m))
  return ⟨l,m,tip,base,probeSteps d tip base (i+1) ⟨[m],[],false,false⟩ (s :: t :: rest)⟩

def data (e : FeatureElem P) := (e.penSpan.first+1, e.penSpan.last+1, e.range.lo, e.range.hi)
def stateData (s : ProbeState P) := (s.u.map data, s.v.map data, s.turned, s.counter)

end FM33.Lesson81
