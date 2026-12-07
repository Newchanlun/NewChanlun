module
public import BlindN
public import Active
@[expose] public section
namespace Compare
open Chan.Defs.Signal Chan.Defs.Alt Chan.Proofs.RhythmTimelineBasics
variable {P : Type _} [LinearOrder P]
def toN : RhythmPolicy → N.RhythmPolicy
  | .latestPoint => .latestPoint | .latestActive => .latestActive
def toF : N.RhythmPolicy → RhythmPolicy
  | .latestPoint => .latestPoint | .latestActive => .latestActive
theorem invF (p) : toF (toN p) = p := by cases p <;> rfl
theorem invN (p) : toN (toF p) = p := by cases p <;> rfl
variable (d : Decomposition P) (j : StrengthJudge P)
theorem reset (k) : Decomposition.reorigin? d k = N.Decomposition.reorigin? d k := rfl
theorem point (s k) : N.firstPointAt d j s k = firstPointAt d j s k := by
  unfold firstPointAt N.firstPointAt
  rw [reset]
  cases N.Decomposition.reorigin? d k <;> rfl
theorem oa (k c) :
    (match N.Decomposition.reorigin? d k with
    | none => false | some e => inConstruction e j .up c || inConstruction e j .down c) = originActive d j k c := by
  unfold originActive
  rw [reset]; cases N.Decomposition.reorigin? d k <;> rfl
theorem anchors (p c) : rhythmAnchor? p d j c = N.rhythmAnchor? (toN p) d j c := by
  by_cases hc : d.steps.length < c
  · simp [rhythmAnchor?,N.rhythmAnchor?,hc]
  cases p
  · simp [rhythmAnchor?,N.rhythmAnchor?,hc,toN,point,List.getLast?_filter]
  let xs := List.range (c+1)
  let act := fun k => originActive d j k c
  let pt := fun k => firstPointAt d j .up k || firstPointAt d j .down k
  have hf : (xs.filter pt).filter act = xs.filter act := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro k _
    cases hk : act k with
    | false => simp [hk]
    | true =>
      have hh := R.liveHit d j hk
      simp_all [pt,R.hit]
  simp only [rhythmAnchor?,N.rhythmAnchor?,hc,ite_false,point,oa,toN]
  let na := fun k => match N.Decomposition.reorigin? d k with
    | none => false | some e => inConstruction e j .up c || inConstruction e j .down c
  have same : na = act := funext (fun k => oa d j k c)
  change (xs.reverse.find? act).or (xs.reverse.find? pt) = (match ((xs.filter pt).filter na).getLast? with | some k => some k | none => (xs.filter pt).getLast?)
  rw [same,hf]; simp only [List.getLast?_filter]
  cases xs.reverse.find? act <;> rfl
theorem stages (p c) : rhythmTimeline? p d j c = N.rhythmTimeline? (toN p) d j c := by
  unfold rhythmTimeline? N.rhythmTimeline?
  rw [anchors]
  cases N.rhythmAnchor? (toN p) d j c with
  | none => rfl
  | some k => simp only [Option.bind_some,reset]; cases N.Decomposition.reorigin? d k <;> rfl
end Compare
