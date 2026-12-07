import Part1ExtremeRef
import Part2InternalBranch
namespace Audit2556
open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry
open Chan.Proofs.RealEndpoints Research2556.Part1
open Research2556.Part2 (ruleW mkSeg2)
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
def confirmedWholeEntry
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode) : Option TrendEndCase := do
  let some f := analyse depth h | none
  let some g := analyse depth (h ++ tail) | none
  let zs := sameScope f.stage since h.length
  guard (trendSide side zs && !tail.isEmpty)
  let z ← zs.getLast?
  let z' ← g.stage.ledger.centers.find? fun v =>
    decide (v.start = z.start ∧ v.a = z.a ∧ v.b = z.b ∧ v.c = z.c)
  let kind := match side with | .up => TrendKind.uptrend | .down => TrendKind.downtrend
  let finished ← g.stage.ledger.completed.find? fun b =>
    decide (b.first = since ∧ classifyTrend b = some kind ∧ b.centers.getLast? = some z')
  let endZ ← lastRaw? z'
  let w := spec.window.later
  if endZ ≤ w.first && g.stage.steps[finished.stop-1]?.any (fun s => s.source.last == w.last) &&
      TrendDiv rule analyse depth since h side spec mode &&
      DivConfirmed rule analyse depth since h tail side spec mode then return .divergentExit
  let opposite := side.flip
  let internalDiv := match zs.reverse with
    | _ :: prev :: _ =>
      let (entry, depart) := consolWindowPair f prev.stop side
      let merged := entry.bind fun ew => trendWindowOfDecomp? f.stage prev z ew.later
      (merged.toList ++ depart.toList).any (passes mode spec h side)
    | _ => false
  if w.last ≤ endZ && internalDiv &&
      [z'.stop - 1, z'.stop].any (fun i =>
        g.stage.steps[i]?.any fun s => h.length ≤ s.source.last &&
          leaveAt g.stage z' opposite i) then return .internalReversal
  let i ← z'.departureIndex? opposite g.stage.steps
  let retest ← g.stage.steps[i+1]?
  guard (h.length ≤ retest.source.last)
  return .reverseThird

namespace P25
def hEntryPre : List ℚ := [0, 3, 0, 3, 8, 15, 14, 20, 15, 28, 16, 25]
def hEntryExt1 : List ℚ := [0, 3, 0, 3, 8, 15, 14, 20, 15, 28, 16, 25, 10]
def s0 : Seg ℚ := mkSeg2 .up 0 3 0 3 0 1 (by decide) (by decide) (by decide) (by decide)
def s1 : Seg ℚ := mkSeg2 .down 0 3 3 0 1 2 (by decide) (by decide) (by decide) (by decide)
def s2 : Seg ℚ := mkSeg2 .up 0 3 0 3 2 3 (by decide) (by decide) (by decide) (by decide)
def s3 : Seg ℚ := mkSeg2 .up 3 8 3 8 3 4 (by decide) (by decide) (by decide) (by decide)
def s4 : Seg ℚ := mkSeg2 .down 14 15 15 14 5 6 (by decide) (by decide) (by decide) (by decide)
def s5 : Seg ℚ := mkSeg2 .up 14 20 14 20 6 7 (by decide) (by decide) (by decide) (by decide)
def s6 : Seg ℚ := mkSeg2 .down 15 20 20 15 7 8 (by decide) (by decide) (by decide) (by decide)
def s7 : Seg ℚ := mkSeg2 .up 15 28 15 28 8 9 (by decide) (by decide) (by decide) (by decide)
def s8 : Seg ℚ := mkSeg2 .down 16 28 28 16 9 10 (by decide) (by decide) (by decide) (by decide)
def s9 : Seg ℚ := mkSeg2 .up 16 25 16 25 10 11 (by decide) (by decide) (by decide) (by decide)
def s10 : Seg ℚ := mkSeg2 .down 10 25 25 10 11 12 (by decide) (by decide) (by decide) (by decide)
def ePrev : Center ℚ := ⟨0, s0, s1, s2, [], by decide, by simp⟩
def eZ    : Center ℚ := ⟨6, s6, s7, s8, [], by decide, by simp⟩
def eZE   : Center ℚ := ⟨6, s6, s7, s8, [s9, s10], by decide, by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> decide⟩

def ePreSteps : List (Seg ℚ) := [s0, s1, s2, s3, s4, s5, s6, s7, s8]
def eExt1Steps : List (Seg ℚ) := [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]
def ePreStage : Decomposition ℚ where
  depth := 0
  rule := ruleW
  steps := ePreSteps
  marks := [0]
  closingDir? := fun i => ePreSteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg ePreSteps[i.val]
    legal := by simp
    completed := []
    aligned := rfl
    centers := [ePrev, eZ]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> decide
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl <;> rcases hj with rfl <;> decide
    accounts := by simp
    origin := 0
    originBounded := by decide
  }

def ePreFrame : DivFrame ruleW 0 hEntryPre where
  stage := ePreStage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 9 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 10
  boundary := by
    intro j hj
    obtain rfl := Option.some.inj hj
    exact ⟨by decide, Or.inl (by decide)⟩

def eFin1 : Finished eExt1Steps where
  first := 0
  stop := 11
  bounded := by decide
  centers := [ePrev, eZE]
  inside := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> decide
  ordered := by decide
  accounted := by
    intro i _ _ hi seed
    change i + 3 ≤ 11 at hi
    have hh : i ≤ 8 := by omega
    interval_cases i <;> revert seed <;> decide +kernel

def eExt1Stage : Decomposition ℚ where
  depth := 0
  rule := ruleW
  steps := eExt1Steps
  marks := [0, 11]
  closingDir? := fun i => eExt1Steps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg eExt1Steps[i.val]
    legal := by intro _ _; rfl
    completed := [eFin1]
    aligned := rfl
    centers := [ePrev, eZE]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> decide
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
    accounts := by
      intro b hb
      obtain rfl := List.mem_singleton.mp hb
      rfl
    origin := 0
    originBounded := by decide
  }

def eExt1Frame : DivFrame ruleW 0 hEntryExt1 where
  stage := eExt1Stage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 11 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; cases hj

def ana : DivAnalysis ruleW := fun k h =>
  if hk : k = 0 then
    if h1 : h = hEntryPre then some (hk ▸ h1 ▸ ePreFrame)
    else if h2 : h = hEntryExt1 then some (hk ▸ h2 ▸ eExt1Frame) else none
  else none
def spec (a : Span) (ha : a.last ≤ 10) : ForceSpec :=
  ⟨⟨a, ⟨10,11,by decide⟩, none, ha⟩, ⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩
def entire := spec ⟨3,7,by decide⟩ (by decide)
def single := spec ⟨6,7,by decide⟩ (by decide)
theorem realTrendSeparation :
    (trendWindow? ePreFrame 0 .up).any (fun w =>
      w.earlier == entire.window.earlier && w.later == entire.window.later &&
      passesWith .earlierOnly 0 .strict entire hEntryPre .up w &&
      !passesWith .betweenSegments 0 .strict entire hEntryPre .up w) = true := by decide +kernel
theorem multiConnection :
    (consolWindowPair ePreFrame ePrev.stop .up).1.any (fun w =>
      w.earlier == single.window.earlier && !passes .strict single hEntryPre .up w &&
      (trendWindowOfDecomp? ePreStage ePrev eZ w.later).any
       (fun whole => passes .strict entire hEntryPre .up whole)) = true ∧
    Research2556.Part2.confirmedCaseWith .prevStop ruleW ana 0 0 hEntryPre [10] .up single .strict = none ∧
    Research2556.Part2.confirmedCaseWith .prevStop ruleW ana 0 0 hEntryPre [10] .up entire .strict = none := by decide +kernel
theorem wholeEntryInternal :
    confirmedWholeEntry ruleW ana 0 0 hEntryPre [10] .up entire .strict = some .internalReversal := by decide +kernel
end P25
namespace P21
def hEntryPre : List ℚ := [0, 3, 0, 3, 8, 15, 14, 20, 15, 28, 16, 21]
def hEntryExt1 : List ℚ := [0, 3, 0, 3, 8, 15, 14, 20, 15, 28, 16, 21, 10]
def s0 : Seg ℚ := mkSeg2 .up 0 3 0 3 0 1 (by decide) (by decide) (by decide) (by decide)
def s1 : Seg ℚ := mkSeg2 .down 0 3 3 0 1 2 (by decide) (by decide) (by decide) (by decide)
def s2 : Seg ℚ := mkSeg2 .up 0 3 0 3 2 3 (by decide) (by decide) (by decide) (by decide)
def s3 : Seg ℚ := mkSeg2 .up 3 8 3 8 3 4 (by decide) (by decide) (by decide) (by decide)
def s4 : Seg ℚ := mkSeg2 .down 14 15 15 14 5 6 (by decide) (by decide) (by decide) (by decide)
def s5 : Seg ℚ := mkSeg2 .up 14 20 14 20 6 7 (by decide) (by decide) (by decide) (by decide)
def s6 : Seg ℚ := mkSeg2 .down 15 20 20 15 7 8 (by decide) (by decide) (by decide) (by decide)
def s7 : Seg ℚ := mkSeg2 .up 15 28 15 28 8 9 (by decide) (by decide) (by decide) (by decide)
def s8 : Seg ℚ := mkSeg2 .down 16 28 28 16 9 10 (by decide) (by decide) (by decide) (by decide)
def s9 : Seg ℚ := mkSeg2 .up 16 21 16 21 10 11 (by decide) (by decide) (by decide) (by decide)
def s10 : Seg ℚ := mkSeg2 .down 10 21 21 10 11 12 (by decide) (by decide) (by decide) (by decide)
def ePrev : Center ℚ := ⟨0, s0, s1, s2, [], by decide, by simp⟩
def eZ    : Center ℚ := ⟨6, s6, s7, s8, [], by decide, by simp⟩
def eZE   : Center ℚ := ⟨6, s6, s7, s8, [s9, s10], by decide, by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> decide⟩

def ePreSteps : List (Seg ℚ) := [s0, s1, s2, s3, s4, s5, s6, s7, s8]
def eExt1Steps : List (Seg ℚ) := [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]
def ePreStage : Decomposition ℚ where
  depth := 0
  rule := ruleW
  steps := ePreSteps
  marks := [0]
  closingDir? := fun i => ePreSteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg ePreSteps[i.val]
    legal := by simp
    completed := []
    aligned := rfl
    centers := [ePrev, eZ]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> decide
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl <;> rcases hj with rfl <;> decide
    accounts := by simp
    origin := 0
    originBounded := by decide
  }

def ePreFrame : DivFrame ruleW 0 hEntryPre where
  stage := ePreStage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 9 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 10
  boundary := by
    intro j hj
    obtain rfl := Option.some.inj hj
    exact ⟨by decide, Or.inl (by decide)⟩

def eFin1 : Finished eExt1Steps where
  first := 0
  stop := 11
  bounded := by decide
  centers := [ePrev, eZE]
  inside := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> decide
  ordered := by decide
  accounted := by
    intro i _ _ hi seed
    change i + 3 ≤ 11 at hi
    have hh : i ≤ 8 := by omega
    interval_cases i <;> revert seed <;> decide +kernel

def eExt1Stage : Decomposition ℚ where
  depth := 0
  rule := ruleW
  steps := eExt1Steps
  marks := [0, 11]
  closingDir? := fun i => eExt1Steps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg eExt1Steps[i.val]
    legal := by intro _ _; rfl
    completed := [eFin1]
    aligned := rfl
    centers := [ePrev, eZE]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> decide
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
    accounts := by
      intro b hb
      obtain rfl := List.mem_singleton.mp hb
      rfl
    origin := 0
    originBounded := by decide
  }

def eExt1Frame : DivFrame ruleW 0 hEntryExt1 where
  stage := eExt1Stage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 11 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; cases hj

def ana : DivAnalysis ruleW := fun k h =>
  if hk : k = 0 then
    if h1 : h = hEntryPre then some (hk ▸ h1 ▸ ePreFrame)
    else if h2 : h = hEntryExt1 then some (hk ▸ h2 ▸ eExt1Frame) else none
  else none
def spec (a : Span) (ha : a.last ≤ 10) : ForceSpec :=
  ⟨⟨a, ⟨10,11,by decide⟩, none, ha⟩, ⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩
def entire := spec ⟨3,7,by decide⟩ (by decide)
def single := spec ⟨6,7,by decide⟩ (by decide)
theorem entryRefChanges :
    Research2556.Part2.confirmedCaseWith .prevStop ruleW ana 0 0 hEntryPre [10] .up single .strict = some .internalReversal ∧
    (consolWindowPair ePreFrame ePrev.stop .up).1.any (fun w =>
      passesWith .earlierOnly 0 .strict single hEntryPre .up w &&
      !passesWith .betweenSegments 0 .strict single hEntryPre .up w &&
      !passesWith .earlierAndCover 0 .strict single hEntryPre .up w &&
      !passesWith .sinceTrendStart 0 .strict single hEntryPre .up w) = true ∧
    (consolWindowPair ePreFrame ePrev.stop .up).2.any (passes .strict single hEntryPre .up) = false := by decide +kernel
end P21
namespace Poly
def h : List ℚ := [0,10,8,25,18,22,18,19]
def t0 : Seg ℚ := mkSeg2 .up 0 10 0 10 0 1 (by decide) (by decide) (by decide) (by decide)
def t1 : Seg ℚ := mkSeg2 .down 8 10 10 8 1 2 (by decide) (by decide) (by decide) (by decide)
def t2 : Seg ℚ := mkSeg2 .up 8 25 8 25 2 3 (by decide) (by decide) (by decide) (by decide)
def t3 : Seg ℚ := mkSeg2 .down 18 25 25 18 3 4 (by decide) (by decide) (by decide) (by decide)
def t4 : Seg ℚ := mkSeg2 .up 18 22 18 22 4 5 (by decide) (by decide) (by decide) (by decide)
def t5 : Seg ℚ := mkSeg2 .down 18 22 22 18 5 6 (by decide) (by decide) (by decide) (by decide)
def t6 : Seg ℚ := mkSeg2 .up 18 19 18 19 6 7 (by decide) (by decide) (by decide) (by decide)
def steps := [t0,t1,t2,t3,t4,t5,t6]
def z : Center ℚ := ⟨2,t2,t3,t4,[t5],by decide,by intro s hs; simp at hs; subst s; decide⟩
def w : ForceWindow := ⟨⟨0,2,by decide⟩,t6.source,some (⟨2,6,by decide⟩,z.core),by decide⟩
theorem alternatingJoined :
    (steps.zip steps.tail).all (fun (a,b) => a.dir != b.dir && a.exit == b.entry && a.source.last == b.source.first) = true ∧
    z.core = ⟨18,22,by decide⟩ ∧ progresses h w.earlier .up = true ∧ progresses h w.later .up = true ∧
    MakesNewExtreme h .up w.earlier w.later = true ∧ windowExtremeExitsCore h z .up w.later = false := by decide +kernel
#print axioms alternatingJoined
end Poly
#print axioms P25.realTrendSeparation
#print axioms P25.multiConnection
#print axioms P25.wholeEntryInternal
#print axioms P21.entryRefChanges
end Audit2556
