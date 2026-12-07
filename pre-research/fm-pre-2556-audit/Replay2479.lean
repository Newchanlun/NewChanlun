import Part2InternalBranch
namespace Audit2556.Replay2479
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Proofs.RealEndpoints
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
def anySeededRule : BlockRule.{0} where
  rank _ xs _ i j :=
    if i + 3 ≤ j ∧ j ≤ xs.length ∧ (List.range (j - i - 2)).any (fun n => Center.CanSeedCenter xs (i + n))
    then some 0 else none
  confirmed _ _ _ _ _ := false

def idPotential : CausalPotential := ⟨fun _ x => x⟩




def hW1 : List ℚ := [0, 1, 0, 1, 5, 4, 5, 4, 9, 7, 9, 7, 10]
def tailW1 : List ℚ := [5, 6, 5, 6]
def fullW1 : List ℚ := hW1 ++ tailW1


def specW1 : ForceSpec :=
  ⟨⟨⟨7, 8, by decide⟩, ⟨11, 12, by decide⟩, none, by decide⟩,
    idPotential, .endpointDiff, .interiorOnly⟩


def steps0_hW1 : List (Seg ℚ) :=
  [ Research2556.Part2.mkSeg2 .up 4 9 4 9 7 8 (by decide) (by decide) (by decide) (by decide),
    Research2556.Part2.mkSeg2 .down 7 9 9 7 8 9 (by decide) (by decide) (by decide) (by decide),
    Research2556.Part2.mkSeg2 .up 7 9 7 9 9 10 (by decide) (by decide) (by decide) (by decide),
    Research2556.Part2.mkSeg2 .down 7 9 9 7 10 11 (by decide) (by decide) (by decide) (by decide) ]

def z0_W1 : Center ℚ :=
  ⟨1, steps0_hW1[1]'(by decide), steps0_hW1[2]'(by decide), steps0_hW1[3]'(by decide), [],
    by decide, by intro s hs; simp at hs⟩

def ledger0_hW1 : StageLedger anySeededRule 0 steps0_hW1 [0] where
  validMarks := by decide
  price := fun i => DirectedEndpoints.fromSeg steps0_hW1[i.val]
  legal := by decide
  completed := []
  aligned := rfl
  centers := [z0_W1]
  chronological := by decide
  actual := by intro z hz; simp at hz; subst hz; decide
  respectsCuts := by intro z hz j hj; simp at hz hj; subst hz; subst hj; decide
  accounts := by intro b hb; simp at hb
  origin := 0
  originBounded := by decide

def frame0_hW1 : DivFrame anySeededRule 0 hW1 where
  stage := ⟨0, anySeededRule, steps0_hW1, [0], ledger0_hW1, fun i => steps0_hW1[i]?.map Seg.dir, fun _ _ => rfl⟩
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
  chronological := by decide
  opened := some 11
  boundary := by intro j hj; simp at hj; subst hj; constructor; · decide
                 · dsimp [steps0_hW1, List.getLast?]; decide


def steps0_fullW1 : List (Seg ℚ) :=
  steps0_hW1 ++
  [ Research2556.Part2.mkSeg2 .up 7 10 7 10 11 12 (by decide) (by decide) (by decide) (by decide),
    Research2556.Part2.mkSeg2 .down 5 10 10 5 12 13 (by decide) (by decide) (by decide) (by decide),
    Research2556.Part2.mkSeg2 .up 5 6 5 6 13 14 (by decide) (by decide) (by decide) (by decide) ]

def z0_ext_W1 : Center ℚ :=
  ⟨1, steps0_fullW1[1]'(by decide), steps0_fullW1[2]'(by decide), steps0_fullW1[3]'(by decide),
    [steps0_fullW1[4]'(by decide), steps0_fullW1[5]'(by decide)],
    by decide,
    by intro s hs; simp at hs; rcases hs with rfl | rfl <;> decide⟩

def ledger0_fullW1 : StageLedger anySeededRule 0 steps0_fullW1 [0] where
  validMarks := by decide
  price := fun i => DirectedEndpoints.fromSeg steps0_fullW1[i.val]
  legal := by decide
  completed := []
  aligned := rfl
  centers := [z0_ext_W1]
  chronological := by decide
  actual := by intro z hz; simp at hz; subst hz; decide
  respectsCuts := by intro z hz j hj; simp at hz hj; subst hz; subst hj; decide
  accounts := by intro b hb; simp at hb
  origin := 0
  originBounded := by decide

def frame0_fullW1 : DivFrame anySeededRule 0 fullW1 where
  stage := ⟨0, anySeededRule, steps0_fullW1, [0], ledger0_fullW1,
    fun i => steps0_fullW1[i]?.map Seg.dir, fun _ _ => rfl⟩
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
    | ⟨4, _⟩ => decide +revert
    | ⟨5, _⟩ => decide +revert
    | ⟨6, _⟩ => decide +revert
  chronological := by decide
  opened := none
  boundary := by intro j hj; simp at hj


def steps1_hW1 : List (Seg ℚ) :=
  [ Research2556.Part2.mkSeg2 .up 0 1 0 1 0 1 (by decide) (by decide) (by decide) (by decide),
    Research2556.Part2.mkSeg2 .down 0 1 1 0 1 2 (by decide) (by decide) (by decide) (by decide),
    Research2556.Part2.mkSeg2 .up 0 1 0 1 2 3 (by decide) (by decide) (by decide) (by decide),
    Research2556.Part2.mkSeg2 .up 1 5 1 5 3 4 (by decide) (by decide) (by decide) (by decide),
    Research2556.Part2.mkSeg2 .down 4 5 5 4 4 5 (by decide) (by decide) (by decide) (by decide),
    Research2556.Part2.mkSeg2 .up 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide),
    Research2556.Part2.mkSeg2 .down 4 5 5 4 6 7 (by decide) (by decide) (by decide) (by decide) ]

def zA_W1 : Center ℚ :=
  ⟨0, steps1_hW1[0]'(by decide), steps1_hW1[1]'(by decide), steps1_hW1[2]'(by decide), [],
    by decide, by intro s hs; simp at hs⟩

def zB_W1 : Center ℚ :=
  ⟨4, steps1_hW1[4]'(by decide), steps1_hW1[5]'(by decide), steps1_hW1[6]'(by decide), [],
    by decide, by intro s hs; simp at hs⟩

def ledger1_hW1 : StageLedger anySeededRule 1 steps1_hW1 [0] where
  validMarks := by decide
  price := fun i => DirectedEndpoints.fromSeg steps1_hW1[i.val]
  legal := by decide
  completed := []
  aligned := rfl
  centers := [zA_W1, zB_W1]
  chronological := by decide
  actual := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> decide
  respectsCuts := by intro z hz j hj; simp at hz hj; subst hj; rcases hz with rfl | rfl <;> decide
  accounts := by intro b hb; simp at hb
  origin := 0
  originBounded := by decide

def frame1_hW1 : DivFrame anySeededRule 1 hW1 where
  stage := ⟨1, anySeededRule, steps1_hW1, [0], ledger1_hW1,
    fun i => steps1_hW1[i]?.map Seg.dir, fun h => by simp at h⟩
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
    | ⟨4, _⟩ => decide +revert
    | ⟨5, _⟩ => decide +revert
    | ⟨6, _⟩ => decide +revert
  chronological := by decide
  opened := some 7
  boundary := by intro j hj; simp at hj; subst hj; constructor; · decide
                 · dsimp [steps1_hW1, List.getLast?]; decide


def steps1_fullW1 : List (Seg ℚ) :=
  steps1_hW1 ++
  [ Research2556.Part2.mkSeg2 .up 4 10 4 10 7 12 (by decide) (by decide) (by decide) (by decide),
    Research2556.Part2.mkSeg2 .down 5 10 10 5 12 13 (by decide) (by decide) (by decide) (by decide),
    Research2556.Part2.mkSeg2 .up 5 6 5 6 13 14 (by decide) (by decide) (by decide) (by decide),
    Research2556.Part2.mkSeg2 .down 5 6 6 5 14 15 (by decide) (by decide) (by decide) (by decide) ]

def zC_W1 : Center ℚ :=
  ⟨8, steps1_fullW1[8]'(by decide), steps1_fullW1[9]'(by decide), steps1_fullW1[10]'(by decide), [],
    by decide, by intro s hs; simp at hs⟩

def finA_W1 : Finished steps1_fullW1 where
  first := 0
  stop := 8
  bounded := by decide
  centers := [zA_W1, zB_W1]
  inside := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> decide
  ordered := by decide
  accounted := by
    intro i hi hge hle hseed
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp at hi; omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def finB_W1 : Finished steps1_fullW1 where
  first := 8
  stop := 11
  bounded := by decide
  centers := [zC_W1]
  inside := by intro z hz; simp at hz; subst hz; decide
  ordered := by decide
  accounted := by
    intro i hi hge hle hseed
    have : i = 8 := by simp at hi; omega
    subst this; decide

def ledger1_fullW1 : StageLedger anySeededRule 1 steps1_fullW1 [0, 8, 11] where
  validMarks := by decide
  price := fun i => DirectedEndpoints.fromSeg steps1_fullW1[i.val]
  legal := by
    intro p hp
    simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.zipIdx_cons,
      List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide
  completed := [finA_W1, finB_W1]
  aligned := rfl
  centers := [zA_W1, zB_W1, zC_W1]
  chronological := by decide
  actual := by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> decide
  respectsCuts := by
    intro z hz j hj
    simp at hz hj
    rcases hz with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> decide
  accounts := by intro b hb; simp at hb; rcases hb with rfl | rfl <;> decide
  origin := 0
  originBounded := by decide

def frame1_fullW1 : DivFrame anySeededRule 1 fullW1 where
  stage := ⟨1, anySeededRule, steps1_fullW1, [0, 8, 11], ledger1_fullW1,
    fun i => steps1_fullW1[i]?.map Seg.dir, fun h => by simp at h⟩
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
    | ⟨4, _⟩ => decide +revert
    | ⟨5, _⟩ => decide +revert
    | ⟨6, _⟩ => decide +revert
    | ⟨7, _⟩ => decide +revert
    | ⟨8, _⟩ => decide +revert
    | ⟨9, _⟩ => decide +revert
    | ⟨10, _⟩ => decide +revert
  chronological := by decide
  opened := none
  boundary := by intro j hj; simp at hj

def analyseW1 : DivAnalysis anySeededRule := fun depth h =>
  if h0 : depth = 0 ∧ h = hW1 then some (h0.1 ▸ h0.2 ▸ frame0_hW1)
  else if h0f : depth = 0 ∧ h = fullW1 then some (h0f.1 ▸ h0f.2 ▸ frame0_fullW1)
  else if h1 : depth = 1 ∧ h = hW1 then some (h1.1 ▸ h1.2 ▸ frame1_hW1)
  else if h1f : depth = 1 ∧ h = fullW1 then some (h1f.1 ▸ h1f.2 ▸ frame1_fullW1)
  else none


theorem wit_C3_smallDiv_not_implies_reverseThird :
    SmallDivTriggersBigTurn anySeededRule analyseW1 0 1 0 12 hW1 tailW1 .up specW1 .strict = true ∧
    trendEndClassify anySeededRule analyseW1 1 0 hW1 tailW1 .up specW1 .strict .reverseThird = false ∧
    (analyseW1 1 hW1).isSome = true ∧ (analyseW1 1 fullW1).isSome = true ∧
    (analyseW1 0 hW1).isSome = true ∧ (analyseW1 0 fullW1).isSome = true := by
  decide +kernel




def hW3 : List ℚ := hW1
def tailW3 : List ℚ := [2, 3, 2, 3]
def fullW3 : List ℚ := hW3 ++ tailW3

def steps0_fullW3 : List (Seg ℚ) :=
  steps0_hW1 ++
  [ Research2556.Part2.mkSeg2 .up 7 10 7 10 11 12 (by decide) (by decide) (by decide) (by decide),
    Research2556.Part2.mkSeg2 .down 2 10 10 2 12 13 (by decide) (by decide) (by decide) (by decide),
    Research2556.Part2.mkSeg2 .up 2 3 2 3 13 14 (by decide) (by decide) (by decide) (by decide) ]

def z0_ext_W3 : Center ℚ :=
  ⟨1, steps0_fullW3[1]'(by decide), steps0_fullW3[2]'(by decide), steps0_fullW3[3]'(by decide),
    [steps0_fullW3[4]'(by decide), steps0_fullW3[5]'(by decide)],
    by decide,
    by intro s hs; simp at hs; rcases hs with rfl | rfl <;> decide⟩

def ledger0_fullW3 : StageLedger anySeededRule 0 steps0_fullW3 [0] where
  validMarks := by decide
  price := fun i => DirectedEndpoints.fromSeg steps0_fullW3[i.val]
  legal := by decide
  completed := []
  aligned := rfl
  centers := [z0_ext_W3]
  chronological := by decide
  actual := by intro z hz; simp at hz; subst hz; decide
  respectsCuts := by intro z hz j hj; simp at hz hj; subst hz; subst hj; decide
  accounts := by intro b hb; simp at hb
  origin := 0
  originBounded := by decide

def frame0_fullW3 : DivFrame anySeededRule 0 fullW3 where
  stage := ⟨0, anySeededRule, steps0_fullW3, [0], ledger0_fullW3,
    fun i => steps0_fullW3[i]?.map Seg.dir, fun _ _ => rfl⟩
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
    | ⟨4, _⟩ => decide +revert
    | ⟨5, _⟩ => decide +revert
    | ⟨6, _⟩ => decide +revert
  chronological := by decide
  opened := none
  boundary := by intro j hj; simp at hj


def steps1_fullW3 : List (Seg ℚ) :=
  steps1_hW1 ++
  [ Research2556.Part2.mkSeg2 .down 2 10 4 2 7 13 (by decide) (by decide) (by decide) (by decide),
    Research2556.Part2.mkSeg2 .up 2 3 2 3 13 14 (by decide) (by decide) (by decide) (by decide),
    Research2556.Part2.mkSeg2 .down 2 3 3 2 14 15 (by decide) (by decide) (by decide) (by decide),
    Research2556.Part2.mkSeg2 .up 2 3 2 3 15 16 (by decide) (by decide) (by decide) (by decide) ]

def zB_ext_W3 : Center ℚ :=
  ⟨4, steps1_fullW3[4]'(by decide), steps1_fullW3[5]'(by decide), steps1_fullW3[6]'(by decide),
    [steps1_fullW3[7]'(by decide)],
    by decide,
    by intro s hs; simp at hs; subst hs; decide⟩

def zC_W3 : Center ℚ :=
  ⟨8, steps1_fullW3[8]'(by decide), steps1_fullW3[9]'(by decide), steps1_fullW3[10]'(by decide), [],
    by decide, by intro s hs; simp at hs⟩

def finA_W3 : Finished steps1_fullW3 where
  first := 0
  stop := 8
  bounded := by decide
  centers := [zA_W1, zB_ext_W3]
  inside := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> decide
  ordered := by decide
  accounted := by
    intro i hi hge hle hseed
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp at hi; omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def finB_W3 : Finished steps1_fullW3 where
  first := 8
  stop := 11
  bounded := by decide
  centers := [zC_W3]
  inside := by intro z hz; simp at hz; subst hz; decide
  ordered := by decide
  accounted := by
    intro i hi hge hle hseed
    have : i = 8 := by simp at hi; omega
    subst this; decide

def ledger1_fullW3 : StageLedger anySeededRule 1 steps1_fullW3 [0, 8, 11] where
  validMarks := by decide
  price := fun i => DirectedEndpoints.fromSeg steps1_fullW3[i.val]
  legal := by
    intro p hp
    simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.zipIdx_cons,
      List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide
  completed := [finA_W3, finB_W3]
  aligned := rfl
  centers := [zA_W1, zB_ext_W3, zC_W3]
  chronological := by decide
  actual := by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> decide
  respectsCuts := by
    intro z hz j hj
    simp at hz hj
    rcases hz with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> decide
  accounts := by intro b hb; simp at hb; rcases hb with rfl | rfl <;> decide
  origin := 0
  originBounded := by decide

def frame1_fullW3 : DivFrame anySeededRule 1 fullW3 where
  stage := ⟨1, anySeededRule, steps1_fullW3, [0, 8, 11], ledger1_fullW3,
    fun i => steps1_fullW3[i]?.map Seg.dir, fun h => by simp at h⟩
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
    | ⟨4, _⟩ => decide +revert
    | ⟨5, _⟩ => decide +revert
    | ⟨6, _⟩ => decide +revert
    | ⟨7, _⟩ => decide +revert
    | ⟨8, _⟩ => decide +revert
    | ⟨9, _⟩ => decide +revert
    | ⟨10, _⟩ => decide +revert
  chronological := by decide
  opened := none
  boundary := by intro j hj; simp at hj

def analyseW3 : DivAnalysis anySeededRule := fun depth h =>
  if h0 : depth = 0 ∧ h = hW3 then some (h0.1 ▸ h0.2 ▸ frame0_hW1)
  else if h0f : depth = 0 ∧ h = fullW3 then some (h0f.1 ▸ h0f.2 ▸ frame0_fullW3)
  else if h1 : depth = 1 ∧ h = hW3 then some (h1.1 ▸ h1.2 ▸ frame1_hW1)
  else if h1f : depth = 1 ∧ h = fullW3 then some (h1f.1 ▸ h1f.2 ▸ frame1_fullW3)
  else none


theorem wit_C3_smallDiv_and_reverseThird_both_true :
    SmallDivTriggersBigTurn anySeededRule analyseW3 0 1 0 13 hW3 tailW3 .up specW1 .strict = true ∧
    trendEndClassify anySeededRule analyseW3 1 0 hW3 tailW3 .up specW1 .strict .reverseThird = true := by
  decide +kernel


def frame0_hW2_noDiv : DivFrame anySeededRule 0 hW3 where
  stage := frame0_hW1.stage
  atRule := rfl
  atDepth := rfl
  observed := frame0_hW1.observed
  chronological := frame0_hW1.chronological
  opened := none
  boundary := by intro j hj; simp at hj

def analyseW2 : DivAnalysis anySeededRule := fun depth h =>
  if h0 : depth = 0 ∧ h = hW3 then some (h0.1 ▸ h0.2 ▸ frame0_hW2_noDiv)
  else if h0f : depth = 0 ∧ h = fullW3 then some (h0f.1 ▸ h0f.2 ▸ frame0_fullW3)
  else if h1 : depth = 1 ∧ h = hW3 then some (h1.1 ▸ h1.2 ▸ frame1_hW1)
  else if h1f : depth = 1 ∧ h = fullW3 then some (h1f.1 ▸ h1f.2 ▸ frame1_fullW3)
  else none


theorem wit_C3_reverseThird_not_implies_smallDiv :
    trendEndClassify anySeededRule analyseW2 1 0 hW3 tailW3 .up specW1 .strict .reverseThird = true ∧
    (∀ small turn, SmallDivTriggersBigTurn anySeededRule analyseW2 small 1 0 turn hW3 tailW3 .up specW1 .strict = false) ∧
    (analyseW2 0 hW3).isSome = true ∧ (analyseW2 0 fullW3).isSome = true := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  intro small turn
  by_cases hs : small < 1
  · have hs0 : small = 0 := by omega
    subst hs0
    unfold SmallDivTriggersBigTurn
    have hno : (List.range tailW3.length).any (fun n =>
        DivConfirmed anySeededRule analyseW2 0 0 hW3 (tailW3.take (n + 1)) .up specW1 .strict) = false := by
      decide +kernel
    simp [hno]
  · simp [SmallDivTriggersBigTurn, hs]


theorem replayB4 :
    (Research2556.Part2.confirmedCaseWith .prevStop anySeededRule analyseW1 1 0 hW1 tailW1 .up specW1 .strict != some .reverseThird) = true ∧
    Research2556.Part2.confirmedCaseWith .prevStop anySeededRule analyseW3 1 0 hW3 tailW3 .up specW1 .strict = some .reverseThird ∧
    Research2556.Part2.confirmedCaseWith .prevStop anySeededRule analyseW2 1 0 hW3 tailW3 .up specW1 .strict = some .reverseThird := by decide +kernel
#print axioms replayB4
end Audit2556.Replay2479
