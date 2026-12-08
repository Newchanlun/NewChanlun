module

public import Chan.Defs.Dynamics.Divergence
public import Chan.Proofs.RealEndpoints

/-!
# FM-83 终结标签与小转大见证

价格、合法帧与 W1、W3、W2 的历史断言来自 #2479 在 #2556 独审后的重跑。
本归档仅依赖生产接口与端价证明，不从测试层倒向导入；保留测试层原回归。
-/

@[expose] public section

namespace Chan.Audit.Separation.Fm83Turn

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry Chan.Proofs.RealEndpoints


def mkSeg2 (d : Dir) (lo hi en ex : ℚ) (f l : Nat)
    (hle : lo ≤ hi) (hfl : f ≤ l) (hen : lo ≤ en ∧ en ≤ hi) (hex : lo ≤ ex ∧ ex ≤ hi) : Seg ℚ :=
  Seg.ofBounds d ⟨lo, hi, hle⟩ ⟨f, l, hfl⟩ en ex hen hex

/-- `rank` 只在 `i+3≤j≤xs.length` 且 [i,j) 内有可成核三段时给 `some 0`，否则给 `none`；`confirmed` 恒假。 -/
def anySeededRule : BlockRule.{0} where
  rank _ xs _ i j :=
    if i + 3 ≤ j ∧ j ≤ xs.length ∧ (List.range (j - i - 2)).any (fun n => Center.CanSeedCenter xs (i + n))
    then some 0 else none
  confirmed _ _ _ _ _ := false

/-- 恒等因果势。 -/
def idPotential : CausalPotential := ⟨fun _ x => x⟩

/-- W1 共享前缀价格序列。 -/
def hW1 : List ℚ := [0, 1, 0, 1, 5, 4, 5, 4, 9, 7, 9, 7, 10]
/-- W1 延拓后缀。 -/
def tailW1 : List ℚ := [5, 6, 5, 6]
/-- W1 完整价格序列。 -/
def fullW1 : List ℚ := hW1 ++ tailW1

/-- 小级别比较窗规格（前段 `[7, 8]`，后段 `[11, 12]`）。 -/
def specW1 : ForceSpec :=
  ⟨⟨⟨7, 8, by decide⟩, ⟨11, 12, by decide⟩, none, by decide⟩,
    idPotential, .endpointDiff, .interiorOnly⟩

/-- W1 层 0 前缀段表。 -/
def steps0_hW1 : List (Seg ℚ) :=
  [ mkSeg2 .up 4 9 4 9 7 8 (by decide) (by decide) (by decide) (by decide),
    mkSeg2 .down 7 9 9 7 8 9 (by decide) (by decide) (by decide) (by decide),
    mkSeg2 .up 7 9 7 9 9 10 (by decide) (by decide) (by decide) (by decide),
    mkSeg2 .down 7 9 9 7 10 11 (by decide) (by decide) (by decide) (by decide) ]

/-- W1 层 0 中枢。 -/
def z0_W1 : Center ℚ :=
  ⟨1, steps0_hW1[1]'(by decide), steps0_hW1[2]'(by decide), steps0_hW1[3]'(by decide), [],
    by decide, by intro s hs; simp at hs⟩

/-- W1 层 0 前缀账本。 -/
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

/-- W1 层 0 前缀合法帧。 -/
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

/-- W1 层 0 延拓段表。 -/
def steps0_fullW1 : List (Seg ℚ) :=
  steps0_hW1 ++
  [ mkSeg2 .up 7 10 7 10 11 12 (by decide) (by decide) (by decide) (by decide),
    mkSeg2 .down 5 10 10 5 12 13 (by decide) (by decide) (by decide) (by decide),
    mkSeg2 .up 5 6 5 6 13 14 (by decide) (by decide) (by decide) (by decide) ]

/-- W1 层 0 延拓中枢。 -/
def z0_ext_W1 : Center ℚ :=
  ⟨1, steps0_fullW1[1]'(by decide), steps0_fullW1[2]'(by decide), steps0_fullW1[3]'(by decide),
    [steps0_fullW1[4]'(by decide), steps0_fullW1[5]'(by decide)],
    by decide,
    by intro s hs; simp at hs; rcases hs with rfl | rfl <;> decide⟩

/-- W1 层 0 延拓账本。 -/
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

/-- W1 层 0 延拓合法帧。 -/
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

/-- W1 层 1 前缀段表。 -/
def steps1_hW1 : List (Seg ℚ) :=
  [ mkSeg2 .up 0 1 0 1 0 1 (by decide) (by decide) (by decide) (by decide),
    mkSeg2 .down 0 1 1 0 1 2 (by decide) (by decide) (by decide) (by decide),
    mkSeg2 .up 0 1 0 1 2 3 (by decide) (by decide) (by decide) (by decide),
    mkSeg2 .up 1 5 1 5 3 4 (by decide) (by decide) (by decide) (by decide),
    mkSeg2 .down 4 5 5 4 4 5 (by decide) (by decide) (by decide) (by decide),
    mkSeg2 .up 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide),
    mkSeg2 .down 4 5 5 4 6 7 (by decide) (by decide) (by decide) (by decide) ]

/-- W1 层 1 中枢 A。 -/
def zA_W1 : Center ℚ :=
  ⟨0, steps1_hW1[0]'(by decide), steps1_hW1[1]'(by decide), steps1_hW1[2]'(by decide), [],
    by decide, by intro s hs; simp at hs⟩

/-- W1 层 1 中枢 B。 -/
def zB_W1 : Center ℚ :=
  ⟨4, steps1_hW1[4]'(by decide), steps1_hW1[5]'(by decide), steps1_hW1[6]'(by decide), [],
    by decide, by intro s hs; simp at hs⟩

/-- W1 层 1 前缀账本。 -/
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

/-- W1 层 1 前缀合法帧。 -/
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

/-- W1 层 1 延拓段表。 -/
def steps1_fullW1 : List (Seg ℚ) :=
  steps1_hW1 ++
  [ mkSeg2 .up 4 10 4 10 7 12 (by decide) (by decide) (by decide) (by decide),
    mkSeg2 .down 5 10 10 5 12 13 (by decide) (by decide) (by decide) (by decide),
    mkSeg2 .up 5 6 5 6 13 14 (by decide) (by decide) (by decide) (by decide),
    mkSeg2 .down 5 6 6 5 14 15 (by decide) (by decide) (by decide) (by decide) ]

/-- W1 层 1 后继中枢 C。 -/
def zC_W1 : Center ℚ :=
  ⟨8, steps1_fullW1[8]'(by decide), steps1_fullW1[9]'(by decide), steps1_fullW1[10]'(by decide), [],
    by decide, by intro s hs; simp at hs⟩

/-- W1 层 1 完成块 A。 -/
def finA_W1 : Finished steps1_fullW1 where
  first := 0
  stop := 8
  bounded := by decide
  centers := [zA_W1, zB_W1]
  inside := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> decide
  ordered := by decide
  accounted := by
    intro i hi _hge _hle _hseed
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp at hi; omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- W1 层 1 完成块 B。 -/
def finB_W1 : Finished steps1_fullW1 where
  first := 8
  stop := 11
  bounded := by decide
  centers := [zC_W1]
  inside := by intro z hz; simp at hz; subst hz; decide
  ordered := by decide
  accounted := by
    intro i hi _hge _hle _hseed
    have : i = 8 := by simp at hi; omega
    subst this; decide

/-- W1 层 1 延拓账本。 -/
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

/-- W1 层 1 延拓合法帧。 -/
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

/-- W1 双层分析器。 -/
def analyseW1 : DivAnalysis anySeededRule := fun depth h =>
  if h0 : depth = 0 ∧ h = hW1 then some (h0.1 ▸ h0.2 ▸ frame0_hW1)
  else if h0f : depth = 0 ∧ h = fullW1 then some (h0f.1 ▸ h0f.2 ▸ frame0_fullW1)
  else if h1 : depth = 1 ∧ h = hW1 then some (h1.1 ▸ h1.2 ▸ frame1_hW1)
  else if h1f : depth = 1 ∧ h = fullW1 then some (h1f.1 ▸ h1f.2 ▸ frame1_fullW1)
  else none

/-- #2479 W1 重跑见证：`SmallDivTriggersBigTurn` 为真而 `trendEndClassify ... .reverseThird` 为假。 -/
theorem wit_C3_smallDiv_not_implies_reverseThird :
    SmallDivTriggersBigTurn anySeededRule analyseW1 0 1 0 12 hW1 tailW1 .up specW1 .strict = true ∧
    trendEndClassify anySeededRule analyseW1 1 0 hW1 tailW1 .up specW1 .strict .reverseThird = false ∧
    (analyseW1 1 hW1).isSome = true ∧ (analyseW1 1 fullW1).isSome = true ∧
    (analyseW1 0 hW1).isSome = true ∧ (analyseW1 0 fullW1).isSome = true := by
  decide +kernel

/-- W3 前缀（复用 `hW1`）。 -/
def hW3 : List ℚ := hW1
/-- W3 延拓后缀。 -/
def tailW3 : List ℚ := [2, 3, 2, 3]
/-- W3 完整价格序列。 -/
def fullW3 : List ℚ := hW3 ++ tailW3

/-- W3 层 0 延拓段表。 -/
def steps0_fullW3 : List (Seg ℚ) :=
  steps0_hW1 ++
  [ mkSeg2 .up 7 10 7 10 11 12 (by decide) (by decide) (by decide) (by decide),
    mkSeg2 .down 2 10 10 2 12 13 (by decide) (by decide) (by decide) (by decide),
    mkSeg2 .up 2 3 2 3 13 14 (by decide) (by decide) (by decide) (by decide) ]

/-- W3 层 0 延拓中枢。 -/
def z0_ext_W3 : Center ℚ :=
  ⟨1, steps0_fullW3[1]'(by decide), steps0_fullW3[2]'(by decide), steps0_fullW3[3]'(by decide),
    [steps0_fullW3[4]'(by decide), steps0_fullW3[5]'(by decide)],
    by decide,
    by intro s hs; simp at hs; rcases hs with rfl | rfl <;> decide⟩

/-- W3 层 0 延拓账本。 -/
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

/-- W3 层 0 延拓合法帧。 -/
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

/-- W3 层 1 延拓段表（大级 `[7, 13]` 包络 `[2, 10]`、实际端价 `4 -> 2`）。 -/
def steps1_fullW3 : List (Seg ℚ) :=
  steps1_hW1 ++
  [ mkSeg2 .down 2 10 4 2 7 13 (by decide) (by decide) (by decide) (by decide),
    mkSeg2 .up 2 3 2 3 13 14 (by decide) (by decide) (by decide) (by decide),
    mkSeg2 .down 2 3 3 2 14 15 (by decide) (by decide) (by decide) (by decide),
    mkSeg2 .up 2 3 2 3 15 16 (by decide) (by decide) (by decide) (by decide) ]

/-- W3 层 1 延伸末枢 B。 -/
def zB_ext_W3 : Center ℚ :=
  ⟨4, steps1_fullW3[4]'(by decide), steps1_fullW3[5]'(by decide), steps1_fullW3[6]'(by decide),
    [steps1_fullW3[7]'(by decide)],
    by decide,
    by intro s hs; simp at hs; subst hs; decide⟩

/-- W3 层 1 后继中枢 C。 -/
def zC_W3 : Center ℚ :=
  ⟨8, steps1_fullW3[8]'(by decide), steps1_fullW3[9]'(by decide), steps1_fullW3[10]'(by decide), [],
    by decide, by intro s hs; simp at hs⟩

/-- W3 层 1 完成块 A。 -/
def finA_W3 : Finished steps1_fullW3 where
  first := 0
  stop := 8
  bounded := by decide
  centers := [zA_W1, zB_ext_W3]
  inside := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> decide
  ordered := by decide
  accounted := by
    intro i hi _hge _hle _hseed
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp at hi; omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- W3 层 1 完成块 B。 -/
def finB_W3 : Finished steps1_fullW3 where
  first := 8
  stop := 11
  bounded := by decide
  centers := [zC_W3]
  inside := by intro z hz; simp at hz; subst hz; decide
  ordered := by decide
  accounted := by
    intro i hi _hge _hle _hseed
    have : i = 8 := by simp at hi; omega
    subst this; decide

/-- W3 层 1 延拓账本。 -/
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

/-- W3 层 1 延拓合法帧。 -/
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

/-- W3 双层分析器。 -/
def analyseW3 : DivAnalysis anySeededRule := fun depth h =>
  if h0 : depth = 0 ∧ h = hW3 then some (h0.1 ▸ h0.2 ▸ frame0_hW1)
  else if h0f : depth = 0 ∧ h = fullW3 then some (h0f.1 ▸ h0f.2 ▸ frame0_fullW3)
  else if h1 : depth = 1 ∧ h = hW3 then some (h1.1 ▸ h1.2 ▸ frame1_hW1)
  else if h1f : depth = 1 ∧ h = fullW3 then some (h1f.1 ▸ h1f.2 ▸ frame1_fullW3)
  else none

/-- #2479 W3 重跑见证：`SmallDivTriggersBigTurn` 与 `trendEndClassify ... .reverseThird` 同时为真。 -/
theorem wit_C3_smallDiv_and_reverseThird_both_true :
    SmallDivTriggersBigTurn anySeededRule analyseW3 0 1 0 13 hW3 tailW3 .up specW1 .strict = true ∧
    trendEndClassify anySeededRule analyseW3 1 0 hW3 tailW3 .up specW1 .strict .reverseThird = true := by
  decide +kernel

/-- W2 层 0 前缀无待定段帧。 -/
def frame0_hW2_noDiv : DivFrame anySeededRule 0 hW3 where
  stage := frame0_hW1.stage
  atRule := rfl
  atDepth := rfl
  observed := frame0_hW1.observed
  chronological := frame0_hW1.chronological
  opened := none
  boundary := by intro j hj; simp at hj

/-- W2 双层分析器。 -/
def analyseW2 : DivAnalysis anySeededRule := fun depth h =>
  if h0 : depth = 0 ∧ h = hW3 then some (h0.1 ▸ h0.2 ▸ frame0_hW2_noDiv)
  else if h0f : depth = 0 ∧ h = fullW3 then some (h0f.1 ▸ h0f.2 ▸ frame0_fullW3)
  else if h1 : depth = 1 ∧ h = hW3 then some (h1.1 ▸ h1.2 ▸ frame1_hW1)
  else if h1f : depth = 1 ∧ h = fullW3 then some (h1f.1 ▸ h1f.2 ▸ frame1_fullW3)
  else none

/-- #2479 W2 重跑见证：`trendEndClassify ... .reverseThird` 为真，
而对任意 `small`、`turn`，`SmallDivTriggersBigTurn` 均为假。 -/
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

def bigSpecW1 : ForceSpec :=
  { specW1 with window := ⟨⟨3,4,by decide⟩,⟨7,12,by decide⟩,none,by decide⟩ }

/-- 附录第 3 条。前缀截至时点 12，此时大级账本还没有完成块。加入后缀后，大级账本给出相邻的上涨块和盘整块，回看交界为时点 12。上涨块末段实价由 4 到 10，盘整块首段由 10 到 5；指定输入的三个终结标签均为假。
使用 W1 大级实际取得的比较窗与端点差配方，不外推到其它力度配方。 -/
theorem b18_finishedTurnWithoutThreeLabels :
    classifyTrend finA_W1 = some .uptrend ∧
    classifyTrend finB_W1 = some .consolidation ∧
    finA_W1.stop = finB_W1.first ∧
    (DivGeometry.oldTrend? frame1_fullW1.stage .up 12).isSome = true ∧
    (trendWindow? frame1_hW1 0 .up).any (matchesWindow bigSpecW1.window) = true ∧
    TrendDiv anySeededRule analyseW1 1 0 hW1 .up bigSpecW1 .strict = false ∧
    fullW1[12]? = some (10 : ℚ) ∧ fullW1[13]? = some (5 : ℚ) ∧
    trendEndClassify anySeededRule analyseW1 1 0 hW1 tailW1 .up bigSpecW1 .strict .divergentExit = false ∧
    trendEndClassify anySeededRule analyseW1 1 0 hW1 tailW1 .up bigSpecW1 .strict .internalReversal = false ∧
    trendEndClassify anySeededRule analyseW1 1 0 hW1 tailW1 .up bigSpecW1 .strict .reverseThird = false := by
  decide +kernel

/-- B-21。同一个 W1 构造行情中，低层背驰触发条件和无本级背驰转折条件同时成立；
大级末枢不获反向三类终结标签，各读数的级别在陈述中给定。 -/
theorem b21_smallTriggerWithoutBigDivergence :
    SmallDivTriggersBigTurn anySeededRule analyseW1 0 1 0 12 hW1 tailW1 .up specW1 .strict = true ∧
    TurnWithoutSameLevelDiv anySeededRule analyseW1 1 0 hW1 tailW1 .up specW1 .strict = true ∧
    trendEndClassify anySeededRule analyseW1 1 0 hW1 tailW1 .up bigSpecW1 .strict .reverseThird = false := by
  decide +kernel

def analyseW1WithoutSmall : DivAnalysis anySeededRule := fun depth h =>
  if hh : depth = 0 ∧ h = hW1 then some (hh.1 ▸ hh.2 ▸ frame0_hW2_noDiv)
  else analyseW1 depth h

/-- B-21。在 W1 行情和大级完成块不变的条件下，换用无开段的低层前缀帧，
低层在线背驰和小级触发均为假，大级无本级背驰转折仍为真。 -/
theorem b21_bigTurnWithoutSmallTrigger :
    DivOnline anySeededRule analyseW1WithoutSmall 0 0 hW1 .up specW1 .strict = false ∧
    SmallDivTriggersBigTurn anySeededRule analyseW1WithoutSmall 0 1 0 12 hW1 tailW1
      .up specW1 .strict = false ∧
    TurnWithoutSameLevelDiv anySeededRule analyseW1WithoutSmall 1 0 hW1 tailW1
      .up specW1 .strict = true := by
  decide +kernel

end Chan.Audit.Separation.Fm83Turn
