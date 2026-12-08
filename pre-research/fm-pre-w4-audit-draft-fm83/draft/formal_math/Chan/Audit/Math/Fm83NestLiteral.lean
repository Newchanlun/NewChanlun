module

public import Chan.Audit.Literal.DynamicsAndAudit
public import Chan.Audit.Separation.Fm83Turn
import Mathlib.Tactic.FinCases

/-!
# FM-83 区间套全称加强式的反例

沿 #2479 W1 的同一行情保留低层帧；中层把原来 [7,12] 的末段拆开，使 [9,12] 可独立观察；
上层对同一价列以 [8,12] 为离开窗。三层都是逐样本核对过的手构帧。
-/

@[expose] public section

namespace Chan.Audit.Math.Fm83NestLiteral

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry
open Chan.Audit.Literal Chan.Audit.Separation.Fm83Turn

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

/-- 中层 延拓段表。 -/
def middleFullSteps : List (Seg ℚ) :=
  steps1_hW1 ++
  [ mkSeg2 .up 4 9 4 7 7 9 (by decide) (by decide) (by decide) (by decide),
    mkSeg2 .up 7 10 7 10 9 12 (by decide) (by decide) (by decide) (by decide),
    mkSeg2 .down 5 10 10 5 12 13 (by decide) (by decide) (by decide) (by decide),
    mkSeg2 .up 5 6 5 6 13 14 (by decide) (by decide) (by decide) (by decide),
    mkSeg2 .down 5 6 6 5 14 15 (by decide) (by decide) (by decide) (by decide) ]

/-- 中层 后继中枢 C。 -/
def middleAfterCenter : Center ℚ :=
  ⟨9, middleFullSteps[9]'(by decide), middleFullSteps[10]'(by decide), middleFullSteps[11]'(by decide), [],
    by decide, by intro s hs; simp at hs⟩

/-- 中层 完成块 A。 -/
def middleTrend : Finished middleFullSteps where
  first := 0
  stop := 9
  bounded := by decide
  centers := [zA_W1, zB_W1]
  inside := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> decide
  ordered := by decide
  accounted := by
    intro i hi _hge _hle _hseed
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by simp at hi; omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- 中层 完成块 B。 -/
def middleConsol : Finished middleFullSteps where
  first := 9
  stop := 12
  bounded := by decide
  centers := [middleAfterCenter]
  inside := by intro z hz; simp at hz; subst hz; decide
  ordered := by decide
  accounted := by
    intro i hi _hge _hle _hseed
    have : i = 9 := by simp at hi; omega
    subst this; decide

/-- 中层 延拓账本。 -/
def middleFullLedger : StageLedger anySeededRule 1 middleFullSteps [0, 9, 12] where
  validMarks := by decide
  price := fun i => DirectedEndpoints.fromSeg middleFullSteps[i.val]
  legal := by
    intro p hp
    simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.zipIdx_cons,
      List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide
  completed := [middleTrend, middleConsol]
  aligned := rfl
  centers := [zA_W1, zB_W1, middleAfterCenter]
  chronological := by decide
  actual := by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> decide
  respectsCuts := by
    intro z hz j hj
    simp at hz hj
    rcases hz with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> decide
  accounts := by intro b hb; simp at hb; rcases hb with rfl | rfl <;> decide
  origin := 0
  originBounded := by decide

/-- 中层 延拓合法帧。 -/
def middleFull : DivFrame anySeededRule 1 fullW1 where
  stage := ⟨1, anySeededRule, middleFullSteps, [0, 9, 12], middleFullLedger,
    fun i => middleFullSteps[i]?.map Seg.dir, fun h => by simp at h⟩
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
    | ⟨11, _⟩ => decide +revert
  chronological := by decide
  opened := none
  boundary := by intro j hj; simp at hj

def middlePreSteps : List (Seg ℚ) := middleFullSteps.take 8

def middlePreLedger : StageLedger anySeededRule 1 middlePreSteps [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg middlePreSteps[i.val]
  legal := by decide
  completed := []
  aligned := rfl
  centers := [zA_W1,zB_W1]
  chronological := by decide
  actual := by decide +kernel
  respectsCuts := by decide +kernel
  accounts := by decide +kernel
  origin := 0
  originBounded := by decide

def middlePre : DivFrame anySeededRule 1 hW1 where
  stage := ⟨1, anySeededRule, middlePreSteps, [0], middlePreLedger,
    fun i => middlePreSteps[i]?.map Seg.dir, fun h => by simp at h⟩
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 8 at i
    fin_cases i <;> decide +kernel
  chronological := by decide
  opened := some 9
  boundary := by
    intro j hj
    have he := Option.some.inj hj
    subst j
    change 9 < hW1.length ∧ (9 = 9 ∨ 9 + 1 = 9)
    decide +kernel

def topLedger : StageLedger anySeededRule 2 steps1_hW1 [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg steps1_hW1[i.val]
  legal := by decide
  completed := []
  aligned := rfl
  centers := [zA_W1,zB_W1]
  chronological := by decide
  actual := by decide +kernel
  respectsCuts := by decide +kernel
  accounts := by decide +kernel
  origin := 0
  originBounded := by decide

def topPre : DivFrame anySeededRule 2 hW1 where
  stage := ⟨2, anySeededRule, steps1_hW1, [0], topLedger,
    fun i => steps1_hW1[i]?.map Seg.dir, fun h => by simp at h⟩
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 7 at i
    fin_cases i <;> decide +kernel
  chronological := by decide
  opened := some 8
  boundary := by
    intro j hj
    have he := Option.some.inj hj
    subst j
    change 8 < hW1.length ∧ (7 = 8 ∨ 7 + 1 = 8)
    decide +kernel

def analyse : DivAnalysis anySeededRule := fun k h =>
  if hk : k = 2 ∧ h = hW1 then some (hk.1 ▸ hk.2 ▸ topPre)
  else if hk : k = 1 ∧ h = hW1 then some (hk.1 ▸ hk.2 ▸ middlePre)
  else if hk : k = 1 ∧ h = fullW1 then some (hk.1 ▸ hk.2 ▸ middleFull)
  else if hk : k = 0 then analyseW1 k h
  else none

def topSpan : Span := ⟨8,12,by decide⟩
def middleSpan : Span := ⟨9,12,by decide⟩
def topSpec : ForceSpec :=
  { specW1 with window := ⟨⟨3,4,by decide⟩,topSpan,none,by decide⟩ }
def middleSpec : ForceSpec :=
  { specW1 with window := ⟨⟨3,4,by decide⟩,⟨7,12,by decide⟩,none,by decide⟩ }

def turnT : Nat := hW1.length - 1

def record (k : Nat) (s : Span) (spec : ForceSpec) : NestLevelRecord :=
  ⟨k, s.first, s.last,
   DivOnline anySeededRule analyse k 0 hW1 .up spec .strict,
   TurnWithoutSameLevelDiv anySeededRule analyse k 0 hW1 tailW1 .up spec .strict⟩

def chain : List NestLevelRecord :=
  [record 2 topSpan topSpec, record 1 middleSpan middleSpec,
   record 0 specW1.window.later specW1]

/-- B-20，附录第 2 条全称加强式读法。此行情的三层跨度围绕时点 12 严格收缩，
顶、底层的跨度为主干在线背驰段；中层跨度可观察，且搜遍本级比较窗
后仍由主干认定为无本级背驰的转折。本例不要求其它候选定位链也失败。 -/
theorem b20_marketTraceChecks :
    DivSegment anySeededRule analyse 2 0 hW1 .up topSpec .strict topSpan = true ∧
    DivSegment anySeededRule analyse 0 0 hW1 .up specW1 .strict specW1.window.later = true ∧
    observedSpan middlePre middleSpan = true ∧
    SmallDivTriggersBigTurn anySeededRule analyse 0 1 0 turnT hW1 tailW1 .up specW1 .strict = true ∧
    TurnWithoutSameLevelDiv anySeededRule analyse 1 0 hW1 tailW1 .up middleSpec .strict = true ∧
    StrictNestedDivChain anySeededRule analyse 0 hW1 .up topSpec .strict
      [(2,topSpan),(1,middleSpan),(0,specW1.window.later)] = true ∧
    b20_validMultiLevelNestChain turnT chain ∧
    b20_allLevelsHaveSameLevelDiv chain = false := by
  decide +kernel

/-- B-20。上述行情否证锁定的全称加强式，未否定另有逐层都背驰的候选链。 -/
theorem refute_b20_everyValidNestChainHasAllSameLevelDivProposal :
    ¬ b20_everyValidNestChainHasAllSameLevelDivProposal := by
  intro h
  have hm : b20_validMultiLevelNestChain turnT chain := by decide +kernel
  have hf : b20_allLevelsHaveSameLevelDiv chain = false := by decide +kernel
  exact Bool.noConfusion (hf.symm.trans (h turnT chain hm))

end Chan.Audit.Math.Fm83NestLiteral
