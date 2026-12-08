module

public import Chan.Audit.Separation.Fm83Consol
public import Chan.Audit.Separation.Fm83Turn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# FM-83：B-19 的同行情分解对照与 B-18 的两个终结实例

B-19 的两臂共用行情、段表与切点 [0,9]，只改变首枢覆盖。B-18 的独立离开例用第一臂追加 11；直接反转例另用 W16 的行情、规则和前后帧。两例不是保持同一输入的对照。
-/

@[expose] public section

namespace Chan.Audit.Separation.Fm83Windows

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics
open Chan.Audit.Separation.Fm83Consol (leg price priceTable oneFrame witnessRule specA)

open Chan.Audit.Separation.Fm83Turn (anySeededRule)


def history : List ℚ := [0,2,0,2,8,10,12,10,12,19]

def evidenceLegs : List ImpulseLeg :=
  [leg 0 1 (by decide) (price history 0) (price history 1),
   leg 1 2 (by decide) (price history 1) (price history 2),
   leg 2 3 (by decide) (price history 2) (price history 3),
   leg 3 4 (by decide) (price history 3) (price history 4),
   leg 4 5 (by decide) (price history 4) (price history 5),
   leg 5 6 (by decide) (price history 5) (price history 6),
   leg 6 7 (by decide) (price history 6) (price history 7),
   leg 7 8 (by decide) (price history 7) (price history 8),
   leg 8 9 (by decide) (price history 8) (price history 9)]

def steps : List (Seg ℚ) := evidenceLegs.map (·.seg)

def firstShort : Center ℚ := (Center.window? steps 0 3).get (by decide +kernel)
def firstLong : Center ℚ := (Center.window? steps 0 4).get (by decide +kernel)
def lastCenter : Center ℚ := (Center.window? steps 5 8).get (by decide +kernel)

def finished (extend : Bool) : Finished steps where
  first := 0
  stop := 9
  bounded := by decide
  centers := [if extend then firstLong else firstShort, lastCenter]
  inside := by
    intro z hz
    cases extend <;> simp at hz
    all_goals rcases hz with rfl | rfl
    all_goals decide +kernel
  ordered := by cases extend <;> decide +kernel
  accounted := by
    intro i _ _ hi hs
    change i + 3 ≤ 9 at hi
    have hle : i ≤ 6 := by omega
    interval_cases i <;> cases extend <;> (revert hs; decide +kernel)

def stage (extend : Bool) : Decomposition ℚ where
  depth := 0
  rule := anySeededRule
  steps := steps
  marks := [0,9]
  closingDir? := fun j => steps[j]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide +kernel
    price := priceTable evidenceLegs
    legal := by decide +kernel
    completed := [finished extend]
    aligned := rfl
    centers := (finished extend).centers
    chronological := (finished extend).ordered
    actual := fun z hz =>
      let h := (finished extend).inside z hz
      ⟨h.2.1.trans (finished extend).bounded.2, h.2.2⟩
    respectsCuts := by
      cases extend <;> decide +kernel
    accounts := by
      intro b hb
      simp only [List.mem_singleton] at hb
      subst b
      cases extend <;> decide +kernel
    origin := 0
    originBounded := by decide +kernel }

def c : Span := ⟨8,9,by decide⟩
def recipe : ForceRecipe := ⟨⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩

/-- B-19。两个合法完成块都分类为上涨；第一枢的覆盖不同使前比较窗分别为
[3,5] 与 [4,5]，同一后窗 [8,9] 和同一势下，背驰判定分别为真和假。
没有从这一例推出回拉幅度。 -/
theorem b19_twoLegalDecompositions :
    classifyTrend (finished false) = some .uptrend ∧
    classifyTrend (finished true) = some .uptrend ∧
    ((DivGeometry.trendWindowOfDecomp? (stage false) firstShort lastCenter c).map
      (fun w => (w.earlier.first, w.earlier.last))) = some (3,5) ∧
    ((DivGeometry.trendWindowOfDecomp? (stage true) firstLong lastCenter c).map
      (fun w => (w.earlier.first, w.earlier.last))) = some (4,5) ∧
    divJudge recipe .strict history (stage false) lastCenter 4 8 = true ∧
    divJudge recipe .strict history (stage true) lastCenter 4 8 = false := by
  decide +kernel

def extended : List ℚ := history ++ [11]

def frame : DivFrame anySeededRule 0 history where
  stage := stage false
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 9 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 9
  boundary := by
    intro j hj
    have he := Option.some.inj hj
    subst j
    change 9 < history.length ∧ (9 = 9 ∨ 9 + 1 = 9)
    decide +kernel

def frameExtended : DivFrame anySeededRule 0 extended where
  stage := stage false
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 9 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; cases hj

def atFrame {k h} (f : DivFrame anySeededRule k h) (j : Nat) (xs : List ℚ) :
    Option (DivFrame anySeededRule j xs) :=
  if hd : k = j then if hh : h = xs then some (hd ▸ hh ▸ f) else none else none

def analysis : DivAnalysis anySeededRule := fun k h =>
  (atFrame frame k h).orElse (fun _ => atFrame frameExtended k h)

def cSpec : ForceSpec := specA ⟨3,5,by decide⟩ c (by decide) .interiorOnly

/-- B-18。这个上涨完成块有不属于末枢覆盖的离开段；追加价格 11 后，
指定比较窗取得独立离开背驰终结标签。本例不检验离开段内部是否有次级中枢。 -/
theorem b18_independentDivergentExit :
    DivGeometry.lastRaw? lastCenter = some 8 ∧
    c.first = 8 ∧ c.last = 9 ∧
    TrendDiv anySeededRule analysis 0 0 history .up cSpec .strict = true ∧
    trendEndClassify anySeededRule analysis 0 0 history [11] .up cSpec .strict
      .divergentExit = true := by
  decide +kernel

def w16PH : List ℚ := [0,3,0,3,12,10,12,10,20]


def w16PLegs : List ImpulseLeg :=
  [leg 0 1 (by decide +kernel) (price w16PH 0) (price w16PH 1),
   leg 1 2 (by decide +kernel) (price w16PH 1) (price w16PH 2),
   leg 2 3 (by decide +kernel) (price w16PH 2) (price w16PH 3),
   leg 3 4 (by decide +kernel) (price w16PH 3) (price w16PH 4),
   leg 4 5 (by decide +kernel) (price w16PH 4) (price w16PH 5),
   leg 5 6 (by decide +kernel) (price w16PH 5) (price w16PH 6),
   leg 6 7 (by decide +kernel) (price w16PH 6) (price w16PH 7),
   leg 7 8 (by decide +kernel) (price w16PH 7) (price w16PH 8)]


def p16 : Center ℚ :=
  ⟨0, (w16PLegs[0]).seg, (w16PLegs[1]).seg, (w16PLegs[2]).seg, [], by decide +kernel, by
    intro s hs; simp at hs⟩


def z16 : Center ℚ :=
  ⟨4, (w16PLegs[4]).seg, (w16PLegs[5]).seg, (w16PLegs[6]).seg, [], by decide +kernel, by
    intro s hs; simp at hs⟩


def w16PSteps : List (Seg ℚ) :=
  ((w16PLegs).take 7).map (·.seg)


def w16PStage : Decomposition ℚ where
  depth := 0
  rule := witnessRule
  steps := w16PSteps
  closingDir? := fun i => w16PSteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  marks := [0]
  ledger := {
    validMarks := by
      refine ⟨by decide +kernel, by decide +kernel, ?_⟩
      intro j h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      decide +kernel
    price := priceTable (w16PLegs.take 7)
    legal := by intro p h; simp at h
    completed := []
    aligned := rfl
    centers := [p16,z16]
    chronological := by decide +kernel
    actual := by
      intro z h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      all_goals decide +kernel
    respectsCuts := by
      intro z h j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h hj
      rcases h with rfl | rfl
      all_goals (rcases hj with rfl)
      all_goals decide +kernel
    accounts := by
      intro b hb
      simp at hb
    origin := 0
    originBounded := by decide +kernel
  }


def w16PFrame : DivFrame witnessRule 0 w16PH where
  stage := w16PStage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 7 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 7
  boundary := by
    intro j h
    have eq := Option.some.inj h; subst j; exact ⟨by decide +kernel, Or.inl (by decide +kernel)⟩



def w16EH : List ℚ := [0,3,0,3,12,10,12,10,20,8,9]


def w16ELegs : List ImpulseLeg :=
  [leg 0 1 (by decide +kernel) (price w16EH 0) (price w16EH 1),
   leg 1 2 (by decide +kernel) (price w16EH 1) (price w16EH 2),
   leg 2 3 (by decide +kernel) (price w16EH 2) (price w16EH 3),
   leg 3 4 (by decide +kernel) (price w16EH 3) (price w16EH 4),
   leg 4 5 (by decide +kernel) (price w16EH 4) (price w16EH 5),
   leg 5 6 (by decide +kernel) (price w16EH 5) (price w16EH 6),
   leg 6 7 (by decide +kernel) (price w16EH 6) (price w16EH 7),
   leg 7 8 (by decide +kernel) (price w16EH 7) (price w16EH 8),
   leg 8 9 (by decide +kernel) (price w16EH 8) (price w16EH 9),
   leg 9 10 (by decide +kernel) (price w16EH 9) (price w16EH 10)]


def z16E : Center ℚ :=
  ⟨4, (w16ELegs[4]).seg, (w16ELegs[5]).seg, (w16ELegs[6]).seg, [(w16ELegs[7]).seg, (w16ELegs[8]).seg], by decide +kernel, by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> decide +kernel⟩


def w16ESteps : List (Seg ℚ) :=
  ((w16ELegs).take 10).map (·.seg)


def w16Finished : Finished w16ESteps where
  first := 0
  stop := 9
  bounded := by decide +kernel
  centers := [p16,z16E]
  inside := by
    intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel
  ordered := by decide +kernel
  accounted := by
    intro i _ _ hi seed
    change i + 3 ≤ 9 at hi
    have hh : i ≤ 9 - 3 := by omega
    interval_cases i <;> revert seed <;> decide +kernel



def w16EStage : Decomposition ℚ where
  depth := 0
  rule := witnessRule
  steps := w16ESteps
  closingDir? := fun i => w16ESteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  marks := [0,9]
  ledger := {
    validMarks := by
      refine ⟨by decide +kernel, by decide +kernel, ?_⟩
      intro j h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      all_goals decide +kernel
    price := priceTable (w16ELegs.take 10)
    legal := by intro _ _; rfl
    completed := [w16Finished]
    aligned := rfl
    centers := [p16,z16E]
    chronological := by decide +kernel
    actual := by
      intro z h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      all_goals decide +kernel
    respectsCuts := by
      intro z h j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h hj
      rcases h with rfl | rfl
      all_goals (rcases hj with rfl | rfl)
      all_goals decide +kernel
    accounts := by
      intro b hb
      simp only [List.mem_singleton] at hb; subst b; rfl
    origin := 0
    originBounded := by decide +kernel
  }


def w16EFrame : DivFrame witnessRule 0 w16EH where
  stage := w16EStage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 10 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by
    intro j h
    cases h

def directAnalysis : DivAnalysis witnessRule := fun k h =>
  (oneFrame w16PH w16PFrame k h).orElse (fun _ => oneFrame w16EH w16EFrame k h)

def directSpec : ForceSpec :=
  specA ⟨3,4,by decide⟩ ⟨7,8,by decide⟩ (by decide) .interiorOnly

/-- B-18，#2322 W16。同一末枢在延拓中把原候选离开跨度纳入覆盖，
以末枢覆盖结束切完上涨块，块内没有另立 c；反向三类标签为真。
本例未把反向三类事件当成所有直接反转的必要条件。 -/
theorem b18_directReversalWithoutIndependentExit :
    classifyTrend w16Finished = some .uptrend ∧
    w16Finished.stop = z16E.stop ∧
    DivGeometry.lastRaw? z16E = some 9 ∧
    TrendDiv witnessRule directAnalysis 0 0 w16PH .up directSpec .strict = false ∧
    trendEndClassify witnessRule directAnalysis 0 0 w16PH [8,9] .up directSpec .strict
      .reverseThird = true := by
  decide +kernel

end Chan.Audit.Separation.Fm83Windows
