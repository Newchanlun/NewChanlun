module

public import Chan.Defs.Dynamics.Divergence
public import Chan.Proofs.RealEndpoints
import Mathlib.Tactic.FinCases

/-!
# FM-83 区间套主档与字面理想档

重述 #2322 W17a 的具体输入，未改变两种主干判据。
-/

@[expose] public section

namespace Chan.Audit.Separation.Fm83Nest

open Chan.Defs Chan.Proofs.RealEndpoints Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry


def rule : BlockRule.{0} :=
  ⟨fun _ _ _ _ _ => some 0, fun _ _ _ _ _ => false⟩

structure Leg where
  source : Span
  firstPrice : ℚ
  lastPrice : ℚ

def legSeg (l : Leg) : Seg ℚ :=
  Seg.ofBounds (if l.firstPrice ≤ l.lastPrice then .up else .down)
    ⟨min l.firstPrice l.lastPrice,max l.firstPrice l.lastPrice,min_le_max⟩ l.source l.firstPrice l.lastPrice
    ⟨min_le_left ..,le_max_left ..⟩ ⟨min_le_right ..,le_max_right ..⟩
def legPrices (l : Leg) := segDirectedEndpoints (legSeg l)
def priceTable (legs : List Leg) (i : Fin (legs.map legSeg).length) :
    DirectedEndpoints (legs.map legSeg)[i.val] := by
  have hi : i.val < legs.length := by simpa only [List.length_map] using i.isLt
  rw [List.getElem_map]
  exact legPrices legs[i.val]

def force (a c : Span) (ordered : a.last ≤ c.first) : ForceSpec :=
  ⟨⟨a, c, none, ordered⟩, ⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩

def atHistory {k h} (f : DivFrame rule k h) (j : Nat) (xs : List ℚ) :
    Option (DivFrame rule j xs) :=
  if hd : k = j then if hh : h = xs then some (hd ▸ hh ▸ f) else none else none

def crossingH : List ℚ := [0, 2, 0, 2, 10, 12, 10, 12, 10, 15]
def crossinglegs : List Leg := [
  ⟨⟨0, 1, by decide +kernel⟩, (0 : ℚ), (2 : ℚ)⟩,
  ⟨⟨1, 2, by decide +kernel⟩, (2 : ℚ), (0 : ℚ)⟩,
  ⟨⟨2, 3, by decide +kernel⟩, (0 : ℚ), (2 : ℚ)⟩,
  ⟨⟨3, 4, by decide +kernel⟩, (2 : ℚ), (10 : ℚ)⟩,
  ⟨⟨5, 6, by decide +kernel⟩, (12 : ℚ), (10 : ℚ)⟩,
  ⟨⟨6, 7, by decide +kernel⟩, (10 : ℚ), (12 : ℚ)⟩,
  ⟨⟨7, 8, by decide +kernel⟩, (12 : ℚ), (10 : ℚ)⟩]
def crossingsteps := crossinglegs.map legSeg

def crossingZ0 : Center ℚ where
  start := 0
  a := crossingsteps[0]
  b := crossingsteps[1]
  c := crossingsteps[2]
  more := crossingsteps.extract 3 3
  seed := by decide +kernel
  extension := by decide +kernel

def crossingZ1 : Center ℚ where
  start := 4
  a := crossingsteps[4]
  b := crossingsteps[5]
  c := crossingsteps[6]
  more := crossingsteps.extract 7 7
  seed := by decide +kernel
  extension := by decide +kernel

def crossingFrame : DivFrame rule 2 crossingH where
  stage := ⟨2, rule, crossingsteps, [0], {
    validMarks := by decide +kernel
    price := priceTable crossinglegs
    legal := by decide +kernel
    completed := []
    aligned := by decide +kernel
    centers := [crossingZ0, crossingZ1]
    chronological := by decide +kernel
    actual := by decide +kernel
    respectsCuts := by decide +kernel
    accounts := by decide +kernel
    origin := 0
    originBounded := by decide +kernel }, fun i => crossingsteps[i]?.map Seg.dir, by intro _ _; rfl⟩
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 7 at i
    fin_cases i
    all_goals decide
  chronological := by decide +kernel
  opened := some 8
  boundary := by
    intro j hj
    have he := Option.some.inj hj
    subst j
    change 8 < crossingH.length ∧ (8 = 8 ∨ 8 + 1 = 8)
    decide

def absentLowerH : List ℚ := [0, 2, 0, 2, 10, 12, 10, 12, 10, 15]
def absentLowerlegs : List Leg := [
  ⟨⟨0, 1, by decide +kernel⟩, (0 : ℚ), (2 : ℚ)⟩]
def absentLowersteps := absentLowerlegs.map legSeg

def absentLowerFrame : DivFrame rule 0 absentLowerH where
  stage := ⟨0, rule, absentLowersteps, [0], {
    validMarks := by decide +kernel
    price := priceTable absentLowerlegs
    legal := by decide +kernel
    completed := []
    aligned := by decide +kernel
    centers := []
    chronological := by decide +kernel
    actual := by decide +kernel
    respectsCuts := by decide +kernel
    accounts := by decide +kernel
    origin := 0
    originBounded := by decide +kernel }, fun i => absentLowersteps[i]?.map Seg.dir, by intro _ _; rfl⟩
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 1 at i
    fin_cases i
    decide
  chronological := by decide +kernel
  opened := none
  boundary := by
    intro j hj
    simp at hj

def actualLowerH : List ℚ := [0, 2, 0, 2, 10, 12, 10, 12, 10, 15]
def actualLowerlegs : List Leg := [
  ⟨⟨8, 9, by decide +kernel⟩, (10 : ℚ), (15 : ℚ)⟩]
def actualLowersteps := actualLowerlegs.map legSeg

def actualLowerFrame : DivFrame rule 0 actualLowerH where
  stage := ⟨0, rule, actualLowersteps, [0], {
    validMarks := by decide +kernel
    price := priceTable actualLowerlegs
    legal := by decide +kernel
    completed := []
    aligned := by decide +kernel
    centers := []
    chronological := by decide +kernel
    actual := by decide +kernel
    respectsCuts := by decide +kernel
    accounts := by decide +kernel
    origin := 0
    originBounded := by decide +kernel }, fun i => actualLowersteps[i]?.map Seg.dir, by intro _ _; rfl⟩
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 1 at i
    fin_cases i
    decide
  chronological := by decide +kernel
  opened := none
  boundary := by
    intro j hj
    simp at hj

def afterBridge := force ⟨3,4,by decide +kernel⟩ ⟨8,9,by decide +kernel⟩ (by decide +kernel)
def topSpan : Span := ⟨8,9,by decide +kernel⟩
def missingLower : DivAnalysis rule := fun k h =>
  (atHistory crossingFrame k h).orElse (fun _ => atHistory absentLowerFrame k h)
def validLower : DivAnalysis rule := fun k h =>
  (atHistory crossingFrame k h).orElse (fun _ => atHistory actualLowerFrame k h)

-- W17a：允许跳级与等跨度，但下层跨度必须真的出现在分解中。
/-- 来源票 #2322，历史见证 W17a（对撞盘点组，主干回归名 `ChanTest.Closeout2322Regressions.Paper.w17a_rejects_unobserved_lower_span`）。在 `crossingH` 与链 `[(2, topSpan), (0, topSpan)]` 上，`missingLower` 的主链 `NestedDivChain` 为假；换为 `validLower` 后主链 `NestedDivChain` 为真、严格链 `StrictNestedDivChain` 为假。关于区间套右端点，#2556 已裁定：保留现行，建议另加右端点钉在当下的派生谓词（本条上下层跨度相同，验证下层可观察性及主链与严格链的差别）。 -/
theorem b20_mainAndStrictSeparate :
    DivSegment rule missingLower 2 0 crossingH .up afterBridge .strict topSpan = true ∧
    observedSpan absentLowerFrame topSpan = false ∧
    NestedDivChain rule missingLower 0 crossingH .up afterBridge .strict
      [(2,topSpan), (0,topSpan)] = false ∧
    NestedDivChain rule validLower 0 crossingH .up afterBridge .strict
      [(2,topSpan), (0,topSpan)] = true ∧
    StrictNestedDivChain rule validLower 0 crossingH .up afterBridge .strict
      [(2,topSpan), (0,topSpan)] = false := by
  decide +kernel

end Chan.Audit.Separation.Fm83Nest
