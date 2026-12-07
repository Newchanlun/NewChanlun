module

public import Chan.Defs.Dynamics.Divergence
public import Chan.Defs.Limits.Liveness
public import Chan.Hypotheses.Dynamics
public import Chan.Proofs.RealEndpoints
public import ChanDyn.Thrust
public import ChanTest.Closeout2322Regressions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# 票 #2322 盘点见证、内部反转可达性与研究库过冲否证（Refs #2557）

本模块收纳票 #2322 独审的 `Internal.lean` 与盘点见证 `inventory/CloseoutWitnesses.lean`
中的具体见证与研究库模型否证定理（一般性定理 `second_branch_entry_always_none` 已入库至
`Chan.Proofs.DivergenceCloseout`）：

1. `internal_reversal_reachable`（L2，来自 `Internal.lean` 原名 `internal_reachable`）：
   在末枢作用域为单元素 `[irZ]` 且入枢窗为 `none` 的前提下，经再离窗仍可触发
   `DivGeometry.confirmedCase? = some .internalReversal`。#2556 已裁定：内部反转支登记未决，保持现行，现行写法仅经再离窗返回。
2. `wit_k3_reference_set_gap`（L1/K-3，来自 `CloseoutWitnesses.lean`）：
   同一 `MakesNewExtreme` 在前窗 `[0, 1]` 与扩窗 `[0, 4]` 上分别取 `true` 与 `false`。#2556 已裁定：四种参照集读法并列登记，主干保持现行。
3. `wit_checkedChain_early_right_end`（L3，来自 `CloseoutWitnesses.lean`）：
   在长度为 7 的历史 `hChain` 上，下层跨度右端点为 `5 < 6` 早于当下，主干 `NestedDivChain` 与
   `StrictNestedDivChain` 均取 `true`。#2556 已裁定：保留现行，建议另加右端点钉在当下的派生谓词。
4. `wit_firstPoint_connector_dir_asymmetry`（L6，来自 `CloseoutWitnesses.lean`）：
   手构深度 1 合法分解（非 `ofTowerStage?` 提取）中，仅改变连接段 3 的起笔方向 `Seg.dir`
   而保持收笔、净价与力度判定不变时，`isFirstBuy` 由 `false` 变为 `true`。该处读法待 #2555 裁定。
5. `thm_returnUnderBudget_refuted_all_deadlines` 与 `thm_overshoot_satisfies_crossing`
   （L11，来自 `CloseoutWitnesses.lean`）：对研究库模型 `ChanDyn.ThrustModel` 上的过冲轨道 `0, 3, 0, 3, ...`，
   对任意自然数期限 `deadline` 证否 `ChanDyn.ReturnUnderBudgetStmt`，同时对任意正期限 `0 < deadline`
   给出 `ChanDyn.BoundedCrossingReturn` 的正例。按主干既有做法（`ChanDyn/` 存放模型定义，
   `ChanTest/` 存放见证与反模型，例如 `ChanTest/DynamicsCrossingWitnesses.lean`），本组否证置入 `ChanTest/`。
-/

@[expose] public section

namespace ChanTest.Closeout2322Witnesses

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Limits Chan.Hypotheses
open Chan.Proofs.RealEndpoints ChanDyn ChanTest.Closeout2322Regressions

set_option maxRecDepth 10000

section InternalReversal

def irPH : List ℚ := [0, 3, 0, 3, 16, 20, 14, 24, 16, 25]

def irPLegs : List ImpulseLeg :=
  [mkLeg 0 1 (by decide +kernel) (priceAt irPH 0) (priceAt irPH 1),
   mkLeg 1 2 (by decide +kernel) (priceAt irPH 1) (priceAt irPH 2),
   mkLeg 2 3 (by decide +kernel) (priceAt irPH 2) (priceAt irPH 3),
   mkLeg 3 4 (by decide +kernel) (priceAt irPH 3) (priceAt irPH 4),
   mkLeg 4 5 (by decide +kernel) (priceAt irPH 4) (priceAt irPH 5),
   mkLeg 5 6 (by decide +kernel) (priceAt irPH 5) (priceAt irPH 6),
   mkLeg 6 7 (by decide +kernel) (priceAt irPH 6) (priceAt irPH 7),
   mkLeg 7 8 (by decide +kernel) (priceAt irPH 7) (priceAt irPH 8),
   mkLeg 8 9 (by decide) (priceAt irPH 8) (priceAt irPH 9)]

def irPrev : Center ℚ :=
  ⟨0, (irPLegs[0]).seg, (irPLegs[1]).seg, (irPLegs[2]).seg, [], by decide +kernel, by
    intro s hs; simp at hs⟩

def irZ : Center ℚ :=
  ⟨4, (irPLegs[4]).seg, (irPLegs[5]).seg, (irPLegs[6]).seg, [], by decide +kernel, by
    intro s hs; simp at hs⟩

def irPSteps : List (Seg ℚ) := ((irPLegs).take 8).map (·.seg)

def irPStage : Decomposition ℚ where
  depth := 0
  rule := witnessRule
  steps := irPSteps
  closingDir? := fun i => irPSteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  marks := [0]
  ledger := {
    validMarks := by
      refine ⟨by decide +kernel, by decide +kernel, ?_⟩
      intro j h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      decide +kernel
    price := priceTable (irPLegs.take 8)
    legal := by intro p h; simp at h
    completed := []
    aligned := rfl
    centers := [irPrev, irZ]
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
    accounts := by intro b hb; simp at hb
    origin := 0
    originBounded := by decide +kernel
  }

def irPFrame : DivFrame witnessRule 0 irPH where
  stage := irPStage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 8 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 8
  boundary := by
    intro j h
    have eq := Option.some.inj h; subst j; exact ⟨by decide +kernel, Or.inl (by decide +kernel)⟩

def irEH : List ℚ := [0, 3, 0, 3, 16, 20, 14, 24, 16, 25, 12]

def irELegs : List ImpulseLeg :=
  [mkLeg 0 1 (by decide +kernel) (priceAt irEH 0) (priceAt irEH 1),
   mkLeg 1 2 (by decide +kernel) (priceAt irEH 1) (priceAt irEH 2),
   mkLeg 2 3 (by decide +kernel) (priceAt irEH 2) (priceAt irEH 3),
   mkLeg 3 4 (by decide +kernel) (priceAt irEH 3) (priceAt irEH 4),
   mkLeg 4 5 (by decide +kernel) (priceAt irEH 4) (priceAt irEH 5),
   mkLeg 5 6 (by decide +kernel) (priceAt irEH 5) (priceAt irEH 6),
   mkLeg 6 7 (by decide +kernel) (priceAt irEH 6) (priceAt irEH 7),
   mkLeg 7 8 (by decide +kernel) (priceAt irEH 7) (priceAt irEH 8),
   mkLeg 8 9 (by decide +kernel) (priceAt irEH 8) (priceAt irEH 9),
   mkLeg 9 10 (by decide +kernel) (priceAt irEH 9) (priceAt irEH 10)]

def irZE : Center ℚ :=
  ⟨4, (irELegs[4]).seg, (irELegs[5]).seg, (irELegs[6]).seg,
   [(irELegs[7]).seg, (irELegs[8]).seg, (irELegs[9]).seg], by decide +kernel, by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> decide +kernel⟩

def irESteps : List (Seg ℚ) := ((irELegs).take 10).map (·.seg)

def irFinished : Finished irESteps where
  first := 0
  stop := 10
  bounded := by decide +kernel
  centers := [irPrev, irZE]
  inside := by
    intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel
  ordered := by decide +kernel
  accounted := by
    intro i _ _ hi seed
    change i + 3 ≤ 10 at hi
    have hh : i ≤ 10 - 3 := by omega
    interval_cases i <;> revert seed <;> decide +kernel

def irEStage : Decomposition ℚ where
  depth := 0
  rule := witnessRule
  steps := irESteps
  closingDir? := fun i => irESteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  marks := [0, 10]
  ledger := {
    validMarks := by
      refine ⟨by decide +kernel, by decide +kernel, ?_⟩
      intro j h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      all_goals decide +kernel
    price := priceTable (irELegs.take 10)
    legal := by intro _ _; rfl
    completed := [irFinished]
    aligned := rfl
    centers := [irPrev, irZE]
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

def irEFrame : DivFrame witnessRule 0 irEH where
  stage := irEStage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 10 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by intro j h; cases h

def irSpec : ForceSpec := stdSpec 6 7 8 9 (by decide) (by decide) (by decide)

/-- 来源票 #2322，L2（独审 `Internal.lean`，原名 `Audit2322.internal_reachable`）。
在前缀 `irPH`（延拓 `[12]`）上，末枢作用域为单元素 `[irZ]`，入枢窗为 `none` 而再离窗为 `some`，
完整 `DivGeometry.confirmedCase?` 返回 `some .internalReversal`。
说明入枢窗为空不排除再离窗触发内部反转；#2556 已裁定：内部反转支登记未决，保持现行，现行写法仅经再离窗返回；此处只陈述现行取值，不判对错。 -/
theorem internal_reversal_reachable :
    DivGeometry.sameScope irPStage irZ.start irPH.length = [irZ] ∧
    (DivGeometry.consolWindowPair irPFrame irZ.start .up).1 = none ∧
    (DivGeometry.consolWindowPair irPFrame irZ.start .up).2.isSome = true ∧
    DivGeometry.confirmedCase? witnessRule (twoFrames irPH irEH irPFrame irEFrame)
      0 0 irPH [12] .up irSpec .strict = some .internalReversal := by
  decide +kernel

end InternalReversal

section ReferenceSetGap

def hK3 : List ℚ := [15, 20, 15, 25, 18, 23]
def spanB_K3 : Span := ⟨0, 1, by decide⟩
def spanExt_K3 : Span := ⟨0, 4, by decide⟩
def spanC_K3 : Span := ⟨4, 5, by decide⟩

/-- 来源票 #2322，L1/K-3（盘点见证 `CloseoutWitnesses.lean`，保留原名 `wit_k3_reference_set_gap`）。
在同一 `MakesNewExtreme` 上，前窗取 `[0, 1]` 时后窗 `[4, 5]` 判为 `true`，
前窗扩为 `[0, 4]`（含原始价格 25）时判为 `false`。
#2556 已裁定：四种参照集读法并列登记，主干保持现行；此处只陈述现行取值，不判对错。 -/
theorem wit_k3_reference_set_gap :
    MakesNewExtreme hK3 .up spanB_K3 spanC_K3 = true ∧
    MakesNewExtreme hK3 .up spanExt_K3 spanC_K3 = false := by
  decide +kernel

end ReferenceSetGap

section EarlyRightEnd

def mkBoundSeg (dir : Dir) (lo hi entry exit : ℚ) (first last : Nat)
    (hle : lo ≤ hi) (hfl : first ≤ last)
    (hen : lo ≤ entry ∧ entry ≤ hi) (hex : lo ≤ exit ∧ exit ≤ hi) : Seg ℚ :=
  Seg.ofBounds dir ⟨lo, hi, hle⟩ ⟨first, last, hfl⟩ entry exit hen hex

def ruleAlwaysNone : BlockRule.{0} where
  rank := fun _ _ _ _ _ => none
  confirmed := fun _ _ _ _ _ => false

def hChain : List ℚ := [0, 10, 6, 9, 7, 10, 11]

def s0C : Seg ℚ := mkBoundSeg .up 0 10 0 10 0 1 (by decide) (by decide) (by decide) (by decide)
def s1C : Seg ℚ := mkBoundSeg .down 6 10 10 6 1 2 (by decide) (by decide) (by decide) (by decide)
def s2C : Seg ℚ := mkBoundSeg .up 6 9 6 9 2 3 (by decide) (by decide) (by decide) (by decide)
def s3C : Seg ℚ := mkBoundSeg .down 7 9 9 7 3 4 (by decide) (by decide) (by decide) (by decide)
def s4C : Seg ℚ := mkBoundSeg .up 7 10 7 10 4 5 (by decide) (by decide) (by decide) (by decide)

def zChain : Center ℚ := ⟨1, s1C, s2C, s3C, [], by decide, by simp⟩

def decompChain1 : Decomposition ℚ where
  depth := 1
  rule := ruleAlwaysNone
  steps := [s0C, s1C, s2C, s3C]
  marks := [0]
  ledger := {
    validMarks := by decide
    price := fun _ => segDirectedEndpoints _
    legal := by simp
    completed := []
    aligned := rfl
    centers := [zChain]
    chronological := by decide
    actual := by
      intro z hz
      obtain rfl := List.mem_singleton.mp hz
      exact ⟨by decide, rfl⟩
    respectsCuts := by
      intro z hz j hj
      obtain rfl := List.mem_singleton.mp hz
      obtain rfl := List.mem_singleton.mp hj
      decide
    accounts := by simp
    origin := 0
    originBounded := Nat.zero_le _
  }
  closingDir? := fun i => [s0C, s1C, s2C, s3C][i]?.map Seg.dir
  closingAtBase := fun h => by cases h

def frameChain1 : DivFrame ruleAlwaysNone 1 hChain where
  stage := decompChain1
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 4 at i
    fin_cases i <;> decide
  chronological := by decide
  opened := some 4
  boundary := by
    intro j hj
    obtain rfl := Option.some.inj hj
    exact ⟨by decide, Or.inl rfl⟩

def decompChain0 : Decomposition ℚ where
  depth := 0
  rule := ruleAlwaysNone
  steps := [s0C, s1C, s2C, s3C, s4C]
  marks := [0]
  ledger := {
    validMarks := by decide
    price := fun _ => segDirectedEndpoints _
    legal := by simp
    completed := []
    aligned := rfl
    centers := []
    chronological := by simp
    actual := by simp
    respectsCuts := by simp
    accounts := by simp
    origin := 0
    originBounded := Nat.zero_le _
  }
  closingDir? := fun i => [s0C, s1C, s2C, s3C, s4C][i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl

def frameChain0 : DivFrame ruleAlwaysNone 0 hChain where
  stage := decompChain0
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 5 at i
    fin_cases i <;> decide
  chronological := by decide
  opened := some 5
  boundary := by
    intro j hj
    obtain rfl := Option.some.inj hj
    exact ⟨by decide, Or.inl rfl⟩

def analyseChain : DivAnalysis ruleAlwaysNone := fun k h =>
  if hk1 : k = 1 ∧ h = hChain then some (hk1.1 ▸ hk1.2 ▸ frameChain1)
  else if hk0 : k = 0 ∧ h = hChain then some (hk0.1 ▸ hk0.2 ▸ frameChain0)
  else none

def specChain : ForceSpec :=
  ⟨⟨⟨0, 1, by decide⟩, ⟨4, 6, by decide⟩, none, by decide⟩,
   ⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩

def earlyEndChain : List (Nat × Span) := [(1, ⟨4, 6, by decide⟩), (0, ⟨4, 5, by decide⟩)]

/-- 来源票 #2322，L3（盘点见证 `CloseoutWitnesses.lean`，保留原名 `wit_checkedChain_early_right_end`）。
在长度 7 的历史 `hChain` 上，链 `[(1, [4, 6]), (0, [4, 5])]` 的下层右端点 5 严格早于当下 6，
而主干 `NestedDivChain` 与 `StrictNestedDivChain` 均求值为 `true`。
#2556 已裁定：保留现行，建议另加右端点钉在当下的派生谓词；此处只陈述现行取值，不判对错。 -/
theorem wit_checkedChain_early_right_end :
    NestedDivChain ruleAlwaysNone analyseChain 0 hChain .up specChain .strict earlyEndChain = true ∧
    StrictNestedDivChain ruleAlwaysNone analyseChain 0 hChain .up specChain .strict earlyEndChain = true ∧
    (earlyEndChain[1]?.map (fun p => p.2.last) = some 5) ∧
    (5 < hChain.length - 1) := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · unfold NestedDivChain DivGeometry.checkedChain DivSegment DivOnline TrendDiv ConsolDiv
    simp only [earlyEndChain, List.head?_cons, Option.any_some, List.tail_cons, List.all_cons,
      List.all_nil, List.zip_cons_cons, List.zip_nil_right, analyseChain, dite_true,
      and_true, Bool.and_true]
    decide +kernel
  · unfold StrictNestedDivChain DivGeometry.checkedChain DivSegment DivOnline TrendDiv ConsolDiv
    simp only [earlyEndChain, List.head?_cons, Option.any_some, List.tail_cons, List.all_cons,
      List.all_nil, List.zip_cons_cons, List.zip_nil_right, analyseChain, dite_true,
      and_true, Bool.and_true]
    decide +kernel

end EarlyRightEnd

section ConnectorDirAsymmetry

def ruleMark8 : BlockRule.{0} where
  rank := fun _ _ _ i j => if i = 0 ∧ j = 8 then some 0 else none
  confirmed := fun _ _ _ i j => i = 0 && j = 8

def fpS0 : Seg ℚ := mkBoundSeg .down 18 22 22 18 0 1 (by decide) (by decide) (by decide) (by decide)
def fpS1 : Seg ℚ := mkBoundSeg .up   19 21 19 21 1 2 (by decide) (by decide) (by decide) (by decide)
def fpS2 : Seg ℚ := mkBoundSeg .down 18 20 20 18 2 3 (by decide) (by decide) (by decide) (by decide)
def fpConnUp   : Seg ℚ := mkBoundSeg .up   10 18 18 10 3 4 (by decide) (by decide) (by decide) (by decide)
def fpConnDown : Seg ℚ := mkBoundSeg .down 10 18 18 10 3 4 (by decide) (by decide) (by decide) (by decide)
def fpS4 : Seg ℚ := mkBoundSeg .down 8 12 12 8 4 5 (by decide) (by decide) (by decide) (by decide)
def fpS5 : Seg ℚ := mkBoundSeg .up   9 11 9 11 5 6 (by decide) (by decide) (by decide) (by decide)
def fpS6 : Seg ℚ := mkBoundSeg .down 8 10 10 8 6 7 (by decide) (by decide) (by decide) (by decide)
def fpS7 : Seg ℚ := mkBoundSeg .up   5  8  8 5 7 8 (by decide) (by decide) (by decide) (by decide)

def fpZ1 : Center ℚ := ⟨0, fpS0, fpS1, fpS2, [], by decide, by simp⟩
def fpZ2 : Center ℚ := ⟨4, fpS4, fpS5, fpS6, [], by decide, by simp⟩

def fpSteps (conn : Seg ℚ) : List (Seg ℚ) :=
  [fpS0, fpS1, fpS2, conn, fpS4, fpS5, fpS6, fpS7]

def fpFinished (conn : Seg ℚ) : Finished (fpSteps conn) where
  first := 0
  stop := 8
  bounded := by simp [fpSteps]
  centers := [fpZ1, fpZ2]
  inside := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact ⟨by decide, by decide, rfl⟩
    · exact ⟨by decide, by decide, rfl⟩
  ordered := by decide
  accounted := by
    intro i _ hi _ _
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def fpDecomp (conn : Seg ℚ) : Decomposition ℚ where
  depth := 1
  rule := ruleMark8
  steps := fpSteps conn
  marks := [0, 8]
  ledger := {
    validMarks := by simp [fpSteps]
    price := fun _ => segDirectedEndpoints _
    legal := by
      intro p hp
      simp at hp
      subst p
      simp [ruleMark8]
    completed := [fpFinished conn]
    aligned := rfl
    centers := [fpZ1, fpZ2]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨by simp [Center.stop, Center.cover, fpZ1, fpSteps], rfl⟩
      · exact ⟨by simp [Center.stop, Center.cover, fpZ2, fpSteps], rfl⟩
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
    accounts := by
      intro b hb
      obtain rfl := List.mem_singleton.mp hb
      rfl
    origin := 8
    originBounded := by simp [fpSteps]
  }
  closingDir? := fun i =>
    if i = 3 ∨ i = 7 then some .down else (fpSteps conn)[i]?.map Seg.dir
  closingAtBase := fun h => by cases h

def hFP : List ℚ := [22, 19, 20, 18, 10, 9, 10, 8, 5]

def fpRecipe : ForceRecipe := ⟨⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩

/-- 来源票 #2322，L6（盘点见证 `CloseoutWitnesses.lean`，保留原名 `wit_firstPoint_connector_dir_asymmetry`）。
在手构深度 1 合法分解 `fpDecomp` 上（账本与 `closingDir?` 均为手工给出，未调用 `ofTowerStage?`），
仅把连接段 3 的起笔方向由 `.up` 改为 `.down` 而保持收笔、净价方向与 `divJudge` 不变时，
主干 `isFirstBuy` 在切点 8 由 `false` 变为 `true`。
该处读法待 #2555 裁定，此处只陈述现行取值，不判对错。 -/
theorem wit_firstPoint_connector_dir_asymmetry :
    let j := divJudge fpRecipe .strict hFP
    (fpDecomp fpConnUp).closingDir? 3 = some .down ∧
    fpConnUp.priceDir? = some .down ∧
    j (fpDecomp fpConnUp) fpZ2 3 7 = true ∧
    isFirstBuy (fpDecomp fpConnUp) j 8 = false ∧
    isFirstBuy (fpDecomp fpConnDown) j 8 = true := by
  decide +kernel

end ConnectorDirAsymmetry

section ThrustOvershoot

/-- 过冲研究模型实例：核 `[1, 2]`、阻尼 `rho = 0`、零外推力、轨道 `0, 3, 0, 3, ...`。 -/
def overshootModel : ThrustModel where
  center := ⟨1, 2, by decide⟩
  position := fun t => if t % 2 = 0 then 0 else 3
  velocity := fun t => if t = 0 then 0 else if t % 2 = 1 then 3 else -3
  restoring := fun x => if x < 1 then 3 else if 2 < x then -3 else 0
  thrust := fun _ => 0
  rho := 0
  rhoBounds := by decide
  kick := by
    intro t
    by_cases h : t % 2 = 0
    · have h1 : (t + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h1 : (t + 1) % 2 = 0 := by omega
      simp [h, h1]
      norm_num
  drift := by
    intro t
    by_cases h : t % 2 = 0
    · have h1 : (t + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h1 : (t + 1) % 2 = 0 := by omega
      simp [h, h1]

/-- 来源票 #2322，L11（盘点见证 `CloseoutWitnesses.lean`，保留原名 `thm_returnUnderBudget_refuted_all_deadlines`）。
在 `ChanDyn.ThrustModel` 实例 `overshootModel` 上，内向场、零预算与离带出发前件均成立，
而轨道始终在 0 与 3 间跳穿闭核 `[1, 2]`，故对任意自然数期限 `deadline` 证否 `ChanDyn.ReturnUnderBudgetStmt`。 -/
theorem thm_returnUnderBudget_refuted_all_deadlines (deadline : ℕ) :
    ¬ ReturnUnderBudgetStmt overshootModel 0 deadline 0 0 := by
  intro hstmt
  have hin : WellInward overshootModel.center (fun _ => overshootModel.restoring) := by
    constructor
    · intro _ x hx
      have hx' : x < 1 := hx
      simp [overshootModel, hx']
    · intro _ x hx
      have hx' : 2 < x := hx
      have hnot : ¬ x < 1 := by linarith
      change overshootModel.restoring x ≤ 0
      simp [overshootModel, hx', hnot]
  have hbud : BudgetBound overshootModel 0 deadline 0 0 := by
    constructor
    · simp [overshootModel]
    · decide
  have hout : overshootModel.position 0 < overshootModel.center.lo ∨
      overshootModel.center.hi < overshootModel.position 0 := by
    left; decide
  have hret := hstmt hin hbud hout
  rcases hret.2 with ⟨k, hlo, hhi⟩
  dsimp [overshootModel] at hlo hhi
  simp only [Nat.zero_add] at hlo hhi
  by_cases hp : (k.val + 1) % 2 = 0
  · simp [hp] at hlo; norm_num at hlo
  · simp [hp] at hhi; norm_num at hhi

/-- 来源票 #2322，L11（盘点见证 `CloseoutWitnesses.lean`，保留原名 `thm_overshoot_satisfies_crossing`）。
同一过冲模型 `overshootModel` 对任意正期限 `0 < deadline` 在第一步（`k = 0`）即越过出发侧核沿，
给出 `ChanDyn.BoundedCrossingReturn` 的正例。 -/
theorem thm_overshoot_satisfies_crossing (deadline : ℕ) (hd : 0 < deadline) :
    BoundedCrossingReturn overshootModel 0 deadline := by
  refine ⟨⟨0, hd⟩, ?_⟩
  left
  dsimp [overshootModel]
  norm_num

end ThrustOvershoot

end ChanTest.Closeout2322Witnesses
