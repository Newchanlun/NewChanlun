module

import Chan.Defs.Dynamics.Divergence
import Chan.Defs.Limits.Liveness
import Chan.Hypotheses.Dynamics
import Chan.Proofs.RealEndpoints
import ChanDyn.Thrust
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Closeout2322

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Limits Chan.Hypotheses
open Chan.Proofs.RealEndpoints ChanDyn

/-! ## 1. 留待项 K-3：MakesNewExtreme 仅参照前段，不含中枢覆盖高点 -/

def hK3 : List ℚ := [15, 20, 15, 25, 18, 23]

def spanB_K3 : Span := ⟨0, 1, by decide⟩
def spanExt_K3 : Span := ⟨0, 4, by decide⟩
def spanC_K3 : Span := ⟨4, 5, by decide⟩

theorem wit_k3_reference_set_gap :
    MakesNewExtreme hK3 .up spanB_K3 spanC_K3 = true ∧
    MakesNewExtreme hK3 .up spanExt_K3 spanC_K3 = false := by
  decide +kernel

/-! ## 2. 留待项 Divergence.lean:375 第二支 since = z.start 使入枢窗恒为 none -/

theorem thm_second_branch_entry_always_none
    {rule : BlockRule.{0}} {depth : Nat} {h : List ℚ}
    (f : DivFrame rule depth h) (side : Dir) (z : Center ℚ)
    (hscope : DivGeometry.sameScope f.stage z.start h.length = [z]) :
    (DivGeometry.consolWindowPair f z.start side).1 = none := by
  unfold DivGeometry.consolWindowPair
  rw [hscope]
  cases hopen : f.opened with
  | none => rfl
  | some j =>
    cases hspan : DivGeometry.span? j (h.length - 1) with
    | none => simp [Id.run, hspan, pure]
    | some c =>
      cases hbd : DivGeometry.bounds? h c with
      | none => simp [Id.run, hspan, hbd, pure]
      | some pq =>
        cases hout : h.getLast? with
        | none => simp [Id.run, hspan, hbd, pure]
        | some out =>
          simp only [Id.run, hspan, hbd]
          split
          · simp [pure, guard, Option.bind]
          · simp [pure]

/-! ## 3. 留待项 checkedChain 允许下层跨度右端点早于当下 -/

def mkSeg (dir : Dir) (lo hi entry exit : ℚ) (first last : Nat)
    (hle : lo ≤ hi) (hfl : first ≤ last)
    (hen : lo ≤ entry ∧ entry ≤ hi) (hex : lo ≤ exit ∧ exit ≤ hi) : Seg ℚ :=
  Seg.ofBounds dir ⟨lo, hi, hle⟩ ⟨first, last, hfl⟩ entry exit hen hex

def ruleAlways0 : BlockRule.{0} where
  rank := fun _ _ _ _ _ => none
  confirmed := fun _ _ _ _ _ => false

def hChain : List ℚ := [0, 10, 6, 9, 7, 10, 11]

def s0C : Seg ℚ := mkSeg .up 0 10 0 10 0 1 (by decide) (by decide) (by decide) (by decide)
def s1C : Seg ℚ := mkSeg .down 6 10 10 6 1 2 (by decide) (by decide) (by decide) (by decide)
def s2C : Seg ℚ := mkSeg .up 6 9 6 9 2 3 (by decide) (by decide) (by decide) (by decide)
def s3C : Seg ℚ := mkSeg .down 7 9 9 7 3 4 (by decide) (by decide) (by decide) (by decide)
def s4C : Seg ℚ := mkSeg .up 7 10 7 10 4 5 (by decide) (by decide) (by decide) (by decide)

def zChain : Center ℚ := ⟨1, s1C, s2C, s3C, [], by decide, by simp⟩

def decompChain1 : Decomposition ℚ where
  depth := 1
  rule := ruleAlways0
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

def frameChain1 : DivFrame ruleAlways0 1 hChain where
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
  rule := ruleAlways0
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

def frameChain0 : DivFrame ruleAlways0 0 hChain where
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

def analyseChain : DivAnalysis ruleAlways0 := fun k h =>
  if hk1 : k = 1 ∧ h = hChain then some (hk1.1 ▸ hk1.2 ▸ frameChain1)
  else if hk0 : k = 0 ∧ h = hChain then some (hk0.1 ▸ hk0.2 ▸ frameChain0)
  else none

def specChain : ForceSpec :=
  ⟨⟨⟨0, 1, by decide⟩, ⟨4, 6, by decide⟩, none, by decide⟩,
   ⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩

-- 顶层为 (1, [4, 6])（右端点等于当下 6），下层为 (0, [4, 5])（右端点 5 < 6 早于当下）
def earlyEndChain : List (Nat × Span) := [(1, ⟨4, 6, by decide⟩), (0, ⟨4, 5, by decide⟩)]

theorem wit_checkedChain_early_right_end :
    NestedDivChain ruleAlways0 analyseChain 0 hChain .up specChain .strict earlyEndChain = true ∧
    StrictNestedDivChain ruleAlways0 analyseChain 0 hChain .up specChain .strict earlyEndChain = true ∧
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

/-! ## 4. 留待项 firstPoint 连接段 Seg.dir 与离开段 closingDir? 不对称 -/

def ruleMark8 : BlockRule.{0} where
  rank := fun _ _ _ i j => if i = 0 ∧ j = 8 then some 0 else none
  confirmed := fun _ _ _ i j => i = 0 && j = 8

-- 下跌趋势（两个分离中枢），下标 3 为连接段（偶数块，起笔 .up，收笔 .down，净跌），下标 7 为离开段（收笔 .down）
def fpS0 : Seg ℚ := mkSeg .down 18 22 22 18 0 1 (by decide) (by decide) (by decide) (by decide)
def fpS1 : Seg ℚ := mkSeg .up   19 21 19 21 1 2 (by decide) (by decide) (by decide) (by decide)
def fpS2 : Seg ℚ := mkSeg .down 18 20 20 18 2 3 (by decide) (by decide) (by decide) (by decide)
-- 连接段：仅起笔方向分别为 .up 与 .down，其余价格与跨度完全相同
def fpConnUp   : Seg ℚ := mkSeg .up   10 18 18 10 3 4 (by decide) (by decide) (by decide) (by decide)
def fpConnDown : Seg ℚ := mkSeg .down 10 18 18 10 3 4 (by decide) (by decide) (by decide) (by decide)
def fpS4 : Seg ℚ := mkSeg .down 8 12 12 8 4 5 (by decide) (by decide) (by decide) (by decide)
def fpS5 : Seg ℚ := mkSeg .up   9 11 9 11 5 6 (by decide) (by decide) (by decide) (by decide)
def fpS6 : Seg ℚ := mkSeg .down 8 10 10 8 6 7 (by decide) (by decide) (by decide) (by decide)
def fpS7 : Seg ℚ := mkSeg .up   5  8  8 5 7 8 (by decide) (by decide) (by decide) (by decide)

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
  -- 连接段 3 与离开段 7 的收笔方向均为 .down（模拟深度 1 偶数块）
  closingDir? := fun i =>
    if i = 3 ∨ i = 7 then some .down else (fpSteps conn)[i]?.map Seg.dir
  closingAtBase := fun h => by cases h

-- 价格前缀：下标 3..4 从 18 跌至 10（位移 8），下标 7..8 从 8 跌至 5（位移 3，创新低 5 < 10 且 3 < 8）
def hFP : List ℚ := [22, 19, 20, 18, 10, 9, 10, 8, 5]

def fpRecipe : ForceRecipe := ⟨⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩

theorem wit_firstPoint_connector_dir_asymmetry :
    let j := divJudge fpRecipe .strict hFP
    (fpDecomp fpConnUp).closingDir? 3 = some .down ∧
    fpConnUp.priceDir? = some .down ∧
    j (fpDecomp fpConnUp) fpZ2 3 7 = true ∧
    isFirstBuy (fpDecomp fpConnUp) j 8 = false ∧
    isFirstBuy (fpDecomp fpConnDown) j 8 = true := by
  decide +kernel

/-! ## 5. 留待项 ChanDyn/Thrust.lean ReturnUnderBudgetStmt 过冲反例（对任意期限证否） -/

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

theorem thm_overshoot_satisfies_crossing (deadline : ℕ) (hd : 0 < deadline) :
    BoundedCrossingReturn overshootModel 0 deadline := by
  refine ⟨⟨0, hd⟩, ?_⟩
  left
  dsimp [overshootModel]
  norm_num

#print axioms wit_k3_reference_set_gap
#print axioms thm_second_branch_entry_always_none
#print axioms wit_checkedChain_early_right_end
#print axioms wit_firstPoint_connector_dir_asymmetry
#print axioms thm_returnUnderBudget_refuted_all_deadlines
#print axioms thm_overshoot_satisfies_crossing

end Closeout2322
