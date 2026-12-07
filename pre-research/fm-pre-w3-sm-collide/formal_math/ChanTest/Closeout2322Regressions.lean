module

public import Chan.Proofs.CleanSplitBase
public import Chan.Proxy.Macd
public import Chan.Proxy.MaArea
public import Chan.Defs.Dynamics.StructImpulse
public import Chan.Defs.Dynamics.Divergence
public import Chan.Hypotheses.Dynamics
public import Chan.Proofs.RealEndpoints
public import ChanDyn.Agents
public import ChanDyn.Thrust
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.EventuallyConst
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 票 #2322 分离路径回归、盘点组断言与倒窗反例（Refs #2557）

本模块收纳票 #2322 独审文件 `Regression.lean`（sha256 `067eb96f655ac89904fa110eb786e9f7a149e8ee84255b72c2cf52bee799b018`）
中的全部 18 条历史分离定理路径改写、16 组盘点见证、有界终结跨层界分离（`per_layer`、`no_uniform`），
以及 `Lemmas.lean`（sha256 `4298b73381a7f89aa4d1b3ed1e9df51f6f508f15d5c78ff6b3723e9492fb8aa1`）
中 `maSignedArea_eq_endpointDiff` 的倒窗反例 `reversed_interval_endpoint_counterexample`。

按主干既有做法（`ChanDyn/` 存放模型与定义，`ChanTest/` 存放见证与回归），
涉及 `ChanDyn.ThrustModel`、`ChanDyn.WellModel` 与 `ChanDyn.AsyncAgentSystem` 的具体模型回归置入本模块。
本模块记录主干现行定义在具体输入上的取值，以及各声明显式量化的性质。具体见证的结论限于列出的输入和条件。不搬入历史 `Fm10eSeparation.lean`。
-/

@[expose] public section

namespace ChanTest.Closeout2322Regressions

open Chan.Proxy Chan.Defs Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Level Chan.Defs.Order Chan.Defs.Center Chan.Defs.Dynamics Chan.Defs.Limits Chan.Proofs.RealEndpoints Chan.Hypotheses ChanDyn

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
def price (xs : List ℚ) (t : Nat) := xs.getD t 0
def span (a b : Nat) (h : a ≤ b) : Span := ⟨a,b,h⟩
def leg (a b : Nat) (ab : a < b) (p q : ℚ) : ImpulseLeg :=
  let s := Seg.ofBounds (if p ≤ q then .up else .down) ⟨min p q,max p q, min_le_max⟩ (span a b ab.le) p q
    ⟨min_le_left ..,le_max_left ..⟩ ⟨min_le_right ..,le_max_right ..⟩
  ⟨s, segDirectedEndpoints s, ab⟩
def singleton (a : ImpulseLeg) : ImpulseWindow := ⟨a,[],List.IsChain.singleton _⟩
def specA (a c : Span) (order : a.last ≤ c.first) (conv : EndpointConv) : ForceSpec :=
  ⟨⟨a,c,none,order⟩,⟨fun _ x => x⟩,.endpointDiff,conv⟩
def std (a b c d : Nat) (ab : a ≤ b) (cd : c ≤ d) (bc : b ≤ c) := specA (span a b ab) (span c d cd) bc .interiorOnly
abbrev priceAt := price
abbrev mkLeg := leg
abbrev stdSpec := std
/-- 来源票 #2322，历史见证 W1（原历史定理 `sep_ema_explicit_seed`，独审原名 `w1`）。价格 `[10, 14]`、系数 `1/2` 下，`priorState 0` 得 `5, 19/2`，`atZero 0` 得 `0, 7`。 -/
theorem w1 : let x := price [10,14]; let f := fun seed t => emaSeq ⟨1/2, by decide +kernel, by decide +kernel, seed⟩ x t; [f (.priorState 0) 0,f (.priorState 0) 1,f (.atZero 0) 0,f (.atZero 0) 1] = [5,19/2,0,7] := by
  decide +kernel
def band : ZeroAxisBoundData := ⟨fun _ => 101,0,9,by decide +kernel,101,0,by decide +kernel,fun _ _ => by decide +kernel⟩
/-- 来源票 #2322，历史见证 W2（原历史定理 `sep_zero_axis_explicit_seed`，独审原名 `w2`）。9 个 `101` 上，首值播种的紧带距与 DIF 均为 0，`priorState 100` 的 DIF 等于正数 `(25/27)^9 - (11/13)^9` 且等于带距 1 的界。 -/
theorem w2 : let a := (25/27 : ℚ)^9-(11/13 : ℚ)^9; band.delta = 0 ∧ band.dif .firstValue = 0 ∧ band.dif (.priorState 100) = a ∧ 0 < a ∧ band.bound 1 = a ∧ band.SeedWithinDelta (.priorState 100) 1 := by
  decide +kernel
/-- 来源票 #2322，历史见证 W3（对撞盘点组，独审原名 `w3`）。周期 `(1, 3, 3)`、价格 `[10, 14]` 上，首值播种得 `(0, 0, 0)`、`(2, 1, 2)`，`priorState 0` 首点为 `(5, 5/2, 5)`。 -/
theorem w3 : let f := fun seed t => macdSeq ⟨1,3,3,by decide +kernel,seed,seed,seed⟩ (price [10,14]) t; f .firstValue 0 = ⟨0,0,0⟩ ∧ f .firstValue 1 = ⟨2,1,2⟩ ∧ f (.priorState 0) 0 = ⟨5,5/2,5⟩ := by
  decide +kernel
/-- 来源票 #2322，历史见证 W4（原历史定理 `sep_endpoint_diff_reversed`，独审原名 `w4`）。价格 `[1, 5]` 倒窗 `1` 到 `0` 上，`endpointDiff` 与 `posVar - negVar` 均为 0。 -/
theorem w4 : endpointDiff (price [1,5]) 1 0 = 0 ∧ posVar (price [1,5]) 1 0 - negVar (price [1,5]) 1 0 = 0 := by
  decide +kernel
/-- 来源票 #2322，历史见证 W5（原历史定理 `sep_ma_avg_force_sign`，独审原名 `w5`）。两组输入在主干并列的无向 `maAvgForce` 与带号 `maSignedAvgForce` 下分别得 `(3, -3)` 与 `(2, 0)`。 -/
theorem w5 : let l := price [10,10]; let b := price [8,6]; let c := price [12,8]; [maAvgForce b l 0 1 (by decide +kernel), maSignedAvgForce b l 0 1 (by decide +kernel),maAvgForce c l 0 1 (by decide +kernel),maSignedAvgForce c l 0 1 (by decide +kernel)] = [3,-3,2,0] := by
  decide +kernel
/-- 来源票 #2322，历史见证 W6（原历史定理 `sep_seg_slope_endpoints`，独审原名 `w6`）。外缘 `[0, 10]`、真实端价 `2` 到 `6`、历时 `4` 的段斜率 `segSlope` 为 `1`。 -/
theorem w6 : let s := Seg.ofBounds .up ⟨0,10,by decide +kernel⟩ (span 0 4 (by decide +kernel)) 2 6 (by decide +kernel) (by decide +kernel); segSlope s (segDirectedEndpoints s) (by decide +kernel) = 1 := by
  decide +kernel
/-- 来源票 #2322，历史见证 W7（原历史定理 `sep_impulse_down_orientation`，独审原名 `w7`）。`10` 到 `4` 与 `4` 到 `2` 两段向下单腿的 `impulseFromRest .down` 分别为 `⟨6, 6⟩` 与 `⟨2, 2⟩`。 -/
theorem w7 : impulseFromRest .down (singleton (leg 0 1 (by decide +kernel) 10 4)) = ⟨6,6⟩ ∧ impulseFromRest .down (singleton (leg 2 3 (by decide +kernel) 4 2)) = ⟨2,2⟩ := by
  decide +kernel
/-- 来源票 #2322，历史见证 W8（对撞盘点组，独审原名 `w8`）。向上单腿速度 `5`、基速 `2` 时，`impulseZero` 的 `.endpointDiff` 与 `.posVar` 读数均为 `3`。 -/
theorem w8 : let w := singleton (leg 0 1 (by decide +kernel) 0 5); impulseZero .endpointDiff .up 2 w = 3 ∧ impulseZero .posVar .up 2 w = 3 := by
  decide +kernel
def legWindow (a b c : ImpulseLeg)
    (connected : [a,b,c].IsChain ImpulseLeg.followedBy) :
    ImpulseWindow := ⟨a,[b,c],connected⟩


def breakBW := legWindow (leg 0 1 (by decide +kernel) 0 5)
  (leg 1 2 (by decide +kernel) 5 4) (leg 2 3 (by decide +kernel) 4 6) (by decide +kernel)

def breakCW := legWindow (leg 0 1 (by decide +kernel) 0 4)
  (leg 1 2 (by decide +kernel) 4 3) (leg 2 3 (by decide +kernel) 3 7) (by decide +kernel)

def detourCW := legWindow (leg 0 1 (by decide +kernel) 0 4)
  (leg 1 9 (by decide +kernel) 4 3) (leg 9 10 (by decide +kernel) 3 8) (by decide +kernel)

/-- 来源票 #2322，历史见证 W9a 与 W9b（原历史定理 `sep_impulse_vs_first_breakout`，独审原名 `w9`）。主干 `impulseFromRest .up` 在四组比较窗上分别得 `⟨2, 8⟩`、`⟨4, 9⟩`、`⟨4, 4⟩`、`⟨5, 73/8⟩`。 -/
theorem w9 : impulseFromRest .up breakBW = ⟨2,8⟩ ∧ impulseFromRest .up breakCW = ⟨4,9⟩ ∧ impulseFromRest .up (singleton (leg 0 1 (by decide +kernel) 0 4)) = ⟨4,4⟩ ∧ impulseFromRest .up detourCW = ⟨5,73/8⟩ := by
  decide +kernel
/-- 来源票 #2322，历史见证 W10（对撞盘点组，独审原名 `w10`）。前后窗 `[0, 2]`、`[5, 7]` 可同时挂时间锚 `[2, 5]` 与价格核 `[10, 12]`，反序不满足有序条件。 -/
theorem w10 : let w : ForceWindow := ⟨span 0 2 (by decide +kernel),span 5 7 (by decide +kernel),some (span 2 5 (by decide +kernel),⟨10,12,by decide +kernel⟩),by decide +kernel⟩; w.anchor.isSome = true ∧ ¬ ((span 5 7 (by decide +kernel)).last ≤ (span 0 2 (by decide +kernel)).first) := by
  decide +kernel
/-- 来源票 #2322，历史见证 W11a 与 W11b（原历史定理 `sep_eval_force_orient_and_zero`，独审原名 `w11`）。非奇势在下跌 `[10, 6]` 得 `some 4`；零起点要求前驱得 `none` 且 `forceWeaker .strict` 为假。 -/
theorem w11 : let s := std 0 1 2 3 (by decide +kernel) (by decide +kernel) (by decide +kernel); let p := {s with potential := ⟨fun _ x => max x 0⟩}; let q := {s with endpoint := EndpointConv.withPredecessor}; evalForce p [10,6] .down .earlier = some 4 ∧ evalForce q [0,10,10,15] .up .earlier = none ∧ forceWeaker .strict q [0,10,10,15] .up = false := by
  decide +kernel
def priceTable (legs : List ImpulseLeg) (i : Fin (legs.map (·.seg)).length) :
    DirectedEndpoints (legs.map (·.seg))[i.val] := by
  have hi : i.val < legs.length := by simpa only [List.length_map] using i.isLt
  rw [List.getElem_map]
  exact legs[i.val].prices


def witnessRule : BlockRule.{0} := ⟨fun _ _ _ _ _ => some 1, fun _ _ _ _ _ => true⟩


def oneFrame (h₀ : List ℚ) (f : DivFrame witnessRule 0 h₀) :
    DivAnalysis witnessRule :=
  fun k h => if hk : k = 0 then if hh : h = h₀ then some (hk.symm ▸ (hh.symm ▸ f)) else none else none


def twoFrames (h₀ h₁ : List ℚ) (f : DivFrame witnessRule 0 h₀)
    (g : DivFrame witnessRule 0 h₁) : DivAnalysis witnessRule :=
  fun k h => (oneFrame h₀ f k h).orElse (fun _ => oneFrame h₁ g k h)


def w13aH : List ℚ := [0,10,6,9,7,11]


def w13aLegs : List ImpulseLeg :=
  [leg 0 1 (by decide +kernel) (price w13aH 0) (price w13aH 1),
   leg 1 2 (by decide +kernel) (price w13aH 1) (price w13aH 2),
   leg 2 3 (by decide +kernel) (price w13aH 2) (price w13aH 3),
   leg 3 4 (by decide +kernel) (price w13aH 3) (price w13aH 4),
   leg 4 5 (by decide +kernel) (price w13aH 4) (price w13aH 5)]


def z13a : Center ℚ :=
  ⟨1, (w13aLegs[1]).seg, (w13aLegs[2]).seg, (w13aLegs[3]).seg, [], by decide +kernel, by
    intro s hs; simp at hs⟩


def w13aASteps : List (Seg ℚ) :=
  ((w13aLegs).take 4).map (·.seg)


def w13aAStage : Decomposition ℚ where
  depth := 0
  rule := witnessRule
  steps := w13aASteps
  closingDir? := fun i => w13aASteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  marks := [0]
  ledger := {
    validMarks := by
      refine ⟨by decide +kernel, by decide +kernel, ?_⟩
      intro j h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      decide +kernel
    price := priceTable (w13aLegs.take 4)
    legal := by intro p h; simp at h
    completed := []
    aligned := rfl
    centers := [z13a]
    chronological := by decide +kernel
    actual := by
      intro z h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      decide +kernel
    respectsCuts := by
      intro z h j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h hj
      rcases h with rfl
      (rcases hj with rfl)
      decide +kernel
    accounts := by
      intro b hb
      simp at hb
    origin := 0
    originBounded := by decide +kernel
  }


def w13aAFrame : DivFrame witnessRule 0 w13aH where
  stage := w13aAStage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 4 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 4
  boundary := by
    intro j h
    have eq := Option.some.inj h; subst j; exact ⟨by decide +kernel, Or.inl (by decide +kernel)⟩

def w13bH : List ℚ := [16,20,14,24,16,25]


def w13bLegs : List ImpulseLeg :=
  [leg 0 1 (by decide +kernel) (price w13bH 0) (price w13bH 1),
   leg 1 2 (by decide +kernel) (price w13bH 1) (price w13bH 2),
   leg 2 3 (by decide +kernel) (price w13bH 2) (price w13bH 3),
   leg 3 4 (by decide +kernel) (price w13bH 3) (price w13bH 4),
   leg 4 5 (by decide +kernel) (price w13bH 4) (price w13bH 5)]


def z13b : Center ℚ :=
  ⟨0, (w13bLegs[0]).seg, (w13bLegs[1]).seg, (w13bLegs[2]).seg, [], by decide +kernel, by
    intro s hs; simp at hs⟩


def w13bASteps : List (Seg ℚ) :=
  ((w13bLegs).take 4).map (·.seg)


def w13bAStage : Decomposition ℚ where
  depth := 0
  rule := witnessRule
  steps := w13bASteps
  closingDir? := fun i => w13bASteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  marks := [0]
  ledger := {
    validMarks := by
      refine ⟨by decide +kernel, by decide +kernel, ?_⟩
      intro j h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      decide +kernel
    price := priceTable (w13bLegs.take 4)
    legal := by intro p h; simp at h
    completed := []
    aligned := rfl
    centers := [z13b]
    chronological := by decide +kernel
    actual := by
      intro z h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      decide +kernel
    respectsCuts := by
      intro z h j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h hj
      rcases h with rfl
      (rcases hj with rfl)
      decide +kernel
    accounts := by
      intro b hb
      simp at hb
    origin := 0
    originBounded := by decide +kernel
  }


def w13bAFrame : DivFrame witnessRule 0 w13bH where
  stage := w13bAStage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 4 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 4
  boundary := by
    intro j h
    have eq := Option.some.inj h; subst j; exact ⟨by decide +kernel, Or.inl (by decide +kernel)⟩

def w14H : List ℚ := [0,2,0,2,8,5,10,12,10,12,10,17]


def w14Legs : List ImpulseLeg :=
  [leg 0 1 (by decide +kernel) (price w14H 0) (price w14H 1),
   leg 1 2 (by decide +kernel) (price w14H 1) (price w14H 2),
   leg 2 3 (by decide +kernel) (price w14H 2) (price w14H 3),
   leg 3 4 (by decide +kernel) (price w14H 3) (price w14H 4),
   leg 4 5 (by decide +kernel) (price w14H 4) (price w14H 5),
   leg 5 6 (by decide +kernel) (price w14H 5) (price w14H 6),
   leg 7 8 (by decide +kernel) (price w14H 7) (price w14H 8),
   leg 8 9 (by decide +kernel) (price w14H 8) (price w14H 9),
   leg 9 10 (by decide +kernel) (price w14H 9) (price w14H 10),
   leg 10 11 (by decide +kernel) (price w14H 10) (price w14H 11)]


def p14 : Center ℚ :=
  ⟨0, (w14Legs[0]).seg, (w14Legs[1]).seg, (w14Legs[2]).seg, [], by decide +kernel, by
    intro s hs; simp at hs⟩


def z14 : Center ℚ :=
  ⟨6, (w14Legs[6]).seg, (w14Legs[7]).seg, (w14Legs[8]).seg, [], by decide +kernel, by
    intro s hs; simp at hs⟩


def w14ASteps : List (Seg ℚ) :=
  ((w14Legs).take 9).map (·.seg)


def w14AStage : Decomposition ℚ where
  depth := 0
  rule := witnessRule
  steps := w14ASteps
  closingDir? := fun i => w14ASteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  marks := [0]
  ledger := {
    validMarks := by
      refine ⟨by decide +kernel, by decide +kernel, ?_⟩
      intro j h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      decide +kernel
    price := priceTable (w14Legs.take 9)
    legal := by intro p h; simp at h
    completed := []
    aligned := rfl
    centers := [p14,z14]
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


def w14AFrame : DivFrame witnessRule 0 w14H where
  stage := w14AStage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 9 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 10
  boundary := by
    intro j h
    have eq := Option.some.inj h; subst j; exact ⟨by decide +kernel, Or.inl (by decide +kernel)⟩


def w15H : List ℚ := [7,14,10,12,10,29/2,11,15]


def w15Legs : List ImpulseLeg :=
  [leg 0 1 (by decide +kernel) (price w15H 0) (price w15H 1),
   leg 1 2 (by decide +kernel) (price w15H 1) (price w15H 2),
   leg 2 3 (by decide +kernel) (price w15H 2) (price w15H 3),
   leg 3 4 (by decide +kernel) (price w15H 3) (price w15H 4),
   leg 4 5 (by decide +kernel) (price w15H 4) (price w15H 5),
   leg 5 6 (by decide +kernel) (price w15H 5) (price w15H 6),
   leg 6 7 (by decide +kernel) (price w15H 6) (price w15H 7)]


def z15 : Center ℚ :=
  ⟨1, (w15Legs[1]).seg, (w15Legs[2]).seg, (w15Legs[3]).seg, [], by decide +kernel, by
    intro s hs; simp at hs⟩


def w15Steps : List (Seg ℚ) :=
  ((w15Legs).take 6).map (·.seg)


def w15Stage : Decomposition ℚ where
  depth := 0
  rule := witnessRule
  steps := w15Steps
  closingDir? := fun i => w15Steps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  marks := [0]
  ledger := {
    validMarks := by
      refine ⟨by decide +kernel, by decide +kernel, ?_⟩
      intro j h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      decide +kernel
    price := priceTable (w15Legs.take 6)
    legal := by intro p h; simp at h
    completed := []
    aligned := rfl
    centers := [z15]
    chronological := by decide +kernel
    actual := by
      intro z h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      decide +kernel
    respectsCuts := by
      intro z h j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h hj
      rcases h with rfl
      (rcases hj with rfl)
      decide +kernel
    accounts := by
      intro b hb
      simp at hb
    origin := 0
    originBounded := by decide +kernel
  }


def w15Frame : DivFrame witnessRule 0 w15H where
  stage := w15Stage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 6 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 6
  boundary := by
    intro j h
    have eq := Option.some.inj h; subst j; exact ⟨by decide +kernel, Or.inl (by decide +kernel)⟩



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
/-- 来源票 #2322，历史见证 W13a 与 W13b（原历史定理 `sep_consol_div_disjoint`，独审原名 `w13`）。主干 `ConsolDivEntry` 在 W13a 为真，`ConsolDivRepeat` 在 W13b 为真。 -/
theorem w13 : ConsolDivEntry witnessRule (oneFrame w13aH w13aAFrame) 0 0 w13aH  .up (std 0 1 4 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) .strict = true ∧ ConsolDivRepeat witnessRule (oneFrame w13bH w13bAFrame) 0 0 w13bH  .up (std 2 3 4 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) .strict = true := by
  decide +kernel
/-- 来源票 #2322，历史见证 W14（原历史定理 `sep_trend_div_composite_b`，独审原名 `w14`）。连接段合窗 `[3, 6]` 与离开段 `[10, 11]` 比较，`TrendDiv` 为真。 -/
theorem w14 : TrendDiv witnessRule (oneFrame w14H w14AFrame) 0 0 w14H  .up (std 3 6 10 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)) .strict = true := by
  decide +kernel
/-- 来源票 #2322，历史见证 W15（原历史定理 `sep_div_confirmed_gap_through`，独审原名 `w15`）。跳穿核输入上，主干 `DivConfirmed`（越沿）为真而 `DivTouchedCore`（落核）为假。 -/
theorem w15 : DivConfirmed witnessRule (oneFrame w15H w15Frame) 0 0 w15H [8] .up (std 4 5 6 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) .strict = true ∧ DivTouchedCore witnessRule (oneFrame w15H w15Frame) 0 0 w15H [8] .up (std 4 5 6 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) .strict = false := by
  decide +kernel
/-- 来源票 #2322，历史见证 W16（原历史定理 `sep_trend_end_non_exhaustive`，独审原名 `w16`）。无背驰离开后反向三类点输入上，`trendEndClassify` 对 `.reverseThird` 返回 `true`。 -/
theorem w16 : trendEndClassify witnessRule (twoFrames w16PH w16EH w16PFrame w16EFrame) 0 0 w16PH [8,9] .up (std 3 4 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) .strict .reverseThird = true := by
  decide +kernel
/-- 来源票 #2322，历史见证 W19（原历史定理 `sep_prefix_observable_open_vs_clopen`，独审原名 `w19`）。有理无限路径上的性质「存在时刻 `t` 使 `x t = 1`」满足 `PrefixObservable`。 -/
theorem w19 : PrefixObservable (fun x : Nat → ℚ => ∃ t, x t = 1) := by
  intro x hx
  obtain ⟨t, ht⟩ := hx
  refine ⟨t + 1, fun y hp => ⟨t, ?_⟩⟩
  have e := congrArg (fun xs : List ℚ => xs[t]?) hp
  have bound : t < t + 1 := Nat.lt_succ_self t
  simpa only [prefixOf, List.getElem?_ofFn, dite_eq_left bound,
    Option.some.injEq, ht] using e
def coast (t : Nat) : ℚ := 10 + 5 * (t : ℚ) - (t : ℚ)^2
/-- 来源票 #2322，历史见证 W25（原历史定理 `sep_exhaustion_price_vs_thrust`，独审原名 `w25`）。抛物线轨道 `10 + 5t - t^2` 配常回复 `-2` 的零残余推力满足向上零预算 `ExhaustionHyp`。 -/
theorem w25 : ExhaustionHyp (fun i => coast (i+2) - 2*coast (i+1) + coast i - (-2)) .up 0 0 := by
  constructor
  · decide
  · intro n
    have hz (i : ℕ) : coast (i+2) - 2*coast (i+1) + coast i - (-2) = 0 := by simp [coast]; ring
    simp [hz]
/-- 来源票 #2322，历史见证 W27（原历史定理 `sep_sym_unimodal_even_group`，独审原名 `w27`）。偶长对称单峰列 `[1, 2, 2, 1]` 满足 `SymUnimodalBarGroupHyp` 且 `2 * halfPeakArea = 6`。 -/
theorem w27 : SymUnimodalBarGroupHyp [1,2,2,1] ∧ 2 * halfPeakArea [1,2,2,1] = 6 := by
  exact ⟨⟨by decide +kernel,by decide +kernel,by intro a ha; simp at ha; rcases ha with rfl|rfl|rfl|rfl <;> decide,by decide +kernel⟩,by decide +kernel⟩
def syncA : TaggedMarket :=
  ⟨{⟨0⟩, ⟨1⟩}, (fun t => if t < 2 then [⟨⟨0⟩,.up,10 + (t : ℚ),1⟩,⟨⟨1⟩,.up,10 + (t : ℚ),1⟩] else []),
    (by
      intro t e he
      split at he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp
      · simp at he), 10⟩
/-- 来源票 #2322，历史见证 W28b（原历史定理 `sep_non_identical_sync_pair`，独审原名 `w28b`）。两主体两日同步同向买入市场 `syncA` 不满足 `NonIdenticalTrading`。 -/
theorem w28b : ¬ NonIdenticalTrading syncA := by
  rintro ⟨t, u, a, ha, b, hb, _, excludes⟩
  change a ∈ (if t < 2 then _ else []) at ha
  change b ∈ (if u < 2 then _ else []) at hb
  have ht : t < 2 := by by_contra h; simp [h] at ha
  have hu : u < 2 := by by_contra h; simp [h] at hb
  simp only [ite_eq_left ht, List.mem_cons, List.not_mem_nil, or_false] at ha
  simp only [ite_eq_left hu, List.mem_cons, List.not_mem_nil, or_false] at hb
  have up : a.side = .up := by rcases ha with rfl | rfl <;> rfl
  rcases hb with rfl | rfl
  · exact excludes ⟨⟨0⟩,.up,10 + (t : ℚ),1⟩ (by simp [syncA, ht]) rfl up.symm
  · exact excludes ⟨⟨1⟩,.up,10 + (t : ℚ),1⟩ (by simp [syncA, ht]) rfl up.symm
def restoreA (x : ℚ) : ℚ :=
  if 0 < x then -2 else if x < -1 then 2 else 0


def modelA (rho : ℚ) (force : Nat → ℚ) : Nat → ℚ × ℚ
  | 0 => (1, 0)
  | t + 1 =>
    let (x,v) := modelA rho force t
    let v' := rho * v + restoreA x + force t
    (x + v', v')
def thrust (start : Nat) (f : ℚ) (t : Nat) : ℚ := if t = start then f else 0
def mA (ρ : ℚ) (h : 0 ≤ ρ ∧ ρ ≤ 1) (f : Nat → ℚ) : ThrustModel where
  center := ⟨-1,0,by decide +kernel⟩
  position t := (modelA ρ f t).1
  velocity t := (modelA ρ f t).2
  restoring := restoreA
  thrust := f
  rho := ρ
  rhoBounds := h
  kick _ := rfl
  drift _ := rfl
/-- 来源票 #2322，历史见证 W29 与 W32（原历史定理 `sep_modelA_damping_and_budget`，独审原名 `w29w32`）。锁定研究库 `ChanDyn.ThrustModel` 在 `ρ = 1/2` 与 `ρ = 1` 处的第二步位置与 `BudgetBound` 读数。 -/
theorem w29w32 : let m := mA (1/2) (by decide +kernel); (m (thrust 0 (8/3))).position 2 = 0 ∧ (m (thrust 0 3)).position 2 = 1/2 ∧ (mA 1 (by decide +kernel) (thrust 0 (8/3))).position 2 = 1/3 ∧ BudgetBound (m (thrust 0 (8/3))) 0 2 (8/3) (8/3) ∧ BudgetBound (m (thrust 2 1)) 2 2 1 (5/2) := by
  decide +kernel
def vec (a b : ℚ) (j : Fin 2) : ℚ := if j = 0 then a else b


def bOrbit (k0 k1 : ℚ) (x : Fin 1 → Fin 2 → ℚ) : ℕ → Fin 1 → Fin 2 → ℚ
  | 0 => x
  | t + 1 => fun i =>
    let s := bOrbit k0 k1 x t i
    vec ((1 - k0) * s 0 - k1 * s 1) (s 0)


def modelB (k0 k1 : ℚ) : AsyncAgentSystem 1 2 where
  active _ _ := true
  seen t _ := t
  causal _ _ := le_rfl
  contribute _ v := v
  respond _ _ v := vec ((1 - k0) * v 0 - k1 * v 1) (v 0)
  orbit := bOrbit k0 k1
  initial _ := rfl
  update x t i := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [bOrbit]


def bCoord (k0 k1 : ℚ) (x : Fin 1 → Fin 2 → ℚ) (t : ℕ) (j : Fin 2) : ℚ :=
  (modelB k0 k1).orbit x t 0 j

private theorem bCoord_succ_zero (k0 k1 : ℚ) (x : Fin 1 → Fin 2 → ℚ) (t : ℕ) :
    bCoord k0 k1 x (t+1) 0 = (1-k0)*bCoord k0 k1 x t 0-k1*bCoord k0 k1 x t 1 := rfl

private theorem bCoord_succ_one (k0 k1 : ℚ) (x : Fin 1 → Fin 2 → ℚ) (t : ℕ) :
    bCoord k0 k1 x (t+1) 1 = bCoord k0 k1 x t 0 := rfl

private theorem bCoord_two (c : ℚ) (x : Fin 1 → Fin 2 → ℚ) (t : ℕ) (j : Fin 2) :
    bCoord 1 c x (t+2) j = -c * bCoord 1 c x t j := by
  fin_cases j
  · change bCoord 1 c x (t+2) 0 = -c * bCoord 1 c x t 0
    rw [show t+2 = (t+1)+1 by omega, bCoord_succ_zero, bCoord_succ_one]
    ring
  · change bCoord 1 c x (t+2) 1 = -c * bCoord 1 c x t 1
    rw [show t+2 = (t+1)+1 by omega, bCoord_succ_one, bCoord_succ_zero]
    ring

private theorem twoStep_pow (f : ℕ → ℚ) (c : ℚ) (h : ∀ t, f (t+2) = c * f t)
    (n r : ℕ) : f (2*n+r) = c^n * f r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+r = 2*n+r+2 by omega, h, ih, pow_succ]
    ring

private theorem twoStep_abs (f : ℕ → ℚ) (c : ℚ) (h : ∀ t, f (t+2) = c * f t)
    (t : ℕ) : |f t| = |c|^(t/2) * |f (t%2)| := by
  have he := twoStep_pow f c h (t/2) (t%2)
  rw [show 2*(t/2)+t%2 = t by omega] at he
  rw [he, abs_mul, abs_pow]

private theorem half_lt (f : ℕ → ℚ) (h : ∀ t, f (t+2) = -(1/2) * f t)
    (ε : ℚ) (h0 : |f 0| < ε) (h1 : |f 1| < ε) (t : ℕ) : |f t| < ε := by
  have hr : |f (t%2)| < ε := by
    rcases (show t%2=0 ∨ t%2=1 by omega) with he | he
    · simpa [he] using h0
    · simpa [he] using h1
  rw [twoStep_abs f _ h]
  norm_num
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans_lt hr

private theorem half_eventual (f : ℕ → ℚ) (h : ∀ t, f (t+2) = -(1/2) * f t)
    (ε : ℚ) (he : 0 < ε) : ∃ n : ℕ, ∀ t ≥ n, |f t| < ε := by
  let M := max |f 0| |f 1| + 1
  have hM : 0 < M := by
    have hn : 0 ≤ max |f 0| |f 1| := (abs_nonneg _).trans (le_max_left ..)
    dsimp [M]
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos he hM) (show (1/2:ℚ) < 1 by norm_num)
  refine ⟨2*n, fun t ht => ?_⟩
  have hr : |f (t%2)| ≤ M := by
    rcases (show t%2=0 ∨ t%2=1 by omega) with hh | hh
    · rw [hh]
      exact (le_max_left ..).trans (by dsimp [M]; linarith)
    · rw [hh]
      exact (le_max_right ..).trans (by dsimp [M]; linarith)
  have hp : (1/2:ℚ)^(t/2) ≤ (1/2:ℚ)^n := by
    rw [show t/2=n+(t/2-n) by omega, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  rw [twoStep_abs f _ h]
  norm_num
  calc
    _ ≤ (1/2:ℚ)^n * M := mul_le_mul hp hr (abs_nonneg _) (by positivity)
    _ < ε := (lt_div_iff₀ hM).mp hn


def zeroOne : Fin 1 → Fin 2 → ℚ := fun _ _ => 0

private theorem modelB_half_stable :
    AsymptoticStable (modelB 1 (1/2)) (fun _ => True) zeroOne := by
  refine ⟨trivial, ?_, ?_, ?_⟩
  · intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      funext i d
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      have h0 := congrFun (congrFun ih 0) 0
      have h1 := congrFun (congrFun ih 0) 1
      change bCoord 1 (1/2) zeroOne t 0 = 0 at h0
      change bCoord 1 (1/2) zeroOne t 1 = 0 at h1
      fin_cases d
      · change bCoord 1 (1/2) zeroOne (t+1) 0 = 0
        rw [bCoord_succ_zero, h0, h1]
        ring
      · change bCoord 1 (1/2) zeroOne (t+1) 1 = 0
        rw [bCoord_succ_one, h0]
  · intro ε he
    refine ⟨ε, he, ?_⟩
    intro x _ hx t i d
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change |bCoord 1 (1/2) x t d - 0| < ε
    rw [sub_zero]
    have h0 (j : Fin 2) : |bCoord 1 (1/2) x 0 j| < ε := by
      change |x 0 j| < ε
      simpa [zeroOne] using hx 0 j
    have h1 (j : Fin 2) : |bCoord 1 (1/2) x 1 j| < ε := by
      fin_cases j
      · change |bCoord 1 (1/2) x (0+1) 0| < ε
        rw [bCoord_succ_zero]
        norm_num [abs_mul]
        have hpos := abs_nonneg (bCoord 1 (1/2) x 0 1)
        linarith [h0 1]
      · change |bCoord 1 (1/2) x (0+1) 1| < ε
        exact h0 0
    exact half_lt (fun t => bCoord 1 (1/2) x t d) (fun t => bCoord_two _ _ t d) ε (h0 d) (h1 d) t
  · intro x _ ε he
    obtain ⟨n0, h0⟩ := half_eventual (fun t => bCoord 1 (1/2) x t 0)
      (fun t => bCoord_two _ _ t 0) ε he
    obtain ⟨n1, h1⟩ := half_eventual (fun t => bCoord 1 (1/2) x t 1)
      (fun t => bCoord_two _ _ t 1) ε he
    refine ⟨max n0 n1, ?_⟩
    intro t ht i d
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change |bCoord 1 (1/2) x t d - 0| < ε
    rw [sub_zero]
    fin_cases d
    · exact h0 t ((le_max_left ..).trans ht)
    · exact h1 t ((le_max_right ..).trans ht)

private theorem periodic_not_eventual (f : ℕ → ℚ) (p : ℕ) (hp : 0 < p)
    (period : ∀ t, f (t+p) = f t) (h0 : f 0 = 1) :
    ¬ ∃ n : ℕ, ∀ t ≥ n, |f t| < 1 := by
  have hmul (n : ℕ) : f (p*n) = 1 := by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [Nat.mul_succ, period, ih]
  rintro ⟨n, hn⟩
  have hle : n ≤ p*n := by simpa using Nat.mul_le_mul_right n (show 1 ≤ p by omega)
  have hbad := hn (p*n) hle
  norm_num [hmul] at hbad

private theorem bNotStable (k0 k1 : ℚ) (x : Fin 1 → Fin 2 → ℚ)
    (hn : ¬ ∃ n : ℕ, ∀ t ≥ n, |bCoord k0 k1 x t 0| < 1) :
    ¬ AsymptoticStable (modelB k0 k1) (fun _ => True) zeroOne := by
  intro h
  apply hn
  obtain ⟨n, ht⟩ := h.2.2.2 x trivial 1 (by norm_num)
  refine ⟨n, fun t hnt => ?_⟩
  simpa [bCoord, zeroOne] using ht t hnt 0 0


def oneOsc : Fin 1 → Fin 2 → ℚ := fun _ => vec 1 (-1)

private theorem modelB_period_four (t : ℕ) (j : Fin 2) :
    bCoord 1 1 oneOsc (t+4) j = bCoord 1 1 oneOsc t j := by
  rw [show t+4 = t+2+2 by omega, bCoord_two, bCoord_two]
  ring

private theorem modelB_alternating (t : ℕ) (j : Fin 2) :
    bCoord (5/2) (1/2) oneOsc (t+1) j = -bCoord (5/2) (1/2) oneOsc t j := by
  induction t generalizing j with
  | zero =>
    fin_cases j <;>
      norm_num [bCoord, modelB, bOrbit, oneOsc, vec]
  | succ t ih =>
    fin_cases j
    · change bCoord (5/2) (1/2) oneOsc (t+1+1) 0 = -bCoord (5/2) (1/2) oneOsc (t+1) 0
      conv_rhs => rw [bCoord_succ_zero]
      rw [bCoord_succ_zero, ih 0, ih 1]
      ring
    · change bCoord (5/2) (1/2) oneOsc (t+1+1) 1 = -bCoord (5/2) (1/2) oneOsc (t+1) 1
      conv_rhs => rw [bCoord_succ_one]
      rw [bCoord_succ_one, ih 0]
def cancelA : AsyncAgentSystem 2 1 where
  active _ _ := true
  seen t _ := t
  causal _ _ := le_rfl
  contribute _ v := v
  respond i x _ d := if i = 0 then x d + 1 else x d - 1
  orbit x t i d := if i = 0 then x i d + (t : ℚ) else x i d - (t : ℚ)
  initial x := by funext i d; split <;> simp
  update x t i := by
    funext d
    by_cases h : i = 0 <;> simp [h, Nat.cast_add] <;> ring
/-- 来源票 #2322，历史见证 W34 与 W35（原历史定理 `sep_modelB_async_stability`，独审原名 `w34w35`）。在研究库 `ChanDyn.AsyncAgentSystem` 上锁定 `(1, 1/2)` 全状态渐近稳定、`(1, 1)` 四步周期失稳、`(5/2, 1/2)` 反号失稳与双组相消模型 `cancelA` 失稳；本定理是具体参数点结论，非连续参数域刻画。 -/
theorem w34w35 : AsymptoticStable (modelB 1 (1/2)) (fun _ => True) zeroOne ∧ (∀ t j, bCoord 1 1 oneOsc (t+4) j = bCoord 1 1 oneOsc t j) ∧ ¬ AsymptoticStable (modelB 1 1) (fun _ => True) zeroOne ∧ (∀ t j, bCoord (5/2) (1/2) oneOsc (t+1) j = -bCoord (5/2) (1/2) oneOsc t j) ∧ ¬ AsymptoticStable (modelB (5/2) (1/2)) (fun _ => True) zeroOne ∧ ¬ AsymptoticStable cancelA (fun _ => True) (fun _ _ => 0) := by
  refine ⟨modelB_half_stable, modelB_period_four, ?_, modelB_alternating, ?_,
    ?_⟩
  · exact bNotStable 1 1 oneOsc (periodic_not_eventual (fun t => bCoord 1 1 oneOsc t 0) 4
      (by decide +kernel) (fun t => modelB_period_four t 0) rfl)
  · apply bNotStable (5/2) (1/2) oneOsc
    apply periodic_not_eventual _ 2 (by decide +kernel) _ rfl
    intro t
    rw [show t+2 = t+1+1 by omega, modelB_alternating, modelB_alternating, neg_neg]
  · intro h
    obtain ⟨n, hn⟩ := h.2.2.2 (fun _ _ => 0) trivial 1 (by norm_num)
    have ht := hn (n+1) (by omega) 0 0
    have nonneg : (0 : ℚ) ≤ (n : ℚ) := by positivity
    simp [cancelA, Nat.cast_add, abs_of_nonneg (by linarith : 0 ≤ (n : ℚ) + 1)] at ht
    linarith


namespace Paper
open DivGeometry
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

def strongH : List ℚ := [0, 2, 0, 2, 10, 12, 10, 12, 10, 20]
def stronglegs : List Leg := [
  ⟨⟨0, 1, by decide +kernel⟩, (0 : ℚ), (2 : ℚ)⟩,
  ⟨⟨1, 2, by decide +kernel⟩, (2 : ℚ), (0 : ℚ)⟩,
  ⟨⟨2, 3, by decide +kernel⟩, (0 : ℚ), (2 : ℚ)⟩,
  ⟨⟨3, 4, by decide +kernel⟩, (2 : ℚ), (10 : ℚ)⟩,
  ⟨⟨5, 6, by decide +kernel⟩, (12 : ℚ), (10 : ℚ)⟩,
  ⟨⟨6, 7, by decide +kernel⟩, (10 : ℚ), (12 : ℚ)⟩,
  ⟨⟨7, 8, by decide +kernel⟩, (12 : ℚ), (10 : ℚ)⟩]
def strongsteps := stronglegs.map legSeg

def strongZ0 : Center ℚ where
  start := 0
  a := strongsteps[0]
  b := strongsteps[1]
  c := strongsteps[2]
  more := strongsteps.extract 3 3
  seed := by decide +kernel
  extension := by decide +kernel

def strongZ1 : Center ℚ where
  start := 4
  a := strongsteps[4]
  b := strongsteps[5]
  c := strongsteps[6]
  more := strongsteps.extract 7 7
  seed := by decide +kernel
  extension := by decide +kernel

def strongFrame : DivFrame rule 1 strongH where
  stage := ⟨1, rule, strongsteps, [0], {
    validMarks := by decide +kernel
    price := priceTable stronglegs
    legal := by decide +kernel
    completed := []
    aligned := by decide +kernel
    centers := [strongZ0, strongZ1]
    chronological := by decide +kernel
    actual := by decide +kernel
    respectsCuts := by decide +kernel
    accounts := by decide +kernel
    origin := 0
    originBounded := by decide +kernel }, fun i => strongsteps[i]?.map Seg.dir, by intro _ _; rfl⟩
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
    change 8 < strongH.length ∧ (8 = 8 ∨ 8 + 1 = 8)
    decide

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

def noThirdH : List ℚ := [0, 2, 0, 2, 10, 12, 10, 12, 10, 15, 11, 12, 11]
def noThirdlegs : List Leg := [
  ⟨⟨0, 1, by decide +kernel⟩, (0 : ℚ), (2 : ℚ)⟩,
  ⟨⟨1, 2, by decide +kernel⟩, (2 : ℚ), (0 : ℚ)⟩,
  ⟨⟨2, 3, by decide +kernel⟩, (0 : ℚ), (2 : ℚ)⟩,
  ⟨⟨3, 4, by decide +kernel⟩, (2 : ℚ), (10 : ℚ)⟩,
  ⟨⟨5, 6, by decide +kernel⟩, (12 : ℚ), (10 : ℚ)⟩,
  ⟨⟨6, 7, by decide +kernel⟩, (10 : ℚ), (12 : ℚ)⟩,
  ⟨⟨7, 8, by decide +kernel⟩, (12 : ℚ), (10 : ℚ)⟩,
  ⟨⟨8, 9, by decide +kernel⟩, (10 : ℚ), (15 : ℚ)⟩,
  ⟨⟨9, 10, by decide +kernel⟩, (15 : ℚ), (11 : ℚ)⟩,
  ⟨⟨10, 11, by decide +kernel⟩, (11 : ℚ), (12 : ℚ)⟩,
  ⟨⟨11, 12, by decide +kernel⟩, (12 : ℚ), (11 : ℚ)⟩]
def noThirdsteps := noThirdlegs.map legSeg

def noThirdZ0 : Center ℚ where
  start := 0
  a := noThirdsteps[0]
  b := noThirdsteps[1]
  c := noThirdsteps[2]
  more := noThirdsteps.extract 3 3
  seed := by decide +kernel
  extension := by decide +kernel

def noThirdZ1 : Center ℚ where
  start := 4
  a := noThirdsteps[4]
  b := noThirdsteps[5]
  c := noThirdsteps[6]
  more := noThirdsteps.extract 7 7
  seed := by decide +kernel
  extension := by decide +kernel

def noThirdZ2 : Center ℚ where
  start := 8
  a := noThirdsteps[8]
  b := noThirdsteps[9]
  c := noThirdsteps[10]
  more := noThirdsteps.extract 11 11
  seed := by decide +kernel
  extension := by decide +kernel

def noThirdB0 : Finished noThirdsteps where
  first := 0
  stop := 8
  bounded := by decide +kernel
  centers := [noThirdZ0, noThirdZ1]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel

def noThirdB1 : Finished noThirdsteps where
  first := 8
  stop := 11
  bounded := by decide +kernel
  centers := [noThirdZ2]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel

def noThirdFrame : DivFrame rule 3 noThirdH where
  stage := ⟨3, rule, noThirdsteps, [0, 8, 11], {
    validMarks := by decide +kernel
    price := priceTable noThirdlegs
    legal := by decide +kernel
    completed := [noThirdB0, noThirdB1]
    aligned := by decide +kernel
    centers := [noThirdZ0, noThirdZ1, noThirdZ2]
    chronological := by decide +kernel
    actual := by decide +kernel
    respectsCuts := by decide +kernel
    accounts := by decide +kernel
    origin := 0
    originBounded := by decide +kernel }, fun i => noThirdsteps[i]?.map Seg.dir, by intro _ _; rfl⟩
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 11 at i
    fin_cases i
    all_goals decide
  chronological := by decide +kernel
  opened := none
  boundary := by
    intro j hj
    simp at hj

def subNoThirdH : List ℚ := [0, 2, 0, 2, 10, 12, 10, 12, 10, 15, 11, 12, 11]
def subNoThirdlegs : List Leg := [
  ⟨⟨0, 1, by decide +kernel⟩, (0 : ℚ), (2 : ℚ)⟩,
  ⟨⟨1, 2, by decide +kernel⟩, (2 : ℚ), (0 : ℚ)⟩,
  ⟨⟨2, 3, by decide +kernel⟩, (0 : ℚ), (2 : ℚ)⟩,
  ⟨⟨3, 4, by decide +kernel⟩, (2 : ℚ), (10 : ℚ)⟩,
  ⟨⟨5, 6, by decide +kernel⟩, (12 : ℚ), (10 : ℚ)⟩,
  ⟨⟨6, 7, by decide +kernel⟩, (10 : ℚ), (12 : ℚ)⟩,
  ⟨⟨7, 8, by decide +kernel⟩, (12 : ℚ), (10 : ℚ)⟩,
  ⟨⟨8, 9, by decide +kernel⟩, (10 : ℚ), (15 : ℚ)⟩,
  ⟨⟨9, 10, by decide +kernel⟩, (15 : ℚ), (11 : ℚ)⟩,
  ⟨⟨10, 11, by decide +kernel⟩, (11 : ℚ), (12 : ℚ)⟩,
  ⟨⟨11, 12, by decide +kernel⟩, (12 : ℚ), (11 : ℚ)⟩]
def subNoThirdsteps := subNoThirdlegs.map legSeg

def subNoThirdZ0 : Center ℚ where
  start := 0
  a := subNoThirdsteps[0]
  b := subNoThirdsteps[1]
  c := subNoThirdsteps[2]
  more := subNoThirdsteps.extract 3 3
  seed := by decide +kernel
  extension := by decide +kernel

def subNoThirdZ1 : Center ℚ where
  start := 4
  a := subNoThirdsteps[4]
  b := subNoThirdsteps[5]
  c := subNoThirdsteps[6]
  more := subNoThirdsteps.extract 7 7
  seed := by decide +kernel
  extension := by decide +kernel

def subNoThirdZ2 : Center ℚ where
  start := 8
  a := subNoThirdsteps[8]
  b := subNoThirdsteps[9]
  c := subNoThirdsteps[10]
  more := subNoThirdsteps.extract 11 11
  seed := by decide +kernel
  extension := by decide +kernel

def subNoThirdFrame : DivFrame rule 2 subNoThirdH where
  stage := ⟨2, rule, subNoThirdsteps, [0], {
    validMarks := by decide +kernel
    price := priceTable subNoThirdlegs
    legal := by decide +kernel
    completed := []
    aligned := by decide +kernel
    centers := [subNoThirdZ0, subNoThirdZ1, subNoThirdZ2]
    chronological := by decide +kernel
    actual := by decide +kernel
    respectsCuts := by decide +kernel
    accounts := by decide +kernel
    origin := 0
    originBounded := by decide +kernel }, fun i => subNoThirdsteps[i]?.map Seg.dir, by intro _ _; rfl⟩
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 11 at i
    fin_cases i
    all_goals decide
  chronological := by decide +kernel
  opened := none
  boundary := by
    intro j hj
    simp at hj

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

def strongLowerH : List ℚ := [0, 2, 0, 2, 10, 12, 10, 12, 10, 20]
def strongLowerlegs : List Leg := [
  ⟨⟨8, 9, by decide +kernel⟩, (10 : ℚ), (20 : ℚ)⟩]
def strongLowersteps := strongLowerlegs.map legSeg

def strongLowerFrame : DivFrame rule 0 strongLowerH where
  stage := ⟨0, rule, strongLowersteps, [0], {
    validMarks := by decide +kernel
    price := priceTable strongLowerlegs
    legal := by decide +kernel
    completed := []
    aligned := by decide +kernel
    centers := []
    chronological := by decide +kernel
    actual := by decide +kernel
    respectsCuts := by decide +kernel
    accounts := by decide +kernel
    origin := 0
    originBounded := by decide +kernel }, fun i => strongLowersteps[i]?.map Seg.dir, by intro _ _; rfl⟩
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
def noTopDiv : DivAnalysis rule := fun k h =>
  (atHistory strongFrame k h).orElse (fun _ => atHistory strongLowerFrame k h)

-- W17a：允许跳级与等跨度，但下层跨度必须真的出现在分解中。
/-- 来源票 #2322，历史见证 W17a（对撞盘点组，保留原名）。在 `crossingH` 与链 `[(2, topSpan), (0, topSpan)]` 上，`missingLower` 的主链 `NestedDivChain` 为假；换为 `validLower` 后主链 `NestedDivChain` 为真、严格链 `StrictNestedDivChain` 为假。关于区间套右端点，#2556 已裁定：保留现行，建议另加右端点钉在当下的派生谓词（本条上下层跨度相同，验证下层可观察性及主链与严格链的差别）。 -/
theorem w17a_rejects_unobserved_lower_span :
    DivSegment rule missingLower 2 0 crossingH .up afterBridge .strict topSpan = true ∧
    observedSpan absentLowerFrame topSpan = false ∧
    NestedDivChain rule missingLower 0 crossingH .up afterBridge .strict
      [(2,topSpan), (0,topSpan)] = false ∧
    NestedDivChain rule validLower 0 crossingH .up afterBridge .strict
      [(2,topSpan), (0,topSpan)] = true ∧
    StrictNestedDivChain rule validLower 0 crossingH .up afterBridge .strict
      [(2,topSpan), (0,topSpan)] = false := by
  decide +kernel

-- W17b：上下层都观察到真段也不能替代顶层背驰。
/-- 来源票 #2322，历史见证 W17b（对撞盘点组，保留原名）。上下层均观察到真实段也不能替代顶层背驰，`NestedDivChain` 返回 `false`。 -/
theorem w17b_rejects_top_without_divergence :
    observedSpan strongFrame topSpan = true ∧
    observedSpan strongLowerFrame topSpan = true ∧
    NestedDivChain rule noTopDiv 0 strongH .up afterBridge .strict [(1,topSpan),(0,topSpan)] = false := by
  decide +kernel

def bigTurnNoThird : DivAnalysis rule := fun k h =>
  (atHistory crossingFrame k h).orElse (fun _ =>
    (atHistory noThirdFrame k h).orElse (fun _ => atHistory subNoThirdFrame k h))

-- W18a：已确认小级别背驰，大级别原上涨及盘整后继均存在；
-- 最后次级中枢未出现反向三卖，因此不能判小转大。
/-- 来源票 #2322，历史见证 W18a（对撞盘点组，保留原名）。已确认小级别背驰且大级别原趋势存在，但最后次级中枢未出现反向三卖时，`SmallDivTriggersBigTurn` 返回 `false`。#2556 已裁定：小转大不接入 `firstPoint`，维持现行。 -/
theorem w18a_requires_sublevel_third_sell :
    DivConfirmed rule bigTurnNoThird 2 0 crossingH [11] .up afterBridge .strict = true ∧
    oldTrend? noThirdFrame.stage .up 9 = some ⟨0,9,by decide +kernel⟩ ∧
    subBreak subNoThirdFrame.stage ⟨0,9,by decide +kernel⟩ 9 .down true = false ∧
    SmallDivTriggersBigTurn rule bigTurnNoThird 2 3 0 9 crossingH [11,12,11] .up
      afterBridge .strict = false := by
  decide +kernel

-- W23：前缀在时刻 4 完成核 [6,7]，买价 10 到时刻 5 才重新达到。
def w23Price (t : Nat) : ℚ := ([10, 6, 8, 5, 7] : List ℚ).getD t 10
def w23Legs : List Leg := [
  ⟨⟨1,2,by decide +kernel⟩,6,8⟩, ⟨⟨2,3,by decide +kernel⟩,8,5⟩, ⟨⟨3,4,by decide +kernel⟩,5,7⟩]
def w23Steps := w23Legs.map legSeg
def w23Z : Center ℚ where
  start := 0
  a := w23Steps[0]
  b := w23Steps[1]
  c := w23Steps[2]
  more := []
  seed := by decide +kernel
  extension := by decide +kernel

def w23Formed (depth : Nat) : Decomposition ℚ := ⟨depth, rule, w23Steps, [0], {
    validMarks := by decide +kernel
    price := priceTable w23Legs
    legal := by simp
    completed := []
    aligned := by decide +kernel
    centers := [w23Z]
    chronological := by decide +kernel
    actual := by decide +kernel
    respectsCuts := by decide +kernel
    accounts := by decide +kernel
    origin := 0
    originBounded := by decide +kernel }, fun i => w23Steps[i]?.map Seg.dir, by intro _ _; rfl⟩

def w23Before (depth : Nat) : Decomposition ℚ := ⟨depth, rule, [], [0], {
    validMarks := by decide +kernel
    price := priceTable []
    legal := by simp
    completed := []
    aligned := by decide +kernel
    centers := []
    chronological := by decide +kernel
    actual := by decide +kernel
    respectsCuts := by decide +kernel
    accounts := by decide +kernel
    origin := 0
    originBounded := by decide +kernel }, fun _ => none, by intro _ _; rfl⟩

def w23Read : Chan.Defs.Limits.StageReader ℚ rule := fun depth h =>
  if 5 ≤ h.length then ⟨w23Formed depth, rfl, rfl⟩ else ⟨w23Before depth, rfl, rfl⟩

def w23Buy (d : Decomposition ℚ) : Prop := d.steps.isEmpty = true

/-- 来源票 #2322，历史见证 W23（对撞盘点组，保留原名）。前缀在时刻 4 成核 `[6, 7]`，买于时刻 0（价 10），成枢窗内无平价卖出机会故 `¬ WeakSafetySpec`，但该路径在时刻 5 可平价退出。本断言区分具体路径与全路径规格。 -/
theorem w23_formation_deadline_separates :
    ¬ Chan.Defs.Limits.WeakSafetySpec rule w23Read w23Buy ∧
    w23Z.core.lo = 6 ∧ w23Z.core.hi = 7 ∧
    ∃ exitTime, 0 < exitTime ∧ w23Price 0 ≤ w23Price exitTime := by
  refine ⟨?_, by decide +kernel, by decide +kernel, 5, by decide +kernel, by decide +kernel⟩
  intro safe
  have hbuy : w23Buy (w23Read 0 (Chan.Defs.Limits.prefixOf w23Price 1)).val := by
    change true = true
    decide
  have hz : w23Z ∈ (w23Read 0 (Chan.Defs.Limits.prefixOf w23Price 5)).val.ledger.centers := by
    change w23Z ∈ [w23Z]
    decide
  obtain ⟨t, ht, ht4, hpx⟩ := safe w23Price 0 0 4 (by decide +kernel) hbuy w23Z hz 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have never : ∀ j : Fin 5, 0 < j.val → w23Price j.val < w23Price 0 := by decide +kernel
  exact (not_le_of_gt (never ⟨t, Nat.lt_succ_of_le ht4⟩ ht)) hpx

private theorem w23_after_five (n : Nat) (hn : 5 ≤ n) : w23Price n = 10 := by
  have h : ([10,6,8,5,7] : List ℚ)[n]? = none :=
    List.getElem?_eq_none_iff.mpr hn
  simp [w23Price, List.getD_eq_getElem?_getD, h]

-- 将无界规格限制在同一见证路径；它始终有较晚的非亏损退出。
/-- 来源票 #2322，历史见证 W23 路径断言（对撞盘点组，保留原名）。将无界弱安全限制在具体见证路径 `w23Price` 上成立；本定理是单路径断言，不升级为全路径全称规格（全路径反例见 `w23_global_unbounded_fails`）。 -/
theorem w23_unbounded_on_path (depth buy t : Nat) :
    buy < t →
    w23Buy (w23Read depth (Chan.Defs.Limits.prefixOf w23Price (buy+1))).val →
    (∃ z ∈ (w23Read depth (Chan.Defs.Limits.prefixOf w23Price (t+1))).val.ledger.centers,
      buy < z.c.source.last ∧ z.c.source.last ≤ t) →
    ∃ exitTime, buy < exitTime ∧ w23Price buy ≤ w23Price exitTime := by
  intro _ _ _
  refine ⟨buy + 5, by omega, ?_⟩
  rw [w23_after_five (buy+5) (by omega)]
  by_cases hbuy : buy < 5
  · have h : ∀ j : Fin 5, w23Price j.val ≤ 10 := by decide +kernel
    exact h ⟨buy, hbuy⟩
  · rw [w23_after_five buy (by omega)]

-- W24：第 k 轮先平走 k 步，再到 1、-1、0；每轮开头的平段越来越长。
def w24Start : Nat → Nat
  | 0 => 0
  | k+1 => w24Start k + k + 3

def w24Price (t : Nat) : ℚ :=
  if (List.range (t+1)).any (fun k => t == w24Start k + k + 1) then 1
  else if (List.range (t+1)).any (fun k => t == w24Start k + k + 2) then -1
  else 0

/-- 来源票 #2322，历史见证 W24 序列前 12 项读数（独审 `Regression.lean` 第 1409 行匿名 `example`）。 -/
theorem w24_prefix_values : (List.range 12).map w24Price = [0,1,-1,0,0,1,-1,0,0,0,1,-1] := by
  decide +kernel

private theorem w24Start_mono : Monotone w24Start :=
  monotone_nat_of_le_succ fun k => by
    rw [w24Start]
    omega

private theorem w24_flat (k t : Nat)
    (hl : w24Start k ≤ t) (hu : t ≤ w24Start k + k) : w24Price t = 0 := by
  have outside (i : Nat) (off : Nat) (h₁ : 1 ≤ off) (h₂ : off ≤ 2) :
      t ≠ w24Start i + i + off := by
    by_cases hik : i < k
    · have h := w24Start_mono (Nat.succ_le_of_lt hik)
      rw [w24Start] at h
      omega
    · have h := w24Start_mono (Nat.le_of_not_gt hik)
      omega
  have none (off : Nat) (h₁ : 1 ≤ off) (h₂ : off ≤ 2) :
      (List.range (t+1)).any (fun i => t == w24Start i + i + off) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨i, _, he⟩ := List.any_eq_true.mp h
    exact outside i off h₁ h₂ (beq_iff_eq.mp he)
  simp [w24Price, none 1 (by decide +kernel) (by decide +kernel), none 2 (by decide +kernel) (by decide +kernel)]

/-- 来源票 #2322，历史见证 W24（对撞盘点组，保留原名）。递增平段路径 `w24Price` 对任意自然数 `bound` 与任意读层器 `readStage` 在层 0 均不满足 `LivenessHyp`。 -/
theorem w24_no_uniform_bound (readStage : Chan.Defs.Limits.StageReader ℚ rule) (bound : Nat) :
    ¬ Chan.Hypotheses.LivenessHyp rule readStage 0 bound w24Price := by
  intro live
  let k := bound + 1
  obtain ⟨t, ht, seg, _, hf, hl, _, hp⟩ := live (w24Start k) .up
  have hh := seg.source.ordered
  change w24Price seg.source.first < w24Price seg.source.last at hp
  rw [w24_flat k _ hf (by omega), w24_flat k _ (by omega) (by omega)] at hp
  exact (lt_irrefl 0) hp
namespace PullbackRegression

open Chan.Defs.Order Chan.Hypotheses

def z : Bar ℚ := ⟨0,1,by decide +kernel⟩
def linear (p : ℚ) : ℚ := if 1 < p then -(p-1) else if p < 0 then -p else 0
def constant (p : ℚ) : ℚ := if 1 < p then -2 else if p < 0 then 2 else 0

-- W26：线性力在核沿附近达不到一致下界；常数力在远处达不到线性下界。
/-- 来源票 #2322，历史见证 W26（对撞盘点组，保留原名）。在核 `[0, 1]` 上，线性胡克回复满足 `LinearPullbackHyp`（`κ = 1, slack = 0`）而不满足任意正一致下界 `PullbackHyp`；常强度回复满足 `PullbackHyp`（强度 2）而不满足该线性参数。 -/
theorem w26_incomparable_pullbacks :
    LinearPullbackHyp z linear 1 0 ∧ (∀ strength, ¬ PullbackHyp z linear strength) ∧
    PullbackHyp z constant 2 ∧ ¬ LinearPullbackHyp z constant 1 0 := by
  refine ⟨⟨by decide +kernel, by decide +kernel, ?_⟩, ?_, ⟨by decide +kernel, ?_⟩, ?_⟩
  · intro p
    constructor
    · intro h
      change p < 0 at h
      have hn : ¬ (1 : ℚ) < p := by linarith
      simp [linear, z, hn, h]
    · intro h
      change (1 : ℚ) < p at h
      simp [linear, z, h]
  · intro strength h
    have hp : z.hi < 1 + strength/2 := by
      change (1 : ℚ) < 1 + strength/2
      linarith [h.1]
    have hh := (h.2 (1 + strength/2)).2 hp
    change (1 : ℚ) < 1 + strength/2 at hp
    simp only [linear, ite_eq_left hp] at hh
    linarith [h.1]
  · intro p
    constructor
    · intro h
      change p < 0 at h
      have hn : ¬ (1 : ℚ) < p := by linarith
      simp [constant, hn, h]
    · intro h
      change (1 : ℚ) < p at h
      simp [constant, h]
  · intro h
    have hh := (h.2.2 10).2 (by decide +kernel)
    exact (show ¬ ((-2 : ℚ) ≤ -(1 * (10 - 1)) + 0) by decide +kernel) hh

end PullbackRegression

def stageClock : StageReader ℚ rule := fun k h =>
  if k+1 ≤ h.length then ⟨w23Formed k,rfl,rfl⟩ else ⟨w23Before k,rfl,rfl⟩
def completeClock (_ : Unit) (d : Decomposition ℚ) : Prop := d.steps ≠ []
/-- 来源票 #2322，L4 辅助引理（独审原名 `clock_read`）。`stageClock` 在第 `k` 层完成当且仅当观测前缀长度满足 `k + 1 ≤ n`。 -/
theorem clock_read (k n : Nat) (x : InfPath ℚ) :
    completeClock () (stageClock k (prefixOf x n)).val ↔ k+1 ≤ n := by
  simp only [stageClock,prefixOf,List.length_ofFn]
  split <;> rename_i h
  · simp [completeClock,w23Formed,w23Steps,w23Legs,h]
  · simp [completeClock,w23Before,h]
/-- 来源票 #2322，L4（有界终结按层取界正例，独审原名 `per_layer`）。对读层器 `stageClock`，按层取界 `B(k) = k + 1` 时每层均可按期完成。#2556 已裁定：统一界、按层界、指定层三种规格并列，现行定义不改；此处只陈述现行取值，不判对错。 -/
theorem per_layer (x : InfPath ℚ) (n k : Nat) : ∃ m, n < m ∧ m ≤ n+(k+1) ∧ completeClock () (stageClock k (prefixOf x m)).val := by
  refine ⟨n+(k+1),by omega,le_rfl,(clock_read ..).mpr (by omega)⟩
/-- 来源票 #2322，L4（有界终结统一跨层界否证，独审原名 `no_uniform`）。固定 `rule`、`stageClock`，令 `live`、`pending` 恒真，`complete = completeClock`、`promoted` 恒假，则对每个跨层常数界 `B`，主干 `BoundedTerminationSpec` 均失败。#2556 已裁定：统一界、按层界、指定层三种规格并列，现行定义不改；此处只陈述现行取值，不判对错。 -/
theorem no_uniform (B : Nat) :
    ¬ BoundedTerminationSpec rule stageClock (fun _ => True) B (fun (_ : Unit) _ => True) completeClock (fun _ _ => False) := by
  intro H
  let x : InfPath ℚ := fun _ => 0
  obtain ⟨m,_,hm,hh|⟨_,_,hh⟩⟩ := H x trivial 0 B () trivial
  · have := (clock_read ..).mp hh
    omega
  · exact hh
/-- 来源票 #2322，历史见证 W22（对撞盘点组，独审原名 `w22`）。本例固定 `live`、`pending`、`complete` 恒真，`promoted` 恒假；`bound = 0` 时不存在 `n < m ≤ n`，故任意读层器在这组参数下均不满足 `BoundedTerminationSpec`。 -/
theorem w22 (rs : StageReader ℚ rule) :
    ¬ BoundedTerminationSpec rule rs (fun _ => True) 0 (fun (_ : Unit) _ => True) (fun _ _ => True) (fun _ _ => False) := by
  intro H
  obtain ⟨m,hm,hm',_⟩ := H (fun _ => 0) trivial 0 0 () trivial
  omega
def tf (z : Bar ℚ) (x : ℚ) : ThrustModel where
  center := z
  position _ := x
  velocity _ := 0
  restoring _ := 0
  thrust _ := 0
  rho := 0
  rhoBounds := by decide +kernel
  kick _ := by norm_num
  drift _ := by simp
/-- 来源票 #2322，历史见证 W33（对撞盘点组，独审原名 `w33`）。在研究库 `ChanDyn.ThrustModel` 上，起点 `1/2` 位于核 `[0, 1]` 内且期限为 `0` 时，`BoundedReturn` 为假。 -/
theorem w33 : ¬ BoundedReturn (tf ⟨0,1,by decide +kernel⟩ (1/2)) 0 0 := by
  rintro ⟨_,k,_⟩
  exact Fin.elim0 k
def staticWell (z : Bar ℚ) (p : ℚ) (f : ℚ → ℚ) : WellModel where
  center := z
  position _ := p
  velocity _ := 0
  restoring _ := f
  externalForce _ := -f p
  rho := 0
  rhoBounds := by decide +kernel
  kick _ := by simp
  drift _ := by simp
/-- 来源票 #2322，历史见证 W31（对撞盘点组，独审原名 `w31`）。在研究库 `ChanDyn.WellModel` 上，核 `[0, 1]` 外恒停于 `5` 的轨道对任意步数 `n` 均不满足 `FallsFromRest`。 -/
theorem w31 (n : Nat) : ¬ FallsFromRest (staticWell ⟨0,1,by decide +kernel⟩ 5 (fun _ => 0)) 0 n := by
  intro h
  exact (by decide +kernel : ¬ (5 : ℚ) ≤ 1) h.2.2.2.2
def symF (p : ℚ) := if p > 2 then -(p-2) else if p < 0 then -p else if p=1 then 1 else 0
/-- 来源票 #2322，历史见证 W30（对撞盘点组，独审原名 `w30`）。在研究库 `ChanDyn.WellModel` 上，核 `[0, 2]`、中点回复 1 且外侧等距反号的回复场满足 `WellSymmetric`。 -/
theorem w30 : WellSymmetric (staticWell ⟨0,2,by decide +kernel⟩ 0 symF) := by
  intro t r hr
  change symF (0-r) = -symF (2+r)
  by_cases h : r = 0
  · subst r; decide +kernel
  · have pos := lt_of_le_of_ne hr (Ne.symm h)
    simp only [symF,ite_eq_right (show ¬ 2 < 0-r by linarith),ite_eq_left (show 0-r < 0 by linarith),ite_eq_left (show 2 < 2+r by linarith)]
    ring
def tape28 : TaggedMarket := ⟨{⟨0⟩,⟨1⟩},fun t => if t=0 then [⟨⟨0⟩,.up,10,1⟩,⟨⟨1⟩,.up,11,1⟩] else [],by
  intro t e he; split at he
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl <;> simp
  · simp at he, 9⟩
def empty28 : TaggedMarket := ⟨∅,fun _ => [],by simp,9⟩
/-- 来源票 #2322，历史见证 W28a（对撞盘点组，独审原名 `w28a`）。同刻两笔 `10, 11` 取末笔估值 `11` 满足 `EfficientPriceMarket`；空成交带开盘价 `9` 则各时刻 `tradePrice` 恒为 `9`。 -/
theorem w28a : EfficientPriceMarket tape28 (fun _ => 11) ∧ (∀ t, tradePrice empty28 t = 9) := by
  constructor
  · intro t
    induction t with
    | zero => rfl
    | succ t ih => simpa [tradePrice,tape28] using ih
  · intro t
    induction t with
    | zero => rfl
    | succ t ih => simpa [tradePrice,empty28] using ih
def recipe12 : ForceRecipe := ⟨⟨fun pre x => if 2 ≤ pre.length then x else 0⟩,.endpointDiff,.fromRest⟩
/-- 来源票 #2322，历史见证 W12（对撞盘点组，独审原名 `w12`）。纸面原输入重复同一非点跨度（要求 `1 ≤ 0`，非法）；此处记录非法断言与修正后的合法输入（时间依赖势、`.fromRest`、合法窗 `[0, 1]` 与 `[2, 3]`），平移 1 改变读数故 `¬ ReadingShiftInvariant`。 -/
theorem w12 : ¬ReadingShiftInvariant recipe12 ∧ ¬ ((span 0 1 (by decide +kernel)).last ≤ (span 0 1 (by decide +kernel)).first) := by
  constructor
  · intro H
    have eq := H (std 0 1 2 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)).window [0,0,0,0] .up .later 1
    revert eq; decide +kernel
  · decide
def bigBH : List ℚ := [0, 2, 0, 2, 10, 12, 10, 12, 10, 15, 8, 9, 8]
def bigBlegs : List Leg := [
  ⟨⟨0, 1, by decide +kernel⟩, (0 : ℚ), (2 : ℚ)⟩,
  ⟨⟨1, 2, by decide +kernel⟩, (2 : ℚ), (0 : ℚ)⟩,
  ⟨⟨2, 3, by decide +kernel⟩, (0 : ℚ), (2 : ℚ)⟩,
  ⟨⟨3, 4, by decide +kernel⟩, (2 : ℚ), (10 : ℚ)⟩,
  ⟨⟨5, 6, by decide +kernel⟩, (12 : ℚ), (10 : ℚ)⟩,
  ⟨⟨6, 7, by decide +kernel⟩, (10 : ℚ), (12 : ℚ)⟩,
  ⟨⟨7, 8, by decide +kernel⟩, (12 : ℚ), (10 : ℚ)⟩,
  ⟨⟨8, 9, by decide +kernel⟩, (10 : ℚ), (15 : ℚ)⟩,
  ⟨⟨9, 10, by decide +kernel⟩, (15 : ℚ), (8 : ℚ)⟩,
  ⟨⟨10, 11, by decide +kernel⟩, (8 : ℚ), (9 : ℚ)⟩,
  ⟨⟨11, 12, by decide +kernel⟩, (9 : ℚ), (8 : ℚ)⟩]
def bigBsteps := bigBlegs.map legSeg

def bigBZ0 : Center ℚ where
  start := 0
  a := bigBsteps[0]
  b := bigBsteps[1]
  c := bigBsteps[2]
  more := bigBsteps.extract 3 3
  seed := by decide +kernel
  extension := by decide +kernel

def bigBZ1 : Center ℚ where
  start := 4
  a := bigBsteps[4]
  b := bigBsteps[5]
  c := bigBsteps[6]
  more := bigBsteps.extract 7 7
  seed := by decide +kernel
  extension := by decide +kernel

def bigBZ2 : Center ℚ where
  start := 8
  a := bigBsteps[8]
  b := bigBsteps[9]
  c := bigBsteps[10]
  more := bigBsteps.extract 11 11
  seed := by decide +kernel
  extension := by decide +kernel

def bigBB0 : Finished bigBsteps where
  first := 0
  stop := 8
  bounded := by decide +kernel
  centers := [bigBZ0, bigBZ1]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel

def bigBB1 : Finished bigBsteps where
  first := 8
  stop := 11
  bounded := by decide +kernel
  centers := [bigBZ2]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel

def bigBFrame : DivFrame rule 1 bigBH where
  stage := ⟨1, rule, bigBsteps, [0, 8, 11], {
    validMarks := by decide +kernel
    price := priceTable bigBlegs
    legal := by decide +kernel
    completed := [bigBB0, bigBB1]
    aligned := by decide +kernel
    centers := [bigBZ0, bigBZ1, bigBZ2]
    chronological := by decide +kernel
    actual := by decide +kernel
    respectsCuts := by decide +kernel
    accounts := by decide +kernel
    origin := 0
    originBounded := by decide +kernel }, fun i => bigBsteps[i]?.map Seg.dir, by intro _ _; rfl⟩
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 11 at i
    fin_cases i
    all_goals decide
  chronological := by decide +kernel
  opened := none
  boundary := by
    intro j hj
    simp at hj

def subBH : List ℚ := [0, 2, 0, 2, 10, 12, 10, 12, 10, 15, 8, 9, 8]
def subBlegs : List Leg := [
  ⟨⟨0, 1, by decide +kernel⟩, (0 : ℚ), (2 : ℚ)⟩,
  ⟨⟨1, 2, by decide +kernel⟩, (2 : ℚ), (0 : ℚ)⟩,
  ⟨⟨2, 3, by decide +kernel⟩, (0 : ℚ), (2 : ℚ)⟩,
  ⟨⟨3, 4, by decide +kernel⟩, (2 : ℚ), (10 : ℚ)⟩,
  ⟨⟨5, 6, by decide +kernel⟩, (12 : ℚ), (10 : ℚ)⟩,
  ⟨⟨6, 7, by decide +kernel⟩, (10 : ℚ), (12 : ℚ)⟩,
  ⟨⟨7, 8, by decide +kernel⟩, (12 : ℚ), (10 : ℚ)⟩,
  ⟨⟨8, 9, by decide +kernel⟩, (10 : ℚ), (15 : ℚ)⟩,
  ⟨⟨9, 10, by decide +kernel⟩, (15 : ℚ), (8 : ℚ)⟩,
  ⟨⟨10, 11, by decide +kernel⟩, (8 : ℚ), (9 : ℚ)⟩,
  ⟨⟨11, 12, by decide +kernel⟩, (9 : ℚ), (8 : ℚ)⟩]
def subBsteps := subBlegs.map legSeg

def subBZ0 : Center ℚ where
  start := 0
  a := subBsteps[0]
  b := subBsteps[1]
  c := subBsteps[2]
  more := subBsteps.extract 3 3
  seed := by decide +kernel
  extension := by decide +kernel

def subBZ1 : Center ℚ where
  start := 4
  a := subBsteps[4]
  b := subBsteps[5]
  c := subBsteps[6]
  more := subBsteps.extract 7 9
  seed := by decide +kernel
  extension := by decide +kernel

def subBZ2 : Center ℚ where
  start := 8
  a := subBsteps[8]
  b := subBsteps[9]
  c := subBsteps[10]
  more := subBsteps.extract 11 11
  seed := by decide +kernel
  extension := by decide +kernel

def subBFrame : DivFrame rule 0 subBH where
  stage := ⟨0, rule, subBsteps, [0], {
    validMarks := by decide +kernel
    price := priceTable subBlegs
    legal := by decide +kernel
    completed := []
    aligned := by decide +kernel
    centers := [subBZ0, subBZ1]
    chronological := by decide +kernel
    actual := by decide +kernel
    respectsCuts := by decide +kernel
    accounts := by decide +kernel
    origin := 0
    originBounded := by decide +kernel }, fun i => subBsteps[i]?.map Seg.dir, by intro _ _; rfl⟩
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 11 at i
    fin_cases i
    all_goals decide
  chronological := by decide +kernel
  opened := none
  boundary := by
    intro j hj
    simp at hj

def preBH : List ℚ := [0, 2, 0, 2, 10, 12, 10, 12, 10, 15]
def preBlegs : List Leg := [
  ⟨⟨0, 1, by decide +kernel⟩, (0 : ℚ), (2 : ℚ)⟩,
  ⟨⟨1, 2, by decide +kernel⟩, (2 : ℚ), (0 : ℚ)⟩,
  ⟨⟨2, 3, by decide +kernel⟩, (0 : ℚ), (2 : ℚ)⟩,
  ⟨⟨3, 4, by decide +kernel⟩, (2 : ℚ), (10 : ℚ)⟩,
  ⟨⟨5, 6, by decide +kernel⟩, (12 : ℚ), (10 : ℚ)⟩,
  ⟨⟨6, 7, by decide +kernel⟩, (10 : ℚ), (12 : ℚ)⟩,
  ⟨⟨7, 8, by decide +kernel⟩, (12 : ℚ), (10 : ℚ)⟩]
def preBsteps := preBlegs.map legSeg

def preBZ0 : Center ℚ where
  start := 0
  a := preBsteps[0]
  b := preBsteps[1]
  c := preBsteps[2]
  more := preBsteps.extract 3 3
  seed := by decide +kernel
  extension := by decide +kernel

def preBZ1 : Center ℚ where
  start := 4
  a := preBsteps[4]
  b := preBsteps[5]
  c := preBsteps[6]
  more := preBsteps.extract 7 7
  seed := by decide +kernel
  extension := by decide +kernel

def preBFrame : DivFrame rule 1 preBH where
  stage := ⟨1, rule, preBsteps, [0], {
    validMarks := by decide +kernel
    price := priceTable preBlegs
    legal := by decide +kernel
    completed := []
    aligned := by decide +kernel
    centers := [preBZ0, preBZ1]
    chronological := by decide +kernel
    actual := by decide +kernel
    respectsCuts := by decide +kernel
    accounts := by decide +kernel
    origin := 0
    originBounded := by decide +kernel }, fun i => preBsteps[i]?.map Seg.dir, by intro _ _; rfl⟩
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
    change 8 < preBH.length ∧ (8 = 8 ∨ 8 + 1 = 8)
    decide

def analyB : DivAnalysis rule := fun k h => (atHistory preBFrame k h).orElse (fun _ => (atHistory bigBFrame k h).orElse (fun _ => atHistory subBFrame k h))
/-- 来源票 #2322，历史见证 W18b（对撞盘点组，独审原名 `w18b`）。层 1/0 实造帧上大层无反向三卖、次级 `departureIndex? = some 8`，主干 `TurnWithoutSameLevelDiv` 为真。#2556 已裁定：小转大不接入 `firstPoint`，维持现行。 -/
theorem w18b : let sp := {afterBridge with potential := ⟨fun _ _ => 0⟩}
               oldTrend? bigBFrame.stage .up 9 = some ⟨0,9,by decide⟩ ∧
               bigBZ1.departureIndex? .down bigBsteps = none ∧
               subBZ1.departureIndex? .down subBsteps = some 8 ∧
               TurnWithoutSameLevelDiv rule analyB 1 0 preBH [8,9,8] .up sp .strict = true := by decide +kernel

open Chan.Defs.Dynamics.DivGeometry
/-- 来源票 #2322，历史见证 W17a 字面跨度版（对撞盘点组，保留原名）。在精确跨度 `[4, 7]` 跳层相等时，若层 0 在整历史与截断前缀均未观察到该跨度，则 `NestedDivChain` 返回 `false`。 -/
theorem w17a_literal (a : DivAnalysis rule) (h : List ℚ) (n : Nat) (d : Dir) (s : ForceSpec) (m : ForceCompareMode)
    (ho : (a 0 h).any (fun f => observedSpan f ⟨4,7,by decide⟩) = false)
    (hp : (a 0 (h.take 8)).any (fun f => observedSpan f ⟨4,7,by decide⟩) = false) :
    NestedDivChain rule a n h d s m [(2,⟨4,7,by decide⟩),(0,⟨4,7,by decide⟩)] = false := by
  simp [NestedDivChain,checkedChain,ho,hp]
/-- 来源票 #2322，历史见证 W17b 字面跨度版（对撞盘点组，保留原名）。若顶层跨度 `[0, 6]` 不构成 `DivSegment`，则 `NestedDivChain` 对 `[(1, [0, 6]), (0, [4, 6])]` 返回 `false`。 -/
theorem w17b_literal (a : DivAnalysis rule) (h : List ℚ) (n : Nat) (d : Dir) (s : ForceSpec) (m : ForceCompareMode)
    (ht : DivSegment rule a 1 n h d s m ⟨0,6,by decide⟩ = false) :
    NestedDivChain rule a n h d s m [(1,⟨0,6,by decide⟩),(0,⟨4,6,by decide⟩)] = false := by
  simp [NestedDivChain,checkedChain,ht]
/-- 来源票 #2322，历史见证 W18a 无原趋势版（对撞盘点组，保留原名）。层 1 在切点 4 无原趋势（`oldTrend? = none`）时，`SmallDivTriggersBigTurn` 返回 `false`。 -/
theorem w18a_literal (a : DivAnalysis rule) (h tail : List ℚ) (n : Nat) (d : Dir) (s : ForceSpec) (m : ForceCompareMode)
    (g : DivFrame rule 1 (h++tail)) (hg : a 1 (h++tail) = some g) (ho : oldTrend? g.stage d 4 = none) :
    SmallDivTriggersBigTurn rule a 0 1 n 4 h tail d s m = false := by
  cases hs : a 0 (h++tail) <;> simp [SmallDivTriggersBigTurn,hg,hs,ho]
/-- 来源票 #2322，历史见证 W23 全局无界规格反例（对撞盘点组，保留原名）。对同一读层器 `w23Read` 与买点 `w23Buy`，同前缀后续恒为 `0` 的路径反驳全路径规格 `UnboundedWeakSafetySpec`，说明单路径退出不等同于全路径规格。 -/
theorem w23_global_unbounded_fails : ¬UnboundedWeakSafetySpec rule w23Read w23Buy := by
  intro safe
  let x : Nat → ℚ := fun t => ([10,6,8,5,7] : List ℚ).getD t 0
  have hb : w23Buy (w23Read 0 (prefixOf x 1)).val := by rfl
  have hz : w23Z ∈ (w23Read 0 (prefixOf x 5)).val.ledger.centers := by decide +kernel
  obtain ⟨t,ht,hx⟩ := safe x 0 0 4 (by decide) hb ⟨w23Z,hz,by decide +kernel,by decide +kernel⟩
  by_cases hs : t < 5
  · have small : ∀ j : Fin 5, 0 < j.val → x j.val < x 0 := by decide +kernel
    exact (not_le_of_gt (small ⟨t,hs⟩ ht)) hx
  · have hl : ([10,6,8,5,7] : List ℚ)[t]? = none := List.getElem?_eq_none_iff.mpr (by change 5 ≤ t; omega)
    change (10 : ℚ) ≤ ([10,6,8,5,7] : List ℚ).getD t 0 at hx
    simp [List.getD_eq_getElem?_getD,hl] at hx
    norm_num at hx
end Paper

namespace Ties
open Chan.Proofs.CanonicalTower Chan.Proofs.CleanSplit
def rankFn {P : Type} [LinearOrder P] (xs : List (Seg P)) (i j : Nat) : Option Nat :=
  if i = 0 ∧ (j = 3 ∨ j = 4) ∧ j ≤ xs.length ∧ CanSeedCenter xs 0 then some 1 else none
def r : BlockRule.{0} where
  rank := fun _ xs _ i j => rankFn xs i j
  confirmed := fun _ _ _ _ _ => false
/-- 来源票 #2322，W20/W21 辅助定理（独审原名 `Ties.laws`）。平局块规则 `Ties.r` 满足五项接口律 `InterfaceLaws`。 -/
theorem laws : InterfaceLaws r := by
  intro A B _ _ k xs ys f past i j
  unfold checkStageInterfaceLaws
  simp only [r,rankFn,List.length_map,canSeedCenter_mapEmb,canSeedCenter_dual]
  by_cases hh : i = 0 ∧ (j = 3 ∨ j = 4) ∧ j ≤ xs.length ∧ CanSeedCenter xs 0
  · obtain ⟨rfl,hj,hb,hc⟩ := hh
    rcases hj with rfl|rfl <;> simp [hb,hc,List.range_succ]
  · simp [hh]
def base : AltSeq ℚ := ⟨w13aASteps,by decide +kernel⟩
def t : LevelTower r .firstSegment base :=
  ⟨⟨[⟨[0,3],by decide,by decide,by decide +kernel⟩],by decide +kernel⟩,by decide +kernel,by decide +kernel⟩
/-- 来源票 #2322，历史见证 W20（对撞盘点组，独审原名 `Ties.w20`）。对满足接口律的平局规则 `Ties.r` 与常值抽取器，`DecompExistsSpec` 成立。 -/
theorem w20 : DecompExistsSpec r .firstSegment (fun _ => base) := by
  intro _
  refine ⟨t,?_,fun _ => ⟨3,[],rfl,?_⟩⟩
  · change ValidDecomp t = true; decide +kernel
  · change (r.rank 0 base.items [] 0 3).isSome = true; decide +kernel
/-- 来源票 #2322，历史见证 W21（对撞盘点组，独审原名 `Ties.w21`）。同一平局规则 `Ties.r` 在 `winners = [3, 4]` 处无法生成唯一规范首块，故 `¬ CanonicalUniqueSpec`（反例不依赖破坏 `InterfaceLaws`）。 -/
theorem w21 : ¬ CanonicalUniqueSpec r .firstSegment (fun _ => base) := by
  intro spec
  obtain ⟨a,_⟩ := spec laws []
  have run := run_of_localCanonical a.val a.property.2
  generalize heq : a.val.cuts = rows at run
  cases run with
  | top h => exact (by decide +kernel : r.ends 0 base.items [] 0 ≠ []) h
  | next _ det _ =>
    obtain ⟨_,_,walk⟩ := blocks_walk r 0 base.items det
    cases walk with
    | stop h => exact (by decide +kernel : r.ends 0 base.items [] 0 ≠ []) h
    | step he _ =>
      have h : winners r 0 base.items [] 0 = [3,4] := by decide +kernel
      rw [h] at he
      simp at he
end Ties

/-- 来源票 #2322，历史见证 W13 合并版（原历史定理 `sep_consol_div_disjoint`，独审原名 `w13_combined`）。主干 `ConsolDiv` 在 W13a（入枢窗）与 W13b（再离窗）两个指名窗上均求值为 `true`。 -/
theorem w13_combined :
    ConsolDiv witnessRule (oneFrame w13aH w13aAFrame) 0 0 w13aH .up (std 0 1 4 5 (by decide) (by decide) (by decide)) .strict = true ∧
    ConsolDiv witnessRule (oneFrame w13bH w13bAFrame) 0 0 w13bH .up (std 2 3 4 5 (by decide) (by decide) (by decide)) .strict = true := by decide +kernel

/-- 来源票 #2322（独审 `Lemmas.lean`，保留原名 `reversed_interval_endpoint_counterexample`）。
去掉 `s ≤ e` 前提允许倒窗时，`maSignedArea_eq_endpointDiff` 失败：
在阶跃价格 `0, 2, 2, ...`、快慢参数 `α = 1` 与 `α = 1/2`、倒窗 `s = 3, e = 0` 上，
左侧 `maSignedArea f g 3 0 = 0`，右侧端点差为 `-3/2`。 -/
theorem reversed_interval_endpoint_counterexample :
    let x : Nat → ℚ := fun t => if t = 0 then 0 else 2
    let f := emaSeq ⟨1, by decide, by decide, .firstValue⟩ x
    let g := emaSeq ⟨1 / 2, by norm_num, by norm_num, .firstValue⟩ x
    maSignedArea f g 3 0 = 0 ∧ g 0 - g (3 - 1) = -(3 / 2 : ℚ) := by
  decide +kernel

end ChanTest.Closeout2322Regressions
