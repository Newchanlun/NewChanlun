module

public import Chan.Hypotheses.Dynamics
public import Chan.Proxy.Macd
public import Mathlib.Data.Rat.Floor
import Aesop

@[expose] public section

namespace ProbeFm51Rev

open Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits Chan.Defs.Order Chan.Defs.Path Chan.Defs.Signal
open Chan.Hypotheses Chan.Proxy

def lastTradeValue (pre : List (List OrderEvent)) : ℚ :=
  ((pre.getLast?.bind List.getLast?).map OrderEvent.price).getD 0

def directedEdgeDist (price : InfPath ℚ) (onset : ℕ) (side : Dir) (anchor : Bar ℚ) : ℚ :=
  match side with
  | .up => price (onset + 1) - anchor.hi
  | .down => anchor.lo - price (onset + 1)

def directedOnsetVel (price : InfPath ℚ) (onset : ℕ) (side : Dir) : ℚ :=
  match side with
  | .up => price (onset + 1) - price onset
  | .down => price onset - price (onset + 1)

def crossingWindowBound (dist0 vel0 budget strength : ℚ) : ℕ :=
  if dist0 ≤ 0 then 0
  else max 1 (Nat.ceil (2 * max (max 0 (vel0 + budget)) dist0 / strength))

def closedWindow (s : DynamicsInputs) (budget : ℚ) : ℕ :=
  crossingWindowBound
    (directedEdgeDist s.price s.onset s.side s.anchor)
    (directedOnsetVel s.price s.onset s.side)
    budget s.minRestoringForce

def stdMacd : MacdParams := MacdParams.firstValue 12 26 9 (by decide)

-- 1. exists_efficient_identical_market_for_path
theorem p1_rfl (x : InfPath ℚ) : ∃ m : TaggedMarket, tradePrice m = x ∧ EfficientPriceMarket m lastTradeValue ∧ ¬ NonIdenticalTrading m := by rfl
theorem p1_decide (x : InfPath ℚ) : ∃ m : TaggedMarket, tradePrice m = x ∧ EfficientPriceMarket m lastTradeValue ∧ ¬ NonIdenticalTrading m := by decide
theorem p1_simp (x : InfPath ℚ) : ∃ m : TaggedMarket, tradePrice m = x ∧ EfficientPriceMarket m lastTradeValue ∧ ¬ NonIdenticalTrading m := by simp
theorem p1_omega (x : InfPath ℚ) : ∃ m : TaggedMarket, tradePrice m = x ∧ EfficientPriceMarket m lastTradeValue ∧ ¬ NonIdenticalTrading m := by omega
theorem p1_grind (x : InfPath ℚ) : ∃ m : TaggedMarket, tradePrice m = x ∧ EfficientPriceMarket m lastTradeValue ∧ ¬ NonIdenticalTrading m := by grind
theorem p1_aesop (x : InfPath ℚ) : ∃ m : TaggedMarket, tradePrice m = x ∧ EfficientPriceMarket m lastTradeValue ∧ ¬ NonIdenticalTrading m := by aesop

-- 2. efficientPriceMarket_exists_value
theorem p2_rfl (m : TaggedMarket) : ∃ value : List (List OrderEvent) → ℚ, EfficientPriceMarket m value := by rfl
theorem p2_decide (m : TaggedMarket) : ∃ value : List (List OrderEvent) → ℚ, EfficientPriceMarket m value := by decide
theorem p2_simp (m : TaggedMarket) : ∃ value : List (List OrderEvent) → ℚ, EfficientPriceMarket m value := by simp
theorem p2_omega (m : TaggedMarket) : ∃ value : List (List OrderEvent) → ℚ, EfficientPriceMarket m value := by omega
theorem p2_grind (m : TaggedMarket) : ∃ value : List (List OrderEvent) → ℚ, EfficientPriceMarket m value := by grind
theorem p2_aesop (m : TaggedMarket) : ∃ value : List (List OrderEvent) → ℚ, EfficientPriceMarket m value := by aesop

-- 3. core_hit_in_closed_window
theorem p3_rfl (s : DynamicsInputs) (budget : ℚ) (he : ExhaustionHyp s.residual s.side s.onset budget) (hp : PullbackHyp s.anchor s.restore s.minRestoringForce) (hout : match s.side with | .up => s.anchor.hi < s.price s.onset | .down => s.price s.onset < s.anchor.lo) (hstep : ∀ k : ℕ, s.onset ≤ k → k < s.onset + 1 + closedWindow s budget → |s.price (k + 1) - s.price k| ≤ s.anchor.hi - s.anchor.lo) : ∃ t : ℕ, s.onset < t ∧ t ≤ s.onset + 1 + closedWindow s budget ∧ s.anchor.lo ≤ s.price t ∧ s.price t ≤ s.anchor.hi := by rfl
theorem p3_decide (s : DynamicsInputs) (budget : ℚ) (he : ExhaustionHyp s.residual s.side s.onset budget) (hp : PullbackHyp s.anchor s.restore s.minRestoringForce) (hout : match s.side with | .up => s.anchor.hi < s.price s.onset | .down => s.price s.onset < s.anchor.lo) (hstep : ∀ k : ℕ, s.onset ≤ k → k < s.onset + 1 + closedWindow s budget → |s.price (k + 1) - s.price k| ≤ s.anchor.hi - s.anchor.lo) : ∃ t : ℕ, s.onset < t ∧ t ≤ s.onset + 1 + closedWindow s budget ∧ s.anchor.lo ≤ s.price t ∧ s.price t ≤ s.anchor.hi := by decide
theorem p3_simp (s : DynamicsInputs) (budget : ℚ) (he : ExhaustionHyp s.residual s.side s.onset budget) (hp : PullbackHyp s.anchor s.restore s.minRestoringForce) (hout : match s.side with | .up => s.anchor.hi < s.price s.onset | .down => s.price s.onset < s.anchor.lo) (hstep : ∀ k : ℕ, s.onset ≤ k → k < s.onset + 1 + closedWindow s budget → |s.price (k + 1) - s.price k| ≤ s.anchor.hi - s.anchor.lo) : ∃ t : ℕ, s.onset < t ∧ t ≤ s.onset + 1 + closedWindow s budget ∧ s.anchor.lo ≤ s.price t ∧ s.price t ≤ s.anchor.hi := by simp
theorem p3_omega (s : DynamicsInputs) (budget : ℚ) (he : ExhaustionHyp s.residual s.side s.onset budget) (hp : PullbackHyp s.anchor s.restore s.minRestoringForce) (hout : match s.side with | .up => s.anchor.hi < s.price s.onset | .down => s.price s.onset < s.anchor.lo) (hstep : ∀ k : ℕ, s.onset ≤ k → k < s.onset + 1 + closedWindow s budget → |s.price (k + 1) - s.price k| ≤ s.anchor.hi - s.anchor.lo) : ∃ t : ℕ, s.onset < t ∧ t ≤ s.onset + 1 + closedWindow s budget ∧ s.anchor.lo ≤ s.price t ∧ s.price t ≤ s.anchor.hi := by omega
theorem p3_grind (s : DynamicsInputs) (budget : ℚ) (he : ExhaustionHyp s.residual s.side s.onset budget) (hp : PullbackHyp s.anchor s.restore s.minRestoringForce) (hout : match s.side with | .up => s.anchor.hi < s.price s.onset | .down => s.price s.onset < s.anchor.lo) (hstep : ∀ k : ℕ, s.onset ≤ k → k < s.onset + 1 + closedWindow s budget → |s.price (k + 1) - s.price k| ≤ s.anchor.hi - s.anchor.lo) : ∃ t : ℕ, s.onset < t ∧ t ≤ s.onset + 1 + closedWindow s budget ∧ s.anchor.lo ≤ s.price t ∧ s.price t ≤ s.anchor.hi := by grind
theorem p3_aesop (s : DynamicsInputs) (budget : ℚ) (he : ExhaustionHyp s.residual s.side s.onset budget) (hp : PullbackHyp s.anchor s.restore s.minRestoringForce) (hout : match s.side with | .up => s.anchor.hi < s.price s.onset | .down => s.price s.onset < s.anchor.lo) (hstep : ∀ k : ℕ, s.onset ≤ k → k < s.onset + 1 + closedWindow s budget → |s.price (k + 1) - s.price k| ≤ s.anchor.hi - s.anchor.lo) : ∃ t : ℕ, s.onset < t ∧ t ≤ s.onset + 1 + closedWindow s budget ∧ s.anchor.lo ≤ s.price t ∧ s.price t ≤ s.anchor.hi := by aesop

-- 4. macd_dif_dea_le_at_top_of_inertia
theorem p4_rfl (price : InfPath ℚ) (a : ℚ) (hin : InertiaHyp price a) (t : ℕ) (htop : price (t + 1) ≤ price t) : (macdSeq stdMacd price t).dif ≤ 133 * a ∧ (macdSeq stdMacd price t).dea ≤ 161 * a := by rfl
theorem p4_decide (price : InfPath ℚ) (a : ℚ) (hin : InertiaHyp price a) (t : ℕ) (htop : price (t + 1) ≤ price t) : (macdSeq stdMacd price t).dif ≤ 133 * a ∧ (macdSeq stdMacd price t).dea ≤ 161 * a := by decide
theorem p4_simp (price : InfPath ℚ) (a : ℚ) (hin : InertiaHyp price a) (t : ℕ) (htop : price (t + 1) ≤ price t) : (macdSeq stdMacd price t).dif ≤ 133 * a ∧ (macdSeq stdMacd price t).dea ≤ 161 * a := by simp
theorem p4_omega (price : InfPath ℚ) (a : ℚ) (hin : InertiaHyp price a) (t : ℕ) (htop : price (t + 1) ≤ price t) : (macdSeq stdMacd price t).dif ≤ 133 * a ∧ (macdSeq stdMacd price t).dea ≤ 161 * a := by omega
theorem p4_grind (price : InfPath ℚ) (a : ℚ) (hin : InertiaHyp price a) (t : ℕ) (htop : price (t + 1) ≤ price t) : (macdSeq stdMacd price t).dif ≤ 133 * a ∧ (macdSeq stdMacd price t).dea ≤ 161 * a := by grind
theorem p4_aesop (price : InfPath ℚ) (a : ℚ) (hin : InertiaHyp price a) (t : ℕ) (htop : price (t + 1) ≤ price t) : (macdSeq stdMacd price t).dif ≤ 133 * a ∧ (macdSeq stdMacd price t).dea ≤ 161 * a := by aesop

-- 5. price_rises_of_dea_gt_of_inertia
theorem p5_rfl (price : InfPath ℚ) (a : ℚ) (hin : InertiaHyp price a) (t : ℕ) (hdea : 161 * a < (macdSeq stdMacd price t).dea) : price t < price (t + 1) := by rfl
theorem p5_decide (price : InfPath ℚ) (a : ℚ) (hin : InertiaHyp price a) (t : ℕ) (hdea : 161 * a < (macdSeq stdMacd price t).dea) : price t < price (t + 1) := by decide
theorem p5_simp (price : InfPath ℚ) (a : ℚ) (hin : InertiaHyp price a) (t : ℕ) (hdea : 161 * a < (macdSeq stdMacd price t).dea) : price t < price (t + 1) := by simp
theorem p5_omega (price : InfPath ℚ) (a : ℚ) (hin : InertiaHyp price a) (t : ℕ) (hdea : 161 * a < (macdSeq stdMacd price t).dea) : price t < price (t + 1) := by omega
theorem p5_grind (price : InfPath ℚ) (a : ℚ) (hin : InertiaHyp price a) (t : ℕ) (hdea : 161 * a < (macdSeq stdMacd price t).dea) : price t < price (t + 1) := by grind
theorem p5_aesop (price : InfPath ℚ) (a : ℚ) (hin : InertiaHyp price a) (t : ℕ) (hdea : 161 * a < (macdSeq stdMacd price t).dea) : price t < price (t + 1) := by aesop

-- 6. green_bar_before_top_of_dea_gt_of_inertia
theorem p6_rfl (price : InfPath ℚ) (a : ℚ) (hin : InertiaHyp price a) (s t : ℕ) (hst : s ≤ t) (htop : price (t + 1) ≤ price t) (hpeak : 161 * a < (macdSeq stdMacd price s).dea) : ∃ u : ℕ, s < u ∧ u ≤ t ∧ (macdSeq stdMacd price u).hist < 0 := by rfl
theorem p6_decide (price : InfPath ℚ) (a : ℚ) (hin : InertiaHyp price a) (s t : ℕ) (hst : s ≤ t) (htop : price (t + 1) ≤ price t) (hpeak : 161 * a < (macdSeq stdMacd price s).dea) : ∃ u : ℕ, s < u ∧ u ≤ t ∧ (macdSeq stdMacd price u).hist < 0 := by decide
theorem p6_simp (price : InfPath ℚ) (a : ℚ) (hin : InertiaHyp price a) (s t : ℕ) (hst : s ≤ t) (htop : price (t + 1) ≤ price t) (hpeak : 161 * a < (macdSeq stdMacd price s).dea) : ∃ u : ℕ, s < u ∧ u ≤ t ∧ (macdSeq stdMacd price u).hist < 0 := by simp
theorem p6_omega (price : InfPath ℚ) (a : ℚ) (hin : InertiaHyp price a) (s t : ℕ) (hst : s ≤ t) (htop : price (t + 1) ≤ price t) (hpeak : 161 * a < (macdSeq stdMacd price s).dea) : ∃ u : ℕ, s < u ∧ u ≤ t ∧ (macdSeq stdMacd price u).hist < 0 := by omega
theorem p6_grind (price : InfPath ℚ) (a : ℚ) (hin : InertiaHyp price a) (s t : ℕ) (hst : s ≤ t) (htop : price (t + 1) ≤ price t) (hpeak : 161 * a < (macdSeq stdMacd price s).dea) : ∃ u : ℕ, s < u ∧ u ≤ t ∧ (macdSeq stdMacd price u).hist < 0 := by grind
theorem p6_aesop (price : InfPath ℚ) (a : ℚ) (hin : InertiaHyp price a) (s t : ℕ) (hst : s ≤ t) (htop : price (t + 1) ≤ price t) (hpeak : 161 * a < (macdSeq stdMacd price s).dea) : ∃ u : ℕ, s < u ∧ u ≤ t ∧ (macdSeq stdMacd price u).hist < 0 := by aesop

end ProbeFm51Rev
