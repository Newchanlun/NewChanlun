import Chan.Defs.Dynamics.Divergence
import Chan.Defs.Path.History
import Chan.Defs.Limits.Liveness

namespace ProbesFM41Rev

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry Chan.Defs.Limits

-- 替换 1：divOnline_delayedCausal
theorem p_delayed_rfl (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode) :
    Chan.Defs.Path.DelayedCausal
      (fun (H : List ℚ) (i : Nat) =>
        DivOnline rule analyse depth since (H.take (i + 1)) side spec mode) 0 := by rfl

theorem p_delayed_decide (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode) :
    Chan.Defs.Path.DelayedCausal
      (fun (H : List ℚ) (i : Nat) =>
        DivOnline rule analyse depth since (H.take (i + 1)) side spec mode) 0 := by decide

theorem p_delayed_simp (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode) :
    Chan.Defs.Path.DelayedCausal
      (fun (H : List ℚ) (i : Nat) =>
        DivOnline rule analyse depth since (H.take (i + 1)) side spec mode) 0 := by simp

theorem p_delayed_omega (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode) :
    Chan.Defs.Path.DelayedCausal
      (fun (H : List ℚ) (i : Nat) =>
        DivOnline rule analyse depth since (H.take (i + 1)) side spec mode) 0 := by omega

theorem p_delayed_grind (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode) :
    Chan.Defs.Path.DelayedCausal
      (fun (H : List ℚ) (i : Nat) =>
        DivOnline rule analyse depth since (H.take (i + 1)) side spec mode) 0 := by grind

theorem p_delayed_aesop (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode) :
    Chan.Defs.Path.DelayedCausal
      (fun (H : List ℚ) (i : Nat) =>
        DivOnline rule analyse depth since (H.take (i + 1)) side spec mode) 0 := by aesop

-- 替换 2：divOnline_two_way_extension
theorem p_twoway_rfl (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (hon : DivOnline rule analyse depth since h side spec mode = true) :
    ∃ (f : DivFrame rule depth h) (z : Center ℚ),
      analyse depth h = some f ∧
      (sameScope f.stage since h.length).getLast? = some z ∧
      (∃ tail₁ : List ℚ, tail₁ ≠ [] ∧ tail₁.all (touches z) = true ∧
        DivTouchedCore rule analyse depth since h tail₁ side spec mode = true) ∧
      (∀ m : Nat, ∃ tail₂ : List ℚ, tail₂.length = m ∧
        tail₂.all (fun p => ahead side p (edge side z.core)) = true ∧
        ∀ n, DivConfirmed rule analyse depth since h (tail₂.take n) side spec mode = false) := by rfl

theorem p_twoway_decide (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (hon : DivOnline rule analyse depth since h side spec mode = true) :
    ∃ (f : DivFrame rule depth h) (z : Center ℚ),
      analyse depth h = some f ∧
      (sameScope f.stage since h.length).getLast? = some z ∧
      (∃ tail₁ : List ℚ, tail₁ ≠ [] ∧ tail₁.all (touches z) = true ∧
        DivTouchedCore rule analyse depth since h tail₁ side spec mode = true) ∧
      (∀ m : Nat, ∃ tail₂ : List ℚ, tail₂.length = m ∧
        tail₂.all (fun p => ahead side p (edge side z.core)) = true ∧
        ∀ n, DivConfirmed rule analyse depth since h (tail₂.take n) side spec mode = false) := by decide

theorem p_twoway_simp (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (hon : DivOnline rule analyse depth since h side spec mode = true) :
    ∃ (f : DivFrame rule depth h) (z : Center ℚ),
      analyse depth h = some f ∧
      (sameScope f.stage since h.length).getLast? = some z ∧
      (∃ tail₁ : List ℚ, tail₁ ≠ [] ∧ tail₁.all (touches z) = true ∧
        DivTouchedCore rule analyse depth since h tail₁ side spec mode = true) ∧
      (∀ m : Nat, ∃ tail₂ : List ℚ, tail₂.length = m ∧
        tail₂.all (fun p => ahead side p (edge side z.core)) = true ∧
        ∀ n, DivConfirmed rule analyse depth since h (tail₂.take n) side spec mode = false) := by simp

theorem p_twoway_omega (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (hon : DivOnline rule analyse depth since h side spec mode = true) :
    ∃ (f : DivFrame rule depth h) (z : Center ℚ),
      analyse depth h = some f ∧
      (sameScope f.stage since h.length).getLast? = some z ∧
      (∃ tail₁ : List ℚ, tail₁ ≠ [] ∧ tail₁.all (touches z) = true ∧
        DivTouchedCore rule analyse depth since h tail₁ side spec mode = true) ∧
      (∀ m : Nat, ∃ tail₂ : List ℚ, tail₂.length = m ∧
        tail₂.all (fun p => ahead side p (edge side z.core)) = true ∧
        ∀ n, DivConfirmed rule analyse depth since h (tail₂.take n) side spec mode = false) := by omega

theorem p_twoway_grind (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (hon : DivOnline rule analyse depth since h side spec mode = true) :
    ∃ (f : DivFrame rule depth h) (z : Center ℚ),
      analyse depth h = some f ∧
      (sameScope f.stage since h.length).getLast? = some z ∧
      (∃ tail₁ : List ℚ, tail₁ ≠ [] ∧ tail₁.all (touches z) = true ∧
        DivTouchedCore rule analyse depth since h tail₁ side spec mode = true) ∧
      (∀ m : Nat, ∃ tail₂ : List ℚ, tail₂.length = m ∧
        tail₂.all (fun p => ahead side p (edge side z.core)) = true ∧
        ∀ n, DivConfirmed rule analyse depth since h (tail₂.take n) side spec mode = false) := by grind

theorem p_twoway_aesop (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (hon : DivOnline rule analyse depth since h side spec mode = true) :
    ∃ (f : DivFrame rule depth h) (z : Center ℚ),
      analyse depth h = some f ∧
      (sameScope f.stage since h.length).getLast? = some z ∧
      (∃ tail₁ : List ℚ, tail₁ ≠ [] ∧ tail₁.all (touches z) = true ∧
        DivTouchedCore rule analyse depth since h tail₁ side spec mode = true) ∧
      (∀ m : Nat, ∃ tail₂ : List ℚ, tail₂.length = m ∧
        tail₂.all (fun p => ahead side p (edge side z.core)) = true ∧
        ∀ n, DivConfirmed rule analyse depth since h (tail₂.take n) side spec mode = false) := by aesop

-- 追加 1：trendDiv_later_first_lt_last
theorem p_later_rfl (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode)
    (ht : TrendDiv rule analyse depth since h side spec mode = true) :
    spec.window.later.first < spec.window.later.last := by rfl

theorem p_later_decide (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode)
    (ht : TrendDiv rule analyse depth since h side spec mode = true) :
    spec.window.later.first < spec.window.later.last := by decide

theorem p_later_simp (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode)
    (ht : TrendDiv rule analyse depth since h side spec mode = true) :
    spec.window.later.first < spec.window.later.last := by simp

theorem p_later_omega (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode)
    (ht : TrendDiv rule analyse depth since h side spec mode = true) :
    spec.window.later.first < spec.window.later.last := by omega

theorem p_later_grind (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode)
    (ht : TrendDiv rule analyse depth since h side spec mode = true) :
    spec.window.later.first < spec.window.later.last := by grind

theorem p_later_aesop (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode)
    (ht : TrendDiv rule analyse depth since h side spec mode = true) :
    spec.window.later.first < spec.window.later.last := by aesop

-- 追加 2：divergentExit_internalReversal_gates_disjoint
theorem p_gates_rfl (rule : BlockRule.{0})
    (analyse : DivAnalysis rule) (depth since : Nat) (h : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode) (endZ : Nat)
    (ht : TrendDiv rule analyse depth since h side spec mode = true) :
    ¬ (endZ ≤ spec.window.later.first ∧ spec.window.later.last ≤ endZ) := by rfl

theorem p_gates_decide (rule : BlockRule.{0})
    (analyse : DivAnalysis rule) (depth since : Nat) (h : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode) (endZ : Nat)
    (ht : TrendDiv rule analyse depth since h side spec mode = true) :
    ¬ (endZ ≤ spec.window.later.first ∧ spec.window.later.last ≤ endZ) := by decide

theorem p_gates_simp (rule : BlockRule.{0})
    (analyse : DivAnalysis rule) (depth since : Nat) (h : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode) (endZ : Nat)
    (ht : TrendDiv rule analyse depth since h side spec mode = true) :
    ¬ (endZ ≤ spec.window.later.first ∧ spec.window.later.last ≤ endZ) := by simp

theorem p_gates_omega (rule : BlockRule.{0})
    (analyse : DivAnalysis rule) (depth since : Nat) (h : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode) (endZ : Nat)
    (ht : TrendDiv rule analyse depth since h side spec mode = true) :
    ¬ (endZ ≤ spec.window.later.first ∧ spec.window.later.last ≤ endZ) := by omega

theorem p_gates_grind (rule : BlockRule.{0})
    (analyse : DivAnalysis rule) (depth since : Nat) (h : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode) (endZ : Nat)
    (ht : TrendDiv rule analyse depth since h side spec mode = true) :
    ¬ (endZ ≤ spec.window.later.first ∧ spec.window.later.last ≤ endZ) := by grind

theorem p_gates_aesop (rule : BlockRule.{0})
    (analyse : DivAnalysis rule) (depth since : Nat) (h : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode) (endZ : Nat)
    (ht : TrendDiv rule analyse depth since h side spec mode = true) :
    ¬ (endZ ≤ spec.window.later.first ∧ spec.window.later.last ≤ endZ) := by aesop

end ProbesFM41Rev
