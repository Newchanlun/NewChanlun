import Lean
import Chan.Proofs.CenterBasicsDual
import Chan.Proofs.KlineBasicsDelay
import Chan.Proofs.KlineBasicsSettled
import Chan.Proofs.ProxyKernelMacd
import ChanTest.KlineBasicsDelayWitnesses
import ChanTest.KlineBasicsSettledWitnesses
import ChanTest.ProxyKernelMacdWitnesses
open Lean Elab Command Meta in
elab "#compareFrozen " x:ident y:ident : command => liftTermElabM do
  let a ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo x)
  let b ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo y)
  unless a.levelParams.length == b.levelParams.length do throwError "宇宙数不同"
  let levels := a.levelParams.map Level.param
  let bt := b.type.instantiateLevelParams b.levelParams levels
  unless ← isDefEq a.type bt do throwError "类型不同：{a.name}"
  if let .defnInfo ai := a then
    let .defnInfo bi := b | throwError "不是定义"
    unless ← isDefEq ai.value (bi.value.instantiateLevelParams b.levelParams levels) do
      throwError "定义体不同：{a.name}"
  logInfo m!"一致：{a.name}"

namespace Chan.Proofs.CenterBasics
open Chan.Defs Chan.Defs.Path
open Chan.Proofs.InterfaceLaws (centerMapEmb)
open Chan.Proofs.SymmetryBasics (embDual embUndual)
axiom check_centerMapEmb_dual {P Q : Type _} [LinearOrder P] [LinearOrder Q]
    (f : OrderEmb P Q) (z : Center P) :
    (centerMapEmb f z).dual = centerMapEmb (embDual f) z.dual
#compareFrozen centerMapEmb_dual check_centerMapEmb_dual
#print axioms centerMapEmb_dual
axiom check_centerMapEmb_undual_dual_dual {P : Type _} [LinearOrder P] (z : Center P) :
    centerMapEmb embUndual z.dual.dual = z
#compareFrozen centerMapEmb_undual_dual_dual check_centerMapEmb_undual_dual_dual
#print axioms centerMapEmb_undual_dual_dual
end Chan.Proofs.CenterBasics
namespace Chan.Proofs.KlineBasics
open Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path
variable {P : Type*} [LinearOrder P]
def check_fm30DelayOwnerAt (policy : InitIncludePolicy) (h : History (Bar P)) (i : Nat) :
    Option Nat :=
  (klineNormalize policy h).findIdx? fun a =>
    decide (a.source.first ≤ i ∧ i ≤ a.source.last)


#compareFrozen fm30DelayOwnerAt check_fm30DelayOwnerAt
def check_fm30DelayRangeAt (policy : InitIncludePolicy) (h : History (Bar P)) (j : Nat) :
    Option (P × P) :=
  ((klineNormalize policy h)[j]?).map fun a => (a.range.lo, a.range.hi)


#compareFrozen fm30DelayRangeAt check_fm30DelayRangeAt
def check_fm30DelaySpanAt (policy : InitIncludePolicy) (h : History (Bar P)) (j : Nat) :
    Option (Nat × Nat) :=
  ((klineNormalize policy h)[j]?).map fun a => (a.source.first, a.source.last)


#compareFrozen fm30DelaySpanAt check_fm30DelaySpanAt
def check_fm30DelayOutputCount (policy : InitIncludePolicy) (h : History (Bar P)) (_i : Nat) : Nat :=
  (klineNormalize policy h).length


#compareFrozen fm30DelayOutputCount check_fm30DelayOutputCount
axiom check_fm30DelayOwnerAt_causal_zero (policy : InitIncludePolicy) :
    DelayedCausal (fm30DelayOwnerAt (P := P) policy) 0
#compareFrozen fm30DelayOwnerAt_causal_zero check_fm30DelayOwnerAt_causal_zero
#print axioms fm30DelayOwnerAt_causal_zero
axiom check_fm30DelayRangeAt_unbounded [Nontrivial P] (policy : InitIncludePolicy) (k : Nat) :
    ¬ DelayedCausal (fm30DelayRangeAt (P := P) policy) k
#compareFrozen fm30DelayRangeAt_unbounded check_fm30DelayRangeAt_unbounded
#print axioms fm30DelayRangeAt_unbounded
axiom check_fm30DelaySpanAt_unbounded [Nonempty P] (policy : InitIncludePolicy) (k : Nat) :
    ¬ DelayedCausal (fm30DelaySpanAt (P := P) policy) k
#compareFrozen fm30DelaySpanAt_unbounded check_fm30DelaySpanAt_unbounded
#print axioms fm30DelaySpanAt_unbounded
axiom check_fm30DelayOutputCount_unbounded [Nontrivial P]
    (policy : InitIncludePolicy) (k : Nat) :
    ¬ DelayedCausal (fm30DelayOutputCount (P := P) policy) k
#compareFrozen fm30DelayOutputCount_unbounded check_fm30DelayOutputCount_unbounded
#print axioms fm30DelayOutputCount_unbounded
end Chan.Proofs.KlineBasics
namespace ChanTest.KlineBasicsWitnesses
open Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.KlineBasics
def check_fm30DelayRewriteHistory (d : Dir) (k : Nat) : History (Bar (Fin 2)) :=
  List.replicate (k + 1) ⟨0, 1, by decide +kernel⟩ ++
    [if d = .up then ⟨1, 1, by decide +kernel⟩ else ⟨0, 0, by decide +kernel⟩]


#compareFrozen fm30DelayRewriteHistory check_fm30DelayRewriteHistory
def check_fm30DelaySpanHistory (k : Nat) : History (Bar (Fin 1)) :=
  List.replicate (k + 2) ⟨0, 0, by decide +kernel⟩


#compareFrozen fm30DelaySpanHistory check_fm30DelaySpanHistory
def check_fm30DelayGrowHistory (k : Nat) : History (Bar (Fin 2)) :=
  List.replicate (k + 1) ⟨0, 0, by decide +kernel⟩ ++ [⟨1, 1, by decide +kernel⟩]


#compareFrozen fm30DelayGrowHistory check_fm30DelayGrowHistory
axiom check_fm30Delay_range_rewrite_witness :
    ∀ d ∈ [Dir.up, Dir.down], ∀ k ∈ [0, 1, 4, 16],
      let h := fm30DelayRewriteHistory d k
      0 + k < h.length ∧
      fm30DelayRangeAt ⟨d⟩ (h.take (0 + k + 1)) 0 = some (0, 1) ∧
      fm30DelayRangeAt ⟨d⟩ h 0 = (if d = .up then some (1, 1) else some (0, 0)) ∧
      ¬ DelayedCausalOn [h] (fm30DelayRangeAt ⟨d⟩) k
#compareFrozen fm30Delay_range_rewrite_witness check_fm30Delay_range_rewrite_witness
#print axioms fm30Delay_range_rewrite_witness
axiom check_fm30Delay_span_rewrite_witness :
    ∀ d ∈ [Dir.up, Dir.down], ∀ k ∈ [0, 1, 4, 16],
      let h := fm30DelaySpanHistory k
      0 + k < h.length ∧
      fm30DelaySpanAt ⟨d⟩ (h.take (0 + k + 1)) 0 = some (0, k) ∧
      fm30DelaySpanAt ⟨d⟩ h 0 = some (0, k + 1) ∧
      ¬ DelayedCausalOn [h] (fm30DelaySpanAt ⟨d⟩) k
#compareFrozen fm30Delay_span_rewrite_witness check_fm30Delay_span_rewrite_witness
#print axioms fm30Delay_span_rewrite_witness
axiom check_fm30Delay_count_growth_witness :
    ∀ d ∈ [Dir.up, Dir.down], ∀ k ∈ [0, 1, 4, 16],
      let h := fm30DelayGrowHistory k
      0 + k < h.length ∧
      fm30DelayOutputCount ⟨d⟩ (h.take (0 + k + 1)) 0 = 1 ∧
      fm30DelayOutputCount ⟨d⟩ h 0 = 2 ∧
      ¬ DelayedCausalOn [h] (fm30DelayOutputCount ⟨d⟩) k
#compareFrozen fm30Delay_count_growth_witness check_fm30Delay_count_growth_witness
#print axioms fm30Delay_count_growth_witness
axiom check_fm30Delay_owner_zero_witness :
    ∀ d ∈ [Dir.up, Dir.down],
      let h := fm30DelayGrowHistory 1 ++ [⟨1, 1, by decide +kernel⟩]
      DelayedCausalOn [h] (fm30DelayOwnerAt ⟨d⟩) 0 ∧
      (List.range h.length).map (fm30DelayOwnerAt ⟨d⟩ h) =
        [some 0, some 0, some 1, some 1]
#compareFrozen fm30Delay_owner_zero_witness check_fm30Delay_owner_zero_witness
#print axioms fm30Delay_owner_zero_witness
end ChanTest.KlineBasicsWitnesses
namespace Chan.Proofs.KlineBasics
open Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path
variable {P : Type*} [LinearOrder P]
def check_fm30SettledRangeAtEnd (policy : InitIncludePolicy) (h : History (Bar P)) (i : Nat) :
    Option (P × P) :=
  (((klineNormalize policy h).dropLast).find? fun a => a.source.last == i).map
    fun a => (a.range.lo, a.range.hi)


#compareFrozen fm30SettledRangeAtEnd check_fm30SettledRangeAtEnd
axiom check_fm30SettledRangeAtEnd_causal_one (policy : InitIncludePolicy) :
    DelayedCausal (fm30SettledRangeAtEnd (P := P) policy) 1
#compareFrozen fm30SettledRangeAtEnd_causal_one check_fm30SettledRangeAtEnd_causal_one
#print axioms fm30SettledRangeAtEnd_causal_one
axiom check_fm30SettledRangeAtEnd_not_causal_zero [Nontrivial P] (policy : InitIncludePolicy) :
    ¬ DelayedCausal (fm30SettledRangeAtEnd (P := P) policy) 0
#compareFrozen fm30SettledRangeAtEnd_not_causal_zero check_fm30SettledRangeAtEnd_not_causal_zero
#print axioms fm30SettledRangeAtEnd_not_causal_zero
axiom check_fm30Settled_getElem_append (policy : InitIncludePolicy) (xs ys : History (Bar P))
    (j : Nat) (a : MergedBar P)
    (ha : (klineNormalize policy xs).dropLast[j]? = some a) :
    (klineNormalize policy (xs ++ ys)).dropLast[j]? = some a
#compareFrozen fm30Settled_getElem_append check_fm30Settled_getElem_append
#print axioms fm30Settled_getElem_append
axiom check_fm30Settled_getElem_end_window (policy : InitIncludePolicy) (h : History (Bar P))
    (j : Nat) (a : MergedBar P)
    (ha : (klineNormalize policy h).dropLast[j]? = some a) :
    a.source.last + 1 < h.length ∧
      (klineNormalize policy (h.take (a.source.last + 1))).dropLast[j]? = none ∧
      (klineNormalize policy (h.take (a.source.last + 2))).dropLast[j]? = some a
#compareFrozen fm30Settled_getElem_end_window check_fm30Settled_getElem_end_window
#print axioms fm30Settled_getElem_end_window
end Chan.Proofs.KlineBasics
namespace ChanTest.KlineBasicsWitnesses
open Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path Chan.Proofs.KlineBasics
def check_fm30SettledLow : Bar (Fin 2) := ⟨0, 0, by decide⟩
#compareFrozen fm30SettledLow check_fm30SettledLow
def check_fm30SettledHigh : Bar (Fin 2) := ⟨1, 1, by decide⟩
#compareFrozen fm30SettledHigh check_fm30SettledHigh
def check_fm30SettledWide : Bar (Fin 2) := ⟨0, 1, by decide⟩
#compareFrozen fm30SettledWide check_fm30SettledWide
def check_fm30SettledPolicies : List InitIncludePolicy := [⟨.up⟩, ⟨.down⟩]


#compareFrozen fm30SettledPolicies check_fm30SettledPolicies
axiom check_fm30Settled_end_delay_witness :
    let h := [fm30SettledLow, fm30SettledLow, fm30SettledHigh, fm30SettledHigh]
    let i := 1
    i + 1 < h.length ∧
      fm30SettledPolicies.map (fun p =>
        (fm30SettledRangeAtEnd p (h.take (i + 0 + 1)) i,
         fm30SettledRangeAtEnd p (h.take (i + 1 + 1)) i,
         fm30SettledRangeAtEnd p h i)) =
       [(none, some (0, 0), some (0, 0)), (none, some (0, 0), some (0, 0))]
#compareFrozen fm30Settled_end_delay_witness check_fm30Settled_end_delay_witness
#print axioms fm30Settled_end_delay_witness
axiom check_fm30Settled_index_window_witness :
    let h := [fm30SettledLow, fm30SettledLow, fm30SettledHigh, fm30SettledHigh]
    let a : MergedBar (Fin 2) := ⟨fm30SettledLow, ⟨0, 1, by decide⟩, 0, 0⟩
    fm30SettledPolicies.map (fun p =>
      ((klineNormalize p (h.take 2)).dropLast[0]?,
       (klineNormalize p (h.take 3)).dropLast[0]?,
       (klineNormalize p h).dropLast[0]?)) =
      [(none, some a, some a), (none, some a, some a)]
#compareFrozen fm30Settled_index_window_witness check_fm30Settled_index_window_witness
#print axioms fm30Settled_index_window_witness
axiom check_fm30Settled_pending_rewrite_witness :
    ([(⟨.up⟩, fm30SettledHigh), (⟨.down⟩, fm30SettledLow)] : List (InitIncludePolicy × Bar (Fin 2))).map
      (fun (p, b) =>
        let key := fun (a : MergedBar (Fin 2)) => (a.range.lo, a.range.hi, a.source.last)
        ((klineNormalize p [fm30SettledWide]).map key, (klineNormalize p [fm30SettledWide, b]).map key)) =
      [([(0, 1, 0)], [(1, 1, 1)]), ([(0, 1, 0)], [(0, 0, 1)])]
#compareFrozen fm30Settled_pending_rewrite_witness check_fm30Settled_pending_rewrite_witness
#print axioms fm30Settled_pending_rewrite_witness
def check_fm30SettledByOwner (p : InitIncludePolicy) (h : History (Bar (Fin 2))) (i : Nat) :
    Option (Fin 2 × Fin 2) :=
  (((klineNormalize p h).dropLast).find? fun a =>
    decide (a.source.first ≤ i ∧ i ≤ a.source.last)).map fun a => (a.range.lo, a.range.hi)

#compareFrozen fm30SettledByOwner check_fm30SettledByOwner
def check_fm30SettledByOutput (p : InitIncludePolicy) (h : History (Bar (Fin 2))) (j : Nat) :
    Option (Fin 2 × Fin 2) :=
  ((klineNormalize p h).dropLast[j]?).map fun a => (a.range.lo, a.range.hi)


#compareFrozen fm30SettledByOutput check_fm30SettledByOutput
axiom check_fm30Settled_other_index_one_counterexample :
    let h := [fm30SettledLow, fm30SettledLow, fm30SettledHigh]
    let i := 0
    i + 1 < h.length ∧
      fm30SettledPolicies.map (fun p =>
        let cut := h.take (i + 1 + 1)
        ((fm30SettledByOwner p cut i, fm30SettledByOwner p h i),
         (fm30SettledByOutput p cut i, fm30SettledByOutput p h i))) =
      [((none, some (0, 0)), (none, some (0, 0))),
       ((none, some (0, 0)), (none, some (0, 0)))]
#compareFrozen fm30Settled_other_index_one_counterexample check_fm30Settled_other_index_one_counterexample
#print axioms fm30Settled_other_index_one_counterexample
end ChanTest.KlineBasicsWitnesses
namespace Chan.Proofs.ProxyKernel
open Chan.Proxy
def check_orientMacdColor (red : Bool) (x : ℚ) : ℚ :=
  if red then x else -x


#compareFrozen orientMacdColor check_orientMacdColor
def check_macdColorStep (joinFlat : Bool) (x : ℚ) : Prop :=
  if joinFlat then 0 ≤ x else 0 < x


#compareFrozen macdColorStep check_macdColorStep
def check_IsMaximalMacdColorRun (joinFlat red : Bool) (p : MacdParams)
    (price : ℕ → ℚ) (s e : ℕ) : Prop :=
  let h := fun t => orientMacdColor red (macdSeq p price t).hist
  s < e ∧
    (∀ k, s ≤ k → k < e → macdColorStep joinFlat (h (k + 1))) ∧
    (∃ k, s ≤ k ∧ k < e ∧ 0 < h (k + 1)) ∧
    (s = 0 ∨ ¬ macdColorStep joinFlat (h s)) ∧
    ¬ macdColorStep joinFlat (h (e + 1))


#compareFrozen IsMaximalMacdColorRun check_IsMaximalMacdColorRun
def check_IsMaximalMacdDeaLeg (joinFlat red : Bool) (p : MacdParams)
    (price : ℕ → ℚ) (s e : ℕ) : Prop :=
  let d := fun t => orientMacdColor red (macdSeq p price t).dea
  s < e ∧
    (∀ i j, s ≤ i → i < j → j ≤ e → macdColorStep joinFlat (d j - d i)) ∧
    d s < d e ∧
    (s = 0 ∨ ¬ macdColorStep joinFlat (d s - d (s - 1))) ∧
    ¬ macdColorStep joinFlat (d (e + 1) - d e)


#compareFrozen IsMaximalMacdDeaLeg check_IsMaximalMacdDeaLeg
axiom check_maximalMacdColorRun_iff_strictDeaLeg (p : MacdParams)
    (price : ℕ → ℚ) (red : Bool) (s e : ℕ) (hSignal : 1 < p.signal) :
    IsMaximalMacdColorRun false red p price s e ↔
      IsMaximalMacdDeaLeg false red p price s e
#compareFrozen maximalMacdColorRun_iff_strictDeaLeg check_maximalMacdColorRun_iff_strictDeaLeg
#print axioms maximalMacdColorRun_iff_strictDeaLeg
axiom check_maximalMacdColorRun_iff_weakDeaLeg (p : MacdParams)
    (price : ℕ → ℚ) (red : Bool) (s e : ℕ) (hSignal : 1 < p.signal) :
    IsMaximalMacdColorRun true red p price s e ↔
      IsMaximalMacdDeaLeg true red p price s e
#compareFrozen maximalMacdColorRun_iff_weakDeaLeg check_maximalMacdColorRun_iff_weakDeaLeg
#print axioms maximalMacdColorRun_iff_weakDeaLeg
def check_macdExpResponse (q r : ℚ) (t : ℕ) : ℚ :=
  (1 - q) * (Finset.range t).sum (fun j => q ^ j * r ^ (t - j))


#compareFrozen macdExpResponse check_macdExpResponse
def check_macdSecondDiffKernel (p : MacdParams) (n : ℕ) : ℚ :=
  let qf := emaDecay p.fast
  let qs := emaDecay p.slow
  let qg := emaDecay p.signal
  2 * qg * (qs - qf) * (Finset.range (n + 1)).sum (fun i =>
    (Finset.range (n + 1 - i)).sum (fun j => qf ^ i * qs ^ j * qg ^ (n - i - j)))


#compareFrozen macdSecondDiffKernel check_macdSecondDiffKernel
def check_macdSeedBoundary (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) : ℚ :=
  let qf := emaDecay p.fast
  let qs := emaDecay p.slow
  let qg := emaDecay p.signal
  let x0 := price 0
  let v := price (min t 1) - x0
  let f0 := (EmaParams.ofPeriod p.fast p.fastSeed).init x0
  let s0 := (EmaParams.ofPeriod p.slow p.slowSeed).init x0
  let g0 := (EmaParams.ofPeriod p.signal p.sigSeed).init (f0 - s0)
  let af := f0 - x0 + lag p.fast * v
  let aslow := s0 - x0 + lag p.slow * v
  let ag := g0 - (lag p.slow - lag p.fast) * v
  2 * (af * (qf ^ t - macdExpResponse qg qf t) -
    aslow * (qs ^ t - macdExpResponse qg qs t) - ag * qg ^ t)


#compareFrozen macdSeedBoundary check_macdSeedBoundary
axiom check_macdSeq_hist_eq_secondDiffKernel_add_boundary (p : MacdParams)
    (price : ℕ → ℚ) (t : ℕ) :
    (macdSeq p price t).hist =
      (Finset.range (t - 1)).sum (fun j => macdSecondDiffKernel p j *
        (price (t - j) - 2 * price (t - j - 1) + price (t - j - 2))) +
      macdSeedBoundary p price t
#compareFrozen macdSeq_hist_eq_secondDiffKernel_add_boundary check_macdSeq_hist_eq_secondDiffKernel_add_boundary
#print axioms macdSeq_hist_eq_secondDiffKernel_add_boundary
axiom check_macdSecondDiffKernel_hasSum_standard (fastSeed slowSeed sigSeed : EmaSeed) :
    HasSum (fun n : ℕ =>
      (macdSecondDiffKernel ⟨12, 26, 9, by decide, fastSeed, slowSeed, sigSeed⟩ n : ℝ))
      (56 : ℝ)
#compareFrozen macdSecondDiffKernel_hasSum_standard check_macdSecondDiffKernel_hasSum_standard
#print axioms macdSecondDiffKernel_hasSum_standard
axiom check_macdSeq_linear_firstValue_transient (fast slow signal : ℕ+) (hOrder : fast < slow)
    (a v : ℚ) (t : ℕ) :
    let x := macdSeq (MacdParams.firstValue fast slow signal hOrder)
      (fun k : ℕ => a + v * (k : ℚ)) t
    let qf := emaDecay fast
    let qs := emaDecay slow
    let qg := emaDecay signal
    let lf := lag fast
    let ls := lag slow
    let dif := v * (ls * (1 - qs ^ t) - lf * (1 - qf ^ t))
    let dea := v * ((ls - lf) * (1 - qg ^ t) -
      ls * macdExpResponse qg qs t + lf * macdExpResponse qg qf t)
    x.dif = dif ∧ x.dea = dea ∧ x.hist = 2 * (dif - dea)
#compareFrozen macdSeq_linear_firstValue_transient check_macdSeq_linear_firstValue_transient
#print axioms macdSeq_linear_firstValue_transient
end Chan.Proofs.ProxyKernel
namespace ChanTest.ProxyKernelWitnesses
open Chan.Proxy
open Chan.Proofs.ProxyKernel (fineA fineB)
axiom check_fine_macd_hist_separates :
    (macdSeq smallMacd fineA 3).hist = 0 ∧
    (macdSeq smallMacd fineB 3).hist = -1 / 2 ∧
    (macdSeq smallMacd (fun k => fineA (2*k+1)) 1).hist = 0 ∧
    (macdSeq smallMacd (fun k => fineB (2*k+1)) 1).hist = 0
#compareFrozen fine_macd_hist_separates check_fine_macd_hist_separates
#print axioms fine_macd_hist_separates
axiom check_price_red_sum_vs_signed_sum_opposite :
    let a := fun k => (macdSeq smallMacd (seqOf [0, 2, 0, -2]) k).hist
    let b := fun k => (macdSeq smallMacd (seqOf [0, 0, 0, 1]) k).hist
    [posSum a 1 3, posSum b 1 3, signedSum a 1 3, signedSum b 1 3] = [1, 1/2, -5/4, 1/2] ∧
    posSum b 1 3 < posSum a 1 3 ∧ signedSum a 1 3 < signedSum b 1 3
#compareFrozen price_red_sum_vs_signed_sum_opposite check_price_red_sum_vs_signed_sum_opposite
#print axioms price_red_sum_vs_signed_sum_opposite
end ChanTest.ProxyKernelWitnesses
#check Chan.Proofs.KlineBasics.klineNormalize_dropLast_prefix
#check Chan.Proofs.KlineBasics.klineNormalize_length_mono
