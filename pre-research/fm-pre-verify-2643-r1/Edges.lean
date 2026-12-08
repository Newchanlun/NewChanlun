import Chan.Proofs.CenterBasicsDual
import Chan.Proofs.ProxyKernelMacd
import ChanTest.ProxyKernelMacdWitnesses
import ChanTest.KlineBasicsDelayWitnesses
import ChanTest.KlineBasicsSettledWitnesses

open Chan.Proxy Chan.Proofs.ProxyKernel ChanTest.ProxyKernelWitnesses
open Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.KlineBasics ChanTest.KlineBasicsWitnesses

#check Chan.Proofs.CenterBasics.centerMapEmb_dual
#check Chan.Proofs.CenterBasics.centerMapEmb_undual_dual_dual
#check macdSecondDiffKernel_hasSum_standard
#check fm30DelayOwnerAt_causal_zero
#check fm30DelayRangeAt_unbounded
#check fm30DelaySpanAt_unbounded
#check fm30DelayOutputCount_unbounded
#check fm30SettledRangeAtEnd_causal_one
#check fm30SettledRangeAtEnd_not_causal_zero

section MacdEdges
local instance (b : Bool) (x : ℚ) : Decidable (macdColorStep b x) := by
  cases b <;> dsimp [macdColorStep] <;> infer_instance
example : orientMacdColor false 2 = -2 ∧ orientMacdColor true (-2) = -2 ∧
    orientMacdColor false 0 = 0 ∧ macdColorStep true 0 ∧ ¬ macdColorStep false 0 := by
  decide +kernel

def flatPrice := seqOf [0, 2, 2, 9/2, 3]
def risingPrice := seqOf [0, 2, 4, 0]
def sig1 := MacdParams.firstValue 1 3 1 (by decide)

example : [1, 2, 3, 4].map (fun t => (macdSeq smallMacd flatPrice t).hist) = [1, 0, 1, -1] := by
  decide +kernel
example : IsMaximalMacdColorRun true true smallMacd flatPrice 0 3 := by
  change 0 < 3 ∧ (∀ k : ℕ, 0 ≤ k → k < 3 → _) ∧ _ ∧ _ ∧ _
  refine ⟨by decide, ?_, ⟨0, by decide, by decide, by decide +kernel⟩, Or.inl rfl, by decide +kernel⟩
  intro k _ hk
  have h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases h with rfl | rfl | rfl <;> decide +kernel

example : ¬ IsMaximalMacdColorRun false true smallMacd flatPrice 0 3 := by
  intro h
  have hz := h.2.1 1 (by decide) (by decide)
  exact (by decide +kernel : ¬ macdColorStep false (orientMacdColor true
    (macdSeq smallMacd flatPrice 2).hist)) hz

example : IsMaximalMacdColorRun false true smallMacd flatPrice 2 3 := by
  change 2 < 3 ∧ (∀ k : ℕ, 2 ≤ k → k < 3 → _) ∧ _ ∧ _ ∧ _
  refine ⟨by decide, ?_, ⟨2, by decide, by decide, by decide +kernel⟩,
    Or.inr (by decide +kernel), by decide +kernel⟩
  intro k h1 h2
  have hk : k = 2 := by omega
  subst k
  decide +kernel

example : ¬ IsMaximalMacdColorRun true true smallMacd flatPrice 1 1 := by
  intro h
  exact (by decide : ¬ (1 < (1 : ℕ))) h.1

example : (macdSeq smallMacd risingPrice 0).dea < (macdSeq smallMacd risingPrice 1).dea ∧
    (macdSeq smallMacd risingPrice 1).dea < (macdSeq smallMacd risingPrice 2).dea := by
  decide +kernel
example : ¬ IsMaximalMacdDeaLeg false true smallMacd risingPrice 0 1 := by
  intro h
  exact h.2.2.2.2 (by change (0 : ℚ) < _; decide +kernel)

example : [0, 1, 2].map (fun t => ((macdSeq sig1 flatPrice t).dea, (macdSeq sig1 flatPrice t).hist)) =
    [(0, 0), (1, 0), (1/2, 0)] := by
  decide +kernel
example (b : Bool) : IsMaximalMacdDeaLeg b true sig1 flatPrice 0 1 := by
  change 0 < 1 ∧ (∀ i j : ℕ, 0 ≤ i → i < j → j ≤ 1 → _) ∧ _ ∧ _ ∧ _
  refine ⟨by decide, ?_, by decide +kernel, Or.inl rfl, ?_⟩
  · intro i j _ hij hj
    have hi : i = 0 := by omega
    have hj' : j = 1 := by omega
    subst i
    subst j
    cases b <;> decide +kernel
  · cases b <;> decide +kernel
example (b : Bool) : ¬ IsMaximalMacdColorRun b true sig1 flatPrice 0 1 := by
  intro h
  obtain ⟨k, _, hk, hpos⟩ := h.2.2.1
  have hk0 : k = 0 := by omega
  subst k
  exact (by decide +kernel : ¬ (0 < orientMacdColor true (macdSeq sig1 flatPrice 1).hist)) hpos

example : macdExpResponse 2 1 0 = 0 ∧ macdExpResponse 2 1 1 = -1 ∧
    macdExpResponse 2 1 2 = -3 ∧ macdExpResponse 0 3 2 = 9 ∧
    macdExpResponse 1 3 2 = 0 := by decide +kernel

def mixed : MacdParams := ⟨1, 3, 3, by decide, .atZero 2, .atZero 0, .atZero 0⟩
def standard : MacdParams := MacdParams.firstValue 12 26 9 (by decide)

example : macdSeedBoundary mixed (seqOf [0, 100]) 0 = 4 ∧
    macdSeedBoundary mixed (seqOf [0, 0]) 0 = 4 ∧
    macdSeedBoundary smallMacd (seqOf [0, 2, 99]) 0 = 0 ∧
    macdSeedBoundary smallMacd (seqOf [0, 2, 99]) 2 =
      macdSeedBoundary smallMacd (seqOf [0, 2, 4]) 2 := by decide +kernel

example : macdSeedBoundary smallMacd (seqOf [0, 2, 99]) 2 = 1 ∧
    (macdSeq smallMacd (seqOf [0, 2, 99]) 2).hist = 97/2 := by decide +kernel

example : macdSecondDiffKernel smallMacd 0 = 1/2 ∧
    macdSecondDiffKernel sig1 0 = 0 ∧ macdSecondDiffKernel sig1 3 = 0 ∧
    macdSecondDiffKernel standard 0 = 224/1755 := by decide +kernel
example : [emaDecay standard.fast, emaDecay standard.slow, emaDecay standard.signal] =
    [11/13, 25/27, 4/5] ∧
    (-968/39 : ℚ)/(1-11/13) + (5000/459)/(1-25/27) + (3584/255)/(1-4/5) = 56 := by
  decide +kernel

example (k : ℕ) : fineA (2*k+1) = fineB (2*k+1) := by
  have hk : 2*k+1 ≠ 2 := by omega
  simp [fineA, fineB, hk]

example : [1, 2, 3].map (fun t => (macdSeq smallMacd (seqOf [0, 2, 0, -2]) t).hist) =
    [1, -1, -5/4] ∧
    [1, 2, 3].map (fun t => (macdSeq smallMacd (seqOf [0, 0, 0, 1]) t).hist) = [0, 0, 1/2] := by
  decide +kernel
end MacdEdges

section KlineEdges
def ku : InitIncludePolicy := ⟨.up⟩
def kd : InitIncludePolicy := ⟨.down⟩
example : fm30DelayOwnerAt ku ([] : History (Bar (Fin 2))) 0 = none ∧
    fm30DelayOwnerAt ku [fm30SettledWide] 0 = some 0 ∧
    fm30DelayOwnerAt ku [fm30SettledWide] 1 = none ∧
    fm30DelayRangeAt ku [] 0 = (none : Option (Fin 2 × Fin 2)) ∧
    fm30DelayRangeAt ku [fm30SettledWide] 0 = some (0, 1) ∧
    fm30DelayRangeAt ku [fm30SettledWide] 1 = none ∧
    fm30DelaySpanAt ku ([] : History (Bar (Fin 2))) 0 = none ∧
    fm30DelaySpanAt ku [fm30SettledWide] 0 = some (0, 0) ∧
    fm30DelaySpanAt ku [fm30SettledWide] 1 = none ∧
    fm30DelayOutputCount ku ([] : History (Bar (Fin 2))) 99 = 0 ∧
    fm30DelayOutputCount ku [fm30SettledWide] 99 = 1 := by decide +kernel

example : let h := fm30DelayRewriteHistory .up 0
    (fm30DelayOwnerAt ku (h.take 1) 0, fm30DelayRangeAt ku (h.take 1) 0,
      fm30DelaySpanAt ku (h.take 1) 0) = (some 0, some (0, 1), some (0, 0)) ∧
    (fm30DelayOwnerAt ku h 0, fm30DelayRangeAt ku h 0, fm30DelaySpanAt ku h 0) =
      (some 0, some (1, 1), some (0, 1)) := by decide +kernel

example : (fm30DelaySpanHistory 0).length = 2 ∧
    (fm30DelaySpanHistory 16).length = 18 ∧
    fm30DelayRewriteHistory .up 0 = [fm30SettledWide, fm30SettledHigh] ∧
    fm30DelayRewriteHistory .down 0 = [fm30SettledWide, fm30SettledLow] ∧
    fm30DelayGrowHistory 0 = [fm30SettledLow, fm30SettledHigh] := by decide +kernel
example : ∀ k, (fm30DelaySpanHistory k).length = k+2 := by
  intro k
  simp [fm30DelaySpanHistory]

example : fm30SettledRangeAtEnd ku [] 0 = (none : Option (Fin 2 × Fin 2)) ∧
    fm30SettledRangeAtEnd ku [fm30SettledLow] 0 = none ∧
    fm30SettledRangeAtEnd ku [fm30SettledLow, fm30SettledHigh] 0 = some (0, 0) ∧
    fm30SettledRangeAtEnd ku [fm30SettledLow, fm30SettledHigh] 1 = none ∧
    fm30SettledRangeAtEnd ku [fm30SettledLow, fm30SettledHigh] 9 = none := by decide +kernel

example : let h := [fm30SettledLow, fm30SettledLow, fm30SettledHigh]
    (fm30SettledRangeAtEnd ku h 0, fm30SettledRangeAtEnd ku h 1,
      fm30SettledByOwner ku h 0, fm30SettledByOutput ku h 0) =
        (none, some (0, 0), some (0, 0), some (0, 0)) := by decide +kernel

example : let h := [fm30SettledLow, fm30SettledHigh]
    let hs := h ++ [fm30SettledHigh]
    let zs := fun h => (klineNormalize ku h).map (fun a => (a.range.lo, a.range.hi, a.source.last))
    zs h = [(0,0,0), (1,1,1)] ∧ zs hs = [(0,0,0), (1,1,2)] := by decide +kernel

example : fm30SettledByOwner kd [] 0 = none ∧ fm30SettledByOutput kd [] 0 = none ∧
    fm30SettledByOwner kd [fm30SettledWide] 0 = none ∧
    fm30SettledByOutput kd [fm30SettledWide] 0 = none ∧
    fm30SettledByOwner kd [fm30SettledLow, fm30SettledHigh] 9 = none ∧
    fm30SettledByOutput kd [fm30SettledLow, fm30SettledHigh] 9 = none := by decide +kernel
end KlineEdges

example : ¬ IsMaximalMacdColorRun false true smallMacd risingPrice 0 1 := by
  intro h
  exact h.2.2.2.2 (by change (0 : ℚ) < _; decide +kernel)
example : [1,2].map (fun t => (macdSeq smallMacd risingPrice t).hist) = [1,1] := by
  decide +kernel
example (p : InitIncludePolicy) (k : Nat) :
    DelayedCausal (fm30DelaySpanAt (P := Fin 0) p) k ∧
    DelayedCausal (fm30DelayRangeAt (P := Fin 0) p) k ∧
    DelayedCausal (fm30DelayOutputCount (P := Fin 0) p) k := by
  have vac : ∀ (h : History (Bar (Fin 0))) (i : Nat), ¬ i + k < h.length := by
    intro h i
    cases h with
    | nil => simp
    | cons a _ => exact Fin.elim0 a.lo
  exact ⟨fun h i hi => (vac h i hi).elim, fun h i hi => (vac h i hi).elim,
    fun h i hi => (vac h i hi).elim⟩
example :
    let f : ℕ → ℚ := fun _ => 3
    let p : MacdParams := ⟨1,5,3,by decide,.priorState 0,.atZero 0,.atZero 0⟩
    let q : MacdParams := ⟨3,5,3,by decide,.priorState 0,.atZero 0,.atZero 0⟩
    macdSeedBoundary p f 0 = 6 ∧ macdSeedBoundary q f 0 = 3 := by
  decide +kernel
#check Chan.Proofs.SymmetryBasics.dualBar_dualBar
#check Chan.Proofs.SymmetryBasics.mapBarEmb_dualBar
#check Chan.Proofs.ProxyKernel.fine_paths_agree_on_coarse_samples
#check Chan.Proofs.ProxyKernel.macd_standard_gain
#check ChanTest.ProxyKernelWitnesses.red_sum_vs_signed_sum_opposite
