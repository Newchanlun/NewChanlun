module

public import ChanLab.Proved.TrendType.UpperAbsorptionCases

/-!
# TT4、TT5 后半已否证：上一层不必然吸收扩张或盘整接盘整（#2634 走势类型层）

前件显式要求上层至少三段，吸收只看默认九段规则实际产生的完成块。
10 段见证含三个普通单枢块，前两个中枢为扩张关系，三个走势类型都是单块盘整。
-/

namespace ChanLab.TrendType

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level

@[expose] public section

def ExpansionPairsAlwaysAbsorbedCurrent : Prop :=
  ∀ (xs : List (Seg Nat)) (pre post : List (AtomicBlock xs)) (a b : AtomicBlock xs),
    expandsWith a.center b.center = true →
    3 ≤ (atomicUpperSegs xs (pre ++ a :: b :: post)).length →
    absorbedAt (atomicUpperSegs xs (pre ++ a :: b :: post)) pre.length = true

def ExpansionPairsAlwaysAbsorbedMerged : Prop :=
  ∀ (xs : List (Seg Nat)) (abs : List (AtomicBlock xs))
    (pre post : List (List (AtomicBlock xs))) (a b : AtomicBlock xs),
    splitMaximalGroups false abs = pre ++ [[a], [b]] ++ post →
    expandsWith a.center b.center = true →
    3 ≤ (trendTypeUpperSegs xs (splitMaximalGroups false abs)).length →
    absorbedAt (trendTypeUpperSegs xs (splitMaximalGroups false abs)) pre.length = true

def ConsolidationPairsAlwaysAbsorbed : Prop :=
  ∀ (xs : List (Seg Nat)) (abs : List (AtomicBlock xs))
    (pre post : List (List (AtomicBlock xs))) (a b : AtomicBlock xs),
    splitMaximalGroups false abs = pre ++ [[a], [b]] ++ post →
    3 ≤ (trendTypeUpperSegs xs (splitMaximalGroups false abs)).length →
    absorbedAt (trendTypeUpperSegs xs (splitMaximalGroups false abs)) pre.length = true

end

public section

theorem ExpansionPairsAlwaysAbsorbedCurrent_refuted : ¬ ExpansionPairsAlwaysAbsorbedCurrent := by
  intro h
  have hexp : expandsWith absorptionA0.center absorptionA1.center = true := by decide +kernel
  have hready : 3 ≤ (atomicUpperSegs absorptionWitness10.toAltSeq.items absorptionAbs).length := by
    decide +kernel
  have hno : absorbedAt (atomicUpperSegs absorptionWitness10.toAltSeq.items absorptionAbs) 0 = false := by
    decide +kernel
  have habs := h absorptionWitness10.toAltSeq.items [] [absorptionA2] absorptionA0 absorptionA1 hexp hready
  simp only [List.nil_append, List.length_nil] at habs
  simp only [absorptionAbs] at hno
  rw [hno] at habs
  cases habs

theorem ExpansionPairsAlwaysAbsorbedMerged_refuted : ¬ ExpansionPairsAlwaysAbsorbedMerged := by
  intro h
  have hsplit : splitMaximalGroups false absorptionAbs =
      [[absorptionA0], [absorptionA1], [absorptionA2]] := by decide +kernel
  have hexp : expandsWith absorptionA0.center absorptionA1.center = true := by decide +kernel
  have hready : 3 ≤ (trendTypeUpperSegs absorptionWitness10.toAltSeq.items
      (splitMaximalGroups false absorptionAbs)).length := by decide +kernel
  have hno : absorbedAt (trendTypeUpperSegs absorptionWitness10.toAltSeq.items
      (splitMaximalGroups false absorptionAbs)) 0 = false := by decide +kernel
  have habs := h absorptionWitness10.toAltSeq.items absorptionAbs [] [[absorptionA2]]
    absorptionA0 absorptionA1 hsplit hexp hready
  simp only [List.length_nil] at habs
  simp only [absorptionAbs] at hno habs
  rw [hno] at habs
  cases habs

theorem ConsolidationPairsAlwaysAbsorbed_refuted : ¬ ConsolidationPairsAlwaysAbsorbed := by
  intro h
  have hsplit : splitMaximalGroups false absorptionAbs =
      [[absorptionA0], [absorptionA1], [absorptionA2]] := by decide +kernel
  have hready : 3 ≤ (trendTypeUpperSegs absorptionWitness10.toAltSeq.items
      (splitMaximalGroups false absorptionAbs)).length := by decide +kernel
  have hno : absorbedAt (trendTypeUpperSegs absorptionWitness10.toAltSeq.items
      (splitMaximalGroups false absorptionAbs)) 0 = false := by decide +kernel
  have habs := h absorptionWitness10.toAltSeq.items absorptionAbs [] [[absorptionA2]]
    absorptionA0 absorptionA1 hsplit hready
  simp only [List.length_nil] at habs
  simp only [absorptionAbs] at hno habs
  rw [hno] at habs
  cases habs

end

end ChanLab.TrendType
