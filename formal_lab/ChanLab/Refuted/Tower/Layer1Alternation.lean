module

public import ChanLab.Proved.Tower.Layer1AlternationCases

/-!
# 已否证：大一级买卖点高低交替与第 1 层段列方向交替（#2634 猜想 9）

在默认九段规则 `carryNineRule CarryNineParams.default` 下，规范行相邻两块的块尾方向
（`closingDirBefore?`）与第 1 层粗化段列相邻两段的起笔方向均不保证交替：
1. `Layer1BlockEndAlternates` 被 8 段最短反例 `layer1SameEndWitness8` 否证；
2. `Layer1SegDirAlternates` 被 8 段最短反例 `layer1SameStartWitness8` 否证。
7 段全量 26,586 种序型中所有两块序列均为 3+3 结构、必交替，故 8 段为两者的精确最短反例长度。
-/

namespace ChanLab.Tower

open Chan.Defs.Alt Chan.Defs.Level

@[expose] public section

/-- 被否证陈述 1：共端交替段列上，默认九段规则规范行相邻两块的块尾方向一高一低交替。 -/
def Layer1BlockEndAlternates : Prop :=
  ∀ (zz : Zigzag Nat) (c1 c2 : Nat) (rest : List Nat),
    walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items [] 0 = c1 :: c2 :: rest →
    closingDirBefore? zz.toAltSeq c1 ≠ closingDirBefore? zz.toAltSeq c2

/-- 被否证陈述 2：共端交替段列上，默认九段规则第 1 层粗化段列相邻两段起笔方向交替。 -/
def Layer1SegDirAlternates : Prop :=
  ∀ (zz : Zigzag Nat) (c1 c2 : Nat) (rest : List Nat) (u1 u2 : Seg Nat),
    walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items [] 0 = c1 :: c2 :: rest →
    BlockRule.coarsen zz.toAltSeq.items 0 c1 .firstSegment = some u1 →
    BlockRule.coarsen zz.toAltSeq.items c1 c2 .firstSegment = some u2 →
    u1.dir ≠ u2.dir

end

public section

/-- 内核否定证明 1：8 段最短反例 `layer1SameEndWitness8` 否证 `Layer1BlockEndAlternates`。 -/
theorem Layer1BlockEndAlternates_refuted : ¬ Layer1BlockEndAlternates := by
  intro h
  have hk := layer1Alternation_witnesses_kernel
  exact h layer1SameEndWitness8 3 7 [] hk.1 hk.2.1

/-- 内核否定证明 2：8 段最短反例 `layer1SameStartWitness8` 否证 `Layer1SegDirAlternates`。 -/
theorem Layer1SegDirAlternates_refuted : ¬ Layer1SegDirAlternates := by
  intro h
  have hk := layer1Alternation_witnesses_kernel
  cases hu1 : BlockRule.coarsen layer1SameStartWitness8.toAltSeq.items 0 4 .firstSegment with
  | none =>
    have h1 := hk.2.2.2.1
    rw [hu1] at h1; cases h1
  | some u1 =>
    cases hu2 : BlockRule.coarsen layer1SameStartWitness8.toAltSeq.items 4 7 .firstSegment with
    | none =>
      have h2 := hk.2.2.2.2.1
      rw [hu2] at h2; cases h2
    | some u2 =>
      have hne := h layer1SameStartWitness8 4 7 [] u1 u2 hk.2.2.1 hu1 hu2
      have hboth := hk.2.2.2.2.2
      rw [hu1, hu2] at hboth
      exact hne (Option.some.inj hboth)

end

end ChanLab.Tower
