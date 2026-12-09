module

public import ChanLab.Proved.Signal.OneTwoThreeRising

/-!
# 已否证：仅凭二买强度 `strongest`/`intermediate` 不足以保证任意类三买价高于二买价（#2634 猜想第二批丙，12）

在 `OneTwoThreeRising.lean` 中，我们证明了一二三买依次抬高的精确充分条件是：
二买强度为 `strongest` 或 `intermediate` 且类三买对应的最近同级中枢满足 `p2 ≤ zNew.core.hi`
（特别地，对自一买切点成核的首个后续中枢该条件自动成立）。
本文件以 18 段折线 `conj12InterFailP23Witness18` 否证「去掉新中枢核界条件，仅凭二买强度为
`strongest` 或 `intermediate` 即保证任意后续类三买都满足 `p1 < p2 < p3`」：二买之后若在更低位置
另成第二中枢再向上破坏，则可出现 `st2 = .intermediate`、`p1 = 10 < p2 = 14` 而 `p3 = 10 ≤ p2`。
-/

namespace ChanLab.Signal

open Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal

@[expose] public section

/-- 被否证陈述：在 `R`（`.maxExt`）深度 0 上，只要跨块二买强度为 `strongest` 或 `intermediate`，
且在以一买切点 `cut1` 为观察起点的分解上出现类三买 `c3`，就必有 `p1 < p2 ∧ p2 < p3`。 -/
def OneTwoThreeRisingFromStrengthOnly : Prop :=
  ∀ (xs : Zigzag Nat) (cut1 c3 : Nat) (d0 dOrg : Decomposition Nat)
    (st : SecondStrength) (p1 p2 p3 : Nat),
    decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items = some d0 →
    withOrigin? d0 cut1 = some dOrg →
    crossBlockSecondStrength? d0 ampStrengthNat (cut1 + 2) = some st →
    (st = .strongest ∨ st = .intermediate) →
    isPseudoThirdBuy dOrg c3 = true →
    (d0.prices? (cut1 - 1)).map Prod.snd = some p1 →
    (d0.prices? (cut1 + 1)).map Prod.snd = some p2 →
    (dOrg.prices? (c3 - 1)).map Prod.snd = some p3 →
    p1 < p2 ∧ p2 < p3

end

public section

/-- 内核否定证明：以 18 段折线 `conj12InterFailP23Witness18` 否证 `OneTwoThreeRisingFromStrengthOnly`。 -/
theorem OneTwoThreeRisingFromStrengthOnly_refuted : ¬ OneTwoThreeRisingFromStrengthOnly := by
  intro h
  have hw := one_two_three_inter_fail_p23_witness
  cases hd : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
      conj12InterFailP23Witness18.toAltSeq.items with
  | none => rw [hd] at hw; cases hw
  | some d =>
    rw [hd] at hw
    dsimp only at hw
    cases horg : withOrigin? d 8 with
    | none => rw [horg] at hw; cases hw
    | some dOrg =>
      rw [horg] at hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨⟨hst, h3⟩, hp1, hp2, hp3⟩ := hw
      have hres := h conj12InterFailP23Witness18 8 18 d dOrg .intermediate 10 14 10
        hd horg hst (Or.inr rfl) h3 hp1 hp2 hp3
      omega

end

end ChanLab.Signal
