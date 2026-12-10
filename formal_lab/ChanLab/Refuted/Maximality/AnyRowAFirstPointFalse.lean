module

public import ChanLab.Proved.Maximality.Witnesses

/-!
# 已否证：去掉规范切点行前提后，候选 A 合法账本的一类点恒假（#2755 推断 A 的对照）

`ChanLab.Maximality.CanonRowAFirstPointFalse` 在规范切点行上成立。本陈述把切点行放宽为任意
在默认九段规则 `R` 下合法的切点行，被 12 段判例 `anyRowADecomp12` 否证：单块切点行 `[0, 12]`
合法（途径二升级块，不是首个升级块尾，规范行是 `[7, 10]`），前枢 `[0, 4)`、左端后移的后枢 `[6, 10)`
都满足候选 A（两种读法），一买为真。判例取自 W5 草稿 `WF2VcandA_kernel.lean` 的 `hit_candidateA_firstBuy`
（截去块外 5 段）。
-/

namespace ChanLab.Maximality

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal

@[expose] public section

/-- 被否证陈述：任意 `R` 合法切点行上，候选 A 合法账本的一类点恒假。 -/
def AnyRowAFirstPointFalse : Prop :=
  ∀ {P : Type} [LinearOrder P] (zz : Zigzag P) (d : Decomposition P),
    d.depth = 0 → d.rule = carryR → d.steps = zz.toAltSeq.items →
    maximalA d = true → finMaximalA d = true →
    ∀ (judge : StrengthJudge P) (side : Dir) (cut : Nat), firstPoint d judge side cut = false

end

public section

theorem AnyRowAFirstPointFalse_refuted : ¬ AnyRowAFirstPointFalse := by
  intro h
  obtain ⟨_, hd, hr, hs, hA, hF, hfp⟩ := anyRowADecomp12_facts
  have := h anyRowAWitness12 anyRowADecomp12 hd hr hs hA hF trueJudge .up 12
  rw [hfp] at this
  cases this

end

end ChanLab.Maximality
