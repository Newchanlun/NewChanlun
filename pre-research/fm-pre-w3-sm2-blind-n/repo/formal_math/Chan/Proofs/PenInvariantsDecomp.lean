module

public import Chan.Proofs.PenBridge
public import Chan.Proofs.PenSublist
public import Chan.Proofs.PenInvariantsOldDecomp
public import Chan.Proofs.PenInvariantsBudget
public import Chan.Proofs.PenInvariantsPolarity

/-!
# 笔解析器输出合法性与分解定理（#2560 第 2 项，INV-1）

本模块形式化证明 #2560 第 2 项（INV-1）：
对任意线性序价格类型、笔规则、合并 K 线列与破平策略，无额外输入前提，
`Chan.Defs.Base.penPivots` 的输出同时满足主干强化分解谓词 `Chan.Defs.Base.ValidPenDecomp`（S⁺）
与裁定前旧版分解谓词 `Chan.Proofs.PenInvariantsOldDecomp.ValidPenDecompOld`（旧 S）。

各分项直接复用既有主干定理，不重复证明：
- 保序子列：复用 `Chan.Proofs.PenSublist.penPivots_sublist`（不依赖第 1 项 R-5）；
- 相邻成笔链：复用 `Chan.Proofs.PenBridge.penPivots_isChain_validPenPair`（不依赖第 1 项 R-5）；
- 连接不截断：复用 `Chan.Proofs.PenBridge.parsePens_length_eq`（不依赖第 1 项 R-5）；
- 非空保持与不被压过：由 `inv1_nonempty_of_scan_nonempty` 与 `inv1_chainUndominated` 经
  `Chan.Proofs.PenInvariantsPolarity.inv_p3_penPivots_has_global_best` 给出（不依赖第 1 项 R-5）；
- 强化饱和与完整分解：由 `inv1_choicesSaturated`、`inv1_validPenDecomp` 与
  `inv1_validPenDecompOld` 结合 `Chan.Proofs.PenInvariantsBudget.penPivots_choicesSaturated` 给出。
-/

@[expose] public section

namespace Chan.Proofs.PenInvariantsDecomp

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base
open Chan.Proofs.PenBridge
open Chan.Proofs.PenSublist
open Chan.Proofs.PenInvariantsOldDecomp
open Chan.Proofs.PenInvariantsBudget
open Chan.Proofs.PenInvariantsPolarity

universe u
variable {P : Type u} [LinearOrder P]

/-- 回答 #2560 第 2 项（INV-1 非空性子项，不依赖第 1 项 R-5）：
对任意线性序价格类型、笔规则、合并 K 线列与破平策略，无额外输入前提，若
`Chan.Defs.Base.penPivots` 输出为空，则 `Chan.Defs.Base.scanLocalFractals` 必为空
（即非空局部分型集上输出非空）。
引用主干声明 `Chan.Defs.Base.penPivots` 与 `Chan.Defs.Base.scanLocalFractals`。 -/
theorem inv1_nonempty_of_scan_nonempty (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    (penPivots r bars tie).isEmpty = true → (scanLocalFractals bars).isEmpty = true := by
  intro hemp
  cases hscan : scanLocalFractals bars with
  | nil => rfl
  | cons f0 fs =>
    exfalso
    obtain ⟨c, hc, _, _⟩ := inv_p3_penPivots_has_global_best r bars tie hscan
    have hnil : penPivots r bars tie = [] := List.isEmpty_iff.mp hemp
    rw [hnil] at hc
    simp at hc

/-- 回答 #2560 第 2 项（INV-1 不被压过子项，不依赖第 1 项 R-5）：
对任意线性序价格类型、笔规则、合并 K 线列与破平策略，无额外输入前提，由第 4 项 INV-P3 推出
输出链满足 `Chan.Defs.Base.penChainUndominated`，即候选集中不存在一支合法笔同时从两端严格压过
链内全部同性质端点。
引用主干声明 `Chan.Defs.Base.penChainUndominated`、`Chan.Defs.Base.scanLocalFractals`、
`Chan.Defs.Base.penPivots` 与 `Chan.Defs.Base.ValidPenPair`。 -/
theorem inv1_chainUndominated (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    penChainUndominated r bars (scanLocalFractals bars) (penPivots r bars tie) = true := by
  unfold penChainUndominated
  dsimp only
  simp only [Bool.not_eq_true', List.any_eq_false]
  intro u hu hinner
  obtain ⟨v, hv, hcond⟩ := List.any_eq_true.mp hinner
  simp only [Bool.and_eq_true] at hcond
  obtain ⟨huv_u, hbeats_v⟩ := hcond
  cases hscan : scanLocalFractals bars with
  | nil =>
    rw [hscan] at hu
    simp at hu
  | cons f0 fs =>
    obtain ⟨c, hc, hck, hcbest⟩ := inv_p3_penPivots_has_global_best r bars tie hscan
    have hvp : ValidPenPair r bars u v := of_decide_eq_true huv_u.1
    have hkind_ne : u.kind ≠ v.kind := hvp.1
    have hor : u.kind = f0.kind ∨ v.kind = f0.kind := by
      cases hu_k : u.kind <;> cases hv_k : v.kind <;> cases hf_k : f0.kind <;> simp_all
    rcases hor with huk | hvk
    · have hbu := List.all_eq_true.mp huv_u.2 c hc
      have hnb := hcbest u hu huk
      rw [hck, huk] at hbu
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_or] at hbu
      have hbet : penPivots.betterExtreme u c = true := by
        rw [betterExtreme_eq_true_iff]
        refine ⟨huk.trans hck.symm, ?_⟩
        cases hf : f0.kind <;> simp [hck, hf] at hbu ⊢ <;> exact hbu
      simp [hbet] at hnb
    · have hbv := List.all_eq_true.mp hbeats_v c hc
      have hnb := hcbest v hv hvk
      rw [hck, hvk] at hbv
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_or] at hbv
      have hbet : penPivots.betterExtreme v c = true := by
        rw [betterExtreme_eq_true_iff]
        refine ⟨hvk.trans hck.symm, ?_⟩
        cases hf : f0.kind <;> simp [hck, hf] at hbv ⊢ <;> exact hbv
      simp [hbet] at hnb

/-- 回答 #2560 第 2 项（INV-1 强化饱和子项，依赖第 1 项 R-5）：
对任意线性序价格类型、笔规则、合并 K 线列与破平策略，无额外输入前提，
`Chan.Defs.Base.penPivots` 输出满足强化饱和条件 `Chan.Defs.Base.penChoicesSaturated`。
引用主干声明 `Chan.Defs.Base.penChoicesSaturated`、`Chan.Defs.Base.scanLocalFractals` 与
`Chan.Defs.Base.penPivots`。 -/
theorem inv1_choicesSaturated (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    penChoicesSaturated r bars (scanLocalFractals bars) none (penPivots r bars tie) = true :=
  penPivots_choicesSaturated r bars tie

/-- 回答 #2560 第 2 项（INV-1 完整强化合法分解定理 S⁺，依赖第 1 项 R-5）：
对任意线性序价格类型、笔规则、合并 K 线列与破平策略，无额外输入前提，
`Chan.Defs.Base.penPivots` 的输出满足主干强化分解谓词 `Chan.Defs.Base.ValidPenDecomp`。
直接组合 `Chan.Proofs.PenSublist.penPivots_sublist`、
`Chan.Proofs.PenBridge.penPivots_isChain_validPenPair`、非空性、饱和性与不被压过五项。
引用主干声明 `Chan.Defs.Base.ValidPenDecomp` 与 `Chan.Defs.Base.penPivots`。 -/
theorem inv1_validPenDecomp (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    ValidPenDecomp r bars (penPivots r bars tie) :=
  ⟨penPivots_sublist r bars tie,
   penPivots_isChain_validPenPair r bars tie,
   inv1_nonempty_of_scan_nonempty r bars tie,
   inv1_choicesSaturated r bars tie,
   inv1_chainUndominated r bars tie⟩

/-- 回答 #2560 第 2 项（INV-1 裁定前旧版合法分解定理旧 S，依赖第 1 项 R-5）：
对任意线性序价格类型、笔规则、合并 K 线列与破平策略，无额外输入前提，
`Chan.Defs.Base.penPivots` 的输出满足旧版分解谓词
`Chan.Proofs.PenInvariantsOldDecomp.ValidPenDecompOld`。
引用主干声明 `Chan.Defs.Base.penPivots`。 -/
theorem inv1_validPenDecompOld (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    ValidPenDecompOld r bars (penPivots r bars tie) :=
  validPenDecompOld_of_validPenDecomp r bars (penPivots r bars tie) (inv1_validPenDecomp r bars tie)

end Chan.Proofs.PenInvariantsDecomp
