import INV_P123

namespace Fm2560

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base

universe u
variable {P : Type u} [LinearOrder P]

/-! ## 旧饱和条件 S 的显式定义（不含等值替身与 `penChainUndominated`） -/

/-- 裁定前旧版饱和条件（`RULINGS.md` §3.1 记作旧 S 的饱和项）：链端延伸只检查链端本身，不检查等值替身。 -/
def penChoicesSaturatedOld (r : PenRule) (bars : List (MergedBar P))
    (allPivots : List (LocalFractal P)) (prior : Option (LocalFractal P)) :
    List (LocalFractal P) → Bool
  | [] => true
  | a :: rest =>
    let edge := fun x y => decide (ValidPenPair r bars x y)
    let next := rest.head?
    let canExtend :=
      (prior.isNone && allPivots.any (edge · a)) ||
      (next.isNone && allPivots.any (edge a ·))
    let dominated := allPivots.any fun x =>
      x.kind = a.kind && (if a.kind = .top then a.extreme < x.extreme else x.extreme < a.extreme) &&
      prior.all (edge · x) && next.all (edge x ·)
    let subdivides := next.any fun b =>
      let interior := allPivots.filter (fun x => a.first < x.first && x.first < b.first)
      interior.any fun x => edge a x && interior.any (fun y => edge x y && edge y b)
    !canExtend && !dominated && !subdivides && penChoicesSaturatedOld r bars allPivots (some a) rest

/-- 旧版合法分解谓词 S（不含 `penChainUndominated`，饱和项使用旧版 `penChoicesSaturatedOld`）。 -/
abbrev ValidPenDecompOld (r : PenRule) (bars : List (MergedBar P)) (xs : List (LocalFractal P)) : Prop :=
  xs.Sublist (scanLocalFractals bars) ∧ xs.IsChain (ValidPenPair r bars) ∧
  (xs.isEmpty = true → (scanLocalFractals bars).isEmpty = true) ∧
  penChoicesSaturatedOld r bars (scanLocalFractals bars) none xs = true

/-- 一般蕴含定理：对任何满足成员关系与合法边链的链，强化饱和条件 `penChoicesSaturated` 蕴含旧饱和条件 `penChoicesSaturatedOld`。 -/
theorem penChoicesSaturatedOld_of_new (r : PenRule) (bars : List (MergedBar P))
    (allPivots : List (LocalFractal P)) :
    ∀ (xs : List (LocalFractal P)) (prior : Option (LocalFractal P)),
      xs ⊆ allPivots →
      xs.IsChain (ValidPenPair r bars) →
      (∀ p ∈ prior, ∀ h ∈ xs.head?, ValidPenPair r bars p h) →
      penChoicesSaturated r bars allPivots prior xs = true →
      penChoicesSaturatedOld r bars allPivots prior xs = true := by
  intro xs
  induction xs with
  | nil =>
    intro prior _ _ _ _
    simp [penChoicesSaturatedOld]
  | cons a rest ih =>
    intro prior hsub hch hprior hsat
    obtain ⟨ha_mem, hrest_mem⟩ := List.cons_subset.mp hsub
    have hrest_ch : rest.IsChain (ValidPenPair r bars) := isChain_tail_of_cons hch
    have ha_next : ∀ b ∈ rest.head?, ValidPenPair r bars a b := head_rel_of_isChain_cons hch
    have hprior_a : ∀ p ∈ prior, ValidPenPair r bars p a := fun p hp => hprior p hp a (by simp)
    unfold penChoicesSaturated at hsat
    dsimp only at hsat
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hsat
    obtain ⟨⟨⟨⟨hce1, hce2⟩, hdom⟩, hsubdiv⟩, htail⟩ := hsat
    have htail_old := ih (some a) hrest_mem hrest_ch
      (fun p hp h hh => by
        simp only [Option.mem_def, Option.some.injEq] at hp
        subst hp
        exact ha_next h hh)
      htail
    have hce1_old : (prior.isNone && allPivots.any (fun x => decide (ValidPenPair r bars x a))) = false := by
      cases hp : prior.isNone with
      | false => simp
      | true =>
        rw [hp] at hce1
        simp only [Bool.true_and] at hce1 ⊢
        rw [List.any_eq_false] at hce1
        have hself := hce1 a ha_mem
        have hnext_all : rest.head?.all (fun y => decide (ValidPenPair r bars a y)) = true :=
          option_all_eq_true_iff.mpr (fun b hb => decide_eq_true (ha_next b hb))
        rw [hnext_all] at hself
        exact Bool.eq_false_iff.mpr (by simpa only [decide_true, Bool.true_and] using hself)
    have hce2_old : (rest.head?.isNone && allPivots.any (fun x => decide (ValidPenPair r bars a x))) = false := by
      cases hn : rest.head?.isNone with
      | false => simp
      | true =>
        rw [hn] at hce2
        simp only [Bool.true_and] at hce2 ⊢
        rw [List.any_eq_false] at hce2
        have hself := hce2 a ha_mem
        have hprior_all : prior.all (fun p => decide (ValidPenPair r bars p a)) = true :=
          option_all_eq_true_iff.mpr (fun p hp => decide_eq_true (hprior_a p hp))
        rw [hprior_all] at hself
        exact Bool.eq_false_iff.mpr (by simpa only [decide_true, Bool.true_and] using hself)
    unfold penChoicesSaturatedOld
    dsimp only
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff]
    exact ⟨⟨⟨⟨hce1_old, hce2_old⟩, hdom⟩, hsubdiv⟩, htail_old⟩

/-- `S⁺` 蕴含旧 `S`。 -/
theorem validPenDecompOld_of_validPenDecomp (r : PenRule) (bars : List (MergedBar P))
    (xs : List (LocalFractal P)) (h : ValidPenDecomp r bars xs) :
    ValidPenDecompOld r bars xs := by
  obtain ⟨hsub, hch, hne, hsat, _⟩ := h
  exact ⟨hsub, hch, hne,
    penChoicesSaturatedOld_of_new r bars (scanLocalFractals bars) xs none hsub.subset hch (by simp) hsat⟩

/-! ## INV-1 拆分引理（明确标注与第 1 项 R-5 的依赖关系） -/

/-- INV-1 子项 1（不依赖第 1 项）：输出为 `scanLocalFractals bars` 的保序子列。 -/
theorem inv1_sublist (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    (penPivots r bars tie).Sublist (scanLocalFractals bars) :=
  penPivots_sublist r bars tie

/-- INV-1 子项 2（不依赖第 1 项，复用主干 `PenBridge`）：相邻端点构成 `ValidPenPair` 链。 -/
theorem inv1_isChain_validPenPair (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    (penPivots r bars tie).IsChain (ValidPenPair r bars) :=
  Chan.Proofs.PenBridge.penPivots_isChain_validPenPair r bars tie

/-- INV-1 子项 3（不依赖第 1 项）：非空局部分型集上输出非空。 -/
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

/-- INV-1 子项 4（不依赖第 1 项，由第 4 项 INV-P3 推出）：输出链不被链外任一合法笔两端同时严格压过。 -/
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

/-- INV-1 子项 5（依赖第 1 项 R-5）：满足强化饱和条件 `penChoicesSaturated`。 -/
theorem inv1_choicesSaturated (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    penChoicesSaturated r bars (scanLocalFractals bars) none (penPivots r bars tie) = true :=
  penPivots_choicesSaturated r bars tie

/-- INV-1 完整强化合法分解定理（S⁺，依赖第 1 项 R-5）。 -/
theorem inv1_validPenDecomp (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    ValidPenDecomp r bars (penPivots r bars tie) :=
  ⟨inv1_sublist r bars tie,
   inv1_isChain_validPenPair r bars tie,
   inv1_nonempty_of_scan_nonempty r bars tie,
   inv1_choicesSaturated r bars tie,
   inv1_chainUndominated r bars tie⟩

/-- INV-1 旧版合法分解定理（旧 S，依赖第 1 项 R-5）。 -/
theorem inv1_validPenDecompOld (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    ValidPenDecompOld r bars (penPivots r bars tie) :=
  validPenDecompOld_of_validPenDecomp r bars (penPivots r bars tie) (inv1_validPenDecomp r bars tie)

/-- INV-1 连接不截断（不依赖第 1 项，复用主干 `PenBridge`）。 -/
theorem inv1_parsePens_length_eq (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    (parsePens r bars tie).length = (penPivots r bars tie).length - 1 :=
  Chan.Proofs.PenBridge.parsePens_length_eq r bars tie

#print axioms inv1_sublist
#print axioms inv1_isChain_validPenPair
#print axioms inv1_nonempty_of_scan_nonempty
#print axioms inv1_chainUndominated
#print axioms inv1_choicesSaturated
#print axioms inv1_validPenDecomp
#print axioms inv1_validPenDecompOld
#print axioms inv1_parsePens_length_eq

end Fm2560
