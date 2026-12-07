module

public import Chan.Defs.Base.Pen

/-!
# 旧版笔分解饱和条件与强化条件的一般蕴含（Refs #2560）

本模块将 #2321 裁定前的旧版笔分解谓词（记作旧 S，含 `penChoicesSaturatedOld` 与
`ValidPenDecompOld`）与是否满足该谓词的证明解耦，仅依赖 `Chan.Defs.Base.Pen`，
以便其他模块单独引用；导入本模块本身不引入对预算证明模块的依赖（唯一性模块经 `Chan.Proofs.PenInvariantsDecomp` 仍传递导入预算模块）。
-/

@[expose] public section

namespace Chan.Proofs.PenInvariantsOldDecomp

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base

universe u
variable {P : Type u} [LinearOrder P]

private theorem option_all_eq_true_iff {α : Type _} {o : Option α} {p : α → Bool} :
    o.all p = true ↔ ∀ a ∈ o, p a = true := by
  cases o <;> simp

private theorem head_rel_of_isChain_cons {α : Type _} {R : α → α → Prop}
    {a : α} {xs : List α} (h : (a :: xs).IsChain R) :
    ∀ b ∈ xs.head?, R a b := by
  cases xs with
  | nil => simp
  | cons b bs =>
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact (List.isChain_cons_cons.mp h).1

private theorem isChain_tail_of_cons {α : Type _} {R : α → α → Prop}
    {a : α} {xs : List α} (h : (a :: xs).IsChain R) :
    xs.IsChain R := by
  cases xs with
  | nil => exact .nil
  | cons b bs => exact (List.isChain_cons_cons.mp h).2

/-- 裁定前旧版饱和条件（旧 S 的饱和项），与主干强化谓词 `Chan.Defs.Base.penChoicesSaturated` 独立区分：
链端延伸只检查链端本身，不检查等值替身；其余支配替换与内部细分判定与
`Chan.Defs.Base.ValidPenPair` 对应一致。 -/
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

/-- 旧版合法笔分解谓词 S，与主干强化谓词 `Chan.Defs.Base.ValidPenDecomp`（S⁺）独立区分：
保留 `Chan.Defs.Base.scanLocalFractals` 保序子列、`Chan.Defs.Base.ValidPenPair` 相邻成笔链、
非空扫描不许空解与旧饱和条件 `penChoicesSaturatedOld`，不含 `Chan.Defs.Base.penChainUndominated`。 -/
abbrev ValidPenDecompOld (r : PenRule) (bars : List (MergedBar P)) (xs : List (LocalFractal P)) : Prop :=
  xs.Sublist (scanLocalFractals bars) ∧ xs.IsChain (ValidPenPair r bars) ∧
  (xs.isEmpty = true → (scanLocalFractals bars).isEmpty = true) ∧
  penChoicesSaturatedOld r bars (scanLocalFractals bars) none xs = true

/-- 为 #2560 第 2 项（INV-1）及第 5、6 项提供强化饱和到旧饱和的一般蕴含。
前提是 `xs ⊆ allPivots`、`xs` 为 `Chan.Defs.Base.ValidPenPair` 链、与前驱 `prior` 合法衔接且满足
`Chan.Defs.Base.penChoicesSaturated`；结论是满足 `penChoicesSaturatedOld`。 -/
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

/-- 为 #2560 第 2 项（INV-1）及第 5、6 项提供强化分解蕴含旧分解的一般定理。
前提仅为 `Chan.Defs.Base.ValidPenDecomp r bars xs`（S⁺），无额外输入前提；结论为
`ValidPenDecompOld r bars xs`（旧 S）。 -/
theorem validPenDecompOld_of_validPenDecomp (r : PenRule) (bars : List (MergedBar P))
    (xs : List (LocalFractal P)) (h : ValidPenDecomp r bars xs) :
    ValidPenDecompOld r bars xs := by
  obtain ⟨hsub, hch, hne, hsat, _⟩ := h
  exact ⟨hsub, hch, hne,
    penChoicesSaturatedOld_of_new r bars (scanLocalFractals bars) xs none hsub.subset hch (by simp) hsat⟩

end Chan.Proofs.PenInvariantsOldDecomp
