import ChanExplore.Leading2487.LawsC

/-!
# 票 #2487 一致域定理与最短分歧见证

本模块建立全部主要候选两两之间的一致域定理（含精确充要条件与简单充分条件）、
长度下界定理与最短分歧内核见证，以及正深度 `atDepth > 0` 的通用前缀层一致与降深归约定理：

1. 通用单层切点比较与 `a0Stop`（A0 从 0 出发的终止位置 `3 * m`）框架；
2. 正深度 `d > 0` 通用前缀层一致定理 `prefix_layers_eq_of_same_sub`；
3. 两两关系全覆盖：
   - A0 vs B1：充要条件 `firstSeedFrom xs (a0Stop xs) = none`，下界 `len ≤ 3`，最短分歧见证 `b10323`（最小长度 4）；
   - B1 vs B2：规范塔全称一致（任意 `AltSeq`）；`ValidDecomp` 下界 `len ≤ 3`，最短合法块分歧见证 `altSeed4`（最小长度 4）；
   - B1 vs B3：共端折线 `Zigzag` 全称一致；一般 `AltSeq` 下界 `len ≤ 4`，最短分歧见证 `altGap5`（最小长度 5）；
   - A0 vs C1a：充要条件 `len < a0Stop xs + 3`，下界 `len ≤ 2`，最短分歧见证 `altNoSeed3`（最小长度 3）；
   - A0 vs C1b：充要条件 `firstSeedFrom xs (a0Stop xs) = none`，下界 `len ≤ 3`，最短分歧见证 `b10323`（最小长度 4）；
   - B1 vs C1b：充要条件 `firstSeedFrom xs (a0Stop xs) = none`，下界 `len ≤ 3`，最短分歧见证 `b10323`（最小长度 4）；
   - B1 vs C1a：充要条件 `len < a0Stop xs + 3`，下界 `len ≤ 2`，最短分歧见证 `altNoSeed3`（最小长度 3）；
   - C1a vs C1b：下界 `len ≤ 2`，最短分歧见证 `altNoSeed3`（最小长度 3）与有核双前导跳空见证 `altGap5`（长度 5）；
   - C1a vs C1c：下界 `len = 0`，最短分歧见证 `altLen1`（最小长度 1）。
-/

namespace ChanExplore.Leading2487

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws

universe u

section SingleLayerFramework

variable {P : Type u} [LinearOrder P]

/-- 辅助：单层规则（`k = 1` 恒无块尾）的 `Run` 轨迹只能是 `[]` 或单行 `[0 :: tail]`。 -/
theorem run_single_layer_iff {r : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (hstop1 : ∀ ys : List (Seg P), r.ends 1 ys [] 0 = [])
    {cuts : List (List Nat)} (hrun : Run r dir 0 (Stage.bottom base) cuts) :
    (cuts = [] ∧ r.ends 0 base.items [] 0 = []) ∨
    (∃ j js, cuts = [0 :: j :: js] ∧ Walk r 0 base.items [] 0 (j :: js)) := by
  cases hrun with
  | top he => exact Or.inl ⟨rfl, he⟩
  | @next _ _ row tail lc up hasc hdet hrest =>
    right
    cases hrest with
    | top _ =>
      obtain ⟨wtail, rfl, hw⟩ := blocks_walk r 0 base.items hdet
      have hlen := (ascend_info (Stage.bottom base) row (0 :: wtail) up hasc).1
      cases wtail with
      | nil => simp at hlen
      | cons j js =>
        have hrow : row = 0 :: j :: js := by
          have hr := (ascend_info (Stage.bottom base) row (0 :: j :: js) up hasc).2
          have hget : ∀ m ∈ 0 :: j :: js, (Stage.bottom base).raw[m]?.getD 0 = m := by
            intro m hm
            have hbound : m ≤ base.items.length := by
              have ⟨_, hsub, _⟩ := walk_geometry r 0 base.items dir hw (Nat.zero_le _)
              exact hsub m hm
            simp [Stage.bottom, List.getElem?_range (by omega : m < base.items.length + 1)]
          rw [hr]
          conv_rhs => rw [← List.map_id (l := 0 :: j :: js)]
          exact List.map_congr_left (fun m hm => hget m hm)
        subst hrow
        exact ⟨j, js, rfl, hw⟩
    | next hasc2 hdet2 _ =>
      exact False.elim (initial_nonempty r 1 hasc2 hdet2 (hstop1 up.items))

/-- 单层规则切点行与第 0 层 `Walk` 之间的唯一对应：两单层规则规范塔切点相等当且仅当
它们在第 0 层从 0 出发的 `Walk` 尾部相同。 -/
theorem cuts_eq_iff_walk_eq {r1 r2 : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (hstop1 : ∀ ys : List (Seg P), r1.ends 1 ys [] 0 = [])
    (hstop2 : ∀ ys : List (Seg P), r2.ends 1 ys [] 0 = [])
    (t1 : LocalCanonicalDecomp r1 dir base) (t2 : LocalCanonicalDecomp r2 dir base) :
    t1.val.cuts = t2.val.cuts ↔
      ∃ tail, Walk r1 0 base.items [] 0 tail ∧ Walk r2 0 base.items [] 0 tail := by
  have hr1 := run_single_layer_iff hstop1 (run_of_localCanonical t1.val t1.property.2)
  have hr2 := run_single_layer_iff hstop2 (run_of_localCanonical t2.val t2.property.2)
  constructor
  · intro heq
    rcases hr1 with ⟨h1, he1⟩ | ⟨j1, js1, h1, hw1⟩
    · rcases hr2 with ⟨_, he2⟩ | ⟨j2, js2, h2, _⟩
      · exact ⟨[], .stop he1, .stop he2⟩
      · rw [h1, h2] at heq; contradiction
    · rcases hr2 with ⟨h2, _⟩ | ⟨j2, js2, h2, hw2⟩
      · rw [h1, h2] at heq; contradiction
      · rw [h1, h2] at heq
        simp only [List.cons.injEq, true_and, and_true] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨j1 :: js1, hw1, hw2⟩
  · rintro ⟨tail, hw1, hw2⟩
    rcases hr1 with ⟨h1, he1⟩ | ⟨j1, js1, h1, hw1'⟩
    · have hnil : tail = [] := walk_unique r1 0 base.items hw1 (.stop he1)
      subst hnil
      rcases hr2 with ⟨h2, _⟩ | ⟨j2, js2, _, hw2'⟩
      · rw [h1, h2]
      · have := walk_unique r2 0 base.items hw2 hw2'; contradiction
    · have hcons : tail = j1 :: js1 := walk_unique r1 0 base.items hw1 hw1'
      subst hcons
      rcases hr2 with ⟨_, he2⟩ | ⟨j2, js2, h2, hw2'⟩
      · have := walk_unique r2 0 base.items hw2 (.stop he2); contradiction
      · have heq := walk_unique r2 0 base.items hw2 hw2'
        rw [h1, h2, heq]

/-- `a0TailAux xs i`：A0 从 `i` 出发每次步进 3 直到首个不成核位置所得的尾部切点列。 -/
def a0TailAux (xs : List (Seg P)) (i : Nat) : List Nat :=
  if h : (Center.window? xs i (i + 3)).isSome = true then
    have : xs.length - (i + 3) < xs.length - i := by
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
      have := (window?_le_len hz).2; omega
    (i + 3) :: a0TailAux xs (i + 3)
  else []
termination_by xs.length - i

/-- `a0StopAux xs i`：A0 从 `i` 出发沿 3 步链推进后的终止位置。 -/
def a0StopAux (xs : List (Seg P)) (i : Nat) : Nat :=
  if h : (Center.window? xs i (i + 3)).isSome = true then
    have : xs.length - (i + 3) < xs.length - i := by
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
      have := (window?_le_len hz).2; omega
    a0StopAux xs (i + 3)
  else i
termination_by xs.length - i

/-- A0 从起点 0 出发推进后的终止位置（必为 3 的倍数，且该位置本身不成核）。 -/
def a0Stop (xs : List (Seg P)) : Nat := a0StopAux xs 0

/-- 辅助：`a0StopAux xs i` 处本身不成核。 -/
theorem a0StopAux_not_seed (xs : List (Seg P)) (i : Nat) :
    (Center.window? xs (a0StopAux xs i) (a0StopAux xs i + 3)).isSome = false := by
  unfold a0StopAux
  split
  · rename_i h
    have : xs.length - (i + 3) < xs.length - i := by
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
      have := (window?_le_len hz).2; omega
    exact a0StopAux_not_seed xs (i + 3)
  · rename_i h; exact Bool.eq_false_iff.mpr h
termination_by xs.length - i

/-- 辅助：A0（`d = 0`）从任意 `(p, i)` 出发的唯一 `Walk` 正是 `a0TailAux xs i`。 -/
theorem ruleA0_walk_eq (sub : BlockRule.{u}) (xs : List (Seg P)) (p : List Nat) (i : Nat) :
    Walk (ruleA0 0 sub) 0 xs p i (a0TailAux xs i) := by
  unfold a0TailAux
  split
  · rename_i hw
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
    have hlen := (window?_le_len hz).2
    have hr : (ruleA0 0 sub).rank 0 xs p i (i + 3) = some 0 := by
      simp [ruleA0, sameLevelRule, hz]
    have huniq : ∀ j', ((ruleA0 0 sub).rank 0 xs p i j').isSome = true → j' = i + 3 := by
      intro j' h'
      simp only [ruleA0, sameLevelRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true,
        Bool.true_and] at h'
      split at h'
      · rename_i c; exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp c).1
      · simp at h'
    have hpref : (ruleA0 0 sub).preferred 0 xs p i (i + 3) = true :=
      preferred_of_unique_end (ruleA0 0 sub) 0 xs p (by omega) hlen hr huniq
    have hwin : winners (ruleA0 0 sub) 0 xs p i = [i + 3] := by
      have hm : (i + 3, 0) ∈ (ruleA0 0 sub).ends 0 xs p i :=
        ranked_mem (ruleA0 0 sub) (by omega) hlen hr
      have hne : (ruleA0 0 sub).ends 0 xs p i ≠ [] := fun h => by rw [h] at hm; simp at hm
      have hlen1 := sameLevel_zero_det sub 0 xs p i hne
      have hmemw : i + 3 ∈ winners (ruleA0 0 sub) 0 xs p i :=
        List.mem_map.mpr ⟨(i + 3, 0), List.mem_filter.mpr ⟨hm, hpref⟩, rfl⟩
      obtain ⟨w0, hw0⟩ := List.length_eq_one_iff.mp
        (show (winners (ruleA0 0 sub) 0 xs p i).length = 1 by simpa [winners] using hlen1)
      rw [hw0] at hmemw ⊢
      simp at hmemw
      subst hmemw; rfl
    have : xs.length - (i + 3) < xs.length - i := by omega
    exact .step hwin (ruleA0_walk_eq sub xs (i :: p) (i + 3))
  · rename_i hnot
    apply Walk.stop
    unfold BlockRule.ends
    apply List.filterMap_eq_nil_iff.mpr
    intro j _
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte, Option.map_eq_none_iff]
      simp only [ruleA0, sameLevelRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true, Bool.true_and]
      by_cases hj3 : j = i + 3
      · subst hj3
        have hnf : (Center.window? xs i (i + 3)).isSome = false := Bool.eq_false_iff.mpr hnot
        simp [hnf]
      · have hne : (j == i + 3) = false := beq_false_of_ne hj3
        simp [hne]
    · simp [hij]
termination_by xs.length - i

/-- 通用辅助：若规则 `r` 在起点 `i` 处对所有 `j` 仅于 `j0` 获评 `some sc`（且 `i < j0 ≤ xs.length`），则 `winners = [j0]`。 -/
theorem winners_eq_singleton_of_unique_rank (r : BlockRule.{u}) (hd : DeterministicRule r)
    (k : Nat) (xs : List (Seg P)) (p : List Nat) {i j0 sc : Nat}
    (hij : i < j0) (hjb : j0 ≤ xs.length) (hr : r.rank k xs p i j0 = some sc)
    (hmax : ∀ j' sc', r.rank k xs p i j' = some sc' → sc' ≤ sc) :
    winners r k xs p i = [j0] := by
  have hm : (j0, sc) ∈ r.ends k xs p i := ranked_mem r hij hjb hr
  have hne : r.ends k xs p i ≠ [] := fun h => by rw [h] at hm; simp at hm
  have hlen1 := hd k xs p i hne
  have hpref := preferred_of_max_score r k xs p hij hjb hr hmax
  have hmemw : j0 ∈ winners r k xs p i :=
    List.mem_map.mpr ⟨(j0, sc), List.mem_filter.mpr ⟨hm, hpref⟩, rfl⟩
  obtain ⟨w0, hw0⟩ := List.length_eq_one_iff.mp
    (show (winners r k xs p i).length = 1 by simpa [winners] using hlen1)
  rw [hw0] at hmemw ⊢
  simp at hmemw
  subst hmemw; rfl

/-- 辅助：若 `r.rank k xs p i j = none` 对所有 `j` 成立，则 `r.ends k xs p i = []`。 -/
theorem ends_eq_nil_of_all_none (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P))
    (p : List Nat) (i : Nat) (h : ∀ j, r.rank k xs p i j = none) :
    r.ends k xs p i = [] := by
  unfold BlockRule.ends
  apply List.filterMap_eq_nil_iff.mpr
  intro j _
  split
  · simp [h j]
  · rfl

/-- 辅助：单层停止性质对 A0/B1/B2/B3/C1a/C1b/C1c 在 `d = 0` 上均成立。 -/
theorem stop1_A0 (sub : BlockRule.{u}) (ys : List (Seg P)) : (ruleA0 0 sub).ends 1 ys [] 0 = [] :=
  ends_eq_nil_of_all_none _ 1 ys [] 0 (fun j => by simp [ruleA0, sameLevelRule])

theorem stop1_B1 (sub : BlockRule.{u}) (ys : List (Seg P)) : (ruleB1 0 sub).ends 1 ys [] 0 = [] :=
  ends_eq_nil_of_all_none _ 1 ys [] 0 (fun j => by simp [ruleB1])

theorem stop1_B2 (sub : BlockRule.{u}) (ys : List (Seg P)) : (ruleB2 0 sub).ends 1 ys [] 0 = [] :=
  ends_eq_nil_of_all_none _ 1 ys [] 0 (fun j => by simp [ruleB2])

theorem stop1_B3 (sub : BlockRule.{u}) (ys : List (Seg P)) : (ruleB3 0 sub).ends 1 ys [] 0 = [] :=
  ends_eq_nil_of_all_none _ 1 ys [] 0 (fun j => by simp [ruleB3])

theorem stop1_C1a (sub : BlockRule.{u}) (ys : List (Seg P)) : (ruleC1a 0 sub).ends 1 ys [] 0 = [] :=
  ends_eq_nil_of_all_none _ 1 ys [] 0 (fun j => by simp [ruleC1a])

theorem stop1_C1b (sub : BlockRule.{u}) (ys : List (Seg P)) : (ruleC1b 0 sub).ends 1 ys [] 0 = [] :=
  ends_eq_nil_of_all_none _ 1 ys [] 0 (fun j => by simp [ruleC1b])

theorem stop1_C1c (sub : BlockRule.{u}) (ys : List (Seg P)) : (ruleC1c 0 sub).ends 1 ys [] 0 = [] :=
  ends_eq_nil_of_all_none _ 1 ys [] 0 (fun j => by simp [ruleC1c])

end SingleLayerFramework

section PositiveDepthReduction

variable {P : Type u} [LinearOrder P]

/-- **正深度通用前缀层一致定理**：若两条规则 `r1, r2` 在低于深度 `d` 的所有层上评分逐点相同，
则任意局部规范塔的前 `d` 层切点行逐行相等；若其中一座塔深不足 `d`，则整座塔切点完全相等。 -/
private theorem run_take_eq_of_lt_depth {r1 r2 : BlockRule.{u}} {dir : CoarseDirPolicy}
    {d : Nat}
    (hsame : ∀ k < d, ∀ (xs : List (Seg P)) (past : List Nat) (i j : Nat),
      r1.rank k xs past i j = r2.rank k xs past i j)
    {k : Nat} {s : Stage P} {a b : List (List Nat)}
    (ha : Run r1 dir k s a) (hb : Run r2 dir k s b) :
    a.take (d - k) = b.take (d - k) := by
  induction ha generalizing b with
  | @top k s he1 =>
    by_cases hkd : k < d
    · have hends := ends_congr_of_rank_eq r1 r2 k s.items [] 0 (hsame k hkd s.items [] 0)
      cases hb with
      | top => simp
      | next hs2 hdet2 _ =>
        exact False.elim (initial_nonempty r2 k hs2 hdet2 (hends.symm.trans he1))
    · have : d - k = 0 := by omega
      simp [this]
  | @next k s row1 tail1 lc1 up1 hasc1 hdet1 hrest1 ih =>
    by_cases hkd : k < d
    · have hrank : ∀ past i j, r1.rank k s.items past i j = r2.rank k s.items past i j :=
        fun past i j => hsame k hkd s.items past i j
      have hends : ∀ past i, r1.ends k s.items past i = r2.ends k s.items past i :=
        fun past i => ends_congr_of_rank_eq r1 r2 k s.items past i (hrank past i)
      have hpref : ∀ past i j, r1.preferred k s.items past i j = r2.preferred k s.items past i j :=
        fun past i j => preferred_congr_of_rank_eq r1 r2 k s.items past i j (hrank past i)
      have hdet1_r2 : DeterministicBlocks r2 k s.items lc1 = true := by
        unfold DeterministicBlocks at hdet1 ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hdet1 ⊢
        refine ⟨hdet1.1, fun q hq => ?_⟩
        have hq' := hdet1.2 q hq
        simpa only [hends, hpref] using hq'
      cases hb with
      | top he2 =>
        exact False.elim (initial_nonempty r2 k hasc1 hdet1_r2 he2)
      | @next _ _ row2 tail2 lc2 up2 hasc2 hdet2 hrest2 =>
        have hlc : lc1 = lc2 := unique_local_row r2 k s.items hdet1_r2 hdet2
        subst hlc
        have hrow : row1 = row2 :=
          (ascend_info s row1 lc1 up1 hasc1).2.trans (ascend_info s row2 lc1 up2 hasc2).2.symm
        subst hrow
        rw [hasc1] at hasc2
        simp only [Option.some.injEq, Prod.mk.injEq] at hasc2
        obtain ⟨_, hup⟩ := hasc2
        subst hup
        have hsub : d - k = (d - (k + 1)) + 1 := by omega
        rw [hsub, List.take_succ_cons, List.take_succ_cons, ih hrest2]
    · have : d - k = 0 := by omega
      simp [this]

theorem prefix_layers_eq_of_same_sub {r1 r2 : BlockRule.{u}} {dir : CoarseDirPolicy}
    {base : AltSeq P} (d : Nat)
    (hsame : ∀ k < d, ∀ (xs : List (Seg P)) (past : List Nat) (i j : Nat),
      r1.rank k xs past i j = r2.rank k xs past i j)
    (t1 : LocalCanonicalDecomp r1 dir base) (t2 : LocalCanonicalDecomp r2 dir base) :
    t1.val.cuts.take d = t2.val.cuts.take d := by
  simpa using run_take_eq_of_lt_depth hsame
    (run_of_localCanonical t1.val t1.property.2)
    (run_of_localCanonical t2.val t2.property.2)

end PositiveDepthReduction

section PairwiseAgreementTheorems

variable {P : Type u} [LinearOrder P]

/-! ### 1. A0 vs B1（充要条件 + 下界 `len ≤ 3`） -/

private theorem ruleB1_walk_eq_a0Tail_iff (sub : BlockRule.{u}) (xs : List (Seg P))
    (p : List Nat) (i : Nat) :
    Walk (ruleB1 0 sub) 0 xs p i (a0TailAux xs i) ↔
      firstSeedFrom xs (a0StopAux xs i) = none := by
  unfold a0TailAux a0StopAux
  split
  · rename_i hw
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
    have hlen := (window?_le_len hz).2
    have hfs : firstSeedFrom xs i = some i := (firstSeedFrom_eq_some_self_iff xs i).mpr hw
    have hr : (ruleB1 0 sub).rank 0 xs p i (i + 3) = some 0 := by simp [ruleB1, hfs]
    have hwin : winners (ruleB1 0 sub) 0 xs p i = [i + 3] :=
      winners_eq_singleton_of_unique_rank (ruleB1 0 sub) (ruleB1_zero_det sub) 0 xs p
        (by omega) hlen hr (fun j' sc' hr' => by
          simp only [ruleB1, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true, hfs] at hr'
          split at hr'
          · simp at hr'; omega
          · contradiction)
    have : xs.length - (i + 3) < xs.length - i := by omega
    have ih := ruleB1_walk_eq_a0Tail_iff sub xs (i :: p) (i + 3)
    constructor
    · intro w
      cases w with
      | step hw' wtail =>
        rw [hwin] at hw'
        simp at hw'
        exact ih.mp wtail
    · intro hnone
      exact .step hwin (ih.mpr hnone)
  · rename_i hnot
    constructor
    · intro w
      cases w with
      | stop hends =>
        cases hf : firstSeedFrom xs i with
        | none => rfl
        | some s =>
          exfalso
          have hi := firstSeedFrom_info hf
          obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
          have hlen := (window?_le_len hz).2
          have hr : (ruleB1 0 sub).rank 0 xs p i (s + 3) = some 0 := by simp [ruleB1, hf]
          have hm : (s + 3, 0) ∈ (ruleB1 0 sub).ends 0 xs p i :=
            ranked_mem (ruleB1 0 sub) (by omega) hlen hr
          rw [hends] at hm; simp at hm
    · intro hnone
      apply Walk.stop
      exact ends_eq_nil_of_all_none _ 0 xs p i (fun j => by simp [ruleB1, hnone])
termination_by xs.length - i

/-- **A0 与 B1 一致域充要定理**：在目标深度 0 下，A0 与 B1 的规范塔切点表相等，
当且仅当在 A0 的终止位置 `a0Stop base.items` 之后不存在任何成核窗口（`firstSeedFrom = none`）。 -/
theorem a0_eq_b1_zero_iff (sub : BlockRule.{u}) {dir : CoarseDirPolicy} {base : AltSeq P}
    (tA : LocalCanonicalDecomp (ruleA0 0 sub) dir base)
    (tB : LocalCanonicalDecomp (ruleB1 0 sub) dir base) :
    tA.val.cuts = tB.val.cuts ↔ firstSeedFrom base.items (a0Stop base.items) = none := by
  rw [cuts_eq_iff_walk_eq (stop1_A0 sub) (stop1_B1 sub) tA tB]
  constructor
  · rintro ⟨tail, hwA, hwB⟩
    have heq := walk_unique (ruleA0 0 sub) 0 base.items hwA (ruleA0_walk_eq sub base.items [] 0)
    subst heq
    exact (ruleB1_walk_eq_a0Tail_iff sub base.items [] 0).mp hwB
  · intro hnone
    exact ⟨a0TailAux base.items 0, ruleA0_walk_eq sub base.items [] 0,
      (ruleB1_walk_eq_a0Tail_iff sub base.items [] 0).mpr hnone⟩

/-- **A0 与 B1 分歧长度下界定理**：对长度不超过 3 的任意 `AltSeq P`，A0 与 B1 规范塔切点恒相等。 -/
theorem a0_eq_b1_zero_of_len_le_3 (sub : BlockRule.{u}) {dir : CoarseDirPolicy} {base : AltSeq P}
    (hle : base.items.length ≤ 3)
    (tA : LocalCanonicalDecomp (ruleA0 0 sub) dir base)
    (tB : LocalCanonicalDecomp (ruleB1 0 sub) dir base) :
    tA.val.cuts = tB.val.cuts := by
  rw [a0_eq_b1_zero_iff sub tA tB]
  apply (firstSeedFrom_eq_none_iff base.items (a0Stop base.items)).mpr
  intro m hm
  by_cases hm0 : m = 0
  · subst hm0
    have hs0 : a0StopAux base.items 0 = 0 := by
      unfold a0Stop at hm; omega
    have hnot := a0StopAux_not_seed base.items 0
    rw [hs0] at hnot
    exact hnot
  · cases hw : Center.window? base.items m (m + 3) with
    | none => rfl
    | some z =>
      have := (window?_le_len hw).2
      omega

/-! ### 2. B1 vs B2（规范塔全称一致 + `ValidDecomp` 下界 `len ≤ 3`） -/

private theorem ruleB1_winners_eq_ruleB2 (sub : BlockRule.{u}) (xs : List (Seg P))
    (p : List Nat) (i : Nat) :
    ((ruleB1 0 sub).ends 0 xs p i = [] ↔ (ruleB2 0 sub).ends 0 xs p i = []) ∧
    ∀ j, winners (ruleB1 0 sub) 0 xs p i = [j] ↔ winners (ruleB2 0 sub) 0 xs p i = [j] := by
  cases hf : firstSeedFrom xs i with
  | none =>
    have he1 : (ruleB1 0 sub).ends 0 xs p i = [] :=
      ends_eq_nil_of_all_none _ 0 xs p i (fun j => by simp [ruleB1, hf])
    have he2 : (ruleB2 0 sub).ends 0 xs p i = [] :=
      ends_eq_nil_of_all_none _ 0 xs p i (fun j => by
        simp only [ruleB2, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true]
        split <;> simp [hf])
    refine ⟨by simp [he1, he2], fun j => by simp [winners, he1, he2]⟩
  | some s =>
    have hi := firstSeedFrom_info hf
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
    have hlen := (window?_le_len hz).2
    have hr1 : (ruleB1 0 sub).rank 0 xs p i (s + 3) = some 0 := by simp [ruleB1, hf]
    have hr2 : (ruleB2 0 sub).rank 0 xs p i (s + 3) = some 1 := by
      simp [ruleB2, show i + 3 ≤ s + 3 by omega, hlen, hz, hf]
    have hw1 : winners (ruleB1 0 sub) 0 xs p i = [s + 3] :=
      winners_eq_singleton_of_unique_rank (ruleB1 0 sub) (ruleB1_zero_det sub) 0 xs p
        (by omega) hlen hr1 (fun j' sc' hr' => by
          simp only [ruleB1, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true, hf] at hr'
          split at hr'
          · simp at hr'; omega
          · contradiction)
    have hw2 : winners (ruleB2 0 sub) 0 xs p i = [s + 3] :=
      winners_eq_singleton_of_unique_rank (ruleB2 0 sub) (ruleB2_zero_det sub) 0 xs p
        (by omega) hlen hr2 (fun j' sc' hr' => by
          simp only [ruleB2, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true] at hr'
          split at hr'
          · simp only [hf] at hr'
            split at hr' <;> (simp at hr'; omega)
          · contradiction)
    have hne1 : (ruleB1 0 sub).ends 0 xs p i ≠ [] := by
      have hm := ranked_mem (ruleB1 0 sub) (by omega) hlen hr1
      intro h; rw [h] at hm; simp at hm
    have hne2 : (ruleB2 0 sub).ends 0 xs p i ≠ [] := by
      have hm := ranked_mem (ruleB2 0 sub) (by omega) hlen hr2
      intro h; rw [h] at hm; simp at hm
    exact ⟨by simp [hne1, hne2], fun j => by rw [hw1, hw2]⟩

private theorem walk_b1_iff_b2 (sub : BlockRule.{u}) (xs : List (Seg P))
    (p : List Nat) (i : Nat) (tail : List Nat) :
    Walk (ruleB1 0 sub) 0 xs p i tail ↔ Walk (ruleB2 0 sub) 0 xs p i tail := by
  induction tail generalizing p i with
  | nil =>
    constructor
    · intro w; cases w with | stop h => exact .stop ((ruleB1_winners_eq_ruleB2 sub xs p i).1.mp h)
    · intro w; cases w with | stop h => exact .stop ((ruleB1_winners_eq_ruleB2 sub xs p i).1.mpr h)
  | cons j js ih =>
    constructor
    · intro w
      cases w with
      | step hw wt =>
        exact .step ((ruleB1_winners_eq_ruleB2 sub xs p i).2 j |>.mp hw) ((ih (i :: p) j).mp wt)
    · intro w
      cases w with
      | step hw wt =>
        exact .step ((ruleB1_winners_eq_ruleB2 sub xs p i).2 j |>.mpr hw) ((ih (i :: p) j).mpr wt)

/-- **B1 与 B2 规范塔全称一致定理**：在任意 `AltSeq P` 上，B1 与 B2（`d = 0`）的规范塔切点恒相等。 -/
theorem b1_eq_b2_zero_all (sub : BlockRule.{u}) {dir : CoarseDirPolicy} {base : AltSeq P}
    (t1 : LocalCanonicalDecomp (ruleB1 0 sub) dir base)
    (t2 : LocalCanonicalDecomp (ruleB2 0 sub) dir base) :
    t1.val.cuts = t2.val.cuts := by
  rw [cuts_eq_iff_walk_eq (stop1_B1 sub) (stop1_B2 sub) t1 t2]
  obtain ⟨tail, hw⟩ := walk_exists (ruleB1 0 sub) 0 base.items (ruleB1_zero_det sub) [] 0
  exact ⟨tail, hw, (walk_b1_iff_b2 sub base.items [] 0 tail).mp hw⟩

/-- **B1 与 B2 在 `ValidDecomp` 层面分歧的长度下界**：长度不超过 3 时两者在第 0 层合法块完全一致。 -/
theorem b1_eq_b2_valid_of_len_le_3 (sub : BlockRule.{u}) (xs : List (Seg P))
    (hle : xs.length ≤ 3) (past : List Nat) (i j : Nat) :
    ((ruleB1 0 sub).rank 0 xs past i j).isSome = ((ruleB2 0 sub).rank 0 xs past i j).isSome := by
  simp only [ruleB1, ruleB2, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true]
  cases hf : firstSeedFrom xs i with
  | none =>
    simp only [Option.isSome_none]
    split <;> simp
  | some s =>
    have hi := firstSeedFrom_info hf
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
    have hlen := (window?_le_len hz).2
    have hi0 : i = 0 := by omega
    have hs0 : s = 0 := by omega
    have hx3 : xs.length = 3 := by omega
    subst hi0 hs0
    by_cases hj3 : j = 3
    · subst hj3; simp [hz, hx3]
    · have hne : (j == 3) = false := beq_false_of_ne hj3
      have hbad : (decide (3 ≤ j) && decide (j ≤ xs.length)) = false := by
        cases h1 : decide (3 ≤ j) <;> cases h2 : decide (j ≤ xs.length) <;> simp_all; omega
      simp [hne, hbad]

/-! ### 3. B1 vs B3（`Zigzag` 全称一致 + 一般 `AltSeq` 下界 `len ≤ 4`） -/

private theorem ruleB1_eq_ruleB3_of_firstSeed_le_succ (sub : BlockRule.{u}) (xs : List (Seg P))
    (hbound : ∀ i s, firstSeedFrom xs i = some s → s = i ∨ s = i + 1)
    (past : List Nat) (i j : Nat) :
    (ruleB1 0 sub).rank 0 xs past i j = (ruleB3 0 sub).rank 0 xs past i j := by
  simp only [ruleB1, ruleB3, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true]
  cases hf : firstSeedFrom xs i with
  | none =>
    have h0 := (firstSeedFrom_eq_none_iff xs i).mp hf i (le_refl i)
    have h1 := (firstSeedFrom_eq_none_iff xs i).mp hf (i + 1) (by omega)
    simp [h0, h1]
  | some s =>
    have hi := firstSeedFrom_info hf
    rcases hbound i s hf with rfl | rfl
    · simp [hi.2.1]
    · have h0 := hi.2.2 i (le_refl i) (by omega)
      simp [h0, hi.2.1]

/-- **B1 与 B3 共端折线全称一致定理**：在任意共端折线 `Zigzag P` 上，B1 与 B3（`d = 0`）规范塔切点恒相等。 -/
theorem b1_eq_b3_zero_zigzag (sub : BlockRule.{u}) {dir : CoarseDirPolicy} (z : Zigzag P)
    (t1 : LocalCanonicalDecomp (ruleB1 0 sub) dir z.val)
    (t3 : LocalCanonicalDecomp (ruleB3 0 sub) dir z.val) :
    t1.val.cuts = t3.val.cuts := by
  have hrank : ∀ past i j,
      (ruleB1 0 sub).rank 0 z.val.items past i j = (ruleB3 0 sub).rank 0 z.val.items past i j :=
    ruleB1_eq_ruleB3_of_firstSeed_le_succ sub z.val.items (fun _ _ h => zigzag_firstSeedFrom_le_succ z h)
  rw [cuts_eq_iff_walk_eq (stop1_B1 sub) (stop1_B3 sub) t1 t3]
  obtain ⟨tail, hw⟩ := walk_exists (ruleB1 0 sub) 0 z.val.items (ruleB1_zero_det sub) [] 0
  have hconv : ∀ p i t, Walk (ruleB1 0 sub) 0 z.val.items p i t → Walk (ruleB3 0 sub) 0 z.val.items p i t := by
    intro p i t w
    induction w with
    | @stop p i he =>
      exact .stop ((ends_congr_of_rank_eq _ _ 0 z.val.items p i (hrank p i)).symm.trans he)
    | @step p i j js hwin _ ih =>
      have he := ends_congr_of_rank_eq (ruleB1 0 sub) (ruleB3 0 sub) 0 z.val.items p i (hrank p i)
      have hp : ∀ q, (ruleB1 0 sub).preferred 0 z.val.items p i q =
          (ruleB3 0 sub).preferred 0 z.val.items p i q :=
        fun q => preferred_congr_of_rank_eq _ _ 0 z.val.items p i q (hrank p i)
      exact .step (by simpa [winners, he, hp] using hwin) ih
  exact ⟨tail, hw, hconv [] 0 tail hw⟩

/-- **B1 与 B3 一般 `AltSeq` 分歧长度下界**：长度不超过 4 时，B1 与 B3（`d = 0`）规范塔切点恒相等。 -/
theorem b1_eq_b3_zero_of_len_le_4 (sub : BlockRule.{u}) {dir : CoarseDirPolicy} {base : AltSeq P}
    (hle : base.items.length ≤ 4)
    (t1 : LocalCanonicalDecomp (ruleB1 0 sub) dir base)
    (t3 : LocalCanonicalDecomp (ruleB3 0 sub) dir base) :
    t1.val.cuts = t3.val.cuts := by
  have hbound : ∀ i s, firstSeedFrom base.items i = some s → s = i ∨ s = i + 1 := by
    intro i s hf
    have hi := firstSeedFrom_info hf
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
    have hlen := (window?_le_len hz).2
    omega
  have hrank := ruleB1_eq_ruleB3_of_firstSeed_le_succ sub base.items hbound
  rw [cuts_eq_iff_walk_eq (stop1_B1 sub) (stop1_B3 sub) t1 t3]
  obtain ⟨tail, hw⟩ := walk_exists (ruleB1 0 sub) 0 base.items (ruleB1_zero_det sub) [] 0
  have hconv : ∀ p i t, Walk (ruleB1 0 sub) 0 base.items p i t → Walk (ruleB3 0 sub) 0 base.items p i t := by
    intro p i t w
    induction w with
    | @stop p i he =>
      exact .stop ((ends_congr_of_rank_eq _ _ 0 base.items p i (hrank p i)).symm.trans he)
    | @step p i j js hwin _ ih =>
      have he := ends_congr_of_rank_eq (ruleB1 0 sub) (ruleB3 0 sub) 0 base.items p i (hrank p i)
      have hp : ∀ q, (ruleB1 0 sub).preferred 0 base.items p i q =
          (ruleB3 0 sub).preferred 0 base.items p i q :=
        fun q => preferred_congr_of_rank_eq _ _ 0 base.items p i q (hrank p i)
      exact .step (by simpa [winners, he, hp] using hwin) ih
  exact ⟨tail, hw, hconv [] 0 tail hw⟩

/-! ### 4. A0 vs C1a 与 B1 vs C1a（充要条件 `len < a0Stop + 3` + 下界 `len ≤ 2`） -/

private theorem ruleC1a_walk_eq_a0Tail_iff (sub : BlockRule.{u}) (xs : List (Seg P))
    (p : List Nat) (i : Nat) :
    Walk (ruleC1a 0 sub) 0 xs p i (a0TailAux xs i) ↔ xs.length < a0StopAux xs i + 3 := by
  unfold a0TailAux a0StopAux
  split
  · rename_i hw
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
    have hlen := (window?_le_len hz).2
    have hr : (ruleC1a 0 sub).rank 0 xs p i (i + 3) = some 0 := by simp [ruleC1a, hw]
    have hwin : winners (ruleC1a 0 sub) 0 xs p i = [i + 3] :=
      winners_eq_singleton_of_unique_rank (ruleC1a 0 sub) (ruleC1a_zero_det sub) 0 xs p
        (by omega) hlen hr (fun j' sc' hr' => by
          simp only [ruleC1a, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true, hw] at hr'
          split at hr'
          · simp at hr'; omega
          · contradiction)
    have : xs.length - (i + 3) < xs.length - i := by omega
    have ih := ruleC1a_walk_eq_a0Tail_iff sub xs (i :: p) (i + 3)
    constructor
    · intro w
      cases w with
      | step hw' wtail =>
        rw [hwin] at hw'; simp at hw'
        exact ih.mp wtail
    · intro hlt
      exact .step hwin (ih.mpr hlt)
  · rename_i hnot
    have hnf : (Center.window? xs i (i + 3)).isSome = false := Bool.eq_false_iff.mpr hnot
    constructor
    · intro w
      cases w with
      | stop hends =>
        by_contra hge
        have h3 : i + 3 ≤ xs.length := by omega
        have hr : (ruleC1a 0 sub).rank 0 xs p i (i + 1) = some 0 := by simp [ruleC1a, hnf, h3]
        have hm : (i + 1, 0) ∈ (ruleC1a 0 sub).ends 0 xs p i :=
          ranked_mem (ruleC1a 0 sub) (by omega) (by omega) hr
        rw [hends] at hm; simp at hm
    · intro hlt
      apply Walk.stop
      have hnot3 : ¬ (i + 3 ≤ xs.length) := by omega
      exact ends_eq_nil_of_all_none _ 0 xs p i (fun j => by simp [ruleC1a, hnf, hnot3])
termination_by xs.length - i

/-- **A0 与 C1a 一致域充要定理**：在 `d = 0` 下，A0 与 C1a 规范塔切点相等当且仅当
`base.items.length < a0Stop base.items + 3`（每步均成核且末余段长度小于 3）。 -/
theorem a0_eq_c1a_zero_iff (sub : BlockRule.{u}) {dir : CoarseDirPolicy} {base : AltSeq P}
    (tA : LocalCanonicalDecomp (ruleA0 0 sub) dir base)
    (tC : LocalCanonicalDecomp (ruleC1a 0 sub) dir base) :
    tA.val.cuts = tC.val.cuts ↔ base.items.length < a0Stop base.items + 3 := by
  rw [cuts_eq_iff_walk_eq (stop1_A0 sub) (stop1_C1a sub) tA tC]
  constructor
  · rintro ⟨tail, hwA, hwC⟩
    have heq := walk_unique (ruleA0 0 sub) 0 base.items hwA (ruleA0_walk_eq sub base.items [] 0)
    subst heq
    exact (ruleC1a_walk_eq_a0Tail_iff sub base.items [] 0).mp hwC
  · intro hlt
    exact ⟨a0TailAux base.items 0, ruleA0_walk_eq sub base.items [] 0,
      (ruleC1a_walk_eq_a0Tail_iff sub base.items [] 0).mpr hlt⟩

/-- **A0 与 C1a 分歧长度下界**：长度不超过 2 时两者均为空塔。 -/
theorem a0_eq_c1a_zero_of_len_le_2 (sub : BlockRule.{u}) {dir : CoarseDirPolicy} {base : AltSeq P}
    (hle : base.items.length ≤ 2)
    (tA : LocalCanonicalDecomp (ruleA0 0 sub) dir base)
    (tC : LocalCanonicalDecomp (ruleC1a 0 sub) dir base) :
    tA.val.cuts = tC.val.cuts := by
  rw [a0_eq_c1a_zero_iff sub tA tC]; omega

/-! ### 5. A0 vs C1b 与 B1 vs C1b（充要条件 `firstSeedFrom xs (a0Stop xs) = none` + 下界 `len ≤ 3`） -/

private theorem ruleC1b_walk_eq_a0Tail_iff (sub : BlockRule.{u}) (xs : List (Seg P))
    (p : List Nat) (i : Nat) :
    Walk (ruleC1b 0 sub) 0 xs p i (a0TailAux xs i) ↔
      firstSeedFrom xs (a0StopAux xs i) = none := by
  unfold a0TailAux a0StopAux
  split
  · rename_i hw
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
    have hlen := (window?_le_len hz).2
    have hfs : firstSeedFrom xs i = some i := (firstSeedFrom_eq_some_self_iff xs i).mpr hw
    have hr : (ruleC1b 0 sub).rank 0 xs p i (i + 3) = some 0 := by simp [ruleC1b, hfs]
    have hwin : winners (ruleC1b 0 sub) 0 xs p i = [i + 3] :=
      winners_eq_singleton_of_unique_rank (ruleC1b 0 sub) (ruleC1b_zero_det sub) 0 xs p
        (by omega) hlen hr (fun j' sc' hr' => by
          simp only [ruleC1b, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true, hfs] at hr'
          split at hr'
          · simp at hr'; omega
          · contradiction)
    have : xs.length - (i + 3) < xs.length - i := by omega
    have ih := ruleC1b_walk_eq_a0Tail_iff sub xs (i :: p) (i + 3)
    constructor
    · intro w
      cases w with
      | step hw' wtail =>
        rw [hwin] at hw'; simp at hw'
        exact ih.mp wtail
    · intro hnone
      exact .step hwin (ih.mpr hnone)
  · rename_i hnot
    constructor
    · intro w
      cases w with
      | stop hends =>
        cases hf : firstSeedFrom xs i with
        | none => rfl
        | some s =>
          exfalso
          have hi := firstSeedFrom_info hf
          obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
          have hlen := (window?_le_len hz).2
          have hne : s ≠ i := by
            intro heq; subst heq; exact hnot hi.2.1
          have hr : (ruleC1b 0 sub).rank 0 xs p i s = some 0 := by simp [ruleC1b, hf, hne]
          have hm : (s, 0) ∈ (ruleC1b 0 sub).ends 0 xs p i :=
            ranked_mem (ruleC1b 0 sub) (by omega) (by omega) hr
          rw [hends] at hm; simp at hm
    · intro hnone
      apply Walk.stop
      exact ends_eq_nil_of_all_none _ 0 xs p i (fun j => by simp [ruleC1b, hnone])
termination_by xs.length - i

/-- **A0 与 C1b 一致域充要定理**。 -/
theorem a0_eq_c1b_zero_iff (sub : BlockRule.{u}) {dir : CoarseDirPolicy} {base : AltSeq P}
    (tA : LocalCanonicalDecomp (ruleA0 0 sub) dir base)
    (tC : LocalCanonicalDecomp (ruleC1b 0 sub) dir base) :
    tA.val.cuts = tC.val.cuts ↔ firstSeedFrom base.items (a0Stop base.items) = none := by
  rw [cuts_eq_iff_walk_eq (stop1_A0 sub) (stop1_C1b sub) tA tC]
  constructor
  · rintro ⟨tail, hwA, hwC⟩
    have heq := walk_unique (ruleA0 0 sub) 0 base.items hwA (ruleA0_walk_eq sub base.items [] 0)
    subst heq
    exact (ruleC1b_walk_eq_a0Tail_iff sub base.items [] 0).mp hwC
  · intro hnone
    exact ⟨a0TailAux base.items 0, ruleA0_walk_eq sub base.items [] 0,
      (ruleC1b_walk_eq_a0Tail_iff sub base.items [] 0).mpr hnone⟩

/-- **A0 与 C1b 分歧长度下界**：长度不超过 3 时两者规范塔切点恒相等。 -/
theorem a0_eq_c1b_zero_of_len_le_3 (sub : BlockRule.{u}) {dir : CoarseDirPolicy} {base : AltSeq P}
    (hle : base.items.length ≤ 3)
    (tA : LocalCanonicalDecomp (ruleA0 0 sub) dir base)
    (tC : LocalCanonicalDecomp (ruleC1b 0 sub) dir base) :
    tA.val.cuts = tC.val.cuts := by
  have ⟨tB, _⟩ := ruleB1_zero_localCanonical_unique sub (dir := dir) (base := base)
  have hAB := a0_eq_b1_zero_of_len_le_3 sub hle tA tB
  have hnone := (a0_eq_b1_zero_iff sub tA tB).mp hAB
  exact (a0_eq_c1b_zero_iff sub tA tC).mpr hnone

/-- 辅助：只要某一步 `B1` 与 `C1b` 走出同一条 `Walk`，沿途不可能遇到真前导 `i < s`。 -/
private theorem b1_eq_c1b_walk_implies_a0 (sub : BlockRule.{u}) (xs : List (Seg P))
    (p : List Nat) (i : Nat) (tail : List Nat)
    (wB : Walk (ruleB1 0 sub) 0 xs p i tail) (wC : Walk (ruleC1b 0 sub) 0 xs p i tail) :
    tail = a0TailAux xs i ∧ firstSeedFrom xs (a0StopAux xs i) = none := by
  induction wB with
  | @stop p i heB =>
    have hnone : firstSeedFrom xs i = none := by
      cases hf : firstSeedFrom xs i with
      | none => rfl
      | some s =>
        exfalso
        have hi := firstSeedFrom_info hf
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
        have hlen := (window?_le_len hz).2
        have hr : (ruleB1 0 sub).rank 0 xs p i (s + 3) = some 0 := by simp [ruleB1, hf]
        have hm := ranked_mem (ruleB1 0 sub) (by omega) hlen hr
        rw [heB] at hm; simp at hm
    have hnot : (Center.window? xs i (i + 3)).isSome = false :=
      (firstSeedFrom_eq_none_iff xs i).mp hnone i (le_refl i)
    unfold a0TailAux a0StopAux
    simp [hnot, hnone]
  | @step p i j js hwinB _ ih =>
    cases wC with
    | step hwinC wtailC =>
      obtain ⟨scB, hmB⟩ := winner_mem (ruleB1 0 sub) 0 xs hwinB
      obtain ⟨_, _, hrB⟩ := mem_ends (ruleB1 0 sub) 0 xs hmB
      obtain ⟨scC, hmC⟩ := winner_mem (ruleC1b 0 sub) 0 xs hwinC
      obtain ⟨_, _, hrC⟩ := mem_ends (ruleC1b 0 sub) 0 xs hmC
      simp only [ruleB1, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true] at hrB
      simp only [ruleC1b, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true] at hrC
      cases hf : firstSeedFrom xs i with
      | none => simp [hf] at hrB
      | some s =>
        simp only [hf] at hrB hrC
        split at hrB
        · rename_i hjb
          have hj_s3 : j = s + 3 := beq_iff_eq.mp hjb
          by_cases hsi : s = i
          · subst hsi
            have hj3 : j = s + 3 := hj_s3
            subst hj3
            have hi := firstSeedFrom_info hf
            have ⟨htail, hstop⟩ := ih wtailC
            unfold a0TailAux a0StopAux
            simp [hi.2.1, htail, hstop]
          · have hne : (s == i) = false := beq_false_of_ne hsi
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at hrC
            split at hrC
            · rename_i hjc
              have hj_s : j = s := beq_iff_eq.mp hjc
              omega
            · contradiction
        · contradiction

/-- **B1 与 C1b 一致域充要定理**：在 `d = 0` 下，B1 与 C1b 规范塔切点相等，
当且仅当 `firstSeedFrom base.items (a0Stop base.items) = none`（即同时等于 A0，全程无真前导）。 -/
theorem b1_eq_c1b_zero_iff (sub : BlockRule.{u}) {dir : CoarseDirPolicy} {base : AltSeq P}
    (tB : LocalCanonicalDecomp (ruleB1 0 sub) dir base)
    (tC : LocalCanonicalDecomp (ruleC1b 0 sub) dir base) :
    tB.val.cuts = tC.val.cuts ↔ firstSeedFrom base.items (a0Stop base.items) = none := by
  rw [cuts_eq_iff_walk_eq (stop1_B1 sub) (stop1_C1b sub) tB tC]
  constructor
  · rintro ⟨tail, hwB, hwC⟩
    exact (b1_eq_c1b_walk_implies_a0 sub base.items [] 0 tail hwB hwC).2
  · intro hnone
    exact ⟨a0TailAux base.items 0,
      (ruleB1_walk_eq_a0Tail_iff sub base.items [] 0).mpr hnone,
      (ruleC1b_walk_eq_a0Tail_iff sub base.items [] 0).mpr hnone⟩

/-- **B1 与 C1b 分歧长度下界**：长度不超过 3 时两者规范塔切点恒相等。 -/
theorem b1_eq_c1b_zero_of_len_le_3 (sub : BlockRule.{u}) {dir : CoarseDirPolicy} {base : AltSeq P}
    (hle : base.items.length ≤ 3)
    (tB : LocalCanonicalDecomp (ruleB1 0 sub) dir base)
    (tC : LocalCanonicalDecomp (ruleC1b 0 sub) dir base) :
    tB.val.cuts = tC.val.cuts := by
  have ⟨tA, _⟩ := localCanonical_sameLevel_zero_unique sub (dir := dir) (base := base)
  exact (a0_eq_b1_zero_of_len_le_3 sub hle tA tB).symm.trans
    (a0_eq_c1b_zero_of_len_le_3 sub hle tA tC)

/-! ### 6. B1 vs C1a（充要条件 `len < a0Stop + 3` + 下界 `len ≤ 2`） -/

private theorem b1_eq_c1a_walk_implies_a0 (sub : BlockRule.{u}) (xs : List (Seg P))
    (p : List Nat) (i : Nat) (tail : List Nat)
    (wB : Walk (ruleB1 0 sub) 0 xs p i tail) (wC : Walk (ruleC1a 0 sub) 0 xs p i tail) :
    tail = a0TailAux xs i ∧ xs.length < a0StopAux xs i + 3 := by
  induction wB with
  | @stop p i heB =>
    cases wC with
    | stop heC =>
      have hnone : firstSeedFrom xs i = none := by
        cases hf : firstSeedFrom xs i with
        | none => rfl
        | some s =>
          exfalso
          have hi := firstSeedFrom_info hf
          obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
          have hlen := (window?_le_len hz).2
          have hr : (ruleB1 0 sub).rank 0 xs p i (s + 3) = some 0 := by simp [ruleB1, hf]
          have hm := ranked_mem (ruleB1 0 sub) (by omega) hlen hr
          rw [heB] at hm; simp at hm
      have hnot : (Center.window? xs i (i + 3)).isSome = false :=
        (firstSeedFrom_eq_none_iff xs i).mp hnone i (le_refl i)
      have hlt : xs.length < i + 3 := by
        by_contra hge
        have h3 : i + 3 ≤ xs.length := by omega
        have hr : (ruleC1a 0 sub).rank 0 xs p i (i + 1) = some 0 := by simp [ruleC1a, hnot, h3]
        have hm := ranked_mem (ruleC1a 0 sub) (by omega) (by omega) hr
        rw [heC] at hm; simp at hm
      unfold a0TailAux a0StopAux
      simp [hnot, hlt]
  | @step p i j js hwinB _ ih =>
    cases wC with
    | step hwinC wtailC =>
      obtain ⟨scB, hmB⟩ := winner_mem (ruleB1 0 sub) 0 xs hwinB
      obtain ⟨_, _, hrB⟩ := mem_ends (ruleB1 0 sub) 0 xs hmB
      obtain ⟨scC, hmC⟩ := winner_mem (ruleC1a 0 sub) 0 xs hwinC
      obtain ⟨_, _, hrC⟩ := mem_ends (ruleC1a 0 sub) 0 xs hmC
      simp only [ruleB1, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true] at hrB
      simp only [ruleC1a, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true] at hrC
      cases hf : firstSeedFrom xs i with
      | none => simp [hf] at hrB
      | some s =>
        have hi := firstSeedFrom_info hf
        simp only [hf] at hrB
        split at hrB
        · rename_i hjb
          have hj_s3 : j = s + 3 := beq_iff_eq.mp hjb
          by_cases hw : (Center.window? xs i (i + 3)).isSome = true
          · have hsi : s = i := by
              have hself := (firstSeedFrom_eq_some_self_iff xs i).mpr hw
              rw [hf] at hself; exact Option.some.inj hself
            subst hsi
            subst hj_s3
            have ⟨htail, hstop⟩ := ih wtailC
            unfold a0TailAux a0StopAux
            simp [hw, htail, hstop]
          · have hwf : (Center.window? xs i (i + 3)).isSome = false := Bool.eq_false_iff.mpr hw
            simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hrC
            split at hrC
            · split at hrC
              · rename_i hj1
                have := beq_iff_eq.mp hj1
                omega
              · contradiction
            · contradiction
        · contradiction

/-- **B1 与 C1a 一致域充要定理**：在 `d = 0` 下，B1 与 C1a 规范塔切点相等当且仅当
`base.items.length < a0Stop base.items + 3`（同时等于 A0）。 -/
theorem b1_eq_c1a_zero_iff (sub : BlockRule.{u}) {dir : CoarseDirPolicy} {base : AltSeq P}
    (tB : LocalCanonicalDecomp (ruleB1 0 sub) dir base)
    (tC : LocalCanonicalDecomp (ruleC1a 0 sub) dir base) :
    tB.val.cuts = tC.val.cuts ↔ base.items.length < a0Stop base.items + 3 := by
  rw [cuts_eq_iff_walk_eq (stop1_B1 sub) (stop1_C1a sub) tB tC]
  constructor
  · rintro ⟨tail, hwB, hwC⟩
    exact (b1_eq_c1a_walk_implies_a0 sub base.items [] 0 tail hwB hwC).2
  · intro hlt
    have hnone : firstSeedFrom base.items (a0Stop base.items) = none := by
      apply (firstSeedFrom_eq_none_iff base.items (a0Stop base.items)).mpr
      intro m hm
      cases hw : Center.window? base.items m (m + 3) with
      | none => rfl
      | some z =>
        have := (window?_le_len hw).2; omega
    exact ⟨a0TailAux base.items 0,
      (ruleB1_walk_eq_a0Tail_iff sub base.items [] 0).mpr hnone,
      (ruleC1a_walk_eq_a0Tail_iff sub base.items [] 0).mpr hlt⟩

/-- **B1 与 C1a 分歧长度下界**：长度不超过 2 时两者规范塔切点恒相等。 -/
theorem b1_eq_c1a_zero_of_len_le_2 (sub : BlockRule.{u}) {dir : CoarseDirPolicy} {base : AltSeq P}
    (hle : base.items.length ≤ 2)
    (tB : LocalCanonicalDecomp (ruleB1 0 sub) dir base)
    (tC : LocalCanonicalDecomp (ruleC1a 0 sub) dir base) :
    tB.val.cuts = tC.val.cuts := by
  rw [b1_eq_c1a_zero_iff sub tB tC]; omega

/-! ### 7. C1a vs C1b 与 C1a vs C1c 的长度下界 -/

/-- **C1a 与 C1b 一致充分条件（在 A0-C1a 一致域上相等）与长度下界 `len ≤ 2`**。 -/
theorem c1a_eq_c1b_zero_of_a0_domain (sub : BlockRule.{u}) {dir : CoarseDirPolicy} {base : AltSeq P}
    (hlt : base.items.length < a0Stop base.items + 3)
    (tA1 : LocalCanonicalDecomp (ruleC1a 0 sub) dir base)
    (tB1 : LocalCanonicalDecomp (ruleC1b 0 sub) dir base) :
    tA1.val.cuts = tB1.val.cuts := by
  have ⟨tA0, _⟩ := localCanonical_sameLevel_zero_unique sub (dir := dir) (base := base)
  have h1 := (a0_eq_c1a_zero_iff sub tA0 tA1).mpr hlt
  have hnone : firstSeedFrom base.items (a0Stop base.items) = none := by
    apply (firstSeedFrom_eq_none_iff base.items (a0Stop base.items)).mpr
    intro m hm
    cases hw : Center.window? base.items m (m + 3) with
    | none => rfl
    | some z =>
      have := (window?_le_len hw).2; omega
  have h2 := (a0_eq_c1b_zero_iff sub tA0 tB1).mpr hnone
  exact h1.symm.trans h2

theorem c1a_eq_c1b_zero_of_len_le_2 (sub : BlockRule.{u}) {dir : CoarseDirPolicy} {base : AltSeq P}
    (hle : base.items.length ≤ 2)
    (tA1 : LocalCanonicalDecomp (ruleC1a 0 sub) dir base)
    (tB1 : LocalCanonicalDecomp (ruleC1b 0 sub) dir base) :
    tA1.val.cuts = tB1.val.cuts :=
  c1a_eq_c1b_zero_of_a0_domain sub (by omega) tA1 tB1

/-- **C1a 与 C1c 长度下界**：长度为 0 时两者皆为空塔。 -/
theorem c1a_eq_c1c_zero_of_len_0 (sub : BlockRule.{u}) {dir : CoarseDirPolicy} {base : AltSeq P}
    (h0 : base.items.length = 0)
    (t1 : LocalCanonicalDecomp (ruleC1a 0 sub) dir base)
    (t2 : LocalCanonicalDecomp (ruleC1c 0 sub) dir base) :
    t1.val.cuts = t2.val.cuts := by
  have he1 : t1.val.cuts = [] := by
    by_contra hne
    have h3 := (ruleC1a_zero_nonempty_iff sub t1).mp hne
    omega
  have he2 : t2.val.cuts = [] := by
    by_contra hne
    have h1 := (ruleC1c_zero_nonempty_iff sub t2).mp hne
    omega
  rw [he1, he2]

end PairwiseAgreementTheorems

section ShortestDivergenceWitnesses

private abbrev DR : BlockRule := carryNineRule CarryNineParams.default

/-- 4 段共端折线 `0, 2, 1, 2, 1`（`[0, 3)` 与 `[1, 4)` 均成核），用于 B1 vs B2 的 `ValidDecomp` 最短分歧（长度 4）。 -/
def altSeed4 : AltSeq Nat := ⟨segsOfPrices [0, 2, 1, 2, 1], by decide +kernel⟩

def zigSeed4 : Zigzag Nat := ⟨altSeed4, by decide +kernel⟩

def row04_seed4 : CutChain altSeed4.items.length :=
  ⟨[0, 4], by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 5 段跳空交替序列（`firstSeedFrom = some 2`，两段前导不成核），
用于 B1 vs B3 的一般 `AltSeq` 最短分歧（最小长度 5）与 C1a vs C1b 的有核跳空分歧（长度 5）。 -/
def altGap5 : AltSeq Nat :=
  ⟨segsOfSpecs [(.down, 0, 1), (.up, 2, 3), (.down, 4, 6), (.up, 4, 6), (.down, 4, 6)],
    by decide +kernel⟩

def row01_noSeed3 : CutChain altNoSeed3.items.length :=
  ⟨[0, 1], by decide +kernel, by decide +kernel, by decide +kernel⟩

def row05_gap5 : CutChain altGap5.items.length :=
  ⟨[0, 5], by decide +kernel, by decide +kernel, by decide +kernel⟩

def row0125_gap5 : CutChain altGap5.items.length :=
  ⟨[0, 1, 2, 5], by decide +kernel, by decide +kernel, by decide +kernel⟩

def row025_gap5 : CutChain altGap5.items.length :=
  ⟨[0, 2, 5], by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 全部最短分歧见证的统一内核验证定理：
1. A0 vs B1、A0 vs C1b、B1 vs C1b：最小长度 4（`b10323`，A0 = `[]`，B1 = `[[0, 4]]`，C1b = `[[0, 1, 4]]`）；
2. B1 vs B2（`ValidDecomp` 层面）：最小长度 4（`altSeed4`，`[0, 4]` 在 B2 合法、在 B1 非法）；
3. B1 vs B3（一般 `AltSeq`）：最小长度 5（`altGap5`，B1 = `[[0, 5]]`，B3 = `[]`）；
4. A0 vs C1a、B1 vs C1a、C1a vs C1b：最小长度 3（`altNoSeed3`，A0 = B1 = C1b = `[]`，C1a = `[[0, 1]]`）；
5. C1a vs C1b（有核双前导跳空）：长度 5（`altGap5`，C1a = `[[0, 1, 2, 5]]`，C1b = `[[0, 2, 5]]`）；
6. C1a vs C1c：最小长度 1（`altLen1`，C1a = `[]`，C1c = `[[0, 1]]`）。 -/
theorem shortest_divergence_witnesses_eval :
    let tB1_s4 := mkOneRowTower (ruleB1 0 DR) .firstSegment altSeed4 row04_seed4 (by decide +kernel) (by decide +kernel)
    let tB2_s4 := mkOneRowTower (ruleB2 0 DR) .firstSegment altSeed4 row04_seed4 (by decide +kernel) (by decide +kernel)
    let tB1_g5 := mkOneRowTower (ruleB1 0 DR) .firstSegment altGap5 row05_gap5 (by decide +kernel) (by decide +kernel)
    let tB3_g5 := emptyTower (ruleB3 0 DR) .firstSegment altGap5
    let tC1a_n3 := mkOneRowTower (ruleC1a 0 DR) .firstSegment altNoSeed3 row01_noSeed3 (by decide +kernel) (by decide +kernel)
    let tA0_n3 := emptyTower (ruleA0 0 DR) .firstSegment altNoSeed3
    let tB1_n3 := emptyTower (ruleB1 0 DR) .firstSegment altNoSeed3
    let tC1b_n3 := emptyTower (ruleC1b 0 DR) .firstSegment altNoSeed3
    let tC1a_g5 := mkOneRowTower (ruleC1a 0 DR) .firstSegment altGap5 row0125_gap5 (by decide +kernel) (by decide +kernel)
    let tC1b_g5 := mkOneRowTower (ruleC1b 0 DR) .firstSegment altGap5 row025_gap5 (by decide +kernel) (by decide +kernel)
    let tC1a_l1 := emptyTower (ruleC1a 0 DR) .firstSegment altLen1
    let tC1c_l1 := mkOneRowTower (ruleC1c 0 DR) .firstSegment altLen1 row01_len1 (by decide +kernel) (by decide +kernel)
    -- 1. 长度 4 的 b10323：A0 / B1 / C1b 三方两两分歧
    (b10323.val.items.length = 4 ∧
      towerA0_10323.cuts = [] ∧ towerB1_10323.cuts = [[0, 4]] ∧ towerC1b_10323.cuts = [[0, 1, 4]] ∧
      IsLocalCanonical towerA0_10323 = true ∧ IsLocalCanonical towerB1_10323 = true ∧
      IsLocalCanonical towerC1b_10323 = true) ∧
    -- 2. 长度 4 的 altSeed4：B1 与 B2 在 ValidDecomp 上分歧
    (altSeed4.items.length = 4 ∧ ValidDecomp tB1_s4 = false ∧ ValidDecomp tB2_s4 = true) ∧
    -- 3. 长度 5 的 altGap5：B1 与 B3 分歧
    (altGap5.items.length = 5 ∧ firstSeedFrom altGap5.items 0 = some 2 ∧
      ValidDecomp tB1_g5 = true ∧ IsLocalCanonical tB1_g5 = true ∧ tB1_g5.cuts = [[0, 5]] ∧
      ValidDecomp tB3_g5 = true ∧ IsLocalCanonical tB3_g5 = true ∧ tB3_g5.cuts = []) ∧
    -- 4. 长度 3 的 altNoSeed3：C1a 与 A0 / B1 / C1b 分歧
    (altNoSeed3.items.length = 3 ∧
      ValidDecomp tC1a_n3 = true ∧ IsLocalCanonical tC1a_n3 = true ∧ tC1a_n3.cuts = [[0, 1]] ∧
      IsLocalCanonical tA0_n3 = true ∧ IsLocalCanonical tB1_n3 = true ∧ IsLocalCanonical tC1b_n3 = true ∧
      tA0_n3.cuts = [] ∧ tB1_n3.cuts = [] ∧ tC1b_n3.cuts = []) ∧
    -- 5. 长度 5 的 altGap5：C1a 与 C1b 在有核跳空上分歧
    (ValidDecomp tC1a_g5 = true ∧ IsLocalCanonical tC1a_g5 = true ∧ tC1a_g5.cuts = [[0, 1, 2, 5]] ∧
      ValidDecomp tC1b_g5 = true ∧ IsLocalCanonical tC1b_g5 = true ∧ tC1b_g5.cuts = [[0, 2, 5]]) ∧
    -- 6. 长度 1 的 altLen1：C1a 与 C1c 分歧
    (altLen1.items.length = 1 ∧
      ValidDecomp tC1a_l1 = true ∧ IsLocalCanonical tC1a_l1 = true ∧ tC1a_l1.cuts = [] ∧
      ValidDecomp tC1c_l1 = true ∧ IsLocalCanonical tC1c_l1 = true ∧ tC1c_l1.cuts = [[0, 1]]) := by
  decide +kernel

end ShortestDivergenceWitnesses

end ChanExplore.Leading2487
