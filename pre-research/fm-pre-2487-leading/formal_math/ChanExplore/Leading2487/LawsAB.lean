import ChanExplore.Leading2487.LawsCore

/-!
# 票 #2487 结构性质证明（候选族 A 与候选族 B）

本模块覆盖候选 A0（主干现行 `sameLevelRule`）、A1（`ruleA1`）、B1（`ruleB1`）、
B2（`ruleB2`）、B3（`ruleB3`）、B4（`ruleB4`）的全部结构性质：
1. 规则级确定性 `DeterministicRule`；
2. 合法块至少三段 `MinThree`；
3. 五项接口律（`LawContracts`、`LawSeeded`、`LawOrderInvariant`、`LawMirrorInvariant`、`LawStable`）
   及组合主干 `InterfaceLaws`；
4. 新规范（顶层只查起点 0）下规范塔存在与切点唯一 `LocalCanonicalUnique`；
5. 非空性充要刻画（一般 `AltSeq` 与共端折线 `Zigzag`）以及每个候选的空塔见证与非空见证；
6. 附加性质：`ruleB1`（`d = 0`）满足单核延伸界 `CarryBoundedProp _ 3`。
-/

namespace ChanExplore.Leading2487

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws

universe u

section CommonAux

variable {P : Type u} [LinearOrder P]

/-- 若规则在固定 `(k, xs, past, i)` 处所有合法块尾的评分不超过 `sc`，且 `j` 合法并取 `sc`，则 `preferred` 成立。 -/
theorem preferred_of_max_score (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) (past : List Nat)
    {i j sc : Nat} (hij : i < j) (hjb : j ≤ xs.length) (hr : r.rank k xs past i j = some sc)
    (hmax : ∀ j' sc', r.rank k xs past i j' = some sc' → sc' ≤ sc) :
    r.preferred k xs past i j = true := by
  unfold BlockRule.preferred
  rw [hr]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨hij, hjb⟩, ?_⟩
  apply List.all_eq_true.mpr
  intro e he
  have ⟨_, _, hre⟩ := mem_ends r k xs he
  exact decide_eq_true (hmax e.1 e.2 hre)

/-- 若规则在 `(k, xs, past, i)` 处仅允许唯一合法尾 `j0`，则其评分 `some sc` 立即推出 `preferred`。 -/
theorem preferred_of_unique_end (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) (past : List Nat)
    {i j0 sc : Nat} (hij : i < j0) (hjb : j0 ≤ xs.length) (hr : r.rank k xs past i j0 = some sc)
    (huniq : ∀ j', (r.rank k xs past i j').isSome = true → j' = j0) :
    r.preferred k xs past i j0 = true := by
  apply preferred_of_max_score r k xs past hij hjb hr
  intro j' sc' hr'
  have heq : j' = j0 := huniq j' (by simp [hr'])
  subst heq
  rw [hr] at hr'
  exact le_of_eq (Option.some.inj hr').symm

/-- 由 `InterfaceLaws sub` 提取五项分拆子句。 -/
theorem clauses_of_interfaceLaws {sub : BlockRule.{u}} (h : InterfaceLaws sub) :
    LawContracts sub ∧ LawSeeded sub ∧ LawOrderInvariant sub ∧
      LawMirrorInvariant sub ∧ LawStable sub := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A _ k xs past i j hr
    have hw := h k xs xs (⟨id, fun _ _ => Iff.rfl⟩ : OrderEmb A A) past i j
    simp only [checkStageInterfaceLaws, Bool.and_eq_true_iff] at hw
    have hc := hw.1.1.1.1
    simp [hr] at hc
    exact hc
  · intro A _ k xs past i j hr
    have hw := h k xs xs (⟨id, fun _ _ => Iff.rfl⟩ : OrderEmb A A) past i j
    simp only [checkStageInterfaceLaws, Bool.and_eq_true_iff] at hw
    have hs := hw.1.1.1.2
    simp only [hr, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact hs
  · intro A B _ _ k xs f past i j
    have hw := h k xs xs f past i j
    simp only [checkStageInterfaceLaws, Bool.and_eq_true_iff] at hw
    simpa [Bool.and_eq_true_iff] using hw.1.1.2
  · intro A _ k xs past i j
    have hw := h k xs xs (⟨id, fun _ _ => Iff.rfl⟩ : OrderEmb A A) past i j
    simp only [checkStageInterfaceLaws, Bool.and_eq_true_iff] at hw
    simpa [Bool.and_eq_true_iff] using hw.1.2
  · intro A _ k xs ys past i j hcf hpre
    have hw := h k xs ys (⟨id, fun _ _ => Iff.rfl⟩ : OrderEmb A A) past i j
    simp only [checkStageInterfaceLaws, Bool.and_eq_true_iff] at hw
    have hst := hw.2
    have hpf : xs.isPrefixOf ys = true := List.isPrefixOf_iff_prefix.mpr hpre
    simp only [hcf, hpf, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at hst
    exact ⟨hst.1.1.1.1, hst.1.1.1.2, hst.1.1.2, hst.1.2, hst.2⟩

/-- 在 `i ≤ s` 且 `s + 3 ≤ j` 且 `CanSeedCenter xs s = true` 时，块 `[i, j)` 满足 `LawSeeded` 存在条件。 -/
theorem any_canSeed_of_pos {xs : List (Seg P)} {i s j : Nat}
    (his : i ≤ s) (hsj : s + 3 ≤ j) (hcan : CanSeedCenter xs s = true) :
    (List.range (j - i - 2)).any (fun n => CanSeedCenter xs (i + n)) = true := by
  apply List.any_eq_true.mpr
  refine ⟨s - i, List.mem_range.mpr (by omega), ?_⟩
  have heq : i + (s - i) = s := by omega
  rw [heq]
  exact hcan

/-- 若两规则在固定 `(k, xs, past, i)` 处对所有 `j` 的评分相同，则 `ends` 相同。 -/
theorem ends_congr_of_rank_eq (r1 r2 : BlockRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i : Nat)
    (h : ∀ j, r1.rank k xs past i j = r2.rank k xs past i j) :
    r1.ends k xs past i = r2.ends k xs past i := by
  unfold BlockRule.ends
  congr 1
  funext j
  rw [h j]

/-- 若两规则在固定 `(k, xs, past, i)` 处对所有 `j` 的评分相同，则 `preferred` 相同。 -/
theorem preferred_congr_of_rank_eq (r1 r2 : BlockRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i j : Nat)
    (h : ∀ j', r1.rank k xs past i j' = r2.rank k xs past i j') :
    r1.preferred k xs past i j = r2.preferred k xs past i j := by
  unfold BlockRule.preferred
  rw [h j, ends_congr_of_rank_eq r1 r2 k xs past i h]

/-- 若两规则在全部输入上的 `rank` 与 `confirmed` 逐点相等，则 `InterfaceLaws` 等价传递。 -/
theorem interfaceLaws_of_pointwise_eq {r1 r2 : BlockRule.{u}}
    (hr : ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat),
      r1.rank k xs past i j = r2.rank k xs past i j)
    (hc : ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat),
      r1.confirmed k xs past i j = r2.confirmed k xs past i j)
    (hl : InterfaceLaws r2) : InterfaceLaws r1 := by
  intro A B _ _ k xs ys f past i j
  have h := hl k xs ys f past i j
  have hpx := preferred_congr_of_rank_eq r1 r2 k xs past i j (hr k xs past i)
  have hpy := preferred_congr_of_rank_eq r1 r2 k ys past i j (hr k ys past i)
  unfold checkStageInterfaceLaws at h ⊢
  dsimp only at h ⊢
  rw [hr k xs past i j, hc k xs past i j,
      hr k (xs.map (Seg.mapEmb f)) past i j, hc k (xs.map (Seg.mapEmb f)) past i j,
      hr k (xs.map dualSeg) past i j, hc k (xs.map dualSeg) past i j,
      hr k ys past i j, hc k ys past i j, hpx, hpy]
  exact h

/-- 若两规则在全部输入上的 `rank` 逐点相等，则 `DeterministicRule` 传递。 -/
theorem det_of_pointwise_eq {r1 r2 : BlockRule.{u}}
    (hr : ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat),
      r1.rank k xs past i j = r2.rank k xs past i j)
    (hd : DeterministicRule r2) : DeterministicRule r1 := by
  intro A _ k xs past i
  have he := ends_congr_of_rank_eq r1 r2 k xs past i (hr k xs past i)
  have hp : ∀ j, r1.preferred k xs past i j = r2.preferred k xs past i j :=
    fun j => preferred_congr_of_rank_eq r1 r2 k xs past i j (hr k xs past i)
  simpa [he, hp] using hd k xs past i

end CommonAux

section CandidateA

variable {P : Type u} [LinearOrder P]

/-- 候选 A0（`atDepth = 0`）非空性充要刻画：规范塔非空当且仅当起点 0 成核。 -/
theorem ruleA0_zero_nonempty_iff (sub : BlockRule.{u}) {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LocalCanonicalDecomp (ruleA0 0 sub) dir base) :
    t.val.cuts ≠ [] ↔ CanSeedCenter base.items 0 = true := by
  rw [localCanonical_nonempty_iff_ends0 t]
  constructor
  · intro hne
    obtain ⟨⟨j, sc⟩, hm⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨_, _, hr⟩ := mem_ends (ruleA0 0 sub) 0 base.items hm
    simp only [ruleA0, sameLevelRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true,
      Bool.true_and] at hr
    split at hr
    · rename_i hc
      have ⟨hj, hw⟩ := Bool.and_eq_true_iff.mp hc
      have hj3 : j = 3 := beq_iff_eq.mp hj
      subst hj3
      exact (window3_isSome_iff_canSeed base.items 0).mp hw
    · contradiction
  · intro hseed he
    have hw := (window3_isSome_iff_canSeed base.items 0).mpr hseed
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
    have hlen := (window?_le_len hz).2
    have hr : (ruleA0 0 sub).rank 0 base.items [] 0 3 = some 0 := by
      simp [ruleA0, sameLevelRule, hz]
    have hmem : (3, 0) ∈ (ruleA0 0 sub).ends 0 base.items [] 0 :=
      ranked_mem (ruleA0 0 sub) (by omega) hlen hr
    rw [he] at hmem
    simp at hmem

/-- 候选 A1 规则级确定性。 -/
theorem ruleA1_det : DeterministicRule ruleA1.{u} := by
  intro A _ k xs past i
  apply det_at
  intro j l hj hl
  obtain ⟨_, hrj, _⟩ := pref_info _ hj
  obtain ⟨_, hrl, _⟩ := pref_info _ hl
  simp only [ruleA1] at hrj hrl
  split at hrj <;> split at hrl <;> try contradiction
  rename_i cj cl
  have h1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp cj).1
  have h2 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp cl).1
  omega

/-- 候选 A1 合法块至少三段 `MinThree`。 -/
theorem ruleA1_minThree : MinThree ruleA1.{u} := by
  intro A _ k xs past i j sc hr
  simp only [ruleA1] at hr
  split at hr
  · rename_i c
    have h1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp c).1
    omega
  · contradiction

/-- 候选 A1 边界律 `LawContracts`。 -/
theorem ruleA1_contracts : LawContracts ruleA1.{u} := by
  intro A _ k xs past i j hr
  simp only [ruleA1] at hr
  split at hr
  · rename_i c
    have ⟨hj, hw⟩ := Bool.and_eq_true_iff.mp c
    have hj3 := beq_iff_eq.mp hj
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
    have hlen := (window?_le_len hz).2
    omega
  · simp at hr

/-- 候选 A1 成核律 `LawSeeded`。 -/
theorem ruleA1_seeded : LawSeeded ruleA1.{u} := by
  intro A _ k xs past i j hr
  simp only [ruleA1] at hr
  split at hr
  · rename_i c
    have ⟨hj, hw⟩ := Bool.and_eq_true_iff.mp c
    have hj3 := beq_iff_eq.mp hj
    subst hj3
    exact ⟨by omega, any_canSeed_of_pos (le_refl i) (le_refl _) (canSeedCenter_of_window3 hw)⟩
  · simp at hr

/-- 候选 A1 序嵌入不变律 `LawOrderInvariant`。 -/
theorem ruleA1_orderInvariant : LawOrderInvariant ruleA1.{u} := by
  intro A B _ _ k xs f past i j
  simp [ruleA1, window?_mapEmb]

/-- 候选 A1 镜像对偶不变律 `LawMirrorInvariant`。 -/
theorem ruleA1_mirrorInvariant : LawMirrorInvariant ruleA1.{u} := by
  intro A _ k xs past i j
  simp [ruleA1, window?_dual]

/-- 候选 A1 已确认前缀稳定律 `LawStable`。 -/
theorem ruleA1_stable : LawStable ruleA1.{u} := by
  intro A _ k xs ys past i j hcf hpre
  simp only [ruleA1, Bool.and_eq_true, beq_iff_eq] at hcf
  obtain ⟨rfl, hw⟩ := hcf
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
  have hlen := (window?_le_len hz).2
  have hwy : Center.window? ys i (i + 3) = some z := by rw [window?_prefix hpre hlen, hz]
  have hrx : ruleA1.rank k xs past i (i + 3) = some 0 := by simp [ruleA1, hz]
  have hry : ruleA1.rank k ys past i (i + 3) = some 0 := by simp [ruleA1, hwy]
  have huniq : ∀ (zs : List (Seg A)) j', (ruleA1.rank k zs past i j').isSome = true → j' = i + 3 := by
    intro zs j' h'
    simp only [ruleA1] at h'
    split at h'
    · rename_i c; exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp c).1
    · simp at h'
  refine ⟨by simp [hrx],
    preferred_of_unique_end ruleA1 k xs past (by omega) hlen hrx (huniq xs),
    by rw [hry, hrx],
    preferred_of_unique_end ruleA1 k ys past (by omega) (le_trans hlen hpre.length_le) hry (huniq ys),
    by simp [ruleA1, hwy]⟩

/-- 候选 A1 满足主干五项 `InterfaceLaws`。 -/
theorem ruleA1_interfaceLaws : InterfaceLaws ruleA1.{u} :=
  interfaceLaws_of_clauses ruleA1_contracts ruleA1_seeded ruleA1_orderInvariant
    ruleA1_mirrorInvariant ruleA1_stable

/-- 候选 A1 新规范下规范塔存在且切点唯一。 -/
theorem ruleA1_localCanonical_unique {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique ruleA1.{u} dir base :=
  localCanonical_exists_unique ruleA1_det (ruleA1_minThree (A := P))

/-- 候选 A1 非空性充要刻画：规范塔非空当且仅当起点 0 成核。 -/
theorem ruleA1_nonempty_iff {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LocalCanonicalDecomp ruleA1.{u} dir base) :
    t.val.cuts ≠ [] ↔ CanSeedCenter base.items 0 = true := by
  rw [localCanonical_nonempty_iff_ends0 t]
  constructor
  · intro hne
    obtain ⟨⟨j, sc⟩, hm⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨_, _, hr⟩ := mem_ends ruleA1 0 base.items hm
    simp only [ruleA1] at hr
    split at hr
    · rename_i c
      have ⟨hj, hw⟩ := Bool.and_eq_true_iff.mp c
      have hj3 : j = 3 := beq_iff_eq.mp hj
      subst hj3
      exact (window3_isSome_iff_canSeed base.items 0).mp hw
    · contradiction
  · intro hseed he
    have hw := (window3_isSome_iff_canSeed base.items 0).mpr hseed
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
    have hlen := (window?_le_len hz).2
    have hr : ruleA1.rank 0 base.items [] 0 3 = some 0 := by simp [ruleA1, hz]
    have hmem : (3, 0) ∈ ruleA1.ends 0 base.items [] 0 :=
      ranked_mem ruleA1 (by omega) hlen hr
    rw [he] at hmem; simp at hmem

end CandidateA

section CandidateB1

variable {P : Type u} [LinearOrder P]

/-- 候选 B1 规则级确定性（委托子规则满足确定性时对任意目标深度成立）。 -/
theorem ruleB1_det (d : Nat) (sub : BlockRule.{u}) (hsub : DeterministicRule sub) :
    DeterministicRule (ruleB1 d sub) := by
  intro A _ k xs past i
  by_cases hlt : k < d
  · have hrank : ∀ j, (ruleB1 d sub).rank k xs past i j = sub.rank k xs past i j :=
      fun j => by simp [ruleB1, hlt]
    have hends := ends_congr_of_rank_eq (ruleB1 d sub) sub k xs past i hrank
    have hpref : ∀ j, (ruleB1 d sub).preferred k xs past i j = sub.preferred k xs past i j :=
      fun j => preferred_congr_of_rank_eq (ruleB1 d sub) sub k xs past i j hrank
    simpa [hends, hpref] using hsub k xs past i
  · apply det_at
    intro j l hj hl
    obtain ⟨_, hrj, _⟩ := pref_info _ hj
    obtain ⟨_, hrl, _⟩ := pref_info _ hl
    simp only [ruleB1, hlt, ↓reduceIte] at hrj hrl
    split at hrj
    · split at hrl
      · cases hf : firstSeedFrom xs i with
        | none => simp [hf] at hrj
        | some s =>
          simp only [hf] at hrj hrl
          split at hrj <;> split at hrl <;> try contradiction
          rename_i h1 h2
          exact (beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm
      · contradiction
    · contradiction

/-- 候选 B1（`atDepth = 0`）无条件规则级确定性。 -/
theorem ruleB1_zero_det (sub : BlockRule.{u}) : DeterministicRule (ruleB1 0 sub) := by
  intro A _ k xs past i
  apply det_at
  intro j l hj hl
  obtain ⟨_, hrj, _⟩ := pref_info _ hj
  obtain ⟨_, hrl, _⟩ := pref_info _ hl
  simp only [ruleB1, Nat.not_lt_zero, ↓reduceIte] at hrj hrl
  split at hrj
  · split at hrl
    · cases hf : firstSeedFrom xs i with
      | none => simp [hf] at hrj
      | some s =>
        simp only [hf] at hrj hrl
        split at hrj <;> split at hrl <;> try contradiction
        rename_i h1 h2
        exact (beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm
    · contradiction
  · contradiction

/-- 候选 B1 合法块至少三段 `MinThree`（委托子规则满足 `MinThree` 时成立）。 -/
theorem ruleB1_minThree (d : Nat) (sub : BlockRule.{u}) (hsub : MinThree sub) :
    MinThree (ruleB1 d sub) := by
  intro A _ k xs past i j sc hr
  simp only [ruleB1] at hr
  split at hr
  · exact hsub k xs past i j sc hr
  · split at hr
    · cases hf : firstSeedFrom xs i with
      | none => simp [hf] at hr
      | some s =>
        simp only [hf] at hr
        split at hr
        · rename_i hj
          have hi := firstSeedFrom_info hf
          have hjeq := beq_iff_eq.mp hj
          omega
        · contradiction
    · contradiction

/-- 候选 B1（`atDepth = 0`）无条件 `MinThree`。 -/
theorem ruleB1_zero_minThree (sub : BlockRule.{u}) : MinThree (ruleB1 0 sub) := by
  intro A _ k xs past i j sc hr
  simp only [ruleB1, Nat.not_lt_zero, ↓reduceIte] at hr
  split at hr
  · cases hf : firstSeedFrom xs i with
    | none => simp [hf] at hr
    | some s =>
      simp only [hf] at hr
      split at hr
      · rename_i hj
        have hi := firstSeedFrom_info hf
        have hjeq := beq_iff_eq.mp hj
        omega
      · contradiction
  · contradiction

theorem ruleB1_contracts (d : Nat) (sub : BlockRule.{u}) (hsub : LawContracts sub) :
    LawContracts (ruleB1 d sub) := by
  intro A _ k xs past i j hr
  simp only [ruleB1] at hr
  split at hr
  · exact hsub k xs past i j hr
  · split at hr
    · cases hf : firstSeedFrom xs i with
      | none => simp [hf] at hr
      | some s =>
        simp only [hf] at hr
        split at hr
        · rename_i hj
          have hi := firstSeedFrom_info hf
          obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
          have hlen := (window?_le_len hz).2
          have hjeq := beq_iff_eq.mp hj
          omega
        · simp at hr
    · simp at hr

theorem ruleB1_seeded (d : Nat) (sub : BlockRule.{u}) (hsub : LawSeeded sub) :
    LawSeeded (ruleB1 d sub) := by
  intro A _ k xs past i j hr
  simp only [ruleB1] at hr
  split at hr
  · exact hsub k xs past i j hr
  · split at hr
    · cases hf : firstSeedFrom xs i with
      | none => simp [hf] at hr
      | some s =>
        simp only [hf] at hr
        split at hr
        · rename_i hj
          have hi := firstSeedFrom_info hf
          have hjeq := beq_iff_eq.mp hj
          subst hjeq
          exact ⟨by omega, any_canSeed_of_pos hi.1 (le_refl _) (canSeedCenter_of_window3 hi.2.1)⟩
        · simp at hr
    · simp at hr

theorem ruleB1_orderInvariant (d : Nat) (sub : BlockRule.{u}) (hsub : LawOrderInvariant sub) :
    LawOrderInvariant (ruleB1 d sub) := by
  intro A B _ _ k xs f past i j
  by_cases hlt : k < d
  · simpa [ruleB1, hlt] using hsub k xs f past i j
  · simp [ruleB1, hlt, firstSeedFrom_mapEmb]

theorem ruleB1_mirrorInvariant (d : Nat) (sub : BlockRule.{u}) (hsub : LawMirrorInvariant sub) :
    LawMirrorInvariant (ruleB1 d sub) := by
  intro A _ k xs past i j
  by_cases hlt : k < d
  · simpa [ruleB1, hlt] using hsub k xs past i j
  · simp [ruleB1, hlt, firstSeedFrom_dual]

theorem ruleB1_stable (d : Nat) (sub : BlockRule.{u}) (hsub : LawStable sub) :
    LawStable (ruleB1 d sub) := by
  intro A _ k xs ys past i j hcf hpre
  by_cases hlt : k < d
  · have hrank_x : ∀ j', (ruleB1 d sub).rank k xs past i j' = sub.rank k xs past i j' :=
      fun j' => by simp [ruleB1, hlt]
    have hrank_y : ∀ j', (ruleB1 d sub).rank k ys past i j' = sub.rank k ys past i j' :=
      fun j' => by simp [ruleB1, hlt]
    have hpref_x := preferred_congr_of_rank_eq (ruleB1 d sub) sub k xs past i j hrank_x
    have hpref_y := preferred_congr_of_rank_eq (ruleB1 d sub) sub k ys past i j hrank_y
    simp only [ruleB1, hlt, ↓reduceIte] at hcf
    rw [hrank_x j, hrank_y j, hpref_x, hpref_y]
    have hcfy : (ruleB1 d sub).confirmed k ys past i j = sub.confirmed k ys past i j := by
      simp [ruleB1, hlt]
    rw [hcfy]
    exact hsub k xs ys past i j hcf hpre
  · simp only [ruleB1, hlt, ↓reduceIte] at hcf
    by_cases heq : k = d
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte] at hcf
      cases hf : firstSeedFrom xs i with
      | none => simp [hf] at hcf
      | some s =>
        simp only [hf, beq_iff_eq] at hcf
        subst hcf
        have hi := firstSeedFrom_info hf
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
        have hlen := (window?_le_len hz).2
        have hfy : firstSeedFrom ys i = some s := firstSeedFrom_prefix hpre hf
        have hrx : (ruleB1 k sub).rank k xs past i (s + 3) = some 0 := by
          simp [ruleB1, hf]
        have hry : (ruleB1 k sub).rank k ys past i (s + 3) = some 0 := by
          simp [ruleB1, hfy]
        have huniq : ∀ (zs : List (Seg A)), firstSeedFrom zs i = some s →
            ∀ j', ((ruleB1 k sub).rank k zs past i j').isSome = true → j' = s + 3 := by
          intro zs hfz j' h'
          simp only [ruleB1, lt_irrefl, ↓reduceIte, beq_self_eq_true, hfz] at h'
          split at h'
          · rename_i hjj; exact beq_iff_eq.mp hjj
          · simp at h'
        refine ⟨by simp [hrx],
          preferred_of_unique_end (ruleB1 k sub) k xs past (by omega) hlen hrx (huniq xs hf),
          by rw [hry, hrx],
          preferred_of_unique_end (ruleB1 k sub) k ys past (by omega)
            (le_trans hlen hpre.length_le) hry (huniq ys hfy),
          by simp [ruleB1, hfy]⟩
    · have hne : (k == d) = false := beq_false_of_ne heq
      simp [hne] at hcf

/-- 候选 B1 满足五项主干 `InterfaceLaws`。 -/
theorem ruleB1_interfaceLaws (d : Nat) (sub : BlockRule.{u}) (hsub : InterfaceLaws sub) :
    InterfaceLaws (ruleB1 d sub) := by
  obtain ⟨hc, hs, ho, hm, hst⟩ := clauses_of_interfaceLaws hsub
  exact interfaceLaws_of_clauses (ruleB1_contracts d sub hc) (ruleB1_seeded d sub hs)
    (ruleB1_orderInvariant d sub ho) (ruleB1_mirrorInvariant d sub hm) (ruleB1_stable d sub hst)

/-- 候选 B1（`atDepth = 0`）无条件满足五项 `InterfaceLaws`。 -/
theorem ruleB1_zero_interfaceLaws (sub : BlockRule.{u}) : InterfaceLaws (ruleB1 0 sub) :=
  interfaceLaws_of_pointwise_eq
    (fun k xs past i j => by simp [ruleB1])
    (fun k xs past i j => by simp [ruleB1])
    (ruleB1_interfaceLaws 0 ruleA1 ruleA1_interfaceLaws)

/-- 候选 B1 新规范下规范塔存在且切点唯一。 -/
theorem ruleB1_localCanonical_unique (d : Nat) (sub : BlockRule.{u})
    (hd : DeterministicRule sub) (hm : MinThree sub)
    {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique (ruleB1 d sub) dir base :=
  localCanonical_exists_unique (ruleB1_det d sub hd) (ruleB1_minThree d sub hm (A := P))

/-- 候选 B1（`atDepth = 0`）无条件存在唯一规范塔。 -/
theorem ruleB1_zero_localCanonical_unique (sub : BlockRule.{u})
    {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique (ruleB1 0 sub) dir base :=
  localCanonical_exists_unique (ruleB1_zero_det sub) (ruleB1_zero_minThree sub (A := P))

/-- 候选 B1（`atDepth = 0`）非空性充要刻画：规范塔非空当且仅当存在至少一个成核三段窗口。 -/
theorem ruleB1_zero_nonempty_iff (sub : BlockRule.{u}) {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LocalCanonicalDecomp (ruleB1 0 sub) dir base) :
    t.val.cuts ≠ [] ↔ (firstSeedFrom base.items 0).isSome = true := by
  rw [localCanonical_nonempty_iff_ends0 t]
  constructor
  · intro hne
    obtain ⟨⟨j, sc⟩, hm⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨_, _, hr⟩ := mem_ends (ruleB1 0 sub) 0 base.items hm
    simp only [ruleB1, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true] at hr
    cases hf : firstSeedFrom base.items 0 with
    | none => simp [hf] at hr
    | some s => rfl
  · intro hsome he
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsome
    have hi := firstSeedFrom_info hs
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
    have hlen := (window?_le_len hz).2
    have hr : (ruleB1 0 sub).rank 0 base.items [] 0 (s + 3) = some 0 := by
      simp [ruleB1, hs]
    have hmem : (s + 3, 0) ∈ (ruleB1 0 sub).ends 0 base.items [] 0 :=
      ranked_mem (ruleB1 0 sub) (by omega) hlen hr
    rw [he] at hmem; simp at hmem

/-- 候选 B1（`atDepth = 0`）在共端折线 `Zigzag` 上的非空性充要刻画：
塔非空当且仅当段数至少 4，或者段数恰好 3 且起点 0 成核。 -/
theorem ruleB1_zero_nonempty_zigzag_iff (sub : BlockRule.{u}) {dir : CoarseDirPolicy}
    (z : Zigzag P) (t : LocalCanonicalDecomp (ruleB1 0 sub) dir z.val) :
    t.val.cuts ≠ [] ↔
      4 ≤ z.val.items.length ∨ (z.val.items.length = 3 ∧ CanSeedCenter z.val.items 0 = true) :=
  (ruleB1_zero_nonempty_iff sub t).trans (zigzag_firstSeedFrom_isSome_iff z)

/-- 附加性质：候选 B1（`atDepth = 0`）满足单核延伸界 `CarryBoundedProp (ruleB1 0 sub) 3`。
因为块 `[i, s + 3)` 中 `[i, s)` 内部无任何成核窗，且起点 `s` 处只剩 3 段，故块内任意起点的 `extRun` 至多为 3。 -/
theorem ruleB1_zero_carryBounded3 (sub : BlockRule.{u}) :
    CarryBoundedProp (ruleB1 0 sub) 3 := by
  intro A _ k xs past i
  unfold CarryBounded
  apply List.all_eq_true.mpr
  intro ⟨j, sc⟩ hm
  have ⟨_, hjle, hr⟩ := mem_ends (ruleB1 0 sub) k xs hm
  simp only [ruleB1, Nat.not_lt_zero, ↓reduceIte] at hr
  split at hr
  · cases hf : firstSeedFrom xs i with
    | none => simp [hf] at hr
    | some s =>
      simp only [hf] at hr
      split at hr
      · rename_i hj
        have hjeq := beq_iff_eq.mp hj
        subst hjeq
        have hi := firstSeedFrom_info hf
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨by omega, ?_⟩
        unfold blockExtWithin
        apply List.all_eq_true.mpr
        intro start hstart
        have hst := List.mem_range.mp hstart
        simp only [List.extract, List.length_take, List.length_drop] at hst
        simp only [decide_eq_true_eq]
        by_cases hlt : i + start < s
        · -- start 处位于前导区间，不成核，故 extRun = 0 ≤ 3
          have hno := hi.2.2 (i + start) (by omega) hlt
          have hle_ext : extRun (xs.extract i (s + 3)) start = 0 := by
            unfold extRun
            cases hdrop : (xs.extract i (s + 3)).drop start with
            | nil => rfl
            | cons a rest =>
              cases rest with
              | nil => rfl
              | cons b rest2 =>
                cases rest2 with
                | nil => rfl
                | cons c tail =>
                  dsimp only
                  split
                  · rename_i hsb
                    exfalso
                    -- 推出 CanSeedCenter xs (i + start) = true，与 hno 矛盾
                    have hdrop_len : ((xs.extract i (s + 3)).drop start).length = s + 3 - i - start := by
                      simp [List.extract]; omega
                    have hge3 : 3 ≤ ((xs.extract i (s + 3)).drop start).length := by
                      rw [hdrop]; simp
                    have hget : ∀ m (hm3 : m < 3),
                        ((xs.extract i (s + 3)).drop start)[m]'(by omega) =
                          xs[i + start + m]'(by omega) := by
                      intro m hm3
                      simp only [List.getElem_drop, List.extract, List.getElem_take]
                      congr 1; omega
                    have ha : xs[i + start]? = some a := by
                      rw [List.getElem?_eq_getElem (by omega)]
                      have := hget 0 (by omega)
                      simp only [Nat.add_zero] at this
                      rw [← this]; simp [hdrop]
                    have hb : xs[i + start + 1]? = some b := by
                      rw [List.getElem?_eq_getElem (by omega)]
                      have := hget 1 (by omega)
                      rw [← this]; simp [hdrop]
                    have hc : xs[i + start + 2]? = some c := by
                      rw [List.getElem?_eq_getElem (by omega)]
                      have := hget 2 (by omega)
                      rw [← this]; simp [hdrop]
                    have hcan : CanSeedCenter xs (i + start) = true := by
                      unfold CanSeedCenter
                      rw [ha, hb, hc]
                      exact decide_eq_true hsb
                    have hw := (window3_isSome_iff_canSeed xs (i + start)).mpr hcan
                    rw [hw] at hno; contradiction
                  · rfl
          omega
        · -- i + start ≥ s，则剩余长度 ≤ 3，故 extRun ≤ 3
          have hrem : ((xs.extract i (s + 3)).drop start).length ≤ 3 := by
            simp [List.extract]; omega
          unfold extRun
          cases hdrop : (xs.extract i (s + 3)).drop start with
          | nil => simp
          | cons a rest =>
            cases rest with
            | nil => simp
            | cons b rest2 =>
              cases rest2 with
              | nil => simp
              | cons c tail =>
                have htail : tail.length = 0 := by
                  rw [hdrop] at hrem
                  simp only [List.length_cons] at hrem
                  omega
                have ht0 : tail = [] := List.eq_nil_of_length_eq_zero htail
                subst ht0
                dsimp only
                split <;> simp
      · contradiction
  · contradiction

end CandidateB1

section CandidateB2

variable {P : Type u} [LinearOrder P]

/-- 候选 B2 规则级确定性。 -/
theorem ruleB2_det (d : Nat) (sub : BlockRule.{u}) (hsub : DeterministicRule sub) :
    DeterministicRule (ruleB2 d sub) := by
  intro A _ k xs past i
  by_cases hlt : k < d
  · have hrank : ∀ j, (ruleB2 d sub).rank k xs past i j = sub.rank k xs past i j :=
      fun j => by simp [ruleB2, hlt]
    have hends := ends_congr_of_rank_eq (ruleB2 d sub) sub k xs past i hrank
    have hpref : ∀ j, (ruleB2 d sub).preferred k xs past i j = sub.preferred k xs past i j :=
      fun j => preferred_congr_of_rank_eq (ruleB2 d sub) sub k xs past i j hrank
    simpa [hends, hpref] using hsub k xs past i
  · apply det_at
    intro j l hj hl
    obtain ⟨scj, hrj, _, _, maxj⟩ := pref_info _ hj
    obtain ⟨scl, hrl, _, _, maxl⟩ := pref_info _ hl
    simp only [ruleB2, hlt, ↓reduceIte] at hrj hrl
    split at hrj
    · split at hrl
      · rename_i hkd _
        have hkd' : k = d := beq_iff_eq.mp hkd
        subst hkd'
        split at hrj <;> split at hrl <;> try contradiction
        cases hf : firstSeedFrom xs i with
        | none => simp [hf] at hrj
        | some s =>
          have hi := firstSeedFrom_info hf
          obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
          have hlen := (window?_le_len hz).2
          have hrs : (ruleB2 k sub).rank k xs past i (s + 3) = some 1 := by
            simp [ruleB2, show i + 3 ≤ s + 3 by omega, hlen, hz, hf]
          have hmem_s : (s + 3, 1) ∈ (ruleB2 k sub).ends k xs past i :=
            ranked_mem (ruleB2 k sub) (by omega) hlen hrs
          have h1j : 1 ≤ scj := maxj (s + 3, 1) hmem_s
          have h1l : 1 ≤ scl := maxl (s + 3, 1) hmem_s
          simp only [hf] at hrj hrl
          split at hrj
          · split at hrl
            · rename_i h1 h2; exact (beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm
            · simp at hrl; omega
          · simp at hrj; omega
      · contradiction
    · contradiction

theorem ruleB2_zero_det (sub : BlockRule.{u}) : DeterministicRule (ruleB2 0 sub) :=
  det_of_pointwise_eq (fun k xs past i j => by simp [ruleB2]) (ruleB2_det 0 ruleA1 ruleA1_det)

theorem ruleB2_minThree (d : Nat) (sub : BlockRule.{u}) (hsub : MinThree sub) :
    MinThree (ruleB2 d sub) := by
  intro A _ k xs past i j sc hr
  simp only [ruleB2] at hr
  split at hr
  · exact hsub k xs past i j sc hr
  · split at hr
    · split at hr
      · rename_i hc; exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1 |> of_decide_eq_true
      · contradiction
    · contradiction

theorem ruleB2_zero_minThree (sub : BlockRule.{u}) : MinThree (ruleB2 0 sub) := by
  intro A _ k xs past i j sc hr
  have h := ruleB2_minThree 0 ruleA1 ruleA1_minThree k xs past i j sc
  exact h (by simpa [ruleB2] using hr)

theorem ruleB2_contracts (d : Nat) (sub : BlockRule.{u}) (hsub : LawContracts sub) :
    LawContracts (ruleB2 d sub) := by
  intro A _ k xs past i j hr
  simp only [ruleB2] at hr
  split at hr
  · exact hsub k xs past i j hr
  · split at hr
    · split at hr
      · rename_i hc
        have h1 := (Bool.and_eq_true_iff.mp hc).1
        have h1a := of_decide_eq_true (Bool.and_eq_true_iff.mp h1).1
        have h1b := of_decide_eq_true (Bool.and_eq_true_iff.mp h1).2
        omega
      · simp at hr
    · simp at hr

theorem ruleB2_seeded (d : Nat) (sub : BlockRule.{u}) (hsub : LawSeeded sub) :
    LawSeeded (ruleB2 d sub) := by
  intro A _ k xs past i j hr
  simp only [ruleB2] at hr
  split at hr
  · exact hsub k xs past i j hr
  · split at hr
    · split at hr
      · rename_i hc
        have h1a := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1
        have hw := (Bool.and_eq_true_iff.mp hc).2
        have hwin3 : (Center.window? xs (j - 3) (j - 3 + 3)).isSome = true := by
          simpa [Nat.sub_add_cancel (show 3 ≤ j by omega)] using hw
        exact ⟨h1a, any_canSeed_of_pos (by omega) (by omega) (canSeedCenter_of_window3 hwin3)⟩
      · simp at hr
    · simp at hr

theorem ruleB2_orderInvariant (d : Nat) (sub : BlockRule.{u}) (hsub : LawOrderInvariant sub) :
    LawOrderInvariant (ruleB2 d sub) := by
  intro A B _ _ k xs f past i j
  by_cases hlt : k < d
  · simpa [ruleB2, hlt] using hsub k xs f past i j
  · simp [ruleB2, hlt, window?_mapEmb, firstSeedFrom_mapEmb]

theorem ruleB2_mirrorInvariant (d : Nat) (sub : BlockRule.{u}) (hsub : LawMirrorInvariant sub) :
    LawMirrorInvariant (ruleB2 d sub) := by
  intro A _ k xs past i j
  by_cases hlt : k < d
  · simpa [ruleB2, hlt] using hsub k xs past i j
  · simp [ruleB2, hlt, window?_dual, firstSeedFrom_dual]

theorem ruleB2_stable (d : Nat) (sub : BlockRule.{u}) (hsub : LawStable sub) :
    LawStable (ruleB2 d sub) := by
  intro A _ k xs ys past i j hcf hpre
  by_cases hlt : k < d
  · have hrank_x : ∀ j', (ruleB2 d sub).rank k xs past i j' = sub.rank k xs past i j' :=
      fun j' => by simp [ruleB2, hlt]
    have hrank_y : ∀ j', (ruleB2 d sub).rank k ys past i j' = sub.rank k ys past i j' :=
      fun j' => by simp [ruleB2, hlt]
    have hpref_x := preferred_congr_of_rank_eq (ruleB2 d sub) sub k xs past i j hrank_x
    have hpref_y := preferred_congr_of_rank_eq (ruleB2 d sub) sub k ys past i j hrank_y
    simp only [ruleB2, hlt, ↓reduceIte] at hcf
    rw [hrank_x j, hrank_y j, hpref_x, hpref_y]
    have hcfy : (ruleB2 d sub).confirmed k ys past i j = sub.confirmed k ys past i j := by
      simp [ruleB2, hlt]
    rw [hcfy]
    exact hsub k xs ys past i j hcf hpre
  · simp only [ruleB2, hlt, ↓reduceIte] at hcf
    by_cases heq : k = d
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte] at hcf
      cases hf : firstSeedFrom xs i with
      | none => simp [hf] at hcf
      | some s =>
        simp only [hf, beq_iff_eq] at hcf
        subst hcf
        have hi := firstSeedFrom_info hf
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
        have hlen := (window?_le_len hz).2
        have hfy : firstSeedFrom ys i = some s := firstSeedFrom_prefix hpre hf
        have hwy : Center.window? ys s (s + 3) = some z := by rw [window?_prefix hpre hlen, hz]
        have hrx : (ruleB2 k sub).rank k xs past i (s + 3) = some 1 := by
          simp [ruleB2, show i + 3 ≤ s + 3 by omega, hlen, hz, hf]
        have hry : (ruleB2 k sub).rank k ys past i (s + 3) = some 1 := by
          simp [ruleB2, show i + 3 ≤ s + 3 by omega, le_trans hlen hpre.length_le, hwy, hfy]
        have hle1 : ∀ (zs : List (Seg A)) j' sc',
            (ruleB2 k sub).rank k zs past i j' = some sc' → sc' ≤ 1 := by
          intro zs j' sc' hr'
          simp only [ruleB2, lt_irrefl, ↓reduceIte, beq_self_eq_true] at hr'
          split at hr'
          · cases hfz : firstSeedFrom zs i with
            | none => simp [hfz] at hr'
            | some s' =>
              simp only [hfz] at hr'
              split at hr' <;> (simp at hr'; omega)
          · contradiction
        refine ⟨by simp [hrx],
          preferred_of_max_score (ruleB2 k sub) k xs past (by omega) hlen hrx (hle1 xs),
          by rw [hry, hrx],
          preferred_of_max_score (ruleB2 k sub) k ys past (by omega)
            (le_trans hlen hpre.length_le) hry (hle1 ys),
          by simp [ruleB2, hfy]⟩
    · have hne : (k == d) = false := beq_false_of_ne heq
      simp [hne] at hcf

theorem ruleB2_interfaceLaws (d : Nat) (sub : BlockRule.{u}) (hsub : InterfaceLaws sub) :
    InterfaceLaws (ruleB2 d sub) := by
  obtain ⟨hc, hs, ho, hm, hst⟩ := clauses_of_interfaceLaws hsub
  exact interfaceLaws_of_clauses (ruleB2_contracts d sub hc) (ruleB2_seeded d sub hs)
    (ruleB2_orderInvariant d sub ho) (ruleB2_mirrorInvariant d sub hm) (ruleB2_stable d sub hst)

theorem ruleB2_zero_interfaceLaws (sub : BlockRule.{u}) : InterfaceLaws (ruleB2 0 sub) :=
  interfaceLaws_of_pointwise_eq
    (fun k xs past i j => by simp [ruleB2])
    (fun k xs past i j => by simp [ruleB2])
    (ruleB2_interfaceLaws 0 ruleA1 ruleA1_interfaceLaws)

theorem ruleB2_localCanonical_unique (d : Nat) (sub : BlockRule.{u})
    (hd : DeterministicRule sub) (hm : MinThree sub)
    {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique (ruleB2 d sub) dir base :=
  localCanonical_exists_unique (ruleB2_det d sub hd) (ruleB2_minThree d sub hm (A := P))

theorem ruleB2_zero_localCanonical_unique (sub : BlockRule.{u})
    {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique (ruleB2 0 sub) dir base :=
  localCanonical_exists_unique (ruleB2_zero_det sub) (ruleB2_zero_minThree sub (A := P))

theorem ruleB2_zero_nonempty_iff (sub : BlockRule.{u}) {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LocalCanonicalDecomp (ruleB2 0 sub) dir base) :
    t.val.cuts ≠ [] ↔ (firstSeedFrom base.items 0).isSome = true := by
  rw [localCanonical_nonempty_iff_ends0 t]
  constructor
  · intro hne
    obtain ⟨⟨j, sc⟩, hm⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨_, _, hr⟩ := mem_ends (ruleB2 0 sub) 0 base.items hm
    simp only [ruleB2, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true] at hr
    split at hr
    · cases hf : firstSeedFrom base.items 0 with
      | none => simp [hf] at hr
      | some s => rfl
    · contradiction
  · intro hsome he
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsome
    have hi := firstSeedFrom_info hs
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
    have hlen := (window?_le_len hz).2
    have hr : (ruleB2 0 sub).rank 0 base.items [] 0 (s + 3) = some 1 := by
      simp [ruleB2, hlen, hz, hs]
    have hmem : (s + 3, 1) ∈ (ruleB2 0 sub).ends 0 base.items [] 0 :=
      ranked_mem (ruleB2 0 sub) (by omega) hlen hr
    rw [he] at hmem; simp at hmem

end CandidateB2

section CandidateB3

variable {P : Type u} [LinearOrder P]

theorem ruleB3_det (d : Nat) (sub : BlockRule.{u}) (hsub : DeterministicRule sub) :
    DeterministicRule (ruleB3 d sub) := by
  intro A _ k xs past i
  by_cases hlt : k < d
  · have hrank : ∀ j, (ruleB3 d sub).rank k xs past i j = sub.rank k xs past i j :=
      fun j => by simp [ruleB3, hlt]
    have hends := ends_congr_of_rank_eq (ruleB3 d sub) sub k xs past i hrank
    have hpref : ∀ j, (ruleB3 d sub).preferred k xs past i j = sub.preferred k xs past i j :=
      fun j => preferred_congr_of_rank_eq (ruleB3 d sub) sub k xs past i j hrank
    simpa [hends, hpref] using hsub k xs past i
  · apply det_at
    intro j l hj hl
    obtain ⟨_, hrj, _⟩ := pref_info _ hj
    obtain ⟨_, hrl, _⟩ := pref_info _ hl
    simp only [ruleB3, hlt, ↓reduceIte] at hrj hrl
    split at hrj
    · split at hrl
      · by_cases h0 : (Center.window? xs i (i + 3)).isSome = true
        · simp only [h0, ↓reduceIte] at hrj hrl
          split at hrj <;> split at hrl <;> try contradiction
          rename_i h1 h2; exact (beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm
        · have h0f : (Center.window? xs i (i + 3)).isSome = false := Bool.eq_false_iff.mpr h0
          simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hrj hrl
          by_cases h1 : (Center.window? xs (i + 1) (i + 4)).isSome = true
          · simp only [h1, ↓reduceIte] at hrj hrl
            split at hrj <;> split at hrl <;> try contradiction
            rename_i a b; exact (beq_iff_eq.mp a).trans (beq_iff_eq.mp b).symm
          · have h1f : (Center.window? xs (i + 1) (i + 4)).isSome = false := Bool.eq_false_iff.mpr h1
            simp [h1f] at hrj
      · contradiction
    · contradiction

theorem ruleB3_zero_det (sub : BlockRule.{u}) : DeterministicRule (ruleB3 0 sub) :=
  det_of_pointwise_eq (fun k xs past i j => by simp [ruleB3]) (ruleB3_det 0 ruleA1 ruleA1_det)

theorem ruleB3_minThree (d : Nat) (sub : BlockRule.{u}) (hsub : MinThree sub) :
    MinThree (ruleB3 d sub) := by
  intro A _ k xs past i j sc hr
  simp only [ruleB3] at hr
  split at hr
  · exact hsub k xs past i j sc hr
  · split at hr
    · split at hr
      · split at hr
        · rename_i hj; have := beq_iff_eq.mp hj; omega
        · contradiction
      · split at hr
        · split at hr
          · rename_i hj; have := beq_iff_eq.mp hj; omega
          · contradiction
        · contradiction
    · contradiction

theorem ruleB3_zero_minThree (sub : BlockRule.{u}) : MinThree (ruleB3 0 sub) := by
  intro A _ k xs past i j sc hr
  exact ruleB3_minThree 0 ruleA1 ruleA1_minThree k xs past i j sc (by simpa [ruleB3] using hr)

theorem ruleB3_contracts (d : Nat) (sub : BlockRule.{u}) (hsub : LawContracts sub) :
    LawContracts (ruleB3 d sub) := by
  intro A _ k xs past i j hr
  simp only [ruleB3] at hr
  split at hr
  · exact hsub k xs past i j hr
  · split at hr
    · split at hr
      · rename_i hw0
        split at hr
        · rename_i hj
          obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw0
          have hlen := (window?_le_len hz).2
          have hjeq := beq_iff_eq.mp hj
          omega
        · simp at hr
      · split at hr
        · rename_i hw1
          split at hr
          · rename_i hj
            obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw1
            have hlen := (window?_le_len hz).2
            have hjeq := beq_iff_eq.mp hj
            omega
          · simp at hr
        · simp at hr
    · simp at hr

theorem ruleB3_seeded (d : Nat) (sub : BlockRule.{u}) (hsub : LawSeeded sub) :
    LawSeeded (ruleB3 d sub) := by
  intro A _ k xs past i j hr
  simp only [ruleB3] at hr
  split at hr
  · exact hsub k xs past i j hr
  · split at hr
    · split at hr
      · rename_i hw0
        split at hr
        · rename_i hj
          have hjeq := beq_iff_eq.mp hj; subst hjeq
          exact ⟨by omega, any_canSeed_of_pos (le_refl i) (le_refl _) (canSeedCenter_of_window3 hw0)⟩
        · simp at hr
      · split at hr
        · rename_i hw1
          split at hr
          · rename_i hj
            have hjeq := beq_iff_eq.mp hj; subst hjeq
            exact ⟨by omega, any_canSeed_of_pos (by omega) (by omega) (canSeedCenter_of_window3 hw1)⟩
          · simp at hr
        · simp at hr
    · simp at hr

theorem ruleB3_orderInvariant (d : Nat) (sub : BlockRule.{u}) (hsub : LawOrderInvariant sub) :
    LawOrderInvariant (ruleB3 d sub) := by
  intro A B _ _ k xs f past i j
  by_cases hlt : k < d
  · simpa [ruleB3, hlt] using hsub k xs f past i j
  · simp [ruleB3, hlt, window?_mapEmb]

theorem ruleB3_mirrorInvariant (d : Nat) (sub : BlockRule.{u}) (hsub : LawMirrorInvariant sub) :
    LawMirrorInvariant (ruleB3 d sub) := by
  intro A _ k xs past i j
  by_cases hlt : k < d
  · simpa [ruleB3, hlt] using hsub k xs past i j
  · simp [ruleB3, hlt, window?_dual]

theorem ruleB3_stable (d : Nat) (sub : BlockRule.{u}) (hsub : LawStable sub) :
    LawStable (ruleB3 d sub) := by
  intro A _ k xs ys past i j hcf hpre
  by_cases hlt : k < d
  · have hrank_x : ∀ j', (ruleB3 d sub).rank k xs past i j' = sub.rank k xs past i j' :=
      fun j' => by simp [ruleB3, hlt]
    have hrank_y : ∀ j', (ruleB3 d sub).rank k ys past i j' = sub.rank k ys past i j' :=
      fun j' => by simp [ruleB3, hlt]
    have hpref_x := preferred_congr_of_rank_eq (ruleB3 d sub) sub k xs past i j hrank_x
    have hpref_y := preferred_congr_of_rank_eq (ruleB3 d sub) sub k ys past i j hrank_y
    simp only [ruleB3, hlt, ↓reduceIte] at hcf
    rw [hrank_x j, hrank_y j, hpref_x, hpref_y]
    have hcfy : (ruleB3 d sub).confirmed k ys past i j = sub.confirmed k ys past i j := by
      simp [ruleB3, hlt]
    rw [hcfy]
    exact hsub k xs ys past i j hcf hpre
  · simp only [ruleB3, hlt, ↓reduceIte] at hcf
    by_cases heq : k = d
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte] at hcf
      by_cases hw0 : (Center.window? xs i (i + 3)).isSome = true
      · simp only [hw0, ↓reduceIte, beq_iff_eq] at hcf
        subst hcf
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw0
        have hlen := (window?_le_len hz).2
        have hwy0 : Center.window? ys i (i + 3) = some z := by rw [window?_prefix hpre hlen, hz]
        have hrx : (ruleB3 k sub).rank k xs past i (i + 3) = some 0 := by simp [ruleB3, hz]
        have hry : (ruleB3 k sub).rank k ys past i (i + 3) = some 0 := by simp [ruleB3, hwy0]
        have huniq : ∀ (zs : List (Seg A)), (Center.window? zs i (i + 3)).isSome = true →
            ∀ j', ((ruleB3 k sub).rank k zs past i j').isSome = true → j' = i + 3 := by
          intro zs hzw j' h'
          simp only [ruleB3, lt_irrefl, ↓reduceIte, beq_self_eq_true, hzw] at h'
          split at h'
          · rename_i hjj; exact beq_iff_eq.mp hjj
          · simp at h'
        refine ⟨by simp [hrx],
          preferred_of_unique_end (ruleB3 k sub) k xs past (by omega) hlen hrx (huniq xs hw0),
          by rw [hry, hrx],
          preferred_of_unique_end (ruleB3 k sub) k ys past (by omega)
            (le_trans hlen hpre.length_le) hry (huniq ys (by simp [hwy0])),
          by simp [ruleB3, hwy0]⟩
      · have hw0f : (Center.window? xs i (i + 3)).isSome = false := Bool.eq_false_iff.mpr hw0
        simp only [hw0f, Bool.false_eq_true, ↓reduceIte] at hcf
        by_cases hw1 : (Center.window? xs (i + 1) (i + 4)).isSome = true
        · simp only [hw1, ↓reduceIte, beq_iff_eq] at hcf
          subst hcf
          obtain ⟨z1, hz1⟩ := Option.isSome_iff_exists.mp hw1
          have hlen1 := (window?_le_len hz1).2
          have hwy0 : (Center.window? ys i (i + 3)).isSome = false := by
            rw [window?_prefix hpre (by omega)]
            exact hw0f
          have hwy1 : Center.window? ys (i + 1) (i + 4) = some z1 := by
            rw [window?_prefix hpre hlen1, hz1]
          have hrx : (ruleB3 k sub).rank k xs past i (i + 4) = some 0 := by
            simp [ruleB3, hw0f, hz1]
          have hry : (ruleB3 k sub).rank k ys past i (i + 4) = some 0 := by
            simp [ruleB3, hwy0, hwy1]
          have huniq : ∀ (zs : List (Seg A)),
              (Center.window? zs i (i + 3)).isSome = false →
              (Center.window? zs (i + 1) (i + 4)).isSome = true →
              ∀ j', ((ruleB3 k sub).rank k zs past i j').isSome = true → j' = i + 4 := by
            intro zs hz0 hz1' j' h'
            simp only [ruleB3, lt_irrefl, ↓reduceIte, beq_self_eq_true, hz0, hz1',
              Bool.false_eq_true] at h'
            split at h'
            · rename_i hjj; exact beq_iff_eq.mp hjj
            · simp at h'
          refine ⟨by simp [hrx],
            preferred_of_unique_end (ruleB3 k sub) k xs past (by omega) hlen1 hrx
              (huniq xs hw0f hw1),
            by rw [hry, hrx],
            preferred_of_unique_end (ruleB3 k sub) k ys past (by omega)
              (le_trans hlen1 hpre.length_le) hry (huniq ys hwy0 (by simp [hwy1])),
            by simp [ruleB3, hwy0, hwy1]⟩
        · have hw1f : (Center.window? xs (i + 1) (i + 4)).isSome = false := Bool.eq_false_iff.mpr hw1
          simp [hw1f] at hcf
    · have hne : (k == d) = false := beq_false_of_ne heq
      simp [hne] at hcf

theorem ruleB3_interfaceLaws (d : Nat) (sub : BlockRule.{u}) (hsub : InterfaceLaws sub) :
    InterfaceLaws (ruleB3 d sub) := by
  obtain ⟨hc, hs, ho, hm, hst⟩ := clauses_of_interfaceLaws hsub
  exact interfaceLaws_of_clauses (ruleB3_contracts d sub hc) (ruleB3_seeded d sub hs)
    (ruleB3_orderInvariant d sub ho) (ruleB3_mirrorInvariant d sub hm) (ruleB3_stable d sub hst)

theorem ruleB3_zero_interfaceLaws (sub : BlockRule.{u}) : InterfaceLaws (ruleB3 0 sub) :=
  interfaceLaws_of_pointwise_eq
    (fun k xs past i j => by simp [ruleB3])
    (fun k xs past i j => by simp [ruleB3])
    (ruleB3_interfaceLaws 0 ruleA1 ruleA1_interfaceLaws)

theorem ruleB3_localCanonical_unique (d : Nat) (sub : BlockRule.{u})
    (hd : DeterministicRule sub) (hm : MinThree sub)
    {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique (ruleB3 d sub) dir base :=
  localCanonical_exists_unique (ruleB3_det d sub hd) (ruleB3_minThree d sub hm (A := P))

theorem ruleB3_zero_localCanonical_unique (sub : BlockRule.{u})
    {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique (ruleB3 0 sub) dir base :=
  localCanonical_exists_unique (ruleB3_zero_det sub) (ruleB3_zero_minThree sub (A := P))

theorem ruleB3_zero_nonempty_iff (sub : BlockRule.{u}) {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LocalCanonicalDecomp (ruleB3 0 sub) dir base) :
    t.val.cuts ≠ [] ↔ CanSeedCenter base.items 0 = true ∨ CanSeedCenter base.items 1 = true := by
  rw [localCanonical_nonempty_iff_ends0 t]
  constructor
  · intro hne
    obtain ⟨⟨j, sc⟩, hm⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨_, _, hr⟩ := mem_ends (ruleB3 0 sub) 0 base.items hm
    simp only [ruleB3, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true] at hr
    by_cases h0 : (Center.window? base.items 0 3).isSome = true
    · exact Or.inl ((window3_isSome_iff_canSeed base.items 0).mp h0)
    · have h0f : (Center.window? base.items 0 3).isSome = false := Bool.eq_false_iff.mpr h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hr
      by_cases h1 : (Center.window? base.items 1 4).isSome = true
      · exact Or.inr ((window3_isSome_iff_canSeed base.items 1).mp h1)
      · have h1f : (Center.window? base.items 1 4).isSome = false := Bool.eq_false_iff.mpr h1
        simp [h1f] at hr
  · intro h he
    by_cases h0 : (Center.window? base.items 0 3).isSome = true
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h0
      have hlen := (window?_le_len hz).2
      have hr : (ruleB3 0 sub).rank 0 base.items [] 0 3 = some 0 := by simp [ruleB3, hz]
      have hmem : (3, 0) ∈ (ruleB3 0 sub).ends 0 base.items [] 0 :=
        ranked_mem (ruleB3 0 sub) (by omega) hlen hr
      rw [he] at hmem; simp at hmem
    · rcases h with hc0 | hc1
      · exact h0 ((window3_isSome_iff_canSeed base.items 0).mpr hc0)
      · have h1 := (window3_isSome_iff_canSeed base.items 1).mpr hc1
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h1
        have hlen := (window?_le_len hz).2
        have hr : (ruleB3 0 sub).rank 0 base.items [] 0 4 = some 0 := by
          simp [ruleB3, h0, hz]
        have hmem : (4, 0) ∈ (ruleB3 0 sub).ends 0 base.items [] 0 :=
          ranked_mem (ruleB3 0 sub) (by omega) hlen hr
        rw [he] at hmem; simp at hmem

theorem ruleB3_zero_nonempty_zigzag_iff (sub : BlockRule.{u}) {dir : CoarseDirPolicy}
    (z : Zigzag P) (t : LocalCanonicalDecomp (ruleB3 0 sub) dir z.val) :
    t.val.cuts ≠ [] ↔
      4 ≤ z.val.items.length ∨ (z.val.items.length = 3 ∧ CanSeedCenter z.val.items 0 = true) := by
  rw [ruleB3_zero_nonempty_iff sub t]
  constructor
  · rintro (h0 | h1)
    · have hw := (window3_isSome_iff_canSeed z.val.items 0).mpr h0
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hw
      have hlen := (window?_le_len hc).2
      by_cases h4 : 4 ≤ z.val.items.length
      · exact Or.inl h4
      · exact Or.inr ⟨by omega, h0⟩
    · have hw := (window3_isSome_iff_canSeed z.val.items 1).mpr h1
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hw
      exact Or.inl (window?_le_len hc).2
  · rintro (h4 | ⟨_, h0⟩)
    · exact zigzag_seed_or_next_seed z h4
    · exact Or.inl h0

end CandidateB3

section CandidateB4

variable {P : Type u} [LinearOrder P]

theorem ruleB4_det : DeterministicRule ruleB4.{u} := by
  intro A _ k xs past i
  apply det_at
  intro j l hj hl
  obtain ⟨_, hrj, _⟩ := pref_info _ hj
  obtain ⟨_, hrl, _⟩ := pref_info _ hl
  simp only [ruleB4] at hrj hrl
  cases hf : firstSeedFrom xs i with
  | none => simp [hf] at hrj
  | some s =>
    simp only [hf] at hrj hrl
    split at hrj <;> split at hrl <;> try contradiction
    rename_i h1 h2
    exact (beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm

theorem ruleB4_minThree : MinThree ruleB4.{u} := by
  intro A _ k xs past i j sc hr
  simp only [ruleB4] at hr
  cases hf : firstSeedFrom xs i with
  | none => simp [hf] at hr
  | some s =>
    simp only [hf] at hr
    split at hr
    · rename_i hj
      have hi := firstSeedFrom_info hf
      have hjeq := beq_iff_eq.mp hj
      omega
    · contradiction

theorem ruleB4_contracts : LawContracts ruleB4.{u} := by
  intro A _ k xs past i j hr
  simp only [ruleB4] at hr
  cases hf : firstSeedFrom xs i with
  | none => simp [hf] at hr
  | some s =>
    simp only [hf] at hr
    split at hr
    · rename_i hj
      have hi := firstSeedFrom_info hf
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
      have hlen := (window?_le_len hz).2
      have hjeq := beq_iff_eq.mp hj
      omega
    · simp at hr

theorem ruleB4_seeded : LawSeeded ruleB4.{u} := by
  intro A _ k xs past i j hr
  simp only [ruleB4] at hr
  cases hf : firstSeedFrom xs i with
  | none => simp [hf] at hr
  | some s =>
    simp only [hf] at hr
    split at hr
    · rename_i hj
      have hi := firstSeedFrom_info hf
      have hjeq := beq_iff_eq.mp hj
      subst hjeq
      exact ⟨by omega, any_canSeed_of_pos hi.1 (le_refl _) (canSeedCenter_of_window3 hi.2.1)⟩
    · simp at hr

theorem ruleB4_orderInvariant : LawOrderInvariant ruleB4.{u} := by
  intro A B _ _ k xs f past i j
  simp [ruleB4, firstSeedFrom_mapEmb]

theorem ruleB4_mirrorInvariant : LawMirrorInvariant ruleB4.{u} := by
  intro A _ k xs past i j
  simp [ruleB4, firstSeedFrom_dual]

theorem ruleB4_stable : LawStable ruleB4.{u} := by
  intro A _ k xs ys past i j hcf hpre
  simp only [ruleB4] at hcf
  cases hf : firstSeedFrom xs i with
  | none => simp [hf] at hcf
  | some s =>
    simp only [hf, beq_iff_eq] at hcf
    subst hcf
    have hi := firstSeedFrom_info hf
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
    have hlen := (window?_le_len hz).2
    have hfy : firstSeedFrom ys i = some s := firstSeedFrom_prefix hpre hf
    have hrx : ruleB4.rank k xs past i (s + 3) = some 0 := by simp [ruleB4, hf]
    have hry : ruleB4.rank k ys past i (s + 3) = some 0 := by simp [ruleB4, hfy]
    have huniq : ∀ (zs : List (Seg A)), firstSeedFrom zs i = some s →
        ∀ j', (ruleB4.rank k zs past i j').isSome = true → j' = s + 3 := by
      intro zs hfz j' h'
      simp only [ruleB4, hfz] at h'
      split at h'
      · rename_i hjj; exact beq_iff_eq.mp hjj
      · simp at h'
    refine ⟨by simp [hrx],
      preferred_of_unique_end ruleB4 k xs past (by omega) hlen hrx (huniq xs hf),
      by rw [hry, hrx],
      preferred_of_unique_end ruleB4 k ys past (by omega)
        (le_trans hlen hpre.length_le) hry (huniq ys hfy),
      by simp [ruleB4, hfy]⟩

theorem ruleB4_interfaceLaws : InterfaceLaws ruleB4.{u} :=
  interfaceLaws_of_clauses ruleB4_contracts ruleB4_seeded ruleB4_orderInvariant
    ruleB4_mirrorInvariant ruleB4_stable

theorem ruleB4_localCanonical_unique {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique ruleB4.{u} dir base :=
  localCanonical_exists_unique ruleB4_det (ruleB4_minThree (A := P))

theorem ruleB4_nonempty_iff {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LocalCanonicalDecomp ruleB4.{u} dir base) :
    t.val.cuts ≠ [] ↔ (firstSeedFrom base.items 0).isSome = true := by
  rw [localCanonical_nonempty_iff_ends0 t]
  constructor
  · intro hne
    obtain ⟨⟨j, sc⟩, hm⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨_, _, hr⟩ := mem_ends ruleB4 0 base.items hm
    simp only [ruleB4] at hr
    cases hf : firstSeedFrom base.items 0 with
    | none => simp [hf] at hr
    | some s => rfl
  · intro hsome he
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsome
    have hi := firstSeedFrom_info hs
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
    have hlen := (window?_le_len hz).2
    have hr : ruleB4.rank 0 base.items [] 0 (s + 3) = some 0 := by simp [ruleB4, hs]
    have hmem : (s + 3, 0) ∈ ruleB4.ends 0 base.items [] 0 :=
      ranked_mem ruleB4 (by omega) hlen hr
    rw [he] at hmem; simp at hmem

theorem ruleB4_nonempty_zigzag_iff {dir : CoarseDirPolicy}
    (z : Zigzag P) (t : LocalCanonicalDecomp ruleB4.{u} dir z.val) :
    t.val.cuts ≠ [] ↔
      4 ≤ z.val.items.length ∨ (z.val.items.length = 3 ∧ CanSeedCenter z.val.items 0 = true) :=
  (ruleB4_nonempty_iff t).trans (zigzag_firstSeedFrom_isSome_iff z)

end CandidateB4

section EmptyAndNonemptyWitnessesAB

private abbrev D0 : BlockRule := carryNineRule CarryNineParams.default

/-- 3 段无核共端折线 `1, 0, 3, 2`（全部 A0/A1/B1/B2/B3/B4 均产生空塔的共同空塔见证）。 -/
def altNoSeed3 : AltSeq Nat := ⟨segsOfPrices [1, 0, 3, 2], by decide +kernel⟩

def zigNoSeed3 : Zigzag Nat := ⟨altNoSeed3, by decide +kernel⟩

/-- 3 段成核共端折线 `0, 2, 1, 2`（全部 A0/A1/B1/B2/B3/B4 均产生非空单层塔 `[[0, 3]]` 的共同非空见证）。 -/
def altSeed3 : AltSeq Nat := ⟨segsOfPrices [0, 2, 1, 2], by decide +kernel⟩

def zigSeed3 : Zigzag Nat := ⟨altSeed3, by decide +kernel⟩

def row03_seed3 : CutChain altSeed3.items.length :=
  ⟨[0, 3], by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 候选族 A 与 B 的空塔见证（在 `zigNoSeed3` 上，且 A0/A1 在 `b10323` 上亦为空塔）与非空见证（在 `zigSeed3` 上，且 B1/B2/B3/B4 在 `b10323` 上亦非空）。 -/
theorem witnesses_empty_and_nonempty_AB :
    let tA0_e := emptyTower (ruleA0 0 D0) .firstSegment altNoSeed3
    let tA1_e := emptyTower ruleA1 .firstSegment altNoSeed3
    let tB1_e := emptyTower (ruleB1 0 D0) .firstSegment altNoSeed3
    let tB2_e := emptyTower (ruleB2 0 D0) .firstSegment altNoSeed3
    let tB3_e := emptyTower (ruleB3 0 D0) .firstSegment altNoSeed3
    let tB4_e := emptyTower ruleB4 .firstSegment altNoSeed3
    let tA0_n := mkOneRowTower (ruleA0 0 D0) .firstSegment altSeed3 row03_seed3 (by decide +kernel) (by decide +kernel)
    let tA1_n := mkOneRowTower ruleA1 .firstSegment altSeed3 row03_seed3 (by decide +kernel) (by decide +kernel)
    let tB1_n := mkOneRowTower (ruleB1 0 D0) .firstSegment altSeed3 row03_seed3 (by decide +kernel) (by decide +kernel)
    let tB2_n := mkOneRowTower (ruleB2 0 D0) .firstSegment altSeed3 row03_seed3 (by decide +kernel) (by decide +kernel)
    let tB3_n := mkOneRowTower (ruleB3 0 D0) .firstSegment altSeed3 row03_seed3 (by decide +kernel) (by decide +kernel)
    let tB4_n := mkOneRowTower ruleB4 .firstSegment altSeed3 row03_seed3 (by decide +kernel) (by decide +kernel)
    (ValidDecomp tA0_e = true ∧ IsLocalCanonical tA0_e = true ∧ tA0_e.cuts = []) ∧
    (ValidDecomp tA1_e = true ∧ IsLocalCanonical tA1_e = true ∧ tA1_e.cuts = []) ∧
    (ValidDecomp tB1_e = true ∧ IsLocalCanonical tB1_e = true ∧ tB1_e.cuts = []) ∧
    (ValidDecomp tB2_e = true ∧ IsLocalCanonical tB2_e = true ∧ tB2_e.cuts = []) ∧
    (ValidDecomp tB3_e = true ∧ IsLocalCanonical tB3_e = true ∧ tB3_e.cuts = []) ∧
    (ValidDecomp tB4_e = true ∧ IsLocalCanonical tB4_e = true ∧ tB4_e.cuts = []) ∧
    (ValidDecomp tA0_n = true ∧ IsLocalCanonical tA0_n = true ∧ tA0_n.cuts = [[0, 3]]) ∧
    (ValidDecomp tA1_n = true ∧ IsLocalCanonical tA1_n = true ∧ tA1_n.cuts = [[0, 3]]) ∧
    (ValidDecomp tB1_n = true ∧ IsLocalCanonical tB1_n = true ∧ tB1_n.cuts = [[0, 3]]) ∧
    (ValidDecomp tB2_n = true ∧ IsLocalCanonical tB2_n = true ∧ tB2_n.cuts = [[0, 3]]) ∧
    (ValidDecomp tB3_n = true ∧ IsLocalCanonical tB3_n = true ∧ tB3_n.cuts = [[0, 3]]) ∧
    (ValidDecomp tB4_n = true ∧ IsLocalCanonical tB4_n = true ∧ tB4_n.cuts = [[0, 3]]) := by
  decide +kernel

end EmptyAndNonemptyWitnessesAB

end ChanExplore.Leading2487
