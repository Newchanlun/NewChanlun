import ChanExplore.Leading2487.LawsAB

/-!
# 票 #2487 结构性质证明（候选族 C：跳过前导段但不吸收）

本模块覆盖候选 C1a（`ruleC1a`）、C1b（`ruleC1b`）、C1c（`ruleC1c`）及其全层版
C1aAll（`ruleC1aAll`）、C1bAll（`ruleC1bAll`）、C1cAll（`ruleC1cAll`）的全部结构性质：
1. 规则级确定性 `DeterministicRule`（全部成立）；
2. 合法块至少三段 `MinThree`（全部给出内核反例）；
3. 五项接口律逐条判定：
   - C1a / C1aAll：`LawContracts`、`LawOrderInvariant`、`LawMirrorInvariant`、`LawStable` 四项成立，
     唯独违反 `LawSeeded`（给出内核反例，进而违反 `InterfaceLaws`）；
   - C1b / C1bAll：`LawContracts`、`LawOrderInvariant`、`LawMirrorInvariant`、`LawStable` 四项成立，
     唯独违反 `LawSeeded`（给出内核反例，进而违反 `InterfaceLaws`）；
   - C1c / C1cAll：`LawContracts`、`LawOrderInvariant`、`LawMirrorInvariant` 三项成立，
     同时违反 `LawSeeded` 与 `LawStable`（均给出内核反例，进而违反 `InterfaceLaws`）；
4. 新规范下规范塔存在与切点唯一：
   - C1a、C1b（`d = 0` 无条件，正深度在委托子规则满足 `Det + MinThree` 下成立）、C1c（`d = 0`）均成立；
   - C1aAll、C1bAll 全层无天花板版依然因严格缩长而成立；
   - C1cAll 在长度为 1 的交替序列上不存在任何有限深度的 `LocalCanonicalDecomp`（给出内核反例）；
5. 非空性充要刻画与空塔/非空塔见证。
-/

namespace ChanExplore.Leading2487

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws

universe u

section CandidateC1a

variable {P : Type u} [LinearOrder P]

theorem ruleC1a_det (d : Nat) (sub : BlockRule.{u}) (hsub : DeterministicRule sub) :
    DeterministicRule (ruleC1a d sub) := by
  intro A _ k xs past i
  by_cases hlt : k < d
  · have hrank : ∀ j, (ruleC1a d sub).rank k xs past i j = sub.rank k xs past i j :=
      fun j => by simp [ruleC1a, hlt]
    have hends := ends_congr_of_rank_eq (ruleC1a d sub) sub k xs past i hrank
    have hpref : ∀ j, (ruleC1a d sub).preferred k xs past i j = sub.preferred k xs past i j :=
      fun j => preferred_congr_of_rank_eq (ruleC1a d sub) sub k xs past i j hrank
    simpa [hends, hpref] using hsub k xs past i
  · apply det_at
    intro j l hj hl
    obtain ⟨_, hrj, _⟩ := pref_info _ hj
    obtain ⟨_, hrl, _⟩ := pref_info _ hl
    simp only [ruleC1a, hlt, ↓reduceIte] at hrj hrl
    split at hrj
    · split at hrl
      · by_cases hw : (Center.window? xs i (i + 3)).isSome = true
        · simp only [hw, ↓reduceIte] at hrj hrl
          split at hrj <;> split at hrl <;> try contradiction
          rename_i h1 h2; exact (beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm
        · have hwf : (Center.window? xs i (i + 3)).isSome = false := Bool.eq_false_iff.mpr hw
          simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hrj hrl
          by_cases h3 : i + 3 ≤ xs.length
          · simp only [h3, ↓reduceIte] at hrj hrl
            split at hrj <;> split at hrl <;> try contradiction
            rename_i h1 h2; exact (beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm
          · simp [h3] at hrj
      · contradiction
    · contradiction

theorem ruleC1a_zero_det (sub : BlockRule.{u}) : DeterministicRule (ruleC1a 0 sub) :=
  det_of_pointwise_eq (fun k xs past i j => by simp [ruleC1a]) (ruleC1a_det 0 ruleA1 ruleA1_det)

/-- 候选 C1a 违反 `MinThree`（在 `b10323` 处 `(0, 1)` 获评 `some 0`）。 -/
theorem ruleC1a_not_minThree (sub : BlockRule.{0}) : ¬ MinThree (ruleC1a 0 sub) := by
  intro hm
  have hr : (ruleC1a 0 sub).rank 0 b10323.val.items [] 0 1 = some 0 := by
    have h0 : (Center.window? b10323.val.items 0 3).isSome = false := by decide +kernel
    have hlen : 0 + 3 ≤ b10323.val.items.length := by decide +kernel
    simp [ruleC1a, h0, hlen]
  have h3 := hm 0 b10323.val.items [] 0 1 0 hr
  omega

/-- 候选 C1a 违反 `LawSeeded`（进而违反五项 `InterfaceLaws`）。 -/
theorem ruleC1a_not_seeded (sub : BlockRule.{0}) : ¬ LawSeeded (ruleC1a 0 sub) := by
  intro hs
  have hr : (ruleC1a 0 sub).rank 0 b10323.val.items [] 0 1 = some 0 := by
    have h0 : (Center.window? b10323.val.items 0 3).isSome = false := by decide +kernel
    have hlen : 0 + 3 ≤ b10323.val.items.length := by decide +kernel
    simp [ruleC1a, h0, hlen]
  have h3 := (hs 0 b10323.val.items [] 0 1 (by simp [hr])).1
  omega

theorem ruleC1a_not_interfaceLaws (sub : BlockRule.{0}) : ¬ InterfaceLaws (ruleC1a 0 sub) :=
  fun hl => ruleC1a_not_seeded sub (clauses_of_interfaceLaws hl).2.1

theorem ruleC1a_contracts (d : Nat) (sub : BlockRule.{u}) (hsub : LawContracts sub) :
    LawContracts (ruleC1a d sub) := by
  intro A _ k xs past i j hr
  simp only [ruleC1a] at hr
  split at hr
  · exact hsub k xs past i j hr
  · split at hr
    · split at hr
      · rename_i hw
        split at hr
        · rename_i hj
          obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
          have hlen := (window?_le_len hz).2
          have hjeq := beq_iff_eq.mp hj; omega
        · simp at hr
      · split at hr
        · rename_i h3
          split at hr
          · rename_i hj; have hjeq := beq_iff_eq.mp hj; omega
          · simp at hr
        · simp at hr
    · simp at hr

theorem ruleC1a_orderInvariant (d : Nat) (sub : BlockRule.{u}) (hsub : LawOrderInvariant sub) :
    LawOrderInvariant (ruleC1a d sub) := by
  intro A B _ _ k xs f past i j
  by_cases hlt : k < d
  · simpa [ruleC1a, hlt] using hsub k xs f past i j
  · simp [ruleC1a, hlt, window?_mapEmb]

theorem ruleC1a_mirrorInvariant (d : Nat) (sub : BlockRule.{u}) (hsub : LawMirrorInvariant sub) :
    LawMirrorInvariant (ruleC1a d sub) := by
  intro A _ k xs past i j
  by_cases hlt : k < d
  · simpa [ruleC1a, hlt] using hsub k xs past i j
  · simp [ruleC1a, hlt, window?_dual]

/-- 候选 C1a 满足已确认前缀稳定律 `LawStable`（因为切 `[i, i + 1)` 要求 `i + 3 ≤ xs.length`，
延拓后 `[i, i + 3)` 仍不成核且长度条件仍成立）。 -/
theorem ruleC1a_stable (d : Nat) (sub : BlockRule.{u}) (hsub : LawStable sub) :
    LawStable (ruleC1a d sub) := by
  intro A _ k xs ys past i j hcf hpre
  by_cases hlt : k < d
  · have hrank_x : ∀ j', (ruleC1a d sub).rank k xs past i j' = sub.rank k xs past i j' :=
      fun j' => by simp [ruleC1a, hlt]
    have hrank_y : ∀ j', (ruleC1a d sub).rank k ys past i j' = sub.rank k ys past i j' :=
      fun j' => by simp [ruleC1a, hlt]
    have hpref_x := preferred_congr_of_rank_eq (ruleC1a d sub) sub k xs past i j hrank_x
    have hpref_y := preferred_congr_of_rank_eq (ruleC1a d sub) sub k ys past i j hrank_y
    simp only [ruleC1a, hlt, ↓reduceIte] at hcf
    rw [hrank_x j, hrank_y j, hpref_x, hpref_y]
    have hcfy : (ruleC1a d sub).confirmed k ys past i j = sub.confirmed k ys past i j := by
      simp [ruleC1a, hlt]
    rw [hcfy]
    exact hsub k xs ys past i j hcf hpre
  · simp only [ruleC1a, hlt, ↓reduceIte] at hcf
    by_cases heq : k = d
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte] at hcf
      by_cases hw : (Center.window? xs i (i + 3)).isSome = true
      · simp only [hw, ↓reduceIte, beq_iff_eq] at hcf
        subst hcf
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
        have hlen := (window?_le_len hz).2
        have hwy : Center.window? ys i (i + 3) = some z := by rw [window?_prefix hpre hlen, hz]
        have hrx : (ruleC1a k sub).rank k xs past i (i + 3) = some 0 := by simp [ruleC1a, hz]
        have hry : (ruleC1a k sub).rank k ys past i (i + 3) = some 0 := by simp [ruleC1a, hwy]
        have huniq : ∀ (zs : List (Seg A)), (Center.window? zs i (i + 3)).isSome = true →
            ∀ j', ((ruleC1a k sub).rank k zs past i j').isSome = true → j' = i + 3 := by
          intro zs hzw j' h'
          simp only [ruleC1a, lt_irrefl, ↓reduceIte, beq_self_eq_true, hzw] at h'
          split at h'
          · rename_i hjj; exact beq_iff_eq.mp hjj
          · simp at h'
        refine ⟨by simp [hrx],
          preferred_of_unique_end (ruleC1a k sub) k xs past (by omega) hlen hrx (huniq xs hw),
          by rw [hry, hrx],
          preferred_of_unique_end (ruleC1a k sub) k ys past (by omega)
            (le_trans hlen hpre.length_le) hry (huniq ys (by simp [hwy])),
          by simp [ruleC1a, hwy]⟩
      · have hwf : (Center.window? xs i (i + 3)).isSome = false := Bool.eq_false_iff.mpr hw
        simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hcf
        by_cases h3 : i + 3 ≤ xs.length
        · simp only [h3, ↓reduceIte, beq_iff_eq] at hcf
          subst hcf
          have hwy : (Center.window? ys i (i + 3)).isSome = false := by
            rw [window?_prefix hpre h3]; exact hwf
          have h3y : i + 3 ≤ ys.length := le_trans h3 hpre.length_le
          have hrx : (ruleC1a k sub).rank k xs past i (i + 1) = some 0 := by
            simp [ruleC1a, hwf, h3]
          have hry : (ruleC1a k sub).rank k ys past i (i + 1) = some 0 := by
            simp [ruleC1a, hwy, h3y]
          have huniq : ∀ (zs : List (Seg A)),
              (Center.window? zs i (i + 3)).isSome = false → i + 3 ≤ zs.length →
              ∀ j', ((ruleC1a k sub).rank k zs past i j').isSome = true → j' = i + 1 := by
            intro zs hzw hz3 j' h'
            simp only [ruleC1a, lt_irrefl, ↓reduceIte, beq_self_eq_true, hzw,
              Bool.false_eq_true, hz3] at h'
            split at h'
            · rename_i hjj; exact beq_iff_eq.mp hjj
            · simp at h'
          refine ⟨by simp [hrx],
            preferred_of_unique_end (ruleC1a k sub) k xs past (by omega) (by omega) hrx
              (huniq xs hwf h3),
            by rw [hry, hrx],
            preferred_of_unique_end (ruleC1a k sub) k ys past (by omega) (by omega) hry
              (huniq ys hwy h3y),
            by simp [ruleC1a, hwy, h3y]⟩
        · simp [h3] at hcf
    · have hne : (k == d) = false := beq_false_of_ne heq
      simp [hne] at hcf

/-- 候选 C1a 新规范下存在且切点唯一（对正深度委托满足 `Det + MinThree` 的子规则；`d = 0` 无条件）。 -/
theorem ruleC1a_localCanonical_unique (d : Nat) (sub : BlockRule.{u})
    (hd : DeterministicRule sub) (hm : MinThree sub)
    {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique (ruleC1a d sub) dir base := by
  apply localCanonical_exists_unique_of_shrink (ruleC1a_det d sub hd)
  intro k xs j js w
  by_cases hlt : k < d
  · left
    have hstep3 : ∀ p a b sc, (ruleC1a d sub).rank k xs p a b = some sc → a + 3 ≤ b := by
      intro p a b sc hr
      simp only [ruleC1a, hlt, ↓reduceIte] at hr
      exact hm k xs p a b sc hr
    have hsz := walk_size (ruleC1a d sub) k xs w hstep3 (Nat.zero_le _)
    simp at hsz ⊢; omega
  · right
    intro ys
    unfold BlockRule.ends
    apply List.filterMap_eq_nil_iff.mpr
    intro n _
    have hnotlt : ¬ (k + 1 < d) := by omega
    have hne : k + 1 ≠ d := by omega
    simp [ruleC1a, hnotlt, hne]

theorem ruleC1a_zero_localCanonical_unique (sub : BlockRule.{u})
    {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique (ruleC1a 0 sub) dir base := by
  apply localCanonical_exists_unique_of_shrink (ruleC1a_zero_det sub)
  intro k xs j js _
  right
  intro ys
  unfold BlockRule.ends
  apply List.filterMap_eq_nil_iff.mpr
  intro n _
  simp [ruleC1a]

/-- 候选 C1a（`atDepth = 0`）非空性充要刻画：规范塔非空当且仅当输入长度至少 3（即使全不成核亦切前导）。 -/
theorem ruleC1a_zero_nonempty_iff (sub : BlockRule.{u}) {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LocalCanonicalDecomp (ruleC1a 0 sub) dir base) :
    t.val.cuts ≠ [] ↔ 3 ≤ base.items.length := by
  rw [localCanonical_nonempty_iff_ends0 t]
  constructor
  · intro hne
    obtain ⟨⟨j, sc⟩, hm⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨_, _, hr⟩ := mem_ends (ruleC1a 0 sub) 0 base.items hm
    simp only [ruleC1a, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true] at hr
    split at hr
    · rename_i hw
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
      have := (window?_le_len hz).2; omega
    · split at hr
      · rename_i h3; omega
      · contradiction
  · intro h3 he
    by_cases hw : (Center.window? base.items 0 3).isSome = true
    · have hr : (ruleC1a 0 sub).rank 0 base.items [] 0 3 = some 0 := by simp [ruleC1a, hw]
      have hmem : (3, 0) ∈ (ruleC1a 0 sub).ends 0 base.items [] 0 :=
        ranked_mem (ruleC1a 0 sub) (by omega) h3 hr
      rw [he] at hmem; simp at hmem
    · have hwf : (Center.window? base.items 0 3).isSome = false := Bool.eq_false_iff.mpr hw
      have hr : (ruleC1a 0 sub).rank 0 base.items [] 0 1 = some 0 := by
        simp [ruleC1a, hwf, show 0 + 3 ≤ base.items.length by omega]
      have hmem : (1, 0) ∈ (ruleC1a 0 sub).ends 0 base.items [] 0 :=
        ranked_mem (ruleC1a 0 sub) (by omega) (by omega) hr
      rw [he] at hmem; simp at hmem

end CandidateC1a

section CandidateC1b

variable {P : Type u} [LinearOrder P]

theorem ruleC1b_det (d : Nat) (sub : BlockRule.{u}) (hsub : DeterministicRule sub) :
    DeterministicRule (ruleC1b d sub) := by
  intro A _ k xs past i
  by_cases hlt : k < d
  · have hrank : ∀ j, (ruleC1b d sub).rank k xs past i j = sub.rank k xs past i j :=
      fun j => by simp [ruleC1b, hlt]
    have hends := ends_congr_of_rank_eq (ruleC1b d sub) sub k xs past i hrank
    have hpref : ∀ j, (ruleC1b d sub).preferred k xs past i j = sub.preferred k xs past i j :=
      fun j => preferred_congr_of_rank_eq (ruleC1b d sub) sub k xs past i j hrank
    simpa [hends, hpref] using hsub k xs past i
  · apply det_at
    intro j l hj hl
    obtain ⟨_, hrj, _⟩ := pref_info _ hj
    obtain ⟨_, hrl, _⟩ := pref_info _ hl
    simp only [ruleC1b, hlt, ↓reduceIte] at hrj hrl
    split at hrj
    · split at hrl
      · cases hf : firstSeedFrom xs i with
        | none => simp [hf] at hrj
        | some s =>
          simp only [hf] at hrj hrl
          by_cases hsi : s = i
          · simp only [hsi, beq_self_eq_true, ↓reduceIte] at hrj hrl
            split at hrj <;> split at hrl <;> try contradiction
            rename_i h1 h2; exact (beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm
          · have hne : (s == i) = false := beq_false_of_ne hsi
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at hrj hrl
            split at hrj <;> split at hrl <;> try contradiction
            rename_i h1 h2; exact (beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm
      · contradiction
    · contradiction

theorem ruleC1b_zero_det (sub : BlockRule.{u}) : DeterministicRule (ruleC1b 0 sub) :=
  det_of_pointwise_eq (fun k xs past i j => by simp [ruleC1b]) (ruleC1b_det 0 ruleA1 ruleA1_det)

theorem ruleC1b_not_minThree (sub : BlockRule.{0}) : ¬ MinThree (ruleC1b 0 sub) := by
  intro hm
  have hr : (ruleC1b 0 sub).rank 0 b10323.val.items [] 0 1 = some 0 := by
    have hf : firstSeedFrom b10323.val.items 0 = some 1 := by decide +kernel
    simp [ruleC1b, hf]
  have h3 := hm 0 b10323.val.items [] 0 1 0 hr
  omega

theorem ruleC1b_not_seeded (sub : BlockRule.{0}) : ¬ LawSeeded (ruleC1b 0 sub) := by
  intro hs
  have hr : (ruleC1b 0 sub).rank 0 b10323.val.items [] 0 1 = some 0 := by
    have hf : firstSeedFrom b10323.val.items 0 = some 1 := by decide +kernel
    simp [ruleC1b, hf]
  have h3 := (hs 0 b10323.val.items [] 0 1 (by simp [hr])).1
  omega

theorem ruleC1b_not_interfaceLaws (sub : BlockRule.{0}) : ¬ InterfaceLaws (ruleC1b 0 sub) :=
  fun hl => ruleC1b_not_seeded sub (clauses_of_interfaceLaws hl).2.1

theorem ruleC1b_contracts (d : Nat) (sub : BlockRule.{u}) (hsub : LawContracts sub) :
    LawContracts (ruleC1b d sub) := by
  intro A _ k xs past i j hr
  simp only [ruleC1b] at hr
  split at hr
  · exact hsub k xs past i j hr
  · split at hr
    · cases hf : firstSeedFrom xs i with
      | none => simp [hf] at hr
      | some s =>
        simp only [hf] at hr
        have hi := firstSeedFrom_info hf
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
        have hlen := (window?_le_len hz).2
        by_cases hsi : s = i
        · simp only [hsi, beq_self_eq_true, ↓reduceIte] at hr
          split at hr
          · rename_i hj; have := beq_iff_eq.mp hj; omega
          · simp at hr
        · have hne : (s == i) = false := beq_false_of_ne hsi
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hr
          split at hr
          · rename_i hj; have := beq_iff_eq.mp hj; omega
          · simp at hr
    · simp at hr

theorem ruleC1b_orderInvariant (d : Nat) (sub : BlockRule.{u}) (hsub : LawOrderInvariant sub) :
    LawOrderInvariant (ruleC1b d sub) := by
  intro A B _ _ k xs f past i j
  by_cases hlt : k < d
  · simpa [ruleC1b, hlt] using hsub k xs f past i j
  · simp [ruleC1b, hlt, firstSeedFrom_mapEmb]

theorem ruleC1b_mirrorInvariant (d : Nat) (sub : BlockRule.{u}) (hsub : LawMirrorInvariant sub) :
    LawMirrorInvariant (ruleC1b d sub) := by
  intro A _ k xs past i j
  by_cases hlt : k < d
  · simpa [ruleC1b, hlt] using hsub k xs past i j
  · simp [ruleC1b, hlt, firstSeedFrom_dual]

theorem ruleC1b_stable (d : Nat) (sub : BlockRule.{u}) (hsub : LawStable sub) :
    LawStable (ruleC1b d sub) := by
  intro A _ k xs ys past i j hcf hpre
  by_cases hlt : k < d
  · have hrank_x : ∀ j', (ruleC1b d sub).rank k xs past i j' = sub.rank k xs past i j' :=
      fun j' => by simp [ruleC1b, hlt]
    have hrank_y : ∀ j', (ruleC1b d sub).rank k ys past i j' = sub.rank k ys past i j' :=
      fun j' => by simp [ruleC1b, hlt]
    have hpref_x := preferred_congr_of_rank_eq (ruleC1b d sub) sub k xs past i j hrank_x
    have hpref_y := preferred_congr_of_rank_eq (ruleC1b d sub) sub k ys past i j hrank_y
    simp only [ruleC1b, hlt, ↓reduceIte] at hcf
    rw [hrank_x j, hrank_y j, hpref_x, hpref_y]
    have hcfy : (ruleC1b d sub).confirmed k ys past i j = sub.confirmed k ys past i j := by
      simp [ruleC1b, hlt]
    rw [hcfy]
    exact hsub k xs ys past i j hcf hpre
  · simp only [ruleC1b, hlt, ↓reduceIte] at hcf
    by_cases heq : k = d
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte] at hcf
      cases hf : firstSeedFrom xs i with
      | none => simp [hf] at hcf
      | some s =>
        simp only [hf] at hcf
        have hi := firstSeedFrom_info hf
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
        have hlen := (window?_le_len hz).2
        have hfy : firstSeedFrom ys i = some s := firstSeedFrom_prefix hpre hf
        by_cases hsi : s = i
        · subst hsi
          simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hcf
          subst hcf
          have hrx : (ruleC1b k sub).rank k xs past s (s + 3) = some 0 := by simp [ruleC1b, hf]
          have hry : (ruleC1b k sub).rank k ys past s (s + 3) = some 0 := by simp [ruleC1b, hfy]
          have huniq : ∀ (zs : List (Seg A)), firstSeedFrom zs s = some s →
              ∀ j', ((ruleC1b k sub).rank k zs past s j').isSome = true → j' = s + 3 := by
            intro zs hfz j' h'
            simp only [ruleC1b, lt_irrefl, ↓reduceIte, beq_self_eq_true, hfz] at h'
            split at h'
            · rename_i hjj; exact beq_iff_eq.mp hjj
            · simp at h'
          refine ⟨by simp [hrx],
            preferred_of_unique_end (ruleC1b k sub) k xs past (by omega) hlen hrx (huniq xs hf),
            by rw [hry, hrx],
            preferred_of_unique_end (ruleC1b k sub) k ys past (by omega)
              (le_trans hlen hpre.length_le) hry (huniq ys hfy),
            by simp [ruleC1b, hfy]⟩
        · have hne : (s == i) = false := beq_false_of_ne hsi
          simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hcf
          subst j
          have hrx : (ruleC1b k sub).rank k xs past i s = some 0 := by
            simp [ruleC1b, hf, hsi]
          have hry : (ruleC1b k sub).rank k ys past i s = some 0 := by
            simp [ruleC1b, hfy, hsi]
          have huniq : ∀ (zs : List (Seg A)), firstSeedFrom zs i = some s →
              ∀ j', ((ruleC1b k sub).rank k zs past i j').isSome = true → j' = s := by
            intro zs hfz j' h'
            simp only [ruleC1b, lt_irrefl, ↓reduceIte, beq_self_eq_true, hfz, hne,
              Bool.false_eq_true] at h'
            split at h'
            · rename_i hjj; exact beq_iff_eq.mp hjj
            · simp at h'
          refine ⟨by simp [hrx],
            preferred_of_unique_end (ruleC1b k sub) k xs past (by omega) (by omega) hrx (huniq xs hf),
            by rw [hry, hrx],
            preferred_of_unique_end (ruleC1b k sub) k ys past (by omega)
              (le_trans (by omega) hpre.length_le) hry (huniq ys hfy),
            by simp [ruleC1b, hfy, hsi]⟩
    · have hne : (k == d) = false := beq_false_of_ne heq
      simp [hne] at hcf

theorem ruleC1b_localCanonical_unique (d : Nat) (sub : BlockRule.{u})
    (hd : DeterministicRule sub) (hm : MinThree sub)
    {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique (ruleC1b d sub) dir base := by
  apply localCanonical_exists_unique_of_shrink (ruleC1b_det d sub hd)
  intro k xs j js w
  by_cases hlt : k < d
  · left
    have hstep3 : ∀ p a b sc, (ruleC1b d sub).rank k xs p a b = some sc → a + 3 ≤ b := by
      intro p a b sc hr
      simp only [ruleC1b, hlt, ↓reduceIte] at hr
      exact hm k xs p a b sc hr
    have hsz := walk_size (ruleC1b d sub) k xs w hstep3 (Nat.zero_le _)
    simp at hsz ⊢; omega
  · right
    intro ys
    unfold BlockRule.ends
    apply List.filterMap_eq_nil_iff.mpr
    intro n _
    have hnotlt : ¬ (k + 1 < d) := by omega
    have hne : k + 1 ≠ d := by omega
    simp [ruleC1b, hnotlt, hne]

theorem ruleC1b_zero_localCanonical_unique (sub : BlockRule.{u})
    {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique (ruleC1b 0 sub) dir base := by
  apply localCanonical_exists_unique_of_shrink (ruleC1b_zero_det sub)
  intro k xs j js _
  right
  intro ys
  unfold BlockRule.ends
  apply List.filterMap_eq_nil_iff.mpr
  intro n _
  simp [ruleC1b]

theorem ruleC1b_zero_nonempty_iff (sub : BlockRule.{u}) {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LocalCanonicalDecomp (ruleC1b 0 sub) dir base) :
    t.val.cuts ≠ [] ↔ (firstSeedFrom base.items 0).isSome = true := by
  rw [localCanonical_nonempty_iff_ends0 t]
  constructor
  · intro hne
    obtain ⟨⟨j, sc⟩, hm⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨_, _, hr⟩ := mem_ends (ruleC1b 0 sub) 0 base.items hm
    simp only [ruleC1b, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true] at hr
    cases hf : firstSeedFrom base.items 0 with
    | none => simp [hf] at hr
    | some s => rfl
  · intro hsome he
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsome
    have hi := firstSeedFrom_info hs
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
    have hlen := (window?_le_len hz).2
    by_cases hs0 : s = 0
    · subst hs0
      have hr : (ruleC1b 0 sub).rank 0 base.items [] 0 3 = some 0 := by simp [ruleC1b, hs]
      have hmem : (3, 0) ∈ (ruleC1b 0 sub).ends 0 base.items [] 0 :=
        ranked_mem (ruleC1b 0 sub) (by omega) hlen hr
      rw [he] at hmem; simp at hmem
    · have hr : (ruleC1b 0 sub).rank 0 base.items [] 0 s = some 0 := by simp [ruleC1b, hs, hs0]
      have hmem : (s, 0) ∈ (ruleC1b 0 sub).ends 0 base.items [] 0 :=
        ranked_mem (ruleC1b 0 sub) (by omega) (by omega) hr
      rw [he] at hmem; simp at hmem

end CandidateC1b

section CandidateC1c

variable {P : Type u} [LinearOrder P]

theorem ruleC1c_det (d : Nat) (sub : BlockRule.{u}) (hsub : DeterministicRule sub) :
    DeterministicRule (ruleC1c d sub) := by
  intro A _ k xs past i
  by_cases hlt : k < d
  · have hrank : ∀ j, (ruleC1c d sub).rank k xs past i j = sub.rank k xs past i j :=
      fun j => by simp [ruleC1c, hlt]
    have hends := ends_congr_of_rank_eq (ruleC1c d sub) sub k xs past i hrank
    have hpref : ∀ j, (ruleC1c d sub).preferred k xs past i j = sub.preferred k xs past i j :=
      fun j => preferred_congr_of_rank_eq (ruleC1c d sub) sub k xs past i j hrank
    simpa [hends, hpref] using hsub k xs past i
  · apply det_at
    intro j l hj hl
    obtain ⟨_, hrj, _⟩ := pref_info _ hj
    obtain ⟨_, hrl, _⟩ := pref_info _ hl
    simp only [ruleC1c, hlt, ↓reduceIte] at hrj hrl
    split at hrj
    · split at hrl
      · by_cases hw : (Center.window? xs i (i + 3)).isSome = true
        · simp only [hw, ↓reduceIte] at hrj hrl
          split at hrj <;> split at hrl <;> try contradiction
          rename_i h1 h2; exact (beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm
        · have hwf : (Center.window? xs i (i + 3)).isSome = false := Bool.eq_false_iff.mpr hw
          simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hrj hrl
          by_cases h1 : i < xs.length
          · simp only [h1, ↓reduceIte] at hrj hrl
            split at hrj <;> split at hrl <;> try contradiction
            rename_i a b; exact (beq_iff_eq.mp a).trans (beq_iff_eq.mp b).symm
          · simp [h1] at hrj
      · contradiction
    · contradiction

theorem ruleC1c_zero_det (sub : BlockRule.{u}) : DeterministicRule (ruleC1c 0 sub) :=
  det_of_pointwise_eq (fun k xs past i j => by simp [ruleC1c]) (ruleC1c_det 0 ruleA1 ruleA1_det)

theorem ruleC1c_contracts (d : Nat) (sub : BlockRule.{u}) (hsub : LawContracts sub) :
    LawContracts (ruleC1c d sub) := by
  intro A _ k xs past i j hr
  simp only [ruleC1c] at hr
  split at hr
  · exact hsub k xs past i j hr
  · split at hr
    · split at hr
      · rename_i hw
        split at hr
        · rename_i hj
          obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
          have hlen := (window?_le_len hz).2
          have := beq_iff_eq.mp hj; omega
        · simp at hr
      · split at hr
        · rename_i hlt_len
          split at hr
          · rename_i hj; have := beq_iff_eq.mp hj; omega
          · simp at hr
        · simp at hr
    · simp at hr

theorem ruleC1c_orderInvariant (d : Nat) (sub : BlockRule.{u}) (hsub : LawOrderInvariant sub) :
    LawOrderInvariant (ruleC1c d sub) := by
  intro A B _ _ k xs f past i j
  by_cases hlt : k < d
  · simpa [ruleC1c, hlt] using hsub k xs f past i j
  · simp [ruleC1c, hlt, window?_mapEmb]

theorem ruleC1c_mirrorInvariant (d : Nat) (sub : BlockRule.{u}) (hsub : LawMirrorInvariant sub) :
    LawMirrorInvariant (ruleC1c d sub) := by
  intro A _ k xs past i j
  by_cases hlt : k < d
  · simpa [ruleC1c, hlt] using hsub k xs past i j
  · simp [ruleC1c, hlt, window?_dual]

theorem ruleC1c_not_minThree (sub : BlockRule.{0}) : ¬ MinThree (ruleC1c 0 sub) := by
  intro hm
  have hr : (ruleC1c 0 sub).rank 0 b10323.val.items [] 0 1 = some 0 := by
    have h0 : (Center.window? b10323.val.items 0 3).isSome = false := by decide +kernel
    have hlen : 0 < b10323.val.items.length := by decide +kernel
    simp [ruleC1c, h0, hlen]
  have h3 := hm 0 b10323.val.items [] 0 1 0 hr
  omega

theorem ruleC1c_not_seeded (sub : BlockRule.{0}) : ¬ LawSeeded (ruleC1c 0 sub) := by
  intro hs
  have hr : (ruleC1c 0 sub).rank 0 b10323.val.items [] 0 1 = some 0 := by
    have h0 : (Center.window? b10323.val.items 0 3).isSome = false := by decide +kernel
    have hlen : 0 < b10323.val.items.length := by decide +kernel
    simp [ruleC1c, h0, hlen]
  have h3 := (hs 0 b10323.val.items [] 0 1 (by simp [hr])).1
  omega

/-- 候选 C1c 违反已确认前缀稳定律 `LawStable`：
在 2 段前缀 `[0, 2], [1, 2]` 上立切并确认 `[0, 1)`，但延拓第 3 段 `[1, 2]` 成核后，
原块 `[0, 1)` 在延拓上变为 `none`（被 `[0, 3)` 取代）。 -/
theorem ruleC1c_not_stable (sub : BlockRule.{0}) : ¬ LawStable (ruleC1c 0 sub) := by
  intro hst
  let xs : List (Seg Nat) := segsOfPrices [0, 2, 1]
  let ys : List (Seg Nat) := segsOfPrices [0, 2, 1, 2]
  have hpre : xs <+: ys := by
    refine ⟨[mkSeg 2 .up 1 2 (by omega)], ?_⟩
    decide +kernel
  have hcf : (ruleC1c 0 sub).confirmed 0 xs [] 0 1 = true := by
    have h0 : (Center.window? xs 0 3).isSome = false := by decide +kernel
    have hlen : 0 < xs.length := by decide +kernel
    simp [ruleC1c, h0, hlen]
  have hres := hst 0 xs ys [] 0 1 hcf hpre
  have hrx : (ruleC1c 0 sub).rank 0 xs [] 0 1 = some 0 := by
    have h0 : (Center.window? xs 0 3).isSome = false := by decide +kernel
    have hlen : 0 < xs.length := by decide +kernel
    simp [ruleC1c, h0, hlen]
  have hry : (ruleC1c 0 sub).rank 0 ys [] 0 1 = none := by
    have h0 : (Center.window? ys 0 3).isSome = true := by decide +kernel
    simp [ruleC1c, h0]
  have heq := hres.2.2.1
  rw [hry, hrx] at heq
  contradiction

theorem ruleC1c_not_interfaceLaws (sub : BlockRule.{0}) : ¬ InterfaceLaws (ruleC1c 0 sub) :=
  fun hl => ruleC1c_not_seeded sub (clauses_of_interfaceLaws hl).2.1

theorem ruleC1c_zero_localCanonical_unique (sub : BlockRule.{u})
    {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique (ruleC1c 0 sub) dir base := by
  apply localCanonical_exists_unique_of_shrink (ruleC1c_zero_det sub)
  intro k xs j js _
  right
  intro ys
  unfold BlockRule.ends
  apply List.filterMap_eq_nil_iff.mpr
  intro n _
  simp [ruleC1c]

theorem ruleC1c_zero_nonempty_iff (sub : BlockRule.{u}) {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LocalCanonicalDecomp (ruleC1c 0 sub) dir base) :
    t.val.cuts ≠ [] ↔ 1 ≤ base.items.length := by
  rw [localCanonical_nonempty_iff_ends0 t]
  constructor
  · intro hne
    obtain ⟨⟨j, sc⟩, hm⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨hij, hjle, _⟩ := mem_ends (ruleC1c 0 sub) 0 base.items hm
    omega
  · intro h1 he
    by_cases hw : (Center.window? base.items 0 3).isSome = true
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
      have hlen := (window?_le_len hz).2
      have hr : (ruleC1c 0 sub).rank 0 base.items [] 0 3 = some 0 := by simp [ruleC1c, hw]
      have hmem : (3, 0) ∈ (ruleC1c 0 sub).ends 0 base.items [] 0 :=
        ranked_mem (ruleC1c 0 sub) (by omega) hlen hr
      rw [he] at hmem; simp at hmem
    · have hwf : (Center.window? base.items 0 3).isSome = false := Bool.eq_false_iff.mpr hw
      have hr : (ruleC1c 0 sub).rank 0 base.items [] 0 1 = some 0 := by
        simp [ruleC1c, hwf, show 0 < base.items.length by omega]
      have hmem : (1, 0) ∈ (ruleC1c 0 sub).ends 0 base.items [] 0 :=
        ranked_mem (ruleC1c 0 sub) (by omega) h1 hr
      rw [he] at hmem; simp at hmem

end CandidateC1c

section AllLevelsC

variable {P : Type u} [LinearOrder P]

/-- 候选 C1a 全层版规则级确定性。 -/
theorem ruleC1aAll_det : DeterministicRule ruleC1aAll.{u} := by
  intro A _ k xs past i
  apply det_at
  intro j l hj hl
  obtain ⟨_, hrj, _⟩ := pref_info _ hj
  obtain ⟨_, hrl, _⟩ := pref_info _ hl
  simp only [ruleC1aAll] at hrj hrl
  by_cases hw : (Center.window? xs i (i + 3)).isSome = true
  · simp only [hw, ↓reduceIte] at hrj hrl
    split at hrj <;> split at hrl <;> try contradiction
    rename_i h1 h2; exact (beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm
  · have hwf : (Center.window? xs i (i + 3)).isSome = false := Bool.eq_false_iff.mpr hw
    simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hrj hrl
    by_cases h3 : i + 3 ≤ xs.length
    · simp only [h3, ↓reduceIte] at hrj hrl
      split at hrj <;> split at hrl <;> try contradiction
      rename_i h1 h2; exact (beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm
    · simp [h3] at hrj

theorem ruleC1aAll_not_minThree : ¬ MinThree ruleC1aAll.{0} := by
  intro hm
  have hr : ruleC1aAll.rank 0 b10323.val.items [] 0 1 = some 0 := by decide +kernel
  have h3 := hm 0 b10323.val.items [] 0 1 0 hr
  omega

theorem ruleC1aAll_not_seeded : ¬ LawSeeded ruleC1aAll.{0} := by
  intro hs
  have hr : ruleC1aAll.rank 0 b10323.val.items [] 0 1 = some 0 := by decide +kernel
  have h3 := (hs 0 b10323.val.items [] 0 1 (by simp [hr])).1
  omega

theorem ruleC1aAll_not_interfaceLaws : ¬ InterfaceLaws ruleC1aAll.{0} :=
  fun hl => ruleC1aAll_not_seeded (clauses_of_interfaceLaws hl).2.1

/-- C1aAll 行走步数界：因每步要求 `i + 3 ≤ xs.length`，任意非空行走必有 `i + tail.length + 2 ≤ xs.length`。 -/
private theorem ruleC1aAll_walk_shrink {k : Nat} {xs : List (Seg P)} {p : List Nat} {i : Nat}
    {tail : List Nat} (w : Walk ruleC1aAll k xs p i tail) (hne : tail ≠ []) :
    i + tail.length + 2 ≤ xs.length := by
  induction w with
  | stop => contradiction
  | @step p i j js hwin wtail ih =>
    obtain ⟨sc, hmem⟩ := winner_mem ruleC1aAll k xs hwin
    obtain ⟨hij, _, hr⟩ := mem_ends ruleC1aAll k xs hmem
    have h3 : i + 3 ≤ xs.length := by
      simp only [ruleC1aAll] at hr
      split at hr
      · rename_i hw
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
        exact (window?_le_len hz).2
      · split at hr
        · rename_i hle; exact hle
        · contradiction
    cases js with
    | nil => simp; omega
    | cons j2 rest =>
      have hsub := ih (by simp)
      simp only [List.length_cons] at hsub ⊢
      omega

/-- 候选 C1a 全层版虽违反 `MinThree`，但因严格缩长仍对任意 `AltSeq` 存在唯一规范塔。 -/
theorem ruleC1aAll_localCanonical_unique {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique ruleC1aAll.{u} dir base := by
  apply localCanonical_exists_unique_of_shrink ruleC1aAll_det
  intro k xs j js w
  left
  have h := ruleC1aAll_walk_shrink w (by simp)
  omega

theorem ruleC1aAll_nonempty_iff {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LocalCanonicalDecomp ruleC1aAll.{u} dir base) :
    t.val.cuts ≠ [] ↔ 3 ≤ base.items.length := by
  rw [localCanonical_nonempty_iff_ends0 t]
  constructor
  · intro hne
    obtain ⟨⟨j, sc⟩, hm⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨_, _, hr⟩ := mem_ends ruleC1aAll 0 base.items hm
    simp only [ruleC1aAll] at hr
    split at hr
    · rename_i hw
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
      have := (window?_le_len hz).2; omega
    · split at hr
      · rename_i h3; omega
      · contradiction
  · intro h3 he
    by_cases hw : (Center.window? base.items 0 3).isSome = true
    · have hr : ruleC1aAll.rank 0 base.items [] 0 3 = some 0 := by simp [ruleC1aAll, hw]
      have hmem : (3, 0) ∈ ruleC1aAll.ends 0 base.items [] 0 :=
        ranked_mem ruleC1aAll (by omega) h3 hr
      rw [he] at hmem; simp at hmem
    · have hwf : (Center.window? base.items 0 3).isSome = false := Bool.eq_false_iff.mpr hw
      have hr : ruleC1aAll.rank 0 base.items [] 0 1 = some 0 := by
        simp [ruleC1aAll, hwf, show 0 + 3 ≤ base.items.length by omega]
      have hmem : (1, 0) ∈ ruleC1aAll.ends 0 base.items [] 0 :=
        ranked_mem ruleC1aAll (by omega) (by omega) hr
      rw [he] at hmem; simp at hmem

/-- 候选 C1b 全层版规则级确定性。 -/
theorem ruleC1bAll_det : DeterministicRule ruleC1bAll.{u} := by
  intro A _ k xs past i
  apply det_at
  intro j l hj hl
  obtain ⟨_, hrj, _⟩ := pref_info _ hj
  obtain ⟨_, hrl, _⟩ := pref_info _ hl
  simp only [ruleC1bAll] at hrj hrl
  cases hf : firstSeedFrom xs i with
  | none => simp [hf] at hrj
  | some s =>
    simp only [hf] at hrj hrl
    by_cases hsi : s = i
    · simp only [hsi, beq_self_eq_true, ↓reduceIte] at hrj hrl
      split at hrj <;> split at hrl <;> try contradiction
      rename_i h1 h2; exact (beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm
    · have hne : (s == i) = false := beq_false_of_ne hsi
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hrj hrl
      split at hrj <;> split at hrl <;> try contradiction
      rename_i h1 h2; exact (beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm

theorem ruleC1bAll_not_minThree : ¬ MinThree ruleC1bAll.{0} := by
  intro hm
  have hr : ruleC1bAll.rank 0 b10323.val.items [] 0 1 = some 0 := by decide +kernel
  have h3 := hm 0 b10323.val.items [] 0 1 0 hr
  omega

theorem ruleC1bAll_not_seeded : ¬ LawSeeded ruleC1bAll.{0} := by
  intro hs
  have hr : ruleC1bAll.rank 0 b10323.val.items [] 0 1 = some 0 := by decide +kernel
  have h3 := (hs 0 b10323.val.items [] 0 1 (by simp [hr])).1
  omega

theorem ruleC1bAll_not_interfaceLaws : ¬ InterfaceLaws ruleC1bAll.{0} :=
  fun hl => ruleC1bAll_not_seeded (clauses_of_interfaceLaws hl).2.1

/-- C1bAll 行走步数界：每个前导块紧接 3 段中枢块，每步或每两步均使 `i + 2 * tail.length ≤ xs.length`。 -/
private theorem ruleC1bAll_walk_shrink {k : Nat} {xs : List (Seg P)} {p : List Nat} {i : Nat}
    {tail : List Nat} (w : Walk ruleC1bAll k xs p i tail) (hne : tail ≠ []) :
    i + 2 * tail.length ≤ xs.length := by
  cases w with
  | stop => contradiction
  | @step p i j js hwin wtail =>
    obtain ⟨sc, hmem⟩ := winner_mem ruleC1bAll k xs hwin
    obtain ⟨hij, hjle, hr⟩ := mem_ends ruleC1bAll k xs hmem
    simp only [ruleC1bAll] at hr
    cases hf : firstSeedFrom xs i with
    | none => simp [hf] at hr
    | some s =>
      simp only [hf] at hr
      have hi := firstSeedFrom_info hf
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
      have hlen := (window?_le_len hz).2
      by_cases hsi : s = i
      · subst hsi
        simp only [beq_self_eq_true, ↓reduceIte] at hr
        split at hr
        · rename_i hjeq
          have hj3 : j = s + 3 := beq_iff_eq.mp hjeq
          subst j
          cases js with
          | nil => simp; omega
          | cons j2 rest =>
            have hsub := ruleC1bAll_walk_shrink wtail (by simp)
            simp only [List.length_cons] at hsub ⊢
            omega
        · contradiction
      · have hne_si : (s == i) = false := beq_false_of_ne hsi
        simp only [hne_si, Bool.false_eq_true, ↓reduceIte] at hr
        split at hr
        · rename_i hjeq
          have hjs : j = s := beq_iff_eq.mp hjeq
          subst j
          have hfs : firstSeedFrom xs s = some s :=
            (firstSeedFrom_eq_some_self_iff xs s).mpr hi.2.1
          cases wtail with
          | stop hends_s =>
            exfalso
            have hrs : ruleC1bAll.rank k xs (i :: p) s (s + 3) = some 0 := by simp [ruleC1bAll, hfs]
            have hm3 : (s + 3, 0) ∈ ruleC1bAll.ends k xs (i :: p) s :=
              ranked_mem ruleC1bAll (by omega) hlen hrs
            rw [hends_s] at hm3; simp at hm3
          | @step _ _ j2 rest hwin2 wrest =>
            obtain ⟨sc2, hm2⟩ := winner_mem ruleC1bAll k xs hwin2
            obtain ⟨_, _, hr2⟩ := mem_ends ruleC1bAll k xs hm2
            simp only [ruleC1bAll, hfs, beq_self_eq_true, ↓reduceIte] at hr2
            split at hr2
            · rename_i hj2
              have hj2eq : j2 = s + 3 := beq_iff_eq.mp hj2
              subst j2
              cases rest with
              | nil => simp; omega
              | cons j3 rest2 =>
                have hsub := ruleC1bAll_walk_shrink wrest (by simp)
                simp only [List.length_cons] at hsub ⊢
                omega
            · contradiction
        · contradiction
termination_by tail.length

/-- 候选 C1b 全层版虽违反 `MinThree`，但因严格缩长仍对任意 `AltSeq` 存在唯一规范塔。 -/
theorem ruleC1bAll_localCanonical_unique {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique ruleC1bAll.{u} dir base := by
  apply localCanonical_exists_unique_of_shrink ruleC1bAll_det
  intro k xs j js w
  left
  have h := ruleC1bAll_walk_shrink w (by simp)
  simp only [List.length_cons] at h ⊢
  omega

theorem ruleC1bAll_nonempty_iff {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LocalCanonicalDecomp ruleC1bAll.{u} dir base) :
    t.val.cuts ≠ [] ↔ (firstSeedFrom base.items 0).isSome = true := by
  rw [localCanonical_nonempty_iff_ends0 t]
  constructor
  · intro hne
    obtain ⟨⟨j, sc⟩, hm⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨_, _, hr⟩ := mem_ends ruleC1bAll 0 base.items hm
    simp only [ruleC1bAll] at hr
    cases hf : firstSeedFrom base.items 0 with
    | none => simp [hf] at hr
    | some s => rfl
  · intro hsome he
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsome
    have hi := firstSeedFrom_info hs
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
    have hlen := (window?_le_len hz).2
    by_cases hs0 : s = 0
    · subst hs0
      have hr : ruleC1bAll.rank 0 base.items [] 0 3 = some 0 := by simp [ruleC1bAll, hs]
      have hmem : (3, 0) ∈ ruleC1bAll.ends 0 base.items [] 0 :=
        ranked_mem ruleC1bAll (by omega) hlen hr
      rw [he] at hmem; simp at hmem
    · have hr : ruleC1bAll.rank 0 base.items [] 0 s = some 0 := by simp [ruleC1bAll, hs, hs0]
      have hmem : (s, 0) ∈ ruleC1bAll.ends 0 base.items [] 0 :=
        ranked_mem ruleC1bAll (by omega) (by omega) hr
      rw [he] at hmem; simp at hmem

/-- 候选 C1c 全层版规则级确定性。 -/
theorem ruleC1cAll_det : DeterministicRule ruleC1cAll.{u} := by
  intro A _ k xs past i
  apply det_at
  intro j l hj hl
  obtain ⟨_, hrj, _⟩ := pref_info _ hj
  obtain ⟨_, hrl, _⟩ := pref_info _ hl
  simp only [ruleC1cAll] at hrj hrl
  by_cases hw : (Center.window? xs i (i + 3)).isSome = true
  · simp only [hw, ↓reduceIte] at hrj hrl
    split at hrj <;> split at hrl <;> try contradiction
    rename_i h1 h2; exact (beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm
  · have hwf : (Center.window? xs i (i + 3)).isSome = false := Bool.eq_false_iff.mpr hw
    simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hrj hrl
    by_cases h1 : i < xs.length
    · simp only [h1, ↓reduceIte] at hrj hrl
      split at hrj <;> split at hrl <;> try contradiction
      rename_i a b; exact (beq_iff_eq.mp a).trans (beq_iff_eq.mp b).symm
    · simp [h1] at hrj

theorem ruleC1cAll_not_minThree : ¬ MinThree ruleC1cAll.{0} := by
  intro hm
  have hr : ruleC1cAll.rank 0 b10323.val.items [] 0 1 = some 0 := by decide +kernel
  have h3 := hm 0 b10323.val.items [] 0 1 0 hr
  omega

theorem ruleC1cAll_not_seeded : ¬ LawSeeded ruleC1cAll.{0} := by
  intro hs
  have hr : ruleC1cAll.rank 0 b10323.val.items [] 0 1 = some 0 := by decide +kernel
  have h3 := (hs 0 b10323.val.items [] 0 1 (by simp [hr])).1
  omega

theorem ruleC1cAll_not_stable : ¬ LawStable ruleC1cAll.{0} := by
  intro hst
  let xs : List (Seg Nat) := segsOfPrices [0, 2, 1]
  let ys : List (Seg Nat) := segsOfPrices [0, 2, 1, 2]
  have hpre : xs <+: ys := ⟨[mkSeg 2 .up 1 2 (by omega)], by decide +kernel⟩
  have hcf : ruleC1cAll.confirmed 0 xs [] 0 1 = true := by decide +kernel
  have hres := hst 0 xs ys [] 0 1 hcf hpre
  have hrx : ruleC1cAll.rank 0 xs [] 0 1 = some 0 := by decide +kernel
  have hry : ruleC1cAll.rank 0 ys [] 0 1 = none := by decide +kernel
  have heq := hres.2.2.1
  rw [hry, hrx] at heq; contradiction

/-- **C1cAll 无有限规范塔内核反例**：
在任意非空交替序列上，C1cAll 每一层都可以切出至少 1 块，使顶层永远非空（`ends ≠ []`），
因此对长度为 1 的交替序列 `altLen1`，不存在任何有限深度的 `LocalCanonicalDecomp`。 -/
def altLen1 : AltSeq Nat := ⟨segsOfPrices [0, 1], by decide +kernel⟩

private theorem ruleC1cAll_no_run_of_pos_len {k : Nat} {s : Stage Nat} {rows : List (List Nat)}
    {dir : CoarseDirPolicy} (hrun : Run ruleC1cAll dir k s rows) (hpos : 0 < s.items.length) :
    False := by
  induction hrun with
  | @top k s he =>
    by_cases hw : (Center.window? s.items 0 3).isSome = true
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
      have hlen := (window?_le_len hz).2
      have hr : ruleC1cAll.rank k s.items [] 0 3 = some 0 := by simp [ruleC1cAll, hw]
      have hm : (3, 0) ∈ ruleC1cAll.ends k s.items [] 0 :=
        ranked_mem ruleC1cAll (by omega) hlen hr
      rw [he] at hm; simp at hm
    · have hwf : (Center.window? s.items 0 3).isSome = false := Bool.eq_false_iff.mpr hw
      have hr : ruleC1cAll.rank k s.items [] 0 1 = some 0 := by simp [ruleC1cAll, hwf, hpos]
      have hm : (1, 0) ∈ ruleC1cAll.ends k s.items [] 0 :=
        ranked_mem ruleC1cAll (by omega) hpos hr
      rw [he] at hm; simp at hm
  | @next k s row tail lc up hasc _ _ ih =>
    have hup_pos : 0 < up.items.length := by
      unfold Stage.ascend at hasc
      split at hasc
      · contradiction
      · rename_i hgood
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_lt] at hgood
        let localCuts := row.map (fun j => s.raw.idxOf j)
        change ((localCuts.zip localCuts.tail).mapM (fun p => BlockRule.coarsen s.items p.1 p.2 dir)).bind
          (fun bs => some (localCuts, Stage.mk bs row)) = some (lc, up) at hasc
        cases hm : (localCuts.zip localCuts.tail).mapM (fun p => BlockRule.coarsen s.items p.1 p.2 dir) with
        | none => simp [hm] at hasc
        | some bs =>
          simp only [hm, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hasc
          obtain ⟨_, rfl⟩ := hasc
          cases hp : localCuts.zip localCuts.tail with
          | nil =>
            have hclen : 2 ≤ localCuts.length := by simpa [localCuts] using hgood.1
            have hplen : (localCuts.zip localCuts.tail).length = localCuts.length - 1 := by simp
            rw [hp] at hplen; simp at hplen; omega
          | cons p ps =>
            rw [hp] at hm
            simp only [List.mapM_cons, bind, Option.bind] at hm
            cases hc : BlockRule.coarsen s.items p.1 p.2 dir with
            | none => simp [hc] at hm
            | some u =>
              rw [hc] at hm
              cases hr2 : ps.mapM (fun q => BlockRule.coarsen s.items q.1 q.2 dir) with
              | none => simp [hr2] at hm
              | some us =>
                simp only [hr2, pure, Option.some.injEq] at hm
                subst hm; simp
    exact ih hup_pos

theorem ruleC1cAll_no_localCanonical_on_len1 (dir : CoarseDirPolicy) :
    ¬ Nonempty (LocalCanonicalDecomp ruleC1cAll.{0} dir altLen1) := by
  rintro ⟨t⟩
  have hrun := run_of_localCanonical t.val t.property.2
  exact ruleC1cAll_no_run_of_pos_len hrun (by decide +kernel)

end AllLevelsC

section EmptyAndNonemptyWitnessesC

private abbrev D0C : BlockRule := carryNineRule CarryNineParams.default

/-- 长度 0 的空交替序列（C1c 的空塔见证）。 -/
def altEmpty : AltSeq Nat := ⟨[], by simp⟩

/-- 长度 2 的共端交替折线 `0, 1, 0`（C1a、C1aAll、C1b、C1bAll 的共同空塔见证）。 -/
def altLen2 : AltSeq Nat := ⟨segsOfPrices [0, 1, 0], by decide +kernel⟩

def row01_len1 : CutChain altLen1.items.length :=
  ⟨[0, 1], by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 候选族 C 的空塔见证与非空见证（C1cAll 在空序列上有空塔，在任意非空序列上无有限规范塔）。 -/
theorem witnesses_empty_and_nonempty_C :
    let tC1a_e := emptyTower (ruleC1a 0 D0C) .firstSegment altLen2
    let tC1b_e := emptyTower (ruleC1b 0 D0C) .firstSegment altNoSeed3
    let tC1c_e := emptyTower (ruleC1c 0 D0C) .firstSegment altEmpty
    let tC1aAll_e := emptyTower ruleC1aAll .firstSegment altLen2
    let tC1bAll_e := emptyTower ruleC1bAll .firstSegment altNoSeed3
    let tC1cAll_e := emptyTower ruleC1cAll .firstSegment altEmpty
    let tC1c_n := mkOneRowTower (ruleC1c 0 D0C) .firstSegment altLen1 row01_len1 (by decide +kernel) (by decide +kernel)
    (ValidDecomp tC1a_e = true ∧ IsLocalCanonical tC1a_e = true ∧ tC1a_e.cuts = []) ∧
    (ValidDecomp tC1b_e = true ∧ IsLocalCanonical tC1b_e = true ∧ tC1b_e.cuts = []) ∧
    (ValidDecomp tC1c_e = true ∧ IsLocalCanonical tC1c_e = true ∧ tC1c_e.cuts = []) ∧
    (ValidDecomp tC1aAll_e = true ∧ IsLocalCanonical tC1aAll_e = true ∧ tC1aAll_e.cuts = []) ∧
    (ValidDecomp tC1bAll_e = true ∧ IsLocalCanonical tC1bAll_e = true ∧ tC1bAll_e.cuts = []) ∧
    (ValidDecomp tC1cAll_e = true ∧ IsLocalCanonical tC1cAll_e = true ∧ tC1cAll_e.cuts = []) ∧
    (ValidDecomp towerC1a_10323 = true ∧ IsLocalCanonical towerC1a_10323 = true ∧ towerC1a_10323.cuts = [[0, 1, 4]]) ∧
    (ValidDecomp towerC1b_10323 = true ∧ IsLocalCanonical towerC1b_10323 = true ∧ towerC1b_10323.cuts = [[0, 1, 4]]) ∧
    (ValidDecomp tC1c_n = true ∧ IsLocalCanonical tC1c_n = true ∧ tC1c_n.cuts = [[0, 1]]) ∧
    (ValidDecomp towerC1aAll_10323 = true ∧ IsLocalCanonical towerC1aAll_10323 = true ∧ towerC1aAll_10323.cuts = [[0, 1, 4]]) ∧
    (ValidDecomp towerC1bAll_10323 = true ∧ IsLocalCanonical towerC1bAll_10323 = true ∧ towerC1bAll_10323.cuts = [[0, 1, 4]]) := by
  decide +kernel

end EmptyAndNonemptyWitnessesC

end ChanExplore.Leading2487
