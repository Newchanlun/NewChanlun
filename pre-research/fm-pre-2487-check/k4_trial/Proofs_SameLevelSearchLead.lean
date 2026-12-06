module

public import Chan.Defs.Level.SameLevelSearchLead
public import Chan.Defs.Level.SameLevel
public import Chan.Defs.Alt.Zigzag
public import Chan.Proofs.CanonicalTowerExistence

/-!
# 带前导搜索的同级别分解规则结构性质、一致域与共端折线前导长度界

本模块针对主干定义 `Chan.Defs.Level.sameLevelSearchLeadRule`，在任意宇宙层 `u` 与
任意线性序价格载体 `P : Type u` 上建立：
1. 规则级确定性、三段下界与五项接口律合取（含任意目标深度与 `atDepth = 0` 无条件版本）；
2. 新规范下规范塔存在且切点唯一（任意目标深度与 `atDepth = 0`）；
3. 目标深度 0 下规范塔非空的充要条件；
4. 目标深度 0 下与现行 `Chan.Defs.Level.sameLevelRule` 的一致域充要定理及长度不超过 3 的下界；
5. 共端交替折线 `Chan.Defs.Alt.Zigzag` 上的两条前导长度界定理（`zigzag_seed_or_next_seed`
   与 `zigzag_firstSeedFrom_le_succ`）。
-/

@[expose] public section

namespace Chan.Proofs.SameLevelSearchLead

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws

universe u

section Helpers

variable {P : Type u} [LinearOrder P]

private theorem preferred_of_max_score (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List Nat) {i j sc : Nat} (hij : i < j) (hjb : j ≤ xs.length)
    (hr : r.rank k xs past i j = some sc)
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

private theorem preferred_of_unique_end (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List Nat) {i j0 sc : Nat} (hij : i < j0) (hjb : j0 ≤ xs.length)
    (hr : r.rank k xs past i j0 = some sc)
    (huniq : ∀ j', (r.rank k xs past i j').isSome = true → j' = j0) :
    r.preferred k xs past i j0 = true := by
  apply preferred_of_max_score r k xs past hij hjb hr
  intro j' sc' hr'
  have heq : j' = j0 := huniq j' (by simp [hr'])
  subst heq
  rw [hr] at hr'
  exact le_of_eq (Option.some.inj hr').symm

private theorem clauses_of_interfaceLaws {sub : BlockRule.{u}} (h : InterfaceLaws sub) :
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

private theorem any_canSeed_of_pos {xs : List (Seg P)} {i s j : Nat}
    (his : i ≤ s) (hsj : s + 3 ≤ j) (hcan : CanSeedCenter xs s = true) :
    (List.range (j - i - 2)).any (fun n => CanSeedCenter xs (i + n)) = true := by
  apply List.any_eq_true.mpr
  refine ⟨s - i, List.mem_range.mpr (by omega), ?_⟩
  have heq : i + (s - i) = s := by omega
  rw [heq]
  exact hcan

private theorem ends_congr_of_rank_eq (r1 r2 : BlockRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i : Nat)
    (h : ∀ j, r1.rank k xs past i j = r2.rank k xs past i j) :
    r1.ends k xs past i = r2.ends k xs past i := by
  unfold BlockRule.ends
  congr 1
  funext j
  rw [h j]

private theorem preferred_congr_of_rank_eq (r1 r2 : BlockRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i j : Nat)
    (h : ∀ j', r1.rank k xs past i j' = r2.rank k xs past i j') :
    r1.preferred k xs past i j = r2.preferred k xs past i j := by
  unfold BlockRule.preferred
  rw [h j, ends_congr_of_rank_eq r1 r2 k xs past i h]

private theorem window3_isSome_iff_canSeed (xs : List (Seg P)) (i : Nat) :
    (Center.window? xs i (i + 3)).isSome = true ↔ CanSeedCenter xs i = true := by
  constructor
  · exact canSeedCenter_of_window3
  · intro h
    unfold CanSeedCenter at h
    cases h0 : xs[i]? with
    | none => simp [h0] at h
    | some a =>
      cases h1 : xs[i + 1]? with
      | none => simp [h0, h1] at h
      | some b =>
        cases h2 : xs[i + 2]? with
        | none => simp [h0, h1, h2] at h
        | some c =>
          simp only [h0, h1, h2, decide_eq_true_eq] at h
          have hlen : i + 3 ≤ xs.length := by
            by_contra hlt
            have hge : xs.length ≤ i + 2 := by omega
            have hnone : xs[i + 2]? = none := List.getElem?_eq_none hge
            rw [hnone] at h2
            contradiction
          have hex : xs.extract i (i + 3) = [a, b, c] := by
            apply List.ext_getElem
            · simp [List.extract]; omega
            · intro n hn _
              simp [List.extract] at hn
              have hni : i + n < xs.length := by omega
              have hget : (xs.extract i (i + 3))[n]'(by simp [List.extract]; omega) = xs[i + n]'hni := by
                simp only [List.extract, List.getElem_take, List.getElem_drop]
              rw [hget]
              rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
              · have heq := List.getElem?_eq_getElem hni
                exact (by simpa [Nat.add_zero, h0] using heq : a = xs[i]).symm
              · have heq := List.getElem?_eq_getElem hni
                exact (by simpa [h1] using heq : b = xs[i + 1]).symm
              · have heq := List.getElem?_eq_getElem hni
                exact (by simpa [h2] using heq : c = xs[i + 2]).symm
          unfold Center.window?
          simp only [show ¬ (i + 3 > xs.length) by omega, ↓reduceIte, hex]
          rw [dite_eq_left h]
          have hempty : ∀ s ∈ ([] : List (Seg P)),
              overlaps (⟨(seedBounds a b c).1, (seedBounds a b c).2, h⟩ : Bar P) s.range := by simp
          rw [dite_eq_left hempty]
          rfl

private theorem firstSeedFrom_eq_none_iff (xs : List (Seg P)) (i : Nat) :
    firstSeedFrom xs i = none ↔ ∀ m, i ≤ m → (Center.window? xs m (m + 3)).isSome = false := by
  constructor
  · intro h m hm
    unfold firstSeedFrom at h
    by_cases hlt : m < xs.length
    · have hmem : m ∈ (List.range (xs.length - i)).map (i + ·) :=
        List.mem_map.mpr ⟨m - i, List.mem_range.mpr (by omega), by omega⟩
      exact List.find?_eq_none.mp h m hmem |> Bool.eq_false_iff.mpr
    · cases hw : Center.window? xs m (m + 3) with
      | none => rfl
      | some z =>
        have := (window?_le_len hw).2
        omega
  · intro h
    unfold firstSeedFrom
    apply List.find?_eq_none.mpr
    intro m hm
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm
    have := h (i + k) (Nat.le_add_right i k)
    simp [this]

private theorem firstSeedFrom_eq_some_self_iff (xs : List (Seg P)) (i : Nat) :
    firstSeedFrom xs i = some i ↔ (Center.window? xs i (i + 3)).isSome = true := by
  constructor
  · intro h
    exact (firstSeedFrom_info h).2.1
  · intro h
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
    have hlen := (window?_le_len hz).2
    have hpos : 0 < xs.length - i := by omega
    obtain ⟨k, hk⟩ : ∃ k, xs.length - i = k + 1 := ⟨xs.length - i - 1, by omega⟩
    unfold firstSeedFrom
    rw [hk, List.range_eq_range', List.range'_succ, List.map_cons, List.find?_cons]
    simp [h]

private theorem ends_eq_nil_of_all_none (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i : Nat) (h : ∀ j, r.rank k xs past i j = none) :
    r.ends k xs past i = [] := by
  cases he : r.ends k xs past i with
  | nil => rfl
  | cons p ps =>
    have hm : p ∈ r.ends k xs past i := by rw [he]; exact List.mem_cons_self
    obtain ⟨_, _, hr⟩ := mem_ends r k xs hm
    rw [h p.1] at hr
    contradiction

private theorem winners_eq_singleton_of_unique_rank (r : BlockRule.{u})
    (hdet : DeterministicRule r) (k : Nat) (xs : List (Seg P)) (past : List Nat)
    {i j sc : Nat} (hij : i < j) (hjl : j ≤ xs.length)
    (hr : r.rank k xs past i j = some sc)
    (huniq : ∀ j' sc', r.rank k xs past i j' = some sc' → j' = j) :
    winners r k xs past i = [j] := by
  have hm : (j, sc) ∈ r.ends k xs past i := ranked_mem r hij hjl hr
  have hpref : r.preferred k xs past i j = true :=
    preferred_of_unique_end r k xs past hij hjl hr (fun j' h' => by
      obtain ⟨sc', hsc'⟩ := Option.isSome_iff_exists.mp h'
      exact huniq j' sc' hsc')
  have hne : r.ends k xs past i ≠ [] := by
    intro hnil; rw [hnil] at hm; simp at hm
  have hlen1 := hdet k xs past i hne
  have hmemw : j ∈ winners r k xs past i := by
    unfold winners
    exact List.mem_map.mpr ⟨(j, sc), List.mem_filter.mpr ⟨hm, hpref⟩, rfl⟩
  have hwlen : (winners r k xs past i).length = 1 := by
    unfold winners
    simpa using hlen1
  cases hw : winners r k xs past i with
  | nil => rw [hw] at hwlen; simp at hwlen
  | cons a rest =>
    rw [hw] at hwlen hmemw
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hmemw
      subst hmemw
      rfl
    | cons _ _ => simp at hwlen

private theorem localCanonical_nonempty_iff_ends0 {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    {base : AltSeq P} (t : LocalCanonicalDecomp r dir base) :
    t.val.cuts ≠ [] ↔ r.ends 0 base.items [] 0 ≠ [] := by
  have hrun : Run r dir 0 (Stage.bottom base) t.val.cuts :=
    run_of_localCanonical t.val t.property.2
  constructor
  · intro hne
    cases hcuts : t.val.cuts with
    | nil => exact False.elim (hne hcuts)
    | cons row tail =>
      rw [hcuts] at hrun
      cases hrun with
      | next hs hc _ => exact initial_nonempty r 0 hs hc
  · intro hends hnil
    rw [hnil] at hrun
    cases hrun with
    | top he => exact hends he

end Helpers

section StructuralLaws

/-- 规则级确定性：当委托子规则确定时，对任意目标深度 `d` 成立。 -/
theorem sameLevelSearchLead_det (d : Nat) (sub : BlockRule.{u}) (hsub : DeterministicRule sub) :
    DeterministicRule (sameLevelSearchLeadRule d sub) := by
  intro A _ k xs past i
  by_cases hlt : k < d
  · have hrank : ∀ j, (sameLevelSearchLeadRule d sub).rank k xs past i j = sub.rank k xs past i j :=
      fun j => by simp [sameLevelSearchLeadRule, hlt]
    have hends := ends_congr_of_rank_eq (sameLevelSearchLeadRule d sub) sub k xs past i hrank
    have hpref : ∀ j, (sameLevelSearchLeadRule d sub).preferred k xs past i j =
        sub.preferred k xs past i j :=
      fun j => preferred_congr_of_rank_eq (sameLevelSearchLeadRule d sub) sub k xs past i j hrank
    simpa [hends, hpref] using hsub k xs past i
  · apply det_at
    intro j l hj hl
    obtain ⟨_, hrj, _⟩ := pref_info _ hj
    obtain ⟨_, hrl, _⟩ := pref_info _ hl
    simp only [sameLevelSearchLeadRule, hlt, ↓reduceIte] at hrj hrl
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

/-- 目标深度 0 时无条件满足规则级确定性（不读取 `sub`）。 -/
theorem sameLevelSearchLead_zero_det (sub : BlockRule.{u}) :
    DeterministicRule (sameLevelSearchLeadRule 0 sub) := by
  intro A _ k xs past i
  apply det_at
  intro j l hj hl
  obtain ⟨_, hrj, _⟩ := pref_info _ hj
  obtain ⟨_, hrl, _⟩ := pref_info _ hl
  simp only [sameLevelSearchLeadRule, Nat.not_lt_zero, ↓reduceIte] at hrj hrl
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

/-- 合法块至少三段 `MinThree`（委托子规则满足 `MinThree` 时成立）。 -/
theorem sameLevelSearchLead_minThree (d : Nat) (sub : BlockRule.{u}) (hsub : MinThree sub) :
    MinThree (sameLevelSearchLeadRule d sub) := by
  intro A _ k xs past i j sc hr
  simp only [sameLevelSearchLeadRule] at hr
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

/-- 目标深度 0 时无条件满足三段下界 `MinThree`。 -/
theorem sameLevelSearchLead_zero_minThree (sub : BlockRule.{u}) :
    MinThree (sameLevelSearchLeadRule 0 sub) := by
  intro A _ k xs past i j sc hr
  simp only [sameLevelSearchLeadRule, Nat.not_lt_zero, ↓reduceIte] at hr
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

/-- 接口律 1（边界收缩）。 -/
theorem sameLevelSearchLead_contracts (d : Nat) (sub : BlockRule.{u}) (hsub : LawContracts sub) :
    LawContracts (sameLevelSearchLeadRule d sub) := by
  intro A _ k xs past i j hr
  simp only [sameLevelSearchLeadRule] at hr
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
          exact ⟨by omega, by omega⟩
        · simp at hr
    · simp at hr

/-- 接口律 2（块内含核）。 -/
theorem sameLevelSearchLead_seeded (d : Nat) (sub : BlockRule.{u}) (hsub : LawSeeded sub) :
    LawSeeded (sameLevelSearchLeadRule d sub) := by
  intro A _ k xs past i j hr
  simp only [sameLevelSearchLeadRule] at hr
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

/-- 接口律 3（保序嵌入不变）。 -/
theorem sameLevelSearchLead_orderInvariant (d : Nat) (sub : BlockRule.{u})
    (hsub : LawOrderInvariant sub) :
    LawOrderInvariant (sameLevelSearchLeadRule d sub) := by
  intro A B _ _ k xs f past i j
  by_cases hlt : k < d
  · simpa [sameLevelSearchLeadRule, hlt] using hsub k xs f past i j
  · simp [sameLevelSearchLeadRule, hlt, firstSeedFrom_mapEmb f xs i]

/-- 接口律 4（镜像对偶不变）。 -/
theorem sameLevelSearchLead_mirrorInvariant (d : Nat) (sub : BlockRule.{u})
    (hsub : LawMirrorInvariant sub) :
    LawMirrorInvariant (sameLevelSearchLeadRule d sub) := by
  intro A _ k xs past i j
  by_cases hlt : k < d
  · simpa [sameLevelSearchLeadRule, hlt] using hsub k xs past i j
  · simp [sameLevelSearchLeadRule, hlt, firstSeedFrom_dual xs i]

/-- 接口律 5（确认后前缀延拓稳定）。 -/
theorem sameLevelSearchLead_stable (d : Nat) (sub : BlockRule.{u}) (hsub : LawStable sub) :
    LawStable (sameLevelSearchLeadRule d sub) := by
  intro A _ k xs ys past i j hcf hpre
  by_cases hlt : k < d
  · have hrank_x : ∀ j', (sameLevelSearchLeadRule d sub).rank k xs past i j' =
        sub.rank k xs past i j' := fun j' => by simp [sameLevelSearchLeadRule, hlt]
    have hrank_y : ∀ j', (sameLevelSearchLeadRule d sub).rank k ys past i j' =
        sub.rank k ys past i j' := fun j' => by simp [sameLevelSearchLeadRule, hlt]
    have hpref_x := preferred_congr_of_rank_eq (sameLevelSearchLeadRule d sub) sub k xs past i j hrank_x
    have hpref_y := preferred_congr_of_rank_eq (sameLevelSearchLeadRule d sub) sub k ys past i j hrank_y
    simp only [sameLevelSearchLeadRule, hlt, ↓reduceIte] at hcf
    rw [hrank_x j, hrank_y j, hpref_x, hpref_y]
    have hcfy : (sameLevelSearchLeadRule d sub).confirmed k ys past i j =
        sub.confirmed k ys past i j := by
      simp [sameLevelSearchLeadRule, hlt]
    rw [hcfy]
    exact hsub k xs ys past i j hcf hpre
  · simp only [sameLevelSearchLeadRule, hlt, ↓reduceIte] at hcf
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
        have hrx : (sameLevelSearchLeadRule k sub).rank k xs past i (s + 3) = some 0 := by
          simp [sameLevelSearchLeadRule, hf]
        have hry : (sameLevelSearchLeadRule k sub).rank k ys past i (s + 3) = some 0 := by
          simp [sameLevelSearchLeadRule, hfy]
        have huniq : ∀ (zs : List (Seg A)), firstSeedFrom zs i = some s →
            ∀ j', ((sameLevelSearchLeadRule k sub).rank k zs past i j').isSome = true →
              j' = s + 3 := by
          intro zs hfz j' h'
          simp only [sameLevelSearchLeadRule, lt_irrefl, ↓reduceIte, beq_self_eq_true, hfz] at h'
          split at h'
          · rename_i hjj; exact beq_iff_eq.mp hjj
          · simp at h'
        refine ⟨by simp [hrx],
          preferred_of_unique_end (sameLevelSearchLeadRule k sub) k xs past (by omega) hlen hrx
            (huniq xs hf),
          by rw [hry, hrx],
          preferred_of_unique_end (sameLevelSearchLeadRule k sub) k ys past (by omega)
            (le_trans hlen hpre.length_le) hry (huniq ys hfy),
          by simp [sameLevelSearchLeadRule, hfy]⟩
    · have hne : (k == d) = false := beq_false_of_ne heq
      simp [hne] at hcf

/-- 五项接口律合取（任意目标深度 `d`，以委托子规则满足 `InterfaceLaws` 为条件）。 -/
theorem sameLevelSearchLead_interfaceLaws (d : Nat) (sub : BlockRule.{u})
    (hsub : InterfaceLaws sub) :
    InterfaceLaws (sameLevelSearchLeadRule d sub) := by
  obtain ⟨hc, hs, ho, hm, hst⟩ := clauses_of_interfaceLaws hsub
  exact interfaceLaws_of_clauses
    (sameLevelSearchLead_contracts d sub hc)
    (sameLevelSearchLead_seeded d sub hs)
    (sameLevelSearchLead_orderInvariant d sub ho)
    (sameLevelSearchLead_mirrorInvariant d sub hm)
    (sameLevelSearchLead_stable d sub hst)

/-- 目标深度 0 时无条件满足五项接口律合取。 -/
theorem sameLevelSearchLead_zero_interfaceLaws (sub : BlockRule.{u}) :
    InterfaceLaws (sameLevelSearchLeadRule 0 sub) := by
  have h0 : InterfaceLaws (sameLevelSearchLeadRule 0 (sameLevelRule 0 sub)) :=
    sameLevelSearchLead_interfaceLaws 0 (sameLevelRule 0 sub)
      (sameLevel_zero_interfaceLaws sub)
  intro A B _ _ k xs ys f past i j
  have hr : ∀ {C : Type u} [LinearOrder C] (k' : Nat) (zs : List (Seg C)) (p' : List Nat)
      (a b : Nat),
      (sameLevelSearchLeadRule 0 sub).rank k' zs p' a b =
        (sameLevelSearchLeadRule 0 (sameLevelRule 0 sub)).rank k' zs p' a b := by
    intro C _ k' zs p' a b; simp [sameLevelSearchLeadRule]
  have hcf : ∀ {C : Type u} [LinearOrder C] (k' : Nat) (zs : List (Seg C)) (p' : List Nat)
      (a b : Nat),
      (sameLevelSearchLeadRule 0 sub).confirmed k' zs p' a b =
        (sameLevelSearchLeadRule 0 (sameLevelRule 0 sub)).confirmed k' zs p' a b := by
    intro C _ k' zs p' a b; simp [sameLevelSearchLeadRule]
  have hpref1 := preferred_congr_of_rank_eq (sameLevelSearchLeadRule 0 sub)
    (sameLevelSearchLeadRule 0 (sameLevelRule 0 sub)) k xs past i j (hr (C := A) k xs past i)
  have hpref2 := preferred_congr_of_rank_eq (sameLevelSearchLeadRule 0 sub)
    (sameLevelSearchLeadRule 0 (sameLevelRule 0 sub)) k ys past i j (hr (C := A) k ys past i)
  have hrA := hr (C := A) k xs past i j
  have hrAy := hr (C := A) k ys past i j
  have hrB := hr (C := B) k (xs.map (Seg.mapEmb f)) past i j
  have hrD := hr (C := OrderDual A) k (xs.map dualSeg) past i j
  have hcfA := hcf (C := A) k xs past i j
  have hcfAy := hcf (C := A) k ys past i j
  have hcfB := hcf (C := B) k (xs.map (Seg.mapEmb f)) past i j
  have hcfD := hcf (C := OrderDual A) k (xs.map dualSeg) past i j
  simpa only [checkStageInterfaceLaws, hrA, hrAy, hrB, hrD, hcfA, hcfAy, hcfB, hcfD,
    hpref1, hpref2] using h0 k xs ys f past i j

/-- 新规范下规范塔存在且切点唯一（任意目标深度 `d`，以子规则确定且满足三段下界为充分前提）。 -/
theorem localCanonical_sameLevelSearchLead_unique {P : Type u} [LinearOrder P]
    (d : Nat) (sub : BlockRule.{u})
    (hd : DeterministicRule sub) (hm : MinThree sub)
    {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique (sameLevelSearchLeadRule d sub) dir base :=
  localCanonical_exists_unique
    (sameLevelSearchLead_det d sub hd)
    (sameLevelSearchLead_minThree d sub hm (A := P))

/-- 目标深度 0 时无条件存在且切点唯一。 -/
theorem localCanonical_sameLevelSearchLead_zero_unique {P : Type u} [LinearOrder P]
    (sub : BlockRule.{u})
    {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique (sameLevelSearchLeadRule 0 sub) dir base :=
  localCanonical_exists_unique
    (sameLevelSearchLead_zero_det sub)
    (sameLevelSearchLead_zero_minThree sub (A := P))

/-- 目标深度 0 下规范塔非空的充要条件：非空当且仅当从起点 0 向右找得到成核三段窗口。 -/
theorem sameLevelSearchLead_zero_nonempty_iff {P : Type u} [LinearOrder P]
    (sub : BlockRule.{u})
    {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LocalCanonicalDecomp (sameLevelSearchLeadRule 0 sub) dir base) :
    t.val.cuts ≠ [] ↔ (firstSeedFrom base.items 0).isSome = true := by
  rw [localCanonical_nonempty_iff_ends0 t]
  constructor
  · intro hne
    obtain ⟨⟨j, sc⟩, hm⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨_, _, hr⟩ := mem_ends (sameLevelSearchLeadRule 0 sub) 0 base.items hm
    simp only [sameLevelSearchLeadRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true] at hr
    cases hf : firstSeedFrom base.items 0 with
    | none => simp [hf] at hr
    | some s => rfl
  · intro hsome he
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsome
    have hi := firstSeedFrom_info hs
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
    have hlen := (window?_le_len hz).2
    have hr : (sameLevelSearchLeadRule 0 sub).rank 0 base.items [] 0 (s + 3) = some 0 := by
      simp [sameLevelSearchLeadRule, hs]
    have hmem : (s + 3, 0) ∈ (sameLevelSearchLeadRule 0 sub).ends 0 base.items [] 0 :=
      ranked_mem (sameLevelSearchLeadRule 0 sub) (by omega) hlen hr
    rw [he] at hmem; simp at hmem

end StructuralLaws

section AgreementWithSameLevel

variable {P : Type u} [LinearOrder P]

private theorem run_single_layer_iff {r : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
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

private theorem cuts_eq_iff_walk_eq {r1 r2 : BlockRule.{u}} {dir : CoarseDirPolicy}
    {base : AltSeq P}
    (hstop1 : ∀ ys : List (Seg P), r1.ends 1 ys [] 0 = [])
    (hstop2 : ∀ ys : List (Seg P), r2.ends 1 ys [] 0 = [])
    (t1 : LocalCanonicalDecomp r1 dir base) (t2 : LocalCanonicalDecomp r2 dir base) :
    t1.val.cuts = t2.val.cuts ↔
      ∃ tail, Walk r1 0 base.items [] 0 tail ∧ Walk r2 0 base.items [] 0 tail := by
  have h1 := run_single_layer_iff hstop1 (run_of_localCanonical t1.val t1.property.2)
  have h2 := run_single_layer_iff hstop2 (run_of_localCanonical t2.val t2.property.2)
  constructor
  · intro heq
    rcases h1 with ⟨hc1, he1⟩ | ⟨j1, js1, hc1, hw1⟩
    · rcases h2 with ⟨_, he2⟩ | ⟨j2, js2, hc2, _⟩
      · exact ⟨[], .stop he1, .stop he2⟩
      · rw [hc1, hc2] at heq; simp at heq
    · rcases h2 with ⟨hc2, _⟩ | ⟨j2, js2, hc2, hw2⟩
      · rw [hc1, hc2] at heq; simp at heq
      · rw [hc1, hc2] at heq
        simp only [List.cons.injEq, and_true, true_and] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨j1 :: js1, hw1, hw2⟩
  · rintro ⟨tail, hw1, hw2⟩
    rcases h1 with ⟨hc1, he1⟩ | ⟨j1, js1, hc1, hw1'⟩
    · have hnil : tail = [] := walk_unique r1 0 base.items hw1 (.stop he1)
      subst hnil
      rcases h2 with ⟨hc2, _⟩ | ⟨j2, js2, hc2, hw2'⟩
      · rw [hc1, hc2]
      · have := walk_unique r2 0 base.items hw2 hw2'; simp at this
    · have hteq : tail = j1 :: js1 := walk_unique r1 0 base.items hw1 hw1'
      subst hteq
      rcases h2 with ⟨_, he2⟩ | ⟨j2, js2, hc2, hw2'⟩
      · have := walk_unique r2 0 base.items hw2 (.stop he2); simp at this
      · have hjeq := walk_unique r2 0 base.items hw2 hw2'
        rw [hc1, hc2, hjeq]

/-- `sameLevelRule 0` 从位置 `i` 每次进三所得的步进尾表。 -/
def sameLevelTailAux (xs : List (Seg P)) (i : Nat) : List Nat :=
  if h : (Center.window? xs i (i + 3)).isSome = true then
    have : xs.length - (i + 3) < xs.length - i := by
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
      have := (window?_le_len hz).2; omega
    (i + 3) :: sameLevelTailAux xs (i + 3)
  else []
termination_by xs.length - i

/-- `sameLevelRule 0` 从位置 `i` 每次进三、停在首个不成核位置所得的终止下标。 -/
def sameLevelStopAux (xs : List (Seg P)) (i : Nat) : Nat :=
  if h : (Center.window? xs i (i + 3)).isSome = true then
    have : xs.length - (i + 3) < xs.length - i := by
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
      have := (window?_le_len hz).2; omega
    sameLevelStopAux xs (i + 3)
  else i
termination_by xs.length - i

/-- `sameLevelRule 0` 从起点 0 每次进三、停在首个不成核位置所得的位置。 -/
def sameLevelStop (xs : List (Seg P)) : Nat := sameLevelStopAux xs 0

private theorem sameLevelStopAux_not_seed (xs : List (Seg P)) (i : Nat) :
    (Center.window? xs (sameLevelStopAux xs i) (sameLevelStopAux xs i + 3)).isSome = false := by
  unfold sameLevelStopAux
  split
  · rename_i h
    have : xs.length - (i + 3) < xs.length - i := by
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
      have := (window?_le_len hz).2; omega
    exact sameLevelStopAux_not_seed xs (i + 3)
  · rename_i h; exact Bool.eq_false_iff.mpr h
termination_by xs.length - i

private theorem sameLevel_walk_eq (sub : BlockRule.{u}) (xs : List (Seg P)) (p : List Nat) (i : Nat) :
    Walk (sameLevelRule 0 sub) 0 xs p i (sameLevelTailAux xs i) := by
  unfold sameLevelTailAux
  split
  · rename_i hw
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
    have hlen := (window?_le_len hz).2
    have hr : (sameLevelRule 0 sub).rank 0 xs p i (i + 3) = some 0 := by
      simp [sameLevelRule, hz]
    have hwin : winners (sameLevelRule 0 sub) 0 xs p i = [i + 3] :=
      winners_eq_singleton_of_unique_rank (sameLevelRule 0 sub) (sameLevel_zero_det sub) 0 xs p
        (by omega) hlen hr (fun j' sc' hr' => by
          simp only [sameLevelRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true,
            Bool.true_and] at hr'
          split at hr'
          · rename_i hc; exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc).1
          · contradiction)
    have : xs.length - (i + 3) < xs.length - i := by omega
    exact .step hwin (sameLevel_walk_eq sub xs (i :: p) (i + 3))
  · rename_i hnot
    apply Walk.stop
    exact ends_eq_nil_of_all_none _ 0 xs p i (fun j => by
      simp only [sameLevelRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true, Bool.true_and]
      split
      · rename_i hc
        have ⟨hj, hw⟩ := Bool.and_eq_true_iff.mp hc
        have hjeq := beq_iff_eq.mp hj
        subst hjeq
        exact False.elim (hnot hw)
      · rfl)
termination_by xs.length - i

private theorem searchLead_walk_eq_sameLevelTail_iff (sub : BlockRule.{u}) (xs : List (Seg P))
    (p : List Nat) (i : Nat) :
    Walk (sameLevelSearchLeadRule 0 sub) 0 xs p i (sameLevelTailAux xs i) ↔
      firstSeedFrom xs (sameLevelStopAux xs i) = none := by
  unfold sameLevelTailAux sameLevelStopAux
  split
  · rename_i hw
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
    have hlen := (window?_le_len hz).2
    have hfs : firstSeedFrom xs i = some i := (firstSeedFrom_eq_some_self_iff xs i).mpr hw
    have hr : (sameLevelSearchLeadRule 0 sub).rank 0 xs p i (i + 3) = some 0 := by
      simp [sameLevelSearchLeadRule, hfs]
    have hwin : winners (sameLevelSearchLeadRule 0 sub) 0 xs p i = [i + 3] :=
      winners_eq_singleton_of_unique_rank (sameLevelSearchLeadRule 0 sub)
        (sameLevelSearchLead_zero_det sub) 0 xs p (by omega) hlen hr (fun j' sc' hr' => by
          simp only [sameLevelSearchLeadRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true,
            hfs] at hr'
          split at hr'
          · rename_i hjj; exact beq_iff_eq.mp hjj
          · contradiction)
    have : xs.length - (i + 3) < xs.length - i := by omega
    have ih := searchLead_walk_eq_sameLevelTail_iff sub xs (i :: p) (i + 3)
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
          have hr : (sameLevelSearchLeadRule 0 sub).rank 0 xs p i (s + 3) = some 0 := by
            simp [sameLevelSearchLeadRule, hf]
          have hm : (s + 3, 0) ∈ (sameLevelSearchLeadRule 0 sub).ends 0 xs p i :=
            ranked_mem (sameLevelSearchLeadRule 0 sub) (by omega) hlen hr
          rw [hends] at hm; simp at hm
    · intro hnone
      apply Walk.stop
      exact ends_eq_nil_of_all_none _ 0 xs p i (fun j => by
        simp [sameLevelSearchLeadRule, hnone])
termination_by xs.length - i

private theorem stop1_sameLevel (sub : BlockRule.{u}) (ys : List (Seg P)) :
    (sameLevelRule 0 sub).ends 1 ys [] 0 = [] :=
  ends_eq_nil_of_all_none _ 1 ys [] 0 (fun j => by simp [sameLevelRule])

private theorem stop1_searchLead (sub : BlockRule.{u}) (ys : List (Seg P)) :
    (sameLevelSearchLeadRule 0 sub).ends 1 ys [] 0 = [] :=
  ends_eq_nil_of_all_none _ 1 ys [] 0 (fun j => by simp [sameLevelSearchLeadRule])

/-- 目标深度 0 下 `sameLevelRule` 与 `sameLevelSearchLeadRule` 的一致域充要定理：
两规则的规范塔同切点，当且仅当在 `sameLevelStop base.items` 之后不再存在任何成核窗口。 -/
theorem sameLevel_eq_searchLead_zero_iff (sub : BlockRule.{u})
    {dir : CoarseDirPolicy} {base : AltSeq P}
    (tA : LocalCanonicalDecomp (sameLevelRule 0 sub) dir base)
    (tB : LocalCanonicalDecomp (sameLevelSearchLeadRule 0 sub) dir base) :
    tA.val.cuts = tB.val.cuts ↔ firstSeedFrom base.items (sameLevelStop base.items) = none := by
  rw [cuts_eq_iff_walk_eq (stop1_sameLevel sub) (stop1_searchLead sub) tA tB]
  constructor
  · rintro ⟨tail, hwA, hwB⟩
    have heq := walk_unique (sameLevelRule 0 sub) 0 base.items hwA
      (sameLevel_walk_eq sub base.items [] 0)
    subst heq
    exact (searchLead_walk_eq_sameLevelTail_iff sub base.items [] 0).mp hwB
  · intro hnone
    exact ⟨sameLevelTailAux base.items 0, sameLevel_walk_eq sub base.items [] 0,
      (searchLead_walk_eq_sameLevelTail_iff sub base.items [] 0).mpr hnone⟩

/-- 长度不超过 3 的任意交替段列上，目标深度 0 的 `sameLevelRule` 与 `sameLevelSearchLeadRule` 规范塔同切点。 -/
theorem sameLevel_eq_searchLead_zero_of_len_le_3 (sub : BlockRule.{u})
    {dir : CoarseDirPolicy} {base : AltSeq P}
    (hle : base.items.length ≤ 3)
    (tA : LocalCanonicalDecomp (sameLevelRule 0 sub) dir base)
    (tB : LocalCanonicalDecomp (sameLevelSearchLeadRule 0 sub) dir base) :
    tA.val.cuts = tB.val.cuts := by
  rw [sameLevel_eq_searchLead_zero_iff sub tA tB]
  apply (firstSeedFrom_eq_none_iff base.items (sameLevelStop base.items)).mpr
  intro m hm
  by_cases hm0 : m = 0
  · subst hm0
    have hs0 : sameLevelStopAux base.items 0 = 0 := by
      unfold sameLevelStop at hm; omega
    have hnot := sameLevelStopAux_not_seed base.items 0
    rw [hs0] at hnot
    exact hnot
  · cases hw : Center.window? base.items m (m + 3) with
    | none => rfl
    | some z =>
      have := (window?_le_len hw).2
      omega

end AgreementWithSameLevel

section ZigzagLeadLength

variable {P : Type u} [LinearOrder P]

private theorem zigzag_get_joined (z : Zigzag P) {i : Nat} (hi : i + 1 < z.val.items.length) :
    (z.val.items[i]'(by omega)).zigEnd = (z.val.items[i + 1]'hi).zigStart := by
  have hmem : (z.val.items[i]'(by omega), z.val.items[i + 1]'hi) ∈
      z.val.items.zip z.val.items.tail := by
    have hlen : (z.val.items.zip z.val.items.tail).length = z.val.items.length - 1 := by
      simp
    have hidx : i < (z.val.items.zip z.val.items.tail).length := by omega
    have hget : (z.val.items.zip z.val.items.tail)[i]'hidx =
        (z.val.items[i]'(by omega), z.val.items[i + 1]'hi) := by
      simp [List.getElem_zip, List.getElem_tail]
    rw [← hget]
    exact List.getElem_mem hidx
  exact z.property _ hmem

private theorem zigzag_get_alt (z : Zigzag P) {i : Nat} (hi : i + 1 < z.val.items.length) :
    (z.val.items[i]'(by omega)).dir ≠ (z.val.items[i + 1]'hi).dir := by
  have hchain := List.isChain_iff_getElem.mp z.val.alternating
  exact hchain i (by omega)

/-- 共端交替折线 `Zigzag P` 上任意连续 4 段中，前两个三段窗口必至少有一个成核。 -/
theorem zigzag_seed_or_next_seed (z : Zigzag P) {i : Nat} (hi : i + 4 ≤ z.val.items.length) :
    CanSeedCenter z.val.items i = true ∨ CanSeedCenter z.val.items (i + 1) = true := by
  let s0 := z.val.items[i]'(by omega)
  let s1 := z.val.items[i + 1]'(by omega)
  let s2 := z.val.items[i + 2]'(by omega)
  let s3 := z.val.items[i + 3]'(by omega)
  have h01_d : s0.dir ≠ s1.dir := zigzag_get_alt z (by omega)
  have h12_d : s1.dir ≠ s2.dir := zigzag_get_alt z (by omega)
  have h23_d : s2.dir ≠ s3.dir := zigzag_get_alt z (by omega)
  have h01_j : s0.zigEnd = s1.zigStart := zigzag_get_joined z (by omega)
  have h12_j : s1.zigEnd = s2.zigStart := zigzag_get_joined z (by omega)
  have h23_j : s2.zigEnd = s3.zigStart := zigzag_get_joined z (by omega)
  have hcs0 : CanSeedCenter z.val.items i =
      decide (max (max s0.range.lo s1.range.lo) s2.range.lo ≤
        min (min s0.range.hi s1.range.hi) s2.range.hi) := by
    unfold CanSeedCenter
    rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length),
        List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length),
        List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length)]
    rfl
  have hcs1 : CanSeedCenter z.val.items (i + 1) =
      decide (max (max s1.range.lo s2.range.lo) s3.range.lo ≤
        min (min s1.range.hi s2.range.hi) s3.range.hi) := by
    unfold CanSeedCenter
    rw [List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length),
        List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length),
        List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length)]
    rfl
  by_cases hseed0 : max (max s0.range.lo s1.range.lo) s2.range.lo ≤
      min (min s0.range.hi s1.range.hi) s2.range.hi
  · left; rw [hcs0]; exact decide_eq_true hseed0
  · right; rw [hcs1]; apply decide_eq_true
    cases hd0 : s0.dir <;> cases hd1 : s1.dir <;> cases hd2 : s2.dir <;> cases hd3 : s3.dir <;>
      (try exact False.elim (h01_d (hd0.trans hd1.symm))) <;>
      (try exact False.elim (h12_d (hd1.trans hd2.symm))) <;>
      (try exact False.elim (h23_d (hd2.trans hd3.symm)))
    · simp only [Seg.zigStart, Seg.zigEnd, hd0, hd1, hd2, hd3] at h01_j h12_j h23_j
      have hord0 := s0.range.ordered
      have hord1 := s1.range.ordered
      have hord2 := s2.range.ordered
      have hord3 := s3.range.ordered
      have hlt : min (min s0.range.hi s1.range.hi) s2.range.hi <
          max (max s0.range.lo s1.range.lo) s2.range.lo := lt_of_not_ge hseed0
      have h2hi_lt : s2.range.hi < s0.range.lo := by
        have hmin : min (min s0.range.hi s1.range.hi) s2.range.hi = min s0.range.hi s2.range.hi := by
          rw [h01_j, min_self]
        have hmax : max (max s0.range.lo s1.range.lo) s2.range.lo = max s0.range.lo s1.range.lo := by
          rw [h12_j, max_assoc, max_self]
        rw [hmin, hmax] at hlt
        rcases lt_max_iff.mp hlt with h | h
        · rcases min_lt_iff.mp h with h1 | h2
          · exact False.elim (not_lt_of_ge hord0 h1)
          · exact h2
        · rcases min_lt_iff.mp h with h1 | h2
          · rw [h01_j] at h1; exact False.elim (not_lt_of_ge hord1 h1)
          · rw [h12_j] at h2; exact False.elim (not_lt_of_ge hord2 h2)
      have hle_left : max (max s1.range.lo s2.range.lo) s3.range.lo ≤ s2.range.hi := by
        apply max_le
        · apply max_le
          · rw [h12_j]; exact hord2
          · exact hord2
        · rw [h23_j]; exact hord3
      have hle_right : s2.range.hi ≤ min (min s1.range.hi s2.range.hi) s3.range.hi := by
        apply le_min
        · apply le_min
          · rw [← h01_j]; exact le_trans (le_of_lt h2hi_lt) hord0
          · exact le_refl _
        · rw [h23_j]
      exact le_trans hle_left hle_right
    · simp only [Seg.zigStart, Seg.zigEnd, hd0, hd1, hd2, hd3] at h01_j h12_j h23_j
      have hord0 := s0.range.ordered
      have hord1 := s1.range.ordered
      have hord2 := s2.range.ordered
      have hord3 := s3.range.ordered
      have hlt : min (min s0.range.hi s1.range.hi) s2.range.hi <
          max (max s0.range.lo s1.range.lo) s2.range.lo := lt_of_not_ge hseed0
      have h0hi_lt : s0.range.hi < s2.range.lo := by
        have hmin : min (min s0.range.hi s1.range.hi) s2.range.hi = min s0.range.hi s1.range.hi := by
          rw [h12_j, min_assoc, min_self]
        have hmax : max (max s0.range.lo s1.range.lo) s2.range.lo = max s0.range.lo s2.range.lo := by
          rw [h01_j, max_self]
        rw [hmin, hmax] at hlt
        rcases lt_max_iff.mp hlt with h | h
        · rcases min_lt_iff.mp h with h1 | h2
          · exact False.elim (not_lt_of_ge hord0 h1)
          · rw [h01_j] at h2; exact False.elim (not_lt_of_ge hord1 h2)
        · rcases min_lt_iff.mp h with h1 | h2
          · exact h1
          · rw [h12_j] at h2; exact False.elim (not_lt_of_ge hord2 h2)
      have hle_left : max (max s1.range.lo s2.range.lo) s3.range.lo ≤ s2.range.lo := by
        apply max_le
        · apply max_le
          · rw [← h01_j]; exact le_trans hord0 (le_of_lt h0hi_lt)
          · exact le_refl _
        · rw [h23_j]
      have hle_right : s2.range.lo ≤ min (min s1.range.hi s2.range.hi) s3.range.hi := by
        apply le_min
        · apply le_min
          · rw [h12_j]; exact hord2
          · exact hord2
        · rw [h23_j]; exact hord3
      exact le_trans hle_left hle_right

/-- 推论：在共端交替折线 `Zigzag P` 上，`firstSeedFrom` 若找到首核 `s`，则 `s = i` 或 `s = i + 1`。 -/
theorem zigzag_firstSeedFrom_le_succ (z : Zigzag P) {i s : Nat}
    (h : firstSeedFrom z.val.items i = some s) : s = i ∨ s = i + 1 := by
  have hi := firstSeedFrom_info h
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hi.2.1
  have hlen := (window?_le_len hc).2
  by_cases hgt : i + 2 ≤ s
  · exfalso
    have h4 : i + 4 ≤ z.val.items.length := by omega
    rcases zigzag_seed_or_next_seed z h4 with h0 | h1
    · have hf0 := hi.2.2 i (le_refl i) (by omega)
      rw [(window3_isSome_iff_canSeed z.val.items i).mpr h0] at hf0
      contradiction
    · have hf1 := hi.2.2 (i + 1) (by omega) (by omega)
      rw [(window3_isSome_iff_canSeed z.val.items (i + 1)).mpr h1] at hf1
      contradiction
  · omega

end ZigzagLeadLength

end Chan.Proofs.SameLevelSearchLead
