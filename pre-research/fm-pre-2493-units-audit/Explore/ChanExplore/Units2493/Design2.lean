import ChanExplore.Units2493.Interface
import ChanExplore.Units2493.Design1

/-!
# 票 #2493 第 3 项：设计二（数学最省事型 / 合并连接 + 离开段连接 + 沿用主干顶层条件）

设计二以数学接口最省事、直接覆写主干三处缺口（扩展、前导段、九段）为目标：

- 不改主干「顶层只查起点 0 无候选」口径（`IsLocalCanonicalD2`：`r.ends k top.items [] 0 = []`），
  借规则级不变式 `HasCenterIfNonEmpty` 自动保证每层严格缩长（`up.length ≤ s.length - 2`）；
- 前导不成核段合并为单个连接单元 `[i, firstSeedFrom xs i)`（仅当后方确实存在成核起点时才发射），
  从而同级别规则中两个 `.conn` 永不相邻；
- 九段规则与无上限规则在第三类破坏处把离开段单列为 1 段 `.conn`，让 `dExpOnly7` 与 `dPath2FailGe9`
  直接在上层表现为「前枢、连接、后枢」三段并自然成核；
- 九段 3+3+3 重切中不成核的三段子窗记为 3 段 `.conn`（满足 `noSeedInside`），保留全部三单元；
- 右端尚未脱核且未满九段的开放末枢以未确认（`confirmed = false`）候选保留，不违反 `ULawStable`。

三条具体规则及其全部性质（规则级唯一占优、`HasCenterIfNonEmpty`、五项接口律、口径二规范塔存在唯一）：
1. `d2SameLevelRule`（另证相邻无双 `.conn` 定理 `d2SameLevel_zero_no_adj_conn`）；
2. `d2CarryRule`；
3. `d2NoCapRule`（位于 `Type 0`）。
-/

namespace ChanExplore.Units2493.Design2

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws
open ChanExplore.Units2493 ChanExplore.Units2493.Design1

universe u

section CommonFirstSeed

variable {A : Type u} [LinearOrder A]

/-- 若起点 `s` 本身可成核，则 `firstSeedFrom xs s = some s`。 -/
theorem firstSeedFrom_eq_self_of_canSeed {xs : List (Seg A)} {s : Nat}
    (h : CanSeedCenter xs s = true) :
    firstSeedFrom xs s = some s := by
  have hw : (Center.window? xs s (s + 3)).isSome = true := by
    rwa [← canSeedCenter_eq_window3_isSome]
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
  have hle : s + 3 ≤ xs.length := (win_fields hz).2.2
  unfold firstSeedFrom
  have hpos : 0 < xs.length - s := by omega
  have hr : xs.length - s = (xs.length - s - 1) + 1 := by omega
  rw [hr, List.range_succ_eq_map, List.map_cons, List.find?_cons]
  simp [hw]

/-- `firstSeedFrom xs i = some s` 蕴含 `i ≤ s`、`s + 3 ≤ xs.length` 且 `CanSeedCenter xs s = true`。 -/
theorem firstSeedFrom_bounds {xs : List (Seg A)} {i s : Nat}
    (h : firstSeedFrom xs i = some s) :
    i ≤ s ∧ s + 3 ≤ xs.length ∧ CanSeedCenter xs s = true := by
  have hi := firstSeedFrom_info h
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
  have hwf := win_fields hz
  exact ⟨hi.1, hwf.2.2, by rw [canSeedCenter_eq_window3_isSome]; exact hi.2.1⟩

end CommonFirstSeed

/-! ## 一、设计二同级别规则 `d2SameLevelRule`（合并前导连接 + 3 段中枢） -/

section D2SameLevel

variable {A B : Type u} [LinearOrder A] [LinearOrder B]

/-- 设计二同级别单步：存在后续成核点 `s = firstSeedFrom xs i` 时，
若 `s = i` 出 3 段 `.center`，否则合并 `[i, s)` 为单个 `.conn`。 -/
def d2SameLevelStep (xs : List (Seg A)) (i : Nat) : Option (Nat × UnitKind) :=
  match firstSeedFrom xs i with
  | none => none
  | some s =>
    if s == i then some (i + 3, .center)
    else some (s, .conn)

/-- 设计二同级别规则：低于目标深度委托 `subRule`，目标深度走合并前导 + 3 段成核，高于目标深度停。 -/
def d2SameLevelRule (atDepth : Nat := 0) (subRule : UnitRule.{u}) : UnitRule.{u} where
  rank k xs past i j kd :=
    if k < atDepth then subRule.rank k xs past i j kd
    else if k == atDepth then
      match d2SameLevelStep xs i with
      | some (j', kd') => if j == j' && kd == kd' then some 0 else none
      | none => none
    else none
  confirmed k xs past i j kd :=
    if k < atDepth then subRule.confirmed k xs past i j kd
    else if k == atDepth then
      d2SameLevelStep xs i == some (j, kd)
    else false

private theorem d2SameLevelStep_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (i : Nat) :
    d2SameLevelStep (xs.map (Seg.mapEmb f)) i = d2SameLevelStep xs i := by
  unfold d2SameLevelStep
  rw [firstSeedFrom_mapEmb]

private theorem d2SameLevelStep_dual (xs : List (Seg A)) (i : Nat) :
    d2SameLevelStep (xs.map dualSeg) i = d2SameLevelStep xs i := by
  unfold d2SameLevelStep
  rw [firstSeedFrom_dual]

private theorem d2SameLevelStep_prefix {xs ys : List (Seg A)} (h : xs <+: ys) {i : Nat}
    {res : Nat × UnitKind} (hs : d2SameLevelStep xs i = some res) :
    d2SameLevelStep ys i = some res := by
  unfold d2SameLevelStep at hs ⊢
  cases hf : firstSeedFrom xs i with
  | none => simp [hf] at hs
  | some s =>
    rw [hf] at hs
    rw [firstSeedFrom_prefix h hf]
    exact hs

private theorem d2SameLevelStep_contracts_and_kind {xs : List (Seg A)} {i j : Nat} {kd : UnitKind}
    (hs : d2SameLevelStep xs i = some (j, kd)) :
    (i < j ∧ j ≤ xs.length) ∧ KindValidAt xs i j kd := by
  unfold d2SameLevelStep at hs
  cases hf : firstSeedFrom xs i with
  | none => simp [hf] at hs
  | some s =>
    simp only [hf] at hs
    obtain ⟨his, hs3, hcs⟩ := firstSeedFrom_bounds hf
    split at hs
    · rename_i heq
      have hsi : s = i := beq_iff_eq.mp heq
      subst hsi
      simp at hs; obtain ⟨rfl, rfl⟩ := hs
      exact ⟨⟨by omega, hs3⟩, hasSeedInside_of_start xs (by omega) hcs⟩
    · rename_i hne
      have hne' : s ≠ i := by simpa using hne
      simp at hs; obtain ⟨rfl, rfl⟩ := hs
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, noSeedInside_of_firstSeedFrom hf⟩⟩

theorem d2SameLevel_det (d : Nat) (sub : UnitRule.{u}) (hs : DeterministicUnitRule sub) :
    DeterministicUnitRule (d2SameLevelRule d sub) := by
  intro P _ k xs past i
  dsimp only
  intro hn
  by_cases hk : k < d
  · simpa only [UnitRule.ends, UnitRule.preferred, d2SameLevelRule, hk, ↓reduceIte] using
      hs k xs past i (by simpa only [UnitRule.ends, d2SameLevelRule, hk, ↓reduceIte] using hn)
  · apply det_of_unique_rank _ k xs past i
    · intro j1 k1 sc1 j2 k2 sc2 h1 h2
      simp only [d2SameLevelRule, hk, ↓reduceIte] at h1 h2
      split at h1
      · rename_i heq
        simp only [heq, ↓reduceIte] at h2
        cases hst : d2SameLevelStep xs i with
        | none => simp [hst] at h1
        | some p =>
          rcases p with ⟨jt, kt⟩
          simp only [hst, Bool.and_eq_true, beq_iff_eq] at h1 h2
          split at h1 <;> try contradiction
          split at h2 <;> try contradiction
          rename_i e1 e2
          exact ⟨e1.1.trans e2.1.symm, e1.2.trans e2.2.symm⟩
      · contradiction
    · exact hn

theorem d2SameLevel_zero_det (sub : UnitRule.{u}) :
    DeterministicUnitRule (d2SameLevelRule 0 sub) := by
  intro P _ k xs past i
  dsimp only
  intro hn
  apply det_of_unique_rank _ k xs past i
  · intro j1 k1 sc1 j2 k2 sc2 h1 h2
    simp only [d2SameLevelRule, Nat.not_lt_zero, ↓reduceIte] at h1 h2
    split at h1
    · rename_i heq
      simp only [heq, ↓reduceIte] at h2
      cases hst : d2SameLevelStep xs i with
      | none => simp [hst] at h1
      | some p =>
        rcases p with ⟨jt, kt⟩
        simp only [hst, Bool.and_eq_true, beq_iff_eq] at h1 h2
        split at h1 <;> try contradiction
        split at h2 <;> try contradiction
        rename_i e1 e2
        exact ⟨e1.1.trans e2.1.symm, e1.2.trans e2.2.symm⟩
    · contradiction
  · exact hn

theorem d2SameLevel_contracts (d : Nat) (sub : UnitRule.{u}) (hsub : ULawContracts sub) :
    ULawContracts (d2SameLevelRule d sub) := by
  intro P _ k xs past i j kd hr
  by_cases hk : k < d
  · exact hsub k xs past i j kd (by simpa [d2SameLevelRule, hk] using hr)
  · simp only [d2SameLevelRule, hk, ↓reduceIte] at hr
    split at hr
    · cases hst : d2SameLevelStep xs i with
      | none => simp [hst] at hr
      | some p =>
        rcases p with ⟨jt, kt⟩
        simp only [hst] at hr
        split at hr
        · rename_i heq
          obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq
          exact (d2SameLevelStep_contracts_and_kind hst).1
        · simp at hr
    · simp at hr

theorem d2SameLevel_kindValid (d : Nat) (sub : UnitRule.{u}) (hsub : ULawKindValid sub) :
    ULawKindValid (d2SameLevelRule d sub) := by
  intro P _ k xs past i j kd hr
  by_cases hk : k < d
  · exact hsub k xs past i j kd (by simpa [d2SameLevelRule, hk] using hr)
  · simp only [d2SameLevelRule, hk, ↓reduceIte] at hr
    split at hr
    · cases hst : d2SameLevelStep xs i with
      | none => simp [hst] at hr
      | some p =>
        rcases p with ⟨jt, kt⟩
        simp only [hst] at hr
        split at hr
        · rename_i heq
          obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq
          have hkv := (d2SameLevelStep_contracts_and_kind hst).2
          cases kd <;> exact hkv
        · simp at hr
    · simp at hr

theorem d2SameLevel_orderInvariant (d : Nat) (sub : UnitRule.{u}) (hsub : ULawOrderInvariant sub) :
    ULawOrderInvariant (d2SameLevelRule d sub) := by
  intro P Q _ _ k xs f past i j kd
  by_cases hk : k < d
  · simpa [d2SameLevelRule, hk] using hsub k xs f past i j kd
  · simp [d2SameLevelRule, hk, d2SameLevelStep_mapEmb]

theorem d2SameLevel_mirrorInvariant (d : Nat) (sub : UnitRule.{u}) (hsub : ULawMirrorInvariant sub) :
    ULawMirrorInvariant (d2SameLevelRule d sub) := by
  intro P _ k xs past i j kd
  by_cases hk : k < d
  · simpa [d2SameLevelRule, hk] using hsub k xs past i j kd
  · simp [d2SameLevelRule, hk, d2SameLevelStep_dual]

theorem d2SameLevel_stable (d : Nat) (sub : UnitRule.{u}) (hsub : ULawStable sub) :
    ULawStable (d2SameLevelRule d sub) := by
  intro P _ k xs ys past i j kd hcf hpre
  by_cases hk : k < d
  · have h := hsub k xs ys past i j kd (by simpa [d2SameLevelRule, hk] using hcf) hpre
    simpa [d2SameLevelRule, UnitRule.preferred, UnitRule.ends, hk] using h
  · simp only [d2SameLevelRule, hk, ↓reduceIte] at hcf
    split at hcf
    · rename_i heqk
      have hkd : k = d := beq_iff_eq.mp heqk
      subst hkd
      have hst : d2SameLevelStep xs i = some (j, kd) := beq_iff_eq.mp hcf
      have hsty : d2SameLevelStep ys i = some (j, kd) := d2SameLevelStep_prefix hpre hst
      have hb := (d2SameLevelStep_contracts_and_kind hst).1
      have hby := (d2SameLevelStep_contracts_and_kind hsty).1
      have hrx : (d2SameLevelRule k sub).rank k xs past i j kd = some 0 := by
        simp [d2SameLevelRule, hst]
      have hry : (d2SameLevelRule k sub).rank k ys past i j kd = some 0 := by
        simp [d2SameLevelRule, hsty]
      have hpx : (d2SameLevelRule k sub).preferred k xs past i j kd = true := by
        apply preferred_of_unique_rank _ hb.1 hb.2 hrx
        intro j' kd' sc' h'
        simp only [d2SameLevelRule, hk, beq_self_eq_true, ↓reduceIte, hst] at h'
        split at h'
        · rename_i heq; exact by simpa [Bool.and_eq_true, beq_iff_eq] using heq
        · contradiction
      have hpy : (d2SameLevelRule k sub).preferred k ys past i j kd = true := by
        apply preferred_of_unique_rank _ hby.1 hby.2 hry
        intro j' kd' sc' h'
        simp only [d2SameLevelRule, hk, beq_self_eq_true, ↓reduceIte, hsty] at h'
        split at h'
        · rename_i heq; exact by simpa [Bool.and_eq_true, beq_iff_eq] using heq
        · contradiction
      exact ⟨by simp [hrx], hpx, hry.trans hrx.symm, hpy, by simp [d2SameLevelRule, hsty]⟩
    · contradiction

theorem d2SameLevel_interfaceLaws (d : Nat) (sub : UnitRule.{u})
    (hc : ULawContracts sub) (hk : ULawKindValid sub)
    (ho : ULawOrderInvariant sub) (hm : ULawMirrorInvariant sub) (hst : ULawStable sub) :
    UnitInterfaceLaws (d2SameLevelRule d sub) :=
  unitInterfaceLaws_of_clauses
    (d2SameLevel_contracts d sub hc)
    (d2SameLevel_kindValid d sub hk)
    (d2SameLevel_orderInvariant d sub ho)
    (d2SameLevel_mirrorInvariant d sub hm)
    (d2SameLevel_stable d sub hst)

theorem d2SameLevel_zero_interfaceLaws (sub : UnitRule.{u}) :
    UnitInterfaceLaws (d2SameLevelRule 0 sub) := by
  refine unitInterfaceLaws_of_clauses ?_ ?_ ?_ ?_ ?_
  · intro P _ k xs past i j kd hr
    simp only [d2SameLevelRule, Nat.not_lt_zero, ↓reduceIte] at hr
    split at hr
    · cases hst : d2SameLevelStep xs i with
      | none => simp [hst] at hr
      | some p =>
        rcases p with ⟨jt, kt⟩
        simp only [hst] at hr
        split at hr
        · rename_i heq
          obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq
          exact (d2SameLevelStep_contracts_and_kind hst).1
        · simp at hr
    · simp at hr
  · intro P _ k xs past i j kd hr
    simp only [d2SameLevelRule, Nat.not_lt_zero, ↓reduceIte] at hr
    split at hr
    · cases hst : d2SameLevelStep xs i with
      | none => simp [hst] at hr
      | some p =>
        rcases p with ⟨jt, kt⟩
        simp only [hst] at hr
        split at hr
        · rename_i heq
          obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq
          have hkv := (d2SameLevelStep_contracts_and_kind hst).2
          cases kd <;> exact hkv
        · simp at hr
    · simp at hr
  · intro P Q _ _ k xs f past i j kd
    simp [d2SameLevelRule, d2SameLevelStep_mapEmb]
  · intro P _ k xs past i j kd
    simp [d2SameLevelRule, d2SameLevelStep_dual]
  · intro P _ k xs ys past i j kd hcf hpre
    simp only [d2SameLevelRule, Nat.not_lt_zero, ↓reduceIte] at hcf
    split at hcf
    · rename_i heqk
      have hk0 : k = 0 := beq_iff_eq.mp heqk
      subst hk0
      have hst : d2SameLevelStep xs i = some (j, kd) := beq_iff_eq.mp hcf
      have hsty : d2SameLevelStep ys i = some (j, kd) := d2SameLevelStep_prefix hpre hst
      have hb := (d2SameLevelStep_contracts_and_kind hst).1
      have hby := (d2SameLevelStep_contracts_and_kind hsty).1
      have hrx : (d2SameLevelRule 0 sub).rank 0 xs past i j kd = some 0 := by
        simp [d2SameLevelRule, hst]
      have hry : (d2SameLevelRule 0 sub).rank 0 ys past i j kd = some 0 := by
        simp [d2SameLevelRule, hsty]
      have hpx : (d2SameLevelRule 0 sub).preferred 0 xs past i j kd = true := by
        apply preferred_of_unique_rank _ hb.1 hb.2 hrx
        intro j' kd' sc' h'
        simp only [d2SameLevelRule, Nat.not_lt_zero, beq_self_eq_true, ↓reduceIte, hst] at h'
        split at h'
        · rename_i heq; exact by simpa [Bool.and_eq_true, beq_iff_eq] using heq
        · contradiction
      have hpy : (d2SameLevelRule 0 sub).preferred 0 ys past i j kd = true := by
        apply preferred_of_unique_rank _ hby.1 hby.2 hry
        intro j' kd' sc' h'
        simp only [d2SameLevelRule, Nat.not_lt_zero, beq_self_eq_true, ↓reduceIte, hsty] at h'
        split at h'
        · rename_i heq; exact by simpa [Bool.and_eq_true, beq_iff_eq] using heq
        · contradiction
      exact ⟨by simp [hrx], hpx, hry.trans hrx.symm, hpy, by simp [d2SameLevelRule, hsty]⟩
    · contradiction

theorem d2SameLevel_zero_minBounds (sub : UnitRule.{u}) :
    UnitMinBounds (d2SameLevelRule 0 sub) := by
  intro P _ k xs past i j sc kd hr
  simp only [d2SameLevelRule, Nat.not_lt_zero, ↓reduceIte] at hr
  split at hr
  · cases hst : d2SameLevelStep xs i with
    | none => simp [hst] at hr
    | some p =>
      rcases p with ⟨jt, kt⟩
      simp only [hst] at hr
      split at hr
      · rename_i heq
        obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq
        have hkv := (d2SameLevelStep_contracts_and_kind hst).2
        cases kd with
        | center => exact of_decide_eq_true (Bool.and_eq_true_iff.mp hkv).1
        | conn => exact hkv.1
      · contradiction
  · contradiction

private theorem d2SameLevel_step_after_conn {P : Type u} [LinearOrder P]
    {d : Nat} {sub : UnitRule.{u}} {xs : List (Seg P)} {past : List UnitEdge} {i j : Nat}
    (hr : (d2SameLevelRule d sub).rank d xs past i j .conn = some 0) :
    firstSeedFrom xs j = some j ∧ j + 3 ≤ xs.length := by
  simp only [d2SameLevelRule, Nat.lt_irrefl, beq_self_eq_true, ↓reduceIte] at hr
  cases hst : d2SameLevelStep xs i with
  | none => simp [hst] at hr
  | some p =>
    rcases p with ⟨jt, kt⟩
    simp only [hst] at hr
    split at hr
    · rename_i heq
      obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq
      unfold d2SameLevelStep at hst
      cases hf : firstSeedFrom xs i with
      | none => simp [hf] at hst
      | some s =>
        simp only [hf] at hst
        split at hst
        · simp at hst
        · simp at hst
          subst s
          obtain ⟨_, hj3, hcs⟩ := firstSeedFrom_bounds hf
          exact ⟨firstSeedFrom_eq_self_of_canSeed hcs, hj3⟩
    · contradiction

theorem d2SameLevel_hasCenterIfNonEmpty (d : Nat) (sub : UnitRule.{u})
    (hsub : HasCenterIfNonEmpty sub) :
    HasCenterIfNonEmpty (d2SameLevelRule d sub) := by
  intro P _ k xs es w hne
  by_cases hk : k < d
  · have wsub : WalkUnit sub k xs [] 0 es := by
      have hconv : ∀ (p : List UnitEdge) (i : Nat) (l : List UnitEdge),
          WalkUnit (d2SameLevelRule d sub) k xs p i l → WalkUnit sub k xs p i l := by
        intro p i l hw
        induction hw with
        | stop he =>
          exact .stop (by simpa only [UnitRule.ends, d2SameLevelRule, hk, ↓reduceIte] using he)
        | step hwin _ ih =>
          exact .step (by simpa only [winnersUnit, UnitRule.ends, UnitRule.preferred,
            d2SameLevelRule, hk, ↓reduceIte] using hwin) ih
      exact hconv [] 0 es w
    exact hsub k xs es wsub hne
  · cases w with
    | stop => contradiction
    | @step _ _ j kd rest hwin htail =>
      cases kd with
      | center => simp
      | conn =>
        obtain ⟨sc, hm⟩ := winner_mem_unit _ hwin
        obtain ⟨_, _, hr⟩ := mem_ends_unit _ hm
        have hkd : k = d := by
          simp only [d2SameLevelRule, hk, ↓reduceIte] at hr
          split at hr
          · exact beq_iff_eq.mp (by assumption)
          · contradiction
        subst hkd
        have hsc0 : sc = 0 := by
          simp only [d2SameLevelRule, Nat.lt_irrefl, beq_self_eq_true, ↓reduceIte] at hr
          cases hst : d2SameLevelStep xs 0 with
          | none => simp [hst] at hr
          | some p =>
            simp only [hst] at hr
            split at hr
            · simp at hr; exact hr.symm
            · contradiction
        subst hsc0
        obtain ⟨hfs, hj3⟩ := d2SameLevel_step_after_conn hr
        have hnext_rank : (d2SameLevelRule k sub).rank k xs [⟨0, j, .conn⟩] j (j + 3) .center = some 0 := by
          simp [d2SameLevelRule, d2SameLevelStep, hfs]
        have hnext_mem : (j + 3, UnitKind.center, 0) ∈
            (d2SameLevelRule k sub).ends k xs [⟨0, j, .conn⟩] j :=
          ranked_mem_unit _ (by omega) hj3 hnext_rank
        cases htail with
        | stop hempty => rw [hempty] at hnext_mem; simp at hnext_mem
        | @step _ _ j2 kd2 rest2 hwin2 _ =>
          obtain ⟨sc2, hm2⟩ := winner_mem_unit _ hwin2
          obtain ⟨_, _, hr2⟩ := mem_ends_unit _ hm2
          have hkd2 : kd2 = .center := by
            simp only [d2SameLevelRule, Nat.lt_irrefl, beq_self_eq_true, ↓reduceIte,
              d2SameLevelStep, hfs] at hr2
            split at hr2
            · rename_i heq; exact (by simpa [Bool.and_eq_true, beq_iff_eq] using heq : j2 = j + 3 ∧ kd2 = .center).2
            · contradiction
          subst hkd2
          simp

theorem d2SameLevel_zero_hasCenterIfNonEmpty (sub : UnitRule.{u}) :
    HasCenterIfNonEmpty (d2SameLevelRule 0 sub) := by
  intro P _ k xs es w hne
  cases w with
  | stop => contradiction
  | @step _ _ j kd rest hwin htail =>
    cases kd with
    | center => simp
    | conn =>
      obtain ⟨sc, hm⟩ := winner_mem_unit _ hwin
      obtain ⟨_, _, hr⟩ := mem_ends_unit _ hm
      have hk0 : k = 0 := by
        simp only [d2SameLevelRule, Nat.not_lt_zero, ↓reduceIte] at hr
        split at hr
        · exact beq_iff_eq.mp (by assumption)
        · contradiction
      subst hk0
      have hsc0 : sc = 0 := by
        simp only [d2SameLevelRule, Nat.not_lt_zero, beq_self_eq_true, ↓reduceIte] at hr
        cases hst : d2SameLevelStep xs 0 with
        | none => simp [hst] at hr
        | some p =>
          simp only [hst] at hr
          split at hr
          · simp at hr; exact hr.symm
          · contradiction
      subst hsc0
      obtain ⟨hfs, hj3⟩ := d2SameLevel_step_after_conn hr
      have hnext_rank : (d2SameLevelRule 0 sub).rank 0 xs [⟨0, j, .conn⟩] j (j + 3) .center = some 0 := by
        simp [d2SameLevelRule, d2SameLevelStep, hfs]
      have hnext_mem : (j + 3, UnitKind.center, 0) ∈
          (d2SameLevelRule 0 sub).ends 0 xs [⟨0, j, .conn⟩] j :=
        ranked_mem_unit _ (by omega) hj3 hnext_rank
      cases htail with
      | stop hempty => rw [hempty] at hnext_mem; simp at hnext_mem
      | @step _ _ j2 kd2 rest2 hwin2 _ =>
        obtain ⟨sc2, hm2⟩ := winner_mem_unit _ hwin2
        obtain ⟨_, _, hr2⟩ := mem_ends_unit _ hm2
        have hkd2 : kd2 = .center := by
          simp only [d2SameLevelRule, Nat.not_lt_zero, beq_self_eq_true, ↓reduceIte,
            d2SameLevelStep, hfs] at hr2
          split at hr2
          · rename_i heq; exact (by simpa [Bool.and_eq_true, beq_iff_eq] using heq : j2 = j + 3 ∧ kd2 = .center).2
          · contradiction
        subst hkd2
        simp

/-- 目标深度 0 的设计二同级别规则在任意有限交替段列上存在唯一口径二规范塔（沿用主干顶层只查起点 0）。 -/
theorem d2SameLevel_zero_tower_unique {P : Type u} [LinearOrder P] {dir : CoarseDirPolicy}
    {base : AltSeq P} (sub : UnitRule.{u}) :
    ∃ a : LocalCanonicalDecompD2 (d2SameLevelRule 0 sub) dir base,
      ∀ b : LocalCanonicalDecompD2 (d2SameLevelRule 0 sub) dir base, a = b :=
  d2_localCanonical_exists_unique
    (d2SameLevel_zero_det sub)
    (d2SameLevel_zero_minBounds sub)
    (d2SameLevel_zero_hasCenterIfNonEmpty sub)

/-- 结构不变式：目标深度 0 的设计二同级别规则的行走中，两个 `.conn` 单元永不相邻。 -/
theorem d2SameLevel_zero_no_adj_conn {P : Type u} [LinearOrder P] (sub : UnitRule.{u})
    (k : Nat) (xs : List (Seg P)) {p : List UnitEdge} {i : Nat} {es : List UnitEdge}
    (w : WalkUnit (d2SameLevelRule 0 sub) k xs p i es) :
    es.IsChain (fun a b => ¬ (a.kind = .conn ∧ b.kind = .conn)) := by
  induction w with
  | stop => exact .nil
  | @step p i j kd rest hwin htail ih =>
    cases htail with
    | stop => exact .singleton _
    | @step _ _ j2 kd2 rest2 hwin2 htail2 =>
      apply List.IsChain.cons_cons _ ih
      rintro ⟨hkd1, hkd2⟩
      subst hkd1; subst hkd2
      obtain ⟨sc1, hm1⟩ := winner_mem_unit _ hwin
      obtain ⟨_, _, hr1⟩ := mem_ends_unit _ hm1
      have hk0 : k = 0 := by
        simp only [d2SameLevelRule, Nat.not_lt_zero, ↓reduceIte] at hr1
        split at hr1
        · exact beq_iff_eq.mp (by assumption)
        · contradiction
      subst hk0
      have hsc0 : sc1 = 0 := by
        simp only [d2SameLevelRule, Nat.not_lt_zero, beq_self_eq_true, ↓reduceIte] at hr1
        cases hst : d2SameLevelStep xs i with
        | none => simp [hst] at hr1
        | some q =>
          simp only [hst] at hr1
          split at hr1
          · simp at hr1; exact hr1.symm
          · contradiction
      subst hsc0
      obtain ⟨hfs, _⟩ := d2SameLevel_step_after_conn hr1
      obtain ⟨sc2, hm2⟩ := winner_mem_unit _ hwin2
      obtain ⟨_, _, hr2⟩ := mem_ends_unit _ hm2
      simp only [d2SameLevelRule, Nat.not_lt_zero, beq_self_eq_true, ↓reduceIte,
        d2SameLevelStep, hfs] at hr2
      split at hr2
      · rename_i heq
        have hfalse : UnitKind.conn = UnitKind.center := by
          simp [Bool.and_eq_true, beq_iff_eq] at heq
        contradiction
      · contradiction

end D2SameLevel

/-! ## 二、设计二九段规则 `d2CarryRule`（合并前导 + 离开段连接 + 九段三分 + 开放末枢） -/

section D2Carry

variable {A B : Type u} [LinearOrder A] [LinearOrder B]

inductive D2CarryState where
  | fresh
  | leaveConn (stop : Nat)
  | nine2 (seed : Nat)
  | nine3 (seed : Nat)
  | invalid
  deriving DecidableEq, Repr

/-- 设计二九段单步：返回 `(stop, kind, isConfirmed, nextState)`。 -/
def d2CarryStep (xs : List (Seg A)) (st : D2CarryState) (i : Nat) :
    Option (Nat × UnitKind × Bool × D2CarryState) :=
  match st with
  | .invalid => none
  | .leaveConn stop =>
    if i + 1 == stop && stop ≤ xs.length then some (stop, .conn, true, .fresh) else none
  | .nine2 seed =>
    if i == seed + 3 && seed + 9 ≤ xs.length then
      let kd := if CanSeedCenter xs i then UnitKind.center else UnitKind.conn
      some (i + 3, kd, true, .nine3 seed)
    else none
  | .nine3 seed =>
    if i == seed + 6 && seed + 9 ≤ xs.length then
      let kd := if CanSeedCenter xs i then UnitKind.center else UnitKind.conn
      some (i + 3, kd, true, .fresh)
    else none
  | .fresh =>
    match firstSeedFrom xs i with
    | none => none
    | some s =>
      if s != i then some (s, .conn, true, .fresh)
      else if (Center.window? xs i (i + 9)).isSome then
        some (i + 3, .center, true, .nine2 i)
      else
        let e := i + extRun xs i
        if e < xs.length then
          if breaksWithLeaveConn xs i e then
            some (e - 1, .center, true, .leaveConn e)
          else
            some (e, .center, true, .fresh)
        else
          some (e, .center, false, .fresh)

/-- 历史回放仅接受已确认边（未确认开放末枢位于序列最右端 `e = xs.length`，实走中永不进入 `past`）。 -/
def stepD2CarryHistory (xs : List (Seg A)) (st : D2CarryState) (e : UnitEdge) : D2CarryState :=
  match d2CarryStep xs st e.start with
  | some (j, kd, true, st') => if j == e.stop && kd == e.kind then st' else .invalid
  | _ => .invalid

def evalD2CarryState (xs : List (Seg A)) (past : List UnitEdge) : D2CarryState :=
  past.reverse.foldl (stepD2CarryHistory xs) .fresh

/-- 设计二九段单元规则（每层同一规则）。 -/
def d2CarryRule : UnitRule.{u} where
  rank _ xs past i j kd :=
    match d2CarryStep xs (evalD2CarryState xs past) i with
    | some (j', kd', conf, _) =>
      if j == j' && kd == kd' then some (if conf then 2 else 0) else none
    | none => none
  confirmed _ xs past i j kd :=
    match d2CarryStep xs (evalD2CarryState xs past) i with
    | some (j', kd', conf, _) => j == j' && kd == kd' && conf
    | none => false

private theorem d2CarryStep_mapEmb (f : OrderEmb A B) (xs : List (Seg A))
    (st : D2CarryState) (i : Nat) :
    d2CarryStep (xs.map (Seg.mapEmb f)) st i = d2CarryStep xs st i := by
  cases st <;>
    simp [d2CarryStep, canSeedCenter_mapEmb, firstSeedFrom_mapEmb, window?_mapEmb,
      extRun_mapEmb, breaksWithLeaveConn_mapEmb]

private theorem d2CarryStep_dual (xs : List (Seg A)) (st : D2CarryState) (i : Nat) :
    d2CarryStep (xs.map dualSeg) st i = d2CarryStep xs st i := by
  cases st <;>
    simp [d2CarryStep, canSeedCenter_dual, firstSeedFrom_dual, window?_dual,
      extRun_dual, breaksWithLeaveConn_dual]

private theorem evalD2CarryState_mapEmb (f : OrderEmb A B) (xs : List (Seg A))
    (past : List UnitEdge) :
    evalD2CarryState (xs.map (Seg.mapEmb f)) past = evalD2CarryState xs past := by
  unfold evalD2CarryState
  suffices ∀ (st : D2CarryState) (l : List UnitEdge),
      l.foldl (stepD2CarryHistory (xs.map (Seg.mapEmb f))) st =
      l.foldl (stepD2CarryHistory xs) st from this .fresh past.reverse
  intro st l
  induction l generalizing st with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons, stepD2CarryHistory, d2CarryStep_mapEmb]
    exact ih _

private theorem evalD2CarryState_dual (xs : List (Seg A)) (past : List UnitEdge) :
    evalD2CarryState (xs.map dualSeg) past = evalD2CarryState xs past := by
  unfold evalD2CarryState
  suffices ∀ (st : D2CarryState) (l : List UnitEdge),
      l.foldl (stepD2CarryHistory (xs.map dualSeg)) st =
      l.foldl (stepD2CarryHistory xs) st from this .fresh past.reverse
  intro st l
  induction l generalizing st with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons, stepD2CarryHistory, d2CarryStep_dual]
    exact ih _

private theorem d2CarryStep_confirmed_prefix {xs ys : List (Seg A)} (h : xs <+: ys)
    {st : D2CarryState} {i j : Nat} {kd : UnitKind} {st' : D2CarryState}
    (hs : d2CarryStep xs st i = some (j, kd, true, st')) :
    d2CarryStep ys st i = some (j, kd, true, st') := by
  have hlen := h.length_le
  cases st with
  | invalid => simp [d2CarryStep] at hs
  | leaveConn stop =>
    dsimp only [d2CarryStep] at hs ⊢
    split at hs
    · rename_i hc
      obtain ⟨h1, h2⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hc
      have hc' : (i + 1 == stop && decide (stop ≤ ys.length)) = true := by simp [h1]; omega
      simp only [hc', ↓reduceIte]
      exact hs
    · contradiction
  | nine2 seed =>
    dsimp only [d2CarryStep] at hs ⊢
    split at hs
    · rename_i hc
      obtain ⟨rfl, h9⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hc
      have hc' : (seed + 3 == seed + 3 && decide (seed + 9 ≤ ys.length)) = true := by simp; omega
      simp only [hc', ↓reduceIte, canSeedCenter_prefix h (show (seed + 3) + 3 ≤ xs.length by omega)]
      exact hs
    · contradiction
  | nine3 seed =>
    dsimp only [d2CarryStep] at hs ⊢
    split at hs
    · rename_i hc
      obtain ⟨rfl, h9⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hc
      have hc' : (seed + 6 == seed + 6 && decide (seed + 9 ≤ ys.length)) = true := by simp; omega
      simp only [hc', ↓reduceIte, canSeedCenter_prefix h (show (seed + 6) + 3 ≤ xs.length by omega)]
      exact hs
    · contradiction
  | fresh =>
    dsimp only [d2CarryStep] at hs ⊢
    cases hf : firstSeedFrom xs i with
    | none => simp [hf] at hs
    | some s =>
      simp only [hf] at hs
      simp only [firstSeedFrom_prefix h hf]
      split at hs
      · rename_i hne
        simp only [hne, ↓reduceIte]
        exact hs
      · rename_i heq
        have hsi : s = i := by simpa using heq
        subst hsi
        have hcs : CanSeedCenter xs s = true := (firstSeedFrom_bounds hf).2.2
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        split at hs
        · rename_i hw9
          obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw9
          have h9le : s + 9 ≤ xs.length := (win_fields hz).2.2
          have hw9y : (Center.window? ys s (s + 9)).isSome = true := by
            rw [window?_prefix h h9le, hz]; rfl
          simp only [hw9y, ↓reduceIte]
          exact hs
        · rename_i hnw9
          split at hs
          · rename_i helt
            have hext : extRun ys s = extRun xs s := extRun_prefix_of_lt h hcs helt
            have hnw9y : (Center.window? ys s (s + 9)).isSome = false := by
              by_contra hcon
              have htrue : (Center.window? ys s (s + 9)).isSome = true := by
                cases h1 : (Center.window? ys s (s + 9)).isSome <;> simp_all
              have hge9 : 9 ≤ extRun ys s := ((window9_iff_extRun_ge9 ys s).mp htrue).2
              rw [hext] at hge9
              exact hnw9 ((window9_iff_extRun_ge9 xs s).mpr ⟨hcs, hge9⟩)
            have helt' : s + extRun xs s < ys.length := by omega
            simp only [hnw9y, Bool.false_eq_true, ↓reduceIte, hext, helt',
              breaksWithLeaveConn_prefix h helt]
            exact hs
          · simp at hs

private theorem foldl_d2Carry_invalid (xs : List (Seg A)) (l : List UnitEdge) :
    l.foldl (stepD2CarryHistory xs) .invalid = .invalid := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons, stepD2CarryHistory, d2CarryStep]
    exact ih

private theorem evalD2CarryState_prefix {xs ys : List (Seg A)} (h : xs <+: ys)
    {past : List UnitEdge} (hne : evalD2CarryState xs past ≠ .invalid) :
    evalD2CarryState ys past = evalD2CarryState xs past := by
  unfold evalD2CarryState at hne ⊢
  suffices ∀ (st : D2CarryState) (l : List UnitEdge),
      l.foldl (stepD2CarryHistory xs) st ≠ .invalid →
      l.foldl (stepD2CarryHistory ys) st = l.foldl (stepD2CarryHistory xs) st
    from this .fresh past.reverse hne
  intro st l
  induction l generalizing st with
  | nil => intro _; rfl
  | cons e rest ih =>
    intro hgood
    simp only [List.foldl_cons] at hgood ⊢
    have hstep_ne : stepD2CarryHistory xs st e ≠ .invalid := by
      intro hinv
      rw [hinv, foldl_d2Carry_invalid] at hgood
      exact hgood rfl
    have hstep_eq : stepD2CarryHistory ys st e = stepD2CarryHistory xs st e := by
      unfold stepD2CarryHistory at hstep_ne ⊢
      cases hs : d2CarryStep xs st e.start with
      | none => simp [hs] at hstep_ne
      | some res =>
        rcases res with ⟨j, kd, conf, st'⟩
        cases conf with
        | false => simp [hs] at hstep_ne
        | true => rw [d2CarryStep_confirmed_prefix h hs]
    rw [hstep_eq]
    exact ih _ hgood

private theorem d2CarryStep_contracts_and_kind {xs : List (Seg A)} {st : D2CarryState}
    {i j : Nat} {kd : UnitKind} {conf : Bool} {st' : D2CarryState}
    (hs : d2CarryStep xs st i = some (j, kd, conf, st')) :
    (i < j ∧ j ≤ xs.length) ∧ KindValidAt xs i j kd := by
  cases st with
  | invalid => simp [d2CarryStep] at hs
  | leaveConn stop =>
    dsimp only [d2CarryStep] at hs
    split at hs
    · rename_i hc
      obtain ⟨h1, h2⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hc
      simp at hs; obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
      exact ⟨⟨by omega, h2⟩, ⟨by omega, noSeedInside_of_len_lt3 xs (by omega)⟩⟩
    · contradiction
  | nine2 seed =>
    dsimp only [d2CarryStep] at hs
    split at hs
    · rename_i hc
      obtain ⟨rfl, h9⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, hkd, _, _⟩ := hs
      cases hcs : CanSeedCenter xs (seed + 3) with
      | true =>
        simp [hcs] at hkd; subst hkd
        exact ⟨⟨by omega, by omega⟩, hasSeedInside_of_start xs (by omega) hcs⟩
      | false =>
        simp [hcs] at hkd; subst hkd
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, noSeedInside_of_three_false xs hcs⟩⟩
    · contradiction
  | nine3 seed =>
    dsimp only [d2CarryStep] at hs
    split at hs
    · rename_i hc
      obtain ⟨rfl, h9⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, hkd, _, _⟩ := hs
      cases hcs : CanSeedCenter xs (seed + 6) with
      | true =>
        simp [hcs] at hkd; subst hkd
        exact ⟨⟨by omega, by omega⟩, hasSeedInside_of_start xs (by omega) hcs⟩
      | false =>
        simp [hcs] at hkd; subst hkd
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, noSeedInside_of_three_false xs hcs⟩⟩
    · contradiction
  | fresh =>
    dsimp only [d2CarryStep] at hs
    cases hf : firstSeedFrom xs i with
    | none => simp [hf] at hs
    | some s =>
      simp only [hf] at hs
      obtain ⟨his, hs3, hcs⟩ := firstSeedFrom_bounds hf
      split at hs
      · rename_i hne
        have hne' : s ≠ i := by simpa using hne
        simp at hs; obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, noSeedInside_of_firstSeedFrom hf⟩⟩
      · rename_i heq
        have hsi : s = i := by simpa using heq
        subst hsi
        obtain ⟨hge3, hebound, _⟩ := window?_extRun_of_canSeed hcs
        split at hs
        · simp at hs; obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
          exact ⟨⟨by omega, hs3⟩, hasSeedInside_of_start xs (by omega) hcs⟩
        · split at hs
          · rename_i helt
            split at hs
            · rename_i hbrk
              have h4 : s + 4 ≤ s + extRun xs s :=
                of_decide_eq_true (Bool.and_eq_true_iff.mp hbrk).1
              simp at hs; obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
              exact ⟨⟨by omega, by omega⟩, hasSeedInside_of_start xs (by omega) hcs⟩
            · simp at hs; obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
              exact ⟨⟨by omega, hebound⟩, hasSeedInside_of_start xs (by omega) hcs⟩
          · simp at hs; obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
            exact ⟨⟨by omega, hebound⟩, hasSeedInside_of_start xs (by omega) hcs⟩

theorem d2Carry_det : DeterministicUnitRule d2CarryRule.{u} := by
  intro P _ k xs past i
  dsimp only
  intro hn
  apply det_of_unique_rank _ k xs past i
  · intro j1 k1 sc1 j2 k2 sc2 h1 h2
    simp only [d2CarryRule] at h1 h2
    cases hst : d2CarryStep xs (evalD2CarryState xs past) i with
    | none => simp [hst] at h1
    | some p =>
      rcases p with ⟨jt, kt, cf, _⟩
      simp only [hst, Bool.and_eq_true, beq_iff_eq] at h1 h2
      split at h1 <;> try contradiction
      split at h2 <;> try contradiction
      rename_i e1 e2
      exact ⟨e1.1.trans e2.1.symm, e1.2.trans e2.2.symm⟩
  · exact hn

theorem d2Carry_contracts : ULawContracts d2CarryRule.{u} := by
  intro P _ k xs past i j kd hr
  simp only [d2CarryRule] at hr
  cases hst : d2CarryStep xs (evalD2CarryState xs past) i with
  | none => simp [hst] at hr
  | some p =>
    rcases p with ⟨jt, kt, cf, st'⟩
    simp only [hst] at hr
    split at hr
    · rename_i heq
      obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq
      exact (d2CarryStep_contracts_and_kind hst).1
    · simp at hr

theorem d2Carry_kindValid : ULawKindValid d2CarryRule.{u} := by
  intro P _ k xs past i j kd hr
  simp only [d2CarryRule] at hr
  cases hst : d2CarryStep xs (evalD2CarryState xs past) i with
  | none => simp [hst] at hr
  | some p =>
    rcases p with ⟨jt, kt, cf, st'⟩
    simp only [hst] at hr
    split at hr
    · rename_i heq
      obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq
      have hkv := (d2CarryStep_contracts_and_kind hst).2
      cases kd <;> exact hkv
    · simp at hr

theorem d2Carry_orderInvariant : ULawOrderInvariant d2CarryRule.{u} := by
  intro P Q _ _ k xs f past i j kd
  simp [d2CarryRule, evalD2CarryState_mapEmb, d2CarryStep_mapEmb]

theorem d2Carry_mirrorInvariant : ULawMirrorInvariant d2CarryRule.{u} := by
  intro P _ k xs past i j kd
  simp [d2CarryRule, evalD2CarryState_dual, d2CarryStep_dual]

theorem d2Carry_stable : ULawStable d2CarryRule.{u} := by
  intro P _ k xs ys past i j kd hcf hpre
  simp only [d2CarryRule] at hcf
  cases hst : d2CarryStep xs (evalD2CarryState xs past) i with
  | none => simp [hst] at hcf
  | some p =>
    rcases p with ⟨jt, kt, cf, st'⟩
    simp only [hst] at hcf
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hcf
    have hne : evalD2CarryState xs past ≠ .invalid := by
      intro hinv; rw [hinv] at hst; simp [d2CarryStep] at hst
    have hev : evalD2CarryState ys past = evalD2CarryState xs past :=
      evalD2CarryState_prefix hpre hne
    have hsty : d2CarryStep ys (evalD2CarryState ys past) i = some (j, kd, true, st') := by
      rw [hev]; exact d2CarryStep_confirmed_prefix hpre hst
    have hb := (d2CarryStep_contracts_and_kind hst).1
    have hby := (d2CarryStep_contracts_and_kind hsty).1
    have hrx : d2CarryRule.rank k xs past i j kd = some 2 := by simp [d2CarryRule, hst]
    have hry : d2CarryRule.rank k ys past i j kd = some 2 := by simp [d2CarryRule, hsty]
    have hpx : d2CarryRule.preferred k xs past i j kd = true := by
      apply preferred_of_unique_rank _ hb.1 hb.2 hrx
      intro j' kd' sc' h'
      simp only [d2CarryRule, hst] at h'
      split at h'
      · rename_i heq; exact by simpa [Bool.and_eq_true, beq_iff_eq] using heq
      · contradiction
    have hpy : d2CarryRule.preferred k ys past i j kd = true := by
      apply preferred_of_unique_rank _ hby.1 hby.2 hry
      intro j' kd' sc' h'
      simp only [d2CarryRule, hsty] at h'
      split at h'
      · rename_i heq; exact by simpa [Bool.and_eq_true, beq_iff_eq] using heq
      · contradiction
    exact ⟨by simp [hrx], hpx, hry.trans hrx.symm, hpy, by simp [d2CarryRule, hsty]⟩

theorem d2Carry_interfaceLaws : UnitInterfaceLaws d2CarryRule.{u} :=
  unitInterfaceLaws_of_clauses
    d2Carry_contracts d2Carry_kindValid d2Carry_orderInvariant
    d2Carry_mirrorInvariant d2Carry_stable

theorem d2Carry_minBounds : UnitMinBounds d2CarryRule.{u} :=
  unitMinBounds_of_kindValid d2Carry_kindValid

theorem d2Carry_hasCenterIfNonEmpty : HasCenterIfNonEmpty d2CarryRule.{u} := by
  intro P _ k xs es w hne
  cases w with
  | stop => contradiction
  | @step _ _ j kd rest hwin htail =>
    cases kd with
    | center => simp
    | conn =>
      obtain ⟨sc, hm⟩ := winner_mem_unit _ hwin
      obtain ⟨_, _, hr⟩ := mem_ends_unit _ hm
      simp only [d2CarryRule, evalD2CarryState, List.reverse_nil, List.foldl_nil] at hr
      cases hst : d2CarryStep xs .fresh 0 with
      | none => simp [hst] at hr
      | some p =>
        rcases p with ⟨jt, kt, cf, st'⟩
        simp only [hst] at hr
        split at hr
        · rename_i heq
          obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq
          dsimp only [d2CarryStep] at hst
          cases hf : firstSeedFrom xs 0 with
          | none => simp [hf] at hst
          | some s =>
            simp only [hf] at hst
            split at hst
            · rename_i hne0
              simp only [Option.some.injEq, Prod.mk.injEq] at hst
              obtain ⟨rfl, _, rfl, rfl⟩ := hst
              obtain ⟨_, _, hcs⟩ := firstSeedFrom_bounds hf
              have hfs : firstSeedFrom xs s = some s := firstSeedFrom_eq_self_of_canSeed hcs
              have hev1 : evalD2CarryState xs [⟨0, s, .conn⟩] = .fresh := by
                simp only [evalD2CarryState, List.reverse_singleton, List.foldl_cons, List.foldl_nil,
                  stepD2CarryHistory]
                dsimp only [d2CarryStep]
                simp [hf, hne0]
              have hstepj : ∃ j2 cf2 st2, d2CarryStep xs .fresh s = some (j2, .center, cf2, st2) := by
                dsimp only [d2CarryStep]
                rw [hfs]
                simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                split
                · exact ⟨s + 3, true, .nine2 s, rfl⟩
                · split
                  · split
                    · exact ⟨s + extRun xs s - 1, true, .leaveConn (s + extRun xs s), rfl⟩
                    · exact ⟨s + extRun xs s, true, .fresh, rfl⟩
                  · exact ⟨s + extRun xs s, false, .fresh, rfl⟩
              obtain ⟨j2, cf2, st2, hstj⟩ := hstepj
              have hb2 := (d2CarryStep_contracts_and_kind hstj).1
              have hr2 : d2CarryRule.rank k xs [⟨0, s, .conn⟩] s j2 .center =
                  some (if cf2 then 2 else 0) := by
                simp [d2CarryRule, hev1, hstj]
              have hm2 := ranked_mem_unit _ hb2.1 hb2.2 hr2
              cases htail with
              | stop hempty => rw [hempty] at hm2; simp at hm2
              | @step _ _ j3 kd3 rest3 hwin3 _ =>
                obtain ⟨sc3, hm3⟩ := winner_mem_unit _ hwin3
                obtain ⟨_, _, hr3⟩ := mem_ends_unit _ hm3
                simp only [d2CarryRule, hev1, hstj] at hr3
                split at hr3
                · rename_i heq3
                  have hkd3 : kd3 = .center :=
                    (by simpa [Bool.and_eq_true, beq_iff_eq] using heq3 : j3 = j2 ∧ kd3 = .center).2
                  subst hkd3
                  simp
                · contradiction
            · split at hst
              · simp at hst
              · split at hst
                · split at hst <;> simp at hst
                · simp at hst
        · contradiction

/-- 设计二九段规则在任意有限交替段列上存在唯一口径二规范塔（沿用主干顶层只查起点 0）。 -/
theorem d2Carry_tower_unique {P : Type u} [LinearOrder P] {dir : CoarseDirPolicy}
    {base : AltSeq P} :
    ∃ a : LocalCanonicalDecompD2 d2CarryRule.{u} dir base,
      ∀ b : LocalCanonicalDecompD2 d2CarryRule.{u} dir base, a = b :=
  d2_localCanonical_exists_unique d2Carry_det d2Carry_minBounds d2Carry_hasCenterIfNonEmpty

/-- 以 `d2CarryRule` 为委托的任意目标深度设计二同级别规则，满足五项接口律与口径二规范塔存在唯一。 -/
theorem d2SameLevel_carry_interfaceLaws (d : Nat) :
    UnitInterfaceLaws (d2SameLevelRule d d2CarryRule.{u}) :=
  d2SameLevel_interfaceLaws d d2CarryRule
    d2Carry_contracts d2Carry_kindValid d2Carry_orderInvariant
    d2Carry_mirrorInvariant d2Carry_stable

theorem d2SameLevel_carry_tower_unique {P : Type u} [LinearOrder P] {dir : CoarseDirPolicy}
    {base : AltSeq P} (d : Nat) :
    ∃ a : LocalCanonicalDecompD2 (d2SameLevelRule d d2CarryRule.{u}) dir base,
      ∀ b : LocalCanonicalDecompD2 (d2SameLevelRule d d2CarryRule.{u}) dir base, a = b :=
  d2_localCanonical_exists_unique
    (d2SameLevel_det d d2CarryRule d2Carry_det)
    (unitMinBounds_of_kindValid (d2SameLevel_kindValid d d2CarryRule d2Carry_kindValid))
    (d2SameLevel_hasCenterIfNonEmpty d d2CarryRule d2Carry_hasCenterIfNonEmpty)

end D2Carry

/-! ## 三、设计二无上限规则 `d2NoCapRule`（合并前导 + `firstOnlineBreakLeave?` 离开段连接，`Type 0`） -/

section D2NoCap

variable {A B : Type} [LinearOrder A] [LinearOrder B]

inductive D2NoCapState where
  | fresh
  | leaveConn (stop : Nat)
  | invalid
  deriving DecidableEq, Repr

def d2NoCapStep (xs : List (Seg A)) (st : D2NoCapState) (i : Nat) :
    Option (Nat × UnitKind × Bool × D2NoCapState) :=
  match st with
  | .invalid => none
  | .leaveConn stop =>
    if i + 1 == stop && stop ≤ xs.length then some (stop, .conn, true, .fresh) else none
  | .fresh =>
    match firstSeedFrom xs i with
    | none => none
    | some s =>
      if s != i then some (s, .conn, true, .fresh)
      else match firstOnlineBreakLeave? xs i false with
        | some k => some (k, .center, true, .leaveConn (k + 1))
        | none => some (i + extRun xs i, .center, false, .fresh)

def stepD2NoCapHistory (xs : List (Seg A)) (st : D2NoCapState) (e : UnitEdge) : D2NoCapState :=
  match d2NoCapStep xs st e.start with
  | some (j, kd, true, st') => if j == e.stop && kd == e.kind then st' else .invalid
  | _ => .invalid

def evalD2NoCapState (xs : List (Seg A)) (past : List UnitEdge) : D2NoCapState :=
  past.reverse.foldl (stepD2NoCapHistory xs) .fresh

/-- 设计二无上限单元规则（位于 `Type 0`）。 -/
def d2NoCapRule : UnitRule.{0} where
  rank _ xs past i j kd :=
    match d2NoCapStep xs (evalD2NoCapState xs past) i with
    | some (j', kd', conf, _) =>
      if j == j' && kd == kd' then some (if conf then 2 else 0) else none
    | none => none
  confirmed _ xs past i j kd :=
    match d2NoCapStep xs (evalD2NoCapState xs past) i with
    | some (j', kd', conf, _) => j == j' && kd == kd' && conf
    | none => false

private theorem d2NoCapStep_mapEmb (f : OrderEmb A B) (xs : List (Seg A))
    (st : D2NoCapState) (i : Nat) :
    d2NoCapStep (xs.map (Seg.mapEmb f)) st i = d2NoCapStep xs st i := by
  cases st <;>
    simp [d2NoCapStep, firstSeedFrom_mapEmb, firstOnlineBreakLeave?_mapEmb, extRun_mapEmb]

private theorem d2NoCapStep_dual (xs : List (Seg A)) (st : D2NoCapState) (i : Nat) :
    d2NoCapStep (xs.map dualSeg) st i = d2NoCapStep xs st i := by
  cases st <;>
    simp [d2NoCapStep, firstSeedFrom_dual, firstOnlineBreakLeave?_dual, extRun_dual]

private theorem evalD2NoCapState_mapEmb (f : OrderEmb A B) (xs : List (Seg A))
    (past : List UnitEdge) :
    evalD2NoCapState (xs.map (Seg.mapEmb f)) past = evalD2NoCapState xs past := by
  unfold evalD2NoCapState
  suffices ∀ (st : D2NoCapState) (l : List UnitEdge),
      l.foldl (stepD2NoCapHistory (xs.map (Seg.mapEmb f))) st =
      l.foldl (stepD2NoCapHistory xs) st from this .fresh past.reverse
  intro st l
  induction l generalizing st with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons, stepD2NoCapHistory, d2NoCapStep_mapEmb]
    exact ih _

private theorem evalD2NoCapState_dual (xs : List (Seg A)) (past : List UnitEdge) :
    evalD2NoCapState (xs.map dualSeg) past = evalD2NoCapState xs past := by
  unfold evalD2NoCapState
  suffices ∀ (st : D2NoCapState) (l : List UnitEdge),
      l.foldl (stepD2NoCapHistory (xs.map dualSeg)) st =
      l.foldl (stepD2NoCapHistory xs) st from this .fresh past.reverse
  intro st l
  induction l generalizing st with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons, stepD2NoCapHistory, d2NoCapStep_dual]
    exact ih _

private theorem d2NoCapStep_confirmed_prefix {xs ys : List (Seg A)} (h : xs <+: ys)
    {st : D2NoCapState} {i j : Nat} {kd : UnitKind} {st' : D2NoCapState}
    (hs : d2NoCapStep xs st i = some (j, kd, true, st')) :
    d2NoCapStep ys st i = some (j, kd, true, st') := by
  have hlen := h.length_le
  cases st with
  | invalid => simp [d2NoCapStep] at hs
  | leaveConn stop =>
    dsimp only [d2NoCapStep] at hs ⊢
    split at hs
    · rename_i hc
      obtain ⟨h1, h2⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hc
      have hc' : (i + 1 == stop && decide (stop ≤ ys.length)) = true := by simp [h1]; omega
      simp only [hc', ↓reduceIte]
      exact hs
    · contradiction
  | fresh =>
    dsimp only [d2NoCapStep] at hs ⊢
    cases hf : firstSeedFrom xs i with
    | none => simp [hf] at hs
    | some s =>
      simp only [hf] at hs
      simp only [firstSeedFrom_prefix h hf]
      split at hs
      · rename_i hne
        simp only [hne, ↓reduceIte]
        exact hs
      · rename_i heq
        have hsi : s = i := by simpa using heq
        subst hsi
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        cases hb : firstOnlineBreakLeave? xs s false with
        | none => simp [hb] at hs
        | some k =>
          rw [hb] at hs
          rw [firstOnlineBreakLeave?_prefix h hb]
          exact hs

private theorem foldl_d2NoCap_invalid (xs : List (Seg A)) (l : List UnitEdge) :
    l.foldl (stepD2NoCapHistory xs) .invalid = .invalid := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons, stepD2NoCapHistory, d2NoCapStep]
    exact ih

private theorem evalD2NoCapState_prefix {xs ys : List (Seg A)} (h : xs <+: ys)
    {past : List UnitEdge} (hne : evalD2NoCapState xs past ≠ .invalid) :
    evalD2NoCapState ys past = evalD2NoCapState xs past := by
  unfold evalD2NoCapState at hne ⊢
  suffices ∀ (st : D2NoCapState) (l : List UnitEdge),
      l.foldl (stepD2NoCapHistory xs) st ≠ .invalid →
      l.foldl (stepD2NoCapHistory ys) st = l.foldl (stepD2NoCapHistory xs) st
    from this .fresh past.reverse hne
  intro st l
  induction l generalizing st with
  | nil => intro _; rfl
  | cons e rest ih =>
    intro hgood
    simp only [List.foldl_cons] at hgood ⊢
    have hstep_ne : stepD2NoCapHistory xs st e ≠ .invalid := by
      intro hinv
      rw [hinv, foldl_d2NoCap_invalid] at hgood
      exact hgood rfl
    have hstep_eq : stepD2NoCapHistory ys st e = stepD2NoCapHistory xs st e := by
      unfold stepD2NoCapHistory at hstep_ne ⊢
      cases hs : d2NoCapStep xs st e.start with
      | none => simp [hs] at hstep_ne
      | some res =>
        rcases res with ⟨j, kd, conf, st'⟩
        cases conf with
        | false => simp [hs] at hstep_ne
        | true => rw [d2NoCapStep_confirmed_prefix h hs]
    rw [hstep_eq]
    exact ih _ hgood

private theorem d2NoCapStep_contracts_and_kind {xs : List (Seg A)} {st : D2NoCapState}
    {i j : Nat} {kd : UnitKind} {conf : Bool} {st' : D2NoCapState}
    (hs : d2NoCapStep xs st i = some (j, kd, conf, st')) :
    (i < j ∧ j ≤ xs.length) ∧ KindValidAt xs i j kd := by
  cases st with
  | invalid => simp [d2NoCapStep] at hs
  | leaveConn stop =>
    dsimp only [d2NoCapStep] at hs
    split at hs
    · rename_i hc
      obtain ⟨h1, h2⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hc
      simp at hs; obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
      exact ⟨⟨by omega, h2⟩, ⟨by omega, noSeedInside_of_len_lt3 xs (by omega)⟩⟩
    · contradiction
  | fresh =>
    dsimp only [d2NoCapStep] at hs
    cases hf : firstSeedFrom xs i with
    | none => simp [hf] at hs
    | some s =>
      simp only [hf] at hs
      obtain ⟨his, hs3, hcs⟩ := firstSeedFrom_bounds hf
      split at hs
      · rename_i hne
        have hne' : s ≠ i := by simpa using hne
        simp at hs; obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, noSeedInside_of_firstSeedFrom hf⟩⟩
      · rename_i heq
        have hsi : s = i := by simpa using heq
        subst hsi
        cases hb : firstOnlineBreakLeave? xs s false with
        | some k =>
          simp [hb] at hs; obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
          obtain ⟨hk3, hklt⟩ := firstOnlineBreakLeave?_bounds hb
          exact ⟨⟨by omega, by omega⟩, hasSeedInside_of_start xs hk3 hcs⟩
        | none =>
          simp [hb] at hs; obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
          obtain ⟨hge3, hebound, _⟩ := window?_extRun_of_canSeed hcs
          exact ⟨⟨by omega, hebound⟩, hasSeedInside_of_start xs (by omega) hcs⟩

theorem d2NoCap_det : DeterministicUnitRule d2NoCapRule := by
  intro P _ k xs past i
  dsimp only
  intro hn
  apply det_of_unique_rank _ k xs past i
  · intro j1 k1 sc1 j2 k2 sc2 h1 h2
    simp only [d2NoCapRule] at h1 h2
    cases hst : d2NoCapStep xs (evalD2NoCapState xs past) i with
    | none => simp [hst] at h1
    | some p =>
      rcases p with ⟨jt, kt, cf, _⟩
      simp only [hst, Bool.and_eq_true, beq_iff_eq] at h1 h2
      split at h1 <;> try contradiction
      split at h2 <;> try contradiction
      rename_i e1 e2
      exact ⟨e1.1.trans e2.1.symm, e1.2.trans e2.2.symm⟩
  · exact hn

theorem d2NoCap_contracts : ULawContracts d2NoCapRule := by
  intro P _ k xs past i j kd hr
  simp only [d2NoCapRule] at hr
  cases hst : d2NoCapStep xs (evalD2NoCapState xs past) i with
  | none => simp [hst] at hr
  | some p =>
    rcases p with ⟨jt, kt, cf, st'⟩
    simp only [hst] at hr
    split at hr
    · rename_i heq
      obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq
      exact (d2NoCapStep_contracts_and_kind hst).1
    · simp at hr

theorem d2NoCap_kindValid : ULawKindValid d2NoCapRule := by
  intro P _ k xs past i j kd hr
  simp only [d2NoCapRule] at hr
  cases hst : d2NoCapStep xs (evalD2NoCapState xs past) i with
  | none => simp [hst] at hr
  | some p =>
    rcases p with ⟨jt, kt, cf, st'⟩
    simp only [hst] at hr
    split at hr
    · rename_i heq
      obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq
      have hkv := (d2NoCapStep_contracts_and_kind hst).2
      cases kd <;> exact hkv
    · simp at hr

theorem d2NoCap_orderInvariant : ULawOrderInvariant d2NoCapRule := by
  intro P Q _ _ k xs f past i j kd
  simp [d2NoCapRule, evalD2NoCapState_mapEmb, d2NoCapStep_mapEmb]

theorem d2NoCap_mirrorInvariant : ULawMirrorInvariant d2NoCapRule := by
  intro P _ k xs past i j kd
  simp [d2NoCapRule, evalD2NoCapState_dual, d2NoCapStep_dual]

theorem d2NoCap_stable : ULawStable d2NoCapRule := by
  intro P _ k xs ys past i j kd hcf hpre
  simp only [d2NoCapRule] at hcf
  cases hst : d2NoCapStep xs (evalD2NoCapState xs past) i with
  | none => simp [hst] at hcf
  | some p =>
    rcases p with ⟨jt, kt, cf, st'⟩
    simp only [hst] at hcf
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hcf
    have hne : evalD2NoCapState xs past ≠ .invalid := by
      intro hinv; rw [hinv] at hst; simp [d2NoCapStep] at hst
    have hev : evalD2NoCapState ys past = evalD2NoCapState xs past :=
      evalD2NoCapState_prefix hpre hne
    have hsty : d2NoCapStep ys (evalD2NoCapState ys past) i = some (j, kd, true, st') := by
      rw [hev]; exact d2NoCapStep_confirmed_prefix hpre hst
    have hb := (d2NoCapStep_contracts_and_kind hst).1
    have hby := (d2NoCapStep_contracts_and_kind hsty).1
    have hrx : d2NoCapRule.rank k xs past i j kd = some 2 := by simp [d2NoCapRule, hst]
    have hry : d2NoCapRule.rank k ys past i j kd = some 2 := by simp [d2NoCapRule, hsty]
    have hpx : d2NoCapRule.preferred k xs past i j kd = true := by
      apply preferred_of_unique_rank _ hb.1 hb.2 hrx
      intro j' kd' sc' h'
      simp only [d2NoCapRule, hst] at h'
      split at h'
      · rename_i heq; exact by simpa [Bool.and_eq_true, beq_iff_eq] using heq
      · contradiction
    have hpy : d2NoCapRule.preferred k ys past i j kd = true := by
      apply preferred_of_unique_rank _ hby.1 hby.2 hry
      intro j' kd' sc' h'
      simp only [d2NoCapRule, hsty] at h'
      split at h'
      · rename_i heq; exact by simpa [Bool.and_eq_true, beq_iff_eq] using heq
      · contradiction
    exact ⟨by simp [hrx], hpx, hry.trans hrx.symm, hpy, by simp [d2NoCapRule, hsty]⟩

theorem d2NoCap_interfaceLaws : UnitInterfaceLaws d2NoCapRule :=
  unitInterfaceLaws_of_clauses
    d2NoCap_contracts d2NoCap_kindValid d2NoCap_orderInvariant
    d2NoCap_mirrorInvariant d2NoCap_stable

theorem d2NoCap_minBounds : UnitMinBounds d2NoCapRule :=
  unitMinBounds_of_kindValid d2NoCap_kindValid

theorem d2NoCap_hasCenterIfNonEmpty : HasCenterIfNonEmpty d2NoCapRule := by
  intro P _ k xs es w hne
  cases w with
  | stop => contradiction
  | @step _ _ j kd rest hwin htail =>
    cases kd with
    | center => simp
    | conn =>
      obtain ⟨sc, hm⟩ := winner_mem_unit _ hwin
      obtain ⟨_, _, hr⟩ := mem_ends_unit _ hm
      simp only [d2NoCapRule, evalD2NoCapState, List.reverse_nil, List.foldl_nil] at hr
      cases hst : d2NoCapStep xs .fresh 0 with
      | none => simp [hst] at hr
      | some p =>
        rcases p with ⟨jt, kt, cf, st'⟩
        simp only [hst] at hr
        split at hr
        · rename_i heq
          obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq
          dsimp only [d2NoCapStep] at hst
          cases hf : firstSeedFrom xs 0 with
          | none => simp [hf] at hst
          | some s =>
            simp only [hf] at hst
            split at hst
            · rename_i hne0
              simp only [Option.some.injEq, Prod.mk.injEq] at hst
              obtain ⟨rfl, _, rfl, rfl⟩ := hst
              obtain ⟨_, _, hcs⟩ := firstSeedFrom_bounds hf
              have hfs : firstSeedFrom xs s = some s := firstSeedFrom_eq_self_of_canSeed hcs
              have hev1 : evalD2NoCapState xs [⟨0, s, .conn⟩] = .fresh := by
                simp only [evalD2NoCapState, List.reverse_singleton, List.foldl_cons, List.foldl_nil,
                  stepD2NoCapHistory]
                dsimp only [d2NoCapStep]
                simp [hf, hne0]
              have hstepj : ∃ j2 cf2 st2, d2NoCapStep xs .fresh s = some (j2, .center, cf2, st2) := by
                dsimp only [d2NoCapStep]
                rw [hfs]
                simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                cases firstOnlineBreakLeave? xs s false with
                | some kk => exact ⟨kk, true, .leaveConn (kk + 1), rfl⟩
                | none => exact ⟨s + extRun xs s, false, .fresh, rfl⟩
              obtain ⟨j2, cf2, st2, hstj⟩ := hstepj
              have hb2 := (d2NoCapStep_contracts_and_kind hstj).1
              have hr2 : d2NoCapRule.rank k xs [⟨0, s, .conn⟩] s j2 .center =
                  some (if cf2 then 2 else 0) := by
                simp [d2NoCapRule, hev1, hstj]
              have hm2 := ranked_mem_unit _ hb2.1 hb2.2 hr2
              cases htail with
              | stop hempty => rw [hempty] at hm2; simp at hm2
              | @step _ _ j3 kd3 rest3 hwin3 _ =>
                obtain ⟨sc3, hm3⟩ := winner_mem_unit _ hwin3
                obtain ⟨_, _, hr3⟩ := mem_ends_unit _ hm3
                simp only [d2NoCapRule, hev1, hstj] at hr3
                split at hr3
                · rename_i heq3
                  have hkd3 : kd3 = .center :=
                    (by simpa [Bool.and_eq_true, beq_iff_eq] using heq3 : j3 = j2 ∧ kd3 = .center).2
                  subst hkd3
                  simp
                · contradiction
            · cases hbr : firstOnlineBreakLeave? xs 0 false <;> simp [hbr] at hst
        · contradiction

theorem d2NoCap_tower_unique {P : Type} [LinearOrder P] {dir : CoarseDirPolicy}
    {base : AltSeq P} :
    ∃ a : LocalCanonicalDecompD2 d2NoCapRule dir base,
      ∀ b : LocalCanonicalDecompD2 d2NoCapRule dir base, a = b :=
  d2_localCanonical_exists_unique d2NoCap_det d2NoCap_minBounds d2NoCap_hasCenterIfNonEmpty

end D2NoCap

end ChanExplore.Units2493.Design2
