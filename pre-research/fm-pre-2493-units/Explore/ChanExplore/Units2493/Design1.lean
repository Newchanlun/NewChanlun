import ChanExplore.Units2493.Interface

/-!
# 票 #2493 第 3 项：设计一（旧教义贴近型 / 原子连接单元）

设计一贴近旧教义（`.chanlun/definitions/zhongshu.md` Z-4、Z-5、Z-8、S-4）与旧横向扫描
（`rust/src/theta_v0/classifier/operation.rs` 口径 S、`recursive_tower.rs` 延伸循环）：

- 所有连接单元 `.conn` 恒为原子单段 `[i, i+1)`（长度 1，粗化后与原段逐字段相同）；
- 允许相邻 `.conn` 与相邻 `.center`（不强求块与连接严格交替）；
- 规范塔采口径一（`IsLocalCanonicalD1`）：升层要求本层含至少一个 `.center` 单元，
  顶层要求自起点 0 出发的确定性行走不含 `.center` 单元。

三条具体规则及其全部性质（规则级唯一占优、五项接口律、口径一规范塔存在唯一）：
1. `d1SameLevelRule`：直译 `operation.rs` 口径 S（成核前进 3 格、不成核前进 1 格作 `.conn`）；
2. `d1CarryRule`：贴近 `zhongshu.md` Z-5 跳过突破段 + Z-4 九段 3+3+3 重切自算核 + Z-8 连接段作独立单元；
3. `d1NoCapRule`：无上限规则配 Z-5 跳过突破段与原子前导连接（位于 `Type 0`）。
-/

namespace ChanExplore.Units2493.Design1

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws
open ChanExplore.Units2493

universe u

/-- 辅助谓词：避免定理类型中出现依赖 `hs` 的 `match kd`。 -/
def KindValidAt {A : Type u} [LinearOrder A] (xs : List (Seg A)) (i j : Nat) : UnitKind → Prop
  | .center => hasSeedInside xs i j = true
  | .conn => i + 1 ≤ j ∧ noSeedInside xs i j = true

/-! ## 一、设计一同级别规则 `d1SameLevelRule`（对应 `operation.rs` 口径 S） -/

section D1SameLevel

variable {A B : Type u} [LinearOrder A] [LinearOrder B]

/-- 口径 S 单步：剩余 ≥ 3 段时，成核出 3 段 `.center`，不成核出 1 段 `.conn`；不足 3 段停。 -/
def d1SameLevelStep (xs : List (Seg A)) (i : Nat) : Option (Nat × UnitKind) :=
  if i + 3 ≤ xs.length then
    if CanSeedCenter xs i then some (i + 3, .center)
    else some (i + 1, .conn)
  else none

/-- 设计一同级别规则：低于目标深度委托 `subRule`，目标深度走口径 S，高于目标深度停止。 -/
def d1SameLevelRule (atDepth : Nat := 0) (subRule : UnitRule.{u}) : UnitRule.{u} where
  rank k xs past i j kd :=
    if k < atDepth then subRule.rank k xs past i j kd
    else if k == atDepth then
      match d1SameLevelStep xs i with
      | some (j', kd') => if j == j' && kd == kd' then some 0 else none
      | none => none
    else none
  confirmed k xs past i j kd :=
    if k < atDepth then subRule.confirmed k xs past i j kd
    else if k == atDepth then
      d1SameLevelStep xs i == some (j, kd)
    else false

private theorem d1SameLevelStep_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (i : Nat) :
    d1SameLevelStep (xs.map (Seg.mapEmb f)) i = d1SameLevelStep xs i := by
  unfold d1SameLevelStep
  simp [canSeedCenter_mapEmb]

private theorem d1SameLevelStep_dual (xs : List (Seg A)) (i : Nat) :
    d1SameLevelStep (xs.map dualSeg) i = d1SameLevelStep xs i := by
  unfold d1SameLevelStep
  simp [canSeedCenter_dual]

private theorem d1SameLevelStep_prefix {xs ys : List (Seg A)} (h : xs <+: ys) {i : Nat}
    {res : Nat × UnitKind} (hs : d1SameLevelStep xs i = some res) :
    d1SameLevelStep ys i = some res := by
  have hlen := h.length_le
  unfold d1SameLevelStep at hs ⊢
  split at hs
  · rename_i hle
    have hle' : i + 3 ≤ ys.length := by omega
    simp only [hle', ↓reduceIte, canSeedCenter_prefix h hle]
    exact hs
  · contradiction

private theorem d1SameLevelStep_contracts {xs : List (Seg A)} {i j : Nat} {kd : UnitKind}
    (hs : d1SameLevelStep xs i = some (j, kd)) : i < j ∧ j ≤ xs.length := by
  unfold d1SameLevelStep at hs
  split at hs
  · rename_i hle
    split at hs <;> (simp at hs; obtain ⟨rfl, rfl⟩ := hs; omega)
  · contradiction

private theorem d1SameLevelStep_kindValid {xs : List (Seg A)} {i j : Nat} {kd : UnitKind}
    (hs : d1SameLevelStep xs i = some (j, kd)) : KindValidAt xs i j kd := by
  unfold d1SameLevelStep at hs
  split at hs
  · split at hs
    · rename_i hseed
      simp at hs; obtain ⟨rfl, rfl⟩ := hs
      exact hasSeedInside_of_start xs (by omega) hseed
    · simp at hs; obtain ⟨rfl, rfl⟩ := hs
      exact ⟨by omega, noSeedInside_of_len_lt3 xs (by omega)⟩
  · contradiction

theorem d1SameLevel_det (d : Nat) (sub : UnitRule.{u}) (hs : DeterministicUnitRule sub) :
    DeterministicUnitRule (d1SameLevelRule d sub) := by
  intro P _ k xs past i
  dsimp only
  intro hn
  by_cases hk : k < d
  · simpa only [UnitRule.ends, UnitRule.preferred, d1SameLevelRule, hk, ↓reduceIte] using
      hs k xs past i (by simpa only [UnitRule.ends, d1SameLevelRule, hk, ↓reduceIte] using hn)
  · apply det_of_unique_rank _ k xs past i
    · intro j1 k1 sc1 j2 k2 sc2 h1 h2
      simp only [d1SameLevelRule, hk, ↓reduceIte] at h1 h2
      split at h1
      · rename_i heq
        simp only [heq, ↓reduceIte] at h2
        cases hst : d1SameLevelStep xs i with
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

theorem d1SameLevel_zero_det (sub : UnitRule.{u}) :
    DeterministicUnitRule (d1SameLevelRule 0 sub) := by
  intro P _ k xs past i
  dsimp only
  intro hn
  apply det_of_unique_rank _ k xs past i
  · intro j1 k1 sc1 j2 k2 sc2 h1 h2
    simp only [d1SameLevelRule, Nat.not_lt_zero, ↓reduceIte] at h1 h2
    split at h1
    · rename_i heq
      simp only [heq, ↓reduceIte] at h2
      cases hst : d1SameLevelStep xs i with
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

theorem d1SameLevel_contracts (d : Nat) (sub : UnitRule.{u}) (hsub : ULawContracts sub) :
    ULawContracts (d1SameLevelRule d sub) := by
  intro P _ k xs past i j kd hr
  by_cases hk : k < d
  · exact hsub k xs past i j kd (by simpa [d1SameLevelRule, hk] using hr)
  · simp only [d1SameLevelRule, hk, ↓reduceIte] at hr
    split at hr
    · cases hst : d1SameLevelStep xs i with
      | none => simp [hst] at hr
      | some p =>
        rcases p with ⟨jt, kt⟩
        simp only [hst] at hr
        split at hr
        · rename_i heq
          obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq
          exact d1SameLevelStep_contracts hst
        · simp at hr
    · simp at hr

theorem d1SameLevel_kindValid (d : Nat) (sub : UnitRule.{u}) (hsub : ULawKindValid sub) :
    ULawKindValid (d1SameLevelRule d sub) := by
  intro P _ k xs past i j kd hr
  by_cases hk : k < d
  · exact hsub k xs past i j kd (by simpa [d1SameLevelRule, hk] using hr)
  · simp only [d1SameLevelRule, hk, ↓reduceIte] at hr
    split at hr
    · cases hst : d1SameLevelStep xs i with
      | none => simp [hst] at hr
      | some p =>
        rcases p with ⟨jt, kt⟩
        simp only [hst] at hr
        split at hr
        · rename_i heq
          obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq
          have hkv := d1SameLevelStep_kindValid hst
          cases kd <;> exact hkv
        · simp at hr
    · simp at hr

theorem d1SameLevel_orderInvariant (d : Nat) (sub : UnitRule.{u}) (hsub : ULawOrderInvariant sub) :
    ULawOrderInvariant (d1SameLevelRule d sub) := by
  intro P Q _ _ k xs f past i j kd
  by_cases hk : k < d
  · simpa [d1SameLevelRule, hk] using hsub k xs f past i j kd
  · simp [d1SameLevelRule, hk, d1SameLevelStep_mapEmb]

theorem d1SameLevel_mirrorInvariant (d : Nat) (sub : UnitRule.{u}) (hsub : ULawMirrorInvariant sub) :
    ULawMirrorInvariant (d1SameLevelRule d sub) := by
  intro P _ k xs past i j kd
  by_cases hk : k < d
  · simpa [d1SameLevelRule, hk] using hsub k xs past i j kd
  · simp [d1SameLevelRule, hk, d1SameLevelStep_dual]

theorem d1SameLevel_stable (d : Nat) (sub : UnitRule.{u}) (hsub : ULawStable sub) :
    ULawStable (d1SameLevelRule d sub) := by
  intro P _ k xs ys past i j kd hcf hpre
  by_cases hk : k < d
  · have h := hsub k xs ys past i j kd (by simpa [d1SameLevelRule, hk] using hcf) hpre
    simpa [d1SameLevelRule, UnitRule.preferred, UnitRule.ends, hk] using h
  · simp only [d1SameLevelRule, hk, ↓reduceIte] at hcf
    split at hcf
    · rename_i heqk
      have hkd : k = d := beq_iff_eq.mp heqk
      subst hkd
      have hst : d1SameLevelStep xs i = some (j, kd) := beq_iff_eq.mp hcf
      have hsty : d1SameLevelStep ys i = some (j, kd) := d1SameLevelStep_prefix hpre hst
      have hb := d1SameLevelStep_contracts hst
      have hby := d1SameLevelStep_contracts hsty
      have hrx : (d1SameLevelRule k sub).rank k xs past i j kd = some 0 := by
        simp [d1SameLevelRule, hst]
      have hry : (d1SameLevelRule k sub).rank k ys past i j kd = some 0 := by
        simp [d1SameLevelRule, hsty]
      have hpx : (d1SameLevelRule k sub).preferred k xs past i j kd = true := by
        apply preferred_of_unique_rank _ hb.1 hb.2 hrx
        intro j' kd' sc' h'
        simp only [d1SameLevelRule, hk, beq_self_eq_true, ↓reduceIte, hst] at h'
        split at h'
        · rename_i heq; exact by simpa [Bool.and_eq_true, beq_iff_eq] using heq
        · contradiction
      have hpy : (d1SameLevelRule k sub).preferred k ys past i j kd = true := by
        apply preferred_of_unique_rank _ hby.1 hby.2 hry
        intro j' kd' sc' h'
        simp only [d1SameLevelRule, hk, beq_self_eq_true, ↓reduceIte, hsty] at h'
        split at h'
        · rename_i heq; exact by simpa [Bool.and_eq_true, beq_iff_eq] using heq
        · contradiction
      exact ⟨by simp [hrx], hpx, hry.trans hrx.symm, hpy,
        by simp [d1SameLevelRule, hsty]⟩
    · contradiction

theorem d1SameLevel_interfaceLaws (d : Nat) (sub : UnitRule.{u})
    (hc : ULawContracts sub) (hk : ULawKindValid sub)
    (ho : ULawOrderInvariant sub) (hm : ULawMirrorInvariant sub) (hst : ULawStable sub) :
    UnitInterfaceLaws (d1SameLevelRule d sub) :=
  unitInterfaceLaws_of_clauses
    (d1SameLevel_contracts d sub hc)
    (d1SameLevel_kindValid d sub hk)
    (d1SameLevel_orderInvariant d sub ho)
    (d1SameLevel_mirrorInvariant d sub hm)
    (d1SameLevel_stable d sub hst)

theorem d1SameLevel_zero_interfaceLaws (sub : UnitRule.{u}) :
    UnitInterfaceLaws (d1SameLevelRule 0 sub) := by
  refine unitInterfaceLaws_of_clauses ?_ ?_ ?_ ?_ ?_
  · intro P _ k xs past i j kd hr
    simp only [d1SameLevelRule, Nat.not_lt_zero, ↓reduceIte] at hr
    split at hr
    · cases hst : d1SameLevelStep xs i with
      | none => simp [hst] at hr
      | some p =>
        rcases p with ⟨jt, kt⟩
        simp only [hst] at hr
        split at hr
        · rename_i heq
          obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq
          exact d1SameLevelStep_contracts hst
        · simp at hr
    · simp at hr
  · intro P _ k xs past i j kd hr
    simp only [d1SameLevelRule, Nat.not_lt_zero, ↓reduceIte] at hr
    split at hr
    · cases hst : d1SameLevelStep xs i with
      | none => simp [hst] at hr
      | some p =>
        rcases p with ⟨jt, kt⟩
        simp only [hst] at hr
        split at hr
        · rename_i heq
          obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq
          have hkv := d1SameLevelStep_kindValid hst
          cases kd <;> exact hkv
        · simp at hr
    · simp at hr
  · intro P Q _ _ k xs f past i j kd
    simp [d1SameLevelRule, d1SameLevelStep_mapEmb]
  · intro P _ k xs past i j kd
    simp [d1SameLevelRule, d1SameLevelStep_dual]
  · intro P _ k xs ys past i j kd hcf hpre
    simp only [d1SameLevelRule, Nat.not_lt_zero, ↓reduceIte] at hcf
    split at hcf
    · rename_i heqk
      have hk0 : k = 0 := beq_iff_eq.mp heqk
      subst hk0
      have hst : d1SameLevelStep xs i = some (j, kd) := beq_iff_eq.mp hcf
      have hsty : d1SameLevelStep ys i = some (j, kd) := d1SameLevelStep_prefix hpre hst
      have hb := d1SameLevelStep_contracts hst
      have hby := d1SameLevelStep_contracts hsty
      have hrx : (d1SameLevelRule 0 sub).rank 0 xs past i j kd = some 0 := by
        simp [d1SameLevelRule, hst]
      have hry : (d1SameLevelRule 0 sub).rank 0 ys past i j kd = some 0 := by
        simp [d1SameLevelRule, hsty]
      have hpx : (d1SameLevelRule 0 sub).preferred 0 xs past i j kd = true := by
        apply preferred_of_unique_rank _ hb.1 hb.2 hrx
        intro j' kd' sc' h'
        simp only [d1SameLevelRule, Nat.not_lt_zero, beq_self_eq_true, ↓reduceIte, hst] at h'
        split at h'
        · rename_i heq; exact by simpa [Bool.and_eq_true, beq_iff_eq] using heq
        · contradiction
      have hpy : (d1SameLevelRule 0 sub).preferred 0 ys past i j kd = true := by
        apply preferred_of_unique_rank _ hby.1 hby.2 hry
        intro j' kd' sc' h'
        simp only [d1SameLevelRule, Nat.not_lt_zero, beq_self_eq_true, ↓reduceIte, hsty] at h'
        split at h'
        · rename_i heq; exact by simpa [Bool.and_eq_true, beq_iff_eq] using heq
        · contradiction
      exact ⟨by simp [hrx], hpx, hry.trans hrx.symm, hpy,
        by simp [d1SameLevelRule, hsty]⟩
    · contradiction

theorem d1SameLevel_zero_minBounds (sub : UnitRule.{u}) :
    UnitMinBounds (d1SameLevelRule 0 sub) := by
  intro P _ k xs past i j sc kd hr
  simp only [d1SameLevelRule, Nat.not_lt_zero, ↓reduceIte] at hr
  split at hr
  · cases hst : d1SameLevelStep xs i with
    | none => simp [hst] at hr
    | some p =>
      rcases p with ⟨jt, kt⟩
      simp only [hst] at hr
      split at hr
      · rename_i heq
        obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq
        have hkv := d1SameLevelStep_kindValid hst
        cases kd with
        | center => exact of_decide_eq_true (Bool.and_eq_true_iff.mp hkv).1
        | conn => exact hkv.1
      · contradiction
  · contradiction

/-- 目标深度 0 的设计一同级别规则对任意子规则存在唯一口径一规范塔。 -/
theorem d1SameLevel_zero_tower_unique {P : Type u} [LinearOrder P] {dir : CoarseDirPolicy}
    {base : AltSeq P} (sub : UnitRule.{u}) :
    ∃ a : LocalCanonicalDecompD1 (d1SameLevelRule 0 sub) dir base,
      ∀ b : LocalCanonicalDecompD1 (d1SameLevelRule 0 sub) dir base, a = b :=
  d1_localCanonical_exists_unique (d1SameLevel_zero_det sub) (d1SameLevel_zero_minBounds sub)

end D1SameLevel

/-! ## 二、设计一九段规则 `d1CarryRule`（贴近旧教义 Z-4 + Z-5 + Z-8 + S-4） -/

section D1Carry

variable {A B : Type u} [LinearOrder A] [LinearOrder B]

/-- 设计一九段规则的扫描状态。 -/
inductive D1CarryState where
  | fresh
  | z5Skip (stop : Nat)
  | nine2 (seed : Nat)
  | nine3 (seed : Nat)
  | invalid
  deriving DecidableEq, Repr

/-- 设计一九段规则单步转移：
- `.z5Skip stop`：按 Z-5 跳过突破段 `[stop, stop+1)` 作原子 `.conn`；
- `.nine2`/`.nine3`：按 Z-4 重算 9 段重切子窗，成核出 3 段 `.center`，不成核退回原子 `.conn`；
- `.fresh`：成核满 9 段则入 9 段重切；未满 9 段且遇首个脱核段 `e < len` 则闭合 `.center [i, e)` 并入 `.z5Skip e`；
  不成核且剩 ≥ 3 段则出原子 `.conn [i, i+1)`。 -/
def d1CarryStep (xs : List (Seg A)) (st : D1CarryState) (i : Nat) :
    Option (Nat × UnitKind × D1CarryState) :=
  match st with
  | .invalid => none
  | .z5Skip stop =>
    if i == stop && i < xs.length then some (i + 1, .conn, .fresh) else none
  | .nine2 seed =>
    if i == seed + 3 && seed + 9 ≤ xs.length then
      if CanSeedCenter xs i then some (i + 3, .center, .nine3 seed)
      else some (i + 1, .conn, .fresh)
    else none
  | .nine3 seed =>
    if i == seed + 6 && seed + 9 ≤ xs.length then
      if CanSeedCenter xs i then some (i + 3, .center, .fresh)
      else some (i + 1, .conn, .fresh)
    else none
  | .fresh =>
    if i + 3 ≤ xs.length then
      if CanSeedCenter xs i then
        if (Center.window? xs i (i + 9)).isSome then
          some (i + 3, .center, .nine2 i)
        else
          let e := i + extRun xs i
          if e < xs.length then some (e, .center, .z5Skip e)
          else none
      else some (i + 1, .conn, .fresh)
    else none

def stepD1CarryHistory (xs : List (Seg A)) (st : D1CarryState) (e : UnitEdge) : D1CarryState :=
  match d1CarryStep xs st e.start with
  | some (j, kd, st') => if j == e.stop && kd == e.kind then st' else .invalid
  | none => .invalid

def evalD1CarryState (xs : List (Seg A)) (past : List UnitEdge) : D1CarryState :=
  past.reverse.foldl (stepD1CarryHistory xs) .fresh

/-- 设计一九段单元规则（每层同一规则，对应旧教义 Z-4/Z-5/Z-8/S-4）。 -/
def d1CarryRule : UnitRule.{u} where
  rank _ xs past i j kd :=
    match d1CarryStep xs (evalD1CarryState xs past) i with
    | some (j', kd', _) => if j == j' && kd == kd' then some 0 else none
    | none => none
  confirmed _ xs past i j kd :=
    match d1CarryStep xs (evalD1CarryState xs past) i with
    | some (j', kd', _) => j == j' && kd == kd'
    | none => false

private theorem d1CarryStep_mapEmb (f : OrderEmb A B) (xs : List (Seg A))
    (st : D1CarryState) (i : Nat) :
    d1CarryStep (xs.map (Seg.mapEmb f)) st i = d1CarryStep xs st i := by
  cases st <;> simp [d1CarryStep, canSeedCenter_mapEmb, window?_mapEmb, extRun_mapEmb]

private theorem d1CarryStep_dual (xs : List (Seg A)) (st : D1CarryState) (i : Nat) :
    d1CarryStep (xs.map dualSeg) st i = d1CarryStep xs st i := by
  cases st <;> simp [d1CarryStep, canSeedCenter_dual, window?_dual, extRun_dual]

private theorem evalD1CarryState_mapEmb (f : OrderEmb A B) (xs : List (Seg A))
    (past : List UnitEdge) :
    evalD1CarryState (xs.map (Seg.mapEmb f)) past = evalD1CarryState xs past := by
  unfold evalD1CarryState
  suffices ∀ (st : D1CarryState) (l : List UnitEdge),
      l.foldl (stepD1CarryHistory (xs.map (Seg.mapEmb f))) st =
      l.foldl (stepD1CarryHistory xs) st from this .fresh past.reverse
  intro st l
  induction l generalizing st with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons, stepD1CarryHistory, d1CarryStep_mapEmb]
    exact ih _

private theorem evalD1CarryState_dual (xs : List (Seg A)) (past : List UnitEdge) :
    evalD1CarryState (xs.map dualSeg) past = evalD1CarryState xs past := by
  unfold evalD1CarryState
  suffices ∀ (st : D1CarryState) (l : List UnitEdge),
      l.foldl (stepD1CarryHistory (xs.map dualSeg)) st =
      l.foldl (stepD1CarryHistory xs) st from this .fresh past.reverse
  intro st l
  induction l generalizing st with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons, stepD1CarryHistory, d1CarryStep_dual]
    exact ih _

private theorem d1CarryStep_prefix {xs ys : List (Seg A)} (h : xs <+: ys)
    {st : D1CarryState} {i : Nat} {res : Nat × UnitKind × D1CarryState}
    (hs : d1CarryStep xs st i = some res) :
    d1CarryStep ys st i = some res := by
  have hlen := h.length_le
  cases st with
  | invalid => simp [d1CarryStep] at hs
  | z5Skip stop =>
    dsimp only [d1CarryStep] at hs ⊢
    split at hs
    · rename_i hc
      obtain ⟨rfl, hlt⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hc
      have hc' : (i == i && decide (i < ys.length)) = true := by simp; omega
      simp only [hc', ↓reduceIte]
      exact hs
    · contradiction
  | nine2 seed =>
    dsimp only [d1CarryStep] at hs ⊢
    split at hs
    · rename_i hc
      obtain ⟨rfl, h9⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hc
      have hc' : (seed + 3 == seed + 3 && seed + 9 ≤ ys.length) = true := by simp; omega
      simp only [hc', ↓reduceIte, canSeedCenter_prefix h (show (seed + 3) + 3 ≤ xs.length by omega)]
      exact hs
    · contradiction
  | nine3 seed =>
    dsimp only [d1CarryStep] at hs ⊢
    split at hs
    · rename_i hc
      obtain ⟨rfl, h9⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hc
      have hc' : (seed + 6 == seed + 6 && seed + 9 ≤ ys.length) = true := by simp; omega
      simp only [hc', ↓reduceIte, canSeedCenter_prefix h (show (seed + 6) + 3 ≤ xs.length by omega)]
      exact hs
    · contradiction
  | fresh =>
    dsimp only [d1CarryStep] at hs ⊢
    split at hs
    · rename_i h3
      have h3' : i + 3 ≤ ys.length := by omega
      simp only [h3', ↓reduceIte, canSeedCenter_prefix h h3]
      split at hs
      · rename_i hcs
        simp only [hcs, ↓reduceIte]
        split at hs
        · rename_i hw9
          obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw9
          have h9le : i + 9 ≤ xs.length := (win_fields hz).2.2
          have hw9y : (Center.window? ys i (i + 9)).isSome = true := by
            rw [window?_prefix h h9le, hz]; rfl
          simp only [hw9y, ↓reduceIte]
          exact hs
        · rename_i hnw9
          split at hs
          · rename_i helt
            have hext : extRun ys i = extRun xs i := extRun_prefix_of_lt h hcs helt
            have hnw9y : (Center.window? ys i (i + 9)).isSome = false := by
              by_contra hcon
              have htrue : (Center.window? ys i (i + 9)).isSome = true := by
                cases h1 : (Center.window? ys i (i + 9)).isSome <;> simp_all
              have hge9 : 9 ≤ extRun ys i := ((window9_iff_extRun_ge9 ys i).mp htrue).2
              rw [hext] at hge9
              have hw9x := (window9_iff_extRun_ge9 xs i).mpr ⟨hcs, hge9⟩
              exact hnw9 hw9x
            simp only [hnw9y, Bool.false_eq_true, ↓reduceIte, hext]
            have helt' : i + extRun xs i < ys.length := by omega
            simp only [helt', ↓reduceIte]
            exact hs
          · contradiction
      · rename_i hncs
        simp only [hncs]
        exact hs
    · contradiction

private theorem foldl_d1Carry_invalid (xs : List (Seg A)) (l : List UnitEdge) :
    l.foldl (stepD1CarryHistory xs) .invalid = .invalid := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons, stepD1CarryHistory, d1CarryStep]
    exact ih

private theorem evalD1CarryState_prefix {xs ys : List (Seg A)} (h : xs <+: ys)
    {past : List UnitEdge} (hne : evalD1CarryState xs past ≠ .invalid) :
    evalD1CarryState ys past = evalD1CarryState xs past := by
  unfold evalD1CarryState at hne ⊢
  suffices ∀ (st : D1CarryState) (l : List UnitEdge),
      l.foldl (stepD1CarryHistory xs) st ≠ .invalid →
      l.foldl (stepD1CarryHistory ys) st = l.foldl (stepD1CarryHistory xs) st
    from this .fresh past.reverse hne
  intro st l
  induction l generalizing st with
  | nil => intro _; rfl
  | cons e rest ih =>
    intro hgood
    simp only [List.foldl_cons] at hgood ⊢
    have hstep_ne : stepD1CarryHistory xs st e ≠ .invalid := by
      intro hinv
      rw [hinv, foldl_d1Carry_invalid] at hgood
      exact hgood rfl
    have hstep_eq : stepD1CarryHistory ys st e = stepD1CarryHistory xs st e := by
      unfold stepD1CarryHistory at hstep_ne ⊢
      cases hs : d1CarryStep xs st e.start with
      | none => simp [hs] at hstep_ne
      | some res =>
        rw [d1CarryStep_prefix h hs]
    rw [hstep_eq]
    exact ih _ hgood

private theorem d1CarryStep_contracts_and_kind {xs : List (Seg A)} {st : D1CarryState}
    {i j : Nat} {kd : UnitKind} {st' : D1CarryState}
    (hs : d1CarryStep xs st i = some (j, kd, st')) :
    (i < j ∧ j ≤ xs.length) ∧ KindValidAt xs i j kd := by
  cases st with
  | invalid => simp [d1CarryStep] at hs
  | z5Skip stop =>
    dsimp only [d1CarryStep] at hs
    split at hs
    · rename_i hc
      obtain ⟨rfl, hlt⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hc
      simp at hs; obtain ⟨rfl, rfl, rfl⟩ := hs
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, noSeedInside_of_len_lt3 xs (by omega)⟩⟩
    · contradiction
  | nine2 seed =>
    dsimp only [d1CarryStep] at hs
    split at hs
    · rename_i hc
      obtain ⟨rfl, h9⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hc
      split at hs
      · rename_i hcs
        simp at hs; obtain ⟨rfl, rfl, rfl⟩ := hs
        exact ⟨⟨by omega, by omega⟩, hasSeedInside_of_start xs (by omega) hcs⟩
      · simp at hs; obtain ⟨rfl, rfl, rfl⟩ := hs
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, noSeedInside_of_len_lt3 xs (by omega)⟩⟩
    · contradiction
  | nine3 seed =>
    dsimp only [d1CarryStep] at hs
    split at hs
    · rename_i hc
      obtain ⟨rfl, h9⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hc
      split at hs
      · rename_i hcs
        simp at hs; obtain ⟨rfl, rfl, rfl⟩ := hs
        exact ⟨⟨by omega, by omega⟩, hasSeedInside_of_start xs (by omega) hcs⟩
      · simp at hs; obtain ⟨rfl, rfl, rfl⟩ := hs
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, noSeedInside_of_len_lt3 xs (by omega)⟩⟩
    · contradiction
  | fresh =>
    dsimp only [d1CarryStep] at hs
    split at hs
    · rename_i h3
      split at hs
      · rename_i hcs
        split at hs
        · simp at hs; obtain ⟨rfl, rfl, rfl⟩ := hs
          exact ⟨⟨by omega, by omega⟩, hasSeedInside_of_start xs (by omega) hcs⟩
        · split at hs
          · rename_i helt
            simp at hs; obtain ⟨rfl, rfl, rfl⟩ := hs
            obtain ⟨hge3, _, _⟩ := window?_extRun_of_canSeed hcs
            exact ⟨⟨by omega, by omega⟩, hasSeedInside_of_start xs (by omega) hcs⟩
          · contradiction
      · simp at hs; obtain ⟨rfl, rfl, rfl⟩ := hs
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, noSeedInside_of_len_lt3 xs (by omega)⟩⟩
    · contradiction

theorem d1Carry_det : DeterministicUnitRule d1CarryRule.{u} := by
  intro P _ k xs past i
  dsimp only
  intro hn
  apply det_of_unique_rank _ k xs past i
  · intro j1 k1 sc1 j2 k2 sc2 h1 h2
    simp only [d1CarryRule] at h1 h2
    cases hst : d1CarryStep xs (evalD1CarryState xs past) i with
    | none => simp [hst] at h1
    | some p =>
      rcases p with ⟨jt, kt, _⟩
      simp only [hst, Bool.and_eq_true, beq_iff_eq] at h1 h2
      split at h1 <;> try contradiction
      split at h2 <;> try contradiction
      rename_i e1 e2
      exact ⟨e1.1.trans e2.1.symm, e1.2.trans e2.2.symm⟩
  · exact hn

theorem d1Carry_contracts : ULawContracts d1CarryRule.{u} := by
  intro P _ k xs past i j kd hr
  simp only [d1CarryRule] at hr
  cases hst : d1CarryStep xs (evalD1CarryState xs past) i with
  | none => simp [hst] at hr
  | some p =>
    rcases p with ⟨jt, kt, st'⟩
    simp only [hst] at hr
    split at hr
    · rename_i heq
      obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq
      exact (d1CarryStep_contracts_and_kind hst).1
    · simp at hr

theorem d1Carry_kindValid : ULawKindValid d1CarryRule.{u} := by
  intro P _ k xs past i j kd hr
  simp only [d1CarryRule] at hr
  cases hst : d1CarryStep xs (evalD1CarryState xs past) i with
  | none => simp [hst] at hr
  | some p =>
    rcases p with ⟨jt, kt, st'⟩
    simp only [hst] at hr
    split at hr
    · rename_i heq
      obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq
      have hkv := (d1CarryStep_contracts_and_kind hst).2
      cases kd <;> exact hkv
    · simp at hr

theorem d1Carry_orderInvariant : ULawOrderInvariant d1CarryRule.{u} := by
  intro P Q _ _ k xs f past i j kd
  simp [d1CarryRule, evalD1CarryState_mapEmb, d1CarryStep_mapEmb]

theorem d1Carry_mirrorInvariant : ULawMirrorInvariant d1CarryRule.{u} := by
  intro P _ k xs past i j kd
  simp [d1CarryRule, evalD1CarryState_dual, d1CarryStep_dual]

theorem d1Carry_stable : ULawStable d1CarryRule.{u} := by
  intro P _ k xs ys past i j kd hcf hpre
  simp only [d1CarryRule] at hcf
  cases hst : d1CarryStep xs (evalD1CarryState xs past) i with
  | none => simp [hst] at hcf
  | some p =>
    rcases p with ⟨jt, kt, st'⟩
    simp only [hst] at hcf
    obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hcf
    have hne : evalD1CarryState xs past ≠ .invalid := by
      intro hinv; rw [hinv] at hst; simp [d1CarryStep] at hst
    have hev : evalD1CarryState ys past = evalD1CarryState xs past :=
      evalD1CarryState_prefix hpre hne
    have hsty : d1CarryStep ys (evalD1CarryState ys past) i = some (j, kd, st') := by
      rw [hev]; exact d1CarryStep_prefix hpre hst
    have hb := (d1CarryStep_contracts_and_kind hst).1
    have hby := (d1CarryStep_contracts_and_kind hsty).1
    have hrx : d1CarryRule.rank k xs past i j kd = some 0 := by simp [d1CarryRule, hst]
    have hry : d1CarryRule.rank k ys past i j kd = some 0 := by simp [d1CarryRule, hsty]
    have hpx : d1CarryRule.preferred k xs past i j kd = true := by
      apply preferred_of_unique_rank _ hb.1 hb.2 hrx
      intro j' kd' sc' h'
      simp only [d1CarryRule, hst] at h'
      split at h'
      · rename_i heq; exact by simpa [Bool.and_eq_true, beq_iff_eq] using heq
      · contradiction
    have hpy : d1CarryRule.preferred k ys past i j kd = true := by
      apply preferred_of_unique_rank _ hby.1 hby.2 hry
      intro j' kd' sc' h'
      simp only [d1CarryRule, hsty] at h'
      split at h'
      · rename_i heq; exact by simpa [Bool.and_eq_true, beq_iff_eq] using heq
      · contradiction
    exact ⟨by simp [hrx], hpx, hry.trans hrx.symm, hpy, by simp [d1CarryRule, hsty]⟩

theorem d1Carry_interfaceLaws : UnitInterfaceLaws d1CarryRule.{u} :=
  unitInterfaceLaws_of_clauses
    d1Carry_contracts d1Carry_kindValid d1Carry_orderInvariant
    d1Carry_mirrorInvariant d1Carry_stable

theorem d1Carry_minBounds : UnitMinBounds d1CarryRule.{u} :=
  unitMinBounds_of_kindValid d1Carry_kindValid

/-- 设计一九段规则在任意有限交替段列上存在唯一口径一规范塔。 -/
theorem d1Carry_tower_unique {P : Type u} [LinearOrder P] {dir : CoarseDirPolicy}
    {base : AltSeq P} :
    ∃ a : LocalCanonicalDecompD1 d1CarryRule.{u} dir base,
      ∀ b : LocalCanonicalDecompD1 d1CarryRule.{u} dir base, a = b :=
  d1_localCanonical_exists_unique d1Carry_det d1Carry_minBounds

/-- 以 `d1CarryRule` 为下层委托的任意目标深度设计一同级别规则，满足五项接口律且存在唯一口径一规范塔。 -/
theorem d1SameLevel_carry_interfaceLaws (d : Nat) :
    UnitInterfaceLaws (d1SameLevelRule d d1CarryRule.{u}) :=
  d1SameLevel_interfaceLaws d d1CarryRule
    d1Carry_contracts d1Carry_kindValid d1Carry_orderInvariant
    d1Carry_mirrorInvariant d1Carry_stable

theorem d1SameLevel_carry_tower_unique {P : Type u} [LinearOrder P] {dir : CoarseDirPolicy}
    {base : AltSeq P} (d : Nat) :
    ∃ a : LocalCanonicalDecompD1 (d1SameLevelRule d d1CarryRule.{u}) dir base,
      ∀ b : LocalCanonicalDecompD1 (d1SameLevelRule d d1CarryRule.{u}) dir base, a = b :=
  d1_localCanonical_exists_unique
    (d1SameLevel_det d d1CarryRule d1Carry_det)
    (unitMinBounds_of_kindValid (d1SameLevel_kindValid d d1CarryRule d1Carry_kindValid))

end D1Carry

/-! ## 三、设计一无上限规则 `d1NoCapRule`（S-3 破坏 + Z-5 跳过突破段，`Type 0`） -/

section D1NoCap

variable {A B : Type} [LinearOrder A] [LinearOrder B]

inductive D1NoCapState where
  | fresh
  | z5Skip (stop : Nat)
  | invalid
  deriving DecidableEq, Repr

def d1NoCapStep (xs : List (Seg A)) (st : D1NoCapState) (i : Nat) :
    Option (Nat × UnitKind × D1NoCapState) :=
  match st with
  | .invalid => none
  | .z5Skip stop =>
    if i == stop && i < xs.length then some (i + 1, .conn, .fresh) else none
  | .fresh =>
    if i + 3 ≤ xs.length then
      if CanSeedCenter xs i then
        match firstOnlineBreakOrExpand? xs i false with
        | some (cutEnd, _) => some (cutEnd, .center, .z5Skip cutEnd)
        | none => none
      else some (i + 1, .conn, .fresh)
    else none

def stepD1NoCapHistory (xs : List (Seg A)) (st : D1NoCapState) (e : UnitEdge) : D1NoCapState :=
  match d1NoCapStep xs st e.start with
  | some (j, kd, st') => if j == e.stop && kd == e.kind then st' else .invalid
  | none => .invalid

def evalD1NoCapState (xs : List (Seg A)) (past : List UnitEdge) : D1NoCapState :=
  past.reverse.foldl (stepD1NoCapHistory xs) .fresh

/-- 设计一无上限规则（位于 `Type 0`）。 -/
def d1NoCapRule : UnitRule.{0} where
  rank _ xs past i j kd :=
    match d1NoCapStep xs (evalD1NoCapState xs past) i with
    | some (j', kd', _) => if j == j' && kd == kd' then some 0 else none
    | none => none
  confirmed _ xs past i j kd :=
    match d1NoCapStep xs (evalD1NoCapState xs past) i with
    | some (j', kd', _) => j == j' && kd == kd'
    | none => false

private theorem d1NoCapStep_mapEmb (f : OrderEmb A B) (xs : List (Seg A))
    (st : D1NoCapState) (i : Nat) :
    d1NoCapStep (xs.map (Seg.mapEmb f)) st i = d1NoCapStep xs st i := by
  cases st <;> simp [d1NoCapStep, canSeedCenter_mapEmb, firstOnlineBreakOrExpand?_mapEmb]

private theorem d1NoCapStep_dual (xs : List (Seg A)) (st : D1NoCapState) (i : Nat) :
    d1NoCapStep (xs.map dualSeg) st i = d1NoCapStep xs st i := by
  cases st <;> simp [d1NoCapStep, canSeedCenter_dual, firstOnlineBreakOrExpand?_dual]

private theorem evalD1NoCapState_mapEmb (f : OrderEmb A B) (xs : List (Seg A))
    (past : List UnitEdge) :
    evalD1NoCapState (xs.map (Seg.mapEmb f)) past = evalD1NoCapState xs past := by
  unfold evalD1NoCapState
  suffices ∀ (st : D1NoCapState) (l : List UnitEdge),
      l.foldl (stepD1NoCapHistory (xs.map (Seg.mapEmb f))) st =
      l.foldl (stepD1NoCapHistory xs) st from this .fresh past.reverse
  intro st l
  induction l generalizing st with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons, stepD1NoCapHistory, d1NoCapStep_mapEmb]
    exact ih _

private theorem evalD1NoCapState_dual (xs : List (Seg A)) (past : List UnitEdge) :
    evalD1NoCapState (xs.map dualSeg) past = evalD1NoCapState xs past := by
  unfold evalD1NoCapState
  suffices ∀ (st : D1NoCapState) (l : List UnitEdge),
      l.foldl (stepD1NoCapHistory (xs.map dualSeg)) st =
      l.foldl (stepD1NoCapHistory xs) st from this .fresh past.reverse
  intro st l
  induction l generalizing st with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons, stepD1NoCapHistory, d1NoCapStep_dual]
    exact ih _

private theorem d1NoCapStep_prefix {xs ys : List (Seg A)} (h : xs <+: ys)
    {st : D1NoCapState} {i : Nat} {res : Nat × UnitKind × D1NoCapState}
    (hs : d1NoCapStep xs st i = some res) :
    d1NoCapStep ys st i = some res := by
  have hlen := h.length_le
  cases st with
  | invalid => simp [d1NoCapStep] at hs
  | z5Skip stop =>
    dsimp only [d1NoCapStep] at hs ⊢
    split at hs
    · rename_i hc
      obtain ⟨rfl, hlt⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hc
      have hc' : (i == i && decide (i < ys.length)) = true := by simp; omega
      simp only [hc', ↓reduceIte]
      exact hs
    · contradiction
  | fresh =>
    dsimp only [d1NoCapStep] at hs ⊢
    split at hs
    · rename_i h3
      have h3' : i + 3 ≤ ys.length := by omega
      simp only [h3', ↓reduceIte, canSeedCenter_prefix h h3]
      split at hs
      · rename_i hcs
        simp only [hcs, ↓reduceIte]
        cases hbr : firstOnlineBreakOrExpand? xs i false with
        | none => simp [hbr] at hs
        | some pair =>
          rcases pair with ⟨cutEnd, tag⟩
          rw [hbr] at hs
          rw [firstOnlineBreakOrExpand?_prefix h hbr]
          exact hs
      · rename_i hncs
        simp only [hncs]
        exact hs
    · contradiction

private theorem foldl_d1NoCap_invalid (xs : List (Seg A)) (l : List UnitEdge) :
    l.foldl (stepD1NoCapHistory xs) .invalid = .invalid := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons, stepD1NoCapHistory, d1NoCapStep]
    exact ih

private theorem evalD1NoCapState_prefix {xs ys : List (Seg A)} (h : xs <+: ys)
    {past : List UnitEdge} (hne : evalD1NoCapState xs past ≠ .invalid) :
    evalD1NoCapState ys past = evalD1NoCapState xs past := by
  unfold evalD1NoCapState at hne ⊢
  suffices ∀ (st : D1NoCapState) (l : List UnitEdge),
      l.foldl (stepD1NoCapHistory xs) st ≠ .invalid →
      l.foldl (stepD1NoCapHistory ys) st = l.foldl (stepD1NoCapHistory xs) st
    from this .fresh past.reverse hne
  intro st l
  induction l generalizing st with
  | nil => intro _; rfl
  | cons e rest ih =>
    intro hgood
    simp only [List.foldl_cons] at hgood ⊢
    have hstep_ne : stepD1NoCapHistory xs st e ≠ .invalid := by
      intro hinv
      rw [hinv, foldl_d1NoCap_invalid] at hgood
      exact hgood rfl
    have hstep_eq : stepD1NoCapHistory ys st e = stepD1NoCapHistory xs st e := by
      unfold stepD1NoCapHistory at hstep_ne ⊢
      cases hs : d1NoCapStep xs st e.start with
      | none => simp [hs] at hstep_ne
      | some res => rw [d1NoCapStep_prefix h hs]
    rw [hstep_eq]
    exact ih _ hgood

private theorem d1NoCapStep_contracts_and_kind {xs : List (Seg A)} {st : D1NoCapState}
    {i j : Nat} {kd : UnitKind} {st' : D1NoCapState}
    (hs : d1NoCapStep xs st i = some (j, kd, st')) :
    (i < j ∧ j ≤ xs.length) ∧ KindValidAt xs i j kd := by
  cases st with
  | invalid => simp [d1NoCapStep] at hs
  | z5Skip stop =>
    dsimp only [d1NoCapStep] at hs
    split at hs
    · rename_i hc
      obtain ⟨rfl, hlt⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hc
      simp at hs; obtain ⟨rfl, rfl, rfl⟩ := hs
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, noSeedInside_of_len_lt3 xs (by omega)⟩⟩
    · contradiction
  | fresh =>
    dsimp only [d1NoCapStep] at hs
    split at hs
    · rename_i h3
      split at hs
      · rename_i hcs
        cases hbr : firstOnlineBreakOrExpand? xs i false with
        | none => simp [hbr] at hs
        | some pair =>
          rcases pair with ⟨cutEnd, tag⟩
          simp [hbr] at hs
          obtain ⟨rfl, rfl, rfl⟩ := hs
          obtain ⟨hge3, hlt⟩ := firstOnlineBreakOrExpand?_lt_len hbr
          exact ⟨⟨by omega, by omega⟩, hasSeedInside_of_start xs hge3 hcs⟩
      · simp at hs; obtain ⟨rfl, rfl, rfl⟩ := hs
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, noSeedInside_of_len_lt3 xs (by omega)⟩⟩
    · contradiction

theorem d1NoCap_det : DeterministicUnitRule d1NoCapRule := by
  intro P _ k xs past i
  dsimp only
  intro hn
  apply det_of_unique_rank _ k xs past i
  · intro j1 k1 sc1 j2 k2 sc2 h1 h2
    simp only [d1NoCapRule] at h1 h2
    cases hst : d1NoCapStep xs (evalD1NoCapState xs past) i with
    | none => simp [hst] at h1
    | some p =>
      rcases p with ⟨jt, kt, _⟩
      simp only [hst, Bool.and_eq_true, beq_iff_eq] at h1 h2
      split at h1 <;> try contradiction
      split at h2 <;> try contradiction
      rename_i e1 e2
      exact ⟨e1.1.trans e2.1.symm, e1.2.trans e2.2.symm⟩
  · exact hn

theorem d1NoCap_contracts : ULawContracts d1NoCapRule := by
  intro P _ k xs past i j kd hr
  simp only [d1NoCapRule] at hr
  cases hst : d1NoCapStep xs (evalD1NoCapState xs past) i with
  | none => simp [hst] at hr
  | some p =>
    rcases p with ⟨jt, kt, st'⟩
    simp only [hst] at hr
    split at hr
    · rename_i heq
      obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq
      exact (d1NoCapStep_contracts_and_kind hst).1
    · simp at hr

theorem d1NoCap_kindValid : ULawKindValid d1NoCapRule := by
  intro P _ k xs past i j kd hr
  simp only [d1NoCapRule] at hr
  cases hst : d1NoCapStep xs (evalD1NoCapState xs past) i with
  | none => simp [hst] at hr
  | some p =>
    rcases p with ⟨jt, kt, st'⟩
    simp only [hst] at hr
    split at hr
    · rename_i heq
      obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq
      have hkv := (d1NoCapStep_contracts_and_kind hst).2
      cases kd <;> exact hkv
    · simp at hr

theorem d1NoCap_orderInvariant : ULawOrderInvariant d1NoCapRule := by
  intro P Q _ _ k xs f past i j kd
  simp [d1NoCapRule, evalD1NoCapState_mapEmb, d1NoCapStep_mapEmb]

theorem d1NoCap_mirrorInvariant : ULawMirrorInvariant d1NoCapRule := by
  intro P _ k xs past i j kd
  simp [d1NoCapRule, evalD1NoCapState_dual, d1NoCapStep_dual]

theorem d1NoCap_stable : ULawStable d1NoCapRule := by
  intro P _ k xs ys past i j kd hcf hpre
  simp only [d1NoCapRule] at hcf
  cases hst : d1NoCapStep xs (evalD1NoCapState xs past) i with
  | none => simp [hst] at hcf
  | some p =>
    rcases p with ⟨jt, kt, st'⟩
    simp only [hst] at hcf
    obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hcf
    have hne : evalD1NoCapState xs past ≠ .invalid := by
      intro hinv; rw [hinv] at hst; simp [d1NoCapStep] at hst
    have hev : evalD1NoCapState ys past = evalD1NoCapState xs past :=
      evalD1NoCapState_prefix hpre hne
    have hsty : d1NoCapStep ys (evalD1NoCapState ys past) i = some (j, kd, st') := by
      rw [hev]; exact d1NoCapStep_prefix hpre hst
    have hb := (d1NoCapStep_contracts_and_kind hst).1
    have hby := (d1NoCapStep_contracts_and_kind hsty).1
    have hrx : d1NoCapRule.rank k xs past i j kd = some 0 := by simp [d1NoCapRule, hst]
    have hry : d1NoCapRule.rank k ys past i j kd = some 0 := by simp [d1NoCapRule, hsty]
    have hpx : d1NoCapRule.preferred k xs past i j kd = true := by
      apply preferred_of_unique_rank _ hb.1 hb.2 hrx
      intro j' kd' sc' h'
      simp only [d1NoCapRule, hst] at h'
      split at h'
      · rename_i heq; exact by simpa [Bool.and_eq_true, beq_iff_eq] using heq
      · contradiction
    have hpy : d1NoCapRule.preferred k ys past i j kd = true := by
      apply preferred_of_unique_rank _ hby.1 hby.2 hry
      intro j' kd' sc' h'
      simp only [d1NoCapRule, hsty] at h'
      split at h'
      · rename_i heq; exact by simpa [Bool.and_eq_true, beq_iff_eq] using heq
      · contradiction
    exact ⟨by simp [hrx], hpx, hry.trans hrx.symm, hpy, by simp [d1NoCapRule, hsty]⟩

theorem d1NoCap_interfaceLaws : UnitInterfaceLaws d1NoCapRule :=
  unitInterfaceLaws_of_clauses
    d1NoCap_contracts d1NoCap_kindValid d1NoCap_orderInvariant
    d1NoCap_mirrorInvariant d1NoCap_stable

theorem d1NoCap_minBounds : UnitMinBounds d1NoCapRule :=
  unitMinBounds_of_kindValid d1NoCap_kindValid

theorem d1NoCap_tower_unique {P : Type} [LinearOrder P] {dir : CoarseDirPolicy}
    {base : AltSeq P} :
    ∃ a : LocalCanonicalDecompD1 d1NoCapRule dir base,
      ∀ b : LocalCanonicalDecompD1 d1NoCapRule dir base, a = b :=
  d1_localCanonical_exists_unique d1NoCap_det d1NoCap_minBounds

end D1NoCap

/-! ## 四、设计一为何需要口径一（顶层无 `.center`）而非原样套用 `ends 0 = []` -/

section D1TopZeroGap

/-- 由自然数价位折线构造段列（同主干 `CanonicalTowerExistence.prices`）。 -/
def segsOfPrices (ps : List Nat) : List (Seg Nat) :=
  (ps.zip ps.tail).zipIdx.map fun ((a, b), i) =>
    ⟨if a < b then .up else .down,
     ⟨min a b, max a b, (min_le_left _ _).trans (le_max_left _ _)⟩,
     ⟨i, i + 1, by omega⟩⟩

/-- 3 段无核折线 `[1, 0, 3, 2]`。 -/
def noCenter3Base : AltSeq Nat := ⟨segsOfPrices [1, 0, 3, 2], by decide +kernel⟩

/-- 在 3 段无核输入上，设计一规则起点 0 仍发射单个 `.conn [0, 1)`，因此不满足 `HasCenterIfNonEmpty`，
且其口径一唯一规范塔为空塔 `[]`（若强套 `ends 0 = []` 与含中枢升层，则会无塔）。 -/
theorem d1_noCenter3_not_hasCenterIfNonEmpty :
    (d1SameLevelRule 0 d1CarryRule).ends 0 noCenter3Base.items [] 0 = [(1, .conn, 0)] ∧
    d1CarryRule.ends 0 noCenter3Base.items [] 0 = [(1, .conn, 0)] ∧
    execWalkUnit (d1SameLevelRule 0 d1CarryRule) 0 noCenter3Base.items [] 0 4 =
      some [⟨0, 1, .conn⟩] ∧
    evalUnitTowerD1 (d1SameLevelRule 0 d1CarryRule) noCenter3Base = [] ∧
    evalUnitTowerD1 d1CarryRule noCenter3Base = [] := by
  decide +kernel

theorem d1SameLevel0_not_hasCenterIfNonEmpty :
    ¬ HasCenterIfNonEmpty (d1SameLevelRule 0 d1CarryRule.{0}) := by
  intro h
  have hw : WalkUnit (d1SameLevelRule 0 d1CarryRule.{0}) 0 noCenter3Base.items [] 0 [⟨0, 1, .conn⟩] :=
    walkUnit_of_execWalkUnit _ 0 _ d1_noCenter3_not_hasCenterIfNonEmpty.2.2.1
  have hhas := h 0 noCenter3Base.items [⟨0, 1, .conn⟩] hw (by simp)
  simp at hhas

end D1TopZeroGap

end ChanExplore.Units2493.Design1
