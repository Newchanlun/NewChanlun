module

public import Chan.Proofs.CanonicalTowerExistence
public import Chan.Defs.Alt.Zigzag

/-!
# 旧全起点规范条款的历史对照、三规则无塔反例与九段参数充要分界

本模块承接 `#2486`（依据 `#2475`），保留 `#2488` 修改前的旧局部规范条款
（塔顶层遍历全部起点 `List.range top.items.length` 均无合法块尾）作为明确的历史对照
定义 `IsLegacyAllStartsCanonical`（不再是主干规范定义），并证明：

1. 旧规范塔满足主干 `IsLocalCanonical`。固定同一规则、粗化方向策略和底层段列时，旧规范塔与任一主干局部规范塔切点相同，且底层 `LevelTower` 对象相等。
2. 三条现行规则在旧条款下均存在无塔反例（默认九段在 7 段 `bC`、无上限在 7 段 `bN`、
   同级别深度 0 任意子规则在 4 段 `bS`、以及正深度同级别委托默认九段或无上限）。
3. 九段规则八组参数的旧条款充要分界 `legacy_carry_universal_iff`：固定任意粗化方向策略，
   对全部自然数价位交替输入均存在旧规范塔，当且仅当 `p.timing = .seeded ∧ p.searchLead = true`
   （充分方向进一步在任意线序价格载体上宇宙多态成立）。
4. 恢复出来的规范塔不限于空塔：提供四条严格共端非退化输入见证（13、17、22、28 段，
   在 `.firstSegment` 下旧无塔而主干新规范得到非空塔），以及 `bPos` 上的非空正例对照。
-/

@[expose] public section

namespace Chan.Proofs.CanonicalTower.History

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Limits Chan.Defs.Order Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws

universe u

section LegacyDefinitionAndBridge

variable {P : Type u} [LinearOrder P] {r : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}

/-- 历史对照定义（`#2488` 修改前的旧顶层条款）：非顶层要求 `DeterministicBlocks`，
塔顶要求对全部位置 `i ∈ List.range top.items.length` 均有 `r.ends levels.length top.items [] i = []`。
仅作历史对照与反例记录，不是主干现行规范。 -/
def IsLegacyAllStartsCanonical (t : LevelTower r dir base) : Bool :=
  match t.stages? with
  | none => false
  | some (levels, top) =>
    levels.zipIdx.all (fun entry =>
      DeterministicBlocks r entry.2 entry.1.1.items entry.1.2) &&
      (List.range top.items.length).all (fun i =>
        (r.ends levels.length top.items [] i).isEmpty)

/-- 历史对照子类型：合法且满足旧全起点顶层条款的分解塔。 -/
abbrev LegacyAllStartsDecomp (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P) :=
  CanonicalDecomp r dir base (fun t => IsLegacyAllStartsCanonical t = true)

/-- 固定基底、规则和方向策略时，旧全起点规范性也只由各层切点决定。 -/
theorem isLegacyAllStartsCanonical_eq_of_sameCuts (a b : LevelTower r dir base)
    (h : a.sameCuts b) :
    IsLegacyAllStartsCanonical a = IsLegacyAllStartsCanonical b := by
  unfold LevelTower.sameCuts at h
  unfold IsLegacyAllStartsCanonical LevelTower.stages?
  rw [h]

/-- Z1（主干版）：凡满足历史旧全起点条款的塔，必满足主干 `IsLocalCanonical`。 -/
theorem localCanonical_of_legacy (t : LevelTower r dir base)
    (h : IsLegacyAllStartsCanonical t = true) :
    IsLocalCanonical t = true := by
  unfold IsLegacyAllStartsCanonical at h
  unfold IsLocalCanonical
  cases e : t.stages? with
  | none => simp [e] at h
  | some pair =>
    obtain ⟨levels, top⟩ := pair
    rw [e] at h
    obtain ⟨hrows, htop⟩ := Bool.and_eq_true_iff.mp h
    refine Bool.and_eq_true_iff.mpr ⟨hrows, ?_⟩
    by_cases hlen : 0 < top.items.length
    · exact List.all_eq_true.mp htop 0 (List.mem_range.mpr hlen)
    · have empty : r.ends levels.length top.items [] 0 = [] := by
        by_contra hn
        obtain ⟨⟨j, sc⟩, hm⟩ := List.exists_mem_of_ne_nil _ hn
        obtain ⟨hj, hb, _⟩ := mem_ends r levels.length top.items hm
        omega
      simp [empty]

/-- 固定同一规则、粗化方向策略和底层段列时，旧规范塔与任一主干局部规范塔切点相同。 -/
theorem sameCuts_legacy_and_localCanonical (old new : LevelTower r dir base)
    (ho : IsLegacyAllStartsCanonical old = true) (hn : IsLocalCanonical new = true) :
    old.sameCuts new :=
  sameCuts_of_localCanonical old new (localCanonical_of_legacy old ho) hn

/-- 在上述相同条件下，两座塔的 `LevelTower` 对象相等。 -/
theorem legacy_tower_eq_of_localCanonical (old new : LevelTower r dir base)
    (ho : IsLegacyAllStartsCanonical old = true) (hn : IsLocalCanonical new = true) :
    old = new :=
  levelTower_eq_of_sameCuts (sameCuts_legacy_and_localCanonical old new ho hn)

/-- 同一底层、规则和方向策略下，任意两座旧全起点规范塔切点相同。 -/
theorem legacy_sameCuts_of_local (a b : LegacyAllStartsDecomp r dir base) :
    a.val.sameCuts b.val :=
  sameCuts_of_localCanonical a.val b.val
    (localCanonical_of_legacy a.val a.property.2)
    (localCanonical_of_legacy b.val b.property.2)

end LegacyDefinitionAndBridge

section LegacyCharacterization

variable {P : Type u} [LinearOrder P] (r : BlockRule.{u}) (dir : CoarseDirPolicy)

/-- 旧全起点条款下的贪心可达性谓词。 -/
def LegacyReach (n : Nat) (s : Stage P) (k : Nat) : Prop :=
  ∃ (rows : List (CutChain n)) (lv : List (Stage P × List Nat)) (top : Stage P),
    Fit s.raw rows ∧ realize dir s (rows.map CutChain.marks) = some (lv, top) ∧
    (lv.zipIdx k).all (okR r) = true ∧ (lv.zipIdx k).all (okV r) = true ∧
    (List.range top.items.length).all (fun i => (r.ends (k + lv.length) top.items [] i).isEmpty) = true

/-- 旧全起点条款下的贪心塔构造：除确定性与三段下界外，额外需要全起点顶层封闭性 `ht`。 -/
theorem legacy_construct {n : Nat} (s : Stage P) (k : Nat) (g : Good n s)
    (hd : DeterministicRule r)
    (ht : ∀ (k : Nat) (xs : List (Seg P)), r.ends k xs [] 0 = [] → ∀ i, r.ends k xs [] i = [])
    (hmin : ∀ (k : Nat) (xs : List (Seg P)) p i j sc, r.rank k xs p i j = some sc → i + 3 ≤ j) :
    LegacyReach r dir n s k := by
  obtain ⟨tail, w⟩ := walk_exists r k s.items hd [] 0
  cases tail with
  | nil =>
    cases w with
    | stop he =>
      exact ⟨[], [], s, .nil, rfl, rfl, rfl,
        List.all_eq_true.mpr (by intro i _; simp [ht k s.items he i])⟩
  | cons j js =>
    obtain ⟨row, up, anch, sub, asc, good, raw, len⟩ := lift_row r k dir g w
    have sz := walk_size r k s.items w (hmin k s.items) (Nat.zero_le _)
    have smaller : up.items.length < s.items.length := by rw [len]; simp at sz ⊢; omega
    obtain ⟨rows, lv, top, fit, real, det, valid, done⟩ := legacy_construct up (k + 1) good hd ht hmin
    have chk := blocks_of_walk r k s.items w
    refine ⟨row :: rows, (s, 0 :: j :: js) :: lv, top, .cons anch sub (raw ▸ fit), ?_, ?_, ?_, ?_⟩
    · simp [realize, asc, real]
    · exact Bool.and_eq_true_iff.mpr ⟨chk, det⟩
    · exact Bool.and_eq_true_iff.mpr ⟨rank_valid r k s.items chk, valid⟩
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using done
termination_by s.items.length

/-- G3（历史对照版）：在规则级确定性、全起点顶层封闭性与三段下界下，旧全起点规范塔存在且切点唯一。 -/
theorem legacy_exists_unique {base : AltSeq P} (hd : DeterministicRule r)
    (ht : ∀ (k : Nat) (xs : List (Seg P)), r.ends k xs [] 0 = [] → ∀ i, r.ends k xs [] i = [])
    (hmin : ∀ (k : Nat) (xs : List (Seg P)) p i j sc, r.rank k xs p i j = some sc → i + 3 ≤ j) :
    ∃ a : LegacyAllStartsDecomp r dir base,
      ∀ b : LegacyAllStartsDecomp r dir base, a.val.sameCuts b.val := by
  have gb : Good base.items.length (Stage.bottom base) := by
    constructor <;> simp [Stage.bottom, List.pairwise_lt_range]; omega
  obtain ⟨rows, lv, top, fit, he, det, valid, htop⟩ :=
    legacy_construct r dir (Stage.bottom base) 0 gb hd ht hmin
  let t : LevelTower r dir base := ⟨⟨rows, fit.nest⟩, fit.anch, by simp [he]⟩
  have st : t.stages? = some (lv, top) := he
  have vt : ValidDecomp t = true := by simpa [ValidDecomp, st] using valid
  have ct : IsLegacyAllStartsCanonical t = true := by
    simp only [IsLegacyAllStartsCanonical, st, Bool.and_eq_true_iff]
    exact ⟨det, by simpa using htop⟩
  exact ⟨⟨t, vt, ct⟩, fun b => legacy_sameCuts_of_local ⟨t, vt, ct⟩ b⟩

/-- 旧全起点条款下的逐层轨迹归纳谓词。 -/
inductive LegacyTrace : Nat → Stage P → List (List Nat) → Prop where
  | top {k s} : (∀ i < s.items.length, r.ends k s.items [] i = []) → LegacyTrace k s []
  | next {k s row rest j js up} : Walk r k s.items [] 0 (j :: js) →
      s.ascend dir row = some (0 :: j :: js, up) → LegacyTrace (k + 1) up rest →
      LegacyTrace k s (row :: rest)

/-- 由 `realize` 与旧全起点条款还原出 `LegacyTrace`。 -/
theorem legacy_trace_of_realize (k : Nat) {s top : Stage P} {rows lv}
    (hr : realize dir s rows = some (lv, top))
    (hrows : (lv.zipIdx k).all (okR r) = true)
    (htop : (List.range top.items.length).all (fun i => (r.ends (k + lv.length) top.items [] i).isEmpty) = true) :
    LegacyTrace r dir k s rows := by
  induction rows generalizing k s lv with
  | nil =>
    simp [realize] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact .top (by intro i hi; simpa using List.all_eq_true.mp htop i (List.mem_range.mpr hi))
  | cons row rest ih =>
    cases h : s.ascend dir row with
    | none => simp [realize, h] at hr
    | some v =>
      obtain ⟨lc, up⟩ := v
      cases e : realize dir up rest with
      | none => simp [realize, h, e] at hr
      | some v =>
        obtain ⟨lv', top'⟩ := v
        simp [realize, h, e] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨hc, hr'⟩ := Bool.and_eq_true_iff.mp hrows
        obtain ⟨t, rfl, w⟩ := blocks_walk r k s.items hc
        have len := (ascend_info _ _ _ _ h).1
        cases t with
        | nil => simp at len
        | cons j js =>
          exact .next w h (ih (k + 1) e hr'
            (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htop))

/-- 由 `LegacyTrace` 打包还原出 `CutChain` 列与满足旧全起点条款的阶段数据。 -/
theorem legacy_pack_trace {n k} {s : Stage P} {cuts} (tr : LegacyTrace r dir k s cuts) (g : Good n s) :
    ∃ (rows : List (CutChain n)) (lv : List (Stage P × List Nat)) (top : Stage P),
      rows.map CutChain.marks = cuts ∧ Fit s.raw rows ∧ realize dir s cuts = some (lv, top) ∧
      (lv.zipIdx k).all (okR r) = true ∧ (lv.zipIdx k).all (okV r) = true ∧
      (List.range top.items.length).all (fun i => (r.ends (k + lv.length) top.items [] i).isEmpty) = true := by
  induction tr with
  | top h =>
    exact ⟨[], [], _, rfl, .nil, rfl, rfl, rfl,
      List.all_eq_true.mpr (by intro i hi; simp [h i (List.mem_range.mp hi)])⟩
  | next w asc _ ih =>
    obtain ⟨row, u, anch, sub, ha, gu, raw, _⟩ := lift_row r _ dir g w
    have er := (ascend_info _ _ _ _ asc).2.trans (ascend_info _ _ _ _ ha).2.symm
    subst_vars
    rw [ha] at asc
    simp at asc
    subst_vars
    obtain ⟨rs, lv, t, eq, ft, real, det, valid, ht⟩ := ih gu
    have chk := blocks_of_walk r _ _ w
    exact ⟨row :: rs, (_, _) :: lv, t, by simp [eq], .cons anch sub (raw ▸ ft),
      by simp [realize, ha, real],
      Bool.and_eq_true_iff.mpr ⟨chk, det⟩,
      Bool.and_eq_true_iff.mpr ⟨rank_valid r _ _ chk, valid⟩,
      by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht⟩

/-- G2（历史对照版）：切点表由某座旧全起点规范塔实现，当且仅当它是一条 `LegacyTrace`。 -/
theorem legacy_iff_trace {base : AltSeq P} (cuts : List (List Nat)) :
    (∃ t : LegacyAllStartsDecomp r dir base, t.val.cuts = cuts) ↔
      LegacyTrace r dir 0 (Stage.bottom base) cuts := by
  constructor
  · rintro ⟨⟨t, _, h⟩, rfl⟩
    change IsLegacyAllStartsCanonical t = true at h
    unfold IsLegacyAllStartsCanonical LevelTower.stages? at h
    split at h
    · contradiction
    · rename_i lv top he
      exact legacy_trace_of_realize r dir 0 he (Bool.and_eq_true_iff.mp h).1
        (by simpa using (Bool.and_eq_true_iff.mp h).2)
  · intro tr
    have gb : Good base.items.length (Stage.bottom base) := by
      constructor <;> simp [Stage.bottom, List.pairwise_lt_range]; omega
    obtain ⟨rows, lv, top, eq, fit, he, det, valid, ht⟩ := legacy_pack_trace r dir tr gb
    subst cuts
    let t : LevelTower r dir base := ⟨⟨rows, fit.nest⟩, fit.anch, by simp [he]⟩
    have st : t.stages? = some (lv, top) := he
    exact ⟨⟨t, by simpa [ValidDecomp, st] using valid, by
      change IsLegacyAllStartsCanonical t = true
      simp only [IsLegacyAllStartsCanonical, st, Bool.and_eq_true_iff]
      exact ⟨det, by simpa using ht⟩⟩, rfl⟩

/-- 底层起点 0 不成块但存在非零位置 `i` 可成块：足以封死全部旧全起点规范塔。 -/
def BadTop (r : BlockRule.{u}) (b : AltSeq P) (i : Nat) : Prop :=
  r.ends 0 b.items [] 0 = [] ∧ i < b.items.length ∧ r.ends 0 b.items [] i ≠ []

/-- 若底层满足 `BadTop`，则无论粗化方向策略如何，均不存在旧全起点规范塔。 -/
theorem badTop_no_legacy {r : BlockRule.{u}} {b : AltSeq P} {i : Nat}
    (h : BadTop r b i) (dir : CoarseDirPolicy) :
    ¬ Nonempty (LegacyAllStartsDecomp r dir b) := by
  rintro ⟨t⟩
  have tr := (legacy_iff_trace r dir t.val.cuts).mp ⟨t, rfl⟩
  generalize t.val.cuts = rows at tr
  cases tr with
  | top e => exact h.2.2 (e _ h.2.1)
  | next w _ _ =>
    cases w with
    | step hw _ => simp [winners, Stage.bottom, h.1] at hw

end LegacyCharacterization

section LegacyCounterexamplesAndDichotomy

/-- 默认九段规则缩写。 -/
abbrev defaultCarryRule : BlockRule.{u} := carryNineRule CarryNineParams.default

/-- 4 段反例 `bS`（价位 `[1, 0, 3, 2, 3]`）：深度零的同级别规则对任意委托在此无旧塔；九段规则的 `seeded / mayIncludeFirst / searchLead = false` 档在此也无旧塔。 -/
def bS : AltSeq Nat := ⟨prices [1, 0, 3, 2, 3], by decide +kernel⟩

/-- 7 段反例 `bC`（价位 `[0, 2, 0, 3, 2, 3, 0, 1]`）：默认九段与 `coreBroken / mayIncludeFirst / false` 的旧无塔输入。 -/
def bC : AltSeq Nat := ⟨prices [0, 2, 0, 3, 2, 3, 0, 1], by decide +kernel⟩

/-- 7 段反例 `bN`（价位 `[0, 1, 0, 3, 2, 3, 0, 1]`）：无上限规则的旧无塔输入。 -/
def bN : AltSeq Nat := ⟨prices [0, 1, 0, 3, 2, 3, 0, 1], by decide +kernel⟩

/-- 8 段反例 `shiftedC`（价位 `[1, 0, 2, 0, 3, 2, 3, 0, 1]`）：九段 `coreBroken / requireEntry` 两档的旧无塔输入。 -/
def shiftedC : AltSeq Nat := ⟨prices [1, 0, 2, 0, 3, 2, 3, 0, 1], by decide +kernel⟩

/-- 5 段反例 `shiftedS`（价位 `[0, 1, 0, 3, 2, 3]`）：九段 `seeded / requireEntry / false` 的旧无塔输入。 -/
def shiftedS : AltSeq Nat := ⟨prices [0, 1, 0, 3, 2, 3], by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- 同级别深度 0（委托无上限）在 `bS` 上对任意方向策略均无旧全起点规范塔。 -/
theorem legacy_missing_sameLevel0_nocap (dir : CoarseDirPolicy) :
    ¬ Nonempty (LegacyAllStartsDecomp (sameLevelRule 0 noCapRule) dir bS) :=
  badTop_no_legacy (i := 1) (by unfold BadTop; decide +kernel) dir

/-- 推广：同级别深度 0 对任意子规则 `sub` 在 `bS` 上均无旧全起点规范塔。 -/
theorem legacy_missing_sameLevel0_any (dir : CoarseDirPolicy) (sub : BlockRule.{0}) :
    ¬ Nonempty (LegacyAllStartsDecomp (sameLevelRule 0 sub) dir bS) := by
  have heq0 : (sameLevelRule 0 sub).ends 0 bS.items [] 0 =
      (sameLevelRule 0 noCapRule).ends 0 bS.items [] 0 := by
    simp [BlockRule.ends, sameLevelRule]
  have heq1 : (sameLevelRule 0 sub).ends 0 bS.items [] 1 =
      (sameLevelRule 0 noCapRule).ends 0 bS.items [] 1 := by
    simp [BlockRule.ends, sameLevelRule]
  exact badTop_no_legacy (i := 1)
    ⟨heq0.trans (by decide +kernel), by decide +kernel, by rw [heq1]; decide +kernel⟩ dir

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- 默认九段规则在 `bC` 上对任意方向策略均无旧全起点规范塔。 -/
theorem legacy_missing_carry_default (dir : CoarseDirPolicy) :
    ¬ Nonempty (LegacyAllStartsDecomp defaultCarryRule dir bC) :=
  badTop_no_legacy (i := 1) (by unfold BadTop; decide +kernel) dir

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- 无上限规则在 `bN` 上对任意方向策略均无旧全起点规范塔。 -/
theorem legacy_missing_nocap (dir : CoarseDirPolicy) :
    ¬ Nonempty (LegacyAllStartsDecomp noCapRule dir bN) :=
  badTop_no_legacy (i := 1) (by unfold BadTop; decide +kernel) dir

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- Z6（默认九段）：在旧无塔反例 `bC` 上，主干 `LocalCanonicalDecomp` 唯一存在且切点为空表 `[]`。 -/
theorem empty_localCanonical_carry_bC (dir : CoarseDirPolicy) :
    ∃ a : LocalCanonicalDecomp defaultCarryRule dir bC, a.val.cuts = [] ∧
      ∀ b : LocalCanonicalDecomp defaultCarryRule dir bC, b.val.cuts = [] :=
  emptyTower_unique (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- Z6（无上限）：在旧无塔反例 `bN` 上，主干 `LocalCanonicalDecomp` 唯一存在且切点为空表 `[]`。 -/
theorem empty_localCanonical_nocap_bN (dir : CoarseDirPolicy) :
    ∃ a : LocalCanonicalDecomp noCapRule dir bN, a.val.cuts = [] ∧
      ∀ b : LocalCanonicalDecomp noCapRule dir bN, b.val.cuts = [] :=
  emptyTower_unique (by decide +kernel)

/-- Z6（同级别深度 0 对任意子规则）：在旧无塔反例 `bS` 上，主干 `LocalCanonicalDecomp` 唯一存在且切点为空表 `[]`。 -/
theorem empty_localCanonical_sameLevel0_bS (dir : CoarseDirPolicy) (sub : BlockRule.{0}) :
    ∃ a : LocalCanonicalDecomp (sameLevelRule 0 sub) dir bS, a.val.cuts = [] ∧
      ∀ b : LocalCanonicalDecomp (sameLevelRule 0 sub) dir bS, b.val.cuts = [] := by
  have heq0 : (sameLevelRule 0 sub).ends 0 bS.items [] 0 =
      (sameLevelRule 0 noCapRule).ends 0 bS.items [] 0 := by
    simp [BlockRule.ends, sameLevelRule]
  exact emptyTower_unique (heq0.trans (by decide +kernel))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- 对任意目标深度 `d + 1 ≥ 1`，委托默认九段的同级别规则在 `bC` 上旧无塔、主干唯一规范塔为空塔 `[]`。 -/
theorem legacy_sameLevel_succ_empty_carry (d : Nat) (dir : CoarseDirPolicy) :
    ¬ Nonempty (LegacyAllStartsDecomp (sameLevelRule (d + 1) defaultCarryRule) dir bC) ∧
    ∃ a : LocalCanonicalDecomp (sameLevelRule (d + 1) defaultCarryRule) dir bC, a.val.cuts = [] ∧
      ∀ b : LocalCanonicalDecomp (sameLevelRule (d + 1) defaultCarryRule) dir bC, b.val.cuts = [] := by
  have heq0 : (sameLevelRule (d + 1) defaultCarryRule).ends 0 bC.items [] 0 =
      defaultCarryRule.ends 0 bC.items [] 0 := by
    simp [BlockRule.ends, sameLevelRule]
  have heq1 : (sameLevelRule (d + 1) defaultCarryRule).ends 0 bC.items [] 1 =
      defaultCarryRule.ends 0 bC.items [] 1 := by
    simp [BlockRule.ends, sameLevelRule]
  have h0 : defaultCarryRule.ends 0 bC.items [] 0 = [] := by decide +kernel
  have h1 : defaultCarryRule.ends 0 bC.items [] 1 ≠ [] := by decide +kernel
  have hno : ¬ Nonempty (LegacyAllStartsDecomp (sameLevelRule (d + 1) defaultCarryRule) dir bC) :=
    badTop_no_legacy (i := 1) ⟨heq0.trans h0, by decide +kernel, by rw [heq1]; exact h1⟩ dir
  exact ⟨hno, emptyTower_unique (heq0.trans h0)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- 对任意目标深度 `d + 1 ≥ 1`，委托无上限规则的同级别规则在 `bN` 上旧无塔、主干唯一规范塔为空塔 `[]`。 -/
theorem legacy_sameLevel_succ_empty_nocap (d : Nat) (dir : CoarseDirPolicy) :
    ¬ Nonempty (LegacyAllStartsDecomp (sameLevelRule (d + 1) noCapRule) dir bN) ∧
    ∃ a : LocalCanonicalDecomp (sameLevelRule (d + 1) noCapRule) dir bN, a.val.cuts = [] ∧
      ∀ b : LocalCanonicalDecomp (sameLevelRule (d + 1) noCapRule) dir bN, b.val.cuts = [] := by
  have heq0 : (sameLevelRule (d + 1) noCapRule).ends 0 bN.items [] 0 =
      noCapRule.ends 0 bN.items [] 0 := by
    simp [BlockRule.ends, sameLevelRule]
  have heq1 : (sameLevelRule (d + 1) noCapRule).ends 0 bN.items [] 1 =
      noCapRule.ends 0 bN.items [] 1 := by
    simp [BlockRule.ends, sameLevelRule]
  have h0 : noCapRule.ends 0 bN.items [] 0 = [] := by decide +kernel
  have h1 : noCapRule.ends 0 bN.items [] 1 ≠ [] := by decide +kernel
  have hno : ¬ Nonempty (LegacyAllStartsDecomp (sameLevelRule (d + 1) noCapRule) dir bN) :=
    badTop_no_legacy (i := 1) ⟨heq0.trans h0, by decide +kernel, by rw [heq1]; exact h1⟩ dir
  exact ⟨hno, emptyTower_unique (heq0.trans h0)⟩

/-- 九段规则 `seeded / mayIncludeFirst / searchLead = false` 在 `bS` 上无旧全起点规范塔。 -/
theorem legacy_missing_carry_seeded_noLead (dir : CoarseDirPolicy) :
    ¬ Nonempty (LegacyAllStartsDecomp
      (carryNineRule ⟨.seeded, .afterNine, .mayIncludeFirst, false⟩) dir bS) :=
  badTop_no_legacy (i := 1) (by unfold BadTop; decide +kernel) dir

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
/-- 九段规则 `coreBroken / mayIncludeFirst / searchLead = false` 在 `bC` 上无旧全起点规范塔。 -/
theorem legacy_missing_carry_core_may_no (dir : CoarseDirPolicy) :
    ¬ Nonempty (LegacyAllStartsDecomp
      (carryNineRule ⟨.coreBroken, .afterNine, .mayIncludeFirst, false⟩) dir bC) :=
  badTop_no_legacy (i := 1) (by unfold BadTop; decide +kernel) dir

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
/-- 九段规则 `coreBroken / requireEntry`（无论是否开启前导搜索）在 `shiftedC` 上无旧全起点规范塔。 -/
theorem legacy_missing_carry_core_require (dir : CoarseDirPolicy) (lead : Bool) :
    ¬ Nonempty (LegacyAllStartsDecomp
      (carryNineRule ⟨.coreBroken, .afterNine, .requireEntry, lead⟩) dir shiftedC) :=
  badTop_no_legacy (i := 1) (by cases lead <;> unfold BadTop <;> decide +kernel) dir

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
/-- 九段规则 `seeded / requireEntry / searchLead = false` 在 `shiftedS` 上无旧全起点规范塔。 -/
theorem legacy_missing_carry_seeded_require_no (dir : CoarseDirPolicy) :
    ¬ Nonempty (LegacyAllStartsDecomp
      (carryNineRule ⟨.seeded, .afterNine, .requireEntry, false⟩) dir shiftedS) :=
  badTop_no_legacy (i := 1) (by unfold BadTop; decide +kernel) dir

/-- 九段规则旧规范参数分界（正例分支，宇宙多态）：当 `p.timing = .seeded` 且 `p.searchLead = true` 时，
`carryNineRule p` 满足全起点顶层封闭性，在任意线序价格载体与有限交替段列上均存在切点唯一的旧全起点规范塔。 -/
theorem legacy_exists_carry_seeded_searchLead {P : Type u} [LinearOrder P]
    {dir : CoarseDirPolicy} {base : AltSeq P} (p : CarryNineParams)
    (htim : p.timing = .seeded) (hlead : p.searchLead = true) :
    ∃ a : LegacyAllStartsDecomp (carryNineRule p) dir base,
      ∀ b : LegacyAllStartsDecomp (carryNineRule p) dir base, a.val.sameCuts b.val := by
  refine legacy_exists_unique (carryNineRule p) dir (carry_det_param p) ?_ (carry_minThree_param p (A := P))
  intro k xs h0 i
  have hno_seed0 : firstSeedFrom xs (carryStart p 0) = none := by
    cases hs : firstSeedFrom xs (carryStart p 0) with
    | none => rfl
    | some seed =>
      exfalso
      have hinfo := firstSeedFrom_info hs
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hinfo.2.1
      have hle : seed + 3 ≤ xs.length := (window?_le_len hz).2
      have hcs : carrySeed? p xs (carryStart p 0) = some seed := by
        simp [carrySeed?, hlead, hs]
      have hcls_some : (carryClass p xs [] 0 (seed + 3)).isSome = true := by
        unfold carryClass
        simp only [hcs, Option.bind_eq_bind, Option.bind_some,
          show ¬ (seed + 3 > xs.length) by omega,
          show ¬ (seed + 3 < seed + 3) by omega,
          decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          show ¬ (seed + 9 ≤ seed + 3) by omega, Bool.false_and]
        split
        · rfl
        · simp [htim]
      obtain ⟨cls, hcls⟩ := Option.isSome_iff_exists.mp hcls_some
      have hsc_some : ∃ sc, carryScore p xs [] 0 (seed + 3) = some sc := by
        unfold carryScore
        rw [hcls]
        have hcls01 : cls = 0 ∨ cls = 1 := by
          unfold carryClass at hcls
          simp only [hcs, Option.bind_eq_bind, Option.bind_some,
            show ¬ (seed + 3 > xs.length) by omega,
            show ¬ (seed + 3 < seed + 3) by omega,
            decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
            show ¬ (seed + 9 ≤ seed + 3) by omega, Bool.false_and] at hcls
          split at hcls
          · simp at hcls; exact Or.inr hcls.symm
          · simp [htim] at hcls; exact Or.inl hcls.symm
        rcases hcls01 with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨_, rfl⟩
      obtain ⟨sc, hsc⟩ := hsc_some
      have hmem : (seed + 3, sc) ∈ (carryNineRule p).ends k xs [] 0 :=
        ranked_mem (carryNineRule p) (by omega) hle hsc
      rw [h0] at hmem
      simp at hmem
  have hno_seedi : firstSeedFrom xs (carryStart p i) = none := by
    cases hsi : firstSeedFrom xs (carryStart p i) with
    | none => rfl
    | some seed =>
      exfalso
      have hinfo := firstSeedFrom_info hsi
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hinfo.2.1
      have hle : seed + 3 ≤ xs.length := (window?_le_len hz).2
      have hst_le : carryStart p 0 ≤ carryStart p i := by
        unfold carryStart; split <;> omega
      have hmem_range : seed ∈ (List.range (xs.length - carryStart p 0)).map (carryStart p 0 + ·) :=
        List.mem_map.mpr ⟨seed - carryStart p 0, List.mem_range.mpr (by omega), by omega⟩
      have hnone := List.find?_eq_none.mp hno_seed0 seed hmem_range
      rw [hinfo.2.1] at hnone
      contradiction
  by_contra hne
  obtain ⟨⟨j, sc⟩, hm⟩ := List.exists_mem_of_ne_nil _ hne
  have hr := (mem_ends (carryNineRule p) k xs hm).2.2
  change carryScore p xs [] i j = some sc at hr
  simp [carryScore, carryClass, carrySeed?, hlead, hno_seedi] at hr

/-- 九段规则八组参数在旧全起点条款下的充要分界：固定任意方向策略 `dir`，
对全部自然数价位交替输入均有旧全起点规范塔，当且仅当 `p.timing = .seeded ∧ p.searchLead = true`。 -/
theorem legacy_carry_universal_iff (p : CarryNineParams) (dir : CoarseDirPolicy) :
    (∀ b : AltSeq Nat, Nonempty (LegacyAllStartsDecomp (carryNineRule p) dir b)) ↔
      p.timing = .seeded ∧ p.searchLead = true := by
  constructor
  · intro h
    rcases p with ⟨t, re, e, s⟩
    cases re
    cases t <;> cases e <;> cases s
    all_goals first
      | exact ⟨rfl, rfl⟩
      | exact (legacy_missing_carry_default dir (h bC)).elim
      | exact (legacy_missing_carry_core_may_no dir (h bC)).elim
      | exact (legacy_missing_carry_core_require dir _ (h shiftedC)).elim
      | exact (legacy_missing_carry_seeded_require_no dir (h shiftedS)).elim
      | exact (legacy_missing_carry_seeded_noLead dir (h bS)).elim
  · rintro ⟨ht, hs⟩ b
    obtain ⟨a, _⟩ := legacy_exists_carry_seeded_searchLead (dir := dir) (base := b) p ht hs
    exact ⟨a⟩

end LegacyCounterexamplesAndDichotomy

section NonemptyRecoveryAndComparison

variable {P : Type u} [LinearOrder P] {r : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}

/-- 目标深度 0 的同级别规则上，任何非空主干规范塔必已满足旧全起点条款；
故凡旧无塔输入，其主干规范塔必为空塔。 -/
theorem sameLevel0_nonempty_is_legacy (sub : BlockRule.{u})
    (t : LevelTower (sameLevelRule 0 sub) dir base)
    (hnew : IsLocalCanonical t = true) (hne : t.cuts ≠ []) :
    IsLegacyAllStartsCanonical t = true := by
  unfold IsLocalCanonical at hnew
  unfold IsLegacyAllStartsCanonical
  cases he : t.stages? with
  | none => simp [he] at hnew
  | some pair =>
    obtain ⟨levels, top⟩ := pair
    rw [he] at hnew
    obtain ⟨hrows, _⟩ := Bool.and_eq_true_iff.mp hnew
    refine Bool.and_eq_true_iff.mpr ⟨hrows, ?_⟩
    have hpos : 0 < levels.length := by
      cases hcuts : t.cuts with
      | nil => exact False.elim (hne hcuts)
      | cons row rows =>
        unfold LevelTower.stages? at he
        rw [hcuts] at he
        simp only [realize] at he
        cases ha : (Stage.bottom base).ascend dir row with
        | none => simp [ha] at he
        | some p =>
          cases hr : realize dir p.2 rows with
          | none => simp [ha, hr] at he
          | some q =>
            simp [ha, hr] at he
            obtain ⟨rfl, _⟩ := he
            simp
    apply List.all_eq_true.mpr
    intro i _
    have hempty : (sameLevelRule 0 sub).ends levels.length top.items [] i = [] := by
      unfold BlockRule.ends
      apply List.filterMap_eq_nil_iff.mpr
      intro j _
      split
      · simp [sameLevelRule]
        intro hnil
        simp [hnil] at hpos
      · rfl
    simp [hempty]

/-- 目标深度 0 同级别规则上，若旧无塔，则任一主干规范塔必为空塔。 -/
theorem sameLevel0_no_nonempty_recovered (sub : BlockRule.{u})
    (hnoOld : ¬ Nonempty (LegacyAllStartsDecomp (sameLevelRule 0 sub) dir base))
    (t : LocalCanonicalDecomp (sameLevelRule 0 sub) dir base) : t.val.cuts = [] := by
  by_contra hne
  exact hnoOld ⟨⟨t.val, t.property.1, sameLevel0_nonempty_is_legacy sub t.val t.property.2 hne⟩⟩

/-- 若某塔满足主干 `IsLocalCanonical` 但不满足旧全起点条款，则该输入上不存在任何旧全起点规范塔。 -/
theorem no_legacy_of_local_not_legacy (t : LevelTower r dir base)
    (hnew : IsLocalCanonical t = true) (hnotold : IsLegacyAllStartsCanonical t = false) :
    ¬ Nonempty (LegacyAllStartsDecomp r dir base) := by
  rintro ⟨old⟩
  have hsame : old.val.sameCuts t := sameCuts_legacy_and_localCanonical old.val t old.property.2 hnew
  have heq : IsLegacyAllStartsCanonical old.val = IsLegacyAllStartsCanonical t :=
    isLegacyAllStartsCanonical_eq_of_sameCuts old.val t hsame
  have hold : IsLegacyAllStartsCanonical old.val = true := old.property.2
  rw [hold, hnotold] at heq
  contradiction

/-- 构造单行塔的辅助包装。 -/
def mkOneRowTower (r : BlockRule.{0}) (dir : CoarseDirPolicy) (b : AltSeq Nat)
    (row : CutChain b.items.length)
    (hanch : row.anchoredZero)
    (hreal : (realize dir (Stage.bottom b) [row.marks]).isSome = true) :
    LevelTower r dir b :=
  ⟨⟨[row], by simp⟩, by intro x hx; simp at hx; subst hx; exact hanch, hreal⟩

/-- 13 段非空恢复输入：同级别深度 1 委托默认九段在 `.firstSegment` 下旧无塔而新规范得非空塔。 -/
def bS1C : AltSeq Nat :=
  ⟨prices [13, 17, 14, 27, 18, 20, 0, 1, 0, 10, 6, 15, 1, 2], by decide +kernel⟩

/-- `bS1C` 的单行切点 `[0, 3, 6, 9, 12]`。 -/
def rowS1C : CutChain bS1C.items.length :=
  ⟨[0, 3, 6, 9, 12], by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `bS1C` 上的单行塔。 -/
def tS1C : LevelTower (sameLevelRule 1 defaultCarryRule) .firstSegment bS1C :=
  mkOneRowTower (sameLevelRule 1 defaultCarryRule) .firstSegment bS1C rowS1C
    (by decide +kernel) (by decide +kernel)

/-- 17 段非空恢复输入：同级别深度 1 委托无上限在 `.firstSegment` 下旧无塔而新规范得非空塔。 -/
def bS1N : AltSeq Nat :=
  ⟨prices [40, 50, 42, 48, 32, 36, 33, 35, 24, 29, 25, 28, 16, 20, 17, 27, 8, 12], by decide +kernel⟩

/-- `bS1N` 的单行切点 `[0, 4, 8, 12, 16]`。 -/
def rowS1N : CutChain bS1N.items.length :=
  ⟨[0, 4, 8, 12, 16], by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `bS1N` 上的单行塔。 -/
def tS1N : LevelTower (sameLevelRule 1 noCapRule) .firstSegment bS1N :=
  mkOneRowTower (sameLevelRule 1 noCapRule) .firstSegment bS1N rowS1N
    (by decide +kernel) (by decide +kernel)

/-- 22 段非空恢复输入：默认九段在 `.firstSegment` 下旧无塔而新规范得非空塔。 -/
def bC22 : AltSeq Nat :=
  ⟨prices [18, 14, 16, 1, 10, 7, 19, 18, 19, 3, 6, 3, 9, 8, 15, 12, 19, 18, 19, 16, 18, 12, 15],
   by decide +kernel⟩

/-- `bC22` 的单行切点 `[0, 3, 6, 9, 12, 16, 21]`。 -/
def rowC22 : CutChain bC22.items.length :=
  ⟨[0, 3, 6, 9, 12, 16, 21], by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `bC22` 上的单行塔。 -/
def tC22 : LevelTower defaultCarryRule .firstSegment bC22 :=
  mkOneRowTower defaultCarryRule .firstSegment bC22 rowC22 (by decide +kernel) (by decide +kernel)

/-- 28 段非空恢复输入：无上限规则在 `.firstSegment` 下旧无塔而新规范得非空塔。 -/
def bN28 : AltSeq Nat :=
  ⟨prices [7, 14, 11, 13, 12, 19, 14, 17, 3, 16, 11, 12, 2, 15, 5, 8, 4, 6, 1, 4, 1, 12, 4, 19, 9, 12, 10, 15, 14],
   by decide +kernel⟩

/-- `bN28` 的单行切点 `[0, 5, 10, 14, 18, 23, 27]`。 -/
def rowN28 : CutChain bN28.items.length :=
  ⟨[0, 5, 10, 14, 18, 23, 27], by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `bN28` 上的单行塔。 -/
def tN28 : LevelTower noCapRule .firstSegment bN28 :=
  mkOneRowTower noCapRule .firstSegment bN28 rowN28 (by decide +kernel) (by decide +kernel)

/-- 非空恢复见证（同级别深度 1 委托默认九段，13 段，`.firstSegment`）。 -/
theorem recovered_S1C :
    bS1C.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) ∧
    ¬ Nonempty (LegacyAllStartsDecomp (sameLevelRule 1 defaultCarryRule) .firstSegment bS1C) ∧
    ValidDecomp tS1C = true ∧ IsLocalCanonical tS1C = true ∧ tS1C.cuts = [[0, 3, 6, 9, 12]] := by
  have hz : bS1C.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) := by decide +kernel
  have hv : ValidDecomp tS1C = true := by decide +kernel
  have hnew : IsLocalCanonical tS1C = true := by decide +kernel
  have hnotold : IsLegacyAllStartsCanonical tS1C = false := by decide +kernel
  exact ⟨hz, no_legacy_of_local_not_legacy tS1C hnew hnotold, hv, hnew, rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- 非空恢复见证（同级别深度 1 委托无上限，17 段，`.firstSegment`）。 -/
theorem recovered_S1N :
    bS1N.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) ∧
    ¬ Nonempty (LegacyAllStartsDecomp (sameLevelRule 1 noCapRule) .firstSegment bS1N) ∧
    ValidDecomp tS1N = true ∧ IsLocalCanonical tS1N = true ∧ tS1N.cuts = [[0, 4, 8, 12, 16]] := by
  have hz : bS1N.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) := by decide +kernel
  have hv : ValidDecomp tS1N = true := by decide +kernel
  have hnew : IsLocalCanonical tS1N = true := by decide +kernel
  have hnotold : IsLegacyAllStartsCanonical tS1N = false := by decide +kernel
  exact ⟨hz, no_legacy_of_local_not_legacy tS1N hnew hnotold, hv, hnew, rfl⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
/-- 非空恢复见证（默认九段，22 段，`.firstSegment`）。 -/
theorem recovered_C22 :
    bC22.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) ∧
    ¬ Nonempty (LegacyAllStartsDecomp defaultCarryRule .firstSegment bC22) ∧
    ValidDecomp tC22 = true ∧ IsLocalCanonical tC22 = true ∧ tC22.cuts = [[0, 3, 6, 9, 12, 16, 21]] := by
  have hz : bC22.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) := by decide +kernel
  have hv : ValidDecomp tC22 = true := by decide +kernel
  have hnew : IsLocalCanonical tC22 = true := by decide +kernel
  have hnotold : IsLegacyAllStartsCanonical tC22 = false := by decide +kernel
  exact ⟨hz, no_legacy_of_local_not_legacy tC22 hnew hnotold, hv, hnew, rfl⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
/-- 非空恢复见证（无上限，28 段，`.firstSegment`）。 -/
theorem recovered_N28 :
    bN28.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) ∧
    ¬ Nonempty (LegacyAllStartsDecomp noCapRule .firstSegment bN28) ∧
    ValidDecomp tN28 = true ∧ IsLocalCanonical tN28 = true ∧ tN28.cuts = [[0, 5, 10, 14, 18, 23, 27]] := by
  have hz : bN28.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) := by decide +kernel
  have hv : ValidDecomp tN28 = true := by decide +kernel
  have hnew : IsLocalCanonical tN28 = true := by decide +kernel
  have hnotold : IsLegacyAllStartsCanonical tN28 = false := by decide +kernel
  exact ⟨hz, no_legacy_of_local_not_legacy tN28 hnew hnotold, hv, hnew, rfl⟩

/-- `bPos` 的切点行 `[0, 5]`。 -/
def rowPos05 : CutChain bPos.items.length :=
  ⟨[0, 5], by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `bPos` 的切点行 `[0, 3]`。 -/
def rowPos03 : CutChain bPos.items.length :=
  ⟨[0, 3], by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 默认九段规则在 `bPos` 上的非空正例塔。 -/
def tPosC : LevelTower defaultCarryRule .firstSegment bPos :=
  mkOneRowTower defaultCarryRule .firstSegment bPos rowPos05 (by decide +kernel) (by decide +kernel)

/-- 无上限规则在 `bPos` 上的非空正例塔。 -/
def tPosN : LevelTower noCapRule .firstSegment bPos :=
  mkOneRowTower noCapRule .firstSegment bPos rowPos05 (by decide +kernel) (by decide +kernel)

/-- 同级别深度 0（委托无上限）在 `bPos` 上的非空正例塔。 -/
def tPosS : LevelTower (sameLevelRule 0 noCapRule) .firstSegment bPos :=
  mkOneRowTower (sameLevelRule 0 noCapRule) .firstSegment bPos rowPos03
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- 非空正例对照（默认九段）：在 `bPos` 上拒绝空塔，且新旧规范给出同一非空塔 `[[0, 5]]`。 -/
theorem pos_checks_carry :
    IsLocalCanonical (emptyTower defaultCarryRule .firstSegment bPos) = false ∧
    ValidDecomp tPosC = true ∧ IsLegacyAllStartsCanonical tPosC = true ∧ IsLocalCanonical tPosC = true ∧
    ∀ a : LocalCanonicalDecomp defaultCarryRule .firstSegment bPos, a.val.cuts = [[0, 5]] := by
  have h1 : IsLocalCanonical (emptyTower defaultCarryRule .firstSegment bPos) = false := by decide +kernel
  have h2 : ValidDecomp tPosC = true := by decide +kernel
  have h3 : IsLegacyAllStartsCanonical tPosC = true := by decide +kernel
  have h4 : IsLocalCanonical tPosC = true := localCanonical_of_legacy tPosC h3
  exact ⟨h1, h2, h3, h4, fun a => sameCuts_of_localCanonical a.val tPosC a.property.2 h4⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- 非空正例对照（无上限）：在 `bPos` 上拒绝空塔，且新旧规范给出同一非空塔 `[[0, 5]]`。 -/
theorem pos_checks_nocap :
    IsLocalCanonical (emptyTower noCapRule .firstSegment bPos) = false ∧
    ValidDecomp tPosN = true ∧ IsLegacyAllStartsCanonical tPosN = true ∧ IsLocalCanonical tPosN = true ∧
    ∀ a : LocalCanonicalDecomp noCapRule .firstSegment bPos, a.val.cuts = [[0, 5]] := by
  have h1 : IsLocalCanonical (emptyTower noCapRule .firstSegment bPos) = false := by decide +kernel
  have h2 : ValidDecomp tPosN = true := by decide +kernel
  have h3 : IsLegacyAllStartsCanonical tPosN = true := by decide +kernel
  have h4 : IsLocalCanonical tPosN = true := localCanonical_of_legacy tPosN h3
  exact ⟨h1, h2, h3, h4, fun a => sameCuts_of_localCanonical a.val tPosN a.property.2 h4⟩

/-- 非空正例对照（同级别深度 0 委托无上限）：在 `bPos` 上拒绝空塔，且新旧规范给出同一非空塔 `[[0, 3]]`。 -/
theorem pos_checks_sameLevel :
    IsLocalCanonical (emptyTower (sameLevelRule 0 noCapRule) .firstSegment bPos) = false ∧
    ValidDecomp tPosS = true ∧ IsLegacyAllStartsCanonical tPosS = true ∧ IsLocalCanonical tPosS = true ∧
    ∀ a : LocalCanonicalDecomp (sameLevelRule 0 noCapRule) .firstSegment bPos, a.val.cuts = [[0, 3]] := by
  have h1 : IsLocalCanonical (emptyTower (sameLevelRule 0 noCapRule) .firstSegment bPos) = false := by decide +kernel
  have h2 : ValidDecomp tPosS = true := by decide +kernel
  have h3 : IsLegacyAllStartsCanonical tPosS = true := by decide +kernel
  have h4 : IsLocalCanonical tPosS = true := localCanonical_of_legacy tPosS h3
  exact ⟨h1, h2, h3, h4, fun a => sameCuts_of_localCanonical a.val tPosS a.property.2 h4⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- 三条现行规则在各自旧无塔输入上，起点 0 无合法块尾而起点 1 有合法块尾。 -/
theorem ends1_witnesses_proved :
    defaultCarryRule.ends 0 bC.items [] 0 = [] ∧ defaultCarryRule.ends 0 bC.items [] 1 = [(6, 0)] ∧
    noCapRule.ends 0 bN.items [] 0 = [] ∧ noCapRule.ends 0 bN.items [] 1 = [(6, 0)] ∧
    (sameLevelRule 0 noCapRule).ends 0 bS.items [] 0 = [] ∧
    (sameLevelRule 0 noCapRule).ends 0 bS.items [] 1 = [(4, 0)] ∧
    (sameLevelRule 0 defaultCarryRule).ends 0 bS.items [] 0 = [] ∧
    (sameLevelRule 0 defaultCarryRule).ends 0 bS.items [] 1 = [(4, 0)] := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- 主干 `IsLocalCanonical` 与历史旧全起点条款严格不等价：三例空塔满足前者而不满足后者。 -/
theorem localCanonical_not_iff_legacy :
    (IsLocalCanonical (emptyTower defaultCarryRule .firstSegment bC) = true ∧
      IsLegacyAllStartsCanonical (emptyTower defaultCarryRule .firstSegment bC) = false) ∧
    (IsLocalCanonical (emptyTower noCapRule .firstSegment bN) = true ∧
      IsLegacyAllStartsCanonical (emptyTower noCapRule .firstSegment bN) = false) ∧
    (IsLocalCanonical (emptyTower (sameLevelRule 0 noCapRule) .firstSegment bS) = true ∧
      IsLegacyAllStartsCanonical (emptyTower (sameLevelRule 0 noCapRule) .firstSegment bS) = false) := by
  decide +kernel

/-- 严格共端且每段价格区间非退化的输入核验谓词。 -/
def strictInput (b : AltSeq Nat) : Bool :=
  b.items.all (fun s => decide (s.range.lo < s.range.hi)) &&
  (b.items.zip b.items.tail).all (fun p => decide (p.1.dir ≠ p.2.dir ∧ p.1.zigEnd = p.2.zigStart))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
/-- 下列 11 个输入的每一段均非退化，相邻段方向交替且共用端点。 -/
theorem inputs_strict :
    [b6, bNonPref, bC, bN, bS, bC22, bN28, bS1C, bS1N, shiftedC, shiftedS].all strictInput = true := by
  decide +kernel

end NonemptyRecoveryAndComparison

end Chan.Proofs.CanonicalTower.History
