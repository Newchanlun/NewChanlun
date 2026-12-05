import ChanExplore.InterfaceLaws
import Chan.Defs.Alt.Zigzag

namespace PreTower.LowerBound

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits Chan.Defs.Order Chan.Defs.Path
open PreTower PreTower.TopZero PreTower.Laws

universe u
variable {P : Type u} [LinearOrder P] {r : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}

/-! ## 第一部分：结构基础引理（切点相等推塔相等、新规范推合法性） -/

theorem cutChain_eq_of_marks {n : Nat} {a b : CutChain n} (h : a.marks = b.marks) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

theorem nestedCuts_eq_of_map_marks {n : Nat} {a b : NestedCuts n}
    (h : a.rows.map CutChain.marks = b.rows.map CutChain.marks) : a = b := by
  cases a with | mk ra na =>
  cases b with | mk rb nb =>
  dsimp only at h
  have hrows : ra = rb := by
    clear na nb
    induction ra generalizing rb with
    | nil => cases rb with | nil => rfl | cons _ _ => simp at h
    | cons x xs ih =>
      cases rb with
      | nil => simp at h
      | cons y ys =>
        simp at h
        rw [cutChain_eq_of_marks h.1, ih ys h.2]
  subst hrows; rfl

theorem levelTower_eq_of_sameCuts {a b : LevelTower r dir base} (h : a.sameCuts b) : a = b := by
  cases a with | mk pa aa ra =>
  cases b with | mk pb ab rb =>
  have hp := nestedCuts_eq_of_map_marks h
  subst hp; rfl

theorem topZeroDecomp_eq_of_sameCuts {a b : TopZeroDecomp r dir base}
    (h : a.val.sameCuts b.val) : a = b :=
  Subtype.ext (levelTower_eq_of_sameCuts h)

theorem validDecomp_of_topZero (t : LevelTower r dir base) (h : IsTopZeroCanonical t = true) :
    ValidDecomp t = true := by
  unfold IsTopZeroCanonical at h
  unfold ValidDecomp
  cases hs : t.stages? with
  | none => simp [hs] at h
  | some pair =>
    obtain ⟨levels, top⟩ := pair
    rw [hs] at h
    obtain ⟨hrows, _⟩ := Bool.and_eq_true_iff.mp h
    apply List.all_eq_true.mpr
    intro entry hmem
    have hdet := List.all_eq_true.mp hrows entry hmem
    exact rank_valid r entry.2 entry.1.1.items hdet

theorem validDecomp_emptyTower (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P) :
    ValidDecomp (emptyTower r dir base) = true := by
  simp [emptyTower, ValidDecomp, LevelTower.stages?, LevelTower.cuts, realize]

/-! ## 第二部分：A1 平凡谓词满足现行 CanonicalUniqueSpec -/

/-- A1：切点恒为空的平凡谓词对任意规则、粗化策略与抽取器都满足现行 `CanonicalUniqueSpec`。 -/
theorem canonicalUniqueSpec_trivial_empty (r : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extract : History P → AltSeq P) :
    CanonicalUniqueSpec r dir extract (fun _ t => t.cuts = []) := by
  intro _laws h
  let a : LevelTower r dir (extract h) := emptyTower r dir (extract h)
  refine ⟨⟨a, validDecomp_emptyTower r dir (extract h), rfl⟩, fun b => ?_⟩
  exact b.property.2.symm

/-! ## 第三部分：A2 五种下界规格的定义 -/

/-- 下界 1（塔顶起点 0 进展）：塔顶层在起点 0 处不能再成块。
等价于：只要某层从起点 0 起规则给出合法块尾，塔就不能停在该层。 -/
def TopZeroExhaust (t : LevelTower r dir base) : Prop :=
  match t.stages? with
  | none => False
  | some (levels, top) => r.ends levels.length top.items [] 0 = []

/-- 下界 2（逐层尾部穷尽 + 塔顶起点 0 穷尽）：不强制层内按 `preferred` 择优，
但要求每个已完成层自末切点起不再成块，且塔顶层自起点 0 起不再成块。 -/
def LayerExhaustive (t : LevelTower r dir base) : Prop :=
  match t.stages? with
  | none => False
  | some (levels, top) =>
    (∀ entry ∈ levels.zipIdx,
      match entry.1.2.reverse with
      | [] => False
      | last :: past => r.ends entry.2 entry.1.1.items past last = []) ∧
    r.ends levels.length top.items [] 0 = []

/-- 写法一：在 `CanonicalUniqueSpec` 中加入塔顶零起点进展下界（合取项）。 -/
def CanonicalUniqueSpec_TopProgress (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P)
    (canonical : (h : History P) → LevelTower rule dir (extractBase h) → Prop) : Prop :=
  InterfaceLaws rule →
    (∀ h t, canonical h t → TopZeroExhaust t) ∧
    (∀ h, ∃ a : CanonicalDecomp rule dir (extractBase h) (canonical h),
      ∀ b : CanonicalDecomp rule dir (extractBase h) (canonical h), a.val.sameCuts b.val)

/-- 写法二：在 `CanonicalUniqueSpec` 中加入逐层尾部穷尽与塔顶零起点穷尽下界。 -/
def CanonicalUniqueSpec_LayerExhaust (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P)
    (canonical : (h : History P) → LevelTower rule dir (extractBase h) → Prop) : Prop :=
  InterfaceLaws rule →
    (∀ h t, canonical h t → LayerExhaustive t) ∧
    (∀ h, ∃ a : CanonicalDecomp rule dir (extractBase h) (canonical h),
      ∀ b : CanonicalDecomp rule dir (extractBase h) (canonical h), a.val.sameCuts b.val)

/-- 写法三：规范谓词单向蕴含 `IsTopZeroCanonical`。 -/
def CanonicalUniqueSpec_ImplTopZero (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P)
    (canonical : (h : History P) → LevelTower rule dir (extractBase h) → Prop) : Prop :=
  InterfaceLaws rule →
    (∀ h t, canonical h t → IsTopZeroCanonical t = true) ∧
    (∀ h, ∃ a : CanonicalDecomp rule dir (extractBase h) (canonical h),
      ∀ b : CanonicalDecomp rule dir (extractBase h) (canonical h), a.val.sameCuts b.val)

/-- 写法四A：将规范谓词以充要条件刻画为 `IsTopZeroCanonical`（保留四参签名）。 -/
def CanonicalUniqueSpec_IffTopZero (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P)
    (canonical : (h : History P) → LevelTower rule dir (extractBase h) → Prop) : Prop :=
  InterfaceLaws rule →
    (∀ h t, canonical h t ↔ IsTopZeroCanonical t = true) ∧
    (∀ h, ∃ a : CanonicalDecomp rule dir (extractBase h) (canonical h),
      ∀ b : CanonicalDecomp rule dir (extractBase h) (canonical h), a.val.sameCuts b.val)

/-- 写法四B：移除自由参数 `canonical`，直接对 `TopZeroDecomp`（落地后即更新后的 `LocalCanonicalDecomp`）陈述存在唯一。 -/
def CanonicalUniqueSpec_FixedTopZero (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P) : Prop :=
  InterfaceLaws rule →
    ∀ h, ∃ a : TopZeroDecomp rule dir (extractBase h),
      ∀ b : TopZeroDecomp rule dir (extractBase h), a.val.sameCuts b.val

/-! ## 第四部分：下界层级蕴含关系与塌缩定理 -/

theorem last_ends_empty_of_deterministicBlocks {k : Nat} {xs : List (Seg P)} {marks : List Nat}
    (h : DeterministicBlocks r k xs marks = true) :
    match marks.reverse with
    | [] => False
    | last :: past => r.ends k xs past last = [] := by
  obtain ⟨tail, rfl, w⟩ := blocks_walk r k xs h
  have hrev : ∀ (pre : List Nat) (i : Nat) (tl : List Nat),
      Walk r k xs pre.reverse i tl →
      match (pre ++ i :: tl).reverse with
      | [] => False
      | last :: past => r.ends k xs past last = [] := by
    intro pre i tl hw
    induction tl generalizing pre i with
    | nil =>
      cases hw with
      | stop he =>
        simpa [List.reverse_append] using he
    | cons j js ih =>
      cases hw with
      | step _ ht =>
        have hstep := ih (pre ++ [i]) j (by simpa using ht)
        simpa [List.append_assoc] using hstep
  exact hrev [] 0 tail w

theorem layerExhaustive_of_topZero (t : LevelTower r dir base)
    (h : IsTopZeroCanonical t = true) : LayerExhaustive t := by
  unfold IsTopZeroCanonical at h
  unfold LayerExhaustive
  cases hs : t.stages? with
  | none => simp [hs] at h
  | some pair =>
    obtain ⟨levels, top⟩ := pair
    rw [hs] at h
    obtain ⟨hrows, htop⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨?_, by simpa using htop⟩
    intro entry hmem
    have hdet := List.all_eq_true.mp hrows entry hmem
    exact last_ends_empty_of_deterministicBlocks hdet

theorem topZeroExhaust_of_layerExhaustive (t : LevelTower r dir base)
    (h : LayerExhaustive t) : TopZeroExhaust t := by
  unfold LayerExhaustive at h
  unfold TopZeroExhaust
  cases hs : t.stages? with
  | none => simp [hs] at h
  | some pair =>
    rw [hs] at h
    exact h.2

theorem topZeroExhaust_of_topZero (t : LevelTower r dir base)
    (h : IsTopZeroCanonical t = true) : TopZeroExhaust t :=
  topZeroExhaust_of_layerExhaustive t (layerExhaustive_of_topZero t h)

/-- 关键塌缩定理：在存在性合取下，单向蕴含 `canonical h t → IsTopZeroCanonical t = true`（写法三）
与充要刻画 `canonical h t ↔ IsTopZeroCanonical t = true`（写法四A）逻辑等价。 -/
theorem spec_implTopZero_iff_iffTopZero (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P)
    (canonical : (h : History P) → LevelTower rule dir (extractBase h) → Prop) :
    CanonicalUniqueSpec_ImplTopZero rule dir extractBase canonical ↔
      CanonicalUniqueSpec_IffTopZero rule dir extractBase canonical := by
  constructor
  · intro hspec hlaws
    obtain ⟨himpl, hex⟩ := hspec hlaws
    refine ⟨fun h t => ⟨himpl h t, fun htz => ?_⟩, hex⟩
    obtain ⟨a, _⟩ := hex h
    have hatz : IsTopZeroCanonical a.val = true := himpl h a.val a.property.2
    have hsame : a.val.sameCuts t := z2 a.val t hatz htz
    have heq : a.val = t := levelTower_eq_of_sameCuts hsame
    exact heq ▸ a.property.2
  · intro hspec hlaws
    obtain ⟨hiff, hex⟩ := hspec hlaws
    exact ⟨fun h t hc => (hiff h t).mp hc, hex⟩

/-- 写法四A 实例化到 `IsTopZeroCanonical` 与无参写法四B 逻辑等价。 -/
theorem spec_iffTopZero_iff_fixed (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P) :
    CanonicalUniqueSpec_IffTopZero rule dir extractBase (fun _ t => IsTopZeroCanonical t = true) ↔
      CanonicalUniqueSpec_FixedTopZero rule dir extractBase := by
  constructor
  · intro h hlaws
    exact (h hlaws).2
  · intro h hlaws
    exact ⟨fun _ _ => Iff.rfl, h hlaws⟩

/-- 层级蕴含链：四A ↔ 三 → 二 → 一 → 现行无下界规格。 -/
theorem spec_layerExhaust_of_implTopZero {rule : BlockRule.{u}} {dir : CoarseDirPolicy}
    {extractBase : History P → AltSeq P}
    {canonical : (h : History P) → LevelTower rule dir (extractBase h) → Prop}
    (h : CanonicalUniqueSpec_ImplTopZero rule dir extractBase canonical) :
    CanonicalUniqueSpec_LayerExhaust rule dir extractBase canonical := by
  intro hlaws
  obtain ⟨himpl, hex⟩ := h hlaws
  exact ⟨fun hist t hc => layerExhaustive_of_topZero t (himpl hist t hc), hex⟩

theorem spec_topProgress_of_layerExhaust {rule : BlockRule.{u}} {dir : CoarseDirPolicy}
    {extractBase : History P → AltSeq P}
    {canonical : (h : History P) → LevelTower rule dir (extractBase h) → Prop}
    (h : CanonicalUniqueSpec_LayerExhaust rule dir extractBase canonical) :
    CanonicalUniqueSpec_TopProgress rule dir extractBase canonical := by
  intro hlaws
  obtain ⟨hl, hex⟩ := h hlaws
  exact ⟨fun hist t hc => topZeroExhaust_of_layerExhaustive t (hl hist t hc), hex⟩

theorem spec_current_of_topProgress {rule : BlockRule.{u}} {dir : CoarseDirPolicy}
    {extractBase : History P → AltSeq P}
    {canonical : (h : History P) → LevelTower rule dir (extractBase h) → Prop}
    (h : CanonicalUniqueSpec_TopProgress rule dir extractBase canonical) :
    CanonicalUniqueSpec rule dir extractBase canonical := by
  intro hlaws
  exact (h hlaws).2

/-! ## 第五部分：IsTopZeroCanonical 在五种写法与三条规则下的存在唯一性定理 -/

theorem topZero_satisfies_fixed (extract : History P → AltSeq P)
    (hd : DeterministicRule r) (hm : MinThree r) :
    CanonicalUniqueSpec_FixedTopZero r dir extract := by
  intro _laws h
  exact z3 hd (hm (A := P))

theorem topZero_satisfies_iffTopZero (extract : History P → AltSeq P)
    (hd : DeterministicRule r) (hm : MinThree r) :
    CanonicalUniqueSpec_IffTopZero r dir extract (fun _ t => IsTopZeroCanonical t = true) :=
  (spec_iffTopZero_iff_fixed r dir extract).mpr (topZero_satisfies_fixed extract hd hm)

theorem topZero_satisfies_implTopZero (extract : History P → AltSeq P)
    (hd : DeterministicRule r) (hm : MinThree r) :
    CanonicalUniqueSpec_ImplTopZero r dir extract (fun _ t => IsTopZeroCanonical t = true) :=
  (spec_implTopZero_iff_iffTopZero r dir extract _).mpr (topZero_satisfies_iffTopZero extract hd hm)

theorem topZero_satisfies_layerExhaust (extract : History P → AltSeq P)
    (hd : DeterministicRule r) (hm : MinThree r) :
    CanonicalUniqueSpec_LayerExhaust r dir extract (fun _ t => IsTopZeroCanonical t = true) :=
  spec_layerExhaust_of_implTopZero (topZero_satisfies_implTopZero extract hd hm)

theorem topZero_satisfies_topProgress (extract : History P → AltSeq P)
    (hd : DeterministicRule r) (hm : MinThree r) :
    CanonicalUniqueSpec_TopProgress r dir extract (fun _ t => IsTopZeroCanonical t = true) :=
  spec_topProgress_of_layerExhaust (topZero_satisfies_layerExhaust extract hd hm)

/-- 对任意满足下界三（蕴含 `IsTopZeroCanonical`）的规范谓词，切点唯一性与塔相等无条件成立。 -/
theorem unique_of_implTopZero {canonical : LevelTower r dir base → Prop}
    (himpl : ∀ t, canonical t → IsTopZeroCanonical t = true)
    (a b : CanonicalDecomp r dir base canonical) :
    a.val.sameCuts b.val ∧ a = b := by
  have hsame := z2 a.val b.val (himpl a.val a.property.2) (himpl b.val b.property.2)
  exact ⟨hsame, Subtype.ext (levelTower_eq_of_sameCuts hsame)⟩

-- 三条现行规则在最强的写法四B（及由此推出的四A、三、二、一）上的实例
theorem carry_satisfies_all_five (extract : History P → AltSeq P) :
    CanonicalUniqueSpec_FixedTopZero (carryNineRule CarryNineParams.default) dir extract ∧
    CanonicalUniqueSpec_IffTopZero (carryNineRule CarryNineParams.default) dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_ImplTopZero (carryNineRule CarryNineParams.default) dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_LayerExhaust (carryNineRule CarryNineParams.default) dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_TopProgress (carryNineRule CarryNineParams.default) dir extract
      (fun _ t => IsTopZeroCanonical t = true) :=
  ⟨topZero_satisfies_fixed extract carry_det carry_minThree,
   topZero_satisfies_iffTopZero extract carry_det carry_minThree,
   topZero_satisfies_implTopZero extract carry_det carry_minThree,
   topZero_satisfies_layerExhaust extract carry_det carry_minThree,
   topZero_satisfies_topProgress extract carry_det carry_minThree⟩

theorem nocap_satisfies_all_five {A : Type} [LinearOrder A] (extract : History A → AltSeq A) :
    CanonicalUniqueSpec_FixedTopZero noCapRule dir extract ∧
    CanonicalUniqueSpec_IffTopZero noCapRule dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_ImplTopZero noCapRule dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_LayerExhaust noCapRule dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_TopProgress noCapRule dir extract
      (fun _ t => IsTopZeroCanonical t = true) :=
  ⟨topZero_satisfies_fixed extract nocap_det nocap_minThree,
   topZero_satisfies_iffTopZero extract nocap_det nocap_minThree,
   topZero_satisfies_implTopZero extract nocap_det nocap_minThree,
   topZero_satisfies_layerExhaust extract nocap_det nocap_minThree,
   topZero_satisfies_topProgress extract nocap_det nocap_minThree⟩

theorem sameLevel_carry_satisfies_all_five (extract : History P → AltSeq P) (d : Nat) :
    CanonicalUniqueSpec_FixedTopZero (sameLevelRule d (carryNineRule CarryNineParams.default)) dir extract ∧
    CanonicalUniqueSpec_IffTopZero (sameLevelRule d (carryNineRule CarryNineParams.default)) dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_ImplTopZero (sameLevelRule d (carryNineRule CarryNineParams.default)) dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_LayerExhaust (sameLevelRule d (carryNineRule CarryNineParams.default)) dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_TopProgress (sameLevelRule d (carryNineRule CarryNineParams.default)) dir extract
      (fun _ t => IsTopZeroCanonical t = true) :=
  ⟨topZero_satisfies_fixed extract (sameLevel_det d _ carry_det) (sameLevel_minThree d _ carry_minThree),
   topZero_satisfies_iffTopZero extract (sameLevel_det d _ carry_det) (sameLevel_minThree d _ carry_minThree),
   topZero_satisfies_implTopZero extract (sameLevel_det d _ carry_det) (sameLevel_minThree d _ carry_minThree),
   topZero_satisfies_layerExhaust extract (sameLevel_det d _ carry_det) (sameLevel_minThree d _ carry_minThree),
   topZero_satisfies_topProgress extract (sameLevel_det d _ carry_det) (sameLevel_minThree d _ carry_minThree)⟩

theorem sameLevel_nocap_satisfies_all_five {A : Type} [LinearOrder A]
    (extract : History A → AltSeq A) (d : Nat) :
    CanonicalUniqueSpec_FixedTopZero (sameLevelRule d noCapRule) dir extract ∧
    CanonicalUniqueSpec_IffTopZero (sameLevelRule d noCapRule) dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_ImplTopZero (sameLevelRule d noCapRule) dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_LayerExhaust (sameLevelRule d noCapRule) dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_TopProgress (sameLevelRule d noCapRule) dir extract
      (fun _ t => IsTopZeroCanonical t = true) :=
  ⟨topZero_satisfies_fixed extract (sameLevel_det d _ nocap_det) (sameLevel_minThree d _ nocap_minThree),
   topZero_satisfies_iffTopZero extract (sameLevel_det d _ nocap_det) (sameLevel_minThree d _ nocap_minThree),
   topZero_satisfies_implTopZero extract (sameLevel_det d _ nocap_det) (sameLevel_minThree d _ nocap_minThree),
   topZero_satisfies_layerExhaust extract (sameLevel_det d _ nocap_det) (sameLevel_minThree d _ nocap_minThree),
   topZero_satisfies_topProgress extract (sameLevel_det d _ nocap_det) (sameLevel_minThree d _ nocap_minThree)⟩

/-! ## 第六部分：排除平凡谓词的内核见证（含空抽取器边界说明） -/

/-- 若抽取器的像中存在从 0 起可成块的输入且规则满足接口律，则平凡谓词 `cuts = []` 被写法一（及更强的二、三、四A）排除。 -/
theorem trivial_empty_excluded_of_ends {rule : BlockRule.{u}} {dir : CoarseDirPolicy}
    {extract : History P → AltSeq P}
    (hlaws : InterfaceLaws rule) (h0 : History P)
    (hnonempty : rule.ends 0 (extract h0).items [] 0 ≠ []) :
    ¬ CanonicalUniqueSpec_TopProgress rule dir extract (fun _ t => t.cuts = []) := by
  intro hspec
  have hprog := (hspec hlaws).1 h0 (emptyTower rule dir (extract h0)) rfl
  unfold TopZeroExhaust emptyTower LevelTower.stages? LevelTower.cuts at hprog
  simp only [List.map_nil, realize, List.length_nil, Stage.bottom] at hprog
  exact hnonempty hprog

def bPos : AltSeq Nat := ⟨prices [0, 2, 0, 1, 0, 3, 2], by decide +kernel⟩
abbrev extractPos : History Nat → AltSeq Nat := fun _ => bPos

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem bPos_ends_nonempty_carry :
    (carryNineRule CarryNineParams.default).ends 0 bPos.items [] 0 ≠ [] := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem bPos_ends_nonempty_nocap :
    noCapRule.ends 0 bPos.items [] 0 ≠ [] := by
  decide +kernel

theorem bPos_ends_nonempty_sameLevel0 (sub : BlockRule.{0}) :
    (sameLevelRule 0 sub).ends 0 bPos.items [] 0 ≠ [] := by
  have h : (sameLevelRule 0 noCapRule).ends 0 bPos.items [] 0 ≠ [] := by decide +kernel
  have heq : (sameLevelRule 0 sub).ends 0 bPos.items [] 0 =
      (sameLevelRule 0 noCapRule).ends 0 bPos.items [] 0 := by
    simp [BlockRule.ends, sameLevelRule]
  rw [heq]; exact h

theorem trivial_empty_excluded_carry (dir : CoarseDirPolicy) :
    ¬ CanonicalUniqueSpec_TopProgress (carryNineRule CarryNineParams.default) dir extractPos
      (fun _ t => t.cuts = []) ∧
    ¬ CanonicalUniqueSpec_LayerExhaust (carryNineRule CarryNineParams.default) dir extractPos
      (fun _ t => t.cuts = []) ∧
    ¬ CanonicalUniqueSpec_ImplTopZero (carryNineRule CarryNineParams.default) dir extractPos
      (fun _ t => t.cuts = []) ∧
    ¬ CanonicalUniqueSpec_IffTopZero (carryNineRule CarryNineParams.default) dir extractPos
      (fun _ t => t.cuts = []) := by
  have h1 := trivial_empty_excluded_of_ends (dir := dir) (extract := extractPos)
    carryNine_default_interfaceLaws [] bPos_ends_nonempty_carry
  refine ⟨h1, fun h => h1 (spec_topProgress_of_layerExhaust h),
    fun h => h1 (spec_topProgress_of_layerExhaust (spec_layerExhaust_of_implTopZero h)),
    fun h => h1 (spec_topProgress_of_layerExhaust (spec_layerExhaust_of_implTopZero
      ((spec_implTopZero_iff_iffTopZero _ _ _ _).mpr h)))⟩

theorem trivial_empty_excluded_nocap (dir : CoarseDirPolicy) :
    ¬ CanonicalUniqueSpec_TopProgress noCapRule dir extractPos (fun _ t => t.cuts = []) ∧
    ¬ CanonicalUniqueSpec_LayerExhaust noCapRule dir extractPos (fun _ t => t.cuts = []) ∧
    ¬ CanonicalUniqueSpec_ImplTopZero noCapRule dir extractPos (fun _ t => t.cuts = []) ∧
    ¬ CanonicalUniqueSpec_IffTopZero noCapRule dir extractPos (fun _ t => t.cuts = []) := by
  have h1 := trivial_empty_excluded_of_ends (dir := dir) (extract := extractPos)
    nocap_interfaceLaws [] bPos_ends_nonempty_nocap
  refine ⟨h1, fun h => h1 (spec_topProgress_of_layerExhaust h),
    fun h => h1 (spec_topProgress_of_layerExhaust (spec_layerExhaust_of_implTopZero h)),
    fun h => h1 (spec_topProgress_of_layerExhaust (spec_layerExhaust_of_implTopZero
      ((spec_implTopZero_iff_iffTopZero _ _ _ _).mpr h)))⟩

theorem trivial_empty_excluded_sameLevel0 (dir : CoarseDirPolicy) (sub : BlockRule.{0}) :
    ¬ CanonicalUniqueSpec_TopProgress (sameLevelRule 0 sub) dir extractPos (fun _ t => t.cuts = []) ∧
    ¬ CanonicalUniqueSpec_LayerExhaust (sameLevelRule 0 sub) dir extractPos (fun _ t => t.cuts = []) ∧
    ¬ CanonicalUniqueSpec_ImplTopZero (sameLevelRule 0 sub) dir extractPos (fun _ t => t.cuts = []) ∧
    ¬ CanonicalUniqueSpec_IffTopZero (sameLevelRule 0 sub) dir extractPos (fun _ t => t.cuts = []) := by
  have h1 := trivial_empty_excluded_of_ends (dir := dir) (extract := extractPos)
    (sameLevel_zero_interfaceLaws sub) [] (bPos_ends_nonempty_sameLevel0 sub)
  refine ⟨h1, fun h => h1 (spec_topProgress_of_layerExhaust h),
    fun h => h1 (spec_topProgress_of_layerExhaust (spec_layerExhaust_of_implTopZero h)),
    fun h => h1 (spec_topProgress_of_layerExhaust (spec_layerExhaust_of_implTopZero
      ((spec_implTopZero_iff_iffTopZero _ _ _ _).mpr h)))⟩

/-- 写法四B 无自由 `canonical` 参数；在有起点 0 块尾的输入上，其唯一规范塔存在且必非空。 -/
theorem fixedTopZero_unique_nonempty_of_ends {rule : BlockRule.{u}} {dir : CoarseDirPolicy}
    {extract : History P → AltSeq P}
    (hspec : CanonicalUniqueSpec_FixedTopZero rule dir extract)
    (hlaws : InterfaceLaws rule) (h0 : History P)
    (hnonempty : rule.ends 0 (extract h0).items [] 0 ≠ []) :
    ∃ a : TopZeroDecomp rule dir (extract h0),
      a.val.cuts ≠ [] ∧ ∀ b : TopZeroDecomp rule dir (extract h0), a.val.sameCuts b.val := by
  obtain ⟨a, huniq⟩ := hspec hlaws h0
  refine ⟨a, ?_, huniq⟩
  intro hc
  have heq : a.val = emptyTower rule dir (extract h0) := levelTower_eq_of_sameCuts hc
  have htz : IsTopZeroCanonical (emptyTower rule dir (extract h0)) = true := heq ▸ a.property.2
  have hprog := topZeroExhaust_of_topZero _ htz
  unfold TopZeroExhaust emptyTower LevelTower.stages? LevelTower.cuts at hprog
  simp only [List.map_nil, realize, List.length_nil, Stage.bottom] at hprog
  exact hnonempty hprog

/-- 边界说明：若抽取器恒返回空底列，则 `t.cuts = []` 与 `IsTopZeroCanonical t = true` 外延等价，
因而仅对 `extractBase h` 量化的任一下界在退化空抽取器上都不区分两者。 -/
def emptyBase : AltSeq Nat := ⟨[], by simp⟩
def extractEmpty : History Nat → AltSeq Nat := fun _ => emptyBase

theorem trivial_empty_iff_topZero_on_emptyBase (r : BlockRule.{0}) (dir : CoarseDirPolicy)
    (t : LevelTower r dir emptyBase) :
    t.cuts = [] ↔ IsTopZeroCanonical t = true := by
  have hcuts : t.cuts = [] := by
    cases hrows : t.partition.rows with
    | nil => simp [LevelTower.cuts, hrows]
    | cons row rest =>
      exfalso
      have hreal := t.realized
      simp only [hrows, List.map_cons, realize] at hreal
      cases ha : (Stage.bottom emptyBase).ascend dir row.marks with
      | none => simp [ha] at hreal
      | some p =>
        obtain ⟨lc, up⟩ := p
        have hlen := (ascend_info (Stage.bottom emptyBase) row.marks lc up ha).1
        unfold Stage.ascend at ha
        split at ha
        · contradiction
        · rename_i hgood
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_lt,
            Bool.not_eq_false] at hgood
          have hsub : ∀ j ∈ row.marks, j ∈ (Stage.bottom emptyBase).raw := fun j hj =>
            by simpa using List.all_eq_true.mp hgood.2 j hj
          have hraw : (Stage.bottom emptyBase).raw = [0] := rfl
          -- row.marks has length >= 2 and strictly increasing, impossible inside [0]
          cases hm : row.marks with
          | nil => simp [hm] at hgood
          | cons a tl =>
            cases tl with
            | nil => simp [hm] at hgood
            | cons b tl2 =>
              have ha0 : a = 0 := by simpa [hraw] using hsub a (by simp [hm])
              have hb0 : b = 0 := by simpa [hraw] using hsub b (by simp [hm])
              have hch := row.increasing
              rw [hm] at hch
              have hab : a < b := List.isChain_cons_cons.mp hch |>.1
              omega
  have hempty_ends : r.ends 0 emptyBase.items [] 0 = [] := by
    by_contra hne
    obtain ⟨⟨j, sc⟩, hm⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨h1, h2, _⟩ := mem_ends r 0 emptyBase.items hm
    simp [emptyBase] at h2
    omega
  constructor
  · intro _
    have heq : t = emptyTower r dir emptyBase := levelTower_eq_of_sameCuts hcuts
    rw [heq]
    simp [emptyTower, IsTopZeroCanonical, LevelTower.stages?, LevelTower.cuts, realize,
      Stage.bottom, hempty_ends]
  · intro _; exact hcuts

/-! ## 第七部分：下界一、二、三之间的严格分离见证 -/

def mkOneRowTower (r : BlockRule.{0}) (dir : CoarseDirPolicy) (b : AltSeq Nat)
    (row : CutChain b.items.length)
    (hanch : row.anchoredZero)
    (hreal : (realize dir (Stage.bottom b) [row.marks]).isSome = true) :
    LevelTower r dir b :=
  ⟨⟨[row], by simp⟩, by intro x hx; simp at hx; subst hx; exact hanch, hreal⟩

-- 分离见证 1（区分写法一 vs 写法二）：6 段输入 b6，同级别 0 下仅切首块 [[0, 3]]
def b6 : AltSeq Nat := ⟨prices [0, 2, 0, 2, 0, 2, 0], by decide +kernel⟩
abbrev extractB6 : History Nat → AltSeq Nat := fun _ => b6
def rowB6One : CutChain b6.items.length := ⟨[0, 3], by decide +kernel, by decide +kernel, by decide +kernel⟩
def tB6One : LevelTower (sameLevelRule 0 noCapRule) .firstSegment b6 :=
  mkOneRowTower (sameLevelRule 0 noCapRule) .firstSegment b6 rowB6One (by decide +kernel) (by decide +kernel)

/-- 仅切首块谓词 `cuts = [[0, 3]]` 在 `sameLevelRule 0` + `b6` 上通过写法一，
但被写法二（以及写法三、四A）拒绝。 -/
theorem sep_topProgress_allows_oneBlock :
    CanonicalUniqueSpec_TopProgress (sameLevelRule 0 noCapRule) .firstSegment extractB6
      (fun _ t => t.cuts = [[0, 3]]) := by
  intro _laws
  refine ⟨?_, ?_⟩
  · intro h t hc
    have heq : t = tB6One := levelTower_eq_of_sameCuts hc
    rw [heq]
    unfold TopZeroExhaust tB6One mkOneRowTower LevelTower.stages? LevelTower.cuts rowB6One
    change match realize .firstSegment (Stage.bottom b6) [[0, 3]] with
      | none => False
      | some (levels, top) => (sameLevelRule 0 noCapRule).ends levels.length top.items [] 0 = []
    have hr : (realize .firstSegment (Stage.bottom b6) [[0, 3]]).map (fun p => p.1.length) = some 1 := by
      decide +kernel
    cases hst : realize .firstSegment (Stage.bottom b6) [[0, 3]] with
    | none => simp [hst] at hr
    | some pair =>
      obtain ⟨lv, top⟩ := pair
      rw [hst] at hr
      simp only [Option.map_some, Option.some.injEq] at hr
      dsimp only
      rw [hr]
      change (sameLevelRule 0 noCapRule).ends 1 top.items [] 0 = []
      unfold BlockRule.ends
      apply List.filterMap_eq_nil_iff.mpr
      intro j _
      split <;> simp [sameLevelRule]
  · intro h
    have hv : ValidDecomp tB6One = true := by decide +kernel
    exact ⟨⟨tB6One, hv, rfl⟩, fun b => b.property.2.symm⟩

theorem sep_layerExhaust_rejects_oneBlock :
    ¬ CanonicalUniqueSpec_LayerExhaust (sameLevelRule 0 noCapRule) .firstSegment extractB6
      (fun _ t => t.cuts = [[0, 3]]) := by
  intro hspec
  have hl := (hspec (sameLevel_zero_interfaceLaws noCapRule)).1 [] tB6One rfl
  unfold LayerExhaustive at hl
  have hst : ∃ up, tB6One.stages? = some ([(Stage.bottom b6, [0, 3])], up) := by
    cases ha : (Stage.bottom b6).ascend .firstSegment [0, 3] with
    | none =>
      have hreal := tB6One.realized
      simp [tB6One, mkOneRowTower, rowB6One, realize, ha] at hreal
    | some p =>
      obtain ⟨lc, up⟩ := p
      have hlc : lc = [0, 3] := by
        have hcheck : ((Stage.bottom b6).ascend .firstSegment [0, 3]).map Prod.fst = some [0, 3] := by
          decide +kernel
        rw [ha] at hcheck
        simpa using hcheck
      subst hlc
      exact ⟨up, by simp [tB6One, mkOneRowTower, rowB6One, LevelTower.stages?, LevelTower.cuts, realize, ha]⟩
  obtain ⟨up, hst_eq⟩ := hst
  rw [hst_eq] at hl
  have h0 := hl.1 ((Stage.bottom b6, [0, 3]), 0) (by simp)
  dsimp only [List.reverse] at h0
  have hne : (sameLevelRule 0 noCapRule).ends 0 (Stage.bottom b6).items [0] 3 ≠ [] := by
    decide +kernel
  exact hne h0

-- 分离见证 2（区分写法二 vs 写法三）：8 段输入 bNonPref，默认九段下切非占优块 [[0, 5]]（0 分 < 2 分）
def bNonPref : AltSeq Nat := ⟨prices [0, 4, 2, 5, 3, 6, 5, 7, 5], by decide +kernel⟩
abbrev extractNonPref : History Nat → AltSeq Nat := fun _ => bNonPref
def rowNP5 : CutChain bNonPref.items.length := ⟨[0, 5], by decide +kernel, by decide +kernel, by decide +kernel⟩
def tNP5 : LevelTower D .firstSegment bNonPref :=
  mkOneRowTower D .firstSegment bNonPref rowNP5 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem bNonPref_ends_check :
    D.ends 0 bNonPref.items [] 0 = [(5, 0), (8, 2)] ∧
    D.ends 0 bNonPref.items [0] 5 = [] ∧
    ValidDecomp tNP5 = true ∧
    IsTopZeroCanonical tNP5 = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem sep_layerExhaust_allows_nonPref :
    CanonicalUniqueSpec_LayerExhaust D .firstSegment extractNonPref
      (fun _ t => t.cuts = [[0, 5]]) := by
  intro _laws
  refine ⟨?_, ?_⟩
  · intro h t hc
    have heq : t = tNP5 := levelTower_eq_of_sameCuts hc
    rw [heq]
    unfold LayerExhaustive
    cases ha : (Stage.bottom bNonPref).ascend .firstSegment [0, 5] with
    | none =>
      have hreal := tNP5.realized
      simp [tNP5, mkOneRowTower, rowNP5, realize, ha] at hreal
    | some p =>
      obtain ⟨lc, up⟩ := p
      have hlc : lc = [0, 5] := by
        have hcheck : ((Stage.bottom bNonPref).ascend .firstSegment [0, 5]).map Prod.fst = some [0, 5] := by
          decide +kernel
        rw [ha] at hcheck
        simpa using hcheck
      subst hlc
      have hst : tNP5.stages? = some ([(Stage.bottom bNonPref, [0, 5])], up) := by
        simp [tNP5, mkOneRowTower, rowNP5, LevelTower.stages?, LevelTower.cuts, realize, ha]
      rw [hst]
      constructor
      · intro entry hmem
        simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_singleton] at hmem
        subst hmem
        exact bNonPref_ends_check.2.1
      · -- up has length 1, so D.ends 1 up.items [] 0 = [] (minThree requires 3 segments)
        have hlen1 : up.items.length = 1 := by
          have hcheck : ((Stage.bottom bNonPref).ascend .firstSegment [0, 5]).map (fun q => q.2.items.length) = some 1 := by
            decide +kernel
          rw [ha] at hcheck
          simpa using hcheck
        by_contra hne
        obtain ⟨⟨j, sc⟩, hm⟩ := List.exists_mem_of_ne_nil _ hne
        obtain ⟨_, hjb, hr⟩ := mem_ends D 1 up.items hm
        have h3 := carry_minThree 1 up.items [] 0 j sc hr
        omega
  · intro h
    exact ⟨⟨tNP5, bNonPref_ends_check.2.2.1, rfl⟩, fun b => b.property.2.symm⟩

theorem sep_implTopZero_rejects_nonPref :
    ¬ CanonicalUniqueSpec_ImplTopZero D .firstSegment extractNonPref
      (fun _ t => t.cuts = [[0, 5]]) := by
  intro hspec
  have htz := (hspec carryNine_default_interfaceLaws).1 [] tNP5 rfl
  rw [bNonPref_ends_check.2.2.2] at htz
  contradiction

/-! ## 第八部分：现行 IsLocalCanonical 对五种写法的状态 -/

/-- 现行 `IsLocalCanonical` 满足写法一、二、三的下界子句（由 `z1` 推出）。 -/
theorem localCanonical_satisfies_lowerBounds_1_2_3 (t : LevelTower r dir base)
    (h : IsLocalCanonical t = true) :
    IsTopZeroCanonical t = true ∧ LayerExhaustive t ∧ TopZeroExhaust t :=
  let htz := z1 t h
  ⟨htz, layerExhaustive_of_topZero t htz, topZeroExhaust_of_topZero t htz⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- 现行 `IsLocalCanonical` 不满足写法四A 的充要方向（三例内核见证：空塔满足 `IsTopZeroCanonical` 但不满足 `IsLocalCanonical`）。 -/
theorem localCanonical_not_iff_topZero :
    (IsTopZeroCanonical (emptyTower D .firstSegment bC) = true ∧
      IsLocalCanonical (emptyTower D .firstSegment bC) = false) ∧
    (IsTopZeroCanonical (emptyTower noCapRule .firstSegment bN) = true ∧
      IsLocalCanonical (emptyTower noCapRule .firstSegment bN) = false) ∧
    (IsTopZeroCanonical (emptyTower (sameLevelRule 0 noCapRule) .firstSegment bS) = true ∧
      IsLocalCanonical (emptyTower (sameLevelRule 0 noCapRule) .firstSegment bS) = false) := by
  decide +kernel

/-- 现行 `IsLocalCanonical` 在三条规则上均不满足现行 `CanonicalUniqueSpec`（因而也不满足写法一、二、三、四A）。
此处利用已证的 `InterfaceLaws` 闭环否定整个蕴含式。 -/
theorem localCanonical_fails_specs_carry (dir : CoarseDirPolicy) :
    ¬ CanonicalUniqueSpec D dir (fun _ => bC) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_TopProgress D dir (fun _ => bC) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_LayerExhaust D dir (fun _ => bC) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_ImplTopZero D dir (fun _ => bC) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_IffTopZero D dir (fun _ => bC) (fun _ t => IsLocalCanonical t = true) := by
  have hcur : ¬ CanonicalUniqueSpec D dir (fun _ => bC) (fun _ t => IsLocalCanonical t = true) := by
    intro hspec
    obtain ⟨a, _⟩ := hspec carryNine_default_interfaceLaws []
    exact missing_C dir ⟨a⟩
  refine ⟨hcur,
    fun h => hcur (spec_current_of_topProgress h),
    fun h => hcur (spec_current_of_topProgress (spec_topProgress_of_layerExhaust h)),
    fun h => hcur (spec_current_of_topProgress (spec_topProgress_of_layerExhaust (spec_layerExhaust_of_implTopZero h))),
    fun h => hcur (spec_current_of_topProgress (spec_topProgress_of_layerExhaust (spec_layerExhaust_of_implTopZero
      ((spec_implTopZero_iff_iffTopZero _ _ _ _).mpr h))))⟩

theorem localCanonical_fails_specs_nocap (dir : CoarseDirPolicy) :
    ¬ CanonicalUniqueSpec noCapRule dir (fun _ => bN) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_TopProgress noCapRule dir (fun _ => bN) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_LayerExhaust noCapRule dir (fun _ => bN) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_ImplTopZero noCapRule dir (fun _ => bN) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_IffTopZero noCapRule dir (fun _ => bN) (fun _ t => IsLocalCanonical t = true) := by
  have hcur : ¬ CanonicalUniqueSpec noCapRule dir (fun _ => bN) (fun _ t => IsLocalCanonical t = true) := by
    intro hspec
    obtain ⟨a, _⟩ := hspec nocap_interfaceLaws []
    exact missing_N dir ⟨a⟩
  refine ⟨hcur,
    fun h => hcur (spec_current_of_topProgress h),
    fun h => hcur (spec_current_of_topProgress (spec_topProgress_of_layerExhaust h)),
    fun h => hcur (spec_current_of_topProgress (spec_topProgress_of_layerExhaust (spec_layerExhaust_of_implTopZero h))),
    fun h => hcur (spec_current_of_topProgress (spec_topProgress_of_layerExhaust (spec_layerExhaust_of_implTopZero
      ((spec_implTopZero_iff_iffTopZero _ _ _ _).mpr h))))⟩

theorem localCanonical_fails_specs_sameLevel0 (dir : CoarseDirPolicy) (sub : BlockRule.{0}) :
    ¬ CanonicalUniqueSpec (sameLevelRule 0 sub) dir (fun _ => bS) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_TopProgress (sameLevelRule 0 sub) dir (fun _ => bS) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_LayerExhaust (sameLevelRule 0 sub) dir (fun _ => bS) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_ImplTopZero (sameLevelRule 0 sub) dir (fun _ => bS) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_IffTopZero (sameLevelRule 0 sub) dir (fun _ => bS) (fun _ t => IsLocalCanonical t = true) := by
  have hmiss : ¬ Nonempty (LocalCanonicalDecomp (sameLevelRule 0 sub) dir bS) := by
    have heq0 : (sameLevelRule 0 sub).ends 0 bS.items [] 0 = (sameLevelRule 0 noCapRule).ends 0 bS.items [] 0 := by
      simp [BlockRule.ends, sameLevelRule]
    have heq1 : (sameLevelRule 0 sub).ends 0 bS.items [] 1 = (sameLevelRule 0 noCapRule).ends 0 bS.items [] 1 := by
      simp [BlockRule.ends, sameLevelRule]
    exact badTop_empty (i := 1) ⟨heq0.trans (by decide +kernel), by decide +kernel, by rw [heq1]; decide +kernel⟩ dir
  have hcur : ¬ CanonicalUniqueSpec (sameLevelRule 0 sub) dir (fun _ => bS) (fun _ t => IsLocalCanonical t = true) := by
    intro hspec
    obtain ⟨a, _⟩ := hspec (sameLevel_zero_interfaceLaws sub) []
    exact hmiss ⟨a⟩
  refine ⟨hcur,
    fun h => hcur (spec_current_of_topProgress h),
    fun h => hcur (spec_current_of_topProgress (spec_topProgress_of_layerExhaust h)),
    fun h => hcur (spec_current_of_topProgress (spec_topProgress_of_layerExhaust (spec_layerExhaust_of_implTopZero h))),
    fun h => hcur (spec_current_of_topProgress (spec_topProgress_of_layerExhaust (spec_layerExhaust_of_implTopZero
      ((spec_implTopZero_iff_iffTopZero _ _ _ _).mpr h))))⟩

#print axioms levelTower_eq_of_sameCuts
#print axioms topZeroDecomp_eq_of_sameCuts
#print axioms validDecomp_of_topZero
#print axioms canonicalUniqueSpec_trivial_empty
#print axioms layerExhaustive_of_topZero
#print axioms topZeroExhaust_of_topZero
#print axioms spec_implTopZero_iff_iffTopZero
#print axioms spec_iffTopZero_iff_fixed
#print axioms topZero_satisfies_fixed
#print axioms topZero_satisfies_iffTopZero
#print axioms topZero_satisfies_implTopZero
#print axioms topZero_satisfies_layerExhaust
#print axioms topZero_satisfies_topProgress
#print axioms unique_of_implTopZero
#print axioms carry_satisfies_all_five
#print axioms nocap_satisfies_all_five
#print axioms sameLevel_carry_satisfies_all_five
#print axioms sameLevel_nocap_satisfies_all_five
#print axioms trivial_empty_excluded_of_ends
#print axioms trivial_empty_excluded_carry
#print axioms trivial_empty_excluded_nocap
#print axioms trivial_empty_excluded_sameLevel0
#print axioms fixedTopZero_unique_nonempty_of_ends
#print axioms trivial_empty_iff_topZero_on_emptyBase
#print axioms sep_topProgress_allows_oneBlock
#print axioms sep_layerExhaust_rejects_oneBlock
#print axioms sep_layerExhaust_allows_nonPref
#print axioms sep_implTopZero_rejects_nonPref
#print axioms localCanonical_satisfies_lowerBounds_1_2_3
#print axioms localCanonical_not_iff_topZero
#print axioms localCanonical_fails_specs_carry
#print axioms localCanonical_fails_specs_nocap
#print axioms localCanonical_fails_specs_sameLevel0

end PreTower.LowerBound
