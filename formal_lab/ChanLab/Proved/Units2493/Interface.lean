module

public import Chan.Proofs.CanonicalTowerBase
public import Chan.Proofs.InterfaceLaws

/-!
# 票 #2493 第 3 项：双类上层单元规则接口（含中枢块 + 连接单元）与规范塔基础

本模块给出「上层单元分两种」（票面丙方案）的形式化接口与一般存在唯一性基础：
1. 单元种类 `UnitKind`（`.center` 含中枢块、`.conn` 连接单元）与单元边 `UnitEdge`；
2. 单元规则接口 `UnitRule`、`ends`、`preferred`、规则级唯一占优 `DeterministicUnitRule`；
3. 主干五项接口律在新接口下的对应 `UnitInterfaceLaws`（边界、按种类分拆的成核/无核律、
   序嵌入不变、镜像对偶不变、已确认前缀稳定）；
4. 单元切点链 `UnitChain`、嵌套单元切点 `NestedUnitCuts`、阶段与塔 `UnitLevelTower`；
5. 两种局部规范塔口径的一般存在唯一性（含塔对象外延相等）：
   - 口径一（`IsLocalCanonicalD1`）：升层要求含至少一个 `.center` 单元，顶层自 0 行走不含 `.center`；
   - 口径二（`IsLocalCanonicalD2`）：沿用主干「顶层只查起点 0 无候选」`r.ends k top.items [] 0 = []`，
     以规则级 `HasCenterIfNonEmpty` 保证每层严格缩长；
6. 供设计一与设计二复用的几何与前缀不变性引理（`extRun_prefix_of_lt`、`breaksWithLeaveConn`、
   `firstOnlineBreakLeave?` 等）。
-/

namespace ChanExplore.Units2493

@[expose] public section

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws

universe u

section UnitCore

/-- 单元种类：含中枢的块与不含中枢的连接单元。 -/
inductive UnitKind where
  | center
  | conn
  deriving DecidableEq, Repr

/-- 左闭右开单元边 `[start, stop)` 及其种类。 -/
structure UnitEdge where
  start : Nat
  stop : Nat
  kind : UnitKind
  deriving DecidableEq, Repr

/-- 双类单元规则接口：读入层深、段列、逆序既往单元历史、候选起止与种类，输出优先级与确认标志。 -/
structure UnitRule where
  rank : {P : Type u} → [LinearOrder P] →
    Nat → List (Seg P) → List UnitEdge → Nat → Nat → UnitKind → Option Nat
  confirmed : {P : Type u} → [LinearOrder P] →
    Nat → List (Seg P) → List UnitEdge → Nat → Nat → UnitKind → Bool

variable {P Q : Type u} [LinearOrder P] [LinearOrder Q]

/-- 单元粗化：复用主干 `BlockRule.coarsen`。对单段连接单元 `[i, i+1)` 恒等于原段本身。 -/
def coarsenUnit (xs : List (Seg P)) (i j : Nat) (_kd : UnitKind)
    (dir : CoarseDirPolicy) : Option (Seg P) :=
  BlockRule.coarsen xs i j dir

/-- 单段连接单元粗化恒等定理。 -/
theorem coarsenUnit_singleton (xs : List (Seg P)) (i : Nat) (hi : i < xs.length) (kd : UnitKind) :
    coarsenUnit xs i (i + 1) kd .firstSegment = some (xs[i]'hi) := by
  unfold coarsenUnit BlockRule.coarsen
  have hij : i < i + 1 ∧ i + 1 ≤ xs.length := ⟨by omega, by omega⟩
  simp only [hij, and_self, ↓reduceIte]
  have hex : xs.extract i (i + 1) = [xs[i]'hi] := by
    apply List.ext_getElem
    · simp [List.extract]; omega
    · intro n hn _
      have hn0 : n = 0 := by simp [List.extract] at hn; omega
      subst hn0
      simp [List.extract]
  rw [hex]
  rfl

/-- 区间 `[i, j)` 内不存在任何可成核连续三段窗口。长度 `< 3` 时恒真。 -/
def noSeedInside (xs : List (Seg P)) (i j : Nat) : Bool :=
  if i + 3 ≤ j then
    (List.range (j - i - 2)).all (fun n => !CanSeedCenter xs (i + n))
  else true

/-- 区间 `[i, j)` 内存在至少一个可成核连续三段窗口且长度 `≥ 3`。 -/
def hasSeedInside (xs : List (Seg P)) (i j : Nat) : Bool :=
  decide (i + 3 ≤ j) &&
    (List.range (j - i - 2)).any (fun n => CanSeedCenter xs (i + n))

/-- 穷举局部上下文中边界内全部合法候选 `(stop, kind, score)`。 -/
def UnitRule.ends (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List UnitEdge) (i : Nat) : List (Nat × UnitKind × Nat) :=
  (List.range (xs.length + 1)).flatMap fun j =>
    if i < j then
      [UnitKind.center, UnitKind.conn].filterMap fun kd =>
        (r.rank k xs past i j kd).map fun sc => (j, kd, sc)
    else []

/-- 候选 `(j, kd)` 在当前起点取最大优先级。 -/
def UnitRule.preferred (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List UnitEdge) (i j : Nat) (kd : UnitKind) : Bool :=
  match r.rank k xs past i j kd with
  | none => false
  | some sc =>
    decide (i < j ∧ j ≤ xs.length) &&
      (r.ends k xs past i).all (fun p => decide (p.2.2 ≤ sc))

/-- 规则级唯一占优：只要存在合法候选，恰有一个 `(stop, kind)` 取最大优先级。 -/
def DeterministicUnitRule (r : UnitRule.{u}) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A))
    (past : List UnitEdge) (i : Nat),
    let es := r.ends k xs past i
    es ≠ [] → (es.filter fun p => r.preferred k xs past i p.1 p.2.1).length = 1

/-- 按种类给出的最小步长下界：中枢块至少 3 段，连接单元至少 1 段。 -/
def UnitMinBounds (r : UnitRule.{u}) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A))
    (past : List UnitEdge) (i j sc : Nat) (kd : UnitKind),
    r.rank k xs past i j kd = some sc →
      match kd with
      | .center => i + 3 ≤ j
      | .conn => i + 1 ≤ j

/-- 五项新接口律的逐点布尔判定。 -/
def checkStageUnitInterfaceLaws (r : UnitRule.{u}) (k : Nat) (xs ys : List (Seg P))
    (f : OrderEmb P Q) (past : List UnitEdge) (i j : Nat) (kd : UnitKind) : Bool :=
  let score := r.rank k xs past i j kd
  let conf := r.confirmed k xs past i j kd
  let contracts := !score.isSome || decide (i < j ∧ j ≤ xs.length)
  let kindValid := !score.isSome ||
    match kd with
    | .center => hasSeedInside xs i j
    | .conn => decide (i + 1 ≤ j) && noSeedInside xs i j
  let mapped := xs.map (Seg.mapEmb f)
  let mirrored := xs.map dualSeg
  let orderInv := decide (r.rank k mapped past i j kd = score) &&
    decide (r.confirmed k mapped past i j kd = conf)
  let mirrorInv := decide (r.rank k mirrored past i j kd = score) &&
    decide (r.confirmed k mirrored past i j kd = conf)
  let stable := !conf || !(xs.isPrefixOf ys) ||
    (score.isSome && r.preferred k xs past i j kd &&
      decide (r.rank k ys past i j kd = score) && r.preferred k ys past i j kd &&
      r.confirmed k ys past i j kd)
  contracts && kindValid && orderInv && mirrorInv && stable

/-- 双类单元规则的全称五项接口律。 -/
def UnitInterfaceLaws (r : UnitRule.{u}) : Prop :=
  ∀ {A B : Type u} [LinearOrder A] [LinearOrder B] (k : Nat)
    (xs ys : List (Seg A)) (f : OrderEmb A B) (past : List UnitEdge) (i j : Nat) (kd : UnitKind),
    checkStageUnitInterfaceLaws r k xs ys f past i j kd = true

/-- 接口律 1：边界合约（原样保留）。 -/
def ULawContracts (r : UnitRule.{u}) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A))
    (past : List UnitEdge) (i j : Nat) (kd : UnitKind),
    (r.rank k xs past i j kd).isSome = true → i < j ∧ j ≤ xs.length

/-- 接口律 2：按种类分拆的成核/无核律（`.center` 须 ≥ 3 且含核，`.conn` 须 ≥ 1 且内部无核）。 -/
def ULawKindValid (r : UnitRule.{u}) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A))
    (past : List UnitEdge) (i j : Nat) (kd : UnitKind),
    (r.rank k xs past i j kd).isSome = true →
      match kd with
      | .center => hasSeedInside xs i j = true
      | .conn => i + 1 ≤ j ∧ noSeedInside xs i j = true

/-- 接口律 3：序嵌入不变（原样保留）。 -/
def ULawOrderInvariant (r : UnitRule.{u}) : Prop :=
  ∀ {A B : Type u} [LinearOrder A] [LinearOrder B] (k : Nat) (xs : List (Seg A))
    (f : OrderEmb A B) (past : List UnitEdge) (i j : Nat) (kd : UnitKind),
    r.rank k (xs.map (Seg.mapEmb f)) past i j kd = r.rank k xs past i j kd ∧
    r.confirmed k (xs.map (Seg.mapEmb f)) past i j kd = r.confirmed k xs past i j kd

/-- 接口律 4：镜像对偶不变（原样保留）。 -/
def ULawMirrorInvariant (r : UnitRule.{u}) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A))
    (past : List UnitEdge) (i j : Nat) (kd : UnitKind),
    r.rank k (xs.map dualSeg) past i j kd = r.rank k xs past i j kd ∧
    r.confirmed k (xs.map dualSeg) past i j kd = r.confirmed k xs past i j kd

/-- 接口律 5：已确认前缀稳定（结构不变，带入 `kind`）。 -/
def ULawStable (r : UnitRule.{u}) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs ys : List (Seg A))
    (past : List UnitEdge) (i j : Nat) (kd : UnitKind),
    r.confirmed k xs past i j kd = true → xs <+: ys →
      (r.rank k xs past i j kd).isSome = true ∧
      r.preferred k xs past i j kd = true ∧
      r.rank k ys past i j kd = r.rank k xs past i j kd ∧
      r.preferred k ys past i j kd = true ∧
      r.confirmed k ys past i j kd = true

/-- 五项分拆子句合取推出 `UnitInterfaceLaws`。 -/
theorem unitInterfaceLaws_of_clauses {r : UnitRule.{u}}
    (hc : ULawContracts r) (hk : ULawKindValid r)
    (ho : ULawOrderInvariant r) (hm : ULawMirrorInvariant r) (hst : ULawStable r) :
    UnitInterfaceLaws r := by
  intro A B _ _ k xs ys f past i j kd
  unfold checkStageUnitInterfaceLaws
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · cases hr : (r.rank k xs past i j kd).isSome with
    | false => exact Or.inl rfl
    | true => exact Or.inr (hc k xs past i j kd hr)
  · cases hr : (r.rank k xs past i j kd).isSome with
    | false => exact Or.inl rfl
    | true =>
      right
      have hkv := hk k xs past i j kd hr
      cases kd with
      | center => exact hkv
      | conn => exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hkv.1, hkv.2⟩
  · exact ho k xs f past i j kd
  · exact hm k xs past i j kd
  · cases hcf : r.confirmed k xs past i j kd with
    | false => exact Or.inl (Or.inl rfl)
    | true =>
      cases hpf : xs.isPrefixOf ys with
      | false => exact Or.inl (Or.inr rfl)
      | true =>
        have hpre : xs <+: ys := List.isPrefixOf_iff_prefix.mp hpf
        obtain ⟨a, b, c, d, e⟩ := hst k xs ys past i j kd hcf hpre
        exact Or.inr ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩

/-- `ULawKindValid` 直接蕴含 `UnitMinBounds`。 -/
theorem unitMinBounds_of_kindValid {r : UnitRule.{u}} (hk : ULawKindValid r) :
    UnitMinBounds r := by
  intro A _ k xs past i j sc kd hr
  have hkv := hk k xs past i j kd (by simp [hr])
  cases kd with
  | center =>
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp hkv).1
  | conn =>
    exact hkv.1

end UnitCore

section UnitWalkAndDet

variable {P : Type u} [LinearOrder P]

/-- 局部上下文中全部占优的 `(stop, kind)` 列表。 -/
def winnersUnit (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List UnitEdge) (i : Nat) : List (Nat × UnitKind) :=
  ((r.ends k xs past i).filter fun q => r.preferred k xs past i q.1 q.2.1).map fun q => (q.1, q.2.1)

theorem mem_ends_unit (r : UnitRule.{u}) {k : Nat} {xs : List (Seg P)} {past : List UnitEdge}
    {i j sc : Nat} {kd : UnitKind} (h : (j, kd, sc) ∈ r.ends k xs past i) :
    i < j ∧ j ≤ xs.length ∧ r.rank k xs past i j kd = some sc := by
  unfold UnitRule.ends at h
  obtain ⟨n, hn, hm⟩ := List.mem_flatMap.mp h
  have hnle : n ≤ xs.length := by have := List.mem_range.mp hn; omega
  split at hm
  · rename_i hilt
    obtain ⟨kd', _, hkd⟩ := List.mem_filterMap.mp hm
    cases hrank : r.rank k xs past i n kd' with
    | none => simp [hrank] at hkd
    | some v =>
      simp [hrank] at hkd
      obtain ⟨rfl, rfl, rfl⟩ := hkd
      exact ⟨hilt, hnle, hrank⟩
  · simp at hm

theorem ranked_mem_unit (r : UnitRule.{u}) {k : Nat} {xs : List (Seg P)} {past : List UnitEdge}
    {i j sc : Nat} {kd : UnitKind} (hij : i < j) (hj : j ≤ xs.length)
    (hr : r.rank k xs past i j kd = some sc) :
    (j, kd, sc) ∈ r.ends k xs past i := by
  unfold UnitRule.ends
  apply List.mem_flatMap.mpr
  refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
  simp only [hij, ↓reduceIte]
  apply List.mem_filterMap.mpr
  refine ⟨kd, by cases kd <;> simp, by simp [hr]⟩

theorem pref_info_unit (r : UnitRule.{u}) {k : Nat} {xs : List (Seg P)} {past : List UnitEdge}
    {i j : Nat} {kd : UnitKind} (h : r.preferred k xs past i j kd = true) :
    ∃ sc, r.rank k xs past i j kd = some sc ∧ i < j ∧ j ≤ xs.length ∧
      ∀ e ∈ r.ends k xs past i, e.2.2 ≤ sc := by
  unfold UnitRule.preferred at h
  cases hr : r.rank k xs past i j kd with
  | none => simp [hr] at h
  | some sc =>
    simp [hr] at h
    exact ⟨sc, rfl, h.1.1, h.1.2, fun ⟨a, b, c⟩ hm => h.2 a b c hm⟩

theorem ends_unit_nodup_key (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List UnitEdge) (i : Nat) :
    ((r.ends k xs past i).map fun p => (p.1, p.2.1)).Nodup := by
  unfold UnitRule.ends
  rw [List.map_flatMap]
  apply List.nodup_flatMap.mpr
  refine ⟨?_, ?_⟩
  · intro j _
    split
    · have hsub : ∀ l : List UnitKind, l.Nodup →
          ((l.filterMap fun kd => (r.rank k xs past i j kd).map fun sc => (j, kd, sc)).map
            fun p => (p.1, p.2.1)).Nodup := by
        intro l hnd
        induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.filterMap_cons]
          have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
          cases hrank : r.rank k xs past i j a with
          | none => exact ih hnd'
          | some sc =>
            simp only [Option.map_some, List.map_cons, List.nodup_cons]
            refine ⟨?_, ih hnd'⟩
            intro hm
            obtain ⟨⟨j', kd', sc'⟩, hfm, heq⟩ := List.mem_map.mp hm
            obtain ⟨kd'', hmem'', hmap⟩ := List.mem_filterMap.mp hfm
            cases hrank' : r.rank k xs past i j kd'' with
            | none => simp [hrank'] at hmap
            | some sc'' =>
              simp [hrank'] at hmap
              obtain ⟨rfl, rfl, rfl⟩ := hmap
              simp at heq
              exact hnot (heq.symm ▸ hmem'')
      exact hsub [UnitKind.center, UnitKind.conn] (by decide)
    · simp
  · apply List.Pairwise.imp (fun {a b} hab => ?_) List.pairwise_lt_range
    intro x hxa hxb
    dsimp only at hxa hxb
    split at hxa
    · split at hxb
      · obtain ⟨⟨j1, kd1, sc1⟩, hm1, rfl⟩ := List.mem_map.mp hxa
        obtain ⟨⟨j2, kd2, sc2⟩, hm2, heq⟩ := List.mem_map.mp hxb
        obtain ⟨k1, _, hk1⟩ := List.mem_filterMap.mp hm1
        obtain ⟨k2, _, hk2⟩ := List.mem_filterMap.mp hm2
        cases h1 : r.rank k xs past i a k1 with
        | none => simp [h1] at hk1
        | some s1 =>
          cases h2 : r.rank k xs past i b k2 with
          | none => simp [h2] at hk2
          | some s2 =>
            simp [h1] at hk1; simp [h2] at hk2
            obtain ⟨rfl, rfl, rfl⟩ := hk1
            obtain ⟨rfl, rfl, rfl⟩ := hk2
            simp at heq
            omega
      · simp at hxb
    · simp at hxa

/-- 若局部占优 `(j, kd)` 唯一，则非空候选集恰有一个占优项。 -/
theorem det_at_unit (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List UnitEdge) (i : Nat)
    (hu : ∀ j1 k1 j2 k2, r.preferred k xs past i j1 k1 = true →
      r.preferred k xs past i j2 k2 = true → j1 = j2 ∧ k1 = k2)
    (hn : r.ends k xs past i ≠ []) :
    ((r.ends k xs past i).filter fun e => r.preferred k xs past i e.1 e.2.1).length = 1 := by
  let es := r.ends k xs past i
  let ws := es.filter fun e => r.preferred k xs past i e.1 e.2.1
  have sn : (es.map fun p => p.2.2) ≠ [] := by simpa [es] using hn
  let mx := (es.map fun p => p.2.2).max sn
  have hm : mx ∈ es.map fun p => p.2.2 := List.max_mem sn
  obtain ⟨⟨j, kd, sc⟩, he, hsc⟩ := List.mem_map.mp hm
  change sc = mx at hsc
  obtain ⟨lo, hi, hr⟩ := mem_ends_unit r he
  have pref : r.preferred k xs past i j kd = true := by
    simp only [UnitRule.preferred, hr, lo, hi, and_self, decide_true, Bool.true_and]
    apply List.all_eq_true.mpr
    intro e hmem
    exact decide_eq_true (hsc ▸ List.le_max_of_mem (List.mem_map_of_mem (f := fun p => p.2.2) hmem))
  have non : (j, kd, sc) ∈ ws := List.mem_filter.mpr ⟨he, pref⟩
  have hnd : (ws.map fun p => (p.1, p.2.1)).Nodup := by
    have hsub : ws.Sublist es := List.filter_sublist
    exact (ends_unit_nodup_key r k xs past i).sublist (hsub.map _)
  change ws.length = 1
  cases ew : ws with
  | nil => simp [ew] at non
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b rest =>
      have ha : a ∈ ws := by simp [ew]
      have hb : b ∈ ws := by simp [ew]
      have hpa := (List.mem_filter.mp ha).2
      have hpb := (List.mem_filter.mp hb).2
      have heq := hu a.1 a.2.1 b.1 b.2.1 hpa hpb
      rw [ew] at hnd
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hmem_b : (a.1, a.2.1) ∈ (b.1, b.2.1) :: rest.map (fun p => (p.1, p.2.1)) := by
        rw [heq.1, heq.2]
        exact List.mem_cons_self ..
      exact False.elim (hnd.1 hmem_b)

/-- 单候选规则直接满足 `det_at_unit`（同时得到唯一的 `preferred`）。 -/
theorem det_of_unique_rank (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List UnitEdge) (i : Nat)
    (huniq : ∀ j1 k1 sc1 j2 k2 sc2,
      r.rank k xs past i j1 k1 = some sc1 →
      r.rank k xs past i j2 k2 = some sc2 → j1 = j2 ∧ k1 = k2)
    (hn : r.ends k xs past i ≠ []) :
    ((r.ends k xs past i).filter fun e => r.preferred k xs past i e.1 e.2.1).length = 1 := by
  apply det_at_unit r k xs past i
  · intro j1 k1 j2 k2 hp1 hp2
    obtain ⟨sc1, hr1, _⟩ := pref_info_unit r hp1
    obtain ⟨sc2, hr2, _⟩ := pref_info_unit r hp2
    exact huniq j1 k1 sc1 j2 k2 sc2 hr1 hr2
  · exact hn

/-- 若局部仅有一项有评分，则只要边界合法就自动 `preferred`。 -/
theorem preferred_of_unique_rank (r : UnitRule.{u}) {k : Nat} {xs : List (Seg P)}
    {past : List UnitEdge} {i j sc : Nat} {kd : UnitKind}
    (hij : i < j) (hj : j ≤ xs.length) (hr : r.rank k xs past i j kd = some sc)
    (huniq : ∀ j' kd' sc', r.rank k xs past i j' kd' = some sc' → j' = j ∧ kd' = kd) :
    r.preferred k xs past i j kd = true := by
  unfold UnitRule.preferred
  rw [hr]
  simp only [hij, hj, and_self, decide_true, Bool.true_and]
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨_, _, hre⟩ := mem_ends_unit r he
  obtain ⟨rfl, rfl⟩ := huniq e.1 e.2.1 e.2.2 hre
  rw [hr] at hre
  cases hre
  exact decide_eq_true (le_refl _)

theorem winner_mem_unit (r : UnitRule.{u}) {k : Nat} {xs : List (Seg P)} {past : List UnitEdge}
    {i j : Nat} {kd : UnitKind} (h : winnersUnit r k xs past i = [(j, kd)]) :
    ∃ sc, (j, kd, sc) ∈ r.ends k xs past i := by
  have hj : (j, kd) ∈ winnersUnit r k xs past i := by simp [h]
  obtain ⟨⟨a, b, sc⟩, hm, eq⟩ := List.mem_map.mp hj
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  exact ⟨sc, (List.mem_filter.mp hm).1⟩

/-- 从起点 `i` 与逆序既往单元列表 `p` 出发的确定性单元行走。 -/
inductive WalkUnit (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P)) :
    List UnitEdge → Nat → List UnitEdge → Prop where
  | stop {p i} : r.ends k xs p i = [] → WalkUnit r k xs p i []
  | step {p i j kd rest} :
      winnersUnit r k xs p i = [(j, kd)] →
      WalkUnit r k xs (⟨i, j, kd⟩ :: p) j rest →
      WalkUnit r k xs p i (⟨i, j, kd⟩ :: rest)

theorem walkUnit_unique (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    {p i a b} (ha : WalkUnit r k xs p i a) (hb : WalkUnit r k xs p i b) : a = b := by
  induction ha generalizing b with
  | stop h =>
    cases hb with
    | stop => rfl
    | step h' _ => simp [winnersUnit, h] at h'
  | step h _ ih =>
    cases hb with
    | stop h' => simp [winnersUnit, h'] at h
    | step h' ht =>
      rw [h] at h'
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h'
      obtain ⟨rfl, rfl⟩ := h'
      rw [ih ht]

/-- 只要满足规则级唯一占优，从任意上下文出发总存在确定性单元行走（`i < j ≤ xs.length` 保证停机）。 -/
theorem walkUnit_exists (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    (hd : DeterministicUnitRule r) (p : List UnitEdge) (i : Nat) :
    ∃ es, WalkUnit r k xs p i es := by
  by_cases he : r.ends k xs p i = []
  · exact ⟨[], .stop he⟩
  · have hl : (winnersUnit r k xs p i).length = 1 := by
      simpa [winnersUnit] using hd k xs p i he
    obtain ⟨⟨j, kd⟩, hj⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨sc, hm⟩ := winner_mem_unit r hj
    have ⟨hij, hjlen, _⟩ := mem_ends_unit r hm
    obtain ⟨rest, ht⟩ := walkUnit_exists r k xs hd (⟨i, j, kd⟩ :: p) j
    exact ⟨⟨i, j, kd⟩ :: rest, .step hj ht⟩
termination_by xs.length - i

/-- 带燃料的可计算行走器（供内核求值与 `IsLocalCanonicalD1` 顶层判定）。 -/
def execWalkUnit (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List UnitEdge) (i : Nat) : Nat → Option (List UnitEdge)
  | 0 => if (r.ends k xs past i).isEmpty then some [] else none
  | fuel + 1 =>
    if (r.ends k xs past i).isEmpty then some []
    else match winnersUnit r k xs past i with
      | [(j, kd)] =>
        match execWalkUnit r k xs (⟨i, j, kd⟩ :: past) j fuel with
        | some rest => some (⟨i, j, kd⟩ :: rest)
        | none => none
      | _ => none

theorem execWalkUnit_of_walkUnit (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    {p i es} (w : WalkUnit r k xs p i es) {fuel : Nat} (hf : xs.length - i ≤ fuel) :
    execWalkUnit r k xs p i fuel = some es := by
  induction w generalizing fuel with
  | stop he =>
    cases fuel <;> simp [execWalkUnit, he]
  | @step p i j kd rest hw ht ih =>
    obtain ⟨sc, hm⟩ := winner_mem_unit r hw
    obtain ⟨hij, hjlen, _⟩ := mem_ends_unit r hm
    have hne : (r.ends k xs p i).isEmpty = false := by
      cases h : r.ends k xs p i with
      | nil => simp [h] at hm
      | cons _ _ => rfl
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [execWalkUnit, hne, Bool.false_eq_true, ↓reduceIte, hw]
      rw [ih (by omega)]

theorem walkUnit_of_execWalkUnit (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    {p i fuel es} (h : execWalkUnit r k xs p i fuel = some es) :
    WalkUnit r k xs p i es := by
  induction fuel generalizing p i es with
  | zero =>
    unfold execWalkUnit at h
    split at h
    · rename_i hempty
      simp at h; subst h
      exact .stop (List.isEmpty_iff.mp hempty)
    · contradiction
  | succ f ih =>
    unfold execWalkUnit at h
    split at h
    · rename_i hempty
      simp at h; subst h
      exact .stop (List.isEmpty_iff.mp hempty)
    · cases hw : winnersUnit r k xs p i with
      | nil => simp [hw] at h
      | cons a tl =>
        cases tl with
        | cons _ _ => simp [hw] at h
        | nil =>
          rcases a with ⟨j, kd⟩
          simp only [hw] at h
          cases hr : execWalkUnit r k xs (⟨i, j, kd⟩ :: p) j f with
          | none => simp [hr] at h
          | some rest =>
            simp only [hr, Option.some.injEq] at h
            subst h
            exact .step hw (ih hr)

/-- 带种类标注的每层切点行合法性：每步均与 `winnersUnit` 唯一占优一致，末切点无后续候选。 -/
def edgesOfMarksKinds (marks : List Nat) (kinds : List UnitKind) : List UnitEdge :=
  ((marks.zip marks.tail).zip kinds).map fun ((a, b), kd) => ⟨a, b, kd⟩

def marksOfEdges (start : Nat) (es : List UnitEdge) : List Nat :=
  start :: es.map UnitEdge.stop

def kindsOfEdges (es : List UnitEdge) : List UnitKind :=
  es.map UnitEdge.kind

def DeterministicUnits (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    (marks : List Nat) (kinds : List UnitKind) : Bool :=
  let es := edgesOfMarksKinds marks kinds
  decide (marks.head? = some 0) &&
    decide (kinds.length + 1 = marks.length) &&
    (es.zipIdx.all fun (e, idx) =>
      decide (winnersUnit r k xs (es.take idx).reverse e.start = [(e.stop, e.kind)])) &&
    match marks.getLast? with
    | none => false
    | some last => (r.ends k xs es.reverse last).isEmpty

theorem edgesOfMarksKinds_of_walk (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    {p i es} (w : WalkUnit r k xs p i es) :
    edgesOfMarksKinds (marksOfEdges i es) (kindsOfEdges es) = es := by
  induction w with
  | stop => rfl
  | @step p i j kd rest _ ht ih =>
    unfold edgesOfMarksKinds marksOfEdges kindsOfEdges at ih ⊢
    cases rest with
    | nil => rfl
    | cons e2 rest2 =>
      cases ht with
      | step hw2 ht2 =>
        simpa [edgesOfMarksKinds, marksOfEdges, kindsOfEdges] using ih

theorem deterministicUnits_of_walk (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    {es} (w : WalkUnit r k xs [] 0 es) :
    DeterministicUnits r k xs (marksOfEdges 0 es) (kindsOfEdges es) = true := by
  have hedges : edgesOfMarksKinds (marksOfEdges 0 es) (kindsOfEdges es) = es :=
    edgesOfMarksKinds_of_walk r k xs w
  have haux : ∀ (pre : List UnitEdge) (i : Nat) (tl : List UnitEdge),
      WalkUnit r k xs pre.reverse i tl →
      ((tl.zipIdx pre.length).all fun (e, idx) =>
        decide (winnersUnit r k xs ((pre ++ tl).take idx).reverse e.start = [(e.stop, e.kind)])) = true ∧
      match (marksOfEdges i tl).getLast? with
      | none => False
      | some last => r.ends k xs (pre ++ tl).reverse last = [] := by
    intro pre i tl hw
    induction tl generalizing pre i with
    | nil =>
      cases hw with
      | stop he =>
        refine ⟨rfl, ?_⟩
        simpa [marksOfEdges] using he
    | cons e rest ih =>
      cases hw with
      | @step _ _ j kd _ hwin htail =>
        have hstep := ih (pre ++ [⟨i, j, kd⟩]) j (by simpa using htail)
        have htake : (pre ++ ⟨i, j, kd⟩ :: rest).take pre.length = pre := by
          simp
        refine ⟨?_, ?_⟩
        · simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true_iff]
          refine ⟨by rw [htake]; exact decide_eq_true hwin, ?_⟩
          simpa [List.append_assoc] using hstep.1
        · have hlast : (marksOfEdges i (⟨i, j, kd⟩ :: rest)).getLast? =
              (marksOfEdges j rest).getLast? := by
            simp [marksOfEdges]
          rw [hlast]
          simpa [List.append_assoc] using hstep.2
  have h0 := haux [] 0 es w
  unfold DeterministicUnits
  rw [hedges]
  have hlen : (kindsOfEdges es).length + 1 = (marksOfEdges 0 es).length := by
    simp [kindsOfEdges, marksOfEdges]
  have hlast_bool : (match (marksOfEdges 0 es).getLast? with
      | none => false
      | some last => (r.ends k xs es.reverse last).isEmpty) = true := by
    have h02 := h0.2
    cases hgl : (marksOfEdges 0 es).getLast? with
    | none => rw [hgl] at h02; exact False.elim h02
    | some last =>
      rw [hgl] at h02
      simp only [List.nil_append] at h02
      simp [h02]
  simp only [marksOfEdges, hlen, Bool.and_eq_true_iff, decide_eq_true_eq, List.head?_cons]
  exact ⟨⟨⟨trivial, trivial⟩, by simpa using h0.1⟩, hlast_bool⟩

theorem walk_of_deterministicUnits (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    {marks : List Nat} {kinds : List UnitKind}
    (h : DeterministicUnits r k xs marks kinds = true) :
    let es := edgesOfMarksKinds marks kinds
    marks = marksOfEdges 0 es ∧ kinds = kindsOfEdges es ∧ WalkUnit r k xs [] 0 es := by
  unfold DeterministicUnits at h
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hhead, hlen⟩, hall⟩, hlast⟩ := h
  cases marks with
  | nil => simp at hhead
  | cons m0 mt =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst m0
    have haux : ∀ (pre : List UnitEdge) (i : Nat) (tl : List Nat) (ks : List UnitKind),
        ks.length = tl.length →
        ((edgesOfMarksKinds (i :: tl) ks).zipIdx pre.length).all (fun (e, idx) =>
          decide (winnersUnit r k xs ((pre ++ edgesOfMarksKinds (i :: tl) ks).take idx).reverse e.start = [(e.stop, e.kind)])) = true →
        (match (i :: tl).getLast? with
         | none => false
         | some last => (r.ends k xs (pre ++ edgesOfMarksKinds (i :: tl) ks).reverse last).isEmpty) = true →
        i :: tl = marksOfEdges i (edgesOfMarksKinds (i :: tl) ks) ∧
        ks = kindsOfEdges (edgesOfMarksKinds (i :: tl) ks) ∧
        WalkUnit r k xs pre.reverse i (edgesOfMarksKinds (i :: tl) ks) := by
      intro pre i tl ks hkl
      induction tl generalizing pre i ks with
      | nil =>
        cases ks with
        | nil =>
          intro _ hl
          simp only [List.getLast?_singleton, List.isEmpty_iff, edgesOfMarksKinds,
            List.tail_cons, List.zip_nil_right, List.map_nil, List.append_nil] at hl ⊢
          exact ⟨rfl, rfl, .stop hl⟩
        | cons _ _ => simp at hkl
      | cons j rest ih =>
        cases ks with
        | nil => simp at hkl
        | cons kd krest =>
          intro hall' hl'
          have hsegs : edgesOfMarksKinds (i :: j :: rest) (kd :: krest) =
              ⟨i, j, kd⟩ :: edgesOfMarksKinds (j :: rest) krest := rfl
          rw [hsegs] at hall' hl' ⊢
          simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true_iff,
            decide_eq_true_eq] at hall'
          have htake : (pre ++ ⟨i, j, kd⟩ :: edgesOfMarksKinds (j :: rest) krest).take pre.length = pre := by
            simp
          have hwin : winnersUnit r k xs pre.reverse i = [(j, kd)] := by
            simpa [htake] using hall'.1
          have hstep := ih (pre ++ [⟨i, j, kd⟩]) j krest (by simpa using hkl)
            (by simpa [List.append_assoc] using hall'.2)
            (by simpa [List.append_assoc] using hl')
          refine ⟨?_, ?_, .step hwin (by simpa using hstep.2.2)⟩
          · have hm := hstep.1
            unfold marksOfEdges at hm ⊢
            simp only [List.map_cons, List.cons.injEq, true_and] at hm ⊢
            exact hm
          · unfold kindsOfEdges
            simp only [List.map_cons, List.cons.injEq, true_and]
            exact hstep.2.1
    have hkl : kinds.length = mt.length := by simp at hlen; omega
    exact haux [] 0 mt kinds hkl (by simpa using hall) (by simpa using hlast)

theorem unique_local_unit_row (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    {m1 m2 : List Nat} {k1 k2 : List UnitKind}
    (h1 : DeterministicUnits r k xs m1 k1 = true)
    (h2 : DeterministicUnits r k xs m2 k2 = true) :
    m1 = m2 ∧ k1 = k2 := by
  obtain ⟨hm1, hk1, w1⟩ := walk_of_deterministicUnits r k xs h1
  obtain ⟨hm2, hk2, w2⟩ := walk_of_deterministicUnits r k xs h2
  have heq := walkUnit_unique r k xs w1 w2
  exact ⟨by rw [hm1, hm2, heq], by rw [hk1, hk2, heq]⟩

/-- 只要行走满足 `UnitMinBounds` 且包含至少一个 `.center` 单元，则总步数至多比剩余段数少 2。 -/
theorem walkUnit_size_center (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    (hmin : UnitMinBounds r) {p i es} (w : WalkUnit r k xs p i es) (hi : i ≤ xs.length) :
    i + es.length + (if es.any (fun e => e.kind == .center) then 2 else 0) ≤ xs.length := by
  induction w with
  | stop => simpa using hi
  | @step p i j kd rest hwin _ ih =>
    obtain ⟨sc, hm⟩ := winner_mem_unit r hwin
    obtain ⟨_, hjle, hrank⟩ := mem_ends_unit r hm
    have hstep := hmin k xs p i j sc kd hrank
    have hrest := ih hjle
    cases kd with
    | center =>
      simp only [List.length_cons, List.any_cons, beq_self_eq_true, Bool.true_or, ↓reduceIte]
      split at hrest <;> omega
    | conn =>
      have hne : (UnitKind.conn == UnitKind.center) = false := rfl
      simp only [List.length_cons, List.any_cons, hne, Bool.false_or]
      split at hrest <;> omega

theorem walkUnit_geometry (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    (dir : CoarseDirPolicy) {p i es} (w : WalkUnit r k xs p i es) (hi : i ≤ xs.length) :
    (marksOfEdges i es).IsChain (· < ·) ∧
    (∀ a ∈ marksOfEdges i es, a ≤ xs.length) ∧
    ∃ bs, (((marksOfEdges i es).zip (marksOfEdges i es).tail).zip (kindsOfEdges es)).mapM
      (fun t => coarsenUnit xs t.1.1 t.1.2 t.2 dir) = some bs ∧
      bs.length = es.length := by
  induction w with
  | stop => exact ⟨.singleton _, by simpa [marksOfEdges], [], rfl, rfl⟩
  | @step p i j kd rest hwin ht ih =>
    obtain ⟨sc, hm⟩ := winner_mem_unit r hwin
    obtain ⟨hij, hjle, _⟩ := mem_ends_unit r hm
    obtain ⟨ch, all, bs, eq, len⟩ := ih hjle
    obtain ⟨b, hb⟩ := coarsen_exists xs dir hij hjle
    have hcb : coarsenUnit xs i j kd dir = some b := hb
    have hch : (marksOfEdges i (⟨i, j, kd⟩ :: rest)).IsChain (· < ·) := by
      unfold marksOfEdges at ch ⊢
      exact .cons_cons hij ch
    have hall : ∀ a ∈ marksOfEdges i (⟨i, j, kd⟩ :: rest), a ≤ xs.length := by
      unfold marksOfEdges at all ⊢
      simpa using And.intro hi all
    have hmap : (((marksOfEdges i (⟨i, j, kd⟩ :: rest)).zip
        (marksOfEdges i (⟨i, j, kd⟩ :: rest)).tail).zip
        (kindsOfEdges (⟨i, j, kd⟩ :: rest))).mapM
        (fun t => coarsenUnit xs t.1.1 t.1.2 t.2 dir) = some (b :: bs) := by
      have hzip : ((marksOfEdges i (⟨i, j, kd⟩ :: rest)).zip
          (marksOfEdges i (⟨i, j, kd⟩ :: rest)).tail).zip
          (kindsOfEdges (⟨i, j, kd⟩ :: rest)) =
          ((i, j), kd) :: (((marksOfEdges j rest).zip (marksOfEdges j rest).tail).zip
            (kindsOfEdges rest)) := by
        cases rest with
        | nil => rfl
        | cons e2 r2 =>
          cases ht with
          | step _ _ => rfl
      rw [hzip]
      simp [hcb, eq]
    exact ⟨hch, hall, b :: bs, hmap, by simp [len]⟩

theorem rank_valid_unit (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    {marks : List Nat} {kinds : List UnitKind}
    (hc : DeterministicUnits r k xs marks kinds = true) :
    let es := edgesOfMarksKinds marks kinds
    (es.zipIdx.all fun (e, idx) =>
      (r.rank k xs (es.take idx).reverse e.start e.stop e.kind).isSome) = true := by
  unfold DeterministicUnits at hc
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at hc
  apply List.all_eq_true.mpr
  rintro ⟨e, idx⟩ hmem
  have hw := List.all_eq_true.mp hc.1.2 (e, idx) hmem
  simp only [decide_eq_true_eq] at hw
  obtain ⟨sc, hs⟩ := winner_mem_unit r hw
  simp [(mem_ends_unit r hs).2.2]

end UnitWalkAndDet

section UnitTower

variable {P : Type u} [LinearOrder P]

/-- 带单元种类标注的切点行。 -/
structure UnitChain (n : Nat) where
  marks : List Nat
  kinds : List UnitKind
  nonempty : marks ≠ []
  increasing : marks.IsChain (· < ·)
  bounded : ∀ i ∈ marks, i ≤ n
  kinds_len : kinds.length + 1 = marks.length
  deriving DecidableEq, Repr

abbrev UnitChain.anchoredZero {n : Nat} (row : UnitChain n) : Prop :=
  row.marks.head? = some 0

/-- 嵌套单元切点塔：各行共用底层坐标且上层切点出自下层切点。 -/
structure NestedUnitCuts (n : Nat) where
  rows : List (UnitChain n)
  nested : ∀ p ∈ rows.zip rows.tail, ∀ j ∈ p.2.marks, j ∈ p.1.marks
  deriving DecidableEq, Repr

/-- 上升一层：将原始切点行与单元种类列表还原为本层局部切点并逐单元粗化。 -/
def ascendUnits (s : Stage P) (dir : CoarseDirPolicy) (raw : List Nat) (kinds : List UnitKind) :
    Option ((List Nat × List UnitKind) × Stage P) := do
  if raw.length < 2 || kinds.length + 1 != raw.length ||
      !(raw.all fun j => s.raw.contains j) then none
  else
    let localCuts := raw.map fun j => s.raw.idxOf j
    let blocks ← ((localCuts.zip localCuts.tail).zip kinds).mapM fun t =>
      coarsenUnit s.items t.1.1 t.1.2 t.2 dir
    some ((localCuts, kinds), ⟨blocks, raw⟩)

/-- 逐层还原单元塔的各阶段与局部 `(cuts, kinds)`。 -/
def realizeUnits (dir : CoarseDirPolicy) (s : Stage P) :
    List (List Nat × List UnitKind) → Option (List (Stage P × (List Nat × List UnitKind)) × Stage P)
  | [] => some ([], s)
  | (raw, kinds) :: rest => do
    let (localRow, upper) ← ascendUnits s dir raw kinds
    let (levels, top) ← realizeUnits dir upper rest
    some ((s, localRow) :: levels, top)

/-- 固定基底、单元规则和粗化方向策略的单元级几何塔。 -/
structure UnitLevelTower (rule : UnitRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P) where
  partition : NestedUnitCuts base.items.length
  anchored : ∀ row ∈ partition.rows, row.anchoredZero
  realized : (realizeUnits dir (Stage.bottom base)
    (partition.rows.map fun r => (r.marks, r.kinds))).isSome = true

variable {r : UnitRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}

def UnitLevelTower.unitRows (t : UnitLevelTower r dir base) : List (List Nat × List UnitKind) :=
  t.partition.rows.map fun row => (row.marks, row.kinds)

def UnitLevelTower.cuts (t : UnitLevelTower r dir base) : List (List Nat) :=
  t.partition.rows.map UnitChain.marks

abbrev UnitLevelTower.sameUnits (a b : UnitLevelTower r dir base) : Prop :=
  a.unitRows = b.unitRows

def UnitLevelTower.stages? (t : UnitLevelTower r dir base) :=
  realizeUnits dir (Stage.bottom base) t.unitRows

/-- 单元塔合法性：每层每个单元在规则下有合法评分（口径一另要求每层含至少一个 `.center`）。 -/
def ValidUnitDecomp (t : UnitLevelTower r dir base) : Bool :=
  match t.stages? with
  | none => false
  | some (levels, _) =>
    levels.zipIdx.all fun entry =>
      let (st, (cuts, kinds)) := entry.1
      let es := edgesOfMarksKinds cuts kinds
      es.zipIdx.all fun (e, idx) =>
        (r.rank entry.2 st.items (es.take idx).reverse e.start e.stop e.kind).isSome

/-- 口径一（设计一）顶层停止判据：从起点 0 出发的确定性行走存在且不含任何 `.center` 单元。 -/
def topNoCenterD1 (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P)) : Bool :=
  match execWalkUnit r k xs [] 0 (xs.length + 1) with
  | none => false
  | some es => !(es.any fun e => e.kind == .center)

/-- 口径一（设计一）局部规范塔：每已升层确定且含至少一个 `.center` 单元，顶层自 0 行走无 `.center`。 -/
def IsLocalCanonicalD1 (t : UnitLevelTower r dir base) : Bool :=
  match t.stages? with
  | none => false
  | some (levels, top) =>
    levels.zipIdx.all (fun entry =>
      let (st, (cuts, kinds)) := entry.1
      DeterministicUnits r entry.2 st.items cuts kinds &&
        kinds.any fun kd => kd == .center) &&
    topNoCenterD1 r levels.length top.items

/-- 口径二（设计二）局部规范塔：沿用主干「顶层只查起点 0 无候选」口径。 -/
def IsLocalCanonicalD2 (t : UnitLevelTower r dir base) : Bool :=
  match t.stages? with
  | none => false
  | some (levels, top) =>
    levels.zipIdx.all (fun entry =>
      let (st, (cuts, kinds)) := entry.1
      DeterministicUnits r entry.2 st.items cuts kinds) &&
    (r.ends levels.length top.items [] 0).isEmpty

abbrev LocalCanonicalDecompD1 (r : UnitRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P) :=
  { t : UnitLevelTower r dir base // ValidUnitDecomp t = true ∧ IsLocalCanonicalD1 t = true }

abbrev LocalCanonicalDecompD2 (r : UnitRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P) :=
  { t : UnitLevelTower r dir base // ValidUnitDecomp t = true ∧ IsLocalCanonicalD2 t = true }

/-- 设计二专用规则前提：只要起点 0 有候选，自 0 出发的确定性行走必含至少一个 `.center` 单元。 -/
def HasCenterIfNonEmpty (r : UnitRule.{u}) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A)) (es : List UnitEdge),
    WalkUnit r k xs [] 0 es → es ≠ [] → es.any (fun e => e.kind == .center) = true

theorem ascendUnits_info (s : Stage P) (raw lc : List Nat) (kinds lk : List UnitKind) (up : Stage P)
    (h : ascendUnits s dir raw kinds = some ((lc, lk), up)) :
    2 ≤ lc.length ∧ lk = kinds ∧ kinds.length + 1 = raw.length ∧
    raw = lc.map (fun i => s.raw[i]?.getD 0) := by
  unfold ascendUnits at h
  split at h
  · contradiction
  · rename_i good
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true',
      not_or, not_lt, not_ne_iff, Bool.not_eq_false] at good
    let cuts := raw.map fun j => s.raw.idxOf j
    change ((((cuts.zip cuts.tail).zip kinds).mapM
      (fun t => coarsenUnit s.items t.1.1 t.1.2 t.2 dir)).bind
      (fun bs => some ((cuts, kinds), Stage.mk bs raw))) = some ((lc, lk), up) at h
    generalize he : (((cuts.zip cuts.tail).zip kinds).mapM
      (fun t => coarsenUnit s.items t.1.1 t.1.2 t.2 dir)) = v at h
    cases v with
    | none => contradiction
    | some bs =>
      simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      refine ⟨by simpa [cuts] using good.1.1, rfl, good.1.2, ?_⟩
      simp only [cuts, List.map_map]
      symm
      conv_rhs => rw [← List.map_id (l := raw)]
      apply List.map_congr_left
      intro j hj
      have hm : j ∈ s.raw := by simpa using List.all_eq_true.mp good.2 j hj
      simp [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hm), List.getElem_idxOf]

theorem lift_unit_row (r : UnitRule.{u}) (k : Nat) (dir : CoarseDirPolicy)
    {s : Stage P} {n : Nat} (g : Good n s) {e : UnitEdge} {es : List UnitEdge}
    (w : WalkUnit r k s.items [] 0 (e :: es)) :
    ∃ (row : UnitChain n) (up : Stage P),
      row.anchoredZero ∧ (∀ x ∈ row.marks, x ∈ s.raw) ∧
      ascendUnits s dir row.marks row.kinds =
        some ((marksOfEdges 0 (e :: es), kindsOfEdges (e :: es)), up) ∧
      Good n up ∧ up.raw = row.marks ∧ up.items.length = (e :: es).length := by
  let lc := marksOfEdges 0 (e :: es)
  let lk := kindsOfEdges (e :: es)
  let f := fun (i : Nat) => s.raw[i]?.getD 0
  obtain ⟨ch, bounds, bs, eq, hb⟩ := walkUnit_geometry r k s.items dir w (Nat.zero_le _)
  have inside (i) (hi : i ∈ lc) : i < s.raw.length := by
    rw [g.len]; have := bounds i hi; omega
  have fe (i) (hi : i ∈ lc) : f i = s.raw[i]'(inside i hi) := by
    simp [f, List.getElem?_eq_getElem (inside i hi)]
  have nd : s.raw.Nodup := g.sorted.imp fun h => Nat.ne_of_lt h
  have fi (i) (hi : i ∈ lc) : s.raw.idxOf (f i) = i := by
    rw [fe i hi]; exact nd.idxOf_getElem _ _
  have sub (a) (ha : a ∈ lc.map f) : a ∈ s.raw := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [fe i hi]; exact List.getElem_mem _
  have f0 : f 0 = 0 := by simp [f, g.starts]
  have sr : (lc.map f).IsChain (· < ·) := by
    apply (List.isChain_map f).mpr
    exact ch.imp_of_mem_imp fun a b ha hb' lt => by
      rw [fe a ha, fe b hb']; exact g.sorted.rel_get_of_lt lt
  have hklen : lk.length + 1 = (lc.map f).length := by
    simp [lk, lc, kindsOfEdges, marksOfEdges]
  let row : UnitChain n := ⟨lc.map f, lk, by simp [lc, marksOfEdges], sr,
    fun a ha => g.bounded a (sub a ha), hklen⟩
  let up : Stage P := ⟨bs, row.marks⟩
  have rd : row.marks = lc.map f := rfl
  have inv : row.marks.map (fun x => s.raw.idxOf x) = lc := by
    rw [rd, List.map_map]
    conv_rhs => rw [← List.map_id lc]
    exact List.map_congr_left fi
  have an : row.anchoredZero := by simp [UnitChain.anchoredZero, rd, lc, marksOfEdges, f0]
  have ha : ascendUnits s dir row.marks row.kinds = some ((lc, lk), up) := by
    have al : row.marks.all (fun x => s.raw.contains x) = true :=
      List.all_eq_true.mpr (by intro x hx; simpa using sub x hx)
    have gn : (row.marks.length < 2) = False := by simp [rd, lc, marksOfEdges]
    have hklb : (row.kinds.length + 1 != row.marks.length) = false := by
      simp [row, hklen]
    unfold ascendUnits
    simp only [gn, decide_false, hklb, al, Bool.not_true, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, inv]
    change ((((lc.zip lc.tail).zip lk).mapM
      (fun t => coarsenUnit s.items t.1.1 t.1.2 t.2 dir)) : Option (List (Seg P))).bind _ = _
    rw [eq]
    rfl
  exact ⟨row, up, an, sub, ha,
    ⟨by simp [up, rd, lc, marksOfEdges, f0],
     by simp [up, rd, lc, marksOfEdges, hb],
     List.isChain_iff_pairwise.mp sr, row.bounded⟩, rfl, hb⟩

inductive UnitFit {n : Nat} : List Nat → List (UnitChain n) → Prop where
  | nil {raw} : UnitFit raw []
  | cons {raw row rest} : row.anchoredZero → (∀ i ∈ row.marks, i ∈ raw) →
      UnitFit row.marks rest → UnitFit raw (row :: rest)

theorem UnitFit.anch {n} {raw} {rows : List (UnitChain n)} (f : UnitFit raw rows) :
    ∀ row ∈ rows, row.anchoredZero := by
  induction f with
  | nil => simp
  | cons ha _ _ ih => simpa using And.intro ha ih

theorem UnitFit.nest {n} {raw} {rows : List (UnitChain n)} (f : UnitFit raw rows) :
    ∀ p ∈ rows.zip rows.tail, ∀ j ∈ p.2.marks, j ∈ p.1.marks := by
  induction f with
  | nil => simp
  | @cons raw row rest _ _ ht ih =>
    cases rest with
    | nil => simp
    | cons b rs =>
      cases ht with
      | cons _ sub _ => simpa using And.intro sub ih

/-- 外延相等：切点行与单元种类逐行相同即塔对象相等。 -/
theorem unitChain_eq_of_fields {n : Nat} {a b : UnitChain n}
    (hm : a.marks = b.marks) (hk : a.kinds = b.kinds) : a = b := by
  cases a; cases b; simp at hm hk; subst hm; subst hk; rfl

theorem nestedUnitCuts_eq_of_rows {n : Nat} {a b : NestedUnitCuts n}
    (h : a.rows.map (fun r => (r.marks, r.kinds)) = b.rows.map (fun r => (r.marks, r.kinds))) :
    a = b := by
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
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
        rw [unitChain_eq_of_fields h.1.1 h.1.2, ih ys h.2]
  subst hrows; rfl

theorem unitTower_eq_of_sameUnits {a b : UnitLevelTower r dir base} (h : a.sameUnits b) : a = b := by
  cases a with | mk pa aa ra =>
  cases b with | mk pb ab rb =>
  have hp := nestedUnitCuts_eq_of_rows h
  subst hp; rfl

/-! ### 口径一（设计一）：含中枢升层的存在唯一性 -/

inductive RunD1 (r : UnitRule.{u}) (dir : CoarseDirPolicy) :
    Nat → Stage P → List (List Nat × List UnitKind) → Prop where
  | top {k s es} : WalkUnit r k s.items [] 0 es →
      (es.any fun e => e.kind == .center) = false → RunD1 r dir k s []
  | next {k s raw kinds tail lc lk up} :
      ascendUnits s dir raw kinds = some ((lc, lk), up) →
      DeterministicUnits r k s.items lc lk = true →
      (lk.any fun kd => kd == .center) = true →
      RunD1 r dir (k + 1) up tail →
      RunD1 r dir k s ((raw, kinds) :: tail)

theorem runD1_unique (r : UnitRule.{u}) {k : Nat} {s : Stage P} {a b}
    (ha : RunD1 r dir k s a) (hb : RunD1 r dir k s b) : a = b := by
  induction ha generalizing b with
  | top w hno =>
    cases hb with
    | top => rfl
    | @next _ _ _ _ _ lc1 lk1 _ _ hdet hhas _ =>
      obtain ⟨_, hk, wb⟩ := walk_of_deterministicUnits r _ _ hdet
      have heq := walkUnit_unique r _ _ w wb
      subst heq
      rw [hk] at hhas
      have hhas' : (edgesOfMarksKinds lc1 lk1).any (fun e => e.kind == .center) = true := by
        simpa [kindsOfEdges] using hhas
      rw [hhas'] at hno
      contradiction
  | @next k0 s0 raw0 kinds0 tail0 lc0 lk0 up0 hs hdet hhas _ ih =>
    cases hb with
    | top wb hno =>
      obtain ⟨_, hk, wa⟩ := walk_of_deterministicUnits r _ _ hdet
      have heq := walkUnit_unique r _ _ wa wb
      subst heq
      rw [hk] at hhas
      have hhas' : (edgesOfMarksKinds lc0 lk0).any (fun e => e.kind == .center) = true := by
        simpa [kindsOfEdges] using hhas
      rw [hhas'] at hno
      contradiction
    | next hs' hdet' _ ht' =>
      obtain ⟨em, ek⟩ := unique_local_unit_row r _ _ hdet hdet'
      subst em; subst ek
      have hi1 := ascendUnits_info s0 _ _ _ _ _ hs
      have hi2 := ascendUnits_info s0 _ _ _ _ _ hs'
      have hraw : _ = _ := hi1.2.2.2.trans hi2.2.2.2.symm
      have hkds : _ = _ := hi1.2.1.symm.trans hi2.2.1
      subst hraw; subst hkds
      rw [hs] at hs'
      simp only [Option.some.injEq, Prod.mk.injEq] at hs'
      obtain ⟨_, rfl⟩ := hs'
      rw [ih ht']

private theorem runD1_of_realize {k : Nat} {s top : Stage P}
    {rows : List (List Nat × List UnitKind)}
    {lv : List (Stage P × (List Nat × List UnitKind))}
    (hr : realizeUnits dir s rows = some (lv, top))
    (hrows : (lv.zipIdx k).all (fun entry =>
      DeterministicUnits r entry.2 entry.1.1.items entry.1.2.1 entry.1.2.2 &&
        entry.1.2.2.any (fun kd => kd == .center)) = true)
    (htop : topNoCenterD1 r (k + lv.length) top.items = true) :
    RunD1 r dir k s rows := by
  induction rows generalizing k s lv with
  | nil =>
    simp [realizeUnits] at hr
    obtain ⟨rfl, rfl⟩ := hr
    unfold topNoCenterD1 at htop
    simp only [List.length_nil, Nat.add_zero] at htop
    cases hex : execWalkUnit r k s.items [] 0 (s.items.length + 1) with
    | none => simp [hex] at htop
    | some es =>
      rw [hex] at htop
      have hno : (es.any fun e => e.kind == .center) = false := by
        simpa using htop
      exact .top (walkUnit_of_execWalkUnit r k s.items hex) hno
  | cons row rows ih =>
    rcases row with ⟨raw, kinds⟩
    cases hs : ascendUnits s dir raw kinds with
    | none => simp [realizeUnits, hs] at hr
    | some pair =>
      obtain ⟨⟨lc, lk⟩, up⟩ := pair
      cases er : realizeUnits dir up rows with
      | none => simp [realizeUnits, hs, er] at hr
      | some pair2 =>
        obtain ⟨lv', top'⟩ := pair2
        simp [realizeUnits, hs, er] at hr
        obtain ⟨rfl, rfl⟩ := hr
        simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true_iff] at hrows
        exact .next hs hrows.1.1 hrows.1.2
          (ih er hrows.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htop))

theorem sameUnits_of_localCanonicalD1 (a b : UnitLevelTower r dir base)
    (ha : IsLocalCanonicalD1 a = true) (hb : IsLocalCanonicalD1 b = true) :
    a.sameUnits b := by
  have toRun : ∀ t : UnitLevelTower r dir base, IsLocalCanonicalD1 t = true →
      RunD1 r dir 0 (Stage.bottom base) t.unitRows := by
    intro t ht
    unfold IsLocalCanonicalD1 UnitLevelTower.stages? at ht
    split at ht
    · contradiction
    · rename_i lv top he
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp ht
      exact runD1_of_realize he h1 (by simpa using h2)
  exact runD1_unique r (toRun a ha) (toRun b hb)

private theorem construct_localCanonicalD1 {n : Nat} (s : Stage P) (k : Nat) (g : Good n s)
    (hd : DeterministicUnitRule r) (hmin : UnitMinBounds r) :
    ∃ (rows : List (UnitChain n)) (lv : List (Stage P × (List Nat × List UnitKind))) (top : Stage P),
      UnitFit s.raw rows ∧
      realizeUnits dir s (rows.map fun row => (row.marks, row.kinds)) = some (lv, top) ∧
      (lv.zipIdx k).all (fun entry =>
        DeterministicUnits r entry.2 entry.1.1.items entry.1.2.1 entry.1.2.2 &&
          entry.1.2.2.any (fun kd => kd == .center)) = true ∧
      (lv.zipIdx k).all (fun entry =>
        let es := edgesOfMarksKinds entry.1.2.1 entry.1.2.2
        es.zipIdx.all fun (e, idx) =>
          (r.rank entry.2 entry.1.1.items (es.take idx).reverse e.start e.stop e.kind).isSome) = true ∧
      topNoCenterD1 r (k + lv.length) top.items = true := by
  obtain ⟨es, w⟩ := walkUnit_exists r k s.items hd [] 0
  by_cases hhas : es.any (fun e => e.kind == .center) = true
  · cases es with
    | nil => simp at hhas
    | cons e rest =>
      obtain ⟨row, up, anch, sub, asc, good, raw, len⟩ := lift_unit_row r k dir g w
      have hsz := walkUnit_size_center r k s.items hmin w (Nat.zero_le _)
      simp only [hhas, ↓reduceIte] at hsz
      have smaller : up.items.length < s.items.length := by rw [len]; omega
      obtain ⟨rows, lv, top, fit, real, det, valid, done⟩ :=
        construct_localCanonicalD1 up (k + 1) good hd hmin
      have hchk := deterministicUnits_of_walk r k s.items w
      have hhasK : (kindsOfEdges (e :: rest)).any (fun kd => kd == .center) = true := by
        simpa [kindsOfEdges] using hhas
      refine ⟨row :: rows, (s, (marksOfEdges 0 (e :: rest), kindsOfEdges (e :: rest))) :: lv, top,
        .cons anch sub (raw ▸ fit), ?_, ?_, ?_, ?_⟩
      · simp [realizeUnits, asc, real]
      · simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true_iff]
        exact ⟨⟨hchk, hhasK⟩, det⟩
      · simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true_iff]
        exact ⟨rank_valid_unit r k s.items hchk, valid⟩
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using done
  · have hno : es.any (fun e => e.kind == .center) = false := Bool.eq_false_iff.mpr hhas
    have hex := execWalkUnit_of_walkUnit r k s.items w (fuel := s.items.length + 1) (by omega)
    refine ⟨[], [], s, .nil, rfl, rfl, rfl, ?_⟩
    simp [topNoCenterD1, hex, hno]
termination_by s.items.length

/-- 口径一（设计一）总存在唯一性定理（含塔对象相等）。 -/
theorem d1_localCanonical_exists_unique (hd : DeterministicUnitRule r) (hmin : UnitMinBounds r) :
    ∃ a : LocalCanonicalDecompD1 r dir base,
      ∀ b : LocalCanonicalDecompD1 r dir base, a = b := by
  have gb : Good base.items.length (Stage.bottom base) := by
    constructor <;> simp [Stage.bottom, List.pairwise_lt_range]; omega
  obtain ⟨rows, lv, top, fit, he, det, valid, htop⟩ :=
    construct_localCanonicalD1 (dir := dir) (Stage.bottom base) 0 gb hd hmin
  let t : UnitLevelTower r dir base := ⟨⟨rows, fit.nest⟩, fit.anch, by simp [he]⟩
  have st : t.stages? = some (lv, top) := he
  have vt : ValidUnitDecomp t = true := by simpa [ValidUnitDecomp, st] using valid
  have ct : IsLocalCanonicalD1 t = true := by
    simp only [IsLocalCanonicalD1, st, Bool.and_eq_true_iff]
    exact ⟨det, by simpa using htop⟩
  exact ⟨⟨t, vt, ct⟩, fun b =>
    Subtype.ext (unitTower_eq_of_sameUnits (sameUnits_of_localCanonicalD1 _ _ ct b.property.2))⟩

/-! ### 口径二（设计二）：沿用主干「顶层只查起点 0」的存在唯一性 -/

inductive RunD2 (r : UnitRule.{u}) (dir : CoarseDirPolicy) :
    Nat → Stage P → List (List Nat × List UnitKind) → Prop where
  | top {k s} : r.ends k s.items [] 0 = [] → RunD2 r dir k s []
  | next {k s raw kinds tail lc lk up} :
      ascendUnits s dir raw kinds = some ((lc, lk), up) →
      DeterministicUnits r k s.items lc lk = true →
      RunD2 r dir (k + 1) up tail →
      RunD2 r dir k s ((raw, kinds) :: tail)

theorem initial_nonempty_unit (r : UnitRule.{u}) (k : Nat) {s : Stage P} {raw lc : List Nat}
    {kinds lk : List UnitKind} {up : Stage P}
    (hs : ascendUnits s dir raw kinds = some ((lc, lk), up))
    (hc : DeterministicUnits r k s.items lc lk = true) :
    r.ends k s.items [] 0 ≠ [] := by
  obtain ⟨hm, _, w⟩ := walk_of_deterministicUnits r k s.items hc
  have hl := (ascendUnits_info s raw lc kinds lk up hs).1
  generalize he : edgesOfMarksKinds lc lk = es at hm w
  cases w with
  | stop => rw [hm] at hl; simp [marksOfEdges] at hl
  | step hw _ => intro e; simp [winnersUnit, e] at hw

theorem runD2_unique (r : UnitRule.{u}) {k : Nat} {s : Stage P} {a b}
    (ha : RunD2 r dir k s a) (hb : RunD2 r dir k s b) : a = b := by
  induction ha generalizing b with
  | top e =>
    cases hb with
    | top => rfl
    | next hs hc _ => exact False.elim (initial_nonempty_unit r _ hs hc e)
  | @next k0 s0 raw0 kinds0 tail0 lc0 lk0 up0 hs hc _ ih =>
    cases hb with
    | top e => exact False.elim (initial_nonempty_unit r _ hs hc e)
    | next hs' hc' ht' =>
      obtain ⟨em, ek⟩ := unique_local_unit_row r _ _ hc hc'
      subst em; subst ek
      have hi1 := ascendUnits_info s0 _ _ _ _ _ hs
      have hi2 := ascendUnits_info s0 _ _ _ _ _ hs'
      have hraw := hi1.2.2.2.trans hi2.2.2.2.symm
      have hkds := hi1.2.1.symm.trans hi2.2.1
      subst hraw; subst hkds
      rw [hs] at hs'
      simp only [Option.some.injEq, Prod.mk.injEq] at hs'
      obtain ⟨_, rfl⟩ := hs'
      rw [ih ht']

private theorem runD2_of_realize {k : Nat} {s top : Stage P}
    {rows : List (List Nat × List UnitKind)}
    {lv : List (Stage P × (List Nat × List UnitKind))}
    (hr : realizeUnits dir s rows = some (lv, top))
    (hrows : (lv.zipIdx k).all (fun entry =>
      DeterministicUnits r entry.2 entry.1.1.items entry.1.2.1 entry.1.2.2) = true)
    (htop : r.ends (k + lv.length) top.items [] 0 = []) :
    RunD2 r dir k s rows := by
  induction rows generalizing k s lv with
  | nil =>
    simp [realizeUnits] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact .top (by simpa using htop)
  | cons row rows ih =>
    rcases row with ⟨raw, kinds⟩
    cases hs : ascendUnits s dir raw kinds with
    | none => simp [realizeUnits, hs] at hr
    | some pair =>
      obtain ⟨⟨lc, lk⟩, up⟩ := pair
      cases er : realizeUnits dir up rows with
      | none => simp [realizeUnits, hs, er] at hr
      | some pair2 =>
        obtain ⟨lv', top'⟩ := pair2
        simp [realizeUnits, hs, er] at hr
        obtain ⟨rfl, rfl⟩ := hr
        simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true_iff] at hrows
        exact .next hs hrows.1
          (ih er hrows.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htop))

theorem sameUnits_of_localCanonicalD2 (a b : UnitLevelTower r dir base)
    (ha : IsLocalCanonicalD2 a = true) (hb : IsLocalCanonicalD2 b = true) :
    a.sameUnits b := by
  have toRun : ∀ t : UnitLevelTower r dir base, IsLocalCanonicalD2 t = true →
      RunD2 r dir 0 (Stage.bottom base) t.unitRows := by
    intro t ht
    unfold IsLocalCanonicalD2 UnitLevelTower.stages? at ht
    split at ht
    · contradiction
    · rename_i lv top he
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp ht
      exact runD2_of_realize he h1 (by simpa using h2)
  exact runD2_unique r (toRun a ha) (toRun b hb)

private theorem construct_localCanonicalD2 {n : Nat} (s : Stage P) (k : Nat) (g : Good n s)
    (hd : DeterministicUnitRule r) (hmin : UnitMinBounds r) (hcen : HasCenterIfNonEmpty r) :
    ∃ (rows : List (UnitChain n)) (lv : List (Stage P × (List Nat × List UnitKind))) (top : Stage P),
      UnitFit s.raw rows ∧
      realizeUnits dir s (rows.map fun row => (row.marks, row.kinds)) = some (lv, top) ∧
      (lv.zipIdx k).all (fun entry =>
        DeterministicUnits r entry.2 entry.1.1.items entry.1.2.1 entry.1.2.2) = true ∧
      (lv.zipIdx k).all (fun entry =>
        let es := edgesOfMarksKinds entry.1.2.1 entry.1.2.2
        es.zipIdx.all fun (e, idx) =>
          (r.rank entry.2 entry.1.1.items (es.take idx).reverse e.start e.stop e.kind).isSome) = true ∧
      r.ends (k + lv.length) top.items [] 0 = [] := by
  obtain ⟨es, w⟩ := walkUnit_exists r k s.items hd [] 0
  cases es with
  | nil =>
    cases w with
    | stop he => exact ⟨[], [], s, .nil, rfl, rfl, rfl, he⟩
  | cons e rest =>
    obtain ⟨row, up, anch, sub, asc, good, raw, len⟩ := lift_unit_row r k dir g w
    have hhas := hcen k s.items (e :: rest) w (by simp)
    have hsz := walkUnit_size_center r k s.items hmin w (Nat.zero_le _)
    simp only [hhas, ↓reduceIte] at hsz
    have smaller : up.items.length < s.items.length := by rw [len]; omega
    obtain ⟨rows, lv, top, fit, real, det, valid, done⟩ :=
      construct_localCanonicalD2 up (k + 1) good hd hmin hcen
    have hchk := deterministicUnits_of_walk r k s.items w
    refine ⟨row :: rows, (s, (marksOfEdges 0 (e :: rest), kindsOfEdges (e :: rest))) :: lv, top,
      .cons anch sub (raw ▸ fit), ?_, ?_, ?_, ?_⟩
    · simp [realizeUnits, asc, real]
    · simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true_iff]
      exact ⟨hchk, det⟩
    · simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true_iff]
      exact ⟨rank_valid_unit r k s.items hchk, valid⟩
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using done
termination_by s.items.length

/-- 口径二（设计二）总存在唯一性定理（沿用主干顶层只查起点 0，含塔对象相等）。 -/
theorem d2_localCanonical_exists_unique (hd : DeterministicUnitRule r)
    (hmin : UnitMinBounds r) (hcen : HasCenterIfNonEmpty r) :
    ∃ a : LocalCanonicalDecompD2 r dir base,
      ∀ b : LocalCanonicalDecompD2 r dir base, a = b := by
  have gb : Good base.items.length (Stage.bottom base) := by
    constructor <;> simp [Stage.bottom, List.pairwise_lt_range]; omega
  obtain ⟨rows, lv, top, fit, he, det, valid, htop⟩ :=
    construct_localCanonicalD2 (dir := dir) (Stage.bottom base) 0 gb hd hmin hcen
  let t : UnitLevelTower r dir base := ⟨⟨rows, fit.nest⟩, fit.anch, by simp [he]⟩
  have st : t.stages? = some (lv, top) := he
  have vt : ValidUnitDecomp t = true := by simpa [ValidUnitDecomp, st] using valid
  have ct : IsLocalCanonicalD2 t = true := by
    simp only [IsLocalCanonicalD2, st, Bool.and_eq_true_iff]
    exact ⟨det, by simpa using htop⟩
  exact ⟨⟨t, vt, ct⟩, fun b =>
    Subtype.ext (unitTower_eq_of_sameUnits (sameUnits_of_localCanonicalD2 _ _ ct b.property.2))⟩

end UnitTower

section SharedHelpers

variable {A B : Type u} [LinearOrder A] [LinearOrder B]

/-- 可成核布尔判定与 `Center.window? xs i (i + 3)` 精确等价。 -/
theorem canSeedCenter_eq_window3_isSome (xs : List (Seg A)) (i : Nat) :
    CanSeedCenter xs i = (Center.window? xs i (i + 3)).isSome := by
  by_cases hle : i + 3 ≤ xs.length
  · have h0 : xs[i]? = some (xs[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have h1 : xs[i + 1]? = some (xs[i + 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have h2 : xs[i + 2]? = some (xs[i + 2]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hex : xs.extract i (i + 3) =
        [xs[i]'(by omega), xs[i + 1]'(by omega), xs[i + 2]'(by omega)] := by
      apply List.ext_getElem
      · simp [List.extract]; omega
      · intro n hn _
        simp [List.extract] at hn
        rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl <;>
          simp [List.extract]
    unfold CanSeedCenter Center.window?
    have hng : ¬ (i + 3 > xs.length) := by omega
    simp only [h0, h1, h2, hng, ↓reduceIte, hex]
    by_cases hs : (seedBounds (xs[i]'(by omega)) (xs[i + 1]'(by omega)) (xs[i + 2]'(by omega))).1 ≤
        (seedBounds (xs[i]'(by omega)) (xs[i + 1]'(by omega)) (xs[i + 2]'(by omega))).2
    · simp [hs]
    · simp [hs]
  · have hgt : i + 3 > xs.length := by omega
    have h2 : xs[i + 2]? = none := List.getElem?_eq_none (by omega)
    unfold CanSeedCenter Center.window?
    simp [hgt, h2]

theorem canSeedCenter_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (i : Nat) :
    CanSeedCenter (xs.map (Seg.mapEmb f)) i = CanSeedCenter xs i := by
  rw [canSeedCenter_eq_window3_isSome, canSeedCenter_eq_window3_isSome, window?_mapEmb,
    Option.isSome_map]

theorem canSeedCenter_dual (xs : List (Seg A)) (i : Nat) :
    CanSeedCenter (xs.map dualSeg) i = CanSeedCenter xs i := by
  rw [canSeedCenter_eq_window3_isSome, canSeedCenter_eq_window3_isSome, window?_dual,
    Option.isSome_map]

theorem canSeedCenter_prefix {xs ys : List (Seg A)} (h : xs <+: ys) {i : Nat}
    (hb : i + 3 ≤ xs.length) : CanSeedCenter ys i = CanSeedCenter xs i := by
  rw [canSeedCenter_eq_window3_isSome, canSeedCenter_eq_window3_isSome, window?_prefix h hb]

theorem noSeedInside_of_len_lt3 (xs : List (Seg A)) {i j : Nat} (hlt : j < i + 3) :
    noSeedInside xs i j = true := by
  unfold noSeedInside
  have hn : ¬ (i + 3 ≤ j) := by omega
  simp [hn]

theorem noSeedInside_of_three_false (xs : List (Seg A)) {i : Nat}
    (hf : CanSeedCenter xs i = false) :
    noSeedInside xs i (i + 3) = true := by
  unfold noSeedInside
  simp [hf]

theorem noSeedInside_of_firstSeedFrom {xs : List (Seg A)} {i s : Nat}
    (h : firstSeedFrom xs i = some s) :
    noSeedInside xs i s = true := by
  have hi := firstSeedFrom_info h
  unfold noSeedInside
  split
  · rename_i h3
    apply List.all_eq_true.mpr
    intro n hn
    have hlt : n < s - i - 2 := List.mem_range.mp hn
    have hwin := hi.2.2 (i + n) (by omega) (by omega)
    rw [canSeedCenter_eq_window3_isSome, hwin]
    rfl
  · rfl

theorem hasSeedInside_of_start (xs : List (Seg A)) {i j : Nat}
    (h3 : i + 3 ≤ j) (hseed : CanSeedCenter xs i = true) :
    hasSeedInside xs i j = true := by
  unfold hasSeedInside
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true h3, ?_⟩
  apply List.any_eq_true.mpr
  exact ⟨0, List.mem_range.mpr (by omega), by simpa using hseed⟩

/-- 当 `s` 处成核且延伸终点严格小于 `xs.length` 时，前缀延拓保持 `extRun` 不变。 -/
theorem extRun_prefix_of_lt {xs ys : List (Seg A)} (h : xs <+: ys) {s : Nat}
    (hseed : CanSeedCenter xs s = true) (hlt : s + extRun xs s < xs.length) :
    extRun ys s = extRun xs s := by
  obtain ⟨rest, rfl⟩ := h
  have hle3 : s + 3 ≤ xs.length := by
    rw [canSeedCenter_eq_window3_isSome] at hseed
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hseed
    exact (win_fields hz).2.2
  unfold extRun at hlt ⊢
  rw [List.drop_append_of_le_length (by omega)]
  cases hd : xs.drop s with
  | nil =>
    have hlen := congrArg List.length hd; simp at hlen; omega
  | cons a l1 =>
    cases l1 with
    | nil =>
      have hlen := congrArg List.length hd; simp at hlen; omega
    | cons b l2 =>
      cases l2 with
      | nil =>
        have hlen := congrArg List.length hd; simp at hlen; omega
      | cons c tail =>
        simp only [hd, List.cons_append] at hlt ⊢
        split at hlt
        · rename_i hsb
          simp only [hsb, ↓reduceDIte]
          congr 1
          have hlen_drop : (xs.drop s).length = xs.length - s := List.length_drop
          rw [hd] at hlen_drop
          simp only [List.length_cons] at hlen_drop
          have htw_lt : (tail.takeWhile (fun seg =>
              decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hsb⟩ seg.range))).length <
              tail.length := by omega
          have htw_eq : ∀ (p : Seg A → Bool) (l r : List (Seg A)),
              (l.takeWhile p).length < l.length → (l ++ r).takeWhile p = l.takeWhile p := by
            intro p l r hl
            induction l with
            | nil => simp at hl
            | cons x xs' ih =>
              cases hpx : p x with
              | false => simp [hpx]
              | true =>
                simp only [List.cons_append, List.takeWhile_cons, hpx, ↓reduceIte]
                simp only [List.takeWhile_cons, hpx, ↓reduceIte, List.length_cons] at hl
                rw [ih (by omega)]
          rw [htw_eq _ tail rest htw_lt]
        · rename_i hns
          simp [hns]

private theorem takeWhile_len_le {α : Type _} (p : α → Bool) (l : List α) :
    (l.takeWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    cases hp : p a <;> simp [hp]
    omega

private theorem mem_takeWhile_true {α : Type _} (p : α → Bool) (l : List α) {x : α}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a tl ih =>
    cases hp : p a with
    | false => simp [hp] at hx
    | true =>
      simp only [List.takeWhile_cons, hp, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | htl
      · exact hp
      · exact ih htl

/-- 成核成立蕴含 `3 ≤ extRun` 且 `window? s (s + extRun)` 为 `some`。 -/
theorem window?_extRun_of_canSeed {xs : List (Seg A)} {s : Nat}
    (h : CanSeedCenter xs s = true) :
    3 ≤ extRun xs s ∧ s + extRun xs s ≤ xs.length ∧
    (Center.window? xs s (s + extRun xs s)).isSome = true := by
  have hw3 : (Center.window? xs s (s + 3)).isSome = true := by
    rwa [← canSeedCenter_eq_window3_isSome]
  obtain ⟨z0, hz0⟩ := Option.isSome_iff_exists.mp hw3
  have hle3 : s + 3 ≤ xs.length := (win_fields hz0).2.2
  cases hd : xs.drop s with
  | nil =>
    have := congrArg List.length hd; simp at this; omega
  | cons a l1 =>
    cases l1 with
    | nil =>
      have := congrArg List.length hd; simp at this; omega
    | cons b l2 =>
      cases l2 with
      | nil =>
        have := congrArg List.length hd; simp at this; omega
      | cons c tail =>
        have ha : xs[s]? = some a := by
          have := congrArg (fun l => l[0]?) hd; simpa using this
        have hb : xs[s + 1]? = some b := by
          have := congrArg (fun l => l[1]?) hd; simpa using this
        have hc : xs[s + 2]? = some c := by
          have := congrArg (fun l => l[2]?) hd; simpa using this
        have hseed : (seedBounds a b c).1 ≤ (seedBounds a b c).2 := by
          unfold CanSeedCenter at h
          rw [ha, hb, hc] at h
          exact of_decide_eq_true h
        let p : Seg A → Bool := fun seg =>
          decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hseed⟩ seg.range)
        have hext : extRun xs s = 3 + (tail.takeWhile p).length := by
          unfold extRun
          rw [hd]
          simp [hseed, p]
        have htw_le : (tail.takeWhile p).length ≤ tail.length := takeWhile_len_le p tail
        have hlen_drop : xs.length - s = tail.length + 3 := by
          have := congrArg List.length hd; simp at this; omega
        have hbound : s + extRun xs s ≤ xs.length := by omega
        have hExtract : xs.extract s (s + extRun xs s) = a :: b :: c :: tail.takeWhile p := by
          rw [List.extract_eq_take_drop, hd]
          have hsub : s + extRun xs s - s = 3 + (tail.takeWhile p).length := by omega
          rw [hsub]
          have htk : (a :: b :: c :: tail).take (3 + (tail.takeWhile p).length) =
              a :: b :: c :: tail.take (tail.takeWhile p).length := by
            have : 3 + (tail.takeWhile p).length = (tail.takeWhile p).length + 3 := Nat.add_comm _ _
            rw [this]; rfl
          rw [htk]
          have htw_take : ∀ (q : Seg A → Bool) (l : List (Seg A)),
              l.take (l.takeWhile q).length = l.takeWhile q := by
            intro q l
            induction l with
            | nil => rfl
            | cons x l' ih =>
              cases hq : q x with
              | false => simp [hq]
              | true => simp [hq, ih]
          rw [htw_take p tail]
        refine ⟨by omega, hbound, ?_⟩
        unfold Center.window?
        have hng : ¬ (s + extRun xs s > xs.length) := by omega
        simp only [hng, ↓reduceIte, hExtract, hseed, ↓reduceDIte]
        have hall : ∀ seg ∈ tail.takeWhile p,
            overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hseed⟩ seg.range := by
          intro seg hmem
          exact of_decide_eq_true (mem_takeWhile_true p tail hmem)
        rw [dite_eq_left hall]
        rfl

/-- `extRun` 截断至任意 `j ∈ [s + 3, s + extRun]` 均给出合法中枢窗口。 -/
theorem window?_le_extRun_of_canSeed {xs : List (Seg A)} {s j : Nat}
    (h : CanSeedCenter xs s = true) (h3 : s + 3 ≤ j) (hj : j ≤ s + extRun xs s) :
    (Center.window? xs s j).isSome = true := by
  obtain ⟨_, hbound, hw⟩ := window?_extRun_of_canSeed h
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
  have hwf := win_fields hz
  have hpref : xs.extract s j <+: xs.extract s (s + extRun xs s) := by
    simpa [List.extract] using List.take_prefix_take_left (l := xs.drop s) (show j - s ≤ s + extRun xs s - s by omega)
  rw [hwf.1] at hpref
  rcases hpref with ⟨t, ht⟩
  have hlenj : (xs.extract s j).length = j - s := by simp [List.extract]; omega
  cases hex : xs.extract s j with
  | nil => rw [hex] at hlenj; simp at hlenj; omega
  | cons a l1 =>
    cases l1 with
    | nil => rw [hex] at hlenj; simp at hlenj; omega
    | cons b l2 =>
      cases l2 with
      | nil => rw [hex] at hlenj; simp at hlenj; omega
      | cons c tail =>
        rw [hex] at ht
        simp only [Center.cover, List.cons_append, List.cons.injEq] at ht
        obtain ⟨rfl, rfl, rfl, htl⟩ := ht
        unfold Center.window?
        have hng : ¬ (j > xs.length) := by omega
        simp only [hng, ↓reduceIte, hex, z.seed, ↓reduceDIte]
        have hall : ∀ seg ∈ tail,
            overlaps ⟨(seedBounds z.a z.b z.c).1, (seedBounds z.a z.b z.c).2, z.seed⟩ seg.range := by
          intro seg hmem
          exact z.extension seg (by rw [← htl]; exact List.mem_append_left t hmem)
        rw [dite_eq_left hall]
        rfl

/-- `extRun xs s ≥ 9` 与 `(Center.window? xs s (s + 9)).isSome = true` 等价。 -/
theorem window9_iff_extRun_ge9 (xs : List (Seg A)) (s : Nat) :
    (Center.window? xs s (s + 9)).isSome = true ↔ CanSeedCenter xs s = true ∧ 9 ≤ extRun xs s := by
  constructor
  · intro hw
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
    have hwf := win_fields hz
    have h3 : (Center.window? xs s (s + 3)).isSome = true := by
      have hex3 : xs.extract s (s + 3) <+: xs.extract s (s + 9) := by
        simp [List.extract]
      rw [hwf.1] at hex3
      rcases hex3 with ⟨t, ht⟩
      have hlen3 : (xs.extract s (s + 3)).length = 3 := by
        simp [List.extract]
        omega
      cases h : xs.extract s (s + 3) with
      | nil => rw [h] at hlen3; simp at hlen3
      | cons a l1 =>
        cases l1 with
        | nil => rw [h] at hlen3; simp at hlen3
        | cons b l2 =>
          cases l2 with
          | nil => rw [h] at hlen3; simp at hlen3
          | cons c l3 =>
            cases l3 with
            | cons _ _ => rw [h] at hlen3; simp at hlen3
            | nil =>
              rw [h] at ht
              simp only [Center.cover, List.cons_append, List.cons.injEq] at ht
              obtain ⟨rfl, rfl, rfl, _⟩ := ht
              unfold Center.window?
              have hng : ¬ (s + 3 > xs.length) := by omega
              simp [hng, h, z.seed]
    have hcs : CanSeedCenter xs s = true := by rwa [canSeedCenter_eq_window3_isSome]
    refine ⟨hcs, ?_⟩
    have hdrop : xs.drop s = z.a :: z.b :: z.c :: (z.more ++ xs.drop (s + 9)) := by
      have h1 : xs.drop s = (xs.drop s).take 9 ++ (xs.drop s).drop 9 := (List.take_append_drop 9 _).symm
      have h2 : (xs.drop s).take 9 = xs.extract s (s + 9) := by
        simp [List.extract_eq_take_drop]
      rw [h1, h2, hwf.1, List.drop_drop]
      simp [Center.cover]
    have hmlen : z.more.length = 6 := by
      have hl := congrArg List.length hwf.1
      simp [List.extract, Center.cover] at hl
      omega
    unfold extRun
    rw [hdrop]
    simp only [z.seed, ↓reduceDIte]
    have htw_ge : z.more.length ≤ ((z.more ++ xs.drop (s + 9)).takeWhile fun seg =>
        decide (overlaps ⟨(seedBounds z.a z.b z.c).1, (seedBounds z.a z.b z.c).2, z.seed⟩ seg.range)).length := by
      have hpre : ∀ seg ∈ z.more, decide (overlaps ⟨(seedBounds z.a z.b z.c).1, (seedBounds z.a z.b z.c).2, z.seed⟩ seg.range) = true :=
        fun seg hm => decide_eq_true (z.extension seg hm)
      have haux : ∀ (p : Seg A → Bool) (l r : List (Seg A)), (∀ x ∈ l, p x = true) →
          l.length ≤ ((l ++ r).takeWhile p).length := by
        intro p l r hp
        induction l with
        | nil => simp
        | cons x l' ih =>
          simp only [List.cons_append, List.takeWhile_cons, hp x (List.mem_cons_self ..), ↓reduceIte,
            List.length_cons]
          have := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
          omega
      exact haux _ z.more (xs.drop (s + 9)) hpre
    omega
  · rintro ⟨hcs, hge⟩
    exact window?_le_extRun_of_canSeed hcs (by omega) (by omega)

/-- 设计二途径判断：中枢 `[s, e)` 在 `e = s + extRun xs s < xs.length` 处脱核，且末成员 `e - 1` 经 `xs[e]` 构成第三类破坏离开段。 -/
def breaksWithLeaveConn (xs : List (Seg A)) (s e : Nat) : Bool :=
  decide (s + 4 ≤ e) &&
    match Center.window? xs s e with
    | none => false
    | some z =>
      let pre := xs.take (e + 1)
      z.thirdAt .up pre (e - 1) || z.thirdAt .down pre (e - 1)

theorem breaksWithLeaveConn_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (s e : Nat) :
    breaksWithLeaveConn (xs.map (Seg.mapEmb f)) s e = breaksWithLeaveConn xs s e := by
  unfold breaksWithLeaveConn
  rw [window?_mapEmb]
  cases Center.window? xs s e with
  | none => rfl
  | some z =>
    simp only [Option.map_some, take_map, thirdAt_mapEmb]

theorem breaksWithLeaveConn_dual (xs : List (Seg A)) (s e : Nat) :
    breaksWithLeaveConn (xs.map dualSeg) s e = breaksWithLeaveConn xs s e := by
  unfold breaksWithLeaveConn
  rw [window?_dual]
  cases Center.window? xs s e with
  | none => rfl
  | some z =>
    simp only [Option.map_some, take_map, thirdAt_dual, Dir.flip]
    rw [Bool.or_comm]

theorem breaksWithLeaveConn_prefix {xs ys : List (Seg A)} (h : xs <+: ys) {s e : Nat}
    (he : e < xs.length) :
    breaksWithLeaveConn ys s e = breaksWithLeaveConn xs s e := by
  unfold breaksWithLeaveConn
  rw [window?_prefix h (by omega), take_prefix h (by omega)]

end SharedHelpers

section NoCapHelpers

variable {A B : Type} [LinearOrder A] [LinearOrder B]

/-- 无上限规则提取精确离开段下标 `k`（与 `firstBreakOrExpand?` 同扫描逻辑，位于 `Type 0`）。 -/
def firstBreakLeave? (xs : List (Seg A)) (seed : Nat) (requireThird : Bool) : Option Nat := do
  let z ← Center.window? xs seed (seed + extRun xs seed)
  let next ← xs[z.stop]?
  if decide (z.extendsWith next) then none else
    let start := z.stop - 1
    ((List.range (xs.length - start)).map (start + ·)).findSome? fun k => do
      let leave ← xs[k]?
      let back ← xs[k + 1]?
      let crosses := match back.dir.flip with
        | .up => decide (z.core.hi < leave.range.hi)
        | .down => decide (leave.range.lo < z.core.lo)
      let third := z.thirdAt back.dir.flip xs k
      if third then some k
      else if !requireThird && decide (k ≤ z.stop) && decide (z.start + 3 ≤ k) &&
          crosses && hasExpansionAfter xs z k then
        some k
      else none

/-- 按证据完成时刻扫描首个离开段下标 `k`（位于 `Type 0`）。 -/
def firstOnlineBreakLeave? (xs : List (Seg A)) (seed : Nat) (requireThird : Bool) : Option Nat :=
  (List.range (xs.length + 1)).findSome? fun t =>
    firstBreakLeave? (xs.take t) seed requireThird

private theorem window_start_eq {xs : List (Seg A)} {i j : Nat} {z : Center A}
    (h : Center.window? xs i j = some z) : z.start = i := by
  unfold Center.window? at h
  repeat' (first | split at h | contradiction)
  simp at h; subst z; rfl

theorem firstBreakLeave?_bounds {xs : List (Seg A)} {seed k : Nat} {req : Bool}
    (h : firstBreakLeave? xs seed req = some k) :
    seed + 3 ≤ k ∧ k + 1 < xs.length := by
  unfold firstBreakLeave? at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨next, _, h⟩ := Option.bind_eq_some_iff.mp h
  have hst := window_start_eq hz
  split at h
  · contradiction
  · obtain ⟨k', _, hk⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨leave, _, hk⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨back, hback, hk⟩ := Option.bind_eq_some_iff.mp hk
    have hlt : k' + 1 < xs.length := (List.getElem?_eq_some_iff.mp hback).1
    cases ed : back.dir.flip <;> simp only [ed] at hk <;>
      (split at hk
       · rename_i ht
         simp at hk; subst hk
         have hb : z.start + 3 ≤ k' := of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1
         exact ⟨by omega, hlt⟩
       · split at hk
         · rename_i he
           simp at hk; subst hk
           have hb : z.start + 3 ≤ k' :=
             of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
               (Bool.and_eq_true_iff.mp he).1).1).2
           exact ⟨by omega, hlt⟩
         · contradiction)

theorem firstOnlineBreakLeave?_bounds {xs : List (Seg A)} {seed k : Nat} {req : Bool}
    (h : firstOnlineBreakLeave? xs seed req = some k) :
    seed + 3 ≤ k ∧ k + 1 < xs.length := by
  unfold firstOnlineBreakLeave? at h
  obtain ⟨t, _, hit⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨h1, h2⟩ := firstBreakLeave?_bounds hit
  have hle : (xs.take t).length ≤ xs.length := by simp
  exact ⟨h1, by omega⟩

theorem firstBreakLeave?_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    firstBreakLeave? (xs.map (Seg.mapEmb f)) seed req = firstBreakLeave? xs seed req := by
  unfold firstBreakLeave?
  simp only [extRun_mapEmb, window?_mapEmb, Option.bind_eq_bind, List.length_map]
  cases Center.window? xs seed (seed + extRun xs seed) with
  | none => rfl
  | some z =>
    simp only [Option.map_some, Option.bind_some, centerMapEmb_stop, List.getElem?_map]
    cases xs[z.stop]? with
    | none => rfl
    | some next =>
      simp only [Option.map_some, Option.bind_some]
      have hext : decide ((centerMapEmb f z).extendsWith (next.mapEmb f)) = decide (z.extendsWith next) := by
        simp only [Center.extendsWith, centerMapEmb_core, Seg.mapEmb]
        exact decide_eq_decide.mpr (mapBarEmb_overlaps f z.core next.range)
      rw [hext]
      split
      · rfl
      · apply findSome?_congr
        intro k _
        cases xs[k]? with
        | none => rfl
        | some leave =>
          cases xs[k + 1]? with
          | none => rfl
          | some back =>
            simp only [Option.map_some, Option.bind_some, Seg.mapEmb, thirdAt_mapEmb,
              hasExpansionAfter_mapEmb, centerMapEmb_start]
            cases back.dir.flip <;>
              (simp only [centerMapEmb_core, mapBarEmb, emb_lt_iff]; rfl)

theorem firstOnlineBreakLeave?_mapEmb (f : OrderEmb A B) (xs : List (Seg A))
    (seed : Nat) (req : Bool) :
    firstOnlineBreakLeave? (xs.map (Seg.mapEmb f)) seed req =
      firstOnlineBreakLeave? xs seed req := by
  unfold firstOnlineBreakLeave?
  rw [List.length_map]
  congr 1; funext t
  rw [take_map, firstBreakLeave?_mapEmb]

theorem firstBreakLeave?_dual (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    firstBreakLeave? (xs.map dualSeg) seed req = firstBreakLeave? xs seed req := by
  unfold firstBreakLeave?
  simp only [extRun_dual, window?_dual, Option.bind_eq_bind, List.length_map]
  cases Center.window? xs seed (seed + extRun xs seed) with
  | none => rfl
  | some z =>
    simp only [Option.map_some, Option.bind_some, dual_stop, List.getElem?_map]
    cases xs[z.stop]? with
    | none => rfl
    | some next =>
      simp only [Option.map_some, Option.bind_some]
      have hext : decide (z.dual.extendsWith (dualSeg next)) = decide (z.extendsWith next) := by
        simp only [Center.extendsWith, dual_core, dualSeg]
        exact decide_eq_decide.mpr (dualBar_overlaps z.core next.range)
      rw [hext]
      split
      · rfl
      · apply findSome?_congr
        intro k _
        cases xs[k]? with
        | none => rfl
        | some leave =>
          cases xs[k + 1]? with
          | none => rfl
          | some back =>
            simp only [Option.map_some, Option.bind_some, dualSeg, thirdAt_dual,
              hasExpansionAfter_dual, dual_start]
            have hff : back.dir.flip.flip = back.dir := by cases back.dir <;> rfl
            rw [hff]
            cases hd : back.dir with
            | up =>
              simp only [Dir.flip, dual_core, dualBar]
              rfl
            | down =>
              simp only [Dir.flip, dual_core, dualBar]
              rfl

theorem firstOnlineBreakLeave?_dual (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    firstOnlineBreakLeave? (xs.map dualSeg) seed req = firstOnlineBreakLeave? xs seed req := by
  unfold firstOnlineBreakLeave?
  rw [List.length_map]
  congr 1; funext t
  rw [take_map, firstBreakLeave?_dual]

theorem firstOnlineBreakLeave?_prefix {xs ys : List (Seg A)} (h : xs <+: ys)
    {seed k : Nat} {req : Bool}
    (hs : firstOnlineBreakLeave? xs seed req = some k) :
    firstOnlineBreakLeave? ys seed req = some k := by
  have hlen := h.length_le
  unfold firstOnlineBreakLeave? at hs ⊢
  have hsplit : ys.length + 1 = (xs.length + 1) + (ys.length - xs.length) := by omega
  rw [hsplit, List.range_add, List.findSome?_append]
  have hcongr : (List.range (xs.length + 1)).findSome?
      (fun t => firstBreakLeave? (ys.take t) seed req) =
      (List.range (xs.length + 1)).findSome?
      (fun t => firstBreakLeave? (xs.take t) seed req) := by
    apply findSome?_congr
    intro t ht
    have ht' : t ≤ xs.length := by have := List.mem_range.mp ht; omega
    rw [take_prefix h ht']
  rw [hcongr, hs]
  rfl

/-- `firstOnlineBreakOrExpand?` 返回的 `cutEnd` 满足 `seed + 3 ≤ cutEnd < xs.length`。 -/
theorem firstBreakOrExpand?_lt_len {xs : List (Seg A)} {seed cutEnd : Nat} {req tag : Bool}
    (h : firstBreakOrExpand? xs seed req = some (cutEnd, tag)) :
    seed + 3 ≤ cutEnd ∧ cutEnd < xs.length := by
  unfold firstBreakOrExpand? at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨next, _, h⟩ := Option.bind_eq_some_iff.mp h
  have hst := window_start_eq hz
  split at h
  · contradiction
  · obtain ⟨k, _, hk⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨leave, _, hk⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨back, hback, hk⟩ := Option.bind_eq_some_iff.mp hk
    have hlt : k + 1 < xs.length := (List.getElem?_eq_some_iff.mp hback).1
    cases ed : back.dir.flip <;> simp only [ed] at hk <;>
      (split at hk
       · rename_i ht
         have hb : z.start + 3 ≤ k := of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1
         split at hk <;> (simp at hk; obtain ⟨rfl, rfl⟩ := hk; exact ⟨by omega, by omega⟩)
       · split at hk
         · rename_i he
           have hb : z.start + 3 ≤ k :=
             of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
               (Bool.and_eq_true_iff.mp he).1).1).2
           split at hk <;> (simp at hk; obtain ⟨rfl, rfl⟩ := hk; exact ⟨by omega, by omega⟩)
         · contradiction)

theorem firstOnlineBreakOrExpand?_lt_len {xs : List (Seg A)} {seed cutEnd : Nat} {req tag : Bool}
    (h : firstOnlineBreakOrExpand? xs seed req = some (cutEnd, tag)) :
    seed + 3 ≤ cutEnd ∧ cutEnd < xs.length := by
  unfold firstOnlineBreakOrExpand? at h
  obtain ⟨t, _, hit⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨h1, h2⟩ := firstBreakOrExpand?_lt_len hit
  have hle : (xs.take t).length ≤ xs.length := by simp
  exact ⟨h1, by omega⟩

end NoCapHelpers

section Evaluators

/-- 口径一（设计一）的可计算塔求值器：返回每层的 `(单元边列表, 上层段列表)`。 -/
def evalUnitTowerD1Aux (r : UnitRule.{0}) (dir : CoarseDirPolicy) (k : Nat) (s : Stage Nat) :
    Nat → List (List UnitEdge × List (Seg Nat))
  | 0 => []
  | fuel + 1 =>
    match execWalkUnit r k s.items [] 0 (s.items.length + 1) with
    | none => []
    | some es =>
      if !(es.any fun e => e.kind == .center) then []
      else
        let lc := marksOfEdges 0 es
        let lk := kindsOfEdges es
        let raw := lc.map fun i => s.raw[i]?.getD 0
        match ascendUnits s dir raw lk with
        | none => []
        | some (_, up) => (es, up.items) :: evalUnitTowerD1Aux r dir (k + 1) up fuel

def evalUnitTowerD1 (r : UnitRule.{0}) (base : AltSeq Nat) :
    List (List UnitEdge × List (Seg Nat)) :=
  evalUnitTowerD1Aux r .firstSegment 0 (Stage.bottom base) (base.items.length + 1)

/-- 口径二（设计二）的可计算塔求值器：返回每层的 `(单元边列表, 上层段列表)`。 -/
def evalUnitTowerD2Aux (r : UnitRule.{0}) (dir : CoarseDirPolicy) (k : Nat) (s : Stage Nat) :
    Nat → List (List UnitEdge × List (Seg Nat))
  | 0 => []
  | fuel + 1 =>
    if (r.ends k s.items [] 0).isEmpty then []
    else match execWalkUnit r k s.items [] 0 (s.items.length + 1) with
    | none => []
    | some [] => []
    | some es =>
      let lc := marksOfEdges 0 es
      let lk := kindsOfEdges es
      let raw := lc.map fun i => s.raw[i]?.getD 0
      match ascendUnits s dir raw lk with
      | none => []
      | some (_, up) => (es, up.items) :: evalUnitTowerD2Aux r dir (k + 1) up fuel

def evalUnitTowerD2 (r : UnitRule.{0}) (base : AltSeq Nat) :
    List (List UnitEdge × List (Seg Nat)) :=
  evalUnitTowerD2Aux r .firstSegment 0 (Stage.bottom base) (base.items.length + 1)

end Evaluators

end

end ChanExplore.Units2493
