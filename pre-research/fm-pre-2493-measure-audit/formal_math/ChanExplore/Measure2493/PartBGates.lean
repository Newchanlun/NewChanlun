import ChanExplore.Measure2493.BaseDefs

/-!
# B 项（乙的代价：准入门）规则级定律、接口律、规范塔存在唯一与一致域定理

本模块对应票 `#2493` 第 2 项（B 项）的第 1 条与第 4 条，同时为第 2 条与第 5 条提供基础定义与引理：
1. 定义门一 `gate1`（奇数长且不逆向）与门二 `gate2`（门一加凸包两端等于真实端点），
   证明二者均满足保序嵌入不变、镜像对偶不变、前缀局部性三条门定律 `GateLaws`；
2. 证明处理二（阻断起点 `vetoGateRule r g`）在任意满足确定性、三段下界与接口律的规则上，
   通用保持 `DeterministicRule`、`MinThree`、全部五项 `InterfaceLaws` 及 `LocalCanonicalUnique`，
   一次性覆盖三条现行规则乘以两门共 6 个处理二规则；
3. 分析处理一（过滤候选/扫描继续）：
   - `sameLevelRule 0 sub`：处理一与处理二逐点恒等，全部性质无条件成立；
   - `carryNineRule`：盲滤 `carryScore` 不重算会破坏 `DeterministicRule`（给出门一与门二各自 11 段反例），
     过滤 `carryClass` 后重算评分与确认的 `carryNineFilterGate` 则满足全部确定性、三段下界、五项接口律与规范塔存在唯一；
   - `noCapRule`：在单步扫描器中过滤候选切点的 `noCapFilterGate` 满足全部确定性、三段下界、五项接口律与规范塔存在唯一；
4. 证明一致域双向充要定理：对全部 12 个加门规则，加门规范塔与不加门规范塔切点表完全相同，
   当且仅当不加门规范塔每一层每一块均通过该门（`AllBlocksPassGate`）。
-/

namespace ChanExplore.Measure2493.PartB

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Limits
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws
open ChanExplore.Measure2493

section GatesAndLaws

universe u

/-- 通用候选块准入门：对任意线序价格载体、段列及候选区间 `[i, j)` 返回是否放行。 -/
structure BlockGate where
  pass : {A : Type u} → [LinearOrder A] → List (Seg A) → Nat → Nat → Bool

/-- 准入门的三条结构定律：保序嵌入不变、镜像对偶不变、前缀局部性。 -/
structure GateLaws (g : BlockGate.{u}) : Prop where
  mapEmb : ∀ {A B : Type u} [LinearOrder A] [LinearOrder B] (f : OrderEmb A B)
      (xs : List (Seg A)) (i j : Nat),
      g.pass (xs.map (Seg.mapEmb f)) i j = g.pass xs i j
  dual : ∀ {A : Type u} [LinearOrder A] (xs : List (Seg A)) (i j : Nat),
      g.pass (xs.map dualSeg) i j = g.pass xs i j
  prefixLocal : ∀ {A : Type u} [LinearOrder A] {xs ys : List (Seg A)},
      xs <+: ys → ∀ (i j : Nat), j ≤ xs.length →
      g.pass ys i j = g.pass xs i j

/-- 门一判定：合法区间、块长为奇数且不逆向。 -/
def gate1Pass {A : Type u} [LinearOrder A] (xs : List (Seg A)) (i j : Nat) : Bool :=
  decide (i < j ∧ j ≤ xs.length ∧ (j - i) % 2 = 1) &&
    match xs[i]?, xs[j - 1]? with
    | some first, some last =>
      match first.dir with
      | .up => decide (first.zigStart ≤ last.zigEnd)
      | .down => decide (last.zigEnd ≤ first.zigStart)
    | _, _ => false

/-- 门二判定：通过门一，且 `.firstSegment` 粗化块的有向凸包两端等于首尾真实端点。 -/
def gate2Pass {A : Type u} [LinearOrder A] (xs : List (Seg A)) (i j : Nat) : Bool :=
  gate1Pass xs i j &&
    match xs[i]?, xs[j - 1]?, BlockRule.coarsen xs i j .firstSegment with
    | some first, some last, some u =>
      decide (u.zigStart = first.zigStart ∧ u.zigEnd = last.zigEnd)
    | _, _, _ => false

/-- 门一：奇数长且不逆向。 -/
def gate1 : BlockGate.{u} := ⟨@gate1Pass.{u}⟩

/-- 门二：门一加凸包两端均为真实端点。 -/
def gate2 : BlockGate.{u} := ⟨@gate2Pass.{u}⟩

/-- 通过门二必通过门一。 -/
theorem gate1_of_gate2 {A : Type u} [LinearOrder A] {xs : List (Seg A)} {i j : Nat}
    (h : gate2.pass xs i j = true) : gate1.pass xs i j = true :=
  (Bool.and_eq_true_iff.mp h).1

/-- 在合法区间 `i < j ≤ xs.length` 上，门一精确等价于奇数长且非逆向块。 -/
theorem gate1_iff_odd_not_reversed {A : Type u} [LinearOrder A] {xs : List (Seg A)} {i j : Nat}
    (hij : i < j) (hj : j ≤ xs.length) :
    gate1.pass xs i j = true ↔ (j - i) % 2 = 1 ∧ isReversedBlock xs i j = false := by
  have hi : i < xs.length := by omega
  have hj1 : j - 1 < xs.length := by omega
  unfold gate1 gate1Pass isReversedBlock blockRealEndpoints?
  simp only [hij, hj, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj1,
    Bool.and_eq_true, decide_eq_true_eq, true_and]
  cases hd : (xs[i]'hi).dir
  · simp only [↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
  · simp only [↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not, not_lt]

private theorem zigStart_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (s : Seg A) :
    (s.mapEmb f).zigStart = f.apply s.zigStart := by
  cases hd : s.dir <;> simp [Seg.zigStart, Seg.mapEmb, mapBarEmb, hd]

private theorem zigEnd_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (s : Seg A) :
    (s.mapEmb f).zigEnd = f.apply s.zigEnd := by
  cases hd : s.dir <;> simp [Seg.zigEnd, Seg.mapEmb, mapBarEmb, hd]

private theorem zigStart_dual {A : Type u} [LinearOrder A] (s : Seg A) :
    (dualSeg s).zigStart = OrderDual.toDual s.zigStart := by
  cases hd : s.dir <;> simp [Seg.zigStart, dualSeg, dualBar, Dir.flip, hd]

private theorem zigEnd_dual {A : Type u} [LinearOrder A] (s : Seg A) :
    (dualSeg s).zigEnd = OrderDual.toDual s.zigEnd := by
  cases hd : s.dir <;> simp [Seg.zigEnd, dualSeg, dualBar, Dir.flip, hd]

private theorem emb_eq_iff {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (a b : A) : f.apply a = f.apply b ↔ a = b := by
  constructor
  · intro h
    exact le_antisymm ((f.le_iff a b).mp (le_of_eq h)) ((f.le_iff b a).mp (le_of_eq h.symm))
  · intro h; rw [h]

private theorem getElem?_prefix {α : Type _} {xs ys : List α} (hpre : xs <+: ys) {k : Nat}
    (hk : k < xs.length) : ys[k]? = xs[k]? := by
  obtain ⟨t, rfl⟩ := hpre
  rw [List.getElem?_append_left hk]

private theorem gate1Pass_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (xs : List (Seg A)) (i j : Nat) :
    gate1Pass (xs.map (Seg.mapEmb f)) i j = gate1Pass xs i j := by
  unfold gate1Pass
  simp only [List.length_map, List.getElem?_map]
  cases xs[i]? with
  | none => simp
  | some first =>
    cases xs[j - 1]? with
    | none => simp
    | some last =>
      simp only [Option.map_some, Seg.mapEmb]
      cases hd1 : first.dir <;> cases hd2 : last.dir <;>
        (simp only [Seg.zigStart, Seg.zigEnd, hd1, hd2, mapBarEmb]; congr 1;
         exact decide_eq_decide.mpr (f.le_iff _ _))

private theorem gate1Pass_dual {A : Type u} [LinearOrder A]
    (xs : List (Seg A)) (i j : Nat) :
    gate1Pass (xs.map dualSeg) i j = gate1Pass xs i j := by
  unfold gate1Pass
  simp only [List.length_map, List.getElem?_map]
  cases xs[i]? with
  | none => simp
  | some first =>
    cases xs[j - 1]? with
    | none => simp
    | some last =>
      simp only [Option.map_some]
      cases hd1 : first.dir <;> cases hd2 : last.dir <;>
        simp [dualSeg, dualBar, Dir.flip, Seg.zigStart, Seg.zigEnd, hd1, hd2, OrderDual.toDual_le_toDual]

private theorem gate1Pass_prefix {A : Type u} [LinearOrder A] {xs ys : List (Seg A)}
    (hpre : xs <+: ys) (i j : Nat) (hj : j ≤ xs.length) :
    gate1Pass ys i j = gate1Pass xs i j := by
  have hlen := hpre.length_le
  unfold gate1Pass
  by_cases hbd : i < j ∧ j ≤ xs.length ∧ (j - i) % 2 = 1
  · have hbd' : i < j ∧ j ≤ ys.length ∧ (j - i) % 2 = 1 := ⟨hbd.1, by omega, hbd.2.2⟩
    simp only [hbd, hbd']
    rw [getElem?_prefix hpre (by omega), getElem?_prefix hpre (by omega)]
  · have hbd' : ¬ (i < j ∧ j ≤ ys.length ∧ (j - i) % 2 = 1) := by omega
    simp [hbd, hbd']

/-- 门一满足三条门定律 `GateLaws`。 -/
theorem gate1_laws : GateLaws gate1.{u} where
  mapEmb := fun f xs i j => gate1Pass_mapEmb f xs i j
  dual := fun xs i j => gate1Pass_dual xs i j
  prefixLocal := fun hpre i j hj => gate1Pass_prefix hpre i j hj

/-- 门二满足三条门定律 `GateLaws`。 -/
theorem gate2_laws : GateLaws gate2.{u} where
  mapEmb := by
    intro A B _ _ f xs i j
    change gate2Pass (xs.map (Seg.mapEmb f)) i j = gate2Pass xs i j
    unfold gate2Pass
    rw [gate1Pass_mapEmb f xs i j, coarsen_mapEmb]
    simp only [List.getElem?_map]
    cases xs[i]? with
    | none => simp
    | some first =>
      cases xs[j - 1]? with
      | none => simp
      | some last =>
        cases BlockRule.coarsen xs i j .firstSegment with
        | none => simp
        | some u =>
          simp only [Option.map_some, zigStart_mapEmb, zigEnd_mapEmb]
          congr 1
          exact decide_eq_decide.mpr (and_congr (emb_eq_iff f _ _) (emb_eq_iff f _ _))
  dual := by
    intro A _ xs i j
    change gate2Pass (xs.map dualSeg) i j = gate2Pass xs i j
    unfold gate2Pass
    rw [gate1Pass_dual xs i j, coarsen_dual]
    simp only [List.getElem?_map]
    cases xs[i]? with
    | none => simp
    | some first =>
      cases xs[j - 1]? with
      | none => simp
      | some last =>
        cases BlockRule.coarsen xs i j .firstSegment with
        | none => simp
        | some u =>
          simp only [Option.map_some, zigStart_dual, zigEnd_dual]
          rfl
  prefixLocal := by
    intro A _ xs ys hpre i j hj
    change gate2Pass ys i j = gate2Pass xs i j
    unfold gate2Pass
    rw [gate1Pass_prefix hpre i j hj]
    cases h1 : gate1Pass xs i j with
    | false => simp
    | true =>
      have hij : i < j := (of_decide_eq_true (Bool.and_eq_true_iff.mp h1).1).1
      simp only [Bool.true_and]
      rw [getElem?_prefix hpre (by omega), getElem?_prefix hpre (by omega), coarsen_prefix hpre hj]

end GatesAndLaws

/-! ## §2 处理二（`vetoGateRule`）：通用全律保持定理与 6 个现行规则实例化 -/

section VetoTreatment

universe u

/-- 处理二（该起点不成块）：仅保留原规则占优且通过门的块尾；原占优块不过门则该起点无合法块。 -/
def vetoGateRule (r : BlockRule.{u}) (g : BlockGate.{u}) : BlockRule.{u} where
  rank k xs past i j :=
    if r.preferred k xs past i j && g.pass xs i j then r.rank k xs past i j else none
  confirmed k xs past i j :=
    r.confirmed k xs past i j && r.preferred k xs past i j && g.pass xs i j

private theorem rank_eq_of_veto {r : BlockRule.{u}} {g : BlockGate.{u}}
    {A : Type u} [LinearOrder A] {k : Nat} {xs : List (Seg A)} {past : List Nat} {i j sc : Nat}
    (h : (vetoGateRule r g).rank k xs past i j = some sc) :
    r.preferred k xs past i j = true ∧ g.pass xs i j = true ∧ r.rank k xs past i j = some sc := by
  change (if r.preferred k xs past i j && g.pass xs i j then r.rank k xs past i j else none) = some sc at h
  split at h
  · rename_i hc
    obtain ⟨hp, hg⟩ := Bool.and_eq_true_iff.mp hc
    exact ⟨hp, hg, h⟩
  · cases h

private theorem ends_mapEmb_eq {r : BlockRule.{u}} (ho : LawOrderInvariant r)
    {A B : Type u} [LinearOrder A] [LinearOrder B] (f : OrderEmb A B)
    (k : Nat) (xs : List (Seg A)) (past : List Nat) (i : Nat) :
    r.ends k (xs.map (Seg.mapEmb f)) past i = r.ends k xs past i := by
  unfold BlockRule.ends
  rw [List.length_map]
  congr 1; funext j
  split
  · rw [(ho k xs f past i j).1]
  · rfl

private theorem preferred_mapEmb_eq {r : BlockRule.{u}} (ho : LawOrderInvariant r)
    {A B : Type u} [LinearOrder A] [LinearOrder B] (f : OrderEmb A B)
    (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    r.preferred k (xs.map (Seg.mapEmb f)) past i j = r.preferred k xs past i j := by
  unfold BlockRule.preferred
  rw [(ho k xs f past i j).1, List.length_map, ends_mapEmb_eq ho f]

private theorem ends_dual_eq {r : BlockRule.{u}} (hm : LawMirrorInvariant r)
    {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A)) (past : List Nat) (i : Nat) :
    r.ends k (xs.map dualSeg) past i = r.ends k xs past i := by
  unfold BlockRule.ends
  rw [List.length_map]
  congr 1; funext j
  split
  · rw [(hm k xs past i j).1]
  · rfl

private theorem preferred_dual_eq {r : BlockRule.{u}} (hm : LawMirrorInvariant r)
    {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    r.preferred k (xs.map dualSeg) past i j = r.preferred k xs past i j := by
  unfold BlockRule.preferred
  rw [(hm k xs past i j).1, List.length_map, ends_dual_eq hm]

private theorem preferred_unique_of_det {r : BlockRule.{u}} (hd : DeterministicRule r)
    {A : Type u} [LinearOrder A] {k : Nat} {xs : List (Seg A)} {past : List Nat} {i j1 j2 : Nat}
    (h1 : r.preferred k xs past i j1 = true) (h2 : r.preferred k xs past i j2 = true) : j1 = j2 := by
  have hinfo : ∀ j, r.preferred k xs past i j = true →
      ∃ sc, (j, sc) ∈ r.ends k xs past i := by
    intro j hj
    unfold BlockRule.preferred at hj
    cases hr : r.rank k xs past i j with
    | none => simp [hr] at hj
    | some sc =>
      simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at hj
      refine ⟨sc, List.mem_filterMap.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩⟩
      simp [hj.1.1, hr]
  obtain ⟨sc1, hm1⟩ := hinfo j1 h1
  obtain ⟨sc2, hm2⟩ := hinfo j2 h2
  have hne : r.ends k xs past i ≠ [] := by intro he; rw [he] at hm1; cases hm1
  have hlen := hd k xs past i hne
  have hm1' : (j1, sc1) ∈ (r.ends k xs past i).filter (fun p => r.preferred k xs past i p.1) :=
    List.mem_filter.mpr ⟨hm1, h1⟩
  have hm2' : (j2, sc2) ∈ (r.ends k xs past i).filter (fun p => r.preferred k xs past i p.1) :=
    List.mem_filter.mpr ⟨hm2, h2⟩
  cases hf : (r.ends k xs past i).filter (fun p => r.preferred k xs past i p.1) with
  | nil => rw [hf] at hlen; simp at hlen
  | cons a rest =>
    cases rest with
    | nil =>
      rw [hf] at hm1' hm2'
      simp only [List.mem_singleton] at hm1' hm2'
      exact congrArg Prod.fst (hm1'.trans hm2'.symm)
    | cons _ _ => rw [hf] at hlen; simp at hlen

private theorem preferred_of_veto {r : BlockRule.{u}} {g : BlockGate.{u}}
    {A : Type u} [LinearOrder A] {k : Nat} {xs : List (Seg A)} {past : List Nat} {i j : Nat}
    (hp : r.preferred k xs past i j = true) (hg : g.pass xs i j = true) :
    (vetoGateRule r g).preferred k xs past i j = true := by
  unfold BlockRule.preferred at hp ⊢
  cases hr : r.rank k xs past i j with
  | none => simp [hr] at hp
  | some sc =>
    simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at hp
    have hrg : (vetoGateRule r g).rank k xs past i j = some sc := by
      simp [vetoGateRule, show r.preferred k xs past i j = true by
        unfold BlockRule.preferred; simp [hr, hp.1, hp.2], hg, hr]
    rw [hrg]
    simp only [hp.1, and_self, decide_true, Bool.true_and]
    apply List.all_eq_true.mpr
    intro e he
    obtain ⟨hlt, hle, hre⟩ := mem_ends (vetoGateRule r g) k xs he
    obtain ⟨_, _, hro⟩ := rank_eq_of_veto hre
    have hme : e ∈ r.ends k xs past i := by
      refine List.mem_filterMap.mpr ⟨e.1, List.mem_range.mpr (by omega), ?_⟩
      simp [hlt, hro]
    exact List.all_eq_true.mp hp.2 e hme

private theorem ends_pairwise_lt {r : BlockRule.{u}} {A : Type u} [LinearOrder A]
    (k : Nat) (xs : List (Seg A)) (past : List Nat) (i : Nat) :
    (r.ends k xs past i).Pairwise (fun x y => x.1 < y.1) := by
  have haux : ∀ (l : List Nat), l.Pairwise (· < ·) →
      (l.filterMap fun j => if i < j then (r.rank k xs past i j).map (fun score => (j, score)) else none).Pairwise
        (fun x y => x.1 < y.1) := by
    intro l hpw
    induction hpw with
    | nil => simp
    | @cons a t hlt _ ih =>
      simp only [List.filterMap_cons]
      by_cases hia : i < a
      · simp only [hia, ↓reduceIte]
        cases r.rank k xs past i a with
        | none => exact ih
        | some sc =>
          dsimp only [Option.map]
          rw [List.pairwise_cons]
          refine ⟨fun y hy => ?_, ih⟩
          obtain ⟨b, hb, hfb⟩ := List.mem_filterMap.mp hy
          split at hfb
          · cases hr : r.rank k xs past i b with
            | none => rw [hr] at hfb; simp at hfb
            | some scb =>
              rw [hr] at hfb; simp only [Option.some.injEq] at hfb
              rw [← hfb]; exact hlt b hb
          · cases hfb
      · simp only [hia, ↓reduceIte]
        exact ih
  exact haux (List.range (xs.length + 1)) List.pairwise_lt_range

/-- 处理二保持规则级确定性 `DeterministicRule`（只需原规则确定，对任意门无条件成立）。 -/
theorem vetoGateRule_det {r : BlockRule.{u}} (hd : DeterministicRule r) (g : BlockGate.{u}) :
    DeterministicRule (vetoGateRule r g) := by
  intro A _ k xs past i
  dsimp only
  intro hne
  have hfilt_eq : ∀ e1 e2,
      e1 ∈ (vetoGateRule r g).ends k xs past i →
      e2 ∈ (vetoGateRule r g).ends k xs past i → e1 = e2 := by
    intro e1 e2 hm1 hm2
    obtain ⟨_, _, hr1⟩ := mem_ends (vetoGateRule r g) k xs hm1
    obtain ⟨_, _, hr2⟩ := mem_ends (vetoGateRule r g) k xs hm2
    obtain ⟨hp1, _, hro1⟩ := rank_eq_of_veto hr1
    obtain ⟨hp2, _, hro2⟩ := rank_eq_of_veto hr2
    have hjeq := preferred_unique_of_det hd hp1 hp2
    have hseq : e1.2 = e2.2 := by
      rw [hjeq] at hro1
      rw [hro1] at hro2
      exact Option.some.inj hro2
    exact Prod.ext hjeq hseq
  cases he : (vetoGateRule r g).ends k xs past i with
  | nil => exact False.elim (hne he)
  | cons a rest =>
    cases rest with
    | nil =>
      have hma : (a.1, a.2) ∈ (vetoGateRule r g).ends k xs past i := by rw [he]; simp
      obtain ⟨_, _, hra⟩ := mem_ends (vetoGateRule r g) k xs hma
      obtain ⟨hpa, hga, _⟩ := rank_eq_of_veto hra
      have hpref := preferred_of_veto hpa hga
      simp [hpref]
    | cons b bs =>
      have hab : a = b := hfilt_eq a b (by rw [he]; simp) (by rw [he]; simp)
      exfalso
      have hnd := ends_pairwise_lt (r := vetoGateRule r g) k xs past i
      rw [he] at hnd
      have hlt := (List.pairwise_cons.mp hnd).1 b (by simp)
      rw [hab] at hlt
      exact Nat.lt_irrefl _ hlt

/-- 处理二保持三段下界 `MinThree`。 -/
theorem vetoGateRule_minThree {r : BlockRule.{u}} (hm : MinThree r) (g : BlockGate.{u}) :
    MinThree (vetoGateRule r g) := by
  intro A _ k xs past i j sc h
  exact hm k xs past i j sc (rank_eq_of_veto h).2.2

/-- 处理二保持接口律子句 1（边界合约）。 -/
theorem vetoGateRule_contracts {r : BlockRule.{u}} (hc : LawContracts r) (g : BlockGate.{u}) :
    LawContracts (vetoGateRule r g) := by
  intro A _ k xs past i j h
  obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp h
  exact hc k xs past i j (by simp [(rank_eq_of_veto hsc).2.2])

/-- 处理二保持接口律子句 2（成核要求）。 -/
theorem vetoGateRule_seeded {r : BlockRule.{u}} (hs : LawSeeded r) (g : BlockGate.{u}) :
    LawSeeded (vetoGateRule r g) := by
  intro A _ k xs past i j h
  obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp h
  exact hs k xs past i j (by simp [(rank_eq_of_veto hsc).2.2])

/-- 处理二保持接口律子句 3（序嵌入不变）。 -/
theorem vetoGateRule_orderInvariant {r : BlockRule.{u}} {g : BlockGate.{u}}
    (ho : LawOrderInvariant r) (hg : GateLaws g) :
    LawOrderInvariant (vetoGateRule r g) := by
  intro A B _ _ k xs f past i j
  have hr := ho k xs f past i j
  have hp := preferred_mapEmb_eq ho f k xs past i j
  have hgp := hg.mapEmb f xs i j
  simp [vetoGateRule, hr.1, hr.2, hp, hgp]

/-- 处理二保持接口律子句 4（镜像对偶不变）。 -/
theorem vetoGateRule_mirrorInvariant {r : BlockRule.{u}} {g : BlockGate.{u}}
    (hm : LawMirrorInvariant r) (hg : GateLaws g) :
    LawMirrorInvariant (vetoGateRule r g) := by
  intro A _ k xs past i j
  have hr := hm k xs past i j
  have hp := preferred_dual_eq hm k xs past i j
  have hgp := hg.dual xs i j
  simp [vetoGateRule, hr.1, hr.2, hp, hgp]

/-- 处理二保持接口律子句 5（已确认前缀稳定）。 -/
theorem vetoGateRule_stable {r : BlockRule.{u}} {g : BlockGate.{u}}
    (hc : LawContracts r) (hst : LawStable r) (hg : GateLaws g) :
    LawStable (vetoGateRule r g) := by
  intro A _ k xs ys past i j hcf hpre
  change (r.confirmed k xs past i j && r.preferred k xs past i j && g.pass xs i j) = true at hcf
  simp only [Bool.and_eq_true] at hcf
  obtain ⟨⟨hcf_r, hpref_x⟩, hgx⟩ := hcf
  obtain ⟨hsome_x, _, hr_eq, hpref_y, hcf_y⟩ := hst k xs ys past i j hcf_r hpre
  have hbd := hc k xs past i j hsome_x
  have hgy : g.pass ys i j = true := (hg.prefixLocal hpre i j hbd.2).trans hgx
  refine ⟨?_, preferred_of_veto hpref_x hgx, ?_, preferred_of_veto hpref_y hgy, ?_⟩
  · simp [vetoGateRule, hpref_x, hgx, hsome_x]
  · simp [vetoGateRule, hpref_x, hpref_y, hgx, hgy, hr_eq]
  · simp [vetoGateRule, hcf_y, hpref_y, hgy]

/-- 处理二保持完整主干五项接口律 `InterfaceLaws`。 -/
theorem vetoGateRule_interfaceLaws {r : BlockRule.{u}} {g : BlockGate.{u}}
    (hc : LawContracts r) (hs : LawSeeded r) (ho : LawOrderInvariant r)
    (hm : LawMirrorInvariant r) (hst : LawStable r) (hg : GateLaws g) :
    InterfaceLaws (vetoGateRule r g) :=
  interfaceLaws_of_clauses
    (vetoGateRule_contracts hc g) (vetoGateRule_seeded hs g)
    (vetoGateRule_orderInvariant ho hg) (vetoGateRule_mirrorInvariant hm hg)
    (vetoGateRule_stable hc hst hg)

/-- 处理二在任意有限交替段列上存在切点唯一的主干局部规范塔。 -/
theorem vetoGateRule_localCanonicalUnique {r : BlockRule.{u}} (hd : DeterministicRule r)
    (hm : MinThree r) (g : BlockGate.{u})
    {P : Type u} [LinearOrder P] {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique (vetoGateRule r g) dir base :=
  localCanonical_exists_unique (vetoGateRule_det hd g) (vetoGateRule_minThree hm g (A := P))

/-! ### 6 个现行规则处理二变体的直接实例化 -/

abbrev carryNineVeto (p : CarryNineParams) (g : BlockGate.{u}) : BlockRule.{u} :=
  vetoGateRule (carryNineRule p) g

abbrev noCapVeto (g : BlockGate.{0}) : BlockRule.{0} :=
  vetoGateRule noCapRule g

abbrev sameLevel0Veto (sub : BlockRule.{u}) (g : BlockGate.{u}) : BlockRule.{u} :=
  vetoGateRule (sameLevelRule 0 sub) g

theorem carryNineVeto_allLaws (p : CarryNineParams) {g : BlockGate.{u}} (hg : GateLaws g) :
    DeterministicRule (carryNineVeto p g) ∧ MinThree (carryNineVeto p g) ∧
    InterfaceLaws (carryNineVeto p g) :=
  ⟨vetoGateRule_det (carry_det_param p) g,
   vetoGateRule_minThree (carry_minThree_param p) g,
   vetoGateRule_interfaceLaws (carryNine_contracts p) (carryNine_seeded p)
     (carryNine_orderInvariant p) (carryNine_mirrorInvariant p) (carryNine_stable p) hg⟩

theorem noCapVeto_allLaws {g : BlockGate.{0}} (hg : GateLaws g) :
    DeterministicRule (noCapVeto g) ∧ MinThree (noCapVeto g) ∧ InterfaceLaws (noCapVeto g) :=
  ⟨vetoGateRule_det nocap_det g,
   vetoGateRule_minThree nocap_minThree g,
   vetoGateRule_interfaceLaws nocap_contracts nocap_seeded
     nocap_orderInvariant nocap_mirrorInvariant nocap_stable hg⟩

private theorem sameLevel0_contracts (sub : BlockRule.{u}) : LawContracts (sameLevelRule 0 sub) := by
  intro A _ k xs past i j h
  cases k with
  | zero =>
    simp only [sameLevelRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true, Bool.true_and] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hc.2
      have hwf := window?_le_len hz
      exact ⟨by omega, hwf.2⟩
    · simp at h
  | succ _ => simp [sameLevelRule] at h

private theorem sameLevel0_seeded (sub : BlockRule.{u}) : LawSeeded (sameLevelRule 0 sub) := by
  intro A _ k xs past i j h
  cases k with
  | zero =>
    simp only [sameLevelRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true, Bool.true_and] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hj : j = i + 3 := hc.1
      subst hj
      refine ⟨by omega, ?_⟩
      simp only [Nat.add_sub_cancel_left, show (3 : Nat) - 2 = 1 by decide, List.range_one,
        List.any_cons, List.any_nil, Bool.or_false, Nat.add_zero]
      exact canSeedCenter_of_window3 hc.2
    · simp at h
  | succ _ => simp [sameLevelRule] at h

private theorem sameLevel0_orderInvariant (sub : BlockRule.{u}) : LawOrderInvariant (sameLevelRule 0 sub) := by
  intro A B _ _ k xs f past i j
  cases k with
  | zero =>
    have hw : (Center.window? (xs.map (Seg.mapEmb f)) i j).isSome = (Center.window? xs i j).isSome := by
      rw [window?_mapEmb]; cases Center.window? xs i j <;> rfl
    simp [sameLevelRule, hw]
  | succ _ => simp [sameLevelRule]

private theorem sameLevel0_mirrorInvariant (sub : BlockRule.{u}) : LawMirrorInvariant (sameLevelRule 0 sub) := by
  intro A _ k xs past i j
  cases k with
  | zero =>
    have hw : (Center.window? (xs.map dualSeg) i j).isSome = (Center.window? xs i j).isSome := by
      rw [window?_dual]; cases Center.window? xs i j <;> rfl
    simp [sameLevelRule, hw]
  | succ _ => simp [sameLevelRule]

private theorem sameLevel0_stable (sub : BlockRule.{u}) : LawStable (sameLevelRule 0 sub) := by
  intro A _ k xs ys past i j hcf hpre
  cases k with
  | zero =>
    simp only [sameLevelRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true, Bool.true_and] at hcf
    obtain ⟨hj, hwin⟩ := Bool.and_eq_true_iff.mp hcf
    have hjeq : j = i + 3 := beq_iff_eq.mp hj
    subst hjeq
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hwin
    have hle := (window?_le_len hz).2
    have hwy : (Center.window? ys i (i + 3)).isSome = true := by rw [window?_prefix hpre hle, hz]; rfl
    have hpref : ∀ (zs : List (Seg A)), i + 3 ≤ zs.length → (Center.window? zs i (i + 3)).isSome = true →
        (sameLevelRule 0 sub).preferred 0 zs past i (i + 3) = true := by
      intro zs hzl hzw
      unfold BlockRule.preferred
      have hr : (sameLevelRule 0 sub).rank 0 zs past i (i + 3) = some 0 := by
        simp only [sameLevelRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true, Bool.true_and, hzw]
      rw [hr]
      simp only [show i < i + 3 by omega, hzl, and_self, decide_true, Bool.true_and]
      apply List.all_eq_true.mpr; intro e he
      obtain ⟨_, _, hre⟩ := mem_ends (sameLevelRule 0 sub) 0 zs he
      simp only [sameLevelRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true, Bool.true_and] at hre
      split at hre
      · injection hre with h0; rw [← h0]; exact decide_eq_true (le_refl 0)
      · cases hre
    have hlen := hpre.length_le
    refine ⟨by simp only [sameLevelRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true,
        Bool.true_and, hwin, Option.isSome_some],
      hpref xs hle hwin,
      by simp only [sameLevelRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true,
        Bool.true_and, hwin, hwy],
      hpref ys (by omega) hwy,
      by simp only [sameLevelRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true,
        Bool.true_and, hwy]⟩
  | succ _ => simp [sameLevelRule] at hcf

theorem sameLevel0Veto_allLaws (sub : BlockRule.{u}) {g : BlockGate.{u}} (hg : GateLaws g) :
    DeterministicRule (sameLevel0Veto sub g) ∧ MinThree (sameLevel0Veto sub g) ∧
    InterfaceLaws (sameLevel0Veto sub g) :=
  ⟨vetoGateRule_det (sameLevel_zero_det sub) g,
   vetoGateRule_minThree (sameLevel_zero_minThree sub) g,
   vetoGateRule_interfaceLaws (sameLevel0_contracts sub) (sameLevel0_seeded sub)
     (sameLevel0_orderInvariant sub) (sameLevel0_mirrorInvariant sub) (sameLevel0_stable sub) hg⟩

end VetoTreatment

/-! ## §3 处理一（过滤候选/扫描继续）的三条现行规则定理与盲滤反例 -/

section FilterTreatment

universe u

/-! ### 3.1 同级别 0：处理一与处理二逐点恒等 -/

/-- 同级别 0 处理一：直接过滤唯一候选 `j = i + 3`。 -/
def sameLevel0FilterGate (g : BlockGate.{u}) : BlockRule.{u} where
  rank k xs _ i j :=
    if k == 0 && j == i + 3 && (Center.window? xs i j).isSome && g.pass xs i j then some 0 else none
  confirmed k xs _ i j :=
    k == 0 && j == i + 3 && (Center.window? xs i j).isSome && g.pass xs i j

/-- 同级别 0 上，处理一与处理二的 `rank` 与 `confirmed` 逐点相等。 -/
theorem sameLevel0Filter_eq_veto (sub : BlockRule.{u}) (g : BlockGate.{u})
    {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    (sameLevel0FilterGate g).rank k xs past i j =
      (sameLevel0Veto sub g).rank k xs past i j ∧
    (sameLevel0FilterGate g).confirmed k xs past i j =
      (sameLevel0Veto sub g).confirmed k xs past i j := by
  cases k with
  | succ _ => simp [sameLevel0FilterGate, sameLevel0Veto, vetoGateRule, sameLevelRule, BlockRule.preferred]
  | zero =>
    by_cases hcond : j = i + 3 ∧ (Center.window? xs i j).isSome = true
    · obtain ⟨hjeq, hwin⟩ := hcond
      subst hjeq
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hwin
      have hle := (window?_le_len hz).2
      have hpref : (sameLevelRule 0 sub).preferred 0 xs past i (i + 3) = true := by
        unfold BlockRule.preferred
        have hr : (sameLevelRule 0 sub).rank 0 xs past i (i + 3) = some 0 := by
          simp only [sameLevelRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true, Bool.true_and, hwin]
        rw [hr]
        simp only [show i < i + 3 by omega, hle, and_self, decide_true, Bool.true_and]
        apply List.all_eq_true.mpr; intro e he
        obtain ⟨_, _, hre⟩ := mem_ends (sameLevelRule 0 sub) 0 xs he
        simp only [sameLevelRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true, Bool.true_and] at hre
        split at hre
        · injection hre with h0; rw [← h0]; exact decide_eq_true (le_refl 0)
        · cases hre
      cases hg : g.pass xs i (i + 3) <;>
        (simp only [sameLevel0FilterGate, sameLevel0Veto, vetoGateRule, hpref, hg];
         simp [sameLevelRule, hwin])
    · have hfalse : (j == i + 3 && (Center.window? xs i j).isSome) = false := by
        apply Bool.eq_false_iff.mpr; intro h
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
        exact hcond ⟨beq_iff_eq.mp h1, h2⟩
      have hpref : (sameLevelRule 0 sub).preferred 0 xs past i j = false := by
        unfold BlockRule.preferred
        have hr : (sameLevelRule 0 sub).rank 0 xs past i j = none := by
          simp only [sameLevelRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true, Bool.true_and,
            hfalse, Bool.false_eq_true]
        rw [hr]
      simp only [sameLevel0FilterGate, sameLevel0Veto, vetoGateRule, hpref]
      simp [sameLevelRule, hfalse]

theorem sameLevel0Filter_allLaws (sub : BlockRule.{u}) {g : BlockGate.{u}} (hg : GateLaws g) :
    DeterministicRule (sameLevel0FilterGate g) ∧
    MinThree (sameLevel0FilterGate g) ∧
    InterfaceLaws (sameLevel0FilterGate g) := by
  have heq : sameLevel0FilterGate g = sameLevel0Veto sub g := by
    cases h1 : sameLevel0FilterGate g
    cases h2 : sameLevel0Veto sub g
    congr
    · funext A _ k xs past i j
      have h := (sameLevel0Filter_eq_veto sub g k xs past i j).1
      rw [h1, h2] at h; exact h
    · funext A _ k xs past i j
      have h := (sameLevel0Filter_eq_veto sub g k xs past i j).2
      rw [h1, h2] at h; exact h
  rw [heq]
  exact sameLevel0Veto_allLaws sub hg

/-! ### 3.2 默认九段盲滤反例：仅滤 `carryScore` 不重算会破坏 `DeterministicRule` -/

/-- 盲滤构造：直接按门滤去 `r.rank`，不重新计算占优分数。 -/
def naiveFilterRule (r : BlockRule.{u}) (g : BlockGate.{u}) : BlockRule.{u} where
  rank k xs past i j := if g.pass xs i j then r.rank k xs past i j else none
  confirmed k xs past i j := g.pass xs i j && r.confirmed k xs past i j

def psNaiveG1 : List Nat := [1, 6, 1, 4, 0, 7, 5, 6, 2, 5, 3, 7]
def psNaiveG2 : List Nat := [11, 5, 7, 6, 10, 4, 5, 4, 10, 4, 5, 2]

/-- 反例（门一）：盲滤默认九段规则破坏 `DeterministicRule`（11 段折线起点 0，原唯一 2 分候选 `[0, 8)` 为偶长被滤去，
    余下 `[0, 9)` 与 `[0, 11)` 同为 1 分并列最大）。 -/
theorem naiveFilter_carryNine_gate1_not_det :
    ¬ DeterministicRule (naiveFilterRule (carryNineRule .default) gate1.{0}) := by
  intro hd
  let xs := prices psNaiveG1
  have hne : (naiveFilterRule (carryNineRule .default) gate1.{0}).ends 0 xs [] 0 ≠ [] := by
    decide +kernel
  have h1 := hd 0 xs [] 0 hne
  have h2 : (((naiveFilterRule (carryNineRule .default) gate1.{0}).ends 0 xs [] 0).filter
      (fun p => (naiveFilterRule (carryNineRule .default) gate1.{0}).preferred 0 xs [] 0 p.1)).length = 2 := by
    decide +kernel
  omega

/-- 反例（门二）：盲滤默认九段规则破坏 `DeterministicRule`（11 段折线起点 0，原唯一 2 分候选 `[0, 8)` 不过门二被滤去，
    余下 `[0, 9)` 与 `[0, 11)` 同为 1 分并列最大）。 -/
theorem naiveFilter_carryNine_gate2_not_det :
    ¬ DeterministicRule (naiveFilterRule (carryNineRule .default) gate2.{0}) := by
  intro hd
  let xs := prices psNaiveG2
  have hne : (naiveFilterRule (carryNineRule .default) gate2.{0}).ends 0 xs [] 0 ≠ [] := by
    decide +kernel
  have h1 := hd 0 xs [] 0 hne
  have h2 : (((naiveFilterRule (carryNineRule .default) gate2.{0}).ends 0 xs [] 0).filter
      (fun p => (naiveFilterRule (carryNineRule .default) gate2.{0}).preferred 0 xs [] 0 p.1)).length = 2 := by
    decide +kernel
  omega

/-! ### 3.3 默认九段正确处理一（`carryNineFilterGate`）：过滤候选类后重算占优分与确认 -/

/-- 过滤后的九段候选类别。 -/
def carryClassGate (p : CarryNineParams) (g : BlockGate.{u}) {A : Type u} [LinearOrder A]
    (xs : List (Seg A)) (past : List Nat) (i j : Nat) : Option Nat :=
  if g.pass xs i j then carryClass p xs past i j else none

/-- 在过门候选集合内部按与现行相同的占优次序重新打分。 -/
def carryScoreGate (p : CarryNineParams) (g : BlockGate.{u}) {A : Type u} [LinearOrder A]
    (xs : List (Seg A)) (past : List Nat) (i j : Nat) : Option Nat :=
  match carryClassGate p g xs past i j with
  | some 1 => some (if (List.range j).any (fun t => carryClassGate p g xs past i t == some 1) then 1 else 2)
  | some 0 => some 0
  | _ => none

/-- 九段规则的正确处理一：过滤 `carryClass` 后重算 `carryScore` 与 `confirmed`。 -/
def carryNineFilterGate (p : CarryNineParams) (g : BlockGate.{u}) : BlockRule.{u} where
  rank _ xs past i j := carryScoreGate p g xs past i j
  confirmed _ xs past i j :=
    carryScoreGate p g xs past i j == some 2 ||
      (p.timing == .coreBroken && atCarryCap p xs i j && g.pass xs i j &&
        !(List.range j).any (fun t => carryClassGate p g xs past i t == some 1))

private theorem carryClassGate_eq_some {p : CarryNineParams} {g : BlockGate.{u}}
    {A : Type u} [LinearOrder A] {xs : List (Seg A)} {past : List Nat} {i j c : Nat}
    (h : carryClassGate p g xs past i j = some c) :
    g.pass xs i j = true ∧ carryClass p xs past i j = some c := by
  unfold carryClassGate at h
  split at h
  · exact ⟨‹_›, h⟩
  · cases h

private theorem carryScoreGate_info {p : CarryNineParams} {g : BlockGate.{u}}
    {A : Type u} [LinearOrder A] {xs : List (Seg A)} {past : List Nat} {i j sc : Nat}
    (h : carryScoreGate p g xs past i j = some sc) :
    (carryClassGate p g xs past i j = some 0 ∧ sc = 0) ∨
    (carryClassGate p g xs past i j = some 1 ∧
      (sc = 1 ∨ (sc = 2 ∧ ∀ t < j, carryClassGate p g xs past i t ≠ some 1))) := by
  unfold carryScoreGate at h
  cases hc : carryClassGate p g xs past i j with
  | none => simp [hc] at h
  | some cls =>
    cases cls with
    | zero => simp [hc] at h; exact Or.inl ⟨rfl, h.symm⟩
    | succ n =>
      cases n with
      | zero =>
        simp only [hc] at h
        right; refine ⟨rfl, ?_⟩
        split at h
        · left; simpa using h.symm
        · right; refine ⟨by simpa using h.symm, fun t ht hct => ?_⟩
          rename_i hno
          exact hno (List.any_eq_true.mpr ⟨t, List.mem_range.mpr ht, beq_iff_eq.mpr hct⟩)
      | succ _ => simp [hc] at h

private theorem carryScoreGate_le_two {p : CarryNineParams} {g : BlockGate.{u}}
    {A : Type u} [LinearOrder A] {xs : List (Seg A)} {past : List Nat} {i j sc : Nat}
    (h : carryScoreGate p g xs past i j = some sc) : sc ≤ 2 := by
  rcases carryScoreGate_info h with ⟨_, rfl⟩ | ⟨_, rfl | ⟨rfl, _⟩⟩ <;> omega

private theorem carryScoreGate_some_implies_orig_some {p : CarryNineParams} {g : BlockGate.{u}}
    {A : Type u} [LinearOrder A] {xs : List (Seg A)} {past : List Nat} {i j sc : Nat}
    (h : carryScoreGate p g xs past i j = some sc) :
    ((carryNineRule p).rank 0 xs past i j).isSome = true ∧ g.pass xs i j = true := by
  rcases carryScoreGate_info h with ⟨hc0, _⟩ | ⟨hc1, _⟩
  · obtain ⟨hg, ho⟩ := carryClassGate_eq_some hc0
    exact ⟨by simp [carryNineRule, carryScore, ho], hg⟩
  · obtain ⟨hg, ho⟩ := carryClassGate_eq_some hc1
    exact ⟨by simp [carryNineRule, carryScore, ho], hg⟩

private theorem carryClass_zero_unique {A : Type u} [LinearOrder A] {p : CarryNineParams}
    {xs : List (Seg A)} {past : List Nat} {i j l : Nat}
    (a : carryClass p xs past i j = some 0) (b : carryClass p xs past i l = some 0) : j = l := by
  wlog hle : j ≤ l generalizing j l
  · exact (this b a (by omega)).symm
  have hinfo : ∀ m, carryClass p xs past i m = some 0 →
      ∃ s, carrySeed? p xs (carryStart p i) = some s ∧
        ((p.timing = .coreBroken ∧ m = s + 9 ∧ (Center.window? xs s m).isSome = true) ∨
         (p.timing = .seeded ∧ m = s + 3) ∨
         (p.timing = .coreBroken ∧ m < s + 9 ∧
           ∃ (z : Center A) (v : Seg A),
             Center.window? xs s m = some z ∧ xs[m]? = some v ∧ ¬ z.extendsWith v)) := by
    intro m hm
    unfold carryClass at hm
    cases hs : carrySeed? p xs (carryStart p i) with
    | none => simp [hs] at hm
    | some s =>
      refine ⟨s, rfl, ?_⟩
      simp only [hs, Option.bind_eq_bind, Option.bind_some] at hm
      split at hm
      · contradiction
      · split at hm
        · rename_i hcap
          split at hm
          · contradiction
          · rename_i hjne
            split at hm
            · simp at hm
            · split at hm
              · contradiction
              · rename_i htim
                have hcb : p.timing = .coreBroken := by
                  cases ht : p.timing <;> simp [ht] at htim ⊢
                have hmeq : m = s + 9 := by simpa using hjne
                have hwin : (Center.window? xs s (s + 9)).isSome = true :=
                  (Bool.and_eq_true_iff.mp hcap).2
                exact Or.inl ⟨hcb, hmeq, hmeq ▸ hwin⟩
        · split at hm
          · simp at hm
          · split at hm
            · contradiction
            · cases htim : p.timing with
              | seeded =>
                simp only [htim] at hm
                split at hm
                · exact Or.inr (Or.inl ⟨rfl, beq_iff_eq.mp ‹_›⟩)
                · contradiction
              | coreBroken =>
                simp only [htim] at hm
                cases hw : Center.window? xs s m with
                | none => simp [hw] at hm
                | some z =>
                  cases hv : xs[m]? with
                  | none => simp [hw, hv] at hm
                  | some v =>
                    simp only [hw, hv] at hm
                    split at hm
                    · exact Or.inr (Or.inr ⟨rfl, by omega, z, v, rfl, rfl, of_decide_eq_true ‹_›⟩)
                    · contradiction
  have hbef : ∀ {s m1 m2 : Nat} {z1 z2 : Center A} {v : Seg A},
      Center.window? xs s m1 = some z1 → Center.window? xs s m2 = some z2 →
      m1 < m2 → xs[m1]? = some v → z1.extendsWith v := by
    intro s m1 m2 z1 z2 v hz1 hz2 hlt hv
    have hw1 := win_fields hz1
    have hw2 := win_fields hz2
    have hcore : z1.core = z2.core := by
      have hget : ∀ k, k < 3 → z1.cover[k]? = z2.cover[k]? := by
        intro k hk
        have h1 : k < m1 - s := by omega
        have h2 : k < m2 - s := by omega
        rw [← hw1.1, ← hw2.1, List.extract_eq_take_drop, List.extract_eq_take_drop,
          List.getElem?_take_of_lt h1, List.getElem?_take_of_lt h2,
          List.getElem?_drop]
      have h0 := hget 0 (by omega)
      have h1 := hget 1 (by omega)
      have h2 := hget 2 (by omega)
      simp only [Center.cover, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h0 h1 h2
      unfold Center.core
      apply bar_ext <;> simp [Center.seedBounds, h0, h1, h2]
    have hmem : v ∈ z2.cover := by
      have hget : z2.cover[m1 - s]? = some v := by
        rw [← hw2.1, List.extract_eq_take_drop, List.getElem?_take_of_lt (by omega),
          List.getElem?_drop, show s + (m1 - s) = m1 by omega, hv]
      exact List.mem_of_getElem? hget
    rw [Center.extendsWith, hcore]
    simp only [Center.cover, List.mem_cons] at hmem
    rcases hmem with rfl | rfl | rfl | hm
    · unfold overlaps Center.core Center.seedBounds
      have h1 : z2.a.range.lo ≤ max (max z2.a.range.lo z2.b.range.lo) z2.c.range.lo :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      have h2 : min (min z2.a.range.hi z2.b.range.hi) z2.c.range.hi ≤ z2.a.range.hi :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      rw [max_eq_left h1, min_eq_left h2]; exact z2.seed
    · unfold overlaps Center.core Center.seedBounds
      have h1 : z2.b.range.lo ≤ max (max z2.a.range.lo z2.b.range.lo) z2.c.range.lo :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      have h2 : min (min z2.a.range.hi z2.b.range.hi) z2.c.range.hi ≤ z2.b.range.hi :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      rw [max_eq_left h1, min_eq_left h2]; exact z2.seed
    · unfold overlaps Center.core Center.seedBounds
      have h1 : z2.c.range.lo ≤ max (max z2.a.range.lo z2.b.range.lo) z2.c.range.lo :=
        le_max_right _ _
      have h2 : min (min z2.a.range.hi z2.b.range.hi) z2.c.range.hi ≤ z2.c.range.hi :=
        min_le_right _ _
      rw [max_eq_left h1, min_eq_left h2]; exact z2.seed
    · exact z2.extension v hm
  by_contra hne
  obtain ⟨s, hs, h1⟩ := hinfo j a
  obtain ⟨q, hq, h2⟩ := hinfo l b
  rw [hs] at hq; cases hq
  rcases h1 with ⟨ht1, rfl, _⟩ | ⟨ht1, rfl⟩ | ⟨ht1, hj9, z1, v, hz1, hv, hne1⟩
  · rcases h2 with ⟨_, rfl, _⟩ | ⟨ht2, _⟩ | ⟨_, hl9, _⟩ <;> [omega; (rw [ht1] at ht2; cases ht2); omega]
  · rcases h2 with ⟨ht2, _, _⟩ | ⟨_, rfl⟩ | ⟨ht2, _, _⟩ <;> [(rw [ht1] at ht2; cases ht2); omega; (rw [ht1] at ht2; cases ht2)]
  · rcases h2 with ⟨_, rfl, hw⟩ | ⟨ht2, _⟩ | ⟨_, _, z2, _, hz2, _, _⟩
    · obtain ⟨z2, hz2⟩ := Option.isSome_iff_exists.mp hw
      exact hne1 (hbef hz1 hz2 (by omega) hv)
    · rw [ht1] at ht2; cases ht2
    · exact hne1 (hbef hz1 hz2 (by omega) hv)

private theorem upgraded_scoreGate_exists {A : Type u} [LinearOrder A] {p : CarryNineParams}
    {g : BlockGate.{u}} {xs : List (Seg A)} {past : List Nat} {i j : Nat}
    (h : carryClassGate p g xs past i j = some 1) :
    ∃ t, t ≤ j ∧ carryClassGate p g xs past i t = some 1 ∧
      carryScoreGate p g xs past i t = some 2 := by
  classical
  let P : Nat → Prop := fun t => carryClassGate p g xs past i t = some 1
  have hex : ∃ t, P t := ⟨j, h⟩
  let t := Nat.find hex
  have ht : carryClassGate p g xs past i t = some 1 := Nat.find_spec hex
  have hle : t ≤ j := Nat.find_min' hex h
  have hno : ((List.range t).any (fun u => carryClassGate p g xs past i u == some 1)) = false := by
    apply Bool.eq_false_iff.mpr
    intro ha
    obtain ⟨u, hu, hcu⟩ := List.any_eq_true.mp ha
    exact Nat.find_min hex (List.mem_range.mp hu) (beq_iff_eq.mp hcu)
  exact ⟨t, hle, ht, by simp [carryScoreGate, ht, hno]⟩

private theorem det_of_unique_preferred {r : BlockRule.{u}}
    (huniq : ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j1 j2 : Nat),
      r.preferred k xs past i j1 = true → r.preferred k xs past i j2 = true → j1 = j2) :
    DeterministicRule r := by
  intro A _ k xs past i
  dsimp only
  intro hne
  have hmax : ∃ e ∈ r.ends k xs past i, ∀ q ∈ r.ends k xs past i, q.2 ≤ e.2 := by
    have haux : ∀ (l : List (Nat × Nat)), l ≠ [] → ∃ e ∈ l, ∀ q ∈ l, q.2 ≤ e.2 := by
      intro l
      induction l with
      | nil => intro h; exact False.elim (h rfl)
      | cons a rest ih =>
        intro _
        cases rest with
        | nil => exact ⟨a, by simp, fun q hq => by simp at hq; subst hq; exact le_refl _⟩
        | cons b bs =>
          obtain ⟨m, hm, hle⟩ := ih (by simp)
          by_cases hab : a.2 ≤ m.2
          · refine ⟨m, List.mem_cons_of_mem _ hm, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact hab
            · exact hle q hq
          · refine ⟨a, List.mem_cons_self, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact le_refl _
            · exact le_trans (hle q hq) (by omega)
    exact haux _ hne
  obtain ⟨e, hme, hge⟩ := hmax
  obtain ⟨hlt, hle, hre⟩ := mem_ends r k xs hme
  have hpe : r.preferred k xs past i e.1 = true := by
    unfold BlockRule.preferred
    rw [hre]
    simp only [hlt, hle, and_self, decide_true, Bool.true_and]
    exact List.all_eq_true.mpr (fun q hq => decide_eq_true (hge q hq))
  have hmem_f : e ∈ (r.ends k xs past i).filter (fun p => r.preferred k xs past i p.1) :=
    List.mem_filter.mpr ⟨hme, hpe⟩
  have hpw := ends_pairwise_lt (r := r) k xs past i
  have hpw_f := hpw.filter (fun p => r.preferred k xs past i p.1)
  cases hf : (r.ends k xs past i).filter (fun p => r.preferred k xs past i p.1) with
  | nil => rw [hf] at hmem_f; cases hmem_f
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      exfalso
      rw [hf] at hpw_f
      have hlt_ab := (List.pairwise_cons.mp hpw_f).1 b (by simp)
      have ha_m : a ∈ (r.ends k xs past i).filter (fun p => r.preferred k xs past i p.1) := by rw [hf]; simp
      have hb_m : b ∈ (r.ends k xs past i).filter (fun p => r.preferred k xs past i p.1) := by rw [hf]; simp
      have heq := huniq k xs past i a.1 b.1 (List.mem_filter.mp ha_m).2 (List.mem_filter.mp hb_m).2
      omega

/-- 九段正确处理一满足规则级确定性 `DeterministicRule`。 -/
theorem carryNineFilterGate_det (p : CarryNineParams) (g : BlockGate.{u}) :
    DeterministicRule (carryNineFilterGate p g) := by
  apply det_of_unique_preferred
  intro A _ k xs past i j1 j2 hp1 hp2
  have hpref_info : ∀ j, (carryNineFilterGate p g).preferred k xs past i j = true →
      ∃ sc, i < j ∧ j ≤ xs.length ∧ carryScoreGate p g xs past i j = some sc ∧
        ∀ m sc', i < m → m ≤ xs.length → carryScoreGate p g xs past i m = some sc' → sc' ≤ sc := by
    intro j hp
    unfold BlockRule.preferred at hp
    cases hr : carryScoreGate p g xs past i j with
    | none => simp [carryNineFilterGate, hr] at hp
    | some sc =>
      simp only [carryNineFilterGate, hr, Bool.and_eq_true, decide_eq_true_eq] at hp
      refine ⟨sc, hp.1.1, hp.1.2, rfl, fun m sc' hm1 hm2 hrm => ?_⟩
      have hm : (m, sc') ∈ (carryNineFilterGate p g).ends k xs past i := by
        refine List.mem_filterMap.mpr ⟨m, List.mem_range.mpr (by omega), ?_⟩
        simp [hm1, carryNineFilterGate, hrm]
      exact of_decide_eq_true (List.all_eq_true.mp hp.2 (m, sc') hm)
  obtain ⟨s1, hi1, hl1, hr1, hmax1⟩ := hpref_info j1 hp1
  obtain ⟨s2, hi2, hl2, hr2, hmax2⟩ := hpref_info j2 hp2
  have hs_eq : s1 = s2 := le_antisymm (hmax2 j1 s1 hi1 hl1 hr1) (hmax1 j2 s2 hi2 hl2 hr2)
  subst hs_eq
  rcases carryScoreGate_info hr1 with ⟨c1, rfl⟩ | ⟨c1, rfl | ⟨rfl, hno1⟩⟩
  · rcases carryScoreGate_info hr2 with ⟨c2, _⟩ | ⟨_, h | ⟨h, _⟩⟩
    · exact carryClass_zero_unique (carryClassGate_eq_some c1).2 (carryClassGate_eq_some c2).2
    · omega
    · omega
  · exfalso
    obtain ⟨t, htle, hct, hst2⟩ := upgraded_scoreGate_exists c1
    have hbd := carryNine_contracts p k xs past i t (carryScoreGate_some_implies_orig_some hst2).1
    have := hmax1 t 2 hbd.1 hbd.2 hst2
    omega
  · rcases carryScoreGate_info hr2 with ⟨_, h⟩ | ⟨c2, h | ⟨_, hno2⟩⟩
    · omega
    · omega
    · by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hno2 j1 hlt c1
      · exact hno1 j2 hgt c2

/-- 九段正确处理一满足三段下界 `MinThree`。 -/
theorem carryNineFilterGate_minThree (p : CarryNineParams) (g : BlockGate.{u}) :
    MinThree (carryNineFilterGate p g) := by
  intro A _ k xs past i j sc h
  have ho := (carryScoreGate_some_implies_orig_some h).1
  exact (carryNine_seeded p k xs past i j ho).1

private theorem carryClassGate_mapEmb (p : CarryNineParams) {g : BlockGate.{u}} (hg : GateLaws g)
    {A B : Type u} [LinearOrder A] [LinearOrder B] (f : OrderEmb A B)
    (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    carryClassGate p g (xs.map (Seg.mapEmb f)) past i j = carryClassGate p g xs past i j := by
  unfold carryClassGate
  rw [hg.mapEmb f, carryClass_mapEmb]

private theorem carryScoreGate_mapEmb (p : CarryNineParams) {g : BlockGate.{u}} (hg : GateLaws g)
    {A B : Type u} [LinearOrder A] [LinearOrder B] (f : OrderEmb A B)
    (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    carryScoreGate p g (xs.map (Seg.mapEmb f)) past i j = carryScoreGate p g xs past i j := by
  unfold carryScoreGate
  rw [carryClassGate_mapEmb p hg f]
  have hany : ((List.range j).any (fun t => carryClassGate p g (xs.map (Seg.mapEmb f)) past i t == some 1)) =
      ((List.range j).any (fun t => carryClassGate p g xs past i t == some 1)) := by
    congr 1; funext t; rw [carryClassGate_mapEmb p hg f]
  rw [hany]

private theorem carryClassGate_dual (p : CarryNineParams) {g : BlockGate.{u}} (hg : GateLaws g)
    {A : Type u} [LinearOrder A] (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    carryClassGate p g (xs.map dualSeg) past i j = carryClassGate p g xs past i j := by
  unfold carryClassGate
  rw [hg.dual, carryClass_dual]

private theorem carryScoreGate_dual (p : CarryNineParams) {g : BlockGate.{u}} (hg : GateLaws g)
    {A : Type u} [LinearOrder A] (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    carryScoreGate p g (xs.map dualSeg) past i j = carryScoreGate p g xs past i j := by
  unfold carryScoreGate
  rw [carryClassGate_dual p hg]
  have hany : ((List.range j).any (fun t => carryClassGate p g (xs.map dualSeg) past i t == some 1)) =
      ((List.range j).any (fun t => carryClassGate p g xs past i t == some 1)) := by
    congr 1; funext t; rw [carryClassGate_dual p hg]
  rw [hany]

private theorem carryClassGate_eq_one_prefix {p : CarryNineParams} {g : BlockGate.{u}} (hg : GateLaws g)
    {A : Type u} [LinearOrder A] {xs ys : List (Seg A)} (hpre : xs <+: ys)
    {past : List Nat} {i seed t : Nat}
    (hs : carrySeed? p xs (carryStart p i) = some seed) (ht : t ≤ xs.length) :
    carryClassGate p g ys past i t = some 1 ↔ carryClassGate p g xs past i t = some 1 := by
  unfold carryClassGate
  rw [hg.prefixLocal hpre i t ht]
  cases g.pass xs i t
  · simp
  · exact carryClass_eq_one_prefix (past := past) hpre hs ht

/-- 九段正确处理一满足主干全部五项接口律 `InterfaceLaws`。 -/
theorem carryNineFilterGate_interfaceLaws (p : CarryNineParams) {g : BlockGate.{u}} (hg : GateLaws g) :
    InterfaceLaws (carryNineFilterGate p g) := by
  apply interfaceLaws_of_clauses
  · intro A _ k xs past i j h
    obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp h
    exact carryNine_contracts p k xs past i j (carryScoreGate_some_implies_orig_some hsc).1
  · intro A _ k xs past i j h
    obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp h
    exact carryNine_seeded p k xs past i j (carryScoreGate_some_implies_orig_some hsc).1
  · intro A B _ _ k xs f past i j
    refine ⟨carryScoreGate_mapEmb p hg f xs past i j, ?_⟩
    change (carryScoreGate p g (xs.map (Seg.mapEmb f)) past i j == some 2 ||
      (p.timing == .coreBroken && atCarryCap p (xs.map (Seg.mapEmb f)) i j &&
        g.pass (xs.map (Seg.mapEmb f)) i j &&
        !(List.range j).any (fun t => carryClassGate p g (xs.map (Seg.mapEmb f)) past i t == some 1))) = _
    have hat : atCarryCap p (xs.map (Seg.mapEmb f)) i j = atCarryCap p xs i j := by
      unfold atCarryCap
      rw [carrySeed?_mapEmb]
      cases carrySeed? p xs (carryStart p i) with
      | none => rfl
      | some s =>
        simp only [Option.any_some, window?_mapEmb]
        cases Center.window? xs s j <;> rfl
    have hany : ((List.range j).any (fun t => carryClassGate p g (xs.map (Seg.mapEmb f)) past i t == some 1)) =
        ((List.range j).any (fun t => carryClassGate p g xs past i t == some 1)) := by
      congr 1; funext t; rw [carryClassGate_mapEmb p hg f]
    rw [carryScoreGate_mapEmb p hg f, hat, hg.mapEmb f, hany]; rfl
  · intro A _ k xs past i j
    refine ⟨carryScoreGate_dual p hg xs past i j, ?_⟩
    change (carryScoreGate p g (xs.map dualSeg) past i j == some 2 ||
      (p.timing == .coreBroken && atCarryCap p (xs.map dualSeg) i j &&
        g.pass (xs.map dualSeg) i j &&
        !(List.range j).any (fun t => carryClassGate p g (xs.map dualSeg) past i t == some 1))) = _
    have hany : ((List.range j).any (fun t => carryClassGate p g (xs.map dualSeg) past i t == some 1)) =
        ((List.range j).any (fun t => carryClassGate p g xs past i t == some 1)) := by
      congr 1; funext t; rw [carryClassGate_dual p hg]
    rw [carryScoreGate_dual p hg, atCarryCap_dual, hg.dual, hany]; rfl
  · -- LawStable
    intro A _ k xs ys past i j hcf hpre
    change (carryScoreGate p g xs past i j == some 2 ||
      (p.timing == .coreBroken && atCarryCap p xs i j && g.pass xs i j &&
        !(List.range j).any (fun t => carryClassGate p g xs past i t == some 1))) = true at hcf
    have hlen := hpre.length_le
    rcases Bool.or_eq_true_iff.mp hcf with h2 | hcap
    · have hs2 : carryScoreGate p g xs past i j = some 2 := beq_iff_eq.mp h2
      have hbounds := carryNine_contracts p k xs past i j (carryScoreGate_some_implies_orig_some hs2).1
      rcases carryScoreGate_info hs2 with ⟨_, h⟩ | ⟨hc1, h | ⟨_, hno⟩⟩
      · cases h
      · cases h
      · have hs_seed : ∃ seed, carrySeed? p xs (carryStart p i) = some seed := by
          have ho := (carryClassGate_eq_some hc1).2
          unfold carryClass at ho
          cases hs : carrySeed? p xs (carryStart p i) with
          | none => simp [hs] at ho
          | some seed => exact ⟨seed, rfl⟩
        obtain ⟨seed, hseed⟩ := hs_seed
        have hcy1 : carryClassGate p g ys past i j = some 1 :=
          (carryClassGate_eq_one_prefix hg hpre hseed hbounds.2).mpr hc1
        have hcy_no : ((List.range j).any (fun t => carryClassGate p g ys past i t == some 1)) = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          obtain ⟨t, ht, hct⟩ := List.any_eq_true.mp h
          have ht' := List.mem_range.mp ht
          exact hno t ht' ((carryClassGate_eq_one_prefix hg hpre hseed (by omega)).mp (beq_iff_eq.mp hct))
        have hsy2 : carryScoreGate p g ys past i j = some 2 := by
          simp [carryScoreGate, hcy1, hcy_no]
        have hpx : (carryNineFilterGate p g).preferred k xs past i j = true := by
          unfold BlockRule.preferred
          simp only [carryNineFilterGate, hs2, hbounds.1, hbounds.2, and_self, decide_true, Bool.true_and]
          apply List.all_eq_true.mpr; intro e he
          exact decide_eq_true (carryScoreGate_le_two (mem_ends _ k xs he).2.2)
        have hpy : (carryNineFilterGate p g).preferred k ys past i j = true := by
          unfold BlockRule.preferred
          simp only [carryNineFilterGate, hsy2, hbounds.1, show j ≤ ys.length by omega, and_self, decide_true, Bool.true_and]
          apply List.all_eq_true.mpr; intro e he
          exact decide_eq_true (carryScoreGate_le_two (mem_ends _ k ys he).2.2)
        refine ⟨by simp [carryNineFilterGate, hs2], hpx, ?_, hpy, ?_⟩
        · change carryScoreGate p g ys past i j = carryScoreGate p g xs past i j
          rw [hsy2, hs2]
        · change (carryScoreGate p g ys past i j == some 2 || _) = true
          simp [hsy2]
    · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcap
      obtain ⟨⟨⟨htim, hat⟩, hgx⟩, hno⟩ := hcap
      unfold atCarryCap at hat
      cases hseed : carrySeed? p xs (carryStart p i) with
      | none => simp [hseed] at hat
      | some seed =>
        simp only [hseed, Option.any_some, Bool.and_eq_true, beq_iff_eq] at hat
        obtain ⟨hj_eq, hwin9⟩ := hat
        subst hj_eq
        obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp hwin9
        have h9le : seed + 9 ≤ xs.length := (window?_le_len hz9).2
        have hinfo := carrySeed?_info hseed
        have hstart : i ≤ carryStart p i := by unfold carryStart; split <;> omega
        have hsy := carrySeed?_prefix hpre hseed
        have hwin9y : (Center.window? ys seed (seed + 9)).isSome = true := by
          rw [window?_prefix hpre h9le, hz9]; rfl
        have hgy : g.pass ys i (seed + 9) = true := (hg.prefixLocal hpre i (seed + 9) h9le).trans hgx
        have hno_y : ((List.range (seed + 9)).any (fun t => carryClassGate p g ys past i t == some 1)) = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          obtain ⟨t, ht, hct⟩ := List.any_eq_true.mp h
          have ht' := List.mem_range.mp ht
          have hct' := (carryClassGate_eq_one_prefix hg hpre hseed (by omega)).mp (beq_iff_eq.mp hct)
          have htr : ((List.range (seed + 9)).any (fun t => carryClassGate p g xs past i t == some 1)) = true :=
            List.any_eq_true.mpr ⟨t, ht, beq_iff_eq.mpr hct'⟩
          rw [hno] at htr; contradiction
        have hcls_eq : carryClass p ys past i (seed + 9) = carryClass p xs past i (seed + 9) := by
          unfold carryClass
          simp only [hseed, hsy, Option.bind_eq_bind, Option.bind_some,
            show ¬ (seed + 9 > xs.length) by omega,
            show ¬ (seed + 9 > ys.length) by omega,
            show ¬ (seed + 9 < seed + 3) by omega,
            decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
            le_refl, decide_true, hwin9, hwin9y, Bool.and_self, bne_self_eq_false]
          unfold nineEnd?
          rw [nineAt_prefix hpre h9le]
        have hclsg_eq : carryClassGate p g ys past i (seed + 9) = carryClassGate p g xs past i (seed + 9) := by
          unfold carryClassGate; rw [hgx, hgy, hcls_eq]
        have hcls_some : carryClassGate p g xs past i (seed + 9) = some 1 ∨
            carryClassGate p g xs past i (seed + 9) = some 0 := by
          unfold carryClassGate carryClass
          simp only [hgx, ↓reduceIte, hseed, Option.bind_eq_bind, Option.bind_some,
            show ¬ (seed + 9 > xs.length) by omega,
            show ¬ (seed + 9 < seed + 3) by omega,
            decide_false, Bool.or_self, Bool.false_eq_true,
            le_refl, decide_true, hwin9, Bool.and_self, bne_self_eq_false]
          split
          · exact Or.inl rfl
          · simp [htim]
        have hscore_eq : carryScoreGate p g ys past i (seed + 9) = carryScoreGate p g xs past i (seed + 9) := by
          unfold carryScoreGate; rw [hclsg_eq, hno, hno_y]
        have hgt_none : ∀ (zs : List (Seg A)),
            carrySeed? p zs (carryStart p i) = some seed →
            (Center.window? zs seed (seed + 9)).isSome = true →
            ∀ m, seed + 9 < m → carryClassGate p g zs past i m = none := by
          intro zs hsz hzw m hm
          unfold carryClassGate carryClass
          split
          · simp only [hsz, Option.bind_eq_bind, Option.bind_some]
            split
            · rfl
            · simp [show seed + 9 ≤ m by omega, hzw, show m ≠ seed + 9 by omega]
          · rfl
        have hcf_y : (carryNineFilterGate p g).confirmed k ys past i (seed + 9) = true := by
          change (carryScoreGate p g ys past i (seed + 9) == some 2 ||
            (p.timing == .coreBroken && atCarryCap p ys i (seed + 9) && g.pass ys i (seed + 9) &&
              !(List.range (seed + 9)).any (fun t => carryClassGate p g ys past i t == some 1))) = true
          apply Bool.or_eq_true_iff.mpr
          right
          simp [htim, atCarryCap, hsy, hwin9y, hgy, hno_y]
        rcases hcls_some with h1 | h0
        · have hsx2 : carryScoreGate p g xs past i (seed + 9) = some 2 := by simp [carryScoreGate, h1, hno]
          have hsy2 : carryScoreGate p g ys past i (seed + 9) = some 2 := hscore_eq.trans hsx2
          have hpx : (carryNineFilterGate p g).preferred k xs past i (seed + 9) = true := by
            unfold BlockRule.preferred
            simp only [carryNineFilterGate, hsx2, show i < seed + 9 by omega, h9le, and_self, decide_true, Bool.true_and]
            apply List.all_eq_true.mpr; intro e he
            exact decide_eq_true (carryScoreGate_le_two (mem_ends _ k xs he).2.2)
          have hpy : (carryNineFilterGate p g).preferred k ys past i (seed + 9) = true := by
            unfold BlockRule.preferred
            simp only [carryNineFilterGate, hsy2, show i < seed + 9 by omega, show seed + 9 ≤ ys.length by omega, and_self, decide_true, Bool.true_and]
            apply List.all_eq_true.mpr; intro e he
            exact decide_eq_true (carryScoreGate_le_two (mem_ends _ k ys he).2.2)
          exact ⟨by simp [carryNineFilterGate, hsx2], hpx, hscore_eq, hpy, hcf_y⟩
        · have hsx0 : carryScoreGate p g xs past i (seed + 9) = some 0 := by simp [carryScoreGate, h0]
          have hsy0 : carryScoreGate p g ys past i (seed + 9) = some 0 := hscore_eq.trans hsx0
          have hall0 : ∀ (zs : List (Seg A)),
              carrySeed? p zs (carryStart p i) = some seed →
              (Center.window? zs seed (seed + 9)).isSome = true →
              carryClassGate p g zs past i (seed + 9) = some 0 →
              ((List.range (seed + 9)).any (fun t => carryClassGate p g zs past i t == some 1)) = false →
              ∀ m sc, carryScoreGate p g zs past i m = some sc → sc ≤ 0 := by
            intro zs hsz hzw hc0 hnoz m sc hsc
            unfold carryScoreGate at hsc
            cases hcm : carryClassGate p g zs past i m with
            | none => simp [hcm] at hsc
            | some cls =>
              cases cls with
              | zero => simp [hcm] at hsc; omega
              | succ n =>
                cases n with
                | zero =>
                  exfalso
                  rcases Nat.lt_trichotomy m (seed + 9) with hlt | rfl | hgt
                  · have htr : ((List.range (seed + 9)).any (fun t => carryClassGate p g zs past i t == some 1)) = true :=
                      List.any_eq_true.mpr ⟨m, List.mem_range.mpr hlt, beq_iff_eq.mpr hcm⟩
                    rw [hnoz] at htr; contradiction
                  · rw [hc0] at hcm; contradiction
                  · rw [hgt_none zs hsz hzw m hgt] at hcm; contradiction
                | succ _ => simp [hcm] at hsc
          have hpx : (carryNineFilterGate p g).preferred k xs past i (seed + 9) = true := by
            unfold BlockRule.preferred
            simp only [carryNineFilterGate, hsx0, show i < seed + 9 by omega, h9le, and_self, decide_true, Bool.true_and]
            apply List.all_eq_true.mpr; intro e he
            exact decide_eq_true (hall0 xs hseed hwin9 h0 hno e.1 e.2 (mem_ends _ k xs he).2.2)
          have hpy : (carryNineFilterGate p g).preferred k ys past i (seed + 9) = true := by
            unfold BlockRule.preferred
            simp only [carryNineFilterGate, hsy0, show i < seed + 9 by omega, show seed + 9 ≤ ys.length by omega, and_self, decide_true, Bool.true_and]
            apply List.all_eq_true.mpr; intro e he
            exact decide_eq_true (hall0 ys hsy hwin9y (hclsg_eq.trans h0) hno_y e.1 e.2 (mem_ends _ k ys he).2.2)
          exact ⟨by simp [carryNineFilterGate, hsx0], hpx, hscore_eq, hpy, hcf_y⟩

theorem carryNineFilterGate_localCanonicalUnique (p : CarryNineParams) (g : BlockGate.{u})
    {P : Type u} [LinearOrder P] {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique (carryNineFilterGate p g) dir base :=
  localCanonical_exists_unique (carryNineFilterGate_det p g) (carryNineFilterGate_minThree p g (A := P))

/-! ### 3.4 无上限处理一（`noCapFilterGate`）：单步扫描内过滤并在线扫描 -/

/-- 无上限处理一的离线单步扫描器：在每个候选切点 `cutEnd` 处先检门 `g.pass xs i cutEnd`。 -/
def firstBreakOrExpandGated? (g : BlockGate.{0}) {P : Type} [LinearOrder P]
    (xs : List (Seg P)) (i seed : Nat) (requireThird : Bool) : Option (Nat × Bool) := do
  let z ← Center.window? xs seed (seed + extRun xs seed)
  let next ← xs[z.stop]?
  if decide (z.extendsWith next) then none else
    let start := z.stop - 1
    ((List.range (xs.length - start)).map (start + ·)).findSome? fun k => do
      let leave ← xs[k]?
      let back ← xs[k + 1]?
      let (crosses, gap) := match back.dir.flip with
        | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave))
        | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave))
      let third := z.thirdAt back.dir.flip xs k
      let cutEnd := if gap then k else k + 1
      if !g.pass xs i cutEnd then none
      else if third then some (cutEnd, hasExpansionAfter xs z k)
      else if !requireThird && decide (k ≤ z.stop) && decide (z.start + 3 ≤ k) &&
          crosses && hasExpansionAfter xs z k then
        some (cutEnd, true)
      else none

/-- 无上限处理一的在线扫描器：按前缀长度从短到长取首个过门闭合事件。 -/
def firstOnlineBreakOrExpandGated? (g : BlockGate.{0}) {P : Type} [LinearOrder P]
    (xs : List (Seg P)) (i seed : Nat) (requireThird : Bool) : Option (Nat × Bool) :=
  (List.range (xs.length + 1)).findSome? fun t =>
    firstBreakOrExpandGated? g (xs.take t) i seed requireThird

/-- 无上限处理一的成块判定。 -/
def completesUncappedGated (g : BlockGate.{0}) {P : Type} [LinearOrder P]
    (xs : List (Seg P)) (i j : Nat) : Bool :=
  match firstSeedFrom xs i with
  | none => false
  | some seed => (firstOnlineBreakOrExpandGated? g xs i seed false).map Prod.fst == some j

/-- 无上限规则的处理一变体。 -/
def noCapFilterGate (g : BlockGate.{0}) : BlockRule.{0} where
  rank _ xs _ i j := if completesUncappedGated g xs i j then some 0 else none
  confirmed _ xs _ i j := completesUncappedGated g xs i j

private theorem window?_start_eq {P : Type _} [LinearOrder P] {xs : List (Seg P)} {s j : Nat}
    {z : Center P} (h : Center.window? xs s j = some z) : z.start = s := by
  unfold Center.window? at h
  split at h
  · cases h
  · split at h
    · split at h
      · split at h
        · simp at h; subst h; rfl
        · cases h
      · cases h
    · cases h

private theorem firstBreakOrExpandGated?_bounds {g : BlockGate.{0}} {P : Type} [LinearOrder P]
    {xs : List (Seg P)} {i seed j : Nat} {req b : Bool}
    (h : firstBreakOrExpandGated? g xs i seed req = some (j, b)) :
    seed + 3 ≤ j ∧ j ≤ xs.length ∧ g.pass xs i j = true := by
  unfold firstBreakOrExpandGated? at h
  cases hw : Center.window? xs seed (seed + extRun xs seed) with
  | none => simp [hw] at h
  | some z =>
    have hzs : z.start = seed := window?_start_eq hw
    simp only [hw, Option.bind_eq_bind, Option.bind_some] at h
    cases hnx : xs[z.stop]? with
    | none => simp [hnx] at h
    | some next =>
      simp only [hnx, Option.bind_some] at h
      split at h
      · cases h
      · obtain ⟨_, k, _, _, hk, _⟩ := List.findSome?_eq_some_iff.mp h
        cases hl : xs[k]? with
        | none => simp [hl] at hk
        | some leave =>
          cases hb : xs[k + 1]? with
          | none => simp [hl, hb] at hk
          | some back =>
            have hk1_lt : k + 1 < xs.length := (List.getElem?_eq_some_iff.mp hb).1
            simp only [hl, hb, Option.bind_some] at hk
            set cg := match back.dir.flip with
              | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave))
              | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave))
            set cutEnd := if cg.2 = true then k else k + 1
            have hcut_range : k ≤ cutEnd ∧ cutEnd ≤ k + 1 := by
              change k ≤ (if cg.2 = true then k else k + 1) ∧ (if cg.2 = true then k else k + 1) ≤ k + 1
              split <;> omega
            by_cases hgp : g.pass xs i cutEnd = true
            · have hgn : (!g.pass xs i cutEnd) = false := by simp [hgp]
              change (if (!g.pass xs i cutEnd) = true then none
                else if z.thirdAt back.dir.flip xs k = true then some (cutEnd, hasExpansionAfter xs z k)
                else if (!req && decide (k ≤ z.stop) && decide (z.start + 3 ≤ k) && cg.1 && hasExpansionAfter xs z k) = true
                then some (cutEnd, true) else none) = some (j, b) at hk
              rw [hgn] at hk
              simp only [Bool.false_eq_true, ↓reduceIte] at hk
              by_cases ht3 : z.thirdAt back.dir.flip xs k = true
              · simp only [ht3, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hk
                have hge3 : z.start + 3 ≤ k := of_decide_eq_true (Bool.and_eq_true_iff.mp ht3).1
                rw [← hk.1]; exact ⟨by omega, by omega, hgp⟩
              · rw [ite_eq_right (fun h => False.elim (ht3 h))] at hk
                by_cases hcond : (!req && decide (k ≤ z.stop) && decide (z.start + 3 ≤ k) && cg.1 && hasExpansionAfter xs z k) = true
                · rw [hcond] at hk
                  simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hk
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                  have hge3 : z.start + 3 ≤ k := hcond.1.1.2
                  rw [← hk.1]; exact ⟨by omega, by omega, hgp⟩
                · rw [ite_eq_right (fun h => False.elim (hcond h))] at hk; cases hk
            · have hgn : (!g.pass xs i cutEnd) = true := by
                cases hc : g.pass xs i cutEnd <;> simp [hc] at hgp ⊢
              change (if (!g.pass xs i cutEnd) = true then none else _) = some (j, b) at hk
              rw [hgn] at hk; simp at hk

private theorem firstOnlineBreakOrExpandGated?_bounds {g : BlockGate.{0}} (hg : GateLaws g)
    {P : Type} [LinearOrder P] {xs : List (Seg P)} {i seed j : Nat} {req b : Bool}
    (h : firstOnlineBreakOrExpandGated? g xs i seed req = some (j, b)) :
    seed + 3 ≤ j ∧ j ≤ xs.length ∧ g.pass xs i j = true := by
  unfold firstOnlineBreakOrExpandGated? at h
  obtain ⟨_, t, _, hsplit, hst, _⟩ := List.findSome?_eq_some_iff.mp h
  have ht : t ∈ List.range (xs.length + 1) := by rw [hsplit]; simp
  have ht_le : t ≤ xs.length := by have := List.mem_range.mp ht; omega
  obtain ⟨h1, h2, hgp⟩ := firstBreakOrExpandGated?_bounds hst
  have hlen_t : (xs.take t).length = t := List.length_take_of_le ht_le
  have hpre : xs.take t <+: xs := _root_.List.take_prefix t xs
  have hgp' : g.pass xs i j = true := (hg.prefixLocal hpre i j h2).trans hgp
  exact ⟨h1, by omega, hgp'⟩

private theorem firstOnlineBreakOrExpandGated?_bounds_noLaws {g : BlockGate.{0}}
    {P : Type} [LinearOrder P] {xs : List (Seg P)} {i seed j : Nat} {req b : Bool}
    (h : firstOnlineBreakOrExpandGated? g xs i seed req = some (j, b)) :
    seed + 3 ≤ j ∧ j ≤ xs.length := by
  unfold firstOnlineBreakOrExpandGated? at h
  obtain ⟨_, t, _, hsplit, hst, _⟩ := List.findSome?_eq_some_iff.mp h
  have ht : t ∈ List.range (xs.length + 1) := by rw [hsplit]; simp
  have ht_le : t ≤ xs.length := by have := List.mem_range.mp ht; omega
  obtain ⟨h1, h2, _⟩ := firstBreakOrExpandGated?_bounds hst
  have hlen_t : (xs.take t).length = t := List.length_take_of_le ht_le
  exact ⟨h1, by omega⟩

/-- 无上限处理一满足规则级确定性 `DeterministicRule`。 -/
theorem noCapFilterGate_det (g : BlockGate.{0}) : DeterministicRule (noCapFilterGate g) := by
  apply det_of_unique_preferred
  intro A _ k xs past i j1 j2 hp1 hp2
  have hcomp : ∀ j, (noCapFilterGate g).preferred k xs past i j = true →
      completesUncappedGated g xs i j = true := by
    intro j hp
    unfold BlockRule.preferred at hp
    change (match if completesUncappedGated g xs i j then some 0 else none with
      | none => false | some _ => _) = true at hp
    cases hc : completesUncappedGated g xs i j <;> simp [hc] at hp ⊢
  have h1 := hcomp j1 hp1
  have h2 := hcomp j2 hp2
  unfold completesUncappedGated at h1 h2
  cases hs : firstSeedFrom xs i with
  | none => simp [hs] at h1
  | some seed =>
    simp only [hs, beq_iff_eq] at h1 h2
    rw [h1] at h2
    exact Option.some.inj h2

/-- 无上限处理一满足三段下界 `MinThree`。 -/
theorem noCapFilterGate_minThree (g : BlockGate.{0}) : MinThree (noCapFilterGate g) := by
  intro A _ k xs past i j sc h
  change (if completesUncappedGated g xs i j then some 0 else none) = some sc at h
  split at h
  · rename_i hc
    unfold completesUncappedGated at hc
    cases hs : firstSeedFrom xs i with
    | none => simp [hs] at hc
    | some seed =>
      simp only [hs, beq_iff_eq] at hc
      have hsi := firstSeedFrom_info hs
      cases ho : firstOnlineBreakOrExpandGated? g xs i seed false with
      | none => rw [ho] at hc; cases hc
      | some p =>
        rw [ho] at hc; simp only [Option.map_some, Option.some.injEq] at hc
        subst hc
        have hb := firstOnlineBreakOrExpandGated?_bounds_noLaws ho
        omega
  · cases h

private theorem firstBreakOrExpandGated?_mapEmb {g : BlockGate.{0}} (hg : GateLaws g)
    {A B : Type} [LinearOrder A] [LinearOrder B] (f : OrderEmb A B)
    (xs : List (Seg A)) (i seed : Nat) (req : Bool) :
    firstBreakOrExpandGated? g (xs.map (Seg.mapEmb f)) i seed req =
      firstBreakOrExpandGated? g xs i seed req := by
  unfold firstBreakOrExpandGated?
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
              hasExpansionAfter_mapEmb, centerMapEmb_start, hg.mapEmb f]
            cases back.dir.flip <;>
              (simp only [Center.leavesUp, Center.leavesDown, strictAbove, strictBelow,
                centerMapEmb_core, mapBarEmb, emb_lt_iff]; rfl)

private theorem firstBreakOrExpandGated?_dual {g : BlockGate.{0}} (hg : GateLaws g)
    {A : Type} [LinearOrder A] (xs : List (Seg A)) (i seed : Nat) (req : Bool) :
    firstBreakOrExpandGated? g (xs.map dualSeg) i seed req =
      firstBreakOrExpandGated? g xs i seed req := by
  unfold firstBreakOrExpandGated?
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
              hasExpansionAfter_dual, dual_start, hg.dual]
            cases back.dir <;>
              (simp only [Dir.flip, Center.leavesUp, Center.leavesDown, strictAbove, strictBelow,
                dual_core, dualBar, OrderDual.toDual_lt_toDual]; rfl)

private theorem firstOnlineBreakOrExpandGated?_prefix {g : BlockGate.{0}}
    {A : Type} [LinearOrder A] {xs ys : List (Seg A)} (hpre : xs <+: ys)
    {i seed : Nat} {req : Bool} {res : Nat × Bool}
    (h : firstOnlineBreakOrExpandGated? g xs i seed req = some res) :
    firstOnlineBreakOrExpandGated? g ys i seed req = some res := by
  have hlen := hpre.length_le
  unfold firstOnlineBreakOrExpandGated? at h ⊢
  have hsplit : List.range (ys.length + 1) =
      List.range (xs.length + 1) ++ (List.range (ys.length - xs.length)).map ((xs.length + 1) + ·) := by
    have : ys.length + 1 = (xs.length + 1) + (ys.length - xs.length) := by omega
    rw [this, List.range_add]
  rw [hsplit, List.findSome?_append]
  have hcongr : (List.range (xs.length + 1)).findSome?
      (fun t => firstBreakOrExpandGated? g (ys.take t) i seed req) =
      (List.range (xs.length + 1)).findSome?
      (fun t => firstBreakOrExpandGated? g (xs.take t) i seed req) := by
    apply findSome?_congr
    intro t ht
    rw [take_prefix hpre (by have := List.mem_range.mp ht; omega)]
  rw [hcongr, h]
  rfl

/-- 无上限处理一满足主干全部五项接口律 `InterfaceLaws`。 -/
theorem noCapFilterGate_interfaceLaws {g : BlockGate.{0}} (hg : GateLaws g) :
    InterfaceLaws (noCapFilterGate g) := by
  apply interfaceLaws_of_clauses
  · -- LawContracts
    intro A _ k xs past i j h
    change (if completesUncappedGated g xs i j then some 0 else none).isSome = true at h
    split at h
    · rename_i hc
      unfold completesUncappedGated at hc
      cases hs : firstSeedFrom xs i with
      | none => simp [hs] at hc
      | some seed =>
        simp only [hs, beq_iff_eq] at hc
        have hsi := firstSeedFrom_info hs
        cases ho : firstOnlineBreakOrExpandGated? g xs i seed false with
        | none => rw [ho] at hc; cases hc
        | some p =>
          rw [ho] at hc; simp only [Option.map_some, Option.some.injEq] at hc
          subst hc
          have hb := firstOnlineBreakOrExpandGated?_bounds_noLaws ho
          omega
    · simp at h
  · -- LawSeeded
    intro A _ k xs past i j h
    change (if completesUncappedGated g xs i j then some 0 else none).isSome = true at h
    split at h
    · rename_i hc
      unfold completesUncappedGated at hc
      cases hs : firstSeedFrom xs i with
      | none => simp [hs] at hc
      | some seed =>
        simp only [hs, beq_iff_eq] at hc
        have hsi := firstSeedFrom_info hs
        cases ho : firstOnlineBreakOrExpandGated? g xs i seed false with
        | none => rw [ho] at hc; cases hc
        | some p =>
          rw [ho] at hc; simp only [Option.map_some, Option.some.injEq] at hc
          subst hc
          have hb := firstOnlineBreakOrExpandGated?_bounds_noLaws ho
          refine ⟨by omega, List.any_eq_true.mpr ⟨seed - i, List.mem_range.mpr (by omega), ?_⟩⟩
          rw [show i + (seed - i) = seed by omega]
          exact canSeedCenter_of_window3 hsi.2.1
    · simp at h
  · -- LawOrderInvariant
    intro A B _ _ k xs f past i j
    have hc : completesUncappedGated g (xs.map (Seg.mapEmb f)) i j = completesUncappedGated g xs i j := by
      unfold completesUncappedGated
      rw [firstSeedFrom_mapEmb]
      cases firstSeedFrom xs i with
      | none => rfl
      | some seed =>
        have hon : firstOnlineBreakOrExpandGated? g (xs.map (Seg.mapEmb f)) i seed false =
            firstOnlineBreakOrExpandGated? g xs i seed false := by
          unfold firstOnlineBreakOrExpandGated?
          rw [List.length_map]
          congr 1; funext t
          rw [take_map, firstBreakOrExpandGated?_mapEmb hg f]
        dsimp only
        rw [hon]
    simp [noCapFilterGate, hc]
  · -- LawMirrorInvariant
    intro A _ k xs past i j
    have hc : completesUncappedGated g (xs.map dualSeg) i j = completesUncappedGated g xs i j := by
      unfold completesUncappedGated
      rw [firstSeedFrom_dual]
      cases firstSeedFrom xs i with
      | none => rfl
      | some seed =>
        have hon : firstOnlineBreakOrExpandGated? g (xs.map dualSeg) i seed false =
            firstOnlineBreakOrExpandGated? g xs i seed false := by
          unfold firstOnlineBreakOrExpandGated?
          rw [List.length_map]
          congr 1; funext t
          rw [take_map, firstBreakOrExpandGated?_dual hg]
        dsimp only
        rw [hon]
    simp [noCapFilterGate, hc]
  · -- LawStable
    intro A _ k xs ys past i j hcf hpre
    change completesUncappedGated g xs i j = true at hcf
    have hcy : completesUncappedGated g ys i j = true := by
      unfold completesUncappedGated at hcf ⊢
      cases hs : firstSeedFrom xs i with
      | none => simp [hs] at hcf
      | some seed =>
        simp only [hs, beq_iff_eq] at hcf
        rw [firstSeedFrom_prefix hpre hs]
        dsimp only
        cases ho : firstOnlineBreakOrExpandGated? g xs i seed false with
        | none => rw [ho] at hcf; cases hcf
        | some p =>
          have hoy := firstOnlineBreakOrExpandGated?_prefix hpre ho
          rw [hoy]; rw [ho] at hcf; exact beq_iff_eq.mpr hcf
    have hbd : i < j ∧ j ≤ xs.length := by
      unfold completesUncappedGated at hcf
      cases hs : firstSeedFrom xs i with
      | none => simp [hs] at hcf
      | some seed =>
        simp only [hs, beq_iff_eq] at hcf
        have hsi := firstSeedFrom_info hs
        cases ho : firstOnlineBreakOrExpandGated? g xs i seed false with
        | none => rw [ho] at hcf; cases hcf
        | some p =>
          rw [ho] at hcf; simp only [Option.map_some, Option.some.injEq] at hcf; subst hcf
          have hb := firstOnlineBreakOrExpandGated?_bounds_noLaws ho; omega
    have hlen := hpre.length_le
    have hpref : ∀ (zs : List (Seg A)), j ≤ zs.length → completesUncappedGated g zs i j = true →
        (noCapFilterGate g).preferred k zs past i j = true := by
      intro zs hzl hcz
      unfold BlockRule.preferred
      have hr : (noCapFilterGate g).rank k zs past i j = some 0 := by simp [noCapFilterGate, hcz]
      rw [hr]
      simp only [hbd.1, hzl, and_self, decide_true, Bool.true_and]
      apply List.all_eq_true.mpr; intro e he
      obtain ⟨_, _, hre⟩ := mem_ends (noCapFilterGate g) k zs he
      change (if completesUncappedGated g zs i e.1 then some 0 else none) = some e.2 at hre
      split at hre
      · injection hre with h0; rw [← h0]; exact decide_eq_true (le_refl 0)
      · cases hre
    refine ⟨by simp [noCapFilterGate, hcf], hpref xs hbd.2 hcf,
      by simp [noCapFilterGate, hcf, hcy], hpref ys (by omega) hcy, hcy⟩

theorem noCapFilterGate_localCanonicalUnique (g : BlockGate.{0})
    {P : Type} [LinearOrder P] {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique (noCapFilterGate g) dir base :=
  localCanonical_exists_unique (noCapFilterGate_det g) (noCapFilterGate_minThree g (A := P))

end FilterTreatment

/-! ## §4 一致域双向充要定理（覆盖全部 12 个加门规则） -/

section AgreementDomain

universe u

/-- 塔 `t` 的每一层每一块均通过准入门 `g`。 -/
def AllBlocksPassGate (g : BlockGate.{u}) {P : Type u} [LinearOrder P]
    {r : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LevelTower r dir base) : Prop :=
  ∃ levels top, t.stages? = some (levels, top) ∧
    ∀ entry ∈ levels, ∀ p ∈ entry.2.zip entry.2.tail,
      g.pass entry.1.items p.1 p.2 = true

/-- 原规则 `r` 与加门规则 `rg` 之间满足一致域桥接的三条局部契约。 -/
structure GateAligned (r rg : BlockRule.{u}) (g : BlockGate.{u}) : Prop where
  agreeOnPass : ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A))
      (past : List Nat) (i j : Nat),
      winners r k xs past i = [j] → g.pass xs i j = true →
      winners rg k xs past i = [j]
  noBlockWhenEmpty : ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A))
      (past : List Nat) (i : Nat),
      r.ends k xs past i = [] → rg.ends k xs past i = []
  gateSound : ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A))
      (past : List Nat) (i j : Nat),
      (rg.rank k xs past i j).isSome = true → g.pass xs i j = true

private theorem walk_transfer {P : Type u} [LinearOrder P]
    {r rg : BlockRule.{u}} {g : BlockGate.{u}} (hal : GateAligned r rg g)
    (k : Nat) (xs : List (Seg P)) (pre : List Nat) (i : Nat) (tail : List Nat)
    (hw : Walk r k xs pre.reverse i tail)
    (hpass : ∀ p ∈ (i :: tail).zip tail, g.pass xs p.1 p.2 = true) :
    Walk rg k xs pre.reverse i tail := by
  induction tail generalizing pre i with
  | nil =>
    cases hw with
    | stop he => exact Walk.stop (hal.noBlockWhenEmpty k xs pre.reverse i he)
  | cons j js ih =>
    cases hw with
    | step hw1 hw2 =>
      have hij : g.pass xs i j = true := hpass (i, j) (by simp)
      have hw1' : winners rg k xs pre.reverse i = [j] :=
        hal.agreeOnPass k xs pre.reverse i j hw1 hij
      apply Walk.step hw1'
      have hsub : ∀ p ∈ (j :: js).zip js, g.pass xs p.1 p.2 = true := by
        intro p hp; exact hpass p (List.mem_cons_of_mem _ hp)
      have hw2' := ih (pre ++ [i]) j (by simpa using hw2) hsub
      simpa using hw2'

/-- 通用一致域双向充要定理：只要 `(r, rg, g)` 满足 `GateAligned`，
    加门规范塔与不加门规范塔切点表完全相同，当且仅当不加门规范塔每层每块皆通过门 `g`。 -/
theorem sameCuts_iff_allBlocksPassGate {P : Type u} [LinearOrder P]
    {r rg : BlockRule.{u}} {g : BlockGate.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (hal : GateAligned r rg g)
    (tOrig : LocalCanonicalDecomp r dir base)
    (tGated : LocalCanonicalDecomp rg dir base) :
    tGated.val.cuts = tOrig.val.cuts ↔ AllBlocksPassGate g tOrig.val := by
  constructor
  · intro hcuts
    have hvd : ValidDecomp tGated.val = true := tGated.property.1
    unfold ValidDecomp at hvd
    cases hst : tGated.val.stages? with
    | none => simp [hst] at hvd
    | some pair =>
      obtain ⟨levels, top⟩ := pair
      rw [hst] at hvd
      have hst_orig : tOrig.val.stages? = some (levels, top) := by
        unfold LevelTower.stages? at hst ⊢
        rw [← hcuts]; exact hst
      refine ⟨levels, top, hst_orig, ?_⟩
      intro entry hent p hp
      have hidx_e : ∃ idx, (entry, idx) ∈ levels.zipIdx := by
        obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp hent
        exact ⟨idx, List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hlt, heq])⟩
      obtain ⟨idx, hme⟩ := hidx_e
      have he_ok := List.all_eq_true.mp hvd (entry, idx) hme
      have hidx_p : ∃ pidx, (p, pidx) ∈ (entry.2.zip entry.2.tail).zipIdx := by
        obtain ⟨pidx, hlt, heq⟩ := List.mem_iff_getElem.mp hp
        exact ⟨pidx, List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hlt, heq])⟩
      obtain ⟨pidx, hmp⟩ := hidx_p
      have hp_ok := List.all_eq_true.mp he_ok (p, pidx) hmp
      exact hal.gateSound idx entry.1.items (entry.2.take pidx).reverse p.1 p.2 hp_ok
  · intro ⟨levels, top, hst_orig, hall⟩
    -- 直接以 tOrig 的 partition 构造 rg 下的 LevelTower，证其满足 IsLocalCanonical，再用唯一性即得 cuts 相等
    let tCand : LevelTower rg dir base :=
      ⟨tOrig.val.partition, tOrig.val.anchored, tOrig.val.realized⟩
    have hcand_cuts : tCand.cuts = tOrig.val.cuts := rfl
    have hcand_stages : tCand.stages? = some (levels, top) := hst_orig
    have horig_can : IsLocalCanonical tOrig.val = true := tOrig.property.2
    unfold IsLocalCanonical at horig_can
    rw [hst_orig] at horig_can
    obtain ⟨hrows_orig, htop_orig⟩ := Bool.and_eq_true_iff.mp horig_can
    have hcand_can : IsLocalCanonical tCand = true := by
      unfold IsLocalCanonical
      rw [hcand_stages]
      apply Bool.and_eq_true_iff.mpr
      refine ⟨?_, ?_⟩
      · apply List.all_eq_true.mpr
        intro entry hmem
        have hdet_orig := List.all_eq_true.mp hrows_orig entry hmem
        obtain ⟨tail, hmarks, hwalk⟩ := blocks_walk r entry.2 entry.1.1.items hdet_orig
        have hent_mem : entry.1 ∈ levels := by
          have hlt := (List.mk_mem_zipIdx_iff_getElem?.mp hmem)
          have hget : levels[entry.2]? = some entry.1 := by simpa using hlt
          exact List.mem_of_getElem? hget
        have hpass_row : ∀ p ∈ (0 :: tail).zip tail, g.pass entry.1.1.items p.1 p.2 = true := by
          intro p hp
          have hp' : p ∈ entry.1.2.zip entry.1.2.tail := by rw [hmarks]; exact hp
          exact hall entry.1 hent_mem p hp'
        have hwalk_g : Walk rg entry.2 entry.1.1.items [] 0 tail :=
          walk_transfer hal entry.2 entry.1.1.items [] 0 tail hwalk hpass_row
        rw [hmarks]
        exact blocks_of_walk rg entry.2 entry.1.1.items hwalk_g
      · have hemp_orig : r.ends levels.length top.items [] 0 = [] :=
          List.isEmpty_iff.mp htop_orig
        have hemp_g := hal.noBlockWhenEmpty levels.length top.items [] 0 hemp_orig
        simp [hemp_g]
    exact sameCuts_of_localCanonical tGated.val tCand tGated.property.2 hcand_can

/-! ### 验证全部 4 类加门构造满足 `GateAligned`（覆盖全部 12 个加门规则） -/

private theorem winners_singleton_iff {r : BlockRule.{u}} {A : Type u} [LinearOrder A]
    {k : Nat} {xs : List (Seg A)} {past : List Nat} {i j : Nat}
    (hw : winners r k xs past i = [j]) :
    r.preferred k xs past i j = true ∧
    ∀ l, r.preferred k xs past i l = true → l = j := by
  have hj_mem : j ∈ winners r k xs past i := by rw [hw]; simp
  obtain ⟨⟨a, sc⟩, hmf, heq⟩ := List.mem_map.mp hj_mem
  dsimp only at heq; subst heq
  have hpj : r.preferred k xs past i a = true := (List.mem_filter.mp hmf).2
  refine ⟨hpj, fun l hpl => ?_⟩
  unfold BlockRule.preferred at hpl
  cases hr : r.rank k xs past i l with
  | none => simp [hr] at hpl
  | some scl =>
    simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at hpl
    have hml : (l, scl) ∈ r.ends k xs past i := by
      refine List.mem_filterMap.mpr ⟨l, List.mem_range.mpr (by omega), ?_⟩
      simp [hpl.1.1, hr]
    have hmf_l : (l, scl) ∈ (r.ends k xs past i).filter (fun q => r.preferred k xs past i q.1) :=
      List.mem_filter.mpr ⟨hml, by unfold BlockRule.preferred; simp [hr, hpl.1, hpl.2]⟩
    have hl_in : l ∈ winners r k xs past i :=
      List.mem_map.mpr ⟨(l, scl), hmf_l, rfl⟩
    rw [hw] at hl_in
    exact List.mem_singleton.mp hl_in

/-- 1. 处理二 `vetoGateRule` 通用满足 `GateAligned`（覆盖 6 个处理二规则）。 -/
theorem vetoGateRule_aligned (r : BlockRule.{u}) (g : BlockGate.{u}) :
    GateAligned r (vetoGateRule r g) g where
  agreeOnPass := by
    intro A _ k xs past i j hw hg
    obtain ⟨hpj, huniq⟩ := winners_singleton_iff hw
    obtain ⟨sc, hmj⟩ := winner_mem r k xs hw
    obtain ⟨hlt, hle, hrj⟩ := mem_ends r k xs hmj
    have hmj' : (j, sc) ∈ (vetoGateRule r g).ends k xs past i := by
      refine List.mem_filterMap.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩
      simp [hlt, vetoGateRule, hpj, hg, hrj]
    have hpj' := preferred_of_veto hpj hg
    have hmf : (j, sc) ∈ ((vetoGateRule r g).ends k xs past i).filter
        (fun q => (vetoGateRule r g).preferred k xs past i q.1) :=
      List.mem_filter.mpr ⟨hmj', hpj'⟩
    have hall_eq : ∀ e ∈ (vetoGateRule r g).ends k xs past i, e = (j, sc) := by
      intro e he
      obtain ⟨_, _, hre⟩ := mem_ends (vetoGateRule r g) k xs he
      obtain ⟨hpe, _, hro⟩ := rank_eq_of_veto hre
      have he1 : e.1 = j := huniq e.1 hpe
      have he2 : e.2 = sc := by rw [he1] at hro; rw [hrj] at hro; exact Option.some.inj hro.symm
      exact Prod.ext he1 he2
    have hpw := ends_pairwise_lt (r := vetoGateRule r g) k xs past i
    cases hf : ((vetoGateRule r g).ends k xs past i).filter
        (fun q => (vetoGateRule r g).preferred k xs past i q.1) with
    | nil => rw [hf] at hmf; cases hmf
    | cons a rest =>
      have ha : a = (j, sc) := hall_eq a (List.mem_filter.mp (by rw [hf]; simp)).1
      cases rest with
      | nil => simp [winners, hf, ha]
      | cons b bs =>
        exfalso
        have hb : b = (j, sc) := hall_eq b (List.mem_filter.mp (by rw [hf]; simp)).1
        have hpw_f := hpw.filter (fun q => (vetoGateRule r g).preferred k xs past i q.1)
        rw [hf] at hpw_f
        have hlt_ab := (List.pairwise_cons.mp hpw_f).1 b (by simp)
        rw [ha, hb] at hlt_ab; exact Nat.lt_irrefl _ hlt_ab
  noBlockWhenEmpty := by
    intro A _ k xs past i hemp
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨hlt, hle, hre⟩ := mem_ends (vetoGateRule r g) k xs he
    obtain ⟨_, _, hro⟩ := rank_eq_of_veto hre
    have hmo : e ∈ r.ends k xs past i := by
      refine List.mem_filterMap.mpr ⟨e.1, List.mem_range.mpr (by omega), ?_⟩
      simp [hlt, hro]
    rw [hemp] at hmo; cases hmo
  gateSound := by
    intro A _ k xs past i j h
    obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp h
    exact (rank_eq_of_veto hsc).2.1

/-- 2. 同级别 0 处理一满足 `GateAligned`（覆盖 2 个规则）。 -/
theorem sameLevel0FilterGate_aligned (sub : BlockRule.{u}) (g : BlockGate.{u}) :
    GateAligned (sameLevelRule 0 sub) (sameLevel0FilterGate g) g := by
  have heq : sameLevel0FilterGate g = sameLevel0Veto sub g := by
    cases h1 : sameLevel0FilterGate g
    cases h2 : sameLevel0Veto sub g
    congr
    · funext A _ k xs past i j
      have h := (sameLevel0Filter_eq_veto sub g k xs past i j).1
      rw [h1, h2] at h; exact h
    · funext A _ k xs past i j
      have h := (sameLevel0Filter_eq_veto sub g k xs past i j).2
      rw [h1, h2] at h; exact h
  rw [heq]
  exact vetoGateRule_aligned (sameLevelRule 0 sub) g

private theorem winners_eq_singleton_of_det_preferred {r : BlockRule.{u}} (hd : DeterministicRule r)
    {A : Type u} [LinearOrder A] {k : Nat} {xs : List (Seg A)} {past : List Nat} {i j : Nat}
    (hp : r.preferred k xs past i j = true) :
    winners r k xs past i = [j] := by
  unfold BlockRule.preferred at hp
  cases hr : r.rank k xs past i j with
  | none => simp [hr] at hp
  | some sc =>
    simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at hp
    have hmj : (j, sc) ∈ r.ends k xs past i := by
      refine List.mem_filterMap.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩
      simp [hp.1.1, hr]
    have hne : r.ends k xs past i ≠ [] := by intro he; rw [he] at hmj; cases hmj
    have hlen := hd k xs past i hne
    have hmf : (j, sc) ∈ (r.ends k xs past i).filter (fun q => r.preferred k xs past i q.1) :=
      List.mem_filter.mpr ⟨hmj, by unfold BlockRule.preferred; simp [hr, hp.1, hp.2]⟩
    cases hf : (r.ends k xs past i).filter (fun q => r.preferred k xs past i q.1) with
    | nil => rw [hf] at hlen; simp at hlen
    | cons a rest =>
      cases rest with
      | nil =>
        rw [hf] at hmf
        have ha : a = (j, sc) := (List.mem_singleton.mp hmf).symm
        simp [winners, hf, ha]
      | cons _ _ => rw [hf] at hlen; simp at hlen

/-- 3. 九段正确处理一满足 `GateAligned`（覆盖 2 个规则）。 -/
theorem carryNineFilterGate_aligned (p : CarryNineParams) (g : BlockGate.{u}) :
    GateAligned (carryNineRule p) (carryNineFilterGate p g) g where
  agreeOnPass := by
    intro A _ k xs past i j hw hg
    obtain ⟨hpj, _⟩ := winners_singleton_iff hw
    obtain ⟨sc, hmj⟩ := winner_mem (carryNineRule p) k xs hw
    obtain ⟨hlt, hle, hrj⟩ := mem_ends (carryNineRule p) k xs hmj
    apply winners_eq_singleton_of_det_preferred (carryNineFilterGate_det p g)
    change carryScore p xs past i j = some sc at hrj
    unfold carryScore at hrj
    cases hc : carryClass p xs past i j with
    | none => simp [hc] at hrj
    | some cls =>
      cases cls with
      | zero =>
        simp only [hc, Option.some.injEq] at hrj
        subst hrj
        have hno1 : ∀ m, carryClass p xs past i m ≠ some 1 := by
          intro m hm
          classical
          have hex : ∃ t, carryClass p xs past i t = some 1 := ⟨m, hm⟩
          let t := Nat.find hex
          have ht : carryClass p xs past i t = some 1 := Nat.find_spec hex
          have hnot : ((List.range t).any (fun u => carryClass p xs past i u == some 1)) = false := by
            apply Bool.eq_false_iff.mpr; intro ha
            obtain ⟨u, hu, hcu⟩ := List.any_eq_true.mp ha
            exact Nat.find_min hex (List.mem_range.mp hu) (beq_iff_eq.mp hcu)
          have hst2 : carryScore p xs past i t = some 2 := by simp [carryScore, ht, hnot]
          have hbd := carryNine_contracts p k xs past i t (by simp [carryNineRule, hst2])
          have hmt : (t, 2) ∈ (carryNineRule p).ends k xs past i := by
            refine List.mem_filterMap.mpr ⟨t, List.mem_range.mpr (by omega), ?_⟩
            simp [hbd.1, carryNineRule, hst2]
          unfold BlockRule.preferred at hpj
          simp only [carryNineRule, show carryScore p xs past i j = some 0 by simp [carryScore, hc],
            hlt, hle, and_self, decide_true, Bool.true_and] at hpj
          have := of_decide_eq_true (List.all_eq_true.mp hpj (t, 2) hmt)
          omega
        have hcg0 : carryClassGate p g xs past i j = some 0 := by simp [carryClassGate, hg, hc]
        have hsg0 : carryScoreGate p g xs past i j = some 0 := by simp [carryScoreGate, hcg0]
        unfold BlockRule.preferred
        simp only [carryNineFilterGate, hsg0, hlt, hle, and_self, decide_true, Bool.true_and]
        apply List.all_eq_true.mpr; intro e he
        obtain ⟨_, _, hre⟩ := mem_ends (carryNineFilterGate p g) k xs he
        rcases carryScoreGate_info hre with ⟨_, he0⟩ | ⟨hc1, _⟩
        · simp [he0]
        · exact False.elim (hno1 e.1 (carryClassGate_eq_some hc1).2)
      | succ n =>
        cases n with
        | zero =>
          simp only [hc] at hrj
          split at hrj
          · rename_i hhas1
            exfalso
            obtain ⟨u, hu, hcu⟩ := List.any_eq_true.mp hhas1
            classical
            have hex : ∃ t, carryClass p xs past i t = some 1 := ⟨u, beq_iff_eq.mp hcu⟩
            let t := Nat.find hex
            have ht : carryClass p xs past i t = some 1 := Nat.find_spec hex
            have hnot : ((List.range t).any (fun v => carryClass p xs past i v == some 1)) = false := by
              apply Bool.eq_false_iff.mpr; intro ha
              obtain ⟨v, hv, hcv⟩ := List.any_eq_true.mp ha
              exact Nat.find_min hex (List.mem_range.mp hv) (beq_iff_eq.mp hcv)
            have hst2 : carryScore p xs past i t = some 2 := by simp [carryScore, ht, hnot]
            have hbd := carryNine_contracts p k xs past i t (by simp [carryNineRule, hst2])
            have hmt : (t, 2) ∈ (carryNineRule p).ends k xs past i := by
              refine List.mem_filterMap.mpr ⟨t, List.mem_range.mpr (by omega), ?_⟩
              simp [hbd.1, carryNineRule, hst2]
            have heq_sc : sc = 1 := Option.some.inj hrj.symm
            subst heq_sc
            unfold BlockRule.preferred at hpj
            have hsj1 : carryScore p xs past i j = some 1 := by
              unfold carryScore; simp only [hc, hhas1, ↓reduceIte]
            simp only [carryNineRule, hsj1, hlt, hle, and_self, decide_true, Bool.true_and] at hpj
            have := of_decide_eq_true (List.all_eq_true.mp hpj (t, 2) hmt)
            omega
          · rename_i hno1
            have hno1g : ((List.range j).any (fun t => carryClassGate p g xs past i t == some 1)) = false := by
              apply Bool.eq_false_iff.mpr; intro ha
              obtain ⟨t, ht, hct⟩ := List.any_eq_true.mp ha
              have ho := (carryClassGate_eq_some (beq_iff_eq.mp hct)).2
              exact hno1 (List.any_eq_true.mpr ⟨t, ht, beq_iff_eq.mpr ho⟩)
            have hcg1 : carryClassGate p g xs past i j = some 1 := by simp [carryClassGate, hg, hc]
            have hsg2 : carryScoreGate p g xs past i j = some 2 := by simp [carryScoreGate, hcg1, hno1g]
            unfold BlockRule.preferred
            simp only [carryNineFilterGate, hsg2, hlt, hle, and_self, decide_true, Bool.true_and]
            apply List.all_eq_true.mpr; intro e he
            exact decide_eq_true (carryScoreGate_le_two (mem_ends _ k xs he).2.2)
        | succ _ => simp [hc] at hrj
  noBlockWhenEmpty := by
    intro A _ k xs past i hemp
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨hlt, hle, hre⟩ := mem_ends (carryNineFilterGate p g) k xs he
    have ho := (carryScoreGate_some_implies_orig_some hre).1
    obtain ⟨sco, hsco⟩ := Option.isSome_iff_exists.mp ho
    have hmo : (e.1, sco) ∈ (carryNineRule p).ends k xs past i := by
      refine List.mem_filterMap.mpr ⟨e.1, List.mem_range.mpr (by omega), ?_⟩
      simp only [hlt, ↓reduceIte]
      change Option.map _ ((carryNineRule p).rank 0 xs past i e.1) = some (e.1, sco)
      rw [hsco]; rfl
    rw [hemp] at hmo; cases hmo
  gateSound := by
    intro A _ k xs past i j h
    obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp h
    exact (carryScoreGate_some_implies_orig_some hsc).2

private theorem findSome?_eq_none_of_pointwise {α β : Type _} (l : List α)
    (f1 f2 : α → Option β) (himp : ∀ a ∈ l, f1 a = none → f2 a = none)
    (hnone : l.findSome? f1 = none) : l.findSome? f2 = none := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.findSome?_cons] at hnone ⊢
    cases h1 : f1 a with
    | some _ => rw [h1] at hnone; cases hnone
    | none =>
      rw [h1] at hnone
      rw [himp a (by simp) h1]
      exact ih (fun x hx => himp x (by simp [hx])) hnone

private theorem findSome?_eq_some_of_pointwise {α β : Type _} (l : List α)
    (f1 f2 : α → Option β) {b : β}
    (himp_none : ∀ a ∈ l, f1 a = none → f2 a = none)
    (himp_some : ∀ a ∈ l, f1 a = some b → f2 a = some b)
    (hsome : l.findSome? f1 = some b) : l.findSome? f2 = some b := by
  induction l with
  | nil => simp [List.findSome?] at hsome
  | cons a rest ih =>
    simp only [List.findSome?_cons] at hsome ⊢
    cases h1 : f1 a with
    | some v =>
      rw [h1] at hsome; simp only [Option.some.injEq] at hsome; subst hsome
      rw [himp_some a (by simp) h1]
    | none =>
      rw [h1] at hsome
      rw [himp_none a (by simp) h1]
      exact ih (fun x hx => himp_none x (by simp [hx])) (fun x hx => himp_some x (by simp [hx])) hsome

private theorem firstBreakOrExpandGated?_none_of_orig_none {g : BlockGate.{0}}
    {A : Type} [LinearOrder A] {xs : List (Seg A)} {i seed : Nat} {req : Bool}
    (h : firstBreakOrExpand? xs seed req = none) :
    firstBreakOrExpandGated? g xs i seed req = none := by
  unfold firstBreakOrExpand? at h
  unfold firstBreakOrExpandGated?
  cases hw : Center.window? xs seed (seed + extRun xs seed) with
  | none => rfl
  | some z =>
    simp only [hw, Option.bind_eq_bind, Option.bind_some] at h ⊢
    cases hnx : xs[z.stop]? with
    | none => rfl
    | some next =>
      simp only [hnx, Option.bind_some] at h ⊢
      by_cases hext : z.extendsWith next
      · simp [hext]
      · simp only [hext, decide_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
        apply findSome?_eq_none_of_pointwise _ _ _ _ h
        intro k _ hk
        cases hl : xs[k]? with
        | none => rfl
        | some leave =>
          cases hb : xs[k + 1]? with
          | none => rfl
          | some back =>
            simp only [hl, hb, Option.bind_some] at hk ⊢
            set cg := match back.dir.flip with
              | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave))
              | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave))
            set cutEnd := if cg.2 = true then k else k + 1
            by_cases hgn : (!g.pass xs i cutEnd) = true
            · simp [hgn]
            · rw [ite_eq_right (fun h => False.elim (hgn h))]; exact hk

private theorem firstBreakOrExpandGated?_eq_of_pass {g : BlockGate.{0}}
    {A : Type} [LinearOrder A] {xs : List (Seg A)} {i seed j : Nat} {req b : Bool}
    (h : firstBreakOrExpand? xs seed req = some (j, b))
    (hgp : g.pass xs i j = true) :
    firstBreakOrExpandGated? g xs i seed req = some (j, b) := by
  unfold firstBreakOrExpand? at h
  unfold firstBreakOrExpandGated?
  cases hw : Center.window? xs seed (seed + extRun xs seed) with
  | none => simp [hw] at h
  | some z =>
    simp only [hw, Option.bind_eq_bind, Option.bind_some] at h ⊢
    cases hnx : xs[z.stop]? with
    | none => simp [hnx] at h
    | some next =>
      simp only [hnx, Option.bind_some] at h ⊢
      by_cases hext : z.extendsWith next
      · simp [hext] at h
      · simp only [hext, decide_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
        apply findSome?_eq_some_of_pointwise _ _ _ _ _ h
        · intro k _ hk
          cases hl : xs[k]? with
          | none => rfl
          | some leave =>
            cases hb : xs[k + 1]? with
            | none => rfl
            | some back =>
              simp only [hl, hb, Option.bind_some] at hk ⊢
              set cg := match back.dir.flip with
                | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave))
                | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave))
              set cutEnd := if cg.2 = true then k else k + 1
              by_cases hgn : (!g.pass xs i cutEnd) = true
              · simp [hgn]
              · rw [ite_eq_right (fun h => False.elim (hgn h))]; exact hk
        · intro k _ hk
          cases hl : xs[k]? with
          | none => simp [hl] at hk
          | some leave =>
            cases hb : xs[k + 1]? with
            | none => simp [hl, hb] at hk
            | some back =>
              simp only [hl, hb, Option.bind_some] at hk ⊢
              set cg := match back.dir.flip with
                | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave))
                | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave))
              set cutEnd := if cg.2 = true then k else k + 1
              change (if z.thirdAt back.dir.flip xs k = true then some (cutEnd, hasExpansionAfter xs z k)
                else if (!req && decide (k ≤ z.stop) && decide (z.start + 3 ≤ k) && cg.1 && hasExpansionAfter xs z k) = true
                then some (cutEnd, true) else none) = some (j, b) at hk
              have hcut : cutEnd = j := by
                split at hk
                · simp only [Option.some.injEq, Prod.mk.injEq] at hk; exact hk.1
                · split at hk
                  · simp only [Option.some.injEq, Prod.mk.injEq] at hk; exact hk.1
                  · cases hk
              have hgn : (!g.pass xs i cutEnd) = false := by rw [hcut, hgp]; rfl
              rw [hgn]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hk

/-- 4. 无上限处理一满足 `GateAligned`（覆盖 2 个规则）。 -/
theorem noCapFilterGate_aligned {g : BlockGate.{0}} (hg : GateLaws g) :
    GateAligned noCapRule (noCapFilterGate g) g where
  agreeOnPass := by
    intro A _ k xs past i j hw hgp
    obtain ⟨_, hmj⟩ := winner_mem noCapRule k xs hw
    obtain ⟨hlt, hle, hrj⟩ := mem_ends noCapRule k xs hmj
    change (if completesUncapped xs i j then some 0 else none) = some _ at hrj
    have hc_orig : completesUncapped xs i j = true := by
      cases hc : completesUncapped xs i j <;> simp [hc] at hrj ⊢
    unfold completesUncapped at hc_orig
    cases hs : firstSeedFrom xs i with
    | none => simp [hs] at hc_orig
    | some seed =>
      simp only [hs, beq_iff_eq] at hc_orig
      cases hon : firstOnlineBreakOrExpand? xs seed false with
      | none => rw [hon] at hc_orig; cases hc_orig
      | some res =>
        rw [hon] at hc_orig; simp only [Option.map_some, Option.some.injEq] at hc_orig
        obtain ⟨j', b⟩ := res
        dsimp only at hc_orig; subst hc_orig
        have hon_g : firstOnlineBreakOrExpandGated? g xs i seed false = some (j', b) := by
          unfold firstOnlineBreakOrExpand? at hon
          unfold firstOnlineBreakOrExpandGated?
          apply findSome?_eq_some_of_pointwise _ _ _ _ _ hon
          · intro t _ ht
            exact firstBreakOrExpandGated?_none_of_orig_none ht
          · intro t ht hst
            have ht_le : t ≤ xs.length := by have := List.mem_range.mp ht; omega
            have hj_le_t : j' ≤ (xs.take t).length := by
              -- 由 firstBreakOrExpand? 在 xs.take t 命中，推出 j' ≤ (xs.take t).length
              unfold firstBreakOrExpand? at hst
              cases hw1 : Center.window? (xs.take t) seed (seed + extRun (xs.take t) seed) with
              | none => simp [hw1] at hst
              | some z =>
                simp only [hw1, Option.bind_eq_bind, Option.bind_some] at hst
                cases hnx : (xs.take t)[z.stop]? with
                | none => simp [hnx] at hst
                | some next =>
                  simp only [hnx, Option.bind_some] at hst
                  split at hst
                  · cases hst
                  · obtain ⟨_, k0, _, _, hk0, _⟩ := List.findSome?_eq_some_iff.mp hst
                    cases hl0 : (xs.take t)[k0]? with
                    | none => simp [hl0] at hk0
                    | some lv =>
                      cases hb0 : (xs.take t)[k0 + 1]? with
                      | none => simp [hl0, hb0] at hk0
                      | some bk =>
                        have hk1 := (List.getElem?_eq_some_iff.mp hb0).1
                        simp only [hl0, hb0, Option.bind_some] at hk0
                        cases hbd0 : bk.dir <;> simp only [hbd0, Dir.flip] at hk0
                        · split at hk0
                          · simp only [Option.some.injEq, Prod.mk.injEq] at hk0
                            rw [← hk0.1]; split <;> omega
                          · split at hk0
                            · simp only [Option.some.injEq, Prod.mk.injEq] at hk0
                              rw [← hk0.1]; split <;> omega
                            · cases hk0
                        · split at hk0
                          · simp only [Option.some.injEq, Prod.mk.injEq] at hk0
                            rw [← hk0.1]; split <;> omega
                          · split at hk0
                            · simp only [Option.some.injEq, Prod.mk.injEq] at hk0
                              rw [← hk0.1]; split <;> omega
                            · cases hk0
            have hgp_t : g.pass (xs.take t) i j' = true := by
              have hpre : xs.take t <+: xs := _root_.List.take_prefix t xs
              have := hg.prefixLocal hpre i j' hj_le_t
              rw [hgp] at this; exact this.symm
            exact firstBreakOrExpandGated?_eq_of_pass hst hgp_t
        have hcg : completesUncappedGated g xs i j' = true := by
          unfold completesUncappedGated; simp [hs, hon_g]
        apply winners_eq_singleton_of_det_preferred (noCapFilterGate_det g)
        unfold BlockRule.preferred
        have hrg : (noCapFilterGate g).rank k xs past i j' = some 0 := by simp [noCapFilterGate, hcg]
        rw [hrg]
        simp only [hlt, hle, and_self, decide_true, Bool.true_and]
        apply List.all_eq_true.mpr; intro e he
        obtain ⟨_, _, hre⟩ := mem_ends (noCapFilterGate g) k xs he
        change (if completesUncappedGated g xs i e.1 then some 0 else none) = some e.2 at hre
        split at hre
        · injection hre with h0; rw [← h0]; exact decide_eq_true (le_refl 0)
        · cases hre
  noBlockWhenEmpty := by
    intro A _ k xs past i hemp
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨hlt, hle, hre⟩ := mem_ends (noCapFilterGate g) k xs he
    change (if completesUncappedGated g xs i e.1 then some 0 else none) = some e.2 at hre
    have hcg : completesUncappedGated g xs i e.1 = true := by
      cases hc : completesUncappedGated g xs i e.1 <;> simp [hc] at hre ⊢
    unfold completesUncappedGated at hcg
    cases hs : firstSeedFrom xs i with
    | none => simp [hs] at hcg
    | some seed =>
      simp only [hs, beq_iff_eq] at hcg
      cases hon_orig : firstOnlineBreakOrExpand? xs seed false with
      | none =>
        have hon_g_none : firstOnlineBreakOrExpandGated? g xs i seed false = none := by
          unfold firstOnlineBreakOrExpand? at hon_orig
          unfold firstOnlineBreakOrExpandGated?
          exact findSome?_eq_none_of_pointwise _ _ _
            (fun t _ ht => firstBreakOrExpandGated?_none_of_orig_none ht) hon_orig
        rw [hon_g_none] at hcg; cases hcg
      | some p0 =>
        have hcomp : completesUncapped xs i p0.1 = true := by
          unfold completesUncapped; simp [hs, hon_orig]
        have hbd := nocap_contracts k xs past i p0.1 (by simp [noCapRule, hcomp])
        have hmo : (p0.1, 0) ∈ noCapRule.ends k xs past i := by
          refine List.mem_filterMap.mpr ⟨p0.1, List.mem_range.mpr (by omega), ?_⟩
          simp [hbd.1, noCapRule, hcomp]
        rw [hemp] at hmo; cases hmo
  gateSound := by
    intro A _ k xs past i j h
    change (if completesUncappedGated g xs i j then some 0 else none).isSome = true at h
    split at h
    · rename_i hc
      unfold completesUncappedGated at hc
      cases hs : firstSeedFrom xs i with
      | none => simp [hs] at hc
      | some seed =>
        simp only [hs, beq_iff_eq] at hc
        cases ho : firstOnlineBreakOrExpandGated? g xs i seed false with
        | none => rw [ho] at hc; cases hc
        | some p =>
          rw [ho] at hc; simp only [Option.map_some, Option.some.injEq] at hc
          subst hc
          exact (firstOnlineBreakOrExpandGated?_bounds hg ho).2.2
    · simp at h

end AgreementDomain

end ChanExplore.Measure2493.PartB
