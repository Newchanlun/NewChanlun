import Chan.Defs.Alt.Zigzag
import Chan.Defs.Center.Center
import Chan.Defs.Level.Canonical
import Chan.Defs.Level.CarryNine
import Chan.Defs.Level.NoCap
import Chan.Defs.Level.SameLevel
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.Fm10bExpandBranch

namespace ChanExplore.Measure2493

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws

section GeometryDefs

universe u
variable {P : Type u} [LinearOrder P]

/-- 相邻两段方向严格交替。 -/
def Alternating (xs : List (Seg P)) : Prop :=
  ∀ ⦃n a b⦄, xs[n]? = some a → xs[n + 1]? = some b → a.dir ≠ b.dir

/-- 相邻两段按有向端点共端相接。 -/
def Joined (xs : List (Seg P)) : Prop :=
  ∀ ⦃n a b⦄, xs[n]? = some a → xs[n + 1]? = some b → a.zigEnd = b.zigStart

/-- 每段严格非退化（无 `lo = hi` 平段）。 -/
abbrev StrictSegs (xs : List (Seg P)) : Prop :=
  ∀ s ∈ xs, s.range.lo < s.range.hi

/-- 存在单调缝价链（对应 #2477 与 #2479 预研的 `SeamMonotone`）。 -/
def SeamMonotone (ys : List (Seg P)) : Prop :=
  ys = [] ∨ ∃ p : Nat → P, ∀ ⦃i s⦄, ys[i]? = some s →
    s.range.lo ≤ p i ∧ p i ≤ s.range.hi ∧
    s.range.lo ≤ p (i + 1) ∧ p (i + 1) ≤ s.range.hi ∧
    (match s.dir with | .up => p i ≤ p (i + 1) | .down => p (i + 1) ≤ p i)

/-- `AltSeq` 的 `IsChain` 等价于下标版 `Alternating`。 -/
theorem alternating_of_isChain {xs : List (Seg P)}
    (h : xs.IsChain (fun a b => a.dir ≠ b.dir)) : Alternating xs := by
  induction xs with
  | nil => intro n a b ha; simp at ha
  | cons x rest ih =>
    intro n a b ha hb
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      cases rest with
      | nil => simp at hb
      | cons y ys =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hb
        subst hb
        exact (List.isChain_cons_cons.mp h).1
    | succ k =>
      simp only [List.getElem?_cons_succ] at ha hb
      exact ih (List.isChain_cons.mp h).2 ha hb

theorem alternating_of_altSeq (s : AltSeq P) : Alternating s.items :=
  alternating_of_isChain s.alternating

/-- `Zigzag` 满足 `Alternating ∧ Joined`。 -/
theorem joined_of_zigzag (z : Zigzag P) : Joined z.val.items := by
  intro n a b ha hb
  have hlt1 : n + 1 < z.val.items.length := (List.getElem?_eq_some_iff.mp hb).1
  have hmem : (a, b) ∈ z.val.items.zip z.val.items.tail := by
    have hlt_zip : n < (z.val.items.zip z.val.items.tail).length := by
      simp [List.length_zip, List.length_tail]; omega
    have hget : (z.val.items.zip z.val.items.tail)[n]'hlt_zip = (a, b) := by
      rw [List.getElem_zip]
      have ha' : z.val.items[n]'(by omega) = a := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans ha)
      have hb' : z.val.items.tail[n]'(by simp; omega) = b := by
        rw [List.getElem_tail]
        exact Option.some.inj ((List.getElem?_eq_getElem hlt1).symm.trans hb)
      exact Prod.ext ha' hb'
    rw [← hget]
    exact List.getElem_mem hlt_zip
  exact z.property (a, b) hmem

/-- `Alternating` 下第 `k` 段方向由奇偶唯一决定。 -/
theorem alternating_dir_at {xs : List (Seg P)} (halt : Alternating xs)
    {k : Nat} (hk : k < xs.length) (h0 : 0 < xs.length) :
    xs[k].dir = if k % 2 = 0 then xs[0].dir else xs[0].dir.flip := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : m < xs.length := by omega
    have hne : xs[m].dir ≠ xs[m + 1].dir :=
      halt (List.getElem?_eq_getElem hm) (List.getElem?_eq_getElem hk)
    have him := ih hm
    by_cases hp : m % 2 = 0
    · have hp1 : (m + 1) % 2 ≠ 0 := by omega
      simp only [hp, ↓reduceIte] at him
      simp only [hp1, ↓reduceIte]
      rw [him] at hne
      cases hd0 : xs[0].dir <;> cases hdk : xs[m + 1].dir <;> simp_all [Dir.flip]
    · have hp1 : (m + 1) % 2 = 0 := by omega
      simp only [hp, ↓reduceIte] at him
      simp only [hp1, ↓reduceIte]
      rw [him] at hne
      cases hd0 : xs[0].dir <;> cases hdk : xs[m + 1].dir <;> simp_all [Dir.flip]

/-- `hullInterval` 凸包包含所有成员区间。 -/
theorem hullInterval_le_lo (a : Bar P) (bs : List (Bar P)) :
    (hullInterval a bs).lo ≤ a.lo ∧ a.hi ≤ (hullInterval a bs).hi := by
  induction bs generalizing a with
  | nil => exact ⟨le_refl _, le_refl _⟩
  | cons b rest ih =>
    have h := ih ⟨min a.lo b.lo, max a.hi b.hi,
      le_trans (min_le_left _ _) (le_trans a.ordered (le_max_left _ _))⟩
    exact ⟨le_trans h.1 (min_le_left _ _), le_trans (le_max_left _ _) h.2⟩

theorem mem_hullInterval {x0 x : Bar P} {bs : List (Bar P)} (hx : x ∈ x0 :: bs) :
    (hullInterval x0 bs).lo ≤ x.lo ∧ x.hi ≤ (hullInterval x0 bs).hi := by
  induction bs generalizing x0 with
  | nil =>
    simp at hx; subst hx; exact ⟨le_refl _, le_refl _⟩
  | cons b rest ih =>
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact hullInterval_le_lo x (b :: rest)
    · rcases List.mem_cons.mp hrest with rfl | htail
      · have h := hullInterval_le_lo ⟨min x0.lo x.lo, max x0.hi x.hi,
          le_trans (min_le_left _ _) (le_trans x0.ordered (le_max_left _ _))⟩ rest
        exact ⟨le_trans h.1 (min_le_right _ _), le_trans (le_max_right _ _) h.2⟩
      · exact ih (List.mem_cons_of_mem _ htail)

theorem hullInterval_contains_all {a : Bar P} {bs : List (Bar P)} {lo hi : P}
    (ha : lo ≤ a.lo ∧ a.hi ≤ hi) (hbs : ∀ b ∈ bs, lo ≤ b.lo ∧ b.hi ≤ hi) :
    lo ≤ (hullInterval a bs).lo ∧ (hullInterval a bs).hi ≤ hi := by
  induction bs generalizing a with
  | nil => exact ha
  | cons b rest ih =>
    have hb := hbs b (by simp)
    apply ih
    · exact ⟨le_min ha.1 hb.1, max_le ha.2 hb.2⟩
    · intro x hx; exact hbs x (by simp [hx])

theorem extract_getElem_eq {α : Type _} (xs : List α) (i j n : Nat)
    (hn : n < (xs.extract i j).length) (hin : i + n < xs.length) :
    (xs.extract i j)[n]'hn = xs[i + n]'hin := by
  have heq : xs.extract i j = (xs.drop i).take (j - i) := List.extract_eq_take_drop
  have hn' : n < ((xs.drop i).take (j - i)).length := heq ▸ hn
  calc
    (xs.extract i j)[n]'hn = ((xs.drop i).take (j - i))[n]'hn' := by grind
    _ = (xs.drop i)[n]'(by simp [List.length_drop]; omega) := List.getElem_take
    _ = xs[i + n]'hin := List.getElem_drop

/-- `BlockRule.coarsen` 成功时，粗化段方向等于首段方向，值域包络块内每一段。 -/
theorem coarsen_spec {xs : List (Seg P)} {i j : Nat} {u : Seg P}
    (hc : BlockRule.coarsen xs i j .firstSegment = some u) :
    i < j ∧ j ≤ xs.length ∧
    ∃ (hi : i < xs.length) (hj1 : j - 1 < xs.length),
      u.dir = (xs[i]'hi).dir ∧
      (∀ t (ht : t < xs.length), i ≤ t → t < j →
        u.range.lo ≤ (xs[t]'ht).range.lo ∧ (xs[t]'ht).range.hi ≤ u.range.hi) ∧
      u.range.lo ≤ (xs[i]'hi).range.lo ∧ (xs[i]'hi).range.hi ≤ u.range.hi ∧
      u.range.lo ≤ (xs[j - 1]'hj1).range.lo ∧ (xs[j - 1]'hj1).range.hi ≤ u.range.hi := by
  unfold BlockRule.coarsen at hc
  split at hc
  · rename_i hbd
    have ⟨hij, hjlen⟩ := hbd
    have hlen : (xs.extract i j).length = j - i := by simp; omega
    cases hex : xs.extract i j with
    | nil => rw [hex] at hlen; simp at hlen; omega
    | cons a tail =>
      simp only [hex, Option.some.injEq] at hc
      have hi : i < xs.length := by omega
      have hj1 : j - 1 < xs.length := by omega
      have ha_eq : a = xs[i]'hi := by
        have h0 : (xs.extract i j)[0]'(by omega) = xs[i]'hi := by
          have := extract_getElem_eq xs i j 0 (by omega) hi
          simp only [Nat.add_zero] at this
          exact this
        have h0' : (xs.extract i j)[0]'(by omega) = a := by simp [hex]
        exact h0'.symm.trans h0
      have hcov : ∀ t (ht : t < xs.length), i ≤ t → t < j →
          u.range.lo ≤ (xs[t]'ht).range.lo ∧ (xs[t]'ht).range.hi ≤ u.range.hi := by
        intro t ht hit htj
        have hidx : t - i < (xs.extract i j).length := by omega
        have hget : (xs.extract i j)[t - i]'hidx = xs[t]'ht := by
          have := extract_getElem_eq xs i j (t - i) hidx (by omega)
          have heqt : i + (t - i) = t := by omega
          simp only [heqt] at this
          exact this
        have hmem : xs[t]'ht ∈ a :: tail := by
          rw [← hex, ← hget]; exact List.getElem_mem hidx
        have hm_map : (xs[t]'ht).range ∈ a.range :: tail.map Seg.range := by
          rcases List.mem_cons.mp hmem with h1 | h2
          · rw [h1]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨xs[t]'ht, h2, rfl⟩)
        rw [← hc]
        exact mem_hullInterval hm_map
      refine ⟨hij, hjlen, hi, hj1, ?_, hcov,
        (hcov i hi (le_refl _) hij).1, (hcov i hi (le_refl _) hij).2,
        (hcov (j - 1) hj1 (by omega) (by omega)).1, (hcov (j - 1) hj1 (by omega) (by omega)).2⟩
      rw [← hc, CoarseDirPolicy.dirOf, ha_eq]
  · contradiction

/-- `Joined` 蕴含 `SeamMonotone`。 -/
theorem seamMonotone_of_joined {ys : List (Seg P)} (hj : Joined ys) : SeamMonotone ys := by
  cases ys with
  | nil => exact Or.inl rfl
  | cons a rest =>
    right
    let p : Nat → P := fun i =>
      match i with
      | 0 => a.zigStart
      | k + 1 => match (a :: rest)[k]? with | some s => s.zigEnd | none => a.zigStart
    refine ⟨p, ?_⟩
    intro i s hi
    have hlo_s : s.range.lo ≤ s.zigStart ∧ s.zigStart ≤ s.range.hi := by
      cases hd : s.dir <;> simp [Seg.zigStart, hd, s.range.ordered]
    have hlo_e : s.range.lo ≤ s.zigEnd ∧ s.zigEnd ≤ s.range.hi := by
      cases hd : s.dir <;> simp [Seg.zigEnd, hd, s.range.ordered]
    have hpi : p i = s.zigStart := by
      cases i with
      | zero => simp at hi; simp [p, hi]
      | succ k =>
        have hk : k + 1 < (a :: rest).length := (List.getElem?_eq_some_iff.mp hi).1
        have hprev : (a :: rest)[k]? = some (a :: rest)[k] := List.getElem?_eq_getElem (by omega)
        simp only [p, hprev]
        exact hj hprev hi
    have hpi1 : p (i + 1) = s.zigEnd := by simp [p, hi]
    rw [hpi, hpi1]
    refine ⟨hlo_s.1, hlo_s.2, hlo_e.1, hlo_e.2, ?_⟩
    cases hd : s.dir <;> simp [Seg.zigStart, Seg.zigEnd, hd, s.range.ordered]

/-- 3 段中段向下的强缝单调否定判据：`s0.hi < s2.lo` 且 `s1.dir = .down` 则 `¬ SeamMonotone`。 -/
theorem not_seamMonotone_of_mid_down_jump {ys : List (Seg P)} {i : Nat} {s0 s1 s2 : Seg P}
    (h0 : ys[i]? = some s0) (h1 : ys[i + 1]? = some s1) (h2 : ys[i + 2]? = some s2)
    (hd : s1.dir = .down) (hgap : s0.range.hi < s2.range.lo) :
    ¬ SeamMonotone ys := by
  rintro (rfl | ⟨p, hp⟩)
  · simp at h0
  · have a0 := hp h0
    have a1 := hp h1
    have a2 := hp h2
    rw [hd] at a1
    have hle1 : p (i + 1) ≤ s0.range.hi := a0.2.2.2.1
    have hle2 : s2.range.lo ≤ p (i + 2) := a2.1
    have hdn : p (i + 2) ≤ p (i + 1) := a1.2.2.2.2
    exact not_lt_of_ge (le_trans hle2 (le_trans hdn hle1)) hgap

end GeometryDefs

section RealEndpointsAndRelabel

universe u
variable {P : Type u} [LinearOrder P]

/-- 块 `[i, j)` 的底层真实起止价与方向：在共端折线底层，取首段 `zigStart` 与末段 `zigEnd`。 -/
def blockRealEndpoints? (xs : List (Seg P)) (i j : Nat) : Option (Dir × P × P) :=
  if i < j && j ≤ xs.length then
    match xs[i]?, xs[j - 1]? with
    | some a, some b => some (a.dir, a.zigStart, b.zigEnd)
    | _, _ => none
  else none

/-- 按真实起止价计算的净方向（平端沿首段方向）。 -/
def netDirOf (firstDir : Dir) (p0 pn : P) : Dir :=
  if p0 < pn then .up
  else if pn < p0 then .down
  else firstDir

/-- 判断块 `[i, j)` 是否为逆向块（首段方向与真实首尾净方向严格相反）。 -/
def isReversedBlock (xs : List (Seg P)) (i j : Nat) : Bool :=
  match blockRealEndpoints? xs i j with
  | some (d, p0, pn) =>
    match d with
    | .up => decide (pn < p0)
    | .down => decide (p0 < pn)
  | none => false

/-- 将上层某一段按对应底层块的真实起止价改标为净方向，区间 `range` 与来源 `source` 完全不变。 -/
def relabelSegNet (base : List (Seg P)) (i j : Nat) (u : Seg P) : Seg P :=
  match blockRealEndpoints? base i j with
  | some (d, p0, pn) => ⟨netDirOf d p0 pn, u.range, u.source⟩
  | none => u

/-- 对第 1 层段列（由底层 `base` 与第 0 层切点行 `cuts` 粗化得到）逐段改标为真实净方向。 -/
def relabelStageNet (base : List (Seg P)) (cuts : List Nat) (ys : List (Seg P)) : List (Seg P) :=
  ((cuts.zip cuts.tail).zip ys).map fun ((i, j), u) => relabelSegNet base i j u

/-- 逆向块在按净方向改标时，方向严格翻转；非逆向块方向不变。 -/
theorem netDirOf_eq_flip_iff (d : Dir) (p0 pn : P) :
    netDirOf d p0 pn = d.flip ↔ (match d with | .up => pn < p0 | .down => p0 < pn) := by
  unfold netDirOf
  cases d with
  | up =>
    simp only [Dir.flip]
    by_cases h1 : p0 < pn
    · simp [h1, not_lt.mpr (le_of_lt h1)]
    · by_cases h2 : pn < p0
      · simp [h1, h2]
      · simp [h1, h2]
  | down =>
    simp only [Dir.flip]
    by_cases h1 : p0 < pn
    · simp [h1]
    · by_cases h2 : pn < p0
      · simp [h1, h2]
      · simp [h1, h2]

theorem relabelStageNet_preserves_range_source (base : List (Seg P)) (cuts : List Nat)
    (ys : List (Seg P)) (hlen : (cuts.zip cuts.tail).length = ys.length) :
    (relabelStageNet base cuts ys).map (fun s => (s.range, s.source)) =
      ys.map (fun s => (s.range, s.source)) := by
  unfold relabelStageNet
  have haux : ∀ (ps : List (Nat × Nat)) (zs : List (Seg P)), ps.length = zs.length →
      ((ps.zip zs).map fun ((i, j), u) => relabelSegNet base i j u).map (fun s => (s.range, s.source)) =
        zs.map (fun s => (s.range, s.source)) := by
    intro ps
    induction ps with
    | nil =>
      intro zs hz
      cases zs with
      | nil => rfl
      | cons _ _ => simp at hz
    | cons p rest ih =>
      intro zs hz
      cases zs with
      | nil => simp at hz
      | cons z zrest =>
        simp only [List.zip_cons_cons, List.map_cons]
        have h1 : ((relabelSegNet base p.1 p.2 z).range, (relabelSegNet base p.1 p.2 z).source) =
            (z.range, z.source) := by
          unfold relabelSegNet
          cases blockRealEndpoints? base p.1 p.2 with
          | none => rfl
          | some v => rfl
        rw [h1]
        congr 1
        exact ih zrest (by simpa using hz)
  exact haux (cuts.zip cuts.tail) ys hlen

end RealEndpointsAndRelabel

section TowerHelpers

universe u

/-- 给定价格折线构造 `AltSeq Nat`（需调用方证交替）。 -/
def mkAltSeqNat (ps : List Nat)
    (halt : (prices ps).IsChain (fun a b => a.dir ≠ b.dir)) : AltSeq Nat :=
  ⟨prices ps, halt⟩

/-- 给定价格折线构造 `Zigzag Nat`（需调用方证交替与共端）。 -/
def mkZigzagNat (ps : List Nat)
    (halt : (prices ps).IsChain (fun a b => a.dir ≠ b.dir))
    (hjoin : ∀ p ∈ (prices ps).zip (prices ps).tail, p.1.zigEnd = p.2.zigStart) : Zigzag Nat :=
  ⟨⟨prices ps, halt⟩, hjoin⟩

/-- 构造合法切点链 `CutChain`。 -/
def mkCutChain (n : Nat) (ms : List Nat)
    (hne : ms ≠ []) (hinc : ms.IsChain (· < ·)) (hbd : ∀ j ∈ ms, j ≤ n) : CutChain n :=
  ⟨ms, hne, hinc, hbd⟩

/-- 构造单层切点塔（深度 1）。 -/
def mkTower1 (r : BlockRule.{0}) (base : AltSeq Nat) (c0 : CutChain base.items.length)
    (hanc : c0.anchoredZero)
    (hreal : (realize .firstSegment (Stage.bottom base) [c0.marks]).isSome = true) :
    LevelTower r .firstSegment base :=
  ⟨⟨[c0], by simp⟩, by intro row hrow; simp at hrow; rw [hrow]; exact hanc, hreal⟩

/-- 构造双层切点塔（深度 2）。 -/
def mkTower2 (r : BlockRule.{0}) (base : AltSeq Nat)
    (c0 c1 : CutChain base.items.length)
    (href : ∀ j ∈ c1.marks, j ∈ c0.marks)
    (hanc0 : c0.anchoredZero) (hanc1 : c1.anchoredZero)
    (hreal : (realize .firstSegment (Stage.bottom base) [c0.marks, c1.marks]).isSome = true) :
    LevelTower r .firstSegment base :=
  ⟨⟨[c0, c1], by simpa using href⟩,
   by intro row hrow; simp at hrow; rcases hrow with rfl | rfl; exact hanc0; exact hanc1,
   hreal⟩

/-- 提取规范塔的第 1 层段列（若塔深 ≥ 1）。 -/
def level1Of {P : Type u} [LinearOrder P] {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    {base : AltSeq P} (t : LevelTower r dir base) : Option (List (Seg P)) :=
  match t.stages? with
  | some (levels, top) =>
    if levels.length = 0 then none
    else if levels.length = 1 then some top.items
    else levels[1]?.map (fun p => p.1.items)
  | none => none

/-- 提取规范塔的第 2 层段列（若塔深 ≥ 2）。 -/
def level2Of {P : Type u} [LinearOrder P] {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    {base : AltSeq P} (t : LevelTower r dir base) : Option (List (Seg P)) :=
  match t.stages? with
  | some (levels, top) =>
    if levels.length < 2 then none
    else if levels.length = 2 then some top.items
    else levels[2]?.map (fun p => p.1.items)
  | none => none

/-- 提取规范塔的全部层段列（含第 0 层与塔顶）。 -/
def allStagesOf {P : Type u} [LinearOrder P] {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    {base : AltSeq P} (t : LevelTower r dir base) : Option (List (Stage P)) :=
  t.stages?.map (fun p => p.1.map Prod.fst ++ [p.2])

/-- 默认九段规则简记。 -/
abbrev rCarryNine : BlockRule.{0} := carryNineRule CarryNineParams.default
abbrev rNoCap : BlockRule.{0} := noCapRule
abbrev rSameLevel0 : BlockRule.{0} := sameLevelRule 0 rCarryNine

end TowerHelpers

end ChanExplore.Measure2493
