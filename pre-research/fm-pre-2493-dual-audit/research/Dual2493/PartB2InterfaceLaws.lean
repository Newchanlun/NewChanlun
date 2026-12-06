module

public import Chan.Proofs.CanonicalTowerBase

/-!
# 三条现行规则的五项接口律（15 格）与总接口律定理

本模块承接 `#2486`（依据 `#2475`），将主干 `Chan.Defs.Level.InterfaceLaws` 的全称布尔合取拆分为
五项独立谓词（边界 `LawContracts`、成核 `LawSeeded`、序嵌入不变 `LawOrderInvariant`、
镜像对偶不变 `LawMirrorInvariant`、已确认前缀稳定 `LawStable`），并逐项证明三条现行块规则
（任意参数的 `carryNineRule`、位于 `Type 0` 的 `noCapRule`、任意目标深度的 `sameLevelRule`）
共 15 格接口律及组合后的主干 `InterfaceLaws` 定理。

所有接口律子句均量化任意层深、一般段列（不要求方向交替）、既往切点及候选起止边界。
`noCapRule` 及其委托限定在 `Type 0`；正深度 `sameLevelRule d sub` 对一般子规则 `sub`
要求 `sub` 满足对应的接口律，目标深度 0 不调用子规则而对任意 `sub` 无前件成立。
-/

@[expose] public section

namespace Dual2493.PartB2.InterfaceLaws

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order Chan.Defs.Path
open Chan.Proofs.CanonicalTower
universe u

/-! ## 第一部分：单条接口律的分拆包装 -/

section Clauses

/-- 接口律子句 1（边界合约）：只要候选有评分，必有 `i < j ≤ xs.length`。 -/
def LawContracts (r : BlockRule.{u}) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat),
    (r.rank k xs past i j).isSome = true → i < j ∧ j ≤ xs.length

/-- 接口律子句 2（成核要求）：只要候选有评分，必至少跨 3 段且块内存在可成核三段窗口。 -/
def LawSeeded (r : BlockRule.{u}) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat),
    (r.rank k xs past i j).isSome = true →
      i + 3 ≤ j ∧ (List.range (j - i - 2)).any (fun n => CanSeedCenter xs (i + n)) = true

/-- 接口律子句 3（序嵌入不变）：严格保序嵌入保持评分与已确认标志。 -/
def LawOrderInvariant (r : BlockRule.{u}) : Prop :=
  ∀ {A B : Type u} [LinearOrder A] [LinearOrder B] (k : Nat) (xs : List (Seg A))
    (f : OrderEmb A B) (past : List Nat) (i j : Nat),
    r.rank k (xs.map (Seg.mapEmb f)) past i j = r.rank k xs past i j ∧
    r.confirmed k (xs.map (Seg.mapEmb f)) past i j = r.confirmed k xs past i j

/-- 接口律子句 4（镜像对偶不变）：价格与方向取对偶保持评分与已确认标志。 -/
def LawMirrorInvariant (r : BlockRule.{u}) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat),
    r.rank k (xs.map dualSeg) past i j = r.rank k xs past i j ∧
    r.confirmed k (xs.map dualSeg) past i j = r.confirmed k xs past i j

/-- 接口律子句 5（已确认前缀稳定）：前缀已确认时必合法且占优，且在任意延拓上评分不变、仍占优且仍已确认。 -/
def LawStable (r : BlockRule.{u}) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs ys : List (Seg A)) (past : List Nat) (i j : Nat),
    r.confirmed k xs past i j = true → xs <+: ys →
      (r.rank k xs past i j).isSome = true ∧
      r.preferred k xs past i j = true ∧
      r.rank k ys past i j = r.rank k xs past i j ∧
      r.preferred k ys past i j = true ∧
      r.confirmed k ys past i j = true

/-- 五项分拆子句合取推出主干总接口律 `Chan.Defs.Level.InterfaceLaws`。 -/
theorem interfaceLaws_of_clauses {r : BlockRule.{u}}
    (hc : LawContracts r) (hs : LawSeeded r)
    (ho : LawOrderInvariant r) (hm : LawMirrorInvariant r) (hst : LawStable r) :
    InterfaceLaws r := by
  intro A B _ _ k xs ys f past i j
  unfold checkStageInterfaceLaws
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · cases hr : (r.rank k xs past i j).isSome with
    | false => exact Or.inl rfl
    | true => exact Or.inr (hc k xs past i j hr)
  · cases hr : (r.rank k xs past i j).isSome with
    | false => exact Or.inl rfl
    | true =>
      obtain ⟨h1, h2⟩ := hs k xs past i j hr
      exact Or.inr ⟨h1, h2⟩
  · exact ho k xs f past i j
  · exact hm k xs past i j
  · cases hcf : r.confirmed k xs past i j with
    | false => exact Or.inl (Or.inl rfl)
    | true =>
      cases hpf : xs.isPrefixOf ys with
      | false => exact Or.inl (Or.inr rfl)
      | true =>
        have hpre : xs <+: ys := List.isPrefixOf_iff_prefix.mp hpf
        obtain ⟨a, b, c, d, e⟩ := hst k xs ys past i j hcf hpre
        exact Or.inr ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩

end Clauses

/-! ## 第二部分：基础引理（窗口、成核、前缀） -/

section Helpers

variable {P Q : Type _} [LinearOrder P] [LinearOrder Q]

theorem bar_ext {a b : Bar P} (hlo : a.lo = b.lo) (hhi : a.hi = b.hi) : a = b := by
  cases a; cases b; cases hlo; cases hhi; rfl

theorem coreHull_ext {a b : CoreHull P} (hc : a.core = b.core) (hh : a.hull = b.hull) : a = b := by
  cases a; cases b; cases hc; cases hh; rfl

theorem findSome?_congr {α β : Type _} (l : List α) (f g : α → Option β)
    (hfg : ∀ a ∈ l, f a = g a) : l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.findSome?_cons]
    rw [hfg a (by simp)]
    cases g a with
    | none => exact ih (fun x hx => hfg x (by simp [hx]))
    | some _ => rfl

theorem canSeedCenter_of_window3 {xs : List (Seg P)} {i : Nat}
    (h : (Center.window? xs i (i + 3)).isSome = true) :
    CanSeedCenter xs i = true := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
  have hwf := win_fields hz
  have hle : i + 3 ≤ xs.length := hwf.2.2
  have h0 : xs[i]? = some (xs[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have h1 : xs[i + 1]? = some (xs[i + 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have h2 : xs[i + 2]? = some (xs[i + 2]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hex : xs.extract i (i + 3) = [xs[i]'(by omega), xs[i + 1]'(by omega), xs[i + 2]'(by omega)] := by
    apply List.ext_getElem
    · simp [List.extract]; omega
    · intro n hn _
      simp [List.extract] at hn
      rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl <;>
        simp [List.extract]
  have hcov : z.cover = [xs[i]'(by omega), xs[i + 1]'(by omega), xs[i + 2]'(by omega)] :=
    hwf.1.symm.trans hex
  simp only [Center.cover, List.cons.injEq] at hcov
  obtain ⟨ha, hb, hc, _⟩ := hcov
  unfold CanSeedCenter
  rw [h0, h1, h2, ← ha, ← hb, ← hc]
  exact decide_eq_true z.seed

theorem firstSeedFrom_info {xs : List (Seg P)} {start seed : Nat}
    (h : firstSeedFrom xs start = some seed) :
    start ≤ seed ∧ (Center.window? xs seed (seed + 3)).isSome = true ∧
      ∀ m, start ≤ m → m < seed → (Center.window? xs m (m + 3)).isSome = false := by
  unfold firstSeedFrom at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hmem
  refine ⟨by omega, hpred, ?_⟩
  intro m hm1 hm2
  have hnot := List.find?_eq_some_iff_append.mp h
  obtain ⟨_, l1, l2, heq, hfalse⟩ := hnot
  have hidx : m ∈ l1 := by
    have hm_mem : m ∈ (List.range (xs.length - start)).map (start + ·) :=
      List.mem_map.mpr ⟨m - start, List.mem_range.mpr (by have := List.mem_range.mp ha; omega), by omega⟩
    rw [heq] at hm_mem
    rcases List.mem_append.mp hm_mem with h1 | h2
    · exact h1
    · rcases List.mem_cons.mp h2 with rfl | h3
      · omega
      · exfalso
        have hp : ((List.range (xs.length - start)).map (start + ·)).Pairwise (· < ·) := by
          apply List.Pairwise.map _ (fun x y hxy => by omega) List.pairwise_lt_range
        rw [heq] at hp
        have hp2 := (List.pairwise_append.mp hp).2.1
        have hgt := (List.pairwise_cons.mp hp2).1 m h3
        omega
  exact Bool.eq_false_iff.mpr (by simpa using hfalse m hidx)

theorem carrySeed?_info {p : CarryNineParams} {xs : List (Seg P)} {start seed : Nat}
    (h : carrySeed? p xs start = some seed) :
    start ≤ seed ∧ (Center.window? xs seed (seed + 3)).isSome = true := by
  unfold carrySeed? at h
  split at h
  · have hi := firstSeedFrom_info h
    exact ⟨hi.1, hi.2.1⟩
  · split at h
    · simp at h
      subst h
      exact ⟨le_refl _, by assumption⟩
    · contradiction

theorem extract_prefix {α : Type _} {xs ys : List α} (h : xs <+: ys) {i j : Nat}
    (hj : j ≤ xs.length) : ys.extract i j = xs.extract i j := by
  obtain ⟨t, rfl⟩ := h
  by_cases hi : i ≤ xs.length
  · simp only [List.extract, List.drop_append_of_le_length hi]
    rw [List.take_append_of_le_length (by simp; omega)]
  · have h1 : j - i = 0 := by omega
    simp [List.extract, h1]

theorem take_prefix {α : Type _} {xs ys : List α} (h : xs <+: ys) {t : Nat}
    (ht : t ≤ xs.length) : ys.take t = xs.take t := by
  obtain ⟨r, rfl⟩ := h
  exact List.take_append_of_le_length ht

theorem window?_prefix {xs ys : List (Seg P)} (h : xs <+: ys) {i j : Nat}
    (hj : j ≤ xs.length) : Center.window? ys i j = Center.window? xs i j := by
  have hlen : xs.length ≤ ys.length := h.length_le
  unfold Center.window?
  have h1 : ¬ (j > ys.length) := by omega
  have h2 : ¬ (j > xs.length) := by omega
  simp only [h1, h2, ↓reduceIte, extract_prefix h hj]

theorem window?_le_len {xs : List (Seg P)} {i j : Nat} {z : Center P}
    (h : Center.window? xs i j = some z) : i + 3 ≤ j ∧ j ≤ xs.length := by
  have wf := win_fields h
  exact ⟨wf.2.1, wf.2.2⟩

theorem range_add_split (i a b : Nat) (hab : a ≤ b) :
    (List.range b).map (i + ·) =
      (List.range a).map (i + ·) ++ (List.range (b - a)).map ((i + a) + ·) := by
  apply List.ext_getElem
  · simp; omega
  · intro n hn _
    simp only [List.length_map, List.length_range] at hn
    rw [List.getElem_map, List.getElem_range]
    by_cases h1 : n < a
    · rw [List.getElem_append_left (by simp; omega)]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp; omega

theorem firstSeedFrom_prefix {xs ys : List (Seg P)} (h : xs <+: ys) {i seed : Nat}
    (hs : firstSeedFrom xs i = some seed) : firstSeedFrom ys i = some seed := by
  have hi := firstSeedFrom_info hs
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
  have hbound := window?_le_len hz
  have hlen : xs.length ≤ ys.length := h.length_le
  unfold firstSeedFrom
  apply List.find?_eq_some_iff_append.mpr
  refine ⟨?_, ?_⟩
  · rw [window?_prefix h hbound.2, hz]; rfl
  · let l1 := (List.range (seed - i)).map (i + ·)
    let l2 := (List.range (ys.length - seed - 1)).map ((seed + 1) + ·)
    refine ⟨l1, l2, ?_, ?_⟩
    · have h1 := range_add_split i (seed - i) (ys.length - i) (by omega)
      have hsub : ys.length - i - (seed - i) = (ys.length - seed - 1) + 1 := by omega
      have hia : i + (seed - i) = seed := by omega
      rw [h1, hsub, hia, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [l1, l2, Nat.add_zero]
      congr 2
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_apply]
      omega
    · intro m hm
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
      have ha' := List.mem_range.mp ha
      have hmb : (i + a) + 3 ≤ xs.length := by omega
      rw [window?_prefix h hmb]
      simp [hi.2.2 (i + a) (by omega) (by omega)]

theorem carrySeed?_prefix {p : CarryNineParams} {xs ys : List (Seg P)} (h : xs <+: ys)
    {start seed : Nat} (hs : carrySeed? p xs start = some seed) :
    carrySeed? p ys start = some seed := by
  unfold carrySeed? at hs ⊢
  cases hlead : p.searchLead with
  | true =>
    simp only [hlead, ↓reduceIte] at hs ⊢
    exact firstSeedFrom_prefix h hs
  | false =>
    simp only [hlead, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    split at hs
    · rename_i hw
      simp at hs; subst hs
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
      have hbound := window?_le_len hz
      rw [window?_prefix h hbound.2, hz]
      rfl
    · contradiction

theorem coarsen_prefix {xs ys : List (Seg P)} (h : xs <+: ys) {i j : Nat}
    (hj : j ≤ xs.length) (dir : CoarseDirPolicy) :
    BlockRule.coarsen ys i j dir = BlockRule.coarsen xs i j dir := by
  have hlen := h.length_le
  unfold BlockRule.coarsen
  by_cases hij : i < j
  · simp [hij, hj, show j ≤ ys.length by omega, extract_prefix h hj]
  · simp [hij]

private theorem seg_ext {A : Type _} [LinearOrder A] {s1 s2 : Seg A}
    (hd : s1.dir = s2.dir) (hr : s1.range = s2.range) (hsp : s1.source = s2.source)
    (hen : s1.entry = s2.entry) (hex : s1.exit = s2.exit) : s1 = s2 := by
  cases s1; cases s2; simp only at hd hr hsp hen hex
  subst hd; subst hr; subst hsp; subst hen; subst hex; rfl

private theorem getLast_map_cons {α β : Type _} (g : α → β) (a : α) (tl : List α) :
    (g a :: tl.map g).getLast (List.cons_ne_nil _ _) = g ((a :: tl).getLast (List.cons_ne_nil _ _)) := by
  induction tl generalizing a with
  | nil => rfl
  | cons b bs ih => simpa using ih b

theorem nineAt_prefix {xs ys : List (Seg P)} (h : xs <+: ys) {seed : Nat}
    (hb : seed + 9 ≤ xs.length) : nineAt ys seed = nineAt xs seed := by
  unfold nineAt
  dsimp only
  rw [window?_prefix h hb,
      coarsen_prefix h (by omega) .dualTrack,
      coarsen_prefix h (by omega) .dualTrack,
      coarsen_prefix h hb .dualTrack]

theorem earlyTimingPullback_prefix {xs ys : List (Seg P)} (h : xs <+: ys) {seed j : Nat}
    (hj : j ≤ xs.length) : earlyTimingPullback ys seed j = earlyTimingPullback xs seed j := by
  unfold earlyTimingPullback
  dsimp only
  rw [take_prefix h hj]

end Helpers

/-! ## 第三部分：OrderEmb 保序不变性 -/

section OrderEmbInv

variable {A B : Type _} [LinearOrder A] [LinearOrder B] (f : OrderEmb A B)

theorem emb_lt_iff (a b : A) : f.apply a < f.apply b ↔ a < b := by
  simp only [lt_iff_le_not_ge, f.le_iff]

theorem emb_max (a b : A) : f.apply (max a b) = max (f.apply a) (f.apply b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right ((f.le_iff _ _).2 h)]
  · rw [max_eq_left h, max_eq_left ((f.le_iff _ _).2 h)]

theorem emb_min (a b : A) : f.apply (min a b) = min (f.apply a) (f.apply b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left ((f.le_iff _ _).2 h)]
  · rw [min_eq_right h, min_eq_right ((f.le_iff _ _).2 h)]

theorem mapBarEmb_overlaps (a b : Bar A) :
    overlaps (mapBarEmb f a) (mapBarEmb f b) ↔ overlaps a b := by
  simp only [overlaps, mapBarEmb, ← emb_max, ← emb_min, f.le_iff]

theorem mapBarEmb_hullInterval (a : Bar A) (bs : List (Bar A)) :
    hullInterval (mapBarEmb f a) (bs.map (mapBarEmb f)) = mapBarEmb f (hullInterval a bs) := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [hullInterval, List.map_cons, List.foldl_cons] at ih ⊢
    let nextA : Bar A := ⟨min a.lo b.lo, max a.hi b.hi,
      le_trans (min_le_left _ _) (le_trans a.ordered (le_max_left _ _))⟩
    have hstep : (⟨min (mapBarEmb f a).lo (mapBarEmb f b).lo,
                   max (mapBarEmb f a).hi (mapBarEmb f b).hi,
                   le_trans (min_le_left _ _) (le_trans (mapBarEmb f a).ordered (le_max_left _ _))⟩ : Bar B) =
                 mapBarEmb f nextA :=
      bar_ext (by simp [mapBarEmb, nextA, emb_min]) (by simp [mapBarEmb, nextA, emb_max])
    rw [hstep]
    exact ih nextA

theorem mapBarEmb_overlapsList (a : Bar A) (bs : List (Bar A)) :
    overlapsList (mapBarEmb f a) (bs.map (mapBarEmb f)) ↔ overlapsList a bs := by
  have h1 : ∀ (x : A) (l : List (Bar A)),
      (l.map (mapBarEmb f)).foldl (fun acc b => max acc b.lo) (f.apply x) =
      f.apply (l.foldl (fun acc b => max acc b.lo) x) := by
    intro x l
    induction l generalizing x with
    | nil => rfl
    | cons b bs ih => simp only [List.map_cons, List.foldl_cons, mapBarEmb, ← emb_max, ih]
  have h2 : ∀ (x : A) (l : List (Bar A)),
      (l.map (mapBarEmb f)).foldl (fun acc b => min acc b.hi) (f.apply x) =
      f.apply (l.foldl (fun acc b => min acc b.hi) x) := by
    intro x l
    induction l generalizing x with
    | nil => rfl
    | cons b bs ih => simp only [List.map_cons, List.foldl_cons, mapBarEmb, ← emb_min, ih]
  simp only [overlapsList, mapBarEmb, h1, h2, f.le_iff]

theorem mapSeg_seedBounds (a b c : Seg A) :
    seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f) =
      (f.apply (seedBounds a b c).1, f.apply (seedBounds a b c).2) := by
  simp [seedBounds, Seg.mapEmb, mapBarEmb, emb_max, emb_min]

def centerMapEmb (z : Center A) : Center B where
  start := z.start
  a := z.a.mapEmb f
  b := z.b.mapEmb f
  c := z.c.mapEmb f
  more := z.more.map (Seg.mapEmb f)
  seed := by
    rw [mapSeg_seedBounds]
    exact (f.le_iff _ _).2 z.seed
  extension := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    have hcore : (⟨(seedBounds (z.a.mapEmb f) (z.b.mapEmb f) (z.c.mapEmb f)).1,
                   (seedBounds (z.a.mapEmb f) (z.b.mapEmb f) (z.c.mapEmb f)).2,
                   (by rw [mapSeg_seedBounds]; exact (f.le_iff _ _).2 z.seed)⟩ : Bar B) =
                 mapBarEmb f z.core :=
      bar_ext (by simp [mapBarEmb, Center.core, mapSeg_seedBounds])
              (by simp [mapBarEmb, Center.core, mapSeg_seedBounds])
    rw [hcore]
    exact (mapBarEmb_overlaps f z.core t.range).2 (z.extension t ht)

theorem centerMapEmb_start (z : Center A) : (centerMapEmb f z).start = z.start := rfl

theorem centerMapEmb_core (z : Center A) :
    (centerMapEmb f z).core = mapBarEmb f z.core :=
  bar_ext (by simp [centerMapEmb, Center.core, mapBarEmb, mapSeg_seedBounds])
          (by simp [centerMapEmb, Center.core, mapBarEmb, mapSeg_seedBounds])

theorem centerMapEmb_cover (z : Center A) :
    (centerMapEmb f z).cover = z.cover.map (Seg.mapEmb f) := rfl

theorem centerMapEmb_stop (z : Center A) :
    (centerMapEmb f z).stop = z.stop := by
  unfold Center.stop
  rw [centerMapEmb_start, centerMapEmb_cover, List.length_map]

theorem drop_map {α β : Type _} (g : α → β) (xs : List α) (n : Nat) :
    (xs.map g).drop n = (xs.drop n).map g := (List.map_drop (f := g) (l := xs) (i := n)).symm

theorem take_map {α β : Type _} (g : α → β) (xs : List α) (n : Nat) :
    (xs.map g).take n = (xs.take n).map g := (List.map_take (f := g) (l := xs) (i := n)).symm

theorem extract_map {α β : Type _} (g : α → β) (xs : List α) (i j : Nat) :
    (xs.map g).extract i j = (xs.extract i j).map g := by
  simp only [List.extract, drop_map, take_map]

theorem window?_mapEmb (xs : List (Seg A)) (i j : Nat) :
    Center.window? (xs.map (Seg.mapEmb f)) i j =
      (Center.window? xs i j).map (centerMapEmb f) := by
  unfold Center.window?
  simp only [List.length_map, extract_map]
  split
  · rfl
  · cases hex : xs.extract i j with
    | nil => rfl
    | cons a l1 =>
      cases l1 with
      | nil => rfl
      | cons b l2 =>
        cases l2 with
        | nil => rfl
        | cons c tail =>
          simp only [List.map_cons]
          have hseed : ((seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).1 ≤
              (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).2) ↔
              ((seedBounds a b c).1 ≤ (seedBounds a b c).2) := by
            rw [mapSeg_seedBounds]; exact f.le_iff _ _
          by_cases hk : (seedBounds a b c).1 ≤ (seedBounds a b c).2
          · have hk' : (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).1 ≤
                (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).2 := hseed.2 hk
            simp only [hk, hk', ↓reduceDIte]
            have hbar : (⟨(seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).1,
                          (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).2, hk'⟩ : Bar B) =
                mapBarEmb f ⟨(seedBounds a b c).1, (seedBounds a b c).2, hk⟩ :=
              bar_ext (by simp [mapBarEmb, mapSeg_seedBounds]) (by simp [mapBarEmb, mapSeg_seedBounds])
            have hext : (∀ s ∈ tail.map (Seg.mapEmb f),
                overlaps ⟨(seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).1,
                          (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).2, hk'⟩ s.range) ↔
                (∀ s ∈ tail, overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hk⟩ s.range) := by
              constructor
              · intro h s hs
                have h' := h (s.mapEmb f) (List.mem_map_of_mem hs)
                rw [hbar] at h'
                exact (mapBarEmb_overlaps f _ _).1 h'
              · intro h s hs
                obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
                rw [hbar]
                exact (mapBarEmb_overlaps f _ _).2 (h t ht)
            by_cases he : ∀ s ∈ tail, overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hk⟩ s.range
            · have he' := hext.2 he
              rw [dite_eq_left he, dite_eq_left he']
              rfl
            · have he' : ¬ (∀ s ∈ tail.map (Seg.mapEmb f),
                  overlaps ⟨(seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).1,
                            (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).2, hk'⟩ s.range) :=
                fun h => he (hext.1 h)
              rw [dite_eq_right he, dite_eq_right he']
              rfl
          · have hk' : ¬ ((seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).1 ≤
                (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).2) := fun h => hk (hseed.1 h)
            rw [dite_eq_right hk, dite_eq_right hk']
            rfl

theorem extRun_mapEmb (xs : List (Seg A)) (start : Nat) :
    extRun (xs.map (Seg.mapEmb f)) start = extRun xs start := by
  unfold extRun
  rw [drop_map]
  cases hdrop : xs.drop start with
  | nil => rfl
  | cons a l1 =>
    cases l1 with
    | nil => rfl
    | cons b l2 =>
      cases l2 with
      | nil => rfl
      | cons c tail =>
        simp only [List.map_cons]
        have hseed : ((seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).1 ≤
            (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).2) ↔
            ((seedBounds a b c).1 ≤ (seedBounds a b c).2) := by
          rw [mapSeg_seedBounds]; exact f.le_iff _ _
        by_cases h : (seedBounds a b c).1 ≤ (seedBounds a b c).2
        · have h' := hseed.2 h
          simp only [h, h', ↓reduceDIte]
          congr 1
          have hbar : (⟨(seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).1,
                        (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).2, h'⟩ : Bar B) =
              mapBarEmb f ⟨(seedBounds a b c).1, (seedBounds a b c).2, h⟩ :=
            bar_ext (by simp [mapBarEmb, mapSeg_seedBounds]) (by simp [mapBarEmb, mapSeg_seedBounds])
          have htw : ∀ (l : List (Seg A)),
              ((l.map (Seg.mapEmb f)).takeWhile (fun s =>
                decide (overlaps ⟨(seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).1,
                                  (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).2, h'⟩ s.range))).length =
              (l.takeWhile (fun s =>
                decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, h⟩ s.range))).length := by
            intro l
            induction l with
            | nil => rfl
            | cons s ss ih =>
              have heq : decide (overlaps ⟨(seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).1,
                                           (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).2, h'⟩
                                           (s.mapEmb f).range) =
                  decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, h⟩ s.range) := by
                rw [hbar]
                exact decide_eq_decide.mpr (mapBarEmb_overlaps f _ _)
              simp only [List.map_cons, List.takeWhile_cons, heq]
              split
              · simp only [List.length_cons, ih]
              · rfl
          exact htw tail
        · have h' : ¬ ((seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).1 ≤
              (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).2) := fun x => h (hseed.1 x)
          rw [dite_eq_right h, dite_eq_right h']

theorem blockExtWithin_mapEmb (bound : Nat) (xs : List (Seg A)) :
    blockExtWithin bound (xs.map (Seg.mapEmb f)) = blockExtWithin bound xs := by
  unfold blockExtWithin
  simp [extRun_mapEmb]

theorem firstSeedFrom_mapEmb (xs : List (Seg A)) (start : Nat) :
    firstSeedFrom (xs.map (Seg.mapEmb f)) start = firstSeedFrom xs start := by
  unfold firstSeedFrom
  simp only [List.length_map, window?_mapEmb, Option.isSome_map]

theorem coarsen_mapEmb (xs : List (Seg A)) (i j : Nat) (dir : CoarseDirPolicy) :
    BlockRule.coarsen (xs.map (Seg.mapEmb f)) i j dir =
      (BlockRule.coarsen xs i j dir).map (Seg.mapEmb f) := by
  unfold BlockRule.coarsen
  simp only [List.length_map, extract_map]
  split
  · cases xs.extract i j with
    | nil => rfl
    | cons a tail =>
      simp only [List.map_cons, Option.map_some, List.map_map]
      have hmap : (Seg.range ∘ Seg.mapEmb f) = (mapBarEmb f ∘ Seg.range) := rfl
      have hfold : ∀ (sp : Span) (l : List (Seg A)),
          (l.map (Seg.mapEmb f)).foldl (fun source s => source.join s.source) sp =
          l.foldl (fun source s => source.join s.source) sp := by
        intro sp l
        induction l generalizing sp with
        | nil => rfl
        | cons s ss ih => simp [Seg.mapEmb, ih]
      simp only [hmap, ← List.map_map, hfold]
      cases dir
      simp only [Option.some.injEq]
      have hlast := getLast_map_cons (Seg.mapEmb f) a tail
      apply seg_ext
      · dsimp only
        rw [hlast]
        simp only [CoarseDirPolicy.dirOf, Seg.mapEmb, emb_lt_iff]
      · simp only [Seg.mapEmb]; exact mapBarEmb_hullInterval f a.range (tail.map Seg.range)
      · simp only [Seg.mapEmb]
      · rfl
      · dsimp only
        rw [hlast]
        rfl
  · rfl

theorem nineAt_mapEmb (xs : List (Seg A)) (i : Nat) :
    nineAt (xs.map (Seg.mapEmb f)) i = nineAt xs i := by
  unfold nineAt
  simp only [window?_mapEmb, Option.isSome_map, coarsen_mapEmb]
  cases BlockRule.coarsen xs i (i + 3) .dualTrack <;>
  cases BlockRule.coarsen xs (i + 3) (i + 6) .dualTrack <;>
  cases BlockRule.coarsen xs (i + 6) (i + 9) .dualTrack <;> try rfl
  rename_i a b c
  simp only [Option.map_some, Seg.mapEmb]
  congr 1
  exact decide_eq_decide.mpr (mapBarEmb_overlapsList f a.range [b.range, c.range])

theorem zSegs_mapEmb (z : Center A) :
    (centerMapEmb f z).zSegs = z.zSegs.map (Seg.mapEmb f) := by
  unfold Center.zSegs
  rw [centerMapEmb_cover, List.filter_map]
  rfl

def coreHullMapEmb (h : CoreHull A) : CoreHull B :=
  ⟨mapBarEmb f h.core, mapBarEmb f h.hull,
    ⟨(f.le_iff _ _).2 h.inside.1, (f.le_iff _ _).2 h.inside.2⟩⟩

theorem zZone_mapEmb (z : Center A) :
    (centerMapEmb f z).zZone = coreHullMapEmb f z.zZone := by
  let stepA : CoreHull A → Seg A → CoreHull A := fun x s =>
    ⟨x.core,
      ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
        le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
      le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩
  let stepB : CoreHull B → Seg B → CoreHull B := fun x s =>
    ⟨x.core,
      ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
        le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
      le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩
  have hstep : ∀ (acc : CoreHull A) (s : Seg A),
      stepB (coreHullMapEmb f acc) (s.mapEmb f) = coreHullMapEmb f (stepA acc s) := by
    intro acc s
    apply coreHull_ext (by rfl)
    exact bar_ext (by simp [stepA, stepB, coreHullMapEmb, mapBarEmb, Seg.mapEmb, emb_min])
                  (by simp [stepA, stepB, coreHullMapEmb, mapBarEmb, Seg.mapEmb, emb_max])
  have hfold : ∀ (acc : CoreHull A) (l : List (Seg A)),
      (l.map (Seg.mapEmb f)).foldl stepB (coreHullMapEmb f acc) =
      coreHullMapEmb f (l.foldl stepA acc) := by
    intro acc l
    induction l generalizing acc with
    | nil => rfl
    | cons s ss ih => simp only [List.map_cons, List.foldl_cons, hstep, ih]
  unfold Center.zZone
  rw [zSegs_mapEmb]
  have h0 : (⟨(centerMapEmb f z).core, (centerMapEmb f z).core, le_refl _, le_refl _⟩ : CoreHull B) =
      coreHullMapEmb f ⟨z.core, z.core, le_refl _, le_refl _⟩ :=
    coreHull_ext (centerMapEmb_core f z) (centerMapEmb_core f z)
  rw [h0]
  exact hfold ⟨z.core, z.core, le_refl _, le_refl _⟩ z.zSegs

theorem relPos_mapEmb (z1 z2 : Center A) :
    relPos (centerMapEmb f z1).zZone (centerMapEmb f z2).zZone = relPos z1.zZone z2.zZone := by
  rw [zZone_mapEmb, zZone_mapEmb]
  unfold relPos
  simp only [coreHullMapEmb, gapUp, gapDown, mapBarEmb, emb_lt_iff]

theorem expandsWith_mapEmb (z1 z2 : Center A) :
    expandsWith (centerMapEmb f z1) (centerMapEmb f z2) = expandsWith z1 z2 := by
  unfold expandsWith
  rw [relPos_mapEmb]

theorem hasExpansionAfter_mapEmb (xs : List (Seg A)) (z : Center A) (k : Nat) :
    hasExpansionAfter (xs.map (Seg.mapEmb f)) (centerMapEmb f z) k =
      hasExpansionAfter xs z k := by
  unfold hasExpansionAfter
  rw [firstSeedFrom_mapEmb]
  cases firstSeedFrom xs (k + 1) with
  | none => rfl
  | some n =>
    simp only [extRun_mapEmb, window?_mapEmb]
    congr 1; funext extra
    cases Center.window? xs n (n + 3 + extra) with
    | none => rfl
    | some next => simp [expandsWith_mapEmb]

theorem seg_mapEmb_inj : Function.Injective (Seg.mapEmb f) := by
  intro s1 s2 hs
  have finj : ∀ x y : A, f.apply x = f.apply y → x = y := fun x y h =>
    le_antisymm ((f.le_iff _ _).1 (le_of_eq h)) ((f.le_iff _ _).1 (le_of_eq h.symm))
  have hd : s1.dir = s2.dir := congrArg (fun s : Seg B => s.dir) hs
  have hlo : s1.range.lo = s2.range.lo := finj _ _ (congrArg (fun s => s.range.lo) hs)
  have hhi : s1.range.hi = s2.range.hi := finj _ _ (congrArg (fun s => s.range.hi) hs)
  have hsp : s1.source = s2.source := congrArg (fun s : Seg B => s.source) hs
  have hen : s1.entry = s2.entry := finj _ _ (congrArg Seg.entry hs)
  have hex : s1.exit = s2.exit := finj _ _ (congrArg Seg.exit hs)
  exact seg_ext hd (bar_ext hlo hhi) hsp hen hex

theorem thirdShapeAt_mapEmb (z : Center A) (d : Dir) (xs : List (Seg A)) (k : Nat) :
    (centerMapEmb f z).thirdShapeAt d (xs.map (Seg.mapEmb f)) k = z.thirdShapeAt d xs k := by
  unfold Center.thirdShapeAt
  rw [centerMapEmb_start, centerMapEmb_stop, centerMapEmb_cover, extract_map]
  have hcov : decide ((xs.extract z.start z.stop).map (Seg.mapEmb f) = z.cover.map (Seg.mapEmb f)) =
      decide (xs.extract z.start z.stop = z.cover) :=
    decide_eq_decide.mpr ⟨fun h => List.map_injective_iff.mpr (seg_mapEmb_inj f) h, fun h => by rw [h]⟩
  rw [hcov]
  simp only [List.getElem?_map]
  cases xs[k]? with
  | none => simp
  | some leave =>
    cases xs[k + 1]? with
    | none => simp
    | some back =>
      cases d <;>
        simp only [Option.map_some, Center.thirdBuyEvent, Center.thirdSellEvent,
          Center.leavesUp, Center.leavesDown, strictAbove, strictBelow,
          centerMapEmb_core, Seg.mapEmb, mapBarEmb, emb_lt_iff]

theorem firstShapeIndex?_mapEmb (z : Center A) (d : Dir) (xs : List (Seg A)) :
    (centerMapEmb f z).firstShapeIndex? d (xs.map (Seg.mapEmb f)) = z.firstShapeIndex? d xs := by
  unfold Center.firstShapeIndex?
  rw [centerMapEmb_stop]
  congr 1; funext k
  exact thirdShapeAt_mapEmb f z d xs k

theorem thirdAt_mapEmb (z : Center A) (d : Dir) (xs : List (Seg A)) (k : Nat) :
    (centerMapEmb f z).thirdAt d (xs.map (Seg.mapEmb f)) k = z.thirdAt d xs k := by
  unfold Center.thirdAt
  rw [centerMapEmb_start, firstShapeIndex?_mapEmb]

theorem departureIndex?_mapEmb (z : Center A) (d : Dir) (xs : List (Seg A)) :
    (centerMapEmb f z).departureIndex? d (xs.map (Seg.mapEmb f)) = z.departureIndex? d xs := by
  unfold Center.departureIndex?
  rw [centerMapEmb_stop]
  congr 1; funext k
  exact thirdAt_mapEmb f z d xs k

theorem firstBreakOrExpand?_mapEmb (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    firstBreakOrExpand? (xs.map (Seg.mapEmb f)) seed req = firstBreakOrExpand? xs seed req := by
  unfold firstBreakOrExpand?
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
              (simp only [Center.leavesUp, Center.leavesDown, strictAbove, strictBelow,
                centerMapEmb_core, mapBarEmb, emb_lt_iff]; rfl)

theorem firstOnlineBreakOrExpand?_mapEmb (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    firstOnlineBreakOrExpand? (xs.map (Seg.mapEmb f)) seed req =
      firstOnlineBreakOrExpand? xs seed req := by
  unfold firstOnlineBreakOrExpand?
  rw [List.length_map]
  congr 1; funext t
  rw [take_map, firstBreakOrExpand?_mapEmb]

theorem earlyTimingPullback_mapEmb (xs : List (Seg A)) (seed j : Nat) :
    earlyTimingPullback (xs.map (Seg.mapEmb f)) seed j = earlyTimingPullback xs seed j := by
  unfold earlyTimingPullback
  dsimp only
  rw [take_map]
  congr 1; funext extra
  rw [window?_mapEmb]
  cases Center.window? (xs.take j) seed (seed + 3 + extra) with
  | none => rfl
  | some z =>
    simp only [Option.map_some, departureIndex?_mapEmb, firstSeedFrom_mapEmb]
    cases (z.departureIndex? .up (xs.take j) <|> z.departureIndex? .down (xs.take j)).bind
      (fun k => firstSeedFrom (xs.take j) (k + 1)) with
    | none => rfl
    | some n =>
      simp only [Option.any_some, window?_mapEmb]
      cases Center.window? (xs.take j) n j with
      | none => rfl
      | some next =>
        simp only [Option.map_some, Option.any_some, centerMapEmb_cover, List.length_map,
          expandsWith_mapEmb]

theorem carrySeed?_mapEmb (p : CarryNineParams) (xs : List (Seg A)) (start : Nat) :
    carrySeed? p (xs.map (Seg.mapEmb f)) start = carrySeed? p xs start := by
  unfold carrySeed?
  simp only [firstSeedFrom_mapEmb, window?_mapEmb, Option.isSome_map]

theorem nineEnd?_mapEmb (p : CarryNineParams) (xs : List (Seg A)) (seed : Nat) :
    nineEnd? p (xs.map (Seg.mapEmb f)) seed = nineEnd? p xs seed := by
  unfold nineEnd?
  rw [nineAt_mapEmb]

theorem carryClass_mapEmb (p : CarryNineParams) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    carryClass p (xs.map (Seg.mapEmb f)) past i j = carryClass p xs past i j := by
  unfold carryClass
  simp only [carrySeed?_mapEmb, Option.bind_eq_bind, List.length_map]
  cases carrySeed? p xs (carryStart p i) with
  | none => rfl
  | some seed =>
    simp only [Option.bind_some, window?_mapEmb, Option.isSome_map, nineEnd?_mapEmb,
      earlyTimingPullback_mapEmb, extract_map, blockExtWithin_mapEmb]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · cases p.timing with
            | seeded => rfl
            | coreBroken =>
              simp only [List.getElem?_map]
              cases Center.window? xs seed j with
              | none => rfl
              | some z =>
                cases xs[j]? with
                | none => rfl
                | some leave =>
                  simp only [Option.map_some, Center.extendsWith, centerMapEmb_core, Seg.mapEmb]
                  have he : decide (¬ overlaps (mapBarEmb f z.core) (mapBarEmb f leave.range)) =
                      decide (¬ overlaps z.core leave.range) :=
                    decide_eq_decide.mpr (not_congr (mapBarEmb_overlaps f z.core leave.range))
                  rw [he]

theorem atCarryCap_mapEmb (p : CarryNineParams) (xs : List (Seg A)) (i j : Nat) :
    atCarryCap p (xs.map (Seg.mapEmb f)) i j = atCarryCap p xs i j := by
  unfold atCarryCap
  simp only [carrySeed?_mapEmb, window?_mapEmb, Option.isSome_map]

theorem carryScore_mapEmb (p : CarryNineParams) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    carryScore p (xs.map (Seg.mapEmb f)) past i j = carryScore p xs past i j := by
  unfold carryScore
  simp only [carryClass_mapEmb]

theorem completesUncapped_mapEmb (xs : List (Seg A)) (i j : Nat) :
    completesUncapped (xs.map (Seg.mapEmb f)) i j = completesUncapped xs i j := by
  unfold completesUncapped
  simp only [firstSeedFrom_mapEmb, firstOnlineBreakOrExpand?_mapEmb]

end OrderEmbInv

/-! ## 第四部分：OrderDual 镜像不变性 -/

section DualInv

variable {A : Type _} [LinearOrder A]

theorem dualBar_overlaps (a b : Bar A) :
    overlaps (dualBar a) (dualBar b) ↔ overlaps a b := by
  simp only [overlaps, dualBar, ← toDual_min, ← toDual_max, OrderDual.toDual_le_toDual]

theorem dual_min_eq (a b : A) :
    min (OrderDual.toDual a) (OrderDual.toDual b) = OrderDual.toDual (max a b) :=
  (toDual_max a b).symm

theorem dual_max_eq (a b : A) :
    max (OrderDual.toDual a) (OrderDual.toDual b) = OrderDual.toDual (min a b) :=
  (toDual_min a b).symm

theorem dualBar_hullInterval (a : Bar A) (bs : List (Bar A)) :
    hullInterval (dualBar a) (bs.map dualBar) = dualBar (hullInterval a bs) := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [hullInterval, List.map_cons, List.foldl_cons] at ih ⊢
    let nextA : Bar A := ⟨min a.lo b.lo, max a.hi b.hi,
      le_trans (min_le_left _ _) (le_trans a.ordered (le_max_left _ _))⟩
    have hstep : (⟨min (dualBar a).lo (dualBar b).lo,
                   max (dualBar a).hi (dualBar b).hi,
                   le_trans (min_le_left _ _) (le_trans (dualBar a).ordered (le_max_left _ _))⟩ : Bar (OrderDual A)) =
                 dualBar nextA :=
      bar_ext (by simp only [dualBar, nextA, dual_min_eq]) (by simp only [dualBar, nextA, dual_max_eq])
    rw [hstep]
    exact ih nextA

theorem dualBar_overlapsList (a : Bar A) (bs : List (Bar A)) :
    overlapsList (dualBar a) (bs.map dualBar) ↔ overlapsList a bs := by
  have h1 : ∀ (x : A) (l : List (Bar A)),
      (l.map dualBar).foldl (fun acc b => max acc b.lo) (OrderDual.toDual x) =
      OrderDual.toDual (l.foldl (fun acc b => min acc b.hi) x) := by
    intro x l
    induction l generalizing x with
    | nil => rfl
    | cons b bs ih => simp only [List.map_cons, List.foldl_cons, dualBar, dual_max_eq, ih]
  have h2 : ∀ (x : A) (l : List (Bar A)),
      (l.map dualBar).foldl (fun acc b => min acc b.hi) (OrderDual.toDual x) =
      OrderDual.toDual (l.foldl (fun acc b => max acc b.lo) x) := by
    intro x l
    induction l generalizing x with
    | nil => rfl
    | cons b bs ih => simp only [List.map_cons, List.foldl_cons, dualBar, dual_min_eq, ih]
  simp only [overlapsList, dualBar, h1, h2, OrderDual.toDual_le_toDual]

theorem dualSeg_seedBounds (a b c : Seg A) :
    seedBounds (dualSeg a) (dualSeg b) (dualSeg c) =
      (OrderDual.toDual (seedBounds a b c).2, OrderDual.toDual (seedBounds a b c).1) := by
  simp only [seedBounds, dualSeg, dualBar, dual_max_eq, dual_min_eq]

theorem dual_start (z : Center A) : z.dual.start = z.start := rfl

theorem dual_core (z : Center A) : z.dual.core = dualBar z.core :=
  bar_ext (by simp [Center.dual, Center.core, dualBar, dualSeg_seedBounds])
          (by simp [Center.dual, Center.core, dualBar, dualSeg_seedBounds])

theorem dual_cover (z : Center A) : z.dual.cover = z.cover.map dualSeg := rfl

theorem dual_stop (z : Center A) : z.dual.stop = z.stop := by
  unfold Center.stop
  rw [dual_start, dual_cover, List.length_map]

theorem window?_dual (xs : List (Seg A)) (i j : Nat) :
    Center.window? (xs.map dualSeg) i j = (Center.window? xs i j).map Center.dual := by
  unfold Center.window?
  simp only [List.length_map, extract_map]
  split
  · rfl
  · cases hex : xs.extract i j with
    | nil => rfl
    | cons a l1 =>
      cases l1 with
      | nil => rfl
      | cons b l2 =>
        cases l2 with
        | nil => rfl
        | cons c tail =>
          simp only [List.map_cons]
          have hseed : ((seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).1 ≤
              (seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).2) ↔
              ((seedBounds a b c).1 ≤ (seedBounds a b c).2) := by
            rw [dualSeg_seedBounds]; exact OrderDual.toDual_le_toDual
          by_cases hk : (seedBounds a b c).1 ≤ (seedBounds a b c).2
          · have hk' := hseed.2 hk
            simp only [hk, hk', ↓reduceDIte]
            have hbar : (⟨(seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).1,
                          (seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).2, hk'⟩ : Bar (OrderDual A)) =
                dualBar ⟨(seedBounds a b c).1, (seedBounds a b c).2, hk⟩ :=
              bar_ext (by simp [dualBar, dualSeg_seedBounds]) (by simp [dualBar, dualSeg_seedBounds])
            have hext : (∀ s ∈ tail.map dualSeg,
                overlaps ⟨(seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).1,
                          (seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).2, hk'⟩ s.range) ↔
                (∀ s ∈ tail, overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hk⟩ s.range) := by
              constructor
              · intro h s hs
                have h' := h (dualSeg s) (List.mem_map_of_mem hs)
                rw [hbar] at h'
                exact (dualBar_overlaps _ _).1 h'
              · intro h s hs
                obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
                rw [hbar]
                exact (dualBar_overlaps _ _).2 (h t ht)
            by_cases he : ∀ s ∈ tail, overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hk⟩ s.range
            · have he' := hext.2 he
              rw [dite_eq_left he, dite_eq_left he']
              rfl
            · have he' : ¬ (∀ s ∈ tail.map dualSeg,
                  overlaps ⟨(seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).1,
                            (seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).2, hk'⟩ s.range) :=
                fun h => he (hext.1 h)
              rw [dite_eq_right he, dite_eq_right he']
              rfl
          · have hk' : ¬ ((seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).1 ≤
                (seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).2) := fun h => hk (hseed.1 h)
            rw [dite_eq_right hk, dite_eq_right hk']
            rfl

theorem extRun_dual (xs : List (Seg A)) (start : Nat) :
    extRun (xs.map dualSeg) start = extRun xs start := by
  unfold extRun
  rw [drop_map]
  cases hdrop : xs.drop start with
  | nil => rfl
  | cons a l1 =>
    cases l1 with
    | nil => rfl
    | cons b l2 =>
      cases l2 with
      | nil => rfl
      | cons c tail =>
        simp only [List.map_cons]
        have hseed : ((seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).1 ≤
            (seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).2) ↔
            ((seedBounds a b c).1 ≤ (seedBounds a b c).2) := by
          rw [dualSeg_seedBounds]; exact OrderDual.toDual_le_toDual
        by_cases h : (seedBounds a b c).1 ≤ (seedBounds a b c).2
        · have h' := hseed.2 h
          simp only [h, h', ↓reduceDIte]
          congr 1
          have hbar : (⟨(seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).1,
                        (seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).2, h'⟩ : Bar (OrderDual A)) =
              dualBar ⟨(seedBounds a b c).1, (seedBounds a b c).2, h⟩ :=
            bar_ext (by simp [dualBar, dualSeg_seedBounds]) (by simp [dualBar, dualSeg_seedBounds])
          have htw : ∀ (l : List (Seg A)),
              ((l.map dualSeg).takeWhile (fun s =>
                decide (overlaps ⟨(seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).1,
                                  (seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).2, h'⟩ s.range))).length =
              (l.takeWhile (fun s =>
                decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, h⟩ s.range))).length := by
            intro l
            induction l with
            | nil => rfl
            | cons s ss ih =>
              have heq : decide (overlaps ⟨(seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).1,
                                           (seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).2, h'⟩
                                           (dualSeg s).range) =
                  decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, h⟩ s.range) := by
                rw [hbar]
                exact decide_eq_decide.mpr (dualBar_overlaps _ _)
              simp only [List.map_cons, List.takeWhile_cons, heq]
              split
              · simp only [List.length_cons, ih]
              · rfl
          exact htw tail
        · have h' : ¬ ((seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).1 ≤
              (seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).2) := fun x => h (hseed.1 x)
          rw [dite_eq_right h, dite_eq_right h']

theorem blockExtWithin_dual (bound : Nat) (xs : List (Seg A)) :
    blockExtWithin bound (xs.map dualSeg) = blockExtWithin bound xs := by
  unfold blockExtWithin
  simp [extRun_dual]

theorem firstSeedFrom_dual (xs : List (Seg A)) (start : Nat) :
    firstSeedFrom (xs.map dualSeg) start = firstSeedFrom xs start := by
  unfold firstSeedFrom
  simp only [List.length_map, window?_dual, Option.isSome_map]

theorem coarsen_dual (xs : List (Seg A)) (i j : Nat) (dir : CoarseDirPolicy) :
    BlockRule.coarsen (xs.map dualSeg) i j dir =
      (BlockRule.coarsen xs i j dir).map dualSeg := by
  unfold BlockRule.coarsen
  simp only [List.length_map, extract_map]
  split
  · cases xs.extract i j with
    | nil => rfl
    | cons a tail =>
      simp only [List.map_cons, Option.map_some, List.map_map]
      have hmap : (Seg.range ∘ (dualSeg (P := A))) = ((dualBar (P := A)) ∘ Seg.range) := rfl
      have hfold : ∀ (sp : Span) (l : List (Seg A)),
          (l.map dualSeg).foldl (fun source s => source.join s.source) sp =
          l.foldl (fun source s => source.join s.source) sp := by
        intro sp l
        induction l generalizing sp with
        | nil => rfl
        | cons s ss ih => simp [dualSeg, ih]
      simp only [hmap, ← List.map_map, hfold]
      cases dir
      simp only [Option.some.injEq]
      have hlast := getLast_map_cons (dualSeg (P := A)) a tail
      apply seg_ext
      · dsimp only
        rw [hlast]
        simp only [CoarseDirPolicy.dirOf, dualSeg, OrderDual.toDual_lt_toDual]
        by_cases h1 : a.entry < ((a :: tail).getLast (List.cons_ne_nil a tail)).exit
        · have h2 : ¬ ((a :: tail).getLast (List.cons_ne_nil a tail)).exit < a.entry := lt_asymm h1
          simp [h1, h2, Dir.flip]
        · by_cases h2 : ((a :: tail).getLast (List.cons_ne_nil a tail)).exit < a.entry
          · simp [h1, h2, Dir.flip]
          · simp [h1, h2]
      · simp only [dualSeg]; exact dualBar_hullInterval a.range (tail.map Seg.range)
      · simp only [dualSeg]
      · rfl
      · dsimp only
        rw [hlast]
        rfl
  · rfl

theorem nineAt_dual (xs : List (Seg A)) (i : Nat) :
    nineAt (xs.map dualSeg) i = nineAt xs i := by
  unfold nineAt
  dsimp only
  simp only [window?_dual, Option.isSome_map, coarsen_dual]
  cases BlockRule.coarsen xs i (i + 3) .dualTrack <;>
  cases BlockRule.coarsen xs (i + 3) (i + 6) .dualTrack <;>
  cases BlockRule.coarsen xs (i + 6) (i + 9) .dualTrack <;> rfl

theorem dir_flip_inj (a b : Dir) : a.flip = b.flip ↔ a = b := by
  cases a <;> cases b <;> decide

theorem zSegs_dual (z : Center A) : z.dual.zSegs = z.zSegs.map dualSeg := by
  unfold Center.zSegs
  rw [dual_cover, List.filter_map]
  congr 1
  have hfn : ((fun s : Seg (OrderDual A) => decide (s.dir = z.dual.a.dir)) ∘ dualSeg) =
      (fun s : Seg A => decide (s.dir = z.a.dir)) := by
    funext s
    simp only [Function.comp_apply, Center.dual, dualSeg]
    exact decide_eq_decide.mpr (dir_flip_inj s.dir z.a.dir)
  rw [hfn]

def dualCoreHull (h : CoreHull A) : CoreHull (OrderDual A) :=
  ⟨dualBar h.core, dualBar h.hull,
    ⟨OrderDual.toDual_le_toDual.2 h.inside.2, OrderDual.toDual_le_toDual.2 h.inside.1⟩⟩

theorem zZone_dual (z : Center A) : z.dual.zZone = dualCoreHull z.zZone := by
  let stepA : CoreHull A → Seg A → CoreHull A := fun x s =>
    ⟨x.core,
      ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
        le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
      le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩
  let stepD : CoreHull (OrderDual A) → Seg (OrderDual A) → CoreHull (OrderDual A) := fun x s =>
    ⟨x.core,
      ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
        le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
      le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩
  have hstep : ∀ (acc : CoreHull A) (s : Seg A),
      stepD (dualCoreHull acc) (dualSeg s) = dualCoreHull (stepA acc s) := by
    intro acc s
    apply coreHull_ext (by rfl)
    exact bar_ext (by simp only [stepA, stepD, dualCoreHull, dualBar, dualSeg, dual_min_eq])
                  (by simp only [stepA, stepD, dualCoreHull, dualBar, dualSeg, dual_max_eq])
  have hfold : ∀ (acc : CoreHull A) (l : List (Seg A)),
      (l.map dualSeg).foldl stepD (dualCoreHull acc) =
      dualCoreHull (l.foldl stepA acc) := by
    intro acc l
    induction l generalizing acc with
    | nil => rfl
    | cons s ss ih => simp only [List.map_cons, List.foldl_cons, hstep, ih]
  unfold Center.zZone
  rw [zSegs_dual]
  have h0 : (⟨z.dual.core, z.dual.core, le_refl _, le_refl _⟩ : CoreHull (OrderDual A)) =
      dualCoreHull ⟨z.core, z.core, le_refl _, le_refl _⟩ :=
    coreHull_ext (dual_core z) (dual_core z)
  rw [h0]
  exact hfold ⟨z.core, z.core, le_refl _, le_refl _⟩ z.zSegs

theorem expandsWith_dual (z1 z2 : Center A) :
    expandsWith z1.dual z2.dual = expandsWith z1 z2 := by
  unfold expandsWith relPos
  rw [zZone_dual, zZone_dual]
  have hgu : gapUp (dualCoreHull z1.zZone).hull (dualCoreHull z2.zZone).hull ↔
      gapDown z1.zZone.hull z2.zZone.hull := by
    simp [dualCoreHull, gapUp, gapDown, dualBar]
  have hgd : gapDown (dualCoreHull z1.zZone).hull (dualCoreHull z2.zZone).hull ↔
      gapUp z1.zZone.hull z2.zZone.hull := by
    simp [dualCoreHull, gapUp, gapDown, dualBar]
  have hcu : gapUp (dualCoreHull z1.zZone).core (dualCoreHull z2.zZone).core ↔
      gapDown z1.zZone.core z2.zZone.core := by
    simp [dualCoreHull, gapUp, gapDown, dualBar]
  have hcd : gapDown (dualCoreHull z1.zZone).core (dualCoreHull z2.zZone).core ↔
      gapUp z1.zZone.core z2.zZone.core := by
    simp [dualCoreHull, gapUp, gapDown, dualBar]
  simp only [hgu, hgd, hcu, hcd]
  by_cases a : gapUp z1.zZone.hull z2.zZone.hull <;>
  by_cases b : gapDown z1.zZone.hull z2.zZone.hull <;>
  by_cases c : gapUp z1.zZone.core z2.zZone.core <;>
  by_cases d : gapDown z1.zZone.core z2.zZone.core <;>
  simp [a, b, c, d]

theorem hasExpansionAfter_dual (xs : List (Seg A)) (z : Center A) (k : Nat) :
    hasExpansionAfter (xs.map dualSeg) z.dual k = hasExpansionAfter xs z k := by
  unfold hasExpansionAfter
  rw [firstSeedFrom_dual]
  cases firstSeedFrom xs (k + 1) with
  | none => rfl
  | some n =>
    simp only [extRun_dual, window?_dual]
    congr 1; funext extra
    cases Center.window? xs n (n + 3 + extra) with
    | none => rfl
    | some next => simp [expandsWith_dual]

theorem dualSeg_inj : Function.Injective (dualSeg (P := A)) := by
  intro s1 s2 hs
  have hd : s1.dir = s2.dir := (dir_flip_inj s1.dir s2.dir).1 (congrArg Seg.dir hs)
  have hlo : s1.range.lo = s2.range.lo := by
    have := congrArg (fun s => OrderDual.ofDual s.range.hi) hs
    simpa [dualSeg, dualBar] using this
  have hhi : s1.range.hi = s2.range.hi := by
    have := congrArg (fun s => OrderDual.ofDual s.range.lo) hs
    simpa [dualSeg, dualBar] using this
  have hsp : s1.source = s2.source := congrArg (fun s : Seg (OrderDual A) => s.source) hs
  have hen : s1.entry = s2.entry := by
    have := congrArg (fun s => OrderDual.ofDual s.entry) hs
    simpa [dualSeg] using this
  have hex : s1.exit = s2.exit := by
    have := congrArg (fun s => OrderDual.ofDual s.exit) hs
    simpa [dualSeg] using this
  exact seg_ext hd (bar_ext hlo hhi) hsp hen hex

theorem thirdShapeAt_dual (z : Center A) (d : Dir) (xs : List (Seg A)) (k : Nat) :
    z.dual.thirdShapeAt d (xs.map dualSeg) k = z.thirdShapeAt d.flip xs k := by
  unfold Center.thirdShapeAt
  rw [dual_start, dual_stop, dual_cover, extract_map]
  have hcov : decide ((xs.extract z.start z.stop).map dualSeg = z.cover.map dualSeg) =
      decide (xs.extract z.start z.stop = z.cover) :=
    decide_eq_decide.mpr ⟨fun h => List.map_injective_iff.mpr dualSeg_inj h, fun h => by rw [h]⟩
  rw [hcov]
  simp only [List.getElem?_map]
  cases xs[k]? with
  | none => simp
  | some leave =>
    cases xs[k + 1]? with
    | none => simp
    | some back =>
      cases d <;> cases hbd : back.dir <;>
        simp [Dir.flip, Center.thirdBuyEvent, Center.thirdSellEvent,
          Center.leavesUp, Center.leavesDown, strictAbove, strictBelow,
          dual_core, dualSeg, dualBar, hbd]

theorem firstShapeIndex?_dual (z : Center A) (d : Dir) (xs : List (Seg A)) :
    z.dual.firstShapeIndex? d (xs.map dualSeg) = z.firstShapeIndex? d.flip xs := by
  unfold Center.firstShapeIndex?
  rw [dual_stop]
  congr 1; funext k
  exact thirdShapeAt_dual z d xs k

theorem thirdAt_dual (z : Center A) (d : Dir) (xs : List (Seg A)) (k : Nat) :
    z.dual.thirdAt d (xs.map dualSeg) k = z.thirdAt d.flip xs k := by
  unfold Center.thirdAt
  rw [dual_start, firstShapeIndex?_dual]

theorem departureIndex?_dual (z : Center A) (d : Dir) (xs : List (Seg A)) :
    z.dual.departureIndex? d (xs.map dualSeg) = z.departureIndex? d.flip xs := by
  unfold Center.departureIndex?
  rw [dual_stop]
  congr 1; funext k
  exact thirdAt_dual z d xs k

theorem departureIndex?_up_at_stop {z : Center A} {xs : List (Seg A)} {k : Nat}
    (h : z.departureIndex? .up xs = some k) :
    ∃ s, xs[z.stop]? = some s ∧ z.core.hi < s.range.lo := by
  have hpred := List.find?_some h
  unfold Center.thirdAt Center.firstShapeIndex? at hpred
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpred
  have hsh := List.find?_some hpred.2
  unfold Center.thirdShapeAt at hsh
  simp only [Bool.and_eq_true] at hsh
  have h2 := hsh.2
  cases hxk : xs[k]? with
  | none => simp [hxk] at h2
  | some leave =>
    cases hxk1 : xs[k + 1]? with
    | none => simp [hxk, hxk1] at h2
    | some back =>
      simp only [hxk, hxk1, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
      rcases h2.1 with hstop | ⟨rfl, hlv⟩
      · rw [hstop] at hxk1
        exact ⟨back, hxk1, h2.2.2.2⟩
      · exact ⟨leave, hxk, hlv⟩

theorem departureIndex?_down_at_stop {z : Center A} {xs : List (Seg A)} {k : Nat}
    (h : z.departureIndex? .down xs = some k) :
    ∃ s, xs[z.stop]? = some s ∧ s.range.hi < z.core.lo := by
  have hpred := List.find?_some h
  unfold Center.thirdAt Center.firstShapeIndex? at hpred
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpred
  have hsh := List.find?_some hpred.2
  unfold Center.thirdShapeAt at hsh
  simp only [Bool.and_eq_true] at hsh
  have h2 := hsh.2
  cases hxk : xs[k]? with
  | none => simp [hxk] at h2
  | some leave =>
    cases hxk1 : xs[k + 1]? with
    | none => simp [hxk, hxk1] at h2
    | some back =>
      simp only [hxk, hxk1, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
      rcases h2.1 with hstop | ⟨rfl, hlv⟩
      · rw [hstop] at hxk1
        exact ⟨back, hxk1, h2.2.2.2⟩
      · exact ⟨leave, hxk, hlv⟩

theorem departureIndex?_orElse_comm (z : Center A) (xs : List (Seg A)) :
    (z.departureIndex? .down xs <|> z.departureIndex? .up xs) =
      (z.departureIndex? .up xs <|> z.departureIndex? .down xs) := by
  cases hu : z.departureIndex? .up xs with
  | none =>
    cases hd : z.departureIndex? .down xs <;> rfl
  | some ku =>
    cases hd : z.departureIndex? .down xs with
    | none => rfl
    | some kd =>
      exfalso
      obtain ⟨s1, hs1, h1⟩ := departureIndex?_up_at_stop hu
      obtain ⟨s2, hs2, h2⟩ := departureIndex?_down_at_stop hd
      rw [hs1] at hs2
      cases hs2
      have := lt_of_lt_of_le (lt_of_le_of_lt z.core.ordered h1) s1.range.ordered
      exact lt_asymm this h2

theorem firstBreakOrExpand?_dual (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    firstBreakOrExpand? (xs.map dualSeg) seed req = firstBreakOrExpand? xs seed req := by
  unfold firstBreakOrExpand?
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
            simp only [Option.map_some, Option.bind_some, thirdAt_dual,
              hasExpansionAfter_dual, dual_start]
            change (let d := back.dir.flip.flip; _) = _
            cases hbd : back.dir <;>
              (simp only [hbd, Dir.flip, Center.leavesUp, Center.leavesDown, strictAbove, strictBelow,
                dual_core, dualSeg, dualBar, OrderDual.toDual_lt_toDual]; rfl)

theorem firstOnlineBreakOrExpand?_dual (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    firstOnlineBreakOrExpand? (xs.map dualSeg) seed req =
      firstOnlineBreakOrExpand? xs seed req := by
  unfold firstOnlineBreakOrExpand?
  rw [List.length_map]
  congr 1; funext t
  rw [take_map, firstBreakOrExpand?_dual]

theorem earlyTimingPullback_dual (xs : List (Seg A)) (seed j : Nat) :
    earlyTimingPullback (xs.map dualSeg) seed j = earlyTimingPullback xs seed j := by
  unfold earlyTimingPullback
  dsimp only
  rw [take_map]
  congr 1; funext extra
  rw [window?_dual]
  cases Center.window? (xs.take j) seed (seed + 3 + extra) with
  | none => rfl
  | some z =>
    simp only [Option.map_some, departureIndex?_dual, Dir.flip, firstSeedFrom_dual]
    rw [departureIndex?_orElse_comm]
    cases (z.departureIndex? .up (xs.take j) <|> z.departureIndex? .down (xs.take j)).bind
      (fun k => firstSeedFrom (xs.take j) (k + 1)) with
    | none => rfl
    | some n =>
      simp only [Option.any_some, window?_dual]
      cases Center.window? (xs.take j) n j with
      | none => rfl
      | some next =>
        simp only [Option.map_some, Option.any_some, dual_cover, List.length_map,
          expandsWith_dual]

theorem carrySeed?_dual (p : CarryNineParams) (xs : List (Seg A)) (start : Nat) :
    carrySeed? p (xs.map dualSeg) start = carrySeed? p xs start := by
  unfold carrySeed?
  simp only [firstSeedFrom_dual, window?_dual, Option.isSome_map]

theorem nineEnd?_dual (p : CarryNineParams) (xs : List (Seg A)) (seed : Nat) :
    nineEnd? p (xs.map dualSeg) seed = nineEnd? p xs seed := by
  unfold nineEnd?
  rw [nineAt_dual]

theorem carryClass_dual (p : CarryNineParams) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    carryClass p (xs.map dualSeg) past i j = carryClass p xs past i j := by
  unfold carryClass
  simp only [carrySeed?_dual, Option.bind_eq_bind, List.length_map]
  cases carrySeed? p xs (carryStart p i) with
  | none => rfl
  | some seed =>
    simp only [Option.bind_some, window?_dual, Option.isSome_map, nineEnd?_dual,
      earlyTimingPullback_dual, extract_map, blockExtWithin_dual]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · cases p.timing with
            | seeded => rfl
            | coreBroken =>
              simp only [List.getElem?_map]
              cases Center.window? xs seed j with
              | none => rfl
              | some z =>
                cases xs[j]? with
                | none => rfl
                | some leave =>
                  simp only [Option.map_some, Center.extendsWith, dual_core, dualSeg]
                  have he : decide (¬ overlaps (dualBar z.core) (dualBar leave.range)) =
                      decide (¬ overlaps z.core leave.range) :=
                    decide_eq_decide.mpr (not_congr (dualBar_overlaps z.core leave.range))
                  rw [he]

theorem atCarryCap_dual (p : CarryNineParams) (xs : List (Seg A)) (i j : Nat) :
    atCarryCap p (xs.map dualSeg) i j = atCarryCap p xs i j := by
  unfold atCarryCap
  simp only [carrySeed?_dual, window?_dual, Option.isSome_map]

theorem carryScore_dual (p : CarryNineParams) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    carryScore p (xs.map dualSeg) past i j = carryScore p xs past i j := by
  unfold carryScore
  simp only [carryClass_dual]

theorem completesUncapped_dual (xs : List (Seg A)) (i j : Nat) :
    completesUncapped (xs.map dualSeg) i j = completesUncapped xs i j := by
  unfold completesUncapped
  simp only [firstSeedFrom_dual, firstOnlineBreakOrExpand?_dual]

end DualInv

/-! ## 第五部分：三条规则的五项接口律定理 -/

section CarryNineLaws

/-- 接口律（九段，任意参数）：边界合约。 -/
theorem carryNine_contracts (p : CarryNineParams) : LawContracts (carryNineRule p) := by
  intro A _ k xs past i j h
  obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp h
  change carryScore p xs past i j = some sc at hsc
  unfold carryScore at hsc
  cases hc : carryClass p xs past i j with
  | none => simp [hc] at hsc
  | some cls =>
    unfold carryClass at hc
    cases hs : carrySeed? p xs (carryStart p i) with
    | none => simp [hs] at hc
    | some seed =>
      simp only [hs, Option.bind_eq_bind, Option.bind_some] at hc
      split at hc
      · contradiction
      · rename_i hok
        have hinfo := carrySeed?_info hs
        have hstart : i ≤ carryStart p i := by
          unfold carryStart; split <;> omega
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hok
        omega

/-- 接口律（九段，任意参数）：成核要求。 -/
theorem carryNine_seeded (p : CarryNineParams) : LawSeeded (carryNineRule p) := by
  intro A _ k xs past i j h
  obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp h
  change carryScore p xs past i j = some sc at hsc
  unfold carryScore at hsc
  cases hc : carryClass p xs past i j with
  | none => simp [hc] at hsc
  | some cls =>
    unfold carryClass at hc
    cases hs : carrySeed? p xs (carryStart p i) with
    | none => simp [hs] at hc
    | some seed =>
      simp only [hs, Option.bind_eq_bind, Option.bind_some] at hc
      split at hc
      · contradiction
      · rename_i hok
        have hinfo := carrySeed?_info hs
        have hstart : i ≤ carryStart p i := by
          unfold carryStart; split <;> omega
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hok
        refine ⟨by omega, ?_⟩
        apply List.any_eq_true.mpr
        refine ⟨seed - i, List.mem_range.mpr (by omega), ?_⟩
        rw [show i + (seed - i) = seed by omega]
        exact canSeedCenter_of_window3 hinfo.2

/-- 接口律（九段，任意参数）：序嵌入不变。 -/
theorem carryNine_orderInvariant (p : CarryNineParams) : LawOrderInvariant (carryNineRule p) := by
  intro A B _ _ k xs f past i j
  simp [carryNineRule, carryScore_mapEmb, atCarryCap_mapEmb, carryClass_mapEmb]

/-- 接口律（九段，任意参数）：镜像对偶不变。 -/
theorem carryNine_mirrorInvariant (p : CarryNineParams) : LawMirrorInvariant (carryNineRule p) := by
  intro A _ k xs past i j
  simp [carryNineRule, carryScore_dual, atCarryCap_dual, carryClass_dual]

theorem carryScore_le_two {A : Type u} [LinearOrder A] {p : CarryNineParams}
    {xs : List (Seg A)} {past : List Nat} {i j sc : Nat}
    (h : carryScore p xs past i j = some sc) : sc ≤ 2 := by
  unfold carryScore at h
  cases hc : carryClass p xs past i j with
  | none => simp [hc] at h
  | some cls =>
    cases cls with
    | zero => simp [hc] at h; omega
    | succ n =>
      cases n with
      | zero =>
        simp only [hc] at h
        split at h <;> (simp at h; omega)
      | succ _ => simp [hc] at h

theorem carryClass_eq_one_prefix {A : Type u} [LinearOrder A] {p : CarryNineParams}
    {xs ys : List (Seg A)} (hpre : xs <+: ys) {past : List Nat} {i seed t : Nat}
    (hs : carrySeed? p xs (carryStart p i) = some seed) (ht : t ≤ xs.length) :
    carryClass p ys past i t = some 1 ↔ carryClass p xs past i t = some 1 := by
  have hsy := carrySeed?_prefix hpre hs
  have hlen := hpre.length_le
  unfold carryClass
  simp only [hs, hsy, Option.bind_eq_bind, Option.bind_some]
  have hgt_x : ¬ (t > xs.length) := by omega
  have hgt_y : ¬ (t > ys.length) := by omega
  by_cases hlt : t < seed + 3
  · simp [hgt_x, hgt_y, hlt]
  · simp only [hgt_x, hgt_y, hlt, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    by_cases hcap : seed + 9 ≤ t
    · have hcap_le : seed + 9 ≤ xs.length := by omega
      rw [window?_prefix hpre hcap_le]
      cases hw : (Center.window? xs seed (seed + 9)).isSome with
      | true =>
        simp only [hcap, decide_true, Bool.true_and, ↓reduceIte]
        by_cases heq : t = seed + 9
        · subst heq
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          unfold nineEnd?
          rw [nineAt_prefix hpre hcap_le]
        · have hbne : (t != seed + 9) = true := bne_iff_ne.mpr heq
          simp only [hbne, ↓reduceIte]
      | false =>
        simp only [hcap, decide_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [earlyTimingPullback_prefix hpre ht, extract_prefix hpre ht]
    · simp only [hcap, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [earlyTimingPullback_prefix hpre ht, extract_prefix hpre ht]
      by_cases he : (earlyTimingPullback xs seed t && blockExtWithin p.carryBound (xs.extract i t)) = true
      · simp [he]
      · simp only [he, Bool.false_eq_true, ↓reduceIte]
        cases htim : p.timing with
        | seeded =>
          by_cases h3 : (t == seed + 3) = true <;> simp [h3]
        | coreBroken =>
          have hne : ∀ (zs : List (Seg A)),
              (match Center.window? zs seed t, zs[t]? with
               | some z, some leave => if decide (¬ z.extendsWith leave) then some 0 else none
               | _, _ => none) ≠ some 1 := by
            intro zs h
            cases h1 : Center.window? zs seed t with
            | none => simp [h1] at h
            | some z =>
              cases h2 : zs[t]? with
              | none => simp [h1, h2] at h
              | some leave =>
                simp only [h1, h2] at h
                split at h <;> simp at h
          exact ⟨fun h => False.elim (hne ys h), fun h => False.elim (hne xs h)⟩

/-- 接口律（九段，任意参数）：已确认前缀稳定。 -/
theorem carryNine_stable (p : CarryNineParams) : LawStable (carryNineRule p) := by
  intro A _ k xs ys past i j hcf hpre
  change (carryScore p xs past i j == some 2 ||
    (p.timing == .coreBroken && atCarryCap p xs i j &&
      !(List.range j).any (fun t => carryClass p xs past i t == some 1))) = true at hcf
  have hlen := hpre.length_le
  rcases Bool.or_eq_true_iff.mp hcf with h2 | hcap
  · -- 情形 1：carryScore = some 2
    have hs2 : carryScore p xs past i j = some 2 := beq_iff_eq.mp h2
    have hbounds := carryNine_contracts p k xs past i j (by simp [carryNineRule, hs2])
    have hc1 : carryClass p xs past i j = some 1 ∧
        ∀ t < j, carryClass p xs past i t ≠ some 1 := by
      unfold carryScore at hs2
      cases hc : carryClass p xs past i j with
      | none => simp [hc] at hs2
      | some cls =>
        cases cls with
        | zero => simp [hc] at hs2
        | succ n =>
          cases n with
          | zero =>
            simp only [hc] at hs2
            split at hs2
            · simp at hs2
            · rename_i hno
              refine ⟨rfl, fun t ht hct => hno ?_⟩
              exact List.any_eq_true.mpr ⟨t, List.mem_range.mpr ht, beq_iff_eq.mpr hct⟩
          | succ _ => simp [hc] at hs2
    have hs_seed : ∃ seed, carrySeed? p xs (carryStart p i) = some seed := by
      unfold carryClass at hc1
      cases hs : carrySeed? p xs (carryStart p i) with
      | none => simp [hs] at hc1
      | some seed => exact ⟨seed, rfl⟩
    obtain ⟨seed, hseed⟩ := hs_seed
    have hcy1 : carryClass p ys past i j = some 1 :=
      (carryClass_eq_one_prefix hpre hseed hbounds.2).2 hc1.1
    have hcy_no : ((List.range j).any (fun t => carryClass p ys past i t == some 1)) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨t, ht, hct⟩ := List.any_eq_true.mp h
      have ht' := List.mem_range.mp ht
      have hct' := (carryClass_eq_one_prefix hpre hseed (by omega)).1 (beq_iff_eq.mp hct)
      exact hc1.2 t ht' hct'
    have hsy2 : carryScore p ys past i j = some 2 := by
      simp [carryScore, hcy1, hcy_no]
    have hpref_x : (carryNineRule p).preferred k xs past i j = true := by
      unfold BlockRule.preferred
      simp only [carryNineRule, hs2, hbounds.1, hbounds.2, and_self, decide_true, Bool.true_and]
      apply List.all_eq_true.mpr
      intro e he
      obtain ⟨_, _, hr⟩ := mem_ends (carryNineRule p) k xs he
      exact decide_eq_true (carryScore_le_two hr)
    have hpref_y : (carryNineRule p).preferred k ys past i j = true := by
      unfold BlockRule.preferred
      simp only [carryNineRule, hsy2, hbounds.1, show j ≤ ys.length by omega, and_self, decide_true, Bool.true_and]
      apply List.all_eq_true.mpr
      intro e he
      obtain ⟨_, _, hr⟩ := mem_ends (carryNineRule p) k ys he
      exact decide_eq_true (carryScore_le_two hr)
    refine ⟨by simp [carryNineRule, hs2], hpref_x, ?_, hpref_y, ?_⟩
    · change carryScore p ys past i j = carryScore p xs past i j
      rw [hsy2, hs2]
    · change (carryScore p ys past i j == some 2 || _) = true
      simp [hsy2]
  · -- 情形 2：coreBroken + atCarryCap + 无更早升级
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcap
    obtain ⟨⟨htim, hat⟩, hno⟩ := hcap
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
      have hno_y : ((List.range (seed + 9)).any (fun t => carryClass p ys past i t == some 1)) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨t, ht, hct⟩ := List.any_eq_true.mp h
        have ht' := List.mem_range.mp ht
        have hct' := (carryClass_eq_one_prefix hpre hseed (by omega)).1 (beq_iff_eq.mp hct)
        have htrue : ((List.range (seed + 9)).any (fun t => carryClass p xs past i t == some 1)) = true :=
          List.any_eq_true.mpr ⟨t, ht, beq_iff_eq.mpr hct'⟩
        rw [hno] at htrue
        contradiction
      have hcls_eq : carryClass p ys past i (seed + 9) = carryClass p xs past i (seed + 9) := by
        unfold carryClass
        simp only [hseed, hsy, Option.bind_eq_bind, Option.bind_some,
          show ¬ (seed + 9 > xs.length) by omega,
          show ¬ (seed + 9 > ys.length) by omega,
          show ¬ (seed + 9 < seed + 3) by omega,
          decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          le_refl, decide_true, hwin9, hwin9y, Bool.and_self,
          bne_self_eq_false]
        unfold nineEnd?
        rw [nineAt_prefix hpre h9le]
      have hcls_some : carryClass p xs past i (seed + 9) = some 1 ∨
          carryClass p xs past i (seed + 9) = some 0 := by
        unfold carryClass
        simp only [hseed, Option.bind_eq_bind, Option.bind_some,
          show ¬ (seed + 9 > xs.length) by omega,
          show ¬ (seed + 9 < seed + 3) by omega,
          decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          le_refl, decide_true, hwin9, Bool.and_self, bne_self_eq_false]
        split
        · exact Or.inl rfl
        · simp [htim]
      have hscore_eq : carryScore p ys past i (seed + 9) = carryScore p xs past i (seed + 9) := by
        unfold carryScore
        rw [hcls_eq, hno, hno_y]
      have hgt_none : ∀ (zs : List (Seg A)),
          carrySeed? p zs (carryStart p i) = some seed →
          (Center.window? zs seed (seed + 9)).isSome = true →
          ∀ m, seed + 9 < m → carryClass p zs past i m = none := by
        intro zs hsz hzw m hm
        unfold carryClass
        simp only [hsz, Option.bind_eq_bind, Option.bind_some]
        split
        · rfl
        · simp [show seed + 9 ≤ m by omega, hzw, show m ≠ seed + 9 by omega]
      have hcf_y : (carryNineRule p).confirmed k ys past i (seed + 9) = true := by
        change (carryScore p ys past i (seed + 9) == some 2 ||
          (p.timing == .coreBroken && atCarryCap p ys i (seed + 9) &&
            !(List.range (seed + 9)).any (fun t => carryClass p ys past i t == some 1))) = true
        apply Bool.or_eq_true_iff.mpr
        right
        simp [htim, atCarryCap, hsy, hwin9y, hno_y]
      rcases hcls_some with h1 | h0
      · have hsx2 : carryScore p xs past i (seed + 9) = some 2 := by simp [carryScore, h1, hno]
        have hsy2 : carryScore p ys past i (seed + 9) = some 2 := hscore_eq.trans hsx2
        have hpx : (carryNineRule p).preferred k xs past i (seed + 9) = true := by
          unfold BlockRule.preferred
          simp only [carryNineRule, hsx2, show i < seed + 9 by omega, h9le, and_self, decide_true, Bool.true_and]
          apply List.all_eq_true.mpr; intro e he
          exact decide_eq_true (carryScore_le_two (mem_ends _ k xs he).2.2)
        have hpy : (carryNineRule p).preferred k ys past i (seed + 9) = true := by
          unfold BlockRule.preferred
          simp only [carryNineRule, hsy2, show i < seed + 9 by omega, show seed + 9 ≤ ys.length by omega, and_self, decide_true, Bool.true_and]
          apply List.all_eq_true.mpr; intro e he
          exact decide_eq_true (carryScore_le_two (mem_ends _ k ys he).2.2)
        exact ⟨by simp [carryNineRule, hsx2], hpx, hscore_eq, hpy, hcf_y⟩
      · have hsx0 : carryScore p xs past i (seed + 9) = some 0 := by simp [carryScore, h0]
        have hsy0 : carryScore p ys past i (seed + 9) = some 0 := hscore_eq.trans hsx0
        have hall0 : ∀ (zs : List (Seg A)),
            carrySeed? p zs (carryStart p i) = some seed →
            (Center.window? zs seed (seed + 9)).isSome = true →
            carryClass p zs past i (seed + 9) = some 0 →
            ((List.range (seed + 9)).any (fun t => carryClass p zs past i t == some 1)) = false →
            ∀ m sc, carryScore p zs past i m = some sc → sc ≤ 0 := by
          intro zs hsz hzw hc0 hnoz m sc hsc
          unfold carryScore at hsc
          cases hcm : carryClass p zs past i m with
          | none => simp [hcm] at hsc
          | some cls =>
            cases cls with
            | zero => simp [hcm] at hsc; omega
            | succ n =>
              cases n with
              | zero =>
                exfalso
                rcases Nat.lt_trichotomy m (seed + 9) with hlt | rfl | hgt
                · have htr : ((List.range (seed + 9)).any (fun t => carryClass p zs past i t == some 1)) = true :=
                    List.any_eq_true.mpr ⟨m, List.mem_range.mpr hlt, beq_iff_eq.mpr hcm⟩
                  rw [hnoz] at htr; contradiction
                · rw [hc0] at hcm; contradiction
                · rw [hgt_none zs hsz hzw m hgt] at hcm; contradiction
              | succ _ => simp [hcm] at hsc
        have hpx : (carryNineRule p).preferred k xs past i (seed + 9) = true := by
          unfold BlockRule.preferred
          simp only [carryNineRule, hsx0, show i < seed + 9 by omega, h9le, and_self, decide_true, Bool.true_and]
          apply List.all_eq_true.mpr; intro e he
          exact decide_eq_true (hall0 xs hseed hwin9 h0 hno e.1 e.2 (mem_ends _ k xs he).2.2)
        have hpy : (carryNineRule p).preferred k ys past i (seed + 9) = true := by
          unfold BlockRule.preferred
          simp only [carryNineRule, hsy0, show i < seed + 9 by omega, show seed + 9 ≤ ys.length by omega, and_self, decide_true, Bool.true_and]
          apply List.all_eq_true.mpr; intro e he
          exact decide_eq_true (hall0 ys hsy hwin9y (hcls_eq.trans h0) hno_y e.1 e.2 (mem_ends _ k ys he).2.2)
        exact ⟨by simp [carryNineRule, hsx0], hpx, hscore_eq, hpy, hcf_y⟩

/-- 任意参数九段规则满足主干总接口律 `InterfaceLaws`。 -/
theorem carryNine_interfaceLaws (p : CarryNineParams) : InterfaceLaws (carryNineRule p) :=
  interfaceLaws_of_clauses
    (carryNine_contracts p)
    (carryNine_seeded p)
    (carryNine_orderInvariant p)
    (carryNine_mirrorInvariant p)
    (carryNine_stable p)

/-- 默认参数九段规则满足主干总接口律 `InterfaceLaws`。 -/
theorem carryNine_default_interfaceLaws :
    InterfaceLaws (carryNineRule CarryNineParams.default) :=
  carryNine_interfaceLaws CarryNineParams.default

end CarryNineLaws

/-! ## 第六部分：noCapRule 的五项接口律定理 -/

section NoCapLaws

private theorem scan_bounds {A : Type} [LinearOrder A] {xs : List (Seg A)}
    {seed : Nat} {req : Bool} {j : Nat} {tag : Bool}
    (h : firstBreakOrExpand? xs seed req = some (j, tag)) :
    seed + 3 ≤ j ∧ j ≤ xs.length := by
  unfold firstBreakOrExpand? at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨next, _, h⟩ := Option.bind_eq_some_iff.mp h
  have hstart : z.start = seed := by
    unfold Center.window? at hz
    repeat' (first | split at hz | contradiction)
    simp at hz; subst z; rfl
  split at h
  · contradiction
  · obtain ⟨k, _, hk⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨leave, _, hk⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨back, hbk, hk⟩ := Option.bind_eq_some_iff.mp hk
    have hklen : k + 1 < xs.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hbk
      contradiction
    cases ed : back.dir.flip <;> simp only [ed] at hk <;>
      (split at hk
       · rename_i ht
         have hbound : z.start + 3 ≤ k :=
           of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1
         rw [hstart] at hbound
         split at hk <;> (simp at hk; omega)
       · split at hk
         · rename_i he
           have hbound : z.start + 3 ≤ k :=
             of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
               (Bool.and_eq_true_iff.mp he).1).1).2
           rw [hstart] at hbound
           split at hk <;> (simp at hk; omega)
         · contradiction)

/-- 接口律（无上限，`Type 0`）：边界合约。 -/
theorem nocap_contracts : LawContracts noCapRule := by
  intro A _ k xs past i j h
  obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp h
  change (if completesUncapped xs i j then some 0 else none) = some sc at hsc
  split at hsc
  · rename_i hcomp
    unfold completesUncapped at hcomp
    cases hs : firstSeedFrom xs i with
    | none => simp [hs] at hcomp
    | some seed =>
      simp only [hs, beq_iff_eq] at hcomp
      obtain ⟨⟨tail, tag⟩, hev, rfl⟩ := Option.map_eq_some_iff.mp hcomp
      obtain ⟨t, _, hit⟩ := List.exists_of_findSome?_eq_some hev
      have hi := firstSeedFrom_info hs
      have hb := scan_bounds hit
      have htl : (xs.take t).length ≤ xs.length := by simp
      omega
  · contradiction

/-- 接口律（无上限，`Type 0`）：成核要求。 -/
theorem nocap_seeded : LawSeeded noCapRule := by
  intro A _ k xs past i j h
  obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp h
  change (if completesUncapped xs i j then some 0 else none) = some sc at hsc
  split at hsc
  · rename_i hcomp
    unfold completesUncapped at hcomp
    cases hs : firstSeedFrom xs i with
    | none => simp [hs] at hcomp
    | some seed =>
      simp only [hs, beq_iff_eq] at hcomp
      obtain ⟨⟨tail, tag⟩, hev, rfl⟩ := Option.map_eq_some_iff.mp hcomp
      obtain ⟨t, _, hit⟩ := List.exists_of_findSome?_eq_some hev
      have hi := firstSeedFrom_info hs
      have hb := scan_bounds hit
      refine ⟨by omega, ?_⟩
      apply List.any_eq_true.mpr
      refine ⟨seed - i, List.mem_range.mpr (by omega), ?_⟩
      rw [show i + (seed - i) = seed by omega]
      exact canSeedCenter_of_window3 hi.2.1
  · contradiction

/-- 接口律（无上限，`Type 0`）：序嵌入不变。 -/
theorem nocap_orderInvariant : LawOrderInvariant noCapRule := by
  intro A B _ _ k xs f past i j
  simp [noCapRule, completesUncapped_mapEmb]

/-- 接口律（无上限，`Type 0`）：镜像对偶不变。 -/
theorem nocap_mirrorInvariant : LawMirrorInvariant noCapRule := by
  intro A _ k xs past i j
  simp [noCapRule, completesUncapped_dual]

theorem firstOnlineBreakOrExpand?_prefix {A : Type} [LinearOrder A]
    {xs ys : List (Seg A)} (hpre : xs <+: ys) {seed : Nat} {req : Bool} {v : Nat × Bool}
    (hv : firstOnlineBreakOrExpand? xs seed req = some v) :
    firstOnlineBreakOrExpand? ys seed req = some v := by
  unfold firstOnlineBreakOrExpand? at hv ⊢
  have hlen := hpre.length_le
  have hsplit : List.range (ys.length + 1) =
      List.range (xs.length + 1) ++ (List.range (ys.length - xs.length)).map (xs.length + 1 + ·) := by
    apply List.ext_getElem
    · simp; omega
    · intro n hn _
      simp only [List.length_range] at hn
      rw [List.getElem_range]
      by_cases h1 : n < xs.length + 1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_range]
      · rw [List.getElem_append_right (by simp; omega)]
        simp; omega
  rw [hsplit, List.findSome?_append]
  have heq : (List.range (xs.length + 1)).findSome? (fun t => firstBreakOrExpand? (ys.take t) seed req) =
      (List.range (xs.length + 1)).findSome? (fun t => firstBreakOrExpand? (xs.take t) seed req) := by
    apply findSome?_congr
    intro t ht
    have ht' := List.mem_range.mp ht
    rw [take_prefix hpre (by omega)]
  rw [heq, hv]
  rfl

theorem nocap_score_zero {A : Type} [LinearOrder A] {k : Nat} {xs : List (Seg A)}
    {past : List Nat} {i j sc : Nat} (h : noCapRule.rank k xs past i j = some sc) : sc = 0 := by
  change (if completesUncapped xs i j then some 0 else none) = some sc at h
  split at h <;> simp_all

/-- 接口律（无上限，`Type 0`）：已确认前缀稳定。 -/
theorem nocap_stable : LawStable noCapRule := by
  intro A _ k xs ys past i j hcf hpre
  change completesUncapped xs i j = true at hcf
  have hlen := hpre.length_le
  have hbounds := nocap_contracts k xs past i j (by simp [noCapRule, hcf])
  have hcomp_y : completesUncapped ys i j = true := by
    unfold completesUncapped at hcf ⊢
    cases hs : firstSeedFrom xs i with
    | none => simp [hs] at hcf
    | some seed =>
      simp only [hs, beq_iff_eq] at hcf
      obtain ⟨v, hv, hvf⟩ := Option.map_eq_some_iff.mp hcf
      rw [firstSeedFrom_prefix hpre hs]
      simp only [firstOnlineBreakOrExpand?_prefix hpre hv, Option.map_some, hvf, beq_self_eq_true]
  have hpx : noCapRule.preferred k xs past i j = true := by
    unfold BlockRule.preferred
    have hr : noCapRule.rank k xs past i j = some 0 := by simp [noCapRule, hcf]
    rw [hr]
    simp only [hbounds.1, hbounds.2, and_self, decide_true, Bool.true_and]
    apply List.all_eq_true.mpr; intro e he
    have := nocap_score_zero (mem_ends noCapRule k xs he).2.2
    simp [this]
  have hpy : noCapRule.preferred k ys past i j = true := by
    unfold BlockRule.preferred
    have hr : noCapRule.rank k ys past i j = some 0 := by simp [noCapRule, hcomp_y]
    rw [hr]
    simp only [hbounds.1, show j ≤ ys.length by omega, and_self, decide_true, Bool.true_and]
    apply List.all_eq_true.mpr; intro e he
    have := nocap_score_zero (mem_ends noCapRule k ys he).2.2
    simp [this]
  exact ⟨by simp [noCapRule, hcf], hpx, by simp [noCapRule, hcf, hcomp_y], hpy, hcomp_y⟩

/-- 无上限规则（`Type 0`）满足主干总接口律 `InterfaceLaws`。 -/
theorem nocap_interfaceLaws : InterfaceLaws noCapRule :=
  interfaceLaws_of_clauses
    nocap_contracts
    nocap_seeded
    nocap_orderInvariant
    nocap_mirrorInvariant
    nocap_stable

end NoCapLaws

/-! ## 第七部分：sameLevelRule 的五项接口律定理 -/

section SameLevelLaws

/-- 接口律（同级别，任意目标深度）：若委托子规则满足边界合约，则同级别规则亦满足。 -/
theorem sameLevel_contracts (d : Nat) (sub : BlockRule.{u}) (hsub : LawContracts sub) :
    LawContracts (sameLevelRule d sub) := by
  intro A _ k xs past i j h
  by_cases hk : k < d
  · exact hsub k xs past i j (by simpa [sameLevelRule, hk] using h)
  · obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp h
    simp only [sameLevelRule, hk, ↓reduceIte] at hsc
    split at hsc
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨_, rfl⟩, hw⟩ := hcond
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
      exact ⟨by omega, (window?_le_len hz).2⟩
    · contradiction

/-- 接口律（同级别，任意目标深度）：若委托子规则满足成核要求，则同级别规则亦满足。 -/
theorem sameLevel_seeded (d : Nat) (sub : BlockRule.{u}) (hsub : LawSeeded sub) :
    LawSeeded (sameLevelRule d sub) := by
  intro A _ k xs past i j h
  by_cases hk : k < d
  · exact hsub k xs past i j (by simpa [sameLevelRule, hk] using h)
  · obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp h
    simp only [sameLevelRule, hk, ↓reduceIte] at hsc
    split at hsc
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨_, rfl⟩, hw⟩ := hcond
      refine ⟨by omega, ?_⟩
      apply List.any_eq_true.mpr
      refine ⟨0, by simp, ?_⟩
      simpa using canSeedCenter_of_window3 hw
    · contradiction

/-- 接口律（同级别，任意目标深度）：若委托子规则满足序嵌入不变，则同级别规则亦满足。 -/
theorem sameLevel_orderInvariant (d : Nat) (sub : BlockRule.{u}) (hsub : LawOrderInvariant sub) :
    LawOrderInvariant (sameLevelRule d sub) := by
  intro A B _ _ k xs f past i j
  by_cases hk : k < d
  · simpa [sameLevelRule, hk] using hsub k xs f past i j
  · simp [sameLevelRule, hk, window?_mapEmb]

/-- 接口律（同级别，任意目标深度）：若委托子规则满足镜像对偶不变，则同级别规则亦满足。 -/
theorem sameLevel_mirrorInvariant (d : Nat) (sub : BlockRule.{u}) (hsub : LawMirrorInvariant sub) :
    LawMirrorInvariant (sameLevelRule d sub) := by
  intro A _ k xs past i j
  by_cases hk : k < d
  · simpa [sameLevelRule, hk] using hsub k xs past i j
  · simp [sameLevelRule, hk, window?_dual]

private theorem sameLevel_ge_preferred {A : Type u} [LinearOrder A]
    (d : Nat) (sub : BlockRule.{u}) {k : Nat} (hk : ¬ k < d) (hkd : k = d)
    (zs : List (Seg A)) (past : List Nat) (i : Nat)
    (hw : (Center.window? zs i (i + 3)).isSome = true) :
    (sameLevelRule d sub).preferred k zs past i (i + 3) = true := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
  have hle := (window?_le_len hz).2
  have hrank : (sameLevelRule d sub).rank k zs past i (i + 3) = some 0 := by
    simp [sameLevelRule, hkd, hw]
  unfold BlockRule.preferred
  rw [hrank]
  simp only [show i < i + 3 by omega, hle, and_self, decide_true, Bool.true_and]
  apply List.all_eq_true.mpr
  intro e he
  have hr := (mem_ends (sameLevelRule d sub) k zs he).2.2
  simp only [sameLevelRule, hk, ↓reduceIte] at hr
  split at hr <;> simp_all

/-- 接口律（同级别，任意目标深度）：若委托子规则满足已确认前缀稳定，则同级别规则亦满足。 -/
theorem sameLevel_stable (d : Nat) (sub : BlockRule.{u}) (hsub : LawStable sub) :
    LawStable (sameLevelRule d sub) := by
  intro A _ k xs ys past i j hcf hpre
  by_cases hk : k < d
  · have hcf' : sub.confirmed k xs past i j = true := by simpa [sameLevelRule, hk] using hcf
    obtain ⟨a, b, c, e1, e2⟩ := hsub k xs ys past i j hcf' hpre
    have hpref_eq : ∀ zs : List (Seg A), (sameLevelRule d sub).preferred k zs past i j = sub.preferred k zs past i j := by
      intro zs
      simp [BlockRule.preferred, BlockRule.ends, sameLevelRule, hk]
    exact ⟨by simpa [sameLevelRule, hk] using a,
           by rw [hpref_eq]; exact b,
           by simpa [sameLevelRule, hk] using c,
           by rw [hpref_eq]; exact e1,
           by simpa [sameLevelRule, hk] using e2⟩
  · simp only [sameLevelRule, hk, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcf
    obtain ⟨⟨hkd, rfl⟩, hw⟩ := hcf
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
    have hle := (window?_le_len hz).2
    have hwy : (Center.window? ys i (i + 3)).isSome = true := by
      rw [window?_prefix hpre hle, hz]; rfl
    refine ⟨by simp [sameLevelRule, hkd, hw],
            sameLevel_ge_preferred d sub hk hkd xs past i hw,
            by simp [sameLevelRule, hkd, hw, hwy],
            sameLevel_ge_preferred d sub hk hkd ys past i hwy,
            by simp [sameLevelRule, hkd, hwy]⟩

private theorem sameLevel_ge_check {A B : Type u} [LinearOrder A] [LinearOrder B]
    (d : Nat) (sub : BlockRule.{u}) {k : Nat} (hk : ¬ k < d)
    (xs ys : List (Seg A)) (f : OrderEmb A B) (past : List Nat) (i j : Nat) :
    checkStageInterfaceLaws (sameLevelRule d sub) k xs ys f past i j = true := by
  unfold checkStageInterfaceLaws
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · cases hr : ((sameLevelRule d sub).rank k xs past i j).isSome with
    | false => exact Or.inl rfl
    | true =>
      right
      obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp hr
      simp only [sameLevelRule, hk, ↓reduceIte] at hsc
      split at hsc
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨⟨_, rfl⟩, hw⟩ := hcond
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
        exact ⟨by omega, (window?_le_len hz).2⟩
      · contradiction
  · cases hr : ((sameLevelRule d sub).rank k xs past i j).isSome with
    | false => exact Or.inl rfl
    | true =>
      right
      obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp hr
      simp only [sameLevelRule, hk, ↓reduceIte] at hsc
      split at hsc
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨⟨_, rfl⟩, hw⟩ := hcond
        refine ⟨by omega, List.any_eq_true.mpr ⟨0, by simp, by simpa using canSeedCenter_of_window3 hw⟩⟩
      · contradiction
  · simp [sameLevelRule, hk, window?_mapEmb]
  · simp [sameLevelRule, hk, window?_dual]
  · cases hcf : (sameLevelRule d sub).confirmed k xs past i j with
    | false => exact Or.inl (Or.inl rfl)
    | true =>
      cases hpf : xs.isPrefixOf ys with
      | false => exact Or.inl (Or.inr rfl)
      | true =>
        right
        have hpre : xs <+: ys := List.isPrefixOf_iff_prefix.mp hpf
        simp only [sameLevelRule, hk, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcf
        obtain ⟨⟨hkd, rfl⟩, hw⟩ := hcf
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
        have hle := (window?_le_len hz).2
        have hwy : (Center.window? ys i (i + 3)).isSome = true := by
          rw [window?_prefix hpre hle, hz]; rfl
        exact ⟨⟨⟨⟨by simp [sameLevelRule, hkd, hw],
                  sameLevel_ge_preferred d sub hk hkd xs past i hw⟩,
                 by simp [sameLevelRule, hkd, hw, hwy]⟩,
                sameLevel_ge_preferred d sub hk hkd ys past i hwy⟩,
               by simp [sameLevelRule, hkd, hwy]⟩

/-- 委托子规则满足总接口律时，任意目标深度的同级别规则满足主干总接口律 `InterfaceLaws`。 -/
theorem sameLevel_interfaceLaws (d : Nat) (sub : BlockRule.{u}) (hsub : InterfaceLaws sub) :
    InterfaceLaws (sameLevelRule d sub) := by
  intro A B _ _ k xs ys f past i j
  by_cases hk : k < d
  · have h := hsub k xs ys f past i j
    unfold checkStageInterfaceLaws at h ⊢
    simp only [sameLevelRule, hk, ↓reduceIte, BlockRule.preferred, BlockRule.ends] at h ⊢
    exact h
  · exact sameLevel_ge_check d sub hk xs ys f past i j

/-- 目标深度 0 的同级别规则不调用任何子规则，对任意子规则无条件满足全部五项接口律。 -/
theorem sameLevel_zero_interfaceLaws (sub : BlockRule.{u}) :
    InterfaceLaws (sameLevelRule 0 sub) := by
  intro A B _ _ k xs ys f past i j
  exact sameLevel_ge_check 0 sub (Nat.not_lt_zero k) xs ys f past i j

/-- 委托任意参数九段规则的同级别规则满足主干总接口律 `InterfaceLaws`。 -/
theorem sameLevel_carry_interfaceLaws (d : Nat) (p : CarryNineParams) :
    InterfaceLaws (sameLevelRule d (carryNineRule p)) :=
  sameLevel_interfaceLaws d (carryNineRule p) (carryNine_interfaceLaws p)

/-- 委托无上限规则（`Type 0`）的同级别规则满足主干总接口律 `InterfaceLaws`。 -/
theorem sameLevel_nocap_interfaceLaws (d : Nat) :
    InterfaceLaws (sameLevelRule d noCapRule) :=
  sameLevel_interfaceLaws d noCapRule nocap_interfaceLaws

end SameLevelLaws


end Dual2493.PartB2.InterfaceLaws
