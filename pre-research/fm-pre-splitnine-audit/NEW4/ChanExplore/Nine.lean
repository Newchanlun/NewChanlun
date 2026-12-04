import Chan.Defs.Alt.Zigzag
import Chan.Defs.Level.CarryNine
import Chan.Defs.Level.NoCap
import Chan.Defs.Level.SameLevel
import Chan.Defs.Level.Canonical

namespace ChanExplore.Nine

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level

/-!
# 九段延伸与级别递归（预研，K1–K5、K7）

底层「交替共端」前提统一使用仓内已有类型 `Chan.Defs.Alt.Zigzag P`。
-/

section Helpers

variable {P : Type _} [LinearOrder P]

/-- `overlaps` 的等价展开：只剩两条跨端点不等式。 -/
theorem overlaps_iff {a b : Bar P} :
    overlaps a b ↔ a.lo ≤ b.hi ∧ b.lo ≤ a.hi := by
  simp only [overlaps, max_le_iff, le_min_iff]
  exact ⟨fun h => ⟨h.2.1, h.1.2⟩, fun ⟨h1, h2⟩ => ⟨⟨a.ordered, h2⟩, ⟨h1, b.ordered⟩⟩⟩

/-- 一维闭区间两两相交即有公共交（三区间 Helly 引理）。 -/
theorem overlapsList_three_of_pairwise {a b c : Bar P}
    (hab : overlaps a b) (hbc : overlaps b c) (hac : overlaps a c) :
    overlapsList a [b, c] := by
  obtain ⟨hab1, hab2⟩ := overlaps_iff.mp hab
  obtain ⟨hbc1, hbc2⟩ := overlaps_iff.mp hbc
  obtain ⟨hac1, hac2⟩ := overlaps_iff.mp hac
  simp only [overlapsList, List.foldl_cons, List.foldl_nil, max_le_iff, le_min_iff]
  exact ⟨⟨⟨⟨a.ordered, hab2⟩, hac2⟩, ⟨⟨hab1, b.ordered⟩, hbc2⟩⟩, ⟨⟨hac1, hbc1⟩, c.ordered⟩⟩

/-- `xs.extract i j` 的长度公式。 -/
theorem length_extract_eq {α : Type _} (xs : List α) (i j : Nat) :
    (xs.extract i j).length = min (j - i) (xs.length - i) := by
  simp [List.extract]

/-- `xs.extract i j` 的下标访问公式。 -/
theorem getElem_extract_eq {α : Type _} (xs : List α) (i j k : Nat)
    (hk : k < (xs.extract i j).length) :
    (xs.extract i j)[k]'hk = xs[i + k]'(by rw [length_extract_eq] at hk; omega) := by
  simp [List.extract]

theorem getElem?_extract_eq {α : Type _} (xs : List α) (i j k : Nat) (hk : k < j - i) :
    (xs.extract i j)[k]? = xs[i + k]? := by
  simp [List.extract, hk]

/-- 从列表中提取相邻元素：若 `k + 1 < xs.length`，则 `(xs[k], xs[k+1]) ∈ xs.zip xs.tail`。 -/
theorem getElem_mem_zip_tail {α : Type _} (xs : List α) {k : Nat} (hk : k + 1 < xs.length) :
    (xs[k]'(by omega), xs[k + 1]'hk) ∈ xs.zip xs.tail := by
  have hk' : k < (xs.zip xs.tail).length := by
    simp [List.length_zip, List.length_tail]
    omega
  have hmem := List.getElem_mem hk'
  have heq : (xs.zip xs.tail)[k]'hk' = (xs[k]'(by omega), xs[k + 1]'hk) := by
    simp [List.getElem_zip, List.getElem_tail]
  rwa [← heq]

/-- `IsChain R xs` 在相邻下标处成立。 -/
theorem isChain_getElem {α : Type _} {R : α → α → Prop} {xs : List α}
    (h : xs.IsChain R) {k : Nat} (hk : k + 1 < xs.length) :
    R (xs[k]'(by omega)) (xs[k + 1]'hk) :=
  List.isChain_iff_getElem.mp h k hk

/-- `Zigzag` 相邻两段方向相反。 -/
theorem zigzag_adj_dir_ne (z : Zigzag P) {k : Nat} (hk : k + 1 < z.val.items.length) :
    (z.val.items[k]'(by omega)).dir ≠ (z.val.items[k + 1]'hk).dir :=
  isChain_getElem z.val.alternating hk

/-- `Zigzag` 相邻两段共端。 -/
theorem zigzag_adj_end_eq_start (z : Zigzag P) {k : Nat} (hk : k + 1 < z.val.items.length) :
    (z.val.items[k]'(by omega)).zigEnd = (z.val.items[k + 1]'hk).zigStart :=
  z.property _ (getElem_mem_zip_tail z.val.items hk)

/-- `Zigzag` 相邻两段共享端点，从而必然相交。 -/
theorem zigzag_adj_overlaps (z : Zigzag P) {k : Nat} (hk : k + 1 < z.val.items.length) :
    overlaps (z.val.items[k]'(by omega)).range (z.val.items[k + 1]'hk).range := by
  have hdir := zigzag_adj_dir_ne z hk
  have hend := zigzag_adj_end_eq_start z hk
  set a := z.val.items[k]'(by omega)
  set b := z.val.items[k + 1]'hk
  rw [overlaps_iff]
  cases ha : a.dir <;> cases hb : b.dir
  · exact (hdir (ha.trans hb.symm)).elim
  · simp only [Seg.zigEnd, Seg.zigStart, ha, hb] at hend
    exact ⟨hend ▸ a.range.ordered, hend.symm ▸ b.range.ordered⟩
  · simp only [Seg.zigEnd, Seg.zigStart, ha, hb] at hend
    exact ⟨hend ▸ b.range.ordered, hend.symm ▸ a.range.ordered⟩
  · exact (hdir (ha.trans hb.symm)).elim

/-- `hullInterval` 包含起始区间与表内每个区间。 -/
theorem hullInterval_contains_init (a : Bar P) (bs : List (Bar P)) :
    (hullInterval a bs).contains a := by
  induction bs generalizing a with
  | nil => exact ⟨le_refl _, le_refl _⟩
  | cons b tail ih =>
    simp only [hullInterval, List.foldl_cons]
    have h1 := ih ⟨min a.lo b.lo, max a.hi b.hi,
      le_trans (min_le_left _ _) (le_trans a.ordered (le_max_left _ _))⟩
    exact ⟨le_trans h1.1 (min_le_left _ _), le_trans (le_max_left _ _) h1.2⟩

theorem hullInterval_contains_mem (a : Bar P) (bs : List (Bar P)) {b : Bar P} (hb : b ∈ bs) :
    (hullInterval a bs).contains b := by
  induction bs generalizing a with
  | nil => simp at hb
  | cons x tail ih =>
    simp only [hullInterval, List.foldl_cons]
    rcases List.mem_cons.mp hb with rfl | htail
    · have h1 := hullInterval_contains_init
        ⟨min a.lo b.lo, max a.hi b.hi,
          le_trans (min_le_left _ _) (le_trans a.ordered (le_max_left _ _))⟩ tail
      exact ⟨le_trans h1.1 (min_le_right _ _), le_trans (le_max_right _ _) h1.2⟩
    · exact ih _ htail

/-- 区间包含保持相交性。 -/
theorem overlaps_of_contains {a b a' b' : Bar P}
    (ha : a'.contains a) (hb : b'.contains b) (hab : overlaps a b) :
    overlaps a' b' := by
  obtain ⟨h1, h2⟩ := overlaps_iff.mp hab
  exact overlaps_iff.mpr ⟨le_trans ha.1 (le_trans h1 hb.2), le_trans hb.1 (le_trans h2 ha.2)⟩

/-- `coarsen` 在合法范围内必返回 `some g`，且 `g.range` 包含窗口内每个段的值域。 -/
theorem coarsen_some_and_contains (xs : List (Seg P)) {i j : Nat}
    (hij : i < j) (hj : j ≤ xs.length) :
    ∃ g : Seg P, BlockRule.coarsen xs i j .firstSegment = some g ∧
      ∀ k (_ : i ≤ k) (_ : k < j),
        g.range.contains (xs[k]'(by omega)).range := by
  have hne : xs.extract i j ≠ [] := by
    intro h
    have hl := congrArg List.length h
    rw [length_extract_eq] at hl
    simp at hl
    omega
  unfold BlockRule.coarsen
  simp only [hij, hj, and_self, ↓reduceIte]
  cases he : xs.extract i j with
  | nil => exact (hne he).elim
  | cons a tail =>
    refine ⟨_, rfl, ?_⟩
    intro k hk hkj
    have hidx : k - i < (xs.extract i j).length := by
      rw [length_extract_eq]; omega
    have hget : (xs.extract i j)[k - i]'hidx = xs[k]'(by omega) := by
      rw [getElem_extract_eq]
      congr 1; omega
    have hmem : xs[k]'(by omega) ∈ a :: tail := by
      rw [← he, ← hget]
      exact List.getElem_mem hidx
    rcases List.mem_cons.mp hmem with hfirst | htail
    · rw [hfirst]
      exact hullInterval_contains_init a.range (tail.map Seg.range)
    · exact hullInterval_contains_mem a.range (tail.map Seg.range) (List.mem_map_of_mem htail)

/-- 从 `Center.window? xs i j = some _` 拆出下标界、前三段成核及后续每段触核。 -/
theorem window?_some_iff_bounds (xs : List (Seg P)) (i j : Nat) :
    (Center.window? xs i j).isSome = true ↔
      ∃ (hij : i + 3 ≤ j) (hj : j ≤ xs.length),
        let a := xs[i]'(by omega)
        let b := xs[i + 1]'(by omega)
        let c := xs[i + 2]'(by omega)
        ∃ hseed : (seedBounds a b c).1 ≤ (seedBounds a b c).2,
          ∀ k (_ : i + 3 ≤ k) (_ : k < j),
            overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hseed⟩
              (xs[k]'(by omega)).range := by
  constructor
  · intro h
    unfold Center.window? at h
    by_cases hgt : j > xs.length
    · simp [hgt] at h
    · simp only [hgt, ↓reduceIte] at h
      cases he : xs.extract i j with
      | nil => simp [he] at h
      | cons a rest1 =>
        cases rest1 with
        | nil => simp [he] at h
        | cons b rest2 =>
          cases rest2 with
          | nil => simp [he] at h
          | cons c tail =>
            simp only [he] at h
            have hlen : (xs.extract i j).length = tail.length + 3 := by simp [he]
            rw [length_extract_eq] at hlen
            have hij : i + 3 ≤ j := by omega
            have hj : j ≤ xs.length := by omega
            have ha : a = xs[i]'(by omega) := by
              have h0 := congrArg (fun l => l[0]?) he
              rw [getElem?_extract_eq xs i j 0 (by omega), Nat.add_zero,
                  List.getElem?_eq_getElem (by omega)] at h0
              exact Option.some.inj h0.symm
            have hb : b = xs[i + 1]'(by omega) := by
              have h1 := congrArg (fun l => l[1]?) he
              rw [getElem?_extract_eq xs i j 1 (by omega),
                  List.getElem?_eq_getElem (by omega)] at h1
              exact Option.some.inj h1.symm
            have hc : c = xs[i + 2]'(by omega) := by
              have h2 := congrArg (fun l => l[2]?) he
              rw [getElem?_extract_eq xs i j 2 (by omega),
                  List.getElem?_eq_getElem (by omega)] at h2
              exact Option.some.inj h2.symm
            split at h
            · rename_i hseed
              split at h
              · rename_i hext
                refine ⟨hij, hj, ?_, ?_⟩
                · rwa [← ha, ← hb, ← hc]
                · intro k hk1 hk2
                  have hidx : k - i < (xs.extract i j).length := by
                    rw [length_extract_eq]; omega
                  have hget : (xs.extract i j)[k - i]'hidx = xs[k]'(by omega) := by
                    rw [getElem_extract_eq]; congr 1; omega
                  have hmem_tail : xs[k]'(by omega) ∈ tail := by
                    have hkm : k - i = (k - (i + 3)) + 3 := by omega
                    have hsub : k - (i + 3) < tail.length := by omega
                    have htail_get : (a :: b :: c :: tail)[k - i]'(by rw [← he]; exact hidx) =
                        tail[k - (i + 3)]'hsub := by
                      simp [hkm]
                    rw [← hget]
                    have hsame : (xs.extract i j)[k - i]'hidx =
                        (a :: b :: c :: tail)[k - i]'(by rw [← he]; exact hidx) := by
                      simp [he]
                    rw [hsame, htail_get]
                    exact List.getElem_mem hsub
                  have hcov := hext (xs[k]'(by omega)) hmem_tail
                  simpa only [← ha, ← hb, ← hc] using hcov
              · simp at h
            · simp at h
  · rintro ⟨hij, hj, hseed, hext⟩
    unfold Center.window?
    have hnotgt : ¬ (j > xs.length) := by omega
    simp only [hnotgt, ↓reduceIte]
    have hlen : 3 ≤ (xs.extract i j).length := by rw [length_extract_eq]; omega
    cases he : xs.extract i j with
    | nil => simp [he] at hlen
    | cons a rest1 =>
      cases rest1 with
      | nil => simp [he] at hlen
      | cons b rest2 =>
        cases rest2 with
        | nil => simp [he] at hlen
        | cons c tail =>
          have ha : a = xs[i]'(by omega) := by
            have h0 := congrArg (fun l => l[0]?) he
            rw [getElem?_extract_eq xs i j 0 (by omega), Nat.add_zero,
                List.getElem?_eq_getElem (by omega)] at h0
            exact Option.some.inj h0.symm
          have hb : b = xs[i + 1]'(by omega) := by
            have h1 := congrArg (fun l => l[1]?) he
            rw [getElem?_extract_eq xs i j 1 (by omega),
                List.getElem?_eq_getElem (by omega)] at h1
            exact Option.some.inj h1.symm
          have hc : c = xs[i + 2]'(by omega) := by
            have h2 := congrArg (fun l => l[2]?) he
            rw [getElem?_extract_eq xs i j 2 (by omega),
                List.getElem?_eq_getElem (by omega)] at h2
            exact Option.some.inj h2.symm
          have hseed' : (seedBounds a b c).1 ≤ (seedBounds a b c).2 := by
            simpa only [ha, hb, hc] using hseed
          have hext' : ∀ s ∈ tail, overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hseed'⟩ s.range := by
            intro s hs
            obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hs
            have hlen_eq : tail.length + 3 = j - i := by
              have hl := congrArg List.length he
              rw [length_extract_eq] at hl
              simp at hl
              omega
            have hk1 : i + 3 ≤ i + 3 + m := by omega
            have hk2 : i + 3 + m < j := by omega
            have hget_tail : tail[m]'hm = xs[i + 3 + m]'(by omega) := by
              have hidx : 3 + m < (xs.extract i j).length := by
                rw [length_extract_eq]; omega
              have h1 : (xs.extract i j)[3 + m]'hidx = xs[i + (3 + m)]'(by omega) := by
                rw [getElem_extract_eq]
              have h2 : (xs.extract i j)[3 + m]'hidx =
                  (a :: b :: c :: tail)[3 + m]'(by rw [← he]; exact hidx) := by
                simp [he]
              have h3 : (a :: b :: c :: tail)[3 + m]'(by rw [← he]; exact hidx) = tail[m]'hm := by
                simp [Nat.add_comm]
              rw [← h3, ← h2, h1]
              congr 1; omega
            rw [hget_tail]
            simpa only [ha, hb, hc] using hext (i + 3 + m) hk1 hk2
          simp only [hseed', ↓reduceDIte]
          split
          · rfl
          · contradiction

/-- 窗口前缀单调性：长窗口成枢蕴含任意长度 ≥ 3 的前缀窗口成枢。 -/
theorem window?_prefix {xs : List (Seg P)} {i j : Nat} (j' : Nat)
    (h : (Center.window? xs i j).isSome = true) (hlo : i + 3 ≤ j') (hhi : j' ≤ j) :
    (Center.window? xs i j').isSome = true := by
  obtain ⟨_, hj, hseed, hext⟩ := (window?_some_iff_bounds xs i j).mp h
  exact (window?_some_iff_bounds xs i j').mpr
    ⟨hlo, by omega, hseed, fun k hk1 hk2 => hext k hk1 (by omega)⟩

/-- `CanSeedCenter` 在界内的等价刻画。 -/
theorem canSeedCenter_eq_true_iff (xs : List (Seg P)) {k : Nat} (hk : k + 3 ≤ xs.length) :
    Center.CanSeedCenter xs k = true ↔
      (seedBounds (xs[k]'(by omega)) (xs[k + 1]'(by omega)) (xs[k + 2]'(by omega))).1 ≤
      (seedBounds (xs[k]'(by omega)) (xs[k + 1]'(by omega)) (xs[k + 2]'(by omega))).2 := by
  unfold Center.CanSeedCenter
  simp [List.getElem?_eq_getElem (show k < xs.length by omega),
        List.getElem?_eq_getElem (show k + 1 < xs.length by omega),
        List.getElem?_eq_getElem (show k + 2 < xs.length by omega)]

/-- 任意三段窗口成立等价于 `CanSeedCenter` 成立。 -/
theorem window?_three_iff_canSeedCenter (xs : List (Seg P)) (k : Nat) :
    (Center.window? xs k (k + 3)).isSome = true ↔ Center.CanSeedCenter xs k = true := by
  constructor
  · intro h
    obtain ⟨_, hk, hseed, _⟩ := (window?_some_iff_bounds xs k (k + 3)).mp h
    exact (canSeedCenter_eq_true_iff xs hk).mpr hseed
  · intro h
    unfold Center.CanSeedCenter at h
    by_cases hk : k + 3 ≤ xs.length
    · simp only [List.getElem?_eq_getElem (show k < xs.length by omega),
            List.getElem?_eq_getElem (show k + 1 < xs.length by omega),
            List.getElem?_eq_getElem (show k + 2 < xs.length by omega),
            decide_eq_true_eq] at h
      exact (window?_some_iff_bounds xs k (k + 3)).mpr ⟨le_refl _, hk, h, fun _ h1 h2 => by omega⟩
    · have hnone : xs[k + 2]? = none := List.getElem?_eq_none (by omega)
      simp [hnone] at h

/-- 窗口成立推出起点成核。 -/
theorem canSeedCenter_of_window? {xs : List (Seg P)} {i j : Nat}
    (h : (Center.window? xs i j).isSome = true) :
    Center.CanSeedCenter xs i = true := by
  obtain ⟨hij, _, _⟩ := (window?_some_iff_bounds xs i j).mp h
  exact (window?_three_iff_canSeedCenter xs i).mp (window?_prefix (i + 3) h (le_refl _) hij)

/-- 从顶点价位列表构造交替共端段列（用于见证）。 -/
def segsOfPrices (ps : List Nat) : List (Seg Nat) :=
  (ps.zip ps.tail).zipIdx.map fun ((a, b), i) =>
    ⟨if a < b then .up else .down,
     ⟨min a b, max a b, le_trans (min_le_left _ _) (le_max_left _ _)⟩,
     ⟨i, i + 1, by omega⟩⟩

end Helpers

/-! ## K1（算术） -/

section K1

/-- 把 `n` 段分成连续三组、每组奇数段且至少 3 段的合法长度三元组。 -/
def ValidTriSplit (n : Nat) (t : Nat × Nat × Nat) : Prop :=
  t.1 + t.2.1 + t.2.2 = n ∧ 3 ≤ t.1 ∧ 3 ≤ t.2.1 ∧ 3 ≤ t.2.2 ∧
    t.1 % 2 = 1 ∧ t.2.1 % 2 = 1 ∧ t.2.2 % 2 = 1

/-- 穷举全部合法三组切分的无重列表。 -/
def validTriSplits (n : Nat) : List (Nat × Nat × Nat) :=
  (List.range (n + 1)).flatMap fun a =>
    (List.range (n + 1)).flatMap fun b =>
      let c := n - a - b
      if a + b + c = n ∧ 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 then
        [(a, b, c)]
      else []

theorem mem_validTriSplits {n : Nat} {t : Nat × Nat × Nat} :
    t ∈ validTriSplits n ↔ ValidTriSplit n t := by
  rcases t with ⟨a, b, c⟩
  unfold validTriSplits ValidTriSplit
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨a', _, b', _, hmem⟩
    split at hmem
    · rename_i hc
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl, rfl⟩ := hmem
      exact hc
    · simp at hmem
  · rintro ⟨hsum, ha, hb, hc, hoa, hob, hoc⟩
    refine ⟨a, by omega, b, by omega, ?_⟩
    have hc_eq : n - a - b = c := by omega
    have hcond : a + b + (n - a - b) = n ∧ 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ n - a - b ∧
        a % 2 = 1 ∧ b % 2 = 1 ∧ (n - a - b) % 2 = 1 := by
      rw [hc_eq]; exact ⟨hsum, ha, hb, hc, hoa, hob, hoc⟩
    split
    · rw [hc_eq]; exact List.mem_singleton_self _
    · contradiction

theorem validTriSplits_nodup (n : Nat) : (validTriSplits n).Nodup := by
  unfold validTriSplits
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro a _
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro b _
      dsimp only
      split <;> simp
    · exact (List.nodup_range).pairwise_of_forall_ne fun b1 _ b2 _ hne t h1 h2 => by
        dsimp only at h1 h2
        split at h1 <;> split at h2 <;> simp_all
  · exact (List.nodup_range).pairwise_of_forall_ne fun a1 _ a2 _ hne t h1 h2 => by
      obtain ⟨b1, _, hb1⟩ := List.mem_flatMap.mp h1
      obtain ⟨b2, _, hb2⟩ := List.mem_flatMap.mp h2
      dsimp only at hb1 hb2
      split at hb1 <;> split at hb2 <;> simp_all

/-- K1(a)：`n < 9` 时无合法三分法。 -/
theorem k1_no_split_of_lt_nine {n : Nat} (hn : n < 9) :
    ¬ ∃ t, ValidTriSplit n t := by
  rintro ⟨⟨a, b, c⟩, hsum, ha, hb, hc, _⟩
  dsimp only at *
  omega

/-- K1(b)：`n` 为偶数时无合法三分法。 -/
theorem k1_no_split_of_even {n : Nat} (he : n % 2 = 0) :
    ¬ ∃ t, ValidTriSplit n t := by
  rintro ⟨⟨a, b, c⟩, hsum, _, _, _, hoa, hob, hoc⟩
  dsimp only at *
  omega

/-- K1(c)：`n = 9` 时恰有一种三分法 `(3, 3, 3)`。 -/
theorem k1_nine_unique (t : Nat × Nat × Nat) :
    ValidTriSplit 9 t ↔ t = (3, 3, 3) := by
  rcases t with ⟨a, b, c⟩
  unfold ValidTriSplit
  dsimp only
  constructor
  · rintro ⟨hsum, ha, hb, hc, _⟩
    have ha3 : a = 3 := by omega
    have hb3 : b = 3 := by omega
    have hc3 : c = 3 := by omega
    subst ha3; subst hb3; subst hc3
    rfl
  · rintro h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨rfl, le_refl 3, le_refl 3, le_refl 3, rfl, rfl, rfl⟩

theorem k1_validTriSplits_nine : validTriSplits 9 = [(3, 3, 3)] := by
  decide

/-- 把 `9 + 2m` 的三组切分直接参数化为 `x ∈ [0, m], y ∈ [0, m - x]`。 -/
private def paramTriSplits (m : Nat) : List (Nat × Nat × Nat) :=
  (List.range (m + 1)).flatMap fun x =>
    (List.range (m - x + 1)).map fun y =>
      (3 + 2 * x, 3 + 2 * y, 3 + 2 * (m - x - y))

private theorem nat_tri_step (k : Nat) :
    (k + 1) * (k + 2) / 2 + (k + 2) = (k + 2) * (k + 3) / 2 := by
  have hev : (k + 1) * (k + 2) % 2 = 0 := by
    by_cases h : k % 2 = 0
    · have hk : k + 2 = 2 * (k / 2 + 1) := by omega
      rw [hk, ← Nat.mul_assoc, Nat.mul_comm (k + 1) 2, Nat.mul_assoc]
      exact Nat.mul_mod_right 2 _
    · have hk : k + 1 = 2 * (k / 2 + 1) := by omega
      rw [hk, Nat.mul_assoc]
      exact Nat.mul_mod_right 2 _
  have hmul : (k + 2) * (k + 3) = (k + 1) * (k + 2) + 2 * (k + 2) := by
    calc (k + 2) * (k + 3) = (k + 2) * ((k + 1) + 2) := by rfl
      _ = (k + 2) * (k + 1) + (k + 2) * 2 := Nat.mul_add _ _ _
      _ = (k + 1) * (k + 2) + 2 * (k + 2) := by
          rw [Nat.mul_comm (k + 2) (k + 1), Nat.mul_comm (k + 2) 2]
  rw [hmul]
  omega

private theorem paramTriSplits_length (m : Nat) :
    (paramTriSplits m).length = (m + 1) * (m + 2) / 2 := by
  unfold paramTriSplits
  have hsum :
      ((List.range (m + 1)).map (fun x => m - x + 1)).sum = (m + 1) * (m + 2) / 2 := by
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.sub_self,
        Nat.zero_add, Nat.add_zero]
      have hshift :
          ((List.range (k + 1)).map (fun x => k + 1 - x + 1)) =
            (List.range (k + 1)).map (fun x => (k - x + 1) + 1) := by
        refine List.map_congr_left fun x hx => ?_
        have hx' := List.mem_range.mp hx
        omega
      rw [hshift]
      have hplus :
          ∀ l : List Nat, (l.map (· + 1)).sum = l.sum + l.length := by
        intro l
        induction l with
        | nil => simp
        | cons u us ihl => simp [ihl]; omega
      have hcomp :
          (List.range (k + 1)).map (fun x => (k - x + 1) + 1) =
            ((List.range (k + 1)).map (fun x => k - x + 1)).map (· + 1) := by
        rw [List.map_map]; rfl
      rw [hcomp, hplus, ih, List.length_map, List.length_range]
      have hstep := nat_tri_step k
      omega
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_range]
  exact hsum

private theorem paramTriSplits_nodup (m : Nat) : (paramTriSplits m).Nodup := by
  unfold paramTriSplits
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro x _
    exact (List.nodup_range).map fun y1 y2 h => by
      simp only [Prod.mk.injEq] at h
      omega
  · exact (List.nodup_range).pairwise_of_forall_ne fun x1 _ x2 _ hne t h1 h2 => by
      simp only [List.mem_map] at h1 h2
      obtain ⟨y1, _, rfl⟩ := h1
      obtain ⟨y2, _, h2⟩ := h2
      simp only [Prod.mk.injEq] at h2
      omega

private theorem mem_paramTriSplits (m : Nat) {t : Nat × Nat × Nat} :
    t ∈ paramTriSplits m ↔ ValidTriSplit (9 + 2 * m) t := by
  rcases t with ⟨a, b, c⟩
  unfold paramTriSplits ValidTriSplit
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x, hx, y, hy, heq⟩
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨hsum, ha, hb, hc, hoa, hob, hoc⟩
    refine ⟨(a - 3) / 2, by omega, (b - 3) / 2, by omega, ?_⟩
    simp only [Prod.mk.injEq]
    omega

/-- K1(d)：`n = 9 + 2m` 时恰有 `(m + 1) * (m + 2) / 2` 种合法三分法。 -/
theorem k1_card (m : Nat) :
    (validTriSplits (9 + 2 * m)).length = (m + 1) * (m + 2) / 2 := by
  have hperm : (validTriSplits (9 + 2 * m)).Perm (paramTriSplits m) :=
    (List.perm_ext_iff_of_nodup (validTriSplits_nodup _) (paramTriSplits_nodup m)).mpr fun t =>
      (mem_validTriSplits).trans (mem_paramTriSplits m).symm
  rw [hperm.length_eq, paramTriSplits_length]

/-- K1 总结论：9 是唯一「能分且分法唯一」的段数（长度版）。 -/
theorem k1_unique_iff_nine_length (n : Nat) :
    (validTriSplits n).length = 1 ↔ n = 9 := by
  constructor
  · intro hlen
    by_cases hlt : n < 9
    · have hempty : validTriSplits n = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro t ht
        exact k1_no_split_of_lt_nine hlt ⟨t, mem_validTriSplits.mp ht⟩
      simp [hempty] at hlen
    · by_cases he : n % 2 = 0
      · have hempty : validTriSplits n = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro t ht
          exact k1_no_split_of_even he ⟨t, mem_validTriSplits.mp ht⟩
        simp [hempty] at hlen
      · have hm : n = 9 + 2 * ((n - 9) / 2) := by omega
        rw [hm, k1_card] at hlen
        generalize hmd : (n - 9) / 2 = m at hlen hm
        cases m with
        | zero => omega
        | succ m' =>
          have hge : 6 ≤ (m' + 1 + 1) * (m' + 1 + 2) := by
            calc 6 = 2 * 3 := rfl
              _ ≤ (m' + 2) * (m' + 3) := Nat.mul_le_mul (by omega) (by omega)
          omega
  · rintro rfl
    rw [k1_validTriSplits_nine]
    rfl

/-- K1 总结论：9 是唯一「能分且分法唯一」的段数（一阶存在唯一版）。 -/
theorem k1_existsUnique_iff_nine (n : Nat) :
    (∃! t, ValidTriSplit n t) ↔ n = 9 := by
  constructor
  · rintro ⟨t, ht, huniq⟩
    have hlen : (validTriSplits n).length = 1 := by
      have hsub : validTriSplits n = [t] := by
        cases hl : validTriSplits n with
        | nil =>
          have hm : t ∈ validTriSplits n := mem_validTriSplits.mpr ht
          simp [hl] at hm
        | cons x xs =>
          have hx : x = t := huniq x (mem_validTriSplits.mp (by simp [hl]))
          subst hx
          cases xs with
          | nil => rfl
          | cons y ys =>
            have hy : y = x := huniq y (mem_validTriSplits.mp (by simp [hl]))
            subst hy
            have hnd := validTriSplits_nodup n
            rw [hl] at hnd
            simp at hnd
      simp [hsub]
    exact (k1_unique_iff_nine_length n).mp hlen
  · rintro rfl
    exact ⟨(3, 3, 3), (k1_nine_unique (3, 3, 3)).mpr rfl, fun t ht => (k1_nine_unique t).mp ht⟩

end K1

/-! ## K2（底层冗余） -/

section K2

variable {P : Type _} [LinearOrder P]

/-- 通用引理：在 `Zigzag P` 上，只要长窗口 `i..i+a+b+c` 成枢（`a ≥ 3, b ≥ 1, c ≥ 1`），
把 `[i, i+a), [i+a, i+a+b), [i+a+b, i+a+b+c)` 各自粗化后，三凸包必有公共交。 -/
theorem zigzag_window_triHulls_overlap (z : Zigzag P) {i a b c : Nat}
    (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hw : (Center.window? z.val.items i (i + a + b + c)).isSome = true) :
    match BlockRule.coarsen z.val.items i (i + a) .firstSegment,
          BlockRule.coarsen z.val.items (i + a) (i + a + b) .firstSegment,
          BlockRule.coarsen z.val.items (i + a + b) (i + a + b + c) .firstSegment with
    | some g1, some g2, some g3 => overlapsList g1.range [g2.range, g3.range]
    | _, _, _ => False := by
  obtain ⟨_, hlen, hseed, hext⟩ := (window?_some_iff_bounds z.val.items i (i + a + b + c)).mp hw
  obtain ⟨g1, hg1, hc1⟩ := coarsen_some_and_contains z.val.items (i := i) (j := i + a) (by omega) (by omega)
  obtain ⟨g2, hg2, hc2⟩ := coarsen_some_and_contains z.val.items (i := i + a) (j := i + a + b) (by omega) (by omega)
  obtain ⟨g3, hg3, hc3⟩ := coarsen_some_and_contains z.val.items (i := i + a + b) (j := i + a + b + c) (by omega) (by omega)
  rw [hg1, hg2, hg3]
  have h12 : overlaps g1.range g2.range := by
    have hadj := zigzag_adj_overlaps z (k := i + a - 1) (by omega)
    have hidx : i + a - 1 + 1 = i + a := by omega
    have h1 := hc1 (i + a - 1) (by omega) (by omega)
    have h2 := hc2 (i + a) (by omega) (by omega)
    have hadj' : overlaps (z.val.items[i + a - 1]'(by omega)).range (z.val.items[i + a]'(by omega)).range := by
      simpa only [hidx] using hadj
    exact overlaps_of_contains h1 h2 hadj'
  have h23 : overlaps g2.range g3.range := by
    have hadj := zigzag_adj_overlaps z (k := i + a + b - 1) (by omega)
    have hidx : i + a + b - 1 + 1 = i + a + b := by omega
    have h2 := hc2 (i + a + b - 1) (by omega) (by omega)
    have h3 := hc3 (i + a + b) (by omega) (by omega)
    have hadj' : overlaps (z.val.items[i + a + b - 1]'(by omega)).range (z.val.items[i + a + b]'(by omega)).range := by
      simpa only [hidx] using hadj
    exact overlaps_of_contains h2 h3 hadj'
  have h13 : overlaps g1.range g3.range := by
    set s0 := z.val.items[i]'(by omega)
    set s1 := z.val.items[i + 1]'(by omega)
    set s2 := z.val.items[i + 2]'(by omega)
    set core : Bar P := ⟨(seedBounds s0 s1 s2).1, (seedBounds s0 s1 s2).2, hseed⟩
    have hcore_in_g1 : g1.range.contains core := by
      have hs0 := hc1 i (by omega) (by omega)
      refine ⟨?_, ?_⟩
      · exact le_trans hs0.1 (le_trans (le_max_left _ _) (le_max_left _ _))
      · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) hs0.2
    have htouch : overlaps core (z.val.items[i + a + b]'(by omega)).range :=
      hext (i + a + b) (by omega) (by omega)
    have h3 := hc3 (i + a + b) (by omega) (by omega)
    exact overlaps_of_contains hcore_in_g1 h3 htouch
  exact overlapsList_three_of_pairwise h12 h23 h13

/-- K2 核心：在 `Zigzag P` 上，`Center.window? z.val.items i (i + 9)` 成立蕴含三个三段凸包有公共交。 -/
theorem k2_zigzag_window9_imp_overlaps (z : Zigzag P) (i : Nat)
    (hw : (Center.window? z.val.items i (i + 9)).isSome = true) :
    match BlockRule.coarsen z.val.items i (i + 3) .firstSegment,
          BlockRule.coarsen z.val.items (i + 3) (i + 6) .firstSegment,
          BlockRule.coarsen z.val.items (i + 6) (i + 9) .firstSegment with
    | some a, some b, some c => overlapsList a.range [b.range, c.range]
    | _, _, _ => False := by
  have h := zigzag_window_triHulls_overlap z (i := i) (a := 3) (b := 3) (c := 3)
    (by omega) (by omega) (by omega) (by simpa [Nat.add_assoc] using hw)
  simpa [Nat.add_assoc] using h

/-- K2 等价形态：在 `Zigzag P` 上，`nineAt` 的第二个条件完全冗余。 -/
theorem k2_zigzag_nineAt_eq_window9 (z : Zigzag P) (i : Nat) :
    nineAt z.val.items i = (Center.window? z.val.items i (i + 9)).isSome := by
  unfold nineAt
  cases hw : (Center.window? z.val.items i (i + 9)).isSome with
  | false => rfl
  | true =>
    have hov := k2_zigzag_window9_imp_overlaps z i hw
    simp only [Bool.true_and]
    cases h1 : BlockRule.coarsen z.val.items i (i + 3) .firstSegment with
    | none => simp [h1] at hov
    | some a =>
      cases h2 : BlockRule.coarsen z.val.items (i + 3) (i + 6) .firstSegment with
      | none => simp [h1, h2] at hov
      | some b =>
        cases h3 : BlockRule.coarsen z.val.items (i + 6) (i + 9) .firstSegment with
        | none => simp [h1, h2, h3] at hov
        | some c =>
          simp only [h1, h2, h3] at hov
          exact decide_eq_true hov

/-- K2 反例见证的段列：方向严格交替（合法 `AltSeq Nat`）但不共端。
前 3 段为 `[0, 2]`（核 `[0, 2]`），中 3 段为 `[2, 3]`（均触核），后 3 段为 `[0, 1]`（均触核）；
三组凸包 `[0,2], [2,3], [0,1]` 无公共交。 -/
def nonZigzagWitnessItems : List (Seg Nat) :=
  [ ⟨.up,   ⟨0, 2, by omega⟩, ⟨0, 1, by omega⟩⟩
  , ⟨.down, ⟨0, 2, by omega⟩, ⟨1, 2, by omega⟩⟩
  , ⟨.up,   ⟨0, 2, by omega⟩, ⟨2, 3, by omega⟩⟩
  , ⟨.down, ⟨2, 3, by omega⟩, ⟨3, 4, by omega⟩⟩
  , ⟨.up,   ⟨2, 3, by omega⟩, ⟨4, 5, by omega⟩⟩
  , ⟨.down, ⟨2, 3, by omega⟩, ⟨5, 6, by omega⟩⟩
  , ⟨.up,   ⟨0, 1, by omega⟩, ⟨6, 7, by omega⟩⟩
  , ⟨.down, ⟨0, 1, by omega⟩, ⟨7, 8, by omega⟩⟩
  , ⟨.up,   ⟨0, 1, by omega⟩, ⟨8, 9, by omega⟩⟩ ]

def nonZigzagWitness : AltSeq Nat :=
  ⟨nonZigzagWitnessItems, by decide⟩

/-- K2 内核验证反例：不共端的 `AltSeq Nat` 上，九段窗口成立但 `nineAt` 为假。 -/
theorem k2_nonZigzag_counterexample :
    (Center.window? nonZigzagWitness.items 0 9).isSome = true ∧
      nineAt nonZigzagWitness.items 0 = false := by
  decide

end K2

/-! ## K3（相邻引理与中间组） -/

section K3

variable {P : Type _} [LinearOrder P]

/-- `Zigzag` 上任意连续三段的 `seedBounds` 恰好等于第一、三段的交界 `(max a.lo c.lo, min a.hi c.hi)`。 -/
theorem zigzag_seedBounds_eq (z : Zigzag P) {k : Nat} (hk : k + 3 ≤ z.val.items.length) :
    seedBounds (z.val.items[k]'(by omega)) (z.val.items[k + 1]'(by omega)) (z.val.items[k + 2]'(by omega)) =
      (max (z.val.items[k]'(by omega)).range.lo (z.val.items[k + 2]'(by omega)).range.lo,
       min (z.val.items[k]'(by omega)).range.hi (z.val.items[k + 2]'(by omega)).range.hi) := by
  have hd01 := zigzag_adj_dir_ne z (k := k) (by omega)
  have hd12 := zigzag_adj_dir_ne z (k := k + 1) (by omega)
  have he01 := zigzag_adj_end_eq_start z (k := k) (by omega)
  have he12 := zigzag_adj_end_eq_start z (k := k + 1) (by omega)
  set a := z.val.items[k]'(by omega)
  set b := z.val.items[k + 1]'(by omega)
  set c := z.val.items[k + 2]'(by omega)
  have he12' : b.zigEnd = c.zigStart := he12
  cases ha : a.dir <;> cases hb : b.dir <;> cases hc : c.dir
  · exact (hd01 (ha.trans hb.symm)).elim
  · exact (hd01 (ha.trans hb.symm)).elim
  · simp only [Seg.zigEnd, Seg.zigStart, ha, hb, hc] at he01 he12'
    unfold seedBounds
    rw [← he01, he12', min_self, max_assoc, max_self]
  · exact (hd12 (hb.trans hc.symm)).elim
  · exact (hd12 (hb.trans hc.symm)).elim
  · simp only [Seg.zigEnd, Seg.zigStart, ha, hb, hc] at he01 he12'
    unfold seedBounds
    rw [← he01, he12', max_self, min_assoc, min_self]
  · exact (hd01 (ha.trans hb.symm)).elim
  · exact (hd01 (ha.trans hb.symm)).elim

/-- K3(a) 正向版：`Zigzag` 上连续三段成核当且仅当第一、三段区间相交。 -/
theorem k3a_zigzag_canSeedCenter_iff_overlaps (z : Zigzag P) {k : Nat}
    (hk : k + 3 ≤ z.val.items.length) :
    Center.CanSeedCenter z.val.items k = true ↔
      overlaps (z.val.items[k]'(by omega)).range (z.val.items[k + 2]'(by omega)).range := by
  rw [canSeedCenter_eq_true_iff z.val.items hk, zigzag_seedBounds_eq z hk]

/-- K3(a)：`Zigzag` 上连续三段不成核当且仅当第一、三段区间不相交。 -/
theorem k3a_zigzag_not_canSeedCenter_iff (z : Zigzag P) {k : Nat}
    (hk : k + 3 ≤ z.val.items.length) :
    Center.CanSeedCenter z.val.items k = false ↔
      ¬ overlaps (z.val.items[k]'(by omega)).range (z.val.items[k + 2]'(by omega)).range := by
  rw [Bool.eq_false_iff, ne_eq, k3a_zigzag_canSeedCenter_iff_overlaps z hk]

/-- 辅助刻画：`Zigzag` 上不成核时的精确单边严格不等式。 -/
theorem zigzag_not_canSeed_strict (z : Zigzag P) {k : Nat}
    (hk : k + 3 ≤ z.val.items.length) (hno : Center.CanSeedCenter z.val.items k = false) :
    let a := z.val.items[k]'(by omega)
    let c := z.val.items[k + 2]'(by omega)
    (a.dir = .up → c.range.hi < a.range.lo) ∧
    (a.dir = .down → a.range.hi < c.range.lo) := by
  have hnov : ¬ overlaps (z.val.items[k]'(by omega)).range (z.val.items[k + 2]'(by omega)).range :=
    (k3a_zigzag_not_canSeedCenter_iff z hk).mp hno
  have hd01 := zigzag_adj_dir_ne z (k := k) (by omega)
  have hd12 := zigzag_adj_dir_ne z (k := k + 1) (by omega)
  have he01 := zigzag_adj_end_eq_start z (k := k) (by omega)
  have he12 := zigzag_adj_end_eq_start z (k := k + 1) (by omega)
  set a := z.val.items[k]'(by omega)
  set b := z.val.items[k + 1]'(by omega)
  set c := z.val.items[k + 2]'(by omega)
  have he12' : b.zigEnd = c.zigStart := he12
  rw [overlaps_iff] at hnov
  have hgap : a.range.hi < c.range.lo ∨ c.range.hi < a.range.lo := by
    by_contra h
    push Not at h
    exact hnov ⟨h.2, h.1⟩
  constructor
  · intro ha
    cases hb : b.dir
    · exact (hd01 (ha.trans hb.symm)).elim
    · cases hc : c.dir
      · simp only [Seg.zigEnd, Seg.zigStart, ha, hb, hc] at he01 he12'
        rcases hgap with h1 | h2
        · have : b.range.hi < b.range.lo := by rw [← he01, he12']; exact h1
          exact (not_lt_of_ge b.range.ordered this).elim
        · exact h2
      · exact (hd12 (hb.trans hc.symm)).elim
  · intro ha
    cases hb : b.dir
    · cases hc : c.dir
      · exact (hd12 (hb.trans hc.symm)).elim
      · simp only [Seg.zigEnd, Seg.zigStart, ha, hb, hc] at he01 he12'
        rcases hgap with h1 | h2
        · exact h1
        · have : b.range.hi < b.range.lo := by rw [he12', ← he01]; exact h2
          exact (not_lt_of_ge b.range.ordered this).elim
    · exact (hd01 (ha.trans hb.symm)).elim

/-- K3(b)：`Zigzag` 上位置 `k` 不成核（且 `k + 4 ≤ len`）则位置 `k + 1` 必成核。 -/
theorem k3b_zigzag_next_canSeedCenter_of_not (z : Zigzag P) {k : Nat}
    (hk : k + 4 ≤ z.val.items.length) (hno : Center.CanSeedCenter z.val.items k = false) :
    Center.CanSeedCenter z.val.items (k + 1) = true := by
  rw [k3a_zigzag_canSeedCenter_iff_overlaps z (by omega), overlaps_iff]
  have hstrict := zigzag_not_canSeed_strict z (by omega) hno
  have hd01 := zigzag_adj_dir_ne z (k := k) (by omega)
  have hd12 := zigzag_adj_dir_ne z (k := k + 1) (by omega)
  have hd23 := zigzag_adj_dir_ne z (k := k + 2) (by omega)
  have he01 := zigzag_adj_end_eq_start z (k := k) (by omega)
  have he12 := zigzag_adj_end_eq_start z (k := k + 1) (by omega)
  have he23 := zigzag_adj_end_eq_start z (k := k + 2) (by omega)
  set a := z.val.items[k]'(by omega)
  set b := z.val.items[k + 1]'(by omega)
  set c := z.val.items[k + 2]'(by omega)
  set d := z.val.items[k + 3]'(by omega)
  have he12' : b.zigEnd = c.zigStart := he12
  have he23' : c.zigEnd = d.zigStart := he23
  cases ha : a.dir
  · cases hb : b.dir
    · exact (hd01 (ha.trans hb.symm)).elim
    · cases hc : c.dir
      · cases hd : d.dir
        · exact (hd23 (hc.trans hd.symm)).elim
        · -- up, down, up, down: a.hi = b.hi, b.lo = c.lo, c.hi = d.hi, c.hi < a.lo
          have hlt : c.range.hi < a.range.lo := hstrict.1 ha
          simp only [Seg.zigEnd, Seg.zigStart, ha, hb, hc, hd] at he01 he12' he23'
          refine ⟨?_, ?_⟩
          · rw [he12', ← he23']; exact c.range.ordered
          · calc d.range.lo ≤ d.range.hi := d.range.ordered
              _ = c.range.hi := he23'.symm
              _ ≤ a.range.lo := le_of_lt hlt
              _ ≤ a.range.hi := a.range.ordered
              _ = b.range.hi := he01
      · exact (hd12 (hb.trans hc.symm)).elim
  · cases hb : b.dir
    · cases hc : c.dir
      · exact (hd12 (hb.trans hc.symm)).elim
      · cases hd : d.dir
        · -- down, up, down, up: a.lo = b.lo, b.hi = c.hi, c.lo = d.lo, a.hi < c.lo
          have hlt : a.range.hi < c.range.lo := hstrict.2 ha
          simp only [Seg.zigEnd, Seg.zigStart, ha, hb, hc, hd] at he01 he12' he23'
          refine ⟨?_, ?_⟩
          · calc b.range.lo = a.range.lo := he01.symm
              _ ≤ a.range.hi := a.range.ordered
              _ ≤ c.range.lo := le_of_lt hlt
              _ = d.range.lo := he23'
              _ ≤ d.range.hi := d.range.ordered
          · rw [← he23', he12']; exact c.range.ordered
        · exact (hd23 (hc.trans hd.symm)).elim
    · exact (hd01 (ha.trans hb.symm)).elim

/-- K3(c) 加强版：`Zigzag` 上六段窗口成立即保证中间组（位置 `i + 3`）成核。 -/
theorem k3c_zigzag_mid_canSeedCenter_of_window6 (z : Zigzag P) {i : Nat}
    (hw : (Center.window? z.val.items i (i + 6)).isSome = true) :
    Center.CanSeedCenter z.val.items (i + 3) = true := by
  obtain ⟨_, hlen, hseed, hext⟩ := (window?_some_iff_bounds z.val.items i (i + 6)).mp hw
  by_contra hfalse
  have hno : Center.CanSeedCenter z.val.items (i + 3) = false := Bool.eq_false_iff.mpr hfalse
  have hstrict := zigzag_not_canSeed_strict z (k := i + 3) (by omega) hno
  have hd23 := zigzag_adj_dir_ne z (k := i + 2) (by omega)
  have he23 := zigzag_adj_end_eq_start z (k := i + 2) (by omega)
  set s0 := z.val.items[i]'(by omega)
  set s1 := z.val.items[i + 1]'(by omega)
  set s2 := z.val.items[i + 2]'(by omega)
  set s3 := z.val.items[i + 3]'(by omega)
  set s5 := z.val.items[i + 5]'(by omega)
  have htouch5 := overlaps_iff.mp (hext (i + 5) (by omega) (by omega))
  cases hs2 : s2.dir <;> cases hs3 : s3.dir
  · exact (hd23 (hs2.trans hs3.symm)).elim
  · -- s2 = up, s3 = down => s2.hi = s3.hi; hstrict gives s3.hi < s5.lo
    have hlt : s3.range.hi < s5.range.lo := hstrict.2 hs3
    simp only [Seg.zigEnd, Seg.zigStart, hs2, hs3] at he23
    have hle : s5.range.lo ≤ s2.range.hi :=
      le_trans htouch5.2 (min_le_right _ _)
    rw [he23] at hle
    exact not_lt_of_ge hle hlt
  · -- s2 = down, s3 = up => s2.lo = s3.lo; hstrict gives s5.hi < s3.lo
    have hlt : s5.range.hi < s3.range.lo := hstrict.1 hs3
    simp only [Seg.zigEnd, Seg.zigStart, hs2, hs3] at he23
    have hle : s2.range.lo ≤ s5.range.hi :=
      le_trans (le_max_right _ _) htouch5.1
    rw [he23] at hle
    exact not_lt_of_ge hle hlt
  · exact (hd23 (hs2.trans hs3.symm)).elim

/-- K3(c)：`Zigzag` 上九段窗口成立时，中间一组（位置 `i + 3`）必成核。 -/
theorem k3c_zigzag_mid_canSeedCenter_of_window9 (z : Zigzag P) {i : Nat}
    (hw : (Center.window? z.val.items i (i + 9)).isSome = true) :
    Center.CanSeedCenter z.val.items (i + 3) = true :=
  k3c_zigzag_mid_canSeedCenter_of_window6 z (window?_prefix (i + 6) hw (by omega) (by omega))

/-- K3(d) 见证：顶点价位 `[0,2,0,2,0,3,2,3,0,1]` 构成合法 `Zigzag Nat`。 -/
def k3dWitness : Zigzag Nat :=
  ⟨⟨segsOfPrices [0, 2, 0, 2, 0, 3, 2, 3, 0, 1], by decide⟩, by decide⟩

/-- K3(d) 内核验证：九段窗口成立（且 `nineAt` 成立），但最后一组（位置 6）不成核。 -/
theorem k3d_last_group_not_seed_witness :
    (Center.window? k3dWitness.val.items 0 9).isSome = true ∧
      nineAt k3dWitness.val.items 0 = true ∧
      Center.CanSeedCenter k3dWitness.val.items 3 = true ∧
      Center.CanSeedCenter k3dWitness.val.items 6 = false := by
  decide

end K3

/-! ## K4（九或十一：证伪原陈述、给出无界反例族、解释 0..4 鸽巢、并证两条修正定理） -/

section K4

variable {P : Type _} [LinearOrder P]

/-- 组内存在连续三段成核（对齐 `Rule.lean` 的 `seeded` 接口律）。 -/
def hasSeedIn (xs : List (Seg P)) (l r : Nat) : Bool :=
  decide (l + 3 ≤ r) &&
    (List.range (r - l - 2)).any (fun d => Center.CanSeedCenter xs (l + d))

theorem hasSeedIn_eq_true_iff (xs : List (Seg P)) (l r : Nat) :
    hasSeedIn xs l r = true ↔
      ∃ k, l ≤ k ∧ k + 3 ≤ r ∧ Center.CanSeedCenter xs k = true := by
  unfold hasSeedIn
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨hlr, d, hd, hseed⟩
    exact ⟨l + d, by omega, by omega, hseed⟩
  · rintro ⟨k, hk1, hk2, hseed⟩
    exact ⟨by omega, k - l, by omega, by rwa [show l + (k - l) = k by omega]⟩

/-- 三块各自 `coarsen` 后的凸包有公共交。 -/
def triHullsOverlap (xs : List (Seg P)) (i a b c : Nat) : Bool :=
  let dir := CoarseDirPolicy.firstSegment
  match BlockRule.coarsen xs i (i + a) dir,
        BlockRule.coarsen xs (i + a) (i + a + b) dir,
        BlockRule.coarsen xs (i + a + b) (i + a + b + c) dir with
  | some g1, some g2, some g3 => decide (overlapsList g1.range [g2.range, g3.range])
  | _, _, _ => false

/-- K4 正向半条：九段窗口成立时，`(3,3,3)` 每组前三段成核当且仅当位置 `i + 6` 成核。 -/
theorem k4_nine_tri333_iff_pos6 (z : Zigzag P) {i : Nat}
    (hw : (Center.window? z.val.items i (i + 9)).isSome = true) :
    (Center.CanSeedCenter z.val.items i = true ∧
     Center.CanSeedCenter z.val.items (i + 3) = true ∧
     Center.CanSeedCenter z.val.items (i + 6) = true ∧
     triHullsOverlap z.val.items i 3 3 3 = true) ↔
    Center.CanSeedCenter z.val.items (i + 6) = true := by
  constructor
  · intro h; exact h.2.2.1
  · intro h6
    refine ⟨canSeedCenter_of_window? hw, k3c_zigzag_mid_canSeedCenter_of_window9 z hw, h6, ?_⟩
    have hov := k2_zigzag_window9_imp_overlaps z i hw
    unfold triHullsOverlap
    simp only [Nat.add_assoc]
    cases h1 : BlockRule.coarsen z.val.items i (i + 3) .firstSegment with
    | none => simp [h1] at hov
    | some g1 =>
      cases h2 : BlockRule.coarsen z.val.items (i + 3) (i + 6) .firstSegment with
      | none => simp [h1, h2] at hov
      | some g2 =>
        cases h3 : BlockRule.coarsen z.val.items (i + 6) (i + 9) .firstSegment with
        | none => simp [h1, h2, h3] at hov
        | some g3 =>
          simp only [h1, h2, h3] at hov
          exact decide_eq_true hov

/-- K4 原陈述的反例见证：价位 0 至 5 的 11 段严格交替共端链 `[0,5,0,5,0,5,4,5,2,3,0,1]`。 -/
def k4Counterexample : Zigzag Nat :=
  ⟨⟨segsOfPrices [0, 5, 0, 5, 0, 5, 4, 5, 2, 3, 0, 1], by decide⟩, by decide⟩

/-- K4 原陈述被否定（内核验证）：11 段窗口成立，但位置 6 与位置 8 均不成核，
因此 `(3,3,3)` 与 `(3,5,3)` 皆不能使每组前三段成核（实则全部长 ≤ 11 的奇数三分法皆失败）。 -/
theorem k4_original_refuted :
    (Center.window? k4Counterexample.val.items 0 11).isSome = true ∧
      Center.CanSeedCenter k4Counterexample.val.items 6 = false ∧
      Center.CanSeedCenter k4Counterexample.val.items 8 = false := by
  decide

/-- 推论：在 `k4Counterexample` 上，对任意 `n ≤ 11` 与任意奇数三分法 `ValidTriSplit n (a,b,c)`，
第三组起点 `a + b` 均不成核。 -/
theorem k4_counterexample_no_odd_head_split :
    ∀ n ≤ 11, ∀ a b c, ValidTriSplit n (a, b, c) →
      Center.CanSeedCenter k4Counterexample.val.items (a + b) = false := by
  intro n hn a b c hsp
  rcases hsp with ⟨hsum, ha, hb, hc, hoa, hob, hoc⟩
  dsimp only at *
  have hab : a + b = 6 ∨ a + b = 8 := by omega
  rcases hab with h6 | h8
  · rw [h6]; exact k4_original_refuted.2.1
  · rw [h8]; exact k4_original_refuted.2.2

/-- 一般长度 `9 + 2*m` 的下楼梯反例族：顶点价位在 `0 .. 2*m + 3`。 -/
def staircaseSeg (m i : Nat) : Seg Nat :=
  if i < 5 then
    if i % 2 = 0 then
      ⟨.up,   ⟨0, 2 * m + 3, by omega⟩, ⟨i, i + 1, by omega⟩⟩
    else
      ⟨.down, ⟨0, 2 * m + 3, by omega⟩, ⟨i, i + 1, by omega⟩⟩
  else if i = 5 then
    ⟨.down, ⟨2 * m + 2, 2 * m + 3, by omega⟩, ⟨5, 6, by omega⟩⟩
  else if i % 2 = 0 then
    ⟨.up,   ⟨2 * m + 2 - 2 * ((i - 6) / 2), 2 * m + 3 - 2 * ((i - 6) / 2), by omega⟩, ⟨i, i + 1, by omega⟩⟩
  else
    ⟨.down, ⟨2 * m - 2 * ((i - 6) / 2), 2 * m + 3 - 2 * ((i - 6) / 2), by omega⟩, ⟨i, i + 1, by omega⟩⟩

def staircaseItems (m : Nat) : List (Seg Nat) :=
  (List.range (9 + 2 * m)).map (staircaseSeg m)

private theorem staircase_dir (m i : Nat) :
    (staircaseSeg m i).dir = if i % 2 = 0 then .up else .down := by
  unfold staircaseSeg
  split_ifs <;> first | rfl | omega

private theorem staircase_alt (m : Nat) :
    (staircaseItems m).IsChain (fun a b => a.dir ≠ b.dir) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [staircaseItems, List.length_map, List.length_range] at hi
  simp only [staircaseItems, List.getElem_map, List.getElem_range, staircase_dir]
  split_ifs <;> first | decide | omega

private theorem staircase_zig (m : Nat) :
    ∀ p ∈ (staircaseItems m).zip (staircaseItems m).tail, p.1.zigEnd = p.2.zigStart := by
  intro p hp
  obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hp
  simp only [List.length_zip, List.length_tail, staircaseItems, List.length_map, List.length_range] at hk
  have hk_lt : k + 1 < 9 + 2 * m := by omega
  have hget : p = (staircaseSeg m k, staircaseSeg m (k + 1)) := by
    rw [← heq]
    simp [staircaseItems, List.getElem_zip, List.getElem_tail]
  rw [hget]
  by_cases h0 : k < 4
  · unfold staircaseSeg Seg.zigEnd Seg.zigStart
    have h1 : k < 5 := by omega
    have h2 : k + 1 < 5 := by omega
    simp only [h1, h2, ↓reduceIte]
    split_ifs <;> first | rfl | omega
  · by_cases h4 : k = 4
    · subst h4
      simp [staircaseSeg, Seg.zigEnd, Seg.zigStart]
    · by_cases h5 : k = 5
      · subst h5
        simp [staircaseSeg, Seg.zigEnd, Seg.zigStart]
      · have hn1 : ¬ k < 5 := by omega
        have hn2 : ¬ k = 5 := by omega
        have hn3 : ¬ k + 1 < 5 := by omega
        have hn4 : ¬ k + 1 = 5 := by omega
        unfold staircaseSeg Seg.zigEnd Seg.zigStart
        simp only [hn1, hn2, hn3, hn4, ↓reduceIte]
        by_cases hev : k % 2 = 0
        · have hodd : ¬ (k + 1) % 2 = 0 := by omega
          simp only [hev, hodd, ↓reduceIte]
          have hdiv : (k + 1 - 6) / 2 = (k - 6) / 2 := by omega
          rw [hdiv]
        · have hev' : (k + 1) % 2 = 0 := by omega
          simp only [hev, hev', ↓reduceIte]
          have hdiv : (k + 1 - 6) / 2 = (k - 6) / 2 + 1 := by omega
          rw [hdiv]
          omega

def staircaseZigzag (m : Nat) : Zigzag Nat :=
  ⟨⟨staircaseItems m, staircase_alt m⟩, staircase_zig m⟩

/-- K4 无界否定定理：对任意 `m`，存在长 `9 + 2m` 的严格非退化 `Zigzag Nat`，
全长围绕同一核成枢，但对任意 `n ≤ 9 + 2m` 和任意奇数三分法 `(a,b,c)`，第三组起点 `a+b` 不成核。 -/
theorem k4_odd_head_unbounded (m : Nat) :
    (staircaseZigzag m).val.items.length = 9 + 2 * m ∧
    (∀ s ∈ (staircaseZigzag m).val.items, s.range.lo < s.range.hi) ∧
    (Center.window? (staircaseZigzag m).val.items 0 (9 + 2 * m)).isSome = true ∧
    (∀ n ≤ 9 + 2 * m, ∀ a b c, ValidTriSplit n (a, b, c) →
      Center.CanSeedCenter (staircaseZigzag m).val.items (a + b) = false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [staircaseZigzag, staircaseItems]
  · intro s hs
    simp only [staircaseZigzag, staircaseItems, List.mem_map, List.mem_range] at hs
    obtain ⟨i, hi, rfl⟩ := hs
    unfold staircaseSeg
    split_ifs <;> simp <;> omega
  · rw [window?_some_iff_bounds]
    have hlen : (staircaseZigzag m).val.items.length = 9 + 2 * m := by
      simp [staircaseZigzag, staircaseItems]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · simp [staircaseZigzag, staircaseItems, staircaseSeg, seedBounds]
    · intro k hk1 hk2
      have hcore :
          seedBounds ((staircaseZigzag m).val.items[0]'(by omega))
            ((staircaseZigzag m).val.items[1]'(by omega))
            ((staircaseZigzag m).val.items[2]'(by omega)) = (0, 2 * m + 3) := by
        simp [staircaseZigzag, staircaseItems, staircaseSeg, seedBounds]
      rw [overlaps_iff]
      simp only [hcore]
      have hk_lo : ((staircaseZigzag m).val.items[k]'(by omega)).range.lo ≤ 2 * m + 3 := by
        simp only [staircaseZigzag, staircaseItems, List.getElem_map, List.getElem_range]
        unfold staircaseSeg
        split_ifs <;> simp <;> omega
      exact ⟨Nat.zero_le _, hk_lo⟩
  · intro n hn a b c hsp
    rcases hsp with ⟨hsum, ha, hb, hc, hoa, hob, hoc⟩
    dsimp only at *
    have hlen : (staircaseZigzag m).val.items.length = 9 + 2 * m := by
      simp [staircaseZigzag, staircaseItems]
    have hab_le : a + b + 3 ≤ (staircaseZigzag m).val.items.length := by omega
    have hab_ev : (a + b) % 2 = 0 := by omega
    rw [k3a_zigzag_not_canSeedCenter_iff (staircaseZigzag m) hab_le, overlaps_iff]
    simp only [staircaseZigzag, staircaseItems, List.getElem_map, List.getElem_range]
    have h1 : ¬ (a + b) < 5 := by omega
    have h2 : ¬ (a + b) = 5 := by omega
    have h3 : ¬ (a + b + 2) < 5 := by omega
    have h4 : ¬ (a + b + 2) = 5 := by omega
    have h5 : (a + b + 2) % 2 = 0 := by omega
    unfold staircaseSeg
    simp only [h1, h2, h3, h4, hab_ev, h5, ↓reduceIte]
    intro hov
    have hbad := hov.1
    omega

/-- 鸽巢解释定理：价位在 `0..4`（所有端点 `< 5`）且严格非退化的 `Zigzag Nat` 上，
任意 `k` 与 `k + 2` 不能同时不成核——因此起草人在 `0..4` 试算中观测到 0 条反例。 -/
theorem k4_five_prices_no_double_even_fail (z : Zigzag Nat)
    (hnondeg : ∀ s ∈ z.val.items, s.range.lo < s.range.hi)
    (hbound : ∀ s ∈ z.val.items, s.range.hi < 5)
    {k : Nat} (hk : k + 5 ≤ z.val.items.length) :
    Center.CanSeedCenter z.val.items k = true ∨
      Center.CanSeedCenter z.val.items (k + 2) = true := by
  by_contra h
  push Not at h
  have hno1 : Center.CanSeedCenter z.val.items k = false := Bool.eq_false_iff.mpr h.1
  have hno2 : Center.CanSeedCenter z.val.items (k + 2) = false := Bool.eq_false_iff.mpr h.2
  have hs1 := zigzag_not_canSeed_strict z (k := k) (by omega) hno1
  have hs2 := zigzag_not_canSeed_strict z (k := k + 2) (by omega) hno2
  have hd01 := zigzag_adj_dir_ne z (k := k) (by omega)
  have hd12 := zigzag_adj_dir_ne z (k := k + 1) (by omega)
  set a := z.val.items[k]'(by omega)
  set b := z.val.items[k + 1]'(by omega)
  set c := z.val.items[k + 2]'(by omega)
  set e := z.val.items[k + 4]'(by omega)
  have hna := hnondeg a (List.getElem_mem _)
  have hnc := hnondeg c (List.getElem_mem _)
  have hne := hnondeg e (List.getElem_mem _)
  have hba := hbound a (List.getElem_mem _)
  have hbe := hbound e (List.getElem_mem _)
  cases ha : a.dir <;> cases hb : b.dir <;> cases hc : c.dir
  · exact (hd01 (ha.trans hb.symm)).elim
  · exact (hd01 (ha.trans hb.symm)).elim
  · have hlt1 : c.range.hi < a.range.lo := hs1.1 ha
    have hlt2 : e.range.hi < c.range.lo := hs2.1 hc
    omega
  · exact (hd12 (hb.trans hc.symm)).elim
  · exact (hd12 (hb.trans hc.symm)).elim
  · have hlt1 : a.range.hi < c.range.lo := hs1.2 ha
    have hlt2 : c.range.hi < e.range.lo := hs2.2 hc
    omega
  · exact (hd01 (ha.trans hb.symm)).elim
  · exact (hd01 (ha.trans hb.symm)).elim

/-- 鸽巢推论：在价位 `0..4` 且严格非退化的 `Zigzag Nat` 上，11 段窗口成立确实蕴含
`{(3,3,3), (3,5,3)}` 之一满足每组前三段成核且三凸包有公共交（解释起草人 `0..4` 试算 0 反例）。 -/
theorem k4_five_prices_window11_oddHead (z : Zigzag Nat)
    (hnondeg : ∀ s ∈ z.val.items, s.range.lo < s.range.hi)
    (hbound : ∀ s ∈ z.val.items, s.range.hi < 5)
    {i : Nat} (hw : (Center.window? z.val.items i (i + 11)).isSome = true) :
    ∃ a b c, ((a, b, c) = (3, 3, 3) ∨ (a, b, c) = (3, 5, 3)) ∧
      Center.CanSeedCenter z.val.items i = true ∧
      Center.CanSeedCenter z.val.items (i + a) = true ∧
      Center.CanSeedCenter z.val.items (i + a + b) = true ∧
      triHullsOverlap z.val.items i a b c = true := by
  have hw9 : (Center.window? z.val.items i (i + 9)).isSome = true :=
    window?_prefix (i + 9) hw (by omega) (by omega)
  obtain ⟨_, hlen, _⟩ := (window?_some_iff_bounds z.val.items i (i + 11)).mp hw
  rcases k4_five_prices_no_double_even_fail z hnondeg hbound (k := i + 6) (by omega) with h6 | h8
  · exact ⟨3, 3, 3, Or.inl rfl, (k4_nine_tri333_iff_pos6 z hw9).mpr h6⟩
  · have hov := zigzag_window_triHulls_overlap z (i := i) (a := 3) (b := 5) (c := 3)
      (by omega) (by omega) (by omega) (by simpa [Nat.add_assoc] using hw)
    have htri : triHullsOverlap z.val.items i 3 5 3 = true := by
      unfold triHullsOverlap
      dsimp only
      cases g1 : BlockRule.coarsen z.val.items i (i + 3) .firstSegment with
      | none => simp [g1] at hov
      | some x1 =>
        cases g2 : BlockRule.coarsen z.val.items (i + 3) (i + 3 + 5) .firstSegment with
        | none => simp [g1, g2] at hov
        | some x2 =>
          cases g3 : BlockRule.coarsen z.val.items (i + 3 + 5) (i + 3 + 5 + 3) .firstSegment with
          | none => simp [g1, g2, g3] at hov
          | some x3 =>
            simp only [g1, g2, g3] at hov
            exact decide_eq_true hov
    exact ⟨3, 5, 3, Or.inr rfl, canSeedCenter_of_window? hw,
      k3c_zigzag_mid_canSeedCenter_of_window9 z hw9, by simpa [Nat.add_assoc] using h8, htri⟩

/-- 自动触核引理：在任意 `Zigzag P` 上，若九段窗口成立且位置 `i + 6` 不成核，
只要存在第 10 段（`i + 10 ≤ len`），第 10 段必自动触核（绝不会在第 10 段脱核）。 -/
theorem k4_zigzag_window9_pos6_false_imp_window10 (z : Zigzag P) {i : Nat}
    (hw9 : (Center.window? z.val.items i (i + 9)).isSome = true)
    (h6 : Center.CanSeedCenter z.val.items (i + 6) = false)
    (hlen10 : i + 10 ≤ z.val.items.length) :
    (Center.window? z.val.items i (i + 10)).isSome = true := by
  obtain ⟨_, _, hseed, hext⟩ := (window?_some_iff_bounds z.val.items i (i + 9)).mp hw9
  rw [window?_some_iff_bounds]
  refine ⟨by omega, hlen10, hseed, ?_⟩
  intro k hk1 hk2
  by_cases hlt9 : k < i + 9
  · exact hext k hk1 hlt9
  · have hk9 : k = i + 9 := by omega
    subst hk9
    have hstrict := zigzag_not_canSeed_strict z (k := i + 6) (by omega) h6
    have hd67 := zigzag_adj_dir_ne z (k := i + 6) (by omega)
    have hd78 := zigzag_adj_dir_ne z (k := i + 7) (by omega)
    have hd89 := zigzag_adj_dir_ne z (k := i + 8) (by omega)
    have he89 := zigzag_adj_end_eq_start z (k := i + 8) (by omega)
    have ht6 := overlaps_iff.mp (hext (i + 6) (by omega) (by omega))
    have ht8 := overlaps_iff.mp (hext (i + 8) (by omega) (by omega))
    set s6 := z.val.items[i + 6]'(by omega)
    set s7 := z.val.items[i + 7]'(by omega)
    set s8 := z.val.items[i + 8]'(by omega)
    set s9 := z.val.items[i + 9]'(by omega)
    rw [overlaps_iff]
    cases h6d : s6.dir
    · cases h7d : s7.dir
      · exact (hd67 (h6d.trans h7d.symm)).elim
      · cases h8d : s8.dir
        · cases h9d : s9.dir
          · exact (hd89 (h8d.trans h9d.symm)).elim
          · -- s6=up, s8=up, s9=down: s8.hi < s6.lo <= ZG, ZD <= s8.hi = s9.hi
            have hlt : s8.range.hi < s6.range.lo := hstrict.1 h6d
            simp only [Seg.zigEnd, Seg.zigStart, h8d, h9d] at he89
            refine ⟨?_, ?_⟩
            · exact he89 ▸ ht8.1
            · exact le_trans s9.range.ordered (he89 ▸ le_trans (le_of_lt hlt) ht6.2)
        · exact (hd78 (h7d.trans h8d.symm)).elim
    · cases h7d : s7.dir
      · cases h8d : s8.dir
        · exact (hd78 (h7d.trans h8d.symm)).elim
        · cases h9d : s9.dir
          · -- s6=down, s8=down, s9=up: ZD <= s6.hi < s8.lo = s9.lo <= ZG
            have hlt : s6.range.hi < s8.range.lo := hstrict.2 h6d
            simp only [Seg.zigEnd, Seg.zigStart, h8d, h9d] at he89
            refine ⟨?_, ?_⟩
            · exact le_trans ht6.1 (le_trans (le_of_lt hlt) (he89 ▸ s9.range.ordered))
            · exact he89 ▸ ht8.2
          · exact (hd89 (h8d.trans h9d.symm)).elim
      · exact (hd67 (h6d.trans h7d.symm)).elim

/-- K4 修正版 A（允许偶数组、保持每组前三段成核 → 九或十，`{(3,3,3), (3,4,3)}`）。 -/
theorem k4A_zigzag_window10_triHead (z : Zigzag P) {i : Nat}
    (hw : (Center.window? z.val.items i (i + 10)).isSome = true) :
    ∃ a b c, ((a, b, c) = (3, 3, 3) ∨ (a, b, c) = (3, 4, 3)) ∧
      Center.CanSeedCenter z.val.items i = true ∧
      Center.CanSeedCenter z.val.items (i + a) = true ∧
      Center.CanSeedCenter z.val.items (i + a + b) = true ∧
      triHullsOverlap z.val.items i a b c = true := by
  have hw9 : (Center.window? z.val.items i (i + 9)).isSome = true :=
    window?_prefix (i + 9) hw (by omega) (by omega)
  cases h6 : Center.CanSeedCenter z.val.items (i + 6) with
  | true =>
    have h333 := (k4_nine_tri333_iff_pos6 z hw9).mpr h6
    exact ⟨3, 3, 3, Or.inl rfl, h333⟩
  | false =>
    obtain ⟨_, hlen, _⟩ := (window?_some_iff_bounds z.val.items i (i + 10)).mp hw
    have h7 : Center.CanSeedCenter z.val.items (i + 7) = true :=
      k3b_zigzag_next_canSeedCenter_of_not z (k := i + 6) (by omega) h6
    have hov := zigzag_window_triHulls_overlap z (i := i) (a := 3) (b := 4) (c := 3)
      (by omega) (by omega) (by omega) (by simpa [Nat.add_assoc] using hw)
    have htri : triHullsOverlap z.val.items i 3 4 3 = true := by
      unfold triHullsOverlap
      dsimp only
      cases g1 : BlockRule.coarsen z.val.items i (i + 3) .firstSegment with
      | none => simp [g1] at hov
      | some x1 =>
        cases g2 : BlockRule.coarsen z.val.items (i + 3) (i + 3 + 4) .firstSegment with
        | none => simp [g1, g2] at hov
        | some x2 =>
          cases g3 : BlockRule.coarsen z.val.items (i + 3 + 4) (i + 3 + 4 + 3) .firstSegment with
          | none => simp [g1, g2, g3] at hov
          | some x3 =>
            simp only [g1, g2, g3] at hov
            exact decide_eq_true hov
    exact ⟨3, 4, 3, Or.inr rfl, canSeedCenter_of_window? hw,
      k3c_zigzag_mid_canSeedCenter_of_window9 z hw9, h7, htri⟩

/-- K4 修正版 B（保持每组奇数段、放宽为每组内含中枢 → 九或十一，`{(3,3,3), (3,3,5)}`）。 -/
theorem k4B_zigzag_window11_oddTriInner (z : Zigzag P) {i : Nat}
    (hw : (Center.window? z.val.items i (i + 11)).isSome = true) :
    ∃ a b c, ((a, b, c) = (3, 3, 3) ∨ (a, b, c) = (3, 3, 5)) ∧
      ValidTriSplit (a + b + c) (a, b, c) ∧
      hasSeedIn z.val.items i (i + a) = true ∧
      hasSeedIn z.val.items (i + a) (i + a + b) = true ∧
      hasSeedIn z.val.items (i + a + b) (i + a + b + c) = true ∧
      triHullsOverlap z.val.items i a b c = true := by
  have hw9 : (Center.window? z.val.items i (i + 9)).isSome = true :=
    window?_prefix (i + 9) hw (by omega) (by omega)
  have h0 : Center.CanSeedCenter z.val.items i = true := canSeedCenter_of_window? hw
  have h3 : Center.CanSeedCenter z.val.items (i + 3) = true :=
    k3c_zigzag_mid_canSeedCenter_of_window9 z hw9
  have hs0 : hasSeedIn z.val.items i (i + 3) = true :=
    (hasSeedIn_eq_true_iff _ _ _).mpr ⟨i, le_refl _, le_refl _, h0⟩
  have hs3 : hasSeedIn z.val.items (i + 3) (i + 3 + 3) = true :=
    (hasSeedIn_eq_true_iff _ _ _).mpr ⟨i + 3, le_refl _, by omega, h3⟩
  cases h6 : Center.CanSeedCenter z.val.items (i + 6) with
  | true =>
    have h333 := (k4_nine_tri333_iff_pos6 z hw9).mpr h6
    have hs6 : hasSeedIn z.val.items (i + 3 + 3) (i + 3 + 3 + 3) = true :=
      (hasSeedIn_eq_true_iff _ _ _).mpr ⟨i + 6, by omega, by omega, h6⟩
    exact ⟨3, 3, 3, Or.inl rfl, (k1_nine_unique (3, 3, 3)).mpr rfl, hs0, hs3, hs6, h333.2.2.2⟩
  | false =>
    obtain ⟨_, hlen, _⟩ := (window?_some_iff_bounds z.val.items i (i + 11)).mp hw
    have h7 : Center.CanSeedCenter z.val.items (i + 7) = true :=
      k3b_zigzag_next_canSeedCenter_of_not z (k := i + 6) (by omega) h6
    have hs65 : hasSeedIn z.val.items (i + 3 + 3) (i + 3 + 3 + 5) = true :=
      (hasSeedIn_eq_true_iff _ _ _).mpr ⟨i + 7, by omega, by omega, h7⟩
    have hov := zigzag_window_triHulls_overlap z (i := i) (a := 3) (b := 3) (c := 5)
      (by omega) (by omega) (by omega) (by simpa [Nat.add_assoc] using hw)
    have htri : triHullsOverlap z.val.items i 3 3 5 = true := by
      unfold triHullsOverlap
      dsimp only
      cases g1 : BlockRule.coarsen z.val.items i (i + 3) .firstSegment with
      | none => simp [g1] at hov
      | some x1 =>
        cases g2 : BlockRule.coarsen z.val.items (i + 3) (i + 3 + 3) .firstSegment with
        | none => simp [g1, g2] at hov
        | some x2 =>
          cases g3 : BlockRule.coarsen z.val.items (i + 3 + 3) (i + 3 + 3 + 5) .firstSegment with
          | none => simp [g1, g2, g3] at hov
          | some x3 =>
            simp only [g1, g2, g3] at hov
            exact decide_eq_true hov
    have hv335 : ValidTriSplit (3 + 3 + 5) (3, 3, 5) :=
      ⟨rfl, le_refl 3, le_refl 3, Nat.le_add_right 3 2, rfl, rfl, rfl⟩
    exact ⟨3, 3, 5, Or.inr rfl, hv335, hs0, hs3, hs65, htri⟩

end K4

/-! ## K5（级别恒等式） -/

section K5

variable {P : Type _} [LinearOrder P]

/-- `nineAt` 的第二个条件（三块三段粗化后的凸包有公共交）。 -/
def nineAtSecond (xs : List (Seg P)) (i : Nat) : Bool :=
  let dir := CoarseDirPolicy.firstSegment
  match BlockRule.coarsen xs i (i + 3) dir,
        BlockRule.coarsen xs (i + 3) (i + 6) dir,
        BlockRule.coarsen xs (i + 6) (i + 9) dir with
  | some a, some b, some c => decide (overlapsList a.range [b.range, c.range])
  | _, _, _ => false

/-- 把 `[i,i+3), [i+3,i+6), [i+6,i+9)` 三块分别 `coarsen` 成上层三段列表。 -/
def coarseTri333 (xs : List (Seg P)) (i : Nat) (dir : CoarseDirPolicy) : Option (List (Seg P)) :=
  match BlockRule.coarsen xs i (i + 3) dir,
        BlockRule.coarsen xs (i + 3) (i + 6) dir,
        BlockRule.coarsen xs (i + 6) (i + 9) dir with
  | some a, some b, some c => some [a, b, c]
  | _, _, _ => none

/-- 对任意三个段，三区间公共交判定逐位等于在三段列表上调用 `CanSeedCenter`。 -/
theorem overlapsList_three_eq_canSeedCenter (a b c : Seg P) :
    decide (overlapsList a.range [b.range, c.range]) = Center.CanSeedCenter [a, b, c] 0 := by
  rfl

/-- 对任意三个段，三区间公共交判定逐位等于在三段列表上调用 `(Center.window? _ 0 3).isSome`。 -/
theorem overlapsList_three_eq_window3 (a b c : Seg P) :
    decide (overlapsList a.range [b.range, c.range]) = (Center.window? [a, b, c] 0 3).isSome := by
  have h1 : decide (overlapsList a.range [b.range, c.range]) = Center.CanSeedCenter [a, b, c] 0 := rfl
  rw [h1]
  cases h : Center.CanSeedCenter [a, b, c] 0 with
  | true => exact ((window?_three_iff_canSeedCenter [a, b, c] 0).mpr h).symm
  | false =>
    symm
    by_contra ht
    have ht' : (Center.window? [a, b, c] 0 3).isSome = true := Bool.eq_true_of_not_eq_false ht
    have hc := (window?_three_iff_canSeedCenter [a, b, c] 0).mp ht'
    rw [h] at hc
    contradiction

private theorem coarsen_dir_eq (dir : CoarseDirPolicy) : dir = .firstSegment := by
  cases dir; rfl

/-- K5(a)：对任意段列 `xs`（无需交替或共端）与任意 `dir`，`nineAt` 的第二个条件恰好等于
把三块粗化后在上层调用 `Center.CanSeedCenter _ 0`。 -/
theorem k5_nineAtSecond_eq_upperCanSeed (xs : List (Seg P)) (i : Nat) (dir : CoarseDirPolicy) :
    nineAtSecond xs i = (coarseTri333 xs i dir).any (fun up => Center.CanSeedCenter up 0) := by
  rw [coarsen_dir_eq dir]
  unfold nineAtSecond coarseTri333
  dsimp only
  cases BlockRule.coarsen xs i (i + 3) .firstSegment with
  | none => rfl
  | some a =>
    cases BlockRule.coarsen xs (i + 3) (i + 6) .firstSegment with
    | none => rfl
    | some b =>
      cases BlockRule.coarsen xs (i + 6) (i + 9) .firstSegment with
      | none => rfl
      | some c =>
        simp only [Option.any_some, overlapsList_three_eq_canSeedCenter]

/-- K5(b)：对任意段列 `xs` 与任意 `dir`，`nineAt` 的第二个条件恰好等于
把三块粗化后在上层调用 `(Center.window? _ 0 3).isSome`。 -/
theorem k5_nineAtSecond_eq_upperWindow3 (xs : List (Seg P)) (i : Nat) (dir : CoarseDirPolicy) :
    nineAtSecond xs i = (coarseTri333 xs i dir).any (fun up => (Center.window? up 0 3).isSome) := by
  rw [coarsen_dir_eq dir]
  unfold nineAtSecond coarseTri333
  dsimp only
  cases BlockRule.coarsen xs i (i + 3) .firstSegment with
  | none => rfl
  | some a =>
    cases BlockRule.coarsen xs (i + 3) (i + 6) .firstSegment with
    | none => rfl
    | some b =>
      cases BlockRule.coarsen xs (i + 6) (i + 9) .firstSegment with
      | none => rfl
      | some c =>
        simp only [Option.any_some, overlapsList_three_eq_window3]

/-- K5(c)：整条 `nineAt` 展开为「九段同核」且「粗化三段在上层成核」。 -/
theorem k5_nineAt_eq_window9_and_upperWindow3 (xs : List (Seg P)) (i : Nat) (dir : CoarseDirPolicy) :
    nineAt xs i =
      ((Center.window? xs i (i + 9)).isSome &&
        (coarseTri333 xs i dir).any (fun up => (Center.window? up 0 3).isSome)) := by
  rw [← k5_nineAtSecond_eq_upperWindow3 xs i dir]
  rfl

/-- K5(d) 与塔升层接轨：从底层 `Stage.bottom base` 按 `[i, i+3, i+6, i+9]` 调用 `Stage.ascend`，
所得上层段表 `up.items` 的成核判定逐位等于 `nineAtSecond base.items i`。 -/
theorem k5_stage_bottom_ascend_eq_nineAtSecond (base : AltSeq P) {i : Nat}
    (hlen : i + 9 ≤ base.items.length) (dir : CoarseDirPolicy) :
    ∃ up : Stage P,
      (Stage.bottom base).ascend dir [i, i + 3, i + 6, i + 9] = some ([i, i + 3, i + 6, i + 9], up) ∧
      nineAtSecond base.items i = Center.CanSeedCenter up.items 0 ∧
      nineAtSecond base.items i = (Center.window? up.items 0 3).isSome := by
  rw [coarsen_dir_eq dir]
  obtain ⟨g1, hg1, _⟩ := coarsen_some_and_contains base.items (i := i) (j := i + 3) (by omega) (by omega)
  obtain ⟨g2, hg2, _⟩ := coarsen_some_and_contains base.items (i := i + 3) (j := i + 6) (by omega) (by omega)
  obtain ⟨g3, hg3, _⟩ := coarsen_some_and_contains base.items (i := i + 6) (j := i + 9) (by omega) (by omega)
  have hmem : ∀ k ≤ base.items.length, (List.range (base.items.length + 1)).contains k = true := by
    intro k hk
    simp [List.mem_range]; omega
  have hidx : ∀ k ≤ base.items.length, (List.range (base.items.length + 1)).idxOf k = k := by
    intro k hk
    have hlt : k < (List.range (base.items.length + 1)).length := by simp; omega
    have hnd : (List.range (base.items.length + 1)).Nodup := List.nodup_range
    have hget := hnd.idxOf_getElem k hlt
    simpa [List.getElem_range] using hget
  refine ⟨⟨[g1, g2, g3], [i, i + 3, i + 6, i + 9]⟩, ?_, ?_, ?_⟩
  · unfold Stage.ascend Stage.bottom
    simp only [List.length_cons, List.length_nil, List.all_cons, List.all_nil,
      hmem i (by omega), hmem (i + 3) (by omega), hmem (i + 6) (by omega), hmem (i + 9) (by omega),
      Bool.and_self, Bool.not_true, Bool.or_false,
      List.map_cons, List.map_nil,
      hidx i (by omega), hidx (i + 3) (by omega), hidx (i + 6) (by omega), hidx (i + 9) (by omega),
      List.tail_cons, List.zip_cons_cons, List.zip_nil_right]
    simp [hg1, hg2, hg3]
  · rw [k5_nineAtSecond_eq_upperCanSeed base.items i .firstSegment]
    unfold coarseTri333
    simp [hg1, hg2, hg3]
  · rw [k5_nineAtSecond_eq_upperWindow3 base.items i .firstSegment]
    unfold coarseTri333
    simp [hg1, hg2, hg3]

/-- K5 差异见证：三组各自成核且粗化后在上层成核，但九段不围绕同一个核（起草人例 `[0,1,0,1,0,1,0,3,2,3]`）。 -/
def k5GeneralWitness : Zigzag Nat :=
  ⟨⟨segsOfPrices [0, 1, 0, 1, 0, 1, 0, 3, 2, 3], by decide⟩, by decide⟩

theorem k5_general_three_blocks_not_nineAt :
    Center.CanSeedCenter k5GeneralWitness.val.items 0 = true ∧
    Center.CanSeedCenter k5GeneralWitness.val.items 3 = true ∧
    Center.CanSeedCenter k5GeneralWitness.val.items 6 = true ∧
    nineAtSecond k5GeneralWitness.val.items 0 = true ∧
    (Center.window? k5GeneralWitness.val.items 0 9).isSome = false ∧
    nineAt k5GeneralWitness.val.items 0 = false := by
  decide

end K5

/-! ## K7（无参数的升级候选） -/

section K7

variable {P : Type _} [LinearOrder P]

/-- 存在长 `n` 的三分法（各组 ≥ 3，不限奇偶），每组前三段成核且三凸包重合。不含数字 9/10/11。 -/
def hasTriHeadSplit (xs : List (Seg P)) (i n : Nat) : Bool :=
  (List.range (n + 1)).any fun a =>
    (List.range (n + 1)).any fun b =>
      let c := n - a - b
      decide (a + b + c = n ∧ 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c) &&
        Center.CanSeedCenter xs i &&
        Center.CanSeedCenter xs (i + a) &&
        Center.CanSeedCenter xs (i + a + b) &&
        triHullsOverlap xs i a b c

/-- 存在长 `n` 的奇数三分法（各组奇数且 ≥ 3），每组内含中枢且三凸包重合。不含数字 9/10/11。 -/
def hasOddTriInnerSplit (xs : List (Seg P)) (i n : Nat) : Bool :=
  (List.range (n + 1)).any fun a =>
    (List.range (n + 1)).any fun b =>
      let c := n - a - b
      decide (a + b + c = n ∧ 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c ∧
              a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1) &&
        hasSeedIn xs i (i + a) &&
        hasSeedIn xs (i + a) (i + a + b) &&
        hasSeedIn xs (i + a + b) (i + a + b + c) &&
        triHullsOverlap xs i a b c

/-- 对照版：存在长 `n` 的奇数三分法，每组前三段成核且三凸包重合。不含数字 9/10/11。 -/
def hasOddTriHeadSplit (xs : List (Seg P)) (i n : Nat) : Bool :=
  (List.range (n + 1)).any fun a =>
    (List.range (n + 1)).any fun b =>
      let c := n - a - b
      decide (a + b + c = n ∧ 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c ∧
              a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1) &&
        Center.CanSeedCenter xs i &&
        Center.CanSeedCenter xs (i + a) &&
        Center.CanSeedCenter xs (i + a + b) &&
        triHullsOverlap xs i a b c

/-- 无参数候选 A（允许偶数组、每组前三段成核）：取最小单核延伸长度 `n`。 -/
def upgradeLenHead? (xs : List (Seg P)) (i : Nat) : Option Nat :=
  (List.range (xs.length - i + 1)).find? fun n =>
    (Center.window? xs i (i + n)).isSome && hasTriHeadSplit xs i n

/-- 无参数候选 B（每组奇数段、每组内含中枢）：取最小单核延伸长度 `n`。 -/
def upgradeLenOddInner? (xs : List (Seg P)) (i : Nat) : Option Nat :=
  (List.range (xs.length - i + 1)).find? fun n =>
    (Center.window? xs i (i + n)).isSome && hasOddTriInnerSplit xs i n

/-- 无参数对照 C（每组奇数段、每组前三段成核）：取最小单核延伸长度 `n`。 -/
def upgradeLenOddHead? (xs : List (Seg P)) (i : Nat) : Option Nat :=
  (List.range (xs.length - i + 1)).find? fun n =>
    (Center.window? xs i (i + n)).isSome && hasOddTriHeadSplit xs i n

private theorem hasTriHeadSplit_ge9 {xs : List (Seg P)} {i n : Nat}
    (h : hasTriHeadSplit xs i n = true) : 9 ≤ n := by
  unfold hasTriHeadSplit at h
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨a, _, b, _, ⟨⟨⟨⟨hsum, ha, hb, hc⟩, _⟩, _⟩, _⟩, _⟩ := h
  omega

private theorem hasTriHeadSplit_of_witness {xs : List (Seg P)} {i a b c : Nat}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (h0 : Center.CanSeedCenter xs i = true)
    (h1 : Center.CanSeedCenter xs (i + a) = true)
    (h2 : Center.CanSeedCenter xs (i + a + b) = true)
    (hov : triHullsOverlap xs i a b c = true) :
    hasTriHeadSplit xs i (a + b + c) = true := by
  unfold hasTriHeadSplit
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨a, by omega, b, by omega, ?_⟩
  have hsub : a + b + c - a - b = c := by omega
  rw [hsub]
  exact ⟨⟨⟨⟨⟨rfl, ha, hb, hc⟩, h0⟩, h1⟩, h2⟩, hov⟩

private theorem hasTriHeadSplit_nine_iff (z : Zigzag P) {i : Nat}
    (hw : (Center.window? z.val.items i (i + 9)).isSome = true) :
    hasTriHeadSplit z.val.items i 9 = true ↔ Center.CanSeedCenter z.val.items (i + 6) = true := by
  constructor
  · intro h
    unfold hasTriHeadSplit at h
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨a, _, b, _, ⟨⟨⟨⟨hsum, ha, hb, hc⟩, _⟩, _⟩, h2⟩, _⟩ := h
    have ha3 : a = 3 := by omega
    have hb3 : b = 3 := by omega
    subst ha3; subst hb3
    simpa [Nat.add_assoc] using h2
  · intro h6
    have h333 := (k4_nine_tri333_iff_pos6 z hw).mpr h6
    exact hasTriHeadSplit_of_witness (by omega) (by omega) (by omega)
      h333.1 h333.2.1 h333.2.2.1 h333.2.2.2

private theorem hasOddTriInnerSplit_valid {xs : List (Seg P)} {i n : Nat}
    (h : hasOddTriInnerSplit xs i n = true) : ∃ t, ValidTriSplit n t := by
  unfold hasOddTriInnerSplit at h
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨a, _, b, _, ⟨⟨⟨⟨hsum, ha, hb, hc, oa, ob, oc⟩, _⟩, _⟩, _⟩, _⟩ := h
  exact ⟨(a, b, n - a - b), hsum, ha, hb, hc, oa, ob, oc⟩

private theorem hasOddTriInnerSplit_of_witness {xs : List (Seg P)} {i a b c : Nat}
    (hv : ValidTriSplit (a + b + c) (a, b, c))
    (h0 : hasSeedIn xs i (i + a) = true)
    (h1 : hasSeedIn xs (i + a) (i + a + b) = true)
    (h2 : hasSeedIn xs (i + a + b) (i + a + b + c) = true)
    (hov : triHullsOverlap xs i a b c = true) :
    hasOddTriInnerSplit xs i (a + b + c) = true := by
  rcases hv with ⟨_, ha, hb, hc, hoa, hob, hoc⟩
  unfold hasOddTriInnerSplit
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨a, by omega, b, by omega, ?_⟩
  have hsub : a + b + c - a - b = c := by omega
  rw [hsub]
  exact ⟨⟨⟨⟨⟨rfl, ha, hb, hc, hoa, hob, hoc⟩, h0⟩, h1⟩, h2⟩, hov⟩

private theorem hasOddTriInnerSplit_nine_iff (z : Zigzag P) {i : Nat}
    (hw : (Center.window? z.val.items i (i + 9)).isSome = true) :
    hasOddTriInnerSplit z.val.items i 9 = true ↔ Center.CanSeedCenter z.val.items (i + 6) = true := by
  constructor
  · intro h
    unfold hasOddTriInnerSplit at h
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨a, _, b, _, ⟨⟨⟨⟨hsum, ha, hb, hc, _⟩, _⟩, _⟩, h2⟩, _⟩ := h
    have ha3 : a = 3 := by omega
    have hb3 : b = 3 := by omega
    subst ha3; subst hb3
    obtain ⟨k, hk1, hk2, hseed⟩ := (hasSeedIn_eq_true_iff _ _ _).mp h2
    have hk6 : k = i + 6 := by omega
    rwa [← hk6]
  · intro h6
    have h333 := (k4_nine_tri333_iff_pos6 z hw).mpr h6
    refine hasOddTriInnerSplit_of_witness ((k1_nine_unique (3, 3, 3)).mpr rfl) ?_ ?_ ?_ h333.2.2.2
    · exact (hasSeedIn_eq_true_iff _ _ _).mpr ⟨i, le_refl _, le_refl _, h333.1⟩
    · exact (hasSeedIn_eq_true_iff _ _ _).mpr ⟨i + 3, le_refl _, by omega, h333.2.1⟩
    · exact (hasSeedIn_eq_true_iff _ _ _).mpr ⟨i + 6, by omega, by omega, h6⟩

/-- `List.find?` 在 `List.range` 上返回唯一最小满足者（对 `m` 直接归纳）。 -/
private theorem range_find?_eq_some_iff (m n : Nat) (p : Nat → Bool) :
    (List.range m).find? p = some n ↔ n < m ∧ p n = true ∧ ∀ k < n, p k = false := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.find?_append]
    cases hf : (List.range m).find? p with
    | some r =>
      have ⟨hrm, hpr, hminr⟩ := (ih r).mp hf
      simp only [Option.some_or, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨by omega, hpr, hminr⟩
      · rintro ⟨_, hpn, hminn⟩
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have := hminn r hlt; rw [hpr] at this; contradiction
        · have := hminr n hgt; rw [hpn] at this; contradiction
    | none =>
      have hnone : ∀ k < m, p k = false := by
        intro k hk
        exact Bool.eq_false_iff.mpr fun ht => by
          have := List.find?_eq_none.mp hf k (List.mem_range.mpr hk)
          rw [ht] at this; contradiction
      simp only [Option.none_or, List.find?_cons, List.find?_nil]
      cases hpm : p m with
      | false =>
        simp only [reduceCtorEq, false_iff]
        rintro ⟨hnm, hpn, _⟩
        by_cases hlt : n < m
        · have := hnone n hlt; rw [hpn] at this; contradiction
        · have heq : n = m := by omega
          rw [heq, hpm] at hpn; contradiction
      | true =>
        simp only [Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨by omega, hpm, hnone⟩
        · rintro ⟨hnm, hpn, _⟩
          by_contra hne
          have hlt : n < m := by omega
          have := hnone n hlt; rw [hpn] at this; contradiction

/-- K7-A(1)：在 `Zigzag P` 上，`upgradeLenHead?` 的取值只能是 9 或 10。 -/
theorem k7A_upgradeLenHead_values (z : Zigzag P) {i n : Nat}
    (h : upgradeLenHead? z.val.items i = some n) :
    n = 9 ∨ n = 10 := by
  obtain ⟨_, hp, hmin⟩ := (range_find?_eq_some_iff _ _ _).mp h
  obtain ⟨hw, hsp⟩ := Bool.and_eq_true_iff.mp hp
  have hge9 : 9 ≤ n := hasTriHeadSplit_ge9 hsp
  by_cases hle10 : n ≤ 10
  · omega
  · have hw10 : (Center.window? z.val.items i (i + 10)).isSome = true :=
      window?_prefix (i + 10) hw (by omega) (by omega)
    obtain ⟨a, b, c, hcases, h0, h1, h2, hov⟩ := k4A_zigzag_window10_triHead z hw10
    rcases hcases with h333 | h343
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h333
      have hw9 : (Center.window? z.val.items i (i + 9)).isSome = true :=
        window?_prefix (i + 9) hw10 (by omega) (by omega)
      have hs9 : hasTriHeadSplit z.val.items i 9 = true :=
        hasTriHeadSplit_of_witness (by omega) (by omega) (by omega) h0 h1 h2 hov
      have hf := hmin 9 (by omega)
      rw [hw9, hs9] at hf
      contradiction
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h343
      have hs10 : hasTriHeadSplit z.val.items i 10 = true :=
        hasTriHeadSplit_of_witness (by omega) (by omega) (by omega) h0 h1 h2 hov
      have hf := hmin 10 (by omega)
      rw [hw10, hs10] at hf
      contradiction

/-- K7-A(2)：九段窗口成立时，`upgradeLenHead? = some 9` 当且仅当位置 `i + 6` 成核。 -/
theorem k7A_upgradeLenHead_eq_nine_iff (z : Zigzag P) {i : Nat}
    (hw : (Center.window? z.val.items i (i + 9)).isSome = true) :
    upgradeLenHead? z.val.items i = some 9 ↔ Center.CanSeedCenter z.val.items (i + 6) = true := by
  obtain ⟨_, hlen, _⟩ := (window?_some_iff_bounds z.val.items i (i + 9)).mp hw
  rw [upgradeLenHead?, range_find?_eq_some_iff]
  constructor
  · rintro ⟨_, hp, _⟩
    exact (hasTriHeadSplit_nine_iff z hw).mp (Bool.and_eq_true_iff.mp hp).2
  · intro h6
    refine ⟨by omega, Bool.and_eq_true_iff.mpr ⟨hw, (hasTriHeadSplit_nine_iff z hw).mpr h6⟩, ?_⟩
    intro k hk
    cases hb : ((Center.window? z.val.items i (i + k)).isSome && hasTriHeadSplit z.val.items i k) with
    | false => rfl
    | true =>
      have hge := hasTriHeadSplit_ge9 (Bool.and_eq_true_iff.mp hb).2
      omega

/-- K7-A(3)：十段窗口成立时，`upgradeLenHead?` 必等于 `if CanSeedCenter (i+6) then some 9 else some 10`。 -/
theorem k7A_upgradeLenHead_of_window10 (z : Zigzag P) {i : Nat}
    (hw : (Center.window? z.val.items i (i + 10)).isSome = true) :
    upgradeLenHead? z.val.items i =
      if Center.CanSeedCenter z.val.items (i + 6) then some 9 else some 10 := by
  have hw9 : (Center.window? z.val.items i (i + 9)).isSome = true :=
    window?_prefix (i + 9) hw (by omega) (by omega)
  cases h6 : Center.CanSeedCenter z.val.items (i + 6) with
  | true =>
    simp only [↓reduceIte]
    exact (k7A_upgradeLenHead_eq_nine_iff z hw9).mpr h6
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨_, hlen, _⟩ := (window?_some_iff_bounds z.val.items i (i + 10)).mp hw
    obtain ⟨a, b, c, hcases, h0, h1, h2, hov⟩ := k4A_zigzag_window10_triHead z hw
    have hs10 : hasTriHeadSplit z.val.items i 10 = true := by
      rcases hcases with h333 | h343
      · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h333
        simp [h6] at h2
      · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h343
        exact hasTriHeadSplit_of_witness (by omega) (by omega) (by omega) h0 h1 h2 hov
    rw [upgradeLenHead?, range_find?_eq_some_iff]
    refine ⟨by omega, Bool.and_eq_true_iff.mpr ⟨hw, hs10⟩, ?_⟩
    intro k hk
    cases hb : ((Center.window? z.val.items i (i + k)).isSome && hasTriHeadSplit z.val.items i k) with
    | false => rfl
    | true =>
      have hge := hasTriHeadSplit_ge9 (Bool.and_eq_true_iff.mp hb).2
      have hk9 : k = 9 := by omega
      subst hk9
      have hc6 := (hasTriHeadSplit_nine_iff z hw9).mp (Bool.and_eq_true_iff.mp hb).2
      rw [h6] at hc6
      contradiction

/-- K7-A(4) 强推论：在 `Zigzag P` 上，只要九段窗口成立且链长至少 `i + 10`，
`upgradeLenHead?` 永远不会脱核返 `none`，必等于 `if CanSeedCenter (i+6) then some 9 else some 10`。 -/
theorem k7A_upgradeLenHead_of_window9_len10 (z : Zigzag P) {i : Nat}
    (hw9 : (Center.window? z.val.items i (i + 9)).isSome = true)
    (hlen10 : i + 10 ≤ z.val.items.length) :
    upgradeLenHead? z.val.items i =
      if Center.CanSeedCenter z.val.items (i + 6) then some 9 else some 10 := by
  cases h6 : Center.CanSeedCenter z.val.items (i + 6) with
  | true =>
    simp only [↓reduceIte]
    exact (k7A_upgradeLenHead_eq_nine_iff z hw9).mpr h6
  | false =>
    have hw10 := k4_zigzag_window9_pos6_false_imp_window10 z hw9 h6 hlen10
    simpa [h6] using k7A_upgradeLenHead_of_window10 z hw10

/-- K7-B(1)：在 `Zigzag P` 上，`upgradeLenOddInner?` 的取值只能是 9 或 11。 -/
theorem k7B_upgradeLenOddInner_values (z : Zigzag P) {i n : Nat}
    (h : upgradeLenOddInner? z.val.items i = some n) :
    n = 9 ∨ n = 11 := by
  obtain ⟨_, hp, hmin⟩ := (range_find?_eq_some_iff _ _ _).mp h
  obtain ⟨hw, hsp⟩ := Bool.and_eq_true_iff.mp hp
  have hvalid := hasOddTriInnerSplit_valid hsp
  have hge9 : 9 ≤ n := by
    by_contra hlt
    exact k1_no_split_of_lt_nine (by omega) hvalid
  have hne10 : n ≠ 10 := by
    rintro rfl
    exact k1_no_split_of_even rfl hvalid
  by_cases hle11 : n ≤ 11
  · omega
  · have hw11 : (Center.window? z.val.items i (i + 11)).isSome = true :=
      window?_prefix (i + 11) hw (by omega) (by omega)
    obtain ⟨a, b, c, hcases, hv, h0, h1, h2, hov⟩ := k4B_zigzag_window11_oddTriInner z hw11
    rcases hcases with h333 | h335
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h333
      have hw9 : (Center.window? z.val.items i (i + 9)).isSome = true :=
        window?_prefix (i + 9) hw11 (by omega) (by omega)
      have hs9 : hasOddTriInnerSplit z.val.items i 9 = true :=
        hasOddTriInnerSplit_of_witness hv h0 h1 h2 hov
      have hf := hmin 9 (by omega)
      rw [hw9, hs9] at hf
      contradiction
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h335
      have hs11 : hasOddTriInnerSplit z.val.items i 11 = true :=
        hasOddTriInnerSplit_of_witness hv h0 h1 h2 hov
      have hf := hmin 11 (by omega)
      rw [hw11, hs11] at hf
      contradiction

/-- K7-B(2)：九段窗口成立时，`upgradeLenOddInner? = some 9` 当且仅当位置 `i + 6` 成核。 -/
theorem k7B_upgradeLenOddInner_eq_nine_iff (z : Zigzag P) {i : Nat}
    (hw : (Center.window? z.val.items i (i + 9)).isSome = true) :
    upgradeLenOddInner? z.val.items i = some 9 ↔ Center.CanSeedCenter z.val.items (i + 6) = true := by
  obtain ⟨_, hlen, _⟩ := (window?_some_iff_bounds z.val.items i (i + 9)).mp hw
  rw [upgradeLenOddInner?, range_find?_eq_some_iff]
  constructor
  · rintro ⟨_, hp, _⟩
    exact (hasOddTriInnerSplit_nine_iff z hw).mp (Bool.and_eq_true_iff.mp hp).2
  · intro h6
    refine ⟨by omega, Bool.and_eq_true_iff.mpr ⟨hw, (hasOddTriInnerSplit_nine_iff z hw).mpr h6⟩, ?_⟩
    intro k hk
    cases hb : ((Center.window? z.val.items i (i + k)).isSome && hasOddTriInnerSplit z.val.items i k) with
    | false => rfl
    | true =>
      exact (k1_no_split_of_lt_nine hk (hasOddTriInnerSplit_valid (Bool.and_eq_true_iff.mp hb).2)).elim

/-- K7-B(3)：十一段窗口成立时，`upgradeLenOddInner?` 必等于 `if CanSeedCenter (i+6) then some 9 else some 11`。 -/
theorem k7B_upgradeLenOddInner_of_window11 (z : Zigzag P) {i : Nat}
    (hw : (Center.window? z.val.items i (i + 11)).isSome = true) :
    upgradeLenOddInner? z.val.items i =
      if Center.CanSeedCenter z.val.items (i + 6) then some 9 else some 11 := by
  have hw9 : (Center.window? z.val.items i (i + 9)).isSome = true :=
    window?_prefix (i + 9) hw (by omega) (by omega)
  cases h6 : Center.CanSeedCenter z.val.items (i + 6) with
  | true =>
    simp only [↓reduceIte]
    exact (k7B_upgradeLenOddInner_eq_nine_iff z hw9).mpr h6
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨_, hlen, _⟩ := (window?_some_iff_bounds z.val.items i (i + 11)).mp hw
    obtain ⟨a, b, c, hcases, hv, h0, h1, h2, hov⟩ := k4B_zigzag_window11_oddTriInner z hw
    have hs11 : hasOddTriInnerSplit z.val.items i 11 = true := by
      rcases hcases with h333 | h335
      · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h333
        obtain ⟨k, hk1, hk2, hseed⟩ := (hasSeedIn_eq_true_iff _ _ _).mp h2
        have hk6 : k = i + 6 := by omega
        rw [hk6, h6] at hseed
        contradiction
      · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h335
        exact hasOddTriInnerSplit_of_witness hv h0 h1 h2 hov
    rw [upgradeLenOddInner?, range_find?_eq_some_iff]
    refine ⟨by omega, Bool.and_eq_true_iff.mpr ⟨hw, hs11⟩, ?_⟩
    intro k hk
    cases hb : ((Center.window? z.val.items i (i + k)).isSome && hasOddTriInnerSplit z.val.items i k) with
    | false => rfl
    | true =>
      have hval := hasOddTriInnerSplit_valid (Bool.and_eq_true_iff.mp hb).2
      have hge9 : 9 ≤ k := by
        by_contra hlt
        exact k1_no_split_of_lt_nine (by omega) hval
      have hne10 : k ≠ 10 := by
        rintro rfl
        exact k1_no_split_of_even rfl hval
      have hk9 : k = 9 := by omega
      subst hk9
      have hc6 := (hasOddTriInnerSplit_nine_iff z hw9).mp (Bool.and_eq_true_iff.mp hb).2
      rw [h6] at hc6
      contradiction

/-- 对照 C 的 13 段内核见证：在 `[0,5,0,5,0,5,4,5,2,3,0,1,0,1]` 上，
`upgradeLenOddHead?` 返回 `some 13`（逃出 `{9, 11}`），而 `upgradeLenHead? = some 10`、`upgradeLenOddInner? = some 11`。 -/
def k7ThirteenWitness : Zigzag Nat :=
  ⟨⟨segsOfPrices [0, 5, 0, 5, 0, 5, 4, 5, 2, 3, 0, 1, 0, 1], by decide⟩, by decide⟩

theorem k7_contrast_witnesses :
    upgradeLenOddHead? k4Counterexample.val.items 0 = none ∧
    upgradeLenHead? k4Counterexample.val.items 0 = some 10 ∧
    upgradeLenOddInner? k4Counterexample.val.items 0 = some 11 ∧
    upgradeLenOddHead? k7ThirteenWitness.val.items 0 = some 13 ∧
    upgradeLenHead? k7ThirteenWitness.val.items 0 = some 10 ∧
    upgradeLenOddInner? k7ThirteenWitness.val.items 0 = some 11 := by
  decide

end K7

end ChanExplore.Nine
