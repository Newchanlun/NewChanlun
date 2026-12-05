import ChanExplore.LevelRelations

namespace ChanExplore.ExpandUpper

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open ChanExplore.Nine ChanExplore.NineK6 ChanExplore.CommonLaws ChanExplore.LevelRelations
open PreTower PreTower.TopZero

/-!
# 票 #2476 E 项：途径二扩展在上层的表示候选与算术不可行性

锚点：`docs/chanlun/text/blog/036-第36课.md:30`（两个同级别中枢构成更高级别中枢；正文含行内注，取语义不取行内注）
与 `020-第20课.md:44`、`020-第20课.md:58`。

本文件证明四件事（全部无 `sorry`）：
1. **算术与结构不可行性**（`e_path2_min_len_seven`、`e_no_minThree_triSplit_of_lt_nine`）：
   途径二块最小长度为 7（`dExpOnly7` 达到 7），因此任何把**所有**途径二块一律拆成 3 个上层段的
   `BlockRule` 在算术上必然违背 `MinThree` 与 `InterfaceLaws.seeded`；
2. **正面候选 `expandTwoRule`**（在 `carryNineRule CarryNineParams.default` 上单变量改动：
   途径二触发 `[i, j0)` 时按前后两枢切为两块 `[i, n0)` 与 `[n0, j0)`，代表两个同级别中枢对应的两个上层段）：
   完整证明全部 8 条性质（`DeterministicRule`、`MinThree`、`TopZeroUnique` 及全部 5 条 `InterfaceLaws`），
   并在 7 段 `dExpOnly7` 与 14 段升层见证上做内核求值；
3. **反面强三拆候选 `expandThreeRule`**（强行把途径二拆成 `[i, k0)`、`[k0, n0)`、`[n0, j0)` 三块以在 7 段即产出
   3 个上层段）：逐条核验全部性质——`DeterministicRule`、`contracts`、`orderInvariant`、`mirrorInvariant` 成立，
   但明确证伪 **`MinThree`**、**`seeded`** 与 **`stable`**（后两者各自给出内核反例见证，从而 `¬ InterfaceLaws`）。
-/

section Path2Decomposition

universe u
variable {P : Type u} [LinearOrder P]

/-- 确定性提取途径二触发处的 `(离开下标 k, 后枢首核 n)`，扫描顺序与 `earlyTimingPullback` 完全一致。 -/
def firstPath2Split? (xs : List (Seg P)) (s j : Nat) : Option (Nat × Nat) :=
  let xs' := xs.take j
  (List.range 7).findSome? fun extra =>
    match Center.window? xs' s (s + 3 + extra) with
    | none => none
    | some z =>
      match z.departureIndex? .up xs' <|> z.departureIndex? .down xs' with
      | none => none
      | some k =>
        match firstSeedFrom xs' (k + 1) with
        | none => none
        | some n =>
          match Center.window? xs' n j with
          | none => none
          | some next =>
            if decide (next.cover.length ≤ 9) && expandsWith z next then some (k, n) else none

/-- 在当前序列 `xs` 内，从块首 `i`、首核 `s` 找最早触发途径二（`earlyTimingPullback && blockExtWithin 9`）
    的块尾 `j ≤ xs.length`，返回 `(k, n, j)`。 -/
def firstPath2Trigger? (xs : List (Seg P)) (i s : Nat) : Option (Nat × Nat × Nat) :=
  (List.range (xs.length + 1)).findSome? fun j =>
    if decide (s + 3 ≤ j) && blockExtWithin 9 (xs.extract i j) then
      (firstPath2Split? xs s j).map fun (k, n) => (k, n, j)
    else none

private theorem list_findSome?_isSome_iff {α β : Type _} (l : List α) (f : α → Option β) :
    (l.findSome? f).isSome = l.any (fun x => (f x).isSome) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.findSome?_cons, List.any_cons]
    cases f a <;> simp [ih]

private theorem list_findSome?_eq_some_iff {α β : Type _} {l : List α} {f : α → Option β} {y : β} :
    l.findSome? f = some y → ∃ x ∈ l, f x = some y := by
  induction l with
  | nil => intro h; simp at h
  | cons a tl ih =>
    simp only [List.findSome?_cons]
    cases ha : f a with
    | none =>
      intro h
      obtain ⟨x, hx, hfx⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩
    | some v =>
      intro h
      cases h
      exact ⟨a, List.mem_cons_self .., ha⟩

private theorem list_findSome?_eq_none_of_forall {α β : Type _} {l : List α} {f : α → Option β}
    (h : ∀ x ∈ l, f x = none) : l.findSome? f = none := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    rw [List.findSome?_cons, h a (List.mem_cons_self ..)]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem list_findSome?_eq_none_iff {α β : Type _} {l : List α} {f : α → Option β} :
    l.findSome? f = none ↔ ∀ x ∈ l, f x = none := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.findSome?_cons, List.mem_cons, forall_eq_or_imp]
    cases ha : f a with
    | none => simp [ih]
    | some v => simp

private theorem findSome?_range_prefix {β : Type _} (f g : Nat → Option β) {m n : Nat}
    (hmn : m ≤ n) (hfg : ∀ x < m, f x = g x) {y : β}
    (h : (List.range m).findSome? f = some y) :
    (List.range n).findSome? g = some y := by
  have hsplit : n = m + (n - m) := by omega
  rw [hsplit, List.range_add, List.findSome?_append]
  have heq : (List.range m).findSome? g = (List.range m).findSome? f := by
    have haux : ∀ l : List Nat, (∀ x ∈ l, f x = g x) → l.findSome? g = l.findSome? f := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a tl ih =>
        rw [List.findSome?_cons, List.findSome?_cons, ← hl a (List.mem_cons_self ..)]
        cases f a with
        | none => exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        | some v => rfl
    exact haux (List.range m) (fun x hx => hfg x (List.mem_range.mp hx))
  rw [heq, h]
  rfl

theorem firstPath2Split?_isSome_eq_earlyTimingPullback (xs : List (Seg P)) (s j : Nat) :
    (firstPath2Split? xs s j).isSome = earlyTimingPullback xs s j := by
  unfold firstPath2Split? earlyTimingPullback
  dsimp only
  rw [list_findSome?_isSome_iff]
  congr 1; funext extra
  cases Center.window? (xs.take j) s (s + 3 + extra) with
  | none => rfl
  | some z =>
    dsimp only
    cases (z.departureIndex? .up (xs.take j) <|> z.departureIndex? .down (xs.take j)) with
    | none => rfl
    | some k =>
      simp only [Option.bind_some]
      cases firstSeedFrom (xs.take j) (k + 1) with
      | none => rfl
      | some n =>
        simp only [Option.any_some]
        cases Center.window? (xs.take j) n j with
        | none => rfl
        | some next =>
          simp only [Option.any_some]
          by_cases h : (decide (next.cover.length ≤ 9) && expandsWith z next) = true <;> simp [h]

theorem firstPath2Split?_spec {xs : List (Seg P)} {s j k n : Nat}
    (h : firstPath2Split? xs s j = some (k, n)) :
    s + 3 ≤ k ∧ k + 1 ≤ n ∧ n + 3 ≤ j ∧ j ≤ n + 9 ∧ j ≤ xs.length ∧
    (Center.window? (xs.take j) n j).isSome = true ∧
    (Center.window? xs n j).isSome = true ∧
    Center.CanSeedCenter xs n = true ∧
    earlyTimingPullback xs s j = true := by
  have hep : earlyTimingPullback xs s j = true := by
    rw [← firstPath2Split?_isSome_eq_earlyTimingPullback, h]; rfl
  unfold firstPath2Split? at h
  dsimp only at h
  obtain ⟨extra, _, hex⟩ := list_findSome?_eq_some_iff h
  cases hwz : Center.window? (xs.take j) s (s + 3 + extra) with
  | none => simp [hwz] at hex
  | some z =>
    simp only [hwz] at hex
    cases hdep : (z.departureIndex? .up (xs.take j) <|> z.departureIndex? .down (xs.take j)) with
    | none => simp [hdep] at hex
    | some k' =>
      simp only [hdep] at hex
      cases hfs : firstSeedFrom (xs.take j) (k' + 1) with
      | none => simp [hfs] at hex
      | some n' =>
        simp only [hfs] at hex
        cases hwn : Center.window? (xs.take j) n' j with
        | none => simp [hwn] at hex
        | some next =>
          simp only [hwn] at hex
          split at hex
          · rename_i hcond
            cases hex
            have hdep_k : z.departureIndex? .up (xs.take j) = some k ∨
                z.departureIndex? .down (xs.take j) = some k := by
              cases hu : z.departureIndex? .up (xs.take j) with
              | some u =>
                simp [hu, Option.orElse] at hdep
                exact Or.inl (hdep ▸ rfl)
              | none =>
                simp [hu, Option.orElse] at hdep
                exact Or.inr hdep
            have hzstart : z.start = s := window_start_pub hwz
            have hk_ge : s + 3 ≤ k := by
              rcases hdep_k with hu | hd
              · have hta := List.find?_some (by unfold Center.departureIndex? at hu; exact hu)
                have h1 := of_decide_eq_true (Bool.and_eq_true_iff.mp hta).1
                omega
              · have hta := List.find?_some (by unfold Center.departureIndex? at hd; exact hd)
                have h1 := of_decide_eq_true (Bool.and_eq_true_iff.mp hta).1
                omega
            have hkn : k + 1 ≤ n := firstSeed_ge_pub hfs
            obtain ⟨ecov, hn3, hlen_take⟩ := win_fields hwn
            have hjlen : j ≤ xs.length := by
              simp only [List.length_take] at hlen_take; omega
            have hcov_len : next.cover.length = j - n := by
              rw [← ecov, length_extract_eq]
              simp only [List.length_take]; omega
            have hle9 : j ≤ n + 9 := by
              have h1 := of_decide_eq_true (Bool.and_eq_true_iff.mp hcond).1
              omega
            have hpref_take : (xs.take j).isPrefixOf xs = true :=
              List.isPrefixOf_iff_prefix.mpr (List.take_prefix j xs)
            have hwn_xs : (Center.window? xs n j).isSome = true := by
              rw [window?_of_prefix_pub hpref_take (by simp [List.length_take]; omega), hwn]; rfl
            have hcan_n : Center.CanSeedCenter xs n = true := by
              have hcan_take := firstSeedFrom_canSeed_pub hfs
              have hn3_take : n + 3 ≤ (xs.take j).length := by simp [List.length_take]; omega
              rw [canSeedCenter_of_prefix_pub hpref_take hn3_take]
              exact hcan_take
            exact ⟨hk_ge, hkn, hn3, hle9, hjlen, by simp [hwn], hwn_xs, hcan_n, hep⟩
          · contradiction

/-- E 项算术界 1：任意途径二扩展窗口长度至少为 7 段（`s + 7 ≤ j`）。 -/
theorem e_path2_min_len_seven {xs : List (Seg P)} {s j : Nat}
    (hep : earlyTimingPullback xs s j = true) :
    s + 7 ≤ j := by
  have his : (firstPath2Split? xs s j).isSome = true := by
    rwa [firstPath2Split?_isSome_eq_earlyTimingPullback]
  obtain ⟨⟨k, n⟩, hsp⟩ := Option.isSome_iff_exists.mp his
  obtain ⟨hk, hkn, hn3, _⟩ := firstPath2Split?_spec hsp
  omega

/-- E 项算术不可行性定理：区间长度 `< 9` 时，不可能把它拆成 3 个长度均 `≥ 3` 的连续块
    （从而任何把所有途径二块一律拆成 3 块的规则必然在 7 段 `dExpOnly7` 上违背 `MinThree` 与 `seeded`）。 -/
theorem e_no_minThree_triSplit_of_lt_nine {i j : Nat} (hlt : j - i < 9) :
    ¬ ∃ e1 e2 : Nat, i + 3 ≤ e1 ∧ e1 + 3 ≤ e2 ∧ e2 + 3 ≤ j := by
  rintro ⟨e1, e2, h1, h2, h3⟩
  omega

theorem firstPath2Trigger?_spec {xs : List (Seg P)} {i s k n j : Nat}
    (h : firstPath2Trigger? xs i s = some (k, n, j)) :
    j ≤ xs.length ∧ s + 3 ≤ k ∧ k + 1 ≤ n ∧ n + 3 ≤ j ∧ j ≤ n + 9 ∧
    blockExtWithin 9 (xs.extract i j) = true ∧
    firstPath2Split? xs s j = some (k, n) ∧
    (Center.window? xs n j).isSome = true ∧
    Center.CanSeedCenter xs n = true ∧
    earlyTimingPullback xs s j = true := by
  unfold firstPath2Trigger? at h
  obtain ⟨j', hj'mem, hj'eq⟩ := list_findSome?_eq_some_iff h
  have hj'le : j' ≤ xs.length := by have := List.mem_range.mp hj'mem; omega
  split at hj'eq
  · rename_i hcond
    cases hsp : firstPath2Split? xs s j' with
    | none => simp [hsp] at hj'eq
    | some p =>
      rcases p with ⟨k', n'⟩
      simp only [hsp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj'eq
      obtain ⟨rfl, rfl, rfl⟩ := hj'eq
      obtain ⟨hk, hkn, hn3, hle9, _, _, hwn_xs, hcan_n, hep⟩ := firstPath2Split?_spec hsp
      have hbw := (Bool.and_eq_true_iff.mp hcond).2
      exact ⟨hj'le, hk, hkn, hn3, hle9, hbw, hsp, hwn_xs, hcan_n, hep⟩
  · simp at hj'eq

theorem firstPath2Split?_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (xs : List (Seg A)) (s j : Nat) :
    firstPath2Split? (xs.map (Seg.mapEmb f)) s j = firstPath2Split? xs s j := by
  unfold firstPath2Split?
  dsimp only
  rw [← List.map_take]
  congr 1; funext extra
  rw [window?_mapEmb]
  cases Center.window? (xs.take j) s (s + 3 + extra) with
  | none => rfl
  | some z =>
    simp only [Option.map_some, departureIndex?_mapEmb]
    cases (z.departureIndex? .up (xs.take j) <|> z.departureIndex? .down (xs.take j)) with
    | none => rfl
    | some k =>
      dsimp only
      rw [firstSeedFrom_mapEmb]
      cases firstSeedFrom (xs.take j) (k + 1) with
      | none => rfl
      | some n =>
        dsimp only
        rw [window?_mapEmb]
        cases Center.window? (xs.take j) n j with
        | none => rfl
        | some next =>
          have hlen : (mapCenterEmb f next).cover.length = next.cover.length := by
            simp [Center.cover, mapCenterEmb]
          simp only [Option.map_some, hlen, expandsWith_mapEmb]

theorem firstPath2Trigger?_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (xs : List (Seg A)) (i s : Nat) :
    firstPath2Trigger? (xs.map (Seg.mapEmb f)) i s = firstPath2Trigger? xs i s := by
  unfold firstPath2Trigger?
  simp only [List.length_map]
  congr 1; funext j
  rw [list_extract_map, blockExtWithin_mapEmb, firstPath2Split?_mapEmb]

theorem firstPath2Split?_dual {A : Type u} [LinearOrder A]
    (xs : List (Seg A)) (s j : Nat) :
    firstPath2Split? (xs.map dualSeg) s j = firstPath2Split? xs s j := by
  unfold firstPath2Split?
  dsimp only
  rw [← List.map_take]
  congr 1; funext extra
  rw [window?_dual]
  cases Center.window? (xs.take j) s (s + 3 + extra) with
  | none => rfl
  | some z =>
    simp only [Option.map_some]
    have hdep_eq :
        (z.dual.departureIndex? .up ((xs.take j).map dualSeg) <|>
          z.dual.departureIndex? .down ((xs.take j).map dualSeg)) =
        (z.departureIndex? .up (xs.take j) <|> z.departureIndex? .down (xs.take j)) := by
      have h1 : z.dual.departureIndex? .up ((xs.take j).map dualSeg) = z.departureIndex? .down (xs.take j) :=
        departureIndex?_dual z .down (xs.take j)
      have h2 : z.dual.departureIndex? .down ((xs.take j).map dualSeg) = z.departureIndex? .up (xs.take j) :=
        departureIndex?_dual z .up (xs.take j)
      rw [h1, h2]
      cases hu : z.departureIndex? .up (xs.take j) with
      | none => cases hd : z.departureIndex? .down (xs.take j) <;> rfl
      | some k1 =>
        cases hd : z.departureIndex? .down (xs.take j) with
        | none => rfl
        | some k2 => exact (departureIndex_up_down_disjoint z (xs.take j) hu hd).elim
    rw [hdep_eq]
    cases (z.departureIndex? .up (xs.take j) <|> z.departureIndex? .down (xs.take j)) with
    | none => rfl
    | some k =>
      dsimp only
      rw [firstSeedFrom_dual]
      cases firstSeedFrom (xs.take j) (k + 1) with
      | none => rfl
      | some n =>
        dsimp only
        rw [window?_dual]
        cases Center.window? (xs.take j) n j with
        | none => rfl
        | some next =>
          have hlen : next.dual.cover.length = next.cover.length := by
            simp [Center.cover, Center.dual]
          simp only [Option.map_some, hlen, expandsWith_dual]

theorem firstPath2Trigger?_dual {A : Type u} [LinearOrder A]
    (xs : List (Seg A)) (i s : Nat) :
    firstPath2Trigger? (xs.map dualSeg) i s = firstPath2Trigger? xs i s := by
  unfold firstPath2Trigger?
  simp only [List.length_map]
  congr 1; funext j
  rw [list_extract_map, blockExtWithin_dual, firstPath2Split?_dual]

theorem firstPath2Split?_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {s j : Nat} (hj : j ≤ xs.length) :
    firstPath2Split? ys s j = firstPath2Split? xs s j := by
  obtain ⟨rest, rfl⟩ := List.isPrefixOf_iff_prefix.mp hp
  unfold firstPath2Split?
  simp only [List.take_append_of_le_length hj]

theorem firstPath2Trigger?_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {i s k n j : Nat} (h : firstPath2Trigger? xs i s = some (k, n, j)) :
    firstPath2Trigger? ys i s = some (k, n, j) := by
  have hlen := length_le_of_prefix_pub hp
  unfold firstPath2Trigger? at h ⊢
  apply findSome?_range_prefix _ _ (by omega) _ h
  intro t ht
  have htle : t ≤ xs.length := by omega
  rw [extract_of_prefix_pub hp htle, firstPath2Split?_of_prefix hp htle]

theorem firstPath2Trigger?_gt_len_of_none {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {i s k n j : Nat}
    (hnone : firstPath2Trigger? xs i s = none)
    (hsome : firstPath2Trigger? ys i s = some (k, n, j)) :
    xs.length < j := by
  by_contra hle
  have hle' : j ≤ xs.length := Nat.le_of_not_lt hle
  obtain ⟨_, hk, _, hn3, _, hbw, hsp, _⟩ := firstPath2Trigger?_spec hsome
  have hmem : j ∈ List.range (xs.length + 1) := List.mem_range.mpr (by omega)
  unfold firstPath2Trigger? at hnone
  have hfn := (list_findSome?_eq_none_iff.mp hnone) j hmem
  rw [extract_of_prefix_pub hp hle'] at hbw
  rw [firstPath2Split?_of_prefix hp hle'] at hsp
  have hs3 : s + 3 ≤ j := by omega
  simp [hs3, hbw, hsp] at hfn

end Path2Decomposition

/-! ## 第一候选（E1 正面）：`expandTwoRule`（途径二切为两段，满足全部 8 条性质） -/

section ExpandTwo

universe u
variable {P : Type u} [LinearOrder P]

/-- 途径二二段分裂状态机。 -/
inductive ExpandTwoState where
  | fresh
  | second (e2 : Nat)
  | invalid
  deriving DecidableEq

/-- 沿块首步进 `cur → next` 更新二段分裂状态。
    注：当无九段窗口时，若途径二在 `cur` 触发 `(k0, n0, j0)` 且 `next = n0`，则进入 `.second j0`；
    若 `next ≠ n0` 且已脱核（`s + extRun xs s < xs.length`），保持 `.fresh`，从而非途径二任意合法历史在
    前缀延拓下不因后续更远处的途径二而失效。 -/
def stepExpandTwoState (xs : List (Seg P)) (st : ExpandTwoState) (cur next : Nat) : ExpandTwoState :=
  if !(cur < next && next ≤ xs.length) then .invalid
  else match st with
  | .invalid => .invalid
  | .second j0 => if next == j0 then .fresh else .invalid
  | .fresh =>
    match firstSeedFrom xs cur with
    | none => .invalid
    | some s =>
      if (Center.window? xs s (s + 9)).isSome then
        if next == s + 9 then .fresh else .invalid
      else
        match firstPath2Trigger? xs cur s with
        | some (_, n0, j0) =>
          if next == n0 then .second j0
          else if s + extRun xs s < xs.length then .fresh
          else .invalid
        | none =>
          if s + extRun xs s < xs.length then .fresh else .invalid

/-- 沿升序块首链推进状态机。 -/
def walkExpandTwoState (xs : List (Seg P)) : ExpandTwoState → List Nat → ExpandTwoState
  | st, [] => st
  | st, [_] => st
  | st, cur :: next :: rest =>
    walkExpandTwoState xs (stepExpandTwoState xs st cur next) (next :: rest)

/-- 由 `past` 和当前块首 `i` 计算二段分裂状态。 -/
def evalExpandTwoState (xs : List (Seg P)) (past : List Nat) (i : Nat) : ExpandTwoState :=
  walkExpandTwoState xs .fresh (past.reverse ++ [i])

/-- `expandTwoRule` 的块类别：与 `carryNineRule CarryNineParams.default` 逐分支相同，
    仅当无九段窗口且 `firstPath2Trigger? xs i s = some (_, n0, j0)` 时，
    先出 `[i, n0)`（类别 1），再由 `.second j0` 出 `[n0, j0)`（类别 1）。 -/
def expandTwoClass (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Option Nat :=
  if j > xs.length || j ≤ i then none
  else match evalExpandTwoState xs past i with
  | .invalid => none
  | .second j0 => if j == j0 then some 1 else none
  | .fresh =>
    match firstSeedFrom xs i with
    | none => none
    | some s =>
      if j < s + 3 then none
      else if (Center.window? xs s (s + 9)).isSome then
        if j == s + 9 then
          if nineAt xs s then some 1 else some 0
        else none
      else match firstPath2Trigger? xs i s with
      | some (_, n0, _) => if j == n0 then some 1 else none
      | none =>
        if s + 9 ≤ j then none
        else match Center.window? xs s j, xs[j]? with
        | some z, some leave => if decide (¬ z.extendsWith leave) then some 0 else none
        | _, _ => none

def expandTwoScore (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Option Nat :=
  match expandTwoClass xs past i j with
  | some 1 => some (if (List.range j).any (fun t => expandTwoClass xs past i t == some 1) then 1 else 2)
  | some 0 => some 0
  | _ => none

def expandTwoConfirmed (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Bool :=
  expandTwoScore xs past i j == some 2

/-- E1 正面候选 `BlockRule`：途径二扩展表示为上层两段 `[i, n0)` 与 `[n0, j0)`。 -/
def expandTwoRule : BlockRule.{u} where
  rank _ xs past i j := expandTwoScore xs past i j
  confirmed _ xs past i j := expandTwoConfirmed xs past i j

private def ExpandTwoValid (xs : List (Seg P)) (i : Nat) : ExpandTwoState → Prop
  | .fresh => True
  | .second j0 => i + 3 ≤ j0 ∧ j0 ≤ xs.length ∧ Center.CanSeedCenter xs i = true
  | .invalid => False

private theorem stepExpandTwoState_valid {xs : List (Seg P)} {cur next : Nat} {st : ExpandTwoState}
    (hne : stepExpandTwoState xs st cur next ≠ .invalid) :
    ExpandTwoValid xs next (stepExpandTwoState xs st cur next) := by
  unfold stepExpandTwoState at hne ⊢
  split at hne
  · contradiction
  · rename_i hok
    simp only [hok]
    cases st with
    | invalid => contradiction
    | second j0 =>
      simp only [] at hne ⊢
      split at hne
      · rename_i hne'; simp [hne', ExpandTwoValid]
      · contradiction
    | fresh =>
      simp only [] at hne ⊢
      cases hs : firstSeedFrom xs cur with
      | none => simp [hs] at hne
      | some s =>
        simp only [hs] at hne ⊢
        by_cases hw9 : (Center.window? xs s (s + 9)).isSome = true
        · simp only [hw9, ↓reduceIte] at hne ⊢
          split at hne
          · rename_i hne'; simp [hne', ExpandTwoValid]
          · contradiction
        · have hw9f : (Center.window? xs s (s + 9)).isSome = false := Bool.eq_false_iff.mpr hw9
          simp only [hw9f, Bool.false_eq_true, ↓reduceIte] at hne ⊢
          cases htr : firstPath2Trigger? xs cur s with
          | none =>
            simp only [htr] at hne ⊢
            split at hne
            · rename_i hext; simp [hext, ExpandTwoValid]
            · contradiction
          | some t =>
            rcases t with ⟨k0, n0, j0⟩
            simp only [htr] at hne ⊢
            by_cases hnn : (next == n0) = true
            · have heq := beq_iff_eq.mp hnn
              subst heq
              obtain ⟨hjle, _, _, hn3, _, _, _, _, hcan, _⟩ := firstPath2Trigger?_spec htr
              simp only [hnn, ↓reduceIte, ExpandTwoValid]
              exact ⟨hn3, hjle, hcan⟩
            · simp only [hnn, Bool.false_eq_true, ↓reduceIte] at hne ⊢
              split at hne
              · rename_i hext; simp [hext, ExpandTwoValid]
              · contradiction

private theorem walkExpandTwoState_valid (xs : List (Seg P)) :
    ∀ (l : List Nat) (st : ExpandTwoState) (last : Nat),
      ExpandTwoValid xs last st →
      walkExpandTwoState xs st (last :: l) ≠ .invalid →
      ExpandTwoValid xs ((last :: l).getLast (List.cons_ne_nil _ _))
        (walkExpandTwoState xs st (last :: l))
  | [], st, last, hv, _ => hv
  | next :: rest, st, cur, _, hne => by
    change walkExpandTwoState xs (stepExpandTwoState xs st cur next) (next :: rest) ≠ .invalid at hne
    have hstep_ne : stepExpandTwoState xs st cur next ≠ .invalid := by
      intro hinv
      rw [hinv] at hne
      have hstay : ∀ r, walkExpandTwoState xs .invalid r = .invalid := by
        intro r
        induction r with
        | nil => rfl
        | cons a tl ih =>
          cases tl with
          | nil => rfl
          | cons b tl2 =>
            change walkExpandTwoState xs (stepExpandTwoState xs .invalid a b) (b :: tl2) = .invalid
            have : stepExpandTwoState xs .invalid a b = .invalid := by
              unfold stepExpandTwoState; split <;> rfl
            rw [this]; exact ih
      exact hne (hstay _)
    have hv' := stepExpandTwoState_valid hstep_ne
    exact walkExpandTwoState_valid xs rest (stepExpandTwoState xs st cur next) next hv' hne

private theorem evalExpandTwoState_valid {xs : List (Seg P)} {past : List Nat} {i : Nat}
    (hne : evalExpandTwoState xs past i ≠ .invalid) :
    ExpandTwoValid xs i (evalExpandTwoState xs past i) := by
  unfold evalExpandTwoState at hne ⊢
  cases hrev : past.reverse with
  | nil =>
    simp only [List.nil_append]
    exact trivial
  | cons a tl =>
    rw [hrev] at hne
    rw [List.cons_append] at hne ⊢
    have hv := walkExpandTwoState_valid xs (tl ++ [i]) .fresh a trivial hne
    simpa using hv

private theorem expandTwoClass_le_one {xs : List (Seg P)} {past : List Nat} {i j c : Nat}
    (h : expandTwoClass xs past i j = some c) : c = 0 ∨ c = 1 := by
  unfold expandTwoClass at h
  by_cases hg : (decide (j > xs.length) || decide (j ≤ i)) = true
  · simp [hg] at h
  · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte] at h
    cases hst : evalExpandTwoState xs past i with
    | invalid => simp [hst] at h
    | second j0 =>
      simp only [hst] at h
      split at h
      · cases h; exact Or.inr rfl
      · contradiction
    | fresh =>
      simp only [hst] at h
      cases hs : firstSeedFrom xs i with
      | none => simp [hs] at h
      | some s =>
        simp only [hs] at h
        split at h
        · contradiction
        · split at h
          · split at h
            · split at h <;> (cases h; simp)
            · contradiction
          · cases htr : firstPath2Trigger? xs i s with
            | some _ =>
              simp only [htr] at h
              split at h
              · cases h; exact Or.inr rfl
              · contradiction
            | none =>
              simp only [htr] at h
              split at h
              · contradiction
              · cases hwj : Center.window? xs s j with
                | none => simp [hwj] at h
                | some z =>
                  cases hxj : xs[j]? with
                  | none => simp [hwj, hxj] at h
                  | some leave =>
                    simp only [hwj, hxj] at h
                    split at h
                    · cases h; exact Or.inl rfl
                    · contradiction

private theorem expandTwoClass_bounds {xs : List (Seg P)} {past : List Nat} {i j c : Nat}
    (h : expandTwoClass xs past i j = some c) :
    i + 3 ≤ j ∧ j ≤ xs.length ∧
    ∃ t, i ≤ t ∧ t + 3 ≤ j ∧ Center.CanSeedCenter xs t = true := by
  unfold expandTwoClass at h
  by_cases hg : (decide (j > xs.length) || decide (j ≤ i)) = true
  · simp [hg] at h
  · have hgf : (decide (j > xs.length) || decide (j ≤ i)) = false := Bool.eq_false_iff.mpr hg
    have hjle : j ≤ xs.length := by
      have := (Bool.or_eq_false_iff.mp hgf).1; simp at this; omega
    have hij : i < j := by
      have := (Bool.or_eq_false_iff.mp hgf).2; simp at this; omega
    simp only [hgf, Bool.false_eq_true, ↓reduceIte] at h
    cases hst : evalExpandTwoState xs past i with
    | invalid => simp [hst] at h
    | second j0 =>
      simp only [hst] at h
      split at h
      · rename_i heq
        have hjeq := beq_iff_eq.mp heq
        subst hjeq
        have hv := evalExpandTwoState_valid (by simp [hst] : evalExpandTwoState xs past i ≠ .invalid)
        rw [hst] at hv
        exact ⟨hv.1, hv.2.1, i, le_refl _, hv.1, hv.2.2⟩
      · contradiction
    | fresh =>
      simp only [hst] at h
      cases hs : firstSeedFrom xs i with
      | none => simp [hs] at h
      | some s =>
        simp only [hs] at h
        have his : i ≤ s := firstSeed_ge_pub hs
        have hcan : Center.CanSeedCenter xs s = true := firstSeedFrom_canSeed_pub hs
        split at h
        · contradiction
        · rename_i hjge
          exact ⟨by omega, hjle, s, his, by omega, hcan⟩

/-- E1 性质 1：`expandTwoRule` 满足 `MinThree`。 -/
theorem expandTwo_minThree : MinThree expandTwoRule.{u} := by
  intro A _ k xs past i j sc hrank
  change expandTwoScore xs past i j = some sc at hrank
  unfold expandTwoScore at hrank
  cases hc : expandTwoClass xs past i j with
  | none => simp [hc] at hrank
  | some c => exact (expandTwoClass_bounds hc).1

/-- E1 性质 2：`expandTwoRule` 满足唯一占优 `DeterministicRule`。 -/
theorem expandTwo_det : DeterministicRule expandTwoRule.{u} := by
  intro A _ k xs past i
  dsimp only
  intro hne
  have huniq_cls1 : ∀ target,
      (∀ t, expandTwoClass xs past i t = some 1 ↔ t = target) →
      (∀ t, expandTwoClass xs past i t ≠ some 0) →
      i < target → target ≤ xs.length →
      ((expandTwoRule.ends k xs past i).filter
        (fun p => expandTwoRule.preferred k xs past i p.1)).length = 1 := by
    intro target h1 h0 hit htl
    have hscore : ∀ t, expandTwoRule.rank k xs past i t = if t == target then some 2 else none := by
      intro t
      change expandTwoScore xs past i t = _
      unfold expandTwoScore
      cases hc : expandTwoClass xs past i t with
      | none =>
        have hne' : t ≠ target := by intro ht; subst ht; have := (h1 t).mpr rfl; rw [hc] at this; contradiction
        simp [hne']
      | some v =>
        rcases expandTwoClass_le_one hc with rfl | rfl
        · exact (h0 t hc).elim
        · have ht : t = target := (h1 t).mp hc
          subst ht
          have hno_lt : (List.range t).any (fun u => expandTwoClass xs past i u == some 1) = false := by
            apply List.any_eq_false.mpr
            intro u hu
            have hult := List.mem_range.mp hu
            cases hcu : expandTwoClass xs past i u with
            | none => simp
            | some cv =>
              by_cases h1u : cv = 1
              · subst h1u; have := (h1 u).mp hcu; omega
              · simp [h1u]
          simp [hno_lt]
    have hends : expandTwoRule.ends k xs past i = [(target, 2)] := by
      unfold BlockRule.ends
      have hfl : ∀ l : List Nat, l.Nodup → target ∈ l →
          (l.filterMap fun j => if i < j then (if j == target then some 2 else none).map (fun s => (j, s)) else none) =
            [(target, 2)] := by
        intro l hnd hmem
        induction l with
        | nil => simp at hmem
        | cons hd tl ih =>
          rw [List.nodup_cons] at hnd
          rw [List.filterMap_cons]
          rcases List.mem_cons.mp hmem with rfl | htl'
          · simp only [hit, beq_self_eq_true, ↓reduceIte, Option.map_some]
            have hrest : (tl.filterMap fun j => if i < j then (if j == target then some 2 else none).map (fun s => (j, s)) else none) = [] := by
              apply List.filterMap_eq_nil_iff.mpr
              intro x hx
              have hxa : x ≠ target := fun h => hnd.1 (h ▸ hx)
              simp [hxa]
            rw [hrest]
          · have hat : hd ≠ target := fun h => hnd.1 (h ▸ htl')
            have hhd : (if i < hd then (if hd == target then some 2 else none).map (fun s => (hd, s)) else none) = none := by
              simp [hat]
            rw [hhd]; exact ih hnd.2 htl'
      simp only [hscore]
      exact hfl (List.range (xs.length + 1)) List.nodup_range (List.mem_range.mpr (by omega))
    rw [hends]
    have hpref : expandTwoRule.preferred k xs past i target = true := by
      unfold BlockRule.preferred
      rw [hscore target, hends]
      simp [hit, htl]
    simp [hpref]
  have huniq_cls0 : ∀ target,
      (∀ t, expandTwoClass xs past i t = some 0 ↔ t = target) →
      (∀ t, expandTwoClass xs past i t ≠ some 1) →
      i < target → target ≤ xs.length →
      ((expandTwoRule.ends k xs past i).filter
        (fun p => expandTwoRule.preferred k xs past i p.1)).length = 1 := by
    intro target h0 h1 hit htl
    have hscore : ∀ t, expandTwoRule.rank k xs past i t = if t == target then some 0 else none := by
      intro t
      change expandTwoScore xs past i t = _
      unfold expandTwoScore
      cases hc : expandTwoClass xs past i t with
      | none =>
        have hne' : t ≠ target := by intro ht; subst ht; have := (h0 t).mpr rfl; rw [hc] at this; contradiction
        simp [hne']
      | some v =>
        rcases expandTwoClass_le_one hc with rfl | rfl
        · have ht : t = target := (h0 t).mp hc
          subst ht; simp
        · exact (h1 t hc).elim
    have hends : expandTwoRule.ends k xs past i = [(target, 0)] := by
      unfold BlockRule.ends
      have hfl : ∀ l : List Nat, l.Nodup → target ∈ l →
          (l.filterMap fun j => if i < j then (if j == target then some 0 else none).map (fun s => (j, s)) else none) =
            [(target, 0)] := by
        intro l hnd hmem
        induction l with
        | nil => simp at hmem
        | cons hd tl ih =>
          rw [List.nodup_cons] at hnd
          rw [List.filterMap_cons]
          rcases List.mem_cons.mp hmem with rfl | htl'
          · simp only [hit, beq_self_eq_true, ↓reduceIte, Option.map_some]
            have hrest : (tl.filterMap fun j => if i < j then (if j == target then some 0 else none).map (fun s => (j, s)) else none) = [] := by
              apply List.filterMap_eq_nil_iff.mpr
              intro x hx
              have hxa : x ≠ target := fun h => hnd.1 (h ▸ hx)
              simp [hxa]
            rw [hrest]
          · have hat : hd ≠ target := fun h => hnd.1 (h ▸ htl')
            have hhd : (if i < hd then (if hd == target then some 0 else none).map (fun s => (hd, s)) else none) = none := by
              simp [hat]
            rw [hhd]; exact ih hnd.2 htl'
      simp only [hscore]
      exact hfl (List.range (xs.length + 1)) List.nodup_range (List.mem_range.mpr (by omega))
    rw [hends]
    have hpref : expandTwoRule.preferred k xs past i target = true := by
      unfold BlockRule.preferred
      rw [hscore target, hends]
      simp [hit, htl]
    simp [hpref]
  -- 从 ends ≠ [] 推出存在一个合法尾 j0
  obtain ⟨⟨j0, sc0⟩, hmem0⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨hij0, hj0le, hrank0⟩ := mem_ends expandTwoRule k xs hmem0
  change expandTwoScore xs past i j0 = some sc0 at hrank0
  have hc0 : ∃ v, expandTwoClass xs past i j0 = some v := by
    unfold expandTwoScore at hrank0
    cases hc : expandTwoClass xs past i j0 with
    | none => simp [hc] at hrank0
    | some v => exact ⟨v, rfl⟩
  obtain ⟨v0, hv0⟩ := hc0
  cases hst : evalExpandTwoState xs past i with
  | invalid =>
    unfold expandTwoClass at hv0; simp [hst] at hv0
  | second e2 =>
    have hv := evalExpandTwoState_valid (by simp [hst] : evalExpandTwoState xs past i ≠ .invalid)
    rw [hst] at hv
    obtain ⟨hv1, hv2, _⟩ := hv
    apply huniq_cls1 e2
    · intro t; unfold expandTwoClass; rw [hst]
      constructor
      · intro h
        by_cases hg : (decide (t > xs.length) || decide (t ≤ i)) = true
        · simp [hg] at h
        · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · exact beq_iff_eq.mp (by assumption)
          · contradiction
      · intro ht; rw [ht]
        have hng : (decide (e2 > xs.length) || decide (e2 ≤ i)) = false := by
          rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
        simp [hng]
    · intro t h; unfold expandTwoClass at h
      by_cases hg : (decide (t > xs.length) || decide (t ≤ i)) = true
      · simp [hg] at h
      · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte, hst] at h
        split at h
        · cases h
        · contradiction
    · omega
    · exact hv2
  | fresh =>
    cases hs : firstSeedFrom xs i with
    | none => unfold expandTwoClass at hv0; simp [hst, hs] at hv0
    | some s =>
      have his := firstSeed_ge_pub hs
      by_cases hw9 : (Center.window? xs s (s + 9)).isSome = true
      · obtain ⟨_, hlen9, _⟩ := (window?_some_iff_bounds xs s (s + 9)).mp hw9
        by_cases hna : nineAt xs s = true
        · apply huniq_cls1 (s + 9)
          · intro t; unfold expandTwoClass
            constructor
            · intro h
              by_cases hg : (decide (t > xs.length) || decide (t ≤ i)) = true
              · simp [hg] at h
              · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte, hst, hs] at h
                split at h
                · contradiction
                · split at h
                  · exact beq_iff_eq.mp (by assumption)
                  · contradiction
            · intro ht; rw [ht]
              have hng : (decide (s + 9 > xs.length) || decide (s + 9 ≤ i)) = false := by
                rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
              simp [hng, hst, hs, hw9, hna]
          · intro t h; unfold expandTwoClass at h
            by_cases hg : (decide (t > xs.length) || decide (t ≤ i)) = true
            · simp [hg] at h
            · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte, hst, hs] at h
              split at h
              · contradiction
              · split at h
                · simp at h
                · contradiction
          · omega
          · exact hlen9
        · have hnaf : nineAt xs s = false := Bool.eq_false_iff.mpr hna
          apply huniq_cls0 (s + 9)
          · intro t; unfold expandTwoClass
            constructor
            · intro h
              by_cases hg : (decide (t > xs.length) || decide (t ≤ i)) = true
              · simp [hg] at h
              · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte, hst, hs] at h
                split at h
                · contradiction
                · split at h
                  · exact beq_iff_eq.mp (by assumption)
                  · contradiction
            · intro ht; rw [ht]
              have hng : (decide (s + 9 > xs.length) || decide (s + 9 ≤ i)) = false := by
                rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
              simp [hng, hst, hs, hw9, hnaf]
          · intro t h; unfold expandTwoClass at h
            by_cases hg : (decide (t > xs.length) || decide (t ≤ i)) = true
            · simp [hg] at h
            · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte, hst, hs] at h
              split at h
              · contradiction
              · split at h
                · simp at h
                · contradiction
          · omega
          · exact hlen9
      · have hw9f : (Center.window? xs s (s + 9)).isSome = false := Bool.eq_false_iff.mpr hw9
        cases htr : firstPath2Trigger? xs i s with
        | some t =>
          rcases t with ⟨k0, n0, j1⟩
          obtain ⟨hj1le, hk0, hkn0, hn03, _⟩ := firstPath2Trigger?_spec htr
          apply huniq_cls1 n0
          · intro t; unfold expandTwoClass
            constructor
            · intro h
              by_cases hg : (decide (t > xs.length) || decide (t ≤ i)) = true
              · simp [hg] at h
              · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte, hst, hs] at h
                split at h
                · contradiction
                · simp only [htr] at h
                  split at h
                  · exact beq_iff_eq.mp (by assumption)
                  · contradiction
            · intro ht; rw [ht]
              have hng : (decide (n0 > xs.length) || decide (n0 ≤ i)) = false := by
                rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
              have hge3 : ¬ n0 < s + 3 := by omega
              simp [hng, hst, hs, hge3, hw9f, htr]
          · intro t h; unfold expandTwoClass at h
            by_cases hg : (decide (t > xs.length) || decide (t ≤ i)) = true
            · simp [hg] at h
            · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte, hst, hs] at h
              split at h
              · contradiction
              · simp only [htr] at h
                split at h
                · cases h
                · contradiction
          · omega
          · omega
        | none =>
          -- 普通脱核：唯一可能块尾为 j0 = s + extRun xs s
          have hno1 : ∀ t, expandTwoClass xs past i t ≠ some 1 := by
            intro t h
            unfold expandTwoClass at h
            by_cases hg : (decide (t > xs.length) || decide (t ≤ i)) = true
            · simp [hg] at h
            · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte, hst, hs] at h
              split at h
              · contradiction
              · simp only [htr] at h
                split at h
                · contradiction
                · cases hwj : Center.window? xs s t with
                  | none => simp [hwj] at h
                  | some z =>
                    cases hxj : xs[t]? with
                    | none => simp [hwj, hxj] at h
                    | some leave =>
                      simp only [hwj, hxj] at h
                      split at h
                      · cases h
                      · contradiction
          have hv0_0 : expandTwoClass xs past i j0 = some 0 := by
            rcases expandTwoClass_le_one hv0 with rfl | rfl
            · exact hv0
            · exact (hno1 j0 hv0).elim
          have hcls0_eq : ∀ t, expandTwoClass xs past i t = some 0 → t = j0 := by
            intro t ht
            have unpack : ∀ u, expandTwoClass xs past i u = some 0 →
                u ≤ xs.length ∧ s + 3 ≤ u ∧
                ∃ z leave, Center.window? xs s u = some z ∧ xs[u]? = some leave ∧ ¬ z.extendsWith leave := by
              intro u hu
              unfold expandTwoClass at hu
              by_cases hg : (decide (u > xs.length) || decide (u ≤ i)) = true
              · simp [hg] at hu
              · have hgf := Bool.eq_false_iff.mpr hg
                have hule : u ≤ xs.length := by have := (Bool.or_eq_false_iff.mp hgf).1; simp at this; omega
                simp only [hgf, Bool.false_eq_true, ↓reduceIte, hst, hs] at hu
                split at hu
                · contradiction
                · rename_i hge
                  simp only [htr] at hu
                  split at hu
                  · contradiction
                  · cases hw : Center.window? xs s u with
                    | none => simp [hw] at hu
                    | some z =>
                      cases hxu : xs[u]? with
                      | none => simp [hw, hxu] at hu
                      | some leave =>
                        simp only [hw, hxu] at hu
                        split at hu
                        · exact ⟨hule, by omega, z, leave, rfl, rfl, of_decide_eq_true (by assumption)⟩
                        · contradiction
            obtain ⟨_, _, z1, l1, hw1, hx1, hno1'⟩ := unpack t ht
            obtain ⟨_, _, z2, l2, hw2, hx2, hno2'⟩ := unpack j0 hv0_0
            by_contra hne'
            rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
            · exact hno1' (before_longer hw1 hw2 hlt hx1)
            · exact hno2' (before_longer hw2 hw1 hgt hx2)
          exact huniq_cls0 j0 (fun t => ⟨hcls0_eq t, fun h => h ▸ hv0_0⟩) hno1 hij0 hj0le

/-- E1 性质 3：`expandTwoRule` 满足 `TopZeroUnique`（唯一规范塔存在且任意二规范塔切点逐行相等）。 -/
theorem expandTwo_topZeroUnique (dir : CoarseDirPolicy) (base : AltSeq P) :
    ∃ a : TopZeroDecomp expandTwoRule.{u} dir base,
      ∀ b : TopZeroDecomp expandTwoRule.{u} dir base, a.val.sameCuts b.val :=
  PreTower.TopZero.z3 expandTwo_det (fun k xs p i j sc h => expandTwo_minThree k xs p i j sc h)

/-- E1 性质 4：`contracts`。 -/
theorem expandTwo_contracts (k : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!(expandTwoRule.rank k xs past i j).isSome || decide (i < j ∧ j ≤ xs.length)) = true := by
  change (!(expandTwoScore xs past i j).isSome || decide (i < j ∧ j ≤ xs.length)) = true
  cases hr : expandTwoScore xs past i j with
  | none => rfl
  | some sc =>
    unfold expandTwoScore at hr
    cases hc : expandTwoClass xs past i j with
    | none => simp [hc] at hr
    | some c =>
      obtain ⟨h3, hle, _⟩ := expandTwoClass_bounds hc
      simp [show i < j by omega, hle]

/-- E1 性质 5：`seeded`。 -/
theorem expandTwo_seeded (k : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!(expandTwoRule.rank k xs past i j).isSome ||
      (decide (i + 3 ≤ j) &&
        (List.range (j - i - 2)).any (fun n => Center.CanSeedCenter xs (i + n)))) = true := by
  change (!(expandTwoScore xs past i j).isSome || _) = true
  cases hr : expandTwoScore xs past i j with
  | none => rfl
  | some sc =>
    unfold expandTwoScore at hr
    cases hc : expandTwoClass xs past i j with
    | none => simp [hc] at hr
    | some c =>
      obtain ⟨h3, _, t, hit, ht3, hcan⟩ := expandTwoClass_bounds hc
      simp only [Option.isSome_some, Bool.not_true, Bool.false_or, Bool.and_eq_true_iff,
        decide_eq_true_eq, List.any_eq_true, List.mem_range]
      exact ⟨h3, t - i, by omega, by rwa [show i + (t - i) = t by omega]⟩

private theorem stepExpandTwoState_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (xs : List (Seg A)) (st : ExpandTwoState) (cur next : Nat) :
    stepExpandTwoState (xs.map (Seg.mapEmb f)) st cur next = stepExpandTwoState xs st cur next := by
  unfold stepExpandTwoState
  simp only [List.length_map, firstSeedFrom_mapEmb, window?_isSome_mapEmb,
    firstPath2Trigger?_mapEmb, extRun_mapEmb]

private theorem walkExpandTwoState_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (xs : List (Seg A)) :
    ∀ (st : ExpandTwoState) (l : List Nat),
      walkExpandTwoState (xs.map (Seg.mapEmb f)) st l = walkExpandTwoState xs st l
  | _, [] => rfl
  | _, [_] => rfl
  | st, a :: b :: rest => by
    simp only [walkExpandTwoState, stepExpandTwoState_mapEmb]
    exact walkExpandTwoState_mapEmb f xs _ (b :: rest)

private theorem expandTwoClass_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    expandTwoClass (xs.map (Seg.mapEmb f)) past i j = expandTwoClass xs past i j := by
  unfold expandTwoClass evalExpandTwoState
  rw [walkExpandTwoState_mapEmb]
  simp only [List.length_map, firstSeedFrom_mapEmb, window?_isSome_mapEmb,
    nineAt_mapEmb, firstPath2Trigger?_mapEmb]
  by_cases hg : (decide (j > xs.length) || decide (j ≤ i)) = true
  · simp [hg]
  · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte]
    cases walkExpandTwoState xs .fresh (past.reverse ++ [i]) with
    | invalid | second _ => rfl
    | fresh =>
      cases firstSeedFrom xs i with
      | none => rfl
      | some s =>
        dsimp only
        split
        · rfl
        · split
          · rfl
          · cases firstPath2Trigger? xs i s with
            | some _ => rfl
            | none =>
              dsimp only
              split
              · rfl
              · rw [window?_mapEmb, List.getElem?_map]
                cases Center.window? xs s j with
                | none => rfl
                | some z =>
                  cases xs[j]? with
                  | none => rfl
                  | some leave =>
                    have hcore : (mapCenterEmb f z).core = mapBarEmb f z.core := by
                      simp only [Center.core, mapCenterEmb, seedBounds_mapEmb, mapBarEmb]
                    simp only [Option.map_some, Center.extendsWith, hcore, Seg.mapEmb,
                      overlaps_mapEmb_iff]

/-- E1 性质 6：`orderInvariant`。 -/
theorem expandTwo_orderInvariant {A B : Type u} [LinearOrder A] [LinearOrder B]
    (k : Nat) (xs : List (Seg A)) (f : OrderEmb A B) (past : List Nat) (i j : Nat) :
    expandTwoRule.rank k (xs.map (Seg.mapEmb f)) past i j = expandTwoRule.rank k xs past i j ∧
    expandTwoRule.confirmed k (xs.map (Seg.mapEmb f)) past i j = expandTwoRule.confirmed k xs past i j := by
  have hsc : expandTwoScore (xs.map (Seg.mapEmb f)) past i j = expandTwoScore xs past i j := by
    unfold expandTwoScore; simp only [expandTwoClass_mapEmb]
  exact ⟨hsc, by unfold expandTwoRule expandTwoConfirmed; simp [hsc]⟩

private theorem stepExpandTwoState_dual {A : Type u} [LinearOrder A]
    (xs : List (Seg A)) (st : ExpandTwoState) (cur next : Nat) :
    stepExpandTwoState (xs.map dualSeg) st cur next = stepExpandTwoState xs st cur next := by
  unfold stepExpandTwoState
  simp only [List.length_map, firstSeedFrom_dual, window?_isSome_dual,
    firstPath2Trigger?_dual, extRun_dual]

private theorem walkExpandTwoState_dual {A : Type u} [LinearOrder A] (xs : List (Seg A)) :
    ∀ (st : ExpandTwoState) (l : List Nat),
      walkExpandTwoState (xs.map dualSeg) st l = walkExpandTwoState xs st l
  | _, [] => rfl
  | _, [_] => rfl
  | st, a :: b :: rest => by
    simp only [walkExpandTwoState, stepExpandTwoState_dual]
    exact walkExpandTwoState_dual xs _ (b :: rest)

private theorem expandTwoClass_dual {A : Type u} [LinearOrder A]
    (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    expandTwoClass (xs.map dualSeg) past i j = expandTwoClass xs past i j := by
  unfold expandTwoClass evalExpandTwoState
  rw [walkExpandTwoState_dual]
  simp only [List.length_map, firstSeedFrom_dual, window?_isSome_dual,
    nineAt_dual, firstPath2Trigger?_dual]
  by_cases hg : (decide (j > xs.length) || decide (j ≤ i)) = true
  · simp [hg]
  · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte]
    cases walkExpandTwoState xs .fresh (past.reverse ++ [i]) with
    | invalid | second _ => rfl
    | fresh =>
      cases firstSeedFrom xs i with
      | none => rfl
      | some s =>
        dsimp only
        split
        · rfl
        · split
          · rfl
          · cases firstPath2Trigger? xs i s with
            | some _ => rfl
            | none =>
              dsimp only
              split
              · rfl
              · rw [window?_dual, List.getElem?_map]
                cases Center.window? xs s j with
                | none => rfl
                | some z =>
                  cases xs[j]? with
                  | none => rfl
                  | some leave =>
                    have hcore : z.dual.core = dualBar z.core := by
                      simp only [Center.core, Center.dual, seedBounds_dual, dualBar]
                    simp only [Option.map_some, Center.extendsWith, hcore, dualSeg,
                      overlaps_dual_iff]

/-- E1 性质 7：`mirrorInvariant`。 -/
theorem expandTwo_mirrorInvariant {A : Type u} [LinearOrder A]
    (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    expandTwoRule.rank k (xs.map dualSeg) past i j = expandTwoRule.rank k xs past i j ∧
    expandTwoRule.confirmed k (xs.map dualSeg) past i j = expandTwoRule.confirmed k xs past i j := by
  have hsc : expandTwoScore (xs.map dualSeg) past i j = expandTwoScore xs past i j := by
    unfold expandTwoScore; simp only [expandTwoClass_dual]
  exact ⟨hsc, by unfold expandTwoRule expandTwoConfirmed; simp [hsc]⟩

/-- 尾段冻结谓词：在前缀 `xs` 中，位置 `n0` 要么不足 3 段，要么已形成且一直延续到 `xs.length`
    而未满 9 段（因此 `n0` 在 `xs` 内既不能继续步进，也不可能产生任何合法或已确认块）。 -/
private def TailFrozen (xs : List (Seg P)) (n0 : Nat) : Prop :=
  xs.length < n0 + 3 ∨
  ((Center.window? xs n0 xs.length).isSome = true ∧ xs.length < n0 + 9)

private theorem tailFrozen_of_future_path2 {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {n0 j0 : Nat} (hgt : xs.length < j0) (hle9 : j0 ≤ n0 + 9)
    (hwn : (Center.window? ys n0 j0).isSome = true) :
    TailFrozen xs n0 := by
  by_cases hlt3 : xs.length < n0 + 3
  · exact Or.inl hlt3
  · right
    refine ⟨?_, by omega⟩
    have hw_ys : (Center.window? ys n0 xs.length).isSome = true :=
      window?_prefix xs.length hwn (by omega) (by omega)
    rwa [← window?_of_prefix_pub hp (le_refl xs.length)]

private theorem firstSeedFrom_eq_self_of_window {xs : List (Seg P)} {n0 : Nat}
    (hw : (Center.window? xs n0 (n0 + 3)).isSome = true) :
    firstSeedFrom xs n0 = some n0 := by
  obtain ⟨_, hlen3, _⟩ := (window?_some_iff_bounds xs n0 (n0 + 3)).mp hw
  unfold firstSeedFrom
  rw [find?_map_range_eq_some_iff_pub]
  exact ⟨le_refl _, by omega, hw, fun k hk1 hk2 => by omega⟩

private theorem firstSeedFrom_none_of_lt3 {xs : List (Seg P)} {n0 : Nat}
    (hlt : xs.length < n0 + 3) :
    firstSeedFrom xs n0 = none := by
  cases h : firstSeedFrom xs n0 with
  | none => rfl
  | some s =>
    have hge := firstSeed_ge_pub h
    obtain ⟨_, hlen3, _⟩ := (window?_some_iff_bounds xs s (s + 3)).mp (firstSeedFrom_window_pub h)
    omega

private theorem tailFrozen_no_step {xs : List (Seg P)} {n0 : Nat}
    (hf : TailFrozen xs n0) (next : Nat) :
    stepExpandTwoState xs .fresh n0 next = .invalid := by
  unfold stepExpandTwoState
  split
  · rfl
  · rcases hf with hlt3 | ⟨hwend, hlt9⟩
    · rw [firstSeedFrom_none_of_lt3 hlt3]
    · obtain ⟨_, hn3, _⟩ := (window?_some_iff_bounds xs n0 xs.length).mp hwend
      have hw3 := window?_prefix (n0 + 3) hwend (le_refl _) (by omega)
      rw [firstSeedFrom_eq_self_of_window hw3]
      have hnow9 : (Center.window? xs n0 (n0 + 9)).isSome = false := by
        cases h9 : Center.window? xs n0 (n0 + 9) with
        | none => rfl
        | some z => have := (win_fields h9).2.2; omega
      have hext_ge : xs.length ≤ n0 + extRun xs n0 := by
        have hwend' : (Center.window? xs n0 (n0 + (xs.length - n0))).isSome = true := by
          rwa [show n0 + (xs.length - n0) = xs.length by omega]
        have := le_extRun_of_window?_pub hwend'; omega
      have hnot_ext : ¬ n0 + extRun xs n0 < xs.length := by omega
      have hnotr : firstPath2Trigger? xs n0 n0 = none := by
        cases htr : firstPath2Trigger? xs n0 n0 with
        | none => rfl
        | some t =>
          rcases t with ⟨k', n', j'⟩
          obtain ⟨hj'le, _, _, _, _, _, _, _, _, hep⟩ := firstPath2Trigger?_spec htr
          have hlt := earlyTimingPullback_breaks_core_lt_pub hj'le hep
          omega
      simp [hnow9, hnotr, hnot_ext]

private theorem tailFrozen_no_class {xs : List (Seg P)} {past : List Nat} {n0 j : Nat}
    (hf : TailFrozen xs n0) (hfr : evalExpandTwoState xs past n0 = .fresh) :
    expandTwoClass xs past n0 j = none := by
  unfold expandTwoClass
  by_cases hg : (decide (j > xs.length) || decide (j ≤ n0)) = true
  · simp [hg]
  · have hgf : (decide (j > xs.length) || decide (j ≤ n0)) = false := Bool.eq_false_iff.mpr hg
    have hjle : j ≤ xs.length := by have := (Bool.or_eq_false_iff.mp hgf).1; simp at this; omega
    simp only [hgf, Bool.false_eq_true, ↓reduceIte, hfr]
    rcases hf with hlt3 | ⟨hwend, hlt9⟩
    · rw [firstSeedFrom_none_of_lt3 hlt3]
    · obtain ⟨_, hn3, _⟩ := (window?_some_iff_bounds xs n0 xs.length).mp hwend
      have hw3 := window?_prefix (n0 + 3) hwend (le_refl _) (by omega)
      rw [firstSeedFrom_eq_self_of_window hw3]
      dsimp only
      split
      · rfl
      · have hnow9 : (Center.window? xs n0 (n0 + 9)).isSome = false := by
          cases h9 : Center.window? xs n0 (n0 + 9) with
          | none => rfl
          | some z => have := (win_fields h9).2.2; omega
        have hext_ge : xs.length ≤ n0 + extRun xs n0 := by
          have hwend' : (Center.window? xs n0 (n0 + (xs.length - n0))).isSome = true := by
            rwa [show n0 + (xs.length - n0) = xs.length by omega]
          have := le_extRun_of_window?_pub hwend'; omega
        have hnotr : firstPath2Trigger? xs n0 n0 = none := by
          cases htr : firstPath2Trigger? xs n0 n0 with
          | none => rfl
          | some t =>
            rcases t with ⟨k', n', j'⟩
            obtain ⟨hj'le, _, _, _, _, _, _, _, _, hep⟩ := firstPath2Trigger?_spec htr
            have hlt := earlyTimingPullback_breaks_core_lt_pub hj'le hep
            omega
        simp only [hnow9, Bool.false_eq_true, ↓reduceIte, hnotr]
        have hlt9j : ¬ n0 + 9 ≤ j := by omega
        simp only [hlt9j, ↓reduceIte]
        cases hwj : Center.window? xs n0 j with
        | none => rfl
        | some z =>
          cases hxj : xs[j]? with
          | none => rfl
          | some leave =>
            have hjlt : j < xs.length := by
              by_contra hge
              rw [List.getElem?_eq_none (by omega)] at hxj; contradiction
            obtain ⟨zend, hzend⟩ := Option.isSome_iff_exists.mp hwend
            have hext : z.extendsWith leave := before_longer hwj hzend hjlt hxj
            simp [hext]

private theorem stepExpandTwoState_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {st : ExpandTwoState} {cur next : Nat}
    (hne : stepExpandTwoState xs st cur next ≠ .invalid) :
    stepExpandTwoState ys st cur next = stepExpandTwoState xs st cur next ∨
    (stepExpandTwoState xs st cur next = .fresh ∧ TailFrozen xs next) := by
  have hlen := length_le_of_prefix_pub hp
  unfold stepExpandTwoState at hne ⊢
  by_cases hokx : (cur < next && next ≤ xs.length) = true
  · have hoky : (cur < next && next ≤ ys.length) = true := by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hokx
      simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at h1 h2 ⊢
      exact ⟨h1, le_trans h2 hlen⟩
    simp only [hokx, hoky, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hne ⊢
    cases st with
    | invalid => contradiction
    | second j0 => left; rfl
    | fresh =>
      cases hs : firstSeedFrom xs cur with
      | none => simp [hs] at hne
      | some s =>
        have hsy := firstSeedFrom_of_prefix_pub hp hs
        have hws := firstSeedFrom_window_pub hs
        simp only [hs, hsy] at hne ⊢
        by_cases hw9 : (Center.window? xs s (s + 9)).isSome = true
        · obtain ⟨_, hlen9, _⟩ := (window?_some_iff_bounds xs s (s + 9)).mp hw9
          have hw9y : (Center.window? ys s (s + 9)).isSome = true := by
            rwa [window?_of_prefix_pub hp hlen9]
          left; simp [hw9, hw9y]
        · have hw9f : (Center.window? xs s (s + 9)).isSome = false := Bool.eq_false_iff.mpr hw9
          simp only [hw9f, Bool.false_eq_true, ↓reduceIte] at hne ⊢
          cases htr : firstPath2Trigger? xs cur s with
          | some t =>
            rcases t with ⟨k0, n0, j0⟩
            obtain ⟨hj0le, _, _, _, _, _, _, _, _, hep0⟩ := firstPath2Trigger?_spec htr
            have hext_lt : s + extRun xs s < xs.length := by
              have := earlyTimingPullback_breaks_core_lt_pub hj0le hep0; omega
            have hw9yf : (Center.window? ys s (s + 9)).isSome = false := by
              by_cases h9le : s + 9 ≤ xs.length
              · rw [window?_of_prefix_pub hp h9le]; exact hw9f
              · exact window9_none_of_prefix_of_extRun_lt hp hws hext_lt hw9f
            have htry := firstPath2Trigger?_of_prefix hp htr
            have hexty : extRun ys s = extRun xs s := extRun_of_prefix_pub hp hws hext_lt
            left
            simp only [hw9yf, Bool.false_eq_true, ↓reduceIte, htry, hexty]
            by_cases hnn : (next == n0) = true
            · simp [hnn]
            · simp [hnn, hext_lt, show s + extRun xs s < ys.length by omega]
          | none =>
            simp only [htr] at hne ⊢
            by_cases hext_lt : s + extRun xs s < xs.length
            · have hw9yf : (Center.window? ys s (s + 9)).isSome = false :=
                window9_none_of_prefix_of_extRun_lt hp hws hext_lt hw9f
              have hexty : extRun ys s = extRun xs s := extRun_of_prefix_pub hp hws hext_lt
              simp only [hw9yf, Bool.false_eq_true, ↓reduceIte, hext_lt, hexty,
                show s + extRun xs s < ys.length by omega]
              cases htry : firstPath2Trigger? ys cur s with
              | none => left; rfl
              | some t =>
                rcases t with ⟨k0, n0, j0⟩
                by_cases hnn : (next == n0) = true
                · right
                  have heq := beq_iff_eq.mp hnn
                  subst heq
                  have hgt := firstPath2Trigger?_gt_len_of_none hp htr htry
                  obtain ⟨_, _, _, _, hle9, _, _, hwn_y, _, _⟩ := firstPath2Trigger?_spec htry
                  exact ⟨trivial, tailFrozen_of_future_path2 hp hgt hle9 hwn_y⟩
                · left; simp [hnn]
            · simp [hext_lt] at hne
  · have hokxf : (cur < next && next ≤ xs.length) = false := Bool.eq_false_iff.mpr hokx
    simp [hokxf] at hne

private theorem walkExpandTwoState_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true) :
    ∀ (l : List Nat) (st : ExpandTwoState) (head : Nat),
      walkExpandTwoState xs st (head :: l) ≠ .invalid →
      walkExpandTwoState ys st (head :: l) = walkExpandTwoState xs st (head :: l) ∨
      (walkExpandTwoState xs st (head :: l) = .fresh ∧
       TailFrozen xs ((head :: l).getLast (List.cons_ne_nil _ _)))
  | [], st, _, _ => Or.inl rfl
  | next :: rest, st, cur, hne => by
    change walkExpandTwoState xs (stepExpandTwoState xs st cur next) (next :: rest) ≠ .invalid at hne
    have hstay_inv : ∀ r, walkExpandTwoState xs .invalid r = .invalid := by
      intro r
      induction r with
      | nil => rfl
      | cons a tl ih =>
        cases tl with
        | nil => rfl
        | cons b tl2 =>
          change walkExpandTwoState xs (stepExpandTwoState xs .invalid a b) (b :: tl2) = .invalid
          have : stepExpandTwoState xs .invalid a b = .invalid := by
            unfold stepExpandTwoState; split <;> rfl
          rw [this]; exact ih
    have hstep_ne : stepExpandTwoState xs st cur next ≠ .invalid := by
      intro hinv; rw [hinv, hstay_inv] at hne; exact hne rfl
    rcases stepExpandTwoState_of_prefix hp hstep_ne with heq | ⟨hfr, htf⟩
    · change walkExpandTwoState ys (stepExpandTwoState ys st cur next) (next :: rest) = _ ∨ _
      rw [heq]
      exact walkExpandTwoState_of_prefix hp rest (stepExpandTwoState xs st cur next) next hne
    · cases rest with
      | nil =>
        right
        exact ⟨by simpa [walkExpandTwoState] using hfr, by simpa using htf⟩
      | cons next2 rest2 =>
        change walkExpandTwoState xs (stepExpandTwoState xs st cur next) (next :: next2 :: rest2) ≠ .invalid at hne
        rw [hfr] at hne
        change walkExpandTwoState xs (stepExpandTwoState xs .fresh next next2) (next2 :: rest2) ≠ .invalid at hne
        rw [tailFrozen_no_step htf next2, hstay_inv] at hne
        exact (hne rfl).elim

private theorem evalExpandTwoState_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {past : List Nat} {i : Nat}
    (hne : evalExpandTwoState xs past i ≠ .invalid) :
    evalExpandTwoState ys past i = evalExpandTwoState xs past i ∨
    (evalExpandTwoState xs past i = .fresh ∧ TailFrozen xs i) := by
  unfold evalExpandTwoState at hne ⊢
  cases hrev : past.reverse with
  | nil => left; rfl
  | cons a tl =>
    rw [hrev] at hne
    rw [List.cons_append] at hne ⊢
    rcases walkExpandTwoState_of_prefix hp (tl ++ [i]) .fresh a hne with heq | ⟨hfr, htf⟩
    · exact Or.inl heq
    · right
      exact ⟨hfr, by simpa using htf⟩

/-- E1 性质 8：`stable`（已确认块在任意前缀延拓下保持得分、占优与确认）。 -/
theorem expandTwo_stable (k : Nat) (xs ys : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!expandTwoRule.confirmed k xs past i j || !(xs.isPrefixOf ys) ||
      ((expandTwoRule.rank k xs past i j).isSome &&
       expandTwoRule.preferred k xs past i j &&
       decide (expandTwoRule.rank k ys past i j = expandTwoRule.rank k xs past i j) &&
       expandTwoRule.preferred k ys past i j &&
       expandTwoRule.confirmed k ys past i j)) = true := by
  by_cases hconf : expandTwoRule.confirmed k xs past i j = true
  · by_cases hp : xs.isPrefixOf ys = true
    · have hsc2 : expandTwoScore xs past i j = some 2 := beq_iff_eq.mp hconf
      have hcls1 : expandTwoClass xs past i j = some 1 := by
        unfold expandTwoScore at hsc2
        cases hc : expandTwoClass xs past i j with
        | none => simp [hc] at hsc2
        | some v =>
          cases v with
          | zero => simp [hc] at hsc2
          | succ v' =>
            cases v' with
            | zero => rfl
            | succ _ => simp [hc] at hsc2
      obtain ⟨h3, hjle, _⟩ := expandTwoClass_bounds hcls1
      have hlen := length_le_of_prefix_pub hp
      have hst_ne : evalExpandTwoState xs past i ≠ .invalid := by
        intro hinv; unfold expandTwoClass at hcls1; simp [hinv] at hcls1
      have hst_eq : evalExpandTwoState ys past i = evalExpandTwoState xs past i := by
        rcases evalExpandTwoState_of_prefix hp hst_ne with heq | ⟨hfr, htf⟩
        · exact heq
        · have := tailFrozen_no_class (j := j) htf hfr
          rw [this] at hcls1; contradiction
      -- 证明 ys 上在 (past, i) 处整个 expandTwoClass 逐点相等（因处于唯一确认分支！）
      have hcls_eq : ∀ t, expandTwoClass ys past i t = expandTwoClass xs past i t := by
        intro t
        unfold expandTwoClass at hcls1 ⊢
        have hngj : (decide (j > xs.length) || decide (j ≤ i)) = false := by
          rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
        simp only [hngj, Bool.false_eq_true, ↓reduceIte] at hcls1
        rw [hst_eq]
        cases hst : evalExpandTwoState xs past i with
        | invalid => exact (hst_ne hst).elim
        | second j0 =>
          rw [hst] at hcls1
          have hv := evalExpandTwoState_valid hst_ne
          rw [hst] at hv
          obtain ⟨hv1, hv2, _⟩ := hv
          by_cases ht : t = j0
          · rw [ht]
            have hx : (decide (j0 > xs.length) || decide (j0 ≤ i)) = false := by
              rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
            have hy : (decide (j0 > ys.length) || decide (j0 ≤ i)) = false := by
              rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
            simp [hx, hy]
          · by_cases hgx : (decide (t > xs.length) || decide (t ≤ i)) = true <;>
            by_cases hgy : (decide (t > ys.length) || decide (t ≤ i)) = true <;>
            simp [hgx, hgy, ht]
        | fresh =>
          rw [hst] at hcls1
          cases hs : firstSeedFrom xs i with
          | none => simp [hs] at hcls1
          | some s =>
            have hsy := firstSeedFrom_of_prefix_pub hp hs
            have hws := firstSeedFrom_window_pub hs
            have his := firstSeed_ge_pub hs
            simp only [hs] at hcls1
            have hjge3 : ¬ j < s + 3 := by
              intro hlt; simp [hlt] at hcls1
            simp only [hjge3, ↓reduceIte] at hcls1
            by_cases hw9 : (Center.window? xs s (s + 9)).isSome = true
            · obtain ⟨_, hlen9, _⟩ := (window?_some_iff_bounds xs s (s + 9)).mp hw9
              have hw9y : (Center.window? ys s (s + 9)).isSome = true := by
                rwa [window?_of_prefix_pub hp hlen9]
              have hnay : nineAt ys s = nineAt xs s := nineAt_of_prefix_pub hp hlen9
              by_cases ht : t = s + 9
              · rw [ht]
                have hx : (decide (s + 9 > xs.length) || decide (s + 9 ≤ i)) = false := by
                  rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
                have hy : (decide (s + 9 > ys.length) || decide (s + 9 ≤ i)) = false := by
                  rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
                simp [hx, hy, hsy, hw9, hw9y, hnay]
              · by_cases hgx : (decide (t > xs.length) || decide (t ≤ i)) = true <;>
                by_cases hgy : (decide (t > ys.length) || decide (t ≤ i)) = true <;>
                by_cases ht3 : t < s + 3 <;>
                simp [hgx, hgy, hsy, ht3, hw9, hw9y, ht]
            · have hw9f : (Center.window? xs s (s + 9)).isSome = false := Bool.eq_false_iff.mpr hw9
              simp only [hw9f, Bool.false_eq_true, ↓reduceIte] at hcls1
              cases htr : firstPath2Trigger? xs i s with
              | none =>
                simp only [htr] at hcls1
                split at hcls1
                · contradiction
                · cases hwj : Center.window? xs s j with
                  | none => simp [hwj] at hcls1
                  | some z =>
                    cases hxj : xs[j]? with
                    | none => simp [hwj, hxj] at hcls1
                    | some leave =>
                      simp only [hwj, hxj] at hcls1
                      split at hcls1
                      · cases hcls1
                      · contradiction
              | some tr =>
                rcases tr with ⟨k0, n0, j0⟩
                obtain ⟨hj0le, hk0, hkn0, hn03, _, _, _, _, _, hep0⟩ := firstPath2Trigger?_spec htr
                have hext_lt : s + extRun xs s < xs.length := by
                  have := earlyTimingPullback_breaks_core_lt_pub hj0le hep0; omega
                have hw9yf : (Center.window? ys s (s + 9)).isSome = false := by
                  by_cases h9le : s + 9 ≤ xs.length
                  · rw [window?_of_prefix_pub hp h9le]; exact hw9f
                  · exact window9_none_of_prefix_of_extRun_lt hp hws hext_lt hw9f
                have htry := firstPath2Trigger?_of_prefix hp htr
                by_cases ht : t = n0
                · rw [ht]
                  have hx : (decide (n0 > xs.length) || decide (n0 ≤ i)) = false := by
                    rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
                  have hy : (decide (n0 > ys.length) || decide (n0 ≤ i)) = false := by
                    rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
                  have hn0ge3 : ¬ n0 < s + 3 := by omega
                  simp [hx, hy, hsy, hn0ge3, hw9f, hw9yf, htr, htry]
                · by_cases hgx : (decide (t > xs.length) || decide (t ≤ i)) = true <;>
                  by_cases hgy : (decide (t > ys.length) || decide (t ≤ i)) = true <;>
                  by_cases ht3 : t < s + 3 <;>
                  simp [hgx, hgy, hsy, ht3, hw9f, hw9yf, htr, htry, ht]
      have hsc_eq : ∀ t, expandTwoScore ys past i t = expandTwoScore xs past i t := by
        intro t; unfold expandTwoScore; simp only [hcls_eq]
      have hscore_le2 : ∀ (zs : List (Seg P)) (t sc : Nat),
          expandTwoScore zs past i t = some sc → sc ≤ 2 := by
        intro zs t sc h
        unfold expandTwoScore at h
        cases hc : expandTwoClass zs past i t with
        | none => simp [hc] at h
        | some v =>
          cases v with
          | zero => simp [hc] at h; omega
          | succ v' =>
            cases v' with
            | zero =>
              simp only [hc] at h; split at h <;> (cases h; omega)
            | succ _ => simp [hc] at h
      have hpref_xs : expandTwoRule.preferred k xs past i j = true := by
        unfold BlockRule.preferred
        have hrk : expandTwoRule.rank k xs past i j = some 2 := hsc2
        rw [hrk]
        simp only [show i < j by omega, hjle, and_self, decide_true, Bool.true_and, List.all_eq_true]
        intro ⟨t, sct⟩ hm
        obtain ⟨_, _, hrt⟩ := mem_ends expandTwoRule k xs hm
        exact decide_eq_true (hscore_le2 xs t sct hrt)
      have hpref_ys : expandTwoRule.preferred k ys past i j = true := by
        unfold BlockRule.preferred
        have hrk : expandTwoRule.rank k ys past i j = some 2 := by
          change expandTwoScore ys past i j = some 2; rw [hsc_eq j, hsc2]
        rw [hrk]
        simp only [show i < j by omega, show j ≤ ys.length by omega, and_self, decide_true,
          Bool.true_and, List.all_eq_true]
        intro ⟨t, sct⟩ hm
        obtain ⟨_, _, hrt⟩ := mem_ends expandTwoRule k ys hm
        exact decide_eq_true (hscore_le2 ys t sct hrt)
      have hconf_ys : expandTwoRule.confirmed k ys past i j = true := by
        change (expandTwoScore ys past i j == some 2) = true
        rw [hsc_eq j, hsc2]; rfl
      have hrk_xs : expandTwoRule.rank k xs past i j = some 2 := hsc2
      have hrk_ys : expandTwoRule.rank k ys past i j = expandTwoRule.rank k xs past i j := hsc_eq j
      simp [hconf, hp, hrk_xs, hrk_ys, hpref_xs, hpref_ys, hconf_ys]
    · simp [hp]
  · simp [hconf]

/-- E1 总定理：`expandTwoRule` 满足全部 5 条 `InterfaceLaws`。 -/
theorem expandTwo_interfaceLaws : InterfaceLaws expandTwoRule.{u} := by
  intro A B _ _ k xs ys f past i j
  unfold checkStageInterfaceLaws
  have h1 := expandTwo_contracts k xs past i j
  have h2 := expandTwo_seeded k xs past i j
  have h3 := expandTwo_orderInvariant k xs f past i j
  have h4 := expandTwo_mirrorInvariant k xs past i j
  have h5 := expandTwo_stable k xs ys past i j
  simp only [h1, h2, h3.1, h3.2, h4.1, h4.2, h5, decide_true, Bool.and_self]

/-- 15 段深度 2 见证（在 `dExpOnly7` 后接第 3 个同核块 `[7, 11)` 与脱离块 `[11, 14)` 及 1 段尾段）：
    `expandTwoRule` 产生 2 层塔 `[[0, 4, 7, 11, 14], [0, 11]]`，而 `carryNineRule default` 留在 1 层 `[[0, 7, 11, 14]]`。 -/
def expandTwoDepth2Witness15 : Zigzag Nat :=
  ⟨⟨segsOfPrices [0, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 5, 4, 5, 2, 3], by decide⟩, by decide⟩

/-- E1 内核求值核验：7 段 `dExpOnly7` 裂成 2 个上层段；15 段见证形成第 1 层中枢块 `[0, 11]`。 -/
theorem expandTwo_witness_eval :
    (evalTower (carryNineRule CarryNineParams.default) dExpOnly7.val).1 = [[0, 7]] ∧
    (evalTower expandTwoRule dExpOnly7.val).1 = [[0, 4, 7]] ∧
    (evalTower (carryNineRule CarryNineParams.default) expandTwoDepth2Witness15.val).1 = [[0, 7, 11, 14]] ∧
    (evalTower expandTwoRule expandTwoDepth2Witness15.val).1 = [[0, 4, 7, 11, 14], [0, 11]] :=
  ⟨rfl, rfl, rfl, rfl⟩

end ExpandTwo

/-! ## 第二候选（E2 反面）：`expandThreeRule`（途径二强拆三段，精确指明坏掉的三条性质） -/

section ExpandThree

universe u
variable {P : Type u} [LinearOrder P]

/-- 途径二强拆三段状态机：`[i, k0)`、`[k0, n0)`、`[n0, j0)`。 -/
inductive ExpandThreeState where
  | fresh
  | mid (n0 j0 : Nat)
  | last (j0 : Nat)
  | invalid
  deriving DecidableEq

def stepExpandThreeState (xs : List (Seg P)) (st : ExpandThreeState) (cur next : Nat) : ExpandThreeState :=
  if !(cur < next && next ≤ xs.length) then .invalid
  else match st with
  | .invalid => .invalid
  | .mid n0 j0 => if next == n0 then .last j0 else .invalid
  | .last j0 => if next == j0 then .fresh else .invalid
  | .fresh =>
    match firstSeedFrom xs cur with
    | none => .invalid
    | some s =>
      if (Center.window? xs s (s + 9)).isSome then
        if next == s + 9 then .fresh else .invalid
      else
        match firstPath2Trigger? xs cur s with
        | some (k0, n0, j0) =>
          if next == k0 then .mid n0 j0
          else if s + extRun xs s < xs.length then .fresh
          else .invalid
        | none =>
          if s + extRun xs s < xs.length then .fresh else .invalid

def walkExpandThreeState (xs : List (Seg P)) : ExpandThreeState → List Nat → ExpandThreeState
  | st, [] => st
  | st, [_] => st
  | st, cur :: next :: rest =>
    walkExpandThreeState xs (stepExpandThreeState xs st cur next) (next :: rest)

def evalExpandThreeState (xs : List (Seg P)) (past : List Nat) (i : Nat) : ExpandThreeState :=
  walkExpandThreeState xs .fresh (past.reverse ++ [i])

def expandThreeClass (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Option Nat :=
  if j > xs.length || j ≤ i then none
  else match evalExpandThreeState xs past i with
  | .invalid => none
  | .mid n0 _ => if j == n0 then some 1 else none
  | .last j0 => if j == j0 then some 1 else none
  | .fresh =>
    match firstSeedFrom xs i with
    | none => none
    | some s =>
      if j < s + 3 then none
      else if (Center.window? xs s (s + 9)).isSome then
        if j == s + 9 then
          if nineAt xs s then some 1 else some 0
        else none
      else match firstPath2Trigger? xs i s with
      | some (k0, _, _) => if j == k0 then some 1 else none
      | none =>
        if s + 9 ≤ j then none
        else match Center.window? xs s j, xs[j]? with
        | some z, some leave => if decide (¬ z.extendsWith leave) then some 0 else none
        | _, _ => none

def expandThreeScore (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Option Nat :=
  match expandThreeClass xs past i j with
  | some 1 => some (if (List.range j).any (fun t => expandThreeClass xs past i t == some 1) then 1 else 2)
  | some 0 => some 0
  | _ => none

def expandThreeConfirmed (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Bool :=
  expandThreeScore xs past i j == some 2

/-- E2 反面候选 `BlockRule`：强行把途径二拆成 `[i, k0)`、`[k0, n0)`、`[n0, j0)` 三块。 -/
def expandThreeRule : BlockRule.{u} where
  rank _ xs past i j := expandThreeScore xs past i j
  confirmed _ xs past i j := expandThreeConfirmed xs past i j

private def ExpandThreeValid (xs : List (Seg P)) (i : Nat) : ExpandThreeState → Prop
  | .fresh => True
  | .mid n0 j0 => i < n0 ∧ n0 + 3 ≤ j0 ∧ j0 ≤ xs.length
  | .last j0 => i + 3 ≤ j0 ∧ j0 ≤ xs.length
  | .invalid => False

private theorem stepExpandThreeState_valid {xs : List (Seg P)} {cur next : Nat} {st : ExpandThreeState}
    (hv : ExpandThreeValid xs cur st)
    (hne : stepExpandThreeState xs st cur next ≠ .invalid) :
    ExpandThreeValid xs next (stepExpandThreeState xs st cur next) := by
  unfold stepExpandThreeState at hne ⊢
  split at hne
  · contradiction
  · rename_i hok
    simp only [hok]
    cases st with
    | invalid => contradiction
    | mid n0 j0 =>
      simp only [] at hne ⊢
      split at hne
      · rename_i hne'
        have heq := beq_iff_eq.mp hne'
        subst heq
        simp only [hne', ↓reduceIte, ExpandThreeValid]
        exact ⟨hv.2.1, hv.2.2⟩
      · contradiction
    | last j0 =>
      simp only [] at hne ⊢
      split at hne
      · rename_i hne'; simp [hne', ExpandThreeValid]
      · contradiction
    | fresh =>
      simp only [] at hne ⊢
      cases hs : firstSeedFrom xs cur with
      | none => simp [hs] at hne
      | some s =>
        simp only [hs] at hne ⊢
        by_cases hw9 : (Center.window? xs s (s + 9)).isSome = true
        · simp only [hw9, ↓reduceIte] at hne ⊢
          split at hne
          · rename_i hne'; simp [hne', ExpandThreeValid]
          · contradiction
        · have hw9f : (Center.window? xs s (s + 9)).isSome = false := Bool.eq_false_iff.mpr hw9
          simp only [hw9f, Bool.false_eq_true, ↓reduceIte] at hne ⊢
          cases htr : firstPath2Trigger? xs cur s with
          | none =>
            simp only [htr] at hne ⊢
            split at hne
            · rename_i hext; simp [hext, ExpandThreeValid]
            · contradiction
          | some t =>
            rcases t with ⟨k0, n0, j0⟩
            simp only [htr] at hne ⊢
            by_cases hnk : (next == k0) = true
            · have heq := beq_iff_eq.mp hnk
              subst heq
              obtain ⟨hjle, _, hkn, hn3, _⟩ := firstPath2Trigger?_spec htr
              simp only [hnk, ↓reduceIte, ExpandThreeValid]
              exact ⟨by omega, hn3, hjle⟩
            · simp only [hnk, Bool.false_eq_true, ↓reduceIte] at hne ⊢
              split at hne
              · rename_i hext; simp [hext, ExpandThreeValid]
              · contradiction

private theorem walkExpandThreeState_valid (xs : List (Seg P)) :
    ∀ (l : List Nat) (st : ExpandThreeState) (last : Nat),
      ExpandThreeValid xs last st →
      walkExpandThreeState xs st (last :: l) ≠ .invalid →
      ExpandThreeValid xs ((last :: l).getLast (List.cons_ne_nil _ _))
        (walkExpandThreeState xs st (last :: l))
  | [], st, last, hv, _ => hv
  | next :: rest, st, cur, hv, hne => by
    change walkExpandThreeState xs (stepExpandThreeState xs st cur next) (next :: rest) ≠ .invalid at hne
    have hstep_ne : stepExpandThreeState xs st cur next ≠ .invalid := by
      intro hinv
      rw [hinv] at hne
      have hstay : ∀ r, walkExpandThreeState xs .invalid r = .invalid := by
        intro r
        induction r with
        | nil => rfl
        | cons a tl ih =>
          cases tl with
          | nil => rfl
          | cons b tl2 =>
            change walkExpandThreeState xs (stepExpandThreeState xs .invalid a b) (b :: tl2) = .invalid
            have : stepExpandThreeState xs .invalid a b = .invalid := by
              unfold stepExpandThreeState; split <;> rfl
            rw [this]; exact ih
      exact hne (hstay _)
    exact walkExpandThreeState_valid xs rest (stepExpandThreeState xs st cur next) next
      (stepExpandThreeState_valid hv hstep_ne) hne

private theorem evalExpandThreeState_valid {xs : List (Seg P)} {past : List Nat} {i : Nat}
    (hne : evalExpandThreeState xs past i ≠ .invalid) :
    ExpandThreeValid xs i (evalExpandThreeState xs past i) := by
  unfold evalExpandThreeState at hne ⊢
  cases hrev : past.reverse with
  | nil => exact trivial
  | cons a tl =>
    rw [hrev] at hne
    rw [List.cons_append] at hne ⊢
    have hv := walkExpandThreeState_valid xs (tl ++ [i]) .fresh a trivial hne
    simpa using hv

private theorem expandThreeClass_le_one {xs : List (Seg P)} {past : List Nat} {i j c : Nat}
    (h : expandThreeClass xs past i j = some c) : c = 0 ∨ c = 1 := by
  unfold expandThreeClass at h
  by_cases hg : (decide (j > xs.length) || decide (j ≤ i)) = true
  · simp [hg] at h
  · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte] at h
    cases hst : evalExpandThreeState xs past i with
    | invalid => simp [hst] at h
    | mid _ _ =>
      simp only [hst] at h
      split at h
      · cases h; exact Or.inr rfl
      · contradiction
    | last _ =>
      simp only [hst] at h
      split at h
      · cases h; exact Or.inr rfl
      · contradiction
    | fresh =>
      simp only [hst] at h
      cases hs : firstSeedFrom xs i with
      | none => simp [hs] at h
      | some s =>
        simp only [hs] at h
        split at h
        · contradiction
        · split at h
          · split at h
            · split at h <;> (cases h; simp)
            · contradiction
          · cases htr : firstPath2Trigger? xs i s with
            | some _ =>
              simp only [htr] at h
              split at h
              · cases h; exact Or.inr rfl
              · contradiction
            | none =>
              simp only [htr] at h
              split at h
              · contradiction
              · cases hwj : Center.window? xs s j with
                | none => simp [hwj] at h
                | some z =>
                  cases hxj : xs[j]? with
                  | none => simp [hwj, hxj] at h
                  | some leave =>
                    simp only [hwj, hxj] at h
                    split at h
                    · cases h; exact Or.inl rfl
                    · contradiction

/-- E2 成立项：`contracts`。 -/
theorem expandThree_contracts (k : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!(expandThreeRule.rank k xs past i j).isSome || decide (i < j ∧ j ≤ xs.length)) = true := by
  change (!(expandThreeScore xs past i j).isSome || decide (i < j ∧ j ≤ xs.length)) = true
  cases hr : expandThreeScore xs past i j with
  | none => rfl
  | some sc =>
    unfold expandThreeScore at hr
    cases hc : expandThreeClass xs past i j with
    | none => simp [hc] at hr
    | some c =>
      unfold expandThreeClass at hc
      by_cases hg : (decide (j > xs.length) || decide (j ≤ i)) = true
      · simp [hg] at hc
      · have hgf := Bool.eq_false_iff.mpr hg
        have hjle : j ≤ xs.length := by have := (Bool.or_eq_false_iff.mp hgf).1; simp at this; omega
        have hij : i < j := by have := (Bool.or_eq_false_iff.mp hgf).2; simp at this; omega
        simp [hij, hjle]

private theorem stepExpandThreeState_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (xs : List (Seg A)) (st : ExpandThreeState) (cur next : Nat) :
    stepExpandThreeState (xs.map (Seg.mapEmb f)) st cur next = stepExpandThreeState xs st cur next := by
  unfold stepExpandThreeState
  simp only [List.length_map, firstSeedFrom_mapEmb, window?_isSome_mapEmb,
    firstPath2Trigger?_mapEmb, extRun_mapEmb]

private theorem walkExpandThreeState_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (xs : List (Seg A)) :
    ∀ (st : ExpandThreeState) (l : List Nat),
      walkExpandThreeState (xs.map (Seg.mapEmb f)) st l = walkExpandThreeState xs st l
  | _, [] => rfl
  | _, [_] => rfl
  | st, a :: b :: rest => by
    simp only [walkExpandThreeState, stepExpandThreeState_mapEmb]
    exact walkExpandThreeState_mapEmb f xs _ (b :: rest)

private theorem expandThreeClass_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    expandThreeClass (xs.map (Seg.mapEmb f)) past i j = expandThreeClass xs past i j := by
  unfold expandThreeClass evalExpandThreeState
  rw [walkExpandThreeState_mapEmb]
  simp only [List.length_map, firstSeedFrom_mapEmb, window?_isSome_mapEmb,
    nineAt_mapEmb, firstPath2Trigger?_mapEmb]
  by_cases hg : (decide (j > xs.length) || decide (j ≤ i)) = true
  · simp [hg]
  · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte]
    cases walkExpandThreeState xs .fresh (past.reverse ++ [i]) with
    | invalid | mid _ _ | last _ => rfl
    | fresh =>
      cases firstSeedFrom xs i with
      | none => rfl
      | some s =>
        dsimp only
        split
        · rfl
        · split
          · rfl
          · cases firstPath2Trigger? xs i s with
            | some _ => rfl
            | none =>
              dsimp only
              split
              · rfl
              · rw [window?_mapEmb, List.getElem?_map]
                cases Center.window? xs s j with
                | none => rfl
                | some z =>
                  cases xs[j]? with
                  | none => rfl
                  | some leave =>
                    have hcore : (mapCenterEmb f z).core = mapBarEmb f z.core := by
                      simp only [Center.core, mapCenterEmb, seedBounds_mapEmb, mapBarEmb]
                    simp only [Option.map_some, Center.extendsWith, hcore, Seg.mapEmb,
                      overlaps_mapEmb_iff]

/-- E2 成立项：`orderInvariant`。 -/
theorem expandThree_orderInvariant {A B : Type u} [LinearOrder A] [LinearOrder B]
    (k : Nat) (xs : List (Seg A)) (f : OrderEmb A B) (past : List Nat) (i j : Nat) :
    expandThreeRule.rank k (xs.map (Seg.mapEmb f)) past i j = expandThreeRule.rank k xs past i j ∧
    expandThreeRule.confirmed k (xs.map (Seg.mapEmb f)) past i j = expandThreeRule.confirmed k xs past i j := by
  have hsc : expandThreeScore (xs.map (Seg.mapEmb f)) past i j = expandThreeScore xs past i j := by
    unfold expandThreeScore; simp only [expandThreeClass_mapEmb]
  exact ⟨hsc, by unfold expandThreeRule expandThreeConfirmed; simp [hsc]⟩

private theorem stepExpandThreeState_dual {A : Type u} [LinearOrder A]
    (xs : List (Seg A)) (st : ExpandThreeState) (cur next : Nat) :
    stepExpandThreeState (xs.map dualSeg) st cur next = stepExpandThreeState xs st cur next := by
  unfold stepExpandThreeState
  simp only [List.length_map, firstSeedFrom_dual, window?_isSome_dual,
    firstPath2Trigger?_dual, extRun_dual]

private theorem walkExpandThreeState_dual {A : Type u} [LinearOrder A] (xs : List (Seg A)) :
    ∀ (st : ExpandThreeState) (l : List Nat),
      walkExpandThreeState (xs.map dualSeg) st l = walkExpandThreeState xs st l
  | _, [] => rfl
  | _, [_] => rfl
  | st, a :: b :: rest => by
    simp only [walkExpandThreeState, stepExpandThreeState_dual]
    exact walkExpandThreeState_dual xs _ (b :: rest)

private theorem expandThreeClass_dual {A : Type u} [LinearOrder A]
    (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    expandThreeClass (xs.map dualSeg) past i j = expandThreeClass xs past i j := by
  unfold expandThreeClass evalExpandThreeState
  rw [walkExpandThreeState_dual]
  simp only [List.length_map, firstSeedFrom_dual, window?_isSome_dual,
    nineAt_dual, firstPath2Trigger?_dual]
  by_cases hg : (decide (j > xs.length) || decide (j ≤ i)) = true
  · simp [hg]
  · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte]
    cases walkExpandThreeState xs .fresh (past.reverse ++ [i]) with
    | invalid | mid _ _ | last _ => rfl
    | fresh =>
      cases firstSeedFrom xs i with
      | none => rfl
      | some s =>
        dsimp only
        split
        · rfl
        · split
          · rfl
          · cases firstPath2Trigger? xs i s with
            | some _ => rfl
            | none =>
              dsimp only
              split
              · rfl
              · rw [window?_dual, List.getElem?_map]
                cases Center.window? xs s j with
                | none => rfl
                | some z =>
                  cases xs[j]? with
                  | none => rfl
                  | some leave =>
                    have hcore : z.dual.core = dualBar z.core := by
                      simp only [Center.core, Center.dual, seedBounds_dual, dualBar]
                    simp only [Option.map_some, Center.extendsWith, hcore, dualSeg,
                      overlaps_dual_iff]

/-- E2 成立项：`mirrorInvariant`。 -/
theorem expandThree_mirrorInvariant {A : Type u} [LinearOrder A]
    (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    expandThreeRule.rank k (xs.map dualSeg) past i j = expandThreeRule.rank k xs past i j ∧
    expandThreeRule.confirmed k (xs.map dualSeg) past i j = expandThreeRule.confirmed k xs past i j := by
  have hsc : expandThreeScore (xs.map dualSeg) past i j = expandThreeScore xs past i j := by
    unfold expandThreeScore; simp only [expandThreeClass_dual]
  exact ⟨hsc, by unfold expandThreeRule expandThreeConfirmed; simp [hsc]⟩

/-- E2 成立项：`DeterministicRule`。 -/
theorem expandThree_det : DeterministicRule expandThreeRule.{u} := by
  intro A _ k xs past i
  dsimp only
  intro hne
  have huniq_cls1 : ∀ target,
      (∀ t, expandThreeClass xs past i t = some 1 ↔ t = target) →
      (∀ t, expandThreeClass xs past i t ≠ some 0) →
      i < target → target ≤ xs.length →
      ((expandThreeRule.ends k xs past i).filter
        (fun p => expandThreeRule.preferred k xs past i p.1)).length = 1 := by
    intro target h1 h0 hit htl
    have hscore : ∀ t, expandThreeRule.rank k xs past i t = if t == target then some 2 else none := by
      intro t
      change expandThreeScore xs past i t = _
      unfold expandThreeScore
      cases hc : expandThreeClass xs past i t with
      | none =>
        have hne' : t ≠ target := by intro ht; subst ht; have := (h1 t).mpr rfl; rw [hc] at this; contradiction
        simp [hne']
      | some v =>
        rcases expandThreeClass_le_one hc with rfl | rfl
        · exact (h0 t hc).elim
        · have ht : t = target := (h1 t).mp hc
          subst ht
          have hno_lt : (List.range t).any (fun u => expandThreeClass xs past i u == some 1) = false := by
            apply List.any_eq_false.mpr
            intro u hu
            have hult := List.mem_range.mp hu
            cases hcu : expandThreeClass xs past i u with
            | none => simp
            | some cv =>
              by_cases h1u : cv = 1
              · subst h1u; have := (h1 u).mp hcu; omega
              · simp [h1u]
          simp [hno_lt]
    have hends : expandThreeRule.ends k xs past i = [(target, 2)] := by
      unfold BlockRule.ends
      have hfl : ∀ l : List Nat, l.Nodup → target ∈ l →
          (l.filterMap fun j => if i < j then (if j == target then some 2 else none).map (fun s => (j, s)) else none) =
            [(target, 2)] := by
        intro l hnd hmem
        induction l with
        | nil => simp at hmem
        | cons hd tl ih =>
          rw [List.nodup_cons] at hnd
          rw [List.filterMap_cons]
          rcases List.mem_cons.mp hmem with rfl | htl'
          · simp only [hit, beq_self_eq_true, ↓reduceIte, Option.map_some]
            have hrest : (tl.filterMap fun j => if i < j then (if j == target then some 2 else none).map (fun s => (j, s)) else none) = [] := by
              apply List.filterMap_eq_nil_iff.mpr
              intro x hx
              have hxa : x ≠ target := fun h => hnd.1 (h ▸ hx)
              simp [hxa]
            rw [hrest]
          · have hat : hd ≠ target := fun h => hnd.1 (h ▸ htl')
            have hhd : (if i < hd then (if hd == target then some 2 else none).map (fun s => (hd, s)) else none) = none := by
              simp [hat]
            rw [hhd]; exact ih hnd.2 htl'
      simp only [hscore]
      exact hfl (List.range (xs.length + 1)) List.nodup_range (List.mem_range.mpr (by omega))
    rw [hends]
    have hpref : expandThreeRule.preferred k xs past i target = true := by
      unfold BlockRule.preferred
      rw [hscore target, hends]
      simp [hit, htl]
    simp [hpref]
  have huniq_cls0 : ∀ target,
      (∀ t, expandThreeClass xs past i t = some 0 ↔ t = target) →
      (∀ t, expandThreeClass xs past i t ≠ some 1) →
      i < target → target ≤ xs.length →
      ((expandThreeRule.ends k xs past i).filter
        (fun p => expandThreeRule.preferred k xs past i p.1)).length = 1 := by
    intro target h0 h1 hit htl
    have hscore : ∀ t, expandThreeRule.rank k xs past i t = if t == target then some 0 else none := by
      intro t
      change expandThreeScore xs past i t = _
      unfold expandThreeScore
      cases hc : expandThreeClass xs past i t with
      | none =>
        have hne' : t ≠ target := by intro ht; subst ht; have := (h0 t).mpr rfl; rw [hc] at this; contradiction
        simp [hne']
      | some v =>
        rcases expandThreeClass_le_one hc with rfl | rfl
        · have ht : t = target := (h0 t).mp hc
          subst ht; simp
        · exact (h1 t hc).elim
    have hends : expandThreeRule.ends k xs past i = [(target, 0)] := by
      unfold BlockRule.ends
      have hfl : ∀ l : List Nat, l.Nodup → target ∈ l →
          (l.filterMap fun j => if i < j then (if j == target then some 0 else none).map (fun s => (j, s)) else none) =
            [(target, 0)] := by
        intro l hnd hmem
        induction l with
        | nil => simp at hmem
        | cons hd tl ih =>
          rw [List.nodup_cons] at hnd
          rw [List.filterMap_cons]
          rcases List.mem_cons.mp hmem with rfl | htl'
          · simp only [hit, beq_self_eq_true, ↓reduceIte, Option.map_some]
            have hrest : (tl.filterMap fun j => if i < j then (if j == target then some 0 else none).map (fun s => (j, s)) else none) = [] := by
              apply List.filterMap_eq_nil_iff.mpr
              intro x hx
              have hxa : x ≠ target := fun h => hnd.1 (h ▸ hx)
              simp [hxa]
            rw [hrest]
          · have hat : hd ≠ target := fun h => hnd.1 (h ▸ htl')
            have hhd : (if i < hd then (if hd == target then some 0 else none).map (fun s => (hd, s)) else none) = none := by
              simp [hat]
            rw [hhd]; exact ih hnd.2 htl'
      simp only [hscore]
      exact hfl (List.range (xs.length + 1)) List.nodup_range (List.mem_range.mpr (by omega))
    rw [hends]
    have hpref : expandThreeRule.preferred k xs past i target = true := by
      unfold BlockRule.preferred
      rw [hscore target, hends]
      simp [hit, htl]
    simp [hpref]
  obtain ⟨⟨j0, sc0⟩, hmem0⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨hij0, hj0le, hrank0⟩ := mem_ends expandThreeRule k xs hmem0
  change expandThreeScore xs past i j0 = some sc0 at hrank0
  have hc0 : ∃ v, expandThreeClass xs past i j0 = some v := by
    unfold expandThreeScore at hrank0
    cases hc : expandThreeClass xs past i j0 with
    | none => simp [hc] at hrank0
    | some v => exact ⟨v, rfl⟩
  obtain ⟨v0, hv0⟩ := hc0
  cases hst : evalExpandThreeState xs past i with
  | invalid => unfold expandThreeClass at hv0; simp [hst] at hv0
  | mid n0 j1 =>
    have hv := evalExpandThreeState_valid (by simp [hst] : evalExpandThreeState xs past i ≠ .invalid)
    rw [hst] at hv
    obtain ⟨hv1, hv2, hv3⟩ := hv
    apply huniq_cls1 n0
    · intro t; unfold expandThreeClass; rw [hst]
      constructor
      · intro h
        by_cases hg : (decide (t > xs.length) || decide (t ≤ i)) = true
        · simp [hg] at h
        · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · exact beq_iff_eq.mp (by assumption)
          · contradiction
      · intro ht; rw [ht]
        have hng : (decide (n0 > xs.length) || decide (n0 ≤ i)) = false := by
          rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
        simp [hng]
    · intro t h; unfold expandThreeClass at h
      by_cases hg : (decide (t > xs.length) || decide (t ≤ i)) = true
      · simp [hg] at h
      · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte, hst] at h
        split at h
        · cases h
        · contradiction
    · exact hv1
    · omega
  | last j1 =>
    have hv := evalExpandThreeState_valid (by simp [hst] : evalExpandThreeState xs past i ≠ .invalid)
    rw [hst] at hv
    obtain ⟨hv1, hv2⟩ := hv
    apply huniq_cls1 j1
    · intro t; unfold expandThreeClass
      constructor
      · intro h
        by_cases hg : (decide (t > xs.length) || decide (t ≤ i)) = true
        · simp [hg] at h
        · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte, hst] at h
          split at h
          · exact beq_iff_eq.mp (by assumption)
          · contradiction
      · intro ht; rw [ht]
        have hng : (decide (j1 > xs.length) || decide (j1 ≤ i)) = false := by
          rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
        simp [hng, hst]
    · intro t h; unfold expandThreeClass at h
      by_cases hg : (decide (t > xs.length) || decide (t ≤ i)) = true
      · simp [hg] at h
      · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte, hst] at h
        split at h
        · cases h
        · contradiction
    · omega
    · exact hv2
  | fresh =>
    cases hs : firstSeedFrom xs i with
    | none => unfold expandThreeClass at hv0; simp [hst, hs] at hv0
    | some s =>
      have his := firstSeed_ge_pub hs
      by_cases hw9 : (Center.window? xs s (s + 9)).isSome = true
      · obtain ⟨_, hlen9, _⟩ := (window?_some_iff_bounds xs s (s + 9)).mp hw9
        by_cases hna : nineAt xs s = true
        · apply huniq_cls1 (s + 9)
          · intro t; unfold expandThreeClass
            constructor
            · intro h
              by_cases hg : (decide (t > xs.length) || decide (t ≤ i)) = true
              · simp [hg] at h
              · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte, hst, hs] at h
                split at h
                · contradiction
                · split at h
                  · exact beq_iff_eq.mp (by assumption)
                  · contradiction
            · intro ht; rw [ht]
              have hng : (decide (s + 9 > xs.length) || decide (s + 9 ≤ i)) = false := by
                rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
              simp [hng, hst, hs, hw9, hna]
          · intro t h; unfold expandThreeClass at h
            by_cases hg : (decide (t > xs.length) || decide (t ≤ i)) = true
            · simp [hg] at h
            · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte, hst, hs] at h
              split at h
              · contradiction
              · split at h
                · simp at h
                · contradiction
          · omega
          · exact hlen9
        · have hnaf : nineAt xs s = false := Bool.eq_false_iff.mpr hna
          apply huniq_cls0 (s + 9)
          · intro t; unfold expandThreeClass
            constructor
            · intro h
              by_cases hg : (decide (t > xs.length) || decide (t ≤ i)) = true
              · simp [hg] at h
              · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte, hst, hs] at h
                split at h
                · contradiction
                · split at h
                  · exact beq_iff_eq.mp (by assumption)
                  · contradiction
            · intro ht; rw [ht]
              have hng : (decide (s + 9 > xs.length) || decide (s + 9 ≤ i)) = false := by
                rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
              simp [hng, hst, hs, hw9, hnaf]
          · intro t h; unfold expandThreeClass at h
            by_cases hg : (decide (t > xs.length) || decide (t ≤ i)) = true
            · simp [hg] at h
            · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte, hst, hs] at h
              split at h
              · contradiction
              · split at h
                · simp at h
                · contradiction
          · omega
          · exact hlen9
      · have hw9f : (Center.window? xs s (s + 9)).isSome = false := Bool.eq_false_iff.mpr hw9
        cases htr : firstPath2Trigger? xs i s with
        | some t =>
          rcases t with ⟨k0, n0, j1⟩
          obtain ⟨hj1le, hk0, hkn0, hn03, _⟩ := firstPath2Trigger?_spec htr
          apply huniq_cls1 k0
          · intro t; unfold expandThreeClass
            constructor
            · intro h
              by_cases hg : (decide (t > xs.length) || decide (t ≤ i)) = true
              · simp [hg] at h
              · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte, hst, hs] at h
                split at h
                · contradiction
                · simp only [htr] at h
                  split at h
                  · exact beq_iff_eq.mp (by assumption)
                  · contradiction
            · intro ht; rw [ht]
              have hng : (decide (k0 > xs.length) || decide (k0 ≤ i)) = false := by
                rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
              have hge3 : ¬ k0 < s + 3 := by omega
              simp [hng, hst, hs, hge3, hw9f, htr]
          · intro t h; unfold expandThreeClass at h
            by_cases hg : (decide (t > xs.length) || decide (t ≤ i)) = true
            · simp [hg] at h
            · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte, hst, hs] at h
              split at h
              · contradiction
              · simp only [htr] at h
                split at h
                · cases h
                · contradiction
          · omega
          · omega
        | none =>
          have hno1 : ∀ t, expandThreeClass xs past i t ≠ some 1 := by
            intro t h
            unfold expandThreeClass at h
            by_cases hg : (decide (t > xs.length) || decide (t ≤ i)) = true
            · simp [hg] at h
            · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte, hst, hs] at h
              split at h
              · contradiction
              · simp only [htr] at h
                split at h
                · contradiction
                · cases hwj : Center.window? xs s t with
                  | none => simp [hwj] at h
                  | some z =>
                    cases hxj : xs[t]? with
                    | none => simp [hwj, hxj] at h
                    | some leave =>
                      simp only [hwj, hxj] at h
                      split at h
                      · cases h
                      · contradiction
          have hv0_0 : expandThreeClass xs past i j0 = some 0 := by
            rcases expandThreeClass_le_one hv0 with rfl | rfl
            · exact hv0
            · exact (hno1 j0 hv0).elim
          have hcls0_eq : ∀ t, expandThreeClass xs past i t = some 0 → t = j0 := by
            intro t ht
            have unpack : ∀ u, expandThreeClass xs past i u = some 0 →
                u ≤ xs.length ∧ s + 3 ≤ u ∧
                ∃ z leave, Center.window? xs s u = some z ∧ xs[u]? = some leave ∧ ¬ z.extendsWith leave := by
              intro u hu
              unfold expandThreeClass at hu
              by_cases hg : (decide (u > xs.length) || decide (u ≤ i)) = true
              · simp [hg] at hu
              · have hgf := Bool.eq_false_iff.mpr hg
                have hule : u ≤ xs.length := by have := (Bool.or_eq_false_iff.mp hgf).1; simp at this; omega
                simp only [hgf, Bool.false_eq_true, ↓reduceIte, hst, hs] at hu
                split at hu
                · contradiction
                · rename_i hge
                  simp only [htr] at hu
                  split at hu
                  · contradiction
                  · cases hw : Center.window? xs s u with
                    | none => simp [hw] at hu
                    | some z =>
                      cases hxu : xs[u]? with
                      | none => simp [hw, hxu] at hu
                      | some leave =>
                        simp only [hw, hxu] at hu
                        split at hu
                        · exact ⟨hule, by omega, z, leave, rfl, rfl, of_decide_eq_true (by assumption)⟩
                        · contradiction
            obtain ⟨_, _, z1, l1, hw1, hx1, hno1'⟩ := unpack t ht
            obtain ⟨_, _, z2, l2, hw2, hx2, hno2'⟩ := unpack j0 hv0_0
            by_contra hne'
            rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
            · exact hno1' (before_longer hw1 hw2 hlt hx1)
            · exact hno2' (before_longer hw2 hw1 hgt hx2)
          exact huniq_cls0 j0 (fun t => ⟨hcls0_eq t, fun h => h ▸ hv0_0⟩) hno1 hij0 hj0le

/-- E2 在 7 段 `dExpOnly7` 上的求值：确实拆成 3 个上层段 `[[0, 3, 4, 7]]`，但中块 `[3, 4)` 仅长 1 段。 -/
theorem expandThree_dExpOnly7_eval :
    (evalTower expandThreeRule dExpOnly7.val).1 = [[0, 3, 4, 7]] ∧
    expandThreeRule.rank 0 dExpOnly7.val.items [0] 3 4 = some 2 :=
  ⟨rfl, rfl⟩

/-- E2 违例 1：违背 `MinThree`（`dExpOnly7` 上 `[3, 4)` 长 1 < 3）。 -/
theorem expandThree_not_minThree : ¬ MinThree expandThreeRule.{0} := by
  intro hmin
  have hle := hmin 0 dExpOnly7.val.items [0] 3 4 2 expandThree_dExpOnly7_eval.2
  omega

/-- E2 违例 2：违背 `InterfaceLaws.seeded`（从而 `¬ InterfaceLaws`）。 -/
theorem expandThree_not_seeded :
    checkStageInterfaceLaws expandThreeRule.{0} 0 dExpOnly7.val.items dExpOnly7.val.items
      (OrderEmb.strict id strictMono_id) [0] 3 4 = false ∧
    ¬ InterfaceLaws expandThreeRule.{0} := by
  have hfalse : checkStageInterfaceLaws expandThreeRule.{0} 0 dExpOnly7.val.items dExpOnly7.val.items
      (OrderEmb.strict id strictMono_id) [0] 3 4 = false := by decide +kernel
  refine ⟨hfalse, fun hlaw => ?_⟩
  have ht := hlaw 0 dExpOnly7.val.items dExpOnly7.val.items (OrderEmb.strict id strictMono_id) [0] 3 4
  rw [hfalse] at ht; contradiction

/-- 辅助构造单段（方向、闭区间 `[lo, hi]`、单点来源下标 `idx`）。 -/
private def mkSeg (d : Dir) (lo hi idx : Nat) (h : lo ≤ hi) : Seg Nat :=
  ⟨d, ⟨lo, hi, h⟩, ⟨idx, idx, le_refl _⟩⟩

/-- E2 违例 3 的 13 段交替段列见证（满足严格方向交替 `AltSeq Nat`，见 `Stage` 上层场景）：
    前 12 段 `[3, 12)` 满九段已确认；第 13 段 `[4, 12]` 向上到来后既不触及 `core(3,4,5) = [0,1]`
    （保持 `blockExtWithin 9`），又把 `next = [4, 13)` 的波动区延伸至 `[0, 12]` 与前枢 `[10, 20]` 相交，
    使 `[0, 13)` 触发途径二，把历史步进 `0 → 3` 由 `.fresh` 改为 `.mid 4 13`，撤销已确认块 `[3, 12)`，
    直接违背 `InterfaceLaws.stable`。 -/
def expandThreeStableCounter13 : AltSeq Nat :=
  ⟨[ mkSeg .up   10 20  0 (by decide),
     mkSeg .down 15 20  1 (by decide),
     mkSeg .up   15 20  2 (by decide),
     mkSeg .down  0  1  3 (by decide),
     mkSeg .up    0  5  4 (by decide),
     mkSeg .down  0  5  5 (by decide),
     mkSeg .up    0  5  6 (by decide),
     mkSeg .down  0  5  7 (by decide),
     mkSeg .up    0  5  8 (by decide),
     mkSeg .down  0  5  9 (by decide),
     mkSeg .up    0  5 10 (by decide),
     mkSeg .down  0  5 11 (by decide),
     mkSeg .up    4 12 12 (by decide) ], by decide⟩

theorem expandThree_not_stable :
    let xs := expandThreeStableCounter13.items.take 12
    let ys := expandThreeStableCounter13.items
    xs.isPrefixOf ys = true ∧
    expandThreeRule.confirmed 0 xs [0] 3 12 = true ∧
    expandThreeRule.confirmed 0 ys [0] 3 12 = false ∧
    checkStageInterfaceLaws expandThreeRule.{0} 0 xs ys (OrderEmb.strict id strictMono_id) [0] 3 12 = false := by
  decide +kernel

end ExpandThree

end ChanExplore.ExpandUpper
