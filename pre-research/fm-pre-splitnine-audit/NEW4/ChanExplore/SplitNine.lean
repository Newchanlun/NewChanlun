import ChanExplore.Regroup

namespace ChanExplore.SplitNine

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open ChanExplore.Nine ChanExplore.NineK6 ChanExplore.Regroup PreTower PreTower.TopZero

/-!
# 单变量九段三分原型（`splitNineRule`）：定义、S1（单变量性）与 S2（基本性质、稳定律、`seeded` 违例见证）

本文件构造 `carryNineRule CarryNineParams.default` 的真正单变量原型 `splitNineRule`：
除「九段窗口成立且 `nineAt` 成立（三个三段凸包有公共交）时，将一整块 `[i, seed+9)` 改记为
三块 `[i, seed+3)`、`[seed+3, seed+6)`、`[seed+6, seed+9)`（三块皆类别 1、在第九段到来时
同时确认）」之外，其余所有条件（前导段并入首块、普通九段封顶及其确认、途径二与 `blockExtWithin 9`、
未满九段普通脱核、打分次序）均与现行默认档 `carryNineRule CarryNineParams.default` 逐条件相同。
-/

section Prototype

universe u
variable {P : Type u} [LinearOrder P]

/-- 九段三分状态机：由 `past` 重建当前块首 `i` 处于九段三分中的哪一段。 -/
inductive SplitNineState where
  | fresh
  | mid (e2 e3 : Nat)
  | last (e3 : Nat)
  | invalid
  deriving DecidableEq

/-- 沿一条块首步进 `cur → next` 更新九段三分状态。
    - 九段窗口成立且 `nineAt` 成立：唯一合法首块尾为 `s + 3`，推进至 `.mid (s + 6) (s + 9)`；
    - 九段窗口成立且 `nineAt` 不成立（普通九段封顶）：唯一合法块尾为 `s + 9`，推进回 `.fresh`；
    - 未满九段窗口：仅当已脱核（`s + extRun xs s < xs.length`）时允许非三分步进回 `.fresh`，
      以保证任意非 `.invalid` 状态在前缀延拓 `xs <+: ys` 下完全不变。 -/
def stepSplitNineState (xs : List (Seg P)) (st : SplitNineState) (cur next : Nat) : SplitNineState :=
  if !(cur < next && next ≤ xs.length) then .invalid
  else match st with
  | .invalid => .invalid
  | .mid e2 e3 => if next == e2 then .last e3 else .invalid
  | .last e3 => if next == e3 then .fresh else .invalid
  | .fresh =>
    match firstSeedFrom xs cur with
    | none => .invalid
    | some s =>
      if (Center.window? xs s (s + 9)).isSome then
        if nineAt xs s then
          if next == s + 3 then .mid (s + 6) (s + 9) else .invalid
        else
          if next == s + 9 then .fresh else .invalid
      else
        if s + extRun xs s < xs.length then .fresh else .invalid

/-- 沿升序块首链 `p_0, p_1, ..., i` 推进状态机。 -/
def walkSplitNineState (xs : List (Seg P)) : SplitNineState → List Nat → SplitNineState
  | st, [] => st
  | st, [_] => st
  | st, cur :: next :: rest =>
    walkSplitNineState xs (stepSplitNineState xs st cur next) (next :: rest)

/-- 由 `BlockRule` 的 `past`（逆序既往块首）和当前块首 `i` 计算状态。 -/
def evalSplitNineState (xs : List (Seg P)) (past : List Nat) (i : Nat) : SplitNineState :=
  walkSplitNineState xs .fresh (past.reverse ++ [i])

/-- 位置 `i` 在段列 `xs` 上是否触发现行默认九段升级（即首核 `s` 满足 `nineAt xs s = true`）。 -/
def isNineUpgradeAt (xs : List (Seg P)) (i : Nat) : Bool :=
  (firstSeedFrom xs i).any (nineAt xs)

/-- 单变量原型的块类别：与 `carryClass CarryNineParams.default` 逐条件一致，
    仅在 `.fresh` 且 `nineAt xs seed = true` 时，把唯一升级尾由 `seed + 9` 改为 `seed + 3`，
    再由状态机 `.mid` / `.last` 依次给出 `[seed+3, seed+6)` 与 `[seed+6, seed+9)`。 -/
def splitNineClass (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Option Nat :=
  if j > xs.length || j ≤ i then none
  else match evalSplitNineState xs past i with
  | .invalid => none
  | .mid e2 _ => if j == e2 then some 1 else none
  | .last e3 => if j == e3 then some 1 else none
  | .fresh =>
    match firstSeedFrom xs i with
    | none => none
    | some seed =>
      if j < seed + 3 then none
      else
        let cap := seed + 9
        if nineAt xs seed then
          if j == seed + 3 then some 1 else none
        else if cap ≤ j && (Center.window? xs seed cap).isSome then
          if j != cap then none else some 0
        else if earlyTimingPullback xs seed j && blockExtWithin 9 (xs.extract i j) then some 1
        else if cap ≤ j then none
        else
          match Center.window? xs seed j, xs[j]? with
          | some z, some leave => if decide (¬ z.extendsWith leave) then some 0 else none
          | _, _ => none

/-- 优先级打分（与 `carryScore` 完全同构）：首个 `some 1` 得 2，后续 `some 1` 得 1，`some 0` 得 0。 -/
def splitNineScore (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Option Nat :=
  match splitNineClass xs past i j with
  | some 1 => some (if (List.range j).any (fun t => splitNineClass xs past i t == some 1) then 1 else 2)
  | some 0 => some 0
  | _ => none

/-- 确认标志（与 `carryNineRule CarryNineParams.default` 完全对齐）：
    - 首个升级块（得分 2，包含三分后的三块与最早途径二）确认；
    - 在 `.fresh` 状态下，没有更早 `some 1` 的普通九段封顶块（`atCarryCap`）照现行确认。 -/
def splitNineConfirmed (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Bool :=
  splitNineScore xs past i j == some 2 ||
    (evalSplitNineState xs past i == .fresh &&
      atCarryCap CarryNineParams.default xs i j &&
      !(List.range j).any (fun t => splitNineClass xs past i t == some 1))

/-- 单变量九段三分原型 `BlockRule`：可直接接入 `LevelTower`、`TopZero` 与 `InterfaceLaws`。 -/
def splitNineRule : BlockRule.{u} where
  rank _ xs past i j := splitNineScore xs past i j
  confirmed _ xs past i j := splitNineConfirmed xs past i j

/-- 将现行默认规则在 `xs` 上的局部切点行中的每个九段升级块 `[i, s+9)` 展开为
    `[i, s+3, s+6, s+9]`，其余块原样保留。 -/
def expandNineSplits (xs : List (Seg P)) : List Nat → List Nat
  | [] => []
  | [i] => [i]
  | i :: j :: rest =>
    match firstSeedFrom xs i with
    | some s =>
      if nineAt xs s && j == s + 9 then
        i :: (s + 3) :: (s + 6) :: expandNineSplits xs (j :: rest)
      else
        i :: expandNineSplits xs (j :: rest)
    | none => i :: expandNineSplits xs (j :: rest)

/-- 逆操作：将原型在 `xs` 上的局部切点行中的每个九段三分块组
    `i :: (s+3) :: (s+6) :: (s+9) :: rest` 合并回 `i :: (s+9) :: rest`。 -/
def collapseNineSplits (xs : List (Seg P)) : List Nat → List Nat
  | [] => []
  | [i] => [i]
  | i :: j1 :: rest =>
    match firstSeedFrom xs i with
    | some s =>
      if nineAt xs s && j1 == s + 3 then
        match rest with
        | [] => [i, j1]
        | [j2] => [i, j1, j2]
        | j2 :: j3 :: tail =>
          if j2 == s + 6 && j3 == s + 9 then
            i :: collapseNineSplits xs (j3 :: tail)
          else i :: collapseNineSplits xs (j1 :: j2 :: j3 :: tail)
      else i :: collapseNineSplits xs (j1 :: rest)
    | none => i :: collapseNineSplits xs (j1 :: rest)
termination_by l => l.length

end Prototype

/-! ## 基础引理：状态机展开、前缀不变性与九段窗口下的现行规则刻画 -/

section Helpers

universe u
variable {P : Type u} [LinearOrder P]

private theorem timing_default : CarryNineParams.default.timing = .coreBroken := rfl

private theorem atCarryCap_default (xs : List (Seg P)) (i j : Nat) :
    atCarryCap CarryNineParams.default xs i j =
      (firstSeedFrom xs i).any (fun seed => j == seed + 9 && (Center.window? xs seed j).isSome) := rfl

private theorem carryClass_default_eq (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    carryClass CarryNineParams.default xs past i j =
      match firstSeedFrom xs i with
      | none => none
      | some seed =>
        if j > xs.length || j < seed + 3 then none else
          let cap := seed + 9
          if cap ≤ j && (Center.window? xs seed cap).isSome then
            if j != cap then none
            else if nineAt xs seed then some 1 else some 0
          else if earlyTimingPullback xs seed j && blockExtWithin 9 (xs.extract i j) then some 1
          else if cap ≤ j then none
          else
            match Center.window? xs seed j, xs[j]? with
            | some z, some leave => if decide (¬ z.extendsWith leave) then some 0 else none
            | _, _ => none := by
  have he : (EntryPolicy.mayIncludeFirst == EntryPolicy.requireEntry) = false := rfl
  have ht : (TimingPolicy.coreBroken == TimingPolicy.seeded) = false := rfl
  unfold carryClass carrySeed? carryStart CarryNineParams.default CarryNineParams.carryBound nineEnd?
  simp only [Option.bind_eq_bind, he, ht, Bool.false_eq_true, ↓reduceIte]
  cases firstSeedFrom xs i with
  | none => rfl
  | some seed =>
    simp only [Option.bind_some]
    by_cases hg : (decide (j > xs.length) || decide (j < seed + 3)) = true
    · simp only [hg, ↓reduceIte]
    · have hgf : (decide (j > xs.length) || decide (j < seed + 3)) = false := Bool.eq_false_iff.mpr hg
      simp only [hgf, Bool.false_eq_true, ↓reduceIte]
      by_cases hcap : (decide (seed + 9 ≤ j) && (Center.window? xs seed (seed + 9)).isSome) = true
      · simp only [hcap, ↓reduceIte]
        by_cases hne : (j != seed + 9) = true
        · simp only [hne, ↓reduceIte]
        · have hnef : (j != seed + 9) = false := Bool.eq_false_iff.mpr hne
          have hjeq : j = seed + 9 := by simpa using hnef
          simp only [hjeq]
          cases hna : nineAt xs seed <;> simp
      · have hcapf : (decide (seed + 9 ≤ j) && (Center.window? xs seed (seed + 9)).isSome) = false :=
          Bool.eq_false_iff.mpr hcap
        simp only [hcapf, Bool.false_eq_true, ↓reduceIte]
        rfl

private theorem firstSeed_ge_local {xs : List (Seg P)} {i s : Nat}
    (h : firstSeedFrom xs i = some s) : i ≤ s := by
  obtain ⟨a, _, eq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
  omega

private theorem firstSeedFrom_window {xs : List (Seg P)} {i s : Nat}
    (h : firstSeedFrom xs i = some s) : (Center.window? xs s (s + 3)).isSome = true :=
  List.find?_some (p := fun n => (Center.window? xs n (n + 3)).isSome) h

private theorem window_start_local {xs : List (Seg P)} {i j : Nat} {z : Center P}
    (h : Center.window? xs i j = some z) : z.start = i := by
  unfold Center.window? at h
  repeat' (first | split at h | contradiction)
  simp at h
  subst z
  rfl

private theorem nineAt_imp_window9 {xs : List (Seg P)} {s : Nat}
    (h : nineAt xs s = true) : (Center.window? xs s (s + 9)).isSome = true := by
  unfold nineAt at h
  exact (Bool.and_eq_true_iff.mp h).1

private theorem extract_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {l r : Nat} (hr : r ≤ xs.length) :
    ys.extract l r = xs.extract l r := by
  obtain ⟨t, rfl⟩ := List.isPrefixOf_iff_prefix.mp hp
  simp only [List.extract]
  by_cases hl : l ≤ xs.length
  · rw [List.drop_append_of_le_length hl, List.take_append_of_le_length (by simp; omega)]
  · have hrl : r - l = 0 := by omega
    simp [hrl]

private theorem getElem?_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {k : Nat} (hk : k < xs.length) :
    ys[k]? = xs[k]? := by
  obtain ⟨t, rfl⟩ := List.isPrefixOf_iff_prefix.mp hp
  exact List.getElem?_append_left hk

private theorem length_le_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true) :
    xs.length ≤ ys.length :=
  (List.isPrefixOf_iff_prefix.mp hp).length_le

private theorem window?_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {i j : Nat} (hj : j ≤ xs.length) :
    Center.window? ys i j = Center.window? xs i j := by
  have hlen := length_le_of_prefix hp
  unfold Center.window?
  simp only [show ¬ (j > ys.length) by omega, show ¬ (j > xs.length) by omega, ↓reduceIte,
    extract_of_prefix hp hj]

private theorem coarsen_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {i j : Nat} (hj : j ≤ xs.length) (dir : CoarseDirPolicy) :
    BlockRule.coarsen ys i j dir = BlockRule.coarsen xs i j dir := by
  have hlen := length_le_of_prefix hp
  unfold BlockRule.coarsen
  by_cases hij : i < j
  · simp only [hij, hj, show j ≤ ys.length by omega, and_self, ↓reduceIte,
      extract_of_prefix hp hj]
  · simp [hij]

private theorem nineAt_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {s : Nat} (hs : s + 9 ≤ xs.length) :
    nineAt ys s = nineAt xs s := by
  unfold nineAt
  dsimp only
  rw [window?_of_prefix hp hs,
      coarsen_of_prefix hp (by omega),
      coarsen_of_prefix hp (by omega),
      coarsen_of_prefix hp hs]

private theorem find?_map_range_eq_some_iff (m i s : Nat) (p : Nat → Bool) :
    ((List.range m).map (i + ·)).find? p = some s ↔
      i ≤ s ∧ s < i + m ∧ p s = true ∧ ∀ k, i ≤ k → k < s → p k = false := by
  induction m generalizing s with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.find?_nil, reduceCtorEq, Nat.add_zero, false_iff]
    omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.find?_append]
    cases hf : ((List.range m).map (i + ·)).find? p with
    | some r =>
      have ⟨hir, hrm, hpr, hminr⟩ := (ih r).mp hf
      simp only [Option.some_or, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨hir, by omega, hpr, hminr⟩
      · rintro ⟨his, _, hps, hmins⟩
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have := hmins r hir hlt; rw [hpr] at this; contradiction
        · have := hminr s his hgt; rw [hps] at this; contradiction
    | none =>
      have hnone : ∀ k, i ≤ k → k < i + m → p k = false := by
        intro k hk1 hk2
        exact Bool.eq_false_iff.mpr fun ht => by
          have hmem : k ∈ (List.range m).map (i + ·) :=
            List.mem_map.mpr ⟨k - i, List.mem_range.mpr (by omega), by omega⟩
          have := List.find?_eq_none.mp hf k hmem
          rw [ht] at this; contradiction
      simp only [Option.none_or, List.map_cons, List.map_nil, List.find?_cons, List.find?_nil]
      cases hpm : p (i + m) with
      | false =>
        simp only [reduceCtorEq, false_iff]
        rintro ⟨his, hsm, hps, _⟩
        by_cases hlt : s < i + m
        · have := hnone s his hlt; rw [hps] at this; contradiction
        · have heq : s = i + m := by omega
          rw [heq, hpm] at hps; contradiction
      | true =>
        simp only [Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨by omega, by omega, hpm, hnone⟩
        · rintro ⟨his, hsm, hps, _⟩
          by_contra hne
          have hlt : s < i + m := by omega
          have := hnone s his hlt; rw [hps] at this; contradiction

private theorem firstSeedFrom_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {i s : Nat} (hs : firstSeedFrom xs i = some s) :
    firstSeedFrom ys i = some s := by
  have hlen := length_le_of_prefix hp
  unfold firstSeedFrom at hs ⊢
  rw [find?_map_range_eq_some_iff] at hs ⊢
  obtain ⟨his, hsm, hws, hmin⟩ := hs
  obtain ⟨_, hs3, _⟩ := (window?_some_iff_bounds xs s (s + 3)).mp hws
  refine ⟨his, by omega, ?_, ?_⟩
  · rwa [window?_of_prefix hp hs3]
  · intro k hk1 hk2
    rw [window?_of_prefix hp (by omega)]
    exact hmin k hk1 hk2

private theorem takeWhile_append_of_lt {α : Type _} (p : α → Bool) (l r : List α)
    (hlt : (l.takeWhile p).length < l.length) :
    (l ++ r).takeWhile p = l.takeWhile p := by
  induction l with
  | nil => simp at hlt
  | cons a tail ih =>
    simp only [List.cons_append, List.takeWhile_cons]
    cases hpa : p a with
    | false => simp
    | true =>
      simp only [List.takeWhile_cons, hpa, ↓reduceIte, List.length_cons] at hlt ⊢
      congr 1
      exact ih (by omega)

private theorem takeWhile_length_ge_of_forall {α : Type _} (p : α → Bool) (l : List α) (k : Nat)
    (hk : k ≤ l.length) (hall : ∀ m (hm : m < k), p (l[m]'(by omega)) = true) :
    k ≤ (l.takeWhile p).length := by
  induction l generalizing k with
  | nil => simp at hk; omega
  | cons a tail ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k' =>
      have h0 : p a = true := by simpa using hall 0 (by omega)
      simp only [List.takeWhile_cons, h0, ↓reduceIte, List.length_cons]
      have hsub := ih k' (by simp at hk; omega) (fun m hm => by
        have := hall (m + 1) (by omega)
        simpa using this)
      omega

private theorem takeWhile_length_le_of_false {α : Type _} (p : α → Bool) (l : List α) {m : Nat}
    (hm : m < l.length) (hf : p (l[m]'hm) = false) :
    (l.takeWhile p).length ≤ m := by
  induction l generalizing m with
  | nil => simp at hm
  | cons a tail ih =>
    cases m with
    | zero =>
      simp only [List.getElem_cons_zero] at hf
      simp [hf]
    | succ m' =>
      simp only [List.getElem_cons_succ] at hf
      simp only [List.takeWhile_cons]
      cases hpa : p a with
      | false => simp
      | true =>
        simp only [↓reduceIte, List.length_cons]
        have hsub := ih (m := m') (by simp at hm; omega) hf
        omega

private theorem le_extRun_of_window? {xs : List (Seg P)} {s n : Nat}
    (hw : (Center.window? xs s (s + n)).isSome = true) :
    n ≤ extRun xs s := by
  obtain ⟨h3, hlen, hseed, hext⟩ := (window?_some_iff_bounds xs s (s + n)).mp hw
  have hd : 3 ≤ (xs.drop s).length := by simp; omega
  unfold extRun
  cases hdrop : xs.drop s with
  | nil => simp [hdrop] at hd
  | cons a rest1 =>
    cases rest1 with
    | nil => simp [hdrop] at hd
    | cons b rest2 =>
      cases rest2 with
      | nil => simp [hdrop] at hd
      | cons c tail =>
        have ha : a = xs[s]'(by omega) := by
          have h0 := congrArg (fun l => l[0]?) hdrop
          simp [List.getElem?_drop, List.getElem?_eq_getElem (show s < xs.length by omega)] at h0
          exact h0.symm
        have hb : b = xs[s + 1]'(by omega) := by
          have h1 := congrArg (fun l => l[1]?) hdrop
          simp [List.getElem?_drop, List.getElem?_eq_getElem (show s + 1 < xs.length by omega)] at h1
          exact h1.symm
        have hc : c = xs[s + 2]'(by omega) := by
          have h2 := congrArg (fun l => l[2]?) hdrop
          simp [List.getElem?_drop, List.getElem?_eq_getElem (show s + 2 < xs.length by omega)] at h2
          exact h2.symm
        have hseed' : (seedBounds a b c).1 ≤ (seedBounds a b c).2 := by rwa [ha, hb, hc]
        simp only [hseed', ↓reduceDIte]
        have htail_len : tail.length = xs.length - s - 3 := by
          have hl := congrArg List.length hdrop
          simp at hl; omega
        have htw := takeWhile_length_ge_of_forall
          (fun seg => decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hseed'⟩ seg.range))
          tail (n - 3) (by omega) (fun m hm => by
            have hget : tail[m]'(by omega) = xs[s + 3 + m]'(by omega) := by
              have hm' := congrArg (fun l => l[m + 3]?) hdrop
              simp only [List.getElem?_drop, List.getElem?_cons_succ] at hm'
              have hidx : s + (m + 3) = s + 3 + m := by omega
              rw [hidx, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hm'
              exact Option.some.inj hm'.symm
            rw [hget]
            exact decide_eq_true (by simpa only [ha, hb, hc] using hext (s + 3 + m) (by omega) (by omega)))
        omega

private theorem extRun_le_of_not_overlaps {xs : List (Seg P)} {s k : Nat} {z : Center P} {v : Seg P}
    (hw : Center.window? xs s (s + 3) = some z)
    (hk : s + 3 ≤ k) (hv : xs[k]? = some v) (hno : ¬ overlaps z.core v.range) :
    s + extRun xs s ≤ k := by
  have hklt : k < xs.length := by
    by_contra hge
    have hnone := List.getElem?_eq_none (by omega : xs.length ≤ k)
    rw [hnone] at hv; contradiction
  obtain ⟨_, hlen3, _⟩ := win_fields hw
  have hxs3 : xs.extract s (s + 3) = [z.a, z.b, z.c] := by
    have he := (win_fields hw).1
    have hl : (xs.extract s (s + 3)).length = 3 := by rw [length_extract_eq]; omega
    rw [he] at hl
    cases hmore : z.more with
    | nil => simpa [Center.cover, hmore] using he
    | cons _ _ => simp [Center.cover, hmore] at hl
  have hd : 3 ≤ (xs.drop s).length := by simp; omega
  unfold extRun
  cases hdrop : xs.drop s with
  | nil => simp [hdrop] at hd
  | cons a rest1 =>
    cases rest1 with
    | nil => simp [hdrop] at hd
    | cons b rest2 =>
      cases rest2 with
      | nil => simp [hdrop] at hd
      | cons c tail =>
        have ha : a = z.a := by
          have h1 := congrArg (fun l => l[0]?) hdrop
          have h2 := congrArg (fun l => l[0]?) hxs3
          simp [List.getElem?_drop, List.extract] at h1 h2
          exact Option.some.inj (h1.symm.trans h2)
        have hb : b = z.b := by
          have h1 := congrArg (fun l => l[1]?) hdrop
          have h2 := congrArg (fun l => l[1]?) hxs3
          simp [List.getElem?_drop, List.extract] at h1 h2
          exact Option.some.inj (h1.symm.trans h2)
        have hc : c = z.c := by
          have h1 := congrArg (fun l => l[2]?) hdrop
          have h2 := congrArg (fun l => l[2]?) hxs3
          simp [List.getElem?_drop, List.extract] at h1 h2
          exact Option.some.inj (h1.symm.trans h2)
        subst ha; subst hb; subst hc
        simp only [z.seed, ↓reduceDIte]
        have htail_len : tail.length = xs.length - s - 3 := by
          have hl := congrArg List.length hdrop
          simp at hl; omega
        have hm_lt : k - (s + 3) < tail.length := by omega
        have hget : tail[k - (s + 3)]'hm_lt = v := by
          have hm' := congrArg (fun l => l[(k - (s + 3)) + 3]?) hdrop
          simp only [List.getElem?_drop, List.getElem?_cons_succ] at hm'
          have hidx : s + (k - (s + 3) + 3) = k := by omega
          rw [hidx, hv, List.getElem?_eq_getElem hm_lt] at hm'
          exact Option.some.inj hm'.symm
        have hf : decide (overlaps z.core (tail[k - (s + 3)]'hm_lt).range) = false := by
          rw [hget]; exact decide_eq_false hno
        have hle := takeWhile_length_le_of_false
          (fun seg => decide (overlaps z.core seg.range)) tail hm_lt hf
        change s + (3 + (tail.takeWhile (fun seg => decide (overlaps z.core seg.range))).length) ≤ k
        omega

private theorem extRun_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {s : Nat} (hws : (Center.window? xs s (s + 3)).isSome = true)
    (hlt : s + extRun xs s < xs.length) :
    extRun ys s = extRun xs s := by
  obtain ⟨rest, rfl⟩ := List.isPrefixOf_iff_prefix.mp hp
  obtain ⟨_, hs3, _⟩ := (window?_some_iff_bounds xs s (s + 3)).mp hws
  have hd : 3 ≤ (xs.drop s).length := by simp; omega
  unfold extRun at hlt ⊢
  rw [List.drop_append_of_le_length (by omega)]
  cases hdrop : xs.drop s with
  | nil => simp [hdrop] at hd
  | cons a rest1 =>
    cases rest1 with
    | nil => simp [hdrop] at hd
    | cons b rest2 =>
      cases rest2 with
      | nil => simp [hdrop] at hd
      | cons c tail =>
        simp only [hdrop, List.cons_append] at hlt ⊢
        split at hlt
        · rename_i hseed
          simp only [hseed, ↓reduceDIte]
          have htail_len : tail.length = xs.length - s - 3 := by
            have hl := congrArg List.length hdrop; simp at hl; omega
          have hlt_tw : (tail.takeWhile (fun seg => decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hseed⟩ seg.range))).length < tail.length := by
            omega
          rw [takeWhile_append_of_lt _ tail rest hlt_tw]
        · rename_i hnoseed
          simp only [hnoseed, ↓reduceDIte]

/-- 加强版脱核界：途径二在 `[s, j)` 内成立（且 `j ≤ xs.length`）必蕴含 `s + extRun xs s < j`。 -/
private theorem earlyTimingPullback_breaks_core_lt {xs : List (Seg P)} {s j : Nat}
    (_hj : j ≤ xs.length) (he : earlyTimingPullback xs s j = true) :
    s + extRun xs s < j := by
  unfold earlyTimingPullback at he
  simp only [List.any_eq_true, List.mem_range] at he
  obtain ⟨extra, _, hex⟩ := he
  cases hw : Center.window? (xs.take j) s (s + 3 + extra) with
  | none => simp [hw] at hex
  | some z =>
    simp only [hw] at hex
    cases hdep : (z.departureIndex? .up (xs.take j) <|> z.departureIndex? .down (xs.take j)) with
    | none => simp [hdep] at hex
    | some k =>
      have hthird : z.thirdAt .up (xs.take j) k = true ∨ z.thirdAt .down (xs.take j) k = true := by
        cases h1 : z.departureIndex? .up (xs.take j) with
        | some k1 =>
          simp only [h1] at hdep
          have hk1 : k1 = k := Option.some.inj hdep
          subst hk1
          unfold Center.departureIndex? at h1
          exact Or.inl (List.find?_some h1)
        | none =>
          simp only [h1] at hdep
          unfold Center.departureIndex? at hdep
          exact Or.inr (List.find?_some hdep)
      have hstart : z.start = s := window_start_local hw
      have hw3 : ∃ z3, Center.window? xs s (s + 3) = some z3 ∧ z3.core = z.core := by
        obtain ⟨_, _, hlj⟩ := win_fields hw
        have hw_xs : Center.window? xs s (s + 3 + extra) = some z := by
          have hpre_take : (xs.take j).isPrefixOf xs = true :=
            List.isPrefixOf_iff_prefix.mpr (List.take_prefix j xs)
          rwa [window?_of_prefix hpre_take hlj]
        have hws3 : (Center.window? xs s (s + 3)).isSome = true :=
          window?_prefix (s + 3) (by rw [hw_xs]; rfl) (le_refl _) (by omega)
        obtain ⟨z3, hz3⟩ := Option.isSome_iff_exists.mp hws3
        refine ⟨z3, hz3, ?_⟩
        obtain ⟨e3, _, _⟩ := win_fields hz3
        obtain ⟨ez, _, _⟩ := win_fields hw_xs
        have hpref : xs.extract s (s + 3) <+: xs.extract s (s + 3 + extra) := by
          have h1 : xs.extract s (s + 3) = (xs.drop s).take 3 := by simp [List.extract]
          have h2 : xs.extract s (s + 3 + extra) = (xs.drop s).take (3 + extra) := by
            simp [List.extract, Nat.add_assoc]
          rw [h1, h2]
          exact List.take_prefix_take_left (l := xs.drop s) (show 3 ≤ 3 + extra by omega)
        rw [e3, ez] at hpref
        rcases hpref with ⟨t, ht⟩
        simp [Center.cover] at ht
        obtain ⟨ha, hb, hc, _⟩ := ht
        cases z3; cases z; simp_all [Center.core]
      obtain ⟨z3, hz3, hcore_eq⟩ := hw3
      have hbreak : ∃ back : Seg P, (xs.take j)[k + 1]? = some back ∧ ¬ overlaps z.core back.range ∧ s + 3 ≤ k := by
        rcases hthird with htu | htd
        · unfold Center.thirdAt Center.firstShapeIndex? at htu
          obtain ⟨hk3, hsh⟩ := Bool.and_eq_true_iff.mp htu
          have hk3' : s + 3 ≤ k := by have := of_decide_eq_true hk3; omega
          have hshape : z.thirdShapeAt .up (xs.take j) k = true := List.find?_some (beq_iff_eq.mp hsh)
          unfold Center.thirdShapeAt at hshape
          have h2 := (Bool.and_eq_true_iff.mp hshape).2
          cases hl : (xs.take j)[k]? with
          | none => simp [hl] at h2
          | some leave =>
            cases hb : (xs.take j)[k + 1]? with
            | none => simp [hl, hb] at h2
            | some back =>
              have h2' : (((k + 1 == z.stop) || ((k == z.stop) && decide (z.leavesUp leave))) &&
                  decide (z.thirdBuyEvent leave back)) = true := by
                simpa only [hl, hb] using h2
              have hbuy : z.thirdBuyEvent leave back := of_decide_eq_true (Bool.and_eq_true_iff.mp h2').2
              have hno : ¬ overlaps z.core back.range := by
                intro hov
                have h1 := (overlaps_iff.mp hov).2
                exact not_lt_of_ge h1 hbuy.2.2
              exact ⟨back, rfl, hno, hk3'⟩
        · unfold Center.thirdAt Center.firstShapeIndex? at htd
          obtain ⟨hk3, hsh⟩ := Bool.and_eq_true_iff.mp htd
          have hk3' : s + 3 ≤ k := by have := of_decide_eq_true hk3; omega
          have hshape : z.thirdShapeAt .down (xs.take j) k = true := List.find?_some (beq_iff_eq.mp hsh)
          unfold Center.thirdShapeAt at hshape
          have h2 := (Bool.and_eq_true_iff.mp hshape).2
          cases hl : (xs.take j)[k]? with
          | none => simp [hl] at h2
          | some leave =>
            cases hb : (xs.take j)[k + 1]? with
            | none => simp [hl, hb] at h2
            | some back =>
              have h2' : (((k + 1 == z.stop) || ((k == z.stop) && decide (z.leavesDown leave))) &&
                  decide (z.thirdSellEvent leave back)) = true := by
                simpa only [hl, hb] using h2
              have hsell : z.thirdSellEvent leave back := of_decide_eq_true (Bool.and_eq_true_iff.mp h2').2
              have hno : ¬ overlaps z.core back.range := by
                intro hov
                have h1 := (overlaps_iff.mp hov).1
                exact not_lt_of_ge h1 hsell.2.2
              exact ⟨back, rfl, hno, hk3'⟩
      obtain ⟨back, hbk, hno, hk3'⟩ := hbreak
      have hk1_lt : k + 1 < (xs.take j).length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hbk; contradiction
      have hk1_j : k + 1 < j := by simp [List.length_take] at hk1_lt; omega
      have hxs_k1 : xs[k + 1]? = some back := by
        rwa [List.getElem?_take_of_lt hk1_j] at hbk
      have hle := extRun_le_of_not_overlaps hz3 (by omega) hxs_k1 (hcore_eq ▸ hno)
      omega

private theorem earlyTimingPullback_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {s j : Nat} (hj : j ≤ xs.length) :
    earlyTimingPullback ys s j = earlyTimingPullback xs s j := by
  obtain ⟨t, rfl⟩ := List.isPrefixOf_iff_prefix.mp hp
  unfold earlyTimingPullback
  simp [List.take_append_of_le_length hj]

/-- 核心引理：一旦 `window? xs s (s + 9)` 成立，在 `j ≤ s + 9` 范围内不可能触发途径二。 -/
private theorem window9_imp_no_earlyPullback {xs : List (Seg P)} {s j : Nat}
    (hw9 : (Center.window? xs s (s + 9)).isSome = true) (hj : j ≤ s + 9) :
    earlyTimingPullback xs s j = false := by
  obtain ⟨_, hlen9, _, _⟩ := (window?_some_iff_bounds xs s (s + 9)).mp hw9
  have hge9 : 9 ≤ extRun xs s := le_extRun_of_window? hw9
  by_contra hne
  have ht : earlyTimingPullback xs s j = true := by
    cases h : earlyTimingPullback xs s j <;> simp_all
  have hlt := earlyTimingPullback_breaks_core_lt (by omega) ht
  omega

/-- 核心引理：一旦 `firstSeedFrom xs i = some s` 且 `window? xs s (s + 9)` 成立，
    现行默认 `carryClass` 仅在 `j = s + 9` 处非空（`nineAt` 为真给 `some 1`，否则给 `some 0`）。 -/
theorem carryClass_of_window9 {xs : List (Seg P)} {past : List Nat} {i s j : Nat}
    (hs : firstSeedFrom xs i = some s)
    (hw9 : (Center.window? xs s (s + 9)).isSome = true) :
    carryClass CarryNineParams.default xs past i j =
      if j == s + 9 then some (if nineAt xs s then 1 else 0) else none := by
  obtain ⟨_, hlen9, _, _⟩ := (window?_some_iff_bounds xs s (s + 9)).mp hw9
  obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp hw9
  rw [carryClass_default_eq, hs]
  dsimp only
  by_cases hjeq : j = s + 9
  · subst hjeq
    have hng : (decide (s + 9 > xs.length) || decide (s + 9 < s + 3)) = false := by
      rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
    have hcap : (decide (s + 9 ≤ s + 9) && (Center.window? xs s (s + 9)).isSome) = true := by
      rw [decide_eq_true (le_refl _), hw9]; rfl
    simp only [hng, Bool.false_eq_true, ↓reduceIte, hcap, bne_self_eq_false, beq_self_eq_true]
    cases nineAt xs s <;> rfl
  · simp only [beq_iff_eq, hjeq, ↓reduceIte]
    by_cases hguard : (decide (j > xs.length) || decide (j < s + 3)) = true
    · simp only [hguard, ↓reduceIte]
    · have hgf : (decide (j > xs.length) || decide (j < s + 3)) = false := Bool.eq_false_iff.mpr hguard
      simp only [hgf, Bool.false_eq_true, ↓reduceIte]
      have hj_bounds : j ≤ xs.length ∧ s + 3 ≤ j := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hgf
        exact hgf
      by_cases hge9 : s + 9 ≤ j
      · have hcap : (decide (s + 9 ≤ j) && (Center.window? xs s (s + 9)).isSome) = true := by
          rw [decide_eq_true hge9, hw9]; rfl
        have hbne : (j != s + 9) = true := by simp [hjeq]
        simp only [hcap, ↓reduceIte, hbne]
      · have hjlt9 : j < s + 9 := by omega
        have hnoep : earlyTimingPullback xs s j = false := window9_imp_no_earlyPullback hw9 (by omega)
        simp only [hge9, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnoep]
        cases hwj : Center.window? xs s j with
        | none => rfl
        | some z =>
          cases hxj : xs[j]? with
          | none => rfl
          | some leave =>
            have hext : z.extendsWith leave := before_longer hwj hz9 hjlt9 hxj
            simp [hext]

/-- 步进组合引理：`walkSplitNineState` 沿追加末端一步展开。 -/
private theorem walkSplitNineState_append_step (xs : List (Seg P)) (st : SplitNineState)
    (l : List Nat) (a b : Nat) :
    walkSplitNineState xs st (l ++ [a, b]) =
      stepSplitNineState xs (walkSplitNineState xs st (l ++ [a])) a b := by
  induction l generalizing st with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y tail =>
      simpa [walkSplitNineState] using ih (stepSplitNineState xs st x y)

/-- `evalSplitNineState` 的单步递推：`eval xs (i :: past) next = step xs (eval xs past i) i next`。 -/
theorem evalSplitNineState_cons (xs : List (Seg P)) (past : List Nat) (i next : Nat) :
    evalSplitNineState xs (i :: past) next =
      stepSplitNineState xs (evalSplitNineState xs past i) i next := by
  unfold evalSplitNineState
  have hrev : (i :: past).reverse ++ [next] = past.reverse ++ [i, next] := by
    simp [List.reverse_cons, List.append_assoc]
  rw [hrev]
  exact walkSplitNineState_append_step xs .fresh past.reverse i next

/-- 状态机不变量：`.mid e2 e3` 与 `.last e3` 始终携带 `≥ 3` 长度界与总长界。 -/
def SplitNineState.Valid (xs : List (Seg P)) (i : Nat) : SplitNineState → Prop
  | .fresh => True
  | .invalid => True
  | .mid e2 e3 => i + 3 ≤ e2 ∧ e2 + 3 ≤ e3 ∧ e3 ≤ xs.length
  | .last e3 => i + 3 ≤ e3 ∧ e3 ≤ xs.length

theorem stepSplitNineState_valid (xs : List (Seg P)) {st : SplitNineState} {cur next : Nat}
    (h : st.Valid xs cur) :
    (stepSplitNineState xs st cur next).Valid xs next := by
  unfold stepSplitNineState
  by_cases hguard : (!(decide (cur < next) && decide (next ≤ xs.length))) = true
  · simp [hguard, SplitNineState.Valid]
  · simp only [hguard]
    cases st with
    | invalid => trivial
    | mid e2 e3 =>
      dsimp only
      by_cases heq : (next == e2) = true
      · simp only [heq, ↓reduceIte]
        have hne : next = e2 := beq_iff_eq.mp heq
        subst hne
        exact ⟨h.2.1, h.2.2⟩
      · simp [heq, SplitNineState.Valid]
    | last e3 =>
      dsimp only
      by_cases heq : (next == e3) = true <;> simp [heq, SplitNineState.Valid]
    | fresh =>
      dsimp only
      cases hs : firstSeedFrom xs cur with
      | none => trivial
      | some s =>
        dsimp only
        by_cases hw9 : (Center.window? xs s (s + 9)).isSome = true
        · simp only [hw9, ↓reduceIte]
          by_cases hna : nineAt xs s = true
          · simp only [hna, ↓reduceIte]
            by_cases heq : (next == s + 3) = true
            · simp only [heq, ↓reduceIte]
              have hne : next = s + 3 := beq_iff_eq.mp heq
              subst hne
              obtain ⟨_, hlen9, _, _⟩ := (window?_some_iff_bounds xs s (s + 9)).mp hw9
              exact ⟨by omega, by omega, hlen9⟩
            · simp [heq, SplitNineState.Valid]
          · simp only [hna]
            by_cases heq : (next == s + 9) = true <;> simp [heq, SplitNineState.Valid]
        · simp only [hw9]
          by_cases hlt : s + extRun xs s < xs.length <;> simp [hlt, SplitNineState.Valid]

theorem walkSplitNineState_valid_append (xs : List (Seg P)) (st : SplitNineState) (l : List Nat) (i : Nat) :
    (match l with | [] => st.Valid xs i | cur :: _ => st.Valid xs cur) →
    (walkSplitNineState xs st (l ++ [i])).Valid xs i := by
  induction l generalizing st with
  | nil =>
    intro h
    simpa [walkSplitNineState] using h
  | cons cur rest ih =>
    intro h
    cases rest with
    | nil =>
      simpa [walkSplitNineState] using stepSplitNineState_valid xs h
    | cons next tail =>
      simpa [walkSplitNineState] using ih (stepSplitNineState xs st cur next) (stepSplitNineState_valid xs h)

theorem evalSplitNineState_valid (xs : List (Seg P)) (past : List Nat) (i : Nat) :
    (evalSplitNineState xs past i).Valid xs i := by
  unfold evalSplitNineState
  apply walkSplitNineState_valid_append
  cases past.reverse <;> trivial

private theorem splitNineScore_info {xs : List (Seg P)} {past : List Nat} {i j sc : Nat}
    (h : splitNineScore xs past i j = some sc) :
    (splitNineClass xs past i j = some 0 ∧ sc = 0) ∨
    (splitNineClass xs past i j = some 1 ∧
      (sc = 1 ∨ (sc = 2 ∧ ∀ t < j, splitNineClass xs past i t ≠ some 1))) := by
  unfold splitNineScore at h
  split at h
  · rename_i hc
    right; refine ⟨hc, ?_⟩
    split at h
    · left; simpa using h.symm
    · right; constructor
      · simpa using h.symm
      · intro t ht hct
        have yes : ((List.range j).any fun q => splitNineClass xs past i q == some 1) = true :=
          List.any_eq_true.mpr ⟨t, List.mem_range.mpr ht, by simp [← hct]⟩
        contradiction
  · left; exact ⟨by assumption, by simpa using h.symm⟩
  · contradiction

private theorem splitNineClass_bounds {xs : List (Seg P)} {past : List Nat} {i j v : Nat}
    (h : splitNineClass xs past i j = some v) : i < j ∧ j ≤ xs.length := by
  unfold splitNineClass at h
  split at h
  · contradiction
  · rename_i hok
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hok
    exact ⟨hok.2, hok.1⟩

private theorem splitNineScore_le_two {xs : List (Seg P)} {past : List Nat} {i j sc : Nat}
    (h : splitNineScore xs past i j = some sc) : sc ≤ 2 := by
  rcases splitNineScore_info h with ⟨_, rfl⟩ | ⟨_, h1 | ⟨rfl, _⟩⟩
  · omega
  · subst h1; omega
  · omega

/-- 状态机前缀稳定性核心：非 `.invalid` 单步转移在前缀延拓 `xs <+: ys` 下不变。 -/
private theorem stepSplitNineState_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {st : SplitNineState} {cur next : Nat}
    (hne : stepSplitNineState xs st cur next ≠ .invalid) :
    stepSplitNineState ys st cur next = stepSplitNineState xs st cur next := by
  have hlen := length_le_of_prefix hp
  unfold stepSplitNineState at hne ⊢
  split at hne
  · exact (hne rfl).elim
  · rename_i hok
    have hok' : cur < next ∧ next ≤ xs.length := by
      simpa only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or,
        not_not] using hok
    have h1 : decide (cur < next) = true := decide_eq_true hok'.1
    have h2 : decide (next ≤ ys.length) = true := decide_eq_true (by omega)
    have hok_ys : (!(decide (cur < next) && decide (next ≤ ys.length))) = false := by
      rw [h1, h2]; rfl
    simp only [hok_ys, hok, Bool.false_eq_true, ↓reduceIte]
    cases st with
    | invalid => exact (hne rfl).elim
    | mid e2 e3 => rfl
    | last e3 => rfl
    | fresh =>
      dsimp only at hne ⊢
      cases hs : firstSeedFrom xs cur with
      | none => rw [hs] at hne; exact (hne rfl).elim
      | some s =>
        simp only [hs] at hne
        have hs_ys := firstSeedFrom_of_prefix hp hs
        rw [hs_ys]
        dsimp only
        by_cases hw9 : (Center.window? xs s (s + 9)).isSome = true
        · obtain ⟨_, hlen9, _, _⟩ := (window?_some_iff_bounds xs s (s + 9)).mp hw9
          have hw9_ys : (Center.window? ys s (s + 9)).isSome = true := by
            rwa [window?_of_prefix hp hlen9]
          have hna_ys : nineAt ys s = nineAt xs s := nineAt_of_prefix hp hlen9
          simp only [hw9, hw9_ys, hna_ys, ↓reduceIte]
        · have hw9f : (Center.window? xs s (s + 9)).isSome = false := Bool.eq_false_iff.mpr hw9
          simp only [hw9f, Bool.false_eq_true, ↓reduceIte] at hne ⊢
          split at hne
          · rename_i hlt
            have hws : (Center.window? xs s (s + 3)).isSome = true := firstSeedFrom_window hs
            have hext_eq := extRun_of_prefix hp hws hlt
            have hw9_ys : (Center.window? ys s (s + 9)).isSome = false := by
              by_contra hne9
              have ht9 : (Center.window? ys s (s + 9)).isSome = true := by
                cases h : (Center.window? ys s (s + 9)).isSome <;> simp_all
              have hge9 : 9 ≤ extRun ys s := le_extRun_of_window? ht9
              have hs9_le : s + 9 ≤ xs.length := by omega
              rw [window?_of_prefix hp hs9_le] at ht9
              rw [hw9f] at ht9; contradiction
            have hlt_ys : s + extRun ys s < ys.length := by omega
            simp [hw9_ys, hlt, hlt_ys]
          · exact (hne rfl).elim

private theorem walkSplitNineState_invalid (xs : List (Seg P)) (ms : List Nat) :
    walkSplitNineState xs .invalid ms = .invalid := by
  induction ms with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      unfold walkSplitNineState
      have hinv : stepSplitNineState xs .invalid a b = .invalid := by
        unfold stepSplitNineState; split <;> rfl
      rw [hinv]
      exact ih

private theorem walkSplitNineState_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    (st : SplitNineState) (ms : List Nat)
    (hne : walkSplitNineState xs st ms ≠ .invalid) :
    walkSplitNineState ys st ms = walkSplitNineState xs st ms := by
  induction ms generalizing st with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      unfold walkSplitNineState at hne ⊢
      have hstep_ne : stepSplitNineState xs st a b ≠ .invalid := by
        intro hbad
        rw [hbad, walkSplitNineState_invalid] at hne
        exact hne rfl
      rw [stepSplitNineState_of_prefix hp hstep_ne]
      exact ih (stepSplitNineState xs st a b) hne

/-- 状态机前缀稳定性：任意非 `.invalid` 状态在前缀延拓 `xs <+: ys` 下保持不变。 -/
theorem evalSplitNineState_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    (past : List Nat) (i : Nat)
    (hne : evalSplitNineState xs past i ≠ .invalid) :
    evalSplitNineState ys past i = evalSplitNineState xs past i :=
  walkSplitNineState_of_prefix hp .fresh (past.reverse ++ [i]) hne

end Helpers

/-! ## S1（单变量性定理族：逐点等价、九段升级点精确 1→3 替换、规范行与规范塔 L0 合并恒等） -/

section S1

universe u
variable {P : Type u} [LinearOrder P]

/-- 辅助：`splitNineClass` 在 `.fresh` 且非九段升级点上与 `carryClass CarryNineParams.default` 逐点相等。 -/
theorem splitNineClass_eq_carryClass_of_fresh_not_upgrade
    (xs : List (Seg P)) (past pCarry : List Nat) (i j : Nat)
    (hfresh : evalSplitNineState xs past i = .fresh)
    (hno : isNineUpgradeAt xs i = false) :
    splitNineClass xs past i j = carryClass CarryNineParams.default xs pCarry i j := by
  unfold splitNineClass
  rw [carryClass_default_eq]
  cases hs : firstSeedFrom xs i with
  | none =>
    by_cases hg : (decide (j > xs.length) || decide (j ≤ i)) = true
    · simp only [hg, ↓reduceIte]
    · have hgf : (decide (j > xs.length) || decide (j ≤ i)) = false := Bool.eq_false_iff.mpr hg
      simp only [hgf, Bool.false_eq_true, ↓reduceIte, hfresh]
  | some seed =>
    have his : i ≤ seed := firstSeed_ge_local hs
    have hna : nineAt xs seed = false := by
      unfold isNineUpgradeAt at hno
      simpa [hs] using hno
    dsimp only
    by_cases hgt : j > xs.length
    · have hg1 : (decide (j > xs.length) || decide (j ≤ i)) = true := by
        rw [decide_eq_true hgt]; rfl
      have hg2 : (decide (j > xs.length) || decide (j < seed + 3)) = true := by
        rw [decide_eq_true hgt]; rfl
      simp only [hg1, hg2, ↓reduceIte]
    · by_cases hlt3 : j < seed + 3
      · have hg2 : (decide (j > xs.length) || decide (j < seed + 3)) = true := by
          rw [decide_eq_true hlt3]; simp
        by_cases hlei : j ≤ i
        · have hg1 : (decide (j > xs.length) || decide (j ≤ i)) = true := by
            rw [decide_eq_true hlei]; simp
          simp only [hg1, hg2, ↓reduceIte]
        · have hg1 : (decide (j > xs.length) || decide (j ≤ i)) = false := by
            rw [decide_eq_false hgt, decide_eq_false hlei]; rfl
          rw [hg1, hg2]
          simp only [Bool.false_eq_true, ↓reduceIte, hfresh, hlt3]
      · have hnotlei : ¬ (j ≤ i) := by omega
        have hg1 : (decide (j > xs.length) || decide (j ≤ i)) = false := by
          rw [decide_eq_false hgt, decide_eq_false hnotlei]; rfl
        have hg2 : (decide (j > xs.length) || decide (j < seed + 3)) = false := by
          rw [decide_eq_false hgt, decide_eq_false hlt3]; rfl
        rw [hg1, hg2]
        simp only [Bool.false_eq_true, ↓reduceIte, hfresh, hlt3, hna]

/-- **S1a（规则级逐点单变量定理）**：对任意段列 `xs`、既往块首 `past`、位置 `i, j` 与层深 `k`，
    只要当前处于正常状态（`evalSplitNineState xs past i = .fresh`，即不处于九段三分中途且历史有效）
    且位置 `i` 本身不触发九段升级（`isNineUpgradeAt xs i = false`），则 `splitNineRule` 的 `rank`
    与 `confirmed` 逐位等于 `carryNineRule CarryNineParams.default`（对任意 `pCarry`）。 -/
theorem s1a_splitNine_eq_carry_of_fresh_not_upgrade
    (k : Nat) (xs : List (Seg P)) (past pCarry : List Nat) (i j : Nat)
    (hfresh : evalSplitNineState xs past i = .fresh)
    (hno : isNineUpgradeAt xs i = false) :
    splitNineRule.rank k xs past i j = (carryNineRule CarryNineParams.default).rank k xs pCarry i j ∧
    splitNineRule.confirmed k xs past i j = (carryNineRule CarryNineParams.default).confirmed k xs pCarry i j := by
  have hcls : ∀ t, splitNineClass xs past i t = carryClass CarryNineParams.default xs pCarry i t :=
    fun t => splitNineClass_eq_carryClass_of_fresh_not_upgrade xs past pCarry i t hfresh hno
  have hsc : splitNineScore xs past i j = carryScore CarryNineParams.default xs pCarry i j := by
    unfold splitNineScore carryScore
    simp only [hcls]
    rfl
  refine ⟨hsc, ?_⟩
  change splitNineConfirmed xs past i j =
    (carryScore CarryNineParams.default xs pCarry i j == some 2 ||
      (CarryNineParams.default.timing == .coreBroken && atCarryCap CarryNineParams.default xs i j &&
        !(List.range j).any (fun t => carryClass CarryNineParams.default xs pCarry i t == some 1)))
  unfold splitNineConfirmed
  simp only [hsc, hfresh, beq_self_eq_true, Bool.true_and, hcls, timing_default]

/-- **S1a 推论（空历史无前提版）**：`past = []` 时，只要 `i` 不触发九段升级，两规则逐位相等。 -/
theorem s1a_splitNine_eq_carry_nil_past
    (k : Nat) (xs : List (Seg P)) (i j : Nat)
    (hno : isNineUpgradeAt xs i = false) :
    splitNineRule.rank k xs [] i j = (carryNineRule CarryNineParams.default).rank k xs [] i j ∧
    splitNineRule.confirmed k xs [] i j = (carryNineRule CarryNineParams.default).confirmed k xs [] i j :=
  s1a_splitNine_eq_carry_of_fresh_not_upgrade k xs [] [] i j rfl hno

/-- 辅助：唯一 `some 1` 处（其余 `j` 均 `none`）的 `winners`、得分与确认刻画。 -/
private theorem winners_of_unique_rank2 {r : BlockRule.{u}} {k : Nat} {xs : List (Seg P)}
    {past : List Nat} {i target : Nat}
    (hlt : i < target) (hle : target ≤ xs.length)
    (hval : ∀ j, r.rank k xs past i j = if j == target then some 2 else none) :
    winners r k xs past i = [target] := by
  have hends : r.ends k xs past i = [(target, 2)] := by
    unfold BlockRule.ends
    have hsplit : List.range (xs.length + 1) =
        List.range target ++ target :: (List.range (xs.length - target)).map (target + 1 + ·) := by
      have hadd : xs.length + 1 = target + (1 + (xs.length - target)) := by omega
      rw [hadd, List.range_add, List.range_add, List.range_one]
      simp only [List.map_cons, Nat.add_zero, List.cons_append, List.nil_append, List.map_map]
      congr 2
      apply List.map_congr_left
      intro x _
      dsimp only [Function.comp_def]
      omega
    rw [hsplit, List.filterMap_append, List.filterMap_cons]
    have hpre : (List.range target).filterMap (fun j =>
        if i < j then (r.rank k xs past i j).map (fun score => (j, score)) else none) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro j hj
      have hjlt : j < target := List.mem_range.mp hj
      have hne : j ≠ target := by omega
      simp [hval j, hne]
    have hsuf : ((List.range (xs.length - target)).map (target + 1 + ·)).filterMap (fun j =>
        if i < j then (r.rank k xs past i j).map (fun score => (j, score)) else none) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro j hj
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hj
      have hne : target + 1 + x ≠ target := by omega
      simp [hval (target + 1 + x), hne]
    rw [hpre, hsuf]
    simp [hlt, hval target]
  have hpref : r.preferred k xs past i target = true := by
    unfold BlockRule.preferred
    rw [hval target, hends]
    simp [hlt, hle]
  unfold winners
  rw [hends]
  simp [hpref]

/-- **S1b（九段升级触发点处的精确 1→3 替换定理）**：
    对任意段列 `xs`、正常态 `(past, i)`，若 `firstSeedFrom xs i = some s` 且 `nineAt xs s = true`：
    1. 现行默认规则对 `j = s + 9` 给 `rank = some 2, confirmed = true`，对一切 `j ≠ s + 9` 给 `none, false`（`winners = [s + 9]`）；
    2. `splitNineRule` 依次精确切出三块 `[i, s+3)`、`[s+3, s+6)`、`[s+6, s+9)`，三块皆唯一占优（`rank = some 2, confirmed = true`，其他 `j` 均 `none, false`）；
    3. 切完第三块 `[s+6, s+9)` 后状态机精准归 `.fresh`，后续块首从 `s + 9` 起重新与现行对齐。 -/
theorem s1b_splitNine_at_nine_upgrade
    (k : Nat) (xs : List (Seg P)) (past pCarry : List Nat) (i s : Nat)
    (hfresh : evalSplitNineState xs past i = .fresh)
    (hs : firstSeedFrom xs i = some s)
    (hna : nineAt xs s = true) :
    let d := carryNineRule CarryNineParams.default
    (∀ j, d.rank k xs pCarry i j = (if j == s + 9 then some 2 else none) ∧
          d.confirmed k xs pCarry i j = (j == s + 9)) ∧
    winners d k xs pCarry i = [s + 9] ∧
    (∀ j, splitNineRule.rank k xs past i j = (if j == s + 3 then some 2 else none) ∧
          splitNineRule.confirmed k xs past i j = (j == s + 3)) ∧
    winners splitNineRule k xs past i = [s + 3] ∧
    evalSplitNineState xs (i :: past) (s + 3) = .mid (s + 6) (s + 9) ∧
    (∀ j, splitNineRule.rank k xs (i :: past) (s + 3) j = (if j == s + 6 then some 2 else none) ∧
          splitNineRule.confirmed k xs (i :: past) (s + 3) j = (j == s + 6)) ∧
    winners splitNineRule k xs (i :: past) (s + 3) = [s + 6] ∧
    evalSplitNineState xs ((s + 3) :: i :: past) (s + 6) = .last (s + 9) ∧
    (∀ j, splitNineRule.rank k xs ((s + 3) :: i :: past) (s + 6) j = (if j == s + 9 then some 2 else none) ∧
          splitNineRule.confirmed k xs ((s + 3) :: i :: past) (s + 6) j = (j == s + 9)) ∧
    winners splitNineRule k xs ((s + 3) :: i :: past) (s + 6) = [s + 9] ∧
    evalSplitNineState xs ((s + 6) :: (s + 3) :: i :: past) (s + 9) = .fresh := by
  have hw9 : (Center.window? xs s (s + 9)).isSome = true := nineAt_imp_window9 hna
  obtain ⟨_, hlen9, _, _⟩ := (window?_some_iff_bounds xs s (s + 9)).mp hw9
  have his : i ≤ s := firstSeed_ge_local hs
  -- 1. CarryNine default at i
  have hcarry_cls : ∀ j, carryClass CarryNineParams.default xs pCarry i j =
      if j == s + 9 then some 1 else none := by
    intro j
    rw [carryClass_of_window9 hs hw9, hna]
    simp
  have hcarry_rk : ∀ j, (carryNineRule CarryNineParams.default).rank k xs pCarry i j =
      if j == s + 9 then some 2 else none := by
    intro j
    change carryScore CarryNineParams.default xs pCarry i j = _
    unfold carryScore
    rw [hcarry_cls j]
    by_cases hj : j = s + 9
    · subst hj
      simp only [beq_self_eq_true, ↓reduceIte]
      have hno : ((List.range (s + 9)).any fun t => carryClass CarryNineParams.default xs pCarry i t == some 1) = false := by
        rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
        rintro ⟨t, ht, h1⟩
        have htl : t < s + 9 := List.mem_range.mp ht
        rw [hcarry_cls t] at h1
        have hne : t ≠ s + 9 := by omega
        simp [hne] at h1
      rw [hno]; rfl
    · simp [hj]
  have hcarry_cf : ∀ j, (carryNineRule CarryNineParams.default).confirmed k xs pCarry i j = (j == s + 9) := by
    intro j
    change (carryScore CarryNineParams.default xs pCarry i j == some 2 ||
      (CarryNineParams.default.timing == .coreBroken && atCarryCap CarryNineParams.default xs i j &&
        !(List.range j).any (fun t => carryClass CarryNineParams.default xs pCarry i t == some 1))) = _
    have hr := hcarry_rk j
    change carryScore CarryNineParams.default xs pCarry i j = _ at hr
    rw [hr]
    by_cases hj : j = s + 9
    · subst hj; simp
    · have hbf : (j == s + 9) = false := by simp [hj]
      have hat : atCarryCap CarryNineParams.default xs i j = false := by
        rw [atCarryCap_default, hs]
        simp [hbf]
      simp [hbf, hat]
  have hcarry_win : winners (carryNineRule CarryNineParams.default) k xs pCarry i = [s + 9] :=
    winners_of_unique_rank2 (by omega) hlen9 hcarry_rk
  -- 2. SplitNine block 1: [i, s+3)
  have hs1_cls : ∀ j, splitNineClass xs past i j = if j == s + 3 then some 1 else none := by
    intro j
    unfold splitNineClass
    by_cases hj : j = s + 3
    · subst hj
      have hg : (decide (s + 3 > xs.length) || decide (s + 3 ≤ i)) = false := by
        rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
      simp only [hg, Bool.false_eq_true, ↓reduceIte, hfresh, hs, show ¬ (s + 3 < s + 3) by omega, hna,
        beq_self_eq_true]
    · simp only [beq_iff_eq, hj, ↓reduceIte]
      by_cases hg : (decide (j > xs.length) || decide (j ≤ i)) = true
      · simp [hg]
      · have hgf : (decide (j > xs.length) || decide (j ≤ i)) = false := Bool.eq_false_iff.mpr hg
        simp only [hgf, Bool.false_eq_true, ↓reduceIte, hfresh, hs]
        by_cases hlt3 : j < s + 3
        · simp [hlt3]
        · simp [hlt3, hna, hj]
  have hs1_rk : ∀ j, splitNineRule.rank k xs past i j = if j == s + 3 then some 2 else none := by
    intro j
    change splitNineScore xs past i j = _
    unfold splitNineScore
    rw [hs1_cls j]
    by_cases hj : j = s + 3
    · subst hj
      simp only [beq_self_eq_true, ↓reduceIte]
      have hno : ((List.range (s + 3)).any fun t => splitNineClass xs past i t == some 1) = false := by
        rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
        rintro ⟨t, ht, h1⟩
        have htl : t < s + 3 := List.mem_range.mp ht
        rw [hs1_cls t] at h1
        have hne : t ≠ s + 3 := by omega
        simp [hne] at h1
      rw [hno]; rfl
    · simp [hj]
  have hs1_cf : ∀ j, splitNineRule.confirmed k xs past i j = (j == s + 3) := by
    intro j
    change splitNineConfirmed xs past i j = _
    unfold splitNineConfirmed
    have hr := hs1_rk j
    change splitNineScore xs past i j = _ at hr
    rw [hr]
    by_cases hj : j = s + 3
    · subst hj; simp
    · have hbf : (j == s + 3) = false := by simp [hj]
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      by_cases hj9 : j = s + 9
      · subst hj9
        have hany : ((List.range (s + 9)).any fun t => splitNineClass xs past i t == some 1) = true :=
          List.any_eq_true.mpr ⟨s + 3, List.mem_range.mpr (by omega), by simp [hs1_cls (s + 3)]⟩
        simp [hany]
      · have hbf9 : (j == s + 9) = false := by simp [hj9]
        have hat : atCarryCap CarryNineParams.default xs i j = false := by
          rw [atCarryCap_default, hs]; simp [hbf9]
        simp [hat]
  have hs1_win : winners splitNineRule k xs past i = [s + 3] :=
    winners_of_unique_rank2 (by omega) (by omega) hs1_rk
  -- 3. State transition 1 -> mid (s+6) (s+9)
  have hst_mid : evalSplitNineState xs (i :: past) (s + 3) = .mid (s + 6) (s + 9) := by
    rw [evalSplitNineState_cons, hfresh]
    unfold stepSplitNineState
    have hg : (!(decide (i < s + 3) && decide (s + 3 ≤ xs.length))) = false := by
      rw [decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
    simp [hg, hs, hw9, hna]
  -- 4. SplitNine block 2: [s+3, s+6)
  have hs2_cls : ∀ j, splitNineClass xs (i :: past) (s + 3) j = if j == s + 6 then some 1 else none := by
    intro j
    unfold splitNineClass
    by_cases hj : j = s + 6
    · subst hj
      have hg : (decide (s + 6 > xs.length) || decide (s + 6 ≤ s + 3)) = false := by
        rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
      simp only [hg, Bool.false_eq_true, ↓reduceIte, hst_mid, beq_self_eq_true]
    · simp only [beq_iff_eq, hj, ↓reduceIte]
      by_cases hg : (decide (j > xs.length) || decide (j ≤ s + 3)) = true
      · simp [hg]
      · have hgf : (decide (j > xs.length) || decide (j ≤ s + 3)) = false := Bool.eq_false_iff.mpr hg
        simp [hgf, hst_mid, hj]
  have hs2_rk : ∀ j, splitNineRule.rank k xs (i :: past) (s + 3) j = if j == s + 6 then some 2 else none := by
    intro j
    change splitNineScore xs (i :: past) (s + 3) j = _
    unfold splitNineScore
    rw [hs2_cls j]
    by_cases hj : j = s + 6
    · subst hj
      simp only [beq_self_eq_true, ↓reduceIte]
      have hno : ((List.range (s + 6)).any fun t => splitNineClass xs (i :: past) (s + 3) t == some 1) = false := by
        rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
        rintro ⟨t, ht, h1⟩
        have htl : t < s + 6 := List.mem_range.mp ht
        rw [hs2_cls t] at h1
        have hne : t ≠ s + 6 := by omega
        simp [hne] at h1
      rw [hno]; rfl
    · simp [hj]
  have hs2_cf : ∀ j, splitNineRule.confirmed k xs (i :: past) (s + 3) j = (j == s + 6) := by
    intro j
    change splitNineConfirmed xs (i :: past) (s + 3) j = _
    unfold splitNineConfirmed
    have hr := hs2_rk j
    change splitNineScore xs (i :: past) (s + 3) j = _ at hr
    have hnf : (SplitNineState.mid (s + 6) (s + 9) == .fresh) = false := rfl
    rw [hr, hst_mid, hnf]
    by_cases hj : j = s + 6 <;> simp [hj]
  have hs2_win : winners splitNineRule k xs (i :: past) (s + 3) = [s + 6] :=
    winners_of_unique_rank2 (by omega) (by omega) hs2_rk
  -- 5. State transition 2 -> last (s+9)
  have hst_last : evalSplitNineState xs ((s + 3) :: i :: past) (s + 6) = .last (s + 9) := by
    rw [evalSplitNineState_cons, hst_mid]
    unfold stepSplitNineState
    have hg : (!(decide (s + 3 < s + 6) && decide (s + 6 ≤ xs.length))) = false := by
      rw [decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
    simp only [hg, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  -- 6. SplitNine block 3: [s+6, s+9)
  have hs3_cls : ∀ j, splitNineClass xs ((s + 3) :: i :: past) (s + 6) j = if j == s + 9 then some 1 else none := by
    intro j
    unfold splitNineClass
    by_cases hj : j = s + 9
    · subst hj
      have hg : (decide (s + 9 > xs.length) || decide (s + 9 ≤ s + 6)) = false := by
        rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
      simp only [hg, Bool.false_eq_true, ↓reduceIte, hst_last, beq_self_eq_true]
    · simp only [beq_iff_eq, hj, ↓reduceIte]
      by_cases hg : (decide (j > xs.length) || decide (j ≤ s + 6)) = true
      · simp [hg]
      · have hgf : (decide (j > xs.length) || decide (j ≤ s + 6)) = false := Bool.eq_false_iff.mpr hg
        simp [hgf, hst_last, hj]
  have hs3_rk : ∀ j, splitNineRule.rank k xs ((s + 3) :: i :: past) (s + 6) j = if j == s + 9 then some 2 else none := by
    intro j
    change splitNineScore xs ((s + 3) :: i :: past) (s + 6) j = _
    unfold splitNineScore
    rw [hs3_cls j]
    by_cases hj : j = s + 9
    · subst hj
      simp only [beq_self_eq_true, ↓reduceIte]
      have hno : ((List.range (s + 9)).any fun t => splitNineClass xs ((s + 3) :: i :: past) (s + 6) t == some 1) = false := by
        rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
        rintro ⟨t, ht, h1⟩
        have htl : t < s + 9 := List.mem_range.mp ht
        rw [hs3_cls t] at h1
        have hne : t ≠ s + 9 := by omega
        simp [hne] at h1
      rw [hno]; rfl
    · simp [hj]
  have hs3_cf : ∀ j, splitNineRule.confirmed k xs ((s + 3) :: i :: past) (s + 6) j = (j == s + 9) := by
    intro j
    change splitNineConfirmed xs ((s + 3) :: i :: past) (s + 6) j = _
    unfold splitNineConfirmed
    have hr := hs3_rk j
    change splitNineScore xs ((s + 3) :: i :: past) (s + 6) j = _ at hr
    have hnf : (SplitNineState.last (s + 9) == .fresh) = false := rfl
    rw [hr, hst_last, hnf]
    by_cases hj : j = s + 9 <;> simp [hj]
  have hs3_win : winners splitNineRule k xs ((s + 3) :: i :: past) (s + 6) = [s + 9] :=
    winners_of_unique_rank2 (by omega) hlen9 hs3_rk
  -- 7. State transition 3 -> fresh
  have hst_fresh : evalSplitNineState xs ((s + 6) :: (s + 3) :: i :: past) (s + 9) = .fresh := by
    rw [evalSplitNineState_cons, hst_last]
    unfold stepSplitNineState
    have hg : (!(decide (s + 6 < s + 9) && decide (s + 9 ≤ xs.length))) = false := by
      rw [decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
    simp only [hg, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  exact ⟨fun j => ⟨hcarry_rk j, hcarry_cf j⟩, hcarry_win,
         fun j => ⟨hs1_rk j, hs1_cf j⟩, hs1_win, hst_mid,
         fun j => ⟨hs2_rk j, hs2_cf j⟩, hs2_win, hst_last,
         fun j => ⟨hs3_rk j, hs3_cf j⟩, hs3_win, hst_fresh⟩

/-- 辅助：`expandNineSplits xs (i :: tail)` 总以 `i` 开头。 -/
private theorem expandNineSplits_cons_head (xs : List (Seg P)) (i : Nat) (tail : List Nat) :
    expandNineSplits xs (i :: tail) = i :: (expandNineSplits xs (i :: tail)).tail := by
  cases tail with
  | nil => rfl
  | cons j rest =>
    unfold expandNineSplits
    cases firstSeedFrom xs i with
    | none => rfl
    | some s =>
      dsimp only
      split <;> rfl

/-- 辅助：非九段升级步进在现行默认规则下必使 `stepSplitNineState` 保持 `.fresh`。 -/
private theorem stepSplitNineState_fresh_of_carry_nonupgrade {xs : List (Seg P)} {pCarry : List Nat}
    {i j v : Nat} (hno : isNineUpgradeAt xs i = false)
    (hc : carryClass CarryNineParams.default xs pCarry i j = some v) :
    stepSplitNineState xs .fresh i j = .fresh := by
  have ⟨hij, hjle⟩ := class_bounds hc
  unfold stepSplitNineState
  have hg : (!(decide (i < j) && decide (j ≤ xs.length))) = false := by
    rw [decide_eq_true hij, decide_eq_true hjle]; rfl
  simp only [hg, Bool.false_eq_true, ↓reduceIte]
  have hc0 := hc
  rw [carryClass_default_eq] at hc
  cases hs : firstSeedFrom xs i with
  | none => simp [hs] at hc
  | some s =>
    have hna : nineAt xs s = false := by
      unfold isNineUpgradeAt at hno; simpa [hs] using hno
    simp only [hs] at hc
    by_cases hw9 : (Center.window? xs s (s + 9)).isSome = true
    · have hc' := carryClass_of_window9 (past := pCarry) (j := j) hs hw9
      rw [hc', hna] at hc0
      have hj9 : j = s + 9 := by
        by_contra hne
        simp [hne] at hc0
      simp [hw9, hna, hj9]
    · have hw9f : (Center.window? xs s (s + 9)).isSome = false := Bool.eq_false_iff.mpr hw9
      simp only [hw9f, Bool.false_eq_true, ↓reduceIte]
      have hguard_f : (decide (j > xs.length) || decide (j < s + 3)) = false := by
        by_contra ht
        have htrue : (decide (j > xs.length) || decide (j < s + 3)) = true := by
          cases h : (decide (j > xs.length) || decide (j < s + 3)) <;> simp_all
        simp [htrue] at hc
      have hcapf : (decide (s + 9 ≤ j) && (Center.window? xs s (s + 9)).isSome) = false := by
        rw [hw9f]; simp
      simp only [hguard_f, hcapf, Bool.false_eq_true, ↓reduceIte] at hc
      split at hc
      · rename_i hep
        have hlt := earlyTimingPullback_breaks_core_lt hjle (Bool.and_eq_true_iff.mp hep).1
        have hlt_len : s + extRun xs s < xs.length := by omega
        simp [hlt_len]
      · split at hc
        · contradiction
        · cases hwj : Center.window? xs s j with
          | none => simp [hwj] at hc
          | some z =>
            cases hxj : xs[j]? with
            | none => simp [hwj, hxj] at hc
            | some leave =>
              simp only [hwj, hxj] at hc
              split at hc
              · rename_i hnotext
                have hnotext' : ¬ overlaps z.core leave.range := of_decide_eq_true hnotext
                have hws3 : (Center.window? xs s (s + 3)).isSome = true := firstSeedFrom_window hs
                obtain ⟨z3, hz3⟩ := Option.isSome_iff_exists.mp hws3
                have hcore_eq : z3.core = z.core := by
                  obtain ⟨e3, _, _⟩ := win_fields hz3
                  obtain ⟨ez, hlj, _⟩ := win_fields hwj
                  have hpref : xs.extract s (s + 3) <+: xs.extract s j := by
                    have h1 : xs.extract s (s + 3) = (xs.drop s).take 3 := by simp [List.extract]
                    have h2 : xs.extract s j = (xs.drop s).take (j - s) := by simp [List.extract]
                    rw [h1, h2]
                    exact List.take_prefix_take_left (l := xs.drop s) (by omega)
                  rw [e3, ez] at hpref
                  rcases hpref with ⟨t, ht⟩
                  simp [Center.cover] at ht
                  obtain ⟨ha, hb, hc', _⟩ := ht
                  cases z3; cases z; simp_all [Center.core]
                have hjlt_len : j < xs.length := by
                  by_contra hge
                  rw [List.getElem?_eq_none (by omega)] at hxj; contradiction
                have hle := extRun_le_of_not_overlaps hz3 (by exact (win_fields hwj).2.1) hxj (hcore_eq ▸ hnotext')
                have hlt_len : s + extRun xs s < xs.length := by omega
                simp [hlt_len]
              · contradiction

/-- 核心走塔对应：`carryNineRule default` 的规范走塔 `Walk` 经 `expandNineSplits` 精确对应
    `splitNineRule` 的规范走塔 `Walk`。 -/
theorem splitNine_walk_of_carry_walk {k : Nat} {xs : List (Seg P)}
    {pCarry pSplit : List Nat} {i : Nat} {tail : List Nat}
    (hfresh : evalSplitNineState xs pSplit i = .fresh)
    (hw : Walk (carryNineRule CarryNineParams.default) k xs pCarry i tail) :
    Walk splitNineRule k xs pSplit i (expandNineSplits xs (i :: tail)).tail := by
  induction hw generalizing pSplit with
  | @stop pC i hEmpty =>
    change Walk splitNineRule k xs pSplit i []
    have hno : isNineUpgradeAt xs i = false := by
      by_contra hne
      have ht : isNineUpgradeAt xs i = true := by
        cases h : isNineUpgradeAt xs i <;> simp_all
      unfold isNineUpgradeAt at ht
      cases hs : firstSeedFrom xs i with
      | none => simp [hs] at ht
      | some s =>
        simp only [hs, Option.any_some] at ht
        have hspec := s1b_splitNine_at_nine_upgrade k xs pSplit pC i s hfresh hs ht
        have hwin := hspec.2.1
        simp [winners, hEmpty] at hwin
    have hsame_ends : splitNineRule.ends k xs pSplit i =
        (carryNineRule CarryNineParams.default).ends k xs pC i := by
      unfold BlockRule.ends
      congr 1; funext j
      rw [(s1a_splitNine_eq_carry_of_fresh_not_upgrade k xs pSplit pC i j hfresh hno).1]
    exact .stop (hsame_ends.trans hEmpty)
  | @step pC i j js hWin hNext ih =>
    by_cases hupg : isNineUpgradeAt xs i = true
    · unfold isNineUpgradeAt at hupg
      cases hs : firstSeedFrom xs i with
      | none => simp [hs] at hupg
      | some s =>
        simp only [hs, Option.any_some] at hupg
        have hspec := s1b_splitNine_at_nine_upgrade k xs pSplit pC i s hfresh hs hupg
        have hwinC := hspec.2.1
        rw [hWin] at hwinC
        have hj9 : j = s + 9 := List.cons.inj hwinC |>.1
        subst hj9
        have hexp : (expandNineSplits xs (i :: (s + 9) :: js)).tail =
            (s + 3) :: (s + 6) :: (s + 9) :: (expandNineSplits xs ((s + 9) :: js)).tail := by
          conv_lhs => unfold expandNineSplits
          simp only [hs, hupg, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.tail_cons]
          rw [← expandNineSplits_cons_head xs (s + 9) js]
        rw [hexp]
        have hw1 := hspec.2.2.2.1
        have hw2 := hspec.2.2.2.2.2.2.1
        have hw3 := hspec.2.2.2.2.2.2.2.2.2.1
        have hfr3 := hspec.2.2.2.2.2.2.2.2.2.2
        exact .step hw1 (.step hw2 (.step hw3 (ih hfr3)))
    · have hno : isNineUpgradeAt xs i = false := Bool.eq_false_iff.mpr hupg
      have hexp : (expandNineSplits xs (i :: j :: js)).tail =
          j :: (expandNineSplits xs (j :: js)).tail := by
        conv_lhs => unfold expandNineSplits
        cases hs : firstSeedFrom xs i with
        | none =>
          simp only [List.tail_cons]
          exact expandNineSplits_cons_head xs j js
        | some s =>
          have hna : nineAt xs s = false := by
            unfold isNineUpgradeAt at hno; simpa [hs] using hno
          simp only [hna, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
          exact expandNineSplits_cons_head xs j js
      rw [hexp]
      have hsame_rk : ∀ t, splitNineRule.rank k xs pSplit i t =
          (carryNineRule CarryNineParams.default).rank k xs pC i t :=
        fun t => (s1a_splitNine_eq_carry_of_fresh_not_upgrade k xs pSplit pC i t hfresh hno).1
      have hsame_ends : splitNineRule.ends k xs pSplit i =
          (carryNineRule CarryNineParams.default).ends k xs pC i := by
        unfold BlockRule.ends
        congr 1; funext t
        rw [hsame_rk t]
      have hsame_pref : ∀ t, splitNineRule.preferred k xs pSplit i t =
          (carryNineRule CarryNineParams.default).preferred k xs pC i t := by
        intro t
        unfold BlockRule.preferred
        rw [hsame_rk t, hsame_ends]
      have hwinS : winners splitNineRule k xs pSplit i = [j] := by
        unfold winners
        rw [hsame_ends]
        have hfilt : ((carryNineRule CarryNineParams.default).ends k xs pC i).filter
            (fun q => splitNineRule.preferred k xs pSplit i q.1) =
            ((carryNineRule CarryNineParams.default).ends k xs pC i).filter
            (fun q => (carryNineRule CarryNineParams.default).preferred k xs pC i q.1) := by
          congr 1; funext q; exact hsame_pref q.1
        rw [hfilt]
        exact hWin
      obtain ⟨sc, hmem⟩ := winner_mem _ k xs hWin
      have hrankC := (mem_ends _ k xs hmem).2.2
      have hclsC : ∃ v, carryClass CarryNineParams.default xs pC i j = some v := by
        change carryScore CarryNineParams.default xs pC i j = some sc at hrankC
        rcases score_info hrankC with ⟨hc, _⟩ | ⟨hc, _⟩
        · exact ⟨0, hc⟩
        · exact ⟨1, hc⟩
      obtain ⟨v, hcv⟩ := hclsC
      have hfrNext : evalSplitNineState xs (i :: pSplit) j = .fresh := by
        rw [evalSplitNineState_cons, hfresh]
        exact stepSplitNineState_fresh_of_carry_nonupgrade hno hcv
      exact .step hwinS (ih hfrNext)

/-- 辅助：`collapseNineSplits` 对现行规则走塔展开结果的精确左逆性。 -/
private theorem collapse_expand_of_carry_walk {k : Nat} {xs : List (Seg P)}
    {pCarry : List Nat} {i : Nat} {tail : List Nat}
    (hw : Walk (carryNineRule CarryNineParams.default) k xs pCarry i tail) :
    collapseNineSplits xs (expandNineSplits xs (i :: tail)) = i :: tail := by
  induction hw with
  | @stop _ a _ =>
    change collapseNineSplits xs [a] = [a]
    rw [collapseNineSplits.eq_def]
  | @step pC i j js hWin hNext ih =>
    by_cases hupg : isNineUpgradeAt xs i = true
    · unfold isNineUpgradeAt at hupg
      cases hs : firstSeedFrom xs i with
      | none => simp [hs] at hupg
      | some s =>
        simp only [hs, Option.any_some] at hupg
        have hspec := s1b_splitNine_at_nine_upgrade k xs [] pC i s rfl hs hupg
        have hwinC := hspec.2.1
        rw [hWin] at hwinC
        have hj9 : j = s + 9 := List.cons.inj hwinC |>.1
        subst hj9
        have hexp : expandNineSplits xs (i :: (s + 9) :: js) =
            i :: (s + 3) :: (s + 6) :: (s + 9) :: (expandNineSplits xs ((s + 9) :: js)).tail := by
          conv_lhs => unfold expandNineSplits
          simp only [hs, hupg, beq_self_eq_true, Bool.and_self, ↓reduceIte]
          rw [← expandNineSplits_cons_head xs (s + 9) js]
        rw [hexp]
        conv_lhs => rw [collapseNineSplits.eq_def]
        simp only [hs, hupg, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        rw [← expandNineSplits_cons_head xs (s + 9) js, ih]
    · have hno : isNineUpgradeAt xs i = false := Bool.eq_false_iff.mpr hupg
      cases hs : firstSeedFrom xs i with
      | none =>
        have hexp : expandNineSplits xs (i :: j :: js) = i :: expandNineSplits xs (j :: js) := by
          conv_lhs => unfold expandNineSplits
          simp [hs]
        rw [hexp, expandNineSplits_cons_head xs j js]
        conv_lhs => rw [collapseNineSplits.eq_def]
        simp only [hs]
        rw [← expandNineSplits_cons_head xs j js, ih]
      | some s =>
        have hna : nineAt xs s = false := by
          unfold isNineUpgradeAt at hno; simpa [hs] using hno
        have hexp : expandNineSplits xs (i :: j :: js) = i :: expandNineSplits xs (j :: js) := by
          conv_lhs => unfold expandNineSplits
          simp [hs, hna]
        rw [hexp, expandNineSplits_cons_head xs j js]
        conv_lhs => rw [collapseNineSplits.eq_def]
        simp only [hs, hna, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [← expandNineSplits_cons_head xs j js, ih]

/-- **S1c（单层规范切点行合并恒等定理）**：对任意段列 `xs` 与层深 `k`，设 `carryRow`、`splitRow`
    分别是现行默认九段与 `splitNineRule` 的局部规范切点行，则：
    1. `splitRow = expandNineSplits xs carryRow`（原型切点恰为把现行每个九段升级块展开为三块）；
    2. `collapseNineSplits xs splitRow = carryRow`（把原型每个三分块组合并回一块即还原为现行切点）。 -/
theorem s1c_local_row_collapse_eq (k : Nat) (xs : List (Seg P)) {carryRow splitRow : List Nat}
    (hc : DeterministicBlocks (carryNineRule CarryNineParams.default) k xs carryRow = true)
    (hs : DeterministicBlocks splitNineRule k xs splitRow = true) :
    splitRow = expandNineSplits xs carryRow ∧
    collapseNineSplits xs splitRow = carryRow := by
  obtain ⟨tc, rfl, wc⟩ := blocks_walk _ k xs hc
  obtain ⟨ts, rfl, ws⟩ := blocks_walk _ k xs hs
  have ws' := splitNine_walk_of_carry_walk (pSplit := []) rfl wc
  have hts : ts = (expandNineSplits xs (0 :: tc)).tail := walk_unique splitNineRule k xs ws ws'
  have hrow : 0 :: ts = expandNineSplits xs (0 :: tc) := by
    rw [hts, ← expandNineSplits_cons_head xs 0 tc]
  exact ⟨hrow, by rw [hrow]; exact collapse_expand_of_carry_walk wc⟩

private theorem ascend_bottom_eq_self (base : AltSeq P) (dir : CoarseDirPolicy)
    {row lc : List Nat} {up : Stage P}
    (hasc : (Stage.bottom base).ascend dir row = some (lc, up)) :
    row = lc := by
  have h2 := (ascend_info (Stage.bottom base) row lc up hasc).2
  have hraw : (Stage.bottom base).raw = List.range (base.items.length + 1) := rfl
  have hlen : lc.length = row.length := by
    simpa using (congrArg List.length h2).symm
  unfold Stage.ascend at hasc
  split at hasc
  · contradiction
  · rename_i hok
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_lt] at hok
    have hall : ∀ x ∈ row, x ∈ (Stage.bottom base).raw := by
      have hall' := List.all_eq_true.mp (Bool.eq_true_of_not_eq_false hok.2)
      intro x hx
      simpa using hall' x hx
    have hlc : lc = row.map (fun j => (Stage.bottom base).raw.idxOf j) := by
      cases hm : ((row.map (fun j => (Stage.bottom base).raw.idxOf j)).zip
          (row.map (fun j => (Stage.bottom base).raw.idxOf j)).tail).mapM
          (fun p => BlockRule.coarsen (Stage.bottom base).items p.1 p.2 dir) with
      | none => simp [hm] at hasc
      | some bs =>
        simp [hm] at hasc
        exact hasc.1.symm
    rw [hlc]
    symm
    conv_rhs => rw [← List.map_id (l := row)]
    apply List.map_congr_left
    intro x hx
    have hxlt : x < base.items.length + 1 := by
      have := hall x hx
      rw [hraw, List.mem_range] at this
      exact this
    rw [hraw]
    have hnd := List.nodup_range (n := base.items.length + 1)
    have hlt_r : x < (List.range (base.items.length + 1)).length := by simp; omega
    have hget : (List.range (base.items.length + 1))[x]'hlt_r = x := List.getElem_range hlt_r
    have hid := hnd.idxOf_getElem x hlt_r
    rwa [hget] at hid

/-- **S1c 规范塔推论（第 0 层双向合并恒等 + 同空定理）**：
    对任意底层 `base : AltSeq P`、`dir : CoarseDirPolicy`，设 `tCarry` 与 `tSplit` 分别为现行默认档
    与 `splitNineRule` 的 `TopZeroDecomp` 规范塔，则：
    1. 二者同时为空塔或同时非空（`tCarry.val.cuts = [] ↔ tSplit.val.cuts = []`）；
    2. 非空时，第 0 层切点行满足 `rowS = expandNineSplits base.items rowC` 且
       `collapseNineSplits base.items rowS = rowC`；
    3. 特别地，当第 0 层无九段升级块（从而 `rowS = rowC`）时，两规则从第 1 层起面对完全相同的上层段列。 -/
theorem s1c_topZero_tower_l0_collapse (dir : CoarseDirPolicy) (base : AltSeq P)
    (tCarry : TopZeroDecomp (carryNineRule CarryNineParams.default) dir base)
    (tSplit : TopZeroDecomp splitNineRule dir base) :
    (tCarry.val.cuts = [] ↔ tSplit.val.cuts = []) ∧
    (∀ rowC restC rowS restS,
      tCarry.val.cuts = rowC :: restC →
      tSplit.val.cuts = rowS :: restS →
      rowS = expandNineSplits base.items rowC ∧
      collapseNineSplits base.items rowS = rowC) := by
  have hrc : IsTopZeroCanonical tCarry.val = true := tCarry.property.2
  have hrs : IsTopZeroCanonical tSplit.val = true := tSplit.property.2
  unfold IsTopZeroCanonical LevelTower.stages? at hrc hrs
  cases heC : realize dir (Stage.bottom base) tCarry.val.cuts with
  | none => simp [heC] at hrc
  | some pC =>
    obtain ⟨lvC, topC⟩ := pC
    cases heS : realize dir (Stage.bottom base) tSplit.val.cuts with
    | none => simp [heS] at hrs
    | some pS =>
      obtain ⟨lvS, topS⟩ := pS
      simp only [heC] at hrc
      simp only [heS] at hrs
      have hrowsC := (Bool.and_eq_true_iff.mp hrc).1
      have htopC := (Bool.and_eq_true_iff.mp hrc).2
      have hrowsS := (Bool.and_eq_true_iff.mp hrs).1
      have htopS := (Bool.and_eq_true_iff.mp hrs).2
      have hsame0 : splitNineRule.ends 0 base.items [] 0 = [] ↔
          (carryNineRule CarryNineParams.default).ends 0 base.items [] 0 = [] := by
        constructor
        · intro hs0
          by_contra hc0
          obtain ⟨tc, wc⟩ := walk_exists (carryNineRule CarryNineParams.default) 0 base.items carry_det [] 0
          cases tc with
          | nil => cases wc with | stop he => exact hc0 he
          | cons j js =>
            have ws := splitNine_walk_of_carry_walk (pSplit := []) rfl wc
            cases htail : (expandNineSplits base.items (0 :: j :: js)).tail with
            | nil =>
              unfold expandNineSplits at htail
              cases hseed : firstSeedFrom base.items 0 with
              | none =>
                simp only [hseed, List.tail_cons] at htail
                rw [expandNineSplits_cons_head] at htail; simp at htail
              | some s =>
                simp only [hseed] at htail
                split at htail
                · simp at htail
                · simp only [List.tail_cons] at htail
                  rw [expandNineSplits_cons_head] at htail; simp at htail
            | cons j' js' =>
              rw [htail] at ws
              cases ws with
              | step hwin _ => simp [winners, hs0] at hwin
        · intro hc0
          have wc : Walk (carryNineRule CarryNineParams.default) 0 base.items [] 0 [] := .stop hc0
          have ws := splitNine_walk_of_carry_walk (pSplit := []) rfl wc
          cases ws with
          | stop hs0 => exact hs0
      constructor
      · constructor
        · intro hnil
          rw [hnil] at heC
          simp [realize] at heC
          obtain ⟨rfl, rfl⟩ := heC
          simp only [List.length_nil, List.isEmpty_iff] at htopC
          have hs0 : splitNineRule.ends 0 base.items [] 0 = [] := hsame0.mpr htopC
          cases hcs : tSplit.val.cuts with
          | nil => rfl
          | cons rowS restS =>
            rw [hcs] at heS
            unfold realize at heS
            cases hasc : (Stage.bottom base).ascend dir rowS with
            | none => simp [hasc] at heS
            | some p1 =>
              obtain ⟨lcS, upS⟩ := p1
              cases hrest : realize dir upS restS with
              | none => simp [hasc, hrest] at heS
              | some p2 =>
                obtain ⟨lv', top'⟩ := p2
                simp [hasc, hrest] at heS
                obtain ⟨rfl, rfl⟩ := heS
                simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true_iff] at hrowsS
                exact False.elim (initial_nonempty splitNineRule 0 hasc hrowsS.1 hs0)
        · intro hnil
          rw [hnil] at heS
          simp [realize] at heS
          obtain ⟨rfl, rfl⟩ := heS
          simp only [List.length_nil, List.isEmpty_iff] at htopS
          have hc0 : (carryNineRule CarryNineParams.default).ends 0 base.items [] 0 = [] := hsame0.mp htopS
          cases hcc : tCarry.val.cuts with
          | nil => rfl
          | cons rowC restC =>
            rw [hcc] at heC
            unfold realize at heC
            cases hasc : (Stage.bottom base).ascend dir rowC with
            | none => simp [hasc] at heC
            | some p1 =>
              obtain ⟨lcC, upC⟩ := p1
              cases hrest : realize dir upC restC with
              | none => simp [hasc, hrest] at heC
              | some p2 =>
                obtain ⟨lv', top'⟩ := p2
                simp [hasc, hrest] at heC
                obtain ⟨rfl, rfl⟩ := heC
                simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true_iff] at hrowsC
                exact False.elim (initial_nonempty _ 0 hasc hrowsC.1 hc0)
      · intro rowC restC rowS restS hcc hcs
        rw [hcc] at heC
        rw [hcs] at heS
        unfold realize at heC heS
        cases hascC : (Stage.bottom base).ascend dir rowC with
        | none => simp [hascC] at heC
        | some pC1 =>
          obtain ⟨lcC, upC⟩ := pC1
          cases hrestC : realize dir upC restC with
          | none => simp [hascC, hrestC] at heC
          | some pC2 =>
            obtain ⟨lvC', topC'⟩ := pC2
            simp [hascC, hrestC] at heC
            obtain ⟨rfl, rfl⟩ := heC
            cases hascS : (Stage.bottom base).ascend dir rowS with
            | none => simp [hascS] at heS
            | some pS1 =>
              obtain ⟨lcS, upS⟩ := pS1
              cases hrestS : realize dir upS restS with
              | none => simp [hascS, hrestS] at heS
              | some pS2 =>
                obtain ⟨lvS', topS'⟩ := pS2
                simp [hascS, hrestS] at heS
                obtain ⟨rfl, rfl⟩ := heS
                simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true_iff] at hrowsC hrowsS
                have hrc_eq := ascend_bottom_eq_self base dir hascC
                have hrs_eq := ascend_bottom_eq_self base dir hascS
                rw [hrc_eq, hrs_eq]
                exact s1c_local_row_collapse_eq 0 base.items hrowsC.1 hrowsS.1

end S1

/-! ## S2（性质：唯一占优、`MinThree`、`TopZeroUnique`、`contracts`、`seeded` 反例、`stable`、第九段三块同时确认） -/

section S2

universe v
variable {P : Type v} [LinearOrder P]

private theorem splitNineClass_zero_unique {xs : List (Seg P)} {past : List Nat} {i j l : Nat}
    (a : splitNineClass xs past i j = some 0) (b : splitNineClass xs past i l = some 0) : j = l := by
  have hfresh : evalSplitNineState xs past i = .fresh := by
    unfold splitNineClass at a
    split at a; · contradiction
    cases hst : evalSplitNineState xs past i <;> simp [hst] at a
    rfl
  have hno : isNineUpgradeAt xs i = false := by
    by_contra hne
    have ht : isNineUpgradeAt xs i = true := by
      cases h : isNineUpgradeAt xs i <;> simp_all
    unfold isNineUpgradeAt at ht
    cases hs : firstSeedFrom xs i with
    | none => simp [hs] at ht
    | some s =>
      simp only [hs, Option.any_some] at ht
      unfold splitNineClass at a
      split at a; · contradiction
      simp only [hfresh, hs] at a
      split at a; · contradiction
      split at a <;> contradiction
  rw [splitNineClass_eq_carryClass_of_fresh_not_upgrade xs past past i j hfresh hno] at a
  rw [splitNineClass_eq_carryClass_of_fresh_not_upgrade xs past past i l hfresh hno] at b
  exact zero_unique a b

private theorem splitNineClass_upgraded_score {xs : List (Seg P)} {past : List Nat} {i j : Nat}
    (h : splitNineClass xs past i j = some 1) :
    ∃ t, t ≤ j ∧ splitNineClass xs past i t = some 1 ∧ splitNineScore xs past i t = some 2 := by
  classical
  let S := fun t => splitNineClass xs past i t = some 1
  have ex : ∃ t, S t := ⟨j, h⟩
  let t := Nat.find ex
  have ht : splitNineClass xs past i t = some 1 := Nat.find_spec ex
  have no : ∀ l < t, ¬ S l := fun l hl => Nat.find_min ex hl
  refine ⟨t, Nat.find_min' ex h, ht, ?_⟩
  simp only [splitNineScore, ht]
  have fail : ((List.range t).any fun l => splitNineClass xs past i l == some 1) = false := by
    simpa [S] using no
  rw [fail]
  rfl

/-- S2(1)：单变量原型满足规则级唯一占优（`DeterministicRule splitNineRule`）。 -/
theorem splitNine_det : DeterministicRule splitNineRule.{v} := by
  intro A inst k xs p i
  apply det_at
  intro j l h g
  obtain ⟨a, ha, ij, bj, maxj⟩ := pref_info _ h
  obtain ⟨b, hb, il, bl, maxl⟩ := pref_info _ g
  have mj := ranked_mem splitNineRule ij bj ha
  have ml := ranked_mem splitNineRule il bl hb
  have same : a = b := Nat.le_antisymm (maxl _ mj) (maxj _ ml)
  subst b
  change splitNineScore xs p i j = some a at ha
  change splitNineScore xs p i l = some a at hb
  rcases splitNineScore_info ha with ⟨cj, rfl⟩ | ⟨cj, aa⟩
  · rcases splitNineScore_info hb with ⟨cl, _⟩ | ⟨_, _⟩
    · exact splitNineClass_zero_unique cj cl
    · omega
  · rcases splitNineScore_info hb with ⟨_, _⟩ | ⟨cl, bb⟩
    · omega
    · rcases aa with rfl | ⟨rfl, nj⟩
      · obtain ⟨t, _, ct, st⟩ := splitNineClass_upgraded_score cj
        have ⟨it, bt⟩ := splitNineClass_bounds ct
        have h2 : (t, 2) ∈ splitNineRule.ends k xs p i := ranked_mem splitNineRule it bt st
        exact False.elim (by have := maxj _ h2; omega)
      · rcases bb with bad | ⟨_, nl⟩
        · omega
        · by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hj | hl
          · exact nl _ hj cj
          · exact nj _ hl cl

/-- S2(2)：单变量原型满足合法块至少三段（`MinThree splitNineRule`）。 -/
theorem splitNine_minThree : MinThree splitNineRule.{v} := by
  intro A inst k xs past i j sc h
  change splitNineScore xs past i j = some sc at h
  have hcls : ∃ v, splitNineClass xs past i j = some v := by
    rcases splitNineScore_info h with ⟨hc, _⟩ | ⟨hc, _⟩
    · exact ⟨0, hc⟩
    · exact ⟨1, hc⟩
  obtain ⟨v, hc⟩ := hcls
  have hval := evalSplitNineState_valid xs past i
  unfold splitNineClass at hc
  split at hc; · contradiction
  cases hst : evalSplitNineState xs past i with
  | invalid => simp [hst] at hc
  | mid e2 e3 =>
    rw [hst] at hval; simp only [hst] at hc
    split at hc
    · rename_i heq; have hje : j = e2 := beq_iff_eq.mp heq; subst hje; exact hval.1
    · contradiction
  | last e3 =>
    rw [hst] at hval; simp only [hst] at hc
    split at hc
    · rename_i heq; have hje : j = e3 := beq_iff_eq.mp heq; subst hje; exact hval.1
    · contradiction
  | fresh =>
    simp only [hst] at hc
    cases hs : firstSeedFrom xs i with
    | none => simp [hs] at hc
    | some s =>
      simp only [hs] at hc
      split at hc; · contradiction
      rename_i hge
      have his : i ≤ s := firstSeed_ge_local hs
      omega

/-- S2(3)：由 `splitNine_det` 与 `splitNine_minThree`，`TopZeroUnique` 直接成立。 -/
theorem splitNine_topZeroUnique (dir : CoarseDirPolicy) (base : AltSeq P) :
    TopZeroUnique splitNineRule.{v} dir base :=
  PreTower.TopZero.z3 splitNine_det (splitNine_minThree (A := P))

/-- S2(4a)：五项接口律之 `contracts`（合法边界 `i < j ≤ xs.length`）。 -/
theorem splitNine_contracts (k : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!(splitNineRule.rank k xs past i j).isSome || decide (i < j ∧ j ≤ xs.length)) = true := by
  cases hr : splitNineRule.rank k xs past i j with
  | none => rfl
  | some sc =>
    change splitNineScore xs past i j = some sc at hr
    have hb : i < j ∧ j ≤ xs.length := by
      rcases splitNineScore_info hr with ⟨hc, _⟩ | ⟨hc, _⟩
      · exact splitNineClass_bounds hc
      · exact splitNineClass_bounds hc
    simp [hb]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- S2(4b) 反例证伪：`seeded`（合法块必含成核三段）对 `splitNineRule` **不成立**！
    见证即 `k3dWitness = [0,2,0,2,0,3,2,3,0,1]`，不仅作为孤立上下文违反 `seeded`，
    且其三元组 `(past = [3, 0], i = 6, j = 9)` 正是真实规范塔 `[[0, 3, 6, 9]]` 的第三块。 -/
theorem splitNine_seeded_false_witness :
    evalTower splitNineRule k3dWitness.val = ([[0, 3, 6, 9]], [[(0, 2), (0, 3), (0, 3)]], false) ∧
    splitNineRule.rank 0 k3dWitness.val.items [3, 0] 6 9 = some 2 ∧
    splitNineRule.confirmed 0 k3dWitness.val.items [3, 0] 6 9 = true ∧
    Center.CanSeedCenter k3dWitness.val.items 6 = false ∧
    checkStageInterfaceLaws splitNineRule 0 k3dWitness.val.items k3dWitness.val.items
      ⟨id, fun _ _ => Iff.rfl⟩ [3, 0] 6 9 = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- S2(4b) 推论：`InterfaceLaws splitNineRule` 恒为假（唯一缺口是 `seeded` 项）。 -/
theorem splitNine_not_interfaceLaws : ¬ InterfaceLaws splitNineRule.{0} := by
  intro h
  have h1 := h 0 k3dWitness.val.items k3dWitness.val.items ⟨id, fun _ _ => Iff.rfl⟩ [3, 0] 6 9
  rw [splitNine_seeded_false_witness.2.2.2.2] at h1
  contradiction

/-- S2(4b) 补充说明：在 `Zigzag` 上，九段三分的前两块必含成核（首块含 `s`，中块由 K3c 含 `s+3`），
    唯独第三块 `[s+6, s+9)` 可不成核。 -/
theorem splitNine_zigzag_first_two_blocks_seeded (z : Zigzag P) {i s : Nat}
    (hs : firstSeedFrom z.val.items i = some s)
    (hna : nineAt z.val.items s = true) :
    hasSeedIn z.val.items i (s + 3) = true ∧
    hasSeedIn z.val.items (s + 3) (s + 6) = true := by
  have hw9 : (Center.window? z.val.items s (s + 9)).isSome = true := nineAt_imp_window9 hna
  have his : i ≤ s := firstSeed_ge_local hs
  have hs0 : Center.CanSeedCenter z.val.items s = true := canSeedCenter_of_window? hw9
  have hs3 : Center.CanSeedCenter z.val.items (s + 3) = true := k3c_zigzag_mid_canSeedCenter_of_window9 z hw9
  exact ⟨(hasSeedIn_eq_true_iff _ _ _).mpr ⟨s, his, le_refl _, hs0⟩,
         (hasSeedIn_eq_true_iff _ _ _).mpr ⟨s + 3, le_refl _, by omega, hs3⟩⟩

/-- S2(4e)：五项接口律之 `stable`（已确认块延拓稳定）对 `splitNineRule` 无条件成立
    （同时涵盖得分 2 升级块与普通九段封顶确认块两条通道）。 -/
theorem splitNine_stable (k : Nat) (xs ys : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!splitNineRule.confirmed k xs past i j || !(xs.isPrefixOf ys) ||
      ((splitNineRule.rank k xs past i j).isSome &&
        splitNineRule.preferred k xs past i j &&
        decide (splitNineRule.rank k ys past i j = splitNineRule.rank k xs past i j) &&
        splitNineRule.preferred k ys past i j &&
        splitNineRule.confirmed k ys past i j)) = true := by
  cases hconf : splitNineRule.confirmed k xs past i j with
  | false => simp
  | true =>
    cases hpref : xs.isPrefixOf ys with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_or]
      have hlen := length_le_of_prefix hpref
      change splitNineConfirmed xs past i j = true at hconf
      unfold splitNineConfirmed at hconf
      rcases Bool.or_eq_true_iff.mp hconf with hsc2_b | hcap_b
      · -- 分支 1：splitNineScore xs past i j = some 2
        have hsc2 : splitNineScore xs past i j = some 2 := beq_iff_eq.mp hsc2_b
        have hcls1 : splitNineClass xs past i j = some 1 ∧
            ∀ t < j, splitNineClass xs past i t ≠ some 1 := by
          rcases splitNineScore_info hsc2 with ⟨_, h0⟩ | ⟨hc, h1 | ⟨_, hmin⟩⟩
          · omega
          · omega
          · exact ⟨hc, hmin⟩
        obtain ⟨hcls_j, hmin_j⟩ := hcls1
        have ⟨hij, hjlen⟩ := splitNineClass_bounds hcls_j
        have mk_pref : ∀ (zs : List (Seg P)),
            splitNineScore zs past i j = some 2 → j ≤ zs.length →
            splitNineRule.preferred k zs past i j = true := by
          intro zs hzs hjz
          unfold BlockRule.preferred
          dsimp only [splitNineRule]
          rw [hzs]
          simp only [hij, hjz, and_self, decide_true, Bool.true_and]
          apply List.all_eq_true.mpr
          intro p hp
          obtain ⟨_, _, hrp⟩ := mem_ends splitNineRule k zs hp
          exact decide_eq_true (splitNineScore_le_two hrp)
        have hst_ne : evalSplitNineState xs past i ≠ .invalid := by
          intro hbad
          unfold splitNineClass at hcls_j
          split at hcls_j; · contradiction
          simp [hbad] at hcls_j
        have hst_eq := evalSplitNineState_of_prefix hpref past i hst_ne
        have hcls_eq : ∀ t ≤ j, splitNineClass ys past i t = splitNineClass xs past i t := by
          intro t ht
          unfold splitNineClass
          have hguard_xs : (decide (t > xs.length) || decide (t ≤ i)) = decide (t ≤ i) := by
            simp [show ¬ (t > xs.length) by omega]
          have hguard_ys : (decide (t > ys.length) || decide (t ≤ i)) = decide (t ≤ i) := by
            simp [show ¬ (t > ys.length) by omega]
          rw [hguard_xs, hguard_ys]
          split
          · rfl
          · rw [hst_eq]
            cases hst : evalSplitNineState xs past i with
            | invalid => rfl
            | mid e2 e3 => rfl
            | last e3 => rfl
            | fresh =>
              have hs_exists : ∃ s, firstSeedFrom xs i = some s := by
                unfold splitNineClass at hcls_j
                split at hcls_j; · contradiction
                simp only [hst] at hcls_j
                cases hs : firstSeedFrom xs i with
                | none => simp [hs] at hcls_j
                | some s => exact ⟨s, rfl⟩
              obtain ⟨s, hs⟩ := hs_exists
              have hs_ys := firstSeedFrom_of_prefix hpref hs
              rw [hs, hs_ys]
              dsimp only
              split
              · rfl
              · by_cases hna : nineAt xs s = true
                · obtain ⟨_, hlen9, _, _⟩ := (window?_some_iff_bounds xs s (s + 9)).mp (nineAt_imp_window9 hna)
                  have hna_ys : nineAt ys s = true := by rwa [nineAt_of_prefix hpref hlen9]
                  simp [hna, hna_ys]
                · have hnaf : nineAt xs s = false := Bool.eq_false_iff.mpr hna
                  -- nineAt xs s = false 且 hcls_j = some 1 ⇒ 必来自途径二且 window? xs s (s+9) = none
                  have hep_and_no9 : (earlyTimingPullback xs s j && blockExtWithin 9 (xs.extract i j)) = true ∧
                      (Center.window? xs s (s + 9)).isSome = false := by
                    unfold splitNineClass at hcls_j
                    split at hcls_j; · contradiction
                    simp only [hst, hs] at hcls_j
                    split at hcls_j; · contradiction
                    split at hcls_j
                    · split at hcls_j <;> contradiction
                    · split at hcls_j
                      · rename_i hno9 hep
                        have hno9' : (Center.window? xs s (s + 9)).isSome = false := by
                          by_contra hne9
                          have hw9t : (Center.window? xs s (s + 9)).isSome = true := by
                            cases h : (Center.window? xs s (s + 9)).isSome <;> simp_all
                          by_cases hge9 : s + 9 ≤ j
                          · exact hno9 (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hge9, hw9t⟩)
                          · have hnoep := window9_imp_no_earlyPullback hw9t (j := j) (by omega)
                            have := (Bool.and_eq_true_iff.mp hep).1
                            rw [hnoep] at this; contradiction
                        exact ⟨hep, hno9'⟩
                      · split at hcls_j
                        · contradiction
                        · cases hw' : Center.window? xs s j <;> cases hx' : xs[j]? <;>
                            simp [hw', hx'] at hcls_j
                  have hep_j : earlyTimingPullback xs s j = true :=
                    (Bool.and_eq_true_iff.mp hep_and_no9.1).1
                  have hbrk_lt : s + extRun xs s < j := earlyTimingPullback_breaks_core_lt hjlen hep_j
                  have hbrk : s + extRun xs s < xs.length := by omega
                  have hws : (Center.window? xs s (s + 3)).isSome = true := firstSeedFrom_window hs
                  have hext_eq := extRun_of_prefix hpref hws hbrk
                  have hno9_ys : (Center.window? ys s (s + 9)).isSome = false := by
                    by_contra hne9
                    have hw9t : (Center.window? ys s (s + 9)).isSome = true := by
                      cases h : (Center.window? ys s (s + 9)).isSome <;> simp_all
                    have hge9 := le_extRun_of_window? hw9t
                    have hs9le : s + 9 ≤ xs.length := by omega
                    rw [window?_of_prefix hpref hs9le] at hw9t
                    rw [hep_and_no9.2] at hw9t; contradiction
                  have hna_ys : nineAt ys s = false := by
                    unfold nineAt; simp [hno9_ys]
                  simp only [hnaf, hna_ys, hep_and_no9.2, hno9_ys, Bool.and_false,
                    Bool.false_eq_true, ↓reduceIte]
                  rw [earlyTimingPullback_of_prefix hpref (by omega),
                      extract_of_prefix hpref (by omega)]
                  by_cases hcond : (earlyTimingPullback xs s t && blockExtWithin 9 (xs.extract i t)) = true
                  · simp [hcond]
                  · simp only [hcond]
                    by_cases hcap_t : s + 9 ≤ t
                    · simp [hcap_t]
                    · simp only [hcap_t, ↓reduceIte]
                      rw [window?_of_prefix hpref (by omega)]
                      by_cases ht_lt : t < xs.length
                      · rw [getElem?_of_prefix hpref ht_lt]
                      · have htj : t = j := by omega
                        subst htj
                        exact (hcond hep_and_no9.1).elim
        have hsc_ys : splitNineScore ys past i j = some 2 := by
          unfold splitNineScore
          rw [hcls_eq j (le_refl j), hcls_j]
          have hno : ((List.range j).any fun t => splitNineClass ys past i t == some 1) = false := by
            rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
            rintro ⟨t, ht, h1⟩
            have htl : t < j := List.mem_range.mp ht
            rw [hcls_eq t (Nat.le_of_lt htl)] at h1
            exact hmin_j t htl (beq_iff_eq.mp h1)
          rw [hno]; rfl
        have hpref_xs := mk_pref xs hsc2 hjlen
        have hpref_ys := mk_pref ys hsc_ys (by omega)
        change ((splitNineScore xs past i j).isSome && splitNineRule.preferred k xs past i j &&
          decide (splitNineScore ys past i j = splitNineScore xs past i j) &&
          splitNineRule.preferred k ys past i j &&
          splitNineConfirmed ys past i j) = true
        have hcf_ys : splitNineConfirmed ys past i j = true := by
          unfold splitNineConfirmed; simp [hsc_ys]
        simp [hsc2, hsc_ys, hpref_xs, hpref_ys, hcf_ys]
      · -- 分支 2：普通九段封顶确认（.fresh ∧ atCarryCap ∧ ∀ t < j, class ≠ some 1）
        obtain ⟨hfa, hno1_b⟩ := Bool.and_eq_true_iff.mp hcap_b
        obtain ⟨hfresh_b, hat_b⟩ := Bool.and_eq_true_iff.mp hfa
        have hfresh : evalSplitNineState xs past i = .fresh := beq_iff_eq.mp hfresh_b
        have hno1 : ∀ t < j, splitNineClass xs past i t ≠ some 1 := by
          intro t ht h1
          have hany : ((List.range j).any fun q => splitNineClass xs past i q == some 1) = true :=
            List.any_eq_true.mpr ⟨t, List.mem_range.mpr ht, by simp [h1]⟩
          simp [hany] at hno1_b
        rw [atCarryCap_default] at hat_b
        cases hs : firstSeedFrom xs i with
        | none => simp [hs] at hat_b
        | some s =>
          simp only [hs, Option.any_some, Bool.and_eq_true, beq_iff_eq] at hat_b
          obtain ⟨rfl, hw9⟩ := hat_b
          obtain ⟨_, hlen9, _, _⟩ := (window?_some_iff_bounds xs s (s + 9)).mp hw9
          have his : i ≤ s := firstSeed_ge_local hs
          have hna_f : nineAt xs s = false := by
            by_contra hne
            have hnat : nineAt xs s = true := by
              cases h : nineAt xs s <;> simp_all
            have hspec := s1b_splitNine_at_nine_upgrade k xs past past i s hfresh hs hnat
            have hrk3 := (hspec.2.2.1 (s + 3)).1
            simp only [beq_self_eq_true, ↓reduceIte] at hrk3
            change splitNineScore xs past i (s + 3) = some 2 at hrk3
            rcases splitNineScore_info hrk3 with ⟨_, h0⟩ | ⟨hc1, _⟩
            · omega
            · exact hno1 (s + 3) (by omega) hc1
          have hno_upg_xs : isNineUpgradeAt xs i = false := by
            unfold isNineUpgradeAt; simp [hs, hna_f]
          have hfresh_ys : evalSplitNineState ys past i = .fresh := by
            have := evalSplitNineState_of_prefix hpref past i (by rw [hfresh]; decide)
            rwa [hfresh] at this
          have hs_ys : firstSeedFrom ys i = some s := firstSeedFrom_of_prefix hpref hs
          have hw9_ys : (Center.window? ys s (s + 9)).isSome = true := by
            rwa [window?_of_prefix hpref hlen9]
          have hna_ys : nineAt ys s = false := by
            rwa [nineAt_of_prefix hpref hlen9]
          have hno_upg_ys : isNineUpgradeAt ys i = false := by
            unfold isNineUpgradeAt; simp [hs_ys, hna_ys]
          -- Both xs and ys have exact unique class 0 at s+9
          have hcls_xs : ∀ t, splitNineClass xs past i t = if t == s + 9 then some 0 else none := by
            intro t
            rw [splitNineClass_eq_carryClass_of_fresh_not_upgrade xs past past i t hfresh hno_upg_xs,
                carryClass_of_window9 hs hw9, hna_f]
            simp
          have hcls_ys : ∀ t, splitNineClass ys past i t = if t == s + 9 then some 0 else none := by
            intro t
            rw [splitNineClass_eq_carryClass_of_fresh_not_upgrade ys past past i t hfresh_ys hno_upg_ys,
                carryClass_of_window9 hs_ys hw9_ys, hna_ys]
            simp
          have hsc_xs : ∀ t, splitNineScore xs past i t = if t == s + 9 then some 0 else none := by
            intro t; unfold splitNineScore; rw [hcls_xs t]; by_cases ht : t = s + 9 <;> simp [ht]
          have hsc_ys : ∀ t, splitNineScore ys past i t = if t == s + 9 then some 0 else none := by
            intro t; unfold splitNineScore; rw [hcls_ys t]; by_cases ht : t = s + 9 <;> simp [ht]
          have hpref_xs : splitNineRule.preferred k xs past i (s + 9) = true := by
            unfold BlockRule.preferred
            dsimp only [splitNineRule]
            rw [hsc_xs (s + 9)]
            simp only [beq_self_eq_true, ↓reduceIte, show i < s + 9 by omega, hlen9, and_self,
              decide_true, Bool.true_and]
            apply List.all_eq_true.mpr
            intro p hp
            obtain ⟨_, _, hrp⟩ := mem_ends splitNineRule k xs hp
            change splitNineScore xs past i p.1 = some p.2 at hrp
            rw [hsc_xs p.1] at hrp
            by_cases hpe : p.1 = s + 9
            · simp [hpe] at hrp; rw [← hrp]; decide
            · simp [hpe] at hrp
          have hpref_ys : splitNineRule.preferred k ys past i (s + 9) = true := by
            unfold BlockRule.preferred
            dsimp only [splitNineRule]
            rw [hsc_ys (s + 9)]
            simp only [beq_self_eq_true, ↓reduceIte, show i < s + 9 by omega,
              show s + 9 ≤ ys.length by omega, and_self, decide_true, Bool.true_and]
            apply List.all_eq_true.mpr
            intro p hp
            obtain ⟨_, _, hrp⟩ := mem_ends splitNineRule k ys hp
            change splitNineScore ys past i p.1 = some p.2 at hrp
            rw [hsc_ys p.1] at hrp
            by_cases hpe : p.1 = s + 9
            · simp [hpe] at hrp; rw [← hrp]; decide
            · simp [hpe] at hrp
          have hcf_ys : splitNineConfirmed ys past i (s + 9) = true := by
            unfold splitNineConfirmed
            apply Bool.or_eq_true_iff.mpr; right
            have hat_ys : atCarryCap CarryNineParams.default ys i (s + 9) = true := by
              rw [atCarryCap_default, hs_ys]
              simp [hw9_ys]
            have hno1_ys : ((List.range (s + 9)).any fun t => splitNineClass ys past i t == some 1) = false := by
              rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
              rintro ⟨t, ht, h1⟩
              rw [hcls_ys t] at h1
              by_cases hte : t = s + 9 <;> simp [hte] at h1
            simp [hfresh_ys, hat_ys, hno1_ys]
          change ((splitNineScore xs past i (s + 9)).isSome && splitNineRule.preferred k xs past i (s + 9) &&
            decide (splitNineScore ys past i (s + 9) = splitNineScore xs past i (s + 9)) &&
            splitNineRule.preferred k ys past i (s + 9) &&
            splitNineConfirmed ys past i (s + 9)) = true
          simp [hsc_xs (s + 9), hsc_ys (s + 9), hpref_xs, hpref_ys, hcf_ys]

/-- S2 特别核验（全称定理）：对任意段列 `xs`（不需 `Zigzag`，也不需位置 `s + 6` 成核，且允许前导段 `i ≤ s`），
    若 `firstSeedFrom xs i = some s` 且 `nineAt xs s = true`：
    1. 在第 `s + 9` 段到来之前（任意 `t < s + 9`），三块 `([], i)`、`([i], s+3)`、`([s+3, i], s+6)`
       对一切候选尾 `j` 皆未确认；
    2. 一旦第 `s + 9` 段到来（对任意 `s + 9 ≤ t ≤ xs.length`），三块 `[i, s+3)`、`[s+3, s+6)`、`[s+6, s+9)`
       同时确认且各自以唯一占优分 `some 2` 胜出。 -/
theorem splitNine_confirm_simultaneous_at_nine (xs : List (Seg P)) (k i s : Nat)
    (hs : firstSeedFrom xs i = some s)
    (hna : nineAt xs s = true) :
    (∀ t < s + 9, ∀ j,
      splitNineRule.confirmed k (xs.take t) [] i j = false ∧
      splitNineRule.confirmed k (xs.take t) [i] (s + 3) j = false ∧
      splitNineRule.confirmed k (xs.take t) [s + 3, i] (s + 6) j = false) ∧
    (∀ t, s + 9 ≤ t → t ≤ xs.length →
      splitNineRule.confirmed k (xs.take t) [] i (s + 3) = true ∧
      splitNineRule.confirmed k (xs.take t) [i] (s + 3) (s + 6) = true ∧
      splitNineRule.confirmed k (xs.take t) [s + 3, i] (s + 6) (s + 9) = true) := by
  have hw9 : (Center.window? xs s (s + 9)).isSome = true := nineAt_imp_window9 hna
  obtain ⟨_, hlen9, _, _⟩ := (window?_some_iff_bounds xs s (s + 9)).mp hw9
  have his : i ≤ s := firstSeed_ge_local hs
  have hpre : ∀ t ≤ xs.length, (xs.take t).isPrefixOf xs = true :=
    fun t _ => List.isPrefixOf_iff_prefix.mpr (List.take_prefix t xs)
  have hseed_take : ∀ t, s + 3 ≤ t → t ≤ xs.length → firstSeedFrom (xs.take t) i = some s := by
    intro t ht htle
    have hlen_t : (xs.take t).length = t := List.length_take_of_le htle
    unfold firstSeedFrom at hs ⊢
    rw [find?_map_range_eq_some_iff] at hs ⊢
    obtain ⟨_, _, hws, hmin⟩ := hs
    refine ⟨his, by omega, ?_, ?_⟩
    · rwa [← window?_of_prefix (hpre t htle) (by omega)]
    · intro m hm1 hm2
      rw [← window?_of_prefix (hpre t htle) (by omega)]
      exact hmin m hm1 hm2
  have hseed_none_lt : ∀ t < s + 3, firstSeedFrom (xs.take t) i = none := by
    intro t ht
    have hlen_t : (xs.take t).length = t := List.length_take_of_le (by omega)
    unfold firstSeedFrom at hs ⊢
    rw [find?_map_range_eq_some_iff] at hs
    obtain ⟨_, _, _, hmin⟩ := hs
    apply List.find?_eq_none.mpr
    intro m hm
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
    rw [List.mem_range, hlen_t] at hd
    by_cases hm3 : i + d + 3 ≤ t
    · have hlt_s : i + d < s := by omega
      have hf := hmin (i + d) (by omega) hlt_s
      rw [window?_of_prefix (hpre t (by omega)) (by omega)] at hf
      simp [hf]
    · have hnone : (Center.window? (xs.take t) (i + d) (i + d + 3)).isSome = false := by
        unfold Center.window?
        simp [hlen_t, show i + d + 3 > t by omega]
      simp [hnone]
  constructor
  · intro t ht j
    have hlen_t : (xs.take t).length = t := List.length_take_of_le (by omega)
    set pref := xs.take t
    have hlen_p : pref.length = t := hlen_t
    have hno9 : (Center.window? pref s (s + 9)).isSome = false := by
      unfold Center.window?; simp [hlen_p, show s + 9 > t by omega]
    have hna_f : nineAt pref s = false := by unfold nineAt; simp [hno9]
    have hfull_ext : s + 3 ≤ t → s + extRun pref s = t := by
      intro ht3
      have hwt : (Center.window? pref s (s + (t - s))).isSome = true := by
        have hwt_xs := window?_prefix t hw9 ht3 (by omega)
        have hidx : s + (t - s) = t := by omega
        rw [hidx, ← window?_of_prefix (hpre t (by omega)) (by rw [hlen_t])]
        exact hwt_xs
      have hge := le_extRun_of_window? hwt
      have hle : extRun pref s ≤ pref.length - s := by
        have htw_le : ∀ {α : Type _} (p : α → Bool) (l : List α), (l.takeWhile p).length ≤ l.length := by
          intro α p l
          induction l with
          | nil => simp
          | cons a tl ih =>
            simp only [List.takeWhile_cons, List.length_cons]
            split <;> simp; omega
        unfold extRun
        cases hdrop : pref.drop s with
        | nil => simp
        | cons a r1 =>
          cases r1 with
          | nil => simp
          | cons b r2 =>
            cases r2 with
            | nil => simp
            | cons c tail =>
              dsimp only
              split
              · rename_i hsd
                have htw := htw_le (fun seg => decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hsd⟩ seg.range)) tail
                have hl := congrArg List.length hdrop; simp at hl; omega
              · simp
      omega
    -- 1. First block not confirmed
    have h1 : splitNineConfirmed pref [] i j = false := by
      have hcls_none : ∀ q, splitNineClass pref [] i q = none := by
        intro q
        unfold splitNineClass
        by_cases hg : (decide (q > pref.length) || decide (q ≤ i)) = true
        · simp [hg]
        · have hgf : (decide (q > pref.length) || decide (q ≤ i)) = false := Bool.eq_false_iff.mpr hg
          have hqle : q ≤ t := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hgf; omega
          have hev : evalSplitNineState pref [] i = .fresh := rfl
          simp only [hgf, Bool.false_eq_true, ↓reduceIte, hev]
          by_cases ht3 : s + 3 ≤ t
          · have hsp := hseed_take t ht3 (by omega)
            rw [hsp]; dsimp only
            by_cases hlt3 : q < s + 3
            · simp [hlt3]
            · simp only [hlt3, hna_f, hno9, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              have hnoep : earlyTimingPullback pref s q = false := by
                by_contra hne
                have hep : earlyTimingPullback pref s q = true := by
                  cases h : earlyTimingPullback pref s q <;> simp_all
                have hbrk := earlyTimingPullback_breaks_core_lt (by omega) hep
                have := hfull_ext ht3
                omega
              have hlt9 : ¬ (s + 9 ≤ q) := by omega
              simp only [hnoep, Bool.false_and, hlt9, Bool.false_eq_true, ↓reduceIte]
              cases hwq : Center.window? pref s q with
              | none => rfl
              | some z =>
                cases hxq : pref[q]? with
                | none => rfl
                | some leave =>
                  have hqlt_t : q < t := by
                    by_contra hge
                    rw [List.getElem?_eq_none (by omega)] at hxq; contradiction
                  have hwt_xs := window?_prefix t hw9 ht3 (by omega)
                  have hwt_p : (Center.window? pref s t).isSome = true := by
                    rwa [← window?_of_prefix (hpre t (by omega)) (by rw [hlen_t])]
                  obtain ⟨zt, hzt⟩ := Option.isSome_iff_exists.mp hwt_p
                  have hext := before_longer hwq hzt hqlt_t hxq
                  simp [hext]
          · rw [hseed_none_lt t (by omega)]
      have hsc_none : splitNineScore pref [] i j = none := by
        unfold splitNineScore; rw [hcls_none j]
      have hat_f : atCarryCap CarryNineParams.default pref i j = false := by
        rw [atCarryCap_default]
        by_cases ht3 : s + 3 ≤ t
        · rw [hseed_take t ht3 (by omega)]
          simp only [Option.any_some]
          by_cases hj9 : j = s + 9
          · subst hj9; simp [hno9]
          · simp [hj9]
        · rw [hseed_none_lt t (by omega)]; rfl
      unfold splitNineConfirmed
      simp [hsc_none, hat_f]
    -- 2 & 3. stepSplitNineState pref .fresh i (s+3) = .invalid
    have hstep_inv : stepSplitNineState pref .fresh i (s + 3) = .invalid := by
      unfold stepSplitNineState
      by_cases ht3 : s + 3 ≤ t
      · have hg : (!(decide (i < s + 3) && decide (s + 3 ≤ pref.length))) = false := by
          rw [decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
        simp only [hg, Bool.false_eq_true, ↓reduceIte]
        rw [hseed_take t ht3 (by omega)]
        simp only [hno9, Bool.false_eq_true, ↓reduceIte]
        have := hfull_ext ht3
        simp [show ¬ (s + extRun pref s < pref.length) by omega]
      · have hg2 : decide (s + 3 ≤ pref.length) = false := decide_eq_false (by rw [hlen_p]; omega)
        have hg : (!(decide (i < s + 3) && decide (s + 3 ≤ pref.length))) = true := by
          rw [hg2]; simp
        simp [hg]
    have h2 : splitNineConfirmed pref [i] (s + 3) j = false := by
      have hev : evalSplitNineState pref [i] (s + 3) = .invalid := hstep_inv
      have hcls_none : splitNineClass pref [i] (s + 3) j = none := by
        unfold splitNineClass
        by_cases hg : (decide (j > pref.length) || decide (j ≤ s + 3)) = true
        · simp [hg]
        · have hgf : (decide (j > pref.length) || decide (j ≤ s + 3)) = false := Bool.eq_false_iff.mpr hg
          simp [hgf, hev]
      unfold splitNineConfirmed splitNineScore
      simp [hcls_none, hev]
    have h3 : splitNineConfirmed pref [s + 3, i] (s + 6) j = false := by
      have hev : evalSplitNineState pref [s + 3, i] (s + 6) = .invalid := by
        rw [evalSplitNineState_cons]
        have hprev : evalSplitNineState pref [i] (s + 3) = .invalid := hstep_inv
        rw [hprev]
        unfold stepSplitNineState; split <;> rfl
      have hcls_none : splitNineClass pref [s + 3, i] (s + 6) j = none := by
        unfold splitNineClass
        by_cases hg : (decide (j > pref.length) || decide (j ≤ s + 6)) = true
        · simp [hg]
        · have hgf : (decide (j > pref.length) || decide (j ≤ s + 6)) = false := Bool.eq_false_iff.mpr hg
          simp [hgf, hev]
      unfold splitNineConfirmed splitNineScore
      simp [hcls_none, hev]
    exact ⟨h1, h2, h3⟩
  · intro t ht htle
    have hlen_t : (xs.take t).length = t := List.length_take_of_le htle
    set pref := xs.take t
    have hsp : firstSeedFrom pref i = some s := hseed_take t (by omega) htle
    have hna_p : nineAt pref s = true := by
      rwa [← nineAt_of_prefix (hpre t htle) (by rw [hlen_t]; omega)]
    have hspec := s1b_splitNine_at_nine_upgrade k pref [] [] i s rfl hsp hna_p
    exact ⟨by simpa using (hspec.2.2.1 (s + 3)).2,
           by simpa using (hspec.2.2.2.2.2.1 (s + 6)).2,
           by simpa using (hspec.2.2.2.2.2.2.2.2.1 (s + 9)).2⟩

end S2

/-! ## 代表性输入三方内核核验（`splitNineRule` vs `carryNineRule default` vs `regroupRule`） -/

section EvalCheck

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- 代表性输入上三条规则并排求值内核验证：
    - Pure9：`splitNine = regroup = [[0,3,6,9]]`，`carry = [[0,9]]`；
    - k3dWitness（末组不成核九段）：`splitNine = [[0,3,6,9]]`（与 carry 合并一致），`carry = [[0,9]]`，`regroup = []`；
    - g2Regroup11（11 段 `3+3+5`）：`splitNine = [[0,3,6,9]]`，`carry = [[0,9]]`，`regroup = [[0,3,6,11]]`；
    - g2Lead1Pure9（前导 1 段 + 九段）：`splitNine = regroup = [[0,4,7,10]]`，`carry = [[0,10]]`；
    - g5K3dShiftBreak11（11 段脱核）：`splitNine = [[0,3,6,9]]`，`carry = [[0,9]]`，`regroup = [[0,10]]`；
    - nonZigzagWitness（非共端普通九段封顶）：`splitNine = carry = [[0,9]]`（且 `(0,9)` 均确认），`regroup = []`（非零起点 3 有块故 `topNonZero = true`）；
    - k6General9（整窗门拦截）：三规则均为 `[[0,7]]`。 -/
theorem splitNine_representative_eval_check :
    evalTower splitNineRule k6Pure9.val = ([[0, 3, 6, 9]], [[(0, 1), (0, 1), (0, 1)]], false) ∧
    evalTower splitNineRule k3dWitness.val = ([[0, 3, 6, 9]], [[(0, 2), (0, 3), (0, 3)]], false) ∧
    evalTower splitNineRule g2Regroup11.val = ([[0, 3, 6, 9]], [[(0, 2), (0, 3), (0, 3)]], false) ∧
    evalTower splitNineRule g2Lead1Pure9.val = ([[0, 4, 7, 10]], [[(0, 3), (0, 1), (0, 1)]], false) ∧
    evalTower splitNineRule g5K3dShiftBreak11.val = ([[0, 3, 6, 9]], [[(2, 4), (2, 5), (2, 5)]], false) ∧
    evalTower splitNineRule nonZigzagWitness = ([[0, 9]], [[(0, 3)]], false) ∧
    evalTower carryDef nonZigzagWitness = ([[0, 9]], [[(0, 3)]], false) ∧
    evalTower regroupRule nonZigzagWitness = ([], [], true) ∧
    splitNineRule.confirmed 0 nonZigzagWitness.items [] 0 9 = true ∧
    carryDef.confirmed 0 nonZigzagWitness.items [] 0 9 = true ∧
    regroupRule.confirmed 0 nonZigzagWitness.items [] 0 9 = false ∧
    evalTower splitNineRule k6General9.val = ([[0, 7]], [[(0, 3)]], false) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end EvalCheck

end ChanExplore.SplitNine
