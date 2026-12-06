import Chan.Defs.Alt.Zigzag
import ChanExplore.CleanSplit2476.Laws

/-!
# 票 #2476 第二步：C 项一般定理（与现行、`regroup`、`drop`、上层成核及高层下界）

本文件证明 C 项的全部一般数学定理（均量化任意线性序价格载体 `P`）：
1. **C1（与主干现行 `carryNineRule CarryNineParams.default` 的关系）**：
   - `cleanSplit_stage_expand_collapse`：任意层切点行展开与合并精确互逆；
   - `cleanSplit_l0_collapse_carry`：规范塔第 0 层切点行合回后与现行完全相同；
   - `cleanSplit_eq_carry_tower_iff`：整塔逐层相等的精确充要条件（现行塔所有已完成层的已访问块首均不触发洁净三分）；
   - `cleanSplit_eq_carry_tower_of_noCleanNine`：全层无洁净九段窗口时两塔逐层相同。
2. **C2（与 `regroupRule`、`dropRule` 的关系）**：
   - `cleanSplit_regroup_drop_stage_eq_of_cleanNine`：满足 `CleanNineStage` 的段列上三者单层规范切点行完全相同；
   - `cleanSplit_regroup_drop_l0_eq_of_cleanNine`：底层满足 `CleanNineStage` 时三者规范塔第 0 层切点相同；
   - `cleanSplit_regroup_drop_tower_eq_of_cleanNine`：逐层满足 `CleanNineStage` 时三者整塔逐层相同。
3. **C3（三分后上层必然成核，以及底层 `nineAt` 的自动性）**：
   - `cleanNine_coarsen_upper_seeds`：任意层、任意含前导段的洁净九段三分 `[i, s+3), [s+3, s+6), [s+6, s+9)`
     粗化后三个上层段必然成核（仅需 `nineAt` 成立）；
   - `cleanNine_ascend_upper_seeds`：提升至 `Stage.ascend` 所得上层段列；
   - `zigzag_window9_imp_nineAt`：底层交替共端 `Zigzag P` 上，九段延伸窗口自动蕴含 `nineAt`（三凸包有公共交）；
   - `zigzag_window9_imp_mid_seed`：底层 `Zigzag P` 上，九段延伸窗口自动蕴含中组 `s + 3` 成核。
4. **C4（第 1 层分歧的全价域精确最短算术下界）**：
   - `zigzag_len_le_12_no_l1_cuts`：任意价格类型 `P` 上、长度 `≤ 12` 的任意 `Zigzag P`，
     主干现行与 `cleanSplitRule` 的规范塔均无第 1 层切点行（`cuts[1]? = none`），从而 13 段是精确全局最短下界。
-/

namespace ChanExplore.CleanSplit2476

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws

universe u

section Helpers

variable {P : Type u} [LinearOrder P]

theorem mem_takeWhile_eq_true {α : Type _} {p : α → Bool} :
    ∀ {l : List α} {x : α}, x ∈ l.takeWhile p → p x = true
  | [], _, hx => by simp at hx
  | a :: tl, x, hx => by
    simp only [List.takeWhile_cons] at hx
    cases hpa : p a with
    | false => simp [hpa] at hx
    | true =>
      simp only [hpa, ↓reduceIte] at hx
      rcases List.mem_cons.mp hx with rfl | htl
      · exact hpa
      · exact mem_takeWhile_eq_true htl

theorem list_findSome?_eq_none {α β : Type _} {f : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = none) → l.findSome? f = none
  | [], _ => rfl
  | a :: tl, h => by
    rw [List.findSome?_cons, h a (List.mem_cons_self ..)]
    exact list_findSome?_eq_none (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem walkCleanSplitState_snoc (xs : List (Seg P)) :
    ∀ (st : CleanSplitState) (l : List Nat) (a b : Nat),
      walkCleanSplitState xs st (l ++ [a, b]) =
        stepCleanSplitState xs (walkCleanSplitState xs st (l ++ [a])) a b
  | _, [], _, _ => rfl
  | _, [_], _, _ => rfl
  | st, x :: y :: rest, a, b => by
    simp only [List.cons_append, walkCleanSplitState]
    exact walkCleanSplitState_snoc xs (stepCleanSplitState xs st x y) (y :: rest) a b

theorem evalCleanSplitState_cons (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    evalCleanSplitState xs (i :: past) j =
      stepCleanSplitState xs (evalCleanSplitState xs past i) i j := by
  unfold evalCleanSplitState
  simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
  exact walkCleanSplitState_snoc xs .fresh past.reverse i j

theorem walkRegroupState_snoc (xs : List (Seg P)) :
    ∀ (st : RegroupState) (l : List Nat) (a b : Nat),
      walkRegroupState xs st (l ++ [a, b]) =
        stepRegroupState xs (walkRegroupState xs st (l ++ [a])) a b
  | _, [], _, _ => rfl
  | _, [_], _, _ => rfl
  | st, x :: y :: rest, a, b => by
    simp only [List.cons_append, walkRegroupState]
    exact walkRegroupState_snoc xs (stepRegroupState xs st x y) (y :: rest) a b

theorem evalRegroupState_cons (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    evalRegroupState xs (i :: past) j =
      stepRegroupState xs (evalRegroupState xs past i) i j := by
  unfold evalRegroupState
  simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
  exact walkRegroupState_snoc xs .fresh past.reverse i j

theorem walkDropState_snoc (xs : List (Seg P)) :
    ∀ (st : DropState) (l : List Nat) (a b : Nat),
      walkDropState xs st (l ++ [a, b]) =
        stepDropState xs (walkDropState xs st (l ++ [a])) a b
  | _, [], _, _ => rfl
  | _, [_], _, _ => rfl
  | st, x :: y :: rest, a, b => by
    simp only [List.cons_append, walkDropState]
    exact walkDropState_snoc xs (stepDropState xs st x y) (y :: rest) a b

theorem evalDropState_cons (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    evalDropState xs (i :: past) j =
      stepDropState xs (evalDropState xs past i) i j := by
  unfold evalDropState
  cases hrev : past.reverse with
  | nil => simp [List.reverse_cons, hrev, walkDropState]
  | cons p0 rest =>
    simp only [List.reverse_cons, hrev, List.cons_append, List.append_assoc, List.nil_append]
    exact walkDropState_snoc xs (.ready p0) (p0 :: rest) i j

theorem winners_eq_of_rank_eq {r1 r2 : BlockRule.{u}} {k : Nat} {xs : List (Seg P)}
    {p1 p2 : List Nat} {i : Nat}
    (h : ∀ j, r1.rank k xs p1 i j = r2.rank k xs p2 i j) :
    r1.ends k xs p1 i = r2.ends k xs p2 i ∧ winners r1 k xs p1 i = winners r2 k xs p2 i := by
  have hends : r1.ends k xs p1 i = r2.ends k xs p2 i := by
    unfold BlockRule.ends
    congr 1; funext j
    simp only [h j]
  refine ⟨hends, ?_⟩
  unfold winners
  rw [hends]
  congr 1
  apply List.filter_congr
  intro q _
  unfold BlockRule.preferred
  rw [h q.1, hends]

/-- 辅助：若 `Center.window? xs seed j = some z`，则 `Center.window? xs seed (seed + extRun xs seed)` 非空。 -/
theorem window?_extRun_isSome {xs : List (Seg P)} {seed j : Nat} {z : Center P}
    (hw : Center.window? xs seed j = some z) :
    (Center.window? xs seed (seed + extRun xs seed)).isSome = true := by
  have hwf := win_fields hw
  have hex : xs.extract seed j = z.a :: z.b :: z.c :: z.more := hwf.1
  have hd_pref : xs.extract seed j <+: xs.drop seed := by
    simp only [List.extract]; exact List.take_prefix (j - seed) (xs.drop seed)
  rw [hex] at hd_pref
  obtain ⟨rest, hdrop⟩ := hd_pref
  let pred : Seg P → Bool := fun t =>
    decide (overlaps ⟨(seedBounds z.a z.b z.c).1, (seedBounds z.a z.b z.c).2, z.seed⟩ t.range)
  have hex_run : extRun xs seed = 3 + ((z.more ++ rest).takeWhile pred).length := by
    unfold extRun
    rw [← hdrop]
    simp only [List.cons_append, z.seed, ↓reduceDIte, pred]
  set tw := (z.more ++ rest).takeWhile pred
  have htw_pref : tw <+: z.more ++ rest := List.takeWhile_prefix pred
  have htw_le : 3 + tw.length ≤ (xs.drop seed).length := by
    have h1 := htw_pref.length_le
    have h2 : (xs.drop seed).length = 3 + (z.more ++ rest).length := by
      rw [← hdrop]; simp; omega
    omega
  have hex_big : xs.extract seed (seed + extRun xs seed) = z.a :: z.b :: z.c :: tw := by
    rw [hex_run]
    simp only [List.extract, Nat.add_sub_cancel_left]
    rw [← hdrop]
    obtain ⟨tail2, htail2⟩ := htw_pref
    have h1 : (z.a :: z.b :: z.c :: (z.more ++ rest)).take (3 + tw.length) =
        z.a :: z.b :: z.c :: (z.more ++ rest).take tw.length := by
      have hcomm : 3 + tw.length = tw.length + 3 := Nat.add_comm 3 tw.length
      rw [hcomm]; rfl
    simp only [List.cons_append]
    rw [h1, ← htail2, List.take_left]
  unfold Center.window?
  have hnotgt : ¬ (seed + extRun xs seed > xs.length) := by
    rw [List.length_drop] at htw_le
    rw [hex_run]
    omega
  simp only [hnotgt, ↓reduceIte, hex_big]
  rw [dite_eq_left z.seed]
  have hall_tw : ∀ t ∈ tw,
      overlaps (⟨(seedBounds z.a z.b z.c).1, (seedBounds z.a z.b z.c).2, z.seed⟩ : Bar P) t.range :=
    fun t ht => of_decide_eq_true (mem_takeWhile_eq_true (p := pred) ht)
  rw [dite_eq_left hall_tw]
  rfl

/-- 辅助：长窗口截短至 9 段仍成立。 -/
theorem window9_of_window_ge9 {xs : List (Seg P)} {s u : Nat} {zu : Center P}
    (hwu : Center.window? xs s u = some zu) (hge : s + 9 ≤ u) :
    (Center.window? xs s (s + 9)).isSome = true := by
  have hwf := win_fields hwu
  have hex : xs.extract s u = zu.a :: zu.b :: zu.c :: zu.more := hwf.1
  have h9_ext : xs.extract s (s + 9) = zu.a :: zu.b :: zu.c :: zu.more.take 6 := by
    have htk : (xs.extract s u).take 9 = xs.extract s (s + 9) := by
      simp only [List.extract, List.take_take]
      congr 1; omega
    rw [← htk, hex]; rfl
  unfold Center.window?
  simp only [show ¬ (s + 9 > xs.length) by have := hwf.2.2; omega, ↓reduceIte, h9_ext]
  rw [dite_eq_left zu.seed]
  have hall : ∀ seg ∈ zu.more.take 6,
      overlaps (⟨(seedBounds zu.a zu.b zu.c).1, (seedBounds zu.a zu.b zu.c).2, zu.seed⟩ : Bar P) seg.range :=
    fun seg hseg => zu.extension seg (List.mem_of_mem_take hseg)
  rw [dite_eq_left hall]; rfl

theorem earlyTimingPullback_false_of_window9 {xs : List (Seg P)} {seed t : Nat}
    (hw9 : (Center.window? xs seed (seed + 9)).isSome = true)
    (hlt : t < seed + 9) :
    earlyTimingPullback xs seed t = false := by
  apply Bool.eq_false_iff.mpr
  intro hpb
  obtain ⟨w9, hw9'⟩ := Option.isSome_iff_exists.mp hw9
  unfold earlyTimingPullback at hpb
  dsimp only at hpb
  obtain ⟨extra, _, hmatch⟩ := List.any_eq_true.mp hpb
  cases hz : Center.window? (xs.take t) seed (seed + 3 + extra) with
  | none => simp [hz] at hmatch
  | some z =>
    simp only [hz] at hmatch
    have hpre_take : xs.take t <+: xs := List.take_prefix t xs
    have hwf := win_fields hz
    have hz_start : z.start = seed := by
      unfold Center.window? at hz
      repeat' (first | split at hz | contradiction)
      simp at hz; subst z; rfl
    have hz_len : z.cover.length = 3 + extra := by
      have h1 := congrArg List.length hwf.1
      have hlen_le := hwf.2.2
      rw [List.length_take] at hlen_le
      simp only [List.extract, List.length_take, List.length_drop] at h1
      omega
    have hz_stop : z.stop = seed + 3 + extra := by
      unfold Center.stop; rw [hz_start, hz_len]; omega
    have hbreak : ∃ s, (xs.take t)[z.stop]? = some s ∧ ¬ z.extendsWith s := by
      cases hu : z.departureIndex? .up (xs.take t) with
      | some _ =>
        obtain ⟨s, hs, hgt⟩ := departureIndex?_up_at_stop hu
        refine ⟨s, hs, fun hov => ?_⟩
        have h1 : s.range.lo ≤ z.core.hi := le_trans (le_max_right _ _) (le_trans hov (min_le_left _ _))
        exact not_lt.mpr h1 hgt
      | none =>
        cases hd : z.departureIndex? .down (xs.take t) with
        | none => simp [hu, hd] at hmatch
        | some _ =>
          obtain ⟨s, hs, hlt'⟩ := departureIndex?_down_at_stop hd
          refine ⟨s, hs, fun hov => ?_⟩
          have h1 : z.core.lo ≤ s.range.hi := le_trans (le_max_left _ _) (le_trans hov (min_le_right _ _))
          exact not_lt.mpr h1 hlt'
    obtain ⟨s, hs_take, hnotext⟩ := hbreak
    have hstop_lt_take : z.stop < (xs.take t).length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hs_take
      contradiction
    have htake_le_t : (xs.take t).length ≤ t := by simp
    have hstop_lt9 : z.stop < seed + 9 := by omega
    have hz_xs : Center.window? xs seed z.stop = some z := by
      rw [window?_prefix hpre_take (by omega), hz_stop]
      exact hz
    have hs_xs : xs[z.stop]? = some s := by
      obtain ⟨r, hr⟩ := hpre_take
      rw [← hr, List.getElem?_append_left hstop_lt_take]
      exact hs_take
    exact hnotext (before_longer hz_xs hw9' hstop_lt9 hs_xs)

theorem carryNine_unique_winner_of_window9 (k : Nat) (xs : List (Seg P)) (past : List Nat)
    {i seed : Nat}
    (hs : firstSeedFrom xs i = some seed)
    (hw9 : (Center.window? xs seed (seed + 9)).isSome = true) :
    winners (carryNineRule CarryNineParams.default) k xs past i = [seed + 9] := by
  obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp hw9
  have h9le : seed + 9 ≤ xs.length := (window?_le_len hz9).2
  have his : i ≤ seed := (firstSeedFrom_info hs).1
  have honly : ∀ j, j ≠ seed + 9 →
      (carryNineRule CarryNineParams.default).rank k xs past i j = none := by
    intro j hjne
    change carryScore CarryNineParams.default xs past i j = none
    have hcls : carryClass CarryNineParams.default xs past i j = none := by
      have he : (EntryPolicy.mayIncludeFirst == EntryPolicy.requireEntry) = false := rfl
      have ht : (TimingPolicy.coreBroken == TimingPolicy.seeded) = false := rfl
      unfold carryClass carrySeed? carryStart CarryNineParams.default CarryNineParams.carryBound nineEnd?
      simp only [Option.bind_eq_bind, he, ht, Bool.false_eq_true, ↓reduceIte, hs, Option.bind_some]
      by_cases hbd : (decide (j > xs.length) || decide (j < seed + 3)) = true
      · simp [hbd]
      · have hbdf : (decide (j > xs.length) || decide (j < seed + 3)) = false := Bool.eq_false_iff.mpr hbd
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hbdf
        simp only [hbd, Bool.false_eq_true, ↓reduceIte]
        by_cases hge9 : seed + 9 ≤ j
        · simp [hge9, hw9, bne_iff_ne.mpr hjne]
        · have hlt9 : j < seed + 9 := by omega
          simp only [show ¬ (seed + 9 ≤ j) by omega, decide_false, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, earlyTimingPullback_false_of_window9 hw9 hlt9]
          cases hwj : Center.window? xs seed j with
          | none => rfl
          | some zj =>
            cases hxj : xs[j]? with
            | none => rfl
            | some leave =>
              have hext := before_longer hwj hz9 hlt9 hxj
              simp [hext]
    simp [carryScore, hcls]
  have h9some : ((carryNineRule CarryNineParams.default).rank k xs past i (seed + 9)).isSome = true := by
    change (carryScore CarryNineParams.default xs past i (seed + 9)).isSome = true
    have hcls9 : carryClass CarryNineParams.default xs past i (seed + 9) =
        if nineAt xs seed then some 1 else some 0 := by
      have he : (EntryPolicy.mayIncludeFirst == EntryPolicy.requireEntry) = false := rfl
      have ht : (TimingPolicy.coreBroken == TimingPolicy.seeded) = false := rfl
      unfold carryClass carrySeed? carryStart CarryNineParams.default CarryNineParams.carryBound nineEnd?
      simp only [Option.bind_eq_bind, he, ht, Bool.false_eq_true, ↓reduceIte, hs, Option.bind_some,
        show ¬ (seed + 9 > xs.length) by omega, show ¬ (seed + 9 < seed + 3) by omega,
        decide_false, Bool.or_self, le_refl, decide_true, hw9, Bool.and_self, bne_self_eq_false]
      cases nineAt xs seed <;> simp
    unfold carryScore
    rw [hcls9]
    cases nineAt xs seed <;> simp
  obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp h9some
  have hmem : (seed + 9, sc) ∈ (carryNineRule CarryNineParams.default).ends k xs past i :=
    ranked_mem _ (by omega) h9le hsc
  have hne : (carryNineRule CarryNineParams.default).ends k xs past i ≠ [] :=
    List.ne_nil_of_mem hmem
  have hlen1 : (winners (carryNineRule CarryNineParams.default) k xs past i).length = 1 := by
    simpa [winners] using carry_det k xs past i hne
  obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp hlen1
  obtain ⟨_, hwmem⟩ := winner_mem _ k xs hw
  have hwrank := (mem_ends _ k xs hwmem).2.2
  have hweq : w = seed + 9 := by
    by_contra hneq
    rw [honly w hneq] at hwrank; contradiction
  subst hweq
  exact hw

theorem winners_singleton_of_unique_rank {r : BlockRule.{u}} {k : Nat} {xs : List (Seg P)}
    {past : List Nat} {i j sc : Nat}
    (hij : i < j) (hjlen : j ≤ xs.length)
    (hr : r.rank k xs past i j = some sc)
    (honly : ∀ t, t ≠ j → r.rank k xs past i t = none) :
    winners r k xs past i = [j] := by
  have hends_eq : r.ends k xs past i = [(j, sc)] := by
    unfold BlockRule.ends
    have hsub : ∀ l : List Nat, l.Nodup → j ∈ l →
        (∀ x ∈ l, x ≠ j → (if i < x then (r.rank k xs past i x).map (fun s => (x, s)) else none) = none) →
        (if i < j then (r.rank k xs past i j).map (fun s => (j, s)) else none) = some (j, sc) →
        l.filterMap (fun x => if i < x then (r.rank k xs past i x).map (fun s => (x, s)) else none) = [(j, sc)] := by
      intro l hnd hmem hall hjv
      induction l with
      | nil => simp at hmem
      | cons a tl ih =>
        rw [List.nodup_cons] at hnd
        rw [List.filterMap_cons]
        rcases List.mem_cons.mp hmem with rfl | htl
        · rw [hjv]
          have hnil : tl.filterMap (fun x => if i < x then (r.rank k xs past i x).map (fun s => (x, s)) else none) = [] := by
            apply List.filterMap_eq_nil_iff.mpr
            intro x hx
            exact hall x (List.mem_cons_of_mem _ hx) (fun h => hnd.1 (h ▸ hx))
          rw [hnil]
        · have hne : a ≠ j := fun h => hnd.1 (h ▸ htl)
          rw [hall a (List.mem_cons_self ..) hne]
          exact ih hnd.2 htl (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    exact hsub (List.range (xs.length + 1)) List.nodup_range (List.mem_range.mpr (by omega))
      (fun x _ hne => by split <;> simp [honly x hne])
      (by simp [hij, hr])
  have hpref : r.preferred k xs past i j = true := by
    unfold BlockRule.preferred
    rw [hr, hends_eq]
    simp [hij, hjlen]
  unfold winners
  rw [hends_eq]
  simp [hpref]

theorem extRun_lt_len_of_carry_rank {xs : List (Seg P)} {past : List Nat} {i j seed sc : Nat}
    (hs : firstSeedFrom xs i = some seed)
    (hno9 : (Center.window? xs seed (seed + 9)).isSome = false)
    (hr : (carryNineRule CarryNineParams.default).rank 0 xs past i j = some sc) :
    seed + extRun xs seed < xs.length := by
  change carryScore CarryNineParams.default xs past i j = some sc at hr
  have hcls : ∃ cls, carryClass CarryNineParams.default xs past i j = some cls := by
    unfold carryScore at hr
    cases hc : carryClass CarryNineParams.default xs past i j with
    | none => simp [hc] at hr
    | some cls => exact ⟨cls, rfl⟩
  obtain ⟨cls, hcls⟩ := hcls
  have he : (EntryPolicy.mayIncludeFirst == EntryPolicy.requireEntry) = false := rfl
  have ht : (TimingPolicy.coreBroken == TimingPolicy.seeded) = false := rfl
  unfold carryClass carrySeed? carryStart CarryNineParams.default CarryNineParams.carryBound nineEnd? at hcls
  simp only [Option.bind_eq_bind, he, ht, Bool.false_eq_true, ↓reduceIte, hs, Option.bind_some] at hcls
  split at hcls
  · contradiction
  · simp only [hno9, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hcls
    split at hcls
    · rename_i hpb_and
      have hpb := (Bool.and_eq_true_iff.mp hpb_and).1
      unfold earlyTimingPullback at hpb
      dsimp only at hpb
      obtain ⟨extra, _, hmatch⟩ := List.any_eq_true.mp hpb
      cases hz : Center.window? (xs.take j) seed (seed + 3 + extra) with
      | none => simp [hz] at hmatch
      | some z =>
        simp only [hz] at hmatch
        have hpre_take : xs.take j <+: xs := List.take_prefix j xs
        have hwf := win_fields hz
        have hz_start : z.start = seed := by
          unfold Center.window? at hz
          repeat' (first | split at hz | contradiction)
          simp at hz; subst z; rfl
        have hz_len : z.cover.length = 3 + extra := by
          have h1 := congrArg List.length hwf.1
          have hlen_le := hwf.2.2
          rw [List.length_take] at hlen_le
          simp only [List.extract, List.length_take, List.length_drop] at h1
          omega
        have hz_stop : z.stop = seed + 3 + extra := by
          unfold Center.stop; rw [hz_start, hz_len]; omega
        have hbreak : ∃ s, (xs.take j)[z.stop]? = some s ∧ ¬ z.extendsWith s := by
          cases hu : z.departureIndex? .up (xs.take j) with
          | some _ =>
            obtain ⟨s, hs', hgt⟩ := departureIndex?_up_at_stop hu
            refine ⟨s, hs', fun hov => ?_⟩
            have h1 : s.range.lo ≤ z.core.hi := le_trans (le_max_right _ _) (le_trans hov (min_le_left _ _))
            exact not_lt.mpr h1 hgt
          | none =>
            cases hd : z.departureIndex? .down (xs.take j) with
            | none => simp [hu, hd] at hmatch
            | some _ =>
              obtain ⟨s, hs', hlt'⟩ := departureIndex?_down_at_stop hd
              refine ⟨s, hs', fun hov => ?_⟩
              have h1 : z.core.lo ≤ s.range.hi := le_trans (le_max_left _ _) (le_trans hov (min_le_right _ _))
              exact not_lt.mpr h1 hlt'
        obtain ⟨s, hs_take, hnotext⟩ := hbreak
        have hstop_lt_take : z.stop < (xs.take j).length := by
          by_contra hge
          rw [List.getElem?_eq_none (by omega)] at hs_take
          contradiction
        have hstop_lt_xs : z.stop < xs.length := by
          have : (xs.take j).length ≤ xs.length := by simp
          omega
        have hz_xs : Center.window? xs seed z.stop = some z := by
          rw [window?_prefix hpre_take (by omega), hz_stop]
          exact hz
        have hs_xs : xs[z.stop]? = some s := by
          obtain ⟨r, hr'⟩ := hpre_take
          rw [← hr', List.getElem?_append_left hstop_lt_take]
          exact hs_take
        by_contra hge
        obtain ⟨zbig, hzbig⟩ := Option.isSome_iff_exists.mp (window?_extRun_isSome hz_xs)
        exact hnotext (before_longer hz_xs hzbig (by omega) hs_xs)
    · split at hcls
      · contradiction
      · cases hwj : Center.window? xs seed j with
        | none => simp [hwj] at hcls
        | some z =>
          cases hxj : xs[j]? with
          | none => simp [hwj, hxj] at hcls
          | some leave =>
            simp only [hwj, hxj] at hcls
            split at hcls
            · rename_i hnot
              have hnotext : ¬ z.extendsWith leave := of_decide_eq_true hnot
              have hjlt : j < xs.length := by
                by_contra hge
                rw [List.getElem?_eq_none (by omega)] at hxj
                contradiction
              by_contra hge
              obtain ⟨zbig, hzbig⟩ := Option.isSome_iff_exists.mp (window?_extRun_isSome hwj)
              exact hnotext (before_longer hwj hzbig (by omega) hxj)
            · contradiction

end Helpers

/-! ## C1：与主干现行 `carryNineRule CarryNineParams.default` 的关系 -/

section PartC1

variable {P : Type u} [LinearOrder P]

private theorem expandCleanNineSplits_cons_head (xs : List (Seg P)) (a : Nat) (l : List Nat) :
    ∃ t, expandCleanNineSplits xs (a :: l) = a :: t := by
  cases l with
  | nil => exact ⟨[], rfl⟩
  | cons b bs =>
    unfold expandCleanNineSplits
    cases firstSeedFrom xs a with
    | none => exact ⟨_, rfl⟩
    | some s =>
      simp only
      split <;> exact ⟨_, rfl⟩

/-- 核心行走对应：任意段列上，主干现行默认档的占优行走经 `expandCleanNineSplits` 展开后，
    恰好等于 `cleanSplitRule` 的占优行走。 -/
theorem cleanSplit_walk_expand_carry (k : Nat) (xs : List (Seg P)) :
    ∀ {pCarry pClean : List Nat} {i : Nat} {tailCarry : List Nat},
      evalCleanSplitState xs pClean i = .fresh →
      Walk (carryNineRule CarryNineParams.default) k xs pCarry i tailCarry →
      Walk cleanSplitRule k xs pClean i (expandCleanNineSplits xs (i :: tailCarry)).tail := by
  intro pCarry pClean i tailCarry hst hw
  induction hw generalizing pClean with
  | @stop pCarry i hends =>
    have hnot : isCleanNineUpgradeAt xs i = false := by
      unfold isCleanNineUpgradeAt
      cases hs : firstSeedFrom xs i with
      | none => rfl
      | some s =>
        simp only [Option.any_some]
        apply Bool.eq_false_iff.mpr
        intro hcl
        have hw9 := cleanNineAt_imp_window9 hcl
        have hwin := carryNine_unique_winner_of_window9 k xs pCarry hs hw9
        simp [winners, hends] at hwin
    have ⟨hends_eq, _⟩ := winners_eq_of_rank_eq (r1 := cleanSplitRule)
      (r2 := carryNineRule CarryNineParams.default) (k := k) (xs := xs) (p1 := pClean) (p2 := pCarry)
      (i := i) (fun j => (cleanSplit_eq_carry_of_not_cleanNine k xs pClean i j hst hnot).1)
    rw [hends] at hends_eq
    simpa [expandCleanNineSplits] using Walk.stop hends_eq
  | @step pCarry i j rest hwin htail ih =>
    by_cases htrig : isCleanNineUpgradeAt xs i = true
    · unfold isCleanNineUpgradeAt at htrig
      cases hs : firstSeedFrom xs i with
      | none => simp [hs] at htrig
      | some s =>
        simp only [hs, Option.any_some] at htrig
        have hw9 := cleanNineAt_imp_window9 htrig
        obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp hw9
        have h9le : s + 9 ≤ xs.length := (window?_le_len hz9).2
        have his : i ≤ s := (firstSeedFrom_info hs).1
        have hwin_eq := carryNine_unique_winner_of_window9 k xs pCarry hs hw9
        rw [hwin] at hwin_eq
        simp only [List.cons.injEq, and_true] at hwin_eq
        subst hwin_eq
        have honline := cleanSplit_online_timing_cleanNine k xs pClean hst hs htrig
        have hst_mid : evalCleanSplitState xs (i :: pClean) (s + 3) = .mid (s + 6) (s + 9) := by
          rw [evalCleanSplitState_cons, hst]
          unfold stepCleanSplitState
          simp [show i < s + 3 by omega, show s + 3 ≤ xs.length by omega, hs, hw9, htrig]
        have hst_last : evalCleanSplitState xs ((s + 3) :: i :: pClean) (s + 6) = .last (s + 9) := by
          rw [evalCleanSplitState_cons, hst_mid]
          unfold stepCleanSplitState
          simp [show s + 3 < s + 6 by omega, show s + 6 ≤ xs.length by omega]
        have hst_fresh : evalCleanSplitState xs ((s + 6) :: (s + 3) :: i :: pClean) (s + 9) = .fresh := by
          rw [evalCleanSplitState_cons, hst_last]
          unfold stepCleanSplitState
          simp [show s + 6 < s + 9 by omega, h9le]
        have hw1 : winners cleanSplitRule k xs pClean i = [s + 3] := by
          apply winners_singleton_of_unique_rank (by omega) (by omega) honline.1
          intro t hne
          change cleanSplitScore xs pClean i t = none
          have hcls : cleanSplitClass xs pClean i t = none := by
            unfold cleanSplitClass
            split
            · rfl
            · simp only [hst, hs]
              split
              · rfl
              · simp [beq_false_of_ne hne]
          simp [cleanSplitScore, hcls]
        have hw2 : winners cleanSplitRule k xs (i :: pClean) (s + 3) = [s + 6] := by
          apply winners_singleton_of_unique_rank (by omega) (by omega) honline.2.2.1
          intro t hne
          change cleanSplitScore xs (i :: pClean) (s + 3) t = none
          have hcls : cleanSplitClass xs (i :: pClean) (s + 3) t = none := by
            unfold cleanSplitClass
            split
            · rfl
            · simp [hst_mid, beq_false_of_ne hne]
          simp [cleanSplitScore, hcls]
        have hw3 : winners cleanSplitRule k xs ((s + 3) :: i :: pClean) (s + 6) = [s + 9] := by
          apply winners_singleton_of_unique_rank (by omega) h9le honline.2.2.2.2.1
          intro t hne
          change cleanSplitScore xs ((s + 3) :: i :: pClean) (s + 6) t = none
          have hcls : cleanSplitClass xs ((s + 3) :: i :: pClean) (s + 6) t = none := by
            unfold cleanSplitClass
            split
            · rfl
            · simp [hst_last, beq_false_of_ne hne]
          simp [cleanSplitScore, hcls]
        have hrest := ih hst_fresh
        obtain ⟨tl, htl⟩ := expandCleanNineSplits_cons_head xs (s + 9) rest
        have hexp : (expandCleanNineSplits xs (i :: (s + 9) :: rest)).tail =
            (s + 3) :: (s + 6) :: (s + 9) :: (expandCleanNineSplits xs ((s + 9) :: rest)).tail := by
          simp only [expandCleanNineSplits, hs, htrig, beq_self_eq_true, Bool.and_self, ↓reduceIte,
            htl, List.tail_cons]
        rw [hexp]
        exact Walk.step hw1 (Walk.step hw2 (Walk.step hw3 hrest))
    · have hnot : isCleanNineUpgradeAt xs i = false := Bool.eq_false_iff.mpr htrig
      have ⟨_, hwin_eq⟩ := winners_eq_of_rank_eq (r1 := cleanSplitRule)
        (r2 := carryNineRule CarryNineParams.default) (k := k) (xs := xs) (p1 := pClean) (p2 := pCarry)
        (i := i) (fun t => (cleanSplit_eq_carry_of_not_cleanNine k xs pClean i t hst hnot).1)
      have hw1 : winners cleanSplitRule k xs pClean i = [j] := hwin_eq.trans hwin
      obtain ⟨sc, hmem⟩ := winner_mem _ k xs hwin
      obtain ⟨hij, hjlen, hrank⟩ := mem_ends _ k xs hmem
      have hseed_ex : ∃ s, firstSeedFrom xs i = some s := by
        change carryScore CarryNineParams.default xs pCarry i j = some sc at hrank
        unfold carryScore at hrank
        cases hc : carryClass CarryNineParams.default xs pCarry i j with
        | none => simp [hc] at hrank
        | some _ =>
          unfold carryClass carrySeed? carryStart CarryNineParams.default at hc
          cases hs : firstSeedFrom xs i with
          | none => simp [hs] at hc
          | some s => exact ⟨s, rfl⟩
      obtain ⟨s, hs⟩ := hseed_ex
      have hnc : cleanNineAt xs s = false := by
        unfold isCleanNineUpgradeAt at hnot; simpa [hs] using hnot
      have hst_next : evalCleanSplitState xs (i :: pClean) j = .fresh := by
        rw [evalCleanSplitState_cons, hst]
        unfold stepCleanSplitState
        simp only [hij, hjlen, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, hs]
        cases hw9 : (Center.window? xs s (s + 9)).isSome with
        | true =>
          have hwin9 := carryNine_unique_winner_of_window9 k xs pCarry hs hw9
          rw [hwin] at hwin9
          have hj9 : j = s + 9 := by simpa using hwin9
          simp [hnc, hj9]
        | false =>
          have hr0 : (carryNineRule CarryNineParams.default).rank 0 xs pCarry i j = some sc := hrank
          have hlt := extRun_lt_len_of_carry_rank hs hw9 hr0
          simp [hlt]
      have hrest := ih hst_next
      obtain ⟨tl, htl⟩ := expandCleanNineSplits_cons_head xs j rest
      have hexp : (expandCleanNineSplits xs (i :: j :: rest)).tail =
          j :: (expandCleanNineSplits xs (j :: rest)).tail := by
        simp only [expandCleanNineSplits, hs, hnc, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          htl, List.tail_cons]
      rw [hexp]
      exact Walk.step hw1 hrest

/-- 展开与合并在现行行走切点行上互逆：`collapseCleanNineSplits xs (expandCleanNineSplits xs (i :: tail)) = i :: tail`。 -/
theorem collapse_expand_of_carry_walk (k : Nat) (xs : List (Seg P)) :
    ∀ {p : List Nat} {i : Nat} {tail : List Nat},
      Walk (carryNineRule CarryNineParams.default) k xs p i tail →
      collapseCleanNineSplits xs (expandCleanNineSplits xs (i :: tail)) = i :: tail := by
  intro p i tail hw
  induction hw with
  | stop => simp [expandCleanNineSplits, collapseCleanNineSplits]
  | @step p i j rest hwin htail ih =>
    obtain ⟨t, ht⟩ := expandCleanNineSplits_cons_head xs j rest
    unfold expandCleanNineSplits
    cases hs : firstSeedFrom xs i with
    | none =>
      simp only [ht] at ih ⊢
      unfold collapseCleanNineSplits
      simp only [hs, ih]
    | some s =>
      simp only
      by_cases hc : (cleanNineAt xs s && (j == s + 9)) = true
      · simp only [hc, ↓reduceIte]
        have ⟨hcl, hj9⟩ := Bool.and_eq_true_iff.mp hc
        have hj_eq : j = s + 9 := beq_iff_eq.mp hj9
        subst hj_eq
        rw [ht] at ih ⊢
        unfold collapseCleanNineSplits
        simp only [hs, hcl, beq_self_eq_true, Bool.and_self, ↓reduceIte, ih]
      · have hcf : (cleanNineAt xs s && (j == s + 9)) = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        have hnot3 : (cleanNineAt xs s && (j == s + 3)) = false := by
          by_cases hcl : cleanNineAt xs s = true
          · exfalso
            have hw9 := cleanNineAt_imp_window9 hcl
            have hwin9 := carryNine_unique_winner_of_window9 k xs p hs hw9
            rw [hwin] at hwin9
            have hj_eq : j = s + 9 := by simpa using hwin9
            simp [hcl, hj_eq] at hcf
          · simp [Bool.eq_false_iff.mpr hcl]
        rw [ht] at ih ⊢
        unfold collapseCleanNineSplits
        simp only [hs, hnot3, Bool.false_eq_true, ↓reduceIte, ih]

/-- C1 单层切点行定理：任意段列 `xs` 上，现行默认档与 `cleanSplitRule` 的局部规范切点行精确满足
    `lcClean = expandCleanNineSplits xs lcCarry` 与 `collapseCleanNineSplits xs lcClean = lcCarry`。 -/
theorem cleanSplit_stage_expand_collapse (k : Nat) (xs : List (Seg P)) {lcCarry lcClean : List Nat}
    (hCarry : DeterministicBlocks (carryNineRule CarryNineParams.default) k xs lcCarry = true)
    (hClean : DeterministicBlocks cleanSplitRule k xs lcClean = true) :
    lcClean = expandCleanNineSplits xs lcCarry ∧
    collapseCleanNineSplits xs lcClean = lcCarry := by
  obtain ⟨tCarry, rfl, wCarry⟩ := blocks_walk _ k xs hCarry
  have wExp := cleanSplit_walk_expand_carry k xs (pClean := []) rfl wCarry
  have hDetExp : DeterministicBlocks cleanSplitRule k xs (0 :: (expandCleanNineSplits xs (0 :: tCarry)).tail) = true :=
    blocks_of_walk cleanSplitRule k xs wExp
  obtain ⟨tl, htl⟩ := expandCleanNineSplits_cons_head xs 0 tCarry
  have hExpHead : 0 :: (expandCleanNineSplits xs (0 :: tCarry)).tail =
      expandCleanNineSplits xs (0 :: tCarry) := by
    rw [htl]; rfl
  rw [hExpHead] at hDetExp
  have hEq := unique_local_row cleanSplitRule k xs hClean hDetExp
  refine ⟨hEq, ?_⟩
  rw [hEq]
  exact collapse_expand_of_carry_walk k xs wCarry

private theorem bottom_ascend_row_eq_lc (base : AltSeq P) (dir : CoarseDirPolicy)
    {row lc : List Nat} {up : Stage P}
    (hasc : (Stage.bottom base).ascend dir row = some (lc, up)) :
    row = lc := by
  unfold Stage.ascend Stage.bottom at hasc
  dsimp only at hasc
  split at hasc
  · contradiction
  · rename_i hgood
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_lt] at hgood
    have hmem : ∀ x ∈ row, x ≤ base.items.length := by
      intro x hx
      have hct := List.all_eq_true.mp (Bool.eq_true_of_not_eq_false (by
        intro hf; rw [hf] at hgood; exact hgood.2 rfl)) x hx
      have hin := List.contains_iff_mem.mp hct
      have := List.mem_range.mp hin
      omega
    cases hm : (List.mapM (fun p => BlockRule.coarsen base.items p.1 p.2 dir)
      ((row.map (fun j => (List.range (base.items.length + 1)).idxOf j)).zip
        (row.map (fun j => (List.range (base.items.length + 1)).idxOf j)).tail)) with
    | none => simp [hm] at hasc
    | some bs =>
      have hlc_eq : row.map (fun j => (List.range (base.items.length + 1)).idxOf j) = lc := by
        simp only [Option.bind_eq_bind, hm, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hasc
        exact hasc.1
      rw [← hlc_eq]
      symm
      conv_rhs => rw [← List.map_id row]
      apply List.map_congr_left
      intro x hx
      have hxl : x < (List.range (base.items.length + 1)).length := by
        simp; exact Nat.lt_succ_of_le (hmem x hx)
      have hnd := List.nodup_range (n := base.items.length + 1)
      have hget : (List.range (base.items.length + 1))[x]'hxl = x := List.getElem_range hxl
      simpa only [hget, id_eq] using hnd.idxOf_getElem x hxl

private theorem cleanSplit_l0_collapse_of_runs (dir : CoarseDirPolicy) (base : AltSeq P)
    {rowsCarry rowsClean : List (List Nat)}
    (rCarry : Run (carryNineRule CarryNineParams.default) dir 0 (Stage.bottom base) rowsCarry)
    (rClean : Run cleanSplitRule dir 0 (Stage.bottom base) rowsClean) :
    rowsClean[0]? = rowsCarry[0]?.map (expandCleanNineSplits base.items) ∧
    rowsCarry[0]? = rowsClean[0]?.map (collapseCleanNineSplits base.items) := by
  cases rCarry with
  | top hendsCarry =>
    dsimp only [Stage.bottom] at hendsCarry
    cases rClean with
    | top _ => simp
    | next hascClean hdetClean _ =>
      exfalso
      have hne : cleanSplitRule.ends 0 base.items [] 0 ≠ [] :=
        initial_nonempty cleanSplitRule 0 hascClean hdetClean
      have hnot : isCleanNineUpgradeAt base.items 0 = false := by
        unfold isCleanNineUpgradeAt
        cases hs : firstSeedFrom base.items 0 with
        | none => rfl
        | some s =>
          simp only [Option.any_some]
          apply Bool.eq_false_iff.mpr
          intro hcl
          have hw9 := cleanNineAt_imp_window9 hcl
          have hwin := carryNine_unique_winner_of_window9 0 base.items [] hs hw9
          simp [winners, hendsCarry] at hwin
      have ⟨hends_eq, _⟩ := winners_eq_of_rank_eq (r1 := cleanSplitRule)
        (r2 := carryNineRule CarryNineParams.default) (k := 0) (xs := base.items) (p1 := []) (p2 := [])
        (i := 0) (fun j => (cleanSplit_eq_carry_of_not_cleanNine 0 base.items [] 0 j rfl hnot).1)
      rw [hendsCarry] at hends_eq
      exact hne hends_eq
  | next hascCarry hdetCarry _ =>
    cases rClean with
    | top hendsClean =>
      dsimp only [Stage.bottom] at hendsClean
      exfalso
      have hne : (carryNineRule CarryNineParams.default).ends 0 base.items [] 0 ≠ [] :=
        initial_nonempty (carryNineRule CarryNineParams.default) 0 hascCarry hdetCarry
      by_cases htrig : isCleanNineUpgradeAt base.items 0 = true
      · unfold isCleanNineUpgradeAt at htrig
        cases hs : firstSeedFrom base.items 0 with
        | none => simp [hs] at htrig
        | some s =>
          simp only [hs, Option.any_some] at htrig
          have honline := cleanSplit_online_timing_cleanNine 0 base.items [] rfl hs htrig
          have hw9 := cleanNineAt_imp_window9 htrig
          obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp hw9
          have h9le : s + 9 ≤ base.items.length := (window?_le_len hz9).2
          have hmem : (s + 3, 2) ∈ cleanSplitRule.ends 0 base.items [] 0 :=
            ranked_mem cleanSplitRule (by omega) (by omega) honline.1
          rw [hendsClean] at hmem; simp at hmem
      · have hnot : isCleanNineUpgradeAt base.items 0 = false := Bool.eq_false_iff.mpr htrig
        have ⟨hends_eq, _⟩ := winners_eq_of_rank_eq (r1 := cleanSplitRule)
          (r2 := carryNineRule CarryNineParams.default) (k := 0) (xs := base.items) (p1 := []) (p2 := [])
          (i := 0) (fun j => (cleanSplit_eq_carry_of_not_cleanNine 0 base.items [] 0 j rfl hnot).1)
        rw [hendsClean] at hends_eq
        exact hne hends_eq.symm
    | next hascClean hdetClean _ =>
      have hrowCarry := bottom_ascend_row_eq_lc base dir hascCarry
      have hrowClean := bottom_ascend_row_eq_lc base dir hascClean
      have ⟨he, hc⟩ := cleanSplit_stage_expand_collapse 0 base.items hdetCarry hdetClean
      subst hrowCarry; subst hrowClean
      exact ⟨by simp [he], by simp [hc]⟩

/-- C1 第 0 层规范塔定理：对任意底层 `base : AltSeq P` 与粗化方向策略 `dir`，
    `cleanSplitRule` 与主干现行默认档的规范塔第 0 层切点行满足精确展开与合并关系；
    把 `cleanSplitRule` 的三分块合并回去后与主干现行第 0 层完全相同。 -/
theorem cleanSplit_l0_collapse_carry (dir : CoarseDirPolicy) (base : AltSeq P)
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir base)
    (tClean : LocalCanonicalDecomp cleanSplitRule dir base) :
    tClean.val.cuts[0]? = tCarry.val.cuts[0]?.map (expandCleanNineSplits base.items) ∧
    tCarry.val.cuts[0]? = tClean.val.cuts[0]?.map (collapseCleanNineSplits base.items) :=
  cleanSplit_l0_collapse_of_runs dir base
    (run_of_localCanonical tCarry.val tCarry.property.2)
    (run_of_localCanonical tClean.val tClean.property.2)

private theorem expandCleanNineSplits_eq_self_iff (k : Nat) (xs : List (Seg P)) :
    ∀ {p : List Nat} {i : Nat} {tail : List Nat},
      Walk (carryNineRule CarryNineParams.default) k xs p i tail →
      (expandCleanNineSplits xs (i :: tail) = i :: tail ↔
        ∀ x ∈ (i :: tail).dropLast, isCleanNineUpgradeAt xs x = false) := by
  intro p i tail hw
  induction hw with
  | stop => simp [expandCleanNineSplits]
  | @step p i j rest hwin htail ih =>
    have hdl : (i :: j :: rest).dropLast = i :: (j :: rest).dropLast := rfl
    rw [hdl]
    constructor
    · intro heq
      have hnot_i : isCleanNineUpgradeAt xs i = false := by
        unfold isCleanNineUpgradeAt
        cases hs : firstSeedFrom xs i with
        | none => rfl
        | some s =>
          simp only [Option.any_some]
          apply Bool.eq_false_iff.mpr
          intro hcl
          have hw9 := cleanNineAt_imp_window9 hcl
          have hwin9 := carryNine_unique_winner_of_window9 k xs p hs hw9
          rw [hwin] at hwin9
          have hj9 : j = s + 9 := by simpa using hwin9
          subst hj9
          unfold expandCleanNineSplits at heq
          simp only [hs, hcl, beq_self_eq_true, Bool.and_self, ↓reduceIte] at heq
          obtain ⟨t, ht⟩ := expandCleanNineSplits_cons_head xs (s + 9) rest
          rw [ht] at heq
          simp only [List.cons.injEq] at heq
          omega
      have htail_eq : expandCleanNineSplits xs (j :: rest) = j :: rest := by
        unfold expandCleanNineSplits at heq
        cases hs : firstSeedFrom xs i with
        | none =>
          simp only [hs, List.cons.injEq, true_and] at heq
          exact heq
        | some s =>
          have hclf : cleanNineAt xs s = false := by
            unfold isCleanNineUpgradeAt at hnot_i; simpa [hs] using hnot_i
          simp only [hs, hclf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and] at heq
          exact heq
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact hnot_i
      · exact (ih.mp htail_eq) x hrest
    · intro hall
      have hnot_i : isCleanNineUpgradeAt xs i = false := hall i (List.mem_cons_self ..)
      have htail_eq : expandCleanNineSplits xs (j :: rest) = j :: rest :=
        ih.mpr (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      unfold expandCleanNineSplits
      cases hs : firstSeedFrom xs i with
      | none => simp [htail_eq]
      | some s =>
        have hclf : cleanNineAt xs s = false := by
          unfold isCleanNineUpgradeAt at hnot_i; simpa [hs] using hnot_i
        simp [hclf, htail_eq]

/-- C1 整塔逐层相等精确充要定理：
    对任意底层 `base : AltSeq P`、粗化方向策略 `dir`、现行默认规范塔 `tCarry`（其展开层列为 `levels`）
    与 `cleanSplitRule` 规范塔 `tClean`，两座塔的全部原始切点表逐层相等，
    当且仅当现行塔每个已完成层上的每个实际块首都未触发洁净九段三分。 -/
theorem cleanSplit_eq_carry_tower_iff (dir : CoarseDirPolicy) (base : AltSeq P)
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir base)
    (tClean : LocalCanonicalDecomp cleanSplitRule dir base)
    {levels : List (Stage P × List Nat)} {top : Stage P}
    (hstages : tCarry.val.stages? = some (levels, top)) :
    tClean.val.cuts = tCarry.val.cuts ↔
      ∀ entry ∈ levels, ∀ i ∈ entry.2.dropLast, isCleanNineUpgradeAt entry.1.items i = false := by
  have rCarry := run_of_localCanonical tCarry.val tCarry.property.2
  have rClean := run_of_localCanonical tClean.val tClean.property.2
  have hgen : ∀ (k : Nat) (s : Stage P) (rowsCarry rowsClean : List (List Nat))
      (lv : List (Stage P × List Nat)) (tp : Stage P),
      realize dir s rowsCarry = some (lv, tp) →
      Run (carryNineRule CarryNineParams.default) dir k s rowsCarry →
      Run cleanSplitRule dir k s rowsClean →
      (rowsClean = rowsCarry ↔
        ∀ entry ∈ lv, ∀ i ∈ entry.2.dropLast, isCleanNineUpgradeAt entry.1.items i = false) := by
    intro k s rowsCarry rowsClean lv tp hreal rc rs
    induction rc generalizing rowsClean lv with
    | @top k s hendsCarry =>
      simp [realize] at hreal
      obtain ⟨rfl, rfl⟩ := hreal
      have hnil : rowsClean = [] := by
        cases rs with
        | top _ => rfl
        | next hascClean hdetClean _ =>
          exfalso
          have hne := initial_nonempty cleanSplitRule k hascClean hdetClean
          have hnot : isCleanNineUpgradeAt s.items 0 = false := by
            unfold isCleanNineUpgradeAt
            cases hs : firstSeedFrom s.items 0 with
            | none => rfl
            | some seed =>
              simp only [Option.any_some]
              apply Bool.eq_false_iff.mpr
              intro hcl
              have hw9 := cleanNineAt_imp_window9 hcl
              have hwin := carryNine_unique_winner_of_window9 k s.items [] hs hw9
              simp [winners, hendsCarry] at hwin
          have ⟨hends_eq, _⟩ := winners_eq_of_rank_eq (r1 := cleanSplitRule)
            (r2 := carryNineRule CarryNineParams.default) (k := k) (xs := s.items) (p1 := []) (p2 := [])
            (i := 0) (fun j => (cleanSplit_eq_carry_of_not_cleanNine k s.items [] 0 j rfl hnot).1)
          rw [hendsCarry] at hends_eq
          exact hne hends_eq
      simp [hnil]
    | @next k s rowCarry tailCarry lcCarry upCarry hascCarry hdetCarry hrunCarry ih =>
      cases hreal_tail : realize dir upCarry tailCarry with
      | none => simp [realize, hascCarry, hreal_tail] at hreal
      | some pair =>
        obtain ⟨lv', tp'⟩ := pair
        simp [realize, hascCarry, hreal_tail] at hreal
        obtain ⟨rfl, rfl⟩ := hreal
        cases rs with
        | top hendsClean =>
          exfalso
          have hne := initial_nonempty (carryNineRule CarryNineParams.default) k hascCarry hdetCarry
          by_cases htrig : isCleanNineUpgradeAt s.items 0 = true
          · unfold isCleanNineUpgradeAt at htrig
            cases hs : firstSeedFrom s.items 0 with
            | none => simp [hs] at htrig
            | some seed =>
              simp only [hs, Option.any_some] at htrig
              have honline := cleanSplit_online_timing_cleanNine k s.items [] rfl hs htrig
              have hw9 := cleanNineAt_imp_window9 htrig
              obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp hw9
              have h9le : seed + 9 ≤ s.items.length := (window?_le_len hz9).2
              have hmem : (seed + 3, 2) ∈ cleanSplitRule.ends k s.items [] 0 :=
                ranked_mem cleanSplitRule (by omega) (by omega) honline.1
              rw [hendsClean] at hmem; simp at hmem
          · have hnot : isCleanNineUpgradeAt s.items 0 = false := Bool.eq_false_iff.mpr htrig
            have ⟨hends_eq, _⟩ := winners_eq_of_rank_eq (r1 := cleanSplitRule)
              (r2 := carryNineRule CarryNineParams.default) (k := k) (xs := s.items) (p1 := []) (p2 := [])
              (i := 0) (fun j => (cleanSplit_eq_carry_of_not_cleanNine k s.items [] 0 j rfl hnot).1)
            rw [hendsClean] at hends_eq
            exact hne hends_eq.symm
        | @next _ _ rowClean tailClean lcClean upClean hascClean hdetClean hrunClean =>
          have ⟨hExp, _⟩ := cleanSplit_stage_expand_collapse k s.items hdetCarry hdetClean
          obtain ⟨tCarry, hlcCarry_eq, wCarry⟩ := blocks_walk _ k s.items hdetCarry
          have hiff0 : lcClean = lcCarry ↔
              ∀ i ∈ lcCarry.dropLast, isCleanNineUpgradeAt s.items i = false := by
            rw [hExp, hlcCarry_eq]
            exact expandCleanNineSplits_eq_self_iff k s.items wCarry
          constructor
          · intro hcons
            simp only [List.cons.injEq] at hcons
            obtain ⟨hrow_eq, htail_eq⟩ := hcons
            subst hrow_eq
            rw [hascCarry] at hascClean
            simp only [Option.some.injEq, Prod.mk.injEq] at hascClean
            obtain ⟨hlc_eq, hup_eq⟩ := hascClean
            subst hup_eq
            intro entry hentry
            rcases List.mem_cons.mp hentry with rfl | hmem'
            · exact hiff0.mp hlc_eq.symm
            · exact (ih tailClean lv' hreal_tail hrunClean).mp htail_eq entry hmem'
          · intro hall
            have h0 := hall (s, lcCarry) (List.mem_cons_self ..)
            have hlc_eq : lcClean = lcCarry := hiff0.mpr h0
            have hrow_eq : rowClean = rowCarry := by
              have h1 := (ascend_info s rowClean lcClean upClean hascClean).2
              have h2 := (ascend_info s rowCarry lcCarry upCarry hascCarry).2
              rw [h1, h2, hlc_eq]
            subst hrow_eq
            rw [hascCarry] at hascClean
            simp only [Option.some.injEq, Prod.mk.injEq] at hascClean
            obtain ⟨_, hup_eq⟩ := hascClean
            subst hup_eq
            have htail_eq : tailClean = tailCarry :=
              (ih tailClean lv' hreal_tail hrunClean).mpr (fun entry hentry => hall entry (List.mem_cons_of_mem _ hentry))
            rw [htail_eq]
  exact hgen 0 (Stage.bottom base) tCarry.val.cuts tClean.val.cuts levels top hstages rCarry rClean

/-- 无洁净九段窗口条件（用于整塔一致充分条件）。 -/
def NoCleanNineStage (xs : List (Seg P)) : Prop :=
  ∀ s : Nat, cleanNineAt xs s = false

/-- C1 推论：若现行塔各已完成层均无洁净九段窗口，则 `cleanSplitRule` 与现行默认档的规范塔逐层完全相同。 -/
theorem cleanSplit_eq_carry_tower_of_noCleanNine (dir : CoarseDirPolicy) (base : AltSeq P)
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir base)
    (tClean : LocalCanonicalDecomp cleanSplitRule dir base)
    {levels : List (Stage P × List Nat)} {top : Stage P}
    (hstages : tCarry.val.stages? = some (levels, top))
    (hno : ∀ entry ∈ levels, NoCleanNineStage entry.1.items) :
    tClean.val.cuts = tCarry.val.cuts := by
  refine (cleanSplit_eq_carry_tower_iff dir base tCarry tClean hstages).mpr ?_
  intro entry hentry i _
  unfold isCleanNineUpgradeAt
  cases hs : firstSeedFrom entry.1.items i with
  | none => rfl
  | some s => simpa [hs] using hno entry hentry s

end PartC1

/-! ## C2：与 `regroupRule`、`dropRule` 的关系 -/

section PartC2

variable {P : Type u} [LinearOrder P]

/-- 洁净九段域条件：凡有九段同核窗口，必满足 `cleanNineAt`（即 `nineAt` 成立且三组皆成核）。 -/
def CleanNineStage (xs : List (Seg P)) : Prop :=
  ∀ s : Nat, (Center.window? xs s (s + 9)).isSome = true → cleanNineAt xs s = true

private theorem validTriSplits_nine : validTriSplits 9 = [(3, 3, 3)] := by
  decide

private theorem mem_validTriSplits_iff {n : Nat} {t : Nat × Nat × Nat} :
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

private theorem validTriSplits_nil_of_lt9 {n : Nat} (hn : n < 9) :
    validTriSplits n = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro t ht
  have hv := mem_validTriSplits_iff.mp ht
  unfold ValidTriSplit at hv
  omega

private theorem firstRegroupSplit_none_of_noWindow9 {xs : List (Seg P)} {s : Nat}
    (hno9 : (Center.window? xs s (s + 9)).isSome = false) :
    firstRegroupSplit? xs s = none := by
  unfold firstRegroupSplit?
  apply list_findSome?_eq_none
  intro n _
  by_cases hn : n < 9
  · split
    · simp [validTriSplits_nil_of_lt9 hn]
    · rfl
  · have hwn : (Center.window? xs s (s + n)).isSome = false := by
      apply Bool.eq_false_iff.mpr
      intro htrue
      obtain ⟨zn, hzn⟩ := Option.isSome_iff_exists.mp htrue
      have hw9_t := window9_of_window_ge9 hzn (by omega)
      rw [hw9_t] at hno9; contradiction
    simp [hwn]

private theorem firstRegroupSplit_eq_333_of_cleanNine {xs : List (Seg P)} {s : Nat}
    (hcl : cleanNineAt xs s = true) :
    firstRegroupSplit? xs s = some (3, 3, 3) := by
  have hna := cleanNineAt_imp_nineAt hcl
  have hw9 := cleanNineAt_imp_window9 hcl
  obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp hw9
  have h9le : s + 9 ≤ xs.length := (window?_le_len hz9).2
  have ⟨hc0, hc1, hc2⟩ := cleanNineAt_imp_seeds hcl
  have hs0 : hasSeedIn xs s (s + 3) = true := by
    unfold hasSeedIn; simp [hc0]
  have hs1 : hasSeedIn xs (s + 3) (s + 6) = true := by
    unfold hasSeedIn
    simp only [show s + 3 + 3 ≤ s + 6 by omega, decide_true, Bool.true_and,
      show s + 6 - (s + 3) - 2 = 1 by omega, List.range_one, List.any_cons, List.any_nil, Bool.or_false,
      Nat.add_zero]
    exact hc1
  have hs2 : hasSeedIn xs (s + 6) (s + 9) = true := by
    unfold hasSeedIn
    simp only [show s + 6 + 3 ≤ s + 9 by omega, decide_true, Bool.true_and,
      show s + 9 - (s + 6) - 2 = 1 by omega, List.range_one, List.any_cons, List.any_nil, Bool.or_false,
      Nat.add_zero]
    exact hc2
  have htri : triHullsOverlap xs s 3 3 3 = true := by
    unfold nineAt at hna
    have h2 := (Bool.and_eq_true_iff.mp hna).2
    unfold triHullsOverlap
    dsimp only at h2 ⊢
    rw [show s + 3 + 3 = s + 6 by omega, show s + 6 + 3 = s + 9 by omega]
    exact h2
  let f : Nat → Option (Nat × Nat × Nat) := fun n =>
    if (Center.window? xs s (s + n)).isSome then
      (validTriSplits n).find? fun (a, b, c) =>
        hasSeedIn xs s (s + a) && hasSeedIn xs (s + a) (s + a + b) &&
        hasSeedIn xs (s + a + b) (s + a + b + c) && triHullsOverlap xs s a b c
    else none
  have hf_lt : ∀ n < 9, f n = none := by
    intro n hn
    dsimp only [f]
    split
    · simp [validTriSplits_nil_of_lt9 hn]
    · rfl
  have hf9 : f 9 = some (3, 3, 3) := by
    dsimp only [f]
    simp only [hw9, ↓reduceIte, validTriSplits_nine, List.find?_cons, List.find?_nil]
    have hcnd : (hasSeedIn xs s (s + 3) && hasSeedIn xs (s + 3) (s + 3 + 3) &&
        hasSeedIn xs (s + 3 + 3) (s + 3 + 3 + 3) && triHullsOverlap xs s 3 3 3) = true := by
      rw [show s + 3 + 3 = s + 6 by omega, show s + 6 + 3 = s + 9 by omega, hs0, hs1, hs2, htri]
      rfl
    simp [hcnd]
  have hsplit : List.range (xs.length - s + 1) =
      List.range 9 ++ 9 :: (List.range (xs.length - s - 9)).map (10 + ·) := by
    apply List.ext_getElem
    · simp; omega
    · intro idx hi1 _
      simp only [List.length_range] at hi1
      rw [List.getElem_range]
      by_cases h1 : idx < 9
      · rw [List.getElem_append_left (by simp; omega), List.getElem_range]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_range]
        obtain h0 | hgt : idx = 9 ∨ 9 < idx := by omega
        · subst h0; simp
        · have hsub : idx - 9 = (idx - 10) + 1 := by omega
          simp [hsub]; omega
  change (List.range (xs.length - s + 1)).findSome? f = some (3, 3, 3)
  rw [hsplit, List.findSome?_append]
  have hnil : (List.range 9).findSome? f = none :=
    list_findSome?_eq_none (fun n hn => hf_lt n (List.mem_range.mp hn))
  rw [hnil]
  simp [hf9]

private theorem regroup_drop_rank_eq_cleanSplit_of_noWindow9 (k : Nat) (xs : List (Seg P))
    (pClean : List Nat) (i s : Nat)
    (hsc : evalCleanSplitState xs pClean i = .fresh)
    (hsr : evalRegroupState xs pClean i = .fresh)
    (hsd : evalDropState xs pClean i = .ready i)
    (hs : firstSeedFrom xs i = some s)
    (hw9 : (Center.window? xs s (s + 9)).isSome = false) :
    (∀ t, regroupRule.rank k xs pClean i t = cleanSplitRule.rank k xs pClean i t) ∧
    (∀ t, dropRule.rank k xs pClean i t = cleanSplitRule.rank k xs pClean i t) := by
  have hcl_f : cleanNineAt xs s = false := by
    apply Bool.eq_false_iff.mpr; intro hc
    have := cleanNineAt_imp_window9 hc; rw [hw9] at this; contradiction
  have hfr := firstRegroupSplit_none_of_noWindow9 hw9
  have hreg_cls : ∀ u, regroupClass xs pClean i u = cleanSplitClass xs pClean i u := by
    intro u
    unfold regroupClass cleanSplitClass
    split
    · rfl
    · simp only [hsr, hsc, hs, hfr, hcl_f, hw9, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      split
      · rfl
      · by_cases hcap : s + 9 ≤ u
        · simp only [hcap, ↓reduceIte]
          split
          · rfl
          · cases hwu : Center.window? xs s u with
            | none => rfl
            | some zu =>
              exfalso
              have hw9_t := window9_of_window_ge9 hwu hcap
              rw [hw9_t] at hw9; contradiction
        · simp [hcap]
  have hdrop_cls : ∀ u, dropClass xs pClean i u = cleanSplitClass xs pClean i u := by
    intro u
    unfold dropClass cleanSplitClass
    split
    · rfl
    · simp only [hsd, hsc, show ¬ (i < i) by omega, ↓reduceIte, hs, hw9, hcl_f,
        Bool.and_false, Bool.false_eq_true]
  constructor
  · intro t; change regroupScore xs pClean i t = cleanSplitScore xs pClean i t
    unfold regroupScore cleanSplitScore; simp only [hreg_cls]
  · intro t; change dropScore xs pClean i t = cleanSplitScore xs pClean i t
    unfold dropScore cleanSplitScore; simp only [hdrop_cls]

/-- 辅助：`CleanNineStage` 上 `cleanSplitRule` 的单层占优行走同时是 `regroupRule` 与 `dropRule` 的占优行走。 -/
theorem cleanNineStage_walks_agree (k : Nat) (xs : List (Seg P)) (hclean : CleanNineStage xs) :
    ∀ {pClean : List Nat} {i : Nat} {tail : List Nat},
      evalCleanSplitState xs pClean i = .fresh →
      evalRegroupState xs pClean i = .fresh →
      evalDropState xs pClean i = .ready i →
      Walk cleanSplitRule k xs pClean i tail →
      Walk regroupRule k xs pClean i tail ∧ Walk dropRule k xs pClean i tail := by
  intro pClean i tail hsc hsr hsd hw
  suffices hstrong : ∀ (len : Nat) (pClean : List Nat) (i : Nat) (tail : List Nat),
      tail.length ≤ len →
      evalCleanSplitState xs pClean i = .fresh →
      evalRegroupState xs pClean i = .fresh →
      evalDropState xs pClean i = .ready i →
      Walk cleanSplitRule k xs pClean i tail →
      Walk regroupRule k xs pClean i tail ∧ Walk dropRule k xs pClean i tail by
    exact hstrong tail.length pClean i tail (le_refl _) hsc hsr hsd hw
  intro len
  induction len with
  | zero =>
    intro pClean i tail hlen hsc hsr hsd hw
    cases tail with
    | cons _ _ => simp at hlen
    | nil =>
      cases hw with
      | stop hends =>
        have hno_rank : ∀ j, cleanSplitRule.rank k xs pClean i j = none := by
          intro j
          by_cases hbd : i < j ∧ j ≤ xs.length
          · cases hr : cleanSplitRule.rank k xs pClean i j with
            | none => rfl
            | some sc =>
              have hm : (j, sc) ∈ cleanSplitRule.ends k xs pClean i :=
                ranked_mem cleanSplitRule hbd.1 hbd.2 hr
              rw [hends] at hm; simp at hm
          · cases hr : cleanSplitRule.rank k xs pClean i j with
            | none => rfl
            | some sc =>
              have := cleanSplit_contracts k xs pClean i j (by simp [hr])
              omega
        have hno9_at_i : ∀ s, firstSeedFrom xs i = some s → (Center.window? xs s (s + 9)).isSome = false := by
          intro s hs
          apply Bool.eq_false_iff.mpr
          intro hw9
          have hcl := hclean s hw9
          have honline := cleanSplit_online_timing_cleanNine k xs pClean hsc hs hcl
          rw [hno_rank (s + 3)] at honline; simp at honline
        have hreg_eq : ∀ j, regroupRule.rank k xs pClean i j = cleanSplitRule.rank k xs pClean i j := by
          intro j
          have hcls_eq : ∀ t, regroupClass xs pClean i t = cleanSplitClass xs pClean i t := by
            intro t
            unfold regroupClass cleanSplitClass
            split
            · rfl
            · simp only [hsr, hsc]
              cases hs : firstSeedFrom xs i with
              | none => rfl
              | some s =>
                have hno9 := hno9_at_i s hs
                have hcl_f : cleanNineAt xs s = false := by
                  apply Bool.eq_false_iff.mpr; intro hc; have := cleanNineAt_imp_window9 hc; rw [hno9] at this; contradiction
                have hfr := firstRegroupSplit_none_of_noWindow9 hno9
                simp only [hfr, hcl_f, hno9, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                split
                · rfl
                · split
                  · rfl
                  · by_cases hcap : s + 9 ≤ t
                    · simp only [hcap, ↓reduceIte]
                      cases hwt : Center.window? xs s t with
                      | none => rfl
                      | some zt =>
                        exfalso
                        have hw9_t := window9_of_window_ge9 hwt hcap
                        rw [hw9_t] at hno9; contradiction
                    · simp [hcap]
          change regroupScore xs pClean i j = cleanSplitScore xs pClean i j
          unfold regroupScore cleanSplitScore
          simp only [hcls_eq]
        have hdrop_eq : ∀ j, dropRule.rank k xs pClean i j = cleanSplitRule.rank k xs pClean i j := by
          intro j
          have hcls_eq : ∀ t, dropClass xs pClean i t = cleanSplitClass xs pClean i t := by
            intro t
            unfold dropClass cleanSplitClass
            split
            · rfl
            · simp only [hsd, hsc, show ¬ (i < i) by omega, ↓reduceIte]
              cases hs : firstSeedFrom xs i with
              | none => rfl
              | some s =>
                have hno9 := hno9_at_i s hs
                have hcl_f : cleanNineAt xs s = false := by
                  apply Bool.eq_false_iff.mpr; intro hc; have := cleanNineAt_imp_window9 hc; rw [hno9] at this; contradiction
                simp only [hno9, hcl_f, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          change dropScore xs pClean i j = cleanSplitScore xs pClean i j
          unfold dropScore cleanSplitScore
          simp only [hcls_eq]
        have ⟨he1, _⟩ := winners_eq_of_rank_eq hreg_eq
        have ⟨he2, _⟩ := winners_eq_of_rank_eq hdrop_eq
        rw [hends] at he1 he2
        exact ⟨.stop he1, .stop he2⟩
  | succ m ih =>
    intro pClean i tail hlen hsc hsr hsd hw
    cases hw with
    | stop hends =>
      exact ih pClean i [] (by simp) hsc hsr hsd (.stop hends)
    | @step _ _ j rest hwin htail =>
      obtain ⟨sc, hmem⟩ := winner_mem _ k xs hwin
      obtain ⟨hij, hjlen, hrank⟩ := mem_ends _ k xs hmem
      have hs_ex : ∃ s, firstSeedFrom xs i = some s := by
        change cleanSplitScore xs pClean i j = some sc at hrank
        unfold cleanSplitScore at hrank
        cases hc : cleanSplitClass xs pClean i j with
        | none => simp [hc] at hrank
        | some _ =>
          unfold cleanSplitClass at hc
          split at hc
          · contradiction
          · simp only [hsc] at hc
            cases hs : firstSeedFrom xs i with
            | none => simp [hs] at hc
            | some s => exact ⟨s, rfl⟩
      obtain ⟨s, hs⟩ := hs_ex
      cases hw9 : (Center.window? xs s (s + 9)).isSome with
      | true =>
        have hcl := hclean s hw9
        have ⟨_, hc1, hc2⟩ := cleanNineAt_imp_seeds hcl
        obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp hw9
        have h9le : s + 9 ≤ xs.length := (window?_le_len hz9).2
        have his : i ≤ s := (firstSeedFrom_info hs).1
        have honline := cleanSplit_online_timing_cleanNine k xs pClean hsc hs hcl
        have hst_mid : evalCleanSplitState xs (i :: pClean) (s + 3) = .mid (s + 6) (s + 9) := by
          rw [evalCleanSplitState_cons, hsc]; unfold stepCleanSplitState
          simp [show i < s + 3 by omega, show s + 3 ≤ xs.length by omega, hs, hw9, hcl]
        have hst_last : evalCleanSplitState xs ((s + 3) :: i :: pClean) (s + 6) = .last (s + 9) := by
          rw [evalCleanSplitState_cons, hst_mid]; unfold stepCleanSplitState
          simp [show s + 3 < s + 6 by omega, show s + 6 ≤ xs.length by omega]
        have hst_fresh : evalCleanSplitState xs ((s + 6) :: (s + 3) :: i :: pClean) (s + 9) = .fresh := by
          rw [evalCleanSplitState_cons, hst_last]; unfold stepCleanSplitState
          simp [show s + 6 < s + 9 by omega, h9le]
        have hw1_c : winners cleanSplitRule k xs pClean i = [s + 3] := by
          apply winners_singleton_of_unique_rank (by omega) (by omega) honline.1
          intro t hne
          change cleanSplitScore xs pClean i t = none
          have hcls : cleanSplitClass xs pClean i t = none := by
            unfold cleanSplitClass
            split
            · rfl
            · simp only [hsc, hs]
              split
              · rfl
              · simp [beq_false_of_ne hne]
          simp [cleanSplitScore, hcls]
        rw [hw1_c] at hwin; simp only [List.cons.injEq, and_true] at hwin; subst hwin
        have hw2_c : winners cleanSplitRule k xs (i :: pClean) (s + 3) = [s + 6] := by
          apply winners_singleton_of_unique_rank (by omega) (by omega) honline.2.2.1
          intro t hne
          change cleanSplitScore xs (i :: pClean) (s + 3) t = none
          have hcls : cleanSplitClass xs (i :: pClean) (s + 3) t = none := by
            unfold cleanSplitClass
            split
            · rfl
            · simp [hst_mid, beq_false_of_ne hne]
          simp [cleanSplitScore, hcls]
        cases htail with
        | stop he2 => exfalso; simp [winners, he2] at hw2_c
        | @step _ _ j2 rest2 hwin2 htail2 =>
          rw [hw2_c] at hwin2; simp only [List.cons.injEq, and_true] at hwin2; subst hwin2
          have hw3_c : winners cleanSplitRule k xs ((s + 3) :: i :: pClean) (s + 6) = [s + 9] := by
            apply winners_singleton_of_unique_rank (by omega) h9le honline.2.2.2.2.1
            intro t hne
            change cleanSplitScore xs ((s + 3) :: i :: pClean) (s + 6) t = none
            have hcls : cleanSplitClass xs ((s + 3) :: i :: pClean) (s + 6) t = none := by
              unfold cleanSplitClass
              split
              · rfl
              · simp [hst_last, beq_false_of_ne hne]
            simp [cleanSplitScore, hcls]
          cases htail2 with
          | stop he3 => exfalso; simp [winners, he3] at hw3_c
          | @step _ _ j3 rest3 hwin3 htail3 =>
            rw [hw3_c] at hwin3; simp only [List.cons.injEq, and_true] at hwin3; subst hwin3
            -- Regroup 3 步
            have hfr := firstRegroupSplit_eq_333_of_cleanNine hcl
            have hsr_mid : evalRegroupState xs (i :: pClean) (s + 3) = .mid (s + 6) (s + 9) := by
              rw [evalRegroupState_cons, hsr]; unfold stepRegroupState
              simp [show i < s + 3 by omega, show s + 3 ≤ xs.length by omega, hs, hfr,
                show s + 3 + 3 = s + 6 by omega, show s + 3 + 3 + 3 = s + 9 by omega]
            have hsr_last : evalRegroupState xs ((s + 3) :: i :: pClean) (s + 6) = .last (s + 9) := by
              rw [evalRegroupState_cons, hsr_mid]; unfold stepRegroupState
              simp [show s + 3 < s + 6 by omega, show s + 6 ≤ xs.length by omega]
            have hsr_fresh : evalRegroupState xs ((s + 6) :: (s + 3) :: i :: pClean) (s + 9) = .fresh := by
              rw [evalRegroupState_cons, hsr_last]; unfold stepRegroupState
              simp [show s + 6 < s + 9 by omega, h9le]
            have hr_w1 : winners regroupRule k xs pClean i = [s + 3] := by
              have hcl1 : ∀ t, regroupClass xs pClean i t = if t == s + 3 then some 1 else none := by
                intro t; unfold regroupClass
                by_cases ht : t = s + 3
                · subst ht; simp [show ¬ (s + 3 > xs.length) by omega, show ¬ (s + 3 ≤ i) by omega, hsr, hs, hfr]
                · split; · simp [beq_false_of_ne ht]
                  simp only [hsr, hs]; split; · simp [beq_false_of_ne ht]
                  simp [hfr, beq_false_of_ne ht]
              have hr1 : regroupRule.rank k xs pClean i (s + 3) = some 2 := by
                change regroupScore xs pClean i (s + 3) = some 2
                unfold regroupScore; simp only [hcl1, beq_self_eq_true, ↓reduceIte]
                have hno : ((List.range (s + 3)).any (fun t => (if t == s + 3 then some 1 else none) == some 1)) = false := by
                  apply Bool.eq_false_iff.mpr; intro h
                  obtain ⟨t, ht, hct⟩ := List.any_eq_true.mp h
                  have := List.mem_range.mp ht; simp [beq_false_of_ne (show t ≠ s + 3 by omega)] at hct
                rw [hno]; rfl
              apply winners_singleton_of_unique_rank (by omega) (by omega) hr1
              intro t hne; change regroupScore xs pClean i t = none
              unfold regroupScore; simp [hcl1 t, beq_false_of_ne hne]
            have hr_w2 : winners regroupRule k xs (i :: pClean) (s + 3) = [s + 6] := by
              have hcl2 : ∀ t, regroupClass xs (i :: pClean) (s + 3) t = if t == s + 6 then some 1 else none := by
                intro t; unfold regroupClass
                by_cases ht : t = s + 6
                · subst ht; simp [show ¬ (s + 6 > xs.length) by omega, show ¬ (s + 6 ≤ s + 3) by omega, hsr_mid]
                · split; · simp [beq_false_of_ne ht]
                  simp [hsr_mid, beq_false_of_ne ht]
              have hr2 : regroupRule.rank k xs (i :: pClean) (s + 3) (s + 6) = some 2 := by
                change regroupScore xs (i :: pClean) (s + 3) (s + 6) = some 2
                unfold regroupScore; simp only [hcl2, beq_self_eq_true, ↓reduceIte]
                have hno : ((List.range (s + 6)).any (fun t => (if t == s + 6 then some 1 else none) == some 1)) = false := by
                  apply Bool.eq_false_iff.mpr; intro h
                  obtain ⟨t, ht, hct⟩ := List.any_eq_true.mp h
                  have := List.mem_range.mp ht; simp [beq_false_of_ne (show t ≠ s + 6 by omega)] at hct
                rw [hno]; rfl
              apply winners_singleton_of_unique_rank (by omega) (by omega) hr2
              intro t hne; change regroupScore xs (i :: pClean) (s + 3) t = none
              unfold regroupScore; simp [hcl2 t, beq_false_of_ne hne]
            have hr_w3 : winners regroupRule k xs ((s + 3) :: i :: pClean) (s + 6) = [s + 9] := by
              have hcl3 : ∀ t, regroupClass xs ((s + 3) :: i :: pClean) (s + 6) t = if t == s + 9 then some 1 else none := by
                intro t; unfold regroupClass
                by_cases ht : t = s + 9
                · subst ht; simp [show ¬ (s + 9 > xs.length) by omega, show ¬ (s + 9 ≤ s + 6) by omega, hsr_last]
                · split; · simp [beq_false_of_ne ht]
                  simp [hsr_last, beq_false_of_ne ht]
              have hr3 : regroupRule.rank k xs ((s + 3) :: i :: pClean) (s + 6) (s + 9) = some 2 := by
                change regroupScore xs ((s + 3) :: i :: pClean) (s + 6) (s + 9) = some 2
                unfold regroupScore; simp only [hcl3, beq_self_eq_true, ↓reduceIte]
                have hno : ((List.range (s + 9)).any (fun t => (if t == s + 9 then some 1 else none) == some 1)) = false := by
                  apply Bool.eq_false_iff.mpr; intro h
                  obtain ⟨t, ht, hct⟩ := List.any_eq_true.mp h
                  have := List.mem_range.mp ht; simp [beq_false_of_ne (show t ≠ s + 9 by omega)] at hct
                rw [hno]; rfl
              apply winners_singleton_of_unique_rank (by omega) h9le hr3
              intro t hne; change regroupScore xs ((s + 3) :: i :: pClean) (s + 6) t = none
              unfold regroupScore; simp [hcl3 t, beq_false_of_ne hne]
            -- Drop 3 步
            have hsd_e3 : evalDropState xs (i :: pClean) (s + 3) = .emit3 (s + 6) (s + 9) := by
              rw [evalDropState_cons, hsd]; unfold stepDropState
              simp [show i < s + 3 by omega, show s + 3 ≤ xs.length by omega, hs, hw9, hc1, hc2]
            have hsd_e2 : evalDropState xs ((s + 3) :: i :: pClean) (s + 6) = .emit2 (s + 9) (s + 9) := by
              rw [evalDropState_cons, hsd_e3]; unfold stepDropState
              simp [show s + 3 < s + 6 by omega, show s + 6 ≤ xs.length by omega]
            have hsd_rd : evalDropState xs ((s + 6) :: (s + 3) :: i :: pClean) (s + 9) = .ready (s + 9) := by
              rw [evalDropState_cons, hsd_e2]; unfold stepDropState
              simp [show s + 6 < s + 9 by omega, h9le]
            have hd_w1 : winners dropRule k xs pClean i = [s + 3] := by
              have hcl1 : ∀ t, dropClass xs pClean i t = if t == s + 3 then some 1 else none := by
                intro t; unfold dropClass
                by_cases ht : t = s + 3
                · subst ht; simp [show ¬ (s + 3 > xs.length) by omega, show ¬ (s + 3 ≤ i) by omega, hsd, hs, hw9]
                · split; · simp [beq_false_of_ne ht]
                  simp only [hsd, show ¬ (i < i) by omega, ↓reduceIte, hs]
                  split; · simp [beq_false_of_ne ht]
                  simp [beq_false_of_ne ht]
              have hd1 : dropRule.rank k xs pClean i (s + 3) = some 2 := by
                change dropScore xs pClean i (s + 3) = some 2
                unfold dropScore; simp only [hcl1, beq_self_eq_true, ↓reduceIte]
                have hno : ((List.range (s + 3)).any (fun t => (if t == s + 3 then some 1 else none) == some 1)) = false := by
                  apply Bool.eq_false_iff.mpr; intro h
                  obtain ⟨t, ht, hct⟩ := List.any_eq_true.mp h
                  have := List.mem_range.mp ht; simp [beq_false_of_ne (show t ≠ s + 3 by omega)] at hct
                rw [hno]; rfl
              apply winners_singleton_of_unique_rank (by omega) (by omega) hd1
              intro t hne; change dropScore xs pClean i t = none
              unfold dropScore; simp [hcl1 t, beq_false_of_ne hne]
            have hd_w2 : winners dropRule k xs (i :: pClean) (s + 3) = [s + 6] := by
              have hcl2 : ∀ t, dropClass xs (i :: pClean) (s + 3) t = if t == s + 6 then some 1 else none := by
                intro t; unfold dropClass
                by_cases ht : t = s + 6
                · subst ht; simp [show ¬ (s + 6 > xs.length) by omega, show ¬ (s + 6 ≤ s + 3) by omega, hsd_e3]
                · split; · simp [beq_false_of_ne ht]
                  simp [hsd_e3, beq_false_of_ne ht]
              have hd2 : dropRule.rank k xs (i :: pClean) (s + 3) (s + 6) = some 2 := by
                change dropScore xs (i :: pClean) (s + 3) (s + 6) = some 2
                unfold dropScore; simp only [hcl2, beq_self_eq_true, ↓reduceIte]
                have hno : ((List.range (s + 6)).any (fun t => (if t == s + 6 then some 1 else none) == some 1)) = false := by
                  apply Bool.eq_false_iff.mpr; intro h
                  obtain ⟨t, ht, hct⟩ := List.any_eq_true.mp h
                  have := List.mem_range.mp ht; simp [beq_false_of_ne (show t ≠ s + 6 by omega)] at hct
                rw [hno]; rfl
              apply winners_singleton_of_unique_rank (by omega) (by omega) hd2
              intro t hne; change dropScore xs (i :: pClean) (s + 3) t = none
              unfold dropScore; simp [hcl2 t, beq_false_of_ne hne]
            have hd_w3 : winners dropRule k xs ((s + 3) :: i :: pClean) (s + 6) = [s + 9] := by
              have hcl3 : ∀ t, dropClass xs ((s + 3) :: i :: pClean) (s + 6) t = if t == s + 9 then some 1 else none := by
                intro t; unfold dropClass
                by_cases ht : t = s + 9
                · subst ht; simp [show ¬ (s + 9 > xs.length) by omega, show ¬ (s + 9 ≤ s + 6) by omega, hsd_e2]
                · split; · simp [beq_false_of_ne ht]
                  simp [hsd_e2, beq_false_of_ne ht]
              have hd3 : dropRule.rank k xs ((s + 3) :: i :: pClean) (s + 6) (s + 9) = some 2 := by
                change dropScore xs ((s + 3) :: i :: pClean) (s + 6) (s + 9) = some 2
                unfold dropScore; simp only [hcl3, beq_self_eq_true, ↓reduceIte]
                have hno : ((List.range (s + 9)).any (fun t => (if t == s + 9 then some 1 else none) == some 1)) = false := by
                  apply Bool.eq_false_iff.mpr; intro h
                  obtain ⟨t, ht, hct⟩ := List.any_eq_true.mp h
                  have := List.mem_range.mp ht; simp [beq_false_of_ne (show t ≠ s + 9 by omega)] at hct
                rw [hno]; rfl
              apply winners_singleton_of_unique_rank (by omega) h9le hd3
              intro t hne; change dropScore xs ((s + 3) :: i :: pClean) (s + 6) t = none
              unfold dropScore; simp [hcl3 t, beq_false_of_ne hne]
            have ⟨hwr_rest, hwd_rest⟩ :=
              ih ((s + 6) :: (s + 3) :: i :: pClean) (s + 9) rest3 (by simp at hlen; omega)
                hst_fresh hsr_fresh hsd_rd htail3
            exact ⟨.step hr_w1 (.step hr_w2 (.step hr_w3 hwr_rest)),
                   .step hd_w1 (.step hd_w2 (.step hd_w3 hwd_rest))⟩
      | false =>
        have hcl_f : cleanNineAt xs s = false := by
          apply Bool.eq_false_iff.mpr; intro hc; have := cleanNineAt_imp_window9 hc; rw [hw9] at this; contradiction
        have hnot : isCleanNineUpgradeAt xs i = false := by
          unfold isCleanNineUpgradeAt; simp [hs, hcl_f]
        have hfr := firstRegroupSplit_none_of_noWindow9 hw9
        have ⟨hreg_eq, hdrop_eq⟩ :=
          regroup_drop_rank_eq_cleanSplit_of_noWindow9 k xs pClean i s hsc hsr hsd hs hw9
        have ⟨_, hwr_eq⟩ := winners_eq_of_rank_eq hreg_eq
        have ⟨_, hwd_eq⟩ := winners_eq_of_rank_eq hdrop_eq
        have hrank_carry : (carryNineRule CarryNineParams.default).rank 0 xs pClean i j = some sc := by
          have := (cleanSplit_eq_carry_of_not_cleanNine 0 xs pClean i j hsc hnot).1
          rw [← this]; exact hrank
        have hlt_ext := extRun_lt_len_of_carry_rank hs hw9 hrank_carry
        have hsc' : evalCleanSplitState xs (i :: pClean) j = .fresh := by
          rw [evalCleanSplitState_cons, hsc]; unfold stepCleanSplitState
          simp [hij, hjlen, hs, hw9, hlt_ext]
        have hsr' : evalRegroupState xs (i :: pClean) j = .fresh := by
          rw [evalRegroupState_cons, hsr]; unfold stepRegroupState
          simp [hij, hjlen, hs, hfr, hlt_ext]
        have hsd' : evalDropState xs (i :: pClean) j = .ready j := by
          rw [evalDropState_cons, hsd]; unfold stepDropState
          simp [hij, hjlen, hs, hw9, hlt_ext]
        have ⟨hwr_rest, hwd_rest⟩ :=
          ih (i :: pClean) j rest (by simp at hlen; omega) hsc' hsr' hsd' htail
        exact ⟨.step (hwr_eq.trans hwin) hwr_rest, .step (hwd_eq.trans hwin) hwd_rest⟩

/-- C2 单层切点一致定理：在任意满足 `CleanNineStage` 的段列 `xs` 上，
    `cleanSplitRule`、`regroupRule`、`dropRule` 的局部规范切点行完全相同。 -/
theorem cleanSplit_regroup_drop_stage_eq_of_cleanNine (k : Nat) (xs : List (Seg P))
    (hclean : CleanNineStage xs) {lcClean lcRegroup lcDrop : List Nat}
    (h1 : DeterministicBlocks cleanSplitRule k xs lcClean = true)
    (h2 : DeterministicBlocks regroupRule k xs lcRegroup = true)
    (h3 : DeterministicBlocks dropRule k xs lcDrop = true) :
    lcClean = lcRegroup ∧ lcClean = lcDrop := by
  obtain ⟨t1, rfl, w1⟩ := blocks_walk cleanSplitRule k xs h1
  have ⟨wr, wd⟩ := cleanNineStage_walks_agree k xs hclean rfl rfl rfl w1
  have hr := blocks_of_walk regroupRule k xs wr
  have hd := blocks_of_walk dropRule k xs wd
  exact ⟨unique_local_row regroupRule k xs hr h2, unique_local_row dropRule k xs hd h3⟩

private theorem cleanSplit_regroup_drop_l0_of_runs (dir : CoarseDirPolicy) (base : AltSeq P)
    (hclean : CleanNineStage base.items)
    {rowsC rowsR rowsD : List (List Nat)}
    (rc : Run cleanSplitRule dir 0 (Stage.bottom base) rowsC)
    (rr : Run regroupRule dir 0 (Stage.bottom base) rowsR)
    (rd : Run dropRule dir 0 (Stage.bottom base) rowsD) :
    rowsC[0]? = rowsR[0]? ∧ rowsC[0]? = rowsD[0]? := by
  have hstop_agree : cleanSplitRule.ends 0 base.items [] 0 = [] →
      regroupRule.ends 0 base.items [] 0 = [] ∧ dropRule.ends 0 base.items [] 0 = [] := by
    intro he
    have ⟨wr, wd⟩ := cleanNineStage_walks_agree 0 base.items hclean rfl rfl rfl (.stop he)
    cases wr with | stop her => cases wd with | stop hed => exact ⟨her, hed⟩
  cases rc with
  | top hec =>
    have ⟨her, hed⟩ := hstop_agree hec
    have hr0 : rowsR[0]? = none := by
      cases rr with
      | top _ => rfl
      | next hasc hdet _ => exact (initial_nonempty regroupRule 0 hasc hdet her).elim
    have hd0 : rowsD[0]? = none := by
      cases rd with
      | top _ => rfl
      | next hasc hdet _ => exact (initial_nonempty dropRule 0 hasc hdet hed).elim
    simp [hr0, hd0]
  | next hascC hdetC _ =>
    obtain ⟨tc, hlcC, wc⟩ := blocks_walk cleanSplitRule 0 base.items hdetC
    have hrowC := bottom_ascend_row_eq_lc base dir hascC
    have hlenC := (ascend_info _ _ _ _ hascC).1
    have ⟨wr, wd⟩ := cleanNineStage_walks_agree 0 base.items hclean rfl rfl rfl wc
    constructor
    · cases rr with
      | top her =>
        dsimp only [Stage.bottom] at her
        exfalso
        cases wr with
        | stop => simp [hlcC] at hlenC
        | step hw _ => simp [winners, her] at hw
      | next hascR hdetR _ =>
        have hrowR := bottom_ascend_row_eq_lc base dir hascR
        have heq := unique_local_row regroupRule 0 base.items (blocks_of_walk regroupRule 0 base.items wr) hdetR
        simp [hrowC, hrowR, hlcC, heq]
    · cases rd with
      | top hed =>
        dsimp only [Stage.bottom] at hed
        exfalso
        cases wd with
        | stop => simp [hlcC] at hlenC
        | step hw _ => simp [winners, hed] at hw
      | next hascD hdetD _ =>
        have hrowD := bottom_ascend_row_eq_lc base dir hascD
        have heq := unique_local_row dropRule 0 base.items (blocks_of_walk dropRule 0 base.items wd) hdetD
        simp [hrowC, hrowD, hlcC, heq]

/-- C2 第 0 层一致定理：底层段列 `base.items` 满足 `CleanNineStage`（即凡九段同核皆 `nineAt` 且三组皆成核）时，
    `cleanSplitRule`、`regroupRule`、`dropRule` 规范塔的第 0 层切点行完全相同。 -/
theorem cleanSplit_regroup_drop_l0_eq_of_cleanNine (dir : CoarseDirPolicy) (base : AltSeq P)
    (hclean : CleanNineStage base.items)
    (tClean : LocalCanonicalDecomp cleanSplitRule dir base)
    (tRegroup : LocalCanonicalDecomp regroupRule dir base)
    (tDrop : LocalCanonicalDecomp dropRule dir base) :
    tClean.val.cuts[0]? = tRegroup.val.cuts[0]? ∧
    tClean.val.cuts[0]? = tDrop.val.cuts[0]? :=
  cleanSplit_regroup_drop_l0_of_runs dir base hclean
    (run_of_localCanonical tClean.val tClean.property.2)
    (run_of_localCanonical tRegroup.val tRegroup.property.2)
    (run_of_localCanonical tDrop.val tDrop.property.2)

/-- C2 整塔一致定理：若 `cleanSplitRule` 规范塔的每个已完成层及塔顶均满足 `CleanNineStage`，
    则 `cleanSplitRule`、`regroupRule`、`dropRule` 三座规范塔的完整切点表逐层完全相同。 -/
theorem cleanSplit_regroup_drop_tower_eq_of_cleanNine (dir : CoarseDirPolicy) (base : AltSeq P)
    (tClean : LocalCanonicalDecomp cleanSplitRule dir base)
    (tRegroup : LocalCanonicalDecomp regroupRule dir base)
    (tDrop : LocalCanonicalDecomp dropRule dir base)
    {levels : List (Stage P × List Nat)} {top : Stage P}
    (hstages : tClean.val.stages? = some (levels, top))
    (hclean_lv : ∀ entry ∈ levels, CleanNineStage entry.1.items)
    (hclean_top : CleanNineStage top.items) :
    tClean.val.cuts = tRegroup.val.cuts ∧ tClean.val.cuts = tDrop.val.cuts := by
  have rc := run_of_localCanonical tClean.val tClean.property.2
  have rr := run_of_localCanonical tRegroup.val tRegroup.property.2
  have rd := run_of_localCanonical tDrop.val tDrop.property.2
  have hgen : ∀ (k : Nat) (s : Stage P) (rowsC rowsR rowsD : List (List Nat))
      (lv : List (Stage P × List Nat)) (tp : Stage P),
      realize dir s rowsC = some (lv, tp) →
      (∀ entry ∈ lv, CleanNineStage entry.1.items) →
      CleanNineStage tp.items →
      Run cleanSplitRule dir k s rowsC →
      Run regroupRule dir k s rowsR →
      Run dropRule dir k s rowsD →
      rowsC = rowsR ∧ rowsC = rowsD := by
    intro k s rowsC rowsR rowsD lv tp hreal hlv htp rc' rr' rd'
    induction rc' generalizing rowsR rowsD lv with
    | @top k s hec =>
      simp [realize] at hreal
      obtain ⟨rfl, rfl⟩ := hreal
      have ⟨wr, wd⟩ := cleanNineStage_walks_agree k s.items htp rfl rfl rfl (.stop hec)
      cases wr with | stop her =>
      cases wd with | stop hed =>
      have hr : rowsR = [] := by
        cases rr' with
        | top _ => rfl
        | next hasc hdet _ => exact (initial_nonempty regroupRule k hasc hdet her).elim
      have hd : rowsD = [] := by
        cases rd' with
        | top _ => rfl
        | next hasc hdet _ => exact (initial_nonempty dropRule k hasc hdet hed).elim
      exact ⟨hr.symm, hd.symm⟩
    | @next k s rowC tailC lcC upC hascC hdetC hrunC ih =>
      cases hreal_t : realize dir upC tailC with
      | none => simp [realize, hascC, hreal_t] at hreal
      | some pair =>
        obtain ⟨lv', tp'⟩ := pair
        simp [realize, hascC, hreal_t] at hreal
        obtain ⟨rfl, rfl⟩ := hreal
        have hcs : CleanNineStage s.items := hlv (s, lcC) (List.mem_cons_self ..)
        obtain ⟨tc, hlcC_eq, wc⟩ := blocks_walk cleanSplitRule k s.items hdetC
        have hlenC := (ascend_info s rowC lcC upC hascC).1
        have ⟨wr, wd⟩ := cleanNineStage_walks_agree k s.items hcs rfl rfl rfl wc
        have hr_step : ∃ (tailR : List (List Nat)), rowsR = rowC :: tailR ∧ Run regroupRule dir (k + 1) upC tailR := by
          cases rr' with
          | top her =>
            exfalso; cases wr with
            | stop => simp [hlcC_eq] at hlenC
            | step hw _ => simp [winners, her] at hw
          | @next _ _ rowR tailR lcR upR hascR hdetR hrunR =>
            have hlc_eq : lcC = lcR := by
              rw [hlcC_eq]
              exact unique_local_row regroupRule k s.items (blocks_of_walk regroupRule k s.items wr) hdetR
            have hrow_eq : rowR = rowC := by
              have h1 := (ascend_info s rowR lcR upR hascR).2
              have h2 := (ascend_info s rowC lcC upC hascC).2
              rw [h1, h2, hlc_eq]
            subst hrow_eq
            rw [hascC] at hascR; simp at hascR
            obtain ⟨_, hup_eq⟩ := hascR; subst hup_eq
            exact ⟨tailR, rfl, hrunR⟩
        have hd_step : ∃ (tailD : List (List Nat)), rowsD = rowC :: tailD ∧ Run dropRule dir (k + 1) upC tailD := by
          cases rd' with
          | top hed =>
            exfalso; cases wd with
            | stop => simp [hlcC_eq] at hlenC
            | step hw _ => simp [winners, hed] at hw
          | @next _ _ rowD tailD lcD upD hascD hdetD hrunD =>
            have hlc_eq : lcC = lcD := by
              rw [hlcC_eq]
              exact unique_local_row dropRule k s.items (blocks_of_walk dropRule k s.items wd) hdetD
            have hrow_eq : rowD = rowC := by
              have h1 := (ascend_info s rowD lcD upD hascD).2
              have h2 := (ascend_info s rowC lcC upC hascC).2
              rw [h1, h2, hlc_eq]
            subst hrow_eq
            rw [hascC] at hascD; simp at hascD
            obtain ⟨_, hup_eq⟩ := hascD; subst hup_eq
            exact ⟨tailD, rfl, hrunD⟩
        obtain ⟨tailR, rfl, hrunR⟩ := hr_step
        obtain ⟨tailD, rfl, hrunD⟩ := hd_step
        have ⟨heqR, heqD⟩ := ih tailR tailD lv' hreal_t
          (fun e he => hlv e (List.mem_cons_of_mem _ he)) hrunR hrunD
        exact ⟨congrArg (rowC :: ·) heqR, congrArg (rowC :: ·) heqD⟩
  exact hgen 0 (Stage.bottom base) tClean.val.cuts tRegroup.val.cuts tDrop.val.cuts levels top
    hstages hclean_lv hclean_top rc rr rd

end PartC2

/-! ## C3：三分后上层必然成核，以及底层 `Zigzag` 上 `nineAt` 与中组成核的自动性 -/

section PartC3

variable {P : Type u} [LinearOrder P]

private theorem hullInterval_contains_init (a : Bar P) (bs : List (Bar P)) :
    (hullInterval a bs).contains a := by
  induction bs generalizing a with
  | nil => exact ⟨le_refl _, le_refl _⟩
  | cons b tail ih =>
    simp only [hullInterval, List.foldl_cons]
    have h1 := ih ⟨min a.lo b.lo, max a.hi b.hi,
      le_trans (min_le_left _ _) (le_trans a.ordered (le_max_left _ _))⟩
    exact ⟨le_trans h1.1 (min_le_left _ _), le_trans (le_max_left _ _) h1.2⟩

private theorem hullInterval_contains_mem (a : Bar P) (bs : List (Bar P)) {b : Bar P}
    (hb : b ∈ bs) : (hullInterval a bs).contains b := by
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

private theorem hullInterval_hi_le_of_all {a : Bar P} {bs : List (Bar P)} {p : P}
    (ha : a.hi ≤ p) (hbs : ∀ b ∈ bs, b.hi ≤ p) : (hullInterval a bs).hi ≤ p := by
  induction bs generalizing a with
  | nil => exact ha
  | cons b tail ih =>
    simp only [hullInterval, List.foldl_cons]
    apply ih (max_le ha (hbs b (List.mem_cons_self ..)))
    intro x hx; exact hbs x (List.mem_cons_of_mem _ hx)

private theorem hullInterval_ge_lo_of_all {a : Bar P} {bs : List (Bar P)} {p : P}
    (ha : p ≤ a.lo) (hbs : ∀ b ∈ bs, p ≤ b.lo) : p ≤ (hullInterval a bs).lo := by
  induction bs generalizing a with
  | nil => exact ha
  | cons b tail ih =>
    simp only [hullInterval, List.foldl_cons]
    apply ih (le_min ha (hbs b (List.mem_cons_self ..)))
    intro x hx; exact hbs x (List.mem_cons_of_mem _ hx)

private theorem coarsen_contains_mem {xs : List (Seg P)} {i j : Nat} {dir : CoarseDirPolicy} {g : Seg P}
    (hc : BlockRule.coarsen xs i j dir = some g) {k : Nat} (hk1 : i ≤ k) (hk2 : k < j)
    (hklen : k < xs.length) :
    g.range.contains (xs[k]'hklen).range := by
  unfold BlockRule.coarsen at hc
  split at hc
  · rename_i hbd
    cases hex : xs.extract i j with
    | nil => simp [hex] at hc
    | cons a tail =>
      simp only [hex, Option.some.injEq] at hc
      subst hc
      have hmem : xs[k]'hklen ∈ a :: tail := by
        rw [← hex]
        have hlen : (xs.extract i j).length = j - i := by simp [List.extract]; omega
        have hidx : k - i < (xs.extract i j).length := by omega
        have hget : (xs.extract i j)[k - i]'hidx = xs[k]'hklen := by
          simp only [List.extract, List.getElem_take, List.getElem_drop]
          congr 1; omega
        rw [← hget]; exact List.getElem_mem hidx
      rcases List.mem_cons.mp hmem with h_eq | htl
      · rw [h_eq]; exact hullInterval_contains_init a.range (tail.map Seg.range)
      · exact hullInterval_contains_mem a.range (tail.map Seg.range) (List.mem_map_of_mem htl)
  · contradiction

private theorem coarsen_contains_sub {xs : List (Seg P)} {i s j : Nat} {dir1 dir2 : CoarseDirPolicy}
    {gBig gSmall : Seg P}
    (hBig : BlockRule.coarsen xs i j dir1 = some gBig)
    (hSmall : BlockRule.coarsen xs s j dir2 = some gSmall)
    (his : i ≤ s) :
    gBig.range.contains gSmall.range := by
  unfold BlockRule.coarsen at hSmall
  split at hSmall
  · rename_i hbd
    cases hex : xs.extract s j with
    | nil => simp [hex] at hSmall
    | cons a tail =>
      simp only [hex, Option.some.injEq] at hSmall
      subst hSmall
      have hmem_in : ∀ seg ∈ a :: tail, gBig.range.contains seg.range := by
        intro seg hseg
        rw [← hex] at hseg
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hseg
        have hlen : (xs.extract s j).length = j - s := by simp [List.extract]; omega
        have hsm : s + m < xs.length := by omega
        have hget : (xs.extract s j)[m]'hm = xs[s + m]'hsm := by
          simp only [List.extract, List.getElem_take, List.getElem_drop]
        rw [hget]
        exact coarsen_contains_mem hBig (by omega) (by omega) hsm
      have ha_c := hmem_in a (List.mem_cons_self ..)
      have htl_c : ∀ b ∈ tail.map Seg.range, gBig.range.contains b := by
        intro b hb
        obtain ⟨seg, hseg, rfl⟩ := List.mem_map.mp hb
        exact hmem_in seg (List.mem_cons_of_mem _ hseg)
      exact ⟨hullInterval_ge_lo_of_all ha_c.1 (fun b hb => (htl_c b hb).1),
             hullInterval_hi_le_of_all ha_c.2 (fun b hb => (htl_c b hb).2)⟩
  · contradiction

private theorem coarsen_range_indep_dir (xs : List (Seg P)) (i j : Nat) (d1 d2 : CoarseDirPolicy)
    {g1 g2 : Seg P} (h1 : BlockRule.coarsen xs i j d1 = some g1)
    (h2 : BlockRule.coarsen xs i j d2 = some g2) : g1.range = g2.range := by
  unfold BlockRule.coarsen at h1 h2
  split at h1
  · rename_i hbd
    simp [hbd] at h2
    cases hex : xs.extract i j with
    | nil => simp [hex] at h1
    | cons a tail =>
      simp only [hex, Option.some.injEq] at h1 h2
      rw [← h1, ← h2]
  · contradiction

private theorem window?_len3_isSome {xs : List (Seg P)} {m : Nat} {g1 g2 g3 : Seg P}
    (hmlen : m + 3 ≤ xs.length)
    (hex : xs.extract m (m + 3) = [g1, g2, g3])
    (hseed : (seedBounds g1 g2 g3).1 ≤ (seedBounds g1 g2 g3).2) :
    (Center.window? xs m (m + 3)).isSome = true := by
  unfold Center.window?
  simp only [show ¬ (m + 3 > xs.length) by omega, ↓reduceIte, hex]
  rw [dite_eq_left hseed]
  have hempty : ∀ seg ∈ ([] : List (Seg P)),
      overlaps (⟨(seedBounds g1 g2 g3).1, (seedBounds g1 g2 g3).2, hseed⟩ : Bar P) seg.range := by simp
  rw [dite_eq_left hempty]; rfl

/-- C3 核心定理：在任意段列（不限层深、不限共端，允许前导段 `i ≤ s`）上，
    只要 `cleanNineAt xs s = true`（事实上仅需 `nineAt xs s = true`），
    将三分的三块 `[i, s+3)`、`[s+3, s+6)`、`[s+6, s+9)` 粗化为上层三段 `[g1, g2, g3]` 后，
    它们必然在上一层成核（`Center.CanSeedCenter [g1, g2, g3] 0 = true` 且
    `(Center.window? [g1, g2, g3] 0 3).isSome = true`）。 -/
theorem cleanNine_coarsen_upper_seeds (xs : List (Seg P)) {i s : Nat} (his : i ≤ s)
    (hclean : cleanNineAt xs s = true) (dir : CoarseDirPolicy) :
    ∃ g1 g2 g3 : Seg P,
      BlockRule.coarsen xs i (s + 3) dir = some g1 ∧
      BlockRule.coarsen xs (s + 3) (s + 6) dir = some g2 ∧
      BlockRule.coarsen xs (s + 6) (s + 9) dir = some g3 ∧
      Center.CanSeedCenter [g1, g2, g3] 0 = true ∧
      (Center.window? [g1, g2, g3] 0 3).isSome = true := by
  have hna := cleanNineAt_imp_nineAt hclean
  unfold nineAt at hna
  obtain ⟨hw9, hov_m⟩ := Bool.and_eq_true_iff.mp hna
  obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp hw9
  have h9le : s + 9 ≤ xs.length := (window?_le_len hz9).2
  obtain ⟨a, ha⟩ := coarsen_exists xs .firstSegment (show s < s + 3 by omega) (by omega)
  obtain ⟨b, hb⟩ := coarsen_exists xs .firstSegment (show s + 3 < s + 6 by omega) (by omega)
  obtain ⟨c, hc⟩ := coarsen_exists xs .firstSegment (show s + 6 < s + 9 by omega) h9le
  simp only [ha, hb, hc, decide_eq_true_eq] at hov_m
  obtain ⟨g1, hg1⟩ := coarsen_exists xs dir (show i < s + 3 by omega) (by omega)
  obtain ⟨g2, hg2⟩ := coarsen_exists xs dir (show s + 3 < s + 6 by omega) (by omega)
  obtain ⟨g3, hg3⟩ := coarsen_exists xs dir (show s + 6 < s + 9 by omega) h9le
  have hg1_sup : g1.range.contains a.range := coarsen_contains_sub hg1 ha his
  have hg2_eq : g2.range = b.range := coarsen_range_indep_dir xs (s + 3) (s + 6) dir .firstSegment hg2 hb
  have hg3_eq : g3.range = c.range := coarsen_range_indep_dir xs (s + 6) (s + 9) dir .firstSegment hg3 hc
  have hseed : (seedBounds g1 g2 g3).1 ≤ (seedBounds g1 g2 g3).2 := by
    simp only [overlapsList, List.foldl_cons, List.foldl_nil] at hov_m
    simp only [seedBounds, hg2_eq, hg3_eq]
    have hlo : max (max g1.range.lo b.range.lo) c.range.lo ≤ max (max a.range.lo b.range.lo) c.range.lo :=
      max_le_max_right c.range.lo (max_le_max_right b.range.lo hg1_sup.1)
    have hhi : min (min a.range.hi b.range.hi) c.range.hi ≤ min (min g1.range.hi b.range.hi) c.range.hi :=
      min_le_min_right c.range.hi (min_le_min_right b.range.hi hg1_sup.2)
    exact le_trans hlo (le_trans hov_m hhi)
  refine ⟨g1, g2, g3, hg1, hg2, hg3, ?_, ?_⟩
  · unfold Center.CanSeedCenter; simp [hseed]
  · exact window?_len3_isSome (by simp) rfl hseed

/-- C3 提升至 `Stage.ascend`：只要本层上升的局部切点行包含洁净三分四切点
    `lc[m] = i, lc[m+1] = s+3, lc[m+2] = s+6, lc[m+3] = s+9`（`i ≤ s`），
    所得上层段列 `up.items` 在下标 `m` 处必成核。 -/
theorem cleanNine_ascend_upper_seeds (st : Stage P) (dir : CoarseDirPolicy)
    {row lc : List Nat} {up : Stage P} {m i s : Nat}
    (hasc : st.ascend dir row = some (lc, up))
    (hm3 : m + 3 < lc.length)
    (hi : lc[m]'(by omega) = i)
    (h1 : lc[m + 1]'(by omega) = s + 3)
    (h2 : lc[m + 2]'(by omega) = s + 6)
    (h3 : lc[m + 3]'hm3 = s + 9)
    (his : i ≤ s)
    (hclean : cleanNineAt st.items s = true) :
    Center.CanSeedCenter up.items m = true ∧
    (Center.window? up.items m (m + 3)).isSome = true := by
  obtain ⟨g1, g2, g3, hg1, hg2, hg3, hcs, hw3⟩ :=
    cleanNine_coarsen_upper_seeds st.items his hclean dir
  unfold Stage.ascend at hasc
  split at hasc
  · contradiction
  · cases hmap : ((row.map (fun j => st.raw.idxOf j)).zip (row.map (fun j => st.raw.idxOf j)).tail).mapM
      (fun p => BlockRule.coarsen st.items p.1 p.2 dir) with
    | none => simp [hmap] at hasc
    | some bs =>
      simp only [Option.bind_eq_bind, hmap, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hasc
      obtain ⟨hlc_eq, hup_eq⟩ := hasc
      rw [hlc_eq] at hmap
      subst hup_eq
      have hmap_get : ∀ {α β : Type _} {f : α → Option β} {xs : List α} {ys : List β},
          xs.mapM f = some ys →
          ∃ hlen : ys.length = xs.length, ∀ idx (hidx : idx < xs.length),
            f (xs[idx]'hidx) = some (ys[idx]'(hlen ▸ hidx)) := by
        intro α β f xs
        induction xs with
        | nil =>
          intro ys h; simp [List.mapM_nil] at h; subst h; exact ⟨rfl, fun _ h => by simp at h⟩
        | cons x xs ih =>
          intro ys h
          simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
          obtain ⟨y, hy, ys', hys', rfl⟩ := h
          obtain ⟨hl, hall⟩ := ih hys'
          refine ⟨by simp [hl], fun idx hidx => ?_⟩
          cases idx with
          | zero => simpa using hy
          | succ n => simpa using hall n (by simp at hidx; omega)
      obtain ⟨hbs_len, hbs_get⟩ := hmap_get hmap
      have hzlen : (lc.zip lc.tail).length = lc.length - 1 := by
        simp [List.length_zip, List.length_tail]
      have hm_lt : m < (lc.zip lc.tail).length := by omega
      have hm1_lt : m + 1 < (lc.zip lc.tail).length := by omega
      have hm2_lt : m + 2 < (lc.zip lc.tail).length := by omega
      have hb0 : bs[m]'(by omega) = g1 := by
        have h := hbs_get m hm_lt
        simp only [List.getElem_zip, List.getElem_tail, hi, h1] at h
        rw [hg1] at h; exact (Option.some.inj h).symm
      have hb1 : bs[m + 1]'(by omega) = g2 := by
        have h := hbs_get (m + 1) hm1_lt
        simp only [List.getElem_zip, List.getElem_tail, h1, h2] at h
        rw [hg2] at h; exact (Option.some.inj h).symm
      have hb2 : bs[m + 2]'(by omega) = g3 := by
        have h := hbs_get (m + 2) hm2_lt
        simp only [List.getElem_zip, List.getElem_tail, h2, h3] at h
        rw [hg3] at h; exact (Option.some.inj h).symm
      have hcs_up : Center.CanSeedCenter bs m = true := by
        unfold Center.CanSeedCenter at hcs ⊢
        rw [List.getElem?_eq_getElem (show m < bs.length by omega),
            List.getElem?_eq_getElem (show m + 1 < bs.length by omega),
            List.getElem?_eq_getElem (show m + 2 < bs.length by omega),
            hb0, hb1, hb2]
        simpa using hcs
      have hex_up : bs.extract m (m + 3) = [g1, g2, g3] := by
        apply List.ext_getElem
        · simp [List.extract]; omega
        · intro idx hi1 hi2
          simp only [List.extract, List.getElem_take, List.getElem_drop]
          rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by simp at hi2; omega) with rfl | rfl | rfl
          · simpa using hb0
          · simpa using hb1
          · simpa using hb2
      have hw3_up : (Center.window? bs m (m + 3)).isSome = true := by
        have hseed : (seedBounds g1 g2 g3).1 ≤ (seedBounds g1 g2 g3).2 := by
          unfold Center.CanSeedCenter at hcs; simpa using hcs
        exact window?_len3_isSome (by omega) hex_up hseed
      exact ⟨hcs_up, hw3_up⟩

private theorem zigzag_adj_eq (z : Zigzag P) {k : Nat} (hk : k + 1 < z.val.items.length) :
    (z.val.items[k]'(by omega)).zigEnd = (z.val.items[k + 1]'hk).zigStart := by
  have hk' : k < (z.val.items.zip z.val.items.tail).length := by
    simp [List.length_zip, List.length_tail]; omega
  have hmem := List.getElem_mem hk'
  have hget : (z.val.items.zip z.val.items.tail)[k]'hk' =
      (z.val.items[k]'(by omega), z.val.items[k + 1]'hk) := by
    simp [List.getElem_zip, List.getElem_tail]
  rw [hget] at hmem
  exact z.property _ hmem

private theorem zigEnd_mem_range (s : Seg P) : s.range.lo ≤ s.zigEnd ∧ s.zigEnd ≤ s.range.hi := by
  cases h : s.dir <;> simp [Seg.zigEnd, h, s.range.ordered]

private theorem zigStart_mem_range (s : Seg P) : s.range.lo ≤ s.zigStart ∧ s.zigStart ≤ s.range.hi := by
  cases h : s.dir <;> simp [Seg.zigStart, h, s.range.ordered]

private theorem clamp_mem_of_overlaps {core r : Bar P} {x : P}
    (hx1 : r.lo ≤ x) (hx2 : x ≤ r.hi) (hov : overlaps core r) :
    r.lo ≤ max core.lo (min core.hi x) ∧ max core.lo (min core.hi x) ≤ r.hi := by
  have h1 : core.lo ≤ r.hi := le_trans (le_max_left _ _) (le_trans hov (min_le_right _ _))
  have h2 : r.lo ≤ core.hi := le_trans (le_max_right _ _) (le_trans hov (min_le_left _ _))
  exact ⟨le_trans (le_min h2 hx1) (le_max_right _ _), max_le h1 (le_trans (min_le_right _ _) hx2)⟩

/-- C3 底层自动性定理 1：在交替共端的底层 `Zigzag P` 上，只要从 `s` 起的九段同核窗口成立，
    主干升级条件 `nineAt z.val.items s`（即三个三段凸包有公共交）自动成立。 -/
theorem zigzag_window9_imp_nineAt (z : Zigzag P) {s : Nat}
    (hw9 : (Center.window? z.val.items s (s + 9)).isSome = true) :
    nineAt z.val.items s = true := by
  obtain ⟨w9, hw9'⟩ := Option.isSome_iff_exists.mp hw9
  have hwf := win_fields hw9'
  have h9le : s + 9 ≤ z.val.items.length := hwf.2.2
  have hex : z.val.items.extract s (s + 9) = w9.a :: w9.b :: w9.c :: w9.more := hwf.1
  have hget_ext : ∀ (m : Nat) (hm : m < 9),
      (z.val.items.extract s (s + 9))[m]'(by simp [List.extract]; omega) =
        z.val.items[s + m]'(by omega) := by
    intro m hm; simp [List.extract]
  have h0_eq : z.val.items[s]'(by omega) = w9.a := by
    have := hget_ext 0 (by omega); simp only [hex, Nat.add_zero] at this; exact this.symm
  have hov_at : ∀ m (_ : 3 ≤ m) (hm2 : m < 9), overlaps w9.core (z.val.items[s + m]'(by omega)).range := by
    intro m hm1 hm2
    have hmlen : w9.more.length = 6 := by
      have := congrArg List.length hex
      simp only [List.extract, List.length_take, List.length_drop, List.length_cons] at this
      omega
    have hmem : z.val.items[s + m]'(by omega) ∈ w9.more := by
      have hidx : m - 3 < w9.more.length := by omega
      have hgetq : (z.val.items.extract s (s + 9))[m]? = some (z.val.items[s + m]'(by omega)) := by
        rw [List.getElem?_eq_getElem (by simp [List.extract]; omega), hget_ext m hm2]
      rw [hex] at hgetq
      have hcons : (w9.a :: w9.b :: w9.c :: w9.more)[m]? = some (w9.more[m - 3]'hidx) := by
        have hm3 : m = (m - 3) + 3 := by omega
        conv_lhs => rw [hm3]
        simp only [List.getElem?_cons_succ, List.getElem?_eq_getElem hidx]
      rw [hcons, Option.some.injEq] at hgetq
      rw [← hgetq]; exact List.getElem_mem hidx
    exact w9.extension _ hmem
  obtain ⟨g0, hg0⟩ := coarsen_exists z.val.items .firstSegment (show s < s + 3 by omega) (by omega)
  obtain ⟨g1, hg1⟩ := coarsen_exists z.val.items .firstSegment (show s + 3 < s + 6 by omega) (by omega)
  obtain ⟨g2, hg2⟩ := coarsen_exists z.val.items .firstSegment (show s + 6 < s + 9 by omega) h9le
  set x := (z.val.items[s + 5]'(by omega)).zigEnd
  have hx_eq : x = (z.val.items[s + 6]'(by omega)).zigStart := zigzag_adj_eq z (by omega)
  set p := max w9.core.lo (min w9.core.hi x)
  have hp_core : w9.core.lo ≤ p ∧ p ≤ w9.core.hi :=
    ⟨le_max_left _ _, max_le w9.core.ordered (min_le_left _ _)⟩
  have hg0_p : g0.range.lo ≤ p ∧ p ≤ g0.range.hi := by
    have ha_c := coarsen_contains_mem hg0 (k := s) (le_refl s) (by omega) (by omega)
    rw [h0_eq] at ha_c
    have hcore_in_a : w9.a.range.lo ≤ w9.core.lo ∧ w9.core.hi ≤ w9.a.range.hi :=
      ⟨le_trans (le_max_left _ _) (le_max_left _ _), le_trans (min_le_left _ _) (min_le_left _ _)⟩
    exact ⟨le_trans ha_c.1 (le_trans hcore_in_a.1 hp_core.1),
           le_trans hp_core.2 (le_trans hcore_in_a.2 ha_c.2)⟩
  have hg1_p : g1.range.lo ≤ p ∧ p ≤ g1.range.hi := by
    have h5_p := clamp_mem_of_overlaps (zigEnd_mem_range _).1 (zigEnd_mem_range _).2 (hov_at 5 (by omega) (by omega))
    have h5_c := coarsen_contains_mem hg1 (k := s + 5) (by omega) (by omega) (by omega)
    exact ⟨le_trans h5_c.1 h5_p.1, le_trans h5_p.2 h5_c.2⟩
  have hg2_p : g2.range.lo ≤ p ∧ p ≤ g2.range.hi := by
    have h6_mem := zigStart_mem_range (z.val.items[s + 6]'(by omega))
    rw [← hx_eq] at h6_mem
    have h6_p := clamp_mem_of_overlaps h6_mem.1 h6_mem.2 (hov_at 6 (by omega) (by omega))
    have h6_c := coarsen_contains_mem hg2 (k := s + 6) (by omega) (by omega) (by omega)
    exact ⟨le_trans h6_c.1 h6_p.1, le_trans h6_p.2 h6_c.2⟩
  unfold nineAt
  simp only [hw9, Bool.true_and, hg0, hg1, hg2, overlapsList, List.foldl_cons, List.foldl_nil]
  exact decide_eq_true
    (le_trans (max_le (max_le hg0_p.1 hg1_p.1) hg2_p.1) (le_min (le_min hg0_p.2 hg1_p.2) hg2_p.2))

/-- C3 底层自动性定理 2：在交替共端的底层 `Zigzag P` 上，九段同核窗口自动蕴含中组 `s + 3` 成核
    （从而底层九段延伸中只有末组 `s + 6` 可能不成核）。 -/
theorem zigzag_window9_imp_mid_seed (z : Zigzag P) {s : Nat}
    (hw9 : (Center.window? z.val.items s (s + 9)).isSome = true) :
    Center.CanSeedCenter z.val.items (s + 3) = true := by
  obtain ⟨w9, hw9'⟩ := Option.isSome_iff_exists.mp hw9
  have hwf := win_fields hw9'
  have h9le : s + 9 ≤ z.val.items.length := hwf.2.2
  have hex : z.val.items.extract s (s + 9) = w9.a :: w9.b :: w9.c :: w9.more := hwf.1
  have hget_ext : ∀ (m : Nat) (hm : m < 9),
      (z.val.items.extract s (s + 9))[m]'(by simp [List.extract]; omega) =
        z.val.items[s + m]'(by omega) := by
    intro m hm; simp [List.extract]
  have h2_eq : z.val.items[s + 2]'(by omega) = w9.c := by
    have := hget_ext 2 (by omega); simp only [hex] at this; exact this.symm
  have hov5 : overlaps w9.core (z.val.items[s + 5]'(by omega)).range := by
    have hmlen : w9.more.length = 6 := by
      have := congrArg List.length hex
      simp only [List.extract, List.length_take, List.length_drop, List.length_cons] at this
      omega
    have hmem : z.val.items[s + 5]'(by omega) ∈ w9.more := by
      have hget := hget_ext 5 (by omega)
      rw [← hget]
      have hcons : (w9.a :: w9.b :: w9.c :: w9.more)[5]'(by simp [hmlen]) = w9.more[2]'(by omega) := rfl
      have hmem' : (z.val.items.extract s (s + 9))[5]'(by simp [List.extract]; omega) = w9.more[2]'(by omega) := by
        simpa only [hex] using hcons
      rw [hmem']; exact List.getElem_mem _
    exact w9.extension _ hmem
  set s2 := z.val.items[s + 2]'(by omega)
  set s3 := z.val.items[s + 3]'(by omega)
  set s4 := z.val.items[s + 4]'(by omega)
  set s5 := z.val.items[s + 5]'(by omega)
  have hd23 : s2.dir ≠ s3.dir := (List.isChain_iff_getElem.mp z.val.alternating) (s + 2) (by omega)
  have hd34 : s3.dir ≠ s4.dir := (List.isChain_iff_getElem.mp z.val.alternating) (s + 3) (by omega)
  have hd45 : s4.dir ≠ s5.dir := (List.isChain_iff_getElem.mp z.val.alternating) (s + 4) (by omega)
  have he23 : s2.zigEnd = s3.zigStart := zigzag_adj_eq z (by omega)
  have he34 : s3.zigEnd = s4.zigStart := zigzag_adj_eq z (by omega)
  have he45 : s4.zigEnd = s5.zigStart := zigzag_adj_eq z (by omega)
  have h5_lo : s5.range.lo ≤ w9.core.hi := le_trans (le_max_right _ _) (le_trans hov5 (min_le_left _ _))
  have h5_hi : w9.core.lo ≤ s5.range.hi := le_trans (le_max_left _ _) (le_trans hov5 (min_le_right _ _))
  have hcore_hi_le_s2 : w9.core.hi ≤ s2.range.hi := by
    rw [show s2 = w9.c from h2_eq]; exact min_le_right _ _
  have hcore_lo_ge_s2 : s2.range.lo ≤ w9.core.lo := by
    rw [show s2 = w9.c from h2_eq]; exact le_max_right _ _
  have hseed3 : (seedBounds s3 s4 s5).1 ≤ (seedBounds s3 s4 s5).2 := by
    simp only [seedBounds, max_le_iff, le_min_iff]
    cases hd2 : s2.dir <;> cases hd3 : s3.dir <;> cases hd4 : s4.dir <;> cases hd5 : s5.dir
    all_goals try exact (hd23 (hd2.trans hd3.symm)).elim
    all_goals try exact (hd34 (hd3.trans hd4.symm)).elim
    all_goals try exact (hd45 (hd4.trans hd5.symm)).elim
    · simp only [Seg.zigEnd, Seg.zigStart, hd2, hd3, hd4, hd5] at he23 he34 he45
      have h33 : s3.range.lo ≤ s3.range.hi := s3.range.ordered
      have h34 : s3.range.lo ≤ s4.range.hi := he34 ▸ s4.range.ordered
      have h35 : s3.range.lo ≤ s5.range.hi := he45 ▸ h34
      have h43 : s4.range.lo ≤ s3.range.hi := he34.symm ▸ s3.range.ordered
      have h44 : s4.range.lo ≤ s4.range.hi := s4.range.ordered
      have h45 : s4.range.lo ≤ s5.range.hi := he45 ▸ s4.range.ordered
      have h53 : s5.range.lo ≤ s3.range.hi := he23 ▸ le_trans h5_lo hcore_hi_le_s2
      have h54 : s5.range.lo ≤ s4.range.hi := he45.symm ▸ s5.range.ordered
      have h55 : s5.range.lo ≤ s5.range.hi := s5.range.ordered
      exact ⟨⟨⟨⟨h33, h43⟩, h53⟩, ⟨⟨h34, h44⟩, h54⟩⟩, ⟨⟨h35, h45⟩, h55⟩⟩
    · simp only [Seg.zigEnd, Seg.zigStart, hd2, hd3, hd4, hd5] at he23 he34 he45
      have h33 : s3.range.lo ≤ s3.range.hi := s3.range.ordered
      have h34 : s3.range.lo ≤ s4.range.hi := he34.symm ▸ s3.range.ordered
      have h35 : s3.range.lo ≤ s5.range.hi := he23 ▸ le_trans hcore_lo_ge_s2 h5_hi
      have h43 : s4.range.lo ≤ s3.range.hi := he34 ▸ s4.range.ordered
      have h44 : s4.range.lo ≤ s4.range.hi := s4.range.ordered
      have h45 : s4.range.lo ≤ s5.range.hi := he45 ▸ s5.range.ordered
      have h53 : s5.range.lo ≤ s3.range.hi := he45.symm ▸ h43
      have h54 : s5.range.lo ≤ s4.range.hi := he45.symm ▸ s4.range.ordered
      have h55 : s5.range.lo ≤ s5.range.hi := s5.range.ordered
      exact ⟨⟨⟨⟨h33, h43⟩, h53⟩, ⟨⟨h34, h44⟩, h54⟩⟩, ⟨⟨h35, h45⟩, h55⟩⟩
  unfold Center.CanSeedCenter
  rw [List.getElem?_eq_getElem (show s + 3 < z.val.items.length by omega),
      List.getElem?_eq_getElem (show s + 3 + 1 < z.val.items.length by omega),
      List.getElem?_eq_getElem (show s + 3 + 2 < z.val.items.length by omega)]
  exact decide_eq_true hseed3

end PartC3

/-! ## C4：底层 `Zigzag` 上第 1 层分歧的全价域精确最短下界（`length ≤ 12` 恒无第 1 层切点） -/

section PartC4LowerBound

variable {P : Type u} [LinearOrder P]

private theorem earlyTimingPullback_false_of_le3 (xs : List (Seg P)) (i : Nat) :
    earlyTimingPullback xs i (i + 3) = false := by
  apply Bool.eq_false_iff.mpr; intro hpb
  unfold earlyTimingPullback at hpb; dsimp only at hpb
  obtain ⟨extra, _, hmatch⟩ := List.any_eq_true.mp hpb
  cases hz : Center.window? (xs.take (i + 3)) i (i + 3 + extra) with
  | none => simp [hz] at hmatch
  | some z =>
    simp only [hz] at hmatch
    have hz_start : z.start = i := by
      unfold Center.window? at hz; repeat' (first | split at hz | contradiction)
      simp at hz; subst z; rfl
    have hz_stop : i + 3 ≤ z.stop := by
      unfold Center.stop Center.cover; rw [hz_start]; simp
    cases hu : z.departureIndex? .up (xs.take (i + 3)) with
    | some _ =>
      obtain ⟨_, hget, _⟩ := departureIndex?_up_at_stop hu
      have : (xs.take (i + 3))[z.stop]? = none := List.getElem?_eq_none (by simp; omega)
      rw [this] at hget; contradiction
    | none =>
      cases hd : z.departureIndex? .down (xs.take (i + 3)) with
      | none => simp [hu, hd] at hmatch
      | some _ =>
        obtain ⟨_, hget, _⟩ := departureIndex?_down_at_stop hd
        have : (xs.take (i + 3))[z.stop]? = none := List.getElem?_eq_none (by simp; omega)
        rw [this] at hget; contradiction

private theorem carryNine_no_len3_at_end {xs : List (Seg P)} {past : List Nat} {i sc : Nat}
    (hlen : i + 3 = xs.length) :
    (carryNineRule CarryNineParams.default).rank 0 xs past i (i + 3) ≠ some sc := by
  intro hr
  change carryScore CarryNineParams.default xs past i (i + 3) = some sc at hr
  unfold carryScore at hr
  cases hc : carryClass CarryNineParams.default xs past i (i + 3) with
  | none => simp [hc] at hr
  | some _ =>
    have he' : (EntryPolicy.mayIncludeFirst == EntryPolicy.requireEntry) = false := rfl
    have ht' : (TimingPolicy.coreBroken == TimingPolicy.seeded) = false := rfl
    unfold carryClass carrySeed? carryStart CarryNineParams.default CarryNineParams.carryBound nineEnd? at hc
    simp only [Option.bind_eq_bind, he', ht', Bool.false_eq_true, ↓reduceIte] at hc
    cases hs : firstSeedFrom xs i with
    | none => simp [hs] at hc
    | some s =>
      simp only [hs, Option.bind_some] at hc
      have hinfo := firstSeedFrom_info hs
      obtain ⟨zs, hzs⟩ := Option.isSome_iff_exists.mp hinfo.2.1
      have h3le := (window?_le_len hzs).2
      have hsi : s = i := by omega
      subst s
      simp only [show ¬ (i + 3 > xs.length) by omega, show ¬ (i + 3 < i + 3) by omega,
        decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        show ¬ (i + 9 ≤ i + 3) by omega, Bool.false_and, earlyTimingPullback_false_of_le3 xs i,
        List.getElem?_eq_none (show xs.length ≤ i + 3 by omega)] at hc
      cases Center.window? xs i (i + 3) <;> simp at hc

private theorem carryNine_no_l1_of_len_le_3 (xs : List (Seg P)) (hlen : xs.length ≤ 3) :
    (carryNineRule CarryNineParams.default).ends 1 xs [] 0 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨_, helen, hrank⟩ := mem_ends _ 1 xs he
  have hmin3 := carry_minThree 1 xs [] 0 e.1 e.2 hrank
  have he3 : e.1 = 3 := by omega
  have hlen3 : xs.length = 3 := by omega
  have hrank0 : (carryNineRule CarryNineParams.default).rank 0 xs [] 0 3 = some e.2 := by
    rw [he3] at hrank; exact hrank
  exact carryNine_no_len3_at_end (i := 0) (by omega) hrank0

private theorem cleanSplit_no_l1_of_len_le_3 (xs : List (Seg P)) (hlen : xs.length ≤ 3) :
    cleanSplitRule.ends 1 xs [] 0 = [] := by
  have hnot : isCleanNineUpgradeAt xs 0 = false := by
    unfold isCleanNineUpgradeAt
    cases hs : firstSeedFrom xs 0 with
    | none => rfl
    | some s =>
      simp only [Option.any_some]
      apply Bool.eq_false_iff.mpr; intro hcl
      obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp (cleanNineAt_imp_window9 hcl)
      have := (window?_le_len hz9).2; omega
  have ⟨hends_eq, _⟩ := winners_eq_of_rank_eq (r1 := cleanSplitRule)
    (r2 := carryNineRule CarryNineParams.default) (k := 1) (xs := xs) (p1 := []) (p2 := []) (i := 0)
    (fun j => (cleanSplit_eq_carry_of_not_cleanNine 1 xs [] 0 j rfl hnot).1)
  rw [hends_eq]
  exact carryNine_no_l1_of_len_le_3 xs hlen

private theorem cleanSplit_no_block_of_len4_window4 {xs : List (Seg P)}
    (hlen : xs.length = 4) (hw4 : (Center.window? xs 0 4).isSome = true) :
    cleanSplitRule.ends 1 xs [] 0 = [] := by
  have hnot : isCleanNineUpgradeAt xs 0 = false := by
    unfold isCleanNineUpgradeAt
    cases hs : firstSeedFrom xs 0 with
    | none => rfl
    | some s =>
      simp only [Option.any_some]
      apply Bool.eq_false_iff.mpr; intro hcl
      obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp (cleanNineAt_imp_window9 hcl)
      have := (window?_le_len hz9).2; omega
  obtain ⟨w4, hw4'⟩ := Option.isSome_iff_exists.mp hw4
  have hw3 : (Center.window? xs 0 3).isSome = true := by
    have hwf := win_fields hw4'
    have h3ext : xs.extract 0 3 = [w4.a, w4.b, w4.c] := by
      have htk : (xs.extract 0 4).take 3 = xs.extract 0 3 := by
        simp only [List.extract, List.take_take]; rfl
      rw [← htk, hwf.1]; rfl
    unfold Center.window?
    simp only [show ¬ (3 > xs.length) by omega, ↓reduceIte, h3ext]
    rw [dite_eq_left w4.seed]
    have hempty : ∀ seg ∈ ([] : List (Seg P)),
        overlaps (⟨(seedBounds w4.a w4.b w4.c).1, (seedBounds w4.a w4.b w4.c).2, w4.seed⟩ : Bar P) seg.range := by
      simp
    rw [dite_eq_left hempty]; rfl
  have hs0 : firstSeedFrom xs 0 = some 0 := by
    unfold firstSeedFrom; rw [hlen]
    simp [List.range_succ_eq_map, hw3]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨_, helen, hrank⟩ := mem_ends cleanSplitRule 1 xs he
  have hmin3 := cleanSplit_minThree 1 xs [] 0 e.1 e.2 hrank
  have hrc := (cleanSplit_eq_carry_of_not_cleanNine 1 xs [] 0 e.1 rfl hnot).1.symm.trans hrank
  change carryScore CarryNineParams.default xs [] 0 e.1 = some e.2 at hrc
  unfold carryScore at hrc
  cases hc : carryClass CarryNineParams.default xs [] 0 e.1 with
  | none => simp [hc] at hrc
  | some _ =>
    have he' : (EntryPolicy.mayIncludeFirst == EntryPolicy.requireEntry) = false := rfl
    have ht' : (TimingPolicy.coreBroken == TimingPolicy.seeded) = false := rfl
    unfold carryClass carrySeed? carryStart CarryNineParams.default CarryNineParams.carryBound nineEnd? at hc
    simp only [Option.bind_eq_bind, he', ht', Bool.false_eq_true, ↓reduceIte, hs0, Option.bind_some] at hc
    have hnopb : earlyTimingPullback xs 0 e.1 = false := by
      apply Bool.eq_false_iff.mpr; intro hpb
      unfold earlyTimingPullback at hpb; dsimp only at hpb
      obtain ⟨extra, _, hmatch⟩ := List.any_eq_true.mp hpb
      cases hz : Center.window? (xs.take e.1) 0 (0 + 3 + extra) with
      | none => simp [hz] at hmatch
      | some z =>
        simp only [hz] at hmatch
        have hstart : z.start = 0 := by
          unfold Center.window? at hz; repeat' (first | split at hz | contradiction)
          simp at hz; subst z; rfl
        have hlen_t : (xs.take e.1).length ≤ 4 := by simp; omega
        have hbad_dep : ∀ (d : Dir) (k : Nat), z.departureIndex? d (xs.take e.1) = some k →
            ∀ n, firstSeedFrom (xs.take e.1) (k + 1) = some n → False := by
          intro d k hdk n hn
          have hp := List.find?_some hdk
          unfold Center.thirdAt at hp
          have hkge : 3 ≤ k := by
            have := of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1; omega
          have hi := firstSeedFrom_info hn
          obtain ⟨zn, hzn⟩ := Option.isSome_iff_exists.mp hi.2.1
          have := (window?_le_len hzn).2; omega
        cases hdep : (z.departureIndex? .up (xs.take e.1) <|> z.departureIndex? .down (xs.take e.1)) with
        | none => simp [hdep] at hmatch
        | some k =>
          simp only [hdep, Option.bind_some] at hmatch
          cases hn : firstSeedFrom (xs.take e.1) (k + 1) with
          | none => simp [hn] at hmatch
          | some n =>
            cases hu : z.departureIndex? .up (xs.take e.1) with
            | some ku =>
              have hku : ku = k := by simpa [OrElse.orElse, Option.orElse, hu] using hdep
              subst hku; exact hbad_dep .up ku hu n hn
            | none =>
              have hd : z.departureIndex? .down (xs.take e.1) = some k := by
                simpa [OrElse.orElse, Option.orElse, hu] using hdep
              exact hbad_dep .down k hd n hn
    simp only [show ¬ (e.1 > xs.length) by omega, show ¬ (e.1 < 0 + 3) by omega,
      decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      show ¬ (0 + 9 ≤ e.1) by omega, Bool.false_and, hnopb] at hc
    rcases (show e.1 = 3 ∨ e.1 = 4 by omega) with he3 | he4
    · rw [he3] at hc
      cases hw3' : Center.window? xs 0 3 with
      | none => simp [hw3'] at hc
      | some z3 =>
        cases hx3 : xs[3]? with
        | none => simp [hw3', hx3] at hc
        | some lv =>
          have hext := before_longer hw3' hw4' (by omega) hx3
          simp [hw3', hx3, hext] at hc
    · rw [he4, List.getElem?_eq_none (by omega)] at hc
      cases Center.window? xs 0 4 <;> simp at hc

private theorem zigzag_len_le_12_carry_no_l1 (z : Zigzag P) (hlen : z.val.items.length ≤ 12)
    (dir : CoarseDirPolicy) {rows : List (List Nat)}
    (rc : Run (carryNineRule CarryNineParams.default) dir 0 (Stage.bottom z.val) rows) :
    rows[1]? = none := by
  cases rc with
  | top _ => rfl
  | @next _ _ row0 tail0 lc0 up0 hasc0 hdet0 hrun0 =>
    obtain ⟨t0, hlc0_eq, w0⟩ := blocks_walk _ 0 z.val.items hdet0
    have hsize := walk_size _ 0 z.val.items w0
      (fun p i j sc h => carry_minThree 0 z.val.items p i j sc h) (Nat.zero_le _)
    have hup_len : up0.items.length = t0.length := by
      have hgeom := walk_geometry _ 0 z.val.items dir w0 (Nat.zero_le _)
      obtain ⟨_, _, bs, hbs, hblen⟩ := hgeom
      unfold Stage.ascend at hasc0
      split at hasc0
      · contradiction
      · have hidx_eq : row0.map (fun j => (Stage.bottom z.val).raw.idxOf j) = lc0 := by
          cases hm : ((row0.map (fun j => (Stage.bottom z.val).raw.idxOf j)).zip
            (row0.map (fun j => (Stage.bottom z.val).raw.idxOf j)).tail).mapM
            (fun p => BlockRule.coarsen (Stage.bottom z.val).items p.1 p.2 dir) with
          | none => simp [hm] at hasc0
          | some bs' => simp [hm] at hasc0; exact hasc0.1
        rw [hidx_eq, hlc0_eq] at hasc0
        dsimp only [Stage.bottom, List.tail_cons] at hasc0
        rw [hbs] at hasc0
        simp only [bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hasc0
        rw [← hasc0.2]; exact hblen
    cases hrun0 with
    | top _ => rfl
    | @next _ _ row1 tail1 lc1 up1 hasc1 hdet1 _ =>
      exfalso
      have hne1 := initial_nonempty _ 1 hasc1 hdet1
      by_cases hle3 : up0.items.length ≤ 3
      · exact hne1 (carryNine_no_l1_of_len_le_3 up0.items hle3)
      · have ht4 : t0.length = 4 := by omega
        rcases t0 with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at ht4
        cases w0 with | step hw1 w1 =>
        cases w1 with | step hw2 w2 =>
        cases w2 with | step hw3 w3 =>
        cases w3 with | step hw4 w4 =>
        obtain ⟨sc1, hm1⟩ := winner_mem _ 0 z.val.items hw1
        obtain ⟨sc2, hm2⟩ := winner_mem _ 0 z.val.items hw2
        obtain ⟨sc3, hm3⟩ := winner_mem _ 0 z.val.items hw3
        obtain ⟨sc4, hm4⟩ := winner_mem _ 0 z.val.items hw4
        have h1 := carry_minThree 0 z.val.items _ _ _ _ (mem_ends _ 0 z.val.items hm1).2.2
        have h2 := carry_minThree 0 z.val.items _ _ _ _ (mem_ends _ 0 z.val.items hm2).2.2
        have h3 := carry_minThree 0 z.val.items _ _ _ _ (mem_ends _ 0 z.val.items hm3).2.2
        have h4 := carry_minThree 0 z.val.items _ _ _ _ (mem_ends _ 0 z.val.items hm4).2.2
        have hd_le := (mem_ends _ 0 z.val.items hm4).2.1
        have ha3 : a = 3 := by omega
        have hb6 : b = 6 := by omega
        have hc9 : c = 9 := by omega
        have hd12 : d = 12 := by omega
        have hlen12 : z.val.items.length = 12 := by omega
        subst ha3; subst hb6; subst hc9; subst hd12
        exact carryNine_no_len3_at_end (i := 9) (by omega) (mem_ends _ 0 z.val.items hm4).2.2

private theorem zigzag_len_le_12_clean_no_l1 (z : Zigzag P) (hlen : z.val.items.length ≤ 12)
    (dir : CoarseDirPolicy) {rows : List (List Nat)}
    (rc : Run cleanSplitRule dir 0 (Stage.bottom z.val) rows) :
    rows[1]? = none := by
  cases rc with
  | top _ => rfl
  | @next _ _ row0 tail0 lc0 up0 hasc0 hdet0 hrun0 =>
    obtain ⟨t0, hlc0_eq, w0⟩ := blocks_walk _ 0 z.val.items hdet0
    have hsize := walk_size _ 0 z.val.items w0
      (fun p i j sc h => cleanSplit_minThree 0 z.val.items p i j sc h) (Nat.zero_le _)
    have hgeom := walk_geometry _ 0 z.val.items dir w0 (Nat.zero_le _)
    obtain ⟨_, _, bs, hbs, hblen⟩ := hgeom
    have hup_items : up0.items = bs := by
      unfold Stage.ascend at hasc0
      split at hasc0
      · contradiction
      · have hidx_eq : row0.map (fun j => (Stage.bottom z.val).raw.idxOf j) = lc0 := by
          cases hm : ((row0.map (fun j => (Stage.bottom z.val).raw.idxOf j)).zip
            (row0.map (fun j => (Stage.bottom z.val).raw.idxOf j)).tail).mapM
            (fun p => BlockRule.coarsen (Stage.bottom z.val).items p.1 p.2 dir) with
          | none => simp [hm] at hasc0
          | some bs' => simp [hm] at hasc0; exact hasc0.1
        rw [hidx_eq, hlc0_eq] at hasc0
        dsimp only [Stage.bottom, List.tail_cons] at hasc0
        rw [hbs] at hasc0
        simp only [bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hasc0
        rw [← hasc0.2]
    have hup_len : up0.items.length = t0.length := by rw [hup_items, hblen]
    cases hrun0 with
    | top _ => rfl
    | @next _ _ row1 tail1 lc1 up1 hasc1 hdet1 _ =>
      exfalso
      have hne1 := initial_nonempty _ 1 hasc1 hdet1
      by_cases hle3 : up0.items.length ≤ 3
      · exact hne1 (cleanSplit_no_l1_of_len_le_3 up0.items hle3)
      · have ht4 : t0.length = 4 := by omega
        rcases t0 with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at ht4
        cases w0 with | step hw1 w1 =>
        cases w1 with | step hw2 w2 =>
        cases w2 with | step hw3 w3 =>
        cases w3 with | step hw4 w4 =>
        obtain ⟨sc1, hm1⟩ := winner_mem _ 0 z.val.items hw1
        obtain ⟨sc2, hm2⟩ := winner_mem _ 0 z.val.items hw2
        obtain ⟨sc3, hm3⟩ := winner_mem _ 0 z.val.items hw3
        obtain ⟨sc4, hm4⟩ := winner_mem _ 0 z.val.items hw4
        have h1 := cleanSplit_minThree 0 z.val.items _ _ _ _ (mem_ends _ 0 z.val.items hm1).2.2
        have h2 := cleanSplit_minThree 0 z.val.items _ _ _ _ (mem_ends _ 0 z.val.items hm2).2.2
        have h3 := cleanSplit_minThree 0 z.val.items _ _ _ _ (mem_ends _ 0 z.val.items hm3).2.2
        have h4 := cleanSplit_minThree 0 z.val.items _ _ _ _ (mem_ends _ 0 z.val.items hm4).2.2
        have hd_le := (mem_ends _ 0 z.val.items hm4).2.1
        have ha3 : a = 3 := by omega
        have hb6 : b = 6 := by omega
        have hc9 : c = 9 := by omega
        have hd12 : d = 12 := by omega
        have hlen12 : z.val.items.length = 12 := by omega
        subst ha3; subst hb6; subst hc9; subst hd12
        have hr4 := (mem_ends _ 0 z.val.items hm4).2.2
        have hst9 : evalCleanSplitState z.val.items [6, 3, 0] 9 = .last 12 := by
          cases hst : evalCleanSplitState z.val.items [6, 3, 0] 9 with
          | invalid =>
            change cleanSplitScore z.val.items [6, 3, 0] 9 12 = some sc4 at hr4
            unfold cleanSplitScore cleanSplitClass at hr4; simp [hst] at hr4
          | mid e2 e3 =>
            have hv := evalCleanSplitState_valid z.val.items [6, 3, 0] 9
            rw [hst] at hv
            simp only [CleanSplitState.Valid] at hv
            omega
          | fresh =>
            exfalso
            have hnot9 : isCleanNineUpgradeAt z.val.items 9 = false := by
              unfold isCleanNineUpgradeAt
              cases hs9 : firstSeedFrom z.val.items 9 with
              | none => rfl
              | some s9 =>
                simp only [Option.any_some]
                apply Bool.eq_false_iff.mpr; intro hcl
                obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp (cleanNineAt_imp_window9 hcl)
                have := (window?_le_len hz9).2
                have := (firstSeedFrom_info hs9).1; omega
            have hrc := (cleanSplit_eq_carry_of_not_cleanNine 0 z.val.items [6, 3, 0] 9 12 hst hnot9).1.symm.trans hr4
            exact carryNine_no_len3_at_end (i := 9) (by omega) hrc
          | last e3 =>
            have hv := evalCleanSplitState_valid z.val.items [6, 3, 0] 9
            rw [hst] at hv
            simp only [CleanSplitState.Valid] at hv
            have he3 : e3 = 12 := by omega
            subst he3; rfl
        have hst6 : evalCleanSplitState z.val.items [3, 0] 6 = .mid 9 12 := by
          rw [evalCleanSplitState_cons] at hst9
          unfold stepCleanSplitState at hst9
          simp only [show 6 < 9 by omega, show 9 ≤ z.val.items.length by omega,
            decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst9
          cases h6 : evalCleanSplitState z.val.items [3, 0] 6 with
          | invalid => simp [h6] at hst9
          | last _ => simp [h6] at hst9; split at hst9 <;> simp at hst9
          | fresh =>
            simp only [h6] at hst9
            cases hs6 : firstSeedFrom z.val.items 6 with
            | none => simp [hs6] at hst9
            | some _ =>
              simp only [hs6] at hst9
              split at hst9
              · split at hst9 <;> (split at hst9 <;> simp at hst9)
              · split at hst9 <;> simp at hst9
          | mid e2 e3 =>
            simp only [h6] at hst9
            split at hst9
            · rename_i he2
              have h2eq : 9 = e2 := beq_iff_eq.mp he2
              simp only [CleanSplitState.last.injEq] at hst9
              subst h2eq; subst hst9; rfl
            · simp at hst9
        have hst3 : evalCleanSplitState z.val.items [0] 3 = .fresh ∧
            (Center.window? z.val.items 3 12).isSome = true := by
          rw [evalCleanSplitState_cons] at hst6
          unfold stepCleanSplitState at hst6
          simp only [show 3 < 6 by omega, show 6 ≤ z.val.items.length by omega,
            decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst6
          cases h3' : evalCleanSplitState z.val.items [0] 3 with
          | invalid => simp [h3'] at hst6
          | mid _ _ => simp [h3'] at hst6; split at hst6 <;> simp at hst6
          | last _ => simp [h3'] at hst6; split at hst6 <;> simp at hst6
          | fresh =>
            simp only [h3'] at hst6
            cases hs3 : firstSeedFrom z.val.items 3 with
            | none => simp [hs3] at hst6
            | some s3 =>
              simp only [hs3] at hst6
              split at hst6
              · rename_i hw9_3
                split at hst6
                · split at hst6
                  · rename_i h6s3
                    have hs3_eq : s3 = 3 := by have := beq_iff_eq.mp h6s3; omega
                    subst hs3_eq
                    exact ⟨rfl, hw9_3⟩
                  · simp at hst6
                · split at hst6 <;> simp at hst6
              · split at hst6 <;> simp at hst6
        obtain ⟨hst3_fresh, hw3_12⟩ := hst3
        have hr1 := (mem_ends _ 0 z.val.items hm1).2.2
        have hnot0 : isCleanNineUpgradeAt z.val.items 0 = false := by
          by_contra ht0
          have htr : isCleanNineUpgradeAt z.val.items 0 = true := by simpa using ht0
          unfold isCleanNineUpgradeAt at htr
          cases hs0 : firstSeedFrom z.val.items 0 with
          | none => simp [hs0] at htr
          | some s0 =>
            simp only [hs0, Option.any_some] at htr
            have hhw9 := cleanNineAt_imp_window9 htr
            rw [evalCleanSplitState_cons] at hst3_fresh
            change stepCleanSplitState z.val.items .fresh 0 3 = .fresh at hst3_fresh
            unfold stepCleanSplitState at hst3_fresh
            simp only [show 0 < 3 by omega, show 3 ≤ z.val.items.length by omega,
              decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              hs0, hhw9, htr] at hst3_fresh
            split at hst3_fresh <;> simp at hst3_fresh
        have hrc1 := (cleanSplit_eq_carry_of_not_cleanNine 0 z.val.items [] 0 3 rfl hnot0).1.symm.trans hr1
        have hbrk0 : ∃ z0 : Center P, Center.window? z.val.items 0 3 = some z0 ∧
            ¬ z0.extendsWith (z.val.items[3]'(by omega)) := by
          change carryScore CarryNineParams.default z.val.items [] 0 3 = some sc1 at hrc1
          unfold carryScore at hrc1
          cases hc1 : carryClass CarryNineParams.default z.val.items [] 0 3 with
          | none => simp [hc1] at hrc1
          | some _ =>
            have he' : (EntryPolicy.mayIncludeFirst == EntryPolicy.requireEntry) = false := rfl
            have ht' : (TimingPolicy.coreBroken == TimingPolicy.seeded) = false := rfl
            unfold carryClass carrySeed? carryStart CarryNineParams.default CarryNineParams.carryBound nineEnd? at hc1
            simp only [Option.bind_eq_bind, he', ht', Bool.false_eq_true, ↓reduceIte] at hc1
            cases hs0 : firstSeedFrom z.val.items 0 with
            | none => simp [hs0] at hc1
            | some s0 =>
              simp only [hs0, Option.bind_some] at hc1
              split at hc1
              · contradiction
              · rename_i hok
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hok
                have hs0_0 : s0 = 0 := by omega
                subst hs0_0
                simp only [show ¬ (0 + 9 ≤ 3) by omega, decide_false, Bool.false_and, Bool.false_eq_true,
                  ↓reduceIte, earlyTimingPullback_false_of_le3 z.val.items 0,
                  List.getElem?_eq_getElem (show 3 < z.val.items.length by omega)] at hc1
                cases hw03 : Center.window? z.val.items 0 3 with
                | none => simp [hw03] at hc1
                | some z0 =>
                  simp only [hw03] at hc1
                  split at hc1
                  · rename_i hne'; exact ⟨z0, rfl, of_decide_eq_true hne'⟩
                  · contradiction
        obtain ⟨z0, hz0, hnoext3⟩ := hbrk0
        obtain ⟨w9, hw9'⟩ := Option.isSome_iff_exists.mp hw3_12
        have hwf0 := win_fields hz0
        have hwf9 := win_fields hw9'
        have hs2_eq : z.val.items[2]'(by omega) = z0.c := by
          have hget : (z.val.items.extract 0 3)[2]? = some (z.val.items[2]'(by omega)) := by
            rw [List.getElem?_eq_getElem (by simp [List.extract]; omega)]; simp [List.extract]
          rw [hwf0.1] at hget
          exact (Option.some.inj hget).symm
        have hs3_eq : z.val.items[3]'(by omega) = w9.a := by
          have hget : (z.val.items.extract 3 12)[0]? = some (z.val.items[3]'(by omega)) := by
            rw [List.getElem?_eq_getElem (by simp [List.extract]; omega)]; simp [List.extract]
          rw [hwf9.1] at hget
          exact (Option.some.inj hget).symm
        set seg2 := z.val.items[2]'(by omega)
        set seg3 := z.val.items[3]'(by omega)
        have hseg3_in_seg2 : seg2.range.contains seg3.range := by
          have hd23 : seg2.dir ≠ seg3.dir := (List.isChain_iff_getElem.mp z.val.alternating) 2 (by omega)
          have he23 : seg2.zigEnd = seg3.zigStart := zigzag_adj_eq z (by omega)
          have hcore0_in_2 : seg2.range.lo ≤ z0.core.lo ∧ z0.core.hi ≤ seg2.range.hi := by
            rw [show seg2 = z0.c from hs2_eq]
            exact ⟨le_max_right _ _, min_le_right _ _⟩
          have hsep : z0.core.hi < seg3.range.lo ∨ seg3.range.hi < z0.core.lo := by
            by_cases h1 : z0.core.hi < seg3.range.lo
            · exact Or.inl h1
            · by_cases h2 : seg3.range.hi < z0.core.lo
              · exact Or.inr h2
              · exfalso
                apply hnoext3
                exact max_le (le_min z0.core.ordered (not_lt.mp h2))
                  (le_min (not_lt.mp h1) seg3.range.ordered)
          cases hd2 : seg2.dir <;> cases hd3 : seg3.dir
          · exact (hd23 (hd2.trans hd3.symm)).elim
          · simp only [Seg.zigEnd, Seg.zigStart, hd2, hd3] at he23
            rcases hsep with hhi | hlo
            · exact ⟨le_trans hcore0_in_2.1 (le_trans z0.core.ordered (le_of_lt hhi)), le_of_eq he23.symm⟩
            · exact False.elim (not_lt.mpr (he23 ▸ le_trans z0.core.ordered hcore0_in_2.2) hlo)
          · simp only [Seg.zigEnd, Seg.zigStart, hd2, hd3] at he23
            rcases hsep with hhi | hlo
            · exact False.elim (not_lt.mpr (he23 ▸ le_trans hcore0_in_2.1 z0.core.ordered) hhi)
            · exact ⟨le_of_eq he23, le_trans (le_of_lt hlo) (le_trans z0.core.ordered hcore0_in_2.2)⟩
          · exact (hd23 (hd2.trans hd3.symm)).elim
        simp only [List.zip_cons_cons, List.zip_nil_right,
          List.mapM_cons, List.mapM_nil, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hbs
        obtain ⟨g0, hg0, _, ⟨g1, hg1, _, ⟨g2, hg2, _, ⟨g3, hg3, _, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hbs
        have hcore9_in_seg3 : seg3.range.contains w9.core := by
          rw [show seg3 = w9.a from hs3_eq]
          exact ⟨le_trans (le_max_left _ _) (le_max_left _ _), le_trans (min_le_left _ _) (min_le_left _ _)⟩
        have hg0_core9 : g0.range.contains w9.core := by
          have h2c := coarsen_contains_mem hg0 (k := 2) (by omega) (by omega) (by omega)
          exact ⟨le_trans h2c.1 (le_trans hseg3_in_seg2.1 hcore9_in_seg3.1),
                 le_trans hcore9_in_seg3.2 (le_trans hseg3_in_seg2.2 h2c.2)⟩
        have hg1_core9 : g1.range.contains w9.core := by
          have h3c := coarsen_contains_mem hg1 (k := 3) (by omega) (by omega) (by omega)
          exact ⟨le_trans h3c.1 hcore9_in_seg3.1, le_trans hcore9_in_seg3.2 h3c.2⟩
        have hov_at9 : ∀ m (_ : 3 ≤ m) (hm2 : m < 9), overlaps w9.core (z.val.items[3 + m]'(by omega)).range := by
          intro m hm1 hm2
          have hmlen : w9.more.length = 6 := by
            have := congrArg List.length hwf9.1
            simp only [Center.cover, List.extract, List.length_take, List.length_drop, List.length_cons] at this
            omega
          have hmem : z.val.items[3 + m]'(by omega) ∈ w9.more := by
            have hidx : m - 3 < w9.more.length := by omega
            have hgetq : (z.val.items.extract 3 12)[m]? = some (z.val.items[3 + m]'(by omega)) := by
              rw [List.getElem?_eq_getElem (by simp [List.extract]; omega)]; simp [List.extract]
            rw [hwf9.1] at hgetq
            have hcons : (w9.a :: w9.b :: w9.c :: w9.more)[m]? = some (w9.more[m - 3]'hidx) := by
              have hm3 : m = (m - 3) + 3 := by omega
              conv_lhs => rw [hm3]
              simp only [List.getElem?_cons_succ, List.getElem?_eq_getElem hidx]
            change (w9.a :: w9.b :: w9.c :: w9.more)[m]? = _ at hgetq
            rw [hcons, Option.some.injEq] at hgetq
            rw [← hgetq]; exact List.getElem_mem hidx
          exact w9.extension _ hmem
        set x89 := (z.val.items[8]'(by omega)).zigEnd
        have hx89 : x89 = (z.val.items[9]'(by omega)).zigStart := zigzag_adj_eq z (by omega)
        set p := max w9.core.lo (min w9.core.hi x89)
        have hp_core : w9.core.lo ≤ p ∧ p ≤ w9.core.hi :=
          ⟨le_max_left _ _, max_le w9.core.ordered (min_le_left _ _)⟩
        have hp_g0 : g0.range.lo ≤ p ∧ p ≤ g0.range.hi :=
          ⟨le_trans hg0_core9.1 hp_core.1, le_trans hp_core.2 hg0_core9.2⟩
        have hp_g1 : g1.range.lo ≤ p ∧ p ≤ g1.range.hi :=
          ⟨le_trans hg1_core9.1 hp_core.1, le_trans hp_core.2 hg1_core9.2⟩
        have hp_g2 : g2.range.lo ≤ p ∧ p ≤ g2.range.hi := by
          have h8p := clamp_mem_of_overlaps (zigEnd_mem_range _).1 (zigEnd_mem_range _).2 (hov_at9 5 (by omega) (by omega))
          have h8c := coarsen_contains_mem hg2 (k := 8) (by omega) (by omega) (by omega)
          exact ⟨le_trans h8c.1 h8p.1, le_trans h8p.2 h8c.2⟩
        have hp_g3 : g3.range.lo ≤ p ∧ p ≤ g3.range.hi := by
          have h9m := zigStart_mem_range (z.val.items[9]'(by omega))
          rw [← hx89] at h9m
          have h9p := clamp_mem_of_overlaps h9m.1 h9m.2 (hov_at9 6 (by omega) (by omega))
          have h9c := coarsen_contains_mem hg3 (k := 9) (by omega) (by omega) (by omega)
          exact ⟨le_trans h9c.1 h9p.1, le_trans h9p.2 h9c.2⟩
        have hseed012 : (seedBounds g0 g1 g2).1 ≤ (seedBounds g0 g1 g2).2 := by
          simp only [seedBounds]
          exact le_trans (max_le (max_le hp_g0.1 hp_g1.1) hp_g2.1) (le_min (le_min hp_g0.2 hp_g1.2) hp_g2.2)
        have hov3 : overlaps (⟨(seedBounds g0 g1 g2).1, (seedBounds g0 g1 g2).2, hseed012⟩ : Bar P) g3.range := by
          unfold overlaps
          simp only [seedBounds]
          exact le_trans (max_le (max_le (max_le hp_g0.1 hp_g1.1) hp_g2.1) hp_g3.1)
            (le_min (le_min (le_min hp_g0.2 hp_g1.2) hp_g2.2) hp_g3.2)
        have hw4_up : (Center.window? up0.items 0 4).isSome = true := by
          rw [hup_items]
          unfold Center.window?
          have hlen4 : ¬ (4 > ([g0, g1, g2, g3] : List (Seg P)).length) := by simp
          have hex4 : ([g0, g1, g2, g3] : List (Seg P)).extract 0 4 = [g0, g1, g2, g3] := rfl
          simp only [hlen4, ↓reduceIte, hex4]
          rw [dite_eq_left hseed012]
          have hall3 : ∀ seg ∈ ([g3] : List (Seg P)),
              overlaps (⟨(seedBounds g0 g1 g2).1, (seedBounds g0 g1 g2).2, hseed012⟩ : Bar P) seg.range := by
            intro seg hseg; simp at hseg; subst hseg; exact hov3
          rw [dite_eq_left hall3]; rfl
        exact hne1 (cleanSplit_no_block_of_len4_window4 (by rw [hup_items]; rfl) hw4_up)

/-- C4 全价域精确最短下界定理：
    对任意线性序价格载体 `P`、任意长度 `≤ 12` 的底层交替共端折线 `z : Zigzag P` 与粗化策略 `dir`，
    主干现行默认档与 `cleanSplitRule` 的规范塔均不可能出现第 1 层切点行（`cuts[1]? = none`）。
    结合 13 段内核见证 `wL1CleanVsCarry13`，13 段是两者在第 1 层发生分歧的全价域精确最短长度。 -/
theorem zigzag_len_le_12_no_l1_cuts (z : Zigzag P) (hlen : z.val.items.length ≤ 12)
    (dir : CoarseDirPolicy)
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir z.val)
    (tClean : LocalCanonicalDecomp cleanSplitRule dir z.val) :
    tCarry.val.cuts[1]? = none ∧ tClean.val.cuts[1]? = none :=
  ⟨zigzag_len_le_12_carry_no_l1 z hlen dir (run_of_localCanonical tCarry.val tCarry.property.2),
   zigzag_len_le_12_clean_no_l1 z hlen dir (run_of_localCanonical tClean.val tClean.property.2)⟩

/-- 偶数长块奇偶守恒定理（解释 D3 读数）：
    对任意段列 `xs` 与现行默认档切点行 `lc`，`expandCleanNineSplits xs lc` 与 `lc` 包含完全相同数量的偶数长块
    （因此「第 0 层含偶数长块的输入占比」在 `cleanSplitRule` 与主干现行之间恒相等；
    三分只可能把末尾的「奇数前导 + 洁净九段」偶数块变为非末偶数块）。 -/
theorem expandCleanNineSplits_even_block_count_eq (xs : List (Seg P)) :
    ∀ l : List Nat,
      ((expandCleanNineSplits xs l).zip (expandCleanNineSplits xs l).tail).countP
        (fun p => decide ((p.2 - p.1) % 2 = 0)) =
      (l.zip l.tail).countP (fun p => decide ((p.2 - p.1) % 2 = 0)) := by
  intro l
  induction l with
  | nil => rfl
  | cons i rest ih =>
    cases rest with
    | nil => rfl
    | cons j tl =>
      obtain ⟨t, ht⟩ := expandCleanNineSplits_cons_head xs j tl
      unfold expandCleanNineSplits
      cases hs : firstSeedFrom xs i with
      | none =>
        simp only [List.tail_cons, List.zip_cons_cons, List.countP_cons, ht] at ih ⊢
        omega
      | some s =>
        simp only
        by_cases hc : (cleanNineAt xs s && (j == s + 9)) = true
        · simp only [hc, ↓reduceIte, ht] at ih ⊢
          have ⟨_, hj9⟩ := Bool.and_eq_true_iff.mp hc
          have hj_eq : j = s + 9 := beq_iff_eq.mp hj9
          subst hj_eq
          have his : i ≤ s := (firstSeedFrom_info hs).1
          have hpar : decide ((s + 3 - i) % 2 = 0) = decide ((s + 9 - i) % 2 = 0) :=
            decide_eq_decide.mpr (by omega)
          have h3a : decide ((s + 6 - (s + 3)) % 2 = 0) = false := decide_eq_false (by omega)
          have h3b : decide ((s + 9 - (s + 6)) % 2 = 0) = false := decide_eq_false (by omega)
          simp only [List.tail_cons] at ih
          simp only [List.tail_cons, List.zip_cons_cons, List.countP_cons, hpar, h3a, h3b,
            Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rw [ih]
        · have hcf : (cleanNineAt xs s && (j == s + 9)) = false := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.zip_cons_cons,
            List.countP_cons, ht] at ih ⊢
          omega

end PartC4LowerBound

end ChanExplore.CleanSplit2476
