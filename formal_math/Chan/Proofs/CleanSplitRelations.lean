module

public import Chan.Proofs.CleanSplitLaws

/-!
# 洁净九段三分规则与现行默认九段规则的关系定理（#2515）

本模块针对主干 `Chan.Defs.Level.cleanSplitRule` 与现行默认档
`Chan.Defs.Level.carryNineRule Chan.Defs.Level.CarryNineParams.default`，
在任意宇宙层 `u` 与任意线性序价格载体 `P : Type u` 上建立：
1. 在线确认与逐点一致定理：`Chan.Proofs.CleanSplit.cleanSplit_online_timing_cleanNine` 与
   `Chan.Proofs.CleanSplit.cleanSplit_eq_carry_of_not_cleanNine`（带 `evalCleanSplitState = .fresh`
   与 `isCleanNineUpgradeAt = false` 两项前件）；
2. 证明用切点展开与合并算子 `Chan.Proofs.CleanSplit.expandCleanNineSplits`、
   `Chan.Proofs.CleanSplit.collapseCleanNineSplits` 及单层、第 0 层展开合回定理
   `Chan.Proofs.CleanSplit.cleanSplit_stage_expand_collapse`、
   `Chan.Proofs.CleanSplit.cleanSplit_l0_collapse_carry`；
3. 整塔一致充要定理 `Chan.Proofs.CleanSplit.cleanSplit_eq_carry_tower_iff`、
   无洁净九段窗口充分条件 `Chan.Proofs.CleanSplit.cleanSplit_eq_carry_tower_of_noCleanNine`、
   长度不超过 8 的一致定理 `Chan.Proofs.CleanSplit.cleanSplit_eq_carry_of_len_le_8`，
   以及偶数长块个数守恒定理 `Chan.Proofs.CleanSplit.expandCleanNineSplits_even_block_count_eq`。
-/

@[expose] public section

namespace Chan.Proofs.CleanSplit

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws

universe u

section SplitOperators

variable {P : Type u} [LinearOrder P]

/-- 证明用辅助算子：将切点行中起点首核 `s` 满足 `cleanNineAt xs s = true` 且相邻切点为 `s + 9`
的整块展开为 `i, s + 3, s + 6, s + 9`，其余相邻切点保持原样。
它与主干规则规范切点行的关系由 `Chan.Proofs.CleanSplit.cleanSplit_stage_expand_collapse` 与
`Chan.Proofs.CleanSplit.cleanSplit_l0_collapse_carry` 给出。 -/
def expandCleanNineSplits (xs : List (Seg P)) : List Nat → List Nat
  | [] => []
  | [i] => [i]
  | i :: j :: rest =>
    match firstSeedFrom xs i with
    | some s =>
      if cleanNineAt xs s && j == s + 9 then
        i :: (s + 3) :: (s + 6) :: expandCleanNineSplits xs (j :: rest)
      else
        i :: expandCleanNineSplits xs (j :: rest)
    | none => i :: expandCleanNineSplits xs (j :: rest)

/-- 证明用辅助算子：将切点行中起点首核 `s` 满足 `cleanNineAt xs s = true` 且紧随三切点为
`s + 3, s + 6, s + 9` 的三分块组合并回 `i, s + 9`。
它与主干规则规范切点行的关系由 `Chan.Proofs.CleanSplit.cleanSplit_stage_expand_collapse` 与
`Chan.Proofs.CleanSplit.cleanSplit_l0_collapse_carry` 给出。 -/
def collapseCleanNineSplits (xs : List (Seg P)) : List Nat → List Nat
  | [] => []
  | [i] => [i]
  | i :: j1 :: rest =>
    match firstSeedFrom xs i with
    | some s =>
      if cleanNineAt xs s && j1 == s + 3 then
        match rest with
        | [] => [i, j1]
        | [j2] => [i, j1, j2]
        | j2 :: j3 :: tail =>
          if j2 == s + 6 && j3 == s + 9 then
            i :: collapseCleanNineSplits xs (j3 :: tail)
          else i :: collapseCleanNineSplits xs (j1 :: j2 :: j3 :: tail)
      else i :: collapseCleanNineSplits xs (j1 :: rest)
    | none => i :: collapseCleanNineSplits xs (j1 :: rest)
termination_by l => l.length

/-- 证明用辅助谓词：段列 `xs` 上不存在满足 `cleanNineAt xs s = true` 的起点 `s`。
其与主干规范塔切点相等的充分关系由 `Chan.Proofs.CleanSplit.cleanSplit_eq_carry_tower_of_noCleanNine` 给出。 -/
def NoCleanNineStage (xs : List (Seg P)) : Prop :=
  ∀ s : Nat, cleanNineAt xs s = false

end SplitOperators

section OnlineTimingAndPointwise

variable {P : Type u} [LinearOrder P]

/-- 洁净九段三分的三步打分与确认定理：在 `.fresh` 状态下，若首核 `seed` 满足
`cleanNineAt xs seed = true`，则沿 `[i, seed + 3)`、`[seed + 3, seed + 6)`、`[seed + 6, seed + 9)`
连续三步的 `cleanSplitRule.rank` 均为 `some 2`，且 `cleanSplitRule.confirmed` 均为 `true`。 -/
theorem cleanSplit_online_timing_cleanNine (k : Nat) (xs : List (Seg P)) (past : List Nat)
    {i seed : Nat}
    (hst : evalCleanSplitState xs past i = .fresh)
    (hseed : firstSeedFrom xs i = some seed)
    (hclean : cleanNineAt xs seed = true) :
    cleanSplitRule.rank k xs past i (seed + 3) = some 2 ∧
    cleanSplitRule.confirmed k xs past i (seed + 3) = true ∧
    cleanSplitRule.rank k xs (i :: past) (seed + 3) (seed + 6) = some 2 ∧
    cleanSplitRule.confirmed k xs (i :: past) (seed + 3) (seed + 6) = true ∧
    cleanSplitRule.rank k xs ((seed + 3) :: i :: past) (seed + 6) (seed + 9) = some 2 ∧
    cleanSplitRule.confirmed k xs ((seed + 3) :: i :: past) (seed + 6) (seed + 9) = true := by
  have hw9 := cleanNineAt_imp_window9 hclean
  obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp hw9
  have h9le : seed + 9 ≤ xs.length := (window?_le_len hz9).2
  have his : i ≤ seed := (firstSeedFrom_info hseed).1
  have hst_mid : evalCleanSplitState xs (i :: past) (seed + 3) = .mid (seed + 6) (seed + 9) := by
    rw [evalCleanSplitState_cons, hst]
    unfold stepCleanSplitState
    simp [show i < seed + 3 by omega, show seed + 3 ≤ xs.length by omega, hseed, hw9, hclean]
  have hst_last : evalCleanSplitState xs ((seed + 3) :: i :: past) (seed + 6) = .last (seed + 9) := by
    rw [evalCleanSplitState_cons, hst_mid]
    unfold stepCleanSplitState
    simp [show seed + 3 < seed + 6 by omega, show seed + 6 ≤ xs.length by omega]
  have hc1 : cleanSplitClass xs past i (seed + 3) = some 1 := by
    unfold cleanSplitClass
    simp [show ¬ (seed + 3 > xs.length) by omega, show ¬ (seed + 3 ≤ i) by omega,
      hst, hseed, hclean]
  have hno1 : ((List.range (seed + 3)).any (fun t => cleanSplitClass xs past i t == some 1)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨t, ht, hct⟩ := List.any_eq_true.mp h
    have ht' := List.mem_range.mp ht
    have hct' := beq_iff_eq.mp hct
    unfold cleanSplitClass at hct'
    split at hct'
    · contradiction
    · simp only [hst, hseed, show t < seed + 3 by omega, ↓reduceIte] at hct'
      contradiction
  have hs1 : cleanSplitScore xs past i (seed + 3) = some 2 := by
    simp [cleanSplitScore, hc1, hno1]
  have hc2 : cleanSplitClass xs (i :: past) (seed + 3) (seed + 6) = some 1 := by
    unfold cleanSplitClass
    simp [show ¬ (seed + 6 > xs.length) by omega, show ¬ (seed + 6 ≤ seed + 3) by omega, hst_mid]
  have hno2 : ((List.range (seed + 6)).any (fun t => cleanSplitClass xs (i :: past) (seed + 3) t == some 1)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨t, ht, hct⟩ := List.any_eq_true.mp h
    have ht' := List.mem_range.mp ht
    have hct' := beq_iff_eq.mp hct
    unfold cleanSplitClass at hct'
    split at hct'
    · contradiction
    · simp only [hst_mid] at hct'
      split at hct'
      · rename_i heq; have := beq_iff_eq.mp heq; omega
      · contradiction
  have hs2 : cleanSplitScore xs (i :: past) (seed + 3) (seed + 6) = some 2 := by
    simp [cleanSplitScore, hc2, hno2]
  have hc3 : cleanSplitClass xs ((seed + 3) :: i :: past) (seed + 6) (seed + 9) = some 1 := by
    unfold cleanSplitClass
    simp [show ¬ (seed + 9 > xs.length) by omega, show ¬ (seed + 9 ≤ seed + 6) by omega, hst_last]
  have hno3 : ((List.range (seed + 9)).any
      (fun t => cleanSplitClass xs ((seed + 3) :: i :: past) (seed + 6) t == some 1)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨t, ht, hct⟩ := List.any_eq_true.mp h
    have ht' := List.mem_range.mp ht
    have hct' := beq_iff_eq.mp hct
    unfold cleanSplitClass at hct'
    split at hct'
    · contradiction
    · simp only [hst_last] at hct'
      split at hct'
      · rename_i heq; have := beq_iff_eq.mp heq; omega
      · contradiction
  have hs3 : cleanSplitScore xs ((seed + 3) :: i :: past) (seed + 6) (seed + 9) = some 2 := by
    simp [cleanSplitScore, hc3, hno3]
  exact ⟨hs1, by simp [cleanSplitRule, cleanSplitConfirmed, hs1],
         hs2, by simp [cleanSplitRule, cleanSplitConfirmed, hs2],
         hs3, by simp [cleanSplitRule, cleanSplitConfirmed, hs3]⟩

/-- 条件一致定理：当 `evalCleanSplitState xs past i = .fresh` 与 `isCleanNineUpgradeAt xs i = false`
两个前件同时成立时，对每个候选块尾 `j`，`cleanSplitRule` 与现行默认档
`carryNineRule CarryNineParams.default` 给出相同的 `rank` 与 `confirmed`。
在任意历史 `past` 的规则接口层面上两者并不无条件相等。 -/
theorem cleanSplit_eq_carry_of_not_cleanNine (k : Nat) (xs : List (Seg P)) (past : List Nat)
    (i j : Nat)
    (hst : evalCleanSplitState xs past i = .fresh)
    (hnot : isCleanNineUpgradeAt xs i = false) :
    cleanSplitRule.rank k xs past i j = (carryNineRule CarryNineParams.default).rank k xs past i j ∧
    cleanSplitRule.confirmed k xs past i j = (carryNineRule CarryNineParams.default).confirmed k xs past i j := by
  have hcls_all : ∀ t, cleanSplitClass xs past i t = carryClass CarryNineParams.default xs past i t := by
    intro t
    have he : (EntryPolicy.mayIncludeFirst == EntryPolicy.requireEntry) = false := rfl
    have ht : (TimingPolicy.coreBroken == TimingPolicy.seeded) = false := rfl
    unfold cleanSplitClass carryClass carrySeed? carryStart CarryNineParams.default CarryNineParams.carryBound nineEnd?
    simp only [Option.bind_eq_bind, he, ht, Bool.false_eq_true, ↓reduceIte, hst]
    cases hs : firstSeedFrom xs i with
    | none => split <;> simp
    | some seed =>
      have hnc : cleanNineAt xs seed = false := by
        unfold isCleanNineUpgradeAt at hnot
        simpa [hs] using hnot
      have his : i ≤ seed := (firstSeedFrom_info hs).1
      simp only [Option.bind_some, hnc, Bool.false_eq_true, ↓reduceIte]
      by_cases hgt : t > xs.length
      · simp [hgt]
      · by_cases hlt3 : t < seed + 3
        · have hle_cases : (t ≤ i) ∨ ¬ (t ≤ i) := em _
          rcases hle_cases with hle | hnle
          · simp [hgt, hle, hlt3]
          · simp [hgt, hnle, hlt3]
        · have hnle : ¬ (t ≤ i) := by omega
          simp only [hgt, hnle, hlt3, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          by_cases hcap : (decide (seed + 9 ≤ t) && (Center.window? xs seed (seed + 9)).isSome) = true
          · simp only [hcap, ↓reduceIte]
            by_cases hne : (t != seed + 9) = true
            · simp [hne]
            · have hnef : (t != seed + 9) = false := Bool.eq_false_iff.mpr hne
              have hteq : t = seed + 9 := by simpa using hnef
              subst hteq
              simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              cases nineAt xs seed <;> simp
          · have hcapf : (decide (seed + 9 ≤ t) && (Center.window? xs seed (seed + 9)).isSome) = false :=
              Bool.eq_false_iff.mpr hcap
            simp only [hcapf, Bool.false_eq_true, ↓reduceIte]
            rfl
  have hscore_all : ∀ t, cleanSplitScore xs past i t = carryScore CarryNineParams.default xs past i t := by
    intro t
    unfold cleanSplitScore carryScore
    simp only [hcls_all]
    rfl
  refine ⟨hscore_all j, ?_⟩
  change cleanSplitConfirmed xs past i j = _
  unfold cleanSplitConfirmed
  simp only [hscore_all, hst, beq_self_eq_true, Bool.true_and, hcls_all]
  rfl

end OnlineTimingAndPointwise

section RelationHelpers

variable {P : Type u} [LinearOrder P]

private theorem mem_takeWhile_eq_true {α : Type _} {p : α → Bool} :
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

/-- 若两规则在指定位置对任意候选尾给出相同的 `rank`，则两者的 `ends` 与 `winners` 也相等。 -/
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

/-- 若 `Center.window? xs seed j = some z`，则 `Center.window? xs seed (seed + extRun xs seed)` 非空。 -/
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

/-- 若 `seed` 处存在九段同核窗口，则在严格早于 `seed + 9` 的位置 `t` 上 `earlyTimingPullback` 为 `false`。 -/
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
      obtain ⟨_, hr⟩ := hpre_take
      rw [← hr, List.getElem?_append_left hstop_lt_take]
      exact hs_take
    exact hnotext (before_longer hz_xs hw9' hstop_lt9 hs_xs)

/-- 若块首 `i` 的首核 `seed` 存在九段同核窗口，则现行默认档在 `i` 处的占优块尾列表为 `[seed + 9]`。 -/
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

/-- 若规则在 `i` 处对合法块尾 `j` 有评分且对其他位置评分均为 `none`，则 `winners` 恰为 `[j]`。 -/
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

/-- 若块首 `i` 的首核 `seed` 无九段同核窗口而现行默认档在 `(i, j)` 给出合法评分，
则首核已在当前段列脱核（`seed + extRun xs seed < xs.length`）。 -/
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
          obtain ⟨_, hr'⟩ := hpre_take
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

end RelationHelpers

section CarryRelations

variable {P : Type u} [LinearOrder P]

private theorem expandCleanNineSplits_cons_head (xs : List (Seg P)) (a : Nat) (l : List Nat) :
    ∃ t, expandCleanNineSplits xs (a :: l) = a :: t := by
  cases l with
  | nil => exact ⟨[], rfl⟩
  | cons b bs =>
    unfold expandCleanNineSplits
    cases firstSeedFrom xs a with
    | none => exact ⟨_, rfl⟩
    | some _ =>
      simp only
      split <;> exact ⟨_, rfl⟩

/-- 行走对应定理：在任意段列 `xs` 上，从状态为 `.fresh` 的位置出发，现行默认档的占优行走
经 `expandCleanNineSplits` 展开后得到 `cleanSplitRule` 的占优行走。 -/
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

/-- 在现行默认档的占优行走切点行上，`collapseCleanNineSplits` 是 `expandCleanNineSplits` 的左逆。 -/
theorem collapse_expand_of_carry_walk (k : Nat) (xs : List (Seg P)) :
    ∀ {p : List Nat} {i : Nat} {tail : List Nat},
      Walk (carryNineRule CarryNineParams.default) k xs p i tail →
      collapseCleanNineSplits xs (expandCleanNineSplits xs (i :: tail)) = i :: tail := by
  intro p i tail hw
  induction hw with
  | stop => simp [expandCleanNineSplits, collapseCleanNineSplits]
  | @step p i j rest hwin _ ih =>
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

/-- 单层切点行展开与合并定理：在同一个段列 `xs` 上，现行默认档与 `cleanSplitRule` 的局部规范切点行
满足 `lcClean = expandCleanNineSplits xs lcCarry` 与 `collapseCleanNineSplits xs lcClean = lcCarry`。 -/
theorem cleanSplit_stage_expand_collapse (k : Nat) (xs : List (Seg P)) {lcCarry lcClean : List Nat}
    (hCarry : DeterministicBlocks (carryNineRule CarryNineParams.default) k xs lcCarry = true)
    (hClean : DeterministicBlocks cleanSplitRule k xs lcClean = true) :
    lcClean = expandCleanNineSplits xs lcCarry ∧
    collapseCleanNineSplits xs lcClean = lcCarry := by
  obtain ⟨tCarry, rfl, wCarry⟩ := blocks_walk _ k xs hCarry
  have wExp := cleanSplit_walk_expand_carry k xs (pClean := []) rfl wCarry
  have hDetExp : DeterministicBlocks cleanSplitRule k xs (0 :: (expandCleanNineSplits xs (0 :: tCarry)).tail) = true :=
    blocks_of_walk cleanSplitRule k xs wExp
  obtain ⟨_, htl⟩ := expandCleanNineSplits_cons_head xs 0 tCarry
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
    | some _ =>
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

/-- 第 0 层规范塔展开与合回定理：在共同底层 `base : AltSeq P` 与相同粗化策略 `dir` 上，
`cleanSplitRule` 与现行默认档的规范塔第 0 层切点行互为 `expandCleanNineSplits` 与
`collapseCleanNineSplits` 的像（含两塔均无第 0 层的情形）。 -/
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
  | @step p i j rest hwin _ ih =>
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
          obtain ⟨_, ht⟩ := expandCleanNineSplits_cons_head xs (s + 9) rest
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

/-- 整塔切点一致充要定理：在共同底层 `base : AltSeq P` 与粗化策略 `dir` 上，
设现行默认档规范塔 `tCarry` 的层展开为 `tCarry.val.stages? = some (levels, top)`，
则 `tClean.val.cuts = tCarry.val.cuts` 当且仅当 `levels` 中每个已完成层访问的每个块首
（`entry.2.dropLast` 的每个元素 `i`）都满足 `isCleanNineUpgradeAt entry.1.items i = false`。 -/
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
    | @next k s rowCarry tailCarry lcCarry upCarry hascCarry hdetCarry _ ih =>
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

/-- 整塔一致充分条件：若现行默认档规范塔的每个已完成层均满足 `NoCleanNineStage`，
则 `cleanSplitRule` 与现行默认档的规范塔原始切点表逐层相等。 -/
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

/-- 长度不超过 8 的一致域下界定理：对任意长度满足 `base.items.length ≤ 8` 的交替段列 `base : AltSeq P`
与粗化策略 `dir`，`cleanSplitRule` 与现行默认档的规范塔原始切点表逐层相等。 -/
theorem cleanSplit_eq_carry_of_len_le_8
    (dir : CoarseDirPolicy) (base : AltSeq P)
    (hlen : base.items.length ≤ 8)
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir base)
    (tClean : LocalCanonicalDecomp cleanSplitRule dir base) :
    tClean.val.cuts = tCarry.val.cuts := by
  have hreal := tCarry.val.realized
  obtain ⟨⟨levels, top⟩, hstages⟩ := Option.isSome_iff_exists.mp hreal
  have hst_len : ∀ (k : Nat) (s : Stage P) (rows : List (List Nat))
      (lv : List (Stage P × List Nat)) (tp : Stage P),
      realize dir s rows = some (lv, tp) →
      Run (carryNineRule CarryNineParams.default) dir k s rows →
      s.items.length ≤ 8 →
      ∀ entry ∈ lv, entry.1.items.length ≤ 8 := by
    intro k s rows lv tp hr hrun hsle
    induction hrun generalizing lv with
    | top _ =>
      simp [realize] at hr
      obtain ⟨rfl, rfl⟩ := hr
      intro _ hmem; cases hmem
    | @next k s row tail lc up hasc hdet _ ih =>
      cases hrt : realize dir up tail with
      | none => simp [realize, hasc, hrt] at hr
      | some pair =>
        obtain ⟨lv', tp'⟩ := pair
        simp [realize, hasc, hrt] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨t0, hlc0, w0⟩ := blocks_walk _ k s.items hdet
        have hsize := walk_size _ k s.items w0
          (fun p i j sc h => carry_minThree k s.items p i j sc h) (Nat.zero_le _)
        have hgeom := walk_geometry _ k s.items dir w0 (Nat.zero_le _)
        obtain ⟨_, _, _, hbs, hblen⟩ := hgeom
        have hup_len : up.items.length = t0.length := by
          unfold Stage.ascend at hasc
          split at hasc
          · contradiction
          · have hidx_eq : row.map (fun j => s.raw.idxOf j) = lc := by
              cases hm : ((row.map (fun j => s.raw.idxOf j)).zip
                (row.map (fun j => s.raw.idxOf j)).tail).mapM
                (fun p => BlockRule.coarsen s.items p.1 p.2 dir) with
              | none => simp [hm] at hasc
              | some _ => simp [hm] at hasc; exact hasc.1
            rw [hidx_eq, hlc0] at hasc
            dsimp only [List.tail_cons] at hasc
            rw [hbs] at hasc
            simp only [bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hasc
            rw [← hasc.2]; exact hblen
        have huple : up.items.length ≤ 8 := by omega
        intro entry hentry
        rcases List.mem_cons.mp hentry with rfl | hmem'
        · exact hsle
        · exact ih lv' hrt huple entry hmem'
  have hle_all := hst_len 0 (Stage.bottom base) tCarry.val.cuts levels top hstages
    (run_of_localCanonical tCarry.val tCarry.property.2) hlen
  refine cleanSplit_eq_carry_tower_of_noCleanNine dir base tCarry tClean hstages ?_
  intro entry hentry seed
  have hle8 := hle_all entry hentry
  apply Bool.eq_false_iff.mpr
  intro hcl
  obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp (cleanNineAt_imp_window9 hcl)
  have := (window?_le_len hz9).2
  omega

/-- 偶数长块个数守恒定理：对任意段列 `xs` 与任意自然数切点行 `l`，
`expandCleanNineSplits xs l` 中相邻切点差为偶数的个数等于 `l` 中相邻切点差为偶数的个数。 -/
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
      obtain ⟨_, ht⟩ := expandCleanNineSplits_cons_head xs j tl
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

end CarryRelations

end Chan.Proofs.CleanSplit
