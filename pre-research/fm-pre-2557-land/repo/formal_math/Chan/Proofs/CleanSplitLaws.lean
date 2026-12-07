module

public import Chan.Proofs.CleanSplitBase

/-!
# 洁净九段三分规则的延拓稳定、接口律合取、规范塔存在唯一与单核延伸有界律（#2515）

本模块承接 `Chan.Proofs.CleanSplitBase`，对主干 `Chan.Defs.Level.cleanSplitRule` 在任意宇宙层 `u` 与
任意线性序价格载体 `P : Type u` 上证明：
1. 接口律 5（已确认前缀稳定）`Chan.Proofs.CleanSplit.cleanSplit_stable` 与五项接口律合取
   `Chan.Proofs.CleanSplit.cleanSplit_interfaceLaws`；
2. 顶层只查起点 0 的规范塔存在与切点唯一 `Chan.Proofs.CleanSplit.cleanSplit_localCanonical_unique`、
   子类型对象唯一 `Chan.Proofs.CleanSplit.cleanSplit_localCanonical_exists_eq` 以及主干规格闭环
   `Chan.Proofs.CleanSplit.cleanSplit_canonicalUniqueSpec`；
3. 单核连续延伸长度不超过 9 的有界律 `Chan.Proofs.CleanSplit.cleanSplit_carryBounded9`。
-/

@[expose] public section

namespace Chan.Proofs.CleanSplit

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Limits Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws

universe u

section Stability

variable {P : Type u} [LinearOrder P]

/-- 当 `xs` 在 `seed` 处无九段同核窗口且 `earlyTimingPullback xs seed j = true` 时，
在任意延拓 `ys`（`xs <+: ys`）上 `seed` 处也不出现九段同核窗口。 -/
theorem window9_none_of_earlyTimingPullback {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {seed j : Nat}
    (hno9 : (Center.window? xs seed (seed + 9)).isSome = false)
    (hpb : earlyTimingPullback xs seed j = true) :
    (Center.window? ys seed (seed + 9)).isSome = false := by
  apply Bool.eq_false_iff.mpr
  intro hy9
  obtain ⟨w9, hw9⟩ := Option.isSome_iff_exists.mp hy9
  unfold earlyTimingPullback at hpb
  dsimp only at hpb
  obtain ⟨extra, hextra, hmatch⟩ := List.any_eq_true.mp hpb
  have hex_lt : extra < 7 := List.mem_range.mp hextra
  cases hz : Center.window? (xs.take j) seed (seed + 3 + extra) with
  | none => simp [hz] at hmatch
  | some z =>
    simp only [hz] at hmatch
    have hpre_take : xs.take j <+: xs := List.take_prefix j xs
    have hpre_take_y : xs.take j <+: ys := hpre_take.trans hpre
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
    have hdep_some : (z.departureIndex? .up (xs.take j) <|> z.departureIndex? .down (xs.take j)).isSome = true := by
      cases hd : (z.departureIndex? .up (xs.take j) <|> z.departureIndex? .down (xs.take j)) with
      | none => simp [hd] at hmatch
      | some _ => rfl
    have hbreak : ∃ s, (xs.take j)[z.stop]? = some s ∧ ¬ z.extendsWith s := by
      cases hu : z.departureIndex? .up (xs.take j) with
      | some _ =>
        obtain ⟨s, hs, hgt⟩ := departureIndex?_up_at_stop hu
        refine ⟨s, hs, fun hov => ?_⟩
        have h1 : s.range.lo ≤ z.core.hi := le_trans (le_max_right _ _) (le_trans hov (min_le_left _ _))
        exact not_lt.mpr h1 hgt
      | none =>
        cases hd : z.departureIndex? .down (xs.take j) with
        | none => simp [hu, hd] at hdep_some
        | some _ =>
          obtain ⟨s, hs, hlt⟩ := departureIndex?_down_at_stop hd
          refine ⟨s, hs, fun hov => ?_⟩
          have h1 : z.core.lo ≤ s.range.hi := le_trans (le_max_left _ _) (le_trans hov (min_le_right _ _))
          exact not_lt.mpr h1 hlt
    obtain ⟨s, hs_take, hnotext⟩ := hbreak
    have hstop_lt_take : z.stop < (xs.take j).length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hs_take
      contradiction
    have hstop_lt_xs : z.stop < xs.length := by
      have : (xs.take j).length ≤ xs.length := by simp
      omega
    have hex_le5 : extra ≤ 5 := by
      by_contra h6
      have heq6 : extra = 6 := by omega
      have h9le : seed + 9 ≤ (xs.take j).length := by omega
      have hw9_xs : Center.window? xs seed (seed + 9) = some z := by
        rw [window?_prefix hpre_take h9le]
        simpa [heq6] using hz
      have htr : (Center.window? xs seed (seed + 9)).isSome = true := by rw [hw9_xs]; rfl
      rw [hno9] at htr
      contradiction
    have hz_y : Center.window? ys seed z.stop = some z := by
      rw [window?_prefix hpre_take_y (by omega), hz_stop]
      exact hz
    have hs_y : ys[z.stop]? = some s := by
      obtain ⟨_, rfl⟩ := hpre_take_y
      rw [List.getElem?_append_left hstop_lt_take]
      exact hs_take
    exact hnotext (before_longer hz_y hw9 (by omega) hs_y)

private theorem cleanSplitClass_fresh_gt9_none {xs : List (Seg P)} {past : List Nat} {i seed m : Nat}
    (hst : evalCleanSplitState xs past i = .fresh)
    (hs : firstSeedFrom xs i = some seed)
    (hw9 : (Center.window? xs seed (seed + 9)).isSome = true)
    (hm : seed + 9 < m) :
    cleanSplitClass xs past i m = none := by
  unfold cleanSplitClass
  split
  · rfl
  · simp only [hst, hs]
    split
    · rfl
    · split
      · simp [show m ≠ seed + 3 by omega]
      · simp [show seed + 9 ≤ m by omega, hw9, show m ≠ seed + 9 by omega]

private theorem cleanSplitClass_fresh_eq_one_prefix {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {past : List Nat} {i seed t : Nat}
    (hst : evalCleanSplitState xs past i = .fresh)
    (hs : firstSeedFrom xs i = some seed)
    (ht : t ≤ xs.length)
    (hw9_same : (Center.window? ys seed (seed + 9)).isSome =
      (Center.window? xs seed (seed + 9)).isSome) :
    cleanSplitClass ys past i t = some 1 ↔ cleanSplitClass xs past i t = some 1 := by
  have hlen := hpre.length_le
  have hsty : evalCleanSplitState ys past i = .fresh :=
    (evalCleanSplitState_prefix hpre (by rw [hst]; decide)).trans hst
  have hsy := firstSeedFrom_prefix hpre hs
  unfold cleanSplitClass
  have hgt_x : ¬ (t > xs.length) := by omega
  have hgt_y : ¬ (t > ys.length) := by omega
  by_cases hle_i : t ≤ i
  · simp [hgt_x, hgt_y, hle_i]
  · simp only [hgt_x, hgt_y, hle_i, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      hst, hsty, hs, hsy]
    by_cases hlt3 : t < seed + 3
    · simp [hlt3]
    · simp only [hlt3, ↓reduceIte]
      cases hw9x : (Center.window? xs seed (seed + 9)).isSome with
      | true =>
        obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp hw9x
        have h9le : seed + 9 ≤ xs.length := (window?_le_len hz9).2
        have hw9y : (Center.window? ys seed (seed + 9)).isSome = true := by rw [hw9_same, hw9x]
        rw [cleanNineAt_prefix hpre h9le]
        by_cases hcl : cleanNineAt xs seed = true
        · simp [hcl]
        · have hclf : cleanNineAt xs seed = false := Bool.eq_false_iff.mpr hcl
          simp only [hclf, Bool.false_eq_true, ↓reduceIte, hw9y]
          by_cases hcap : seed + 9 ≤ t
          · simp only [hcap, decide_true, Bool.and_self, ↓reduceIte]
            by_cases heq : t = seed + 9
            · subst heq
              simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, nineAt_prefix hpre h9le]
            · simp [bne_iff_ne.mpr heq]
          · simp only [hcap, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              earlyTimingPullback_prefix hpre ht, extract_prefix hpre ht]
            by_cases hpb : (earlyTimingPullback xs seed t && blockExtWithin 9 (xs.extract i t)) = true
            · simp [hpb]
            · simp only [hpb, Bool.false_eq_true, ↓reduceIte]
              have hne : ∀ (zs : List (Seg P)),
                  (match Center.window? zs seed t, zs[t]? with
                   | some z, some leave => if decide (¬ z.extendsWith leave) then some 0 else none
                   | _, _ => none) ≠ some 1 := by
                intro zs h
                cases h1 : Center.window? zs seed t with
                | none => simp [h1] at h
                | some _ =>
                  cases h2 : zs[t]? with
                  | none => simp [h1, h2] at h
                  | some _ =>
                    simp only [h1, h2] at h
                    split at h <;> simp at h
              exact ⟨fun h => False.elim (hne ys h), fun h => False.elim (hne xs h)⟩
      | false =>
        have hw9y : (Center.window? ys seed (seed + 9)).isSome = false := by rw [hw9_same, hw9x]
        have hclx : cleanNineAt xs seed = false := by
          apply Bool.eq_false_iff.mpr
          intro ht9
          have := cleanNineAt_imp_window9 ht9
          rw [hw9x] at this; contradiction
        have hcly : cleanNineAt ys seed = false := by
          apply Bool.eq_false_iff.mpr
          intro ht9
          have := cleanNineAt_imp_window9 ht9
          rw [hw9y] at this; contradiction
        simp only [hclx, hcly, hw9y, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          earlyTimingPullback_prefix hpre ht, extract_prefix hpre ht]
        by_cases hpb : (earlyTimingPullback xs seed t && blockExtWithin 9 (xs.extract i t)) = true
        · simp [hpb]
        · simp only [hpb, Bool.false_eq_true, ↓reduceIte]
          by_cases hcap : seed + 9 ≤ t
          · simp [hcap]
          · simp only [hcap, ↓reduceIte]
            have hne : ∀ (zs : List (Seg P)),
                (match Center.window? zs seed t, zs[t]? with
                 | some z, some leave => if decide (¬ z.extendsWith leave) then some 0 else none
                 | _, _ => none) ≠ some 1 := by
              intro zs h
              cases h1 : Center.window? zs seed t with
              | none => simp [h1] at h
              | some _ =>
                cases h2 : zs[t]? with
                | none => simp [h1, h2] at h
                | some _ =>
                  simp only [h1, h2] at h
                  split at h <;> simp at h
            exact ⟨fun h => False.elim (hne ys h), fun h => False.elim (hne xs h)⟩

/-- 接口律 5（已确认前缀稳定）：`cleanSplitRule` 满足 `Chan.Proofs.InterfaceLaws.LawStable`。 -/
theorem cleanSplit_stable : LawStable cleanSplitRule.{u} := by
  intro A _ k xs ys past i j hcf hpre
  change (cleanSplitScore xs past i j == some 2 ||
    (evalCleanSplitState xs past i == .fresh &&
      atCarryCap CarryNineParams.default xs i j &&
      !(List.range j).any (fun t => cleanSplitClass xs past i t == some 1))) = true at hcf
  have hlen := hpre.length_le
  rcases Bool.or_eq_true_iff.mp hcf with h2 | hcap
  · -- 情形 1：cleanSplitScore = some 2
    have hs2 : cleanSplitScore xs past i j = some 2 := beq_iff_eq.mp h2
    have hbounds := cleanSplit_contracts k xs past i j (by simp [cleanSplitRule, hs2])
    have hc1 : cleanSplitClass xs past i j = some 1 ∧
        ∀ t < j, cleanSplitClass xs past i t ≠ some 1 := by
      rcases cleanSplit_score_info hs2 with ⟨_, _⟩ | ⟨hc, _ | ⟨_, hno⟩⟩
      · omega
      · omega
      · exact ⟨hc, hno⟩
    have hpx : cleanSplitRule.preferred k xs past i j = true := by
      unfold BlockRule.preferred
      simp only [cleanSplitRule, hs2, hbounds.1, hbounds.2, and_self, decide_true, Bool.true_and]
      apply List.all_eq_true.mpr; intro e he
      exact decide_eq_true (cleanSplitScore_le_two (mem_ends cleanSplitRule k xs he).2.2)
    cases hst : evalCleanSplitState xs past i with
    | invalid =>
      unfold cleanSplitClass at hc1
      split at hc1
      · simp at hc1
      · simp [hst] at hc1
    | mid e2 e3 =>
      have hsty : evalCleanSplitState ys past i = .mid e2 e3 :=
        (evalCleanSplitState_prefix hpre (by rw [hst]; intro hc; cases hc)).trans hst
      have hje2 : j = e2 := by
        unfold cleanSplitClass at hc1
        simp only [show ¬ (j > xs.length) by omega, show ¬ (j ≤ i) by omega, decide_false,
          Bool.or_self, Bool.false_eq_true, ↓reduceIte, hst] at hc1
        split at hc1
        · rename_i heq; exact beq_iff_eq.mp heq
        · simp at hc1
      have hcy1 : cleanSplitClass ys past i j = some 1 := by
        subst hje2
        unfold cleanSplitClass
        simp only [show ¬ (j > ys.length) by omega, show ¬ (j ≤ i) by omega, decide_false,
          Bool.or_self, Bool.false_eq_true, ↓reduceIte, hsty, beq_self_eq_true]
      have hcy_no : ((List.range j).any (fun t => cleanSplitClass ys past i t == some 1)) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨t, ht, hct⟩ := List.any_eq_true.mp h
        have ht' := List.mem_range.mp ht
        have hct' := beq_iff_eq.mp hct
        unfold cleanSplitClass at hct'
        split at hct'
        · contradiction
        · simp only [hsty] at hct'
          split at hct'
          · rename_i hte2; have := beq_iff_eq.mp hte2; omega
          · contradiction
      have hsy2 : cleanSplitScore ys past i j = some 2 := by
        simp [cleanSplitScore, hcy1, hcy_no]
      have hpy : cleanSplitRule.preferred k ys past i j = true := by
        unfold BlockRule.preferred
        simp only [cleanSplitRule, hsy2, hbounds.1, show j ≤ ys.length by omega, and_self, decide_true, Bool.true_and]
        apply List.all_eq_true.mpr; intro e he
        exact decide_eq_true (cleanSplitScore_le_two (mem_ends cleanSplitRule k ys he).2.2)
      refine ⟨by simp [cleanSplitRule, hs2], hpx, ?_, hpy, ?_⟩
      · change cleanSplitScore ys past i j = cleanSplitScore xs past i j
        rw [hsy2, hs2]
      · change (cleanSplitScore ys past i j == some 2 || _) = true
        simp [hsy2]
    | last e3 =>
      have hsty : evalCleanSplitState ys past i = .last e3 :=
        (evalCleanSplitState_prefix hpre (by rw [hst]; intro hc; cases hc)).trans hst
      have hje3 : j = e3 := by
        unfold cleanSplitClass at hc1
        simp only [show ¬ (j > xs.length) by omega, show ¬ (j ≤ i) by omega, decide_false,
          Bool.or_self, Bool.false_eq_true, ↓reduceIte, hst] at hc1
        split at hc1
        · rename_i heq; exact beq_iff_eq.mp heq
        · simp at hc1
      have hcy1 : cleanSplitClass ys past i j = some 1 := by
        subst hje3
        unfold cleanSplitClass
        simp only [show ¬ (j > ys.length) by omega, show ¬ (j ≤ i) by omega, decide_false,
          Bool.or_self, Bool.false_eq_true, ↓reduceIte, hsty, beq_self_eq_true]
      have hcy_no : ((List.range j).any (fun t => cleanSplitClass ys past i t == some 1)) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨t, ht, hct⟩ := List.any_eq_true.mp h
        have ht' := List.mem_range.mp ht
        have hct' := beq_iff_eq.mp hct
        unfold cleanSplitClass at hct'
        split at hct'
        · contradiction
        · simp only [hsty] at hct'
          split at hct'
          · rename_i hte3; have := beq_iff_eq.mp hte3; omega
          · contradiction
      have hsy2 : cleanSplitScore ys past i j = some 2 := by
        simp [cleanSplitScore, hcy1, hcy_no]
      have hpy : cleanSplitRule.preferred k ys past i j = true := by
        unfold BlockRule.preferred
        simp only [cleanSplitRule, hsy2, hbounds.1, show j ≤ ys.length by omega, and_self, decide_true, Bool.true_and]
        apply List.all_eq_true.mpr; intro e he
        exact decide_eq_true (cleanSplitScore_le_two (mem_ends cleanSplitRule k ys he).2.2)
      refine ⟨by simp [cleanSplitRule, hs2], hpx, ?_, hpy, ?_⟩
      · change cleanSplitScore ys past i j = cleanSplitScore xs past i j
        rw [hsy2, hs2]
      · change (cleanSplitScore ys past i j == some 2 || _) = true
        simp [hsy2]
    | fresh =>
      have hs_ex : ∃ seed, firstSeedFrom xs i = some seed := by
        unfold cleanSplitClass at hc1
        simp only [show ¬ (j > xs.length) by omega, show ¬ (j ≤ i) by omega, decide_false,
          Bool.or_self, Bool.false_eq_true, ↓reduceIte, hst] at hc1
        cases hs : firstSeedFrom xs i with
        | none => simp [hs] at hc1
        | some seed => exact ⟨seed, rfl⟩
      obtain ⟨seed, hseed⟩ := hs_ex
      have hw9_same : (Center.window? ys seed (seed + 9)).isSome =
          (Center.window? xs seed (seed + 9)).isSome := by
        cases hw9x : (Center.window? xs seed (seed + 9)).isSome with
        | true =>
          obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp hw9x
          have h9le : seed + 9 ≤ xs.length := (window?_le_len hz9).2
          rw [window?_prefix hpre h9le, hz9]; rfl
        | false =>
          have hpb : earlyTimingPullback xs seed j = true := by
            have h1 := hc1.1
            unfold cleanSplitClass at h1
            simp only [show ¬ (j > xs.length) by omega, show ¬ (j ≤ i) by omega, decide_false,
              Bool.or_self, Bool.false_eq_true, ↓reduceIte, hst, hseed] at h1
            split at h1
            · contradiction
            · have hclx : cleanNineAt xs seed = false := by
                apply Bool.eq_false_iff.mpr
                intro ht9
                have := cleanNineAt_imp_window9 ht9
                rw [hw9x] at this; contradiction
              simp only [hclx, hw9x, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h1
              split at h1
              · rename_i hpb_and; exact (Bool.and_eq_true_iff.mp hpb_and).1
              · split at h1
                · contradiction
                · cases h1' : Center.window? xs seed j with
                  | none => simp [h1'] at h1
                  | some _ =>
                    cases h2' : xs[j]? with
                    | none => simp [h1', h2'] at h1
                    | some _ =>
                      simp only [h1', h2'] at h1
                      split at h1 <;> simp at h1
          exact window9_none_of_earlyTimingPullback hpre hw9x hpb
      have hcy1 : cleanSplitClass ys past i j = some 1 :=
        (cleanSplitClass_fresh_eq_one_prefix hpre hst hseed hbounds.2 hw9_same).mpr hc1.1
      have hcy_no : ((List.range j).any (fun t => cleanSplitClass ys past i t == some 1)) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨t, ht, hct⟩ := List.any_eq_true.mp h
        have ht' := List.mem_range.mp ht
        have hct' := (cleanSplitClass_fresh_eq_one_prefix hpre hst hseed (by omega) hw9_same).mp (beq_iff_eq.mp hct)
        exact hc1.2 t ht' hct'
      have hsy2 : cleanSplitScore ys past i j = some 2 := by
        simp [cleanSplitScore, hcy1, hcy_no]
      have hpy : cleanSplitRule.preferred k ys past i j = true := by
        unfold BlockRule.preferred
        simp only [cleanSplitRule, hsy2, hbounds.1, show j ≤ ys.length by omega, and_self, decide_true, Bool.true_and]
        apply List.all_eq_true.mpr; intro e he
        exact decide_eq_true (cleanSplitScore_le_two (mem_ends cleanSplitRule k ys he).2.2)
      refine ⟨by simp [cleanSplitRule, hs2], hpx, ?_, hpy, ?_⟩
      · change cleanSplitScore ys past i j = cleanSplitScore xs past i j
        rw [hsy2, hs2]
      · change (cleanSplitScore ys past i j == some 2 || _) = true
        simp [hsy2]
  · -- 情形 2：.fresh + atCarryCap + 无更早 some 1
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcap
    obtain ⟨⟨hst, hat⟩, hno⟩ := hcap
    have hsty : evalCleanSplitState ys past i = .fresh :=
      (evalCleanSplitState_prefix hpre (by rw [hst]; decide)).trans hst
    unfold atCarryCap at hat
    have hhat : (firstSeedFrom xs i).any (fun seed => j == seed + 9 && (Center.window? xs seed j).isSome) = true :=
      hat
    cases hseed : firstSeedFrom xs i with
    | none => simp [hseed] at hhat
    | some seed =>
      simp only [hseed, Option.any_some, Bool.and_eq_true, beq_iff_eq] at hhat
      obtain ⟨hj_eq, hwin9⟩ := hhat
      subst hj_eq
      obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp hwin9
      have h9le : seed + 9 ≤ xs.length := (window?_le_len hz9).2
      have hinfo := firstSeedFrom_info hseed
      have hsy := firstSeedFrom_prefix hpre hseed
      have hwin9y : (Center.window? ys seed (seed + 9)).isSome = true := by
        rw [window?_prefix hpre h9le, hz9]; rfl
      have hw9_same : (Center.window? ys seed (seed + 9)).isSome =
          (Center.window? xs seed (seed + 9)).isSome := by rw [hwin9y, hwin9]
      have hnot_clean : cleanNineAt xs seed = false := by
        apply Bool.eq_false_iff.mpr
        intro hcl
        have hc3 : cleanSplitClass xs past i (seed + 3) = some 1 := by
          unfold cleanSplitClass
          simp [show ¬ (seed + 3 > xs.length) by omega, show ¬ (seed + 3 ≤ i) by omega,
            hst, hseed, hcl]
        have htr : ((List.range (seed + 9)).any (fun t => cleanSplitClass xs past i t == some 1)) = true :=
          List.any_eq_true.mpr ⟨seed + 3, List.mem_range.mpr (by omega), beq_iff_eq.mpr hc3⟩
        rw [hno] at htr; contradiction
      have hnot_clean_y : cleanNineAt ys seed = false := by
        rw [cleanNineAt_prefix hpre h9le, hnot_clean]
      have hno_y : ((List.range (seed + 9)).any (fun t => cleanSplitClass ys past i t == some 1)) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨t, ht, hct⟩ := List.any_eq_true.mp h
        have ht' := List.mem_range.mp ht
        have hct' := (cleanSplitClass_fresh_eq_one_prefix hpre hst hseed (by omega) hw9_same).mp (beq_iff_eq.mp hct)
        have htr : ((List.range (seed + 9)).any (fun t => cleanSplitClass xs past i t == some 1)) = true :=
          List.any_eq_true.mpr ⟨t, ht, beq_iff_eq.mpr hct'⟩
        rw [hno] at htr; contradiction
      have hcls_eq : cleanSplitClass ys past i (seed + 9) = cleanSplitClass xs past i (seed + 9) := by
        unfold cleanSplitClass
        simp only [show ¬ (seed + 9 > xs.length) by omega,
          show ¬ (seed + 9 > ys.length) by omega,
          show ¬ (seed + 9 ≤ i) by omega,
          decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          hst, hsty, hseed, hsy,
          show ¬ (seed + 9 < seed + 3) by omega,
          hnot_clean, hnot_clean_y,
          le_refl, decide_true, hwin9, hwin9y, Bool.and_self, bne_self_eq_false,
          nineAt_prefix hpre h9le]
      have hcls_some : cleanSplitClass xs past i (seed + 9) = some 1 ∨
          cleanSplitClass xs past i (seed + 9) = some 0 := by
        unfold cleanSplitClass
        simp only [show ¬ (seed + 9 > xs.length) by omega,
          show ¬ (seed + 9 ≤ i) by omega,
          decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          hst, hseed, show ¬ (seed + 9 < seed + 3) by omega,
          hnot_clean, le_refl, decide_true, hwin9, Bool.and_self, bne_self_eq_false]
        cases nineAt xs seed <;> simp
      have hscore_eq : cleanSplitScore ys past i (seed + 9) = cleanSplitScore xs past i (seed + 9) := by
        unfold cleanSplitScore
        rw [hcls_eq, hno, hno_y]
      have hcf_y : cleanSplitRule.confirmed k ys past i (seed + 9) = true := by
        change (cleanSplitScore ys past i (seed + 9) == some 2 ||
          (evalCleanSplitState ys past i == .fresh &&
            atCarryCap CarryNineParams.default ys i (seed + 9) &&
            !(List.range (seed + 9)).any (fun t => cleanSplitClass ys past i t == some 1))) = true
        apply Bool.or_eq_true_iff.mpr
        right
        simp [hsty, atCarryCap, carrySeed?, carryStart, CarryNineParams.default, hsy, hwin9y, hno_y]
      rcases hcls_some with h1 | h0
      · have hsx2 : cleanSplitScore xs past i (seed + 9) = some 2 := by simp [cleanSplitScore, h1, hno]
        have hsy2 : cleanSplitScore ys past i (seed + 9) = some 2 := hscore_eq.trans hsx2
        have hpx : cleanSplitRule.preferred k xs past i (seed + 9) = true := by
          unfold BlockRule.preferred
          simp only [cleanSplitRule, hsx2, show i < seed + 9 by omega, h9le, and_self, decide_true, Bool.true_and]
          apply List.all_eq_true.mpr; intro e he
          exact decide_eq_true (cleanSplitScore_le_two (mem_ends cleanSplitRule k xs he).2.2)
        have hpy : cleanSplitRule.preferred k ys past i (seed + 9) = true := by
          unfold BlockRule.preferred
          simp only [cleanSplitRule, hsy2, show i < seed + 9 by omega, show seed + 9 ≤ ys.length by omega, and_self, decide_true, Bool.true_and]
          apply List.all_eq_true.mpr; intro e he
          exact decide_eq_true (cleanSplitScore_le_two (mem_ends cleanSplitRule k ys he).2.2)
        exact ⟨by simp [cleanSplitRule, hsx2], hpx, hscore_eq, hpy, hcf_y⟩
      · have hsx0 : cleanSplitScore xs past i (seed + 9) = some 0 := by simp [cleanSplitScore, h0]
        have hsy0 : cleanSplitScore ys past i (seed + 9) = some 0 := hscore_eq.trans hsx0
        have hall0 : ∀ (zs : List (Seg A)),
            evalCleanSplitState zs past i = .fresh →
            firstSeedFrom zs i = some seed →
            (Center.window? zs seed (seed + 9)).isSome = true →
            cleanSplitClass zs past i (seed + 9) = some 0 →
            ((List.range (seed + 9)).any (fun t => cleanSplitClass zs past i t == some 1)) = false →
            ∀ m sc, cleanSplitScore zs past i m = some sc → sc ≤ 0 := by
          intro zs hstz hsz hzw hc0 hnoz m sc hsc
          unfold cleanSplitScore at hsc
          cases hcm : cleanSplitClass zs past i m with
          | none => simp [hcm] at hsc
          | some cls =>
            cases cls with
            | zero => simp [hcm] at hsc; omega
            | succ n =>
              cases n with
              | zero =>
                exfalso
                rcases Nat.lt_trichotomy m (seed + 9) with hlt | rfl | hgt
                · have htr : ((List.range (seed + 9)).any (fun t => cleanSplitClass zs past i t == some 1)) = true :=
                    List.any_eq_true.mpr ⟨m, List.mem_range.mpr hlt, beq_iff_eq.mpr hcm⟩
                  rw [hnoz] at htr; contradiction
                · rw [hc0] at hcm; contradiction
                · rw [cleanSplitClass_fresh_gt9_none hstz hsz hzw hgt] at hcm; contradiction
              | succ _ => simp [hcm] at hsc
        have hpx : cleanSplitRule.preferred k xs past i (seed + 9) = true := by
          unfold BlockRule.preferred
          simp only [cleanSplitRule, hsx0, show i < seed + 9 by omega, h9le, and_self, decide_true, Bool.true_and]
          apply List.all_eq_true.mpr; intro e he
          exact decide_eq_true (hall0 xs hst hseed hwin9 h0 hno e.1 e.2 (mem_ends cleanSplitRule k xs he).2.2)
        have hpy : cleanSplitRule.preferred k ys past i (seed + 9) = true := by
          unfold BlockRule.preferred
          simp only [cleanSplitRule, hsy0, show i < seed + 9 by omega, show seed + 9 ≤ ys.length by omega, and_self, decide_true, Bool.true_and]
          apply List.all_eq_true.mpr; intro e he
          exact decide_eq_true (hall0 ys hsty hsy hwin9y (hcls_eq.trans h0) hno_y e.1 e.2 (mem_ends cleanSplitRule k ys he).2.2)
        exact ⟨by simp [cleanSplitRule, hsx0], hpx, hscore_eq, hpy, hcf_y⟩

/-- 主干五项接口律合取：`cleanSplitRule` 满足 `Chan.Defs.Level.InterfaceLaws`。 -/
theorem cleanSplit_interfaceLaws : InterfaceLaws cleanSplitRule.{u} :=
  interfaceLaws_of_clauses
    cleanSplit_contracts
    cleanSplit_seeded
    cleanSplit_orderInvariant
    cleanSplit_mirrorInvariant
    cleanSplit_stable

end Stability

section CanonicalTowerAndCarryBound

variable {P : Type u} [LinearOrder P]

/-- 顶层只查起点 0 的规范塔存在与切点唯一：对任意有限交替段列与方向策略，`cleanSplitRule`
存在切点唯一的 `Chan.Defs.Level.LocalCanonicalDecomp`。 -/
theorem cleanSplit_localCanonical_unique (dir : CoarseDirPolicy) (base : AltSeq P) :
    LocalCanonicalUnique cleanSplitRule.{u} dir base :=
  localCanonical_exists_unique cleanSplit_det (cleanSplit_minThree (A := P))

/-- 子类型对象唯一版：对任意有限交替段列与方向策略，`cleanSplitRule` 的
`Chan.Defs.Level.LocalCanonicalDecomp` 存在且在相等意义下唯一。 -/
theorem cleanSplit_localCanonical_exists_eq (dir : CoarseDirPolicy) (base : AltSeq P) :
    ∃ a : LocalCanonicalDecomp cleanSplitRule.{u} dir base,
      ∀ b : LocalCanonicalDecomp cleanSplitRule.{u} dir base, a = b :=
  localCanonical_exists_eq_of_unique (cleanSplit_localCanonical_unique dir base)

/-- 主干规格闭环：对任意方向策略与历史抽取器，`cleanSplitRule` 满足
`Chan.Defs.Limits.CanonicalUniqueSpec`。 -/
theorem cleanSplit_canonicalUniqueSpec (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P) :
    CanonicalUniqueSpec cleanSplitRule.{u} dir extractBase :=
  canonicalUniqueSpec_of_det_minThree extractBase cleanSplit_det cleanSplit_minThree

/-- 单核延伸有界律：`cleanSplitRule` 满足 `Chan.Defs.Level.CarryBoundedProp cleanSplitRule 9`，
即任意合法块内各起点的单核连续延伸长度均不超过 9。 -/
theorem cleanSplit_carryBounded9 : CarryBoundedProp cleanSplitRule.{u} 9 := by
  intro A _ k xs past i
  unfold CarryBounded
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨hij, hjlen, hrank⟩ := mem_ends cleanSplitRule k xs he
  have hmin3 := cleanSplit_minThree k xs past i e.1 e.2 hrank
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hmin3, ?_⟩
  have hlen_ext : (xs.extract i e.1).length = e.1 - i := by
    simp only [List.extract, List.length_take, List.length_drop]
    omega
  have hex_le_len : ∀ (blk : List (Seg A)) (m : Nat), extRun blk m ≤ blk.length - m := by
    intro blk m
    unfold extRun
    cases hd : blk.drop m with
    | nil => dsimp only; omega
    | cons a l1 =>
      cases l1 with
      | nil => dsimp only; omega
      | cons b l2 =>
        cases l2 with
        | nil => dsimp only; omega
        | cons c tail =>
          have hdl : 3 + tail.length = blk.length - m := by
            have := congrArg List.length hd
            simp only [List.length_drop, List.length_cons] at this
            omega
          dsimp only
          split
          · rename_i hbd
            have htw := (List.takeWhile_prefix (l := tail)
              (p := fun s : Seg A => decide (overlaps (⟨(seedBounds a b c).1, (seedBounds a b c).2, hbd⟩ : Bar A) s.range))).length_le
            omega
          · omega
  have hcls : ∃ cls, cleanSplitClass xs past i e.1 = some cls := by
    change cleanSplitScore xs past i e.1 = some e.2 at hrank
    unfold cleanSplitScore at hrank
    cases hc : cleanSplitClass xs past i e.1 with
    | none => simp [hc] at hrank
    | some cls => exact ⟨cls, rfl⟩
  obtain ⟨cls, hcls⟩ := hcls
  have hval := evalCleanSplitState_valid xs past i
  unfold cleanSplitClass at hcls
  simp only [show ¬ (e.1 > xs.length) by omega, show ¬ (e.1 ≤ i) by omega, decide_false,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hcls
  cases hst : evalCleanSplitState xs past i with
  | invalid => simp [hst] at hcls
  | mid e2 e3 =>
    rw [hst] at hval
    obtain ⟨he2, _, _, _, _⟩ := hval
    simp only [hst] at hcls
    split at hcls
    · rename_i hje
      have hjeq : e.1 = i + 3 := (beq_iff_eq.mp hje).trans he2
      unfold blockExtWithin
      apply List.all_eq_true.mpr
      intro m _
      have := hex_le_len (xs.extract i e.1) m
      rw [hlen_ext] at this
      exact decide_eq_true (by omega)
    · contradiction
  | last e3 =>
    rw [hst] at hval
    obtain ⟨he3, _, _⟩ := hval
    simp only [hst] at hcls
    split at hcls
    · rename_i hje
      have hjeq : e.1 = i + 3 := (beq_iff_eq.mp hje).trans he3
      unfold blockExtWithin
      apply List.all_eq_true.mpr
      intro m _
      have := hex_le_len (xs.extract i e.1) m
      rw [hlen_ext] at this
      exact decide_eq_true (by omega)
    · contradiction
  | fresh =>
    simp only [hst] at hcls
    cases hs : firstSeedFrom xs i with
    | none => simp [hs] at hcls
    | some seed =>
      have hinfo := firstSeedFrom_info hs
      have hlead_zero : ∀ m, m < seed - i → extRun (xs.extract i e.1) m = 0 := by
        intro m hm
        unfold extRun
        cases hd : (xs.extract i e.1).drop m with
        | nil => rfl
        | cons a l1 =>
          cases l1 with
          | nil => rfl
          | cons b l2 =>
            cases l2 with
            | nil => rfl
            | cons c tail =>
              dsimp only
              split
              · rename_i hseed_ok
                exfalso
                have hlen_rem : 3 ≤ (xs.extract i e.1).length - m := by
                  have := congrArg List.length hd
                  simp only [List.length_drop, List.length_cons] at this
                  omega
                have hle3 : i + m + 3 ≤ e.1 := by omega
                have hex3 : xs.extract (i + m) (i + m + 3) = [a, b, c] := by
                  have htake3 : ((xs.extract i e.1).drop m).take 3 = [a, b, c] := by rw [hd]; rfl
                  have h1 : xs.extract (i + m) (i + m + 3) = ((xs.extract i e.1).drop m).take 3 := by
                    apply List.ext_getElem
                    · simp [List.extract]; omega
                    · intro idx _ _
                      simp only [List.extract, List.getElem_take, List.getElem_drop]
                      congr 1; omega
                  rw [h1, htake3]
                have hw3 : (Center.window? xs (i + m) (i + m + 3)).isSome = true := by
                  unfold Center.window?
                  simp only [show ¬ (i + m + 3 > xs.length) by omega, ↓reduceIte, hex3]
                  rw [dite_eq_left hseed_ok]
                  have hempty : ∀ s ∈ ([] : List (Seg A)),
                      overlaps (⟨(seedBounds a b c).1, (seedBounds a b c).2, hseed_ok⟩ : Bar A) s.range := by
                    simp
                  rw [dite_eq_left hempty]
                  rfl
                have hfalse := hinfo.2.2 (i + m) (by omega) (by omega)
                rw [hw3] at hfalse; contradiction
              · rfl
      simp only [hs] at hcls
      split at hcls
      · contradiction
      · split at hcls
        · split at hcls
          · rename_i hje
            have hjeq : e.1 = seed + 3 := beq_iff_eq.mp hje
            unfold blockExtWithin
            apply List.all_eq_true.mpr
            intro m _
            by_cases hlt : m < seed - i
            · rw [hlead_zero m hlt]; decide
            · have := hex_le_len (xs.extract i e.1) m
              rw [hlen_ext] at this
              exact decide_eq_true (by omega)
          · contradiction
        · split at hcls
          · split at hcls
            · contradiction
            · rename_i hne
              have hjeq : e.1 = seed + 9 := by simpa using hne
              unfold blockExtWithin
              apply List.all_eq_true.mpr
              intro m _
              by_cases hlt : m < seed - i
              · rw [hlead_zero m hlt]; decide
              · have := hex_le_len (xs.extract i e.1) m
                rw [hlen_ext] at this
                exact decide_eq_true (by omega)
          · split at hcls
            · rename_i hpb
              exact (Bool.and_eq_true_iff.mp hpb).2
            · split at hcls
              · contradiction
              · rename_i hlt9
                unfold blockExtWithin
                apply List.all_eq_true.mpr
                intro m _
                by_cases hlt : m < seed - i
                · rw [hlead_zero m hlt]; decide
                · have := hex_le_len (xs.extract i e.1) m
                  rw [hlen_ext] at this
                  exact decide_eq_true (by omega)

end CanonicalTowerAndCarryBound

end Chan.Proofs.CleanSplit
