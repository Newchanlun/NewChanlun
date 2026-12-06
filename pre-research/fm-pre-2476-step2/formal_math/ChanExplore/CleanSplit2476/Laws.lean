import ChanExplore.CleanSplit2476.Defs

/-!
# 票 #2476 第二步：B 项全部结构性质与在线确认时刻证明

本文件证明 `cleanSplitRule` 满足全部 8 项结构性质及组合规格：
1. 规则级唯一占优 `cleanSplit_det : DeterministicRule cleanSplitRule`；
2. 合法块至少三段 `cleanSplit_minThree : MinThree cleanSplitRule`；
3. 五项接口律逐项：
   - `cleanSplit_contracts : LawContracts cleanSplitRule`
   - `cleanSplit_seeded : LawSeeded cleanSplitRule`
   - `cleanSplit_orderInvariant : LawOrderInvariant cleanSplitRule`
   - `cleanSplit_mirrorInvariant : LawMirrorInvariant cleanSplitRule`
   - `cleanSplit_stable : LawStable cleanSplitRule`
   及主干合取 `cleanSplit_interfaceLaws : InterfaceLaws cleanSplitRule`；
4. 主干规范塔（顶层只查起点 0）存在与唯一：
   - `cleanSplit_localCanonical_unique`
   - `cleanSplit_localCanonical_exists_eq`
   - `cleanSplit_canonicalUniqueSpec`
5. 在线确认时刻定理 `cleanSplit_online_timing_cleanNine` 与 `cleanSplit_online_timing_not_cleanNine`
   以及单核延伸有界律 `cleanSplit_carryBounded9`。
-/

namespace ChanExplore.CleanSplit2476

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Limits Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws

universe u

section BasicHelpers

variable {P Q : Type u} [LinearOrder P] [LinearOrder Q]

theorem canSeedCenter_prefix {xs ys : List (Seg P)} (h : xs <+: ys) {k : Nat}
    (hk : k + 3 ≤ xs.length) :
    Center.CanSeedCenter ys k = Center.CanSeedCenter xs k := by
  obtain ⟨t, rfl⟩ := h
  unfold Center.CanSeedCenter
  rw [List.getElem?_append_left (by omega),
      List.getElem?_append_left (by omega),
      List.getElem?_append_left (by omega)]

theorem cleanNineAt_imp_nineAt {xs : List (Seg P)} {seed : Nat}
    (h : cleanNineAt xs seed = true) : nineAt xs seed = true := by
  unfold cleanNineAt at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1

theorem cleanNineAt_imp_window9 {xs : List (Seg P)} {seed : Nat}
    (h : cleanNineAt xs seed = true) : (Center.window? xs seed (seed + 9)).isSome = true := by
  have hna := cleanNineAt_imp_nineAt h
  unfold nineAt at hna
  exact (Bool.and_eq_true_iff.mp hna).1

theorem cleanNineAt_imp_seeds {xs : List (Seg P)} {seed : Nat}
    (h : cleanNineAt xs seed = true) :
    Center.CanSeedCenter xs seed = true ∧
    Center.CanSeedCenter xs (seed + 3) = true ∧
    Center.CanSeedCenter xs (seed + 6) = true := by
  unfold cleanNineAt at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

theorem cleanNineAt_prefix {xs ys : List (Seg P)} (h : xs <+: ys) {seed : Nat}
    (hb : seed + 9 ≤ xs.length) :
    cleanNineAt ys seed = cleanNineAt xs seed := by
  unfold cleanNineAt
  rw [nineAt_prefix h hb,
      canSeedCenter_prefix h (by omega),
      canSeedCenter_prefix h (by omega),
      canSeedCenter_prefix h hb]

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

theorem extRun_prefix_of_lt {xs ys : List (Seg P)} (h : xs <+: ys) {s : Nat}
    (hs : (Center.window? xs s (s + 3)).isSome = true)
    (hlt : s + extRun xs s < xs.length) :
    extRun ys s = extRun xs s := by
  obtain ⟨r, rfl⟩ := h
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hs
  have hlen3 : s + 3 ≤ xs.length := (window?_le_len hz).2
  unfold extRun
  rw [List.drop_append_of_le_length (by omega)]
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
        have hdlen : 3 + tail.length = xs.length - s := by
          have := congrArg List.length hd
          simp only [List.length_drop, List.length_cons] at this
          omega
        unfold extRun at hlt
        rw [hd] at hlt
        simp only [List.cons_append]
        split
        · rename_i hseed
          simp only [hseed, ↓reduceDIte] at hlt
          congr 1
          rw [takeWhile_append_of_lt _ tail r (by omega)]
        · rename_i hnoseed
          simp only [hnoseed, ↓reduceDIte] at hlt
          rfl

theorem window?_eq_some_of_extRun {xs : List (Seg P)} {s j : Nat} {z : Center P}
    (hw : Center.window? xs s j = some z) : j ≤ s + extRun xs s := by
  have wf := win_fields hw
  have hlen : j ≤ xs.length := wf.2.2
  have hge3 : s + 3 ≤ j := wf.2.1
  have hex : xs.extract s j = z.a :: z.b :: z.c :: z.more := wf.1
  have hd_pref : xs.extract s j <+: xs.drop s := by
    simp only [List.extract]
    exact List.take_prefix (j - s) (xs.drop s)
  rw [hex] at hd_pref
  obtain ⟨rest, hdrop⟩ := hd_pref
  unfold extRun
  rw [← hdrop]
  simp only [List.cons_append, z.seed, ↓reduceDIte]
  have htw : z.more.length ≤
      ((z.more ++ rest).takeWhile (fun t =>
        decide (overlaps ⟨(seedBounds z.a z.b z.c).1, (seedBounds z.a z.b z.c).2, z.seed⟩ t.range))).length := by
    have hgen : ∀ (p : Seg P → Bool) (l : List (Seg P)),
        (∀ t ∈ l, p t = true) → l.length ≤ ((l ++ rest).takeWhile p).length := by
      intro p l hl
      induction l with
      | nil => simp
      | cons u us ih =>
        simp only [List.cons_append, List.takeWhile_cons,
          hl u (List.mem_cons_self ..), ↓reduceIte, List.length_cons]
        have := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
        omega
    exact hgen _ z.more (fun t ht => decide_eq_true (z.extension t ht))
  have hmlen : j - s = 3 + z.more.length := by
    have := congrArg List.length hex
    simp only [List.extract, List.length_take, List.length_drop, List.length_cons] at this
    omega
  omega

theorem canSeedCenter_mapEmb (f : OrderEmb P Q) (xs : List (Seg P)) (k : Nat) :
    Center.CanSeedCenter (xs.map (Seg.mapEmb f)) k = Center.CanSeedCenter xs k := by
  unfold Center.CanSeedCenter
  simp only [List.getElem?_map]
  cases xs[k]? with
  | none => rfl
  | some a =>
    cases xs[k + 1]? with
    | none => rfl
    | some b =>
      cases xs[k + 2]? with
      | none => rfl
      | some c =>
        simp only [Option.map_some, mapSeg_seedBounds]
        exact decide_eq_decide.mpr (f.le_iff _ _)

theorem cleanNineAt_mapEmb (f : OrderEmb P Q) (xs : List (Seg P)) (seed : Nat) :
    cleanNineAt (xs.map (Seg.mapEmb f)) seed = cleanNineAt xs seed := by
  unfold cleanNineAt
  rw [nineAt_mapEmb, canSeedCenter_mapEmb, canSeedCenter_mapEmb, canSeedCenter_mapEmb]

theorem canSeedCenter_dual (xs : List (Seg P)) (k : Nat) :
    Center.CanSeedCenter (xs.map dualSeg) k = Center.CanSeedCenter xs k := by
  unfold Center.CanSeedCenter
  simp only [List.getElem?_map]
  cases xs[k]? with
  | none => rfl
  | some a =>
    cases xs[k + 1]? with
    | none => rfl
    | some b =>
      cases xs[k + 2]? with
      | none => rfl
      | some c =>
        simp only [Option.map_some, dualSeg_seedBounds]
        exact decide_eq_decide.mpr OrderDual.toDual_le_toDual

theorem cleanNineAt_dual (xs : List (Seg P)) (seed : Nat) :
    cleanNineAt (xs.map dualSeg) seed = cleanNineAt xs seed := by
  unfold cleanNineAt
  rw [nineAt_dual, canSeedCenter_dual, canSeedCenter_dual, canSeedCenter_dual]

end BasicHelpers

section StateMachine

variable {P Q : Type u} [LinearOrder P] [LinearOrder Q]

/-- 状态不变式：从任意 `past` 走到的非 `.invalid` 状态在位置 `i` 满足块尾与成核条件。 -/
def CleanSplitState.Valid (xs : List (Seg P)) (i : Nat) : CleanSplitState → Prop
  | .invalid => True
  | .fresh => True
  | .mid e2 e3 =>
      e2 = i + 3 ∧ e3 = i + 6 ∧ e3 ≤ xs.length ∧
        Center.CanSeedCenter xs i = true ∧ Center.CanSeedCenter xs e2 = true
  | .last e3 =>
      e3 = i + 3 ∧ e3 ≤ xs.length ∧ Center.CanSeedCenter xs i = true

theorem stepCleanSplitState_valid (xs : List (Seg P)) {st : CleanSplitState} {cur next : Nat}
    (hv : st.Valid xs cur) :
    (stepCleanSplitState xs st cur next).Valid xs next := by
  unfold stepCleanSplitState
  split
  · trivial
  · cases st with
    | invalid => trivial
    | mid e2 e3 =>
      obtain ⟨he2, he3, hlen, _, hce2⟩ := hv
      dsimp only
      split
      · rename_i hne
        have hEq : next = e2 := beq_iff_eq.mp hne
        subst hEq
        exact ⟨by omega, hlen, hce2⟩
      · trivial
    | last e3 =>
      dsimp only
      split <;> trivial
    | fresh =>
      dsimp only
      cases hs : firstSeedFrom xs cur with
      | none => trivial
      | some s =>
        dsimp only
        split
        · rename_i hw9
          split
          · rename_i hclean
            split
            · rename_i hne
              have hEq : next = s + 3 := beq_iff_eq.mp hne
              subst hEq
              obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp hw9
              have h9le : s + 9 ≤ xs.length := (window?_le_len hz9).2
              have hseeds := cleanNineAt_imp_seeds hclean
              exact ⟨by omega, by omega, h9le, hseeds.2.1, hseeds.2.2⟩
            · trivial
          · split <;> trivial
        · split <;> trivial

theorem walkCleanSplitState_valid (xs : List (Seg P)) :
    ∀ (l : List Nat) (st : CleanSplitState),
      (match l with | [] => True | i :: _ => st.Valid xs i) →
      (match l.getLast? with | none => True | some last => (walkCleanSplitState xs st l).Valid xs last)
  | [], _, _ => trivial
  | [i], st, hv => by simpa [walkCleanSplitState] using hv
  | cur :: next :: rest, st, hv => by
    simp only [walkCleanSplitState, List.getLast?_cons_cons]
    exact walkCleanSplitState_valid xs (next :: rest) (stepCleanSplitState xs st cur next)
      (stepCleanSplitState_valid xs hv)

theorem evalCleanSplitState_valid (xs : List (Seg P)) (past : List Nat) (i : Nat) :
    (evalCleanSplitState xs past i).Valid xs i := by
  unfold evalCleanSplitState
  have hlast : (past.reverse ++ [i]).getLast? = some i := by simp
  have hv := walkCleanSplitState_valid xs (past.reverse ++ [i]) .fresh (by cases past.reverse <;> trivial)
  rw [hlast] at hv
  exact hv

theorem stepCleanSplitState_prefix {xs ys : List (Seg P)} (h : xs <+: ys)
    {st : CleanSplitState} {cur next : Nat}
    (hne : stepCleanSplitState xs st cur next ≠ .invalid) :
    stepCleanSplitState ys st cur next = stepCleanSplitState xs st cur next := by
  have hlen := h.length_le
  unfold stepCleanSplitState at hne ⊢
  by_cases hbd : (decide (cur < next) && decide (next ≤ xs.length)) = true
  · have hbd' : (decide (cur < next) && decide (next ≤ ys.length)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd ⊢
      exact ⟨hbd.1, by omega⟩
    simp only [hbd, hbd', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hne ⊢
    cases st with
    | invalid => exact (hne rfl).elim
    | mid e2 e3 => rfl
    | last e3 => rfl
    | fresh =>
      cases hs : firstSeedFrom xs cur with
      | none => exact (hne (by simp [hs])).elim
      | some s =>
        have hsy := firstSeedFrom_prefix h hs
        simp only [hs, hsy] at hne ⊢
        cases hw9 : (Center.window? xs s (s + 9)).isSome with
        | true =>
          obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp hw9
          have h9le : s + 9 ≤ xs.length := (window?_le_len hz9).2
          have hw9y : (Center.window? ys s (s + 9)).isSome = true := by
            rw [window?_prefix h h9le, hz9]; rfl
          simp only [hw9y, ↓reduceIte, cleanNineAt_prefix h h9le]
        | false =>
          simp only [hw9, Bool.false_eq_true, ↓reduceIte] at hne
          have hlt : s + extRun xs s < xs.length := by
            by_contra hge
            simp [hge] at hne
          have hs3 := (firstSeedFrom_info hs).2.1
          have hext_eq : extRun ys s = extRun xs s := extRun_prefix_of_lt h hs3 hlt
          have hwy9 : (Center.window? ys s (s + 9)).isSome = false := by
            apply Bool.eq_false_iff.mpr
            intro htrue
            obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp htrue
            have hle9 := window?_eq_some_of_extRun hz9
            rw [hext_eq] at hle9
            have h9le : s + 9 ≤ xs.length := by omega
            rw [window?_prefix h h9le] at hz9
            have : (Center.window? xs s (s + 9)).isSome = true := by rw [hz9]; rfl
            rw [hw9] at this
            contradiction
          simp only [hwy9, Bool.false_eq_true, ↓reduceIte, hext_eq]
          simp [show s + extRun xs s < xs.length from hlt, show s + extRun xs s < ys.length by omega]
  · have hbdf : (decide (cur < next) && decide (next ≤ xs.length)) = false := Bool.eq_false_iff.mpr hbd
    simp only [hbdf, Bool.not_false, ↓reduceIte] at hne
    exact (hne rfl).elim

theorem walkCleanSplitState_invalid (xs : List (Seg P)) :
    ∀ l : List Nat, walkCleanSplitState xs .invalid l = .invalid
  | [] => rfl
  | [_] => rfl
  | cur :: next :: rest => by
    have hstep : stepCleanSplitState xs .invalid cur next = .invalid := by
      unfold stepCleanSplitState
      split <;> rfl
    simp only [walkCleanSplitState, hstep]
    exact walkCleanSplitState_invalid xs (next :: rest)

theorem walkCleanSplitState_prefix {xs ys : List (Seg P)} (h : xs <+: ys) :
    ∀ (st : CleanSplitState) (l : List Nat),
      walkCleanSplitState xs st l ≠ .invalid →
      walkCleanSplitState ys st l = walkCleanSplitState xs st l
  | _, [], _ => rfl
  | _, [_], _ => rfl
  | st, cur :: next :: rest, hne => by
    simp only [walkCleanSplitState] at hne ⊢
    have hstep_ne : stepCleanSplitState xs st cur next ≠ .invalid := by
      intro hinv
      rw [hinv, walkCleanSplitState_invalid] at hne
      exact hne rfl
    rw [stepCleanSplitState_prefix h hstep_ne]
    exact walkCleanSplitState_prefix h (stepCleanSplitState xs st cur next) (next :: rest) hne

theorem evalCleanSplitState_prefix {xs ys : List (Seg P)} (h : xs <+: ys)
    {past : List Nat} {i : Nat}
    (hne : evalCleanSplitState xs past i ≠ .invalid) :
    evalCleanSplitState ys past i = evalCleanSplitState xs past i :=
  walkCleanSplitState_prefix h .fresh (past.reverse ++ [i]) hne

theorem stepCleanSplitState_mapEmb (f : OrderEmb P Q) (xs : List (Seg P))
    (st : CleanSplitState) (cur next : Nat) :
    stepCleanSplitState (xs.map (Seg.mapEmb f)) st cur next =
      stepCleanSplitState xs st cur next := by
  unfold stepCleanSplitState
  simp only [List.length_map, firstSeedFrom_mapEmb, window?_mapEmb, Option.isSome_map,
    cleanNineAt_mapEmb, extRun_mapEmb]

theorem walkCleanSplitState_mapEmb (f : OrderEmb P Q) (xs : List (Seg P)) :
    ∀ (st : CleanSplitState) (l : List Nat),
      walkCleanSplitState (xs.map (Seg.mapEmb f)) st l = walkCleanSplitState xs st l
  | _, [] => rfl
  | _, [_] => rfl
  | st, cur :: next :: rest => by
    simp only [walkCleanSplitState, stepCleanSplitState_mapEmb]
    exact walkCleanSplitState_mapEmb f xs _ (next :: rest)

theorem evalCleanSplitState_mapEmb (f : OrderEmb P Q) (xs : List (Seg P))
    (past : List Nat) (i : Nat) :
    evalCleanSplitState (xs.map (Seg.mapEmb f)) past i = evalCleanSplitState xs past i :=
  walkCleanSplitState_mapEmb f xs .fresh (past.reverse ++ [i])

theorem stepCleanSplitState_dual (xs : List (Seg P))
    (st : CleanSplitState) (cur next : Nat) :
    stepCleanSplitState (xs.map dualSeg) st cur next =
      stepCleanSplitState xs st cur next := by
  unfold stepCleanSplitState
  simp only [List.length_map, firstSeedFrom_dual, window?_dual, Option.isSome_map,
    cleanNineAt_dual, extRun_dual]

theorem walkCleanSplitState_dual (xs : List (Seg P)) :
    ∀ (st : CleanSplitState) (l : List Nat),
      walkCleanSplitState (xs.map dualSeg) st l = walkCleanSplitState xs st l
  | _, [] => rfl
  | _, [_] => rfl
  | st, cur :: next :: rest => by
    simp only [walkCleanSplitState, stepCleanSplitState_dual]
    exact walkCleanSplitState_dual xs _ (next :: rest)

theorem evalCleanSplitState_dual (xs : List (Seg P)) (past : List Nat) (i : Nat) :
    evalCleanSplitState (xs.map dualSeg) past i = evalCleanSplitState xs past i :=
  walkCleanSplitState_dual xs .fresh (past.reverse ++ [i])

end StateMachine

section InterfaceClauses

variable {P Q : Type u} [LinearOrder P] [LinearOrder Q]

/-- 块类别仅取 `none`、`some 0` 或 `some 1`。 -/
theorem cleanSplitScore_le_two {xs : List (Seg P)} {past : List Nat} {i j sc : Nat}
    (h : cleanSplitScore xs past i j = some sc) : sc ≤ 2 := by
  unfold cleanSplitScore at h
  cases hc : cleanSplitClass xs past i j with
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

/-- 接口律 1（边界合约）：`cleanSplitRule` 满足 `LawContracts`。 -/
theorem cleanSplit_contracts : LawContracts cleanSplitRule.{u} := by
  intro A _ k xs past i j h
  obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp h
  change cleanSplitScore xs past i j = some sc at hsc
  unfold cleanSplitScore at hsc
  cases hc : cleanSplitClass xs past i j with
  | none => simp [hc] at hsc
  | some cls =>
    unfold cleanSplitClass at hc
    split at hc
    · contradiction
    · rename_i hok
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hok
      exact ⟨hok.2, hok.1⟩

/-- 接口律 2（成核要求）：`cleanSplitRule` 满足 `LawSeeded`。 -/
theorem cleanSplit_seeded : LawSeeded cleanSplitRule.{u} := by
  intro A _ k xs past i j h
  obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp h
  change cleanSplitScore xs past i j = some sc at hsc
  unfold cleanSplitScore at hsc
  cases hc : cleanSplitClass xs past i j with
  | none => simp [hc] at hsc
  | some cls =>
    have hval := evalCleanSplitState_valid xs past i
    unfold cleanSplitClass at hc
    split at hc
    · contradiction
    · cases hst : evalCleanSplitState xs past i with
      | invalid => simp [hst] at hc
      | mid e2 e3 =>
        rw [hst] at hval
        obtain ⟨he2, _, _, hci, _⟩ := hval
        simp only [hst] at hc
        split at hc
        · rename_i hje2
          have hj : j = e2 := beq_iff_eq.mp hje2
          subst hj; subst he2
          refine ⟨by omega, ?_⟩
          apply List.any_eq_true.mpr
          exact ⟨0, by simp, by simpa using hci⟩
        · contradiction
      | last e3 =>
        rw [hst] at hval
        obtain ⟨he3, _, hci⟩ := hval
        simp only [hst] at hc
        split at hc
        · rename_i hje3
          have hj : j = e3 := beq_iff_eq.mp hje3
          subst hj; subst he3
          refine ⟨by omega, ?_⟩
          apply List.any_eq_true.mpr
          exact ⟨0, by simp, by simpa using hci⟩
        · contradiction
      | fresh =>
        simp only [hst] at hc
        cases hs : firstSeedFrom xs i with
        | none => simp [hs] at hc
        | some seed =>
          simp only [hs] at hc
          split at hc
          · contradiction
          · rename_i hjge
            have hinfo := firstSeedFrom_info hs
            refine ⟨by omega, ?_⟩
            apply List.any_eq_true.mpr
            refine ⟨seed - i, List.mem_range.mpr (by omega), ?_⟩
            rw [show i + (seed - i) = seed by omega]
            exact canSeedCenter_of_window3 hinfo.2.1

/-- 性质 2（合法块至少三段）：`cleanSplitRule` 满足 `MinThree`。 -/
theorem cleanSplit_minThree : MinThree cleanSplitRule.{u} := by
  intro A _ k xs past i j sc h
  exact (cleanSplit_seeded k xs past i j (by simp [h])).1

theorem cleanSplitClass_mapEmb (f : OrderEmb P Q) (xs : List (Seg P))
    (past : List Nat) (i j : Nat) :
    cleanSplitClass (xs.map (Seg.mapEmb f)) past i j = cleanSplitClass xs past i j := by
  unfold cleanSplitClass
  simp only [List.length_map, evalCleanSplitState_mapEmb]
  split
  · rfl
  · cases evalCleanSplitState xs past i with
    | invalid => rfl
    | mid e2 e3 => rfl
    | last e3 => rfl
    | fresh =>
      rw [firstSeedFrom_mapEmb]
      cases firstSeedFrom xs i with
      | none => rfl
      | some seed =>
        simp only [cleanNineAt_mapEmb, window?_mapEmb, Option.isSome_map, nineAt_mapEmb,
          earlyTimingPullback_mapEmb, extract_map, blockExtWithin_mapEmb]
        split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · split
              · rfl
              · split
                · rfl
                · simp only [List.getElem?_map]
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

theorem cleanSplitScore_mapEmb (f : OrderEmb P Q) (xs : List (Seg P))
    (past : List Nat) (i j : Nat) :
    cleanSplitScore (xs.map (Seg.mapEmb f)) past i j = cleanSplitScore xs past i j := by
  unfold cleanSplitScore
  simp only [cleanSplitClass_mapEmb]

theorem cleanSplitConfirmed_mapEmb (f : OrderEmb P Q) (xs : List (Seg P))
    (past : List Nat) (i j : Nat) :
    cleanSplitConfirmed (xs.map (Seg.mapEmb f)) past i j = cleanSplitConfirmed xs past i j := by
  unfold cleanSplitConfirmed
  simp only [cleanSplitScore_mapEmb, evalCleanSplitState_mapEmb, atCarryCap_mapEmb,
    cleanSplitClass_mapEmb]

/-- 接口律 3（序嵌入不变）：`cleanSplitRule` 满足 `LawOrderInvariant`。 -/
theorem cleanSplit_orderInvariant : LawOrderInvariant cleanSplitRule.{u} := by
  intro A B _ _ k xs f past i j
  exact ⟨cleanSplitScore_mapEmb f xs past i j, cleanSplitConfirmed_mapEmb f xs past i j⟩

theorem cleanSplitClass_dual (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    cleanSplitClass (xs.map dualSeg) past i j = cleanSplitClass xs past i j := by
  unfold cleanSplitClass
  simp only [List.length_map, evalCleanSplitState_dual]
  split
  · rfl
  · cases evalCleanSplitState xs past i with
    | invalid => rfl
    | mid e2 e3 => rfl
    | last e3 => rfl
    | fresh =>
      rw [firstSeedFrom_dual]
      cases firstSeedFrom xs i with
      | none => rfl
      | some seed =>
        simp only [cleanNineAt_dual, window?_dual, Option.isSome_map, nineAt_dual,
          earlyTimingPullback_dual, extract_map, blockExtWithin_dual]
        split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · split
              · rfl
              · split
                · rfl
                · simp only [List.getElem?_map]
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

theorem cleanSplitScore_dual (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    cleanSplitScore (xs.map dualSeg) past i j = cleanSplitScore xs past i j := by
  unfold cleanSplitScore
  simp only [cleanSplitClass_dual]

theorem cleanSplitConfirmed_dual (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    cleanSplitConfirmed (xs.map dualSeg) past i j = cleanSplitConfirmed xs past i j := by
  unfold cleanSplitConfirmed
  simp only [cleanSplitScore_dual, evalCleanSplitState_dual, atCarryCap_dual,
    cleanSplitClass_dual]

/-- 接口律 4（镜像对偶不变）：`cleanSplitRule` 满足 `LawMirrorInvariant`。 -/
theorem cleanSplit_mirrorInvariant : LawMirrorInvariant cleanSplitRule.{u} := by
  intro A _ k xs past i j
  exact ⟨cleanSplitScore_dual xs past i j, cleanSplitConfirmed_dual xs past i j⟩

end InterfaceClauses

section Determinism

variable {P : Type u} [LinearOrder P]

private theorem cleanSplit_class_zero {xs : List (Seg P)} {past : List Nat} {i j : Nat}
    (h : cleanSplitClass xs past i j = some 0) :
    evalCleanSplitState xs past i = .fresh ∧
    ∃ s, firstSeedFrom xs i = some s ∧
      ((j = s + 9 ∧ (Center.window? xs s j).isSome = true) ∨
       (j < s + 9 ∧
         ∃ (z : Center P) (v : Seg P),
           Center.window? xs s j = some z ∧ xs[j]? = some v ∧ ¬ z.extendsWith v)) := by
  unfold cleanSplitClass at h
  split at h
  · contradiction
  · cases hst : evalCleanSplitState xs past i with
    | invalid => simp [hst] at h
    | mid e2 e3 =>
      simp only [hst] at h
      split at h <;> simp at h
    | last e3 =>
      simp only [hst] at h
      split at h <;> simp at h
    | fresh =>
      refine ⟨rfl, ?_⟩
      simp only [hst] at h
      cases hs : firstSeedFrom xs i with
      | none => simp [hs] at h
      | some s =>
        refine ⟨s, rfl, ?_⟩
        simp only [hs] at h
        split at h
        · contradiction
        · split at h
          · split at h <;> simp at h
          · split at h
            · rename_i hcap
              split at h
              · contradiction
              · rename_i hjne
                have hjeq : j = s + 9 := by simpa using hjne
                have hwin : (Center.window? xs s (s + 9)).isSome = true :=
                  (Bool.and_eq_true_iff.mp hcap).2
                exact Or.inl ⟨hjeq, hjeq ▸ hwin⟩
            · split at h
              · simp at h
              · split at h
                · contradiction
                · rename_i hlt9
                  cases hw : Center.window? xs s j with
                  | none => simp [hw] at h
                  | some z =>
                    cases hv : xs[j]? with
                    | none => simp [hw, hv] at h
                    | some v =>
                      simp only [hw, hv] at h
                      split at h
                      · rename_i hnot
                        exact Or.inr ⟨by omega, z, v, rfl, rfl, of_decide_eq_true hnot⟩
                      · contradiction

private theorem cleanSplit_zero_unique {xs : List (Seg P)} {past : List Nat} {i j l : Nat}
    (a : cleanSplitClass xs past i j = some 0) (b : cleanSplitClass xs past i l = some 0) :
    j = l := by
  wlog le : j ≤ l generalizing j l
  · exact (this b a (by omega)).symm
  by_contra ne
  obtain ⟨_, s, hs, h⟩ := cleanSplit_class_zero a
  obtain ⟨_, q, hq, t⟩ := cleanSplit_class_zero b
  rw [hs] at hq
  cases hq
  rcases h with ⟨hj, _⟩ | ⟨hj, z, v, hz, hv, notext⟩
  · rcases t with ⟨hl, _⟩ | ⟨hl, _⟩
    · omega
    · omega
  · rcases t with ⟨hl, hwin⟩ | ⟨hl, z', _, hw, _, _⟩
    · obtain ⟨z', hw⟩ := Option.isSome_iff_exists.mp hwin
      exact notext (before_longer hz hw (by omega) hv)
    · exact notext (before_longer hz hw (by omega) hv)

private theorem cleanSplit_score_info {xs : List (Seg P)} {past : List Nat} {i j sc : Nat}
    (h : cleanSplitScore xs past i j = some sc) :
    (cleanSplitClass xs past i j = some 0 ∧ sc = 0) ∨
    (cleanSplitClass xs past i j = some 1 ∧
      (sc = 1 ∨ (sc = 2 ∧ ∀ t < j, cleanSplitClass xs past i t ≠ some 1))) := by
  unfold cleanSplitScore at h
  cases hc : cleanSplitClass xs past i j with
  | none => simp [hc] at h
  | some cls =>
    cases cls with
    | zero =>
      simp [hc] at h
      exact Or.inl ⟨rfl, h.symm⟩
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

private theorem cleanSplit_upgraded_score {xs : List (Seg P)} {past : List Nat} {i j : Nat}
    (h : cleanSplitClass xs past i j = some 1) :
    ∃ t, t ≤ j ∧ cleanSplitClass xs past i t = some 1 ∧ cleanSplitScore xs past i t = some 2 := by
  classical
  let S := fun t => cleanSplitClass xs past i t = some 1
  have ex : ∃ t, S t := ⟨j, h⟩
  let t := Nat.find ex
  have ht : cleanSplitClass xs past i t = some 1 := Nat.find_spec ex
  have no : ∀ l < t, ¬ S l := fun l hl => Nat.find_min ex hl
  refine ⟨t, Nat.find_min' ex h, ht, ?_⟩
  simp only [cleanSplitScore, ht]
  have fail : ((List.range t).any fun l => cleanSplitClass xs past i l == some 1) = false := by
    simpa [S] using no
  rw [fail]
  rfl

/-- 性质 1（规则级唯一占优）：`cleanSplitRule` 满足 `DeterministicRule`。 -/
theorem cleanSplit_det : DeterministicRule cleanSplitRule.{u} := by
  intro A _ k xs past i
  apply det_at
  intro j l h g
  obtain ⟨a, ha, ij, bj, maxj⟩ := pref_info _ h
  obtain ⟨b, hb, il, bl, maxl⟩ := pref_info _ g
  have mj := ranked_mem cleanSplitRule ij bj ha
  have ml := ranked_mem cleanSplitRule il bl hb
  have same : a = b := Nat.le_antisymm (maxl _ mj) (maxj _ ml)
  subst b
  change cleanSplitScore xs past i j = some a at ha
  change cleanSplitScore xs past i l = some a at hb
  rcases cleanSplit_score_info ha with ⟨cj, rfl⟩ | ⟨cj, aa⟩
  · rcases cleanSplit_score_info hb with ⟨cl, _⟩ | ⟨_, h'⟩
    · exact cleanSplit_zero_unique cj cl
    · omega
  · rcases cleanSplit_score_info hb with ⟨_, h0⟩ | ⟨cl, bb⟩
    · omega
    · rcases aa with rfl | ⟨rfl, nj⟩
      · obtain ⟨t, _, ct, st⟩ := cleanSplit_upgraded_score cj
        have ⟨it, bt⟩ := cleanSplit_contracts k xs past i t (by simp [cleanSplitRule, st])
        have h2 : (t, 2) ∈ cleanSplitRule.ends k xs past i :=
          ranked_mem cleanSplitRule it bt st
        exact False.elim (by have := maxj _ h2; omega)
      · rcases bb with bad | ⟨_, nl⟩
        · omega
        · by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hj | hl
          · exact nl _ hj cj
          · exact nj _ hl cl

end Determinism

section Stability

variable {P : Type u} [LinearOrder P]

/-- 关键引理：当 `xs` 在 `seed` 处无九段窗口却在 `j ≤ xs.length` 处触发 `earlyTimingPullback` 时，
    前枢必在 `seed + 9` 之前被回试段严格脱离，因此在任意延拓 `ys` 上也永不出现九段窗口。 -/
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
      | some ku =>
        obtain ⟨s, hs, hgt⟩ := departureIndex?_up_at_stop hu
        refine ⟨s, hs, fun hov => ?_⟩
        have h1 : s.range.lo ≤ z.core.hi := le_trans (le_max_right _ _) (le_trans hov (min_le_left _ _))
        exact not_lt.mpr h1 hgt
      | none =>
        cases hd : z.departureIndex? .down (xs.take j) with
        | none => simp [hu, hd] at hdep_some
        | some kd =>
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
      obtain ⟨r, rfl⟩ := hpre_take_y
      rw [List.getElem?_append_left hstop_lt_take]
      exact hs_take
    exact hnotext (before_longer hz_y hw9 (by omega) hs_y)

/-- 当九段窗口已成立时，任何严格大于 `seed + 9` 的位置块类别必为 `none`。 -/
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

/-- 在 `.fresh` 状态下，若 `ys` 与 `xs` 在 `seed` 处的九段窗口存在性一致，则任意 `t ≤ xs.length`
    在 `ys` 与 `xs` 上具有相同的「是否为 `some 1`」判定。 -/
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
                | some z =>
                  cases h2 : zs[t]? with
                  | none => simp [h1, h2] at h
                  | some leave =>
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
              | some z =>
                cases h2 : zs[t]? with
                | none => simp [h1, h2] at h
                | some leave =>
                  simp only [h1, h2] at h
                  split at h <;> simp at h
            exact ⟨fun h => False.elim (hne ys h), fun h => False.elim (hne xs h)⟩

/-- 接口律 5（已确认前缀稳定）：`cleanSplitRule` 满足 `LawStable`。 -/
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
      rcases cleanSplit_score_info hs2 with ⟨_, h0⟩ | ⟨hc, h1 | ⟨_, hno⟩⟩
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
                  | some z =>
                    cases h2' : xs[j]? with
                    | none => simp [h1', h2'] at h1
                    | some leave =>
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

/-- 主干五项接口律合取：`cleanSplitRule` 满足 `InterfaceLaws`。 -/
theorem cleanSplit_interfaceLaws : InterfaceLaws cleanSplitRule.{u} :=
  interfaceLaws_of_clauses
    cleanSplit_contracts
    cleanSplit_seeded
    cleanSplit_orderInvariant
    cleanSplit_mirrorInvariant
    cleanSplit_stable

end Stability

section CanonicalTowerAndOnlineTiming

variable {P : Type u} [LinearOrder P]

/-- 性质 8（主干规范塔存在且切点唯一）：对任意有限交替段列与方向策略，`cleanSplitRule` 存在切点唯一的主干局部规范塔。 -/
theorem cleanSplit_localCanonical_unique (dir : CoarseDirPolicy) (base : AltSeq P) :
    LocalCanonicalUnique cleanSplitRule.{u} dir base :=
  localCanonical_exists_unique cleanSplit_det (cleanSplit_minThree (A := P))

/-- 性质 8（子类型对象唯一版）：`LocalCanonicalDecomp` 对象存在且严格相等。 -/
theorem cleanSplit_localCanonical_exists_eq (dir : CoarseDirPolicy) (base : AltSeq P) :
    ∃ a : LocalCanonicalDecomp cleanSplitRule.{u} dir base,
      ∀ b : LocalCanonicalDecomp cleanSplitRule.{u} dir base, a = b :=
  localCanonical_exists_eq_of_unique (cleanSplit_localCanonical_unique dir base)

/-- 主干 `CanonicalUniqueSpec` 闭环成立。 -/
theorem cleanSplit_canonicalUniqueSpec (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P) :
    CanonicalUniqueSpec cleanSplitRule.{u} dir extractBase :=
  fun _ h => cleanSplit_localCanonical_unique dir (extractBase h)

/-- 在线确认时刻定理（洁净九段情形）：在第九段到达时刻（即 `xs.length ≥ seed + 9` 且 `cleanNineAt xs seed = true`），
    `cleanSplitRule` 立即给出三个块尾 `seed + 3`、`seed + 6`、`seed + 9`，得分均为 `some 2`，且三块均立即可确认
    （确认时刻与主干现行一致，均为第 9 段到达时，不晚于现行，也不事后改写）。 -/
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
  have hstep_walk : ∀ (st0 : CleanSplitState) (l : List Nat) (a b : Nat),
      walkCleanSplitState xs st0 (l ++ [a, b]) =
        stepCleanSplitState xs (walkCleanSplitState xs st0 (l ++ [a])) a b := by
    intro st0 l a b
    induction l generalizing st0 with
    | nil => rfl
    | cons x tl ih =>
      cases tl with
      | nil => rfl
      | cons y rest =>
        simp only [List.cons_append, walkCleanSplitState]
        exact ih _
  have hst_mid : evalCleanSplitState xs (i :: past) (seed + 3) = .mid (seed + 6) (seed + 9) := by
    unfold evalCleanSplitState at hst ⊢
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [hstep_walk .fresh past.reverse i (seed + 3), hst]
    unfold stepCleanSplitState
    simp [show i < seed + 3 by omega, show seed + 3 ≤ xs.length by omega, hseed, hw9, hclean]
  have hst_last : evalCleanSplitState xs ((seed + 3) :: i :: past) (seed + 6) = .last (seed + 9) := by
    unfold evalCleanSplitState at hst_mid ⊢
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [show past.reverse ++ [i, seed + 3, seed + 6] =
      (past.reverse ++ [i]) ++ [seed + 3, seed + 6] by simp]
    rw [hstep_walk .fresh (past.reverse ++ [i]) (seed + 3) (seed + 6)]
    have hmid' : walkCleanSplitState xs .fresh ((past.reverse ++ [i]) ++ [seed + 3]) =
        .mid (seed + 6) (seed + 9) := by
      simpa [evalCleanSplitState, List.append_assoc] using hst_mid
    rw [hmid']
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

/-- 在线确认与排名一致定理（非洁净情形）：在 `.fresh` 状态下，只要 `isCleanNineUpgradeAt xs i = false`
    （包含未满九段、途径二、某组不成核的九段升级、以及普通九段封顶），`cleanSplitRule` 的 `rank` 与
    `confirmed` 在每个候选块尾 `j` 上与主干现行 `carryNineRule CarryNineParams.default` 逐点相等。 -/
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

/-- 单核延伸有界律：`cleanSplitRule` 的任意合法块内单核连续延伸长度均不超过 9。 -/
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
      intro m hm
      have hm' := List.mem_range.mp hm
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
      intro m hm
      have hm' := List.mem_range.mp hm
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
                    · intro idx hi1 hi2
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
            intro m hm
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
              intro m hm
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
                intro m hm
                by_cases hlt : m < seed - i
                · rw [hlead_zero m hlt]; decide
                · have := hex_le_len (xs.extract i e.1) m
                  rw [hlen_ext] at this
                  exact decide_eq_true (by omega)

end CanonicalTowerAndOnlineTiming

end ChanExplore.CleanSplit2476
