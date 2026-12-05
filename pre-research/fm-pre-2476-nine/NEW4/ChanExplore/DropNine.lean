import ChanExplore.CommonLaws

namespace ChanExplore.DropNine

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open ChanExplore.Nine ChanExplore.NineK6 ChanExplore.Regroup ChanExplore.SplitNine
open ChanExplore.CommonLaws PreTower PreTower.TopZero

/-!
# 旧教义候选（`dropRule`）：对应 `.chanlun/definitions/zhongshu.md` §4.4 至 §4.7

核心语义：
- §4.4（S-4）、§4.6（附②）：总段数满 9（3 段本体 + 6 段延伸，数全部段数）即触发升级；
- §4.5（附①）：满 9 段即升级，优先于中心定理一（在 `seed + 9` 处立即截断，不再向第 10、11 段继续延伸）；
- §4.7（Z-4）：升级时按每 3 段切成子窗 `[seed, seed+3)`、`[seed+3, seed+6)`、`[seed+6, seed+9)`，
  各自按自身三段重算核（`Center.CanSeedCenter`）；算不出核的子窗不产出；
  上一级不跨级注入，用同一套判据在粗化段列上自己认。
- 与 `BlockRule` 无空洞切点接口的衔接选择：
  - 首窗 `[seed, seed+3)` 必成核（含前导段 `[i, seed)` 并入第一块 `[i, seed+3)`）；
  - 若末窗 `[seed+6, seed+9)` 算不出核（或中末两窗皆算不出核），不产出该子窗，后续状态转入
    `.ready (seed + 9)` 跳过被丢弃的尾窗，不再在丢弃窗内部重扫起核；
  - 若中窗 `[seed+3, seed+6)` 算不出核而末窗 `[seed+6, seed+9)` 成核（仅非共端上层可能），
    中窗不产出并作为末窗前导并入第二产出块 `[seed+3, seed+9)`。
-/

section Definition

universe u
variable {P : Type u} [LinearOrder P]

/-- 旧教义九段升级重切状态机。 -/
inductive DropState where
  | ready (minStart : Nat)
  | emit3 (e2 e3 : Nat)
  | emit2 (e2 nextMin : Nat)
  | invalid
  deriving DecidableEq

/-- 沿一条块首步进 `cur → next` 更新状态。 -/
def stepDropState (xs : List (Seg P)) (st : DropState) (cur next : Nat) : DropState :=
  if !(cur < next && next ≤ xs.length) then .invalid
  else match st with
  | .invalid => .invalid
  | .emit3 e2 e3 => if next == e2 then .emit2 e3 e3 else .invalid
  | .emit2 e2 nextMin => if next == e2 then .ready nextMin else .invalid
  | .ready minStart =>
    if minStart < cur then .invalid
    else match firstSeedFrom xs minStart with
    | none => .invalid
    | some s =>
      if (Center.window? xs s (s + 9)).isSome then
        if next == s + 3 then
          match Center.CanSeedCenter xs (s + 3), Center.CanSeedCenter xs (s + 6) with
          | true, true => .emit3 (s + 6) (s + 9)
          | true, false => .emit2 (s + 6) (s + 9)
          | false, true => .emit2 (s + 9) (s + 9)
          | false, false => .ready (s + 9)
        else .invalid
      else
        if s + extRun xs s < xs.length then .ready next else .invalid

/-- 沿升序块首链推进状态机。 -/
def walkDropState (xs : List (Seg P)) : DropState → List Nat → DropState
  | st, [] => st
  | st, [_] => st
  | st, cur :: next :: rest =>
    walkDropState xs (stepDropState xs st cur next) (next :: rest)

/-- 由 `BlockRule` 的逆序既往块首 `past` 和当前块首 `i` 重建状态。 -/
def evalDropState (xs : List (Seg P)) (past : List Nat) (i : Nat) : DropState :=
  match past.reverse ++ [i] with
  | [] => .invalid
  | p0 :: _ => walkDropState xs (.ready p0) (past.reverse ++ [i])

/-- 旧教义候选的块类别（`some 1` 为升级/途径二，`some 0` 为未满九段普通脱核，`none` 为不合法）。 -/
def dropClass (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Option Nat :=
  if j > xs.length || j ≤ i then none
  else match evalDropState xs past i with
  | .invalid => none
  | .emit3 e2 _ => if j == e2 then some 1 else none
  | .emit2 e2 _ => if j == e2 then some 1 else none
  | .ready minStart =>
    if minStart < i then none
    else match firstSeedFrom xs minStart with
    | none => none
    | some seed =>
      if j < seed + 3 then none
      else
        let cap := seed + 9
        if (Center.window? xs seed cap).isSome then
          if j == seed + 3 then some 1 else none
        else if earlyTimingPullback xs seed j && blockExtWithin 9 (xs.extract i j) then some 1
        else if cap ≤ j then none
        else
          match Center.window? xs seed j, xs[j]? with
          | some z, some leave => if decide (¬ z.extendsWith leave) then some 0 else none
          | _, _ => none

/-- 优先级打分：首个 `some 1` 得 2，后续 `some 1` 得 1，`some 0` 得 0。 -/
def dropScore (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Option Nat :=
  match dropClass xs past i j with
  | some 1 => some (if (List.range j).any (fun t => dropClass xs past i t == some 1) then 1 else 2)
  | some 0 => some 0
  | _ => none

/-- 确认标志：首个升级/途径二块（得分 2）确认；未满九段普通脱核不先确认。 -/
def dropConfirmed (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Bool :=
  dropScore xs past i j == some 2

/-- 旧教义候选 `BlockRule`：可直接接入 `LevelTower`、`TopZero` 与 `InterfaceLaws`。 -/
def dropRule : BlockRule.{u} where
  rank _ xs past i j := dropScore xs past i j
  confirmed _ xs past i j := dropConfirmed xs past i j

end Definition

section StateInvariants

universe u
variable {P : Type u} [LinearOrder P]

/-- 状态不变式：保证由任意历史到达的非 `.invalid` 状态在位置 `i` 处满足块长 ≥ 3、不越界且块内含成核。 -/
def DropState.Valid (xs : List (Seg P)) (i : Nat) : DropState → Prop
  | .invalid => True
  | .ready minStart => i ≤ minStart
  | .emit3 e2 e3 =>
      e2 = i + 3 ∧ e3 = i + 6 ∧ e3 ≤ xs.length ∧
        Center.CanSeedCenter xs i = true ∧ Center.CanSeedCenter xs e2 = true
  | .emit2 e2 nextMin =>
      e2 ≤ nextMin ∧ nextMin ≤ xs.length ∧
        ((e2 = i + 3 ∧ Center.CanSeedCenter xs i = true) ∨
         (e2 = i + 6 ∧ Center.CanSeedCenter xs (i + 3) = true))

theorem stepDropState_valid (xs : List (Seg P)) {st : DropState} {cur next : Nat}
    (hv : st.Valid xs cur) :
    (stepDropState xs st cur next).Valid xs next := by
  unfold stepDropState
  split
  · trivial
  · rename_i hok
    cases st with
    | invalid => trivial
    | emit3 e2 e3 =>
      obtain ⟨he2, he3, hlen3, _, hce2⟩ := hv
      dsimp only
      split
      · rename_i hne
        have hEq : next = e2 := beq_iff_eq.mp hne
        subst hEq
        exact ⟨le_refl _, hlen3, Or.inl ⟨by omega, hce2⟩⟩
      · trivial
    | emit2 e2 nextMin =>
      obtain ⟨hle, _, _⟩ := hv
      dsimp only
      split
      · rename_i hne
        have hEq : next = e2 := beq_iff_eq.mp hne
        subst hEq
        exact hle
      · trivial
    | ready minStart =>
      dsimp only
      split
      · trivial
      · cases hs : firstSeedFrom xs minStart with
        | none => trivial
        | some s =>
          dsimp only
          split
          · rename_i hw9
            obtain ⟨_, hlen9, _, _⟩ := (window?_some_iff_bounds xs s (s + 9)).mp hw9
            split
            · rename_i hne
              have hEq : next = s + 3 := beq_iff_eq.mp hne
              subst hEq
              cases hc1 : Center.CanSeedCenter xs (s + 3) <;>
                cases hc2 : Center.CanSeedCenter xs (s + 6)
              · simp [DropState.Valid]
              · exact ⟨le_refl _, hlen9, Or.inr ⟨by omega, hc2⟩⟩
              · exact ⟨by omega, hlen9, Or.inl ⟨by omega, hc1⟩⟩
              · exact ⟨by omega, by omega, hlen9, hc1, hc2⟩
            · trivial
          · split
            · exact le_refl _
            · trivial

theorem walkDropState_valid_append (xs : List (Seg P)) (st : DropState) (l : List Nat) (i : Nat) :
    match l with
    | [] => st.Valid xs i → (walkDropState xs st [i]).Valid xs i
    | cur :: _ => st.Valid xs cur → (walkDropState xs st (l ++ [i])).Valid xs i := by
  induction l generalizing st with
  | nil => intro h; exact h
  | cons a rest ih =>
    intro h
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, walkDropState]
      exact stepDropState_valid xs h
    | cons b tail =>
      simp only [List.cons_append, walkDropState]
      exact ih (stepDropState xs st a b) (stepDropState_valid xs h)

theorem evalDropState_valid (xs : List (Seg P)) (past : List Nat) (i : Nat) :
    (evalDropState xs past i).Valid xs i := by
  unfold evalDropState
  cases hrev : past.reverse with
  | nil =>
    simp only [List.nil_append, walkDropState]
    exact le_refl i
  | cons p0 rest =>
    simp only [List.cons_append]
    have h := walkDropState_valid_append xs (.ready p0) (p0 :: rest) i
    exact h (le_refl p0)

private theorem walkDropState_append_two (xs : List (Seg P)) (st : DropState)
    (l : List Nat) (i next : Nat) :
    walkDropState xs st (l ++ [i, next]) =
      stepDropState xs (walkDropState xs st (l ++ [i])) i next := by
  induction l generalizing st with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      simp only [List.cons_append, walkDropState]
      exact ih (stepDropState xs st a b)

theorem evalDropState_cons (xs : List (Seg P)) (past : List Nat) (i next : Nat) :
    evalDropState xs (i :: past) next = stepDropState xs (evalDropState xs past i) i next := by
  unfold evalDropState
  simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
  cases past.reverse with
  | nil => rfl
  | cons p0 rest =>
    simp only [List.cons_append]
    exact walkDropState_append_two xs (.ready p0) (p0 :: rest) i next

theorem stepDropState_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {st : DropState} {cur next : Nat}
    (hne : stepDropState xs st cur next ≠ .invalid) :
    stepDropState ys st cur next = stepDropState xs st cur next := by
  have hlen_le := length_le_of_prefix_pub hp
  unfold stepDropState at hne ⊢
  have hbounds : (cur < next && next ≤ xs.length) = true := by
    by_contra hbad
    have hf : (cur < next && next ≤ xs.length) = false := Bool.eq_false_iff.mpr hbad
    simp [hf] at hne
  obtain ⟨hlt, hle⟩ := Bool.and_eq_true_iff.mp hbounds
  have hbounds_ys : (cur < next && next ≤ ys.length) = true := by
    have hle' : next ≤ ys.length := by have := of_decide_eq_true hle; omega
    simp [hlt, hle']
  simp only [hbounds, hbounds_ys, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hne ⊢
  cases st with
  | invalid => exact (hne rfl).elim
  | emit3 e2 e3 => rfl
  | emit2 e2 nextMin => rfl
  | ready minStart =>
    dsimp only at hne ⊢
    by_cases hltm : minStart < cur
    · simp [hltm] at hne
    · simp only [hltm, ↓reduceIte] at hne ⊢
      cases hs : firstSeedFrom xs minStart with
      | none => simp [hs] at hne
      | some s =>
        have hs_ys : firstSeedFrom ys minStart = some s := firstSeedFrom_of_prefix_pub hp hs
        have hws3 : (Center.window? xs s (s + 3)).isSome = true := firstSeedFrom_window_pub hs
        simp only [hs, hs_ys] at hne ⊢
        dsimp only at hne ⊢
        by_cases hw9 : (Center.window? xs s (s + 9)).isSome = true
        · obtain ⟨_, hlen9, _, _⟩ := (window?_some_iff_bounds xs s (s + 9)).mp hw9
          have hw9_ys : (Center.window? ys s (s + 9)).isSome = true := by
            rwa [window?_of_prefix_pub hp hlen9]
          simp only [hw9, hw9_ys, ↓reduceIte,
            canSeedCenter_of_prefix_pub hp (by omega : s + 3 + 3 ≤ xs.length),
            canSeedCenter_of_prefix_pub hp (by omega : s + 6 + 3 ≤ xs.length)]
        · have hw9f : (Center.window? xs s (s + 9)).isSome = false := Bool.eq_false_iff.mpr hw9
          simp only [hw9f, Bool.false_eq_true, ↓reduceIte] at hne
          have hext_lt : s + extRun xs s < xs.length := by
            by_contra hge
            simp [hge] at hne
          have hw9_ys : (Center.window? ys s (s + 9)).isSome = false :=
            window9_none_of_prefix_of_extRun_lt hp hws3 hext_lt hw9f
          have hext_eq : extRun ys s = extRun xs s := extRun_of_prefix_pub hp hws3 hext_lt
          simp only [hw9f, hw9_ys, Bool.false_eq_true, ↓reduceIte, hext_lt,
            show s + extRun ys s < ys.length by omega]

theorem evalDropState_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    (past : List Nat) (i : Nat)
    (hne : evalDropState xs past i ≠ .invalid) :
    evalDropState ys past i = evalDropState xs past i := by
  have hwalk : ∀ (st : DropState) (l : List Nat),
      walkDropState xs st l ≠ .invalid → walkDropState ys st l = walkDropState xs st l := by
    intro st l
    induction l generalizing st with
    | nil => intro _; rfl
    | cons a rest ih =>
      cases rest with
      | nil => intro _; rfl
      | cons b tail =>
        intro hne'
        simp only [walkDropState] at hne' ⊢
        have hstep_ne : stepDropState xs st a b ≠ .invalid := by
          intro hinv
          rw [hinv] at hne'
          have htrap : ∀ (m : List Nat), walkDropState xs .invalid m = .invalid := by
            intro m
            induction m with
            | nil => rfl
            | cons x tl ihm =>
              cases tl with
              | nil => rfl
              | cons y tl' =>
                simp only [walkDropState]
                have hst : stepDropState xs .invalid x y = .invalid := by
                  unfold stepDropState; split <;> rfl
                rw [hst]; exact ihm
          exact hne' (htrap (b :: tail))
        rw [stepDropState_of_prefix hp hstep_ne]
        exact ih _ hne'
  unfold evalDropState at hne ⊢
  cases h : past.reverse ++ [i] with
  | nil => simp [h] at hne
  | cons p0 rest =>
    simp only [h] at hne ⊢
    exact hwalk (.ready p0) (p0 :: rest) hne

end StateInvariants

section DetMinThreeTopZero

universe u
variable {P : Type u} [LinearOrder P]

private theorem dropClass_bounds {xs : List (Seg P)} {past : List Nat} {i j v : Nat}
    (h : dropClass xs past i j = some v) : i < j ∧ j ≤ xs.length := by
  unfold dropClass at h
  by_cases hg : (decide (j > xs.length) || decide (j ≤ i)) = true
  · simp [hg] at h
  · have hgf : (decide (j > xs.length) || decide (j ≤ i)) = false := Bool.eq_false_iff.mpr hg
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, not_le] at hgf
    exact ⟨hgf.2, hgf.1⟩

private theorem dropClass_zero_unique {xs : List (Seg P)} {past : List Nat} {i j l : Nat}
    (ha : dropClass xs past i j = some 0) (hb : dropClass xs past i l = some 0) : j = l := by
  wlog hle : j ≤ l generalizing j l
  · exact (this hb ha (by omega)).symm
  by_contra hne
  have hlt : j < l := by omega
  have unpack : ∀ t, dropClass xs past i t = some 0 →
      ∃ minStart s (z : Center P) (leave : Seg P),
        evalDropState xs past i = .ready minStart ∧
        firstSeedFrom xs minStart = some s ∧
        Center.window? xs s t = some z ∧ xs[t]? = some leave ∧ ¬ z.extendsWith leave := by
    intro t ht
    unfold dropClass at ht
    split at ht
    · contradiction
    · cases hst : evalDropState xs past i with
      | invalid => simp [hst] at ht
      | emit3 e2 e3 => simp [hst] at ht; split at ht <;> simp at ht
      | emit2 e2 nm => simp [hst] at ht; split at ht <;> simp at ht
      | ready minStart =>
        simp only [hst] at ht
        split at ht
        · contradiction
        · cases hs : firstSeedFrom xs minStart with
          | none => simp [hs] at ht
          | some s =>
            simp only [hs] at ht
            split at ht
            · contradiction
            · split at ht
              · split at ht <;> simp at ht
              · split at ht
                · contradiction
                · split at ht
                  · contradiction
                  · cases hw : Center.window? xs s t with
                    | none => simp [hw] at ht
                    | some z =>
                      cases hl' : xs[t]? with
                      | none => simp [hw, hl'] at ht
                      | some leave =>
                        simp only [hw, hl'] at ht
                        split at ht
                        · rename_i hno
                          exact ⟨minStart, s, z, leave, hst, hs, hw, hl', of_decide_eq_true hno⟩
                        · contradiction
  obtain ⟨m1, s1, z1, lv1, hst1, hs1, hw1, hlv1, hno1⟩ := unpack j ha
  obtain ⟨m2, s2, z2, _, hst2, hs2, hw2, _, _⟩ := unpack l hb
  rw [hst1] at hst2
  have hm : m1 = m2 := DropState.ready.inj hst2
  subst hm
  rw [hs1] at hs2
  have hs : s1 = s2 := Option.some.inj hs2
  subst hs
  exact hno1 (PreTower.before_longer hw1 hw2 hlt hlv1)

private theorem dropScore_info {xs : List (Seg P)} {past : List Nat} {i j sc : Nat}
    (h : dropScore xs past i j = some sc) :
    (dropClass xs past i j = some 0 ∧ sc = 0) ∨
    (dropClass xs past i j = some 1 ∧ (sc = 1 ∨ (sc = 2 ∧ ∀ t < j, dropClass xs past i t ≠ some 1))) := by
  unfold dropScore at h
  cases hc : dropClass xs past i j with
  | none => simp [hc] at h
  | some c =>
    cases c with
    | zero =>
      simp only [hc, Option.some.injEq] at h
      exact Or.inl ⟨rfl, h.symm⟩
    | succ c' =>
      cases c' with
      | zero =>
        simp only [hc] at h
        right; refine ⟨rfl, ?_⟩
        split at h
        · left; exact (Option.some.inj h).symm
        · right; refine ⟨(Option.some.inj h).symm, ?_⟩
          intro t ht hct
          rename_i hno
          have hyes : ((List.range j).any fun q => dropClass xs past i q == some 1) = true :=
            List.any_eq_true.mpr ⟨t, List.mem_range.mpr ht, by simp [hct]⟩
          exact hno hyes
      | succ _ => simp [hc] at h

private theorem dropScore_earliest_one {xs : List (Seg P)} {past : List Nat} {i j : Nat}
    (hc : dropClass xs past i j = some 1) :
    ∃ t ≤ j, dropClass xs past i t = some 1 ∧ dropScore xs past i t = some 2 := by
  classical
  let S := fun t => dropClass xs past i t = some 1
  have hex : ∃ t, S t := ⟨j, hc⟩
  let t := Nat.find hex
  have ht : dropClass xs past i t = some 1 := Nat.find_spec hex
  have hmin : ∀ l < t, ¬ S l := fun l hl => Nat.find_min hex hl
  refine ⟨t, Nat.find_min' hex hc, ht, ?_⟩
  unfold dropScore
  rw [ht]
  have hno : ((List.range t).any fun l => dropClass xs past i l == some 1) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨l, hl, hcl⟩ := List.any_eq_true.mp h
    exact hmin l (List.mem_range.mp hl) (beq_iff_eq.mp hcl)
  rw [hno]; rfl

/-- 旧教义候选满足规则级唯一占优 `DeterministicRule`。 -/
theorem drop_det : DeterministicRule dropRule.{u} := by
  intro A _ k xs p i
  apply PreTower.det_at
  intro j l hj hl
  obtain ⟨a, ha, ij, bj, maxj⟩ := PreTower.pref_info _ hj
  obtain ⟨b, hb, il, bl, maxl⟩ := PreTower.pref_info _ hl
  have mj := PreTower.ranked_mem dropRule ij bj ha
  have ml := PreTower.ranked_mem dropRule il bl hb
  have hsame : a = b := Nat.le_antisymm (maxl _ mj) (maxj _ ml)
  subst b
  change dropScore xs p i j = some a at ha
  change dropScore xs p i l = some a at hb
  rcases dropScore_info ha with ⟨cj, rfl⟩ | ⟨cj, ha'⟩
  · rcases dropScore_info hb with ⟨cl, _⟩ | ⟨_, hbad⟩
    · exact dropClass_zero_unique cj cl
    · rcases hbad with h1 | ⟨h2, _⟩ <;> omega
  · rcases dropScore_info hb with ⟨_, hbad⟩ | ⟨cl, hb'⟩
    · rcases ha' with h1 | ⟨h2, _⟩ <;> omega
    · rcases ha' with rfl | ⟨rfl, hnj⟩
      · obtain ⟨t, _, ct, st⟩ := dropScore_earliest_one cj
        have ⟨it, bt⟩ := dropClass_bounds ct
        have h2 : (t, 2) ∈ dropRule.ends k xs p i := PreTower.ranked_mem dropRule it bt st
        have := maxj _ h2
        omega
      · rcases hb' with hbad | ⟨_, hnl⟩
        · omega
        · by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact hnl _ hlt cj
          · exact hnj _ hgt cl

/-- 旧教义候选满足合法块至少三段 `MinThree`。 -/
theorem drop_minThree : MinThree dropRule.{u} := by
  intro A _ k xs past i j sc hrank
  have hc : ∃ v, dropClass xs past i j = some v := by
    rcases dropScore_info hrank with ⟨h0, _⟩ | ⟨h1, _⟩
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  obtain ⟨v, hv⟩ := hc
  have hval := evalDropState_valid xs past i
  unfold dropClass at hv
  split at hv
  · contradiction
  · cases hst : evalDropState xs past i with
    | invalid => simp [hst] at hv
    | emit3 e2 e3 =>
      rw [hst] at hval
      simp only [hst] at hv
      split at hv
      · rename_i hje2
        have hEq := beq_iff_eq.mp hje2
        obtain ⟨he2, _, _, _, _⟩ := hval
        omega
      · contradiction
    | emit2 e2 nextMin =>
      rw [hst] at hval
      simp only [hst] at hv
      split at hv
      · rename_i hje2
        have hEq := beq_iff_eq.mp hje2
        obtain ⟨_, _, hcases⟩ := hval
        rcases hcases with ⟨he2, _⟩ | ⟨he2, _⟩ <;> omega
      · contradiction
    | ready minStart =>
      simp only [hst] at hv
      split at hv
      · contradiction
      · rename_i hge_min
        cases hs : firstSeedFrom xs minStart with
        | none => simp [hs] at hv
        | some s =>
          simp only [hs] at hv
          have hms : minStart ≤ s := firstSeed_ge_pub hs
          split at hv
          · contradiction
          · omega

/-- 旧教义候选的顶层 0 规范塔存在且切点唯一（`TopZeroUnique`）。 -/
theorem drop_topZeroUnique (dir : CoarseDirPolicy) (base : AltSeq P) :
    TopZeroUnique dropRule.{u} dir base :=
  PreTower.TopZero.z3 drop_det (fun k xs p i j sc h => drop_minThree k xs p i j sc h)

end DetMinThreeTopZero

section InterfaceLawsProof

universe u
variable {P : Type u} [LinearOrder P]

/-- 旧教义候选五项接口律之 `contracts`。 -/
theorem drop_contracts (k : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!(dropRule.rank k xs past i j).isSome || decide (i < j ∧ j ≤ xs.length)) = true := by
  cases hr : dropRule.rank k xs past i j with
  | none => simp
  | some sc =>
    simp only [Option.isSome_some, Bool.not_true, Bool.false_or, decide_eq_true_eq]
    rcases dropScore_info hr with ⟨h0, _⟩ | ⟨h1, _⟩
    · exact dropClass_bounds h0
    · exact dropClass_bounds h1

/-- 旧教义候选五项接口律之 `seeded`（所有产出块均含至少一个本级成核位置，含四类重切分支）。 -/
theorem drop_seeded (k : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!(dropRule.rank k xs past i j).isSome ||
      (decide (i + 3 ≤ j) && (List.range (j - i - 2)).any (fun n => Center.CanSeedCenter xs (i + n)))) = true := by
  cases hr : dropRule.rank k xs past i j with
  | none => simp
  | some sc =>
    simp only [Option.isSome_some, Bool.not_true, Bool.false_or, Bool.and_eq_true_iff,
      decide_eq_true_eq, List.any_eq_true, List.mem_range]
    have hc : ∃ v, dropClass xs past i j = some v := by
      rcases dropScore_info hr with ⟨h0, _⟩ | ⟨h1, _⟩
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
    obtain ⟨v, hv⟩ := hc
    have hval := evalDropState_valid xs past i
    unfold dropClass at hv
    split at hv
    · contradiction
    · cases hst : evalDropState xs past i with
      | invalid => simp [hst] at hv
      | emit3 e2 e3 =>
        rw [hst] at hval
        simp only [hst] at hv
        split at hv
        · rename_i hje2
          have hEq := beq_iff_eq.mp hje2
          obtain ⟨he2, _, _, hci, _⟩ := hval
          exact ⟨by omega, 0, by omega, by simpa using hci⟩
        · contradiction
      | emit2 e2 nextMin =>
        rw [hst] at hval
        simp only [hst] at hv
        split at hv
        · rename_i hje2
          have hEq := beq_iff_eq.mp hje2
          obtain ⟨_, _, hcases⟩ := hval
          rcases hcases with ⟨he2, hci⟩ | ⟨he2, hci3⟩
          · exact ⟨by omega, 0, by omega, by simpa using hci⟩
          · exact ⟨by omega, 3, by omega, hci3⟩
        · contradiction
      | ready minStart =>
        simp only [hst] at hv
        split at hv
        · contradiction
        · rename_i hge_min
          cases hs : firstSeedFrom xs minStart with
          | none => simp [hs] at hv
          | some s =>
            simp only [hs] at hv
            have hms : minStart ≤ s := firstSeed_ge_pub hs
            have hcs : Center.CanSeedCenter xs s = true := firstSeedFrom_canSeed_pub hs
            split at hv
            · contradiction
            · rename_i hj3
              refine ⟨by omega, s - i, by omega, ?_⟩
              rwa [show i + (s - i) = s by omega]

theorem evalDropState_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (xs : List (Seg A)) (past : List Nat) (i : Nat) :
    evalDropState (xs.map (Seg.mapEmb f)) past i = evalDropState xs past i := by
  have hstep : ∀ st cur next,
      stepDropState (xs.map (Seg.mapEmb f)) st cur next = stepDropState xs st cur next := by
    intro st cur next
    unfold stepDropState
    simp only [List.length_map]
    split
    · rfl
    · cases st <;> try rfl
      dsimp only
      split
      · rfl
      · rw [firstSeedFrom_mapEmb]
        cases firstSeedFrom xs _ with
        | none => rfl
        | some s =>
          simp only [window?_isSome_mapEmb, canSeedCenter_mapEmb, extRun_mapEmb]
  have hwalk : ∀ st ms, walkDropState (xs.map (Seg.mapEmb f)) st ms = walkDropState xs st ms := by
    intro st ms
    induction ms generalizing st with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b tail =>
        unfold walkDropState
        rw [hstep, ih]
  unfold evalDropState
  cases past.reverse ++ [i] with
  | nil => rfl
  | cons p0 rest => exact hwalk (.ready p0) (p0 :: rest)

theorem dropClass_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    dropClass (xs.map (Seg.mapEmb f)) past i j = dropClass xs past i j := by
  unfold dropClass
  simp only [List.length_map]
  split
  · rfl
  · rw [evalDropState_mapEmb]
    cases evalDropState xs past i <;> try rfl
    dsimp only
    split
    · rfl
    · rw [firstSeedFrom_mapEmb]
      cases firstSeedFrom xs _ with
      | none => rfl
      | some s =>
        dsimp only
        split
        · rfl
        · rw [window?_isSome_mapEmb, earlyTimingPullback_mapEmb, list_extract_map, blockExtWithin_mapEmb]
          split
          · rfl
          · split
            · rfl
            · split
              · rfl
              · rw [window?_mapEmb, List.getElem?_map]
                cases Center.window? xs s j with
                | none => rfl
                | some z =>
                  cases xs[j]? with
                  | none => rfl
                  | some leave =>
                    simp only [Option.map_some, Center.extendsWith]
                    have hcore : (mapCenterEmb f z).core = mapBarEmb f z.core := by
                      simp only [Center.core, mapCenterEmb, seedBounds_mapEmb, mapBarEmb]
                    simp only [hcore, Seg.mapEmb, overlaps_mapEmb_iff]

/-- 旧教义候选五项接口律之 `orderInvariant`。 -/
theorem drop_orderInvariant {A B : Type u} [LinearOrder A] [LinearOrder B]
    (k : Nat) (xs : List (Seg A)) (f : OrderEmb A B) (past : List Nat) (i j : Nat) :
    dropRule.rank k (xs.map (Seg.mapEmb f)) past i j = dropRule.rank k xs past i j ∧
    dropRule.confirmed k (xs.map (Seg.mapEmb f)) past i j = dropRule.confirmed k xs past i j := by
  have hsc : dropScore (xs.map (Seg.mapEmb f)) past i j = dropScore xs past i j := by
    unfold dropScore
    simp only [dropClass_mapEmb]
  exact ⟨hsc, by unfold dropRule dropConfirmed; simp only [hsc]⟩

theorem evalDropState_dual {A : Type u} [LinearOrder A]
    (xs : List (Seg A)) (past : List Nat) (i : Nat) :
    evalDropState (xs.map dualSeg) past i = evalDropState xs past i := by
  have hstep : ∀ st cur next,
      stepDropState (xs.map dualSeg) st cur next = stepDropState xs st cur next := by
    intro st cur next
    unfold stepDropState
    simp only [List.length_map]
    split
    · rfl
    · cases st <;> try rfl
      dsimp only
      split
      · rfl
      · rw [firstSeedFrom_dual]
        cases firstSeedFrom xs _ with
        | none => rfl
        | some s =>
          simp only [window?_isSome_dual, canSeedCenter_dual, extRun_dual]
  have hwalk : ∀ st ms, walkDropState (xs.map dualSeg) st ms = walkDropState xs st ms := by
    intro st ms
    induction ms generalizing st with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b tail =>
        unfold walkDropState
        rw [hstep, ih]
  unfold evalDropState
  cases past.reverse ++ [i] with
  | nil => rfl
  | cons p0 rest => exact hwalk (.ready p0) (p0 :: rest)

theorem dropClass_dual {A : Type u} [LinearOrder A]
    (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    dropClass (xs.map dualSeg) past i j = dropClass xs past i j := by
  unfold dropClass
  simp only [List.length_map]
  split
  · rfl
  · rw [evalDropState_dual]
    cases evalDropState xs past i <;> try rfl
    dsimp only
    split
    · rfl
    · rw [firstSeedFrom_dual]
      cases firstSeedFrom xs _ with
      | none => rfl
      | some s =>
        dsimp only
        split
        · rfl
        · rw [window?_isSome_dual, earlyTimingPullback_dual, list_extract_map, blockExtWithin_dual]
          split
          · rfl
          · split
            · rfl
            · split
              · rfl
              · rw [window?_dual, List.getElem?_map]
                cases Center.window? xs s j with
                | none => rfl
                | some z =>
                  cases xs[j]? with
                  | none => rfl
                  | some leave =>
                    simp only [Option.map_some, Center.extendsWith]
                    have hcore : z.dual.core = dualBar z.core := by
                      simp only [Center.core, Center.dual, seedBounds_dual, dualBar]
                    simp only [hcore, dualSeg, overlaps_dual_iff]

/-- 旧教义候选五项接口律之 `mirrorInvariant`。 -/
theorem drop_mirrorInvariant {A : Type u} [LinearOrder A]
    (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    dropRule.rank k (xs.map dualSeg) past i j = dropRule.rank k xs past i j ∧
    dropRule.confirmed k (xs.map dualSeg) past i j = dropRule.confirmed k xs past i j := by
  have hsc : dropScore (xs.map dualSeg) past i j = dropScore xs past i j := by
    unfold dropScore
    simp only [dropClass_dual]
  exact ⟨hsc, by unfold dropRule dropConfirmed; simp only [hsc]⟩

private theorem dropScore_le_two (xs : List (Seg P)) (past : List Nat) (i j sc : Nat)
    (h : dropScore xs past i j = some sc) : sc ≤ 2 := by
  rcases dropScore_info h with ⟨_, rfl⟩ | ⟨_, rfl | ⟨rfl, _⟩⟩ <;> omega

private theorem drop_preferred_of_score_two (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i j : Nat) (h : dropScore xs past i j = some 2) :
    dropRule.preferred k xs past i j = true := by
  have hc : dropClass xs past i j = some 1 := by
    rcases dropScore_info h with ⟨_, hbad⟩ | ⟨hc1, _⟩
    · omega
    · exact hc1
  have ⟨hij, hjlen⟩ := dropClass_bounds hc
  unfold BlockRule.preferred
  simp only [dropRule, h, hij, hjlen, and_self, decide_true, Bool.true_and]
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨_, _, hrank⟩ := mem_ends dropRule k xs he
  exact decide_eq_true (dropScore_le_two xs past i e.1 e.2 hrank)

/-- 旧教义候选五项接口律之 `stable`（已确认块延拓稳定）。 -/
theorem drop_stable (k : Nat) (xs ys : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!dropRule.confirmed k xs past i j || !(xs.isPrefixOf ys) ||
      ((dropRule.rank k xs past i j).isSome && dropRule.preferred k xs past i j &&
        decide (dropRule.rank k ys past i j = dropRule.rank k xs past i j) &&
        dropRule.preferred k ys past i j && dropRule.confirmed k ys past i j)) = true := by
  by_cases hconf : dropRule.confirmed k xs past i j = true
  · by_cases hpref : xs.isPrefixOf ys = true
    · simp only [hconf, hpref, Bool.not_true, Bool.false_or]
      have hlen_le := length_le_of_prefix_pub hpref
      have hsc2 : dropScore xs past i j = some 2 := beq_iff_eq.mp hconf
      have ⟨hc1, hno_early⟩ :
          dropClass xs past i j = some 1 ∧ ∀ t < j, dropClass xs past i t ≠ some 1 := by
        rcases dropScore_info hsc2 with ⟨_, h0⟩ | ⟨hc1, h1 | ⟨_, hne⟩⟩
        · omega
        · omega
        · exact ⟨hc1, hne⟩
      have ⟨hij, hjlen⟩ := dropClass_bounds hc1
      have hys_sc2 : dropScore ys past i j = some 2 := by
        have hc1_copy := hc1
        unfold dropClass at hc1_copy
        have hng : (decide (j > xs.length) || decide (j ≤ i)) = false := by
          rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
        simp only [hng, Bool.false_eq_true, ↓reduceIte] at hc1_copy
        cases hst : evalDropState xs past i with
        | invalid => simp [hst] at hc1_copy
        | emit3 e2 e3 =>
          have hst_ys : evalDropState ys past i = .emit3 e2 e3 := by
            rw [evalDropState_of_prefix hpref past i (by simp [hst]), hst]
          simp only [hst] at hc1_copy
          have hje2 : j = e2 := by
            split at hc1_copy
            · exact beq_iff_eq.mp (by assumption)
            · contradiction
          have hcls_ys : ∀ t, dropClass ys past i t =
              if t > ys.length || t ≤ i then none else if t == e2 then some 1 else none := fun t => by
            unfold dropClass; rw [hst_ys]
          unfold dropScore
          rw [hcls_ys j]
          have hng_ys : (decide (j > ys.length) || decide (j ≤ i)) = false := by
            rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
          simp only [hng_ys, Bool.false_eq_true, ↓reduceIte, hje2, beq_self_eq_true]
          have hno : ((List.range e2).any fun t => dropClass ys past i t == some 1) = false := by
            apply Bool.eq_false_iff.mpr
            intro h
            obtain ⟨t, ht, hct⟩ := List.any_eq_true.mp h
            have htlt : t < e2 := List.mem_range.mp ht
            rw [hcls_ys t] at hct
            split at hct
            · simp at hct
            · simp [show t ≠ e2 by omega] at hct
          rw [hno]; rfl
        | emit2 e2 nextMin =>
          have hst_ys : evalDropState ys past i = .emit2 e2 nextMin := by
            rw [evalDropState_of_prefix hpref past i (by simp [hst]), hst]
          simp only [hst] at hc1_copy
          have hje2 : j = e2 := by
            split at hc1_copy
            · exact beq_iff_eq.mp (by assumption)
            · contradiction
          have hcls_ys : ∀ t, dropClass ys past i t =
              if t > ys.length || t ≤ i then none else if t == e2 then some 1 else none := fun t => by
            unfold dropClass; rw [hst_ys]
          unfold dropScore
          rw [hcls_ys j]
          have hng_ys : (decide (j > ys.length) || decide (j ≤ i)) = false := by
            rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
          simp only [hng_ys, Bool.false_eq_true, ↓reduceIte, hje2, beq_self_eq_true]
          have hno : ((List.range e2).any fun t => dropClass ys past i t == some 1) = false := by
            apply Bool.eq_false_iff.mpr
            intro h
            obtain ⟨t, ht, hct⟩ := List.any_eq_true.mp h
            have htlt : t < e2 := List.mem_range.mp ht
            rw [hcls_ys t] at hct
            split at hct
            · simp at hct
            · simp [show t ≠ e2 by omega] at hct
          rw [hno]; rfl
        | ready minStart =>
          have hst_ys : evalDropState ys past i = .ready minStart := by
            rw [evalDropState_of_prefix hpref past i (by simp [hst]), hst]
          simp only [hst] at hc1_copy
          by_cases hltm : minStart < i
          · simp [hltm] at hc1_copy
          · simp only [hltm, ↓reduceIte] at hc1_copy
            cases hs : firstSeedFrom xs minStart with
            | none => simp [hs] at hc1_copy
            | some seed =>
              have hs_ys : firstSeedFrom ys minStart = some seed := firstSeedFrom_of_prefix_pub hpref hs
              have hws3 : (Center.window? xs seed (seed + 3)).isSome = true := firstSeedFrom_window_pub hs
              simp only [hs] at hc1_copy
              have hjge3 : seed + 3 ≤ j := by
                by_contra hlt
                simp [show j < seed + 3 by omega] at hc1_copy
              simp only [show ¬ (j < seed + 3) by omega, ↓reduceIte] at hc1_copy
              by_cases hw9 : (Center.window? xs seed (seed + 9)).isSome = true
              · obtain ⟨_, hlen9, _, _⟩ := (window?_some_iff_bounds xs seed (seed + 9)).mp hw9
                have hw9_ys : (Center.window? ys seed (seed + 9)).isSome = true := by
                  rwa [window?_of_prefix_pub hpref hlen9]
                simp only [hw9, ↓reduceIte] at hc1_copy
                have hjeq : j = seed + 3 := by
                  split at hc1_copy
                  · exact beq_iff_eq.mp (by assumption)
                  · contradiction
                have hcls_ys : ∀ t, dropClass ys past i t =
                    if t == seed + 3 then some 1 else none := fun t => by
                  unfold dropClass
                  by_cases hteq : t = seed + 3
                  · subst hteq
                    have hms := firstSeed_ge_pub hs
                    have hng' : (decide (seed + 3 > ys.length) || decide (seed + 3 ≤ i)) = false := by
                      rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
                    simp [hng', hst_ys, hltm, hs_ys, hw9_ys]
                  · simp only [beq_iff_eq, hteq, ↓reduceIte]
                    split
                    · rfl
                    · simp [hst_ys, hltm, hs_ys, hw9_ys, hteq]
                unfold dropScore
                rw [hcls_ys j, show (j == seed + 3) = true by simp [hjeq]]
                simp only [↓reduceIte]
                have hno : ((List.range j).any fun t => dropClass ys past i t == some 1) = false := by
                  apply Bool.eq_false_iff.mpr
                  intro h
                  obtain ⟨t, ht, hct⟩ := List.any_eq_true.mp h
                  have htlt : t < j := List.mem_range.mp ht
                  rw [hcls_ys t] at hct
                  simp [show t ≠ seed + 3 by omega] at hct
                rw [hno]; rfl
              · have hw9f : (Center.window? xs seed (seed + 9)).isSome = false := Bool.eq_false_iff.mpr hw9
                simp only [hw9f, Bool.false_eq_true, ↓reduceIte] at hc1_copy
                have hep_blk : (earlyTimingPullback xs seed j && blockExtWithin 9 (xs.extract i j)) = true := by
                  by_contra hne
                  have hf : (earlyTimingPullback xs seed j && blockExtWithin 9 (xs.extract i j)) = false :=
                    Bool.eq_false_iff.mpr hne
                  simp only [hf, Bool.false_eq_true, ↓reduceIte] at hc1_copy
                  split at hc1_copy
                  · contradiction
                  · cases hwj : Center.window? xs seed j <;> cases hxj : xs[j]? <;>
                      simp [hwj, hxj] at hc1_copy
                obtain ⟨hep, _⟩ := Bool.and_eq_true_iff.mp hep_blk
                have hext_lt : seed + extRun xs seed < j := earlyTimingPullback_breaks_core_lt_pub hjlen hep
                have hw9_ys : (Center.window? ys seed (seed + 9)).isSome = false :=
                  window9_none_of_prefix_of_extRun_lt hpref hws3 (by omega) hw9f
                have hclass_le : ∀ t ≤ j, dropClass ys past i t = dropClass xs past i t := by
                  intro t htle
                  unfold dropClass
                  have htlen : t ≤ xs.length := by omega
                  have hgt_xs : ¬ (t > xs.length) := by omega
                  have hgt_ys : ¬ (t > ys.length) := by omega
                  simp only [hgt_xs, hgt_ys, decide_false, Bool.false_or]
                  split
                  · rfl
                  · rw [hst, hst_ys]
                    simp only [hltm, ↓reduceIte, hs, hs_ys]
                    split
                    · rfl
                    · simp only [hw9f, hw9_ys, Bool.false_eq_true, ↓reduceIte,
                        earlyTimingPullback_of_prefix_pub hpref htlen, extract_of_prefix_pub hpref htlen]
                      split
                      · rfl
                      · split
                        · rfl
                        · rw [window?_of_prefix_pub hpref htlen]
                          by_cases htlt : t < xs.length
                          · rw [getElem?_of_prefix_pub hpref htlt]
                          · have htj : t = j := by omega
                            subst htj
                            simp [hep_blk] at *
                have hys_c1 : dropClass ys past i j = some 1 := by
                  rw [hclass_le j (le_refl _)]; exact hc1
                unfold dropScore
                rw [hys_c1]
                have hno : ((List.range j).any fun t => dropClass ys past i t == some 1) = false := by
                  apply Bool.eq_false_iff.mpr
                  intro h
                  obtain ⟨t, ht, hct⟩ := List.any_eq_true.mp h
                  have htlt : t < j := List.mem_range.mp ht
                  rw [hclass_le t (by omega)] at hct
                  exact hno_early t htlt (beq_iff_eq.mp hct)
                rw [hno]; rfl
      have hpref_xs := drop_preferred_of_score_two k xs past i j hsc2
      have hpref_ys := drop_preferred_of_score_two k ys past i j hys_sc2
      have hconf_ys : dropRule.confirmed k ys past i j = true := by
        unfold dropRule dropConfirmed; simp [hys_sc2]
      have hrank_eq : dropRule.rank k ys past i j = dropRule.rank k xs past i j := by
        change dropScore ys past i j = dropScore xs past i j
        rw [hys_sc2, hsc2]
      have hrank_is : (dropRule.rank k xs past i j).isSome = true := by
        change (dropScore xs past i j).isSome = true; simp [hsc2]
      simp only [hrank_is, hpref_xs, hrank_eq, hpref_ys, hconf_ys, decide_true, Bool.and_self]
    · simp [hpref]
  · simp [hconf]

/-- 旧教义候选 `dropRule` 满足全部五项 `InterfaceLaws`。 -/
theorem drop_interfaceLaws : InterfaceLaws dropRule.{u} := by
  intro A B _ _ k xs ys f past i j
  unfold checkStageInterfaceLaws
  have h1 := drop_contracts k xs past i j
  have h2 := drop_seeded k xs past i j
  have ⟨h3a, h3b⟩ := drop_orderInvariant k xs f past i j
  have ⟨h4a, h4b⟩ := drop_mirrorInvariant k xs past i j
  have h5 := drop_stable k xs ys past i j
  simp only [h1, h2, h3a, h3b, h4a, h4b, h5, decide_true, Bool.and_self]

end InterfaceLawsProof

section RepresentativeChecks

/-- 代表性输入上旧教义候选 `dropRule` 的内核核验（含 Pure9、k3dWitness、g2Regroup11、g2Lead1Pure9、depth2Witness13）。 -/
theorem drop_representative_eval_check :
    evalTower dropRule pureNine.val = ([[0, 3, 6, 9]], [[(0, 1), (0, 1), (0, 1)]], false) ∧
    evalTower dropRule k3dWitness.val = ([[0, 3, 6]], [[(0, 2), (0, 3)]], false) ∧
    evalTower dropRule g2Regroup11.val = ([[0, 3, 6]], [[(0, 2), (0, 3)]], false) ∧
    evalTower dropRule g2Lead1Pure9.val = ([[0, 4, 7, 10]], [[(0, 3), (0, 1), (0, 1)]], false) ∧
    evalTower dropRule depth2Witness13.val = ([[0, 3, 6, 9, 12], [0, 9]], [[(0, 1), (0, 1), (0, 5), (2, 5)], [(0, 5)]], false) ∧
    evalTower dropRule nonZigzagWitness = ([[0, 3, 6, 9]], [[(0, 2), (2, 3), (0, 1)]], false) := by
  decide +kernel

end RepresentativeChecks

end ChanExplore.DropNine
