import ChanExplore.DropNine
import ChanExplore.Trichotomy

namespace ChanExplore.LevelRelations

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open ChanExplore.Nine ChanExplore.NineK6 ChanExplore.Regroup ChanExplore.SplitNine
open ChanExplore.Trichotomy ChanExplore.CommonLaws ChanExplore.DropNine
open PreTower PreTower.TopZero

/-!
# 票 #2476：正文判例约束、四候选第 0 层及以上关系（C 项）与两种升级判据一致域（D 项）

本文件包含三部分全部无 `sorry` 的 Lean 内核证明：
1. B 项 `057:42` 原文数值约束下的全称符号定理（不造任何缺失点位）；
2. C 项四个候选（`carryNineRule CarryNineParams.default`、`splitNineRule`、`regroupRule`、`dropRule`）
   在无九段窗口域与三子窗皆成核域上的单层及整塔（含第 1 层及以上）一致定理，以及 6 对候选两两之间在
   第 1 层切点行（`cuts[1]?`）上的最短分歧内核见证；
3. D 项两种升级判据（「按定义构造」`ConstructiveUpgrade` 与「按延续定理排除」`ExpansionPairWindow` /
   `Path2Window`）的精确谓词定义、一致域充分条件定理与双向最短反例内核见证。
-/

/-! ## 第一部分（B 项补充）：`057:32` / `057:42` 原文数值约束定理 -/

section Lesson57

/-- `057:32` 与 `057:42` 约束定理（不造缺失点位）：
    凡满足原文明确给出的数值约束的任意段列 `xs : List (Seg Nat)`——
    前导段 `01` 后 `12..34` 在下标 `[1, 4)` 成核且 `ZD = 4087`，第 `56` 段（下标 5）高点 `≤ 4077`——
    必有：
    1. 第 `56` 段严格脱离该 1 分钟中枢核（`¬ z1.extendsWith s5`）；
    2. 下标 1 起的 9 段同核窗口不存在（`Center.window? xs 1 10 = none`）且 `nineAt xs 1 = false`；
    从而四个候选在 `057:42` 的下标 1 处均不走九段延伸通道。 -/
theorem lesson57_not_nine_extension (xs : List (Seg Nat)) {z1 : Center Nat} {s5 : Seg Nat}
    (hw14 : Center.window? xs 1 4 = some z1)
    (hlo : z1.core.lo = 4087)
    (hs5 : xs[5]? = some s5) (hhi5 : s5.range.hi ≤ 4077) :
    ¬ z1.extendsWith s5 ∧
    Center.window? xs 1 10 = none ∧
    nineAt xs 1 = false := by
  have hnoext : ¬ z1.extendsWith s5 := by
    intro hov
    have h1 := (overlaps_iff.mp hov).1
    rw [hlo] at h1
    omega
  have hwin10 : Center.window? xs 1 10 = none := by
    cases hw10 : Center.window? xs 1 10 with
    | none => rfl
    | some z10 =>
      have hlen10 : 10 ≤ xs.length := (win_fields hw10).2.2
      have hw15 : (Center.window? xs 1 5).isSome = true :=
        window?_prefix 5 (by rw [hw10]; rfl) (by omega) (by omega)
      obtain ⟨z15, hz15⟩ := Option.isSome_iff_exists.mp hw15
      have hcore_eq : z15.core = z1.core := by
        obtain ⟨e4, _, _⟩ := win_fields hw14
        obtain ⟨e5, _, _⟩ := win_fields hz15
        have hpref : xs.extract 1 4 <+: xs.extract 1 5 := by
          simp [List.extract]
        rw [e4, e5] at hpref
        rcases hpref with ⟨t, ht⟩
        simp [Center.cover] at ht
        obtain ⟨ha, hb, hc, _⟩ := ht
        cases z1; cases z15; simp_all [Center.core]
      have hext5 : z15.extendsWith s5 := before_longer hz15 hw10 (by omega) hs5
      rw [Center.extendsWith, hcore_eq] at hext5
      exact (hnoext hext5).elim
  have hnine : nineAt xs 1 = false := by
    unfold nineAt
    simp [hwin10]
  exact ⟨hnoext, hwin10, hnine⟩

end Lesson57

/-! ## 第二部分（C 项）：四候选在第 0 层及以上的全塔一致域定理与 6 对最短 L1 分歧见证 -/

section LevelRelationsTheorems

universe u
variable {P : Type u} [LinearOrder P]

/-- 段列无九段同核窗口条件。 -/
def NoNineWindowStage (xs : List (Seg P)) : Prop :=
  ∀ s : Nat, (Center.window? xs s (s + 9)).isSome = false

/-- 段列满足「洁净九段」条件：凡有九段同核窗口，必有 `nineAt` 且中末两子窗皆成核。 -/
def CleanNineStage (xs : List (Seg P)) : Prop :=
  ∀ s : Nat, (Center.window? xs s (s + 9)).isSome = true →
    nineAt xs s = true ∧
    Center.CanSeedCenter xs (s + 3) = true ∧
    Center.CanSeedCenter xs (s + 6) = true

private theorem list_findSome?_eq_none {α β : Type _} {f : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = none) → l.findSome? f = none
  | [], _ => rfl
  | a :: tl, h => by
    rw [List.findSome?_cons, h a (List.mem_cons_self ..)]
    exact list_findSome?_eq_none (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem firstRegroupSplit_none_of_noWindow9 {xs : List (Seg P)} {s : Nat}
    (hno : (Center.window? xs s (s + 9)).isSome = false) :
    firstRegroupSplit? xs s = none := by
  cases h : firstRegroupSplit? xs s with
  | none => rfl
  | some t =>
    rcases t with ⟨a, b, c⟩
    have hsp := firstRegroupSplit_spec h
    have hge9 : 9 ≤ a + b + c := by
      have hv := hsp.1
      unfold ValidTriSplit at hv
      omega
    have hw9 : (Center.window? xs s (s + 9)).isSome = true :=
      window?_prefix (s + 9) hsp.2.1 (by omega) (by omega)
    rw [hw9] at hno; contradiction

private theorem firstRegroupSplit_eq_333_of_clean {xs : List (Seg P)} {s : Nat}
    (hw9 : (Center.window? xs s (s + 9)).isSome = true)
    (hna : nineAt xs s = true)
    (hc1 : Center.CanSeedCenter xs (s + 3) = true)
    (hc2 : Center.CanSeedCenter xs (s + 6) = true) :
    firstRegroupSplit? xs s = some (3, 3, 3) := by
  obtain ⟨_, hlen9, hseed, _⟩ := (window?_some_iff_bounds xs s (s + 9)).mp hw9
  have hc0 : Center.CanSeedCenter xs s = true := by
    unfold Center.CanSeedCenter
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by omega)]
    exact decide_eq_true hseed
  have hs0 : hasSeedIn xs s (s + 3) = true :=
    (hasSeedIn_eq_true_iff xs s (s + 3)).mpr ⟨s, le_refl _, le_refl _, hc0⟩
  have hs1 : hasSeedIn xs (s + 3) (s + 6) = true :=
    (hasSeedIn_eq_true_iff xs (s + 3) (s + 6)).mpr ⟨s + 3, le_refl _, le_refl _, hc1⟩
  have hs2 : hasSeedIn xs (s + 6) (s + 9) = true :=
    (hasSeedIn_eq_true_iff xs (s + 6) (s + 9)).mpr ⟨s + 6, le_refl _, le_refl _, hc2⟩
  have htri : triHullsOverlap xs s 3 3 3 = true := by
    unfold nineAt at hna
    have h2 := (Bool.and_eq_true_iff.mp hna).2
    unfold triHullsOverlap
    dsimp only at h2 ⊢
    rw [show s + 3 + 3 = s + 6 by omega, show s + 6 + 3 = s + 9 by omega]
    exact h2
  have hcheck9 :
      (if (Center.window? xs s (s + 9)).isSome then
        (validTriSplits 9).find? (fun (a, b, c) =>
          hasSeedIn xs s (s + a) && hasSeedIn xs (s + a) (s + a + b) &&
          hasSeedIn xs (s + a + b) (s + a + b + c) && triHullsOverlap xs s a b c)
       else none) = some (3, 3, 3) := by
    simp only [hw9, ↓reduceIte, k1_validTriSplits_nine, List.find?_cons, List.find?_nil]
    have hcond : (hasSeedIn xs s (s + 3) && hasSeedIn xs (s + 3) (s + 3 + 3) &&
        hasSeedIn xs (s + 3 + 3) (s + 3 + 3 + 3) && triHullsOverlap xs s 3 3 3) = true := by
      rw [show s + 3 + 3 = s + 6 by omega, show s + 6 + 3 = s + 9 by omega, hs0, hs1, hs2, htri]
      rfl
    simp [hcond]
  have hlt9 : ∀ n < 9,
      (if (Center.window? xs s (s + n)).isSome then
        (validTriSplits n).find? (fun (a, b, c) =>
          hasSeedIn xs s (s + a) && hasSeedIn xs (s + a) (s + a + b) &&
          hasSeedIn xs (s + a + b) (s + a + b + c) && triHullsOverlap xs s a b c)
       else none) = none := by
    intro n hn
    split
    · apply List.find?_eq_none.mpr
      intro t ht
      have hvt := mem_validTriSplits.mp ht
      exact (k1_no_split_of_lt_nine hn ⟨t, hvt⟩).elim
    · rfl
  unfold firstRegroupSplit?
  have hrange : xs.length - s + 1 = 9 + (xs.length - s + 1 - 9) := by omega
  rw [hrange, List.range_add, List.findSome?_append]
  have hfirst_none : (List.range 9).findSome? (fun n =>
      if (Center.window? xs s (s + n)).isSome then
        (validTriSplits n).find? (fun (a, b, c) =>
          hasSeedIn xs s (s + a) && hasSeedIn xs (s + a) (s + a + b) &&
          hasSeedIn xs (s + a + b) (s + a + b + c) && triHullsOverlap xs s a b c)
      else none) = none := by
    apply list_findSome?_eq_none
    intro n hn
    exact hlt9 n (List.mem_range.mp hn)
  rw [hfirst_none, Option.none_or]
  have hpos : 0 < xs.length - s + 1 - 9 := by omega
  cases hm : xs.length - s + 1 - 9 with
  | zero => omega
  | succ m' =>
    rw [List.range_succ_eq_map, List.map_cons, List.findSome?_cons]
    simp only [Nat.add_zero]
    rw [hcheck9]

/-- C 项核心单层引理：在 `CleanNineStage xs` 上，`splitNineRule`、`regroupRule`、`dropRule`
    的状态机沿任意合法切点行保持同步（`splitNine` 与 `regroup` 状态同构，与 `drop` 的
    `ready / emit3 / emit2` 一一对应），且逐点 `rank` 相等。 -/
private def syncCleanState (i : Nat) : SplitNineState → RegroupState → DropState → Prop
  | .fresh, .fresh, .ready m => m = i
  | .mid e2 e3, .mid e2' e3', .emit3 e2'' e3'' => e2 = e2' ∧ e2 = e2'' ∧ e3 = e3' ∧ e3 = e3''
  | .last e3, .last e3', .emit2 e2'' nm => e3 = e3' ∧ e3 = e2'' ∧ e3 = nm
  | _, _, _ => False

private theorem syncCleanState_step {xs : List (Seg P)} (hclean : CleanNineStage xs)
    {cur next : Nat} {stS : SplitNineState} {stR : RegroupState} {stD : DropState}
    (hsync : syncCleanState cur stS stR stD)
    (hok : cur < next ∧ next ≤ xs.length)
    (hstepS : stepSplitNineState xs stS cur next ≠ .invalid) :
    syncCleanState next
      (stepSplitNineState xs stS cur next)
      (stepRegroupState xs stR cur next)
      (stepDropState xs stD cur next) := by
  have hb : (cur < next && next ≤ xs.length) = true := by
    simp [hok.1, hok.2]
  cases stS with
  | invalid => cases stR <;> cases stD <;> simp [syncCleanState] at hsync
  | mid e2 e3 =>
    cases stR with
    | mid e2' e3' =>
      cases stD with
      | emit3 e2'' e3'' =>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hsync
        unfold stepSplitNineState at hstepS ⊢
        unfold stepRegroupState stepDropState
        simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstepS ⊢
        by_cases hne : (next == e2) = true
        · simp [hne, syncCleanState]
        · simp [hne] at hstepS
      | _ => simp [syncCleanState] at hsync
    | _ => simp [syncCleanState] at hsync
  | last e3 =>
    cases stR with
    | last e3' =>
      cases stD with
      | emit2 e2'' nm =>
        obtain ⟨rfl, rfl, rfl⟩ := hsync
        unfold stepSplitNineState at hstepS ⊢
        unfold stepRegroupState stepDropState
        simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstepS ⊢
        by_cases hne : (next == e3) = true
        · have heq := beq_iff_eq.mp hne
          simp [syncCleanState, heq]
        · simp [hne] at hstepS
      | _ => simp [syncCleanState] at hsync
    | _ => simp [syncCleanState] at hsync
  | fresh =>
    cases stR with
    | fresh =>
      cases stD with
      | ready m =>
        have hm : m = cur := hsync
        subst hm
        unfold stepSplitNineState at hstepS ⊢
        unfold stepRegroupState stepDropState
        simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, lt_irrefl] at hstepS ⊢
        cases hs : firstSeedFrom xs m with
        | none => simp [hs] at hstepS
        | some s =>
          simp only [hs] at hstepS ⊢
          by_cases hw9 : (Center.window? xs s (s + 9)).isSome = true
          · obtain ⟨hna, hc1, hc2⟩ := hclean s hw9
            have hreg := firstRegroupSplit_eq_333_of_clean hw9 hna hc1 hc2
            simp only [hw9, hna, hreg, hc1, hc2, ↓reduceIte] at hstepS ⊢
            by_cases hne : (next == s + 3) = true
            · simp [hne, syncCleanState, Nat.add_assoc]
            · simp [hne] at hstepS
          · have hw9f : (Center.window? xs s (s + 9)).isSome = false := Bool.eq_false_iff.mpr hw9
            have hreg : firstRegroupSplit? xs s = none := firstRegroupSplit_none_of_noWindow9 hw9f
            simp only [hw9f, Bool.false_eq_true, ↓reduceIte, hreg] at hstepS ⊢
            by_cases hext : s + extRun xs s < xs.length
            · simp [hext, syncCleanState]
            · simp [hext] at hstepS
      | _ => simp [syncCleanState] at hsync
    | _ => simp [syncCleanState] at hsync

private theorem syncCleanState_class_eq {xs : List (Seg P)} (hclean : CleanNineStage xs)
    {past : List Nat} {i j : Nat}
    (hsync : syncCleanState i
      (evalSplitNineState xs past i)
      (evalRegroupState xs past i)
      (evalDropState xs past i)) :
    splitNineClass xs past i j = regroupClass xs past i j ∧
    splitNineClass xs past i j = dropClass xs past i j := by
  unfold splitNineClass regroupClass dropClass
  by_cases hg : (decide (j > xs.length) || decide (j ≤ i)) = true
  · simp [hg]
  · have hgf : (decide (j > xs.length) || decide (j ≤ i)) = false := Bool.eq_false_iff.mpr hg
    simp only [hgf, Bool.false_eq_true, ↓reduceIte]
    cases hS : evalSplitNineState xs past i with
    | invalid =>
      rw [hS] at hsync
      cases hR : evalRegroupState xs past i <;> rw [hR] at hsync <;>
        cases hD : evalDropState xs past i <;> rw [hD] at hsync <;>
        simp [syncCleanState] at hsync
    | mid e2 e3 =>
      rw [hS] at hsync
      cases hR : evalRegroupState xs past i <;> rw [hR] at hsync
      · simp [syncCleanState] at hsync
      · cases hD : evalDropState xs past i <;> rw [hD] at hsync
        · simp [syncCleanState] at hsync
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := hsync; simp
        · simp [syncCleanState] at hsync
        · simp [syncCleanState] at hsync
      · simp [syncCleanState] at hsync
      · simp [syncCleanState] at hsync
    | last e3 =>
      rw [hS] at hsync
      cases hR : evalRegroupState xs past i <;> rw [hR] at hsync
      · simp [syncCleanState] at hsync
      · simp [syncCleanState] at hsync
      · cases hD : evalDropState xs past i <;> rw [hD] at hsync
        · simp [syncCleanState] at hsync
        · simp [syncCleanState] at hsync
        · obtain ⟨rfl, rfl, rfl⟩ := hsync; simp
        · simp [syncCleanState] at hsync
      · simp [syncCleanState] at hsync
    | fresh =>
      rw [hS] at hsync
      cases hR : evalRegroupState xs past i with
      | fresh =>
        rw [hR] at hsync
        cases hD : evalDropState xs past i with
        | ready m =>
          rw [hD] at hsync
          have hm : m = i := hsync
          subst hm
          simp only [lt_irrefl, ↓reduceIte]
          cases hs : firstSeedFrom xs m with
          | none => simp
          | some s =>
            by_cases hj3 : j < s + 3
            · simp [hj3]
            · simp only [hj3, ↓reduceIte]
              by_cases hw9 : (Center.window? xs s (s + 9)).isSome = true
              · obtain ⟨hna, hc1, hc2⟩ := hclean s hw9
                have hreg := firstRegroupSplit_eq_333_of_clean hw9 hna hc1 hc2
                simp [hna, hw9, hreg]
              · have hw9f : (Center.window? xs s (s + 9)).isSome = false := Bool.eq_false_iff.mpr hw9
                have hna : nineAt xs s = false := by unfold nineAt; simp [hw9f]
                have hreg : firstRegroupSplit? xs s = none := firstRegroupSplit_none_of_noWindow9 hw9f
                simp only [hna, hw9f, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hreg]
                by_cases hep : (earlyTimingPullback xs s j && blockExtWithin 9 (xs.extract m j)) = true
                · simp [hep]
                · have hepf : (earlyTimingPullback xs s j && blockExtWithin 9 (xs.extract m j)) = false :=
                    Bool.eq_false_iff.mpr hep
                  simp only [hepf, Bool.false_eq_true, ↓reduceIte]
                  by_cases hcap : s + 9 ≤ j
                  · have hwnone : Center.window? xs s j = none := by
                      cases hwj : Center.window? xs s j with
                      | none => rfl
                      | some z =>
                        have hw9' : (Center.window? xs s (s + 9)).isSome = true :=
                          window?_prefix (s + 9) (by rw [hwj]; rfl) (by omega) hcap
                        rw [hw9'] at hw9f; contradiction
                    simp [hcap, hwnone]
                  · simp [hcap]
                    exact ⟨rfl, rfl⟩
        | _ => rw [hD] at hsync; simp [syncCleanState] at hsync
      | _ => rw [hR] at hsync; cases evalDropState xs past i <;> simp [syncCleanState] at hsync

private theorem syncCleanState_rank_eq {xs : List (Seg P)} (hclean : CleanNineStage xs)
    {k : Nat} {past : List Nat} {i : Nat}
    (hsync : syncCleanState i
      (evalSplitNineState xs past i)
      (evalRegroupState xs past i)
      (evalDropState xs past i)) :
    (∀ j, splitNineRule.rank k xs past i j = regroupRule.rank k xs past i j) ∧
    (∀ j, splitNineRule.rank k xs past i j = dropRule.rank k xs past i j) := by
  have hc1 : ∀ j, splitNineClass xs past i j = regroupClass xs past i j := fun j =>
    (syncCleanState_class_eq hclean hsync).1
  have hc2 : ∀ j, splitNineClass xs past i j = dropClass xs past i j := fun j =>
    (syncCleanState_class_eq hclean hsync).2
  constructor
  · intro j
    change splitNineScore xs past i j = regroupScore xs past i j
    unfold splitNineScore regroupScore
    simp only [hc1]; rfl
  · intro j
    change splitNineScore xs past i j = dropScore xs past i j
    unfold splitNineScore dropScore
    simp only [hc2]; rfl

private theorem ends_eq_of_rank_eq {r1 r2 : BlockRule} {k : Nat} {xs : List (Seg P)}
    {past : List Nat} {i : Nat}
    (h : ∀ j, r1.rank k xs past i j = r2.rank k xs past i j) :
    r1.ends k xs past i = r2.ends k xs past i := by
  unfold BlockRule.ends
  congr 1; funext j; split <;> simp [h]

private theorem preferred_eq_of_rank_eq {r1 r2 : BlockRule} {k : Nat} {xs : List (Seg P)}
    {past : List Nat} {i j : Nat}
    (h : ∀ t, r1.rank k xs past i t = r2.rank k xs past i t) :
    r1.preferred k xs past i j = r2.preferred k xs past i j := by
  unfold BlockRule.preferred
  rw [h j, ends_eq_of_rank_eq h]

private theorem splitNine_step_ne_invalid_of_winner {k : Nat} {xs : List (Seg P)}
    {past : List Nat} {i j : Nat}
    (hpref : splitNineRule.preferred k xs past i j = true) :
    stepSplitNineState xs (evalSplitNineState xs past i) i j ≠ .invalid := by
  obtain ⟨sc, hrank, hij, hjlen, _⟩ := PreTower.pref_info splitNineRule hpref
  have hcls : ∃ v, splitNineClass xs past i j = some v := by
    change splitNineScore xs past i j = some sc at hrank
    unfold splitNineScore at hrank
    cases hc : splitNineClass xs past i j with
    | none => simp [hc] at hrank
    | some v => exact ⟨v, rfl⟩
  obtain ⟨v, hv⟩ := hcls
  have hb : (i < j && j ≤ xs.length) = true := by simp [hij, hjlen]
  unfold splitNineClass at hv
  have hng : (decide (j > xs.length) || decide (j ≤ i)) = false := by
    rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
  simp only [hng, Bool.false_eq_true, ↓reduceIte] at hv
  unfold stepSplitNineState
  simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hst : evalSplitNineState xs past i with
  | invalid => simp [hst] at hv
  | mid e2 e3 =>
    simp only [hst] at hv
    split at hv
    · rename_i hne; simp [hne]
    · contradiction
  | last e3 =>
    simp only [hst] at hv
    split at hv
    · rename_i hne; simp [hne]
    · contradiction
  | fresh =>
    simp only [hst] at hv
    cases hs : firstSeedFrom xs i with
    | none => simp [hs] at hv
    | some s =>
      simp only [hs] at hv ⊢
      split at hv
      · contradiction
      · by_cases hna : nineAt xs s = true
        · have hw9 : (Center.window? xs s (s + 9)).isSome = true := by
            unfold nineAt at hna; exact (Bool.and_eq_true_iff.mp hna).1
          simp only [hna, ↓reduceIte] at hv
          simp only [hw9, hna, ↓reduceIte]
          split at hv
          · rename_i hne; simp [hne]
          · contradiction
        · have hnaf : nineAt xs s = false := Bool.eq_false_iff.mpr hna
          simp only [hnaf, Bool.false_eq_true, ↓reduceIte] at hv
          by_cases hw9 : (Center.window? xs s (s + 9)).isSome = true
          · simp only [hw9, hnaf, Bool.false_eq_true, ↓reduceIte]
            by_cases hcap : s + 9 ≤ j
            · simp only [hcap, hw9, decide_true, Bool.and_self, ↓reduceIte] at hv
              split at hv
              · contradiction
              · rename_i hne
                have hjeq : j = s + 9 := by simpa using hne
                simp [hjeq]
            · have hjlt9 : j < s + 9 := by omega
              have hnoep : earlyTimingPullback xs s j = false := window9_imp_no_earlyPullback_pub hw9 (by omega)
              simp only [hcap, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnoep] at hv
              obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp hw9
              cases hwj : Center.window? xs s j with
              | none => simp [hwj] at hv
              | some z =>
                cases hxj : xs[j]? with
                | none => simp [hwj, hxj] at hv
                | some leave =>
                  have hext : z.extendsWith leave := before_longer hwj hz9 hjlt9 hxj
                  simp [hwj, hxj, hext] at hv
          · have hw9f : (Center.window? xs s (s + 9)).isSome = false := Bool.eq_false_iff.mpr hw9
            simp only [hw9f, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hv ⊢
            by_cases hep : (earlyTimingPullback xs s j && blockExtWithin 9 (xs.extract i j)) = true
            · obtain ⟨hep1, _⟩ := Bool.and_eq_true_iff.mp hep
              have hext_lt := earlyTimingPullback_breaks_core_lt_pub hjlen hep1
              simp [show s + extRun xs s < xs.length by omega]
            · have hepf : (earlyTimingPullback xs s j && blockExtWithin 9 (xs.extract i j)) = false :=
                Bool.eq_false_iff.mpr hep
              simp only [hepf, Bool.false_eq_true, ↓reduceIte] at hv
              split at hv
              · contradiction
              · cases hwj : Center.window? xs s j with
                | none => simp [hwj] at hv
                | some z =>
                  cases hxj : xs[j]? with
                  | none => simp [hwj, hxj] at hv
                  | some leave =>
                    simp only [hwj, hxj] at hv
                    split at hv
                    · rename_i hno
                      have hw3 : ∃ z3, Center.window? xs s (s + 3) = some z3 ∧ z3.core = z.core := by
                        obtain ⟨e, h3, hlenj⟩ := win_fields hwj
                        have hws3 := window?_prefix (s + 3) (by rw [hwj]; rfl) (le_refl _) h3
                        obtain ⟨z3, hz3⟩ := Option.isSome_iff_exists.mp hws3
                        refine ⟨z3, hz3, ?_⟩
                        obtain ⟨e3, _, _⟩ := win_fields hz3
                        have hpref : xs.extract s (s + 3) <+: xs.extract s j := by
                          simpa [List.extract] using List.take_prefix_take_left (l := xs.drop s) (show 3 ≤ j - s by omega)
                        rw [e3, e] at hpref
                        rcases hpref with ⟨t, ht⟩
                        simp [Center.cover] at ht
                        obtain ⟨ha, hb, hc, _⟩ := ht
                        cases z3; cases z; simp_all [Center.core]
                      obtain ⟨z3, hz3, hcore_eq⟩ := hw3
                      have hle := extRun_le_of_not_overlaps_pub hz3 (win_fields hwj).2.1 hxj (hcore_eq ▸ of_decide_eq_true hno)
                      have hjlt : j < xs.length := by
                        by_contra hge
                        rw [List.getElem?_eq_none (by omega)] at hxj; contradiction
                      simp [show s + extRun xs s < xs.length by omega]
                    · contradiction

private theorem mem_zipIdx_spec {α : Type _} {l : List α} {p : α × Nat} (h : p ∈ l.zipIdx) :
    ∃ hlt : p.2 < l.length, l[p.2]'hlt = p.1 := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem h
  simp only [List.length_zipIdx] at hk
  simp only [List.getElem_zipIdx, Nat.zero_add] at hget
  have hp2 : p.2 = k := by rw [← hget]
  have hp1 : p.1 = l[k]'hk := by rw [← hget]
  refine ⟨hp2 ▸ hk, ?_⟩
  subst hp2; exact hp1.symm

private theorem walkRegroupState_append (xs : List (Seg P)) (st : RegroupState) :
    ∀ (l : List Nat) (a b : Nat),
      walkRegroupState xs st (l ++ [a, b]) =
        stepRegroupState xs (walkRegroupState xs st (l ++ [a])) a b
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | _ :: y :: rest, a, b => walkRegroupState_append xs _ (y :: rest) a b

private theorem evalRegroupState_cons (xs : List (Seg P)) (past : List Nat) (a b : Nat) :
    evalRegroupState xs (a :: past) b =
      stepRegroupState xs (evalRegroupState xs past a) a b := by
  unfold evalRegroupState
  rw [List.reverse_cons, List.append_assoc, List.singleton_append]
  exact walkRegroupState_append xs .fresh past.reverse a b

/-- C 项定理 1（洁净九段层单层等价）：
    若段列 `xs` 满足 `CleanNineStage xs`，则 `splitNineRule` 走出的任意规范切点行
    同时也是 `regroupRule` 和 `dropRule` 的规范切点行。 -/
theorem c_clean_stage_detBlocks_eq {k : Nat} {xs : List (Seg P)} {row : List Nat}
    (hclean : CleanNineStage xs)
    (hS : DeterministicBlocks splitNineRule k xs row = true) :
    DeterministicBlocks regroupRule k xs row = true ∧
    DeterministicBlocks dropRule k xs row = true := by
  unfold DeterministicBlocks at hS ⊢
  obtain ⟨hhead, hall⟩ := Bool.and_eq_true_iff.mp hS
  have hall' := List.all_eq_true.mp hall
  have hsync_at : ∀ idx (hidx : idx < row.length),
      syncCleanState (row[idx]'hidx)
        (evalSplitNineState xs (row.take idx).reverse (row[idx]'hidx))
        (evalRegroupState xs (row.take idx).reverse (row[idx]'hidx))
        (evalDropState xs (row.take idx).reverse (row[idx]'hidx)) := by
    intro idx
    induction idx with
    | zero =>
      intro h0
      simp only [List.take_zero, List.reverse_nil]
      unfold evalSplitNineState evalRegroupState evalDropState
      simp [walkSplitNineState, walkRegroupState, walkDropState, syncCleanState]
    | succ m ih =>
      intro hsm
      have hm : m < row.length := by omega
      have hprev := ih hm
      have hmem : (row[m]'hm, m) ∈ row.zipIdx := by
        have hl : m < row.zipIdx.length := by simp [hm]
        have heq : row.zipIdx[m]'hl = (row[m]'hm, m) := by simp
        rw [← heq]; exact List.getElem_mem hl
      have hstep_ok := hall' (row[m]'hm, m) hmem
      simp only [List.getElem?_eq_getElem hsm] at hstep_ok
      have hwin := of_decide_eq_true hstep_ok
      have hmem_next : row[m + 1]'hsm ∈
          ((splitNineRule.ends k xs (row.take m).reverse (row[m]'hm)).filter
            (fun q => splitNineRule.preferred k xs (row.take m).reverse (row[m]'hm) q.1)).map Prod.fst := by
        rw [hwin]; simp
      obtain ⟨⟨j', sc'⟩, hflt, hj'⟩ := List.mem_map.mp hmem_next
      dsimp only at hj'; subst hj'
      obtain ⟨hend, hpref⟩ := List.mem_filter.mp hflt
      obtain ⟨hij, hjlen, _⟩ := mem_ends splitNineRule k xs hend
      have hne_inv := splitNine_step_ne_invalid_of_winner hpref
      have htake : (row.take (m + 1)).reverse = (row[m]'hm) :: (row.take m).reverse := by
        rw [List.take_succ_eq_append_getElem hm, List.reverse_append, List.reverse_singleton,
            List.singleton_append]
      rw [htake, evalSplitNineState_cons, evalRegroupState_cons, evalDropState_cons]
      exact syncCleanState_step hclean hprev ⟨hij, hjlen⟩ hne_inv
  have hbuild : ∀ (r : BlockRule),
      (∀ idx (hidx : idx < row.length) j,
        splitNineRule.rank k xs (row.take idx).reverse (row[idx]'hidx) j =
        r.rank k xs (row.take idx).reverse (row[idx]'hidx) j) →
      (decide (row.head? = some 0) &&
        row.zipIdx.all fun p =>
          let past := (row.take p.2).reverse
          let ends := r.ends k xs past p.1
          match row[p.2 + 1]? with
          | some j => decide ((ends.filter fun q => r.preferred k xs past p.1 q.1).map Prod.fst = [j])
          | none => ends.isEmpty) = true := by
    intro r hr_eq
    apply Bool.and_eq_true_iff.mpr
    refine ⟨hhead, List.all_eq_true.mpr ?_⟩
    intro ⟨v, idx⟩ hmem
    obtain ⟨hlt, hget⟩ := mem_zipIdx_spec hmem
    dsimp only at hlt hget
    have hS_i := hall' (v, idx) hmem
    have hreq : ∀ j, splitNineRule.rank k xs (row.take idx).reverse v j =
        r.rank k xs (row.take idx).reverse v j := by
      rw [← hget]; exact hr_eq idx hlt
    have hends := ends_eq_of_rank_eq hreq
    have hprefs : ∀ q, splitNineRule.preferred k xs (row.take idx).reverse v q =
        r.preferred k xs (row.take idx).reverse v q := fun q => preferred_eq_of_rank_eq hreq
    dsimp only at hS_i ⊢
    rw [← hends]
    cases hnext : row[idx + 1]? with
    | none => simpa [hnext] using hS_i
    | some j =>
      simp only [hnext] at hS_i ⊢
      simpa only [hprefs] using hS_i
  exact ⟨hbuild regroupRule (fun idx hidx => (syncCleanState_rank_eq hclean (hsync_at idx hidx)).1),
         hbuild dropRule (fun idx hidx => (syncCleanState_rank_eq hclean (hsync_at idx hidx)).2)⟩

/-- C 项定理 2（无九段窗口层：若 `splitNineRule` 走出规范切点行 `row`，
    则 `carryNineRule CarryNineParams.default` 同样走出完全相同的规范切点行 `row`，
    且 `expandNineSplits xs row = row`）。 -/
theorem c_noNine_stage_carry_eq_split {k : Nat} {xs : List (Seg P)} {row : List Nat}
    (hno : NoNineWindowStage xs)
    (hS : DeterministicBlocks splitNineRule k xs row = true) :
    DeterministicBlocks (carryNineRule CarryNineParams.default) k xs row = true ∧
    expandNineSplits xs row = row := by
  have hexp : ∀ l, expandNineSplits xs l = l := by
    intro l
    induction l with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b tail =>
        unfold expandNineSplits
        cases firstSeedFrom xs a with
        | none => simp [ih]
        | some s =>
          have hna : nineAt xs s = false := by unfold nineAt; simp [hno s]
          simp [hna, ih]
  unfold DeterministicBlocks at hS ⊢
  obtain ⟨hhead, hall⟩ := Bool.and_eq_true_iff.mp hS
  have hall' := List.all_eq_true.mp hall
  have hfresh_at : ∀ idx (hidx : idx < row.length),
      evalSplitNineState xs (row.take idx).reverse (row[idx]'hidx) = .fresh := by
    intro idx
    induction idx with
    | zero =>
      intro _
      simp only [List.take_zero, List.reverse_nil]
      unfold evalSplitNineState; rfl
    | succ m ih =>
      intro hsm
      have hm : m < row.length := by omega
      have hprev := ih hm
      have hmem : (row[m]'hm, m) ∈ row.zipIdx := by
        have hl : m < row.zipIdx.length := by simp [hm]
        have heq : row.zipIdx[m]'hl = (row[m]'hm, m) := by simp
        rw [← heq]; exact List.getElem_mem hl
      have hstep_ok := hall' (row[m]'hm, m) hmem
      simp only [List.getElem?_eq_getElem hsm] at hstep_ok
      have hwin := of_decide_eq_true hstep_ok
      have hmem_next : row[m + 1]'hsm ∈
          ((splitNineRule.ends k xs (row.take m).reverse (row[m]'hm)).filter
            (fun q => splitNineRule.preferred k xs (row.take m).reverse (row[m]'hm) q.1)).map Prod.fst := by
        rw [hwin]; simp
      obtain ⟨⟨j', sc'⟩, hflt, hj'⟩ := List.mem_map.mp hmem_next
      dsimp only at hj'; subst hj'
      obtain ⟨hend, hpref⟩ := List.mem_filter.mp hflt
      obtain ⟨hij, hjlen, _⟩ := mem_ends splitNineRule k xs hend
      have hne_inv := splitNine_step_ne_invalid_of_winner hpref
      have htake : (row.take (m + 1)).reverse = (row[m]'hm) :: (row.take m).reverse := by
        rw [List.take_succ_eq_append_getElem hm, List.reverse_append, List.reverse_singleton,
            List.singleton_append]
      rw [htake, evalSplitNineState_cons, hprev]
      rw [hprev] at hne_inv
      unfold stepSplitNineState at hne_inv ⊢
      have hb : (row[m]'hm < row[m + 1]'hsm && row[m + 1]'hsm ≤ xs.length) = true := by
        simp [hij, hjlen]
      simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hne_inv ⊢
      cases hs : firstSeedFrom xs (row[m]'hm) with
      | none => simp [hs] at hne_inv
      | some s =>
        simp only [hs, hno s, Bool.false_eq_true, ↓reduceIte] at hne_inv ⊢
        by_cases hext : s + extRun xs s < xs.length
        · simp [hext]
        · simp [hext] at hne_inv
  refine ⟨?_, hexp row⟩
  apply Bool.and_eq_true_iff.mpr
  refine ⟨hhead, List.all_eq_true.mpr ?_⟩
  intro ⟨v, idx⟩ hmem
  obtain ⟨hlt, hget⟩ := mem_zipIdx_spec hmem
  dsimp only at hlt hget
  have hS_i := hall' (v, idx) hmem
  have hfr : evalSplitNineState xs (row.take idx).reverse v = .fresh := by
    rw [← hget]; exact hfresh_at idx hlt
  have hno_u : isNineUpgradeAt xs v = false := by
    unfold isNineUpgradeAt
    cases firstSeedFrom xs v with
    | none => rfl
    | some s => simp [nineAt, hno s]
  have hreq : ∀ j, splitNineRule.rank k xs (row.take idx).reverse v j =
      (carryNineRule CarryNineParams.default).rank k xs (row.take idx).reverse v j := fun j =>
    (s1a_splitNine_eq_carry_of_fresh_not_upgrade k xs (row.take idx).reverse (row.take idx).reverse v j hfr hno_u).1
  have hends := ends_eq_of_rank_eq hreq
  have hprefs : ∀ q, splitNineRule.preferred k xs (row.take idx).reverse v q =
      (carryNineRule CarryNineParams.default).preferred k xs (row.take idx).reverse v q :=
    fun q => preferred_eq_of_rank_eq hreq
  dsimp only at hS_i ⊢
  rw [← hends]
  cases hnext : row[idx + 1]? with
  | none => simpa [hnext] using hS_i
  | some j =>
    simp only [hnext] at hS_i ⊢
    simpa only [hprefs] using hS_i

/-- C 项定理 3（全塔逐层一致定理，覆盖第 0 层、第 1 层及任意更高层）：
    若 `splitNineRule` 的 `TopZero` 规范塔 `tS` 在每一已完成层与顶层的段列上均满足 `CleanNineStage`
    （不含不成核的九段子窗与非共端 `window9 ∧ ¬nineAt`），则 `splitNineRule`、`regroupRule`、
    `dropRule` 三者的 `TopZero` 规范塔在**所有层（L0、L1、L2、...）**切点行逐层完全相等。 -/
theorem c_clean_tower_all_levels_eq (dir : CoarseDirPolicy) (base : AltSeq P)
    (tS : TopZeroDecomp splitNineRule dir base)
    (tR : TopZeroDecomp regroupRule dir base)
    (tD : TopZeroDecomp dropRule dir base)
    (hclean : ∀ levels top, tS.val.stages? = some (levels, top) →
      (∀ entry ∈ levels, CleanNineStage entry.1.items) ∧ CleanNineStage top.items) :
    tS.val.cuts = tR.val.cuts ∧ tS.val.cuts = tD.val.cuts := by
  have hS_canon : IsTopZeroCanonical tS.val = true := tS.property.2
  cases hst : tS.val.stages? with
  | none => unfold IsTopZeroCanonical at hS_canon; simp [hst] at hS_canon
  | some p =>
    rcases p with ⟨levels, top⟩
    obtain ⟨hclean_lv, hclean_top⟩ := hclean levels top hst
    unfold IsTopZeroCanonical at hS_canon
    simp only [hst, Bool.and_eq_true_iff] at hS_canon
    obtain ⟨hrowsS, htopS⟩ := hS_canon
    have hrowsS' := List.all_eq_true.mp hrowsS
    have htop_sync : syncCleanState 0
        (evalSplitNineState top.items [] 0)
        (evalRegroupState top.items [] 0)
        (evalDropState top.items [] 0) := by
      unfold evalSplitNineState evalRegroupState evalDropState
      simp [walkSplitNineState, walkRegroupState, walkDropState, syncCleanState]
    have htop_rk := syncCleanState_rank_eq (k := levels.length) hclean_top htop_sync
    have htopR : (regroupRule.ends levels.length top.items [] 0).isEmpty = true := by
      rw [← ends_eq_of_rank_eq htop_rk.1]; exact htopS
    have htopD : (dropRule.ends levels.length top.items [] 0).isEmpty = true := by
      rw [← ends_eq_of_rank_eq htop_rk.2]; exact htopS
    have hcast : ∀ (r : BlockRule) (tOther : TopZeroDecomp r dir base),
        (∀ entry ∈ levels.zipIdx, DeterministicBlocks r entry.2 entry.1.1.items entry.1.2 = true) →
        (r.ends levels.length top.items [] 0).isEmpty = true →
        tS.val.cuts = tOther.val.cuts := by
      intro r tOther hdet htop_r
      let tAsR : LevelTower r dir base := ⟨tS.val.partition, tS.val.anchored, tS.val.realized⟩
      have hcan : IsTopZeroCanonical tAsR = true := by
        unfold IsTopZeroCanonical
        have hst' : tAsR.stages? = some (levels, top) := hst
        simp only [hst', Bool.and_eq_true_iff, List.all_eq_true]
        exact ⟨hdet, htop_r⟩
      have hsame := PreTower.TopZero.z2 tAsR tOther.val hcan tOther.property.2
      exact hsame
    refine ⟨hcast regroupRule tR ?_ htopR, hcast dropRule tD ?_ htopD⟩
    · intro entry hmem
      obtain ⟨hlt, hget⟩ := mem_zipIdx_spec hmem
      have hcl : CleanNineStage entry.1.1.items := hclean_lv entry.1 (hget ▸ List.getElem_mem hlt)
      exact (c_clean_stage_detBlocks_eq hcl (hrowsS' entry hmem)).1
    · intro entry hmem
      obtain ⟨hlt, hget⟩ := mem_zipIdx_spec hmem
      have hcl : CleanNineStage entry.1.1.items := hclean_lv entry.1 (hget ▸ List.getElem_mem hlt)
      exact (c_clean_stage_detBlocks_eq hcl (hrowsS' entry hmem)).2

/-- C 项定理 4（全塔无九段窗口时，全部四个候选在所有层 L0, L1, L2, ... 完全相等）。 -/
theorem c_noNine_tower_all_four_eq (dir : CoarseDirPolicy) (base : AltSeq P)
    (tC : TopZeroDecomp (carryNineRule CarryNineParams.default) dir base)
    (tS : TopZeroDecomp splitNineRule dir base)
    (tR : TopZeroDecomp regroupRule dir base)
    (tD : TopZeroDecomp dropRule dir base)
    (hno : ∀ levels top, tS.val.stages? = some (levels, top) →
      (∀ entry ∈ levels, NoNineWindowStage entry.1.items) ∧ NoNineWindowStage top.items) :
    tC.val.cuts = tS.val.cuts ∧ tS.val.cuts = tR.val.cuts ∧ tS.val.cuts = tD.val.cuts := by
  have hclean : ∀ levels top, tS.val.stages? = some (levels, top) →
      (∀ entry ∈ levels, CleanNineStage entry.1.items) ∧ CleanNineStage top.items := by
    intro levels top hst
    obtain ⟨h1, h2⟩ := hno levels top hst
    refine ⟨fun e he s hw => ?_, fun s hw => ?_⟩
    · have := h1 e he s; rw [hw] at this; contradiction
    · have := h2 s; rw [hw] at this; contradiction
  obtain ⟨hSR, hSD⟩ := c_clean_tower_all_levels_eq dir base tS tR tD hclean
  have hCS : tC.val.cuts = tS.val.cuts := by
    have hS_canon : IsTopZeroCanonical tS.val = true := tS.property.2
    cases hst : tS.val.stages? with
    | none => unfold IsTopZeroCanonical at hS_canon; simp [hst] at hS_canon
    | some p =>
      rcases p with ⟨levels, top⟩
      obtain ⟨hno_lv, hno_top⟩ := hno levels top hst
      unfold IsTopZeroCanonical at hS_canon
      simp only [hst, Bool.and_eq_true_iff] at hS_canon
      obtain ⟨hrowsS, htopS⟩ := hS_canon
      have hrowsS' := List.all_eq_true.mp hrowsS
      have htopC : ((carryNineRule CarryNineParams.default).ends levels.length top.items [] 0).isEmpty = true := by
        have hno0 : isNineUpgradeAt top.items 0 = false := by
          unfold isNineUpgradeAt
          cases firstSeedFrom top.items 0 with
          | none => rfl
          | some s => simp [nineAt, hno_top s]
        have hrk : ∀ j, splitNineRule.rank levels.length top.items [] 0 j =
            (carryNineRule CarryNineParams.default).rank levels.length top.items [] 0 j := fun j =>
          (s1a_splitNine_eq_carry_nil_past levels.length top.items 0 j hno0).1
        rw [← ends_eq_of_rank_eq hrk]; exact htopS
      let tAsC : LevelTower (carryNineRule CarryNineParams.default) dir base :=
        ⟨tS.val.partition, tS.val.anchored, tS.val.realized⟩
      have hcanC : IsTopZeroCanonical tAsC = true := by
        unfold IsTopZeroCanonical
        have hst' : tAsC.stages? = some (levels, top) := hst
        simp only [hst', Bool.and_eq_true_iff, List.all_eq_true]
        refine ⟨?_, htopC⟩
        intro entry hmem
        obtain ⟨hlt, hget⟩ := mem_zipIdx_spec hmem
        have hno_e : NoNineWindowStage entry.1.1.items := hno_lv entry.1 (hget ▸ List.getElem_mem hlt)
        exact (c_noNine_stage_carry_eq_split hno_e (hrowsS' entry hmem)).1
      exact PreTower.TopZero.z2 tC.val tAsC tC.property.2 hcanC
  exact ⟨hCS, hSR, hSD⟩

end LevelRelationsTheorems

section LevelRelationsWitnesses

/-- 13 段（价位 0..5）L1 切点行分歧见证：`splitNine` 深度 2（L1 = `[0,9]`），
    `carry` / `regroup` / `drop` 均为深度 1（无 L1 切点行）。
    同时作为 `split_vs_regroup` 与 `split_vs_drop` 的最短 L1 切点行分歧见证。 -/
def l1SplitVsRegroupDrop13 : Zigzag Nat :=
  ⟨⟨segsOfPrices [0, 5, 0, 5, 4, 5, 4, 5, 0, 3, 2, 3, 0, 1], by decide⟩, by decide⟩

/-- 15 段（价位 0..6）L1 切点行分歧见证：`regroup` 深度 2（L1 = `[0,11]`），
    `carry` / `split` / `drop` 均为深度 1（无 L1 切点行）。
    作为第 6 对 `regroup_vs_drop` 的最短 L1 切点行分歧见证（亦是 `split_vs_regroup` 的反向见证）。 -/
def l1RegroupVsDrop15 : Zigzag Nat :=
  ⟨⟨segsOfPrices [0, 2, 0, 2, 0, 3, 2, 3, 0, 1, 0, 6, 5, 6, 3, 4], by decide⟩, by decide⟩

/-- C 项 6 对候选在第 1 层切点行（`cuts[1]?`）上的全部最短分歧内核核验：
    - `depth2Witness13`（13 段，价位 `0..5`）：分开 `carry` 与其余三者（`carry` L1 空，另三者 L1 = `[0,9]`）；
    - `l1SplitVsRegroupDrop13`（13 段，价位 `0..5`）：分开 `split` 与 `regroup`/`drop`（`split` L1 = `[0,9]`，另两者 L1 空）；
    - `l1RegroupVsDrop15`（15 段，价位 `0..6`）：分开 `regroup` 与 `drop`（`regroup` L1 = `[0,11]`，`drop` L1 空）。 -/
theorem c_all_six_pairs_l1_divergence_witnesses :
    -- 见证 1（13 段）：carry vs split / carry vs regroup / carry vs drop
    (evalTower (carryNineRule CarryNineParams.default) depth2Witness13.val).1 = [[0, 9, 12]] ∧
    (evalTower splitNineRule depth2Witness13.val).1 = [[0, 3, 6, 9, 12], [0, 9]] ∧
    (evalTower regroupRule depth2Witness13.val).1 = [[0, 3, 6, 9, 12], [0, 9]] ∧
    (evalTower dropRule depth2Witness13.val).1 = [[0, 3, 6, 9, 12], [0, 9]] ∧
    -- 见证 2（13 段）：split vs regroup / split vs drop
    (evalTower (carryNineRule CarryNineParams.default) l1SplitVsRegroupDrop13.val).1 = [[0, 9, 12]] ∧
    (evalTower splitNineRule l1SplitVsRegroupDrop13.val).1 = [[0, 3, 6, 9, 12], [0, 9]] ∧
    (evalTower regroupRule l1SplitVsRegroupDrop13.val).1 = [[0, 3, 6, 11]] ∧
    (evalTower dropRule l1SplitVsRegroupDrop13.val).1 = [[0, 3, 6, 12]] ∧
    -- 见证 3（15 段）：regroup vs drop（及 regroup vs split 反向）
    (evalTower (carryNineRule CarryNineParams.default) l1RegroupVsDrop15.val).1 = [[0, 9, 14]] ∧
    (evalTower splitNineRule l1RegroupVsDrop15.val).1 = [[0, 3, 6, 9, 14]] ∧
    (evalTower regroupRule l1RegroupVsDrop15.val).1 = [[0, 3, 6, 11, 14], [0, 11]] ∧
    (evalTower dropRule l1RegroupVsDrop15.val).1 = [[0, 3, 6, 14]] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end LevelRelationsWitnesses

/-! ## 第三部分（D 项）：两种升级判据的一致域定理与双向最短反例见证 -/

section PartD

universe u
variable {P : Type u} [LinearOrder P]

/-- 判据 1（按定义构造，`017:38` / `017:762`）：
    区间 `[l, r)` 存在奇数三元组 `(a, b, c)`（每组至少 3 段），三组各自含本级中枢且三组凸包有公共交。 -/
def ConstructiveUpgrade (xs : List (Seg P)) (l r : Nat) : Bool :=
  decide (l < r ∧ r ≤ xs.length) &&
  (validTriSplits (r - l)).any fun (a, b, c) =>
    hasSeedIn xs l (l + a) &&
    hasSeedIn xs (l + a) (l + a + b) &&
    hasSeedIn xs (l + a + b) r &&
    triHullsOverlap xs l a b c

/-- 判据 2a（按延续定理排除，纯几何窗级版，`020:44` / `020:58`，不带 9 段长度帽）：
    区间 `[l, r)` 内，首核所成前枢 `z1 = window? xs s e1` 经第三类离开 `k` 后，
    首个成核后枢 `z2 = window? xs n r` 满足 `expandsWith z1 z2`。 -/
def ExpansionPairWindow (xs : List (Seg P)) (l r : Nat) : Bool :=
  decide (r ≤ xs.length) &&
  match firstSeedFrom xs l with
  | none => false
  | some s =>
    let xs' := xs.take r
    (List.range (r - s)).any fun extra =>
      match Center.window? xs' s (s + 3 + extra) with
      | none => false
      | some z =>
        ((z.departureIndex? .up xs' <|> z.departureIndex? .down xs').bind
          (fun k => firstSeedFrom xs' (k + 1))).any fun n =>
          (Center.window? xs' n r).any (expandsWith z)

/-- 判据 2b（现行实现途径二 `earlyTimingPullback` 窗级版，含前后枢各至多 9 段）。 -/
def Path2Window (xs : List (Seg P)) (l r : Nat) : Bool :=
  decide (r ≤ xs.length) &&
  match firstSeedFrom xs l with
  | none => false
  | some s => earlyTimingPullback xs s r

/-- 序列级存在性版本（是否存在某子窗满足对应判据）。 -/
def HasConstructiveIn (xs : List (Seg P)) : Bool :=
  (List.range xs.length).any fun l =>
    (List.range (xs.length + 1)).any fun r => ConstructiveUpgrade xs l r

def HasExpansionPairIn (xs : List (Seg P)) : Bool :=
  (List.range xs.length).any fun l =>
    (List.range (xs.length + 1)).any fun r => ExpansionPairWindow xs l r

/-- D 项算术界：区间长度严格小于 9 时，按定义构造（奇数三组）恒为假。 -/
theorem d_constructive_false_of_lt_nine (xs : List (Seg P)) {l r : Nat} (hlt : r - l < 9) :
    ConstructiveUpgrade xs l r = false := by
  unfold ConstructiveUpgrade
  apply Bool.and_eq_false_iff.mpr
  right
  apply List.any_eq_false.mpr
  intro t ht
  exact (k1_no_split_of_lt_nine hlt ⟨t, mem_validTriSplits.mp ht⟩).elim

private theorem foldl_zZone_contains_mem (acc : CoreHull P) (l : List (Seg P)) :
    let res := l.foldl (fun x s => ⟨x.core,
      ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
        le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
      le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩) acc
    res.hull.contains acc.hull ∧ ∀ s ∈ l, res.hull.contains s.range := by
  induction l generalizing acc with
  | nil => exact ⟨⟨le_refl _, le_refl _⟩, fun _ h => by simp at h⟩
  | cons a tl ih =>
    simp only [List.foldl_cons]
    let acc' : CoreHull P := ⟨acc.core,
      ⟨min acc.hull.lo a.range.lo, max acc.hull.hi a.range.hi,
        le_trans (min_le_left _ _) (le_trans acc.hull.ordered (le_max_left _ _))⟩,
      le_trans (min_le_left _ _) acc.inside.1, le_trans acc.inside.2 (le_max_left _ _)⟩
    obtain ⟨h1, h2⟩ := ih acc'
    refine ⟨⟨le_trans h1.1 (min_le_left _ _), le_trans (le_max_left _ _) h1.2⟩, ?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | htl
    · exact ⟨le_trans h1.1 (min_le_right _ _), le_trans (le_max_right _ _) h1.2⟩
    · exact h2 s htl

private theorem foldl_zZone_contained_in (acc : CoreHull P) (l : List (Seg P)) (bound : Bar P)
    (hacc : bound.contains acc.hull) (hall : ∀ s ∈ l, bound.contains s.range) :
    bound.contains (l.foldl (fun x s => ⟨x.core,
      ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
        le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
      le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩) acc).hull := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons a tl ih =>
    simp only [List.foldl_cons]
    have ha := hall a (List.mem_cons_self ..)
    apply ih
    · exact ⟨le_min hacc.1 ha.1, max_le hacc.2 ha.2⟩
    · intro s hs; exact hall s (List.mem_cons_of_mem _ hs)

private theorem zZone_hull_contains_zSeg {z : Center P} {s : Seg P} (hs : s ∈ z.zSegs) :
    z.zZone.hull.contains s.range :=
  (foldl_zZone_contains_mem ⟨z.core, z.core, le_refl _, le_refl _⟩ z.zSegs).2 s hs

private theorem zZone_hull_contained_in_of_cover {z : Center P} {bound : Bar P}
    (hall : ∀ s ∈ z.cover, bound.contains s.range) :
    bound.contains z.zZone.hull := by
  have ha := hall z.a (by simp [Center.cover])
  have hcore_in : bound.contains z.core := by
    have hb := hall z.b (by simp [Center.cover])
    have hc := hall z.c (by simp [Center.cover])
    exact ⟨le_trans ha.1 (le_trans (le_max_left _ _) (le_max_left _ _)),
           le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) ha.2⟩
  apply foldl_zZone_contained_in _ _ _ hcore_in
  intro s hs
  exact hall s (List.mem_filter.mp hs).1

/-- D 项充分条件定理 1（扩展 ⇒ 构造）：
    在 `Zigzag P` 上，若 `(a, b, c)` 是 `r - l` 的合法奇数三分，三组各自含中枢，且首组内的中枢 `z1`
    与尾组内的中枢 `z3` 直接满足 `expandsWith z1 z3 = true`，则 `[l, r)` 必满足 `ConstructiveUpgrade`。 -/
theorem d_sufficient_expansion_imp_constructive (z : Zigzag P) {l r a b c s1 e1 s3 e3 : Nat}
    {z1 z3 : Center P}
    (hr : r ≤ z.val.items.length)
    (hsplit : ValidTriSplit (r - l) (a, b, c))
    (hz1 : Center.window? z.val.items s1 e1 = some z1)
    (h1in : l ≤ s1 ∧ e1 ≤ l + a)
    (hmid : hasSeedIn z.val.items (l + a) (l + a + b) = true)
    (hz3 : Center.window? z.val.items s3 e3 = some z3)
    (h3in : l + a + b ≤ s3 ∧ e3 ≤ r)
    (hexp : expandsWith z1 z3 = true) :
    ConstructiveUpgrade z.val.items l r = true := by
  have hsum : a + b + c = r - l := hsplit.1
  have ha3 : 3 ≤ a := hsplit.2.1
  have hb3 : 3 ≤ b := hsplit.2.2.1
  have hc3 : 3 ≤ c := hsplit.2.2.2.1
  have hlr : l < r := by omega
  have hmem_sp : (a, b, c) ∈ validTriSplits (r - l) := mem_validTriSplits.mpr hsplit
  have hseed1 : hasSeedIn z.val.items l (l + a) = true := by
    obtain ⟨_, hs1_3, _⟩ := win_fields hz1
    have hcs1 : Center.CanSeedCenter z.val.items s1 = true := by
      have hw3 := window?_prefix (s1 + 3) (by rw [hz1]; rfl) (le_refl _) hs1_3
      obtain ⟨_, hlen3, hsd, _⟩ := (window?_some_iff_bounds z.val.items s1 (s1 + 3)).mp hw3
      unfold Center.CanSeedCenter
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega)]
      exact decide_eq_true hsd
    exact (hasSeedIn_eq_true_iff z.val.items l (l + a)).mpr ⟨s1, h1in.1, by omega, hcs1⟩
  have hseed3 : hasSeedIn z.val.items (l + a + b) r = true := by
    obtain ⟨_, hs3_3, _⟩ := win_fields hz3
    have hcs3 : Center.CanSeedCenter z.val.items s3 = true := by
      have hw3 := window?_prefix (s3 + 3) (by rw [hz3]; rfl) (le_refl _) hs3_3
      obtain ⟨_, hlen3, hsd, _⟩ := (window?_some_iff_bounds z.val.items s3 (s3 + 3)).mp hw3
      unfold Center.CanSeedCenter
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega)]
      exact decide_eq_true hsd
    exact (hasSeedIn_eq_true_iff z.val.items (l + a + b) r).mpr ⟨s3, h3in.1, by omega, hcs3⟩
  -- 证明三组凸包两两相交（相邻共端 + 首尾由 expandsWith）再用一维 Helly 引理得 triHullsOverlap
  obtain ⟨g1, hg1, hcov1⟩ := coarsen_some_and_contains z.val.items (i := l) (j := l + a) (by omega) (by omega)
  obtain ⟨g2, hg2, hcov2⟩ := coarsen_some_and_contains z.val.items (i := l + a) (j := l + a + b) (by omega) (by omega)
  obtain ⟨g3, hg3, hcov3⟩ := coarsen_some_and_contains z.val.items (i := l + a + b) (j := l + a + b + c) (by omega) (by omega)
  have h12 : overlaps g1.range g2.range := by
    have hadj := zigzag_adj_overlaps z (k := l + a - 1) (by omega)
    have hseg : z.val.items[l + a - 1 + 1]'(by omega) = z.val.items[l + a]'(by omega) := by
      congr 1; omega
    rw [hseg] at hadj
    exact overlaps_of_contains (hcov1 (l + a - 1) (by omega) (by omega))
      (hcov2 (l + a) (le_refl _) (by omega)) hadj
  have h23 : overlaps g2.range g3.range := by
    have hadj := zigzag_adj_overlaps z (k := l + a + b - 1) (by omega)
    have hseg : z.val.items[l + a + b - 1 + 1]'(by omega) = z.val.items[l + a + b]'(by omega) := by
      congr 1; omega
    rw [hseg] at hadj
    exact overlaps_of_contains (hcov2 (l + a + b - 1) (by omega) (by omega))
      (hcov3 (l + a + b) (le_refl _) (by omega)) hadj
  have h13 : overlaps g1.range g3.range := by
    have hov_z : overlaps z1.zZone.hull z3.zZone.hull :=
      (p1c_expandsWith_iff_case2 z1 z3).mp hexp |>.2
    have hsub1 : g1.range.contains z1.zZone.hull := by
      apply zZone_hull_contained_in_of_cover
      intro s hs
      rw [← (win_fields hz1).1] at hs
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hs
      rw [getElem_extract_eq]
      rw [length_extract_eq] at hidx
      exact hcov1 (s1 + idx) (by omega) (by omega)
    have hsub3 : g3.range.contains z3.zZone.hull := by
      apply zZone_hull_contained_in_of_cover
      intro s hs
      rw [← (win_fields hz3).1] at hs
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hs
      rw [getElem_extract_eq]
      rw [length_extract_eq] at hidx
      exact hcov3 (s3 + idx) (by omega) (by omega)
    exact overlaps_of_contains hsub1 hsub3 hov_z
  have htri : triHullsOverlap z.val.items l a b c = true := by
    unfold triHullsOverlap
    dsimp only
    rw [hg1, hg2, hg3]
    exact decide_eq_true (overlapsList_three_of_pairwise h12 h23 h13)
  unfold ConstructiveUpgrade
  simp only [hlr, hr, and_self, decide_true, Bool.true_and, List.any_eq_true]
  exact ⟨(a, b, c), hmem_sp, by simp [hseed1, hmid, hseed3, htri]⟩

private theorem zigzag_dir_parity (z : Zigzag P) {k d : Nat} (hk : k + d < z.val.items.length) :
    (z.val.items[k + d]'hk).dir = if d % 2 = 0 then (z.val.items[k]'(by omega)).dir
      else (z.val.items[k]'(by omega)).dir.flip := by
  induction d with
  | zero => simp
  | succ m ih =>
    have hprev := ih (by omega)
    have hne := zigzag_adj_dir_ne z (k := k + m) (by omega)
    have hseg : z.val.items[k + m + 1]'(by omega) = z.val.items[k + (m + 1)]'hk := by
      congr 1
    rw [hseg] at hne
    by_cases hev : m % 2 = 0
    · have hne' : (z.val.items[k]'(by omega)).dir ≠ (z.val.items[k + (m + 1)]'hk).dir := by
        simpa [hev, hprev] using hne
      have hodd : (m + 1) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceIte]
      cases h1 : (z.val.items[k]'(by omega)).dir <;> cases h2 : (z.val.items[k + (m + 1)]'hk).dir <;>
        simp_all [Dir.flip]
    · have hne' : (z.val.items[k]'(by omega)).dir.flip ≠ (z.val.items[k + (m + 1)]'hk).dir := by
        simpa [hev, hprev] using hne
      have hev' : (m + 1) % 2 = 0 := by omega
      simp only [hev', ↓reduceIte]
      cases h1 : (z.val.items[k]'(by omega)).dir <;> cases h2 : (z.val.items[k + (m + 1)]'hk).dir <;>
        simp_all [Dir.flip]

/-- D 项充分条件定理 2（紧接奇数长中枢的核分离 ⇒ 必然 `expandsWith`）：
    在任意 `Zigzag P` 上，若 `z1 = window? xs l (l + a)`（`a` 为奇数）与 `z2 = window? xs (l + a) (l + a + b)`
    紧接成核，则：
    1. `z1` 的末段与 `z2` 的首段均为各自的 Z 走势段且共端，故 `overlaps z1.zZone.hull z2.zZone.hull` 恒成立；
    2. 一旦两核不相交（`¬ overlaps z1.core z2.core`），必然直接推出 `expandsWith z1 z2 = true`。 -/
theorem d_sufficient_odd_adjacent_core_disjoint_imp_expands (z : Zigzag P) {l a b : Nat}
    {z1 z2 : Center P}
    (ha_odd : a % 2 = 1)
    (hz1 : Center.window? z.val.items l (l + a) = some z1)
    (hz2 : Center.window? z.val.items (l + a) (l + a + b) = some z2) :
    overlaps z1.zZone.hull z2.zZone.hull ∧
    (¬ overlaps z1.core z2.core → expandsWith z1 z2 = true) := by
  obtain ⟨e1, ha3, hlen1⟩ := win_fields hz1
  obtain ⟨e2, hb3, hlen2⟩ := win_fields hz2
  -- z1.a = xs[l], z1 末段 = xs[l + a - 1], z2.a = xs[l + a]
  have hza1 : z1.a = z.val.items[l]'(by omega) := by
    have h0 := congrArg (fun u => u[0]?) e1
    simp only [Center.cover, List.getElem?_cons_zero] at h0
    have hl : 0 < (z.val.items.extract l (l + a)).length := by rw [length_extract_eq]; omega
    rw [List.getElem?_eq_getElem hl, getElem_extract_eq] at h0
    have h0' : some (z.val.items[l]'(by omega)) = some z1.a := by
      simpa only [Nat.add_zero] using h0
    exact (Option.some.inj h0').symm
  have hza2 : z2.a = z.val.items[l + a]'(by omega) := by
    have h0 := congrArg (fun u => u[0]?) e2
    simp only [Center.cover, List.getElem?_cons_zero] at h0
    have hl : 0 < (z.val.items.extract (l + a) (l + a + b)).length := by rw [length_extract_eq]; omega
    rw [List.getElem?_eq_getElem hl, getElem_extract_eq] at h0
    have h0' : some (z.val.items[l + a]'(by omega)) = some z2.a := by
      simpa only [Nat.add_zero] using h0
    exact (Option.some.inj h0').symm
  have hlast_mem : z.val.items[l + a - 1]'(by omega) ∈ z1.cover := by
    rw [← e1]
    have hidx : a - 1 < (z.val.items.extract l (l + a)).length := by rw [length_extract_eq]; omega
    have hget : (z.val.items.extract l (l + a))[a - 1]'hidx = z.val.items[l + a - 1]'(by omega) := by
      rw [getElem_extract_eq]; congr 1; omega
    rw [← hget]; exact List.getElem_mem hidx
  have hlast_dir : (z.val.items[l + a - 1]'(by omega)).dir = z1.a.dir := by
    have hpar := zigzag_dir_parity z (k := l) (d := a - 1) (by omega)
    have hidx : l + (a - 1) = l + a - 1 := by omega
    have hev : (a - 1) % 2 = 0 := by omega
    simpa only [hidx, hev, ↓reduceIte, hza1] using hpar
  have hlast_zseg : z.val.items[l + a - 1]'(by omega) ∈ z1.zSegs := by
    unfold Center.zSegs
    exact List.mem_filter.mpr ⟨hlast_mem, decide_eq_true hlast_dir⟩
  have hfirst2_zseg : z.val.items[l + a]'(by omega) ∈ z2.zSegs := by
    unfold Center.zSegs
    rw [← hza2]
    exact List.mem_filter.mpr ⟨by simp [Center.cover], decide_eq_true rfl⟩
  have hadj : overlaps (z.val.items[l + a - 1]'(by omega)).range (z.val.items[l + a]'(by omega)).range := by
    have h := zigzag_adj_overlaps z (k := l + a - 1) (by omega)
    have hidx : l + a - 1 + 1 = l + a := by omega
    simpa only [hidx] using h
  have hov_hull : overlaps z1.zZone.hull z2.zZone.hull :=
    overlaps_of_contains (zZone_hull_contains_zSeg hlast_zseg) (zZone_hull_contains_zSeg hfirst2_zseg) hadj
  refine ⟨hov_hull, ?_⟩
  intro hnc
  have hzcore1 : z1.zZone.core = z1.core := by
    have hfold : ∀ (acc : CoreHull P) (l : List (Seg P)),
        (l.foldl (fun x s => ⟨x.core,
          ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
            le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
          le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩) acc).core = acc.core := by
      intro acc ls; induction ls generalizing acc with | nil => rfl | cons s tl ih => exact ih _
    exact hfold _ _
  have hzcore2 : z2.zZone.core = z2.core := by
    have hfold : ∀ (acc : CoreHull P) (l : List (Seg P)),
        (l.foldl (fun x s => ⟨x.core,
          ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
            le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
          le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩) acc).core = acc.core := by
      intro acc ls; induction ls generalizing acc with | nil => rfl | cons s tl ih => exact ih _
    exact hfold _ _
  exact (p1c_expandsWith_iff_case2 z1 z2).mpr ⟨by rwa [hzcore1, hzcore2], hov_hull⟩

/-- D 项最短反例 1（7 段，价位 `0..3`）：扩展成立（`Path2Window = true ∧ ExpansionPairWindow = true`），
    但按定义构造不成立（`HasConstructiveIn = false`，结构性缺段 `< 9`）。 -/
def dExpOnly7 : Zigzag Nat :=
  ⟨⟨segsOfPrices [0, 3, 2, 3, 0, 1, 0, 1], by decide⟩, by decide⟩

/-- D 项最短反例 2（9 段，价位 `0..3`）：扩展成立且块长 ≥ 9，但按定义构造仍不成立
    （首组凸包 `[0,1]` 与尾组凸包 `[2,3]` 严格分离）。 -/
def dPath2FailGe9 : Zigzag Nat :=
  ⟨⟨segsOfPrices [1, 0, 1, 0, 2, 0, 3, 2, 3, 2], by decide⟩, by decide⟩

/-- D 项双向最短分歧见证的内核核验（全部 `decide +kernel`）。 -/
theorem d_bidirectional_shortest_witnesses :
    -- 正向 1（7 段，绝对最短）：扩展成立，构造不成立
    (Path2Window dExpOnly7.val.items 0 7 = true ∧
     ExpansionPairWindow dExpOnly7.val.items 0 7 = true ∧
     ConstructiveUpgrade dExpOnly7.val.items 0 7 = false ∧
     HasConstructiveIn dExpOnly7.val.items = false) ∧
    -- 正向 2（9 段，块长 ≥ 9 凸包分离）：扩展成立，构造仍不成立
    (Path2Window dPath2FailGe9.val.items 0 9 = true ∧
     ExpansionPairWindow dPath2FailGe9.val.items 0 9 = true ∧
     ConstructiveUpgrade dPath2FailGe9.val.items 0 9 = false ∧
     HasConstructiveIn dPath2FailGe9.val.items = false) ∧
    -- 反向 1（9 段，九段同核型）：构造成立，无任何两枢扩展
    (ConstructiveUpgrade k6Pure9.val.items 0 9 = true ∧
     ExpansionPairWindow k6Pure9.val.items 0 9 = false ∧
     HasExpansionPairIn k6Pure9.val.items = false) ∧
    -- 反向 2（9 段，非九段同核且两途径皆不触发）：构造成立，无扩展且无九段同核
    (ConstructiveUpgrade k6General9.val.items 0 9 = true ∧
     ExpansionPairWindow k6General9.val.items 0 9 = false ∧
     HasExpansionPairIn k6General9.val.items = false ∧
     (Center.window? k6General9.val.items 0 9).isSome = false) := by
  decide +kernel

end PartD

end ChanExplore.LevelRelations
