module

public import ChanLab.Proved.Tower.MinConfirmDelay
import Chan.Proofs.CanonicalTowerExistence

/-!
# 第 1 层延迟无界的参数化阶梯反例构造（#2634 猜想 8）

默认九段规则 `R := carryNineRule CarryNineParams.default` 下，即便固定在第 1 层（`canonicalCuts`
的第 1 行），也不存在有限常数 `M`，使得只要底层坐标表示的第 1 层切点 `p` 满足 `p + M ≤ xs.length`
就不再被后续延长改写。

反例族（参数 `K ≥ 3`）：
1. 前 12 段由 4 个 3 段底层普通块 `U₀, U₁, U₂, U₃` 构成，在第 1 层形成 4 段普通中枢 `Z₁`（核 `[20, 50]`，
   波动区间 `[10, 60]`），且 `U₃` 向上冲至 `120`；
2. 随后接 `K` 个逐级抬高的 4 段底层普通块 `U₄, …, U_{3+K}`，第 `m` 块（`1 ≤ m ≤ K`）的粗化方向均为向下、
   包络为 `[100m + 10, 100m + 120]`；其中 `U₄` 严格高于 `Z₁` 核上沿从而在 `p = 12` 处截出第 1 层首块，
   而任意连续 3 个台阶块均两两不交（`U_m` 上沿 `100m + 120 < 100m + 210 = U_{m+2}` 下沿），
   因此第 1 层后枢无限期无法成核；
3. 前缀 `xs` 长 `13 + 4K`，其第 1 层切点表为 `[0, 12]`；
4. 在 `xs` 后再追加 3 个底层段（价格走向 `100(K+1)+20 → 30 → 40`）得到延长 `ys`（长 `16 + 4K`），
   仅改写最末一个底层块使其粗化包络下探至 `[30, 100K + 120]`；这一块在第 1 层与前两个台阶块三段重叠成核
   `N₁`，同时其波动区间下沿 `30 ≤ 60` 立即与 `Z₁` 波动区间相交，触发第 1 层途径二扩张，
   将切点 `12` 改写为 `15 + 4K`。

由于对任意预设的 `M : Nat` 都可取 `K = M + 3`，满足 `12 + M ≤ 13 + 4K` 却仍被改写，故第 1 层不存在
一致有限延迟上界。此结果强于主线 `three_pow_le_add_perLayer_of_minThree_tower`（后者仅否定跨层一致界）。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.CanonicalTower

@[expose] public section

/-- 构造自然数价格域上的共端段（以方向决定入口与出口价）。 -/
def l1MkSeg (d : Dir) (lo hi : Nat) (h : lo ≤ hi) : Seg Nat :=
  match d with
  | .up => Seg.ofBounds .up ⟨lo, hi, h⟩ ⟨0, 0, Nat.le_refl 0⟩ lo hi ⟨le_rfl, h⟩ ⟨h, le_rfl⟩
  | .down => Seg.ofBounds .down ⟨lo, hi, h⟩ ⟨0, 0, Nat.le_refl 0⟩ hi lo ⟨h, le_rfl⟩ ⟨le_rfl, h⟩

/-- 前 12 段（4 个 3 段普通底层块 `U₀..U₃`，组成第 1 层前枢 `Z₁`）。 -/
def l1PreSegs : List (Seg Nat) :=
  [ l1MkSeg .down 40 50 (by omega), l1MkSeg .up 40 50 (by omega), l1MkSeg .down 10 50 (by omega)
  , l1MkSeg .up 10 20 (by omega), l1MkSeg .down 10 20 (by omega), l1MkSeg .up 10 60 (by omega)
  , l1MkSeg .down 50 60 (by omega), l1MkSeg .up 50 60 (by omega), l1MkSeg .down 20 60 (by omega)
  , l1MkSeg .up 20 30 (by omega), l1MkSeg .down 20 30 (by omega), l1MkSeg .up 20 120 (by omega) ]

/-- 第 `m` 级上升 4 段底层普通块（`H = 100 * m`），起笔向下、粗化包络 `[H+10, H+120]`。 -/
def l1StepSegs (m : Nat) : List (Seg Nat) :=
  let H := 100 * m
  [ l1MkSeg .down (H + 10) (H + 20) (by omega)
  , l1MkSeg .up (H + 10) (H + 20) (by omega)
  , l1MkSeg .down (H + 10) (H + 20) (by omega)
  , l1MkSeg .up (H + 10) (H + 120) (by omega) ]

/-- 串联前 `K` 级上升 4 段底层块（`m = 1 .. K`），总长 `4 * K`。 -/
def l1StairSegs : Nat → List (Seg Nat)
  | 0 => []
  | k + 1 => l1StairSegs k ++ l1StepSegs (k + 1)

/-- 前缀 `xs` 的收尾单段（触发第 `K` 级块向上脱核）。 -/
def l1XsTail (K : Nat) : List (Seg Nat) :=
  [ l1MkSeg .down (100 * (K + 1) + 10) (100 * (K + 1) + 20) (by omega) ]

/-- 延长 `ys` 的收尾 4 段（把第 `K` 级块改写为下探至 `30` 的 7 段扩张块）。 -/
def l1YsTail (K : Nat) : List (Seg Nat) :=
  [ l1MkSeg .down (100 * (K + 1) + 10) (100 * (K + 1) + 20) (by omega)
  , l1MkSeg .up (100 * (K + 1) + 10) (100 * (K + 1) + 20) (by omega)
  , l1MkSeg .down 30 (100 * (K + 1) + 20) (by omega)
  , l1MkSeg .up 30 40 (by omega) ]

/-- 参数化反例前缀段列（长 `13 + 4 * K`）。 -/
def l1XsSegs (K : Nat) : List (Seg Nat) :=
  l1PreSegs ++ l1StairSegs K ++ l1XsTail K

/-- 参数化反例延长段列（长 `16 + 4 * K`）。 -/
def l1YsSegs (K : Nat) : List (Seg Nat) :=
  l1PreSegs ++ l1StairSegs K ++ l1YsTail K

end

public section

private abbrev R0 : BlockRule.{0} := carryNineRule CarryNineParams.default

@[simp] private theorem l1MkSeg_dir (d : Dir) (lo hi : Nat) (h : lo ≤ hi) :
    (l1MkSeg d lo hi h).dir = d := by
  cases d <;> rfl

@[simp] private theorem l1MkSeg_range (d : Dir) (lo hi : Nat) (h : lo ≤ hi) :
    (l1MkSeg d lo hi h).range = ⟨lo, hi, h⟩ := by
  cases d <;> rfl

@[simp] private theorem l1MkSeg_zigStart_up (lo hi : Nat) (h : lo ≤ hi) :
    (l1MkSeg .up lo hi h).zigStart = lo := rfl

@[simp] private theorem l1MkSeg_zigEnd_up (lo hi : Nat) (h : lo ≤ hi) :
    (l1MkSeg .up lo hi h).zigEnd = hi := rfl

@[simp] private theorem l1MkSeg_zigStart_down (lo hi : Nat) (h : lo ≤ hi) :
    (l1MkSeg .down lo hi h).zigStart = hi := rfl

@[simp] private theorem l1MkSeg_zigEnd_down (lo hi : Nat) (h : lo ≤ hi) :
    (l1MkSeg .down lo hi h).zigEnd = lo := rfl

private theorem l1MkSeg_congr {d : Dir} {lo1 hi1 lo2 hi2 : Nat} {h1 : lo1 ≤ hi1} {h2 : lo2 ≤ hi2}
    (hlo : lo1 = lo2) (hhi : hi1 = hi2) :
    l1MkSeg d lo1 hi1 h1 = l1MkSeg d lo2 hi2 h2 := by
  subst hlo; subst hhi; rfl

private theorem bar_eq_iff {a b : Bar Nat} : a = b ↔ a.lo = b.lo ∧ a.hi = b.hi := by
  cases a; cases b; simp

private theorem zZone_core_eq (z : Center Nat) : z.zZone.core = z.core := by
  have hfold : ∀ (l : List (Seg Nat)) (acc : CoreHull Nat),
      (l.foldl (fun x s => ⟨x.core,
        ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
          le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
        le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩) acc).core =
      acc.core := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons _ t ih => intro acc; exact ih _
  exact hfold z.zSegs ⟨z.core, z.core, le_refl _, le_refl _⟩

private theorem firstSeedFrom_ge_and_isSome {xs : List (Seg Nat)} {start n : Nat}
    (h : firstSeedFrom xs start = some n) :
    start ≤ n ∧ (Center.window? xs n (n + 3)).isSome = true := by
  unfold firstSeedFrom at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [List.mem_map, List.mem_range] at hm
  obtain ⟨d, _, rfl⟩ := hm
  exact ⟨by omega, hp⟩

private theorem extract_length_eq {α : Type _} (xs : List α) (i j : Nat) :
    (xs.extract i j).length = min j xs.length - i := by
  simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]
  omega

private theorem window?_start_and_bounds {xs : List (Seg Nat)} {i j : Nat} {z : Center Nat}
    (h : Center.window? xs i j = some z) :
    z.start = i ∧ i + 3 ≤ j ∧ j ≤ xs.length := by
  unfold Center.window? at h
  by_cases hgt : j > xs.length
  · simp [hgt] at h
  · simp only [hgt, ↓reduceIte] at h
    cases hext : xs.extract i j with
    | nil => rw [hext] at h; cases h
    | cons a l1 =>
      cases l1 with
      | nil => rw [hext] at h; cases h
      | cons b l2 =>
        cases l2 with
        | nil => rw [hext] at h; cases h
        | cons c tail =>
          rw [hext] at h
          have hlen : (xs.extract i j).length = tail.length + 3 := by rw [hext]; simp
          rw [extract_length_eq] at hlen
          by_cases hk : (seedBounds a b c).1 ≤ (seedBounds a b c).2
          · simp only [hk, ↓reduceDIte] at h
            by_cases he : ∀ s ∈ tail, overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hk⟩ s.range
            · rw [dite_eq_left_of_eq_true (eq_true he)] at h
              cases h
              exact ⟨rfl, by omega, by omega⟩
            · rw [dite_eq_right_of_eq_false (eq_false he)] at h
              cases h
          · simp only [hk, ↓reduceDIte] at h
            cases h

private theorem departureIndex?_ge_start_add_three {z : Center Nat} {d : Dir}
    {xs : List (Seg Nat)} {k : Nat} (h : z.departureIndex? d xs = some k) :
    z.start + 3 ≤ k := by
  have hth : z.thirdAt d xs k = true := List.find?_some h
  simp only [Center.thirdAt, Bool.and_eq_true, decide_eq_true_eq] at hth
  exact hth.1

private theorem extRun_le_sub_len (xs : List (Seg Nat)) (s : Nat) :
    extRun xs s ≤ xs.length - s := by
  unfold extRun
  cases hdrop : xs.drop s with
  | nil => simp
  | cons a l1 =>
    cases l1 with
    | nil => simp
    | cons b l2 =>
      cases l2 with
      | nil => simp
      | cons c tail =>
        have hlen : (xs.drop s).length = tail.length + 3 := by rw [hdrop]; simp
        rw [List.length_drop] at hlen
        dsimp only
        split
        · apply Nat.le_trans _ (by omega : 3 + tail.length ≤ xs.length - s)
          exact Nat.add_le_add_left (List.takeWhile_prefix _).length_le 3
        · omega

private theorem carryClass_default_of_seed {xs : List (Seg Nat)} {past : List Nat} {i seed j : Nat}
    (hseed : firstSeedFrom xs i = some seed) :
    carryClass CarryNineParams.default xs past i j =
      if j > xs.length || j < seed + 3 then none
      else if seed + 9 ≤ j && (Center.window? xs seed (seed + 9)).isSome then
        if j != seed + 9 then none
        else if nineEnd? CarryNineParams.default xs seed == some j then some 1
        else some 0
      else if earlyTimingPullback xs seed j && blockExtWithin 9 (xs.extract i j) then some 1
      else if seed + 9 ≤ j then none
      else match Center.window? xs seed j, xs[j]? with
        | some z, some leave => if decide (¬ z.extendsWith leave) then some 0 else none
        | _, _ => none := by
  have hcs : carrySeed? CarryNineParams.default xs (carryStart CarryNineParams.default i) = some seed := by
    simpa [carryStart, carrySeed?, CarryNineParams.default] using hseed
  unfold carryClass
  rw [hcs, Option.bind_eq_bind, Option.bind_some]
  simp only [CarryNineParams.default, CarryNineParams.carryBound]
  simp only [show (TimingPolicy.coreBroken == TimingPolicy.seeded) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : (decide (j > xs.length) || decide (j < seed + 3)) = true
  · simp only [h1, ↓reduceIte]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (decide (seed + 9 ≤ j) && (Center.window? xs seed (seed + 9)).isSome) = true
    · simp only [h2, ↓reduceIte]
      by_cases h2a : (j != seed + 9) = true <;> simp [h2a]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (earlyTimingPullback xs seed j && blockExtWithin 9 (xs.extract i j)) = true
      · simp only [h3, ↓reduceIte]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : seed + 9 ≤ j
        · simp only [h4, ↓reduceIte]
        · simp only [h4, ↓reduceIte]
          cases Center.window? xs seed j <;> cases xs[j]? <;> simp

private theorem earlyTimingPullback_elim {xs : List (Seg Nat)} {seed j : Nat}
    (h : earlyTimingPullback xs seed j = true) :
    ∃ extra z k n next,
      Center.window? (xs.take j) seed (seed + 3 + extra) = some z ∧
      (z.departureIndex? .up (xs.take j) = some k ∨
        z.departureIndex? .down (xs.take j) = some k) ∧
      firstSeedFrom (xs.take j) (k + 1) = some n ∧
      Center.window? (xs.take j) n j = some next ∧
      seed + 3 ≤ k ∧ k + 1 ≤ n ∧ n + 3 ≤ j ∧ j ≤ xs.length := by
  unfold earlyTimingPullback at h
  simp only [List.any_eq_true, List.mem_range] at h
  obtain ⟨extra, _, hmatch⟩ := h
  cases hw : Center.window? (xs.take j) seed (seed + 3 + extra) with
  | none => rw [hw] at hmatch; simp at hmatch
  | some z =>
    rw [hw] at hmatch
    dsimp only at hmatch
    generalize hdep : (z.departureIndex? .up (xs.take j) <|> z.departureIndex? .down (xs.take j)) = od at hmatch
    cases od with
    | none => simp at hmatch
    | some k =>
      simp only [Option.bind_some] at hmatch
      cases hfs : firstSeedFrom (xs.take j) (k + 1) with
      | none => rw [hfs] at hmatch; simp at hmatch
      | some n =>
        rw [hfs] at hmatch
        simp only [Option.any_some, Option.any_eq_true] at hmatch
        obtain ⟨next, hnext, _⟩ := hmatch
        have hst : z.start = seed := (window?_start_and_bounds hw).1
        have hdep_or : z.departureIndex? .up (xs.take j) = some k ∨
            z.departureIndex? .down (xs.take j) = some k := by
          cases hup : z.departureIndex? .up (xs.take j) with
          | some ku =>
            rw [hup] at hdep
            have hku : ku = k := Option.some.inj (by simpa [Option.orElse] using hdep)
            exact Or.inl (congrArg some hku)
          | none =>
            rw [hup] at hdep
            exact Or.inr (by simpa [Option.orElse] using hdep)
        have hk3 : seed + 3 ≤ k := by
          rcases hdep_or with hup | hdn
          · have := departureIndex?_ge_start_add_three hup; omega
          · have := departureIndex?_ge_start_add_three hdn; omega
        have hkn : k + 1 ≤ n := (firstSeedFrom_ge_and_isSome hfs).1
        have hnj := (window?_start_and_bounds hnext).2
        have hlenj : j ≤ xs.length := by
          have : (xs.take j).length = min j xs.length := List.length_take
          omega
        exact ⟨extra, z, k, n, next, hw, hdep_or, hfs, hnext, hk3, hkn, hnj.1, hlenj⟩

private theorem l1StairSegs_length (K : Nat) : (l1StairSegs K).length = 4 * K := by
  induction K with
  | zero => rfl
  | succ k ih =>
    simp only [l1StairSegs, List.length_append, l1StepSegs, List.length_cons, List.length_nil]
    omega

private theorem l1XsSegs_length (K : Nat) : (l1XsSegs K).length = 13 + 4 * K := by
  simp only [l1XsSegs, List.length_append, l1PreSegs, l1XsTail, l1StairSegs_length,
    List.length_cons, List.length_nil]
  omega

private theorem l1YsSegs_length (K : Nat) : (l1YsSegs K).length = 16 + 4 * K := by
  simp only [l1YsSegs, List.length_append, l1PreSegs, l1YsTail, l1StairSegs_length,
    List.length_cons, List.length_nil]
  omega

private theorem l1XsSegs_prefix_l1YsSegs (K : Nat) : l1XsSegs K <+: l1YsSegs K := by
  refine ⟨[ l1MkSeg .up (100 * (K + 1) + 10) (100 * (K + 1) + 20) (by omega)
          , l1MkSeg .down 30 (100 * (K + 1) + 20) (by omega)
          , l1MkSeg .up 30 40 (by omega) ], ?_⟩
  simp [l1XsSegs, l1YsSegs, l1XsTail, l1YsTail, List.append_assoc]

/-! ### 通用小引理（`winners`、`extract`、`mapM`） -/

private theorem mem_ends_iff (k : Nat) (xs : List (Seg Nat)) (past : List Nat) (i j sc : Nat) :
    (j, sc) ∈ R0.ends k xs past i ↔
      i < j ∧ j ≤ xs.length ∧ carryScore CarryNineParams.default xs past i j = some sc := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := mem_ends R0 k xs h
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    unfold BlockRule.ends
    rw [List.mem_filterMap]
    refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
    simp [h1, R0, carryNineRule, h3]

private theorem winners_eq_singleton_of_unique (k : Nat) (xs : List (Seg Nat)) (past : List Nat)
    (i j0 sc0 : Nat) (hhi : i < j0) (hle : j0 ≤ xs.length)
    (hsc0 : carryScore CarryNineParams.default xs past i j0 = some sc0)
    (hother : ∀ j, j ≠ j0 → carryScore CarryNineParams.default xs past i j = none) :
    winners R0 k xs past i = [j0] := by
  have hm0 : (j0, sc0) ∈ R0.ends k xs past i :=
    (mem_ends_iff k xs past i j0 sc0).mpr ⟨hhi, hle, hsc0⟩
  have hne : R0.ends k xs past i ≠ [] := by intro h; rw [h] at hm0; simp at hm0
  have hl1 : (winners R0 k xs past i).length = 1 := by
    simpa [winners] using carry_det k xs past i hne
  obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp hl1
  obtain ⟨scw, hmw⟩ := winner_mem R0 k xs hw
  have ⟨_, _, hscw⟩ := (mem_ends_iff k xs past i w scw).mp hmw
  by_cases hweq : w = j0
  · subst hweq; exact hw
  · rw [hother w hweq] at hscw; cases hscw

private theorem winners_eq_singleton_of_score_two (k : Nat) (xs : List (Seg Nat)) (past : List Nat)
    (i j0 : Nat) (hhi : i < j0) (hle : j0 ≤ xs.length)
    (hsc0 : carryScore CarryNineParams.default xs past i j0 = some 2)
    (hother : ∀ j sc, j ≠ j0 → carryScore CarryNineParams.default xs past i j = some sc → sc < 2) :
    winners R0 k xs past i = [j0] := by
  have hm0 : (j0, 2) ∈ R0.ends k xs past i :=
    (mem_ends_iff k xs past i j0 2).mpr ⟨hhi, hle, hsc0⟩
  have hne : R0.ends k xs past i ≠ [] := by intro h; rw [h] at hm0; simp at hm0
  have hl1 : (winners R0 k xs past i).length = 1 := by
    simpa [winners] using carry_det k xs past i hne
  obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp hl1
  have hpref0 : R0.preferred k xs past i j0 = true := by
    unfold BlockRule.preferred
    have hrank : R0.rank k xs past i j0 = some 2 := hsc0
    rw [hrank]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨hhi, hle⟩, ?_⟩
    intro q hq
    have ⟨_, _, hqsc⟩ := (mem_ends_iff k xs past i q.1 q.2).mp hq
    by_cases hqeq : q.1 = j0
    · rw [hqeq, hsc0] at hqsc
      have := Option.some.inj hqsc
      omega
    · have hlt := hother q.1 q.2 hqeq hqsc; omega
  have hmemw : j0 ∈ winners R0 k xs past i := by
    unfold winners
    rw [List.mem_map]
    exact ⟨(j0, 2), List.mem_filter.mpr ⟨hm0, hpref0⟩, rfl⟩
  rw [hw] at hmemw ⊢
  simp only [List.mem_singleton] at hmemw
  subst hmemw; rfl

private theorem extract_eq_of_prefix_le {α : Type _} {xs ys : List α} (hpre : xs <+: ys)
    {i j : Nat} (hj : j ≤ xs.length) :
    xs.extract i j = ys.extract i j := by
  obtain ⟨rest, rfl⟩ := hpre
  simp only [List.extract_eq_take_drop]
  by_cases hi : i ≤ xs.length
  · rw [List.drop_append_of_le_length hi, List.take_append_of_le_length (by simp; omega)]
  · have hsub : j - i = 0 := by omega
    rw [hsub, List.take_zero, List.take_zero]

private theorem extract_append_right_eq {α : Type _} (xs ys : List α) (i j : Nat)
    (hi : xs.length ≤ i) :
    (xs ++ ys).extract i j = ys.extract (i - xs.length) (j - xs.length) := by
  simp only [List.extract_eq_take_drop]
  rw [List.drop_append, List.drop_eq_nil_of_le hi, List.nil_append]
  congr 1
  omega

private theorem mapM_getElem?_some {α β : Type _} {f : α → Option β} {l : List α} {bs : List β}
    (hm : l.mapM f = some bs) :
    ∀ idx (hidx : idx < l.length), f l[idx] = bs[idx]? := by
  induction l generalizing bs with
  | nil => intro idx h; simp at h
  | cons a t ih =>
    intro idx hidx
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind] at hm
    cases hfa : f a with
    | none => simp [hfa] at hm
    | some b =>
      rw [hfa] at hm
      cases hmt : t.mapM f with
      | none => simp [hmt] at hm
      | some bt =>
        rw [hmt] at hm
        simp only [Option.bind_some, Option.some.injEq] at hm
        subst hm
        cases idx with
        | zero => simpa using hfa
        | succ idx' => exact ih hmt idx' (by simpa using hidx)

private theorem getElem?_five_cons {α : Type _} (a0 a1 a2 a3 a4 : α) (t : List α) (r : Nat) :
    (a0 :: a1 :: a2 :: a3 :: a4 :: t)[5 + r]? = t[r]? := by
  rw [show 5 + r = r + 1 + 1 + 1 + 1 + 1 from by omega]
  simp

/-! ### 一、共端交替良构性（`Zigzag Nat`） -/

private theorem isChain_append_of_last {α : Type _} {R : α → α → Prop}
    {xs ys : List α} (hx : xs.IsChain R) (hy : ys.IsChain R)
    (hlink : ∀ a b, xs.getLast? = some a → ys.head? = some b → R a b) :
    (xs ++ ys).IsChain R := by
  rw [List.isChain_iff_getElem] at hx hy ⊢
  intro i hi
  by_cases h1 : i + 1 < xs.length
  · simpa [List.getElem_append_left (by omega : i < xs.length),
      List.getElem_append_left h1] using hx i h1
  · by_cases h2 : i < xs.length
    · have hi_eq : i = xs.length - 1 := by omega
      have hyl : 0 < ys.length := by simp only [List.length_append] at hi; omega
      have hlast : xs.getLast? = some xs[i] := by
        rw [List.getLast?_eq_getElem?]
        simp [hi_eq, List.getElem?_eq_getElem (by omega : xs.length - 1 < xs.length)]
      have hhead : ys.head? = some ys[0] := by
        rw [List.head?_eq_getElem?]
        simp [List.getElem?_eq_getElem hyl]
      have h0 : i + 1 - xs.length = 0 := by omega
      simpa [List.getElem_append_left h2, List.getElem_append_right (by omega : xs.length ≤ i + 1),
        h0] using hlink xs[i] ys[0] hlast hhead
    · have hsub : i - xs.length + 1 < ys.length := by
        simp only [List.length_append] at hi; omega
      have hidx : i + 1 - xs.length = i - xs.length + 1 := by omega
      simpa [List.getElem_append_right (by omega : xs.length ≤ i),
        List.getElem_append_right (by omega : xs.length ≤ i + 1), hidx] using
        hy (i - xs.length) hsub

private theorem zigzag_prop_iff_isChain (xs : List (Seg Nat)) :
    (∀ p ∈ xs.zip xs.tail, p.1.zigEnd = p.2.zigStart) ↔
      xs.IsChain (fun a b => a.zigEnd = b.zigStart) := by
  rw [List.isChain_iff_getElem]
  constructor
  · intro h i hi
    have hmem : (xs[i], xs[i + 1]) ∈ xs.zip xs.tail := by
      rw [List.mem_iff_getElem]
      refine ⟨i, ?_, ?_⟩
      · simp [List.length_zip, List.length_tail]; omega
      · simp [List.getElem_zip, List.getElem_tail]
    exact h _ hmem
  · intro h p hp
    rw [List.mem_iff_getElem] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    have hi' : i + 1 < xs.length := by
      simp only [List.length_zip, List.length_tail] at hi; omega
    simpa [List.getElem_zip, List.getElem_tail] using h i hi'

private theorem l1Pre_stair_valid (K : Nat) :
    (l1PreSegs ++ l1StairSegs K).IsChain (fun a b => a.dir ≠ b.dir) ∧
    (l1PreSegs ++ l1StairSegs K).IsChain (fun a b => a.zigEnd = b.zigStart) ∧
    (l1PreSegs ++ l1StairSegs K).getLast? =
      some (l1MkSeg .up (if K = 0 then 20 else 100 * K + 10) (100 * K + 120) (by split <;> omega)) := by
  induction K with
  | zero =>
    refine ⟨by decide, by decide, by simp [l1PreSegs, l1StairSegs]⟩
  | succ k ih =>
    obtain ⟨hdir, hzig, hlast⟩ := ih
    have hstep_dir : (l1StepSegs (k + 1)).IsChain (fun a b => a.dir ≠ b.dir) := by
      simp [l1StepSegs, List.isChain_cons_cons]
    have hstep_zig : (l1StepSegs (k + 1)).IsChain (fun a b => a.zigEnd = b.zigStart) := by
      simp [l1StepSegs, List.isChain_cons_cons]
    have hEq : l1PreSegs ++ l1StairSegs (k + 1) = (l1PreSegs ++ l1StairSegs k) ++ l1StepSegs (k + 1) := by
      simp [l1StairSegs, List.append_assoc]
    rw [hEq]
    refine ⟨isChain_append_of_last hdir hstep_dir ?_, isChain_append_of_last hzig hstep_zig ?_, ?_⟩
    · intro a b ha hb
      rw [hlast] at ha; simp only [Option.some.injEq] at ha; subst ha
      simp only [l1StepSegs, List.head?_cons, Option.some.injEq] at hb; subst hb
      simp
    · intro a b ha hb
      rw [hlast] at ha; simp only [Option.some.injEq] at ha; subst ha
      simp only [l1StepSegs, List.head?_cons, Option.some.injEq] at hb; subst hb
      simp; omega
    · rw [List.getLast?_append_of_ne_nil _ (by simp [l1StepSegs])]
      simp [l1StepSegs]

/-- 参数化前缀 `xs` 的 `Zigzag Nat` 包装。 -/
def l1XsZigzag (K : Nat) : Zigzag Nat :=
  ⟨⟨l1XsSegs K, by
      obtain ⟨hdir, _, hlast⟩ := l1Pre_stair_valid K
      refine isChain_append_of_last hdir (by simp [l1XsTail]) ?_
      intro a b ha hb
      rw [hlast] at ha; simp only [Option.some.injEq] at ha; subst ha
      simp only [l1XsTail, List.head?_cons, Option.some.injEq] at hb; subst hb
      simp⟩,
   (zigzag_prop_iff_isChain (l1XsSegs K)).mpr (by
      obtain ⟨_, hzig, hlast⟩ := l1Pre_stair_valid K
      refine isChain_append_of_last hzig (by simp [l1XsTail]) ?_
      intro a b ha hb
      rw [hlast] at ha; simp only [Option.some.injEq] at ha; subst ha
      simp only [l1XsTail, List.head?_cons, Option.some.injEq] at hb; subst hb
      simp; omega)⟩

/-- 参数化延长 `ys` 的 `Zigzag Nat` 包装。 -/
def l1YsZigzag (K : Nat) : Zigzag Nat :=
  ⟨⟨l1YsSegs K, by
      obtain ⟨hdir, _, hlast⟩ := l1Pre_stair_valid K
      refine isChain_append_of_last hdir (by simp [l1YsTail, List.isChain_cons_cons]) ?_
      intro a b ha hb
      rw [hlast] at ha; simp only [Option.some.injEq] at ha; subst ha
      simp only [l1YsTail, List.head?_cons, Option.some.injEq] at hb; subst hb
      simp⟩,
   (zigzag_prop_iff_isChain (l1YsSegs K)).mpr (by
      obtain ⟨_, hzig, hlast⟩ := l1Pre_stair_valid K
      refine isChain_append_of_last hzig (by simp [l1YsTail, List.isChain_cons_cons]) ?_
      intro a b ha hb
      rw [hlast] at ha; simp only [Option.some.injEq] at ha; subst ha
      simp only [l1YsTail, List.head?_cons, Option.some.injEq] at hb; subst hb
      simp; omega)⟩

/-! ### 二、段列下标读取与切片工具 -/

private theorem l1StairSegs_prefix (m K : Nat) (h : m ≤ K) :
    l1StairSegs m <+: l1StairSegs K := by
  induction K with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; exact List.prefix_refl _
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk; exact List.prefix_refl _
    · exact (ih (by omega)).trans ⟨l1StepSegs (k + 1), rfl⟩

private theorem l1StairSegs_extract_step (K m : Nat) (hm : m < K) :
    (l1StairSegs K).extract (4 * m) (4 * m + 4) = l1StepSegs (m + 1) := by
  have hpre : l1StairSegs (m + 1) <+: l1StairSegs K := l1StairSegs_prefix (m + 1) K (by omega)
  have hlen : 4 * m + 4 ≤ (l1StairSegs (m + 1)).length := by
    rw [l1StairSegs_length]; omega
  rw [← extract_eq_of_prefix_le hpre hlen]
  have hlenm : (l1StairSegs m).length = 4 * m := l1StairSegs_length m
  have hstep_len : (l1StepSegs (m + 1)).length = 4 := rfl
  simp only [l1StairSegs]
  rw [extract_append_right_eq (l1StairSegs m) (l1StepSegs (m + 1)) (4 * m) (4 * m + 4) (by omega),
    hlenm, Nat.sub_self, Nat.add_sub_cancel_left]
  simp [List.extract_eq_take_drop, hstep_len]

private theorem extract_xsSegs_step (K m : Nat) (hm : m < K) :
    (l1XsSegs K).extract (12 + 4 * m) (16 + 4 * m) = l1StepSegs (m + 1) := by
  have hpre : l1PreSegs ++ l1StairSegs K <+: l1XsSegs K := ⟨l1XsTail K, rfl⟩
  have hlen : 16 + 4 * m ≤ (l1PreSegs ++ l1StairSegs K).length := by
    simp only [List.length_append, l1PreSegs, l1StairSegs_length, List.length_cons, List.length_nil]
    omega
  rw [← extract_eq_of_prefix_le hpre hlen]
  have h12 : l1PreSegs.length = 12 := rfl
  rw [extract_append_right_eq l1PreSegs (l1StairSegs K) (12 + 4 * m) (16 + 4 * m) (by omega), h12]
  simpa [Nat.add_sub_cancel_left, (by omega : 16 + 4 * m - 12 = 4 * m + 4)] using
    l1StairSegs_extract_step K m hm

private theorem extract_ysSegs_step (K m : Nat) (hm : m < K) :
    (l1YsSegs K).extract (12 + 4 * m) (16 + 4 * m) = l1StepSegs (m + 1) := by
  have hlen : 16 + 4 * m ≤ (l1XsSegs K).length := by rw [l1XsSegs_length]; omega
  rw [← extract_eq_of_prefix_le (l1XsSegs_prefix_l1YsSegs K) hlen]
  exact extract_xsSegs_step K m hm

private theorem getElem?_of_extract {α : Type _} {xs sub : List α} {i j r : Nat}
    (hext : xs.extract i j = sub) (hr : r < sub.length) :
    xs[i + r]? = some sub[r] := by
  have hlen : sub.length = min j xs.length - i := by rw [← hext, extract_length_eq]
  have h1 : (xs.extract i j)[r]? = some sub[r] := by rw [hext]; simp [List.getElem?_eq_getElem hr]
  rw [List.extract_eq_take_drop, List.getElem?_take_of_lt (by omega), List.getElem?_drop] at h1
  exact h1

private theorem xsSegs_getElem?_step (K m : Nat) (hm : m < K) :
    (l1XsSegs K)[12 + 4 * m]? = some (l1MkSeg .down (100 * (m + 1) + 10) (100 * (m + 1) + 20) (by omega)) ∧
    (l1XsSegs K)[13 + 4 * m]? = some (l1MkSeg .up (100 * (m + 1) + 10) (100 * (m + 1) + 20) (by omega)) ∧
    (l1XsSegs K)[14 + 4 * m]? = some (l1MkSeg .down (100 * (m + 1) + 10) (100 * (m + 1) + 20) (by omega)) ∧
    (l1XsSegs K)[15 + 4 * m]? = some (l1MkSeg .up (100 * (m + 1) + 10) (100 * (m + 1) + 120) (by omega)) := by
  have h := extract_xsSegs_step K m hm
  have h0 := getElem?_of_extract h (r := 0) (by simp [l1StepSegs])
  have h1 := getElem?_of_extract h (r := 1) (by simp [l1StepSegs])
  have h2 := getElem?_of_extract h (r := 2) (by simp [l1StepSegs])
  have h3 := getElem?_of_extract h (r := 3) (by simp [l1StepSegs])
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [l1StepSegs] using h0
  · simpa [l1StepSegs, show 12 + 4 * m + 1 = 13 + 4 * m from by omega] using h1
  · simpa [l1StepSegs, show 12 + 4 * m + 2 = 14 + 4 * m from by omega] using h2
  · simpa [l1StepSegs, show 12 + 4 * m + 3 = 15 + 4 * m from by omega] using h3

private theorem ysSegs_getElem?_step (K m : Nat) (hm : m < K) :
    (l1YsSegs K)[12 + 4 * m]? = some (l1MkSeg .down (100 * (m + 1) + 10) (100 * (m + 1) + 20) (by omega)) ∧
    (l1YsSegs K)[13 + 4 * m]? = some (l1MkSeg .up (100 * (m + 1) + 10) (100 * (m + 1) + 20) (by omega)) ∧
    (l1YsSegs K)[14 + 4 * m]? = some (l1MkSeg .down (100 * (m + 1) + 10) (100 * (m + 1) + 20) (by omega)) ∧
    (l1YsSegs K)[15 + 4 * m]? = some (l1MkSeg .up (100 * (m + 1) + 10) (100 * (m + 1) + 120) (by omega)) := by
  have h := extract_ysSegs_step K m hm
  have h0 := getElem?_of_extract h (r := 0) (by simp [l1StepSegs])
  have h1 := getElem?_of_extract h (r := 1) (by simp [l1StepSegs])
  have h2 := getElem?_of_extract h (r := 2) (by simp [l1StepSegs])
  have h3 := getElem?_of_extract h (r := 3) (by simp [l1StepSegs])
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [l1StepSegs] using h0
  · simpa [l1StepSegs, show 12 + 4 * m + 1 = 13 + 4 * m from by omega] using h1
  · simpa [l1StepSegs, show 12 + 4 * m + 2 = 14 + 4 * m from by omega] using h2
  · simpa [l1StepSegs, show 12 + 4 * m + 3 = 15 + 4 * m from by omega] using h3

private theorem xsSegs_getElem?_tail (K : Nat) :
    (l1XsSegs K)[12 + 4 * K]? = some (l1MkSeg .down (100 * (K + 1) + 10) (100 * (K + 1) + 20) (by omega)) := by
  have hlen : (l1PreSegs ++ l1StairSegs K).length = 12 + 4 * K := by
    simp only [List.length_append, l1PreSegs, l1StairSegs_length, List.length_cons, List.length_nil]
  rw [l1XsSegs, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  rfl

private theorem ysSegs_getElem?_tail (K : Nat) :
    (l1YsSegs K)[12 + 4 * K]? = some (l1MkSeg .down (100 * (K + 1) + 10) (100 * (K + 1) + 20) (by omega)) ∧
    (l1YsSegs K)[13 + 4 * K]? = some (l1MkSeg .up (100 * (K + 1) + 10) (100 * (K + 1) + 20) (by omega)) ∧
    (l1YsSegs K)[14 + 4 * K]? = some (l1MkSeg .down 30 (100 * (K + 1) + 20) (by omega)) ∧
    (l1YsSegs K)[15 + 4 * K]? = some (l1MkSeg .up 30 40 (by omega)) := by
  have hlen : (l1PreSegs ++ l1StairSegs K).length = 12 + 4 * K := by
    simp only [List.length_append, l1PreSegs, l1StairSegs_length, List.length_cons, List.length_nil]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [l1YsSegs, List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl
  · rw [l1YsSegs, List.getElem?_append_right (by omega), hlen,
      (by omega : 13 + 4 * K - (12 + 4 * K) = 1)]; rfl
  · rw [l1YsSegs, List.getElem?_append_right (by omega), hlen,
      (by omega : 14 + 4 * K - (12 + 4 * K) = 2)]; rfl
  · rw [l1YsSegs, List.getElem?_append_right (by omega), hlen,
      (by omega : 15 + 4 * K - (12 + 4 * K) = 3)]; rfl

private theorem extract_of_getElem?_three {α : Type _} {xs : List α} {i : Nat} {a b c : α}
    (h0 : xs[i]? = some a) (h1 : xs[i + 1]? = some b) (h2 : xs[i + 2]? = some c) :
    xs.extract i (i + 3) = [a, b, c] := by
  have hl2 : i + 2 < xs.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at h2; cases h2
  apply List.ext_getElem
  · rw [extract_length_eq]; simp; omega
  · intro r hr1 hr2
    have hr3 : r < 3 := by simpa using hr2
    have hget : (xs.extract i (i + 3))[r]? = xs[i + r]? := by
      rw [List.extract_eq_take_drop, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    have hval : some (xs.extract i (i + 3))[r] = some ([a, b, c][r]) := by
      rw [← List.getElem?_eq_getElem hr1, hget]
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
      · simpa using h0
      · simpa using h1
      · simpa using h2
    exact Option.some.inj hval

private theorem extract_of_getElem?_four {α : Type _} {xs : List α} {i : Nat} {a b c d : α}
    (h0 : xs[i]? = some a) (h1 : xs[i + 1]? = some b)
    (h2 : xs[i + 2]? = some c) (h3 : xs[i + 3]? = some d) :
    xs.extract i (i + 4) = [a, b, c, d] := by
  have hl3 : i + 3 < xs.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at h3; cases h3
  apply List.ext_getElem
  · rw [extract_length_eq]; simp; omega
  · intro r hr1 hr2
    have hr4 : r < 4 := by simpa using hr2
    have hget : (xs.extract i (i + 4))[r]? = xs[i + r]? := by
      rw [List.extract_eq_take_drop, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    have hval : some (xs.extract i (i + 4))[r] = some ([a, b, c, d][r]) := by
      rw [← List.getElem?_eq_getElem hr1, hget]
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
      · simpa using h0
      · simpa using h1
      · simpa using h2
      · simpa using h3
    exact Option.some.inj hval

/-! ### 三、第 0 层 `walkRow` 计算 -/

/-- 前 13 段常量前缀：用于借 `leading_short3_stable_zigzag` 一步推出前 4 个 3 段块在所有 `K ≥ 1` 下的不变性。 -/
private def l1Pre13Segs : List (Seg Nat) :=
  l1PreSegs ++ [l1MkSeg .down 110 120 (by omega)]

private def l1Pre13Zigzag : Zigzag Nat :=
  ⟨⟨l1Pre13Segs, by decide⟩, (zigzag_prop_iff_isChain l1Pre13Segs).mpr (by decide)⟩

private theorem l1Pre13_prefix_xsSegs (K : Nat) (hK : 1 ≤ K) :
    l1Pre13Segs <+: l1XsSegs K := by
  have h1 : l1StairSegs 1 <+: l1StairSegs K := l1StairSegs_prefix 1 K hK
  obtain ⟨rest, hrest⟩ := h1
  refine ⟨[l1MkSeg .up 110 120 (by omega), l1MkSeg .down 110 120 (by omega), l1MkSeg .up 110 220 (by omega)] ++ rest ++ l1XsTail K, ?_⟩
  simp only [l1XsSegs, l1Pre13Segs, ← hrest, l1StairSegs, l1StepSegs, List.nil_append,
    List.append_assoc, List.cons_append]

private theorem l1Pre13_prefix_ysSegs (K : Nat) (hK : 1 ≤ K) :
    l1Pre13Segs <+: l1YsSegs K :=
  (l1Pre13_prefix_xsSegs K hK).trans (l1XsSegs_prefix_l1YsSegs K)

private theorem l1Pre13_short3_kernel :
    winners R0 0 l1Pre13Segs [] 0 = [3] ∧ firstSeedFrom l1Pre13Segs 0 = some 0 ∧
    winners R0 0 l1Pre13Segs [0] 3 = [6] ∧ firstSeedFrom l1Pre13Segs 3 = some 3 ∧
    winners R0 0 l1Pre13Segs [3, 0] 6 = [9] ∧ firstSeedFrom l1Pre13Segs 6 = some 6 ∧
    winners R0 0 l1Pre13Segs [6, 3, 0] 9 = [12] ∧ firstSeedFrom l1Pre13Segs 9 = some 9 := by
  decide +kernel

private theorem l1_pre4_walkRow {xs : List (Seg Nat)}
    (hpre : l1Pre13Segs <+: xs) :
    walkRow R0 0 xs [] 0 = 3 :: 6 :: 9 :: 12 :: walkRow R0 0 xs [9, 6, 3, 0] 12 := by
  have hk := l1Pre13_short3_kernel
  have h0 : winners R0 0 xs [] 0 = [3] :=
    leading_short3_stable_zigzag (xs := l1Pre13Zigzag) (ys := xs) hpre hk.2.1 hk.1
  have h3 : winners R0 0 xs [0] 3 = [6] :=
    leading_short3_stable_zigzag (xs := l1Pre13Zigzag) (ys := xs) hpre hk.2.2.2.1 hk.2.2.1
  have h6 : winners R0 0 xs [3, 0] 6 = [9] :=
    leading_short3_stable_zigzag (xs := l1Pre13Zigzag) (ys := xs) hpre hk.2.2.2.2.2.1 hk.2.2.2.2.1
  have h9 : winners R0 0 xs [6, 3, 0] 9 = [12] :=
    leading_short3_stable_zigzag (xs := l1Pre13Zigzag) (ys := xs) hpre hk.2.2.2.2.2.2.2 hk.2.2.2.2.2.2.1
  rw [walkRow, h0]; dsimp only
  rw [walkRow, h3]; dsimp only
  rw [walkRow, h6]; dsimp only
  rw [walkRow, h9]

/-- 对任意段列与起点 `i`，若从 `i` 起的 5 段恰为 `H` 级台阶块加脱核段，构造 `zMax` 并证明成核于 `i` 且在 `i+4` 停延。 -/
private theorem step_block_core_and_stop {xs : List (Seg Nat)} {i H : Nat}
    (h0 : xs[i]? = some (l1MkSeg .down (H + 10) (H + 20) (by omega)))
    (h1 : xs[i + 1]? = some (l1MkSeg .up (H + 10) (H + 20) (by omega)))
    (h2 : xs[i + 2]? = some (l1MkSeg .down (H + 10) (H + 20) (by omega)))
    (h3 : xs[i + 3]? = some (l1MkSeg .up (H + 10) (H + 120) (by omega)))
    (h4 : xs[i + 4]? = some (l1MkSeg .down (H + 110) (H + 120) (by omega))) :
    ∃ z3 z4 : Center Nat,
      Center.window? xs i (i + 3) = some z3 ∧
      Center.window? xs i (i + 4) = some z4 ∧
      z4.core = ⟨H + 10, H + 20, by omega⟩ ∧
      z4.zZone.hull = ⟨H + 10, H + 20, by omega⟩ ∧
      firstSeedFrom xs i = some i ∧
      z3.extendsWith (l1MkSeg .up (H + 10) (H + 120) (by omega)) ∧
      ¬ z4.extendsWith (l1MkSeg .down (H + 110) (H + 120) (by omega)) ∧
      extRun xs i = 4 ∧
      z4.departureIndex? .up xs = some (i + 3) := by
  have hl4 : i + 4 < xs.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at h4; cases h4
  have hext3 : xs.extract i (i + 3) =
      [l1MkSeg .down (H + 10) (H + 20) (by omega), l1MkSeg .up (H + 10) (H + 20) (by omega),
       l1MkSeg .down (H + 10) (H + 20) (by omega)] :=
    extract_of_getElem?_three h0 h1 h2
  have hext4 : xs.extract i (i + 4) =
      [l1MkSeg .down (H + 10) (H + 20) (by omega), l1MkSeg .up (H + 10) (H + 20) (by omega),
       l1MkSeg .down (H + 10) (H + 20) (by omega), l1MkSeg .up (H + 10) (H + 120) (by omega)] :=
    extract_of_getElem?_four h0 h1 h2 h3
  have hk : (seedBounds (l1MkSeg .down (H + 10) (H + 20) (by omega))
      (l1MkSeg .up (H + 10) (H + 20) (by omega)) (l1MkSeg .down (H + 10) (H + 20) (by omega))).1 ≤
    (seedBounds (l1MkSeg .down (H + 10) (H + 20) (by omega))
      (l1MkSeg .up (H + 10) (H + 20) (by omega)) (l1MkSeg .down (H + 10) (H + 20) (by omega))).2 := by
    simp only [seedBounds, l1MkSeg_range]; omega
  let z3 : Center Nat :=
    ⟨i, l1MkSeg .down (H + 10) (H + 20) (by omega), l1MkSeg .up (H + 10) (H + 20) (by omega),
     l1MkSeg .down (H + 10) (H + 20) (by omega), [], hk, by simp⟩
  have hz3 : Center.window? xs i (i + 3) = some z3 := by
    unfold Center.window?
    simp only [z3, show ¬ (i + 3 > xs.length) from by omega, ↓reduceIte, hext3, hk, ↓reduceDIte,
      List.not_mem_nil, false_implies, implies_true]
  have hz3_core : z3.core = ⟨H + 10, H + 20, by omega⟩ := by
    rw [bar_eq_iff]; simp only [z3, Center.core, seedBounds, l1MkSeg_range]; omega
  have he4 : ∀ s ∈ [l1MkSeg .up (H + 10) (H + 120) (by omega)], overlaps ⟨_, _, hk⟩ s.range := by
    simp only [List.mem_singleton, forall_eq, overlaps, seedBounds, l1MkSeg_range]; omega
  let z4 : Center Nat :=
    ⟨i, l1MkSeg .down (H + 10) (H + 20) (by omega), l1MkSeg .up (H + 10) (H + 20) (by omega),
     l1MkSeg .down (H + 10) (H + 20) (by omega), [l1MkSeg .up (H + 10) (H + 120) (by omega)], hk, he4⟩
  have hz4 : Center.window? xs i (i + 4) = some z4 := by
    unfold Center.window?
    simp only [show ¬ (i + 4 > xs.length) from by omega, ↓reduceIte, hext4, hk, ↓reduceDIte]
    rw [dite_eq_left_of_eq_true (eq_true he4)]
  have hz4_core : z4.core = ⟨H + 10, H + 20, by omega⟩ := by
    rw [bar_eq_iff]; simp only [z4, Center.core, seedBounds, l1MkSeg_range]; omega
  have hz4_zz : z4.zZone.hull = ⟨H + 10, H + 20, by omega⟩ := by
    rw [bar_eq_iff]
    simp [z4, Center.zZone, Center.zSegs, Center.cover, Center.core, seedBounds]
  have hz4_st : z4.start = i := rfl
  have hz4_sp : z4.stop = i + 4 := by simp [z4, Center.stop, Center.cover]
  have hz4_cov : z4.cover = xs.extract i (i + 4) := by rw [hext4]; rfl
  have hseed : firstSeedFrom xs i = some i := by
    unfold firstSeedFrom
    cases hsub : xs.length - i with
    | zero => omega
    | succ d =>
      simp only [List.range_succ_eq_map, List.map_cons, List.find?_cons, Nat.add_zero, hz3,
        Option.isSome_some]
  have hz3_ext : z3.extendsWith (l1MkSeg .up (H + 10) (H + 120) (by omega)) := by
    simp only [Center.extendsWith, overlaps, hz3_core, l1MkSeg_range]; omega
  have hz4_not_ext : ¬ z4.extendsWith (l1MkSeg .down (H + 110) (H + 120) (by omega)) := by
    simp only [Center.extendsWith, overlaps, hz4_core, l1MkSeg_range]; omega
  have hextRun : extRun xs i = 4 := by
    have h4le : 4 ≤ extRun xs i :=
      (extRun_ge_iff_window?_isSome (xs := xs) (s := i) (k := 4) (by omega)).mpr (by simp [hz4])
    have h5none : Center.window? xs i (i + 5) = none :=
      window?_none_of_not_extendsWith hz4 h4 hz4_not_ext (by omega)
    have h5lt : ¬ 5 ≤ extRun xs i := by
      intro hge
      have hsome := (extRun_ge_iff_window?_isSome (xs := xs) (s := i) (k := 5) (by omega)).mp hge
      simp [h5none] at hsome
    omega
  have hdep : z4.departureIndex? .up xs = some (i + 3) := by
    have hsh3 : z4.thirdShapeAt .up xs (i + 3) = true := by
      unfold Center.thirdShapeAt
      rw [hz4_st, hz4_sp, hz4_cov, decide_eq_true_eq.mpr rfl, h3, h4]
      simp [Center.thirdBuyEvent, Center.leavesUp, strictAbove, hz4_core, l1MkSeg_dir,
        l1MkSeg_range]
    have hfirst : z4.firstShapeIndex? .up xs = some (i + 3) := by
      unfold Center.firstShapeIndex?
      rw [hz4_sp, show i + 4 - 1 = i + 3 from by omega]
      simp [hsh3]
    unfold Center.departureIndex?
    rw [hz4_sp, show i + 4 - 1 = i + 3 from by omega]
    simp [Center.thirdAt, hz4_st, hfirst]
  exact ⟨z3, z4, hz3, hz4, hz4_core, hz4_zz, hseed, hz3_ext, hz4_not_ext, hextRun, hdep⟩

/-- 两段连续台阶块（共 9 段）满足 `isSettledOrdinary`，从而前块必被定为 `[i + 4]`。 -/
private theorem step_block_settled_winners {xs : List (Seg Nat)} {past : List Nat} {i H : Nat}
    (h0 : xs[i]? = some (l1MkSeg .down (H + 10) (H + 20) (by omega)))
    (h1 : xs[i + 1]? = some (l1MkSeg .up (H + 10) (H + 20) (by omega)))
    (h2 : xs[i + 2]? = some (l1MkSeg .down (H + 10) (H + 20) (by omega)))
    (h3 : xs[i + 3]? = some (l1MkSeg .up (H + 10) (H + 120) (by omega)))
    (h4 : xs[i + 4]? = some (l1MkSeg .down (H + 110) (H + 120) (by omega)))
    (h5 : xs[i + 5]? = some (l1MkSeg .up (H + 110) (H + 120) (by omega)))
    (h6 : xs[i + 6]? = some (l1MkSeg .down (H + 110) (H + 120) (by omega)))
    (h7 : xs[i + 7]? = some (l1MkSeg .up (H + 110) (H + 220) (by omega)))
    (h8 : xs[i + 8]? = some (l1MkSeg .down (H + 210) (H + 220) (by omega))) :
    winners R0 0 xs past i = [i + 4] := by
  obtain ⟨z3, z4, hz3, hz4, _, hz4_zz, hseed, hz3_ext, hz4_not_ext, _, hdep⟩ :=
    step_block_core_and_stop h0 h1 h2 h3 h4
  have h4' : xs[i + 4]? = some (l1MkSeg .down (H + 100 + 10) (H + 100 + 20) (by omega)) := by
    simpa [Nat.add_assoc] using h4
  have h5' : xs[i + 4 + 1]? = some (l1MkSeg .up (H + 100 + 10) (H + 100 + 20) (by omega)) := by
    simpa [Nat.add_assoc] using h5
  have h6' : xs[i + 4 + 2]? = some (l1MkSeg .down (H + 100 + 10) (H + 100 + 20) (by omega)) := by
    simpa [Nat.add_assoc] using h6
  have h7' : xs[i + 4 + 3]? = some (l1MkSeg .up (H + 100 + 10) (H + 100 + 120) (by omega)) := by
    simpa [Nat.add_assoc] using h7
  have h8' : xs[i + 4 + 4]? = some (l1MkSeg .down (H + 100 + 110) (H + 100 + 120) (by omega)) := by
    simpa [Nat.add_assoc] using h8
  obtain ⟨n3, n4, hn3, hn4, _, hn4_zz, hnseed, _, hn4_not_ext, hnextRun, _⟩ :=
    step_block_core_and_stop h4' h5' h6' h7' h8'
  have hno_exp3 : expandsWith z4 n3 = false := by
    have hn3_zz : n3.zZone.hull = ⟨H + 110, H + 120, by omega⟩ := by
      have hext : xs.extract (i + 4) (i + 4 + 3) =
          [l1MkSeg .down (H + 110) (H + 120) (by omega), l1MkSeg .up (H + 110) (H + 120) (by omega),
           l1MkSeg .down (H + 110) (H + 120) (by omega)] :=
        extract_of_getElem?_three h4 (by simpa [Nat.add_assoc] using h5)
          (by simpa [Nat.add_assoc] using h6)
      have hl7 : i + 7 ≤ xs.length := by
        by_contra h; rw [List.getElem?_eq_none (by omega)] at h6; cases h6
      have hn3' := hn3
      unfold Center.window? at hn3'
      simp only [show ¬ (i + 4 + 3 > xs.length) from by omega, ↓reduceIte, hext] at hn3'
      have hk : (seedBounds (l1MkSeg .down (H + 110) (H + 120) (by omega))
          (l1MkSeg .up (H + 110) (H + 120) (by omega)) (l1MkSeg .down (H + 110) (H + 120) (by omega))).1 ≤
        (seedBounds (l1MkSeg .down (H + 110) (H + 120) (by omega))
          (l1MkSeg .up (H + 110) (H + 120) (by omega)) (l1MkSeg .down (H + 110) (H + 120) (by omega))).2 := by
        simp only [seedBounds, l1MkSeg_range]; omega
      simp only [hk, ↓reduceDIte, List.not_mem_nil, false_implies, implies_true, Option.some.injEq] at hn3'
      rw [← hn3', bar_eq_iff]
      simp [Center.zZone, Center.zSegs, Center.cover, Center.core, seedBounds]
    unfold expandsWith relPos
    have hgt : z4.zZone.hull.hi < n3.zZone.hull.lo := by rw [hz4_zz, hn3_zz]; dsimp; omega
    have hgap : gapUp z4.zZone.hull n3.zZone.hull := hgt
    simp [hgap]
  have hno_exp4 : expandsWith z4 n4 = false := by
    unfold expandsWith relPos
    have hgt : z4.zZone.hull.hi < n4.zZone.hull.lo := by rw [hz4_zz, hn4_zz]; dsimp; omega
    have hgap : gapUp z4.zZone.hull n4.zZone.hull := hgt
    simp [hgap]
  have hno_pull : ∀ j, earlyTimingPullback xs i j = false := by
    intro j
    refine earlyTimingPullback_false_of_settled (List.prefix_refl xs) hz4 h4 hz4_not_ext
      (by rw [hdep]; rfl) hnseed hn4 h8' hn4_not_ext ?_ j
    intro extra2 hex next hnext
    have hex2 : extra2 = 0 ∨ extra2 = 1 := by omega
    rcases hex2 with rfl | rfl
    · rw [Nat.add_zero, hn3] at hnext; cases hnext; exact hno_exp3
    · rw [show i + 4 + 3 + 1 = i + 4 + 4 from by omega, hn4] at hnext; cases hnext; exact hno_exp4
  have hl4 : i + 4 ≤ xs.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at h4; cases h4
  have hclass_i4 : carryClass CarryNineParams.default xs past i (i + 4) = some 0 := by
    rw [carryClass_default_of_seed hseed]
    simp only [show ¬ (i + 4 > xs.length) from by omega, show ¬ (i + 4 < i + 3) from by omega,
      decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, show ¬ (i + 9 ≤ i + 4) from by omega,
      Bool.false_and, hno_pull, hz4, h4, hz4_not_ext, not_false_eq_true, decide_true]
  have hclass_ne : ∀ j, j ≠ i + 4 → carryClass CarryNineParams.default xs past i j = none := by
    intro j hne
    rw [carryClass_default_of_seed hseed]
    by_cases hbd : j > xs.length ∨ j < i + 3
    · rcases hbd with h1 | h2
      · simp [h1]
      · simp [h2]
    · have hcap_none : Center.window? xs i (i + 9) = none :=
        window?_none_of_not_extendsWith hz4 h4 hz4_not_ext (by omega)
      simp only [show ¬ (j > xs.length) from by omega, show ¬ (j < i + 3) from by omega,
        decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hcap_none, Option.isSome_none,
        Bool.and_false, hno_pull, Bool.false_and]
      by_cases hcap : i + 9 ≤ j
      · simp [hcap]
      · simp only [hcap, ↓reduceIte]
        by_cases hj3 : j = i + 3
        · subst hj3
          simp only [hz3, h3, hz3_ext, not_true_eq_false, decide_false, Bool.false_eq_true,
            ↓reduceIte]
        · have hj5 : i + 5 ≤ j := by omega
          rw [window?_none_of_not_extendsWith hz4 h4 hz4_not_ext hj5]
  exact winners_eq_singleton_of_unique 0 xs past i (i + 4) 0 (by omega) hl4
    (by simp [carryScore, hclass_i4]) (fun j hne => by simp [carryScore, hclass_ne j hne])

/-- 前缀 `xs` 末块（`xs.length = i + 5`）必被定为 `[i + 4]`。 -/
private theorem step_block_last_xs_winners {xs : List (Seg Nat)} {past : List Nat} {i H : Nat}
    (hlen : xs.length = i + 5)
    (h0 : xs[i]? = some (l1MkSeg .down (H + 10) (H + 20) (by omega)))
    (h1 : xs[i + 1]? = some (l1MkSeg .up (H + 10) (H + 20) (by omega)))
    (h2 : xs[i + 2]? = some (l1MkSeg .down (H + 10) (H + 20) (by omega)))
    (h3 : xs[i + 3]? = some (l1MkSeg .up (H + 10) (H + 120) (by omega)))
    (h4 : xs[i + 4]? = some (l1MkSeg .down (H + 110) (H + 120) (by omega))) :
    winners R0 0 xs past i = [i + 4] := by
  obtain ⟨z3, z4, hz3, hz4, _, _, hseed, hz3_ext, hz4_not_ext, _, _⟩ :=
    step_block_core_and_stop h0 h1 h2 h3 h4
  have hno_pull : ∀ j, earlyTimingPullback xs i j = false := by
    intro j
    rw [Bool.eq_false_iff]
    intro hpb
    obtain ⟨_, _, _, _, _, _, _, _, _, hk3, hkn, hnj, hjl⟩ := earlyTimingPullback_elim hpb
    omega
  have hclass_i4 : carryClass CarryNineParams.default xs past i (i + 4) = some 0 := by
    rw [carryClass_default_of_seed hseed]
    simp only [show ¬ (i + 4 > xs.length) from by omega, show ¬ (i + 4 < i + 3) from by omega,
      decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, show ¬ (i + 9 ≤ i + 4) from by omega,
      Bool.false_and, hno_pull, hz4, h4, hz4_not_ext, not_false_eq_true, decide_true]
  have hclass_ne : ∀ j, j ≠ i + 4 → carryClass CarryNineParams.default xs past i j = none := by
    intro j hne
    rw [carryClass_default_of_seed hseed]
    by_cases hbd : j > xs.length ∨ j < i + 3
    · rcases hbd with h1 | h2
      · simp [h1]
      · simp [h2]
    · have hcap_none : Center.window? xs i (i + 9) = none :=
        window?_none_of_not_extendsWith hz4 h4 hz4_not_ext (by omega)
      simp only [show ¬ (j > xs.length) from by omega, show ¬ (j < i + 3) from by omega,
        decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hcap_none, Option.isSome_none,
        Bool.and_false, hno_pull, Bool.false_and, show ¬ (i + 9 ≤ j) from by omega]
      by_cases hj3 : j = i + 3
      · subst hj3
        simp only [hz3, h3, hz3_ext, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte]
      · have hj5 : i + 5 ≤ j := by omega
        rw [window?_none_of_not_extendsWith hz4 h4 hz4_not_ext hj5]
  exact winners_eq_singleton_of_unique 0 xs past i (i + 4) 0 (by omega) (by omega)
    (by simp [carryScore, hclass_i4]) (fun j hne => by simp [carryScore, hclass_ne j hne])

/-- 延长 `ys` 末块（`ys.length = i + 8`）因后 3 段下探至 `30` 触发途径二扩张，占优块尾改为 `i + 7`。 -/
private theorem step_block_last_ys_winners {ys : List (Seg Nat)} {past : List Nat} {i H : Nat}
    (hH : 100 ≤ H) (hlen : ys.length = i + 8)
    (h0 : ys[i]? = some (l1MkSeg .down (H + 10) (H + 20) (by omega)))
    (h1 : ys[i + 1]? = some (l1MkSeg .up (H + 10) (H + 20) (by omega)))
    (h2 : ys[i + 2]? = some (l1MkSeg .down (H + 10) (H + 20) (by omega)))
    (h3 : ys[i + 3]? = some (l1MkSeg .up (H + 10) (H + 120) (by omega)))
    (h4 : ys[i + 4]? = some (l1MkSeg .down (H + 110) (H + 120) (by omega)))
    (h5 : ys[i + 5]? = some (l1MkSeg .up (H + 110) (H + 120) (by omega)))
    (h6 : ys[i + 6]? = some (l1MkSeg .down 30 (H + 120) (by omega))) :
    winners R0 0 ys past i = [i + 7] := by
  obtain ⟨_, _, _, _, _, _, hseed, _, _, _, _⟩ := step_block_core_and_stop h0 h1 h2 h3 h4
  have ht7_len : (ys.take (i + 7)).length = i + 7 := by simp [hlen]
  have get_t7 : ∀ r, r < i + 7 → (ys.take (i + 7))[r]? = ys[r]? := fun r hr =>
    List.getElem?_take_of_lt hr
  have h0' := (get_t7 i (by omega)).trans h0
  have h1' := (get_t7 (i + 1) (by omega)).trans h1
  have h2' := (get_t7 (i + 2) (by omega)).trans h2
  have h3' := (get_t7 (i + 3) (by omega)).trans h3
  have h4' := (get_t7 (i + 4) (by omega)).trans h4
  have h5' := (get_t7 (i + 5) (by omega)).trans h5
  have h6' := (get_t7 (i + 6) (by omega)).trans h6
  obtain ⟨_, z4', _, hz4', hz4'_core, hz4'_zz, _, _, _, _, hdep'⟩ :=
    step_block_core_and_stop h0' h1' h2' h3' h4'
  have hn_win : ∃ n3 : Center Nat,
      Center.window? (ys.take (i + 7)) (i + 4) (i + 7) = some n3 ∧
      n3.core = ⟨H + 110, H + 120, by omega⟩ ∧
      n3.zZone.hull = ⟨30, H + 120, by omega⟩ ∧
      n3.cover.length = 3 := by
    have hext : (ys.take (i + 7)).extract (i + 4) (i + 7) =
        [l1MkSeg .down (H + 110) (H + 120) (by omega), l1MkSeg .up (H + 110) (H + 120) (by omega),
         l1MkSeg .down 30 (H + 120) (by omega)] :=
      extract_of_getElem?_three h4' (by simpa [Nat.add_assoc] using h5')
        (by simpa [Nat.add_assoc] using h6')
    have hk : (seedBounds (l1MkSeg .down (H + 110) (H + 120) (by omega))
        (l1MkSeg .up (H + 110) (H + 120) (by omega)) (l1MkSeg .down 30 (H + 120) (by omega))).1 ≤
      (seedBounds (l1MkSeg .down (H + 110) (H + 120) (by omega))
        (l1MkSeg .up (H + 110) (H + 120) (by omega)) (l1MkSeg .down 30 (H + 120) (by omega))).2 := by
      simp only [seedBounds, l1MkSeg_range]; omega
    let n3 : Center Nat :=
      ⟨i + 4, l1MkSeg .down (H + 110) (H + 120) (by omega), l1MkSeg .up (H + 110) (H + 120) (by omega),
       l1MkSeg .down 30 (H + 120) (by omega), [], hk, by simp⟩
    refine ⟨n3, ?_, ?_, ?_, rfl⟩
    · unfold Center.window?
      simp only [n3, show ¬ (i + 7 > (ys.take (i + 7)).length) from by omega, ↓reduceIte, hext,
        hk, ↓reduceDIte, List.not_mem_nil, false_implies, implies_true]
    · rw [bar_eq_iff]; simp only [n3, Center.core, seedBounds, l1MkSeg_range]; omega
    · rw [bar_eq_iff]
      simp [n3, Center.zZone, Center.zSegs, Center.cover, Center.core, seedBounds]
  obtain ⟨n3, hn3, hn3_core, hn3_zz, hn3_len⟩ := hn_win
  have hfs_n : firstSeedFrom (ys.take (i + 7)) (i + 4) = some (i + 4) := by
    unfold firstSeedFrom
    have hsub : (ys.take (i + 7)).length - (i + 4) = 3 := by omega
    rw [hsub]
    simp [List.range_succ_eq_map, List.map_cons, show i + 4 + 3 = i + 7 from by omega, hn3]
  have hexp : expandsWith z4' n3 = true := by
    unfold expandsWith relPos
    have hc1 : z4'.zZone.core = ⟨H + 10, H + 20, by omega⟩ := (zZone_core_eq z4').trans hz4'_core
    have hc2 : n3.zZone.core = ⟨H + 110, H + 120, by omega⟩ := (zZone_core_eq n3).trans hn3_core
    have hup : z4'.zZone.core.hi < n3.zZone.core.lo := by rw [hc1, hc2]; dsimp; omega
    have hngu : ¬ gapUp z4'.zZone.hull n3.zZone.hull := by
      simp only [gapUp, hz4'_zz, hn3_zz]; omega
    have hngd : ¬ gapDown z4'.zZone.hull n3.zZone.hull := by
      unfold gapDown; rw [hz4'_zz, hn3_zz]; change ¬ (H + 120 < H + 10); omega
    simp [hup, hngu, hngd]
  have hpb7 : earlyTimingPullback ys i (i + 7) = true := by
    unfold earlyTimingPullback
    simp only [List.any_eq_true, List.mem_range]
    refine ⟨1, by omega, ?_⟩
    rw [show i + 3 + 1 = i + 4 from by omega, hz4']; dsimp only
    rw [hdep']
    change (firstSeedFrom (ys.take (i + 7)) (i + 3 + 1)).any _ = true
    rw [show i + 3 + 1 = i + 4 from by omega, hfs_n]
    simp only [Option.any_some, hn3, hn3_len, hexp]
    rfl
  have hblk7 : blockExtWithin 9 (ys.extract i (i + 7)) = true := by
    unfold blockExtWithin
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro s _
    have hle : extRun (ys.extract i (i + 7)) s ≤ (ys.extract i (i + 7)).length :=
      Nat.le_trans (extRun_le_sub_len _ _) (Nat.sub_le _ _)
    have hel : (ys.extract i (i + 7)).length = 7 := by rw [extract_length_eq, hlen]; omega
    omega
  have hclass7 : carryClass CarryNineParams.default ys past i (i + 7) = some 1 := by
    rw [carryClass_default_of_seed hseed]
    simp only [show ¬ (i + 7 > ys.length) from by omega, show ¬ (i + 7 < i + 3) from by omega,
      decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, show ¬ (i + 9 ≤ i + 7) from by omega,
      Bool.false_and, hpb7, hblk7, Bool.and_self]
  have hno_early : ∀ j < i + 7, carryClass CarryNineParams.default ys past i j ≠ some 1 := by
    intro j hj
    have hpb_f : earlyTimingPullback ys i j = false := by
      rw [Bool.eq_false_iff]; intro hpb
      obtain ⟨_, _, _, _, _, _, _, _, _, hk3, hkn, hnj, _⟩ := earlyTimingPullback_elim hpb
      omega
    rw [carryClass_default_of_seed hseed]
    by_cases hbd : j > ys.length ∨ j < i + 3
    · rcases hbd with h1 | h2
      · simp [h1]
      · simp [h2]
    · simp only [show ¬ (j > ys.length) from by omega, show ¬ (j < i + 3) from by omega,
        decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        show ¬ (i + 9 ≤ j) from by omega, Bool.false_and, hpb_f]
      cases Center.window? ys i j with
      | none => simp
      | some z =>
        cases ys[j]? with
        | none => simp
        | some s =>
          by_cases hext : ¬ z.extendsWith s <;> simp [hext]
  have hscore7 : carryScore CarryNineParams.default ys past i (i + 7) = some 2 := by
    unfold carryScore
    rw [hclass7]
    have hnone : (List.range (i + 7)).any
        (fun t => carryClass CarryNineParams.default ys past i t == some 1) = false := by
      rw [Bool.eq_false_iff]
      intro h
      simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at h
      obtain ⟨t, ht, h1t⟩ := h
      exact hno_early t ht h1t
    rw [hnone]; rfl
  refine winners_eq_singleton_of_score_two 0 ys past i (i + 7) (by omega) (by omega) hscore7 ?_
  intro j sc hne hs
  by_cases hlt : j < i + 7
  · unfold carryScore at hs
    cases hc : carryClass CarryNineParams.default ys past i j with
    | none => simp [hc] at hs
    | some c =>
      cases c with
      | zero => simp [hc] at hs; omega
      | succ c' =>
        cases c' with
        | zero => exact absurd hc (hno_early j hlt)
        | succ _ => simp [hc] at hs
  · have hgt : i + 7 < j := by omega
    unfold carryScore at hs
    cases hc : carryClass CarryNineParams.default ys past i j with
    | none => simp [hc] at hs
    | some c =>
      cases c with
      | zero => simp [hc] at hs; omega
      | succ c' =>
        cases c' with
        | zero =>
          have hany : (List.range j).any
              (fun t => carryClass CarryNineParams.default ys past i t == some 1) = true := by
            simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
            exact ⟨i + 7, hgt, hclass7⟩
          rw [hc] at hs; simp only [hany, ↓reduceIte, Option.some.injEq] at hs; omega
        | succ _ => simp [hc] at hs

private theorem walkRow_stop_of_short {xs : List (Seg Nat)} {past : List Nat} {i : Nat}
    (h : xs.length < i + 3) :
    walkRow R0 0 xs past i = [] := by
  rw [walkRow]
  have hw : winners R0 0 xs past i = [] := by
    have he : R0.ends 0 xs past i = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro q hq
      have ⟨_, hjlen, hsc⟩ := (mem_ends_iff 0 xs past i q.1 q.2).mp hq
      have hc : carryClass CarryNineParams.default xs past i q.1 = none := by
        cases hs : firstSeedFrom xs i with
        | none => simp [carryClass, carryStart, carrySeed?, CarryNineParams.default, hs]
        | some s =>
          have his : i ≤ s := (firstSeedFrom_ge_and_isSome hs).1
          rw [carryClass_default_of_seed hs]
          simp [show q.1 < s + 3 from by omega]
      simp [carryScore, hc] at hsc
    simp [winners, he]
  rw [hw]

/-- 归纳计算 `xsSegs K` 从下标 `12 + 4 * m` 起的剩余 `walkRow`。 -/
private theorem l1Xs_walkRow_stair (K : Nat) :
    ∀ (r : Nat) (past : List Nat), r ≤ K →
      walkRow R0 0 (l1XsSegs K) past (12 + 4 * (K - r)) =
        (List.range r).map (fun t => 16 + 4 * (K - r + t)) := by
  intro r
  induction r with
  | zero =>
    intro past _
    simp only [Nat.sub_zero, List.range_zero, List.map_nil]
    exact walkRow_stop_of_short (by rw [l1XsSegs_length]; omega)
  | succ r' ih =>
    intro past hr
    set m := K - (r' + 1) with hm_def
    have hmK : m < K := by omega
    have hstep := xsSegs_getElem?_step K m hmK
    have heq_s : ∀ a b : Nat, a = b → (l1XsSegs K)[a]? = (l1XsSegs K)[b]? := fun _ _ h => by rw [h]
    have hw : winners R0 0 (l1XsSegs K) past (12 + 4 * m) = [16 + 4 * m] := by
      by_cases hlast : m + 1 = K
      · have htail := xsSegs_getElem?_tail K
        have h4 : (l1XsSegs K)[12 + 4 * m + 4]? =
            some (l1MkSeg .down (100 * (m + 1) + 110) (100 * (m + 1) + 120) (by omega)) := by
          rw [heq_s _ _ (by omega : 12 + 4 * m + 4 = 12 + 4 * K), htail]
          exact congrArg some (l1MkSeg_congr (by omega) (by omega))
        simpa [Nat.add_assoc, (by omega : 12 + 4 * m + 4 = 16 + 4 * m)] using
          step_block_last_xs_winners (H := 100 * (m + 1)) (i := 12 + 4 * m)
            (by rw [l1XsSegs_length]; omega) hstep.1
            (by rw [heq_s _ _ (by omega : 12 + 4 * m + 1 = 13 + 4 * m)]; exact hstep.2.1)
            (by rw [heq_s _ _ (by omega : 12 + 4 * m + 2 = 14 + 4 * m)]; exact hstep.2.2.1)
            (by rw [heq_s _ _ (by omega : 12 + 4 * m + 3 = 15 + 4 * m)]; exact hstep.2.2.2)
            h4
      · have hm1K : m + 1 < K := by omega
        have hstep1 := xsSegs_getElem?_step K (m + 1) hm1K
        have hnext4 : (l1XsSegs K)[12 + 4 * m + 8]? =
            some (l1MkSeg .down (100 * (m + 1) + 210) (100 * (m + 1) + 220) (by omega)) := by
          by_cases hlast2 : m + 2 = K
          · rw [heq_s _ _ (by omega : 12 + 4 * m + 8 = 12 + 4 * K), xsSegs_getElem?_tail K]
            exact congrArg some (l1MkSeg_congr (by omega) (by omega))
          · have hstep2 := xsSegs_getElem?_step K (m + 2) (by omega)
            rw [heq_s _ _ (by omega : 12 + 4 * m + 8 = 12 + 4 * (m + 2)), hstep2.1]
            exact congrArg some (l1MkSeg_congr (by omega) (by omega))
        simpa [Nat.add_assoc, (by omega : 12 + 4 * m + 4 = 16 + 4 * m)] using
          step_block_settled_winners (H := 100 * (m + 1)) (i := 12 + 4 * m)
            hstep.1
            (by rw [heq_s _ _ (by omega : 12 + 4 * m + 1 = 13 + 4 * m)]; exact hstep.2.1)
            (by rw [heq_s _ _ (by omega : 12 + 4 * m + 2 = 14 + 4 * m)]; exact hstep.2.2.1)
            (by rw [heq_s _ _ (by omega : 12 + 4 * m + 3 = 15 + 4 * m)]; exact hstep.2.2.2)
            (by rw [heq_s _ _ (by omega : 12 + 4 * m + 4 = 12 + 4 * (m + 1)), hstep1.1]; exact congrArg some (l1MkSeg_congr (by omega) (by omega)))
            (by rw [heq_s _ _ (by omega : 12 + 4 * m + 5 = 13 + 4 * (m + 1)), hstep1.2.1]; exact congrArg some (l1MkSeg_congr (by omega) (by omega)))
            (by rw [heq_s _ _ (by omega : 12 + 4 * m + 6 = 14 + 4 * (m + 1)), hstep1.2.2.1]; exact congrArg some (l1MkSeg_congr (by omega) (by omega)))
            (by rw [heq_s _ _ (by omega : 12 + 4 * m + 7 = 15 + 4 * (m + 1)), hstep1.2.2.2]; exact congrArg some (l1MkSeg_congr (by omega) (by omega)))
            hnext4
    rw [walkRow, hw]; dsimp only
    have hidx : 16 + 4 * m = 12 + 4 * (K - r') := by omega
    rw [hidx, ih ((12 + 4 * m) :: past) (by omega)]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · omega
    · apply List.map_congr_left
      intro t _
      simp only [Function.comp_apply]
      omega

/-- 归纳计算 `ysSegs K` 从下标 `12 + 4 * m` 起的剩余 `walkRow`（`r ≥ 1`）。 -/
private theorem l1Ys_walkRow_stair (K : Nat) (hK : 1 ≤ K) :
    ∀ (r : Nat) (past : List Nat), 1 ≤ r → r ≤ K →
      walkRow R0 0 (l1YsSegs K) past (12 + 4 * (K - r)) =
        (List.range (r - 1)).map (fun t => 16 + 4 * (K - r + t)) ++ [15 + 4 * K] := by
  intro r
  induction r with
  | zero => intro _ h1; omega
  | succ r' ih =>
    intro past _ hr
    set m := K - (r' + 1) with hm_def
    have hmK : m < K := by omega
    have hstep := ysSegs_getElem?_step K m hmK
    have heq_s : ∀ a b : Nat, a = b → (l1YsSegs K)[a]? = (l1YsSegs K)[b]? := fun _ _ h => by rw [h]
    cases r' with
    | zero =>
      have htail := ysSegs_getElem?_tail K
      have hw : winners R0 0 (l1YsSegs K) past (12 + 4 * m) = [15 + 4 * K] := by
        simpa [Nat.add_assoc, (by omega : 12 + 4 * m + 7 = 15 + 4 * K)] using
          step_block_last_ys_winners (H := 100 * (m + 1)) (i := 12 + 4 * m) (by omega)
            (by rw [l1YsSegs_length]; omega)
            hstep.1
            (by rw [heq_s _ _ (by omega : 12 + 4 * m + 1 = 13 + 4 * m)]; exact hstep.2.1)
            (by rw [heq_s _ _ (by omega : 12 + 4 * m + 2 = 14 + 4 * m)]; exact hstep.2.2.1)
            (by rw [heq_s _ _ (by omega : 12 + 4 * m + 3 = 15 + 4 * m)]; exact hstep.2.2.2)
            (by rw [heq_s _ _ (by omega : 12 + 4 * m + 4 = 12 + 4 * K), htail.1]; exact congrArg some (l1MkSeg_congr (by omega) (by omega)))
            (by rw [heq_s _ _ (by omega : 12 + 4 * m + 5 = 13 + 4 * K), htail.2.1]; exact congrArg some (l1MkSeg_congr (by omega) (by omega)))
            (by rw [heq_s _ _ (by omega : 12 + 4 * m + 6 = 14 + 4 * K), htail.2.2.1]; exact congrArg some (l1MkSeg_congr (by omega) (by omega)))
      rw [walkRow, hw]; dsimp only
      rw [walkRow_stop_of_short (by rw [l1YsSegs_length]; omega)]
      simp
    | succ r'' =>
      have hm1K : m + 1 < K := by omega
      have hstep1 := ysSegs_getElem?_step K (m + 1) hm1K
      have hnext4 : (l1YsSegs K)[12 + 4 * m + 8]? =
          some (l1MkSeg .down (100 * (m + 1) + 210) (100 * (m + 1) + 220) (by omega)) := by
        by_cases hlast2 : m + 2 = K
        · rw [heq_s _ _ (by omega : 12 + 4 * m + 8 = 12 + 4 * K), (ysSegs_getElem?_tail K).1]
          exact congrArg some (l1MkSeg_congr (by omega) (by omega))
        · have hstep2 := ysSegs_getElem?_step K (m + 2) (by omega)
          rw [heq_s _ _ (by omega : 12 + 4 * m + 8 = 12 + 4 * (m + 2)), hstep2.1]
          exact congrArg some (l1MkSeg_congr (by omega) (by omega))
      have hw : winners R0 0 (l1YsSegs K) past (12 + 4 * m) = [16 + 4 * m] := by
        simpa [Nat.add_assoc, (by omega : 12 + 4 * m + 4 = 16 + 4 * m)] using
          step_block_settled_winners (H := 100 * (m + 1)) (i := 12 + 4 * m)
            hstep.1
            (by rw [heq_s _ _ (by omega : 12 + 4 * m + 1 = 13 + 4 * m)]; exact hstep.2.1)
            (by rw [heq_s _ _ (by omega : 12 + 4 * m + 2 = 14 + 4 * m)]; exact hstep.2.2.1)
            (by rw [heq_s _ _ (by omega : 12 + 4 * m + 3 = 15 + 4 * m)]; exact hstep.2.2.2)
            (by rw [heq_s _ _ (by omega : 12 + 4 * m + 4 = 12 + 4 * (m + 1)), hstep1.1]; exact congrArg some (l1MkSeg_congr (by omega) (by omega)))
            (by rw [heq_s _ _ (by omega : 12 + 4 * m + 5 = 13 + 4 * (m + 1)), hstep1.2.1]; exact congrArg some (l1MkSeg_congr (by omega) (by omega)))
            (by rw [heq_s _ _ (by omega : 12 + 4 * m + 6 = 14 + 4 * (m + 1)), hstep1.2.2.1]; exact congrArg some (l1MkSeg_congr (by omega) (by omega)))
            (by rw [heq_s _ _ (by omega : 12 + 4 * m + 7 = 15 + 4 * (m + 1)), hstep1.2.2.2]; exact congrArg some (l1MkSeg_congr (by omega) (by omega)))
            hnext4
      rw [walkRow, hw]; dsimp only
      have hidx : 16 + 4 * m = 12 + 4 * (K - (r'' + 1)) := by omega
      rw [hidx, ih ((12 + 4 * m) :: past) (by omega) (by omega)]
      simp only [Nat.add_sub_cancel]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
      congr 1
      · omega
      · congr 1
        apply List.map_congr_left
        intro t _
        simp only [Function.comp_apply]
        omega

private theorem l1Xs_walkRow0 (K : Nat) (hK : 1 ≤ K) :
    walkRow R0 0 (l1XsSegs K) [] 0 =
      3 :: 6 :: 9 :: 12 :: (List.range K).map (fun t => 16 + 4 * t) := by
  rw [l1_pre4_walkRow (l1Pre13_prefix_xsSegs K hK)]
  have hst := l1Xs_walkRow_stair K K [9, 6, 3, 0] (le_refl K)
  simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hst
  rw [hst]

private theorem l1Ys_walkRow0 (K : Nat) (hK : 1 ≤ K) :
    walkRow R0 0 (l1YsSegs K) [] 0 =
      3 :: 6 :: 9 :: 12 :: ((List.range (K - 1)).map (fun t => 16 + 4 * t) ++ [15 + 4 * K]) := by
  rw [l1_pre4_walkRow (l1Pre13_prefix_ysSegs K hK)]
  have hst := l1Ys_walkRow_stair K hK K [9, 6, 3, 0] hK (le_refl K)
  simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hst
  rw [hst]

/-! ### 四、粗化上升至第 1 层与第 1 层 `walkRow` 计算 -/

private theorem coarsen_step_block {xs : List (Seg Nat)} {i H : Nat}
    (hle : i + 4 ≤ xs.length)
    (hext : xs.extract i (i + 4) =
      [ l1MkSeg .down (H + 10) (H + 20) (by omega)
      , l1MkSeg .up (H + 10) (H + 20) (by omega)
      , l1MkSeg .down (H + 10) (H + 20) (by omega)
      , l1MkSeg .up (H + 10) (H + 120) (by omega) ]) :
    ∃ s, BlockRule.coarsen xs i (i + 4) .firstSegment = some s ∧
      s.dir = .down ∧ s.range = ⟨H + 10, H + 120, by omega⟩ := by
  unfold BlockRule.coarsen
  simp only [show i < i + 4 ∧ i + 4 ≤ xs.length from ⟨by omega, hle⟩, hext]
  refine ⟨_, rfl, rfl, ?_⟩
  rw [bar_eq_iff]; simp [hullInterval, l1MkSeg_range]

private theorem coarsen_last_ys_block {ys : List (Seg Nat)} {i H : Nat} (hH : 100 ≤ H)
    (hle : i + 7 ≤ ys.length)
    (hext : ys.extract i (i + 7) =
      [ l1MkSeg .down (H + 10) (H + 20) (by omega)
      , l1MkSeg .up (H + 10) (H + 20) (by omega)
      , l1MkSeg .down (H + 10) (H + 20) (by omega)
      , l1MkSeg .up (H + 10) (H + 120) (by omega)
      , l1MkSeg .down (H + 110) (H + 120) (by omega)
      , l1MkSeg .up (H + 110) (H + 120) (by omega)
      , l1MkSeg .down 30 (H + 120) (by omega) ]) :
    ∃ s, BlockRule.coarsen ys i (i + 7) .firstSegment = some s ∧
      s.dir = .down ∧ s.range = ⟨30, H + 120, by omega⟩ := by
  unfold BlockRule.coarsen
  simp only [show i < i + 7 ∧ i + 7 ≤ ys.length from ⟨by omega, hle⟩, hext]
  refine ⟨_, rfl, rfl, ?_⟩
  rw [bar_eq_iff]; simp [hullInterval, l1MkSeg_range]; omega

private theorem l1Up_first4_Z1 {up : List (Seg Nat)} {s0 s1 s2 s3 s4 : Seg Nat}
    (hs0 : up[0]? = some s0) (hd0 : s0.dir = .down) (hr0 : s0.range = ⟨10, 50, by omega⟩)
    (hs1 : up[1]? = some s1) (hd1 : s1.dir = .up) (hr1 : s1.range = ⟨10, 60, by omega⟩)
    (hs2 : up[2]? = some s2) (hd2 : s2.dir = .down) (hr2 : s2.range = ⟨20, 60, by omega⟩)
    (hs3 : up[3]? = some s3) (hd3 : s3.dir = .up) (hr3 : s3.range = ⟨20, 120, by omega⟩)
    (hs4 : up[4]? = some s4) (hd4 : s4.dir = .down) (hr4 : s4.range = ⟨110, 220, by omega⟩) :
    ∃ z3 z4 : Center Nat,
      Center.window? up 0 3 = some z3 ∧
      Center.window? up 0 4 = some z4 ∧
      z4.core = ⟨20, 50, by omega⟩ ∧
      z4.zZone.hull = ⟨10, 60, by omega⟩ ∧
      firstSeedFrom up 0 = some 0 ∧
      z3.extendsWith s3 ∧
      ¬ z4.extendsWith s4 ∧
      z4.departureIndex? .up up = some 3 := by
  have hl4 : 4 < up.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hs4; cases hs4
  have hext3 : up.extract 0 3 = [s0, s1, s2] := extract_of_getElem?_three hs0 hs1 hs2
  have hext4 : up.extract 0 4 = [s0, s1, s2, s3] := extract_of_getElem?_four hs0 hs1 hs2 hs3
  have hk : (seedBounds s0 s1 s2).1 ≤ (seedBounds s0 s1 s2).2 := by
    simp [seedBounds, hr0, hr1, hr2]
  let z3 : Center Nat := ⟨0, s0, s1, s2, [], hk, by simp⟩
  have hz3 : Center.window? up 0 3 = some z3 := by
    unfold Center.window?
    simp only [z3, show ¬ (3 > up.length) from by omega, ↓reduceIte, hext3, hk, ↓reduceDIte,
      List.not_mem_nil, false_implies, implies_true]
  have hz3_core : z3.core = ⟨20, 50, by omega⟩ := by
    rw [bar_eq_iff]; simp [z3, Center.core, seedBounds, hr0, hr1, hr2]
  have he4 : ∀ s ∈ [s3], overlaps ⟨_, _, hk⟩ s.range := by
    simp [overlaps, seedBounds, hr0, hr1, hr2, hr3]
  let z4 : Center Nat := ⟨0, s0, s1, s2, [s3], hk, he4⟩
  have hz4 : Center.window? up 0 4 = some z4 := by
    unfold Center.window?
    simp only [show ¬ (4 > up.length) from by omega, ↓reduceIte, hext4, hk, ↓reduceDIte]
    rw [dite_eq_left_of_eq_true (eq_true he4)]
  have hz4_core : z4.core = ⟨20, 50, by omega⟩ := by
    rw [bar_eq_iff]; simp [z4, Center.core, seedBounds, hr0, hr1, hr2]
  have hz4_zz : z4.zZone.hull = ⟨10, 60, by omega⟩ := by
    rw [bar_eq_iff]
    simp [z4, Center.zZone, Center.zSegs, Center.cover, Center.core,
      seedBounds, hd0, hd1, hd2, hd3, hr0, hr1, hr2]
  have hz4_st : z4.start = 0 := rfl
  have hz4_sp : z4.stop = 4 := by simp [z4, Center.stop, Center.cover]
  have hz4_cov : z4.cover = up.extract 0 4 := by rw [hext4]; rfl
  have hseed : firstSeedFrom up 0 = some 0 := by
    unfold firstSeedFrom
    cases hlen : up.length with
    | zero => omega
    | succ d => simp [List.range_succ_eq_map, List.map_cons, hz3]
  have hz3_ext : z3.extendsWith s3 := by simp [Center.extendsWith, overlaps, hz3_core, hr3]
  have hz4_not_ext : ¬ z4.extendsWith s4 := by
    simp only [Center.extendsWith, overlaps, hz4_core, hr4]; omega
  have hdep : z4.departureIndex? .up up = some 3 := by
    have hsh3 : z4.thirdShapeAt .up up 3 = true := by
      unfold Center.thirdShapeAt
      rw [hz4_st, hz4_sp, hz4_cov, decide_eq_true_eq.mpr rfl, hs3, hs4]
      simp [Center.thirdBuyEvent, Center.leavesUp, strictAbove, hz4_core, hr3, hd4, hr4]
    have hfirst : z4.firstShapeIndex? .up up = some 3 := by
      unfold Center.firstShapeIndex?
      rw [hz4_sp]
      simp [hsh3]
    unfold Center.departureIndex?
    simp [Center.thirdAt, hz4_st, hz4_sp, hfirst]
  exact ⟨z3, z4, hz3, hz4, hz4_core, hz4_zz, hseed, hz3_ext, hz4_not_ext, hdep⟩

private theorem window?_none_of_disjoint_02 {up : List (Seg Nat)} {s : Nat}
    {a c : Seg Nat} (ha : up[s]? = some a) (hc : up[s + 2]? = some c)
    (hdisj : a.range.hi < c.range.lo) :
    Center.window? up s (s + 3) = none := by
  by_cases hlen : s + 3 > up.length
  · unfold Center.window?; simp [hlen]
  · have hb : ∃ b, up[s + 1]? = some b := by
      rw [List.getElem?_eq_getElem (by omega)]; exact ⟨_, rfl⟩
    obtain ⟨b, hb⟩ := hb
    have hext : up.extract s (s + 3) = [a, b, c] := extract_of_getElem?_three ha hb hc
    unfold Center.window?
    simp only [hlen, ↓reduceIte, hext]
    have hnk : ¬ (seedBounds a b c).1 ≤ (seedBounds a b c).2 := by
      simp only [seedBounds]; omega
    simp [hnk]

private theorem l1Up_xs_walkRow {up : List (Seg Nat)} {K : Nat} (hK : 3 ≤ K)
    (hlen : up.length = 4 + K)
    (h0 : ∃ s, up[0]? = some s ∧ s.dir = .down ∧ s.range = ⟨10, 50, by omega⟩)
    (h1 : ∃ s, up[1]? = some s ∧ s.dir = .up ∧ s.range = ⟨10, 60, by omega⟩)
    (h2 : ∃ s, up[2]? = some s ∧ s.dir = .down ∧ s.range = ⟨20, 60, by omega⟩)
    (h3 : ∃ s, up[3]? = some s ∧ s.dir = .up ∧ s.range = ⟨20, 120, by omega⟩)
    (hst : ∀ r < K, ∃ s, up[4 + r]? = some s ∧ s.dir = .down ∧
      s.range = ⟨100 * (r + 1) + 10, 100 * (r + 1) + 120, by omega⟩) :
    walkRow R0 1 up [] 0 = [4] := by
  obtain ⟨s0, hs0, hd0, hr0⟩ := h0
  obtain ⟨s1, hs1, hd1, hr1⟩ := h1
  obtain ⟨s2, hs2, hd2, hr2⟩ := h2
  obtain ⟨s3, hs3, hd3, hr3⟩ := h3
  obtain ⟨s4, hs4, hd4, hr4⟩ := hst 0 (by omega)
  obtain ⟨z3, z4, hz3, hz4, _, _, hseed, hz3_ext, hz4_not_ext, _⟩ :=
    l1Up_first4_Z1 hs0 hd0 hr0 hs1 hd1 hr1 hs2 hd2 hr2 hs3 hd3 hr3 hs4 hd4 (by simpa using hr4)
  have hno_seed_from4 : ∀ (pref : List (Seg Nat)), pref <+: up →
      ∀ s ≥ 4, Center.window? pref s (s + 3) = none := by
    intro pref hpre s hs
    by_cases hlt : s + 3 ≤ pref.length
    · have hlen_up : s + 3 ≤ up.length := Nat.le_trans hlt hpre.length_le
      obtain ⟨sa, hsa, _, hra⟩ := hst (s - 4) (by omega)
      obtain ⟨sc, hsc, _, hrc⟩ := hst (s - 2) (by omega)
      have hsa' : pref[s]? = some sa := by
        rw [getElem?_of_prefix hpre (i := s) (by omega), show s = 4 + (s - 4) from by omega, hsa]
      have hsc' : pref[s + 2]? = some sc := by
        rw [getElem?_of_prefix hpre (i := s + 2) (by omega), show s + 2 = 4 + (s - 2) from by omega, hsc]
      exact window?_none_of_disjoint_02 hsa' hsc' (by rw [hra, hrc]; dsimp; omega)
    · unfold Center.window?; simp [show s + 3 > pref.length from by omega]
  have hfs4_none : ∀ (pref : List (Seg Nat)), pref <+: up →
      ∀ start ≥ 4, firstSeedFrom pref start = none := by
    intro pref hpre start hstart
    unfold firstSeedFrom
    rw [List.find?_eq_none]
    intro n hn
    simp only [List.mem_map, List.mem_range] at hn
    obtain ⟨d, _, rfl⟩ := hn
    rw [hno_seed_from4 pref hpre (start + d) (by omega)]
    simp
  have hno_pull : ∀ j, earlyTimingPullback up 0 j = false := by
    intro j
    rw [Bool.eq_false_iff]; intro hpb
    obtain ⟨_, _, k, n, _, _, _, hfs, _, hk3, _, _, _⟩ := earlyTimingPullback_elim hpb
    rw [hfs4_none (up.take j) (List.take_prefix j up) (k + 1) (by omega)] at hfs
    cases hfs
  have hclass4 : carryClass CarryNineParams.default up [] 0 4 = some 0 := by
    rw [carryClass_default_of_seed hseed]
    simp [show ¬ (4 > up.length) from by omega, hno_pull, hz4, hs4, hz4_not_ext]
  have hclass_ne : ∀ j, j ≠ 4 → carryClass CarryNineParams.default up [] 0 j = none := by
    intro j hne
    rw [carryClass_default_of_seed hseed]
    by_cases hbd : j > up.length ∨ j < 3
    · rcases hbd with h1 | h2
      · simp [h1]
      · simp [h2]
    · have hcap : Center.window? up 0 9 = none :=
        window?_none_of_not_extendsWith hz4 hs4 hz4_not_ext (by omega)
      simp only [show ¬ (j > up.length) from by omega, show ¬ (j < 0 + 3) from by omega,
        decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hcap,
        Option.isSome_none, Bool.and_false, hno_pull, Bool.false_and]
      by_cases h9 : 9 ≤ j
      · simp [h9]
      · simp only [h9, ↓reduceIte]
        by_cases hj3 : j = 3
        · subst hj3; simp [hz3, hs3, hz3_ext]
        · have hj5 : 5 ≤ j := by omega
          rw [window?_none_of_not_extendsWith hz4 hs4 hz4_not_ext hj5]
  have hw0 : winners R0 1 up [] 0 = [4] :=
    winners_eq_singleton_of_unique 1 up [] 0 4 0 (by omega) (by omega)
      (by simp [carryScore, hclass4]) (fun j hne => by simp [carryScore, hclass_ne j hne])
  have hw4 : winners R0 1 up [0] 4 = [] := by
    have he4 : R0.ends 1 up [0] 4 = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro q hq
      have ⟨_, _, hsc⟩ := (mem_ends_iff 1 up [0] 4 q.1 q.2).mp hq
      have hc : carryClass CarryNineParams.default up [0] 4 q.1 = none := by
        unfold carryClass
        simp [carryStart, carrySeed?, CarryNineParams.default,
          hfs4_none up (List.prefix_refl up) 4 (le_refl 4)]
      simp [carryScore, hc] at hsc
    simp [winners, he4]
  rw [walkRow, hw0]; dsimp only
  rw [walkRow, hw4]

private theorem l1Up_ys_walkRow {up : List (Seg Nat)} {K : Nat} (hK : 3 ≤ K)
    (hlen : up.length = 4 + K)
    (h0 : ∃ s, up[0]? = some s ∧ s.dir = .down ∧ s.range = ⟨10, 50, by omega⟩)
    (h1 : ∃ s, up[1]? = some s ∧ s.dir = .up ∧ s.range = ⟨10, 60, by omega⟩)
    (h2 : ∃ s, up[2]? = some s ∧ s.dir = .down ∧ s.range = ⟨20, 60, by omega⟩)
    (h3 : ∃ s, up[3]? = some s ∧ s.dir = .up ∧ s.range = ⟨20, 120, by omega⟩)
    (hst : ∀ r < K - 1, ∃ s, up[4 + r]? = some s ∧ s.dir = .down ∧
      s.range = ⟨100 * (r + 1) + 10, 100 * (r + 1) + 120, by omega⟩)
    (hlast : ∃ s, up[3 + K]? = some s ∧ s.dir = .down ∧
      s.range = ⟨30, 100 * K + 120, by omega⟩) :
    walkRow R0 1 up [] 0 = [4 + K] := by
  obtain ⟨s0, hs0, hd0, hr0⟩ := h0
  obtain ⟨s1, hs1, hd1, hr1⟩ := h1
  obtain ⟨s2, hs2, hd2, hr2⟩ := h2
  obtain ⟨s3, hs3, hd3, hr3⟩ := h3
  obtain ⟨s4, hs4, hd4, hr4⟩ := hst 0 (by omega)
  obtain ⟨_, z4, _, hz4, hz4_core, hz4_zz, hseed, _, hz4_not_ext, hdep⟩ :=
    l1Up_first4_Z1 hs0 hd0 hr0 hs1 hd1 hr1 hs2 hd2 hr2 hs3 hd3 hr3 hs4 hd4 (by simpa using hr4)
  have hno_seed_mid : ∀ (pref : List (Seg Nat)), pref <+: up →
      ∀ s, 4 ≤ s → s + 2 < 3 + K → Center.window? pref s (s + 3) = none := by
    intro pref hpre s hs1' hs2'
    by_cases hlt : s + 3 ≤ pref.length
    · obtain ⟨sa, hsa, _, hra⟩ := hst (s - 4) (by omega)
      obtain ⟨sc, hsc, _, hrc⟩ := hst (s - 2) (by omega)
      have hsa' : pref[s]? = some sa := by
        rw [getElem?_of_prefix hpre (i := s) (by omega), show s = 4 + (s - 4) from by omega, hsa]
      have hsc' : pref[s + 2]? = some sc := by
        rw [getElem?_of_prefix hpre (i := s + 2) (by omega), show s + 2 = 4 + (s - 2) from by omega, hsc]
      exact window?_none_of_disjoint_02 hsa' hsc' (by rw [hra, hrc]; dsimp; omega)
    · unfold Center.window?; simp [show s + 3 > pref.length from by omega]
  obtain ⟨sA, hsA, hdA, hrA⟩ := hst (K - 3) (by omega)
  obtain ⟨sB, hsB, hdB, hrB⟩ := hst (K - 2) (by omega)
  obtain ⟨sC, hsC, hdC, hrC⟩ := hlast
  have hsA' : up[K + 1]? = some sA := by rw [show K + 1 = 4 + (K - 3) from by omega]; exact hsA
  have hsB' : up[K + 2]? = some sB := by rw [show K + 2 = 4 + (K - 2) from by omega]; exact hsB
  have hsC' : up[K + 3]? = some sC := by rw [show K + 3 = 3 + K from by omega]; exact hsC
  have hN1 : ∃ n1 : Center Nat,
      Center.window? up (K + 1) (4 + K) = some n1 ∧
      n1.core = ⟨100 * (K - 1) + 10, 100 * (K - 1) + 20, by omega⟩ ∧
      n1.zZone.hull = ⟨30, 100 * K + 120, by omega⟩ ∧
      n1.cover.length = 3 := by
    have hext : up.extract (K + 1) (4 + K) = [sA, sB, sC] := by
      simpa [show 4 + K = (K + 1) + 3 from by omega] using
        extract_of_getElem?_three hsA' hsB' hsC'
    have hk : (seedBounds sA sB sC).1 ≤ (seedBounds sA sB sC).2 := by
      simp [seedBounds, hrA, hrB, hrC]; omega
    let n1 : Center Nat := ⟨K + 1, sA, sB, sC, [], hk, by simp⟩
    refine ⟨n1, ?_, ?_, ?_, rfl⟩
    · unfold Center.window?
      simp only [n1, show ¬ (4 + K > up.length) from by omega, ↓reduceIte, hext, hk, ↓reduceDIte,
        List.not_mem_nil, false_implies, implies_true]
    · rw [bar_eq_iff]; simp only [n1, Center.core, seedBounds, hrA, hrB, hrC]; omega
    · rw [bar_eq_iff]
      simp [n1, Center.zZone, Center.zSegs, Center.cover, Center.core, seedBounds,
        hdA, hdB, hdC, hrA, hrB, hrC]
      omega
  obtain ⟨n1, hn1, hn1_core, hn1_zz, hn1_len⟩ := hN1
  have hfs_up4 : firstSeedFrom up 4 = some (K + 1) := by
    unfold firstSeedFrom
    have hsub : up.length - 4 = K := by omega
    rw [hsub, List.find?_eq_some_iff_append]
    refine ⟨by simp [show K + 1 + 3 = 4 + K from by omega, hn1],
      (List.range (K - 3)).map (4 + ·),
      (List.range 2).map (fun t => 4 + (K - 2 + t)), ?_, ?_⟩
    · apply List.ext_getElem
      · simp; omega
      · intro idx hi1 hi2
        have hidxK : idx < K := by simpa using hi1
        by_cases h1' : idx < K - 3
        · simp [List.getElem_append_left, h1']
        · by_cases h2' : idx = K - 3
          · subst h2'; simp; omega
          · have hge : ((List.range (K - 3)).map (4 + ·)).length ≤ idx := by simp; omega
            rw [List.getElem_append_right hge]
            have hlen_l : ((List.range (K - 3)).map (4 + ·)).length = K - 3 := by simp
            have hdiff : idx - ((List.range (K - 3)).map (4 + ·)).length = (idx - (K - 3) - 1) + 1 := by
              rw [hlen_l]; omega
            simp only [hdiff, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
            omega
    · intro n hn
      simp only [List.mem_map, List.mem_range] at hn
      obtain ⟨d, hd, rfl⟩ := hn
      rw [hno_seed_mid up (List.prefix_refl up) (4 + d) (by omega) (by omega)]
      simp
  have hexp : expandsWith z4 n1 = true := by
    unfold expandsWith relPos
    have hc1 : z4.zZone.core = ⟨20, 50, by omega⟩ := (zZone_core_eq z4).trans hz4_core
    have hc2 : n1.zZone.core = ⟨100 * (K - 1) + 10, 100 * (K - 1) + 20, by omega⟩ :=
      (zZone_core_eq n1).trans hn1_core
    have hup : z4.zZone.core.hi < n1.zZone.core.lo := by rw [hc1, hc2]; dsimp; omega
    have hngu : ¬ gapUp z4.zZone.hull n1.zZone.hull := by
      simp only [gapUp, hz4_zz, hn1_zz]; omega
    have hngd : ¬ gapDown z4.zZone.hull n1.zZone.hull := by
      unfold gapDown; rw [hz4_zz, hn1_zz]; change ¬ (100 * K + 120 < 10); omega
    simp [hup, hngu, hngd]
  have hpb_full : earlyTimingPullback up 0 (4 + K) = true := by
    unfold earlyTimingPullback
    rw [List.take_of_length_le (by omega)]
    simp only [List.any_eq_true, List.mem_range]
    refine ⟨1, by omega, ?_⟩
    rw [show 0 + 3 + 1 = 4 from rfl, hz4]; dsimp only
    rw [hdep]
    change (firstSeedFrom up 4).any _ = true
    rw [hfs_up4]
    simp only [Option.any_some, hn1, hn1_len, hexp]
    rfl
  have hblk_full : blockExtWithin 9 (up.extract 0 (4 + K)) = true := by
    have htake : up.take (4 + K) = up := List.take_of_length_le (by omega)
    have hext_eq : up.extract 0 (4 + K) = up := by
      simp [List.extract_eq_take_drop, htake]
    rw [hext_eq]
    unfold blockExtWithin
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro s hs
    by_cases hs4' : s < 4
    · rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl
      · have h5n : Center.window? up 0 5 = none :=
          window?_none_of_not_extendsWith hz4 hs4 hz4_not_ext (by omega)
        by_contra hgt
        have h5s := (extRun_ge_iff_window?_isSome (xs := up) (s := 0) (k := 5) (by omega)).mp (by omega)
        simp [h5n] at h5s
      · have h14 : Center.window? up 1 5 = none := by
          unfold Center.window?
          simp only [show ¬ (5 > up.length) from by omega, ↓reduceIte,
            extract_of_getElem?_four hs1 hs2 hs3 hs4]
          by_cases hk : (seedBounds s1 s2 s3).1 ≤ (seedBounds s1 s2 s3).2
          · have hne : ¬ ∀ x ∈ [s4], overlaps ⟨_, _, hk⟩ x.range := by
              simp only [List.mem_singleton, forall_eq, overlaps, seedBounds, hr1, hr2, hr3, hr4]
              omega
            simp only [hk, hne, ↓reduceDIte]
          · simp only [hk, ↓reduceDIte]
        by_contra hgt
        have h4s := (extRun_ge_iff_window?_isSome (xs := up) (s := 1) (k := 4) (by omega)).mp (by omega)
        simp [h14] at h4s
      · have h23 : Center.window? up 2 5 = none :=
          window?_none_of_disjoint_02 hs2 hs4 (by rw [hr2, hr4]; dsimp; omega)
        by_contra hgt
        have h3s := (extRun_ge_iff_window?_isSome (xs := up) (s := 2) (k := 3) (by omega)).mp (by omega)
        simp [h23] at h3s
      · obtain ⟨s5, hs5, _, hr5⟩ := hst 1 (by omega)
        have h33 : Center.window? up 3 6 = none :=
          window?_none_of_disjoint_02 hs3 hs5 (by rw [hr3, hr5]; dsimp; omega)
        by_contra hgt
        have h3s := (extRun_ge_iff_window?_isSome (xs := up) (s := 3) (k := 3) (by omega)).mp (by omega)
        simp [h33] at h3s
    · by_cases hmid : s + 2 < 3 + K
      · have h3n := hno_seed_mid up (List.prefix_refl up) s (by omega) hmid
        by_contra hgt
        have h3s := (extRun_ge_iff_window?_isSome (xs := up) (s := s) (k := 3) (by omega)).mp (by omega)
        simp [h3n] at h3s
      · have hle := extRun_le_sub_len up s
        omega
  have hclass_full : carryClass CarryNineParams.default up [] 0 (4 + K) = some 1 := by
    rw [carryClass_default_of_seed hseed]
    have hcap : Center.window? up 0 9 = none :=
      window?_none_of_not_extendsWith hz4 hs4 hz4_not_ext (by omega)
    simp only [show ¬ (4 + K > up.length) from by omega, show ¬ (4 + K < 0 + 3) from by omega,
      decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hcap,
      Option.isSome_none, Bool.and_false, hpb_full, hblk_full, Bool.and_self]
  have hno_early : ∀ j < 4 + K, carryClass CarryNineParams.default up [] 0 j ≠ some 1 := by
    intro j hj
    have hpb_f : earlyTimingPullback up 0 j = false := by
      rw [Bool.eq_false_iff]; intro hpb
      obtain ⟨_, _, k, n, _, _, _, hfs, _, hk3, hkn, hnj, _⟩ := earlyTimingPullback_elim hpb
      have hnspec := firstSeedFrom_ge_and_isSome hfs
      have hnone := hno_seed_mid (up.take j) (List.take_prefix j up) n (by omega) (by omega)
      rw [hnone] at hnspec
      simp at hnspec
    rw [carryClass_default_of_seed hseed]
    by_cases hbd : j > up.length ∨ j < 3
    · rcases hbd with h1 | h2
      · simp [h1]
      · simp [h2]
    · have hcap : Center.window? up 0 9 = none :=
        window?_none_of_not_extendsWith hz4 hs4 hz4_not_ext (by omega)
      simp only [show ¬ (j > up.length) from by omega, show ¬ (j < 0 + 3) from by omega,
        decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hcap,
        Option.isSome_none, Bool.and_false, hpb_f, Bool.false_and]
      by_cases h9 : 9 ≤ j
      · simp [h9]
      · simp only [h9, ↓reduceIte]
        cases Center.window? up 0 j with
        | none => simp
        | some z =>
          cases up[j]? with
          | none => simp
          | some s =>
            by_cases hext : ¬ z.extendsWith s <;> simp [hext]
  have hscore_full : carryScore CarryNineParams.default up [] 0 (4 + K) = some 2 := by
    unfold carryScore
    rw [hclass_full]
    have hnone : (List.range (4 + K)).any
        (fun t => carryClass CarryNineParams.default up [] 0 t == some 1) = false := by
      rw [Bool.eq_false_iff]
      intro h
      simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at h
      obtain ⟨t, ht, h1t⟩ := h
      exact hno_early t ht h1t
    rw [hnone]; rfl
  have hw0 : winners R0 1 up [] 0 = [4 + K] := by
    refine winners_eq_singleton_of_score_two 1 up [] 0 (4 + K) (by omega) (by omega) hscore_full ?_
    intro j sc hne hs
    by_cases hlt : j < 4 + K
    · unfold carryScore at hs
      cases hc : carryClass CarryNineParams.default up [] 0 j with
      | none => simp [hc] at hs
      | some c =>
        cases c with
        | zero => simp [hc] at hs; omega
        | succ c' =>
          cases c' with
          | zero => exact absurd hc (hno_early j hlt)
          | succ _ => simp [hc] at hs
    · have hgt : j > up.length := by omega
      unfold carryScore at hs
      rw [carryClass_default_of_seed hseed] at hs
      simp [hgt] at hs
  rw [walkRow, hw0]; dsimp only
  rw [walkRow]
  have hw_end : winners R0 1 up [0] (4 + K) = [] := by
    have he : R0.ends 1 up [0] (4 + K) = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro q hq
      have ⟨hgt, hle, _⟩ := (mem_ends_iff 1 up [0] (4 + K) q.1 q.2).mp hq
      omega
    simp [winners, he]
  rw [hw_end]

/-! ### 五、组装 `canonicalCuts[1]?` 并完成否证 -/

private theorem l1Pre_coarsen_first4 {xs : List (Seg Nat)} (hpre : l1Pre13Segs <+: xs) :
    BlockRule.coarsen xs 0 3 .firstSegment = some (l1MkSeg .down 10 50 (by omega)) ∧
    BlockRule.coarsen xs 3 6 .firstSegment = some (l1MkSeg .up 10 60 (by omega)) ∧
    BlockRule.coarsen xs 6 9 .firstSegment = some (l1MkSeg .down 20 60 (by omega)) ∧
    BlockRule.coarsen xs 9 12 .firstSegment = some (l1MkSeg .up 20 120 (by omega)) := by
  have h12 : 12 ≤ l1Pre13Segs.length := by decide
  rw [← coarsen_of_prefix hpre .firstSegment (by omega : 3 ≤ l1Pre13Segs.length),
      ← coarsen_of_prefix hpre .firstSegment (by omega : 6 ≤ l1Pre13Segs.length),
      ← coarsen_of_prefix hpre .firstSegment (by omega : 9 ≤ l1Pre13Segs.length),
      ← coarsen_of_prefix hpre .firstSegment h12]
  decide +kernel

private theorem l1Xs_canonicalCuts_row1 (K : Nat) (hK : 3 ≤ K) :
    (canonicalCuts R0 .firstSegment (l1XsZigzag K).toAltSeq)[1]? = some [0, 12] := by
  set base := (l1XsZigzag K).toAltSeq with hbase
  have hlen_base : base.items.length = 13 + 4 * K := l1XsSegs_length K
  have hrow0 : walkRow R0 0 base.items [] 0 =
      3 :: 6 :: 9 :: 12 :: (List.range K).map (fun t => 16 + 4 * t) := l1Xs_walkRow0 K (by omega)
  have hraw0_mem : ∀ a ∈ (0 :: walkRow R0 0 base.items [] 0), a ≤ base.items.length := by
    rw [hrow0]
    intro a ha
    simp only [List.mem_cons, List.mem_map, List.mem_range] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | ⟨t, ht, rfl⟩ <;> omega
  have hraw0_eq : (0 :: walkRow R0 0 base.items [] 0).map
      (fun idx => (Stage.bottom base).raw[idx]?.getD 0) =
      0 :: 3 :: 6 :: 9 :: 12 :: (List.range K).map (fun t => 16 + 4 * t) := by
    rw [bottom_map_raw base hraw0_mem, hrow0]
  have hgood0 : Good base.items.length (Stage.bottom base) := good_bottom base
  have hgeom0 := walkRow_geometry carry_det 0 base.items .firstSegment (past := []) (i := 0) (by omega)
  rw [hrow0] at hgeom0
  obtain ⟨bs0, hmapM0, hasc0, hgood1, hbs0_len⟩ :=
    ascend_chain .firstSegment hgood0 hgeom0.1 hgeom0.2
  set tail0 : List Nat := (List.range K).map (fun t => 16 + 4 * t)
  set cuts0 : List Nat := 0 :: 3 :: 6 :: 9 :: 12 :: tail0
  set up0 : Stage Nat := ⟨bs0, cuts0.map (fun idx => (Stage.bottom base).raw[idx]?.getD 0)⟩
  have hup0_raw : up0.raw = cuts0 := by simpa [up0, cuts0, tail0, hrow0] using hraw0_eq
  have hup0_len : up0.items.length = 4 + K := by
    change bs0.length = 4 + K; rw [hbs0_len]; simp [tail0]; omega
  have hup0_get : ∀ idx < 4 + K,
      BlockRule.coarsen base.items (cuts0[idx]?.getD 0) (cuts0[idx + 1]?.getD 0) .firstSegment =
      up0.items[idx]? := by
    intro idx hidx
    have hclen : cuts0.length = 5 + K := by simp [cuts0, tail0]; omega
    have hlt_zip : idx < (cuts0.zip (3 :: 6 :: 9 :: 12 :: tail0)).length := by
      simp [cuts0, tail0]; omega
    have h1 := mapM_getElem?_some hmapM0 idx hlt_zip
    have he1 : (cuts0.zip (3 :: 6 :: 9 :: 12 :: tail0))[idx].1 = cuts0[idx]?.getD 0 := by
      rw [List.getElem_zip, List.getElem?_eq_getElem (by omega : idx < cuts0.length)]; rfl
    have he2 : (cuts0.zip (3 :: 6 :: 9 :: 12 :: tail0))[idx].2 = cuts0[idx + 1]?.getD 0 := by
      rw [List.getElem_zip, List.getElem?_eq_getElem (by omega : idx + 1 < cuts0.length)]; rfl
    change BlockRule.coarsen base.items (cuts0.zip (3 :: 6 :: 9 :: 12 :: tail0))[idx].1
      (cuts0.zip (3 :: 6 :: 9 :: 12 :: tail0))[idx].2 .firstSegment = up0.items[idx]? at h1
    rw [he1, he2] at h1
    exact h1
  have hco04 := l1Pre_coarsen_first4 (l1Pre13_prefix_xsSegs K (by omega))
  have hup_0 : ∃ s, up0.items[0]? = some s ∧ s.dir = .down ∧ s.range = ⟨10, 50, by omega⟩ :=
    ⟨l1MkSeg .down 10 50 (by omega), (hup0_get 0 (by omega)).symm.trans hco04.1, rfl, rfl⟩
  have hup_1 : ∃ s, up0.items[1]? = some s ∧ s.dir = .up ∧ s.range = ⟨10, 60, by omega⟩ :=
    ⟨l1MkSeg .up 10 60 (by omega), (hup0_get 1 (by omega)).symm.trans hco04.2.1, rfl, rfl⟩
  have hup_2 : ∃ s, up0.items[2]? = some s ∧ s.dir = .down ∧ s.range = ⟨20, 60, by omega⟩ :=
    ⟨l1MkSeg .down 20 60 (by omega), (hup0_get 2 (by omega)).symm.trans hco04.2.2.1, rfl, rfl⟩
  have hup_3 : ∃ s, up0.items[3]? = some s ∧ s.dir = .up ∧ s.range = ⟨20, 120, by omega⟩ :=
    ⟨l1MkSeg .up 20 120 (by omega), (hup0_get 3 (by omega)).symm.trans hco04.2.2.2, rfl, rfl⟩
  have hup_st : ∀ r < K, ∃ s, up0.items[4 + r]? = some s ∧ s.dir = .down ∧
      s.range = ⟨100 * (r + 1) + 10, 100 * (r + 1) + 120, by omega⟩ := by
    intro r hr
    have h := hup0_get (4 + r) (by omega)
    have hlo : cuts0[4 + r]?.getD 0 = 12 + 4 * r := by
      cases r with
      | zero => rfl
      | succ r' =>
        have hstep : cuts0[4 + (r' + 1)]? = tail0[r']? := by
          rw [show 4 + (r' + 1) = 5 + r' from by omega]; exact getElem?_five_cons 0 3 6 9 12 tail0 r'
        rw [hstep]; simp only [tail0]
        rw [List.getElem?_map, List.getElem?_range (by omega)]; simp; omega
    have hhi : cuts0[4 + r + 1]?.getD 0 = 16 + 4 * r := by
      have hstep : cuts0[4 + r + 1]? = tail0[r]? := by
        rw [show 4 + r + 1 = 5 + r from by omega]; exact getElem?_five_cons 0 3 6 9 12 tail0 r
      rw [hstep]; simp only [tail0]
      rw [List.getElem?_map, List.getElem?_range hr]; simp
    rw [hlo, hhi] at h
    have hext_r : base.items.extract (12 + 4 * r) (12 + 4 * r + 4) =
        [ l1MkSeg .down (100 * (r + 1) + 10) (100 * (r + 1) + 20) (by omega)
        , l1MkSeg .up (100 * (r + 1) + 10) (100 * (r + 1) + 20) (by omega)
        , l1MkSeg .down (100 * (r + 1) + 10) (100 * (r + 1) + 20) (by omega)
        , l1MkSeg .up (100 * (r + 1) + 10) (100 * (r + 1) + 120) (by omega) ] := by
      rw [show 12 + 4 * r + 4 = 16 + 4 * r from by omega]
      exact extract_xsSegs_step K r hr
    obtain ⟨s, hs, hd, hrg⟩ := coarsen_step_block (H := 100 * (r + 1)) (i := 12 + 4 * r)
      (by rw [hlen_base]; omega) hext_r
    exact ⟨s, h.symm.trans (by simpa [show 12 + 4 * r + 4 = 16 + 4 * r from by omega] using hs), hd, hrg⟩
  have hrow1 : walkRow R0 1 up0.items [] 0 = [4] :=
    l1Up_xs_walkRow hK hup0_len hup_0 hup_1 hup_2 hup_3 hup_st
  have hgeom1 := walkRow_geometry carry_det 1 up0.items .firstSegment (past := []) (i := 0) (by omega)
  rw [hrow1] at hgeom1
  obtain ⟨bs1, _, hasc1, _, _⟩ := ascend_chain .firstSegment hgood1 hgeom1.1 hgeom1.2
  have hraw1 : ([0, 4]).map (fun idx => up0.raw[idx]?.getD 0) = [0, 12] := by
    rw [hup0_raw]; rfl
  unfold canonicalCuts
  rw [hlen_base, show 13 + 4 * K = (11 + 4 * K) + 2 from by omega]
  unfold canonicalCutsGo
  have hbi : (Stage.bottom base).items = base.items := rfl
  rw [hbi, hrow0]
  dsimp only
  rw [hasc0]
  simp only [List.getElem?_cons_succ]
  unfold canonicalCutsGo
  rw [hrow1]
  dsimp only
  rw [hasc1]
  simp [hraw1]

private theorem l1Ys_canonicalCuts_row1 (K : Nat) (hK : 3 ≤ K) :
    (canonicalCuts R0 .firstSegment (l1YsZigzag K).toAltSeq)[1]? = some [0, 15 + 4 * K] := by
  set base := (l1YsZigzag K).toAltSeq with hbase
  have hlen_base : base.items.length = 16 + 4 * K := l1YsSegs_length K
  have hrow0 : walkRow R0 0 base.items [] 0 =
      3 :: 6 :: 9 :: 12 :: ((List.range (K - 1)).map (fun t => 16 + 4 * t) ++ [15 + 4 * K]) :=
    l1Ys_walkRow0 K (by omega)
  have hraw0_mem : ∀ a ∈ (0 :: walkRow R0 0 base.items [] 0), a ≤ base.items.length := by
    rw [hrow0]
    intro a ha
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.not_mem_nil,
      or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | ⟨t, ht, rfl⟩ | rfl <;> omega
  have hraw0_eq : (0 :: walkRow R0 0 base.items [] 0).map
      (fun idx => (Stage.bottom base).raw[idx]?.getD 0) =
      0 :: 3 :: 6 :: 9 :: 12 :: ((List.range (K - 1)).map (fun t => 16 + 4 * t) ++ [15 + 4 * K]) := by
    rw [bottom_map_raw base hraw0_mem, hrow0]
  have hgood0 : Good base.items.length (Stage.bottom base) := good_bottom base
  have hgeom0 := walkRow_geometry carry_det 0 base.items .firstSegment (past := []) (i := 0) (by omega)
  rw [hrow0] at hgeom0
  obtain ⟨bs0, hmapM0, hasc0, hgood1, hbs0_len⟩ :=
    ascend_chain .firstSegment hgood0 hgeom0.1 hgeom0.2
  set tail0 : List Nat := (List.range (K - 1)).map (fun t => 16 + 4 * t) ++ [15 + 4 * K]
  set cuts0 : List Nat := 0 :: 3 :: 6 :: 9 :: 12 :: tail0
  set up0 : Stage Nat := ⟨bs0, cuts0.map (fun idx => (Stage.bottom base).raw[idx]?.getD 0)⟩
  have hup0_raw : up0.raw = cuts0 := by simpa [up0, cuts0, tail0, hrow0] using hraw0_eq
  have hup0_len : up0.items.length = 4 + K := by
    change bs0.length = 4 + K; rw [hbs0_len]; simp [tail0]; omega
  have hup0_get : ∀ idx < 4 + K,
      BlockRule.coarsen base.items (cuts0[idx]?.getD 0) (cuts0[idx + 1]?.getD 0) .firstSegment =
      up0.items[idx]? := by
    intro idx hidx
    have hclen : cuts0.length = 5 + K := by simp [cuts0, tail0]; omega
    have hlt_zip : idx < (cuts0.zip (3 :: 6 :: 9 :: 12 :: tail0)).length := by
      simp [cuts0, tail0]; omega
    have h1 := mapM_getElem?_some hmapM0 idx hlt_zip
    have he1 : (cuts0.zip (3 :: 6 :: 9 :: 12 :: tail0))[idx].1 = cuts0[idx]?.getD 0 := by
      rw [List.getElem_zip, List.getElem?_eq_getElem (by omega : idx < cuts0.length)]; rfl
    have he2 : (cuts0.zip (3 :: 6 :: 9 :: 12 :: tail0))[idx].2 = cuts0[idx + 1]?.getD 0 := by
      rw [List.getElem_zip, List.getElem?_eq_getElem (by omega : idx + 1 < cuts0.length)]; rfl
    change BlockRule.coarsen base.items (cuts0.zip (3 :: 6 :: 9 :: 12 :: tail0))[idx].1
      (cuts0.zip (3 :: 6 :: 9 :: 12 :: tail0))[idx].2 .firstSegment = up0.items[idx]? at h1
    rw [he1, he2] at h1
    exact h1
  have hco04 := l1Pre_coarsen_first4 (l1Pre13_prefix_ysSegs K (by omega))
  have hup_0 : ∃ s, up0.items[0]? = some s ∧ s.dir = .down ∧ s.range = ⟨10, 50, by omega⟩ :=
    ⟨l1MkSeg .down 10 50 (by omega), (hup0_get 0 (by omega)).symm.trans hco04.1, rfl, rfl⟩
  have hup_1 : ∃ s, up0.items[1]? = some s ∧ s.dir = .up ∧ s.range = ⟨10, 60, by omega⟩ :=
    ⟨l1MkSeg .up 10 60 (by omega), (hup0_get 1 (by omega)).symm.trans hco04.2.1, rfl, rfl⟩
  have hup_2 : ∃ s, up0.items[2]? = some s ∧ s.dir = .down ∧ s.range = ⟨20, 60, by omega⟩ :=
    ⟨l1MkSeg .down 20 60 (by omega), (hup0_get 2 (by omega)).symm.trans hco04.2.2.1, rfl, rfl⟩
  have hup_3 : ∃ s, up0.items[3]? = some s ∧ s.dir = .up ∧ s.range = ⟨20, 120, by omega⟩ :=
    ⟨l1MkSeg .up 20 120 (by omega), (hup0_get 3 (by omega)).symm.trans hco04.2.2.2, rfl, rfl⟩
  have hup_st : ∀ r < K - 1, ∃ s, up0.items[4 + r]? = some s ∧ s.dir = .down ∧
      s.range = ⟨100 * (r + 1) + 10, 100 * (r + 1) + 120, by omega⟩ := by
    intro r hr
    have h := hup0_get (4 + r) (by omega)
    have hlo : cuts0[4 + r]?.getD 0 = 12 + 4 * r := by
      cases r with
      | zero => rfl
      | succ r' =>
        have hstep : cuts0[4 + (r' + 1)]? = tail0[r']? := by
          rw [show 4 + (r' + 1) = 5 + r' from by omega]; exact getElem?_five_cons 0 3 6 9 12 tail0 r'
        rw [hstep]; simp only [tail0]
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_map,
          List.getElem?_range (by omega)]; simp; omega
    have hhi : cuts0[4 + r + 1]?.getD 0 = 16 + 4 * r := by
      have hstep : cuts0[4 + r + 1]? = tail0[r]? := by
        rw [show 4 + r + 1 = 5 + r from by omega]; exact getElem?_five_cons 0 3 6 9 12 tail0 r
      rw [hstep]; simp only [tail0]
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_map,
        List.getElem?_range hr]; simp
    rw [hlo, hhi] at h
    have hext_r : base.items.extract (12 + 4 * r) (12 + 4 * r + 4) =
        [ l1MkSeg .down (100 * (r + 1) + 10) (100 * (r + 1) + 20) (by omega)
        , l1MkSeg .up (100 * (r + 1) + 10) (100 * (r + 1) + 20) (by omega)
        , l1MkSeg .down (100 * (r + 1) + 10) (100 * (r + 1) + 20) (by omega)
        , l1MkSeg .up (100 * (r + 1) + 10) (100 * (r + 1) + 120) (by omega) ] := by
      rw [show 12 + 4 * r + 4 = 16 + 4 * r from by omega]
      exact extract_ysSegs_step K r (by omega)
    obtain ⟨s, hs, hd, hrg⟩ := coarsen_step_block (H := 100 * (r + 1)) (i := 12 + 4 * r)
      (by rw [hlen_base]; omega) hext_r
    exact ⟨s, h.symm.trans (by simpa [show 12 + 4 * r + 4 = 16 + 4 * r from by omega] using hs), hd, hrg⟩
  have hup_last : ∃ s, up0.items[3 + K]? = some s ∧ s.dir = .down ∧
      s.range = ⟨30, 100 * K + 120, by omega⟩ := by
    have h := hup0_get (3 + K) (by omega)
    have hlo : cuts0[3 + K]?.getD 0 = 12 + 4 * (K - 1) := by
      have hidx : cuts0[3 + K]? = tail0[K - 2]? := by
        rw [show 3 + K = 5 + (K - 2) from by omega]; exact getElem?_five_cons 0 3 6 9 12 tail0 (K - 2)
      rw [hidx]
      simp only [tail0]
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_map,
        List.getElem?_range (by omega)]; simp; omega
    have hhi : cuts0[3 + K + 1]?.getD 0 = 15 + 4 * K := by
      have hidx : cuts0[3 + K + 1]? = tail0[K - 1]? := by
        rw [show 3 + K + 1 = 5 + (K - 1) from by omega]; exact getElem?_five_cons 0 3 6 9 12 tail0 (K - 1)
      rw [hidx]
      simp only [tail0]
      rw [List.getElem?_append_right (by simp), List.length_map, List.length_range, Nat.sub_self]
      rfl
    rw [hlo, hhi] at h
    have hstep := ysSegs_getElem?_step K (K - 1) (by omega)
    have htail := ysSegs_getElem?_tail K
    have heq_s : ∀ a b : Nat, a = b → base.items[a]? = base.items[b]? := fun _ _ h => by rw [h]
    have hext7 : base.items.extract (12 + 4 * (K - 1)) (12 + 4 * (K - 1) + 7) =
        [ l1MkSeg .down (100 * K + 10) (100 * K + 20) (by omega)
        , l1MkSeg .up (100 * K + 10) (100 * K + 20) (by omega)
        , l1MkSeg .down (100 * K + 10) (100 * K + 20) (by omega)
        , l1MkSeg .up (100 * K + 10) (100 * K + 120) (by omega)
        , l1MkSeg .down (100 * K + 110) (100 * K + 120) (by omega)
        , l1MkSeg .up (100 * K + 110) (100 * K + 120) (by omega)
        , l1MkSeg .down 30 (100 * K + 120) (by omega) ] := by
      apply List.ext_getElem
      · rw [extract_length_eq, hlen_base]; simp; omega
      · intro r hr1 hr2
        have hr7 : r < 7 := by simpa using hr2
        have hget : (base.items.extract (12 + 4 * (K - 1)) (12 + 4 * (K - 1) + 7))[r]? =
            base.items[12 + 4 * (K - 1) + r]? := by
          rw [List.extract_eq_take_drop, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem hr1, hget]
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · change (l1YsSegs K)[12 + 4 * (K - 1)]? = _
          rw [hstep.1]; exact congrArg some (l1MkSeg_congr (by omega) (by omega))
        · rw [heq_s _ _ (by omega : 12 + 4 * (K - 1) + 1 = 13 + 4 * (K - 1))]
          change (l1YsSegs K)[13 + 4 * (K - 1)]? = _
          rw [hstep.2.1]; exact congrArg some (l1MkSeg_congr (by omega) (by omega))
        · rw [heq_s _ _ (by omega : 12 + 4 * (K - 1) + 2 = 14 + 4 * (K - 1))]
          change (l1YsSegs K)[14 + 4 * (K - 1)]? = _
          rw [hstep.2.2.1]; exact congrArg some (l1MkSeg_congr (by omega) (by omega))
        · rw [heq_s _ _ (by omega : 12 + 4 * (K - 1) + 3 = 15 + 4 * (K - 1))]
          change (l1YsSegs K)[15 + 4 * (K - 1)]? = _
          rw [hstep.2.2.2]; exact congrArg some (l1MkSeg_congr (by omega) (by omega))
        · rw [heq_s _ _ (by omega : 12 + 4 * (K - 1) + 4 = 12 + 4 * K)]
          change (l1YsSegs K)[12 + 4 * K]? = _
          rw [htail.1]; exact congrArg some (l1MkSeg_congr (by omega) (by omega))
        · rw [heq_s _ _ (by omega : 12 + 4 * (K - 1) + 5 = 13 + 4 * K)]
          change (l1YsSegs K)[13 + 4 * K]? = _
          rw [htail.2.1]; exact congrArg some (l1MkSeg_congr (by omega) (by omega))
        · rw [heq_s _ _ (by omega : 12 + 4 * (K - 1) + 6 = 14 + 4 * K)]
          change (l1YsSegs K)[14 + 4 * K]? = _
          rw [htail.2.2.1]; exact congrArg some (l1MkSeg_congr (by omega) (by omega))
    obtain ⟨s, hs, hd, hrg⟩ := coarsen_last_ys_block (H := 100 * K) (i := 12 + 4 * (K - 1))
      (by omega) (by rw [hlen_base]; omega) hext7
    exact ⟨s, h.symm.trans (by simpa [show 12 + 4 * (K - 1) + 7 = 15 + 4 * K from by omega] using hs),
      hd, hrg⟩
  have hrow1 : walkRow R0 1 up0.items [] 0 = [4 + K] :=
    l1Up_ys_walkRow hK hup0_len hup_0 hup_1 hup_2 hup_3 hup_st hup_last
  have hgeom1 := walkRow_geometry carry_det 1 up0.items .firstSegment (past := []) (i := 0) (by omega)
  rw [hrow1] at hgeom1
  obtain ⟨bs1, _, hasc1, _, _⟩ := ascend_chain .firstSegment hgood1 hgeom1.1 hgeom1.2
  have hraw1 : ([0, 4 + K]).map (fun idx => up0.raw[idx]?.getD 0) = [0, 15 + 4 * K] := by
    rw [hup0_raw]
    simp only [List.map_cons, List.map_nil, cuts0, List.getElem?_cons_zero, Option.getD_some]
    congr 1
    have hidx : (0 :: 3 :: 6 :: 9 :: 12 :: tail0)[4 + K]? = tail0[K - 1]? := by
      rw [show 4 + K = 5 + (K - 1) from by omega]; exact getElem?_five_cons 0 3 6 9 12 tail0 (K - 1)
    rw [hidx]
    simp only [tail0]
    rw [List.getElem?_append_right (by simp), List.length_map, List.length_range, Nat.sub_self]
    rfl
  unfold canonicalCuts
  rw [hlen_base, show 16 + 4 * K = (14 + 4 * K) + 2 from by omega]
  unfold canonicalCutsGo
  have hbi : (Stage.bottom base).items = base.items := rfl
  rw [hbi, hrow0]
  dsimp only
  rw [hasc0]
  simp only [List.getElem?_cons_succ]
  unfold canonicalCutsGo
  rw [hrow1]
  dsimp only
  rw [hasc1]
  simp [hraw1]

/-- **第 1 层延迟无界的参数反例族定理（供否证 `Layer1DelayBound`）**：
对任意 `K ≥ 3`，共端交替段列 `l1XsZigzag K`（长 `13 + 4K`）是 `l1YsZigzag K` 的前缀，
前缀第 1 层切点表为 `[0, 12]`，延长后第 1 层切点表改写为 `[0, 15 + 4K]`。 -/
theorem l1Staircase_delay_unbounded (K : Nat) (hK : 3 ≤ K) :
    (l1XsZigzag K).toAltSeq.items <+: (l1YsZigzag K).toAltSeq.items ∧
    (l1XsZigzag K).toAltSeq.items.length = 13 + 4 * K ∧
    (canonicalCuts (carryNineRule CarryNineParams.default) .firstSegment (l1XsZigzag K).toAltSeq)[1]? =
      some [0, 12] ∧
    (canonicalCuts (carryNineRule CarryNineParams.default) .firstSegment (l1YsZigzag K).toAltSeq)[1]? =
      some [0, 15 + 4 * K] :=
  ⟨l1XsSegs_prefix_l1YsSegs K, l1XsSegs_length K,
    l1Xs_canonicalCuts_row1 K hK, l1Ys_canonicalCuts_row1 K hK⟩

end

end ChanLab.Tower
