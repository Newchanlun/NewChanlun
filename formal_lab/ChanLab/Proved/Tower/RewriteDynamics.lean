module

public import ChanLab.Proved.Tower.SettledConfirm
import Chan.Proofs.CenterBasics
import Chan.Proofs.OrderIntervals

/-!
# 默认九段规则下切点改写的动力学（#2634 猜想第一批甲）

本模块围绕默认九段规则 `R := carryNineRule CarryNineParams.default` 证明切点改写的全部动力学规律，
成因逐层拆解为可读引理，所有结论均对任意起始位置 `i`、任意层深 `k`、任意既往切点表 `past` 成立：

1. **核心成因引理（任意段列 `List (Seg P)`，无需 `Zigzag`）**：
   - 唯一占优块尾要么已在原前缀上 `R.confirmed = true`（首个升级块或无更早升级的九段封顶块），
     要么是核延伸 3 至 8 段后脱核的未确认普通块且原前缀内无任何升级块；
   - 前缀延长 `xs <+: ys` 上，若块尾从 `j` 改写为 `j' ≠ j`，则改写只来自途径二
     `earlyTimingPullback` 与 `blockExtWithin 9`，必满足 `xs.length < j'`（从而 `j < j'`），
     且在 `ys` 上 `j'` 是首个升级块（`carryScore = some 2`），直接获原规则确认（`R.confirmed = true`）。
2. **猜想 1（改写只往后推，任意段列）**：
   - 单步版：`xs <+: ys` 时，首块尾既不会消失也不会提前（`j ≤ j'`），发生改写时必 `xs.length < j'`；
   - 整行版：`walkRow R k xs past i` 要么是 `walkRow R k ys past i` 的前缀，要么在首个不同下标上
     两边皆有切点且长序列切点严格更大（并超过 `xs.length`）。
3. **猜想 2（至多改写一次）**：
   - 单步与强形式（任意段列）：`xs <+: ys <+: zs` 上一旦改写（`j' ≠ j`），`ys` 上块尾 `j'`
     即首个升级块且 `R.confirmed = true`，因此在 `zs` 上恒保持为 `j'`；
   - 整行固定前缀版（任意段列）与整行按切点下标版（`Zigzag` 无条件成立，由非末块冻结定理导出）。
4. **`Zigzag` 局部几何、非末块冻结与猜想 3（确认延迟精确上界 `N = 10`）**：
   - 共端交替段列上每连续 4 段必在前两位之一成核；
   - 有前导段的 3 段脱核普通块在 `Zigzag` 上同样永不被改写；
   - 块长不少于 4 段的脱核前枢，在 `Zigzag` 上第三类离开必唯一落在 `j - 1`，从而首个后枢起点
     `n ∈ {j, j + 1}`，由后枢窗口不超过 9 段推出任何改写目标 `j' ≤ j + 10`；
   - 非末块冻结定理：`Zigzag` 上 `walkRow` 去掉最后一个切点的前缀 `(walkRow ...).dropLast`
     在任意一般段列延长上永不被改写；
   - 猜想 3 单步版与整行版：只要 `c + 10 ≤ xs.length`，切点 `c` 在任意一般段列延长上永不被改写
     （`N - 1 = 9` 已有 14 段最小反例，见 `Refuted/Tower/DelayBoundNine.lean`）；
   - 有界视野等价定理（猜想 4 桥梁）：任意 `Zigzag P` 上「对一切长度延长永不改写」精确等价于
     「对长度不超过 `j + 10` 的延长永不改写」。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CenterBasics Chan.Proofs.InterfaceLaws
open Chan.Proofs.OrderIntervals

universe u

public section

variable {P : Type u} [LinearOrder P]

/-! ## 一、占优块尾分类与改写唯一成因（任意段列） -/

/-- 辅助引理：默认参数下 `carrySeed?` 即 `firstSeedFrom`。 -/
theorem carrySeed?_default (xs : List (Seg P)) (i : Nat) :
    carrySeed? CarryNineParams.default xs (carryStart CarryNineParams.default i) =
      firstSeedFrom xs i := rfl

/-- 可读引理：默认九段规则下 `carryClass = some 0` 只有两种来源：
九段封顶（`j = seed + 9` 且前枢延伸满 9 段），或 3 至 8 段脱核普通块。 -/
theorem carryClass_default_eq_zero_cases {xs : List (Seg P)} {past : List Nat} {i j : Nat}
    (h : carryClass CarryNineParams.default xs past i j = some 0) :
    ∃ seed, firstSeedFrom xs i = some seed ∧
      ((j = seed + 9 ∧ (Center.window? xs seed j).isSome = true) ∨
       (seed + 3 ≤ j ∧ j < seed + 9 ∧
         ∃ (z : Center P) (leave : Seg P),
           Center.window? xs seed j = some z ∧ xs[j]? = some leave ∧ ¬ z.extendsWith leave)) := by
  unfold carryClass at h
  rw [carrySeed?_default] at h
  simp only [Option.bind_eq_bind] at h
  cases hs : firstSeedFrom xs i with
  | none => simp [hs] at h
  | some seed =>
    refine ⟨seed, rfl, ?_⟩
    simp only [hs, Option.bind_some] at h
    split at h
    · cases h
    · rename_i hok
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hok
      split at h
      · rename_i hcap
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcap
        split at h
        · cases h
        · rename_i hjne
          have hjeq : j = seed + 9 := by simpa using hjne
          exact Or.inl ⟨hjeq, hjeq ▸ hcap.2⟩
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i hncap
            change (match Center.window? xs seed j, xs[j]? with
              | some z, some leave => if decide (¬ z.extendsWith leave) then some 0 else none
              | _, _ => none) = some 0 at h
            cases hw : Center.window? xs seed j with
            | none => simp [hw] at h
            | some z =>
              cases hv : xs[j]? with
              | none => simp [hw, hv] at h
              | some leave =>
                simp only [hw, hv] at h
                split at h
                · rename_i hnot
                  exact Or.inr ⟨hok.2, by omega, z, leave, rfl, rfl, of_decide_eq_true hnot⟩
                · cases h

/-- 可读引理：同一 `(xs, i)` 下最多只有一个块尾 `j` 使 `carryClass = some 0`。 -/
theorem carryClass_default_eq_zero_unique {xs : List (Seg P)} {past : List Nat} {i j l : Nat}
    (hj : carryClass CarryNineParams.default xs past i j = some 0)
    (hl : carryClass CarryNineParams.default xs past i l = some 0) : j = l := by
  wlog hle : j ≤ l generalizing j l
  · exact (this hl hj (by omega)).symm
  by_contra hne
  obtain ⟨s1, hs1, h1⟩ := carryClass_default_eq_zero_cases hj
  obtain ⟨s2, hs2, h2⟩ := carryClass_default_eq_zero_cases hl
  rw [hs1] at hs2
  cases hs2
  rcases h1 with ⟨rfl, _⟩ | ⟨_, hj9, z, lv, hzw, hlv, hnot⟩
  · rcases h2 with ⟨rfl, _⟩ | ⟨_, hl9, _⟩ <;> omega
  · rcases h2 with ⟨rfl, hwin9⟩ | ⟨_, _, z', _, hw', _, _⟩
    · obtain ⟨z', hw'⟩ := Option.isSome_iff_exists.mp hwin9
      exact hnot (before_longer hzw hw' (by omega) hlv)
    · exact hnot (before_longer hzw hw' (by omega) hlv)

/-- 辅助引理：`carryScore = some sc` 时，分类与评分一一对应（0 对应普通块，1 对应非首升级，2 对应首升级）。 -/
theorem carryScore_default_cases {xs : List (Seg P)} {past : List Nat} {i j sc : Nat}
    (h : carryScore CarryNineParams.default xs past i j = some sc) :
    (carryClass CarryNineParams.default xs past i j = some 0 ∧ sc = 0) ∨
    (carryClass CarryNineParams.default xs past i j = some 1 ∧
      (sc = 1 ∨ (sc = 2 ∧ ∀ t < j, carryClass CarryNineParams.default xs past i t ≠ some 1))) := by
  unfold carryScore at h
  cases hc : carryClass CarryNineParams.default xs past i j with
  | none => simp [hc] at h
  | some cls =>
    cases cls with
    | zero =>
      simp only [hc, Option.some.injEq] at h
      exact Or.inl ⟨rfl, h.symm⟩
    | succ n =>
      cases n with
      | zero =>
        simp only [hc] at h
        right; refine ⟨rfl, ?_⟩
        split at h
        · left; simpa using h.symm
        · rename_i hno
          right
          refine ⟨by simpa using h.symm, fun t ht hct => ?_⟩
          exact hno (List.any_eq_true.mpr ⟨t, List.mem_range.mpr ht, beq_iff_eq.mpr hct⟩)
      | succ _ => simp [hc] at h

/-- 辅助引理：存在 `carryClass = some 1` 时，必有最小位置 `t ≤ j` 使 `carryScore = some 2`。 -/
theorem exists_min_upgrade_score_two {xs : List (Seg P)} {past : List Nat} {i j : Nat}
    (h : carryClass CarryNineParams.default xs past i j = some 1) :
    ∃ t, t ≤ j ∧ carryClass CarryNineParams.default xs past i t = some 1 ∧
      carryScore CarryNineParams.default xs past i t = some 2 ∧
      ∀ u < t, carryClass CarryNineParams.default xs past i u ≠ some 1 := by
  classical
  let S : Nat → Prop := fun t => carryClass CarryNineParams.default xs past i t = some 1
  have hex : ∃ t, S t := ⟨j, h⟩
  let t := Nat.find hex
  have ht : carryClass CarryNineParams.default xs past i t = some 1 := Nat.find_spec hex
  have hmin : ∀ u < t, carryClass CarryNineParams.default xs past i u ≠ some 1 :=
    fun u hu => Nat.find_min hex hu
  refine ⟨t, Nat.find_min' hex h, ht, ?_, hmin⟩
  have hno : ((List.range t).any fun u => carryClass CarryNineParams.default xs past i u == some 1) = false := by
    apply Bool.eq_false_iff.mpr
    intro ha
    obtain ⟨u, hu, hcu⟩ := List.any_eq_true.mp ha
    exact hmin u (List.mem_range.mp hu) (beq_iff_eq.mp hcu)
  simp [carryScore, ht, hno]

/-- 可读引理（占优块尾二分）：默认九段规则下唯一占优块尾 `j` 必已有首成核点 `seed`，
且要么已获原规则确认（首个升级块或无更早升级的九段封顶块），
要么是 3 至 8 段的未确认普通脱核块且当前段列内不存在任何升级块。 -/
theorem winners_carry_dichotomy {k : Nat} {xs : List (Seg P)} {past : List Nat} {i j : Nat}
    (hw : winners (carryNineRule CarryNineParams.default) k xs past i = [j]) :
    ∃ seed, firstSeedFrom xs i = some seed ∧
      ((carryNineRule CarryNineParams.default).confirmed k xs past i j = true ∨
        (seed + 3 ≤ j ∧ j < seed + 9 ∧
          (∃ (z : Center P) (leave : Seg P),
            Center.window? xs seed j = some z ∧ xs[j]? = some leave ∧ ¬ z.extendsWith leave) ∧
          (∀ t ≤ xs.length, carryClass CarryNineParams.default xs past i t ≠ some 1))) := by
  obtain ⟨sc, hm⟩ := winner_mem _ k xs hw
  have hpref : (carryNineRule CarryNineParams.default).preferred k xs past i j = true := by
    have hmem : j ∈ winners (carryNineRule CarryNineParams.default) k xs past i := by simp [hw]
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
    exact (List.mem_filter.mp hp).2
  obtain ⟨sc', hsc', hij, hjlen, hmax⟩ := pref_info _ hpref
  change carryScore CarryNineParams.default xs past i j = some sc' at hsc'
  rcases carryScore_default_cases hsc' with ⟨hc0, rfl⟩ | ⟨hc1, hsc12⟩
  · obtain ⟨seed, hseed, hcases⟩ := carryClass_default_eq_zero_cases hc0
    have hno1 : ∀ t ≤ xs.length, carryClass CarryNineParams.default xs past i t ≠ some 1 := by
      intro t _ ht1
      obtain ⟨u, _, _, hu2, _⟩ := exists_min_upgrade_score_two ht1
      have ⟨hiu, hulen⟩ := carryNine_contracts CarryNineParams.default k xs past i u
        (by simp [carryNineRule, hu2])
      have hmem2 : (u, 2) ∈ (carryNineRule CarryNineParams.default).ends k xs past i :=
        ranked_mem (carryNineRule CarryNineParams.default) hiu hulen hu2
      have := hmax _ hmem2
      omega
    refine ⟨seed, hseed, ?_⟩
    rcases hcases with ⟨rfl, hwin9⟩ | ⟨hj3, hj9, hord⟩
    · left
      change (carryScore CarryNineParams.default xs past i (seed + 9) == some 2 ||
        (CarryNineParams.default.timing == .coreBroken &&
          atCarryCap CarryNineParams.default xs i (seed + 9) &&
          !(List.range (seed + 9)).any
            (fun t => carryClass CarryNineParams.default xs past i t == some 1))) = true
      apply Bool.or_eq_true_iff.mpr
      right
      rw [atCarryCap, carrySeed?_default]
      simp only [CarryNineParams.default, hseed, hwin9, beq_self_eq_true, Option.any_some,
        Bool.and_self, Bool.true_and, Bool.not_eq_true', List.any_eq_false, List.mem_range,
        beq_iff_eq]
      intro t ht
      exact hno1 t (by omega)
    · right
      exact ⟨hj3, hj9, hord, hno1⟩
  · rcases hsc12 with rfl | ⟨rfl, _⟩
    · obtain ⟨u, _, _, hu2, _⟩ := exists_min_upgrade_score_two hc1
      have ⟨hiu, hulen⟩ := carryNine_contracts CarryNineParams.default k xs past i u
        (by simp [carryNineRule, hu2])
      have hmem2 : (u, 2) ∈ (carryNineRule CarryNineParams.default).ends k xs past i :=
        ranked_mem (carryNineRule CarryNineParams.default) hiu hulen hu2
      have := hmax _ hmem2
      omega
    · have hseed_ex : ∃ seed, firstSeedFrom xs i = some seed := by
        unfold carryClass at hc1
        rw [carrySeed?_default] at hc1
        simp only [Option.bind_eq_bind] at hc1
        cases hs : firstSeedFrom xs i with
        | none => simp [hs] at hc1
        | some seed => exact ⟨seed, rfl⟩
      obtain ⟨seed, hseed⟩ := hseed_ex
      refine ⟨seed, hseed, Or.inl ?_⟩
      change (carryScore CarryNineParams.default xs past i j == some 2 || _) = true
      simp [hsc']

/-- 核心成因引理（任意段列、任意层深、任意起点与既往切点表）：
设 `xs <+: ys` 且 `xs` 上从 `i` 起的唯一占优块尾为 `j`。则在 `ys` 上从 `i` 起仍存在唯一占优块尾 `j'`，且二选一：
- `j' = j`（切点未被改写）；或
- `xs.length < j'`（从而 `j < j'`），原块尾 `j` 必为 3 至 8 段脱核普通块，且在 `ys` 上
  `j'` 必由途径二 `earlyTimingPullback` 与 `blockExtWithin 9` 产生、是首个升级块
  （`carryScore = some 2`）且已获原规则确认（`R.confirmed = true`）。 -/
theorem rewrite_dichotomy {k : Nat} {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {past : List Nat} {i j : Nat}
    (hw : winners (carryNineRule CarryNineParams.default) k xs past i = [j]) :
    ∃ j', winners (carryNineRule CarryNineParams.default) k ys past i = [j'] ∧
      (j' = j ∨
        (xs.length < j' ∧ j < j' ∧
          ∃ (seed : Nat) (z : Center P) (leave : Seg P),
            firstSeedFrom xs i = some seed ∧
            seed + 3 ≤ j ∧ j < seed + 9 ∧
            Center.window? xs seed j = some z ∧
            xs[j]? = some leave ∧ ¬ z.extendsWith leave ∧
            earlyTimingPullback ys seed j' = true ∧
            blockExtWithin 9 (ys.extract i j') = true ∧
            carryScore CarryNineParams.default ys past i j' = some 2 ∧
            (carryNineRule CarryNineParams.default).confirmed k ys past i j' = true)) := by
  obtain ⟨seed, hseed, hcases⟩ := winners_carry_dichotomy hw
  rcases hcases with hconf | ⟨hj3, hj9, ⟨z, leave, hzw, hlv, hnot⟩, hno1⟩
  · obtain ⟨hwy, _⟩ := winners_stable carryNine_default_interfaceLaws carry_det k hpre hw hconf
    exact ⟨j, hwy, Or.inl rfl⟩
  · have hjlt : j < xs.length := (List.getElem?_eq_some_iff.mp hlv).1
    have hylen : xs.length ≤ ys.length := hpre.length_le
    have hseedy : firstSeedFrom ys i = some seed := firstSeedFrom_prefix hpre hseed
    have hseed_info := firstSeedFrom_info hseed
    have hcapy : Center.window? ys seed (seed + 9) = none :=
      cap_window?_none_of_not_extendsWith hpre hzw hlv hnot hj9
    have hcls_j : carryClass CarryNineParams.default ys past i j = some 0 := by
      have hxs_j : carryClass CarryNineParams.default xs past i j = some 0 := by
        obtain ⟨sc, hm⟩ := winner_mem _ k xs hw
        obtain ⟨_, _, hr⟩ := mem_ends _ k xs hm
        change carryScore CarryNineParams.default xs past i j = some sc at hr
        rcases carryScore_default_cases hr with ⟨hc0, _⟩ | ⟨hc1, _⟩
        · exact hc0
        · exact False.elim (hno1 j (by omega) hc1)
      rw [carryClass_le_prefix hpre hseed hjlt hj9 le_rfl past, hxs_j]
    by_cases hex1 : ∃ t, carryClass CarryNineParams.default ys past i t = some 1
    · obtain ⟨t0, ht0⟩ := hex1
      obtain ⟨j', _, hcy1, hsy2, _⟩ := exists_min_upgrade_score_two ht0
      have ⟨hij', hj'len⟩ := carryNine_contracts CarryNineParams.default k ys past i j'
        (by simp [carryNineRule, hsy2])
      have hgt_xs : xs.length < j' := by
        by_contra hle
        have hle' : j' ≤ xs.length := by omega
        have hxs1 : carryClass CarryNineParams.default xs past i j' = some 1 :=
          (carryClass_eq_one_prefix hpre (p := CarryNineParams.default) (i := i)
            (by simpa [carrySeed?, carryStart, CarryNineParams.default] using hseed) hle').mp hcy1
        exact hno1 j' hle' hxs1
      have hpref_y : (carryNineRule CarryNineParams.default).preferred k ys past i j' = true := by
        unfold BlockRule.preferred
        simp only [carryNineRule, hsy2, hij', hj'len, and_self, decide_true, Bool.true_and]
        apply List.all_eq_true.mpr
        intro e he
        exact decide_eq_true (carryScore_le_two (mem_ends _ k ys he).2.2)
      have hmem_y : (j', 2) ∈ (carryNineRule CarryNineParams.default).ends k ys past i :=
        ranked_mem (carryNineRule CarryNineParams.default) hij' hj'len hsy2
      have hwin_mem : j' ∈ winners (carryNineRule CarryNineParams.default) k ys past i :=
        List.mem_map.mpr ⟨(j', 2), List.mem_filter.mpr ⟨hmem_y, hpref_y⟩, rfl⟩
      have hlen1 : (winners (carryNineRule CarryNineParams.default) k ys past i).length = 1 := by
        simpa [winners] using carry_det k ys past i (List.ne_nil_of_mem hmem_y)
      obtain ⟨w, hw'⟩ := List.length_eq_one_iff.mp hlen1
      rw [hw'] at hwin_mem ⊢
      simp only [List.mem_singleton] at hwin_mem
      subst hwin_mem
      have hpull_ext : earlyTimingPullback ys seed j' = true ∧
          blockExtWithin 9 (ys.extract i j') = true := by
        unfold carryClass at hcy1
        rw [carrySeed?_default] at hcy1
        simp only [hseedy, Option.bind_eq_bind, Option.bind_some, hcapy, Option.isSome_none,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hcy1
        split at hcy1
        · cases hcy1
        · split at hcy1
          · rename_i hpe
            simpa [CarryNineParams.carryBound, CarryNineParams.default] using
              Bool.and_eq_true_iff.mp hpe
          · split at hcy1
            · cases hcy1
            · change (match Center.window? ys seed j', ys[j']? with
                | some z, some leave => if decide (¬ z.extendsWith leave) then some 0 else none
                | _, _ => none) = some 1 at hcy1
              cases h1 : Center.window? ys seed j' with
              | none => simp [h1] at hcy1
              | some _ =>
                cases h2 : ys[j']? with
                | none => simp [h1, h2] at hcy1
                | some _ =>
                  simp only [h1, h2] at hcy1
                  split at hcy1 <;> simp at hcy1
      have hconf_y : (carryNineRule CarryNineParams.default).confirmed k ys past i j' = true := by
        change (carryScore CarryNineParams.default ys past i j' == some 2 || _) = true
        simp [hsy2]
      exact ⟨j', rfl, Or.inr ⟨hgt_xs, by omega, seed, z, leave, hseed, hj3, hj9, hzw, hlv, hnot,
        hpull_ext.1, hpull_ext.2, hsy2, hconf_y⟩⟩
    · -- 无任何升级块：`j` 仍是唯一有评分的块尾（评分 0）
      have hsy0 : carryScore CarryNineParams.default ys past i j = some 0 := by
        simp [carryScore, hcls_j]
      have hmem_y : (j, 0) ∈ (carryNineRule CarryNineParams.default).ends k ys past i :=
        ranked_mem (carryNineRule CarryNineParams.default) (by omega) (by omega) hsy0
      have hpref_y : (carryNineRule CarryNineParams.default).preferred k ys past i j = true := by
        unfold BlockRule.preferred
        simp only [carryNineRule, hsy0, show i < j by omega, show j ≤ ys.length by omega,
          and_self, decide_true, Bool.true_and]
        apply List.all_eq_true.mpr
        intro e he
        have hr := (mem_ends _ k ys he).2.2
        change carryScore CarryNineParams.default ys past i e.1 = some e.2 at hr
        rcases carryScore_default_cases hr with ⟨_, he0⟩ | ⟨he1, _⟩
        · rw [he0]; exact decide_eq_true le_rfl
        · exact False.elim (hex1 ⟨e.1, he1⟩)
      have hwin_mem : j ∈ winners (carryNineRule CarryNineParams.default) k ys past i :=
        List.mem_map.mpr ⟨(j, 0), List.mem_filter.mpr ⟨hmem_y, hpref_y⟩, rfl⟩
      have hlen1 : (winners (carryNineRule CarryNineParams.default) k ys past i).length = 1 := by
        simpa [winners] using carry_det k ys past i (List.ne_nil_of_mem hmem_y)
      obtain ⟨w, hw'⟩ := List.length_eq_one_iff.mp hlen1
      rw [hw'] at hwin_mem ⊢
      simp only [List.mem_singleton] at hwin_mem
      rw [← hwin_mem]
      exact ⟨j, rfl, Or.inl rfl⟩

/-! ## 二、猜想 1：改写只往后推（单步与整行，任意段列） -/

/-- 猜想 1（单步版，任意段列、任意层深与历史）：
若 `xs <+: ys` 且 `xs` 上从 `i` 起首块尾为 `some j`，则 `ys` 上首块尾必为 `some j'` 且 `j ≤ j'`
（既不会消失，也不会提前）。 -/
theorem rewrite_head_mono {k : Nat} {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {past : List Nat} {i j : Nat}
    (h : (walkRow (carryNineRule CarryNineParams.default) k xs past i).head? = some j) :
    ∃ j', (walkRow (carryNineRule CarryNineParams.default) k ys past i).head? = some j' ∧ j ≤ j' := by
  have hw := (walkRow_head?_eq_some_iff _ k xs past i j).mp h
  obtain ⟨j', hwy, hcase⟩ := rewrite_dichotomy hpre hw
  refine ⟨j', (walkRow_head?_eq_some_iff _ k ys past i j').mpr hwy, ?_⟩
  rcases hcase with rfl | ⟨_, hlt, _⟩
  · exact le_rfl
  · omega

/-- 猜想 1 加强推论：单步一旦发生改写（`j' ≠ j`），新块尾必严格越过旧段列末端 `xs.length < j'`。 -/
theorem rewrite_head_gt_len_of_ne {k : Nat} {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {past : List Nat} {i j j' : Nat}
    (hx : (walkRow (carryNineRule CarryNineParams.default) k xs past i).head? = some j)
    (hy : (walkRow (carryNineRule CarryNineParams.default) k ys past i).head? = some j')
    (hne : j' ≠ j) :
    xs.length < j' ∧ j < j' := by
  have hwx := (walkRow_head?_eq_some_iff _ k xs past i j).mp hx
  have hwy := (walkRow_head?_eq_some_iff _ k ys past i j').mp hy
  obtain ⟨w, hww, hcase⟩ := rewrite_dichotomy hpre hwx
  rw [hwy] at hww
  simp only [List.cons.injEq, and_true] at hww
  subst hww
  rcases hcase with rfl | ⟨hgt, hlt, _⟩
  · exact False.elim (hne rfl)
  · exact ⟨hgt, hlt⟩

/-- 猜想 1（整行版，任意段列、任意层深与历史）：
`xs <+: ys` 时，要么 `walkRow R k xs past i` 是 `walkRow R k ys past i` 的前缀，
要么存在首个不同下标 `m`，前 `m` 个切点完全相同，而第 `m` 处两边均有切点且 `a < b`（并有 `xs.length < b`）。 -/
theorem walkRow_prefix_or_firstDiff_lt {k : Nat} {xs ys : List (Seg P)} (hpre : xs <+: ys)
    (past : List Nat) (i : Nat) :
    walkRow (carryNineRule CarryNineParams.default) k xs past i <+:
        walkRow (carryNineRule CarryNineParams.default) k ys past i ∨
      ∃ m a b,
        (walkRow (carryNineRule CarryNineParams.default) k xs past i).take m =
          (walkRow (carryNineRule CarryNineParams.default) k ys past i).take m ∧
        (walkRow (carryNineRule CarryNineParams.default) k xs past i)[m]? = some a ∧
        (walkRow (carryNineRule CarryNineParams.default) k ys past i)[m]? = some b ∧
        xs.length < b ∧ a < b := by
  cases hx : walkRow (carryNineRule CarryNineParams.default) k xs past i with
  | nil =>
    exact Or.inl List.nil_prefix
  | cons j rest =>
    have hhead : (walkRow (carryNineRule CarryNineParams.default) k xs past i).head? = some j := by
      simp [hx]
    have hwx := (walkRow_head?_eq_some_iff _ k xs past i j).mp hhead
    obtain ⟨_, hm⟩ := winner_mem _ k xs hwx
    obtain ⟨hij, hjlen, _⟩ := mem_ends _ k xs hm
    obtain ⟨j', hwy, hcase⟩ := rewrite_dichotomy hpre hwx
    have hy_cons := walkRow_cons (carryNineRule CarryNineParams.default) k ys hwy
    rcases hcase with hjeq | ⟨hgt, hlt, _⟩
    · subst hjeq
      have hrest : rest = walkRow (carryNineRule CarryNineParams.default) k xs (i :: past) j' := by
        have hxc := walkRow_cons (carryNineRule CarryNineParams.default) k xs hwx
        rw [hx] at hxc
        exact (List.cons.inj hxc).2
      rcases walkRow_prefix_or_firstDiff_lt hpre (i :: past) j' with hp | ⟨m, a, b, htake, ha, hb, hgtb, hab⟩
      · left
        rw [hy_cons, hrest]
        exact List.cons_prefix_cons.mpr ⟨rfl, hp⟩
      · right
        rw [hy_cons, hrest]
        exact ⟨m + 1, a, b, by simp [htake], by simpa using ha, by simpa using hb, hgtb, hab⟩
    · right
      rw [hy_cons]
      exact ⟨0, j, j', rfl, rfl, rfl, hgt, hlt⟩
termination_by xs.length - i

/-- 猜想 1 整行推论：在 `walkRow` 的首个不同位置 `m` 上，长序列的切点严格更大且越过 `xs.length`。 -/
theorem walkRow_firstDiff_lt {k : Nat} {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {past : List Nat} {i m a b : Nat}
    (htake : (walkRow (carryNineRule CarryNineParams.default) k xs past i).take m =
      (walkRow (carryNineRule CarryNineParams.default) k ys past i).take m)
    (ha : (walkRow (carryNineRule CarryNineParams.default) k xs past i)[m]? = some a)
    (hb : (walkRow (carryNineRule CarryNineParams.default) k ys past i)[m]? = some b)
    (hne : a ≠ b) :
    xs.length < b ∧ a < b := by
  rcases walkRow_prefix_or_firstDiff_lt hpre past i (k := k) with hp | ⟨m', a', b', htk', ha', hb', hgt, hlt⟩
  · exfalso
    have hmlt : m < (walkRow (carryNineRule CarryNineParams.default) k xs past i).length :=
      (List.getElem?_eq_some_iff.mp ha).1
    have heq := getElem?_of_prefix hp hmlt
    rw [ha, hb] at heq
    exact hne (Option.some.inj heq)
  · have hm_eq : m = m' := by
      rcases Nat.lt_trichotomy m m' with h1 | h2 | h3
      · exfalso
        have h1' := congrArg (·[m]?) htk'
        simp only [List.getElem?_take, h1, ↓reduceIte] at h1'
        rw [ha, hb] at h1'
        exact hne (Option.some.inj h1')
      · exact h2
      · exfalso
        have h3' := congrArg (·[m']?) htake
        simp only [List.getElem?_take, h3, ↓reduceIte] at h3'
        rw [ha', hb'] at h3'
        exact Nat.ne_of_lt hlt (Option.some.inj h3')
    subst hm_eq
    rw [ha] at ha'; rw [hb] at hb'
    cases ha'; cases hb'
    exact ⟨hgt, hlt⟩

/-! ## 三、猜想 2：至多改写一次（单步、强形式与固定前缀整行，任意段列） -/

/-- 猜想 2（强形式，任意段列、任意层深与历史）：
`xs <+: ys` 上首块尾由 `j` 改写为 `j' ≠ j` 时，`ys` 上块尾 `j'` 必为首个升级块
（`carryScore = some 2`）且原规则已确认（`R.confirmed k ys past i j' = true`），
改写原因只能是途径二 `earlyTimingPullback`。 -/
theorem rewrite_causes_first_upgrade_confirmed {k : Nat} {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {past : List Nat} {i j j' : Nat}
    (hx : (walkRow (carryNineRule CarryNineParams.default) k xs past i).head? = some j)
    (hy : (walkRow (carryNineRule CarryNineParams.default) k ys past i).head? = some j')
    (hne : j' ≠ j) :
    carryScore CarryNineParams.default ys past i j' = some 2 ∧
      (carryNineRule CarryNineParams.default).confirmed k ys past i j' = true ∧
      ∃ seed, firstSeedFrom xs i = some seed ∧ earlyTimingPullback ys seed j' = true := by
  have hwx := (walkRow_head?_eq_some_iff _ k xs past i j).mp hx
  have hwy := (walkRow_head?_eq_some_iff _ k ys past i j').mp hy
  obtain ⟨w, hww, hcase⟩ := rewrite_dichotomy hpre hwx
  rw [hwy] at hww
  simp only [List.cons.injEq, and_true] at hww
  subst hww
  rcases hcase with rfl | ⟨_, _, seed, _, _, hseed, _, _, _, _, _, hpull, _, hsc2, hconf⟩
  · exact False.elim (hne rfl)
  · exact ⟨hsc2, hconf, seed, hseed, hpull⟩

/-- 猜想 2（单步版，任意段列、任意层深与历史）：
若 `xs <+: ys`、`ys <+: zs`，首块尾在 `xs` 上为 `j`、在 `ys` 上为 `j' ≠ j`，
则在 `zs` 上仍为 `j'`，且仍满足 `R.confirmed k zs past i j' = true`。 -/
theorem rewrite_head_at_most_once {k : Nat} {xs ys zs : List (Seg P)}
    (hxy : xs <+: ys) (hyz : ys <+: zs) {past : List Nat} {i j j' : Nat}
    (hx : (walkRow (carryNineRule CarryNineParams.default) k xs past i).head? = some j)
    (hy : (walkRow (carryNineRule CarryNineParams.default) k ys past i).head? = some j')
    (hne : j' ≠ j) :
    (walkRow (carryNineRule CarryNineParams.default) k zs past i).head? = some j' ∧
      (carryNineRule CarryNineParams.default).confirmed k zs past i j' = true := by
  obtain ⟨_, hconf, _⟩ := rewrite_causes_first_upgrade_confirmed hxy hx hy hne
  have hwy := (walkRow_head?_eq_some_iff _ k ys past i j').mp hy
  obtain ⟨hwz, hcz⟩ := winners_stable carryNine_default_interfaceLaws carry_det k hyz hwy hconf
  exact ⟨(walkRow_head?_eq_some_iff _ k zs past i j').mpr hwz, hcz⟩

/-- 辅助引理：从 `walkRow` 的第 `m` 步起切开，`take m` 决定下一步的 `(past', i')`。 -/
theorem walkRow_drop_eq {r : BlockRule.{u}} {k : Nat} {xs : List (Seg P)} :
    ∀ {m : Nat} (past : List Nat) (i : Nat),
      m ≤ (walkRow r k xs past i).length →
      ∃ past' i',
        walkRow r k xs past i = (walkRow r k xs past i).take m ++ walkRow r k xs past' i' ∧
        past' = ((i :: (walkRow r k xs past i).take m).take m).reverse ++ past ∧
        i' = ((i :: (walkRow r k xs past i).take m).getLast (List.cons_ne_nil _ _))
  | 0, past, i, _ => ⟨past, i, by simp, by simp, by simp⟩
  | m + 1, past, i, hlen => by
    cases hrow : walkRow r k xs past i with
    | nil => simp [hrow] at hlen
    | cons j rest =>
      have hhead : (walkRow r k xs past i).head? = some j := by simp [hrow]
      have hw := (walkRow_head?_eq_some_iff r k xs past i j).mp hhead
      have hcons := walkRow_cons r k xs hw
      rw [hrow] at hcons
      have hrest : rest = walkRow r k xs (i :: past) j := (List.cons.inj hcons).2
      have hlen' : m ≤ (walkRow r k xs (i :: past) j).length := by
        rw [← hrest]; simp [hrow] at hlen; omega
      obtain ⟨past', i', hdrop, hp', hi'⟩ := walkRow_drop_eq (r := r) (k := k) (xs := xs) (i :: past) j hlen'
      refine ⟨past', i', ?_, ?_, ?_⟩
      · rw [List.take_succ_cons, List.cons_append]
        congr 1
        rw [hrest]
        exact hdrop
      · rw [List.take_succ_cons, List.take_succ_cons, List.reverse_cons, List.append_assoc,
          List.singleton_append, hp', ← hrest]
      · rw [List.take_succ_cons, List.getLast_cons (List.cons_ne_nil _ _), hi', ← hrest]

/-- 猜想 2（整行固定前缀版，任意段列）：
`xs <+: ys <+: zs` 上，若 `walkRow` 在 `xs`、`ys`、`zs` 上的前 `m` 个切点一致，
且第 `m` 个切点在 `xs` 上为 `j`、在 `ys` 上改写为 `j' ≠ j`，则在 `zs` 上第 `m` 个切点仍为 `j'`。 -/
theorem walkRow_at_most_once_fixed_prefix {k : Nat} {xs ys zs : List (Seg P)}
    (hxy : xs <+: ys) (hyz : ys <+: zs) {past : List Nat} {i m j j' : Nat}
    (htxy : (walkRow (carryNineRule CarryNineParams.default) k xs past i).take m =
      (walkRow (carryNineRule CarryNineParams.default) k ys past i).take m)
    (htyz : (walkRow (carryNineRule CarryNineParams.default) k ys past i).take m =
      (walkRow (carryNineRule CarryNineParams.default) k zs past i).take m)
    (hx : (walkRow (carryNineRule CarryNineParams.default) k xs past i)[m]? = some j)
    (hy : (walkRow (carryNineRule CarryNineParams.default) k ys past i)[m]? = some j')
    (hne : j' ≠ j) :
    (walkRow (carryNineRule CarryNineParams.default) k zs past i)[m]? = some j' := by
  have hmx : m ≤ (walkRow (carryNineRule CarryNineParams.default) k xs past i).length :=
    Nat.le_of_lt (List.getElem?_eq_some_iff.mp hx).1
  have hmy : m ≤ (walkRow (carryNineRule CarryNineParams.default) k ys past i).length :=
    Nat.le_of_lt (List.getElem?_eq_some_iff.mp hy).1
  have hmz : m ≤ (walkRow (carryNineRule CarryNineParams.default) k zs past i).length := by
    have h1 := congrArg List.length htyz
    simp only [List.length_take] at h1
    omega
  obtain ⟨px, ix, hdx, hpx, hix⟩ := walkRow_drop_eq (xs := xs) (k := k) past i hmx
  obtain ⟨py, iy, hdy, hpy, hiy⟩ := walkRow_drop_eq (xs := ys) (k := k) past i hmy
  obtain ⟨pz, iz, hdz, hpz, hiz⟩ := walkRow_drop_eq (xs := zs) (k := k) past i hmz
  have hpxy : px = py := by rw [hpx, hpy, htxy]
  have hixy : ix = iy := by rw [hix, hiy, htxy]
  have hpyz : py = pz := by rw [hpy, hpz, htyz]
  have hiyz : iy = iz := by rw [hiy, hiz, htyz]
  subst hpxy hixy hpyz hiyz
  have hlen_tx : ((walkRow (carryNineRule CarryNineParams.default) k xs past i).take m).length = m := by
    simp [hmx]
  have hlen_ty : ((walkRow (carryNineRule CarryNineParams.default) k ys past i).take m).length = m := by
    simp [hmy]
  have hlen_tz : ((walkRow (carryNineRule CarryNineParams.default) k zs past i).take m).length = m := by
    simp [hmz]
  have hhead_x : (walkRow (carryNineRule CarryNineParams.default) k xs px ix).head? = some j := by
    have h1 := congrArg (·[m]?) hdx
    rw [List.getElem?_append_right (by omega), hlen_tx, Nat.sub_self, ← List.head?_eq_getElem?] at h1
    rw [← h1, hx]
  have hhead_y : (walkRow (carryNineRule CarryNineParams.default) k ys px ix).head? = some j' := by
    have h1 := congrArg (·[m]?) hdy
    rw [List.getElem?_append_right (by omega), hlen_ty, Nat.sub_self, ← List.head?_eq_getElem?] at h1
    rw [← h1, hy]
  obtain ⟨hhead_z, _⟩ := rewrite_head_at_most_once hxy hyz hhead_x hhead_y hne
  have h1 := congrArg (·[m]?) hdz
  rw [List.getElem?_append_right (by omega), hlen_tz, Nat.sub_self, ← List.head?_eq_getElem?] at h1
  rw [h1, hhead_z]

/-! ## 四、`Zigzag` 局部几何、有前导段 3 段脱核稳定与非末块冻结 -/

/-- 辅助引理：`Zigzag` 上任意相邻两段方向相反且定向共端。 -/
theorem zigzag_adj_join_alt (z : Zigzag P) {t : Nat} (ht : t + 1 < z.toAltSeq.items.length) :
    (z.toAltSeq.items[t]'(by omega)).dir ≠ (z.toAltSeq.items[t + 1]'ht).dir ∧
      (z.toAltSeq.items[t]'(by omega)).zigEnd = (z.toAltSeq.items[t + 1]'ht).zigStart := by
  dsimp only [Zigzag.toAltSeq] at ht ⊢
  have halt := List.isChain_iff_getElem.mp z.val.alternating t ht
  have hzip_len : t < (z.val.items.zip z.val.items.tail).length := by
    simp only [List.length_zip, List.length_tail]; omega
  have hmem : (z.val.items.zip z.val.items.tail)[t]'hzip_len ∈
      z.val.items.zip z.val.items.tail := List.getElem_mem hzip_len
  have hpair : (z.val.items.zip z.val.items.tail)[t]'hzip_len =
      (z.val.items[t]'(by omega), z.val.items[t + 1]'ht) := by
    simp only [List.getElem_zip, List.getElem_tail]
  rw [hpair] at hmem
  exact ⟨halt, z.property _ hmem⟩

/-- 辅助引理：三个连续段满足 `seedBounds ≤` 时，`Center.window?` 在该位置返回 `some`。 -/
theorem window?_three_isSome_of_seedBounds {xs : List (Seg P)} {m : Nat} (hm : m + 3 ≤ xs.length)
    (hseed : (seedBounds (xs[m]'(by omega)) (xs[m + 1]'(by omega)) (xs[m + 2]'(by omega))).1 ≤
      (seedBounds (xs[m]'(by omega)) (xs[m + 1]'(by omega)) (xs[m + 2]'(by omega))).2) :
    (Center.window? xs m (m + 3)).isSome = true := by
  have hex : xs.extract m (m + 3) =
      [xs[m]'(by omega), xs[m + 1]'(by omega), xs[m + 2]'(by omega)] := by
    apply List.ext_getElem
    · simp [List.extract]; omega
    · intro idx hidx _
      simp only [List.extract, List.length_take, List.length_drop] at hidx
      rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl <;>
        simp [List.extract]
  unfold Center.window?
  simp only [show ¬ (m + 3 > xs.length) by omega, ↓reduceIte, hex, hseed, ↓reduceDIte,
    List.not_mem_nil, false_implies, implies_true, Option.isSome_some]

/-- 可读引理（`Zigzag` 四段必成核）：
共端交替段列上，只要 `m + 4 ≤ xs.length`，则位置 `m` 与 `m + 1` 中至少有一处三段成核，
因此 `firstSeedFrom xs m` 必返回 `some n` 且 `n = m ∨ n = m + 1`。 -/
theorem zigzag_seed_within_one (z : Zigzag P) {m : Nat} (hm : m + 4 ≤ z.toAltSeq.items.length) :
    ∃ n, firstSeedFrom z.toAltSeq.items m = some n ∧ (n = m ∨ n = m + 1) := by
  have h01 := zigzag_adj_join_alt z (t := m) (by omega)
  have h12 := zigzag_adj_join_alt z (t := m + 1) (by omega)
  have h23 := zigzag_adj_join_alt z (t := m + 2) (by omega)
  set s0 := z.toAltSeq.items[m]'(by omega)
  set s1 := z.toAltSeq.items[m + 1]'(by omega)
  set s2 := z.toAltSeq.items[m + 2]'(by omega)
  set s3 := z.toAltSeq.items[m + 3]'(by omega)
  have hor : (seedBounds s0 s1 s2).1 ≤ (seedBounds s0 s1 s2).2 ∨
      (seedBounds s1 s2 s3).1 ≤ (seedBounds s1 s2 s3).2 := by
    by_contra hboth
    push Not at hboth
    obtain ⟨hb1, hb2⟩ := hboth
    cases hd0 : s0.dir with
    | up =>
      have hd1 : s1.dir = .down := by cases h : s1.dir <;> [exact False.elim (h01.1 (hd0.trans h.symm)); rfl]
      have hd2 : s2.dir = .up := by cases h : s2.dir <;> [rfl; exact False.elim (h12.1 (hd1.trans h.symm))]
      have hd3 : s3.dir = .down := by cases h : s3.dir <;> [exact False.elim (h23.1 (hd2.trans h.symm)); rfl]
      have hj01 : s0.range.hi = s1.range.hi := by simpa [Seg.zigEnd, Seg.zigStart, hd0, hd1] using h01.2
      have hj12 : s1.range.lo = s2.range.lo := by simpa [Seg.zigEnd, Seg.zigStart, hd1, hd2] using h12.2
      have hj23 : s2.range.hi = s3.range.hi := by simpa [Seg.zigEnd, Seg.zigStart, hd2, hd3] using h23.2
      have h30 : s2.range.hi < s0.range.lo := by
        rcases lt_or_ge s2.range.hi s0.range.lo with h | h
        · exact h
        · exfalso
          have hord0 : s0.range.lo ≤ s1.range.hi := hj01 ▸ s0.range.ordered
          have hord1 : s2.range.lo ≤ s1.range.hi := hj12 ▸ s1.range.ordered
          have hord2 : s2.range.lo ≤ s2.range.hi := s2.range.ordered
          have hle : (seedBounds s0 s1 s2).1 ≤ (seedBounds s0 s1 s2).2 := by
            simp only [seedBounds, hj01, hj12]
            exact max_le (max_le (le_min (le_min hord0 hord0) h) (le_min (le_min hord1 hord1) hord2))
              (le_min (le_min hord1 hord1) hord2)
          exact not_lt_of_ge hle hb1
      have h14 : s1.range.hi < s3.range.lo := by
        rcases lt_or_ge s1.range.hi s3.range.lo with h | h
        · exact h
        · exfalso
          have hord1 : s2.range.lo ≤ s1.range.hi := hj12 ▸ s1.range.ordered
          have hord2 : s2.range.lo ≤ s3.range.hi := hj23 ▸ s2.range.ordered
          have hord3 : s3.range.lo ≤ s3.range.hi := s3.range.ordered
          have hle : (seedBounds s1 s2 s3).1 ≤ (seedBounds s1 s2 s3).2 := by
            simp only [seedBounds, hj12, hj23]
            exact max_le (max_le (le_min (le_min hord1 hord2) hord2) (le_min (le_min hord1 hord2) hord2))
              (le_min (le_min h hord3) hord3)
          exact not_lt_of_ge hle hb2
      have hord0 : s0.range.lo ≤ s1.range.hi := hj01 ▸ s0.range.ordered
      have hord3 : s3.range.lo ≤ s2.range.hi := hj23.symm ▸ s3.range.ordered
      exact lt_irrefl s2.range.hi (lt_trans h30 (lt_of_le_of_lt hord0 (lt_of_lt_of_le h14 hord3)))
    | down =>
      have hd1 : s1.dir = .up := by cases h : s1.dir <;> [rfl; exact False.elim (h01.1 (hd0.trans h.symm))]
      have hd2 : s2.dir = .down := by cases h : s2.dir <;> [exact False.elim (h12.1 (hd1.trans h.symm)); rfl]
      have hd3 : s3.dir = .up := by cases h : s3.dir <;> [rfl; exact False.elim (h23.1 (hd2.trans h.symm))]
      have hj01 : s0.range.lo = s1.range.lo := by simpa [Seg.zigEnd, Seg.zigStart, hd0, hd1] using h01.2
      have hj12 : s1.range.hi = s2.range.hi := by simpa [Seg.zigEnd, Seg.zigStart, hd1, hd2] using h12.2
      have hj23 : s2.range.lo = s3.range.lo := by simpa [Seg.zigEnd, Seg.zigStart, hd2, hd3] using h23.2
      have h03 : s0.range.hi < s2.range.lo := by
        rcases lt_or_ge s0.range.hi s2.range.lo with h | h
        · exact h
        · exfalso
          have hord0 : s1.range.lo ≤ s0.range.hi := hj01 ▸ s0.range.ordered
          have hord1 : s1.range.lo ≤ s2.range.hi := hj12 ▸ s1.range.ordered
          have hord2 : s2.range.lo ≤ s2.range.hi := s2.range.ordered
          have hle : (seedBounds s0 s1 s2).1 ≤ (seedBounds s0 s1 s2).2 := by
            simp only [seedBounds, hj01, hj12]
            exact max_le (max_le (le_min (le_min hord0 hord1) hord1) (le_min (le_min hord0 hord1) hord1))
              (le_min (le_min h hord2) hord2)
          exact not_lt_of_ge hle hb1
      have h41 : s3.range.hi < s1.range.lo := by
        rcases lt_or_ge s3.range.hi s1.range.lo with h | h
        · exact h
        · exfalso
          have hord1 : s1.range.lo ≤ s2.range.hi := hj12 ▸ s1.range.ordered
          have hord2 : s3.range.lo ≤ s2.range.hi := hj23 ▸ s2.range.ordered
          have hord3 : s3.range.lo ≤ s3.range.hi := s3.range.ordered
          have hle : (seedBounds s1 s2 s3).1 ≤ (seedBounds s1 s2 s3).2 := by
            simp only [seedBounds, hj12, hj23]
            exact max_le (max_le (le_min (le_min hord1 hord1) h) (le_min (le_min hord2 hord2) hord3))
              (le_min (le_min hord2 hord2) hord3)
          exact not_lt_of_ge hle hb2
      have hord0 : s1.range.lo ≤ s0.range.hi := hj01 ▸ s0.range.ordered
      have hord3 : s2.range.lo ≤ s3.range.hi := hj23 ▸ s3.range.ordered
      exact lt_irrefl s0.range.hi (lt_trans h03 (lt_of_le_of_lt hord3 (lt_of_lt_of_le h41 hord0)))
  by_cases hwin0 : (Center.window? z.toAltSeq.items m (m + 3)).isSome = true
  · obtain ⟨z0, hz0⟩ := Option.isSome_iff_exists.mp hwin0
    exact ⟨m, firstSeedFrom_eq_self_of_window3 hz0, Or.inl rfl⟩
  · have hseed1 : (seedBounds s1 s2 s3).1 ≤ (seedBounds s1 s2 s3).2 := by
      rcases hor with h0 | h1
      · exact False.elim (hwin0 (window?_three_isSome_of_seedBounds (by omega) h0))
      · exact h1
    have hwin1 : (Center.window? z.toAltSeq.items (m + 1) (m + 1 + 3)).isSome = true :=
      window?_three_isSome_of_seedBounds (by omega) hseed1
    have hwin0_f : (Center.window? z.toAltSeq.items m (m + 3)).isSome = false :=
      Bool.eq_false_iff.mpr hwin0
    refine ⟨m + 1, ?_, Or.inr rfl⟩
    obtain ⟨d, hd⟩ : ∃ d, z.toAltSeq.items.length - m = d + 2 :=
      ⟨z.toAltSeq.items.length - m - 2, by omega⟩
    unfold firstSeedFrom
    rw [hd, List.range_succ_eq_map, List.map_cons, Nat.add_zero,
      List.range_succ_eq_map, List.map_cons, List.map_cons, List.find?_cons]
    simp only [hwin0_f]
    rw [List.find?_cons]
    simp [hwin1]

/-- 可读引理（`Zigzag` 第三类离开精确落在 `j - 1`）：
当 `seed + 4 ≤ j`、前枢最大窗口 `zMax = window? xs seed j` 在 `j` 处被 `xs[j]` 脱核，
且 `xs[j - 1]` 与 `xs[j]` 方向相反并共端时，`zMax` 的第三类离开事件在 `xs` 上必唯一位于 `j - 1`。 -/
theorem departureIndex?_eq_pred_of_join_alt {xs : List (Seg P)} {seed j : Nat}
    {zMax : Center P} {leave : Seg P}
    (hz : Center.window? xs seed j = some zMax) (hj4 : seed + 4 ≤ j)
    (hlv : xs[j]? = some leave) (hnot : ¬ zMax.extendsWith leave)
    (hjm : j - 1 < xs.length)
    (hdir : (xs[j - 1]'hjm).dir ≠ leave.dir)
    (hjoin : (xs[j - 1]'hjm).zigEnd = leave.zigStart) :
    (zMax.departureIndex? .up xs <|> zMax.departureIndex? .down xs) = some (j - 1) := by
  have hcov := window?_cover hz
  have hwf := win_fields hz
  have hjlt : j < xs.length := (List.getElem?_eq_some_iff.mp hlv).1
  have hcl : zMax.cover.length = j - seed := by
    rw [hcov.2]; simp [List.extract]; omega
  have hstop : zMax.stop = j := by
    simp only [Center.stop, hcov.1, hcl]; omega
  have hext : xs.extract zMax.start zMax.stop = zMax.cover := by
    rw [hcov.1, hstop, hcov.2]
  have hs1_mem : xs[j - 1]'hjm ∈ zMax.cover := by
    have hidx : j - 1 - seed < (xs.extract seed j).length := by
      simp [List.extract]; omega
    have hmem : (xs.extract seed j)[j - 1 - seed]'hidx ∈ xs.extract seed j :=
      List.getElem_mem hidx
    have hget : (xs.extract seed j)[j - 1 - seed]'hidx = xs[j - 1]'hjm := by
      simp only [List.extract, List.getElem_take, List.getElem_drop]
      congr 1; omega
    rw [hget, ← hcov.2] at hmem
    exact hmem
  have hov := (overlaps_iff_lo_le_hi _ _).mp (cover_overlaps_core zMax _ hs1_mem)
  have hs1_get : xs[j - 1]? = some (xs[j - 1]'hjm) := List.getElem?_eq_getElem hjm
  have hlv_get : xs[j - 1 + 1]? = some leave := by
    rw [show j - 1 + 1 = j by omega]; exact hlv
  rcases (not_extendsWith_iff zMax leave).mp hnot with hup | hdn
  · -- 向上脱核：`zMax.core.hi < leave.range.lo`
    have hs1_dir : (xs[j - 1]'hjm).dir = .up := by
      cases hd : (xs[j - 1]'hjm).dir with
      | up => rfl
      | down =>
        have hlo_eq : (xs[j - 1]'hjm).range.lo = leave.zigStart := by
          simpa [Seg.zigEnd, hd] using hjoin
        have hle_zig : leave.range.lo ≤ leave.zigStart := by
          cases hld : leave.dir with
          | up => simp [Seg.zigStart, hld]
          | down => simp [Seg.zigStart, hld, leave.range.ordered]
        exact False.elim (not_lt_of_ge (le_trans hle_zig (hlo_eq ▸ hov.2)) hup)
    have hlv_dir : leave.dir = .down := by
      cases hld : leave.dir with
      | down => rfl
      | up => exact False.elim (hdir (hs1_dir.trans hld.symm))
    have hs1_hi : zMax.core.hi < (xs[j - 1]'hjm).range.hi := by
      have hhi_eq : (xs[j - 1]'hjm).range.hi = leave.range.hi := by
        simpa [Seg.zigEnd, Seg.zigStart, hs1_dir, hlv_dir] using hjoin
      rw [hhi_eq]
      exact lt_of_lt_of_le hup leave.range.ordered
    have hsh : zMax.thirdShapeAt .up xs (j - 1) = true :=
      (thirdShapeAt_up_iff zMax xs (j - 1)).mpr
        ⟨hext, xs[j - 1]'hjm, leave, hs1_get, hlv_get, Or.inl (by omega), ⟨hs1_hi, hlv_dir, hup⟩⟩
    have ht3 : zMax.thirdAt .up xs (j - 1) = true :=
      (thirdAt_iff zMax .up xs (j - 1)).mpr ⟨by omega, hsh, Or.inl (by omega)⟩
    have hdep : zMax.departureIndex? .up xs = some (j - 1) :=
      (departureIndex?_eq_some_iff zMax .up xs (j - 1)).mpr ht3
    simp [hdep]
  · -- 向下脱核：`leave.range.hi < zMax.core.lo`
    have hs1_dir : (xs[j - 1]'hjm).dir = .down := by
      cases hd : (xs[j - 1]'hjm).dir with
      | down => rfl
      | up =>
        have hhi_eq : (xs[j - 1]'hjm).range.hi = leave.zigStart := by
          simpa [Seg.zigEnd, hd] using hjoin
        have hzig_le : leave.zigStart ≤ leave.range.hi := by
          cases hld : leave.dir with
          | up => simp [Seg.zigStart, hld, leave.range.ordered]
          | down => simp [Seg.zigStart, hld]
        exact False.elim (not_lt_of_ge (le_trans (hhi_eq ▸ hov.1) hzig_le) hdn)
    have hlv_dir : leave.dir = .up := by
      cases hld : leave.dir with
      | up => rfl
      | down => exact False.elim (hdir (hs1_dir.trans hld.symm))
    have hs1_lo : (xs[j - 1]'hjm).range.lo < zMax.core.lo := by
      have hlo_eq : (xs[j - 1]'hjm).range.lo = leave.range.lo := by
        simpa [Seg.zigEnd, Seg.zigStart, hs1_dir, hlv_dir] using hjoin
      rw [hlo_eq]
      exact lt_of_le_of_lt leave.range.ordered hdn
    have hsh : zMax.thirdShapeAt .down xs (j - 1) = true :=
      (thirdShapeAt_down_iff zMax xs (j - 1)).mpr
        ⟨hext, xs[j - 1]'hjm, leave, hs1_get, hlv_get, Or.inl (by omega), ⟨hs1_lo, hlv_dir, hdn⟩⟩
    have ht3 : zMax.thirdAt .down xs (j - 1) = true :=
      (thirdAt_iff zMax .down xs (j - 1)).mpr ⟨by omega, hsh, Or.inl (by omega)⟩
    have hdep_dn : zMax.departureIndex? .down xs = some (j - 1) :=
      (departureIndex?_eq_some_iff zMax .down xs (j - 1)).mpr ht3
    have hdep_up : zMax.departureIndex? .up xs = none := by
      cases hu : zMax.departureIndex? .up xs with
      | none => rfl
      | some _ =>
        exact False.elim (departureIndex?_up_down_exclusive zMax xs ⟨by simp [hu], by simp [hdep_dn]⟩)
    simp [hdep_up, hdep_dn]

/-- 可读引理（有前导段的 3 段脱核块同样稳定）：
在 `Zigzag` 上，若某普通块在首个成核点 `seed ≥ i` 之后恰好 3 段即脱核（`j = seed + 3`），
则在任意一般段列延长 `ys` 上该切点永不被改写。 -/
theorem leading_short3_stable_zigzag {xs : Zigzag P} {ys : List (Seg P)}
    (hpre : xs.toAltSeq.items <+: ys) {k i seed : Nat} {past : List Nat}
    (hseed : firstSeedFrom xs.toAltSeq.items i = some seed)
    (hw : winners (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i = [seed + 3]) :
    winners (carryNineRule CarryNineParams.default) k ys past i = [seed + 3] := by
  obtain ⟨j', hwy, hcase⟩ := rewrite_dichotomy hpre hw
  rcases hcase with rfl | ⟨_, _, seed', z, leave, hseed', _, _, hzw, hlv, hnot, hpull, _, _, _⟩
  · exact hwy
  · exfalso
    rw [hseed] at hseed'
    cases hseed'
    have hjlt : seed + 3 < xs.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hlv).1
    have hzy : Center.window? ys seed (seed + 3) = some z := by
      rw [window?_prefix hpre (by omega), hzw]
    have hlvy : ys[seed + 3]? = some leave := by
      rw [← getElem?_of_prefix hpre hjlt, hlv]
    have hlocy : LocalJoinAltAt ys seed :=
      localJoinAltAt_of_prefix_long hpre hjlt (zigzag_localJoinAltAt xs seed)
    have hfalse := earlyTimingPullback_false_of_short3 hzy hlvy hnot hlocy j'
    rw [hfalse] at hpull
    cases hpull

/-- 可读引理（升级块尾的精确结构拆解）：
若 `xs : Zigzag P`、`xs.toAltSeq.items <+: ys`、块尾由 `j` 改写为 `j' ≠ j`，
则必有首成核点 `seed` 满足 `seed + 4 ≤ j < seed + 9`，`zMax = window? xs seed j` 在 `j` 处脱核，
且在 `ys.take j'` 上存在后枢起点 `n = firstSeedFrom (ys.take j') j` 与后枢窗口
`Center.window? ys n j' = some next`，满足 `j' ≤ n + 9`。 -/
theorem rewrite_post_center_info_zigzag {xs : Zigzag P} {ys : List (Seg P)}
    (hpre : xs.toAltSeq.items <+: ys) {k i j j' : Nat} {past : List Nat}
    (hx : winners (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i = [j])
    (hy : winners (carryNineRule CarryNineParams.default) k ys past i = [j'])
    (hne : j' ≠ j) :
    xs.toAltSeq.items.length < j' ∧
      ∃ (seed n : Nat) (zMax next : Center P) (leave : Seg P),
        firstSeedFrom xs.toAltSeq.items i = some seed ∧
        seed + 4 ≤ j ∧ j < seed + 9 ∧
        Center.window? xs.toAltSeq.items seed j = some zMax ∧
        xs.toAltSeq.items[j]? = some leave ∧ ¬ zMax.extendsWith leave ∧
        firstSeedFrom (ys.take j') j = some n ∧
        Center.window? ys n j' = some next ∧
        j' ≤ n + 9 := by
  obtain ⟨w, hww, hcase⟩ := rewrite_dichotomy hpre hx
  rw [hy] at hww
  simp only [List.cons.injEq, and_true] at hww
  subst hww
  rcases hcase with rfl | ⟨hgt, _, seed, zMax, leave, hseed, hj3, hj9, hzw, hlv, hnot, hpull, _, _, _⟩
  · exact False.elim (hne rfl)
  · have hjlt : j < xs.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hlv).1
    have hj4 : seed + 4 ≤ j := by
      by_contra hlt4
      have heq3 : j = seed + 3 := by omega
      subst heq3
      have hzy : Center.window? ys seed (seed + 3) = some zMax := by
        rw [window?_prefix hpre (by omega), hzw]
      have hlvy : ys[seed + 3]? = some leave := by
        rw [← getElem?_of_prefix hpre hjlt, hlv]
      have hlocy := localJoinAltAt_of_prefix_long hpre hjlt (zigzag_localJoinAltAt xs seed)
      have hf := earlyTimingPullback_false_of_short3 hzy hlvy hnot hlocy j'
      rw [hf] at hpull
      cases hpull
    -- 离开事件唯一锁定在 `j - 1`
    have hadj := zigzag_adj_join_alt xs (t := j - 1) (by omega)
    have hlv_eq : xs.toAltSeq.items[j]'hjlt = leave := by
      rw [List.getElem?_eq_getElem hjlt] at hlv
      exact Option.some.inj hlv
    have hdep : (zMax.departureIndex? .up xs.toAltSeq.items <|>
        zMax.departureIndex? .down xs.toAltSeq.items) = some (j - 1) := by
      refine departureIndex?_eq_pred_of_join_alt hzw hj4 hlv hnot (by omega) ?_ ?_
      · simpa only [show j - 1 + 1 = j by omega, hlv_eq] using hadj.1
      · simpa only [show j - 1 + 1 = j by omega, hlv_eq] using hadj.2
    -- 展开 `earlyTimingPullback ys seed j' = true`
    have hzy : Center.window? ys seed j = some zMax := by
      rw [window?_prefix hpre (by omega), hzw]
    have hlvy : ys[j]? = some leave := by
      rw [← getElem?_of_prefix hpre hjlt, hlv]
    unfold earlyTimingPullback at hpull
    obtain ⟨extra, _, hextra⟩ := List.any_eq_true.mp hpull
    cases hw_e : Center.window? (ys.take j') seed (seed + 3 + extra) with
    | none => simp [hw_e] at hextra
    | some z =>
      simp only [hw_e] at hextra
      have hlen_w := (window?_le_len hw_e).2
      have hwy : Center.window? ys seed (seed + 3 + extra) = some z := by
        rw [window?_prefix (List.take_prefix j' ys) hlen_w, hw_e]
      have heq_j : seed + 3 + extra = j := by
        rcases Nat.lt_trichotomy (seed + 3 + extra) j with hlt_j | heq | hgt_j
        · exfalso
          have hdu := departureIndex?_none_of_longer_window hwy hzy hlt_j .up (t := j')
          have hdd := departureIndex?_none_of_longer_window hwy hzy hlt_j .down (t := j')
          simp [hdu, hdd] at hextra
        · exact heq
        · exfalso
          rw [window?_none_of_not_extendsWith hzy hlvy hnot hgt_j] at hwy
          cases hwy
      rw [heq_j, hzy] at hwy
      cases hwy
      cases hdt : zMax.departureIndex? .up (ys.take j') <|> zMax.departureIndex? .down (ys.take j') with
      | none => simp [hdt] at hextra
      | some k' =>
        have hk' : k' = j - 1 := departureIndex?_or_take_eq hpre hdep hdt
        subst hk'
        simp only [hdt, Option.bind_some, show j - 1 + 1 = j by omega] at hextra
        cases hnt : firstSeedFrom (ys.take j') j with
        | none => simp [hnt] at hextra
        | some n =>
          simp only [hnt, Option.any_some] at hextra
          cases hwn : Center.window? (ys.take j') n j' with
          | none => simp [hwn] at hextra
          | some next =>
            simp only [hwn, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hextra
            have hwf_n := win_fields hwn
            have hnext_y : Center.window? ys n j' = some next := by
              rw [window?_prefix (List.take_prefix j' ys) hwf_n.2.2, hwn]
            have hcov_len : next.cover.length = j' - n := by
              have hl := congrArg List.length hwf_n.1
              simp [List.extract] at hl
              have hlen_t := hwf_n.2.2
              simp only [List.length_take] at hlen_t
              omega
            refine ⟨hgt, seed, n, zMax, next, leave, hseed, hj4, hj9, hzw, hlv, hnot, rfl, hnext_y, ?_⟩
            have hle9 : next.cover.length ≤ 9 := hextra.1
            omega

/-- 可读引理（升级块尾相对旧块尾的位置界，仅需短前缀满足 `j + 4 ≤ xs.length`）：
`xs : Zigzag P`、`xs.toAltSeq.items <+: ys`（任意一般段列延长），
若块尾从 `j` 改写为 `j' ≠ j` 且 `j + 4 ≤ xs.length`，则必有 `j' ≤ j + 10`。 -/
theorem rewrite_jump_le_ten_of_prefix_zigzag {xs : Zigzag P} {ys : List (Seg P)}
    (hpre : xs.toAltSeq.items <+: ys) {k i j j' : Nat} {past : List Nat}
    (hx : winners (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i = [j])
    (hy : winners (carryNineRule CarryNineParams.default) k ys past i = [j'])
    (hne : j' ≠ j) (hj4len : j + 4 ≤ xs.toAltSeq.items.length) :
    j' ≤ j + 10 := by
  obtain ⟨hgt, _, n, _, _, _, _, _, _, _, _, _, hnt, _, hj'le⟩ :=
    rewrite_post_center_info_zigzag hpre hx hy hne
  obtain ⟨n0, hn0, hn0_le⟩ := zigzag_seed_within_one xs hj4len
  have hny1 : firstSeedFrom ys j = some n0 := firstSeedFrom_prefix hpre hn0
  have hny2 : firstSeedFrom ys j = some n := firstSeedFrom_prefix (List.take_prefix j' ys) hnt
  rw [hny1] at hny2
  have hn_eq : n = n0 := Option.some.inj hny2.symm
  subst hn_eq
  omega

/-- 推论（两条 `Zigzag` 间的无条件跳跃上界）：
对任意两条 `Zigzag` `xs <+: ys`，只要块尾从 `j` 改写为 `j' ≠ j`，必有 `j' ≤ j + 10`。 -/
theorem rewrite_jump_le_ten_zigzag {xs ys : Zigzag P}
    (hpre : xs.toAltSeq.items <+: ys.toAltSeq.items) {k i j j' : Nat} {past : List Nat}
    (hx : winners (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i = [j])
    (hy : winners (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i = [j'])
    (hne : j' ≠ j) :
    j' ≤ j + 10 := by
  obtain ⟨hgt, _, n, _, next, _, _, _, _, _, _, _, hnt, hnext_y, hj'le⟩ :=
    rewrite_post_center_info_zigzag hpre hx hy hne
  have hwf := win_fields hnext_y
  have hj'le_ys : j' ≤ ys.toAltSeq.items.length := hwf.2.2
  by_cases hj4 : j + 4 ≤ ys.toAltSeq.items.length
  · obtain ⟨n0, hn0, hn0_le⟩ := zigzag_seed_within_one ys hj4
    have hny2 : firstSeedFrom ys.toAltSeq.items j = some n :=
      firstSeedFrom_prefix (List.take_prefix j' ys.toAltSeq.items) hnt
    rw [hn0] at hny2
    have hn_eq : n = n0 := Option.some.inj hny2.symm
    subst hn_eq
    omega
  · omega

/-- 辅助引理（有后续切点即锁定当前块）：
在 `xs : Zigzag P` 上，若从 `i` 起唯一占优块尾为 `j`，且从 `j` 起在 `xs` 上还能再切出下一个块尾 `j2`，
则在任意一般段列延长 `ys`（`xs.toAltSeq.items <+: ys`）上，从 `i` 起的唯一占优块尾恒仍为 `j`。 -/
theorem winners_frozen_of_next_winner_zigzag {xs : Zigzag P} {ys : List (Seg P)}
    (hpre : xs.toAltSeq.items <+: ys) {k i j j2 : Nat} {past past2 : List Nat}
    (hx : winners (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i = [j])
    (hx2 : winners (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past2 j = [j2]) :
    winners (carryNineRule CarryNineParams.default) k ys past i = [j] := by
  obtain ⟨j', hwy, _⟩ := rewrite_dichotomy hpre hx
  by_cases hne : j' = j
  · subst hne; exact hwy
  · exfalso
    obtain ⟨hgt, _, n, _, next, _, _, _, _, _, _, _, hnt, hnext_y, hj'le⟩ :=
      rewrite_post_center_info_zigzag hpre hx hwy hne
    -- 从 `j` 起有后继切点 `j2`，故 `firstSeedFrom xs j = some n0` 且 `n0` 在 `xs` 内要么满 9 段要么已脱核
    obtain ⟨n0, hn0, hcases2⟩ := winners_carry_dichotomy hx2
    have hny1 : firstSeedFrom ys j = some n0 := firstSeedFrom_prefix hpre hn0
    have hny2 : firstSeedFrom ys j = some n := firstSeedFrom_prefix (List.take_prefix j' ys) hnt
    rw [hny1] at hny2
    have hn_eq : n = n0 := Option.some.inj hny2.symm
    subst hn_eq
    -- 无论 `j2` 是九段封顶、普通脱核还是途径二升级，`n` 要么已满 9 段（`n + 9 ≤ xs.length`），要么已在 `xs` 内脱核
    have hbound_or_break : n + 9 ≤ xs.toAltSeq.items.length ∨
        ∃ m zn lv, m < xs.toAltSeq.items.length ∧
          Center.window? xs.toAltSeq.items n m = some zn ∧
          xs.toAltSeq.items[m]? = some lv ∧ ¬ zn.extendsWith lv := by
      by_cases hwin9 : (Center.window? xs.toAltSeq.items n (n + 9)).isSome = true
      · obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp hwin9
        exact Or.inl (window?_le_len hz9).2
      · right
        obtain ⟨sc2, hm2⟩ := winner_mem _ k xs.toAltSeq.items hx2
        obtain ⟨_, hj2len, hr2⟩ := mem_ends _ k xs.toAltSeq.items hm2
        change carryScore CarryNineParams.default xs.toAltSeq.items past2 j j2 = some sc2 at hr2
        rcases carryScore_default_cases hr2 with ⟨hc0, _⟩ | ⟨hc1, _⟩
        · obtain ⟨s2, hs2, hzc⟩ := carryClass_default_eq_zero_cases hc0
          rw [hn0] at hs2; cases hs2
          rcases hzc with ⟨rfl, hw9⟩ | ⟨_, _, zn, lv, hzn, hlv2, hnot2⟩
          · exact False.elim (hwin9 hw9)
          · exact ⟨j2, zn, lv, (List.getElem?_eq_some_iff.mp hlv2).1, hzn, hlv2, hnot2⟩
        · -- `carryClass = some 1` 且九段窗口为 none ⟹ 来自途径二，故 `n` 必有最大延伸并已脱核
          have hpull2 : earlyTimingPullback xs.toAltSeq.items n j2 = true := by
            unfold carryClass at hc1
            rw [carrySeed?_default] at hc1
            simp only [hn0, Option.bind_eq_bind, Option.bind_some,
              Bool.eq_false_iff.mpr hwin9, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hc1
            split at hc1
            · cases hc1
            · split at hc1
              · rename_i hpe
                exact (Bool.and_eq_true_iff.mp hpe).1
              · split at hc1
                · cases hc1
                · change (match Center.window? xs.toAltSeq.items n j2, xs.toAltSeq.items[j2]? with
                    | some z, some leave => if decide (¬ z.extendsWith leave) then some 0 else none
                    | _, _ => none) = some 1 at hc1
                  cases h1 : Center.window? xs.toAltSeq.items n j2 with
                  | none => simp [h1] at hc1
                  | some _ =>
                    cases h2 : xs.toAltSeq.items[j2]? with
                    | none => simp [h1, h2] at hc1
                    | some _ =>
                      simp only [h1, h2] at hc1
                      split at hc1 <;> simp at hc1
          unfold earlyTimingPullback at hpull2
          obtain ⟨ex, _, hex⟩ := List.any_eq_true.mp hpull2
          cases hw_n : Center.window? (xs.toAltSeq.items.take j2) n (n + 3 + ex) with
          | none => simp [hw_n] at hex
          | some zn =>
            simp only [hw_n] at hex
            cases hd_n : zn.departureIndex? .up (xs.toAltSeq.items.take j2) <|>
                zn.departureIndex? .down (xs.toAltSeq.items.take j2) with
            | none => simp [hd_n] at hex
            | some k2 =>
              have hwf_n := win_fields hw_n
              have hzn_x : Center.window? xs.toAltSeq.items n (n + 3 + ex) = some zn := by
                rw [window?_prefix (List.take_prefix j2 xs.toAltSeq.items) hwf_n.2.2, hw_n]
              have hcov_n := window?_cover hzn_x
              have hle_x : n + 3 + ex ≤ xs.toAltSeq.items.length := (window?_le_len hzn_x).2
              have hstop_n : zn.stop = n + 3 + ex := by
                have hl : zn.cover.length = n + 3 + ex - n := by
                  rw [hcov_n.2]; simp [List.extract]; omega
                simp only [Center.stop, hcov_n.1, hl]; omega
              -- 第三类离开保证 `xs[zn.stop]?` 存在且不延伸 `zn`
              have htd : zn.thirdAt .up (xs.toAltSeq.items.take j2) k2 = true ∨
                  zn.thirdAt .down (xs.toAltSeq.items.take j2) k2 = true := by
                cases hu : zn.departureIndex? .up (xs.toAltSeq.items.take j2) with
                | some ku =>
                  rw [hu] at hd_n
                  have hku : ku = k2 := Option.some.inj hd_n
                  subst hku
                  exact Or.inl ((departureIndex?_eq_some_iff zn .up _ ku).mp hu)
                | none =>
                  rw [hu] at hd_n
                  exact Or.inr ((departureIndex?_eq_some_iff zn .down _ k2).mp hd_n)
              have hex_lv : ∃ lv, (xs.toAltSeq.items.take j2)[zn.stop]? = some lv ∧ ¬ zn.extendsWith lv := by
                rcases htd with htu | htd'
                · obtain ⟨_, lv, bk, hlv2, hbk2, hpos, hbuy⟩ :=
                    (thirdShapeAt_up_iff zn _ k2).mp (thirdAt_imp_thirdShapeAt htu)
                  rcases hpos with h1 | ⟨h2, hlu⟩
                  · exact ⟨bk, h1 ▸ hbk2, fun he => thirdBuyEvent_back_not_extendsWith hbuy he⟩
                  · exact ⟨lv, h2 ▸ hlv2, (not_extendsWith_iff zn lv).mpr (Or.inl hlu)⟩
                · obtain ⟨_, lv, bk, hlv2, hbk2, hpos, hsell⟩ :=
                    (thirdShapeAt_down_iff zn _ k2).mp (thirdAt_imp_thirdShapeAt htd')
                  rcases hpos with h1 | ⟨h2, hld⟩
                  · exact ⟨bk, h1 ▸ hbk2, fun he => thirdSellEvent_back_not_extendsWith hsell he⟩
                  · exact ⟨lv, h2 ▸ hlv2, (not_extendsWith_iff zn lv).mpr (Or.inr hld)⟩
              obtain ⟨lv, hlv_t, hnot_lv⟩ := hex_lv
              rw [hstop_n] at hlv_t
              have hlt_t : n + 3 + ex < (xs.toAltSeq.items.take j2).length :=
                (List.getElem?_eq_some_iff.mp hlv_t).1
              have hlv_x : xs.toAltSeq.items[n + 3 + ex]? = some lv := by
                rw [← getElem?_of_prefix (List.take_prefix j2 xs.toAltSeq.items) hlt_t, hlv_t]
              exact ⟨n + 3 + ex, zn, lv, (List.getElem?_eq_some_iff.mp hlv_x).1, hzn_x, hlv_x, hnot_lv⟩
    rcases hbound_or_break with h9le | ⟨m, zn, lv, hmlt, hzn, hlv_m, hnot_m⟩
    · omega
    · have hzny : Center.window? ys n m = some zn := by
        rw [window?_prefix hpre (by omega), hzn]
      have hlvy : ys[m]? = some lv := by
        rw [← getElem?_of_prefix hpre hmlt, hlv_m]
      have hnone := window?_none_of_not_extendsWith hzny hlvy hnot_m (t := j') (by omega)
      rw [hnone] at hnext_y
      cases hnext_y

/-- 核心结构定理（非末块冻结定理，`Zigzag` 上无需任何距离常数）：
对 `xs : Zigzag P` 与任意一般段列延长 `ys`（`xs.toAltSeq.items <+: ys`），
`walkRow R k xs.toAltSeq.items past i` 去掉最后一个切点所得的前缀 `(walkRow ...).dropLast`
恒为 `walkRow R k ys past i` 的前缀（也就是说，只有最后一个切点有可能被延长改写）。 -/
theorem walkRow_dropLast_prefix_zigzag {xs : Zigzag P} {ys : List (Seg P)}
    (hpre : xs.toAltSeq.items <+: ys) (k : Nat) (past : List Nat) (i : Nat) :
    (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).dropLast <+:
      walkRow (carryNineRule CarryNineParams.default) k ys past i := by
  cases hx : walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i with
  | nil =>
    exact List.nil_prefix
  | cons j rest =>
    cases rest with
    | nil =>
      exact List.nil_prefix
    | cons j2 rest2 =>
      have hhead : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).head? = some j := by
        simp [hx]
      have hwx := (walkRow_head?_eq_some_iff _ k xs.toAltSeq.items past i j).mp hhead
      obtain ⟨_, hm⟩ := winner_mem _ k xs.toAltSeq.items hwx
      obtain ⟨hij, hjlen, _⟩ := mem_ends _ k xs.toAltSeq.items hm
      have hcons := walkRow_cons (carryNineRule CarryNineParams.default) k xs.toAltSeq.items hwx
      rw [hx] at hcons
      have hrest : j2 :: rest2 = walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items (i :: past) j :=
        (List.cons.inj hcons).2
      have hhead2 : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items (i :: past) j).head? = some j2 := by
        rw [← hrest]; rfl
      have hwx2 := (walkRow_head?_eq_some_iff _ k xs.toAltSeq.items (i :: past) j j2).mp hhead2
      have hwy := winners_frozen_of_next_winner_zigzag hpre hwx hwx2
      have hy_cons := walkRow_cons (carryNineRule CarryNineParams.default) k ys hwy
      have ih := walkRow_dropLast_prefix_zigzag (xs := xs) hpre k (i :: past) j
      rw [← hrest] at ih
      rw [hy_cons]
      simpa only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil j2 rest2)] using
        List.cons_prefix_cons.mpr ⟨rfl, ih⟩
termination_by xs.toAltSeq.items.length - i

/-- 猜想 2（整行按切点下标版，`Zigzag` 无条件成立）：
设 `xs ys : Zigzag P`、`zs : List (Seg P)` 满足 `xs.items <+: ys.items` 与 `ys.items <+: zs`。
对任意切点下标 `m`，若第 `m` 个切点在 `xs` 上为 `j`、在 `ys` 上改写为 `j' ≠ j`，
则 `xs`、`ys`、`zs` 在前 `m` 个切点上必完全一致，且在 `zs` 上第 `m` 个切点仍为 `j'`。 -/
theorem walkRow_idx_at_most_once_zigzag {xs ys : Zigzag P} {zs : List (Seg P)}
    (hxy : xs.toAltSeq.items <+: ys.toAltSeq.items) (hyz : ys.toAltSeq.items <+: zs)
    {k : Nat} {past : List Nat} {i m j j' : Nat}
    (hx : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i)[m]? = some j)
    (hy : (walkRow (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i)[m]? = some j')
    (hne : j' ≠ j) :
    (walkRow (carryNineRule CarryNineParams.default) k zs past i)[m]? = some j' := by
  have hdl_xy := walkRow_dropLast_prefix_zigzag hxy k past i
  have hdl_xz := walkRow_dropLast_prefix_zigzag (List.IsPrefix.trans hxy hyz) k past i
  have hlen_x := (List.getElem?_eq_some_iff.mp hx).1
  -- 若 `m` 不是 `row(xs)` 的最后一项，则由非末块冻结定理 `row(ys)[m]? = some j`，矛盾
  have hm_last : m + 1 = (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).length := by
    by_contra hne_last
    have hlt_dl : m < (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).dropLast.length := by
      simp; omega
    have h1 := getElem?_of_prefix hdl_xy hlt_dl
    have h2 : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).dropLast[m]? =
        (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i)[m]? := by
      rw [List.dropLast_eq_take, List.getElem?_take_of_lt (by omega)]
    rw [h2, hx, hy] at h1
    exact hne (Option.some.inj h1.symm)
  have hdl_eq : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).dropLast =
      (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).take m := by
    rw [List.dropLast_eq_take]; congr 1; omega
  rw [hdl_eq] at hdl_xy hdl_xz
  have htxy : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).take m =
      (walkRow (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i).take m := by
    obtain ⟨t, ht⟩ := hdl_xy
    rw [← ht, List.take_append_of_le_length (by simp; omega)]
    simp [List.take_take]
  have htxz : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).take m =
      (walkRow (carryNineRule CarryNineParams.default) k zs past i).take m := by
    obtain ⟨t, ht⟩ := hdl_xz
    rw [← ht, List.take_append_of_le_length (by simp; omega)]
    simp [List.take_take]
  exact walkRow_at_most_once_fixed_prefix hxy hyz htxy (htxy.symm.trans htxz) hx hy hne

/-! ## 五、猜想 3：确认延迟精确上界 `N = 10`（单步、整行与有界视野等价） -/

/-- 猜想 3（单步版，精确常数 `N = 10`）：
对任意 `xs : Zigzag P` 与任意一般段列延长 `ys`（`xs.toAltSeq.items <+: ys`），
只要从 `i` 起首块尾为 `j` 且 `j + 10 ≤ xs.toAltSeq.items.length`，
则在 `ys` 上唯一占优块尾恒仍为 `j`（永不被改写）。
`N = 9` 有 14 段反例，故 `N = 10` 为精确最小常数。 -/
theorem confirm_delay_bound_ten_head {xs : Zigzag P} {ys : List (Seg P)}
    (hpre : xs.toAltSeq.items <+: ys) {k i j : Nat} {past : List Nat}
    (hx : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).head? = some j)
    (hdelay : j + 10 ≤ xs.toAltSeq.items.length) :
    winners (carryNineRule CarryNineParams.default) k ys past i = [j] ∧
      (walkRow (carryNineRule CarryNineParams.default) k ys past i).head? = some j := by
  have hwx := (walkRow_head?_eq_some_iff _ k xs.toAltSeq.items past i j).mp hx
  obtain ⟨j', hwy, _⟩ := rewrite_dichotomy hpre hwx
  by_cases heq : j' = j
  · subst j'
    exact ⟨hwy, (walkRow_head?_eq_some_iff _ k ys past i j).mpr hwy⟩
  · exfalso
    have hgt := (rewrite_head_gt_len_of_ne hpre hx
      ((walkRow_head?_eq_some_iff _ k ys past i j').mpr hwy) heq).1
    have hle := rewrite_jump_le_ten_of_prefix_zigzag hpre hwx hwy heq (by omega)
    omega

/-- 猜想 3（整行版，精确常数 `N = 10`）：
对任意 `xs : Zigzag P` 与任意一般段列延长 `ys`（`xs.toAltSeq.items <+: ys`），
`walkRow R k xs.toAltSeq.items past i` 中满足 `c + 10 ≤ xs.toAltSeq.items.length` 的切点前缀，
恒为 `walkRow R k ys past i` 的前缀。 -/
theorem confirm_delay_bound_ten_row {xs : Zigzag P} {ys : List (Seg P)}
    (hpre : xs.toAltSeq.items <+: ys) (k : Nat) (past : List Nat) (i : Nat) :
    (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).takeWhile
        (fun c => decide (c + 10 ≤ xs.toAltSeq.items.length)) <+:
      walkRow (carryNineRule CarryNineParams.default) k ys past i := by
  cases hx : walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i with
  | nil =>
    exact List.nil_prefix
  | cons j rest =>
    by_cases h10 : j + 10 ≤ xs.toAltSeq.items.length
    · have hhead : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).head? = some j := by
        simp [hx]
      have hwx := (walkRow_head?_eq_some_iff _ k xs.toAltSeq.items past i j).mp hhead
      obtain ⟨_, hm⟩ := winner_mem _ k xs.toAltSeq.items hwx
      obtain ⟨hij, hjlen, _⟩ := mem_ends _ k xs.toAltSeq.items hm
      have hcons := walkRow_cons (carryNineRule CarryNineParams.default) k xs.toAltSeq.items hwx
      rw [hx] at hcons
      have hrest : rest = walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items (i :: past) j :=
        (List.cons.inj hcons).2
      obtain ⟨hwy, _⟩ := confirm_delay_bound_ten_head hpre hhead h10
      have hy_cons := walkRow_cons (carryNineRule CarryNineParams.default) k ys hwy
      have ih := confirm_delay_bound_ten_row (xs := xs) hpre k (i :: past) j
      rw [← hrest] at ih
      rw [List.takeWhile_cons, decide_eq_true h10, hy_cons]
      exact List.cons_prefix_cons.mpr ⟨rfl, ih⟩
    · rw [List.takeWhile_cons, decide_eq_false h10]
      exact List.nil_prefix
termination_by xs.toAltSeq.items.length - i

/-- 辅助引理：`Zigzag` 的任意前缀仍构成主线 `Zigzag`。 -/
theorem zigzag_take (z : Zigzag P) (m : Nat) :
    ∃ z' : Zigzag P, z'.toAltSeq.items = z.toAltSeq.items.take m := by
  have halt : (z.toAltSeq.items.take m).IsChain (fun a b => a.dir ≠ b.dir) := by
    apply List.isChain_iff_getElem.mpr
    intro idx hidx
    simp only [List.length_take] at hidx
    have hidx' : idx + 1 < z.toAltSeq.items.length := by omega
    simpa [List.getElem_take] using (zigzag_adj_join_alt z hidx').1
  have hjoin : ∀ p ∈ (z.toAltSeq.items.take m).zip (z.toAltSeq.items.take m).tail,
      p.1.zigEnd = p.2.zigStart := by
    intro p hp
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
    simp only [List.length_zip, List.length_tail, List.length_take] at hidx
    have hidx' : idx + 1 < z.toAltSeq.items.length := by omega
    have h1 : ((z.toAltSeq.items.take m).zip (z.toAltSeq.items.take m).tail)[idx]'(by simp; omega) =
        (z.toAltSeq.items[idx]'(by omega), z.toAltSeq.items[idx + 1]'hidx') := by
      simp only [List.getElem_zip, List.getElem_tail, List.getElem_take]
    rw [h1]
    exact (zigzag_adj_join_alt z hidx').2
  exact ⟨⟨⟨z.toAltSeq.items.take m, halt⟩, hjoin⟩, rfl⟩

/-- 猜想 4 理论桥梁（有界视野精确等价定理）：
对任意线性序 `P` 与任意 `xs : Zigzag P`，若从 `i` 起首块尾为 `j`，
则「在一切长度的 `Zigzag P` 延长上永不被改写」精确等价于
「在一切长度不超过 `j + 10` 的 `Zigzag P` 延长上不被改写」。 -/
theorem neverRewritten_iff_bounded_ten {xs : Zigzag P} {k i j : Nat} {past : List Nat}
    (hx : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).head? = some j) :
    (∀ ys : Zigzag P, xs.toAltSeq.items <+: ys.toAltSeq.items →
        (walkRow (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i).head? = some j) ↔
      (∀ ys : Zigzag P, xs.toAltSeq.items <+: ys.toAltSeq.items →
        ys.toAltSeq.items.length ≤ j + 10 →
        (walkRow (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i).head? = some j) := by
  constructor
  · intro hall ys hpre _
    exact hall ys hpre
  · intro hbdd ys hpre
    by_cases hlen : ys.toAltSeq.items.length ≤ j + 10
    · exact hbdd ys hpre hlen
    · by_cases hxs10 : j + 10 ≤ xs.toAltSeq.items.length
      · exact (confirm_delay_bound_ten_head hpre hx hxs10).2
      · obtain ⟨ys10, hys10⟩ := zigzag_take ys (j + 10)
        have hpre1 : xs.toAltSeq.items <+: ys10.toAltSeq.items := by
          rw [hys10]
          obtain ⟨t, ht⟩ := hpre
          rw [← ht, List.take_append, List.take_of_length_le (by omega)]
          exact List.prefix_append _ _
        have hpre2 : ys10.toAltSeq.items <+: ys.toAltSeq.items := by
          rw [hys10]; exact List.take_prefix _ _
        have hlen10 : ys10.toAltSeq.items.length = j + 10 := by
          rw [hys10, List.length_take]; omega
        have h10 := hbdd ys10 hpre1 (by omega)
        exact (confirm_delay_bound_ten_head hpre2 h10 (by omega)).2

end

end ChanLab.Tower
