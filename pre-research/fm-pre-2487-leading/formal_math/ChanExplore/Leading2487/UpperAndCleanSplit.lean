import ChanExplore.Leading2487.Relations

/-!
# 票 #2487 与 #2476、#2477 的关系：前导单元升层表示、上层交替、上层成核与 `cleanSplitRule` 对照

本模块回答票面关于 #2476（九段升级与 `cleanSplitRule`）及 #2477（上层段列是否交替）的全部问题，
全部结论均以 Lean 内核定理或内核见证证立：

1. **C 前导单元升层表示**：
   - `coarsen_singleton_eq`：单段前导块 `[i, i + 1)` 升层后逐字段等于底层段 `xs[i]`；
   - `coarsen_lead_span_fields`：多段前导块 `[i, s)` 升层后成为上一层的一段，方向取首段 `xs[i].dir`，
     区间取 `[i, s)` 凸包，入口价取 `xs[i].entry`，出口价取 `xs[s - 1].exit`。
2. **与 #2477（上层段列交替）的关系**：
   - `ascend_odd_blocks_alternating`：底层 `AltSeq` 经 `.firstSegment` 升层时，只要所有块长为奇数，
     第 1 层段列必然严格方向交替；
   - `zigzag_c1a_c1b_upper_alternating`：在任意共端折线 `Zigzag` 上，C1a 与 C1b 第 0 层每块长度恒为 1 或 3（全奇数），
     故其第 1 层段列必然保持严格交替；
   - 反例 1（B1 在 `Zigzag` 上破坏第 1 层交替）：7 段 `zigB1BreakAlt7` 上 B1 切 `[0, 4, 7]`（首块偶长 4），第 1 层两段同向 `.down`；
   - 反例 2（C1b 在跳空 `AltSeq` 上破坏第 1 层交替）：5 段 `altGap5` 上 C1b 切 `[0, 2, 5]`（前导块偶长 2），第 1 层两段同向 `.down`。
3. **C 前导单元对上一层成核的双向影响**：
   - 提前混入成核见证 `zigCLeadMixedSeed7`（7 段 `Zigzag`）：C1aAll / C1bAll 第 0 层切 `[0, 1, 4, 7]`，
     第 1 层由「1 个底层前导段 + 2 个中枢块」提前拼成上层中枢并在第 1 层切出 `[0, 7]`；而 B4 第 1 层仅 2 段无法成核；
   - 推迟/传递前导不成核见证 `zigCleanLead10`（10 段 `Zigzag`）：拆出前导段使第 1 层 4 段在方向与区间上逐段同构于 `b10323`，
     第 1 层起点 0 不成核、起点 1 才成核，将前导段问题自相似传递到上一层。
4. **与 #2476（`cleanSplitRule`）的关系**：
   - `cleanSplitRule_first_block_eq_B1`：在 `.fresh` 且 `cleanNineAt xs s = true` 时，`cleanSplitRule` 的首块右端
     与 B1 完全一致，均为 `s + 3`（将 `[i, s)` 并入首块 `[i, s + 3)`）；
   - `cleanNine_skip_lead_upper_seed_at_one`：按 C 将 `[i, s)` 单拆出前导段后，洁净九段三组仍在上层位置 1 成核，
     但位置 0 不一定成核（由 `zigCleanLead10` 证伪）；
   - 在 `zigCleanLead10` 上统一内核对照 `cleanSplitRule`、B1/B4、C1a/C1b、A0 的第 0 层切点、第 1 层交替与第 1 层起点 0 成核。
-/

namespace ChanExplore.Leading2487

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Proofs.CleanSplit

universe u

section CoarsenLeadRepresentation

variable {P : Type u} [LinearOrder P]

/-- **单段前导块升层定理**：单段 `[i, i + 1)` 经 `BlockRule.coarsen` 升层后，
逐字段等于底层原段 `xs[i]`（方向、区间、来源、入口价、出口价完全保持）。 -/
theorem coarsen_singleton_eq (xs : List (Seg P)) {i : Nat} (hi : i < xs.length)
    (dir : CoarseDirPolicy) :
    BlockRule.coarsen xs i (i + 1) dir = some (xs[i]'hi) := by
  have hex : xs.extract i (i + 1) = [xs[i]'hi] := by
    apply List.ext_getElem
    · simp [List.extract]; omega
    · intro n hn _
      simp [List.extract] at hn
      have hn0 : n = 0 := by omega
      subst hn0
      simp [List.extract]
  unfold BlockRule.coarsen
  simp only [show i < i + 1 ∧ i + 1 ≤ xs.length by omega, and_self, ↓reduceIte, hex]
  cases dir
  rfl

/-- **多段前导块升层字段定理**：任意非空前导块 `[i, s)`（`i < s ≤ xs.length`）经 `BlockRule.coarsen` 升层后，
存在上层段 `g`，其方向为 `xs[i].dir`，区间为 `[i, s)` 各段区间的凸包，入口价为 `xs[i].entry`，出口价为 `xs[s - 1].exit`。 -/
theorem coarsen_lead_span_fields (xs : List (Seg P)) {i s : Nat} (his : i < s) (hs : s ≤ xs.length) :
    ∃ g : Seg P,
      BlockRule.coarsen xs i s .firstSegment = some g ∧
      g.dir = (xs[i]'(by omega)).dir ∧
      g.entry = (xs[i]'(by omega)).entry ∧
      g.exit = (xs[s - 1]'(by omega)).exit ∧
      ∃ tail, xs.extract i s = (xs[i]'(by omega)) :: tail ∧
        g.range = hullInterval (xs[i]'(by omega)).range (tail.map Seg.range) := by
  have hlen : (xs.extract i s).length = s - i := by simp [List.extract]; omega
  cases hex : xs.extract i s with
  | nil => rw [hex] at hlen; simp at hlen; omega
  | cons hd tail =>
    have hhd : hd = xs[i]'(by omega) := by
      have h0 : 0 < (xs.extract i s).length := by omega
      have hget : (xs.extract i s)[0]'h0 = xs[i]'(by omega) := by
        simp [List.extract]
      rw [← hget]
      simp [hex]
    subst hhd
    have hlast : (xs[i]'(by omega) :: tail).getLast (List.cons_ne_nil _ tail) = xs[s - 1]'(by omega) := by
      have hidx : s - i - 1 < (xs[i]'(by omega) :: tail).length := by rw [← hex]; omega
      rw [List.getLast_eq_getElem]
      have hlen2 : (xs[i]'(by omega) :: tail).length - 1 = s - i - 1 := by rw [← hex, hlen]
      have htl : tail.length = s - i - 1 := by simp only [List.length_cons] at hlen2; omega
      have hget_last : (xs[i]'(by omega) :: tail)[(xs[i]'(by omega) :: tail).length - 1]'(by simp) =
          (xs.extract i s)[s - i - 1]'(by omega) := by
        simp [hex, htl]
      rw [hget_last]
      simp only [List.extract, List.getElem_take, List.getElem_drop]
      congr 1; omega
    have hexit : ((xs[i]'(by omega) :: tail).getLast (List.cons_ne_nil _ tail)).exit =
        (xs[s - 1]'(by omega)).exit := congrArg Seg.exit hlast
    unfold BlockRule.coarsen
    simp only [his, hs, and_self, ↓reduceIte, hex]
    refine ⟨_, rfl, rfl, rfl, hexit, tail, rfl, rfl⟩

end CoarsenLeadRepresentation

section UpperAlternation2477

variable {P : Type u} [LinearOrder P]

/-- 在任意 `AltSeq P` 中，任意两段的方向是否相等由其下标奇偶性决定。 -/
theorem altSeq_dir_eq_iff_parity (base : AltSeq P) {a b : Nat}
    (ha : a < base.items.length) (hb : b < base.items.length) :
    (base.items[a]'ha).dir = (base.items[b]'hb).dir ↔ a % 2 = b % 2 := by
  have hstep : ∀ k (hk : k + 1 < base.items.length),
      (base.items[k + 1]'hk).dir = (base.items[k]'(by omega)).dir.flip := by
    intro k hk
    have hne := List.isChain_iff_getElem.mp base.alternating k hk
    cases h1 : (base.items[k]'(by omega)).dir <;> cases h2 : (base.items[k + 1]'hk).dir <;>
      simp_all [Dir.flip]
  have hparity : ∀ k (hk : k < base.items.length),
      (base.items[k]'hk).dir =
        if k % 2 = 0 then (base.items[0]'(by omega)).dir
        else (base.items[0]'(by omega)).dir.flip := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      rw [hstep k hk, ih (by omega)]
      by_cases he : k % 2 = 0
      · have hne : (k + 1) % 2 ≠ 0 := by omega
        simp [he, hne]
      · have he2 : (k + 1) % 2 = 0 := by omega
        simp only [he, ↓reduceIte, he2]
        cases (base.items[0]'(by omega)).dir <;> rfl
  rw [hparity a ha, hparity b hb]
  by_cases ha0 : a % 2 = 0 <;> by_cases hb0 : b % 2 = 0
  · simp [ha0, hb0]
  · have hne_d : (base.items[0]'(by omega)).dir ≠ (base.items[0]'(by omega)).dir.flip := by
      cases (base.items[0]'(by omega)).dir <;> decide
    have hne_p : a % 2 ≠ b % 2 := by omega
    simp [ha0, hb0, hne_d]
    omega
  · have hne_d : (base.items[0]'(by omega)).dir.flip ≠ (base.items[0]'(by omega)).dir := by
      cases (base.items[0]'(by omega)).dir <;> decide
    simp [ha0, hb0, hne_d]
  · have h1 : a % 2 = 1 := by omega
    have h2 : b % 2 = 1 := by omega
    simp [h1, h2]

private theorem mapM_coarsen_get_dir (xs : List (Seg P)) (pairs : List (Nat × Nat))
    (bs : List (Seg P))
    (hm : pairs.mapM (fun p => BlockRule.coarsen xs p.1 p.2 .firstSegment) = some bs) :
    ∃ hlen : bs.length = pairs.length,
      ∀ (k : Nat) (hk : k < pairs.length),
        ∃ (hi : pairs[k].1 < xs.length),
          (bs[k]'(hlen ▸ hk)).dir = (xs[pairs[k].1]'hi).dir := by
  induction pairs generalizing bs with
  | nil =>
    simp at hm; subst bs
    exact ⟨rfl, fun k hk => by simp at hk⟩
  | cons p ps ih =>
    simp only [List.mapM_cons, bind, Option.bind] at hm
    cases hc : BlockRule.coarsen xs p.1 p.2 .firstSegment with
    | none => simp [hc] at hm
    | some u =>
      rw [hc] at hm
      cases hrest : ps.mapM (fun q => BlockRule.coarsen xs q.1 q.2 .firstSegment) with
      | none => simp [hrest] at hm
      | some us =>
        rw [hrest] at hm
        simp only [pure, Option.some.injEq] at hm
        subst bs
        obtain ⟨hlen, hget⟩ := ih us hrest
        refine ⟨by simp [hlen], ?_⟩
        intro k hk
        cases k with
        | zero =>
          unfold BlockRule.coarsen at hc
          split at hc
          · rename_i hbd
            have h1 : p.1 < xs.length := by omega
            have hne : (xs.extract p.1 p.2).length = p.2 - p.1 := by simp [List.extract]; omega
            cases hex : xs.extract p.1 p.2 with
            | nil => rw [hex] at hne; simp at hne; omega
            | cons hd tail =>
              simp only [hex, Option.some.injEq] at hc
              subst u
              have hhd : hd = xs[p.1]'h1 := by
                have h0 : 0 < (xs.extract p.1 p.2).length := by omega
                have hg : (xs.extract p.1 p.2)[0]'h0 = xs[p.1]'h1 := by simp [List.extract]
                rw [← hg]; simp [hex]
              subst hhd
              exact ⟨h1, rfl⟩
          · contradiction
        | succ k' =>
          exact hget k' (by simp at hk; omega)

/-- **奇数长块保上层交替定理（#2477）**：
对任意底层 `AltSeq P`，若经 `.firstSegment` 升层所用局部切点 `lc` 的每块长度均为奇数，
则升层所得第 1 层段列 `up.items` 必然严格方向交替。 -/
theorem ascend_odd_blocks_alternating (base : AltSeq P) {row lc : List Nat} {up : Stage P}
    (hasc : (Stage.bottom base).ascend .firstSegment row = some (lc, up))
    (hodd : ∀ p ∈ lc.zip lc.tail, (p.2 - p.1) % 2 = 1)
    (hinc : lc.IsChain (· < ·)) :
    up.items.IsChain (fun a b => a.dir ≠ b.dir) := by
  unfold Stage.ascend at hasc
  split at hasc
  · contradiction
  · rename_i hgood
    let localCuts := row.map (fun j => (Stage.bottom base).raw.idxOf j)
    change ((localCuts.zip localCuts.tail).mapM (fun p => BlockRule.coarsen base.items p.1 p.2 .firstSegment)).bind
      (fun bs => some (localCuts, Stage.mk bs row)) = some (lc, up) at hasc
    cases hm : (localCuts.zip localCuts.tail).mapM (fun p => BlockRule.coarsen base.items p.1 p.2 .firstSegment) with
    | none => simp [hm] at hasc
    | some bs =>
      simp only [hm, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hasc
      obtain ⟨rfl, rfl⟩ := hasc
      obtain ⟨hlen, hget⟩ := mapM_coarsen_get_dir base.items (localCuts.zip localCuts.tail) bs hm
      apply List.isChain_iff_getElem.mpr
      intro k hk
      dsimp only at hk ⊢
      have hk1 : k < (localCuts.zip localCuts.tail).length := by omega
      have hk2 : k + 1 < (localCuts.zip localCuts.tail).length := by omega
      obtain ⟨h1, hd1⟩ := hget k hk1
      obtain ⟨h2, hd2⟩ := hget (k + 1) hk2
      rw [hd1, hd2]
      have hp1 : (localCuts.zip localCuts.tail)[k]'hk1 =
          (localCuts[k]'(by simp at hk1; omega), localCuts[k + 1]'(by simp at hk1; omega)) := by
        simp [List.getElem_zip, List.getElem_tail]
      have hp2 : (localCuts.zip localCuts.tail)[k + 1]'hk2 =
          (localCuts[k + 1]'(by simp at hk2; omega), localCuts[k + 2]'(by simp at hk2; omega)) := by
        simp [List.getElem_zip, List.getElem_tail]
      have hmem1 : (localCuts[k]'(by simp at hk1; omega), localCuts[k + 1]'(by simp at hk1; omega)) ∈
          localCuts.zip localCuts.tail := by
        rw [← hp1]; exact List.getElem_mem hk1
      have hodd1 := hodd _ hmem1
      have hlt1 : localCuts[k]'(by simp at hk1; omega) < localCuts[k + 1]'(by simp at hk1; omega) :=
        List.isChain_iff_getElem.mp hinc k (by simp at hk1; omega)
      have hpar_ne : ((localCuts.zip localCuts.tail)[k]'hk1).1 % 2 ≠
          ((localCuts.zip localCuts.tail)[k + 1]'hk2).1 % 2 := by
        rw [hp1, hp2]; dsimp only; omega
      intro heq_dir
      exact hpar_ne ((altSeq_dir_eq_iff_parity base h1 h2).mp heq_dir)

/-- 在任意 `Zigzag P` 上，C1a 步进的每块长度为 1 或 3（全奇数）。 -/
theorem ruleC1a_step_odd (sub : BlockRule.{u}) (xs : List (Seg P)) (p : List Nat) (i j sc : Nat)
    (hr : (ruleC1a 0 sub).rank 0 xs p i j = some sc) : (j - i) % 2 = 1 := by
  simp only [ruleC1a, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true] at hr
  split at hr
  · split at hr
    · rename_i hj; have := beq_iff_eq.mp hj; omega
    · contradiction
  · split at hr
    · split at hr
      · rename_i hj; have := beq_iff_eq.mp hj; omega
      · contradiction
    · contradiction

/-- 在任意 `Zigzag P` 上，C1b 步进的每块长度为 1 或 3（全奇数，依赖 `zigzag_firstSeedFrom_le_succ`）。 -/
theorem ruleC1b_zigzag_step_odd (sub : BlockRule.{u}) (z : Zigzag P) (p : List Nat) (i j sc : Nat)
    (hr : (ruleC1b 0 sub).rank 0 z.val.items p i j = some sc) : (j - i) % 2 = 1 := by
  simp only [ruleC1b, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true] at hr
  cases hf : firstSeedFrom z.val.items i with
  | none => simp [hf] at hr
  | some s =>
    simp only [hf] at hr
    rcases zigzag_firstSeedFrom_le_succ z hf with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte] at hr
      split at hr
      · rename_i hj; have := beq_iff_eq.mp hj; omega
      · contradiction
    · have hne : (i + 1 == i) = false := beq_false_of_ne (by omega)
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hr
      split at hr
      · rename_i hj; have := beq_iff_eq.mp hj; omega
      · contradiction

/-- 推论：对任意共端折线 `Zigzag P`，若 C1a 或 C1b（`d = 0`）的第 0 层规范切点行升层得 `up`，
则 `up.items` 必然严格方向交替（不破坏 #2477 交替性）。 -/
private theorem walk_odd_of_rank_odd {r : BlockRule.{u}} {xs : List (Seg P)} {p : List Nat}
    {i : Nat} {tail : List Nat}
    (w : Walk r 0 xs p i tail)
    (hodd_rank : ∀ p' a b sc, r.rank 0 xs p' a b = some sc → (b - a) % 2 = 1) :
    ∀ q ∈ (i :: tail).zip tail, (q.2 - q.1) % 2 = 1 := by
  induction w with
  | stop => simp
  | @step p i j js hwin _ ih =>
    obtain ⟨sc, hm⟩ := winner_mem r 0 xs hwin
    obtain ⟨_, _, hr⟩ := mem_ends r 0 xs hm
    intro q hq
    simp only [List.zip_cons_cons, List.mem_cons] at hq
    rcases hq with rfl | htail
    · exact hodd_rank p i j sc hr
    · exact ih q htail

theorem zigzag_c1a_upper_alternating (sub : BlockRule.{u}) (z : Zigzag P)
    (t : LocalCanonicalDecomp (ruleC1a 0 sub) .firstSegment z.val)
    {row : List Nat} {rows : List (List Nat)} (hcuts : t.val.cuts = row :: rows)
    {lc : List Nat} {up : Stage P} (hasc : (Stage.bottom z.val).ascend .firstSegment row = some (lc, up)) :
    up.items.IsChain (fun a b => a.dir ≠ b.dir) := by
  have hrun := run_of_localCanonical t.val t.property.2
  rw [hcuts] at hrun
  cases hrun with
  | @next _ _ _ _ lc' up' hasc' hdet _ =>
    rw [hasc'] at hasc
    simp only [Option.some.injEq, Prod.mk.injEq] at hasc
    obtain ⟨rfl, rfl⟩ := hasc
    obtain ⟨tail, rfl, hw⟩ := blocks_walk (ruleC1a 0 sub) 0 z.val.items hdet
    have hgeom := (walk_geometry (ruleC1a 0 sub) 0 z.val.items .firstSegment hw (Nat.zero_le _)).1
    have hodd := walk_odd_of_rank_odd hw (ruleC1a_step_odd sub z.val.items)
    exact ascend_odd_blocks_alternating z.val hasc' hodd hgeom

theorem zigzag_c1b_upper_alternating (sub : BlockRule.{u}) (z : Zigzag P)
    (t : LocalCanonicalDecomp (ruleC1b 0 sub) .firstSegment z.val)
    {row : List Nat} {rows : List (List Nat)} (hcuts : t.val.cuts = row :: rows)
    {lc : List Nat} {up : Stage P} (hasc : (Stage.bottom z.val).ascend .firstSegment row = some (lc, up)) :
    up.items.IsChain (fun a b => a.dir ≠ b.dir) := by
  have hrun := run_of_localCanonical t.val t.property.2
  rw [hcuts] at hrun
  cases hrun with
  | @next _ _ _ _ lc' up' hasc' hdet _ =>
    rw [hasc'] at hasc
    simp only [Option.some.injEq, Prod.mk.injEq] at hasc
    obtain ⟨rfl, rfl⟩ := hasc
    obtain ⟨tail, rfl, hw⟩ := blocks_walk (ruleC1b 0 sub) 0 z.val.items hdet
    have hgeom := (walk_geometry (ruleC1b 0 sub) 0 z.val.items .firstSegment hw (Nat.zero_le _)).1
    have hodd := walk_odd_of_rank_odd hw (ruleC1b_zigzag_step_odd sub z)
    exact ascend_odd_blocks_alternating z.val hasc' hodd hgeom

end UpperAlternation2477

section CleanSplitRelation2476

variable {P : Type u} [LinearOrder P]

/-- **与 #2476 `cleanSplitRule` 首块一致性定理**：
当 `evalCleanSplitState xs past i = .fresh`、`firstSeedFrom xs i = some s` 且 `cleanNineAt xs s = true` 时，
`cleanSplitRule` 的唯一合法且占优首块右端为 `s + 3`（将前导段 `[i, s)` 并入首块 `[i, s + 3)`，与 B1 相同）。 -/
theorem cleanSplitRule_first_block_absorbs_lead (k : Nat) (xs : List (Seg P)) (past : List Nat)
    {i s : Nat}
    (hst : evalCleanSplitState xs past i = .fresh)
    (hseed : firstSeedFrom xs i = some s)
    (hclean : cleanNineAt xs s = true) :
    cleanSplitRule.rank k xs past i (s + 3) = some 2 ∧
    (∀ j, (cleanSplitRule.rank k xs past i j).isSome = true → j = s + 3) ∧
    (ruleB1 0 cleanSplitRule).rank 0 xs past i (s + 3) = some 0 := by
  have ht := cleanSplit_online_timing_cleanNine k xs past hst hseed hclean
  refine ⟨ht.1, ?_, by simp [ruleB1, hseed]⟩
  intro j hj
  obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp hj
  change cleanSplitScore xs past i j = some sc at hsc
  unfold cleanSplitScore at hsc
  cases hc : cleanSplitClass xs past i j with
  | none => simp [hc] at hsc
  | some cls =>
    unfold cleanSplitClass at hc
    split at hc
    · contradiction
    · simp only [hst, hseed] at hc
      split at hc
      · contradiction
      · simp at hc
        exact hc.1

/-- **洁净九段改按 C 拆出前导段时的上层成核位置定理**：
对任意 `xs` 与 `i < s` 且 `cleanNineAt xs s = true`，若把 `[i, s)` 单拆为前导块 `gLead`，
再把 `[s, s + 3)`、`[s + 3, s + 6)`、`[s + 6, s + 9)` 粗化为 `g1, g2, g3`，
则 4 段序列 `[gLead, g1, g2, g3]` 在位置 1 必成核（`CanSeedCenter ... 1 = true`），
而位置 0 是否成核无一般保证（反例见下方 `zigCleanLead10`）。 -/
theorem cleanNine_skip_lead_upper_seed_at_one (xs : List (Seg P)) {i s : Nat}
    (his : i < s) (hclean : cleanNineAt xs s = true) (dir : CoarseDirPolicy) :
    ∃ gLead g1 g2 g3 : Seg P,
      BlockRule.coarsen xs i s dir = some gLead ∧
      BlockRule.coarsen xs s (s + 3) dir = some g1 ∧
      BlockRule.coarsen xs (s + 3) (s + 6) dir = some g2 ∧
      BlockRule.coarsen xs (s + 6) (s + 9) dir = some g3 ∧
      Center.CanSeedCenter [gLead, g1, g2, g3] 1 = true ∧
      (Center.window? [gLead, g1, g2, g3] 1 4).isSome = true := by
  obtain ⟨g1, g2, g3, h1, h2, h3, hcan0, _⟩ :=
    cleanNine_coarsen_upper_seeds xs (le_refl s) hclean dir
  have hlen : s + 9 ≤ xs.length := by
    unfold BlockRule.coarsen at h3
    split at h3
    · rename_i hbd; exact hbd.2
    · contradiction
  obtain ⟨gLead, hLead⟩ := coarsen_exists xs dir his (by omega)
  have hcan1 : Center.CanSeedCenter [gLead, g1, g2, g3] 1 = true := by
    unfold Center.CanSeedCenter at hcan0 ⊢
    exact hcan0
  have hwin1 : (Center.window? [gLead, g1, g2, g3] 1 4).isSome = true :=
    (window3_isSome_iff_canSeed [gLead, g1, g2, g3] 1).mpr hcan1
  exact ⟨gLead, g1, g2, g3, hLead, h1, h2, h3, hcan1, hwin1⟩

end CleanSplitRelation2476

section ConcreteUpperWitnesses

private abbrev DU : BlockRule := carryNineRule CarryNineParams.default

/-- 7 段共端折线 `1, 0, 3, 2, 3, 2, 3, 2`：
B1 切 `[0, 4, 7]`（首块偶长 4），第 1 层两段起笔同向 `.down`（破坏交替）；
C1a / C1b 切 `[0, 1, 4, 7]`（块长 `1, 3, 3`），第 1 层三段严格交替 `[.down, .up, .down]`。 -/
def altB1BreakAlt7 : AltSeq Nat := ⟨segsOfPrices [1, 0, 3, 2, 3, 2, 3, 2], by decide +kernel⟩

def zigB1BreakAlt7 : Zigzag Nat := ⟨altB1BreakAlt7, by decide +kernel⟩

/-- 7 段共端折线 `1, 0, 3, 2, 3, 0, 1, 0`：
C1aAll / C1bAll 第 0 层切 `[0, 1, 4, 7]`，粗化后第 1 层 3 段为
`[前导段 [0, 1], 中枢块 [0, 3], 中枢块 [0, 3]]`，公共交 `[0, 1]` 非空，
于第 1 层由「1 个底层前导段 + 2 个中枢块」提前拼出上层中枢，产出 2 层规范塔 `[[0, 1, 4, 7], [0, 7]]`；
而 B4 第 0 层切 `[0, 4, 7]`，第 1 层仅 2 段无法成核，产出 1 层规范塔 `[[0, 4, 7]]`。 -/
def altCLeadMixedSeed7 : AltSeq Nat := ⟨segsOfPrices [1, 0, 3, 2, 3, 0, 1, 0], by decide +kernel⟩

def zigCLeadMixedSeed7 : Zigzag Nat := ⟨altCLeadMixedSeed7, by decide +kernel⟩

/-- 10 段共端折线 `1, 0, 3, 2, 3, 2, 3, 2, 3, 2, 3`（1 段前导 + 9 段洁净核）：
- `cleanNineAt xs 1 = true`，`CanSeedCenter xs 0 = false`；
- `cleanSplitRule` 与 B1/B4 第 0 层切 `[0, 4, 7, 10]`：第 1 层 3 段位置 0 成核，但段 0 与段 1 同向 `.down`（破坏交替）；
- C1a/C1b（及仿 C 拆前导三分）第 0 层切 `[0, 1, 4, 7, 10]`：第 1 层 4 段严格交替，但 4 段方向与区间逐段等于 `b10323`，
  第 1 层位置 0 不成核、位置 1 成核（前导不成核问题自相似上传一层）；
- A0 得空塔 `[]`。 -/
def altCleanLead10 : AltSeq Nat := ⟨segsOfPrices [1, 0, 3, 2, 3, 2, 3, 2, 3, 2, 3], by decide +kernel⟩

def zigCleanLead10 : Zigzag Nat := ⟨altCleanLead10, by decide +kernel⟩

private def mkTwoRowTower (r : BlockRule.{0}) (dir : CoarseDirPolicy) (base : AltSeq Nat)
    (r0 r1 : CutChain base.items.length)
    (hnest : ∀ j ∈ r1.marks, j ∈ r0.marks)
    (h0 : r0.anchoredZero) (h1 : r1.anchoredZero)
    (hreal : (realize dir (Stage.bottom base) [r0.marks, r1.marks]).isSome = true) :
    LevelTower r dir base where
  partition := ⟨[r0, r1], by
    intro p hp
    simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp
    exact hnest⟩
  anchored := by
    intro row hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact h0
    · exact h1
  realized := hreal

/-- 上层交替破坏、上层成核双向影响以及与 `cleanSplitRule` 对照的统一内核见证定理。 -/
theorem upper_and_cleanSplit_witnesses_eval :
    -- 1. zigB1BreakAlt7（7 段）：B1 破坏第 1 层交替，C1a/C1b 保持第 1 层交替
    let rB1_7 : CutChain altB1BreakAlt7.items.length :=
      ⟨[0, 4, 7], by decide +kernel, by decide +kernel, by decide +kernel⟩
    let rC_7 : CutChain altB1BreakAlt7.items.length :=
      ⟨[0, 1, 4, 7], by decide +kernel, by decide +kernel, by decide +kernel⟩
    let tB1_7 := mkOneRowTower (ruleB1 0 DU) .firstSegment altB1BreakAlt7 rB1_7 (by decide +kernel) (by decide +kernel)
    let tC1a_7 := mkOneRowTower (ruleC1a 0 DU) .firstSegment altB1BreakAlt7 rC_7 (by decide +kernel) (by decide +kernel)
    let upB1_7 := ((Stage.bottom altB1BreakAlt7).ascend .firstSegment [0, 4, 7]).map (fun p => p.2.items.map Seg.dir)
    let upC_7 := ((Stage.bottom altB1BreakAlt7).ascend .firstSegment [0, 1, 4, 7]).map (fun p => p.2.items.map Seg.dir)
    -- 2. altGap5（5 段跳空）：C1b 切 [0, 2, 5] 破坏第 1 层交替
    let upC1b_g5 := ((Stage.bottom altGap5).ascend .firstSegment [0, 2, 5]).map (fun p => p.2.items.map Seg.dir)
    -- 3. zigCLeadMixedSeed7（7 段）：C1aAll/C1bAll 将前导段混入第 1 层提前成核（2 层塔），B4 仅 1 层
    let r0_mix : CutChain altCLeadMixedSeed7.items.length :=
      ⟨[0, 1, 4, 7], by decide +kernel, by decide +kernel, by decide +kernel⟩
    let r1_mix : CutChain altCLeadMixedSeed7.items.length :=
      ⟨[0, 7], by decide +kernel, by decide +kernel, by decide +kernel⟩
    let tC1aAll_mix := mkTwoRowTower ruleC1aAll .firstSegment altCLeadMixedSeed7 r0_mix r1_mix
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    let tC1bAll_mix := mkTwoRowTower ruleC1bAll .firstSegment altCLeadMixedSeed7 r0_mix r1_mix
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    let rB4_mix : CutChain altCLeadMixedSeed7.items.length :=
      ⟨[0, 4, 7], by decide +kernel, by decide +kernel, by decide +kernel⟩
    let tB4_mix := mkOneRowTower ruleB4 .firstSegment altCLeadMixedSeed7 rB4_mix (by decide +kernel) (by decide +kernel)
    -- 4. zigCleanLead10（10 段洁净九段带前导）：cleanSplitRule / B1 / C1b / A0 完整对照
    let rCS_10 : CutChain altCleanLead10.items.length :=
      ⟨[0, 4, 7, 10], by decide +kernel, by decide +kernel, by decide +kernel⟩
    let rC_10 : CutChain altCleanLead10.items.length :=
      ⟨[0, 1, 4, 7, 10], by decide +kernel, by decide +kernel, by decide +kernel⟩
    let tCS_10 := mkOneRowTower cleanSplitRule .firstSegment altCleanLead10 rCS_10 (by decide +kernel) (by decide +kernel)
    let tB1_10 := mkOneRowTower (ruleB1 0 DU) .firstSegment altCleanLead10 rCS_10 (by decide +kernel) (by decide +kernel)
    let tC1b_10 := mkOneRowTower (ruleC1b 0 DU) .firstSegment altCleanLead10 rC_10 (by decide +kernel) (by decide +kernel)
    let tA0_10 := emptyTower (ruleA0 0 DU) .firstSegment altCleanLead10
    let upCS_10 := ((Stage.bottom altCleanLead10).ascend .firstSegment [0, 4, 7, 10]).map
      (fun p => (p.2.items.map (fun s => (s.dir, s.range.lo, s.range.hi)),
                 CanSeedCenter p.2.items 0))
    let upC_10 := ((Stage.bottom altCleanLead10).ascend .firstSegment [0, 1, 4, 7, 10]).map
      (fun p => (p.2.items.map (fun s => (s.dir, s.range.lo, s.range.hi)),
                 CanSeedCenter p.2.items 0, CanSeedCenter p.2.items 1))
    (ValidDecomp tB1_7 = true ∧ IsLocalCanonical tB1_7 = true ∧ upB1_7 = some [.down, .down] ∧
      ValidDecomp tC1a_7 = true ∧ IsLocalCanonical tC1a_7 = true ∧ upC_7 = some [.down, .up, .down]) ∧
    (upC1b_g5 = some [.down, .down]) ∧
    (ValidDecomp tC1aAll_mix = true ∧ IsLocalCanonical tC1aAll_mix = true ∧
      tC1aAll_mix.cuts = [[0, 1, 4, 7], [0, 7]] ∧
      ValidDecomp tC1bAll_mix = true ∧ IsLocalCanonical tC1bAll_mix = true ∧
      tC1bAll_mix.cuts = [[0, 1, 4, 7], [0, 7]] ∧
      ValidDecomp tB4_mix = true ∧ IsLocalCanonical tB4_mix = true ∧ tB4_mix.cuts = [[0, 4, 7]]) ∧
    (CanSeedCenter altCleanLead10.items 0 = false ∧
      firstSeedFrom altCleanLead10.items 0 = some 1 ∧
      cleanNineAt altCleanLead10.items 1 = true ∧
      ValidDecomp tCS_10 = true ∧ IsLocalCanonical tCS_10 = true ∧ tCS_10.cuts = [[0, 4, 7, 10]] ∧
      ValidDecomp tB1_10 = true ∧ IsLocalCanonical tB1_10 = true ∧ tB1_10.cuts = [[0, 4, 7, 10]] ∧
      ValidDecomp tC1b_10 = true ∧ IsLocalCanonical tC1b_10 = true ∧ tC1b_10.cuts = [[0, 1, 4, 7, 10]] ∧
      ValidDecomp tA0_10 = true ∧ IsLocalCanonical tA0_10 = true ∧ tA0_10.cuts = [] ∧
      upCS_10 = some ([(.down, 0, 3), (.down, 2, 3), (.up, 2, 3)], true) ∧
      upC_10 = some ([(.down, 0, 1), (.up, 0, 3), (.down, 2, 3), (.up, 2, 3)], false, true)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

end ConcreteUpperWitnesses

end ChanExplore.Leading2487
