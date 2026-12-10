module

public import ChanLab.Proved.Tower.RewriteDynamics
public import ChanLab.Proved.Tower.LiveTail
import Chan.Proofs.CenterBasics
import Chan.Proofs.OrderIntervals

/-!
# 最短确认延迟的结构定理：上界机制、奇偶必改写与延伸封死（#2634 猜想 6）

围绕默认九段规则 `R := carryNineRule CarryNineParams.default`，本模块证明共端交替段列
`Zigzag` 上各类切点的理论最早已定时刻机制：

1. **升级块零延迟**（`upgrade_finalized_delay_zero`）：`carryScore = some 2` 的升级块在
   `t = c` 时刻即获原规则确认，在任意一般段列延长下永不改写（`L = 0`）；
2. **3 段脱核普通块一延迟**（`ordinary_absent_at_le_end`、`short3_finalized_delay_one`）：
   普通脱核块（`j < seed + 9`）在 `t ≤ j` 时不出现，3 段脱核普通块（无论有无前导段）
   在 `t = j + 1` 时首次出现即终局（`L = 1`）；
3. **奇数长普通块永不终局**（`odd_ordinary_always_rewritten_within_four`）：
   前枢长度为 5 或 7 的普通脱核块（`c = seed + 5 ∨ c = seed + 7`，无论有无前导段），
   在任意长度不少于 `c + 4` 的 `Zigzag` 延长上必然已被途径二改写为更大块尾；
   这是因为由奇偶律后枢必与前枢扩张相交，且块内单核延伸界 `blockExtWithin 9` 在 `n + 3`
   处必然自动满足（`c = seed + 7` 且 `n = c + 1` 时 `core(seed + 1)` 无法跨过脱核段 `xs[c]`）；
4. **块内 10 段延伸封死定理**（`blockExtBlocked10_stable`，任意段列无需 `Zigzag`）：
   若当前前缀上已有 `blockExtWithin 9 (xs.extract i xs.length) = false`，则任何更长候选
   块尾均无法通过途径二升级，从而当前唯一占优块尾永不被改写；
5. **尾端强迫 10 段延伸封死定理**（`forcedExt10AtTail_stable_zigzag`）：
   在 `Zigzag` 上，若从某起点 `s ≥ i` 起已连续延伸 9 段至当前末段（`s + 9 = xs.length`），
   且当前末段终点落于 `core(s..s+3)` 内部，则任何 `Zigzag` 延长中下一段必触该核，
   使一切 `j' > xs.length` 的候选块违反 `blockExtWithin 9`，从而当前切点立即终局
   （这正是无前导 8 段普通块 `ord_c8_lead0` 在 `L = 2` 即已定的精确成因）。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CenterBasics Chan.Proofs.InterfaceLaws
open Chan.Proofs.OrderIntervals

universe u

@[expose] public section

/-- 切点 `c`（对应块 `[i, c)`）在共端交替前缀 `xs` 上「已定」：
在 `xs` 及其任意共端交替延长 `ys` 上，从 `i` 起的唯一占优块尾恒为 `c`。 -/
def FinalizedAt {P : Type u} [LinearOrder P] (k : Nat) (xs : Zigzag P)
    (past : List Nat) (i c : Nat) : Prop :=
  ∀ ys : Zigzag P, xs.toAltSeq.items <+: ys.toAltSeq.items →
    winners (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i = [c]

/-- 可判定条件（块内 10 段延伸已封死途径二）：从 `i` 起至当前末端已存在至少 10 段单核连续延伸。 -/
def isExtBlocked10 {P : Type u} [LinearOrder P] (xs : List (Seg P)) (i : Nat) : Bool :=
  !blockExtWithin 9 (xs.extract i xs.length)

/-- 可判定条件（尾端强迫 10 段延伸）：从 `s := xs.length - 9`（`i ≤ s`）起连续 9 段成核延伸，
且当前末段的定向终点落于该 9 段中枢核区间内部，强迫任意 `Zigzag` 延长的下一段必触该核。 -/
def isForcedExt10AtTail {P : Type u} [LinearOrder P] (xs : List (Seg P)) (i : Nat) : Bool :=
  if i + 9 ≤ xs.length then
    let s := xs.length - 9
    match Center.window? xs s xs.length, xs[xs.length - 1]? with
    | some z, some last =>
      decide (z.core.lo ≤ last.zigEnd ∧ last.zigEnd ≤ z.core.hi)
    | _, _ => false
  else false

end

public section

variable {P : Type u} [LinearOrder P]

/-! ## 一、升级块零延迟与 3 段脱核普通块一延迟 -/

/-- **猜想 6（升级块 `L = 0`）**：评分 2 的升级块在块尾 `c` 处立即已定（对任意一般段列延长稳定）。 -/
theorem upgrade_finalized_delay_zero {k i c : Nat} {xs ys : List (Seg P)} {past : List Nat}
    (hpre : xs <+: ys)
    (hscore : carryScore CarryNineParams.default xs past i c = some 2) :
    winners (carryNineRule CarryNineParams.default) k ys past i = [c] := by
  have hconf : (carryNineRule CarryNineParams.default).confirmed k xs past i c = true := by
    change (carryScore CarryNineParams.default xs past i c == some 2 || _) = true
    simp [hscore]
  have hwx := winners_eq_of_carryNine_confirmed hconf
  exact (winners_stable carryNine_default_interfaceLaws carry_det k hpre hwx hconf).1

/-- 辅助引理：前枢未满九段（`c < seed + 9`）时，在 `xs.length ≤ c` 之前不可能产生普通脱核块 `carryClass = some 0`。 -/
theorem ordinary_absent_at_le_end {xs : List (Seg P)} {past : List Nat} {i seed c : Nat}
    (hseed : firstSeedFrom xs i = some seed) (hlt9 : c < seed + 9) (hlen : xs.length ≤ c) :
    carryClass CarryNineParams.default xs past i c ≠ some 0 := by
  intro hc0
  obtain ⟨s', hs', hcases⟩ := carryClass_default_eq_zero_cases hc0
  rw [hseed] at hs'
  cases hs'
  rcases hcases with ⟨rfl, _⟩ | ⟨_, _, _, _, _, hlv, _⟩
  · omega
  · have hlt := (List.getElem?_eq_some_iff.mp hlv).1
    omega

/-- **猜想 6（3 段脱核普通块 `L = 1`，无论有无前导段）**：
在 `Zigzag` 上，3 段脱核普通块（`c = seed + 3`）在 `t = c + 1` 首次出现时即对任意延长已定。 -/
theorem short3_finalized_delay_one {k i seed : Nat} {xs : Zigzag P} {past : List Nat}
    (hseed : firstSeedFrom xs.toAltSeq.items i = some seed)
    (hw : winners (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i = [seed + 3]) :
    FinalizedAt k xs past i (seed + 3) := by
  intro ys hpre
  exact leading_short3_stable_zigzag hpre hseed hw

/-! ## 二、块内 10 段延伸封死与尾端强迫 10 段延伸封死 -/

/-- 辅助引理：子串前缀关系上 `blockExtWithin` 单调递减（前缀已违反则扩展块必违反）。 -/
theorem blockExtWithin_false_of_prefix {b : Nat} {l1 l2 : List (Seg P)}
    (hpre : l1 <+: l2) (hf : blockExtWithin b l1 = false) :
    blockExtWithin b l2 = false := by
  unfold blockExtWithin at hf ⊢
  rw [List.all_eq_false] at hf ⊢
  obtain ⟨s, hs_mem, hs_gt⟩ := hf
  rw [List.mem_range] at hs_mem
  refine ⟨s, List.mem_range.mpr (lt_of_lt_of_le hs_mem hpre.length_le), ?_⟩
  simp only [decide_eq_true_eq, not_le] at hs_gt ⊢
  have h1 : b + 1 ≤ extRun l1 s := by omega
  by_cases hb : 3 ≤ b + 1
  · have hwin1 : (Center.window? l1 s (s + (b + 1))).isSome = true :=
      (extRun_ge_iff_window?_isSome hb).mp h1
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hwin1
    have hle1 : s + (b + 1) ≤ l1.length := (window?_info hz).2.2.2.1
    have hwin2 : (Center.window? l2 s (s + (b + 1))).isSome = true := by
      rw [window?_prefix hpre hle1, hz]; rfl
    have h2 : b + 1 ≤ extRun l2 s := (extRun_ge_iff_window?_isSome hb).mpr hwin2
    omega
  · have h3 : 3 ≤ extRun l1 s := by
      unfold extRun at h1 ⊢
      cases hd : l1.drop s with
      | nil => simp [hd] at h1
      | cons a t1 =>
        cases t1 with
        | nil => simp [hd] at h1
        | cons x t2 =>
          cases t2 with
          | nil => simp [hd] at h1
          | cons d tail =>
            simp only [hd] at h1 ⊢
            split at h1
            · rename_i hk
              simp only [hk, ↓reduceDIte]
              omega
            · omega
    have hwin1 : (Center.window? l1 s (s + 3)).isSome = true :=
      (extRun_ge_iff_window?_isSome le_rfl).mp h3
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hwin1
    have hle1 : s + 3 ≤ l1.length := (window?_info hz).2.2.2.1
    have hwin2 : (Center.window? l2 s (s + 3)).isSome = true := by
      rw [window?_prefix hpre hle1, hz]; rfl
    have h2 : 3 ≤ extRun l2 s := (extRun_ge_iff_window?_isSome le_rfl).mpr hwin2
    omega

/-- 辅助引理：当 `xs <+: ys` 且 `xs.length ≤ j'` 时，`xs.extract i xs.length <+: ys.extract i j'`。 -/
theorem extract_prefix_of_le {xs ys : List (Seg P)} (hpre : xs <+: ys) {i j' : Nat}
    (hj' : xs.length ≤ j') :
    xs.extract i xs.length <+: ys.extract i j' := by
  obtain ⟨r, rfl⟩ := hpre
  rw [List.extract_eq_take_drop, List.extract_eq_take_drop]
  by_cases hi : i ≤ xs.length
  · rw [List.drop_append_of_le_length hi]
    have ht1 : (xs.drop i).take (xs.length - i) = xs.drop i :=
      List.take_of_length_le (by simp)
    rw [ht1]
    have hle : (xs.drop i).length ≤ j' - i := by simp; omega
    have ht2 : (xs.drop i ++ r).take (j' - i) = xs.drop i ++ r.take (j' - i - (xs.drop i).length) := by
      rw [List.take_append]
      rw [List.take_of_length_le hle]
    rw [ht2]
    exact List.prefix_append _ _
  · have hnil : xs.drop i = [] := List.drop_eq_nil_of_le (by omega)
    rw [hnil]
    simp

/-- **块内 10 段延伸封死定理（任意段列，无需 `Zigzag`）**：
若 `xs <+: ys`、`winners R k xs past i = [j]` 且 `isExtBlocked10 xs i = true`
（即 `blockExtWithin 9 (xs.extract i xs.length) = false`），
则在任意延长 `ys` 上唯一占优块尾恒仍为 `j`。 -/
theorem blockExtBlocked10_stable {k i j : Nat} {xs ys : List (Seg P)} {past : List Nat}
    (hpre : xs <+: ys)
    (hw : winners (carryNineRule CarryNineParams.default) k xs past i = [j])
    (hblk : isExtBlocked10 xs i = true) :
    winners (carryNineRule CarryNineParams.default) k ys past i = [j] := by
  obtain ⟨j', hwy, hcase⟩ := rewrite_dichotomy hpre hw
  rcases hcase with rfl | ⟨hgt, _, _, _, _, _, _, _, _, _, _, _, hbew, _, _⟩
  · exact hwy
  · exfalso
    have hf : blockExtWithin 9 (xs.extract i xs.length) = false := by
      unfold isExtBlocked10 at hblk
      simpa using hblk
    have hf' := blockExtWithin_false_of_prefix (extract_prefix_of_le hpre (i := i) (Nat.le_of_lt hgt)) hf
    rw [hf'] at hbew
    cases hbew

/-- 辅助引理：窗口 `xs[s..s+9)` 的末段终点落在其核区间内时，任意长度 `≥ s + 10` 的
`Zigzag` 延长在 `s` 处必有 `window? ys s (s + 10) = some _`。 -/
theorem window?_ten_of_tail_in_core {xs ys : Zigzag P}
    (hpre : xs.toAltSeq.items <+: ys.toAltSeq.items) {s : Nat} {z : Center P} {last : Seg P}
    (hs9 : s + 9 = xs.toAltSeq.items.length)
    (hz : Center.window? xs.toAltSeq.items s (s + 9) = some z)
    (hlast : xs.toAltSeq.items[s + 8]? = some last)
    (hlo : z.core.lo ≤ last.zigEnd) (hhi : last.zigEnd ≤ z.core.hi)
    (hlen10 : s + 10 ≤ ys.toAltSeq.items.length) :
    (Center.window? ys.toAltSeq.items s (s + 10)).isSome = true := by
  have hzy : Center.window? ys.toAltSeq.items s (s + 9) = some z := by
    rw [window?_prefix hpre (by omega), hz]
  have hlast_y : ys.toAltSeq.items[s + 8]? = some last := by
    rw [← getElem?_of_prefix hpre (by omega), hlast]
  have hja := zigzag_joinedAltPair ys (i := s + 8) (by omega)
  have h8_eq : ys.toAltSeq.items[s + 8]'(by omega) = last := by
    rw [List.getElem?_eq_getElem (by omega)] at hlast_y
    exact Option.some.inj hlast_y
  set nxt := ys.toAltSeq.items[s + 9]'(by omega)
  have hstart_eq : last.zigEnd = nxt.zigStart := by
    simpa [h8_eq, show s + 8 + 1 = s + 9 by omega, nxt] using hja.2
  have hmem_nxt : nxt.range.lo ≤ nxt.zigStart ∧ nxt.zigStart ≤ nxt.range.hi := by
    unfold Seg.zigStart
    cases nxt.dir
    · exact ⟨le_rfl, nxt.range.ordered⟩
    · exact ⟨nxt.range.ordered, le_rfl⟩
  have hov_nxt : overlaps z.core nxt.range := by
    unfold overlaps
    rw [← hstart_eq] at hmem_nxt
    exact max_le (le_trans hlo (le_min hhi hmem_nxt.2)) (le_trans hmem_nxt.1 (le_min hhi hmem_nxt.2))
  have hinfo := window?_info hzy
  have hcov := hinfo.2.2.2.2
  have hext10 : ys.toAltSeq.items.extract s (s + 10) = z.a :: z.b :: z.c :: (z.more ++ [nxt]) := by
    have h1 : ys.toAltSeq.items.extract s (s + 10) =
        ys.toAltSeq.items.extract s (s + 9) ++ [nxt] := by
      rw [List.extract_eq_take_drop, List.extract_eq_take_drop]
      apply List.ext_getElem
      · simp [List.length_take, List.length_drop]; omega
      · intro idx hi1 hi2
        simp only [List.length_take, List.length_drop, List.length_append, List.length_singleton] at hi1 hi2
        simp only [List.getElem_take, List.getElem_drop]
        by_cases hlt : idx < 9
        · rw [List.getElem_append_left (by simp; omega)]
          simp [List.getElem_take, List.getElem_drop]
        · have heq : idx = 9 := by omega
          subst heq
          rw [List.getElem_append_right (by simp)]
          simp only [List.length_take, List.length_drop, show s + 9 - s = 9 by omega,
            show min 9 (ys.toAltSeq.items.length - s) = 9 by omega, Nat.sub_self,
            List.getElem_cons_zero]
          rfl
    rw [h1, hcov]
    rfl
  unfold Center.window?
  have hnot : ¬ (s + 10 > ys.toAltSeq.items.length) := by omega
  simp only [hnot, ↓reduceIte, hext10, z.seed, ↓reduceDIte]
  have hall : ∀ u ∈ z.more ++ [nxt],
      overlaps ⟨(Center.seedBounds z.a z.b z.c).1, (Center.seedBounds z.a z.b z.c).2, z.seed⟩ u.range := by
    intro u hu
    rw [List.mem_append, List.mem_singleton] at hu
    rcases hu with hm | rfl
    · exact z.extension u hm
    · exact hov_nxt
  split
  · rfl
  · contradiction

/-- **猜想 6（尾端强迫 10 段延伸封死定理，`ord_c8_lead0` 在 `L = 2` 已定的结构成因）**：
在 `Zigzag` 上，若 `winners R k xs.items past i = [j]` 且 `isForcedExt10AtTail xs.items i = true`，
则在任意 `Zigzag` 延长 `ys` 上唯一占优块尾恒仍为 `j`（即 `FinalizedAt k xs past i j`）。 -/
theorem forcedExt10AtTail_stable_zigzag {k i j : Nat} {xs : Zigzag P} {past : List Nat}
    (hw : winners (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i = [j])
    (hf : isForcedExt10AtTail xs.toAltSeq.items i = true) :
    FinalizedAt k xs past i j := by
  intro ys hpre
  obtain ⟨j', hwy, hcase⟩ := rewrite_dichotomy hpre hw
  rcases hcase with rfl | ⟨hgt, _, _, _, _, _, _, _, _, _, _, _, hbew, _, _⟩
  · exact hwy
  · exfalso
    unfold isForcedExt10AtTail at hf
    split at hf
    · rename_i hi9
      set s := xs.toAltSeq.items.length - 9
      have hs9 : s + 9 = xs.toAltSeq.items.length := by omega
      cases hz : Center.window? xs.toAltSeq.items s xs.toAltSeq.items.length with
      | none => simp [hz] at hf
      | some z =>
        cases hlast : xs.toAltSeq.items[xs.toAltSeq.items.length - 1]? with
        | none => simp [hz, hlast] at hf
        | some last =>
          simp only [hz, hlast, decide_eq_true_eq] at hf
          have hys_len : j' ≤ ys.toAltSeq.items.length := by
            have := (winner_mem _ k ys.toAltSeq.items hwy)
            obtain ⟨_, hm⟩ := this
            exact (mem_ends _ k ys.toAltSeq.items hm).2.1
          have hwin10 : (Center.window? ys.toAltSeq.items s (s + 10)).isSome = true :=
            window?_ten_of_tail_in_core hpre hs9 (by simpa [hs9] using hz)
              (by simpa [show s + 8 = xs.toAltSeq.items.length - 1 by omega] using hlast)
              hf.1 hf.2 (by omega)
          obtain ⟨z10, hz10⟩ := Option.isSome_iff_exists.mp hwin10
          -- `ys.extract i j'` 从偏移 `s - i` 起同样包含 `s..s+10`，故 `extRun ≥ 10`，矛盾于 `hbew`
          have hext_eq : (ys.toAltSeq.items.extract i j').extract (s - i) (s - i + 10) =
              ys.toAltSeq.items.extract s (s + 10) := by
            rw [List.extract_eq_take_drop, List.extract_eq_take_drop, List.extract_eq_take_drop]
            apply List.ext_getElem
            · simp [List.length_take, List.length_drop]; omega
            · intro idx hi1 hi2
              simp only [List.length_take, List.length_drop] at hi1 hi2
              simp only [List.getElem_take, List.getElem_drop]
              congr 1; omega
          have hwin10_sub : (Center.window? (ys.toAltSeq.items.extract i j') (s - i) (s - i + 10)).isSome = true := by
            unfold Center.window? at hz10 ⊢
            have hn1 : ¬ (s + 10 > ys.toAltSeq.items.length) := by omega
            have hn2 : ¬ (s - i + 10 > (ys.toAltSeq.items.extract i j').length) := by
              simp [List.extract]; omega
            simp only [hn1, ↓reduceIte] at hz10
            simp only [hn2, ↓reduceIte, hext_eq]
            cases hsp : ys.toAltSeq.items.extract s (s + 10) with
            | nil => simp [hsp] at hz10
            | cons a t1 =>
              cases t1 with
              | nil => simp [hsp] at hz10
              | cons b t2 =>
                cases t2 with
                | nil => simp [hsp] at hz10
                | cons d tail =>
                  simp only [hsp] at hz10 ⊢
                  split at hz10
                  · rename_i hk
                    simp only [hk, ↓reduceDIte]
                    split at hz10
                    · rename_i he
                      split
                      · rfl
                      · contradiction
                    · cases hz10
                  · cases hz10
          have h10 := (extRun_ge_iff_window?_isSome (by omega)).mpr hwin10_sub
          unfold blockExtWithin at hbew
          rw [List.all_eq_true] at hbew
          have hlt_sub : s - i < (ys.toAltSeq.items.extract i j').length := by
            rw [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
          have hle9 := of_decide_eq_true (hbew (s - i) (List.mem_range.mpr hlt_sub))
          omega
    · simp at hf

/-! ## 三、奇数长普通块（前枢长 5 或 7）永不终局定理 -/

/-- 辅助引理：在 `Zigzag` 上，前枢 `z = window? xs seed c` 长为奇数（`c = seed + 5 ∨ c = seed + 7`）
且在 `c` 处脱核时，脱核段 `xs[c]` 同样不触及 `core(seed + 1 .. seed + 4)`。 -/
theorem odd_center_leave_not_overlaps_next_core (zz : Zigzag P) {seed c : Nat}
    {z z1 : Center P} {leave : Seg P}
    (hz : Center.window? zz.toAltSeq.items seed c = some z)
    (hodd : c = seed + 5 ∨ c = seed + 7)
    (hlv : zz.toAltSeq.items[c]? = some leave)
    (hnot : ¬ z.extendsWith leave)
    (hz1 : Center.window? zz.toAltSeq.items (seed + 1) (seed + 4) = some z1) :
    ¬ overlaps z1.core leave.range := by
  have hlen := (List.getElem?_eq_some_iff.mp hlv).1
  have hcov0 := (window?_info hz).2.2.2.2
  have hcov1 := (window?_info hz1).2.2.2.2
  have ha0 : z.a = zz.toAltSeq.items[seed]'(by omega) := by
    have hget := congrArg (·[0]?) hcov0.symm
    rw [List.extract_eq_take_drop, List.getElem?_eq_getElem (by simp [Center.cover]),
        List.getElem?_eq_getElem (by simp [List.length_take, List.length_drop]; omega)] at hget
    simpa [Center.cover, List.getElem_take, List.getElem_drop] using Option.some.inj hget
  have hb0 : z.b = zz.toAltSeq.items[seed + 1]'(by omega) := by
    have hget := congrArg (·[1]?) hcov0.symm
    rw [List.extract_eq_take_drop, List.getElem?_eq_getElem (by simp [Center.cover]),
        List.getElem?_eq_getElem (by simp [List.length_take, List.length_drop]; omega)] at hget
    simpa [Center.cover, List.getElem_take, List.getElem_drop] using Option.some.inj hget
  have hc0 : z.c = zz.toAltSeq.items[seed + 2]'(by omega) := by
    have hget := congrArg (·[2]?) hcov0.symm
    rw [List.extract_eq_take_drop, List.getElem?_eq_getElem (by simp [Center.cover]),
        List.getElem?_eq_getElem (by simp [List.length_take, List.length_drop]; omega)] at hget
    simpa [Center.cover, List.getElem_take, List.getElem_drop] using Option.some.inj hget
  have ha1 : z1.a = zz.toAltSeq.items[seed + 1]'(by omega) := by
    have hget := congrArg (·[0]?) hcov1.symm
    rw [List.extract_eq_take_drop, List.getElem?_eq_getElem (by simp [Center.cover]),
        List.getElem?_eq_getElem (by simp [List.length_take, List.length_drop]; omega)] at hget
    simpa [Center.cover, List.getElem_take, List.getElem_drop] using Option.some.inj hget
  have hb1 : z1.b = zz.toAltSeq.items[seed + 2]'(by omega) := by
    have hget := congrArg (·[1]?) hcov1.symm
    rw [List.extract_eq_take_drop, List.getElem?_eq_getElem (by simp [Center.cover]),
        List.getElem?_eq_getElem (by simp [List.length_take, List.length_drop]; omega)] at hget
    simpa [Center.cover, List.getElem_take, List.getElem_drop] using Option.some.inj hget
  -- 由奇偶性 `zz[seed].dir = zz[c - 1].dir ≠ leave.dir`
  have hlv_eq : zz.toAltSeq.items[c]'hlen = leave := by
    rw [List.getElem?_eq_getElem hlen] at hlv
    exact Option.some.inj hlv
  have hja01 := zigzag_joinedAltPair zz (i := seed) (by omega)
  have hja_end := zigzag_joinedAltPair zz (i := c - 1) (by omega)
  have hdir_par : (zz.toAltSeq.items[seed]'(by omega)).dir = (zz.toAltSeq.items[c - 1]'(by omega)).dir := by
    have hdiff : ((c - 1) - seed) % 2 = 0 := by omega
    have hstep := fun t (ht : t + 1 < zz.toAltSeq.items.length) =>
      (List.isChain_iff_getElem.mp zz.toAltSeq.alternating) t ht
    -- 直接按 `c = seed + 5` 或 `c = seed + 7` 推 4 步或 6 步反向交替
    have h2 : ∀ t (ht : t + 2 < zz.toAltSeq.items.length),
        (zz.toAltSeq.items[t]'(by omega)).dir = (zz.toAltSeq.items[t + 2]'ht).dir := by
      intro t ht
      have h1 := hstep t (by omega)
      have h2' := hstep (t + 1) ht
      cases hd0 : (zz.toAltSeq.items[t]'(by omega)).dir <;>
        cases hd1 : (zz.toAltSeq.items[t + 1]'(by omega)).dir <;>
        cases hd2 : (zz.toAltSeq.items[t + 2]'ht).dir <;>
        simp [hd0, hd1, hd2] at h1 h2' ⊢
    rcases hodd with rfl | rfl
    · have ha := h2 seed (by omega)
      have hb := h2 (seed + 2) (by omega)
      have heq1 : seed + 5 - 1 = seed + 2 + 2 := by omega
      simpa [heq1] using ha.trans hb
    · have ha := h2 seed (by omega)
      have hb := h2 (seed + 2) (by omega)
      have hc' := h2 (seed + 4) (by omega)
      have heq1 : seed + 7 - 1 = seed + 4 + 2 := by omega
      simpa [heq1] using (ha.trans hb).trans hc'
  obtain ⟨sPrev, hsPrev, _, hovPrev⟩ := window?_getElem?_overlaps hz (t := c - 1) (by omega) (by omega)
  have hsp_eq : zz.toAltSeq.items[c - 1]'(by omega) = sPrev := by
    rw [List.getElem?_eq_getElem (by omega)] at hsPrev
    exact Option.some.inj hsPrev
  have hja_lv : JoinedAltPair sPrev leave := by
    rw [← hsp_eq, ← hlv_eq]
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ c)] using hja_end
  rcases (not_extendsWith_iff z leave).mp hnot with hup | hdn
  · -- 向上脱核：`z.core.hi < leave.range.lo`，且 `sPrev.dir = .up`，故 `z.a.dir = .up`、`z.b.dir = .down`
    obtain ⟨hdir_prev, _, _⟩ := leavesUp_thirdBuyEvent_of_joinedAlt hovPrev hup hja_lv
    have hdir_a : (zz.toAltSeq.items[seed]'(by omega)).dir = .up := by
      rw [hdir_par, hsp_eq, hdir_prev]
    have hdir_b : (zz.toAltSeq.items[seed + 1]'(by omega)).dir = .down := by
      cases hd : (zz.toAltSeq.items[seed + 1]'(by omega)).dir with
      | down => rfl
      | up => exact False.elim (hja01.1 (hdir_a.trans hd.symm))
    have hhi_eq : (zz.toAltSeq.items[seed]'(by omega)).range.hi =
        (zz.toAltSeq.items[seed + 1]'(by omega)).range.hi := by
      simpa [Seg.zigEnd, Seg.zigStart, hdir_a, hdir_b] using hja01.2
    have hcore_hi_le : z1.core.hi ≤ z.core.hi := by
      simp only [Center.core, Center.seedBounds, ha0, hb0, hc0, ha1, hb1, hhi_eq]
      exact le_min (le_min (le_trans (min_le_left _ _) (min_le_left _ _))
        (le_trans (min_le_left _ _) (min_le_left _ _)))
        (le_trans (min_le_left _ _) (min_le_right _ _))
    intro hov
    have hle : leave.range.lo ≤ z1.core.hi :=
      le_trans (le_max_right _ _) (le_trans hov (min_le_left _ _))
    exact not_lt_of_ge (le_trans hle hcore_hi_le) hup
  · -- 向下脱核：`leave.range.hi < z.core.lo`，且 `sPrev.dir = .down`，故 `z.a.dir = .down`、`z.b.dir = .up`
    obtain ⟨hdir_prev, _, _⟩ := leavesDown_thirdSellEvent_of_joinedAlt hovPrev hdn hja_lv
    have hdir_a : (zz.toAltSeq.items[seed]'(by omega)).dir = .down := by
      rw [hdir_par, hsp_eq, hdir_prev]
    have hdir_b : (zz.toAltSeq.items[seed + 1]'(by omega)).dir = .up := by
      cases hd : (zz.toAltSeq.items[seed + 1]'(by omega)).dir with
      | up => rfl
      | down => exact False.elim (hja01.1 (hdir_a.trans hd.symm))
    have hlo_eq : (zz.toAltSeq.items[seed]'(by omega)).range.lo =
        (zz.toAltSeq.items[seed + 1]'(by omega)).range.lo := by
      simpa [Seg.zigEnd, Seg.zigStart, hdir_a, hdir_b] using hja01.2
    have hcore_lo_ge : z.core.lo ≤ z1.core.lo := by
      simp only [Center.core, Center.seedBounds, ha0, hb0, hc0, ha1, hb1, hlo_eq]
      exact max_le (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (le_max_left _ _) (le_max_left _ _)))
        (le_trans (le_max_right _ _) (le_max_left _ _))
    intro hov
    have hle : z1.core.lo ≤ leave.range.hi :=
      le_trans (le_max_left _ _) (le_trans hov (min_le_right _ _))
    exact not_lt_of_ge (le_trans hcore_lo_ge hle) hdn

/-- **猜想 6（奇数长普通块永不终局核心定理）**：
在 `Zigzag` 上，设从 `i` 起首成核于 `seed`，唯一占优普通块尾 `c`（`carryScore = some 0`）
满足 `c = seed + 5 ∨ c = seed + 7`。则在任意长度不少于 `c + 4` 的 `Zigzag` 延长 `ys` 上，
块尾 `c` 必然已被途径二改写（存在 `j' > c` 使 `winners R k ys.items past i = [j']`）。 -/
theorem odd_ordinary_always_rewritten_within_four {k i seed j0 : Nat} {xs ys : Zigzag P}
    {past : List Nat}
    (hpre : xs.toAltSeq.items <+: ys.toAltSeq.items)
    (hseed : firstSeedFrom xs.toAltSeq.items i = some seed)
    (hw : winners (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i = [j0])
    (hord : carryScore CarryNineParams.default xs.toAltSeq.items past i j0 = some 0)
    (hodd : j0 = seed + 5 ∨ j0 = seed + 7)
    (hylen : j0 + 4 ≤ ys.toAltSeq.items.length) :
    ∃ j', winners (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i = [j'] ∧ j0 < j' := by
  have hseed_props := firstSeedFrom_props hseed
  have hiseed : i ≤ seed := hseed_props.1
  have hseed_le : seed ≤ i + 1 := by
    rcases zigzag_firstSeedFrom_le_succ xs hseed with rfl | rfl <;> omega
  have hcls0 : carryClass CarryNineParams.default xs.toAltSeq.items past i j0 = some 0 :=
    (carryScore_eq_zero_iff CarryNineParams.default xs.toAltSeq.items past i j0).mp hord
  obtain ⟨s', hs', hcases0⟩ := carryClass_default_eq_zero_cases hcls0
  rw [hseed] at hs'; cases hs'
  rcases hcases0 with ⟨rfl, _⟩ | ⟨hc3, hc9, zMax, leave, hzw, hlv, hnot⟩
  · omega
  · have hclt : j0 < xs.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hlv).1
    have hseedy : firstSeedFrom ys.toAltSeq.items i = some seed := firstSeedFrom_prefix hpre hseed
    have hzy : Center.window? ys.toAltSeq.items seed j0 = some zMax := by
      rw [window?_prefix hpre (by omega), hzw]
    have hlvy : ys.toAltSeq.items[j0]? = some leave := by
      rw [← getElem?_of_prefix hpre hclt, hlv]
    have hcapy : Center.window? ys.toAltSeq.items seed (seed + 9) = none :=
      cap_window?_none_of_not_extendsWith hpre hzw hlv hnot hc9
    obtain ⟨n, hn, hn_cases⟩ := zigzag_seed_within_one ys hylen
    have hn3_le : n + 3 ≤ ys.toAltSeq.items.length := by omega
    have hwn_some : (Center.window? ys.toAltSeq.items n (n + 3)).isSome = true :=
      (firstSeedFrom_props hn).2.2.1
    obtain ⟨nxt, hwn⟩ := Option.isSome_iff_exists.mp hwn_some
    have hodd_mod : (j0 - seed) % 2 = 1 := by omega
    have hexp : expandsWith zMax nxt = true :=
      zigzag_odd_center_next_seed_expands ys hzy hlvy hnot hodd_mod hn hwn
    have hetp : earlyTimingPullback ys.toAltSeq.items seed (n + 3) = true := by
      have ht_pre : ys.toAltSeq.items.take (n + 3) <+: ys.toAltSeq.items := List.take_prefix _ _
      have ht_len : (ys.toAltSeq.items.take (n + 3)).length = n + 3 := by simp [hn3_le]
      have hzt : Center.window? (ys.toAltSeq.items.take (n + 3)) seed j0 = some zMax := by
        rw [← window?_prefix ht_pre (by omega), hzy]
      have hlvt : (ys.toAltSeq.items.take (n + 3))[j0]? = some leave := by
        rw [getElem?_of_prefix ht_pre (by omega), hlvy]
      have hdept : (zMax.departureIndex? .up (ys.toAltSeq.items.take (n + 3)) <|>
          zMax.departureIndex? .down (ys.toAltSeq.items.take (n + 3))) = some (j0 - 1) := by
        let htake_zz := zigzagTake ys (n + 3)
        have htake_items : htake_zz.toAltSeq.items = ys.toAltSeq.items.take (n + 3) := rfl
        have hadj := zigzag_adj_join_alt htake_zz (t := j0 - 1) (by rw [htake_items]; omega)
        have hlv_eq : (ys.toAltSeq.items.take (n + 3))[j0]'(by omega) = leave := by
          rw [List.getElem?_eq_getElem (by omega)] at hlvt; exact Option.some.inj hlvt
        refine departureIndex?_eq_pred_of_join_alt hzt (by omega) hlvt hnot (by omega) ?_ ?_
        · simpa only [htake_items, show j0 - 1 + 1 = j0 by omega, hlv_eq] using hadj.1
        · simpa only [htake_items, show j0 - 1 + 1 = j0 by omega, hlv_eq] using hadj.2
      have hnt : firstSeedFrom (ys.toAltSeq.items.take (n + 3)) j0 = some n := by
        have hwn_t : (Center.window? (ys.toAltSeq.items.take (n + 3)) n (n + 3)).isSome = true := by
          rw [← window?_prefix ht_pre (by omega), hwn]; rfl
        have hbef := (firstSeedFrom_props hn).2.2.2
        unfold firstSeedFrom
        rw [List.find?_eq_some_iff_append]
        refine ⟨hwn_t, ((List.range (n - j0)).map (j0 + ·)),
          ((List.range ((ys.toAltSeq.items.take (n + 3)).length - j0 - (n - j0) - 1)).map (n + 1 + ·)), ?_, ?_⟩
        · apply List.ext_getElem
          · simp; omega
          · intro idx hi1 hi2
            simp only [List.length_map, List.length_range] at hi1
            by_cases hlt : idx < n - j0
            · rw [List.getElem_append_left (by simp; omega)]
              simp [List.getElem_map, List.getElem_range]
            · by_cases heq : idx = n - j0
              · subst heq
                rw [List.getElem_append_right (by simp)]
                simp [List.getElem_map, List.getElem_range]; omega
              · rw [List.getElem_append_right (by simp; omega)]
                simp only [List.length_map, List.length_range]
                rw [List.getElem_cons]
                have hne : idx - (n - j0) ≠ 0 := by omega
                simp only [hne, ↓reduceDIte, List.getElem_map, List.getElem_range]; omega
        · intro x hx
          rw [List.mem_map] at hx
          obtain ⟨off, hoff, rfl⟩ := hx
          rw [List.mem_range] at hoff
          have hfx := hbef (j0 + off) (by omega) (by omega)
          have hpre_w := window?_prefix ht_pre (i := j0 + off) (j := j0 + off + 3) (by omega)
          rw [hpre_w] at hfx
          simp [hfx]
      have hwnt : Center.window? (ys.toAltSeq.items.take (n + 3)) n (n + 3) = some nxt := by
        rw [← window?_prefix ht_pre (by omega), hwn]
      unfold earlyTimingPullback
      rw [List.any_eq_true]
      refine ⟨j0 - seed - 3, List.mem_range.mpr (by omega), ?_⟩
      have heq_c : seed + 3 + (j0 - seed - 3) = j0 := by omega
      rw [heq_c, hzt]
      simp only [hdept, Option.bind_some, show j0 - 1 + 1 = j0 by omega, hnt, Option.any_some,
        hwnt, hexp, Bool.and_true, decide_eq_true_eq]
      have hcov_n : nxt.cover.length = 3 := by
        have h1 := congrArg List.length (window?_info hwn).2.2.2.2
        simp [List.extract] at h1; omega
      omega
    have hbew : blockExtWithin 9 (ys.toAltSeq.items.extract i (n + 3)) = true := by
      unfold blockExtWithin
      rw [List.all_eq_true]
      intro s hs_mem
      rw [List.mem_range] at hs_mem
      simp only [List.extract_eq_take_drop, List.length_take, List.length_drop] at hs_mem
      simp only [decide_eq_true_eq]
      by_contra hgt9
      have h10 : 10 ≤ extRun (ys.toAltSeq.items.extract i (n + 3)) s := by omega
      have hwin10_sub := (extRun_ge_iff_window?_isSome (by omega)).mp h10
      obtain ⟨z10, hz10⟩ := Option.isSome_iff_exists.mp hwin10_sub
      have hsub_len : s + 10 ≤ (ys.toAltSeq.items.extract i (n + 3)).length :=
        (window?_info hz10).2.2.2.1
      have hlen_ext : (ys.toAltSeq.items.extract i (n + 3)).length = n + 3 - i := by
        rw [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
      have hext10 : (ys.toAltSeq.items.extract i (n + 3)).extract s (s + 10) =
          ys.toAltSeq.items.extract (i + s) (i + s + 10) := by
        rw [List.extract_eq_take_drop, List.extract_eq_take_drop, List.extract_eq_take_drop]
        apply List.ext_getElem
        · simp [List.length_take, List.length_drop]; omega
        · intro idx hi1 hi2
          simp only [List.length_take, List.length_drop] at hi1 hi2
          simp only [List.getElem_take, List.getElem_drop]
          congr 1; omega
      have hwin10_y : Center.window? ys.toAltSeq.items (i + s) (i + s + 10) = some
          ⟨i + s, z10.a, z10.b, z10.c, z10.more, z10.seed, z10.extension⟩ := by
        unfold Center.window? at hz10 ⊢
        have hn1 : ¬ (s + 10 > (ys.toAltSeq.items.extract i (n + 3)).length) := by omega
        have hn2 : ¬ (i + s + 10 > ys.toAltSeq.items.length) := by omega
        simp only [hn1, ↓reduceIte] at hz10
        simp only [hn2, ↓reduceIte, ← hext10]
        cases hsp : (ys.toAltSeq.items.extract i (n + 3)).extract s (s + 10) with
        | nil => simp [hsp] at hz10
        | cons a t1 =>
          cases t1 with
          | nil => simp [hsp] at hz10
          | cons b t2 =>
            cases t2 with
            | nil => simp [hsp] at hz10
            | cons d tail =>
              simp only [hsp] at hz10 ⊢
              split at hz10
              · rename_i hk
                simp only [hk, ↓reduceDIte]
                split at hz10
                · rename_i he
                  split
                  · injection hz10 with hzEq
                    rw [← hzEq]
                  · contradiction
                · cases hz10
              · cases hz10
      by_cases hlt_s : i + s < seed
      · have hwin3_y : (Center.window? ys.toAltSeq.items (i + s) (i + s + 3)).isSome = true := by
          have h10y : 10 ≤ extRun ys.toAltSeq.items (i + s) :=
            (extRun_ge_iff_window?_isSome (k := 10) (by omega)).mpr (by rw [hwin10_y]; rfl)
          exact (extRun_ge_iff_window?_isSome (k := 3) le_rfl).mp (by omega)
        have hbef := (firstSeedFrom_props hseedy).2.2.2 (i + s) (by omega) hlt_s
        rw [hwin3_y] at hbef; cases hbef
      · by_cases heq_s : i + s = seed
        · rw [heq_s] at hwin10_y
          have hnone := window?_none_of_not_extendsWith hzy hlvy hnot (t := seed + 10) (by omega)
          rw [hnone] at hwin10_y; cases hwin10_y
        · by_cases heq_s1 : i + s = seed + 1
          · rw [heq_s1] at hwin10_y
            have h3_isSome : (Center.window? ys.toAltSeq.items (seed + 1) (seed + 4)).isSome = true := by
              have h10y : 10 ≤ extRun ys.toAltSeq.items (seed + 1) :=
                (extRun_ge_iff_window?_isSome (k := 10) (by omega)).mpr (by rw [hwin10_y]; rfl)
              exact (extRun_ge_iff_window?_isSome (k := 3) le_rfl).mp (by omega)
            obtain ⟨z1, hz1⟩ := Option.isSome_iff_exists.mp h3_isSome
            have hnot1 := odd_center_leave_not_overlaps_next_core ys hzy hodd hlvy hnot hz1
            obtain ⟨lv', hlv', _, hov'⟩ :=
              window?_getElem?_overlaps hwin10_y (t := j0) (by omega) (by omega)
            rw [hlvy] at hlv'
            injection hlv' with hlv_eq'
            subst hlv_eq'
            -- 同一起点 `seed + 1` 的两窗口 `z1` 与 `z10` 前三段相同，故 `core` 相等
            have hcov1 := (window?_info hz1).2.2.2.2
            have hcov10 := (window?_info hwin10_y).2.2.2.2
            have ha_eq : z10.a = z1.a := by
              have g1 := congrArg (·[0]?) hcov1.symm
              have g2 := congrArg (·[0]?) hcov10.symm
              rw [List.extract_eq_take_drop, List.getElem?_eq_getElem (by simp [Center.cover]),
                  List.getElem?_eq_getElem (by simp [List.length_take, List.length_drop]; omega)] at g1 g2
              simp only [Center.cover, List.getElem_take, List.getElem_drop, Option.some.injEq] at g1 g2
              exact g2.trans g1.symm
            have hb_eq : z10.b = z1.b := by
              have g1 := congrArg (·[1]?) hcov1.symm
              have g2 := congrArg (·[1]?) hcov10.symm
              rw [List.extract_eq_take_drop, List.getElem?_eq_getElem (by simp [Center.cover]),
                  List.getElem?_eq_getElem (by simp [List.length_take, List.length_drop]; omega)] at g1 g2
              simp only [Center.cover, List.getElem_take, List.getElem_drop, Option.some.injEq] at g1 g2
              exact g2.trans g1.symm
            have hc_eq : z10.c = z1.c := by
              have g1 := congrArg (·[2]?) hcov1.symm
              have g2 := congrArg (·[2]?) hcov10.symm
              rw [List.extract_eq_take_drop, List.getElem?_eq_getElem (by simp [Center.cover]),
                  List.getElem?_eq_getElem (by simp [List.length_take, List.length_drop]; omega)] at g1 g2
              simp only [Center.cover, List.getElem_take, List.getElem_drop, Option.some.injEq] at g1 g2
              exact g2.trans g1.symm
            have hcore_eq : (⟨seed + 1, z10.a, z10.b, z10.c, z10.more, z10.seed, z10.extension⟩ : Center P).core =
                z1.core := by
              simp [Center.core, Center.seedBounds, ha_eq, hb_eq, hc_eq]
            rw [hcore_eq] at hov'
            exact hnot1 hov'
          · omega
    have hcls1 : carryClass CarryNineParams.default ys.toAltSeq.items past i (n + 3) = some 1 := by
      unfold carryClass
      rw [carrySeed?_default, hseedy]
      have hnrange : (decide (n + 3 > ys.toAltSeq.items.length) || decide (n + 3 < seed + 3)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [Option.bind_eq_bind, Option.bind_some, hnrange, Bool.false_eq_true, ↓reduceIte,
        hcapy, Option.isSome_none, Bool.and_false, CarryNineParams.default,
        CarryNineParams.carryBound, hetp, hbew, Bool.and_self]
    obtain ⟨j', hwy, hcase⟩ := rewrite_dichotomy hpre hw
    rcases hcase with hj'eq | ⟨_, hlt, _⟩
    · rw [hj'eq] at hwy
      exfalso
      obtain ⟨s2, hs2, hdich⟩ := winners_carry_dichotomy hwy
      rcases hdich with hconf_y | ⟨_, _, _, hno1⟩
      · have hconf' := hconf_y
        simp only [carryNineRule, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hconf'
        rcases hconf' with hsc2 | ⟨⟨_, hat⟩, _⟩
        · have hcy0 : carryClass CarryNineParams.default ys.toAltSeq.items past i j0 = some 0 := by
            rw [carryClass_le_prefix hpre hseed hclt hc9 le_rfl past, hcls0]
          have hcy1 : carryClass CarryNineParams.default ys.toAltSeq.items past i j0 = some 1 :=
            (carryScore_upgrade_iff _ _ _ _ _).mp (Or.inr hsc2)
          rw [hcy0] at hcy1; cases hcy1
        · unfold atCarryCap at hat
          rw [carrySeed?_default, hseedy] at hat
          simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq] at hat
          omega
      · exact hno1 (n + 3) hn3_le hcls1
    · exact ⟨j', hwy, hlt⟩

end

end ChanLab.Tower
