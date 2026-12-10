module

public import ChanLab.Proved.Tower.StructuralStopLoss
import Chan.Proofs.CenterBasics
import Chan.Proofs.InterfaceLaws

/-!
# 相邻两块中枢相对位置修正定理（#2634 猜想第二批甲，猜想 4 修正）

原猜想 4（规范行中任意终局相邻两块的前块末枢与后块首枢不出现 `expansionUp`/`expansionDown`）
已被 16 段最短反例否证（见 `ChanLab.Refuted.Tower.AdjacentSettledNoExpansion`）：
导致扩张仍未被合并的三类合法机制为：
1. 前块是 3 段脱核普通块（无第三类离开，不触发途径二，且因奇数长度必然扩张）；
2. 前块本身是升级块（九段封顶或途径二），规则不对升级块二次向后合并；
3. 前块是 4 至 8 段脱核普通块，但合并后块内出现连续 10 段同核延伸，被 `blockExtWithin 9` 拦截。

本模块对一般段列与 `Zigzag` 证明精确修正定理（任意起点 `i1`、层深 `k`、`past`）：
1. **一般段列三分类定理**：当前块 `[i1, j1)` 是 4 至 8 段脱核普通块且已确立第三类离开 `k1`、
   后块首枢 `z2 = Center.window? ys s2 m`（`s2 = firstSeedFrom ys (k1 + 1)`、`m - s2 ≤ 9`）
   且合并区间满足 `blockExtWithin 9 (ys.extract i1 m) = true` 时，
   `relPos z1.zZone z2.zZone` 绝不可能是 `expansionUp` 或 `expansionDown`
   （只能是 `separatedUp`、`separatedDown` 或 `coresOverlap`）；
2. **`Zigzag` 二分类加强定理**：在 `Zigzag` 上，无需额外假设第三类离开（自动成立且 `k1 + 1 = j1`），
   且连 `coresOverlap` 也被排除：向上脱核时 `relPos z1.zZone z2.zZone = .separatedUp`，
   向下脱核时 `relPos z1.zZone z2.zZone = .separatedDown`；
3. **规范行相邻两块推论**：直接给出 `separatedUp ∨ separatedDown`。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CenterBasics Chan.Proofs.InterfaceLaws

universe u

public section

variable {P : Type u} [LinearOrder P]

/-- **猜想 4 修正主定理（一般段列三分类）**：
若 `[i1, j1)` 是唯一占优块尾（`winners R k ys past i1 = [j1]`），
前块是 4 至 8 段脱核普通块（`s1 + 4 ≤ j1 < s1 + 9`、`z1 = window? ys s1 j1` 在 `j1` 处脱核），
且在 `ys.take m` 上前枢已确立第三类离开 `k1`、首个后枢 `s2 = firstSeedFrom (ys.take m) (k1 + 1)`、
后块首枢窗口 `z2 = window? ys s2 m` 满足 `m ≤ s2 + 9` 与 `blockExtWithin 9 (ys.extract i1 m) = true`，
则 `expandsWith z1 z2 = false`，即 `relPos z1.zZone z2.zZone` 只能是
`separatedUp`、`separatedDown` 或 `coresOverlap`。 -/
theorem adjacent_ord_ge4_no_expansion {ys : List (Seg P)}
    {k i1 s1 j1 k1 s2 m : Nat} {past : List Nat} {z1 z2 : Center P} {leave : Seg P}
    (hwin : winners (carryNineRule CarryNineParams.default) k ys past i1 = [j1])
    (hs1 : firstSeedFrom ys i1 = some s1)
    (hge4 : s1 + 4 ≤ j1) (hlt9 : j1 < s1 + 9)
    (hz1 : Center.window? ys s1 j1 = some z1)
    (hlv : ys[j1]? = some leave)
    (hnot : ¬ z1.extendsWith leave)
    (hdep : (z1.departureIndex? .up (ys.take m) <|> z1.departureIndex? .down (ys.take m)) = some k1)
    (hs2 : firstSeedFrom (ys.take m) (k1 + 1) = some s2)
    (hz2 : Center.window? ys s2 m = some z2)
    (hm_le : m ≤ s2 + 9)
    (hbew : blockExtWithin 9 (ys.extract i1 m) = true) :
    expandsWith z1 z2 = false ∧
      (relPos z1.zZone z2.zZone = .separatedUp ∨
       relPos z1.zZone z2.zZone = .separatedDown ∨
       relPos z1.zZone z2.zZone = .coresOverlap) := by
  have hexp_false : expandsWith z1 z2 = false := by
    by_contra hne
    have hexp : expandsWith z1 z2 = true := Bool.eq_true_of_not_eq_false hne
    have hwf2 := window?_info hz2
    have hm_ge_s2 : s2 + 3 ≤ m := hwf2.2.2.1
    have hm_le_ys : m ≤ ys.length := hwf2.2.2.2.1
    have hs2_ge : k1 + 1 ≤ s2 := (firstSeedFrom_props hs2).1
    have hstop1 : z1.stop = j1 := (window?_info hz1).2.1
    have hk1_ge : j1 ≤ k1 + 1 := by
      have hor : z1.departureIndex? .up (ys.take m) = some k1 ∨
          z1.departureIndex? .down (ys.take m) = some k1 := by
        cases hu : z1.departureIndex? .up (ys.take m) with
        | some ku => rw [hu] at hdep; exact Or.inl (by rw [Option.some.inj hdep])
        | none => rw [hu] at hdep; exact Or.inr hdep
      rcases hor with hu | hd
      · have hth := (departureIndex?_eq_some_iff z1 .up (ys.take m) k1).mp hu
        have hpos := ((thirdAt_iff z1 .up (ys.take m) k1).mp hth).2.2
        omega
      · have hth := (departureIndex?_eq_some_iff z1 .down (ys.take m) k1).mp hd
        have hpos := ((thirdAt_iff z1 .down (ys.take m) k1).mp hth).2.2
        omega
    have hpre_m : ys.take m <+: ys := List.take_prefix m ys
    have hlen_m : (ys.take m).length = m := by simp [List.length_take, hm_le_ys]
    have hz1_m : Center.window? (ys.take m) s1 j1 = some z1 := by
      rw [← window?_prefix hpre_m (by omega), hz1]
    have hz2_m : Center.window? (ys.take m) s2 m = some z2 := by
      rw [← window?_prefix hpre_m (by omega), hz2]
    have hcov2_len : z2.cover.length = m - s2 := by
      have h := congrArg List.length hwf2.2.2.2.2
      simp [List.extract] at h
      omega
    have hpull : earlyTimingPullback ys s1 m = true := by
      unfold earlyTimingPullback
      apply List.any_eq_true.mpr
      refine ⟨j1 - (s1 + 3), List.mem_range.mpr (by omega), ?_⟩
      have hadd : s1 + 3 + (j1 - (s1 + 3)) = j1 := by omega
      rw [hadd, hz1_m]
      simp only [hdep, Option.bind_some, hs2, Option.any_some, hz2_m,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, hexp⟩
    have hcls_m := carryClass_eq_one_of_pullback (past := past) hs1 hlt9 hz1 hlv hnot
      (by omega) hm_le_ys hpull hbew
    have hcls_j1_ne1 := carryClass_ne_one_of_break_lt9 (past := past) hs1 hlt9 hz1 hlv hnot
    exact winners_ne_of_upgrade_exists hcls_m hcls_j1_ne1 hwin
  refine ⟨hexp_false, ?_⟩
  unfold expandsWith at hexp_false
  cases hr : relPos z1.zZone z2.zZone <;> simp [hr] at hexp_false ⊢

/-- **猜想 4 修正加强定理（`Zigzag` 二分类，直接读出趋势方向）**：
在 `Zigzag` 上，前块 `[i1, j1)` 是 4 至 8 段脱核普通块（`s1 + 4 ≤ j1 < s1 + 9`），
后块首个成核点 `s2 = firstSeedFrom ys j1`，任取后块首枢窗口 `z2 = window? ys s2 m`（`m ≤ s2 + 9`），
只要合并区间满足 `blockExtWithin 9 (ys.extract i1 m) = true`，
则不仅排除 `expansionUp`/`expansionDown`，连 `coresOverlap` 也一并排除：
- 向上脱核时，`relPos z1.zZone z2.zZone = .separatedUp`；
- 向下脱核时，`relPos z1.zZone z2.zZone = .separatedDown`。 -/
theorem zigzag_adjacent_ord_ge4_separated {ys : Zigzag P}
    {k i1 s1 j1 s2 m : Nat} {past : List Nat} {z1 z2 : Center P} {leave : Seg P}
    (hwin : winners (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i1 = [j1])
    (hs1 : firstSeedFrom ys.toAltSeq.items i1 = some s1)
    (hge4 : s1 + 4 ≤ j1) (hlt9 : j1 < s1 + 9)
    (hz1 : Center.window? ys.toAltSeq.items s1 j1 = some z1)
    (hlv : ys.toAltSeq.items[j1]? = some leave)
    (hnot : ¬ z1.extendsWith leave)
    (hs2 : firstSeedFrom ys.toAltSeq.items j1 = some s2)
    (hz2 : Center.window? ys.toAltSeq.items s2 m = some z2)
    (hm_le : m ≤ s2 + 9)
    (hbew : blockExtWithin 9 (ys.toAltSeq.items.extract i1 m) = true) :
    (z1.leavesUp leave → relPos z1.zZone z2.zZone = .separatedUp) ∧
    (z1.leavesDown leave → relPos z1.zZone z2.zZone = .separatedDown) := by
  have hwf2 := window?_info hz2
  have hm_ge_s2 : s2 + 3 ≤ m := hwf2.2.2.1
  have hm_le_ys : m ≤ ys.toAltSeq.items.length := hwf2.2.2.2.1
  have hs2_ge : j1 ≤ s2 := (firstSeedFrom_props hs2).1
  have hpre_m : ys.toAltSeq.items.take m <+: ys.toAltSeq.items := List.take_prefix m _
  have hlen_m : (ys.toAltSeq.items.take m).length = m := by simp [List.length_take, hm_le_ys]
  have hz1_m : Center.window? (ys.toAltSeq.items.take m) s1 j1 = some z1 := by
    rw [← window?_prefix hpre_m (by omega), hz1]
  have hlv_m : (ys.toAltSeq.items.take m)[j1]? = some leave := by
    rw [getElem?_of_prefix hpre_m (by omega), hlv]
  have hdep_m : (z1.departureIndex? .up (ys.toAltSeq.items.take m) <|>
      z1.departureIndex? .down (ys.toAltSeq.items.take m)) = some (j1 - 1) := by
    have hz_take : (zigzagTake ys m).toAltSeq.items = ys.toAltSeq.items.take m := rfl
    rw [← hz_take]
    exact zigzag_departureIndex?_or_eq_some_of_ge_four (zigzagTake ys m) hz1_m hlv_m hnot hge4
  have hs2_m : firstSeedFrom (ys.toAltSeq.items.take m) (j1 - 1 + 1) = some s2 := by
    rw [show j1 - 1 + 1 = j1 by omega]
    obtain ⟨_, _, hwin3, _⟩ := firstSeedFrom_props hs2
    have hwin3_m : (Center.window? (ys.toAltSeq.items.take m) s2 (s2 + 3)).isSome = true := by
      rw [← window?_prefix hpre_m (by omega)]
      exact hwin3
    cases h : firstSeedFrom (ys.toAltSeq.items.take m) j1 with
    | none =>
      exfalso
      unfold firstSeedFrom at h
      have hall := List.find?_eq_none.mp h
      have hmem : s2 ∈ (List.range ((ys.toAltSeq.items.take m).length - j1)).map (j1 + ·) := by
        simp only [List.mem_map, List.mem_range]
        exact ⟨s2 - j1, by omega, by omega⟩
      have hfalse := hall s2 hmem
      simp [hwin3_m] at hfalse
    | some s2' =>
      have hy := firstSeedFrom_prefix hpre_m h
      rw [hs2] at hy
      injection hy with hEq
      rw [hEq]
  have hno_exp := (adjacent_ord_ge4_no_expansion hwin hs1 hge4 hlt9 hz1 hlv hnot
    hdep_m hs2_m hz2 hm_le hbew).2
  constructor
  · intro hup
    have hgap := (zigzag_next_seed_after_leavesUp ys hz1 hlv hup hs2 hz2).1
    rcases hno_exp with hsepU | hsepD | hcov
    · exact hsepU
    · exfalso
      have hlt : z2.zZone.hull.hi < z1.zZone.hull.lo := by
        unfold relPos at hsepD
        split at hsepD
        · cases hsepD
        · split at hsepD
          · assumption
          · split at hsepD <;> [cases hsepD; (split at hsepD <;> cases hsepD)]
      have hz_sub := zZone_hull_contains_core z1
      have hn_sub := zZone_hull_contains_core z2
      have hlt2 := lt_of_le_of_lt (le_trans hz_sub.1 z1.core.ordered)
        (lt_of_lt_of_le hgap (le_trans z2.core.ordered hn_sub.2))
      exact lt_asymm hlt hlt2
    · exfalso
      unfold relPos at hcov
      split at hcov
      · cases hcov
      · split at hcov
        · cases hcov
        · split at hcov
          · cases hcov
          · rename_i hnot_up
            rw [zZone_core, zZone_core] at hnot_up
            exact hnot_up hgap
  · intro hdn
    have hgap := (zigzag_next_seed_after_leavesDown ys hz1 hlv hdn hs2 hz2).1
    rcases hno_exp with hsepU | hsepD | hcov
    · exfalso
      have hlt : z1.zZone.hull.hi < z2.zZone.hull.lo := by
        unfold relPos at hsepU
        split at hsepU
        · assumption
        · split at hsepU
          · cases hsepU
          · split at hsepU <;> [cases hsepU; (split at hsepU <;> cases hsepU)]
      have hz_sub := zZone_hull_contains_core z1
      have hn_sub := zZone_hull_contains_core z2
      have hlt2 := lt_of_le_of_lt (le_trans hn_sub.1 z2.core.ordered)
        (lt_of_lt_of_le hgap (le_trans z1.core.ordered hz_sub.2))
      exact lt_asymm hlt hlt2
    · exact hsepD
    · exfalso
      unfold relPos at hcov
      split at hcov
      · cases hcov
      · split at hcov
        · cases hcov
        · split at hcov
          · cases hcov
          · split at hcov
            · cases hcov
            · rename_i _ hnot_dn
              rw [zZone_core, zZone_core] at hnot_dn
              exact hnot_dn hgap

/-- **猜想 4 修正推论（`Zigzag` 规范行相邻块，直接给出 `separatedUp ∨ separatedDown`）**。 -/
theorem zigzag_adjacent_ord_ge4_separated_or {ys : Zigzag P}
    {k i1 s1 j1 s2 m : Nat} {past : List Nat} {z1 z2 : Center P} {leave : Seg P}
    (hwin : winners (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i1 = [j1])
    (hs1 : firstSeedFrom ys.toAltSeq.items i1 = some s1)
    (hge4 : s1 + 4 ≤ j1) (hlt9 : j1 < s1 + 9)
    (hz1 : Center.window? ys.toAltSeq.items s1 j1 = some z1)
    (hlv : ys.toAltSeq.items[j1]? = some leave)
    (hnot : ¬ z1.extendsWith leave)
    (hs2 : firstSeedFrom ys.toAltSeq.items j1 = some s2)
    (hz2 : Center.window? ys.toAltSeq.items s2 m = some z2)
    (hm_le : m ≤ s2 + 9)
    (hbew : blockExtWithin 9 (ys.toAltSeq.items.extract i1 m) = true) :
    relPos z1.zZone z2.zZone = .separatedUp ∨ relPos z1.zZone z2.zZone = .separatedDown := by
  have hsep := zigzag_adjacent_ord_ge4_separated hwin hs1 hge4 hlt9 hz1 hlv hnot hs2 hz2 hm_le hbew
  rcases (not_extendsWith_iff_leaves z1 leave).mp hnot with hup | hdn
  · exact Or.inl (hsep.1 hup)
  · exact Or.inr (hsep.2 hdn)

end

end ChanLab.Tower
