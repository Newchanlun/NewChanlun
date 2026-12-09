module

public import ChanLab.Proved.Tower.OnlineLagBound
import Chan.Proofs.CenterBasics

/-!
# 大一级切点延迟的条件上界（#2634 猜想 8 修正正面定理）

`ChanLab.Refuted.Tower.Layer1DelayBound` 否证了第 1 层无条件延迟上界的存在性（单边不重叠阶梯
可使第 1 层后枢无限推迟成核，从而在任意大的延迟 `M` 后仍可因深跌回拉而改写第 1 层切点）。
本模块证明对应的**精确条件上界**：一旦第 1 层离开后的首个后枢已经成核，确认延迟即受有限常数控制：

1. **层内一般条件稳定**（`upper_head_stable_after_post_seed`，适用于任意一般段列 `up <+: up'`，
   无需 `Zigzag`）：若首块尾 `j` 在 `up` 上为普通脱核块、已确立离开 `k` 且后枢已成核于
   `n = firstSeedFrom up (k + 1)`，则只要 `n + 9 ≤ up.length`，在任意延长 `up'` 上首块尾恒仍为 `j`；
2. **底层下标换算与显式常数 `181`**（`zigzag_walkRow_ge_nine_blocks_of_add_181` 与
   `layer1_head_stable_after_post_seed_base_181`）：在底层 `Zigzag` 上，因每块长度至多 19 段
   （`zigzag_upgrade_block_length_le_19`）且每块滞后至多 10 段即终局（`confirm_delay_bound_ten_row`、
   `zigzag_next_winner_within_ten`），若第 1 层后枢起点 `n1` 对应底层下标 `q`，则只要底层再走
   `181 = 9 * 19 + 10` 段（`q + 181 ≤ xs.items.length`），从 `q` 起必已产出至少 9 个已终局冻结的
   第 0 层块，从而满足 `n1 + 9 ≤ up_frozen.length`，第 1 层首切点 `p` 在任意 `Zigzag` 延长上终局。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CenterBasics Chan.Proofs.InterfaceLaws

universe u

public section

variable {P : Type u} [LinearOrder P]

/-! ## 一、一般段列上的后枢成核后 9 步终局定理 -/

/-- **层内条件稳定定理（任意一般段列，无需 `Zigzag`）**：
设 `up <+: up'`，默认九段规则从 `i` 起在 `up` 上唯一占优块尾为 `j`（普通脱核块，首成核于 `seed`，
`zMax = window? up seed j` 在 `j` 处脱核），且 `zMax` 已确立第三类离开 `k`、
离开后首个后枢已成核于 `n = firstSeedFrom up (k + 1)`。
只要 `n + 9 ≤ up.length`，则在任意延长 `up'` 上唯一占优块尾恒仍为 `j`。 -/
theorem upper_head_stable_after_post_seed {up up' : List (Seg P)} (hpre : up <+: up')
    {k_lvl i seed j k_dep n : Nat} {past : List Nat} {zMax : Center P} {leave : Seg P}
    (hw : winners (carryNineRule CarryNineParams.default) k_lvl up past i = [j])
    (hseed : firstSeedFrom up i = some seed)
    (hj3 : seed + 3 ≤ j) (hj9 : j < seed + 9)
    (hz : Center.window? up seed j = some zMax)
    (hlv : up[j]? = some leave) (hnot : ¬ zMax.extendsWith leave)
    (hdep : (zMax.departureIndex? .up up <|> zMax.departureIndex? .down up) = some k_dep)
    (hn : firstSeedFrom up (k_dep + 1) = some n)
    (h9 : n + 9 ≤ up.length) :
    winners (carryNineRule CarryNineParams.default) k_lvl up' past i = [j] := by
  obtain ⟨j', hwy, hcase⟩ := rewrite_dichotomy hpre hw
  rcases hcase with rfl | ⟨hgt, _, seed', z', lv', hseed', _, _, _, _, _, hpull, _, _, _⟩
  · exact hwy
  · exfalso
    rw [hseed] at hseed'; cases hseed'
    have hjlt : j < up.length := (List.getElem?_eq_some_iff.mp hlv).1
    have hzy : Center.window? up' seed j = some zMax := by
      rw [window?_prefix hpre (by omega), hz]
    have hlvy : up'[j]? = some leave := by
      rw [← getElem?_of_prefix hpre hjlt, hlv]
    have hny : firstSeedFrom up' (k_dep + 1) = some n := firstSeedFrom_prefix hpre hn
    -- 展开 `earlyTimingPullback up' seed j' = true`，推出 `j' ≤ n + 9`，矛盾于 `up.length < j'`
    unfold earlyTimingPullback at hpull
    obtain ⟨extra, _, hextra⟩ := List.any_eq_true.mp hpull
    cases hw_e : Center.window? (up'.take j') seed (seed + 3 + extra) with
    | none => simp [hw_e] at hextra
    | some z =>
      simp only [hw_e] at hextra
      have hlen_w := (window?_le_len hw_e).2
      have hwy_e : Center.window? up' seed (seed + 3 + extra) = some z := by
        rw [window?_prefix (List.take_prefix j' up') hlen_w, hw_e]
      have heq_j : seed + 3 + extra = j := by
        rcases Nat.lt_trichotomy (seed + 3 + extra) j with hlt_j | heq | hgt_j
        · exfalso
          have hdu := departureIndex?_none_of_longer_window hwy_e hzy hlt_j .up (t := j')
          have hdd := departureIndex?_none_of_longer_window hwy_e hzy hlt_j .down (t := j')
          simp [hdu, hdd] at hextra
        · exact heq
        · exfalso
          rw [window?_none_of_not_extendsWith hzy hlvy hnot hgt_j] at hwy_e
          cases hwy_e
      rw [heq_j, hzy] at hwy_e
      cases hwy_e
      cases hdt : zMax.departureIndex? .up (up'.take j') <|> zMax.departureIndex? .down (up'.take j') with
      | none => simp [hdt] at hextra
      | some k' =>
        have hk' : k' = k_dep := departureIndex?_or_take_eq hpre hdep hdt
        subst k'
        simp only [hdt, Option.bind_some] at hextra
        cases hnt : firstSeedFrom (up'.take j') (k_dep + 1) with
        | none => simp [hnt] at hextra
        | some n' =>
          have hn'y : firstSeedFrom up' (k_dep + 1) = some n' :=
            firstSeedFrom_prefix (List.take_prefix j' up') hnt
          rw [hny] at hn'y
          have hn' : n' = n := Option.some.inj hn'y.symm
          subst n'
          simp only [hnt, Option.any_some] at hextra
          cases hwn : Center.window? (up'.take j') n j' with
          | none => simp [hwn] at hextra
          | some next =>
            simp only [hwn, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hextra
            have hwf := win_fields hwn
            have hcov_len : next.cover.length = j' - n := by
              have hl := congrArg List.length hwf.1
              simp [List.extract] at hl
              have hlen_t := hwf.2.2
              simp only [List.length_take] at hlen_t
              omega
            have hle9 : next.cover.length ≤ 9 := hextra.1
            omega

/-! ## 二、底层 `Zigzag` 上 181 段产出 9 个已冻结第 0 层块 -/

/-- 辅助引理：`Zigzag` 上任意唯一占优块尾满足 `j - i ≤ 19`。 -/
theorem zigzag_winner_block_len_le_19 (zz : Zigzag P) {k i j : Nat} {past : List Nat}
    (hw : winners (carryNineRule CarryNineParams.default) k zz.toAltSeq.items past i = [j]) :
    j - i ≤ 19 := by
  obtain ⟨sc, hm⟩ := winner_mem _ k zz.toAltSeq.items hw
  obtain ⟨_, _, hr⟩ := mem_ends _ k zz.toAltSeq.items hm
  change carryScore CarryNineParams.default zz.toAltSeq.items past i j = some sc at hr
  rcases carryScore_default_cases hr with ⟨hc0, _⟩ | ⟨hc1, _⟩
  · have h0 := (carryScore_eq_zero_iff CarryNineParams.default zz.toAltSeq.items past i j).mpr hc0
    have h9 := (zigzag_ordinary_block_length_le_nine zz h0).2
    omega
  · exact (zigzag_upgrade_block_length_le_19 zz hc1).2

/-- 辅助引理：在 `Zigzag` 上，只要从 `i` 起剩余长度满足 `i + 19 * m + 10 ≤ zz.items.length`，
则 `walkRow R k zz.items past i` 至少产出 `m` 个满足 `c + 10 ≤ zz.items.length` 的终局块尾。 -/
theorem zigzag_walkRow_frozen_blocks_of_add (zz : Zigzag P) (m : Nat) :
    ∀ {k i : Nat} {past : List Nat},
      i + 19 * m + 10 ≤ zz.toAltSeq.items.length →
      m ≤ ((walkRow (carryNineRule CarryNineParams.default) k zz.toAltSeq.items past i).takeWhile
        (fun c => decide (c + 10 ≤ zz.toAltSeq.items.length))).length := by
  induction m with
  | zero => intro _ _ _ _; exact Nat.zero_le _
  | succ m ih =>
    intro k i past hlen
    obtain ⟨j, hw⟩ := zigzag_next_winner_within_ten zz (k := k) (c := i) (past := past) (by omega)
    have hstep_le : j - i ≤ 19 := zigzag_winner_block_len_le_19 zz hw
    obtain ⟨_, hm⟩ := winner_mem _ k zz.toAltSeq.items hw
    have hij : i < j := (mem_ends _ k zz.toAltSeq.items hm).1
    have hj_rem : j + 19 * m + 10 ≤ zz.toAltSeq.items.length := by omega
    have hj10 : j + 10 ≤ zz.toAltSeq.items.length := by omega
    simp only [walkRow_cons _ k zz.toAltSeq.items hw, List.takeWhile_cons,
      decide_eq_true hj10, ↓reduceIte, List.length_cons]
    have hrec := ih (k := k) (i := j) (past := i :: past) hj_rem
    omega

/-- **推论（`181 = 9 * 19 + 10` 产出 9 个已终局冻结的第 0 层块）**：
在 `Zigzag` 上，若切点 `q` 位于 `walkRow` 的第 `n1` 块起点（`0 :: walkRow` 的第 `n1` 项，
且 `q + 181 ≤ zz.items.length`），则规范行中满足 `c + 10 ≤ zz.items.length` 的终局前缀
至少包含 `n1 + 9` 个块尾。 -/
theorem zigzag_frozen_row_len_ge_add_nine (zz : Zigzag P) {n1 q : Nat}
    (hq : (0 :: walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items [] 0)[n1]? = some q)
    (h181 : q + 181 ≤ zz.toAltSeq.items.length) :
    n1 + 9 ≤ ((walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items [] 0).takeWhile
      (fun c => decide (c + 10 ≤ zz.toAltSeq.items.length))).length := by
  set row := walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items [] 0
  have hn1_le : n1 ≤ row.length := by
    have hlt := (List.getElem?_eq_some_iff.mp hq).1
    simp at hlt; omega
  obtain ⟨past', i', hdrop, _, hi'⟩ :=
    walkRow_drop_eq (r := carryNineRule CarryNineParams.default) (k := 0) (xs := zz.toAltSeq.items)
      [] 0 hn1_le
  have hi'_eq : i' = q := by
    rw [hi']
    have hlen_t : (0 :: row.take n1).length = n1 + 1 := by simp [hn1_le]
    have hlast : (0 :: row.take n1).getLast (List.cons_ne_nil _ _) =
        (0 :: row.take n1)[n1]'(by omega) := by
      rw [List.getLast_eq_getElem]
      congr 1; omega
    have hopt : (0 :: row.take n1)[n1]? = some q := by
      cases n1 with
      | zero => simpa using hq
      | succ m =>
        simp only [List.getElem?_cons_succ] at hq ⊢
        rw [List.getElem?_take_of_lt (by omega)]
        exact hq
    rw [hlast]
    rw [List.getElem?_eq_getElem (by omega)] at hopt
    exact Option.some.inj hopt
  subst i'
  have hgeo := walkRow_geometry carry_det 0 zz.toAltSeq.items .firstSegment (past := []) (Nat.zero_le _)
  have hall_pre : ∀ c ∈ row.take n1, decide (c + 10 ≤ zz.toAltSeq.items.length) = true := by
    intro c hc
    have hpair : (0 :: row).Pairwise (· < ·) := List.isChain_iff_pairwise.mp hgeo.1
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
    simp only [List.length_take] at hidx
    have hidx_row : idx < row.length := by omega
    have hget_t : (row.take n1)[idx]'(by simp; omega) = row[idx]'hidx_row := List.getElem_take
    rw [hget_t]
    have hidx1_lt : idx + 1 < (0 :: row).length := by simp; omega
    have hn1_lt : n1 < (0 :: row).length := by simp; omega
    have hq_elem : (0 :: row)[n1]'hn1_lt = q := by
      rw [List.getElem?_eq_getElem hn1_lt] at hq
      exact Option.some.inj hq
    have hle_q : row[idx]'hidx_row ≤ q := by
      by_cases heq : idx + 1 = n1
      · have h1 : (0 :: row)[idx + 1]'hidx1_lt = row[idx]'hidx_row := rfl
        have h2 : (0 :: row)[idx + 1]'hidx1_lt = (0 :: row)[n1]'hn1_lt := by congr 1
        rw [← h1, h2, hq_elem]
      · have hlt_i : idx + 1 < n1 := by omega
        have hlt_v := List.pairwise_iff_getElem.mp hpair (idx + 1) n1 hidx1_lt hn1_lt hlt_i
        rw [hq_elem] at hlt_v
        exact Nat.le_of_lt hlt_v
    exact decide_eq_true (by omega)
  have htw_app : row.takeWhile (fun c => decide (c + 10 ≤ zz.toAltSeq.items.length)) =
      row.take n1 ++
        (walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items past' q).takeWhile
          (fun c => decide (c + 10 ≤ zz.toAltSeq.items.length)) := by
    rw [hi'_eq] at hdrop
    have hdrop' : row = row.take n1 ++ walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items past' q :=
      hdrop
    conv_lhs => rw [hdrop']
    have hgo : ∀ (l1 l2 : List Nat) (p : Nat → Bool),
        (∀ x ∈ l1, p x = true) → (l1 ++ l2).takeWhile p = l1 ++ l2.takeWhile p := by
      intro l1 l2 p h1
      induction l1 with
      | nil => simp
      | cons a t ih =>
        simp only [List.cons_append, List.takeWhile_cons, h1 a List.mem_cons_self, ↓reduceIte]
        exact congrArg (a :: ·) (ih fun x hx => h1 x (List.mem_cons_of_mem a hx))
    exact hgo (row.take n1) _ _ hall_pre
  have h9 := zigzag_walkRow_frozen_blocks_of_add zz 9 (k := 0) (i := q) (past := past') (by omega)
  rw [htw_app, List.length_append, List.length_take]
  omega

/-- **猜想 8 修正主定理（底层 `Zigzag` 上后枢成核后 181 段第 1 层首切点终局）**：
设 `xs ys : Zigzag P` 满足 `xs.items <+: ys.items`。
记 `upFrozen` 为 `xs` 上由已终局第 0 层切点前缀 `rowFrozen := (walkRow R 0 xs.items [] 0).takeWhile (· + 10 ≤ xs.items.length)`
粗化得到的第 1 层段列，`upYs` 为 `ys` 上规范第 0 层切点粗化得到的第 1 层段列。
若第 1 层在 `upFrozen` 上已切出首块尾 `j1`（普通脱核块，离开 `k_dep` 后首个后枢已成核于第 1 层下标 `n1`），
且 `n1` 对应的底层坐标 `q` 满足 **`q + 181 ≤ xs.items.length`**，
则在任意延长 `ys` 的第 1 层段列 `upYs` 上，第 1 层首块尾恒仍为 `j1`（对应同一底层坐标 `p`）。 -/
theorem layer1_head_stable_after_post_seed_base_181 {xs ys : Zigzag P}
    (hpre : xs.toAltSeq.items <+: ys.toAltSeq.items)
    {lcF lcY : List Nat} {upFrozen upYs : Stage P} {seed j1 k_dep n1 q : Nat}
    {zMax : Center P} {leave : Seg P}
    (hrow_ne : (walkRow (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items [] 0).takeWhile
      (fun c => decide (c + 10 ≤ xs.toAltSeq.items.length)) ≠ [])
    (hasc_x : (Stage.bottom xs.toAltSeq).ascend .firstSegment
      (0 :: (walkRow (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items [] 0).takeWhile
        (fun c => decide (c + 10 ≤ xs.toAltSeq.items.length))) = some (lcF, upFrozen))
    (hasc_y : (Stage.bottom ys.toAltSeq).ascend .firstSegment
      (0 :: walkRow (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items [] 0) = some (lcY, upYs))
    (hw1 : winners (carryNineRule CarryNineParams.default) 1 upFrozen.items [] 0 = [j1])
    (hseed1 : firstSeedFrom upFrozen.items 0 = some seed)
    (hj3 : seed + 3 ≤ j1) (hj9 : j1 < seed + 9)
    (hz1 : Center.window? upFrozen.items seed j1 = some zMax)
    (hlv1 : upFrozen.items[j1]? = some leave) (hnot1 : ¬ zMax.extendsWith leave)
    (hdep1 : (zMax.departureIndex? .up upFrozen.items <|> zMax.departureIndex? .down upFrozen.items) = some k_dep)
    (hn1 : firstSeedFrom upFrozen.items (k_dep + 1) = some n1)
    (hq : (0 :: walkRow (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items [] 0)[n1]? = some q)
    (h181 : q + 181 ≤ xs.toAltSeq.items.length) :
    winners (carryNineRule CarryNineParams.default) 1 upYs.items [] 0 = [j1] ∧
      upFrozen.raw[j1]? = upYs.raw[j1]? := by
  set rowF := (walkRow (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items [] 0).takeWhile
    (fun c => decide (c + 10 ≤ xs.toAltSeq.items.length))
  have hpre_row : rowF <+: walkRow (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items [] 0 :=
    confirm_delay_bound_ten_row hpre 0 [] 0
  obtain ⟨j0, js0, hj0⟩ := List.ne_nil_iff_exists_cons.mp hrow_ne
  have hpre_j : j0 :: js0 <+: walkRow (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items [] 0 := by
    rw [← hj0]; exact hpre_row
  obtain ⟨tw, htw⟩ := hpre_j
  have hgeo_x_full := walkRow_geometry carry_det 0 xs.toAltSeq.items .firstSegment (past := []) (Nat.zero_le _)
  have hpre_xf : j0 :: js0 <+: walkRow (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items [] 0 := by
    rw [← hj0]; exact List.takeWhile_prefix _
  obtain ⟨tx, htx⟩ := hpre_xf
  have hch_f : (0 :: j0 :: js0).IsChain (· < ·) := by
    have h1 := List.isChain_iff_pairwise.mp hgeo_x_full.1
    rw [← htx] at h1
    exact List.isChain_iff_pairwise.mpr
      (h1.sublist (List.IsPrefix.sublist (List.cons_prefix_cons.mpr ⟨rfl, List.prefix_append _ _⟩)))
  have hbd_f : ∀ a ∈ 0 :: j0 :: js0, a ≤ xs.toAltSeq.items.length := by
    intro a ha
    have hmem : a ∈ 0 :: walkRow (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items [] 0 := by
      rw [← htx]
      rcases List.mem_cons.mp ha with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem 0 (List.mem_append_left tx h')
    exact hgeo_x_full.2 a hmem
  have hgeo_y := walkRow_geometry carry_det 0 ys.toAltSeq.items .firstSegment (past := []) (Nat.zero_le _)
  rw [← htw] at hgeo_y
  obtain ⟨bsF, bsY, ascF, ascY, _, _, pb, pr⟩ :=
    ascend_prefix .firstSegment (good_bottom xs.toAltSeq) (good_bottom ys.toAltSeq)
      hpre (bottom_raw_prefix hpre) (List.prefix_append js0 tw) hch_f hbd_f hgeo_y.1 hgeo_y.2
  rw [bottom_map_raw xs.toAltSeq hbd_f] at ascF pr
  rw [bottom_map_raw ys.toAltSeq (l := 0 :: j0 :: (js0 ++ tw)) hgeo_y.2] at ascY pr
  rw [hj0] at hasc_x
  rw [ascF] at hasc_x
  injection hasc_x with hpairF
  have hupF_eq : upFrozen = ⟨bsF, 0 :: j0 :: js0⟩ := (Prod.mk.inj hpairF).2.symm
  have htw' : 0 :: walkRow (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items [] 0 =
      0 :: j0 :: (js0 ++ tw) := by rw [← htw]; rfl
  rw [htw', ascY] at hasc_y
  injection hasc_y with hpairY
  have hupY_eq : upYs = ⟨bsY, 0 :: j0 :: (js0 ++ tw)⟩ := (Prod.mk.inj hpairY).2.symm
  have hitems_pre : upFrozen.items <+: upYs.items := by rw [hupF_eq, hupY_eq]; exact pb
  have hraw_pre : upFrozen.raw <+: upYs.raw := by rw [hupF_eq, hupY_eq]; exact pr
  -- 核对 `upFrozen.items.length = rowF.length ≥ n1 + 9`
  have hlen_bsF : bsF.length = (j0 :: js0).length := by
    obtain ⟨bs0, _, asc0, _, hl0⟩ := ascend_chain .firstSegment (good_bottom xs.toAltSeq) hch_f hbd_f
    rw [bottom_map_raw xs.toAltSeq hbd_f] at asc0
    rw [ascF] at asc0
    have hEq : bsF = bs0 := by
      have := (Prod.mk.inj (Option.some.inj asc0)).2
      exact (Stage.mk.inj this).1
    rw [hEq, hl0]
  have hlen_upF : upFrozen.items.length = rowF.length := by
    rw [hupF_eq, hlen_bsF, ← hj0]
  have hge_n9 : n1 + 9 ≤ upFrozen.items.length := by
    rw [hlen_upF]
    exact zigzag_frozen_row_len_ge_add_nine xs hq h181
  have hwin_y := upper_head_stable_after_post_seed hitems_pre hw1 hseed1 hj3 hj9 hz1 hlv1 hnot1 hdep1 hn1 hge_n9
  have hj1_lt_raw : j1 < upFrozen.raw.length := by
    have hj1_lt : j1 < upFrozen.items.length := (List.getElem?_eq_some_iff.mp hlv1).1
    rw [hupF_eq] at hj1_lt ⊢
    simp [hlen_bsF] at hj1_lt ⊢
    omega
  exact ⟨hwin_y, getElem?_of_prefix hraw_pre hj1_lt_raw⟩

end

end ChanLab.Tower
